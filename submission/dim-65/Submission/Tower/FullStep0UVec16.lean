import Submission.Tower.FullStep0BlockLLL

/-!
# Tight Step 0 `UVec-DBKZ(16, T = 2)` Wrappers (`FullStep0UVec16`)

Complete verified RV64IM-to-math wrappers for `fpUVec16DualCode` and `fpUVec16PrimalCode`
(`CY_UVEC16 = 2 * 10^20`), supporting arbitrary `G : Nat → ℚ` with `G k ≤ 2^39` and constant
on `[a, k]` (so `S8P28` uses `G_a ≤ 2^39` and `S8D28` uses non-monotonic `G_t`!):
1. `step0_gsSq_le_rowSqQ` & `step0_gsSq_ge_of_sameRowBlock_siegel16` (`1.36^15 ≤ 128`).
2. `step0_fpSweepDual16_tight` (`CY_SWEEP_D16 = 3 * 10^19`) &
   `step0_fpSweepPrimal16_tight` (`CY_SWEEP_P16 = 4 * 10^19`).
3. `step0_uvec16Dual_tight` & `step0_uvec16Primal_tight` (`CY_UVEC16 = 2 * 10^20`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators
open Real
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.AnthropicLattice.FPDBKZ HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0 Submission.Step0.UVecDim65Cert

-- =====================================================================
-- Section 1: Elementary Helpers (`gsSq ≤ rowSq`, `SameRowBlock` Lower Bound)
-- =====================================================================

theorem step0_gsSq_le_rowSqQ {k r : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hr : r < k) :
    gsSqQ B r hr ≤ rowSqQ B r hr := by
  rw [rowSqQ_eq_gsSqQ_add_sum B hdet hr]
  have hnn : 0 ≤ ∑ l : Fin r, gsMuQ B r l.val hr (by omega) ^ 2 * gsSqQ B l.val (by omega) :=
    Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B hdet l.val (by omega)).2.1.le
  linarith only [hnn]

/-- For ANY `B'` with `SameRowBlock a q B B'` (`q ≤ 16`) where `B` is `0.99-LLL` on `[a, a+q)`:
`gsSqQ B a ≤ 128 * gsSqQ B' a` (since `B'[a]` is a nonzero integer combination of `B[a..a+q)`
and `1.36^15 ≤ 128`). -/
theorem row_eq_bStar_add_sum {k r : Nat} (B : Fin k → Fin k → Int) (hr : r < k) (col : Fin k) :
    (B ⟨r, hr⟩ col : ℚ) =
      bStar B r hr col + ∑ u : Fin r, gsMuQ B r u.val hr (by omega) * bStar B u.val (by omega) col := by
  have h : bStar B r hr col = (B ⟨r, hr⟩ col : ℚ) -
      ∑ u : Fin r, gsMuQ B r u.val hr (by omega) * bStar B u.val (by omega) col := by
    rw [bStar]; rfl
  linarith only [h]

theorem gsDot_row_bStar_of_lt {k r s : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hr : r < s) (hs : s < k) :
    gsDot (fun col => (B ⟨r, by omega⟩ col : ℚ)) (bStar B s hs) = 0 := by
  unfold gsDot
  have h1 : ∀ col, (B ⟨r, by omega⟩ col : ℚ) =
      bStar B r (by omega) col + ∑ u : Fin r, gsMuQ B r u.val (by omega) (by omega) * bStar B u.val (by omega) col :=
    row_eq_bStar_add_sum B (by omega)
  simp_rw [h1, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
  have h0 : ∑ col : Fin k, bStar B r (by omega) col * bStar B s hs col = 0 := by
    have h := (bStar_props B hdet s hs).1 r hr; unfold gsDot at h
    rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]; exact h
  have hz : ∑ u : Fin r, ∑ col : Fin k,
      gsMuQ B r u.val (by omega) (by omega) * bStar B u.val (by omega) col * bStar B s hs col = 0 :=
    Finset.sum_eq_zero fun u _ => by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      have h := (bStar_props B hdet s hs).1 u.val (by omega); unfold gsDot at h
      rw [Finset.sum_congr rfl fun col _ => mul_comm _ _, h, mul_zero]
  rw [h0, hz, add_zero]

theorem gsDot_row_bStar_self {k s : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hs : s < k) :
    gsDot (fun col => (B ⟨s, hs⟩ col : ℚ)) (bStar B s hs) = gsSqQ B s hs := by
  unfold gsDot
  have h1 : ∀ col, (B ⟨s, hs⟩ col : ℚ) =
      bStar B s hs col + ∑ u : Fin s, gsMuQ B s u.val hs (by omega) * bStar B u.val (by omega) col :=
    row_eq_bStar_add_sum B hs
  simp_rw [h1, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
  have hz : ∑ u : Fin s, ∑ col : Fin k,
      gsMuQ B s u.val hs (by omega) * bStar B u.val (by omega) col * bStar B s hs col = 0 :=
    Finset.sum_eq_zero fun u _ => by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      have h := (bStar_props B hdet s hs).1 u.val u.isLt; unfold gsDot at h
      rw [Finset.sum_congr rfl fun col _ => mul_comm _ _, h, mul_zero]
  rw [hz, add_zero]; rfl

theorem step0_sameRowBlock_symm {k a n : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hdet1 : (Matrix.of B1).det ≠ 0) (han : a + n ≤ k)
    (hblk : SameRowBlock a n B1 B2) : SameRowBlock a n B2 B1 := by
  have hfwd : ∀ i : Fin (a + n), ∃ c : Fin (a + n) → Int,
      ∀ r : Fin k, B2 ⟨i.val, by omega⟩ r = ∑ j : Fin (a + n), c j * B1 ⟨j.val, by omega⟩ r := fun i => by
    by_cases hia : i.val < a
    · exact ⟨fun j => if j = i then 1 else 0, fun r => by
        rw [hblk.fixLeft ⟨i.val, by omega⟩ hia, Finset.sum_eq_single i]
        · simp only [↓reduceIte, one_mul]
        · intro j _ hne; dsimp only; rw [ite_eq_right hne, zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h⟩
    · obtain ⟨c, hc0, hc⟩ := hblk.spanBlock ⟨i.val, by omega⟩ (by dsimp only; omega) i.isLt
      exact ⟨fun j => c ⟨j.val, by omega⟩, fun r => by
        rw [hc r]; symm
        calc ∑ j : Fin (a + n), c ⟨j.val, by omega⟩ * B1 ⟨j.val, by omega⟩ r
            = ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < a + n), c j * B1 j r :=
              Finset.sum_bij (fun j _ => (⟨j.val, by omega⟩ : Fin k))
                (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
                (fun _ _ _ _ h => Fin.ext (by simpa only using congrArg Fin.val h))
                (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                (fun _ _ => rfl)
          _ = ∑ j : Fin k, c j * B1 j r := by
              rw [← Finset.sum_subset (Finset.subset_univ _)]
              intro j _ hj
              have : a + n ≤ j.val := by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj; exact hj
              rw [hc0 j this, zero_mul]⟩
  choose C hC using hfwd
  let U : Matrix (Fin (a + n)) (Fin (a + n)) Int := Matrix.of C
  let M1 : Matrix (Fin (a + n)) (Fin k) Int := Matrix.of fun i r => B1 ⟨i.val, by omega⟩ r
  let M2 : Matrix (Fin (a + n)) (Fin k) Int := Matrix.of fun i r => B2 ⟨i.val, by omega⟩ r
  have hmul : M2 = U * M1 := Matrix.ext fun i r => by
    dsimp only [M2, M1, U, Matrix.of_apply, Matrix.mul_apply]; exact hC i r
  have hU_unit : U.det = 1 ∨ U.det = -1 := by
    let W : Matrix (Fin k) (Fin k) Int := Matrix.of fun i j =>
      if hi : i.val < a + n then
        if hj : j.val < a + n then U ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if i = j then 1 else 0
    have hW_mul : Matrix.of B2 = W * Matrix.of B1 := Matrix.ext fun i r => by
      dsimp only [Matrix.of_apply, Matrix.mul_apply, W]
      by_cases hi : i.val < a + n
      · simp only [hi, ↓reduceDIte]; rw [hC ⟨i.val, hi⟩ r]
        calc ∑ j : Fin (a + n), U ⟨i.val, hi⟩ j * B1 ⟨j.val, by omega⟩ r
            = ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < a + n),
                (if hj : j.val < a + n then U ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0) * B1 j r :=
              Finset.sum_bij (fun j _ => (⟨j.val, by omega⟩ : Fin k))
                (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
                (fun _ _ _ _ h => Fin.ext (by simpa only using congrArg Fin.val h))
                (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                (fun j _ => by simp only [j.isLt, ↓reduceDIte])
          _ = ∑ j : Fin k, (if hj : j.val < a + n then U ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0) * B1 j r := by
              rw [← Finset.sum_subset (Finset.subset_univ _)]
              intro j _ hj
              have hge : ¬j.val < a + n := by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj
              simp only [hge, ↓reduceDIte, zero_mul]
      · simp only [hi, ↓reduceDIte]
        rw [hblk.fixRight i (by omega), Finset.sum_eq_single i]
        · simp only [↓reduceIte, one_mul]
        · intro j _ hne; simp only [hne.symm, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
    have hWd : W.det = 1 ∨ W.det = -1 := by
      have hd := congrArg Matrix.det hW_mul; rw [Matrix.det_mul] at hd
      have hab : |(Matrix.of B2).det| = |(Matrix.of B1).det| := abs_det_eq_of_sameRowLat hblk.sameLat
      have h1 : |W.det| * |(Matrix.of B1).det| = 1 * |(Matrix.of B1).det| := by
        rw [one_mul, ← abs_mul, ← hd, hab]
      exact (abs_eq (by norm_num : (0 : Int) ≤ 1)).mp (mul_right_cancel₀ (abs_ne_zero.mpr hdet1) h1)
    let e : Fin (a + n) ⊕ Fin (k - (a + n)) ≃ Fin k := finSumFinEquiv.trans (finCongr (by omega))
    have hbl : W.submatrix e e = Matrix.fromBlocks U 0 0 (1 : Matrix (Fin (k - (a + n))) (Fin (k - (a + n))) Int) := by
      apply Matrix.ext; rintro (i | i) (j | j) <;>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
          e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, W, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd]
      · simp only [i.isLt, j.isLt, ↓reduceDIte]
      · simp only [i.isLt, show ¬(a + n + j.val < a + n) by omega, ↓reduceDIte]
      · simp only [show ¬(a + n + i.val < a + n) by omega, ↓reduceDIte]
        rw [ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
      · simp only [show ¬(a + n + i.val < a + n) by omega, ↓reduceDIte]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
        · rw [ite_eq_right (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))), ite_eq_right hij]
    have hre : (Matrix.reindex e.symm e.symm W).det = W.det := Matrix.det_reindex_self e.symm W
    rw [← hre, Matrix.reindex_apply, Equiv.symm_symm, hbl, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at hWd
    exact hWd
  let V : Matrix (Fin (a + n)) (Fin (a + n)) Int := U.det • U.adjugate
  have hVU : V * U = 1 := by
    dsimp only [V]; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
      show U.det * U.det = 1 by rcases hU_unit with h | h <;> rw [h] <;> decide, one_smul]
  have hinv : M1 = V * M2 := by rw [hmul, ← Matrix.mul_assoc, hVU, Matrix.one_mul]
  exact {
    sameLat := ⟨hblk.sameLat.2, hblk.sameLat.1⟩
    fixLeft := fun i hi => (hblk.fixLeft i hi).symm
    fixRight := fun i hi => (hblk.fixRight i hi).symm
    spanBlock := fun i hi1 hi2 => by
      refine ⟨fun j => if hj : j.val < a + n then V ⟨i.val, hi2⟩ ⟨j.val, hj⟩ else 0,
        fun j hj => by dsimp only; exact dite_eq_right (by omega),
        fun col => ?_⟩
      have h := congrFun (congrFun hinv ⟨i.val, hi2⟩) col
      dsimp only [M1, M2, Matrix.of_apply, Matrix.mul_apply] at h
      rw [h]; symm
      calc ∑ j : Fin k, (if hj : j.val < a + n then V ⟨i.val, hi2⟩ ⟨j.val, hj⟩ else 0) * B2 j col
          = ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < a + n),
              (if hj : j.val < a + n then V ⟨i.val, hi2⟩ ⟨j.val, hj⟩ else 0) * B2 j col := by
            rw [← Finset.sum_subset (Finset.subset_univ _)]
            intro j _ hj
            have hge : ¬j.val < a + n := by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj
            simp only [hge, ↓reduceDIte, zero_mul]
        _ = ∑ j : Fin (a + n), V ⟨i.val, hi2⟩ j * B2 ⟨j.val, by omega⟩ col := by
            symm
            exact Finset.sum_bij (fun j _ => (⟨j.val, by omega⟩ : Fin k))
              (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
              (fun _ _ _ _ h => Fin.ext (by simpa only using congrArg Fin.val h))
              (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun j _ => by simp only [j.isLt, ↓reduceDIte])
  }

/-- For ANY `B'` with `SameRowBlock a q B B'` (`q ≤ 16`) where `B` is `0.99-LLL` on `[a, a+q)`:
`gsSqQ B a ≤ 128 * gsSqQ B' a`. -/
theorem step0_gsSq_ge_of_sameRowBlock_siegel16 {k a q : Nat} {B B' : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hdet' : (Matrix.of B').det ≠ 0)
    (haq : a + q ≤ k) (hq1 : 1 ≤ q) (hq16 : q ≤ 16)
    (hblk : SameRowBlock a q B B')
    (hlov : ∀ r (hr : r + 1 < q), gsSqQ B (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + r + 1) (by omega)) :
    gsSqQ B a (by omega) ≤ (128 : ℚ) * gsSqQ B' a (by omega) := by
  have hfixL : ∀ r (hr : r < a), bStar B' r (by omega) = bStar B r (by omega) := by
    intro r; induction r using Nat.strong_induction_on with
    | ind r ihr =>
      intro hr; funext col
      rw [bStar, bStar]
      dsimp only; rw [congrFun (hblk.fixLeft ⟨r, by omega⟩ hr) col]; congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      have hrt : (fun t => (B' ⟨r, by omega⟩ t : ℚ)) = fun t => (B ⟨r, by omega⟩ t : ℚ) := by
        funext t; rw [congrFun (hblk.fixLeft ⟨r, by omega⟩ hr) t]
      rw [ihr u.val u.isLt (by omega), hrt]
  obtain ⟨c, hc0, hc⟩ := hblk.spanBlock ⟨a, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  by_cases hnz : ∃ t, ∃ (ht : t < q), c ⟨a + t, by omega⟩ ≠ 0
  · let S : Finset Nat := (Finset.range q).filter (fun t => if ht : t < q then c ⟨a + t, by omega⟩ ≠ 0 else False)
    obtain ⟨t0, ht0, ht0nz⟩ := hnz
    have hSne : S.Nonempty := ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht0, by simp only [ht0, ↓reduceDIte]; exact ht0nz⟩⟩
    set smax : Nat := S.max' hSne
    have hsm_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hsm_q : smax < q := Finset.mem_range.mp hsm_mem.1
    have hsm_nz : c ⟨a + smax, by omega⟩ ≠ 0 := by have := hsm_mem.2; rwa [dite_eq_left hsm_q] at this
    have hgt_z : ∀ j : Fin k, a + smax < j.val → c j = 0 := fun j hj => by
      by_cases h2 : a + q ≤ j.val
      · exact hc0 j h2
      · by_contra hnz'
        have ht : j.val - a < q := by omega
        have hmem : j.val - a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, by
          simp only [ht, ↓reduceDIte]
          have hjeq : (⟨a + (j.val - a), by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
          rwa [hjeq]⟩
        exact absurd (Finset.le_max' S (j.val - a) hmem) (by omega)
    have hdot : gsDot (bStar B' a (by omega)) (bStar B (a + smax) (by omega)) =
        (c ⟨a + smax, by omega⟩ : ℚ) * gsSqQ B (a + smax) (by omega) := by
      have hba : gsDot (bStar B' a (by omega)) (bStar B (a + smax) (by omega)) =
          gsDot (fun col => (B' ⟨a, by omega⟩ col : ℚ)) (bStar B (a + smax) (by omega)) := by
        unfold gsDot
        have hb_eq : ∀ col, bStar B' a (by omega) col = (B' ⟨a, by omega⟩ col : ℚ) -
            ∑ u : Fin a, gsMuQ B' a u.val (by omega) (by omega) * bStar B u.val (by omega) col := fun col => by
          have h := row_eq_bStar_add_sum B' (by omega : a < k) col
          have hsum_eq : ∑ u : Fin a, gsMuQ B' a u.val (by omega) (by omega) * bStar B' u.val (by omega) col =
              ∑ u : Fin a, gsMuQ B' a u.val (by omega) (by omega) * bStar B u.val (by omega) col :=
            Finset.sum_congr rfl fun u _ => by rw [hfixL u.val u.isLt]
          linarith only [h, hsum_eq]
        simp_rw [hb_eq, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
        have hz : ∑ u : Fin a, ∑ col : Fin k,
            gsMuQ B' a u.val (by omega) (by omega) * bStar B u.val (by omega) col * bStar B (a + smax) (by omega) col = 0 :=
          Finset.sum_eq_zero fun u _ => by
            simp_rw [mul_assoc, ← Finset.mul_sum]
            have h := (bStar_props B hdet (a + smax) (by omega)).1 u.val (by omega); unfold gsDot at h
            rw [Finset.sum_congr rfl fun col _ => mul_comm _ _, h, mul_zero]
        rw [hz, sub_zero]
      rw [hba]; unfold gsDot
      have hB_eq : ∀ col, (B' ⟨a, by omega⟩ col : ℚ) = ∑ j : Fin k, (c j : ℚ) * (B j col : ℚ) := fun col => by
        rw [hc col]; simp only [Int.cast_sum, Int.cast_mul]
      simp_rw [hB_eq, Finset.sum_mul]; rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (⟨a + smax, by omega⟩ : Fin k)]
      · simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
        exact gsDot_row_bStar_self hdet (by omega)
      · intro j _ hne
        simp_rw [mul_assoc, ← Finset.mul_sum]
        by_cases hgt : a + smax < j.val
        · rw [hgt_z j hgt, Int.cast_zero, zero_mul]
        · have hlt : j.val < a + smax := by have : j.val ≠ a + smax := fun h => hne (Fin.ext h); omega
          change (c j : ℚ) * gsDot (fun col => (B ⟨j.val, j.isLt⟩ col : ℚ)) (bStar B (a + smax) (by omega)) = 0
          rw [gsDot_row_bStar_of_lt hdet hlt (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
      (bStar B' a (by omega)) (bStar B (a + smax) (by omega))
    have hle_gs : gsSqQ B (a + smax) (by omega) ≤ gsSqQ B' a (by omega) := by
      have hgp := (bStar_props B hdet (a + smax) (by omega)).2.1
      have hsq_b' : ∑ i : Fin k, bStar B' a (by omega) i ^ 2 = gsSqQ B' a (by omega) := by
        unfold gsSqQ gsDot; exact Finset.sum_congr rfl fun _ _ => sq _
      have hsq_b : ∑ i : Fin k, bStar B (a + smax) (by omega) i ^ 2 = gsSqQ B (a + smax) (by omega) := by
        unfold gsSqQ gsDot; exact Finset.sum_congr rfl fun _ _ => sq _
      rw [hsq_b', hsq_b] at hcs
      have hc1 : (1 : ℚ) ≤ (c ⟨a + smax, by omega⟩ : ℚ) ^ 2 := by
        have : (1 : Int) ≤ c ⟨a + smax, by omega⟩ ^ 2 := by have := Int.one_le_abs hsm_nz; nlinarith only [this, sq_abs (c ⟨a + smax, by omega⟩)]
        exact_mod_cast this
      have hd_sq : gsSqQ B (a + smax) (by omega) ^ 2 ≤ gsSqQ B' a (by omega) * gsSqQ B (a + smax) (by omega) := by
        have h1 : gsSqQ B (a + smax) (by omega) ^ 2 ≤ ((c ⟨a + smax, by omega⟩ : ℚ) * gsSqQ B (a + smax) (by omega)) ^ 2 := by
          rw [mul_pow]; nlinarith only [hc1, sq_nonneg (gsSqQ B (a + smax) (by omega))]
        exact h1.trans (by rw [← hdot]; exact hcs)
      rw [sq] at hd_sq; exact le_of_mul_le_mul_right hd_sq hgp
    have hsieg := step0_siegel_ratio_le haq (fun i hi hai => by
      have := hlov (i - a) (by omega)
      simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
      (u := a) (v := a + smax) le_rfl (by omega) (by omega)
    have h136 : (136 / 100 : ℚ) ^ (a + smax - a) ≤ 128 := by
      rw [show a + smax - a = smax by omega]
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : smax ≤ 15)).trans (by norm_num)
    exact hsieg.trans (mul_le_mul h136 hle_gs (bStar_props B hdet (a + smax) (by omega)).2.1.le (by norm_num))
  · push Not at hnz
    exfalso
    have hdot0 : gsDot (fun c' => (B' ⟨a, by omega⟩ c' : ℚ)) (bStar B' a (by omega)) = 0 := by
      unfold gsDot
      have h1 : ∀ c', (B' ⟨a, by omega⟩ c' : ℚ) = ∑ u : Fin a, (c ⟨u.val, by omega⟩ : ℚ) * (B' ⟨u.val, by omega⟩ c' : ℚ) := fun c' => by
        rw [hc c']; simp only [Int.cast_sum, Int.cast_mul]; symm
        calc ∑ u : Fin a, (c ⟨u.val, by omega⟩ : ℚ) * (B' ⟨u.val, by omega⟩ c' : ℚ)
            = ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < a), (c j : ℚ) * (B j c' : ℚ) :=
              Finset.sum_bij (fun u _ => (⟨u.val, by omega⟩ : Fin k))
                (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩)
                (fun _ _ _ _ h => Fin.ext (by simpa only using congrArg Fin.val h))
                (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                (fun u _ => by rw [congrFun (hblk.fixLeft ⟨u.val, by omega⟩ u.isLt) c'])
          _ = _ := by
              rw [← Finset.sum_subset (Finset.subset_univ _)]
              intro j _ hj
              have hge : a ≤ j.val := by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj; exact hj
              by_cases h2 : a + q ≤ j.val
              · rw [hc0 j h2, Int.cast_zero, zero_mul]
              · have hz := hnz (j.val - a) (by omega)
                have hjeq : (⟨a + (j.val - a), by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
                rw [hjeq] at hz; rw [hz, Int.cast_zero, zero_mul]
      simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [show ∑ c' : Fin k, (B' ⟨u.val, by omega⟩ c' : ℚ) * bStar B' a (by omega) c' =
            gsDot (fun c' => (B' ⟨u.val, by omega⟩ c' : ℚ)) (bStar B' a (by omega)) from rfl,
          gsDot_row_bStar_of_lt hdet' u.isLt (by omega), mul_zero]
    exact absurd ((gsDot_row_bStar_self hdet' (by omega : a < k)).symm.trans hdot0)
      (bStar_props B' hdet' a (by omega)).2.1.ne'

theorem step0_gsSq_eq_outside_block {k a n l : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hdet1 : (Matrix.of B1).det ≠ 0) (hdet2 : (Matrix.of B2).det ≠ 0)
    (hblk : SameRowBlock a n B1 B2) (han : a + n ≤ k) (hl : l < k)
    (hout : l < a ∨ a + n ≤ l) :
    gsSqQ B2 l hl = gsSqQ B1 l hl := by
  rcases hout with hlt | hge
  · exact step0_gsSq_congr_prefix hdet1 hdet2 hl fun i hi hir => hblk.fixLeft ⟨i, hi⟩ (by dsimp only; omega)
  · have hb1 : bD (gramMat B2) l = bD (gramMat B1) l := by
      have hsub := step0_sameRowBlock_of_sub (a1 := 0) (q1 := l) (Nat.zero_le a) (by omega) hblk
      simpa only [Nat.zero_add] using (step0_bD_congr_block hdet1 hdet2 hsub (by omega)).2
    have hb2 : bD (gramMat B2) (l + 1) = bD (gramMat B1) (l + 1) := by
      have hsub := step0_sameRowBlock_of_sub (a1 := 0) (q1 := l + 1) (Nat.zero_le a) (by omega) hblk
      simpa only [Nat.zero_add] using (step0_bD_congr_block hdet1 hdet2 hsub (by omega)).2
    have hsp : ∀ (M : Fin k → Fin k → Int), (Matrix.of M).det ≠ 0 →
        (bD (gramMat M) (l + 1) : ℚ) = (bD (gramMat M) l : ℚ) * gsSqQ M l hl := fun M hM => by
      rw [bD_eq_prod_gsSqQ M hM (by omega : l + 1 ≤ k), bD_eq_prod_gsSqQ M hM (by omega : l ≤ k),
          Fin.prod_univ_castSucc]; rfl
    have hp : (0 : ℚ) < (bD (gramMat B1) l : ℚ) := by
      rw [bD_eq_prod_gsSqQ B1 hdet1 (by omega : l ≤ k)]
      exact Finset.prod_pos fun (j : Fin l) _ => (bStar_props B1 hdet1 j.val (by omega)).2.1
    have hb1Q : (bD (gramMat B2) l : ℚ) = (bD (gramMat B1) l : ℚ) := by exact_mod_cast hb1
    have hb2Q : (bD (gramMat B2) (l + 1) : ℚ) = (bD (gramMat B1) (l + 1) : ℚ) := by exact_mod_cast hb2
    exact mul_left_cancel₀ hp.ne' (by rw [← hb1Q, ← hsp B2 hdet2, hb2Q, hsp B1 hdet1, hb1Q])

-- =====================================================================
theorem step0_aBound16_lt_10100 : ∀ r < 16, aBound16_136 r < 10100 := by
  have h : (List.range 16).all (fun i => decide (aBound16_136 i < 10100)) = true := by decide
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp h r (List.mem_range.mpr hr))


theorem step0_siegel_pow_27_le : (136 / 100 : ℚ) ^ 27 ≤ (2 : ℚ) ^ 12 := by
  have hnat : 136 ^ 27 ≤ 2 ^ 12 * 100 ^ 27 := by decide
  have hq : (136 : ℚ) ^ 27 ≤ (2 : ℚ) ^ 12 * (100 : ℚ) ^ 27 := by exact_mod_cast hnat
  rwa [div_pow, div_le_iff₀ (by positivity : (0 : ℚ) < (100 : ℚ) ^ 27)]

theorem step0_siegel_pow_15_le : (136 / 100 : ℚ) ^ 15 ≤ 101 := by
  have hnat : 136 ^ 15 ≤ 101 * 100 ^ 15 := by decide
  have hq : (136 : ℚ) ^ 15 ≤ 101 * (100 : ℚ) ^ 15 := by exact_mod_cast hnat
  rwa [div_pow, div_le_iff₀ (by positivity : (0 : ℚ) < (100 : ℚ) ^ 15)]

theorem step0_siegel_pow_15_mul_65_le : (136 / 100 : ℚ) ^ 15 * 65 ≤ (2 : ℚ) ^ 13 := by
  have hnat : 136 ^ 15 * 65 ≤ 2 ^ 13 * 100 ^ 15 := by decide
  have hq : (136 : ℚ) ^ 15 * 65 ≤ (2 : ℚ) ^ 13 * (100 : ℚ) ^ 15 := by exact_mod_cast hnat
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℚ) < (100 : ℚ) ^ 15)]
  exact hq

theorem step0_siegel_pow_27_mul_1002_le : (1002 / 1000 : ℚ) * (136 / 100 : ℚ) ^ 27 ≤ (2 : ℚ) ^ 12 := by
  have hnat : 1002 * 136 ^ 27 ≤ 1000 * 2 ^ 12 * 100 ^ 27 := by decide
  have hq : (1002 : ℚ) * (136 : ℚ) ^ 27 ≤ (1000 : ℚ) * (2 : ℚ) ^ 12 * (100 : ℚ) ^ 27 := by exact_mod_cast hnat
  rw [div_pow, div_mul_div_comm, div_le_iff₀ (by positivity : (0 : ℚ) < 1000 * (100 : ℚ) ^ 27)]
  linarith only [hq]

private theorem check_abound16_136_wide :
    (List.range 16).all (fun i =>
      decide (1001001 * 1000001 * 136 ^ i ≤ (aBound16_136 i) ^ 2 * 10 ^ 6 * 100 ^ i)) = true := by
  decide

/-- Wide `0.99-LLL` `hRtop_le` for primal `SVP(q)` (`1 ≤ q ≤ 16`, `G k ≤ 2^80`, `gsSqQ ∈ [2^{-100}, 2^{213}]`). -/
theorem step0_rtop_lll16_primal_wide {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ}
    (hq1 : 1 ≤ q) (hq16 : q ≤ 16) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 80)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213)
    (hgs_lb : ∀ j (hj : j < q), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ B (a + j) (by omega))
    (hlov : ∀ r (hr : r + 1 < q), gsSqQ B (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + r + 1) (by omega)) :
    ∀ r < q, Real.sqrt (fpRTop 384 D a q / (D (a + r) : ℝ)) ≤ (aBound16_136 r : ℝ) / 1000 := fun r hr => by
  refine step0_sqrt_rtop_wide hq1 (by omega) hr haq hk65 hchol hG_le hgs_le hgs_lb (by positivity) ?_
  have hsieg := step0_siegel_ratio_le (B := B) (a := a) (b := a + q) haq (fun i hi hai => by
    have := hlov (i - a) (by omega)
    simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
    (u := a) (v := a + r) le_rfl (by omega) (by omega)
  have hsiegR : (gsSqQ B a (by omega) : ℝ) ≤ (136 / 100 : ℝ) ^ r * (gsSqQ B (a + r) (by omega) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hsieg
    simpa only [show a + r - a = r by omega, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using this
  have hgsr : (0 : ℝ) < (gsSqQ B (a + r) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + r) (by omega)).2.1
  have hdiv : (gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ) ≤ (136 / 100 : ℝ) ^ r := (div_le_iff₀ hgsr).mpr hsiegR
  have hc : (1001001 * 1000001 : ℝ) * (136 : ℝ) ^ r ≤ ((aBound16_136 r : ℝ) ^ 2 * 10 ^ 6) * (100 : ℝ) ^ r := by
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp check_abound16_136_wide r (List.mem_range.mpr (by omega)))
  calc (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * ((gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ))
      ≤ (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * (136 / 100 : ℝ) ^ r := mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ ≤ ((aBound16_136 r : ℝ) / 1000) ^ 2 := by
        rw [div_pow, div_pow, show (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * ((136 : ℝ) ^ r / (100 : ℝ) ^ r) =
            ((1001001 * 1000001 : ℝ) * (136 : ℝ) ^ r) / (10 ^ 12 * (100 : ℝ) ^ r) by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hc]

/-- Wide `0.99-LLL` `hRtop_le` for dual `SVP(q)` (`2 ≤ q ≤ 16`, `G k ≤ 2^80`, `gsSqQ ∈ [2^{-100}, 2^{213}]`). -/
theorem step0_rtop_lll16_dual_wide {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ}
    (hq2 : 2 ≤ q) (hq16 : q ≤ 16) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 80)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213)
    (hgs_lb : ∀ j (hj : j < q), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ B (a + j) (by omega))
    (hlov : ∀ r (hr : r + 1 < q), gsSqQ B (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + r + 1) (by omega)) :
    ∀ r < q, Real.sqrt (fpRTop 384 (fpDualD 384 q D a) 0 q / (fpDualD 384 q D a r : ℝ)) ≤ (aBound16_136 r : ℝ) / 1000 := fun r hr => by
  have hsieg := step0_siegel_ratio_le (B := B) (a := a) (b := a + q) haq (fun i hi hai => by
    have := hlov (i - a) (by omega)
    simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
    (u := a + (q - 1 - r)) (v := a + (q - 1)) (by omega) (by omega) (by omega)
  have hsub : a + (q - 1) - (a + (q - 1 - r)) = r := by omega
  rw [hsub] at hsieg
  have hgs_rl : gsSqQ B (a + (q - 1 - r)) (by omega) ≤ (2 : ℚ) ^ 13 * gsSqQ B (a + (q - 1)) (by omega) :=
    hsieg.trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : r ≤ 15)).trans (step0_siegel_pow_15_le.trans (by norm_num)))
      (bStar_props B hchol.hdet (a + (q - 1)) (by omega)).2.1.le)
  refine step0_sqrt_dualRTop_wide hq2 (by omega) hr haq hk65 hchol hG_le hgs_le hgs_lb hgs_rl (by positivity) ?_
  have hsiegR : (gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) ≤ (136 / 100 : ℝ) ^ r * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hsieg
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using this
  have hgsq : (0 : ℝ) < (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + (q - 1)) (by omega)).2.1
  have hdiv : (gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ) ≤ (136 / 100 : ℝ) ^ r := (div_le_iff₀ hgsq).mpr hsiegR
  have hc : (1001001 * 1000001 : ℝ) * (136 : ℝ) ^ r ≤ ((aBound16_136 r : ℝ) ^ 2 * 10 ^ 6) * (100 : ℝ) ^ r := by
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp check_abound16_136_wide r (List.mem_range.mpr (by omega)))
  calc (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * ((gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ))
      ≤ (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * (136 / 100 : ℝ) ^ r := mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ ≤ ((aBound16_136 r : ℝ) / 1000) ^ 2 := by
        rw [div_pow, div_pow, show (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * ((136 : ℝ) ^ r / (100 : ℝ) ^ r) =
            ((1001001 * 1000001 : ℝ) * (136 : ℝ) ^ r) / (10 ^ 12 * (100 : ℝ) ^ r) by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hc]

theorem step0_tri_lt_of_lt {i i' j j' : Nat} (hi : i < i') (hj : j < i) :
    i * (i - 1) / 2 + j < i' * (i' - 1) / 2 + j' := by
  have h1 : i * (i + 1) ≤ (i' - 1) * i' := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_comm (i' - 1) i'] at h1
  have h2 : i * (i - 1) / 2 + i = i * (i + 1) / 2 := by
    rcases i with _ | a'
    · decide
    · obtain ⟨t, ht⟩ := (Nat.even_mul_pred_self (a' + 1)).two_dvd
      rw [show a' + 1 - 1 = a' by omega] at ht
      have h1' : (a' + 1) * (a' + 2) = 2 * (t + (a' + 1)) := by
        calc (a' + 1) * (a' + 2) = (a' + 1) * a' + (a' + 1) * 2 := by ring
          _ = 2 * t + (a' + 1) * 2 := by rw [ht]
          _ = 2 * (t + (a' + 1)) := by ring
      rw [show a' + 1 - 1 = a' by omega, show a' + 1 + 1 = a' + 2 by omega,
          ht, h1', Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  have h3 : i * (i + 1) / 2 ≤ i' * (i' - 1) / 2 := Nat.div_le_div_right h1
  omega

theorem step0_not_lllRangeMod_of_d {sb k lo hi i w : Nat}
    (hk65 : k ≤ 65) (hhi : hi ≤ 65) (hlo : lo ≤ hi) (hi_lt : i < lo) (hw : w < 14) :
    ¬LLLRangeMod sb k lo hi 0 (dEntryAddr sb i + 8 * w) := by
  unfold LLLRangeMod LLLBodyMod CholMod LovTestMod SizeRedMod StoreRowMod SwapRowsMod
  unfold dEntryAddr fpSlotAddr psiEntryAddr bEntryAddr muTriAddr
  unfold OFF_D OFF_S0_STK OFF_R_ROW OFF_MU OFF_MU_ROW OFF_FP_TB OFF_DIVTMP OFF_BTMP Step0.OFF_PB0
  rintro (h | h | h | ⟨i', hi1, hi2, h'⟩)
  · omega
  · rcases h with h | h <;> omega
  · rcases h with h | h <;> omega
  · rcases h' with h' | h' | ⟨_, h'⟩
    · rcases h' with h' | h' | h' | h' | h' | ⟨hz, _⟩ <;> try (exact absurd rfl hz)
      · omega
      · omega
      · omega
      · have hmul : i' * k + k ≤ 65 * 65 := by
          have := Nat.mul_le_mul (show i' + 1 ≤ 65 by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at this; exact this
        omega
      · omega
    · rcases h' with h' | ⟨j', hj', h'⟩ | h'
      · omega
      · have htri : i' * (i' - 1) / 2 + j' < 2080 := by
          have := Nat.mul_le_mul (show i' ≤ 64 by omega) (show i' - 1 ≤ 63 by omega); omega
        omega
      · omega
    · rcases h' with h' | h' | ⟨hz, _⟩ <;> try (exact absurd rfl hz)
      all_goals
        have hmul : i' * k + k ≤ 65 * 65 := by
          have := Nat.mul_le_mul (show i' + 1 ≤ 65 by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at this; exact this
        have hmul1 : (i' - 1) * k + k ≤ 65 * 65 := by
          have := Nat.mul_le_mul (show i' - 1 + 1 ≤ 65 by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at this; exact this
        omega

theorem step0_not_lllRangeMod_of_mu {sb k lo hi i j w : Nat}
    (hk65 : k ≤ 65) (hhi : hi ≤ 65) (hlo : lo ≤ hi) (hi_lt : i < lo) (hj : j < i) (hw : w < 7) :
    ¬LLLRangeMod sb k lo hi 0 (muTriAddr sb i j + 8 * w) := by
  have htri_i : i * (i - 1) / 2 + j < 2080 := by
    have h1 : i * (i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega)
    have h2 : i * (i - 1) / 2 ≤ 2016 := by omega
    omega
  unfold LLLRangeMod LLLBodyMod CholMod LovTestMod SizeRedMod StoreRowMod SwapRowsMod
  unfold muTriAddr fpSlotAddr psiEntryAddr bEntryAddr dEntryAddr
  unfold OFF_MU OFF_S0_STK OFF_R_ROW OFF_D OFF_MU_ROW OFF_FP_TB OFF_DIVTMP OFF_BTMP Step0.OFF_PB0
  rintro (h | h | h | ⟨i', hi1, hi2, h'⟩)
  · omega
  · rcases h with h | h <;> omega
  · rcases h with h | h <;> omega
  · rcases h' with h' | h' | ⟨_, h'⟩
    · rcases h' with h' | h' | h' | h' | h' | ⟨hz, _⟩ <;> try (exact absurd rfl hz)
      · omega
      · omega
      · omega
      · have hmul : i' * k + k ≤ 65 * 65 := by
          have := Nat.mul_le_mul (show i' + 1 ≤ 65 by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at this; exact this
        omega
      · omega
    · rcases h' with h' | ⟨j', hj', h'⟩ | h'
      · omega
      · have hlt := step0_tri_lt_of_lt (j' := j') (by omega : i < i') hj
        omega
      · omega
    · rcases h' with h' | h' | ⟨hz, _⟩ <;> try (exact absurd rfl hz)
      all_goals
        have hmul : i' * k + k ≤ 65 * 65 := by
          have := Nat.mul_le_mul (show i' + 1 ≤ 65 by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at this; exact this
        have hmul1 : (i' - 1) * k + k ≤ 65 * 65 := by
          have := Nat.mul_le_mul (show i' - 1 + 1 ≤ 65 by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at this; exact this
        omega

theorem step0_lllRangeMod_imp_s8WorkMod {sb k lo hi offStk ad : Nat}
    (hk65 : k ≤ 65) (hhi : hi ≤ 65) (hoff : 72 ≤ offStk)
    (h : LLLRangeMod sb k lo hi 0 ad) : S8WorkMod sb offStk ad := by
  have h320 := (s8_submods_in_work (sb := sb) (k := k) (lo := lo) (hi := hi) (a := ad) hk65 hhi).1 h
  rcases h320 with h1 | h2 | h3
  · rcases h with h0 | h
    · left; unfold InRange; omega
    · exfalso
      unfold LLLBodyMod CholMod LovTestMod SizeRedMod StoreRowMod SwapRowsMod at h
      unfold fpSlotAddr psiEntryAddr bEntryAddr dEntryAddr muTriAddr at h
      unfold OFF_R_ROW OFF_D OFF_MU OFF_MU_ROW OFF_FP_TB OFF_DIVTMP OFF_BTMP Step0.OFF_PB0 at h
      unfold InRange OFF_S0_STK at h1
      rcases h with h | h | ⟨i', hi1, hi2, h'⟩
      · rcases h with h | h <;> omega
      · rcases h with h | h <;> omega
      · rcases h' with h' | h' | ⟨_, h'⟩
        · rcases h' with h' | h' | h' | h' | h' | ⟨hz, _⟩ <;> try (exact absurd rfl hz)
          · omega
          · omega
          · omega
          · have hmul : i' * k + k ≤ 65 * 65 := by
              have := Nat.mul_le_mul (show i' + 1 ≤ 65 by omega) hk65
              rw [Nat.add_mul, Nat.one_mul] at this; exact this
            omega
          · omega
        · rcases h' with h' | ⟨j', hj', h'⟩ | h'
          · omega
          · have htri : i' * (i' - 1) / 2 + j' < 2080 := by
              have := Nat.mul_le_mul (show i' ≤ 64 by omega) (show i' - 1 ≤ 63 by omega); omega
            omega
          · omega
        · rcases h' with h' | h' | ⟨hz, _⟩ <;> try (exact absurd rfl hz)
          all_goals
            have hmul : i' * k + k ≤ 65 * 65 := by
              have := Nat.mul_le_mul (show i' + 1 ≤ 65 by omega) hk65
              rw [Nat.add_mul, Nat.one_mul] at this; exact this
            have hmul1 : (i' - 1) * k + k ≤ 65 * 65 := by
              have := Nat.mul_le_mul (show i' - 1 + 1 ≤ 65 by omega) hk65
              rw [Nat.add_mul, Nat.one_mul] at this; exact this
            omega
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

theorem step0_not_sizeRedRngMod_of_d {sb k lo hi i w : Nat}
    (hk65 : k ≤ 65) (hhi : hi ≤ 65) (hlo : lo ≤ hi) (hi_lt : i < lo) (hw : w < 14) :
    ¬SizeRedRngMod sb k lo hi (dEntryAddr sb i + 8 * w) := by
  rintro (h | h | ⟨i', hi1, hi2, h'⟩)
  · unfold InRange dEntryAddr OFF_D OFF_S0_STK at h; omega
  · exact step0_not_lllRangeMod_of_d hk65 hhi hlo hi_lt hw (Or.inr (Or.inl h))
  · exact step0_not_lllRangeMod_of_d hk65 hhi hlo hi_lt hw
      (Or.inr (Or.inr (Or.inr ⟨i', hi1, hi2, h'.elim Or.inl (fun h2 => Or.inr (Or.inl h2))⟩)))

theorem step0_not_sizeRedRngMod_of_mu {sb k lo hi i j w : Nat}
    (hk65 : k ≤ 65) (hhi : hi ≤ 65) (hlo : lo ≤ hi) (hi_lt : i < lo) (hj : j < i) (hw : w < 7) :
    ¬SizeRedRngMod sb k lo hi (muTriAddr sb i j + 8 * w) := by
  rintro (h | h | ⟨i', hi1, hi2, h'⟩)
  · have htri_i : i * (i - 1) / 2 + j < 2080 := by
      have : i * (i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega)
      omega
    unfold InRange muTriAddr OFF_MU OFF_S0_STK at h; omega
  · exact step0_not_lllRangeMod_of_mu hk65 hhi hlo hi_lt hj hw (Or.inr (Or.inl h))
  · exact step0_not_lllRangeMod_of_mu hk65 hhi hlo hi_lt hj hw
      (Or.inr (Or.inr (Or.inr ⟨i', hi1, hi2, h'.elim Or.inl (fun h2 => Or.inr (Or.inl h2))⟩)))

theorem step0_not_svpRawMod_of_d {sb k pos q i w : Nat}
    (hk65 : k ≤ 65) (hpq : pos + q ≤ 65) (hi_lt : i < 65) (hw : w < 14) :
    ¬SvpRawMod sb k pos q (dEntryAddr sb i + 8 * w) := by
  have hmul : (pos + q) * k ≤ 65 * 65 := Nat.mul_le_mul hpq hk65
  unfold SvpRawMod InRange dEntryAddr OFF_D OFF_S0_STK OFF_BESTX OFF_ENUM OFF_DUAL Step0.OFF_PB0
  rintro (h | h | h | h | h) <;> omega

theorem step0_not_svpRawMod_of_mu {sb k pos q i j w : Nat}
    (hk65 : k ≤ 65) (hpq : pos + q ≤ 65) (hi_lt : i < 65) (hj : j < i) (hw : w < 7) :
    ¬SvpRawMod sb k pos q (muTriAddr sb i j + 8 * w) := by
  have hmul : (pos + q) * k ≤ 65 * 65 := Nat.mul_le_mul hpq hk65
  have htri : i * (i - 1) / 2 + j < 2080 := by
    have : i * (i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
  unfold SvpRawMod InRange muTriAddr OFF_MU OFF_S0_STK OFF_BESTX OFF_ENUM OFF_DUAL Step0.OFF_PB0
  rintro (h | h | h | h | h) <;> omega

theorem dmuPrefixEq_of_svpRawMod {sb k pos q : Nat} {s0 s1 : State}
    (hsb : sb + REGION_AB_BYTES < 2 ^ 64) (hk65 : k ≤ 65) (hpq : pos + q ≤ k)
    (hme : MemExcept s0 s1 (SvpRawMod sb k pos q)) :
    DMUPrefixEq sb pos s0 s1 :=
  ⟨fun i hi => getS_congr fun w hw => hme.rdW_eq (by unfold dEntryAddr OFF_D REGION_AB_BYTES at *; omega)
      (step0_not_svpRawMod_of_d (pos := pos) (q := q) hk65 (by omega) (by omega) hw),
   fun i hi j hj => getS_congr fun w hw => hme.rdW_eq (by
      have htri : i * (i - 1) / 2 + j < 2080 := by have := Nat.mul_le_mul (show i ≤ 64 by omega) (show i - 1 ≤ 63 by omega); omega
      unfold muTriAddr OFF_MU REGION_AB_BYTES at *; omega)
      (step0_not_svpRawMod_of_mu (pos := pos) (q := q) hk65 (by omega) (by omega) hj hw)⟩

theorem step0_s8WorkMod_mono {sb o1 o2 ad : Nat} (hle : o1 ≤ o2)
    (h : S8WorkMod sb o1 ad) : S8WorkMod sb o2 ad := by
  rcases h with h1 | h2 | h3
  · left; unfold InRange at h1 ⊢; omega
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

theorem step0_svpRawMod_imp_s8WorkMod {sb k pos q ad : Nat}
    (hk65 : k ≤ 65) (hpq : pos + q ≤ 65) (hq32 : q ≤ 32)
    (h : SvpRawMod sb k pos q ad) : S8WorkMod sb 320 ad := by
  exact (s8_submods_in_work (lo := pos) (hi := pos + q) hk65 hpq).2.1
    (by omega) (by omega) (by simpa only [Nat.add_sub_cancel_left] using h)

-- Section 2: Shared `UVec16` Block Invariant & LLL Step (Wide `G ≤ 2^73`, `M_sq = 2^213`)
-- =====================================================================

def uvec16Inv (sb k a n : Nat) (han : a + n ≤ k) (B_init : Fin k → Fin k → Int) (G : Nat → ℚ)
    (U : List (Option Nat)) (isRev : Bool) (s_ref s : State) : Prop :=
  let B := stateToMat sb k B_init s
  SameRowBlock a n B_init B ∧
  |(Matrix.of B).det| = |(Matrix.of B_init).det| ∧
  (∀ r (hr : r < k) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = B ⟨r, hr⟩ ⟨c, hc⟩) ∧
  (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213) ∧
  (∀ r (hr : r < k), rowSqS B r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
  (∀ r (hr : r < k), ∀ c : Fin k, |(B ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
  FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
    (fun i => getS s (dEntryAddr sb i) 14) a 384 0 (136 / 100) G ∧
  UVecOptValid n (if isRev then subHalfDevRev B a n else subHalfDev B a n) U ∧
  DMUPrefixEq sb a s_ref s

theorem uvec16Inv_of_stk_memExcept {sb k a n loStk hiStk : Nat} {han : a + n ≤ k}
    {B_init : Fin k → Fin k → Int} {G : Nat → ℚ} {U : List (Option Nat)} {isRev : Bool}
    {s_ref s0 s1 : State} (hsb : sb + REGION_AB_BYTES < 2 ^ 63) (hk65 : k ≤ 65) (hhi : hiStk ≤ 504)
    (hme : MemExcept s0 s1 (fun ad => InRange ad (sb + OFF_S0_STK + loStk) (sb + OFF_S0_STK + hiStk)))
    (hI : uvec16Inv sb k a n han B_init G U isRev s_ref s0) :
    uvec16Inv sb k a n han B_init G U isRev s_ref s1 := by
  have hdmu_s : DMUPrefixEq sb a s0 s1 := dmuPrefixEq_of_stk (by omega) (by omega) (by omega) hme
  unfold REGION_AB_BYTES at hsb
  have hB : stateToMat sb k B_init s1 = stateToMat sb k B_init s0 := by
    funext r c; dsimp only [stateToMat]; rw [ite_eq_left r.isLt, ite_eq_left r.isLt]
    have hmul : r.val * k + c.val < 65 * 65 := by
      have h1 : (r.val + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact getS_congr fun w hw => hme.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
      unfold InRange bEntryAddr Step0.OFF_PB0 OFF_S0_STK; omega)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hI
  dsimp only [uvec16Inv]; rw [hB]
  exact ⟨h1, h2, fun r hr c hc => by
    have hmul : r * k + c < 65 * 65 := by
      have h1' : (r + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
      rw [Nat.add_mul, Nat.one_mul] at h1'; omega
    exact (getS_congr fun w hw => hme.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
      unfold InRange bEntryAddr Step0.OFF_PB0 OFF_S0_STK; omega)).trans (h3 r hr c hc),
    h4, h5, h6, fsl_fpCholeskyInvTight_congr h7 (fun _ _ => rfl) h7.hdet hdmu_s.2 hdmu_s.1, h8,
    dmuPrefixEq_trans h9 hdmu_s⟩

theorem uvec16Inv_mem {sb k a n : Nat} {han : a + n ≤ k} {B_init : Fin k → Fin k → Int} {G : Nat → ℚ}
    {U : List (Option Nat)} {isRev : Bool} {s_ref s1 s2 : State}
    (hmem : s1.mem = s2.mem) (hI : uvec16Inv sb k a n han B_init G U isRev s_ref s1) :
    uvec16Inv sb k a n han B_init G U isRev s_ref s2 := by
  dsimp only [uvec16Inv] at hI ⊢
  have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := by
    funext r c; dsimp only [stateToMat]; split_ifs
    · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    · rfl
  have hM : (fun i j => getS s2 (muTriAddr sb i j) 7) = fun i j => getS s1 (muTriAddr sb i j) 7 :=
    funext fun i => funext fun j => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
  have hD : (fun i => getS s2 (dEntryAddr sb i) 14) = fun i => getS s1 (dEntryAddr sb i) 14 :=
    funext fun i => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
  rw [hB, hM, hD]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hI
  exact ⟨h1, h2, fun r hr c hc => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]).trans (h3 r hr c hc),
    h4, h5, h6, h7, h8, dmuPrefixEq_of_mem hmem h9⟩

def uvec16LLLPost (sb k a n eLast : Nat) (han : a + n ≤ k) (B_init : Fin k → Fin k → Int) (G : Nat → ℚ)
    (U : List (Option Nat)) (isRev : Bool) (s_ref s : State) : Prop :=
  let B := stateToMat sb k B_init s
  uvec16Inv sb k a n han B_init G U isRev s_ref s ∧
  FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
    (fun i => getS s (dEntryAddr sb i) 14) (a + n) 384 0 (136 / 100) G ∧
  (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ (eLast + 12)) ∧
  (∀ r (hr : r < n), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ B (a + r) (by omega)) ∧
  (∀ r (hr : r + 1 < n), gsSqQ B (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + r + 1) (by omega)) ∧
  (∀ r (hr : r < n), ∀ c : Fin k, (B ⟨a + r, by omega⟩ c).natAbs ≤ 2 ^ ((eLast + 18) / 2)) ∧
  (∀ r (hr : r < k), rowSqS B r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2)

theorem uvec16LLLPost_mem {sb k a n eLast : Nat} {han : a + n ≤ k} {B_init : Fin k → Fin k → Int} {G : Nat → ℚ}
    {U : List (Option Nat)} {isRev : Bool} {s_ref s1 s2 : State}
    (hmem : s1.mem = s2.mem) (hQ : uvec16LLLPost sb k a n eLast han B_init G U isRev s_ref s1) :
    uvec16LLLPost sb k a n eLast han B_init G U isRev s_ref s2 := by
  have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := by
    funext r c; dsimp only [stateToMat]; split_ifs
    · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    · rfl
  have hM' : (fun i j => getS s2 (muTriAddr sb i j) 7) = fun i j => getS s1 (muTriAddr sb i j) 7 :=
    funext fun i => funext fun j => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
  have hD' : (fun i => getS s2 (dEntryAddr sb i) 14) = fun i => getS s1 (dEntryAddr sb i) 14 :=
    funext fun i => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
  refine ⟨uvec16Inv_mem hmem hQ.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hB, hM', hD']; exact hQ.2.1
  · rw [hB]; exact hQ.2.2.1
  · rw [hB]; exact hQ.2.2.2.1
  · rw [hB]; exact hQ.2.2.2.2.1
  · rw [hB]; exact hQ.2.2.2.2.2.1
  · rw [hB]; exact hQ.2.2.2.2.2.2

theorem step0_uvec16_lll_step {regions : MemoryRegions} {image : Image}
    {sb k a n eLast offStk : Nat} {M : S8MidBases} {B_init : Fin k → Fin k → Int}
    {L_lo_sq : ℚ} {G : Nat → ℚ} {U : List (Option Nat)} {isRev : Bool} {s_ref : State}
    (hM : M.SlicesOk image) (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hn1 : 1 ≤ n) (hn28 : n ≤ 28) (han : a + n ≤ k)
    (heLast : eLast ≤ 155)
    (hGk_le : G k ≤ (2 : ℚ) ^ 73) (hG_const : ∀ r, a ≤ r → G r = G a)
    (hL_min : 0 < a → ∀ v, InBlockSpan B_init a (a + n) v → L_lo_sq ≤ gsSqProjQ B_init a (by omega) v)
    (hL_gap : 0 < a → gsSqQ B_init (a - 1) (by omega) * G (a - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G a)
    (hL_lb : 0 < a → (1 : ℚ) / (2 : ℚ) ^ 102 ≤ L_lo_sq)
    (hgs_last : ∀ B, (Matrix.of B).det ≠ 0 → SameRowBlock a n B_init B → gsSqQ B (a + n - 1) (by omega) ≤ (2 : ℚ) ^ eLast)
    (hgs_out : ∀ l (hl : l < k), (l < a ∨ a + n ≤ l) → gsSqQ B_init l hl ≤ (2 : ℚ) ^ (eLast + 12))
    (hoff : 72 ≤ offStk) :
    CallStep regions image sb M.bLLL offStk (10 ^ 18)
      (uvec16Inv sb k a n han B_init G U isRev s_ref)
      (uvec16LLLPost sb k a n eLast han B_init G U isRev s_ref)
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + n) ∧
        s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) := by
  refine ⟨fun _ _ hmem hQ => uvec16LLLPost_mem hmem hQ,
    fun s0 ret hret hpc hra ⟨hx10, hx11, hx12, hx13, hx14, hx15⟩ hI => ?_⟩
  obtain ⟨hblk0, hdet0_abs, hBm0, hgs0, hrow0, hB156_0, hchol0, hU0, hdmu0⟩ := hI
  set B0 := stateToMat sb k B_init s0
  have hB0_eq : stateToMat sb k B0 s0 = B0 := by
    funext r c; dsimp only [stateToMat, B0]; simp only [r.isLt, ↓reduceIte]
  have hdet_init : (Matrix.of B_init).det ≠ 0 := fun hz => by
    rw [hz, abs_zero] at hdet0_abs; exact hchol0.hdet (abs_eq_zero.mp hdet0_abs)
  have hL_min0 : 0 < a → a < a + n → ∀ v, InBlockSpan B0 a (a + n) v → L_lo_sq ≤ gsSqProjQ B0 a (by omega) v :=
    fun ha0 _ v hv => by
      rw [gsSqProjQ_eq_of_prefix (B1 := B_init) (by omega) (fun i hi hia => hblk0.fixLeft ⟨i, hi⟩ hia)]
      exact hL_min ha0 v (inBlockSpan_of_sameRowBlock hdet_init hchol0.hdet han le_rfl hblk0 hv)
  have hgs_prev0 : 0 < a → gsSqQ B0 (a - 1) (by omega) ≤ (2 : ℚ) ^ 211 := fun ha0 => by
    rw [step0_gsSq_congr_prefix (r := a - 1) hdet_init hchol0.hdet (by omega) fun i hi hir =>
      hblk0.fixLeft ⟨i, hi⟩ (by dsimp only; omega)]
    exact (hgs_out (a - 1) (by omega) (Or.inl (by omega))).trans (pow_le_pow_right₀ (by norm_num) (by omega : eLast + 12 ≤ 211))
  have hL_gap0 : ∀ (ha0 : 0 < a) (_ : a < a + n),
      gsSqQ B0 (a - 1) (by omega) * G (a - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G a := fun ha0 _ => by
    have heq := step0_gsSq_congr_prefix (r := a - 1) hdet_init hchol0.hdet (by omega) fun i hi hir =>
      hblk0.fixLeft ⟨i, hi⟩ (by dsimp only; omega)
    rw [heq]; exact hL_gap ha0
  obtain ⟨sf, Bf', r, hpcf, hmf, hcsf, _, hBf'_def, hblk_step_raw, hdet_f_abs, hBm_f', hgs_f213, hrow_f, hB156_f, hchol_f, hbD_f⟩ :=
    fpLLLRange_s8_step0_block hM.hLLL hM.hL (by have := hM.hbLLL; omega) mem hk1 hk65
      (by omega : a ≤ a + n) han (hGk_le.trans (pow_le_pow_right₀ (by norm_num) (by decide : 73 ≤ 80)))
      hG_const hL_min0 hgs_prev0 hL_gap0 hBm0 hchol0 hgs0 hrow0 hB156_0
      hret hpc hra hx10 hx11 hx12 hx13 hx14 hx15
  set Bf := stateToMat sb k B_init sf
  have hBf_eq : Bf' = Bf := by
    rw [hBf'_def]; funext r c; dsimp only [stateToMat, Bf, B0]; simp only [r.isLt, ↓reduceIte]
  rw [hBf_eq] at hblk_step_raw hdet_f_abs hBm_f' hgs_f213 hrow_f hB156_f hchol_f hbD_f
  have hblk_step : SameRowBlock a n B0 Bf := by simpa only [Nat.add_sub_cancel_left] using hblk_step_raw
  have hblk_f : SameRowBlock a n B_init Bf := step0_sameRowBlock_trans hblk0 hblk_step
  have hdet_f_eq : |(Matrix.of Bf).det| = |(Matrix.of B_init).det| := hdet_f_abs.trans hdet0_abs
  have hlov_f : ∀ r (hr : r + 1 < n), gsSqQ Bf (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ Bf (a + r + 1) (by omega) := fun r hr => by
    have h := hchol_f.hlov (a + r) (by omega)
    simp only [gsSqS_zero] at h
    rw [hG_const (a + r) (by omega), hG_const (a + r + 1) (by omega)] at h
    have hGp : (0 : ℚ) < G a := by linarith only [hchol_f.hG_ge1 a]
    exact le_of_mul_le_mul_right (by linarith only [h]) hGp
  have hgs_f_ub : ∀ l (hl : l < k), gsSqQ Bf l hl ≤ (2 : ℚ) ^ (eLast + 12) := fun l hl => by
    by_cases hin : a ≤ l ∧ l < a + n
    · have hsieg := step0_siegel_ratio_le (a := a) (b := a + n) han (fun i hi hai => by
        have := hlov_f (i - a) (by omega)
        simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
        (u := l) (v := a + n - 1) (by omega) (by omega) (by omega)
      have hp : (136 / 100 : ℚ) ^ (a + n - 1 - l) ≤ (2 : ℚ) ^ 12 :=
        (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : a + n - 1 - l ≤ 27)).trans step0_siegel_pow_27_le
      have hlast := hgs_last Bf hchol_f.hdet hblk_f
      calc gsSqQ Bf l hl ≤ (136 / 100 : ℚ) ^ (a + n - 1 - l) * gsSqQ Bf (a + n - 1) (by omega) := hsieg
        _ ≤ (2 : ℚ) ^ 12 * (2 : ℚ) ^ eLast := mul_le_mul hp hlast (bStar_props Bf hchol_f.hdet (a + n - 1) (by omega)).2.1.le (by positivity)
        _ = (2 : ℚ) ^ (eLast + 12) := by rw [← pow_add, Nat.add_comm]
    · rw [step0_gsSq_eq_outside_block hdet_init hchol_f.hdet hblk_f han hl (by omega)]
      exact hgs_out l hl (by omega)
  have hgs_a_lb : ∀ r (hr : r < n), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ Bf (a + r) (by omega) := fun r hr => by
    have hsieg := step0_siegel_ratio_le (a := a) (b := a + n) han (fun i hi hai => by
      have := hlov_f (i - a) (by omega)
      simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
      (u := a) (v := a + r) le_rfl (by omega) (by omega)
    have h136 : (136 / 100 : ℚ) ^ (a + r - a) ≤ (2 : ℚ) ^ 12 := by
      rw [show a + r - a = r by omega]
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : r ≤ 27)).trans step0_siegel_pow_27_le
    have hgp := (bStar_props Bf hchol_f.hdet (a + r) (by omega)).2.1.le
    have hga_le : gsSqQ Bf a (by omega) ≤ (2 : ℚ) ^ 12 * gsSqQ Bf (a + r) (by omega) :=
      hsieg.trans (mul_le_mul_of_nonneg_right h136 hgp)
    by_cases ha0 : a = 0
    · subst ha0
      have h0 : (1 : ℚ) ≤ gsSqQ Bf 0 (by omega) := step0_gsSq_ge_one_zero hchol_f.hdet hk1
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact h0.trans (hga_le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 115)) hgp))
    · have hLa : L_lo_sq ≤ gsSqQ Bf a (by omega) :=
        gsSqQ_ge_of_inBlockSpan hdet_init hchol_f.hdet hn1 han hblk_f (hL_min (by omega))
      have hlb := hL_lb (by omega)
      rw [div_le_iff₀ (by positivity), mul_comm]
      have h115 : (2 : ℚ) ^ 12 * (2 : ℚ) ^ 102 ≤ (2 : ℚ) ^ 115 := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 102 * ((2 : ℚ) ^ 12 * gsSqQ Bf (a + r) (by omega)) := by
        have h := mul_le_mul_of_nonneg_left (hlb.trans (hLa.trans hga_le)) (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 102)
        rwa [mul_one_div_cancel (by positivity : (2 : ℚ) ^ 102 ≠ 0)] at h
      calc (1 : ℚ) ≤ (2 : ℚ) ^ 102 * ((2 : ℚ) ^ 12 * gsSqQ Bf (a + r) (by omega)) := h1
        _ = ((2 : ℚ) ^ 12 * (2 : ℚ) ^ 102) * gsSqQ Bf (a + r) (by omega) := by ring
        _ ≤ (2 : ℚ) ^ 115 * gsSqQ Bf (a + r) (by omega) := mul_le_mul_of_nonneg_right h115 hgp
  have hrm_f : ∀ r (hr : r < n), ∀ c : Fin k, (Bf ⟨a + r, by omega⟩ c).natAbs ≤ 2 ^ ((eLast + 18) / 2) := fun r hr c => by
    have hrow_r := step0_rowSq_le_of_gsSq hchol_f.hdet hk65 han (fun l hl => hgs_f_ub l (by omega))
      (fun i hi j hj => hchol_f.hmu i j hi hj) (a + r) (by omega)
    exact step0_rowMax_le_of_rowSq (by omega)
      (hrow_r.trans (pow_le_pow_right₀ (by norm_num) (by omega : eLast + 12 + 5 ≤ 2 * ((eLast + 18) / 2)))) c
  have hU_f : UVecOptValid n (if isRev then subHalfDevRev Bf a n else subHalfDev Bf a n) U := by
    have hbD_eq := step0_bD_congr_block hchol0.hdet hchol_f.hdet hblk_step han
    cases isRev
    · simp only [Bool.false_eq_true, ↓reduceIte] at hU0 ⊢
      exact ⟨hU0.1, fun m hm u hu => (subHalfDev_le_of_bD_le hn1 han hchol0.hdet hchol_f.hdet hbD_eq.1 hbD_eq.2 hbD_f m hm).trans (hU0.2 m hm u hu)⟩
    · simp only [↓reduceIte] at hU0 ⊢
      exact ⟨hU0.1, fun m hm u hu => (subHalfDevRev_le_of_bD_le hn1 han hchol0.hdet hchol_f.hdet hbD_eq.1 hbD_eq.2 hbD_f m hm).trans (hU0.2 m hm u hu)⟩
  have hdmu_s : DMUPrefixEq sb a s0 sf :=
    dmuPrefixEq_of_lllRangeMod (by have := mem.hsb_lt; omega) hk65 (by omega) han hmf
  have hchol_a : FPCholeskyInvTight Bf (fun i j => getS sf (muTriAddr sb i j) 7)
      (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
    step0_chol_prefix_congr hchol0 hchol_f.hdet (fun i hi hia => hblk_step.fixLeft ⟨i, hi⟩ hia)
      hdmu_s.1 hdmu_s.2
  have hBm_f : ∀ r (hr : r < k) c (hc : c < k), getS sf (bEntryAddr sb k r c) 4 = Bf ⟨r, hr⟩ ⟨c, hc⟩ := fun r hr c hc => by
    dsimp only [Bf, stateToMat]; rw [ite_eq_left hr]
  refine ⟨sf, r, hpcf, fun ad had hn' => hmf.rdW_eq had (fun hm => hn' (step0_lllRangeMod_imp_s8WorkMod hk65 (by omega) hoff hm)),
    hcsf, ⟨⟨hblk_f, hdet_f_eq, hBm_f, hgs_f213, hrow_f, hB156_f, hchol_a, hU_f, dmuPrefixEq_trans hdmu0 hdmu_s⟩,
      hchol_f, hgs_f_ub, hgs_a_lb, hlov_f, hrm_f, hrow_f⟩⟩

-- =====================================================================
-- Section 3: Tight `fpSweepDual16` & `fpSweepPrimal16` Wrappers
-- =====================================================================

theorem step0_raw_post_inv_bounds {k a n pos q eRow : Nat} {B_init B0 Bf : Fin k → Fin k → Int}
    (hk65 : k ≤ 65) (han : a + n ≤ k) (hpos : a ≤ pos) (hposq : pos + q ≤ a + n) (heRow : eRow ≤ 103)
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet_f : |(Matrix.of Bf).det| = |(Matrix.of B0).det|)
    (hblk0 : SameRowBlock a n B_init B0) (hblk_s : SameRowBlock pos q B0 Bf)
    (hrm_f : ∀ t (ht : t < q), ∀ c : Fin k, (Bf ⟨pos + t, by omega⟩ c).natAbs ≤ 2 ^ eRow)
    (hrow0 : ∀ r (hr : r < k), rowSqS B0 r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2)
    (hB156_0 : ∀ r (hr : r < k), ∀ c : Fin k, |(B0 ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156)
    (hgs0 : ∀ l (hl : l < k), gsSqQ B0 l hl ≤ (2 : ℚ) ^ 213) :
    SameRowBlock a n B_init Bf ∧
    (∀ l (hl : l < k), gsSqQ Bf l hl ≤ (2 : ℚ) ^ 213) ∧
    (∀ r (hr : r < k), rowSqS Bf r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
    (∀ r (hr : r < k), ∀ c : Fin k, |(Bf ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) := by
  have hdet_fnz : (Matrix.of Bf).det ≠ 0 := fun hz => by
    rw [hz, abs_zero] at hdet_f; exact hdet0 (abs_eq_zero.mp hdet_f.symm)
  have hblk_f : SameRowBlock a n B_init Bf :=
    step0_sameRowBlock_trans hblk0 (step0_sameRowBlock_of_sub hpos hposq hblk_s)
  have hB156_f : ∀ r (hr : r < k), ∀ c : Fin k, |(Bf ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156 := fun r hr c => by
    by_cases hin : pos ≤ r ∧ r < pos + q
    · have h1 := hrm_f (r - pos) (by omega) c
      have heq : (⟨pos + (r - pos), by omega⟩ : Fin k) = ⟨r, hr⟩ := Fin.ext (by dsimp only; omega)
      rw [heq] at h1
      have hna : ((Bf ⟨r, hr⟩ c).natAbs : ℚ) = |(Bf ⟨r, hr⟩ c : ℚ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
      rw [← hna]
      exact_mod_cast (h1.trans (Nat.pow_le_pow_right (by decide) (by omega : eRow ≤ 156)))
    · have hfix : Bf ⟨r, hr⟩ = B0 ⟨r, hr⟩ := by
        by_cases hl : r < pos; exact hblk_s.fixLeft ⟨r, hr⟩ hl; exact hblk_s.fixRight ⟨r, hr⟩ (by dsimp only; omega)
      rw [hfix]; exact hB156_0 r hr c
  have hrow_f : ∀ r (hr : r < k), rowSqS Bf r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2 := fun r hr => by
    unfold rowSqS; rw [pow_zero, div_one]
    by_cases hin : pos ≤ r ∧ r < pos + q
    · have h1 := step0_rowSq_le_of_rowMax (e := eRow) hk65 hr (fun c => by
        have h := hrm_f (r - pos) (by omega) c
        rwa [show (⟨pos + (r - pos), by omega⟩ : Fin k) = ⟨r, hr⟩ from Fin.ext (by dsimp only; omega)] at h)
      exact h1.trans (by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega : 2 * eRow + 7 ≤ 110 * 2))
    · have hfix : Bf ⟨r, hr⟩ = B0 ⟨r, hr⟩ := by
        by_cases hl : r < pos; exact hblk_s.fixLeft ⟨r, hr⟩ hl; exact hblk_s.fixRight ⟨r, hr⟩ (by dsimp only; omega)
      have heq : rowSqQ Bf r hr = rowSqQ B0 r hr := by
        rw [rowSqQ_eq_sum, rowSqQ_eq_sum]; exact Finset.sum_congr rfl fun c _ => by rw [congrFun hfix c]
      rw [heq]; have := hrow0 r hr; unfold rowSqS at this; rwa [pow_zero, div_one] at this
  have hgs_f : ∀ l (hl : l < k), gsSqQ Bf l hl ≤ (2 : ℚ) ^ 213 := fun l hl => by
    by_cases hin : pos ≤ l ∧ l < pos + q
    · have h1 := step0_gsSq_le_rowSqQ hdet_fnz hl
      have h2 := step0_rowSq_le_of_rowMax (e := eRow) hk65 hl (fun c => by
        have h := hrm_f (l - pos) (by omega) c
        rwa [show (⟨pos + (l - pos), by omega⟩ : Fin k) = ⟨l, hl⟩ from Fin.ext (by dsimp only; omega)] at h)
      exact h1.trans (h2.trans (pow_le_pow_right₀ (by norm_num) (by omega : 2 * eRow + 7 ≤ 213)))
    · rw [step0_gsSq_eq_outside_block hdet0 hdet_fnz hblk_s (by omega) hl (by omega)]
      exact hgs0 l hl
  exact ⟨hblk_f, hgs_f, hrow_f, hB156_f⟩

theorem step0_chol_truncate {k i j sh2 : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {alpha : ℚ} {G : Nat → ℚ}
    (hij : i ≤ j) (hc : FPCholeskyInvTight B MU D j 384 sh2 alpha G) :
    FPCholeskyInvTight B MU D i 384 sh2 alpha G :=
  { hi := hij.trans hc.hi, hdet := hc.hdet, halpha_ge := hc.halpha_ge, halpha_le := hc.halpha_le
    hG_ge1 := hc.hG_ge1, hG_le := hc.hG_le, hG_big := hc.hG_big
    hlow0 := fun h => hc.hlow0 (lt_of_lt_of_le h hij)
    hD0_exact := fun h => hc.hD0_exact (lt_of_lt_of_le h hij)
    hmu := fun a b ha hb => hc.hmu a b (lt_of_lt_of_le ha hij) hb
    hlov := fun a ha => hc.hlov a (lt_of_lt_of_le ha hij)
    hD_err := fun a ha => hc.hD_err a (lt_of_lt_of_le ha hij)
    hMU_err := fun a b ha hb => hc.hMU_err a b (lt_of_lt_of_le ha hij) hb
    hMU0_err := fun a ha ha0 => hc.hMU0_err a (lt_of_lt_of_le ha hij) ha0 }

theorem step0_fpSweepDual16_tight {regions : MemoryRegions} {image : Image}
    {sb k a n eLast : Nat} {M : S8MidBases} {B_init : Fin k → Fin k → Int}
    {L_lo_sq : ℚ} {G : Nat → ℚ} {U : List (Option Nat)} {isRev : Bool} {s_ref : State}
    (hM : M.SlicesOk image) (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hn17 : 17 ≤ n) (hn28 : n ≤ 28) (han : a + n ≤ k)
    (heLast : eLast ≤ 155)
    (hGk_le : G k ≤ (2 : ℚ) ^ 73) (hG_const : ∀ r, a ≤ r → G r = G a)
    (hL_min : 0 < a → ∀ v, InBlockSpan B_init a (a + n) v → L_lo_sq ≤ gsSqProjQ B_init a (by omega) v)
    (hL_gap : 0 < a → gsSqQ B_init (a - 1) (by omega) * G (a - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G a)
    (hL_lb : 0 < a → (1 : ℚ) / (2 : ℚ) ^ 102 ≤ L_lo_sq)
    (hgs_last : ∀ B, (Matrix.of B).det ≠ 0 → SameRowBlock a n B_init B → gsSqQ B (a + n - 1) (by omega) ≤ (2 : ℚ) ^ eLast)
    (hgs_out : ∀ l (hl : l < k), (l < a ∨ a + n ≤ l) → gsSqQ B_init l hl ≤ (2 : ℚ) ^ (eLast + 12)) :
    CallStep regions image sb M.bSweepD16 384 CY_SWEEP_D16
      (uvec16Inv sb k a n han B_init G U isRev s_ref)
      (fun s => uvec16Inv sb k a n han B_init G
          ((List.range (n - 16)).foldl (fun acc j =>
            if isRev then stepPrimalOpt 16 LOG_H16_UB j acc
            else stepDualOpt 16 LOG_H16_UB (n - 16 - j) acc) U) isRev s_ref s ∧
        (∀ r (hr : r < n), ∀ c : Fin k, (stateToMat sb k B_init s ⟨a + r, by omega⟩ c).natAbs ≤ 2 ^ (13 + (eLast + 18) / 2)) ∧
        (∃ B_lll : Fin k → Fin k → Int,
          (Matrix.of B_lll).det ≠ 0 ∧ SameRowBlock a n B_init B_lll ∧
          (∀ r (hr : r + 1 < n), gsSqQ B_lll (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + r + 1) (by omega)) ∧
          gsSqQ (stateToMat sb k B_init s) a (by omega) = gsSqQ B_lll a (by omega)))
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (n - 16)) := by
  set cnt := n - 16
  let Uat : Nat → List (Option Nat) := fun j =>
    (List.range j).foldl (fun acc i =>
      if isRev then stepPrimalOpt 16 LOG_H16_UB i acc
      else stepDualOpt 16 LOG_H16_UB (cnt - i) acc) U
  let LoopInv : Nat → State → Prop := fun j s =>
    uvec16Inv sb k a n han B_init G (Uat j) isRev s_ref s ∧
    (0 < j → ∀ r (hr : r < n), ∀ c : Fin k, (stateToMat sb k B_init s ⟨a + r, by omega⟩ c).natAbs ≤ 2 ^ (13 + (eLast + 18) / 2)) ∧
    (j = cnt → ∃ B_lll : Fin k → Fin k → Int,
      (Matrix.of B_lll).det ≠ 0 ∧ SameRowBlock a n B_init B_lll ∧
      (∀ r (hr : r + 1 < n), gsSqQ B_lll (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + r + 1) (by omega)) ∧
      gsSqQ (stateToMat sb k B_init s) a (by omega) = gsSqQ B_lll a (by omega))
  have hLI_mem : ∀ j s1 s2, s1.mem = s2.mem → LoopInv j s1 → LoopInv j s2 := fun j s1 s2 hmem hL => by
    have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
      dsimp only [stateToMat]; split_ifs
      · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
      · rfl
    exact ⟨uvec16Inv_mem hmem hL.1, fun hj => by rw [hB]; exact hL.2.1 hj, fun hj => by rw [hB]; exact hL.2.2 hj⟩
  refine ⟨fun s1 s2 hmem hI => by
      have h := hLI_mem cnt s1 s2 hmem ⟨hI.1, fun _ => hI.2.1, fun _ => hI.2.2⟩
      exact ⟨h.1, h.2.1 (by omega), h.2.2 rfl⟩,
    fun s0 ret hret hpc hra ⟨hx10, hx11, hx12, hx13⟩ hI0 => ?_⟩
  have hstep : ∀ j < cnt,
      ∃ (Q1 : State → Prop) (c1 c2 : Nat),
        c1 + c2 + 20 ≤ 2 * 10 ^ 18 ∧
        CallStep regions image sb M.bLLL 320 c1 (LoopInv j) Q1
          (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
            s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + cnt + 16) ∧
            s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) ∧
        CallStep regions image sb M.bDualRaw 320 c2 Q1 (LoopInv (j + 1))
          (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
            s.getReg .x12 = BitVec.ofNat 64 (a + (cnt - j)) ∧ s.getReg .x13 = BitVec.ofNat 64 16) := by
    intro j hj
    refine ⟨uvec16LLLPost sb k a n eLast han B_init G (Uat j) isRev s_ref, 10 ^ 18, CY_U16_DUAL,
      by unfold CY_U16_DUAL; decide, ?_, ?_⟩
    · have hc := step0_uvec16_lll_step (U := Uat j) (isRev := isRev) (s_ref := s_ref) hM mem hk1 hk65 (by omega : 1 ≤ n) hn28 han heLast hGk_le hG_const
        hL_min hL_gap hL_lb hgs_last hgs_out (by decide : 72 ≤ 320)
      have hc' : CallStep regions image sb M.bLLL 320 (10 ^ 18)
          (uvec16Inv sb k a n han B_init G (Uat j) isRev s_ref) (uvec16LLLPost sb k a n eLast han B_init G (Uat j) isRev s_ref)
          (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
            s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + cnt + 16) ∧
            s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) := by
        simpa only [show a + cnt + 16 = a + n by omega] using hc
      exact ⟨hc'.q_mem, fun s rt hrt hpc' hra' hargs hLI => hc'.run s rt hrt hpc' hra' hargs hLI.1⟩
    · refine ⟨fun _ _ hmem hI => hLI_mem (j + 1) _ _ hmem hI,
        fun s1 ret1 hret1 hpc1 hra1 ⟨hx10', hx11', hx12', hx13'⟩ hQ1 => ?_⟩
      obtain ⟨⟨hblk1, hdet1_abs, hBm1, _, hrow1, hB156_1, hchol1_a, hU1, hdmu1⟩, hchol1, hgs1, hlb1, hlov1, hrm1, _⟩ := hQ1
      set B1 := stateToMat sb k B_init s1
      set pos := a + (cnt - j)
      have hpos16 : pos + 16 ≤ a + n := by omega
      have hG80 : G k ≤ (2 : ℚ) ^ 80 := hGk_le.trans (pow_le_pow_right₀ (by norm_num) (by decide : 73 ≤ 80))
      have hgs213 : ∀ l (hl : l < k), gsSqQ B1 l hl ≤ (2 : ℚ) ^ 213 := fun l hl =>
        (hgs1 l hl).trans (pow_le_pow_right₀ (by norm_num) (by omega : eLast + 12 ≤ 213))
      have hchol_sub := step0_chol_truncate (by omega : pos + 16 ≤ a + n) hchol1
      obtain ⟨h_ex, hex⟩ := exists_short_dual_blichfeldt (R := B1) (a := pos) (q := 16) (by decide) (by omega) hchol1.hdet
      let H16 : ℝ := Real.sqrt ((2 / Real.pi) * (Real.Gamma ((16 : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (16 : ℝ)))
      have hH16_pos : 0 < H16 := Real.sqrt_pos.mpr (by
        have hg : 0 < Real.Gamma ((16 : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by norm_num)
        have hpi : 0 < Real.pi := Real.pi_pos; positivity)
      have hH16_sq : H16 ^ 2 = (2 / Real.pi) * (Real.Gamma ((16 : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (16 : ℝ)) :=
        Real.sq_sqrt (by have hg : 0 < Real.Gamma ((16 : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by norm_num)
                         have hpi : 0 < Real.pi := Real.pi_pos; positivity)
      have hlov_pos : ∀ r (hr : r + 1 < 16), gsSqQ B1 (pos + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B1 (pos + r + 1) (by omega) := fun r hr => by
        have := hlov1 (cnt - j + r) (by omega)
        simpa only [show a + (cnt - j + r) = pos + r by omega, show pos + r + 1 = a + (cnt - j + r) + 1 by omega] using this
      have hrat_last : ∀ l (hl : l < 16), gsSqQ B1 (pos + l) (by omega) ≤ (if (16 : Nat) ≤ 16 then 101 else 1000 : ℚ) * gsSqQ B1 (pos + (16 - 1)) (by omega) := fun l hl => by
        simp only [le_rfl, ↓reduceIte]
        have hs := step0_siegel_ratio_le (B := B1) (a := pos) (b := pos + 16) (by omega) (fun i hi hai => by
          have := hlov_pos (i - pos) (by omega)
          simpa only [show pos + (i - pos) = i by omega, show i + 1 = pos + (i - pos) + 1 by omega] using this)
          (u := pos + l) (v := pos + 15) (by omega) (by omega) (by omega)
        exact hs.trans (mul_le_mul_of_nonneg_right
          ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : pos + 15 - (pos + l) ≤ 15)).trans step0_siegel_pow_15_le)
          (bStar_props B1 hchol1.hdet (pos + 15) (by omega)).2.1.le)
      have hrat_all : ∀ l r (hl : l ≤ r) (hr : r < 16), gsSqQ B1 (pos + l) (by omega) ≤ (2 : ℚ) ^ 50 * gsSqQ B1 (pos + r) (by omega) := fun l r hl hr => by
        have hs := step0_siegel_ratio_le (B := B1) (a := pos) (b := pos + 16) (by omega) (fun i hi hai => by
          have := hlov_pos (i - pos) (by omega)
          simpa only [show pos + (i - pos) = i by omega, show i + 1 = pos + (i - pos) + 1 by omega] using this)
          (u := pos + l) (v := pos + r) (by omega) (by omega) (by omega)
        exact hs.trans (mul_le_mul_of_nonneg_right
          ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : pos + r - (pos + l) ≤ 15)).trans (step0_siegel_pow_15_le.trans (by norm_num)))
          (bStar_props B1 hchol1.hdet (pos + r) (by omega)).2.1.le)
      obtain ⟨sf, Bf, rf, hpcf, hmf, hcsf, hblk_s, _, hdet_sf_abs, hrm_sf, hBm_sf, hbstep, _⟩ :=
        step0_dualSvpRaw_tight hM.hDualRaw hM.hS (by have := hM.hbDualRaw; omega) mem hk1 hk65
          (by omega : pos + 16 ≤ k) (by decide : 2 ≤ 16) (by decide : 16 ≤ 28) (by omega : (eLast + 18) / 2 ≤ 156)
          hchol_sub hG80 hgs213
          (fun r hr => by simpa only [pos, Nat.add_assoc] using hlb1 (cnt - j + r) (by omega))
          hrat_last hrat_all
          (fun t ht c => by simpa only [pos, Nat.add_assoc] using hrm1 (cnt - j + t) (by omega) c)
          step0_aBound16_lt_10100
          (step0_rtop_lll16_dual_wide (by decide : 2 ≤ 16) le_rfl (by omega) hk65 hchol_sub hG80 hgs213
            (fun r hr => by simpa only [pos, Nat.add_assoc] using hlb1 (cnt - j + r) (by omega)) hlov_pos)
          hH16_pos ⟨h_ex, hex.1, by rw [hH16_sq]; exact hex.2⟩
          (fun j' _ => rfl) (fun _ _ _ _ => rfl) hBm1 hret1 hpc1 hra1 hx10' hx11' hx12' hx13'
      have hBf_eq : stateToMat sb k B_init sf = Bf := funext fun r => funext fun c => by
        dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm_sf r.val r.isLt c.val c.isLt
      have hrm_sf_e : ∀ t (ht : t < 16), ∀ c : Fin k, (Bf ⟨pos + t, by omega⟩ c).natAbs ≤ 2 ^ (13 + (eLast + 18) / 2) := fun t ht c => by
        simpa only [le_rfl, ↓reduceIte] using hrm_sf t ht c
      have hrm_all : ∀ r (hr : r < n), ∀ c : Fin k, (Bf ⟨a + r, by omega⟩ c).natAbs ≤ 2 ^ (13 + (eLast + 18) / 2) := fun r hr c => by
        by_cases hin : pos ≤ a + r ∧ a + r < pos + 16
        · have h := hrm_sf_e (a + r - pos) (by omega) c
          rwa [show (⟨pos + (a + r - pos), by omega⟩ : Fin k) = ⟨a + r, by omega⟩ from Fin.ext (by dsimp only; omega)] at h
        · have hfx : Bf ⟨a + r, by omega⟩ = B1 ⟨a + r, by omega⟩ := by
            rcases (by omega : a + r < pos ∨ pos + 16 ≤ a + r) with h | h
            · exact hblk_s.fixLeft ⟨a + r, by omega⟩ h
            · exact hblk_s.fixRight ⟨a + r, by omega⟩ h
          rw [congrFun hfx c]; exact (hrm1 r hr c).trans (Nat.pow_le_pow_right (by decide) (by omega))
      obtain ⟨hblk_f, hgs_f, hrow_f, hB156_f⟩ :=
        step0_raw_post_inv_bounds hk65 han (by omega) hpos16 (by omega : 13 + (eLast + 18) / 2 ≤ 103)
          hchol1.hdet hdet_sf_abs hblk1 hblk_s hrm_sf_e hrow1 hB156_1 hgs213
      have hdet_fnz : (Matrix.of Bf).det ≠ 0 := fun hz => by
        rw [hz, abs_zero] at hdet_sf_abs; exact hchol1.hdet (abs_eq_zero.mp hdet_sf_abs.symm)
      have hdev_a := step0_dev_congr_block hchol1.hdet hdet_fnz hblk_s (by omega) (by omega : a ≤ k) (Or.inl (by omega))
      have hdev_an := step0_dev_congr_block hchol1.hdet hdet_fnz hblk_s (by omega) (by omega : a + n ≤ k) (Or.inr (by omega))
      have hU_next : UVecOptValid n (if isRev then subHalfDevRev Bf a n else subHalfDev Bf a n) (Uat (j + 1)) := by
        have hUeq : Uat (j + 1) = if isRev then stepPrimalOpt 16 LOG_H16_UB j (Uat j)
            else stepDualOpt 16 LOG_H16_UB (cnt - j) (Uat j) := by
          dsimp only [Uat]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hUeq]
        cases isRev
        · simp only [Bool.false_eq_true, ↓reduceIte] at hU1 ⊢
          exact uvecOptValid_sub_dual (by decide : 2 ≤ 16) (by omega : (cnt - j) + 16 ≤ n) han
            hchol1.hdet hdet_fnz step0_log_h16_eff_le hdev_a hdev_an hU1 hbstep
        · simp only [↓reduceIte] at hU1 ⊢
          have heq_j : n - ((cnt - j) + 16) = j := by omega
          simpa only [heq_j] using uvecOptValid_subRev_of_dual (by decide : 2 ≤ 16) (by omega : (cnt - j) + 16 ≤ n) han
            hchol1.hdet hdet_fnz step0_log_h16_eff_le hdev_a hdev_an hU1 hbstep
      have hdmu_s : DMUPrefixEq sb a s1 sf :=
        dmuPrefixEq_mono (by omega : a ≤ pos) (dmuPrefixEq_of_svpRawMod (by have := mem.hsb_lt; omega) hk65 (by omega) hmf)
      have hchol_a : FPCholeskyInvTight Bf (fun i j' => getS sf (muTriAddr sb i j') 7)
          (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
        step0_chol_prefix_congr hchol1_a hdet_fnz
          (fun i hi hia => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega)) hdmu_s.1 hdmu_s.2
      have hlast_lll : j + 1 = cnt → ∃ B_lll : Fin k → Fin k → Int,
          (Matrix.of B_lll).det ≠ 0 ∧ SameRowBlock a n B_init B_lll ∧
          (∀ r (hr : r + 1 < n), gsSqQ B_lll (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + r + 1) (by omega)) ∧
          gsSqQ Bf a (by omega) = gsSqQ B_lll a (by omega) := fun hjc =>
        ⟨B1, hchol1.hdet, hblk1, hlov1,
          step0_gsSq_congr_prefix hchol1.hdet hdet_fnz (by omega) fun i hi hir => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only [pos]; omega)⟩
      refine ⟨sf, rf.mono (step0_cyU16Dual_le hk65 (by decide) le_rfl) (step0_cyU16Dual_le hk65 (by decide) le_rfl),
        hpcf, fun ad had hn' => hmf.rdW_eq had (fun hm' => hn' (step0_svpRawMod_imp_s8WorkMod hk65 (by omega) (by decide) hm')),
        hcsf, ?_⟩
      dsimp only [LoopInv, uvec16Inv]; rw [hBf_eq]
      exact ⟨⟨hblk_f, hdet_sf_abs.trans hdet1_abs, hBm_sf, hgs_f, hrow_f, hB156_f, hchol_a, hU_next, dmuPrefixEq_trans hdmu1 hdmu_s⟩,
        fun _ => hrm_all, hlast_lll⟩
  obtain ⟨sf, rf, hpcf, hmf, hcsf, hInvf⟩ :=
    fpSweepDual16_spec (Inv := LoopInv)
      hM.hSweepD16 hM (by have := hM.hbSweepD16; omega) mem (by omega : a + cnt + 16 ≤ 65) hret
      hLI_mem
      (fun s1 hme => ⟨uvec16Inv_of_stk_memExcept mem.hsb_lt hk65 (by decide : 376 ≤ 504) hme hI0, fun h => by omega, fun h => by omega⟩)
      hstep hpc hra hx10 hx11 hx12 hx13
  have hcy : cnt * (2 * 10 ^ 18) + 50 ≤ CY_SWEEP_D16 := by
    have : cnt ≤ 12 := by omega
    unfold CY_SWEEP_D16; omega
  exact ⟨sf, rf.mono hcy hcy, hpcf,
    fun ad had hn' => hmf.rdW_eq had (fun hm' => hn' (step0_s8WorkMod_mono (by decide : 376 ≤ 384) hm')),
    hcsf, hInvf.1, hInvf.2.1 (by omega), hInvf.2.2 rfl⟩

theorem step0_fpSweepPrimal16_tight {regions : MemoryRegions} {image : Image}
    {sb k a n eLast : Nat} {M : S8MidBases} {B_init : Fin k → Fin k → Int}
    {L_lo_sq : ℚ} {G : Nat → ℚ} {U : List (Option Nat)} {isRev : Bool} {s_ref : State}
    (hM : M.SlicesOk image) (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hn17 : 17 ≤ n) (hn28 : n ≤ 28) (han : a + n ≤ k)
    (heLast : eLast ≤ 155)
    (hGk_le : G k ≤ (2 : ℚ) ^ 73) (hG_const : ∀ r, a ≤ r → G r = G a)
    (hL_min : 0 < a → ∀ v, InBlockSpan B_init a (a + n) v → L_lo_sq ≤ gsSqProjQ B_init a (by omega) v)
    (hL_gap : 0 < a → gsSqQ B_init (a - 1) (by omega) * G (a - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G a)
    (hL_lb : 0 < a → (1 : ℚ) / (2 : ℚ) ^ 102 ≤ L_lo_sq)
    (hgs_last : ∀ B, (Matrix.of B).det ≠ 0 → SameRowBlock a n B_init B → gsSqQ B (a + n - 1) (by omega) ≤ (2 : ℚ) ^ eLast)
    (hgs_out : ∀ l (hl : l < k), (l < a ∨ a + n ≤ l) → gsSqQ B_init l hl ≤ (2 : ℚ) ^ (eLast + 12)) :
    CallStep regions image sb M.bSweepP16 384 CY_SWEEP_P16
      (uvec16Inv sb k a n han B_init G U isRev s_ref)
      (uvec16Inv sb k a n han B_init G
        ((List.range (n - 16)).foldl (fun acc j =>
          if isRev then stepDualOpt 16 LOG_H16_UB (n - 16 - j) acc
          else stepPrimalOpt 16 LOG_H16_UB j acc) U) isRev s_ref)
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (n - 16)) := by
  set cnt := n - 16
  let Uat : Nat → List (Option Nat) := fun j =>
    (List.range j).foldl (fun acc i =>
      if isRev then stepDualOpt 16 LOG_H16_UB (cnt - i) acc
      else stepPrimalOpt 16 LOG_H16_UB i acc) U
  refine ⟨fun _ _ hmem hI => uvec16Inv_mem hmem hI,
    fun s0 ret hret hpc hra ⟨hx10, hx11, hx12, hx13⟩ hI0 => ?_⟩
  have hstep : ∀ j < cnt,
      ∃ (Q1 Q2 : State → Prop) (c1 c2 c3 : Nat),
        c1 + c2 + c3 + 25 ≤ 3 * 10 ^ 18 ∧
        CallStep regions image sb M.bLLL 320 c1 (fun s => uvec16Inv sb k a n han B_init G (Uat j) isRev s_ref s) Q1
          (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
            s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + cnt + 16) ∧
            s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) ∧
        CallStep regions image sb M.bPrimRaw 320 c2 Q1 Q2
          (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
            s.getReg .x12 = BitVec.ofNat 64 (a + j) ∧ s.getReg .x13 = BitVec.ofNat 64 16) ∧
        CallStep regions image sb M.bSizeRedRng 320 c3 Q2 (fun s => uvec16Inv sb k a n han B_init G (Uat (j + 1)) isRev s_ref s)
          (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
            s.getReg .x12 = BitVec.ofNat 64 (a + j) ∧ s.getReg .x13 = BitVec.ofNat 64 (a + j + 1)) := by
    intro j hj
    let Q2 : State → Prop := fun s =>
      let B := stateToMat sb k B_init s
      uvec16Inv sb k a n han B_init G (Uat (j + 1)) isRev s_ref s ∧
      FPCholeskyInvTight B (fun i j' => getS s (muTriAddr sb i j') 7)
        (fun i => getS s (dEntryAddr sb i) 14) (a + j) 384 0 (136 / 100)
        (fun r => if r < a + j then G r else 128 * G a) ∧
      (∀ r (hr : r + 1 < a + j + 1), gsSqS B r (by omega) 0 * (if r < a + j then G r else 128 * G a) ≤
        (136 / 100 : ℚ) * gsSqS B (r + 1) (by omega) 0 * (if r + 1 < a + j then G (r + 1) else 128 * G a))
    have hQ2_mem : ∀ s1 s2, s1.mem = s2.mem → Q2 s1 → Q2 s2 := fun s1 s2 hmem hq => by
      dsimp only [Q2] at hq ⊢
      have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := by
        funext r c; dsimp only [stateToMat]; split_ifs
        · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
        · rfl
      have hM' : (fun i j' => getS s2 (muTriAddr sb i j') 7) = fun i j' => getS s1 (muTriAddr sb i j') 7 :=
        funext fun i => funext fun j' => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
      have hD' : (fun i => getS s2 (dEntryAddr sb i) 14) = fun i => getS s1 (dEntryAddr sb i) 14 :=
        funext fun i => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
      refine ⟨uvec16Inv_mem hmem hq.1, ?_, ?_⟩
      · rw [hB, hM', hD']; exact hq.2.1
      · rw [hB]; exact hq.2.2
    refine ⟨uvec16LLLPost sb k a n eLast han B_init G (Uat j) isRev s_ref, Q2, 10 ^ 18, CY_U16_PRIM, 10 ^ 18,
      by unfold CY_U16_PRIM; decide, ?_, ?_, ?_⟩
    · have hc := step0_uvec16_lll_step (U := Uat j) (isRev := isRev) (s_ref := s_ref) hM mem hk1 hk65 (by omega : 1 ≤ n) hn28 han heLast hGk_le hG_const
        hL_min hL_gap hL_lb hgs_last hgs_out (by decide : 72 ≤ 320)
      simpa only [show a + cnt + 16 = a + n by omega] using hc
    · refine ⟨hQ2_mem, fun s1 ret1 hret1 hpc1 hra1 ⟨hx10', hx11', hx12', hx13'⟩ hQ1 => ?_⟩
      obtain ⟨⟨hblk1, hdet1_abs, hBm1, _, hrow1, hB156_1, hchol1_a, hU1, hdmu1⟩, hchol1, hgs1, hlb1, hlov1, hrm1, _⟩ := hQ1
      set B1 := stateToMat sb k B_init s1
      set pos := a + j
      have hpos16 : pos + 16 ≤ a + n := by omega
      have hG80 : G k ≤ (2 : ℚ) ^ 80 := hGk_le.trans (pow_le_pow_right₀ (by norm_num) (by decide : 73 ≤ 80))
      have hgs213 : ∀ l (hl : l < k), gsSqQ B1 l hl ≤ (2 : ℚ) ^ 213 := fun l hl =>
        (hgs1 l hl).trans (pow_le_pow_right₀ (by norm_num) (by omega : eLast + 12 ≤ 213))
      have hchol_sub := step0_chol_truncate (by omega : pos + 16 ≤ a + n) hchol1
      obtain ⟨y_ex, hy_nz, hy_le1, hy_le2⟩ := exists_short_primal_blichfeldt (R := B1) (a := pos) (q := 16) (by decide) (by omega) hchol1.hdet
      let H16 : ℝ := Real.sqrt ((2 / Real.pi) * (Real.Gamma ((16 : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (16 : ℝ)))
      have hH16_pos : 0 < H16 := Real.sqrt_pos.mpr (by
        have hg : 0 < Real.Gamma ((16 : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by norm_num)
        have hpi : 0 < Real.pi := Real.pi_pos; positivity)
      have hH16_sq : H16 ^ 2 = (2 / Real.pi) * (Real.Gamma ((16 : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (16 : ℝ)) :=
        Real.sq_sqrt (by have hg : 0 < Real.Gamma ((16 : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by norm_num)
                         have hpi : 0 < Real.pi := Real.pi_pos; positivity)
      have hlov_pos : ∀ r (hr : r + 1 < 16), gsSqQ B1 (pos + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B1 (pos + r + 1) (by omega) := fun r hr => by
        have := hlov1 (j + r) (by omega)
        simpa only [show a + (j + r) = pos + r by omega, show pos + r + 1 = a + (j + r) + 1 by omega] using this
      have hrat0 : ∀ r (hr : r < 16), gsSqQ B1 pos (by omega) ≤ (2 : ℚ) ^ 13 * gsSqQ B1 (pos + r) (by omega) := fun r hr => by
        have hs := step0_siegel_ratio_le (B := B1) (a := pos) (b := pos + 16) (by omega) (fun i hi hai => by
          have := hlov_pos (i - pos) (by omega)
          simpa only [show pos + (i - pos) = i by omega, show i + 1 = pos + (i - pos) + 1 by omega] using this)
          (u := pos) (v := pos + r) le_rfl (by omega) (by omega)
        exact hs.trans (mul_le_mul_of_nonneg_right
          ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : pos + r - pos ≤ 15)).trans (step0_siegel_pow_15_le.trans (by norm_num)))
          (bStar_props B1 hchol1.hdet (pos + r) (by omega)).2.1.le)
      have hrat_all : ∀ l r (hl : l ≤ r) (hr : r < 16), gsSqQ B1 (pos + l) (by omega) ≤ (2 : ℚ) ^ 50 * gsSqQ B1 (pos + r) (by omega) := fun l r hl hr => by
        have hs := step0_siegel_ratio_le (B := B1) (a := pos) (b := pos + 16) (by omega) (fun i hi hai => by
          have := hlov_pos (i - pos) (by omega)
          simpa only [show pos + (i - pos) = i by omega, show i + 1 = pos + (i - pos) + 1 by omega] using this)
          (u := pos + l) (v := pos + r) (by omega) (by omega) (by omega)
        exact hs.trans (mul_le_mul_of_nonneg_right
          ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : pos + r - (pos + l) ≤ 15)).trans (step0_siegel_pow_15_le.trans (by norm_num)))
          (bStar_props B1 hchol1.hdet (pos + r) (by omega)).2.1.le)
      obtain ⟨sf, Bf, rf, hpcf, hmf, hcsf, hblk_s, _, hdet_sf_abs, hrm_sf, hBm_sf, hbstep, _⟩ :=
        step0_primalSvpRaw_tight hM.hPrimRaw hM.hS (by have := hM.hbPrimRaw; omega) mem hk1 hk65
          (by omega : pos + 16 ≤ k) (by decide : 2 ≤ 16) (by decide : 16 ≤ 28) (by omega : (eLast + 18) / 2 ≤ 156)
          hchol_sub hG80 hgs213
          (fun r hr => by simpa only [pos, Nat.add_assoc] using hlb1 (j + r) (by omega))
          hrat0 hrat_all
          (fun t ht c => by simpa only [pos, Nat.add_assoc] using hrm1 (j + t) (by omega) c)
          step0_aBound16_lt_10100
          (step0_rtop_lll16_primal_wide (by decide : 1 ≤ 16) le_rfl (by omega) hk65 hchol_sub hG80 hgs213
            (fun r hr => by simpa only [pos, Nat.add_assoc] using hlb1 (j + r) (by omega)) hlov_pos)
          hH16_pos ⟨y_ex, hy_nz, hy_le1, by rw [hH16_sq]; exact hy_le2⟩
          (fun j' _ => rfl) (fun _ _ _ _ => rfl) hBm1 hret1 hpc1 hra1 hx10' hx11' hx12' hx13'
      have hBf_eq : stateToMat sb k B_init sf = Bf := funext fun r => funext fun c => by
        dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm_sf r.val r.isLt c.val c.isLt
      have hrm_sf_e : ∀ t (ht : t < 16), ∀ c : Fin k, (Bf ⟨pos + t, by omega⟩ c).natAbs ≤ 2 ^ (14 + (eLast + 18) / 2) := fun t ht c => by
        simpa only [le_rfl, ↓reduceIte] using hrm_sf t ht c
      obtain ⟨hblk_f, hgs_f, hrow_f, hB156_f⟩ :=
        step0_raw_post_inv_bounds hk65 han (by omega) hpos16 (by omega : 14 + (eLast + 18) / 2 ≤ 103)
          hchol1.hdet hdet_sf_abs hblk1 hblk_s hrm_sf_e hrow1 hB156_1 hgs213
      have hdet_fnz : (Matrix.of Bf).det ≠ 0 := fun hz => by
        rw [hz, abs_zero] at hdet_sf_abs; exact hchol1.hdet (abs_eq_zero.mp hdet_sf_abs.symm)
      have hdev_a := step0_dev_congr_block hchol1.hdet hdet_fnz hblk_s (by omega) (by omega : a ≤ k) (Or.inl (by omega))
      have hdev_an := step0_dev_congr_block hchol1.hdet hdet_fnz hblk_s (by omega) (by omega : a + n ≤ k) (Or.inr (by omega))
      have hU_next : UVecOptValid n (if isRev then subHalfDevRev Bf a n else subHalfDev Bf a n) (Uat (j + 1)) := by
        have hUeq : Uat (j + 1) = if isRev then stepDualOpt 16 LOG_H16_UB (cnt - j) (Uat j)
            else stepPrimalOpt 16 LOG_H16_UB j (Uat j) := by
          dsimp only [Uat]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hUeq]
        cases isRev
        · simp only [Bool.false_eq_true, ↓reduceIte] at hU1 ⊢
          exact uvecOptValid_sub_primal (by decide : 2 ≤ 16) (by omega : j + 16 ≤ n) han
            hchol1.hdet hdet_fnz step0_log_h16_eff_le hdev_a hdev_an hU1 hbstep
        · simp only [↓reduceIte] at hU1 ⊢
          have heq_j : n - (j + 16) = cnt - j := by omega
          simpa only [heq_j] using uvecOptValid_subRev_of_primal (by decide : 2 ≤ 16) (by omega : j + 16 ≤ n) han
            hchol1.hdet hdet_fnz step0_log_h16_eff_le hdev_a hdev_an hU1 hbstep
      have hdmu_pos : DMUPrefixEq sb pos s1 sf :=
        dmuPrefixEq_of_svpRawMod (by have := mem.hsb_lt; omega) hk65 (by omega) hmf
      have hD_pres := hdmu_pos.1
      have hMU_pres := hdmu_pos.2
      let G_sr : Nat → ℚ := fun r => if r < pos then G r else 128 * G a
      have hG_sr_le : ∀ r, r ≤ k → G_sr r ≤ G_sr k := fun r hr => by
        dsimp only [G_sr]; split_ifs with h1 h2
        · omega
        · exact (hchol1.hG_le r hr).trans (by rw [hG_const k (by omega)]; linarith only [hchol1.hG_ge1 a])
        · omega
        · exact le_rfl
      have hG_sr_k : G_sr k ≤ (2 : ℚ) ^ 80 := by
        dsimp only [G_sr]; rw [ite_eq_right (by omega : ¬k < pos), (hG_const k (by omega)).symm]
        calc (128 : ℚ) * G k ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 73 := mul_le_mul (by norm_num) hGk_le (by linarith only [hchol1.hG_ge1 k]) (by norm_num)
          _ = (2 : ℚ) ^ 80 := by rw [← pow_add]
      have hchol_pos : FPCholeskyInvTight Bf (fun i j' => getS sf (muTriAddr sb i j') 7)
          (fun i => getS sf (dEntryAddr sb i) 14) pos 384 0 (136 / 100) G_sr :=
        fpCholeskyInvTight_mono_G
          (step0_chol_prefix_congr (step0_chol_truncate (by omega) hchol1)
            hdet_fnz (fun i hi hia => hblk_s.fixLeft ⟨i, hi⟩ hia) hD_pres hMU_pres)
          (fun t ht => by dsimp only [G_sr]; rw [ite_eq_left ht])
          (fun t => by
            dsimp only [G_sr]; split_ifs with ht
            · exact le_rfl
            · rw [hG_const t (by omega)]; linarith only [hchol1.hG_ge1 a])
          hG_sr_le (fpCholeskyInvTight_hG_big_80 hk65 hG_sr_k)
      have hchol_a : FPCholeskyInvTight Bf (fun i j' => getS sf (muTriAddr sb i j') 7)
          (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
        step0_chol_prefix_congr hchol1_a hdet_fnz
          (fun i hi hia => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega))
          (fun i hi => hD_pres i (by omega)) (fun i hi j' hj' => hMU_pres i (by omega) j' hj')
      have hgs_drop : gsSqQ B1 pos (by omega) ≤ (128 : ℚ) * gsSqQ Bf pos (by omega) :=
        step0_gsSq_ge_of_sameRowBlock_siegel16 hchol1.hdet hdet_fnz (by omega) (by decide) le_rfl hblk_s hlov_pos
      have hlov_sr : ∀ r (hr : r + 1 < pos + 1), gsSqS Bf r (by omega) 0 * G_sr r ≤
          (136 / 100 : ℚ) * gsSqS Bf (r + 1) (by omega) 0 * G_sr (r + 1) := fun r hr => by
        simp only [gsSqS_zero]
        by_cases hlt : r + 1 < pos
        · dsimp only [G_sr]; rw [ite_eq_left (by omega), ite_eq_left hlt]
          rw [step0_gsSq_congr_prefix hchol1.hdet hdet_fnz (by omega) fun i hi hir => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega),
              step0_gsSq_congr_prefix hchol1.hdet hdet_fnz (by omega) fun i hi hir => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega)]
          have h := hchol1.hlov r (by omega); simp only [gsSqS_zero] at h; exact h
        · have heq : r + 1 = pos := by omega
          have hpre : gsSqQ Bf r (by omega) = gsSqQ B1 r (by omega) :=
            step0_gsSq_congr_prefix hchol1.hdet hdet_fnz (by omega) fun i hi hir => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega)
          dsimp only [G_sr]; rw [ite_eq_left (by omega), hpre]
          have hpos_eq : gsSqQ Bf (r + 1) (by omega) = gsSqQ Bf pos (by omega) := by congr 1
          rw [hpos_eq, show (if r + 1 < pos then G (r + 1) else 128 * G a) = 128 * G a from ite_eq_right (by omega)]
          have hpos_eq1 : gsSqQ B1 (r + 1) (by omega) = gsSqQ B1 pos (by omega) := by congr 1
          have h := hchol1.hlov r (by omega); simp only [gsSqS_zero] at h
          rw [hpos_eq1, show G (r + 1) = G pos by congr 1, hG_const pos (by omega)] at h
          have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgs_drop (by linarith only [hchol1.hG_ge1 a] : (0 : ℚ) ≤ G a)) (by norm_num : (0 : ℚ) ≤ 136 / 100)
          linarith only [h, h2]
      refine ⟨sf, rf.mono (step0_cyU16Prim_le hk65 (by decide) le_rfl) (step0_cyU16Prim_le hk65 (by decide) le_rfl),
        hpcf, fun ad had hn' => hmf.rdW_eq had (fun hm' => hn' (step0_svpRawMod_imp_s8WorkMod hk65 (by omega) (by decide) hm')),
        hcsf, ?_⟩
      dsimp only [Q2, uvec16Inv]; rw [hBf_eq]
      exact ⟨⟨hblk_f, hdet_sf_abs.trans hdet1_abs, hBm_sf, hgs_f, hrow_f, hB156_f, hchol_a, hU_next,
        dmuPrefixEq_trans hdmu1 (dmuPrefixEq_mono (by omega : a ≤ pos) hdmu_pos)⟩, hchol_pos, hlov_sr⟩
    · refine ⟨fun _ _ hmem hI => uvec16Inv_mem hmem hI,
        fun s2 ret2 hret2 hpc2 hra2 ⟨hx10', hx11', hx12', hx13'⟩ hQ2 => ?_⟩
      obtain ⟨⟨hblk2, hdet2_abs, hBm2, hgs2, hrow2, hB156_2, hchol2_a, hU2, hdmu2⟩, hchol2_pos, hlov_sr⟩ := hQ2
      set B2 := stateToMat sb k B_init s2
      set pos := a + j
      let G_sr : Nat → ℚ := fun r => if r < pos then G r else 128 * G a
      have hG_sr_k : G_sr k ≤ (2 : ℚ) ^ 80 := by
        dsimp only [G_sr]; rw [ite_eq_right (by omega : ¬k < pos), (hG_const k (by omega)).symm]
        calc (128 : ℚ) * G k ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 73 := mul_le_mul (by norm_num) hGk_le (by linarith only [hchol2_a.hG_ge1 k]) (by norm_num)
          _ = (2 : ℚ) ^ 80 := by rw [← pow_add]
      have hInv_sr : SizeRedRngInvS8 sb k k pos (pos + 1) (by omega) le_rfl B2 G_sr pos s2 := by
        have hB2_eq : stateToMat sb k B2 s2 = B2 := funext fun r => funext fun c => by
          dsimp only [stateToMat, B2]; rw [ite_eq_left r.isLt, ite_eq_left r.isLt]
        dsimp only [SizeRedRngInvS8]; rw [hB2_eq]
        refine ⟨le_rfl, by omega, sameRowLat_refl B2, rfl, fun _ _ _ => rfl, hBm2, hgs2,
          fun r _ hr => hrow2 r hr, fun r _ hr => hB156_2 r hr, ?_, hlov_sr,
          fun r hr _ => ⟨fun j => if j = ⟨r, hr⟩ then 1 else 0,
            fun j hj => ite_eq_right (fun h => by subst h; dsimp only at hj; omega),
            fun col => by
              rw [Finset.sum_eq_single ⟨r, hr⟩]
              · simp only [↓reduceIte, one_mul]
              · intro j _ hne; dsimp only; rw [ite_eq_right hne, zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h⟩,
          hchol2_pos⟩
        intro _
        rw [gsSqS_zero]
        have h0 := step0_gsSq_ge_one_zero hchol2_a.hdet hk1
        have hg0 : (1 : ℚ) ≤ G_sr 0 := by
          dsimp only [G_sr]; split_ifs
          · exact hchol2_a.hG_ge1 0
          · linarith only [hchol2_a.hG_ge1 a]
        nlinarith only [h0, hg0]
      obtain ⟨sf, rf, hpcf, hmf, hcsf, hInv_sf⟩ :=
        step0_fpSizeRedRng_s8 hM.hSizeRedRng hM.hL (by have := hM.hbSizeRedR; omega) mem hk1 hk65
          (by omega : pos ≤ pos + 1) (by omega : pos + 1 ≤ k) le_rfl hG_sr_k hInv_sr hret2 hpc2 hra2 hx10' hx11' hx12' hx13'
      set Bf := stateToMat sb k B_init sf
      have hBf_eq : stateToMat sb k B2 sf = Bf := funext fun r => funext fun c => by
        dsimp only [stateToMat, Bf, B2]; rw [ite_eq_left r.isLt, ite_eq_left r.isLt]
      dsimp only [SizeRedRngInvS8] at hInv_sf
      rw [hBf_eq] at hInv_sf
      obtain ⟨_, _, hlat_sf, hdet_sf_eq, hfix_sf, hBm_sf, hgs_sf, hrow_sf, hB156_sf, _, _, hspan_sf, hchol_sf⟩ := hInv_sf
      have hblk_sr : SameRowBlock pos 1 B2 Bf :=
        ⟨⟨hlat_sf.2, hlat_sf.1⟩, fun i hi => hfix_sf i.val i.isLt (Or.inl hi),
         fun i hi => hfix_sf i.val i.isLt (Or.inr hi), fun i hi1 hi2 => by
           obtain ⟨c, hc0, hc⟩ := hspan_sf i.val i.isLt hi2
           exact ⟨c, fun j hj => hc0 j (by omega), hc⟩⟩
      have hblk_f : SameRowBlock a n B_init Bf :=
        step0_sameRowBlock_trans hblk2 (step0_sameRowBlock_of_sub (by omega) (by omega) hblk_sr)
      have hdet_f_abs : |(Matrix.of Bf).det| = |(Matrix.of B_init).det| := by rw [hdet_sf_eq]; exact hdet2_abs
      have hdmu_sr : DMUPrefixEq sb a s2 sf :=
        dmuPrefixEq_mono (by omega : a ≤ pos) (dmuPrefixEq_of_srRngMod (by have := mem.hsb_lt; omega) hk65 (by omega) (by omega) hmf)
      have hchol_a : FPCholeskyInvTight Bf (fun i j' => getS sf (muTriAddr sb i j') 7)
          (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
        step0_chol_prefix_congr hchol2_a hchol_sf.hdet
          (fun i hi hia => hfix_sf i hi (Or.inl (by omega))) hdmu_sr.1 hdmu_sr.2
      have hU_f : UVecOptValid n (if isRev then subHalfDevRev Bf a n else subHalfDev Bf a n) (Uat (j + 1)) := by
        have hgs_eq : ∀ r ≤ n, bD (gramMat Bf) (a + r) = bD (gramMat B2) (a + r) := fun r hr => by
          by_cases hle : a + r ≤ pos
          · unfold bD; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
            congr 2; ext i1 i2; unfold gramMat; rw [Matrix.of_apply, Matrix.of_apply]
            exact Finset.sum_congr rfl fun r' _ => by
              rw [congrFun (hfix_sf i1.val (by omega) (Or.inl (by omega))) r',
                  congrFun (hfix_sf i2.val (by omega) (Or.inl (by omega))) r']
          · have hsub := step0_sameRowBlock_of_sub (a1 := 0) (q1 := a + r) (Nat.zero_le pos) (by omega) hblk_sr
            simpa only [Nat.zero_add] using (step0_bD_congr_block hchol2_a.hdet hchol_sf.hdet hsub (by omega)).2
        have hsd_eq : ∀ m ≤ n, subHalfDev Bf a n m = subHalfDev B2 a n m := fun m hm => by
          have hbd_eq : ∀ t ≤ a + n, bD (gramMat Bf) t = bD (gramMat B2) t := fun t ht => by
            by_cases h1 : t ≤ pos
            · unfold bD; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
              congr 2; ext i1 i2; unfold gramMat; rw [Matrix.of_apply, Matrix.of_apply]
              exact Finset.sum_congr rfl fun r' _ => by
                rw [congrFun (hfix_sf i1.val (by omega) (Or.inl (by omega))) r',
                    congrFun (hfix_sf i2.val (by omega) (Or.inl (by omega))) r']
            · have hsub := step0_sameRowBlock_of_sub (a1 := 0) (q1 := t) (Nat.zero_le pos) (by omega) hblk_sr
              simpa only [Nat.zero_add] using (step0_bD_congr_block hchol2_a.hdet hchol_sf.hdet hsub (by omega)).2
          have hsd := subHalfDev_le_of_bD_le (by omega) han hchol2_a.hdet hchol_sf.hdet
            (hgs_eq 0 (Nat.zero_le _)) (hgs_eq n le_rfl)
            (fun t ht => (hbd_eq t (by omega)).le)
          have hsd2 := subHalfDev_le_of_bD_le (by omega) han hchol_sf.hdet hchol2_a.hdet
            (hgs_eq 0 (Nat.zero_le _)).symm (hgs_eq n le_rfl).symm
            (fun t ht => (hbd_eq t (by omega)).symm.le)
          exact le_antisymm (hsd m hm) (hsd2 m hm)
        cases isRev
        · simp only [Bool.false_eq_true, ↓reduceIte] at hU2 ⊢
          exact ⟨hU2.1, fun m hm u hu => (hsd_eq m hm).le.trans (hU2.2 m hm u hu)⟩
        · simp only [↓reduceIte] at hU2 ⊢
          exact ⟨hU2.1, fun m hm u hu => (hsd_eq (n - m) (by omega)).le.trans (hU2.2 m hm u hu)⟩
      refine ⟨sf, rf.mono (step0_srRng_cyc_le_1e18 (by omega : pos + 1 - pos ≤ 65)) (step0_srRng_cyc_le_1e18 (by omega : pos + 1 - pos ≤ 65)),
        hpcf, fun ad had hn' => hmf.rdW_eq had (fun hm' => hn' ((s8_submods_in_work hk65 (by omega)).2.2 hm')),
        hcsf, ?_⟩
      exact ⟨hblk_f, hdet_f_abs, hBm_sf, hgs_sf, fun r hr => hrow_sf r hr hr, fun r hr => hB156_sf r hr hr, hchol_a, hU_f, dmuPrefixEq_trans hdmu2 hdmu_sr⟩
  obtain ⟨sf, rf, hpcf, hmf, hcsf, hInvf⟩ :=
    fpSweepPrimal16_spec (Inv := fun j s => uvec16Inv sb k a n han B_init G (Uat j) isRev s_ref s)
      hM.hSweepP16 hM (by have := hM.hbSweepP16; omega) mem (by omega : a + cnt + 16 ≤ 65) hret
      (fun j _ _ hmem hI => uvec16Inv_mem hmem hI)
      (fun s1 hme => uvec16Inv_of_stk_memExcept mem.hsb_lt hk65 (by decide : 376 ≤ 504) hme hI0)
      hstep hpc hra hx10 hx11 hx12 hx13
  have hcy : cnt * (3 * 10 ^ 18) + 50 ≤ CY_SWEEP_P16 := by
    have : cnt ≤ 12 := by omega
    unfold CY_SWEEP_P16; omega
  exact ⟨sf, rf.mono hcy hcy, hpcf,
    fun ad had hn' => hmf.rdW_eq had (fun hm' => hn' (step0_s8WorkMod_mono (by decide : 376 ≤ 384) hm')), hcsf, hInvf⟩

end Submission.Tower
