import Submission.GenFPDirectStep
import Submission.FPSlideDualCertsAll

/-!
# Verified 2-Level Self-Dual `SlideDual` Coroutine (`GenFPSlideRun`, `PC 2452..2673`)

Formally verifies the complete RV64IM fixed-point `SlideDual`/`DualSlide` recursive engine
(`lbl_fp_slide_run = 2452..2673`) across all 3 levels (`30 → 60 → 96`):

1. **Pure-math Trim & Monotonicity Helpers**:
   - `primalCleanFP_shrink_right`, `dualCleanFP_raise_left` (monotone endpoint restriction for P3 after Tail-Trim),
   - `primalCleanFP_extend_of_trim`, `dualCleanFP_extend_of_trim` (extend `CleanFP` across trimmed tail/head),
   - `trim_cmp_ge_gsSqR`, `trim_cmp_lt_gsSqR` (translate fixed-point `1000 * D[j]` vs `999 * D[pivot]` to exact `gsSqR`).
2. **Verified Tail-Trim Loops**:
   - `run_sd_trim_p` (`2574..2610`) and `run_sd_trim_d` (`2619..2656`).
3. **Parameterized Generic Frame Engine (`run_sd_frame`, `2477..2673`)**:
   - Single unified proof covering BOTH Level 1 (`30 → 60`, `pbCap = 59`, `fpCertProvider30`, `rep ∈ {0, 1}`)
     and Level 2 (`60 → 96`, `pbCap = 96`, `fpCertProvider60`, `rep = 0`)!
   - Exact **two-level lexicographic termination**:
     - Inner loop (`P0 → P1 → P2 → P3`, `2477..2570`): `bD[base] * bD[cut] * bD[stop]` strictly drops by
       `< 993/1000` on every dirty or P3 restart (`≤ fuel3 + 1` inner passes).
     - Outer loop (`Trim → Final → AfterFinal`, `2570..2673`): when `rep = 0`, `Final` runs **AT MOST ONCE**
       (so `fuel3` NEVER multiplies `nodeCap60`!); when `rep = 1`, `bD[tgt]` strictly drops by `< 993/1000`
       (`≤ fuel1 + 1` outer cycles).
4. **Unified Entry Point (`run_fp_slide_run`, `2452..2673`)**:
   - Dispatches `2 ≤ s ≤ 30` (Level 0 `run_fp_direct_run`), `31 ≤ s ≤ 60` (Level 1), and `61 ≤ s ≤ 96` (Level 2),
     yielding `PrimalBlockCE R Rf base stop` for `mode = 0`!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Gen.FPSlideDualBarrier
open HermiteSVP.Gen.FPSlideDualCutFast HermiteSVP.Gen.FPSlideDualCerts30
open HermiteSVP.Gen.FPSlideDualCerts60 HermiteSVP.Gen.FPSlideDualCertsAll

-- =====================================================================
-- 1. Pure-Math Helpers: Trim Extension, Endpoint Monotonicity, D-Cmp
-- =====================================================================

/-- Shrinking the right endpoint preserves `PrimalCleanFP` (zero-extension of integer vectors). -/
theorem primalCleanFP_shrink_right {num den k a stop' stop : Nat} {R : Fin k → Fin k → ℤ}
    (ha' : a < stop') (hle : stop' ≤ stop) (hstop : stop ≤ k)
    (hcl : PrimalCleanFP num den R a stop) :
    PrimalCleanFP num den R a stop' := by
  intro _ _ z hnz
  let zExt : Nat → ℤ := fun t => if t < stop' - a then z t else 0
  have hnzExt : ∃ t < stop - a, zExt t ≠ 0 := by
    obtain ⟨t, ht, htnz⟩ := hnz
    exact ⟨t, by omega, by simpa [zExt, ht] using htnz⟩
  have h1 := hcl (by omega) hstop zExt hnzExt
  have hEq : fpProjQForm R a (stop - a) (by omega) zExt = fpProjQForm R a (stop' - a) (by omega) z := by
    unfold fpProjQForm
    rw [← Finset.sum_subset (Finset.range_mono (show stop' - a ≤ stop - a by omega))]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := Finset.mem_range.mp hr
      simp only [hr', show r < stop - a by omega, dite_true, zExt, ↓reduceIte]
      have hsub : (∑ t ∈ Finset.Ico (r + 1) (stop - a),
            if ht : t < stop - a then ((if t < stop' - a then z t else 0 : ℤ) : ℚ) *
              gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) =
          ∑ t ∈ Finset.Ico (r + 1) (stop' - a),
            if ht : t < stop' - a then (z t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0 := by
        rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right (show stop' - a ≤ stop - a by omega))]
        · refine Finset.sum_congr rfl fun t ht => by
            have ht2 := (Finset.mem_Ico.mp ht).2
            simp only [ht2, show t < stop - a by omega, dite_true, ↓reduceIte]
        · intro t ht hnot
          have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
          have hge : ¬(t < stop' - a) := fun h => hnot (Finset.mem_Ico.mpr ⟨ht1, h⟩)
          simp [ht2, hge]
      rw [hsub]
    · intro r hr hnot
      have hr2 := Finset.mem_range.mp hr
      have hge : ¬(r < stop' - a) := fun h => hnot (Finset.mem_range.mpr h)
      simp only [hr2, dite_true, zExt, hge, ↓reduceIte, Int.cast_zero, zero_add]
      have hsum0 : (∑ t ∈ Finset.Ico (r + 1) (stop - a),
          if ht : t < stop - a then ((if t < stop' - a then z t else 0 : ℤ) : ℚ) *
            gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
          simp [ht2, show ¬(t < stop' - a) by omega]
      rw [hsum0]; ring
  rwa [hEq] at h1

/-- Shifting a zero-padded input to `fwdSub` preserves exact values on `[d, stop - a)`. -/
private theorem fwdSub_shift_zero {k a a' stop : Nat} {R : Fin k → Fin k → ℤ}
    (ha' : a ≤ a') (hst' : a' < stop) (hstop : stop ≤ k)
    {u u' : Nat → ℝ} (h0 : ∀ r < a' - a, u r = 0)
    (hsh : ∀ r < stop - a', u (a' - a + r) = u' r) :
    let L : Nat → Nat → ℝ := fun i j =>
      if h : i < stop - a ∧ j < stop - a then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
    let L' : Nat → Nat → ℝ := fun i j =>
      if h : i < stop - a' ∧ j < stop - a' then (gsMuQ R (a' + i) (a' + j) (by omega) (by omega) : ℝ) else 0
    (∀ r < a' - a, fwdSub L u r = 0) ∧
    (∀ r < stop - a', fwdSub L u (a' - a + r) = fwdSub L' u' r) := by
  intro L L'
  have hpre0 : ∀ r < a' - a, fwdSub L u r = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      rw [fwdSub, h0 r hr, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ => by
        have hj := Finset.mem_range.mp j.2
        rw [ih j.1 hj (by omega), mul_zero]
  refine ⟨hpre0, ?_⟩
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    rw [fwdSub, fwdSub, hsh r hr]
    rw [Finset.sum_attach (Finset.range (a' - a + r)) (fun j => L (a' - a + r) j * fwdSub L u j),
        Finset.sum_attach (Finset.range r) (fun j => L' r j * fwdSub L' u' j)]
    congr 1
    rw [Finset.sum_range_add]
    have hz0 : ∑ j ∈ Finset.range (a' - a), L (a' - a + r) j * fwdSub L u j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hpre0 j (Finset.mem_range.mp hj), mul_zero]
    rw [hz0, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr := Finset.mem_range.mp hj
    rw [ih j hjr (by omega)]
    have hL_eq : L (a' - a + r) (a' - a + j) = L' r j := by
      dsimp only [L, L']
      rw [dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, by omega⟩]
      congr 1
      have h1 : a + (a' - a + r) = a' + r := by omega
      have h2 : a + (a' - a + j) = a' + j := by omega
      unfold gsMuQ; congr 1
      · unfold gsDot; refine Finset.sum_congr rfl fun c _ => ?_
        have hb : bStar R (a + (a' - a + j)) (by omega) c = bStar R (a' + j) (by omega) c := by
          generalize_proofs p1 p2; revert p1 p2; rw [h2]; intros; rfl
        have hr1 : (R ⟨a + (a' - a + r), by omega⟩ c : ℚ) = (R ⟨a' + r, by omega⟩ c : ℚ) := by
          congr 2; exact Fin.ext h1
        dsimp only; rw [hr1, hb]
      · unfold gsDot; refine Finset.sum_congr rfl fun c _ => ?_
        have hb : bStar R (a + (a' - a + j)) (by omega) c = bStar R (a' + j) (by omega) c := by
          generalize_proofs p1 p2; revert p1 p2; rw [h2]; intros; rfl
        rw [hb]
    rw [hL_eq]

/-- Raising the left endpoint preserves `DualCleanFP` (zero-padding on `[a, a')`). -/
theorem dualCleanFP_raise_left {num den k a a' stop : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hle : a ≤ a') (ha' : a' < stop) (hstop : stop ≤ k)
    (hcl : DualCleanFP num den R a stop) :
    DualCleanFP num den R a' stop := by
  intro _ _ u' hnz'
  let u : Nat → ℤ := fun t => if a' - a ≤ t ∧ t < stop - a then u' (t - (a' - a)) else 0
  have hnz : ∃ t < stop - a, u t ≠ 0 := by
    obtain ⟨t, ht, htnz⟩ := hnz'
    refine ⟨a' - a + t, by omega, ?_⟩
    simp only [u, show a' - a ≤ a' - a + t by omega, show a' - a + t < stop - a by omega, and_self, ↓reduceIte,
      Nat.add_sub_cancel_left]
    exact htnz
  have h1 := hcl (by omega) hstop u hnz
  have hnorm_eq :
      ∑ c : Fin k, dualVecOfU R a (stop - a) (by omega) (fun r => if r < stop - a then (u r : ℝ) else 0) c ^ 2 =
      ∑ c : Fin k, dualVecOfU R a' (stop - a') (by omega) (fun r => if r < stop - a' then (u' r : ℝ) else 0) c ^ 2 := by
    rw [dualVecOfU_normSq (by omega) hdet, dualVecOfU_normSq (by omega) hdet]
    obtain ⟨h0, hsh⟩ := fwdSub_shift_zero (R := R) hle ha' hstop
      (u := fun r => if r < stop - a then (u r : ℝ) else 0)
      (u' := fun r => if r < stop - a' then (u' r : ℝ) else 0)
      (fun r hr => by by_cases hr' : r < stop - a <;> simp only [u, hr', show ¬(a' - a ≤ r) by omega, false_and, ↓reduceIte, Int.cast_zero])
      (fun r hr => by
        simp only [u, hr, show a' - a ≤ a' - a + r by omega, show a' - a + r < stop - a by omega,
          and_self, ↓reduceIte, Nat.add_sub_cancel_left])
    have hsplit : stop - a = (a' - a) + (stop - a') := by omega
    conv_lhs => rw [show Finset.range (stop - a) = Finset.range ((a' - a) + (stop - a')) from congrArg Finset.range hsplit, Finset.sum_range_add]
    have hz : ∑ s ∈ Finset.range (a' - a),
        fwdSub (fun i j => if h : i < stop - a ∧ j < stop - a then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0)
          (fun r => if r < stop - a then (u r : ℝ) else 0) s ^ 2 / gsSq (rowToCol R) (a + s) = 0 :=
      Finset.sum_eq_zero fun s hs => by rw [h0 s (Finset.mem_range.mp hs)]; ring
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.mp hs
    rw [hsh s hs', show a + (a' - a + s) = a' + s by omega]
  rwa [hnorm_eq] at h1

/-- Extend `PrimalCleanFP 9919 10000 R a stop'` across trimmed tail `[stop', stop)`. -/
theorem primalCleanFP_extend_of_trim {k a stop' stop : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (ha' : a < stop') (hle : stop' ≤ stop) (hstop : stop ≤ k)
    (hcl : PrimalCleanFP 9919 10000 R a stop')
    (htrim : ∀ j, stop' ≤ j → j < stop → (993 / 1000 : ℝ) * gsSqR R a ≤ gsSqR R j) :
    PrimalCleanFP 9919 10000 R a stop := by
  intro ha _ z hnz
  by_cases htail : ∃ t, stop' - a ≤ t ∧ t < stop - a ∧ z t ≠ 0
  · let S := (Finset.range (stop - a)).filter (fun t => stop' - a ≤ t ∧ z t ≠ 0)
    have hSne : S.Nonempty := by
      obtain ⟨t, h1, h2, h3⟩ := htail
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, h1, h3⟩⟩
    let m := S.max' hSne
    have hm_mem := S.max'_mem hSne
    have hm_lt : m < stop - a := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
    have hm_ge : stop' - a ≤ m := (Finset.mem_filter.mp hm_mem).2.1
    have hm_nz : z m ≠ 0 := (Finset.mem_filter.mp hm_mem).2.2
    have hgt_zero : ∀ t, m < t → t < stop - a → z t = 0 := fun t h1 h2 => by
      by_contra hnz_t
      have := S.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, by omega, hnz_t⟩); omega
    have hQ : gsSqQ R (a + m) (by omega) ≤ fpProjQForm R a (stop - a) (by omega) z := by
      unfold fpProjQForm
      have h1 := Finset.single_le_sum
        (f := fun r => if hr : r < stop - a then gsSqQ R (a + r) (by omega) *
            ((z r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) (stop - a),
              if ht : t < stop - a then (z t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 else 0)
        (fun r _ => by split_ifs; exact mul_nonneg (bStar_props R hdet (a + r) (by omega)).2.1.le (sq_nonneg _); exact le_rfl)
        (Finset.mem_range.mpr hm_lt)
      simp only [hm_lt, dite_true] at h1
      have hsum0 : (∑ t ∈ Finset.Ico (m + 1) (stop - a),
          if ht : t < stop - a then (z t : ℚ) * gsMuQ R (a + t) (a + m) (by omega) (by omega) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
          simp [ht2, hgt_zero t (by omega) ht2]
      rw [hsum0, add_zero] at h1
      have hzm1 : (1 : ℚ) ≤ (z m : ℚ) ^ 2 := by
        have hI : (1 : ℤ) ≤ z m * z m := by rcases lt_or_gt_of_ne hm_nz with h | h <;> nlinarith
        have hQ1 : (1 : ℚ) ≤ (z m : ℚ) * (z m : ℚ) := by exact_mod_cast hI
        linarith [sq (z m : ℚ)]
      nlinarith [(bStar_props R hdet (a + m) (by omega)).2.1.le]
    have htr := htrim (a + m) (by omega) (by omega)
    rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)] at htr
    have hQR : (gsSqQ R (a + m) (by omega) : ℝ) ≤ (fpProjQForm R a (stop - a) (by omega) z : ℝ) := by exact_mod_cast hQ
    have hga_pos : (0 : ℝ) < (gsSqQ R a (by omega) : ℝ) := by exact_mod_cast (bStar_props R hdet a (by omega)).2.1
    have hR : (9919 : ℝ) * (gsSqQ R a (by omega) : ℝ) ≤ (10000 : ℝ) * (fpProjQForm R a (stop - a) (by omega) z : ℝ) := by linarith
    exact_mod_cast hR
  · push Not at htail
    have hnz' : ∃ t < stop' - a, z t ≠ 0 := by
      obtain ⟨t, ht, htnz⟩ := hnz
      by_cases hlt : t < stop' - a
      · exact ⟨t, hlt, htnz⟩
      · exact absurd (htail t (by omega) ht) htnz
    have hcl' := hcl ha' (by omega) z hnz'
    have hEq : fpProjQForm R a (stop - a) (by omega) z = fpProjQForm R a (stop' - a) (by omega) z := by
      unfold fpProjQForm
      rw [← Finset.sum_subset (Finset.range_mono (show stop' - a ≤ stop - a by omega))]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hr' := Finset.mem_range.mp hr
        simp only [hr', show r < stop - a by omega, dite_true]
        have hsub : (∑ t ∈ Finset.Ico (r + 1) (stop - a),
              if ht : t < stop - a then (z t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) =
            ∑ t ∈ Finset.Ico (r + 1) (stop' - a),
              if ht : t < stop' - a then (z t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0 := by
          rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right (show stop' - a ≤ stop - a by omega))]
          · refine Finset.sum_congr rfl fun t ht => by
              have ht2 := (Finset.mem_Ico.mp ht).2; simp only [ht2, show t < stop - a by omega, dite_true]
          · intro t ht hnot
            have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
            have hge : stop' - a ≤ t := by by_contra hlt; exact hnot (Finset.mem_Ico.mpr ⟨ht1, by omega⟩)
            simp [ht2, htail t hge ht2]
        rw [hsub]
      · intro r hr hnot
        have hr2 := Finset.mem_range.mp hr
        have hge : stop' - a ≤ r := by by_contra hlt; exact hnot (Finset.mem_range.mpr (by omega))
        simp only [hr2, dite_true, htail r hge hr2, Int.cast_zero, zero_add]
        have hsum0 : (∑ t ∈ Finset.Ico (r + 1) (stop - a),
            if ht : t < stop - a then (z t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
            simp [ht2, htail t (by omega) ht2]
        rw [hsum0]; ring
    rwa [hEq]

/-- Extend `DualCleanFP 9919 10000 R a' stop` across trimmed head `[a, a')`. -/
theorem dualCleanFP_extend_of_trim {k a a' stop : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hle : a ≤ a') (ha' : a' < stop) (hstop : stop ≤ k)
    (hcl : DualCleanFP 9919 10000 R a' stop)
    (htrim : ∀ j, a ≤ j → j < a' → (993 / 1000 : ℝ) * gsSqR R j ≤ gsSqR R (stop - 1)) :
    DualCleanFP 9919 10000 R a stop := by
  intro ha _ u hnz
  by_cases hhead : ∃ r < a' - a, u r ≠ 0
  · let S := (Finset.range (a' - a)).filter (fun r => u r ≠ 0)
    have hSne : S.Nonempty := by
      obtain ⟨r, h1, h2⟩ := hhead
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, h2⟩⟩
    let m := S.min' hSne
    have hm_mem := S.min'_mem hSne
    have hm_lt : m < a' - a := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
    have hm_nz : u m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
    have hlt_zero : ∀ r < m, u r = 0 := fun r hr => by
      by_contra hnz_r
      have := S.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz_r⟩); omega
    let L : Nat → Nat → ℝ := fun i j =>
      if h : i < stop - a ∧ j < stop - a then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
    let uR : Nat → ℝ := fun r => if r < stop - a then (u r : ℝ) else 0
    have hfw0 : ∀ r < m, fwdSub L uR r = 0 := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hr
        rw [fwdSub]
        have hu0 : uR r = 0 := by simp [uR, show r < stop - a by omega, hlt_zero r hr]
        rw [hu0, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun j _ => by
          have hj := Finset.mem_range.mp j.2
          rw [ih j.1 hj (by omega), mul_zero]
    have hfwM : fwdSub L uR m = (u m : ℝ) := by
      rw [fwdSub]
      have huM : uR m = (u m : ℝ) := by simp [uR, show m < stop - a by omega]
      rw [huM, sub_eq_self]
      refine Finset.sum_eq_zero fun j _ => by rw [hfw0 j.1 (Finset.mem_range.mp j.2), mul_zero]
    have hnorm_ge : 1 / gsSqR R (a + m) ≤ ∑ c : Fin k, dualVecOfU R a (stop - a) (by omega) uR c ^ 2 := by
      rw [dualVecOfU_normSq (by omega) hdet]
      have h1 := Finset.single_le_sum
        (f := fun s => fwdSub L uR s ^ 2 / gsSq (rowToCol R) (a + s))
        (fun s hs => div_nonneg (sq_nonneg _) (by
          rw [gsSq_rowToCol_eq_gsSqQ R hdet (by have := Finset.mem_range.mp hs; omega)]
          exact_mod_cast (bStar_props R hdet (a + s) (by have := Finset.mem_range.mp hs; omega)).2.1.le))
        (Finset.mem_range.mpr (by omega : m < stop - a))
      rw [hfwM, gsSq_rowToCol_eq_gsSqQ R hdet (by omega), ← gsSqR_eq R (by omega)] at h1
      have hum1 : (1 : ℝ) ≤ (u m : ℝ) ^ 2 := by
        have hI : (1 : ℤ) ≤ u m * u m := by rcases lt_or_gt_of_ne hm_nz with h | h <;> nlinarith
        have hR : (1 : ℝ) ≤ (u m : ℝ) * (u m : ℝ) := by exact_mod_cast hI
        linarith [sq (u m : ℝ)]
      have hdiv := div_le_div_of_nonneg_right hum1 (gsSqR_pos R hdet (by omega : a + m < k)).le
      exact hdiv.trans h1
    have htr := htrim (a + m) (by omega) (by omega)
    have hgm_pos : 0 < gsSqR R (a + m) := gsSqR_pos R hdet (by omega)
    have hgsL_pos : 0 < gsSqR R (stop - 1) := gsSqR_pos R hdet (by omega)
    have hprod : (993 / 1000 : ℝ) ≤ gsSqR R (stop - 1) * (1 / gsSqR R (a + m)) := by
      rw [mul_one_div, le_div_iff₀ hgm_pos]; exact htr
    have hmul := mul_le_mul_of_nonneg_left hnorm_ge hgsL_pos.le
    rw [gsSqR_eq R (by omega)] at hprod hmul
    push_cast; nlinarith
  · push Not at hhead
    let u' : Nat → ℤ := fun r => u (a' - a + r)
    have hnz' : ∃ r < stop - a', u' r ≠ 0 := by
      obtain ⟨t, ht, htnz⟩ := hnz
      by_cases hlt : t < a' - a
      · exact absurd (hhead t hlt) htnz
      · refine ⟨t - (a' - a), by omega, ?_⟩
        simpa only [u', show a' - a + (t - (a' - a)) = t by omega] using htnz
    have hcl' := hcl ha' hstop u' hnz'
    have hnorm_eq :
        ∑ c : Fin k, dualVecOfU R a (stop - a) (by omega) (fun r => if r < stop - a then (u r : ℝ) else 0) c ^ 2 =
        ∑ c : Fin k, dualVecOfU R a' (stop - a') (by omega) (fun r => if r < stop - a' then (u' r : ℝ) else 0) c ^ 2 := by
      rw [dualVecOfU_normSq (by omega) hdet, dualVecOfU_normSq (by omega) hdet]
      obtain ⟨h0, hsh⟩ := fwdSub_shift_zero (R := R) hle ha' hstop
        (u := fun r => if r < stop - a then (u r : ℝ) else 0)
        (u' := fun r => if r < stop - a' then (u' r : ℝ) else 0)
        (fun r hr => by simp [hhead r hr])
        (fun r hr => by simp [u', hr, show a' - a + r < stop - a by omega])
      have hsplit : stop - a = (a' - a) + (stop - a') := by omega
      conv_lhs => rw [show Finset.range (stop - a) = Finset.range ((a' - a) + (stop - a')) from congrArg Finset.range hsplit, Finset.sum_range_add]
      have hz : ∑ s ∈ Finset.range (a' - a),
          fwdSub (fun i j => if h : i < stop - a ∧ j < stop - a then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0)
            (fun r => if r < stop - a then (u r : ℝ) else 0) s ^ 2 / gsSq (rowToCol R) (a + s) = 0 :=
        Finset.sum_eq_zero fun s hs => by rw [h0 s (Finset.mem_range.mp hs)]; ring
      rw [hz, zero_add]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := Finset.mem_range.mp hs
      rw [hsh s hs', show a + (a' - a + s) = a' + s by omega]
    rwa [hnorm_eq]

/-- Fixed-point Tail-Trim comparison (`999 * D[pivot] ≤ 1000 * D[j]`) implies `(993/1000) * gsSqR pivot ≤ gsSqR j`. -/
private theorem trim_cmp_ge_gsSqR {k i j : Nat} {R : Fin k → Fin k → ℤ} {D : Nat → Int}
    (hdet : (Matrix.of R).det ≠ 0) (hi : i < k) (hj : j < k)
    (hei : (9999999 / 10000000 : ℝ) * (gsSqQ R i hi : ℝ) ≤ (D i : ℝ) / (2 : ℝ) ^ FP_P)
    (hej : (D j : ℝ) / (2 : ℝ) ^ FP_P ≤ (10000001 / 10000000 : ℝ) * (gsSqQ R j hj : ℝ))
    (hge : 999 * D i ≤ 1000 * D j) :
    (993 / 1000 : ℝ) * gsSqR R i ≤ gsSqR R j := by
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ FP_P := pow_pos (by norm_num) FP_P
  obtain ⟨S, hS_eq⟩ : ∃ v : ℝ, v = (2 : ℝ) ^ FP_P := ⟨_, rfl⟩
  rw [← hS_eq] at hei hej h2P_pos
  clear hS_eq
  have hgeR : (999 : ℝ) * ((D i : ℝ) / S) ≤ (1000 : ℝ) * ((D j : ℝ) / S) := by
    have h1 : (999 : ℝ) * (D i : ℝ) ≤ (1000 : ℝ) * (D j : ℝ) := by exact_mod_cast hge
    have h2 := div_le_div_of_nonneg_right h1 h2P_pos.le
    simpa only [mul_div_assoc] using h2
  rw [gsSqR_eq R hi, gsSqR_eq R hj]
  have hgi : (0 : ℝ) < (gsSqQ R i hi : ℝ) := by exact_mod_cast (bStar_props R hdet i hi).2.1
  have hgj : (0 : ℝ) < (gsSqQ R j hj : ℝ) := by exact_mod_cast (bStar_props R hdet j hj).2.1
  nlinarith

/-- Fixed-point Tail-Trim break (`1000 * D[j] < 999 * D[pivot]`) implies `gsSqR j ≤ gsSqR pivot`. -/
private theorem trim_cmp_lt_gsSqR {k i j : Nat} {R : Fin k → Fin k → ℤ} {D : Nat → Int}
    (hdet : (Matrix.of R).det ≠ 0) (hi : i < k) (hj : j < k)
    (hei : (D i : ℝ) / (2 : ℝ) ^ FP_P ≤ (10000001 / 10000000 : ℝ) * (gsSqQ R i hi : ℝ))
    (hej : (9999999 / 10000000 : ℝ) * (gsSqQ R j hj : ℝ) ≤ (D j : ℝ) / (2 : ℝ) ^ FP_P)
    (hlt : 1000 * D j < 999 * D i) :
    gsSqR R j ≤ gsSqR R i := by
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ FP_P := pow_pos (by norm_num) FP_P
  obtain ⟨S, hS_eq⟩ : ∃ v : ℝ, v = (2 : ℝ) ^ FP_P := ⟨_, rfl⟩
  rw [← hS_eq] at hei hej h2P_pos
  clear hS_eq
  have hltR : (1000 : ℝ) * ((D j : ℝ) / S) < (999 : ℝ) * ((D i : ℝ) / S) := by
    have h1 : (1000 : ℝ) * (D j : ℝ) < (999 : ℝ) * (D i : ℝ) := by exact_mod_cast hlt
    have h2 := div_lt_div_of_pos_right h1 h2P_pos
    simpa only [mul_div_assoc] using h2
  rw [gsSqR_eq R hi, gsSqR_eq R hj]
  have hgi : (0 : ℝ) < (gsSqQ R i hi : ℝ) := by exact_mod_cast (bStar_props R hdet i hi).2.1
  have hgj : (0 : ℝ) < (gsSqQ R j hj : ℝ) := by exact_mod_cast (bStar_props R hdet j hj).2.1
  nlinarith

/-- Strict product drop on `bD[b1] * bD[b2] * bD[b3]` when all 3 are non-increasing and one drops `< 993/1000`. -/
private theorem bD_triple_drop {k b1 b2 b3 : Nat} {R R' : Fin k → Fin k → Int}
    (hdet : (Matrix.of R).det ≠ 0) (hdet' : (Matrix.of R').det ≠ 0)
    (hb1 : b1 ≤ k) (hb2 : b2 ≤ k) (hb3 : b3 ≤ k)
    (hle1 : bD (gramMat R') b1 ≤ bD (gramMat R) b1)
    (hle2 : bD (gramMat R') b2 ≤ bD (gramMat R) b2)
    (hle3 : bD (gramMat R') b3 ≤ bD (gramMat R) b3)
    (hdrop : (1000 : Int) * bD (gramMat R') b1 < (993 : Int) * bD (gramMat R) b1 ∨
             (1000 : Int) * bD (gramMat R') b2 < (993 : Int) * bD (gramMat R) b2 ∨
             (1000 : Int) * bD (gramMat R') b3 < (993 : Int) * bD (gramMat R) b3) :
    (1000 : Int) * (bD (gramMat R') b1 * bD (gramMat R') b2 * bD (gramMat R') b3) <
      (993 : Int) * (bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3) := by
  have hp1 := bD_gram_pos R hdet hb1; have hp2 := bD_gram_pos R hdet hb2; have hp3 := bD_gram_pos R hdet hb3
  have hp1' := bD_gram_pos R' hdet' hb1; have hp2' := bD_gram_pos R' hdet' hb2; have hp3' := bD_gram_pos R' hdet' hb3
  rcases hdrop with hd1 | hd2 | hd3
  · have h23 : bD (gramMat R') b2 * bD (gramMat R') b3 ≤ bD (gramMat R) b2 * bD (gramMat R) b3 :=
      mul_le_mul hle2 hle3 hp3'.le hp2.le
    have h1 : (1000 * bD (gramMat R') b1) * (bD (gramMat R') b2 * bD (gramMat R') b3) <
        (993 * bD (gramMat R) b1) * (bD (gramMat R') b2 * bD (gramMat R') b3) :=
      mul_lt_mul_of_pos_right hd1 (mul_pos hp2' hp3')
    have h2 : (993 * bD (gramMat R) b1) * (bD (gramMat R') b2 * bD (gramMat R') b3) ≤
        (993 * bD (gramMat R) b1) * (bD (gramMat R) b2 * bD (gramMat R) b3) :=
      mul_le_mul_of_nonneg_left h23 (by linarith)
    linarith
  · have h13 : bD (gramMat R') b1 * bD (gramMat R') b3 ≤ bD (gramMat R) b1 * bD (gramMat R) b3 :=
      mul_le_mul hle1 hle3 hp3'.le hp1.le
    have h1 : (1000 * bD (gramMat R') b2) * (bD (gramMat R') b1 * bD (gramMat R') b3) <
        (993 * bD (gramMat R) b2) * (bD (gramMat R') b1 * bD (gramMat R') b3) :=
      mul_lt_mul_of_pos_right hd2 (mul_pos hp1' hp3')
    have h2 : (993 * bD (gramMat R) b2) * (bD (gramMat R') b1 * bD (gramMat R') b3) ≤
        (993 * bD (gramMat R) b2) * (bD (gramMat R) b1 * bD (gramMat R) b3) :=
      mul_le_mul_of_nonneg_left h13 (by linarith)
    linarith
  · have h12 : bD (gramMat R') b1 * bD (gramMat R') b2 ≤ bD (gramMat R) b1 * bD (gramMat R) b2 :=
      mul_le_mul hle1 hle2 hp2'.le hp1.le
    have h1 : (1000 * bD (gramMat R') b3) * (bD (gramMat R') b1 * bD (gramMat R') b2) <
        (993 * bD (gramMat R) b3) * (bD (gramMat R') b1 * bD (gramMat R') b2) :=
      mul_lt_mul_of_pos_right hd3 (mul_pos hp1' hp2')
    have h2 : (993 * bD (gramMat R) b3) * (bD (gramMat R') b1 * bD (gramMat R') b2) ≤
        (993 * bD (gramMat R) b3) * (bD (gramMat R) b1 * bD (gramMat R) b2) :=
      mul_le_mul_of_nonneg_left h12 (by linarith)
    linarith

private theorem pow993_step {rem : Nat} {x y : Int}
    (hpow : (993 : Int) ^ (rem + 1) * x < (1000 : Int) ^ (rem + 1))
    (hdrop : (1000 : Int) * y < (993 : Int) * x) :
    (993 : Int) ^ rem * y < (1000 : Int) ^ rem := by
  have hmul := mul_lt_mul_of_pos_left hdrop (by positivity : (0 : Int) < (993 : Int) ^ rem)
  have hL : (993 : Int) ^ rem * ((1000 : Int) * y) = (1000 : Int) * ((993 : Int) ^ rem * y) := by ring
  have hR : (993 : Int) ^ rem * ((993 : Int) * x) = (993 : Int) ^ (rem + 1) * x := by rw [pow_succ]; ring
  have h1000 : (1000 : Int) ^ (rem + 1) = (1000 : Int) * (1000 : Int) ^ rem := by rw [pow_succ']
  linarith

-- =====================================================================
-- 2. `SlideRunMod`, `FrameHdr`, Stack & Cycle Bounds
-- =====================================================================

/-- Memory modified by `fp_slide_run` invoked at stack depth `sp`:
`DirectRunMod`, `sd_sp` (`db + 192`), and stack frames `slot ∈ [sp, 2)` (never ancestor frames `< sp`,
except their `dirty` flags already in `DirtyMod ⊆ DirectRunMod`). -/
def SlideRunMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (sp : Nat) (addr : Nat) : Prop :=
  DirectRunMod dlay addr ∨
  addr = dlay.db + 192 ∨
  (∃ slot : Nat, sp ≤ slot ∧ slot < 2 ∧ InRange addr (dlay.frameAddr slot) (dlay.frameAddr slot + 80))

theorem directStepMod_to_slideRunMod {regions : MemoryRegions} {k inL outL sp : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {addr : Nat}
    (h : DirectStepMod dlay addr) : SlideRunMod dlay sp addr :=
  Or.inl (Or.inl h)

theorem directRunMod_to_slideRunMod {regions : MemoryRegions} {k inL outL sp : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {addr : Nat}
    (h : DirectRunMod dlay addr) : SlideRunMod dlay sp addr :=
  Or.inl h

theorem slideRunMod_mono_sp {regions : MemoryRegions} {k inL outL sp₁ sp₂ : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hle : sp₁ ≤ sp₂) {addr : Nat}
    (h : SlideRunMod dlay sp₂ addr) : SlideRunMod dlay sp₁ addr := by
  rcases h with h | h | ⟨slot, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨slot, le_trans hle h1, h2, h3⟩)

theorem slideRunMod_to_sdLoopMod {regions : MemoryRegions} {k inL outL sp : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {addr : Nat}
    (h : SlideRunMod dlay sp addr) : SDLoopMod dlay addr := by
  have h1 : dlay.db + 416 ≤ dlay.dualSlot 20 := by
    simp only [FPSlideDualLayout.dualSlot, FPSlideDualLayout.dualTb, FPSlideDualLayout.dualSb,
      FPSlideDualLayout.uBase]; omega
  rcases h with h | rfl | ⟨slot, _, h2, h3⟩
  · exact directRunMod_to_sdLoopMod dlay h
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · unfold InRange FPSlideDualLayout.frameAddr at h3
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))

theorem not_slideRunMod_db8 {regions : MemoryRegions} {k inL outL sp : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) : ¬ SlideRunMod dlay sp (dlay.db + 8) := by
  rintro ((hds | h232 | h240) | h192 | ⟨sl, _, _, hrg⟩)
  · exact not_directStepMod_db8 dlay hds
  · omega
  · omega
  · omega
  · unfold InRange FPSlideDualLayout.frameAddr at hrg; omega

theorem not_slideRunMod_db16 {regions : MemoryRegions} {k inL outL sp : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) : ¬ SlideRunMod dlay sp (dlay.db + 16) := by
  rintro ((hds | h232 | h240) | h192 | ⟨sl, _, _, hrg⟩)
  · exact not_directStepMod_db16 dlay hds
  · omega
  · omega
  · omega
  · unfold InRange FPSlideDualLayout.frameAddr at hrg; omega

theorem not_slideRunMod_frame_nonDirty {regions : MemoryRegions} {k inL outL sp slot off : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hsl : slot < sp) (hsl2 : slot < 2) (hoff : off < 64) :
    ¬ SlideRunMod dlay sp (dlay.frameAddr slot + off) := by
  rintro (h | h | ⟨sl', hsl', _, hrg⟩)
  · rcases h with hds | h232 | h240
    · exact not_directStepMod_ctrl dlay
        (by unfold FPSlideDualLayout.frameAddr; omega)
        (by unfold FPSlideDualLayout.frameAddr; omega)
        (by unfold InRange FPSlideDualLayout.frameAddr; omega)
        (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; rintro (h|h) <;> omega) hds
    · unfold FPSlideDualLayout.frameAddr at h232; omega
    · unfold FPSlideDualLayout.frameAddr at h240; omega
  · unfold FPSlideDualLayout.frameAddr at h; omega
  · unfold InRange FPSlideDualLayout.frameAddr at hrg; omega

/-- Static header words stored in frame `slot` (`fp[0..48]`). -/
structure FrameHdr {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL)
    (slot ret mode base stop b1 cut rep : Nat) (s : State) : Prop where
  hret : rdW s (dlay.frameAddr slot + 0) = BitVec.ofNat 64 (4096 + 4 * ret)
  hmode : rdW s (dlay.frameAddr slot + 8) = BitVec.ofNat 64 mode
  hbase : rdW s (dlay.frameAddr slot + 16) = BitVec.ofNat 64 base
  hstop : rdW s (dlay.frameAddr slot + 24) = BitVec.ofNat 64 stop
  hb1 : rdW s (dlay.frameAddr slot + 32) = BitVec.ofNat 64 b1
  hcut : rdW s (dlay.frameAddr slot + 40) = BitVec.ofNat 64 cut
  hrep : rdW s (dlay.frameAddr slot + 48) = BitVec.ofNat 64 rep

theorem FrameHdr.of_memExcept_slide {regions : MemoryRegions} {k inL outL sp slot ret mode base stop b1 cut rep : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {s s' : State}
    (hsl : slot < sp) (hsl2 : slot < 2)
    (hhdr : FrameHdr dlay slot ret mode base stop b1 cut rep s)
    (hmem : MemExcept s s' (SlideRunMod dlay sp)) :
    FrameHdr dlay slot ret mode base stop b1 cut rep s' := by
  have hlt := dlay.db_lt_pow64
  have hkeep : ∀ off < 64, rdW s' (dlay.frameAddr slot + off) = rdW s (dlay.frameAddr slot + off) := fun off hoff =>
    hmem _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_slideRunMod_frame_nonDirty dlay hsl hsl2 hoff)
  exact ⟨(hkeep 0 (by decide)).trans hhdr.hret, (hkeep 8 (by decide)).trans hhdr.hmode,
         (hkeep 16 (by decide)).trans hhdr.hbase, (hkeep 24 (by decide)).trans hhdr.hstop,
         (hkeep 32 (by decide)).trans hhdr.hb1, (hkeep 40 (by decide)).trans hhdr.hcut,
         (hkeep 48 (by decide)).trans hhdr.hrep⟩

theorem FrameHdr.of_mem_eq {regions : MemoryRegions} {k inL outL slot ret mode base stop b1 cut rep : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {s s' : State}
    (hhdr : FrameHdr dlay slot ret mode base stop b1 cut rep s) (hm : s'.mem = s.mem) :
    FrameHdr dlay slot ret mode base stop b1 cut rep s' :=
  ⟨(rdW_of_mem_eq hm _).trans hhdr.hret, (rdW_of_mem_eq hm _).trans hhdr.hmode,
   (rdW_of_mem_eq hm _).trans hhdr.hbase, (rdW_of_mem_eq hm _).trans hhdr.hstop,
   (rdW_of_mem_eq hm _).trans hhdr.hb1, (rdW_of_mem_eq hm _).trans hhdr.hcut,
   (rdW_of_mem_eq hm _).trans hhdr.hrep⟩

/-- Cycle budget for Tail-Trim (`lbl_sd_trim_p` or `lbl_sd_trim_d`) over `≤ maxS` steps. -/
def cySDTrim (maxS : Nat) : Nat :=
  40 + maxS * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))

/-- Cycle budget for ONE inner pass `P0 + P1 + P2 + P3` at a frame of size `≤ maxS`. -/
def cySDPass (k maxS maxSwaps BuP BuD cyChild nodeCapP3 : Nat) : Nat :=
  160 + maxS * (70 + cyChild) + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3

/-- Cycle budget for ONE complete `Trim + Final` phase (excluding inner passes). -/
def cySDTail (k maxS maxSwaps BuP BuD nodeCapFinal : Nat) : Nat :=
  60 + cySDTrim maxS + cyDirectStep k maxS maxSwaps BuP BuD nodeCapFinal

/-- Cycle budget for a `SlideDual` frame (`rep = 0` executes `Final` AT MOST ONCE!). -/
def cySDFrame (k maxS maxSwaps BuP BuD fuel1 fuel3 cyChild nodeCapP3 nodeCapFinal rep : Nat) : Nat :=
  if rep = 0 then
    120 + (fuel3 + 1) * cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3 +
      cySDTail k maxS maxSwaps BuP BuD nodeCapFinal
  else
    120 + (fuel1 + 1) *
      (40 + (fuel3 + 1) * cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3 +
        cySDTail k maxS maxSwaps BuP BuD nodeCapFinal)

/-- Level-0 (`s ≤ 30`, `rep ∈ {0, 1}`): `lbl_fp_slide_run` jumps to `lbl_fp_direct_run`. -/
def cySlideLvl0 (k maxSwaps BuP BuD fuel1 nodeCapLLL30 : Nat) : Nat :=
  10 + cyDirectRun k 30 maxSwaps BuP BuD fuel1 nodeCapLLL30

/-- Level-1 (`31 ≤ s ≤ 60`, `rep = 1`): `b1 = 30`, `pbCap = 59`, `nodeCap30`. -/
def cySlideLvl1 (k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL30 : Nat) : Nat :=
  cySDFrame k 60 maxSwaps BuP BuD fuel1 fuel3
    (cySlideLvl0 k maxSwaps BuP BuD fuel1 nodeCapLLL30) nodeCapLLL30 nodeCap30 1

/-- Level-2 (`61 ≤ s ≤ 96`, `rep = 0`): `b1 = 60`, `pbCap = 96`, `nodeCap60` (`Final` ONCE!). -/
def cySlideLvl2 (k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL30 nodeCapLLL37 : Nat) : Nat :=
  cySDFrame k 96 maxSwaps BuP BuD fuel1 fuel3
    (max (cySlideLvl0 k maxSwaps BuP BuD fuel1 nodeCapLLL30)
         (cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL30))
    nodeCapLLL37 nodeCap60 0

theorem cyDirectStep_mono_q {k q₁ q₂ maxSwaps BuP BuD nc : Nat} (h : q₁ ≤ q₂) :
    cyDirectStep k q₁ maxSwaps BuP BuD nc ≤ cyDirectStep k q₂ maxSwaps BuP BuD nc := by
  have h1 : cyEnChernoff q₁ (fpNodeUB nc) ≤ cyEnChernoff q₂ (fpNodeUB nc) :=
    cyEnChernoff_mono h le_rfl
  have h2 : cyEuclidPrimal k q₁ BuP ≤ cyEuclidPrimal k q₂ BuP := by
    unfold cyEuclidPrimal
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 9 h) 70) (Nat.mul_le_mul_right _ h)
  have h3 : cyEuclidDual k q₁ BuD ≤ cyEuclidDual k q₂ BuD := by
    unfold cyEuclidDual cyEuclidDualRound
    have hr : 60 + 15 * q₁ + q₁ * cyEuclidDualRedStep k ≤ 60 + 15 * q₂ + q₂ * cyEuclidDualRedStep k :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 15 h) 60) (Nat.mul_le_mul_right _ h)
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 26 h) 90) _)
      (Nat.mul_le_mul_left BuD hr)
  have h4 : cyDualSetup q₁ ≤ cyDualSetup q₂ := by
    unfold cyDualSetup cyDualSetupJ
    have hj : 165 + (7 + 9 * FP_L_W) + (4 + 11 * FP_L_W) + (3 + 8 * FP_L_MU) + q₁ * cyDualSetupT ≤
        165 + (7 + 9 * FP_L_W) + (4 + 11 * FP_L_W) + (3 + 8 * FP_L_MU) + q₂ * cyDualSetupT :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul h (Nat.add_le_add_left (Nat.mul_le_mul h hj) 70)) 120)
      (Nat.mul_le_mul_right _ h)
  unfold cyDirectStep cyDirectStepPrimal cyDirectStepDual
  exact max_le_max
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left h1 _) h2) _)
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h4 _) h1) h3) _)

theorem cyDirectRun_mono_q {k q₁ q₂ maxSwaps BuP BuD fuel1 nc : Nat} (h : q₁ ≤ q₂) :
    cyDirectRun k q₁ maxSwaps BuP BuD fuel1 nc ≤ cyDirectRun k q₂ maxSwaps BuP BuD fuel1 nc := by
  have h1 := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nc) h
  unfold cyDirectRun
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _)) _

-- =====================================================================
-- 3. Verified Tail-Trim Loops (`run_sd_trim_p` 2574..2610, `run_sd_trim_d` 2619..2656)
-- =====================================================================

/-- Memory modified by Tail-Trim: only `slot 16`, `slot 18`, and `frame[sp] + 56`. -/
private def TrimMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (sp : Nat) (addr : Nat) : Prop :=
  InRange addr (dlay.slot 16) (dlay.slot 16 + 8 * FP_L_W) ∨
  InRange addr (dlay.slot 18) (dlay.slot 18 + 8 * FP_L_W) ∨
  addr = dlay.frameAddr sp + 56

private theorem trimMod_to_slideRunMod {regions : MemoryRegions} {k inL outL sp : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hsp : sp < 2) {addr : Nat}
    (h : TrimMod dlay sp addr) : SlideRunMod dlay sp addr := by
  have hord : dlay.sb + 128 ≤ dlay.slot 16 ∧ dlay.slot 16 + 8 * FP_L_W ≤ dlay.slot 20 ∧
      dlay.sb + 128 ≤ dlay.slot 18 ∧ dlay.slot 18 + 8 * FP_L_W ≤ dlay.slot 20 := by
    simp only [FPLayout.slot, FPLayout.tb]; omega
  rcases h with h | h | rfl
  · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨by unfold InRange at h; omega, by unfold InRange at h; omega⟩)))
  · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨by unfold InRange at h; omega, by unfold InRange at h; omega⟩)))
  · exact Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)

private theorem not_trimMod_dAddr {regions : MemoryRegions} {k inL outL sp j l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hj : j < k) (hl : l < FP_L_W) :
    ¬ TrimMod dlay sp (dlay.dAddr j + 8 * l) := by
  have he := dlay.enumEnd_eq
  have hmul : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
  have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
  rintro (h | h | h) <;>
    (unfold InRange at *;
     simp only [FPLayout.dAddr, FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
       FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
       FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot] at h; omega)

private theorem not_trimMod_bAddr {regions : MemoryRegions} {k inL outL sp r c l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hr : r < k) (hc : c < k) (hl : l < FP_L_B) :
    ¬ TrimMod dlay sp (dlay.bAddr r c + 8 * l) := by
  have he := dlay.enumEnd_eq
  have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
    have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
    have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
    have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
    omega
  have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  rintro (h | h | h) <;>
    (unfold InRange at *;
     simp only [FPLayout.bAddr, FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
       FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
       FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot] at h; omega)

private theorem not_trimMod_muAddr {regions : MemoryRegions} {k inL outL sp i j l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hi : i < k) (hij : j < i) (hl : l < FP_L_MU) :
    ¬ TrimMod dlay sp (dlay.muAddr i j + 8 * l) := by
  have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hij
  have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
  have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
  rintro (h | h | h) <;>
    (unfold InRange at *;
     simp only [FPLayout.muAddr, FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
       FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
       FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot] at h; omega)

private theorem not_trimMod_db_ne56 {regions : MemoryRegions} {k inL outL sp addr : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hge : dlay.db ≤ addr) (hne : addr ≠ dlay.frameAddr sp + 56) :
    ¬ TrimMod dlay sp addr := by
  have he := dlay.enumEnd_eq
  rintro (h | h | h)
  · unfold InRange at h; simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
      FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot] at h hge; omega
  · unfold InRange at h; simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
      FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot] at h hge; omega
  · exact hne h

private theorem not_eq_frameDirty_bAddr {regions : MemoryRegions} {k inL outL sp r c l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hr : r < k) (hc : c < k) (hl : l < FP_L_B) :
    dlay.bAddr r c + 8 * l ≠ dlay.frameDirty sp := by
  have he := dlay.enumEnd_eq
  have hc1 : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
    have h1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
    have h2 : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
    have h3 : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
    omega
  have hr1 : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr
  simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
    FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega

private theorem not_eq_frameDirty_dAddr {regions : MemoryRegions} {k inL outL sp j l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hj : j < k) (hl : l < FP_L_W) :
    dlay.dAddr j + 8 * l ≠ dlay.frameDirty sp := by
  have he := dlay.enumEnd_eq
  have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
  have h2 : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
  unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr
  simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
    FPLayout.muRowBase, FPLayout.rBase]; omega

private theorem not_eq_frameDirty_muAddr {regions : MemoryRegions} {k inL outL sp i j l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hi : i < k) (hij : j < i) (hl : l < FP_L_MU) :
    dlay.muAddr i j + 8 * l ≠ dlay.frameDirty sp := by
  have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hij
  have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
  have h2 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
  unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr
  simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega

private theorem pc_branch_bwd {idx off target : Nat} (hlo : 4096 ≤ off) (hhi : off < 8192)
    (hidx : 4096 + 4 * idx < 2 ^ 64)
    (ht : 4096 + 4 * target + (8192 - off) = 4096 + 4 * idx) :
    BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 (BitVec.ofNat 13 off) =
      BitVec.ofNat 64 (4096 + 4 * target) := by
  have hse : (signExtend13 (BitVec.ofNat 13 off)).toNat = 2 ^ 64 - (8192 - off) := by
    have hmsb : (BitVec.ofNat 13 off).msb = true := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
      exact decide_eq_true (by omega)
    simp only [signExtend13, BitVec.toNat_signExtend, hmsb, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hse]
  omega

/-- Verified Primal Tail-Trim loop (`lbl_sd_trim_p = 2574..2610`). -/
private theorem run_sd_trim_p {regions : MemoryRegions} {k inL outL sp ret base stop b1 cut rep : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {R : Fin k → Fin k → Int} {D : Nat → Int}
    (hdet : (Matrix.of R).det ≠ 0) (hsp : sp < 2) (hbase_cut : base < cut) (hstop : stop ≤ k)
    (hLW_pos : 0 < FP_L_W) (hLW_lt : FP_L_W < 2 ^ 60)
    (hD_err : ∀ r (hr : r < k), 0 < D r ∧ 1000 * D r < (2 : Int) ^ (64 * FP_L_W - 1) ∧
      (9999999 / 10000000 : ℝ) * (gsSqQ R r hr : ℝ) ≤ (D r : ℝ) / (2 : ℝ) ^ FP_P ∧
      (D r : ℝ) / (2 : ℝ) ^ FP_P ≤ (10000001 / 10000000 : ℝ) * (gsSqQ R r hr : ℝ)) :
    ∀ (rem : Nat) (s : State),
      cut + rem ≤ stop →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_trim_p) →
      FPRegs dlay.toFPLayout s →
      rdW s (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) →
      FrameHdr dlay sp ret 0 base stop b1 cut rep s →
      rdW s (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (cut + rem) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      ∃ (sf : State) (trimStop : Nat),
        GuardedRunsLe regions s sf
          (35 + rem * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)))
          (35 + rem * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ∧
        cut ≤ trimStop ∧ trimStop ≤ cut + rem ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (TrimMod dlay sp) ∧
        rdW sf (dlay.frameAddr sp + 56) = BitVec.ofNat 64 trimStop ∧
        (∀ j, trimStop ≤ j → j < cut + rem → (993 / 1000 : ℝ) * gsSqR R base ≤ gsSqR R j) ∧
        ((trimStop = cut ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_trim_clean)) ∨
         (cut < trimStop ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_final_p) ∧
           gsSqR R (trimStop - 1) ≤ gsSqR R base)) := by
  have hdb_lt := dlay.db_lt_pow64
  have hsl16_ok : BufOk regions (dlay.slot 16) FP_L_W true := by simpa using dlay.slot_ok (idx := 16) (w := 1) (by decide)
  have hsl18_ok : BufOk regions (dlay.slot 18) FP_L_W true := by simpa using dlay.slot_ok (idx := 18) (w := 1) (by decide)
  have hf_56w := dlay.dbHdr_ok.word (show 32 + 10 * sp + 7 < 52 by omega)
  have hf_56r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 7 < 52 by omega)
  have hf_40r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 5 < 52 by omega)
  have hf_16r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 2 < 52 by omega)
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha40 : dlay.db + 8 * (32 + 10 * sp + 5) = dlay.frameAddr sp + 40 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  rw [ha56] at hf_56w hf_56r; rw [ha40] at hf_40r; rw [ha16] at hf_16r
  intro rem
  induction rem with
  | zero =>
    intro s hle hpc hregs hsp_w hhdr h56 hD
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 2574) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_2574
      (pc_jal_bwd (idx := 2574) (off := 2094532) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2575) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_2575
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 2576) (addr := dlay.frameAddr sp + 40) (by omega) hpc2 dec_2576
      (by rw [hr2 .x6 (by decide), hx6_1v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hge_ok : ¬ BitVec.slt (s3.getReg .x29) (s3.getReg .x28) := by
      rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hcut, hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56, Nat.add_zero]
      intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mp hlt; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 2577) (target := lbl_sd_trim_clean) (by omega) hpc3 dec_2577
      (Or.inl ⟨hge_ok, pc_branch_fwd (idx := 2577) (off := 344) (target := 2663) (by decide) (by omega)⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans hm3_s
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    exact ⟨s4, cut, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      le_rfl, by omega, hregs4, MemExcept.of_mem_eq hm4_s _, (rdW_of_mem_eq hm4_s _).trans (by simpa using h56),
      fun _ h1 h2 => by omega, Or.inl ⟨rfl, hpc4⟩⟩
  | succ rem' ih =>
    intro s hle hpc hregs hsp_w hhdr h56 hD
    let cur := cut + (rem' + 1)
    have hcur_gt : cut < cur := by dsimp [cur]; omega
    have hcur_le : cur ≤ k := by dsimp [cur]; omega
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 2574) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_2574
      (pc_jal_bwd (idx := 2574) (off := 2094532) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2575) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_2575
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 2576) (addr := dlay.frameAddr sp + 40) (by omega) hpc2 dec_2576
      (by rw [hr2 .x6 (by decide), hx6_1v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
    have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 cur := by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56]
    have hx29_3v : s3.getReg .x29 = BitVec.ofNat 64 cut := by rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hcut]
    -- 2577: BGE x29, x28 not taken (cut < cur)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 2577) (target := 2578) (by omega) hpc3 dec_2577
      (Or.inr ⟨by rw [hx29_3v, hx28_3]; exact (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mpr hcur_gt, rfl⟩)
    -- 2578..2586: slot 16 := 1000 * D[cur - 1]
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 2578) (a := cur) (off := 1)
      (by omega) hpc4 dec_2578 ((hr4 .x28).trans hx28_3) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_mul_nat_ex (idx := 2579) (by omega) hpc5 dec_2579 hx7_5 ((hr5 .x18 (by decide)).trans hregs4.hx18) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 2580) (by omega) hpc6 dec_2580
      ((hr6 .x23 (by decide)).trans ((hr5 .x23 (by decide)).trans hregs4.hx23)) hx7_6 (by decide)
    have hregs7 : FPRegs dlay.toFPLayout s7 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr7 r hne.2).trans ((hr6 r hne.1).trans (hr5 r hne.1))) hregs4
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2581) (slot := 16)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc7 hregs7.hx18 hregs7.hx22 dec_2581 dec_2582 dec_2583
    obtain ⟨s9, r9, hpc9, hm9, hx12_9, hr9⟩ := step_li_nat_ex (regions := regions) (idx := 2584) (rd := .x12) (rd_nat := 1000)
      (by omega) hpc8 dec_2584 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx13_10, hr10⟩ := step_mv_bv_ex (idx := 2585) (by omega) hpc9 dec_2585
      ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans hregs7.hx9)) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (idx := 2586) (target := lbl_bi_mul_small) (by omega) hpc10 dec_2586
      (pc_jal_bwd (idx := 2586) (off := 2089836) (target := 757) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm11_s : s11.mem = s.mem :=
      hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))
    have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))) hregs7
    have hsl16_lt_d : dlay.slot 16 + 8 * FP_L_W ≤ dlay.dAddr (cur - 1) := by
      simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
    obtain ⟨s12, r12, hpc12, hreg12, hmem12, hmul12⟩ := run_bi_mul_small (ret := 2587) (m := BitVec.ofNat 64 1000)
      hsl16_ok (dlay.dAddr_ok (by omega : cur - 1 < k)).toRead (Or.inr (Or.inl hsl16_lt_d)) hLW_lt (by omega) hpc11 hx1_11
      ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
      ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans
        (by simpa [FPLayout.dAddr] using hx11_7)))))
      ((hr11 .x12 (by decide)).trans ((hr10 .x12 (by decide)).trans hx12_9))
      ((hr11 .x13 (by decide)).trans hx13_10)
    have hregs12 : FPRegs dlay.toFPLayout s12 := FPRegs.of_leaf hreg12 hregs11
    have hmem_s_12 : MemExcept s s12 (TrimMod dlay sp) :=
      (MemExcept.of_mem_eq hm11_s _).trans ((MemExcept.of_memOnlyIn_range hmem12).mono fun _ h => Or.inl h)
    have hsl16_val : getS s12 (dlay.slot 16) FP_L_W = 1000 * D (cur - 1) := by
      have h1 := getS_mul_small_eq hLW_pos hmul12
      rw [getS_of_mem_eq hm11_s, hD (cur - 1) (by omega), show (BitVec.ofNat 64 1000).toNat = 1000 by decide] at h1
      have he := hD_err (cur - 1) (by omega)
      have hge0 : 0 ≤ D (cur - 1) := by linarith [he.1]
      have hneg : -((2 : Int) ^ (64 * FP_L_W - 1)) ≤ D (cur - 1) * 1000 :=
        le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg hge0 (by decide))
      have hlt : D (cur - 1) * 1000 < (2 : Int) ^ (64 * FP_L_W - 1) := by
        rw [mul_comm]; exact he.2.1
      rw [h1 hneg hlt]; ring
    -- 2587..2596: slot 18 := 999 * D[base]
    obtain ⟨s13, r13, hpc13, hm13, hregs13, _, hx6_13, _⟩ := call_load_fp dlay (idx := 2587) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc12 dec_2587
      (pc_jal_bwd (idx := 2587) (off := 2094480) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs12
      ((hmem_s_12 _ (by omega) (not_trimMod_db_ne56 dlay (by omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans hsp_w)
    have hx6_13v : s13.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_13
    obtain ⟨s14, r14, hpc14, hm14, hx7_14, hr14⟩ := step_ld_ex (idx := 2588) (addr := dlay.frameAddr sp + 16) (by omega) hpc13 dec_2588
      (by rw [hx6_13v, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
    have hx7_14v : s14.getReg .x7 = BitVec.ofNat 64 base := by
      rw [hx7_14, rdW_of_mem_eq hm13, hmem_s_12 _ (by unfold FPSlideDualLayout.frameAddr; omega)
        (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)), hhdr.hbase]
    obtain ⟨s15, r15, hpc15, hm15, hx7_15, hr15⟩ := step_mul_nat_ex (idx := 2589) (by omega) hpc14 dec_2589 hx7_14v ((hr14 .x18 (by decide)).trans hregs13.hx18) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx11_16, hr16⟩ := step_add_nat_ex (regions := regions) (idx := 2590) (by omega) hpc15 dec_2590
      ((hr15 .x23 (by decide)).trans ((hr14 .x23 (by decide)).trans hregs13.hx23)) hx7_15 (by decide)
    have hregs16 : FPRegs dlay.toFPLayout s16 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr16 r hne.2).trans ((hr15 r hne.1).trans (hr14 r hne.1))) hregs13
    obtain ⟨s17, r17, hpc17, hm17, hx10_17, hr17⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2591) (slot := 18)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc16 hregs16.hx18 hregs16.hx22 dec_2591 dec_2592 dec_2593
    obtain ⟨s18, r18, hpc18, hm18, hx12_18, hr18⟩ := step_li_nat_ex (regions := regions) (idx := 2594) (rd := .x12) (rd_nat := 999)
      (by omega) hpc17 dec_2594 (by decide) (by decide) (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx13_19, hr19⟩ := step_mv_bv_ex (idx := 2595) (by omega) hpc18 dec_2595
      ((hr18 .x9 (by decide)).trans ((hr17 .x9 (by decide)).trans hregs16.hx9)) (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx1_20, hr20⟩ := step_jal_ex (regions := regions) (idx := 2596) (target := lbl_bi_mul_small) (by omega) hpc19 dec_2596
      (pc_jal_bwd (idx := 2596) (off := 2089796) (target := 757) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm20_12 : s20.mem = s12.mem := hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13))))))
    have hregs20 : FPRegs dlay.toFPLayout s20 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr20 r hne.1).trans ((hr19 r hne.2.2.2).trans ((hr18 r hne.2.2.1).trans (hr17 r hne.2.1)))) hregs16
    have hsl18_lt_db : dlay.slot 18 + 8 * FP_L_W ≤ dlay.dAddr base := by
      simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
    obtain ⟨s21, r21, hpc21, hreg21, hmem21, hmul21⟩ := run_bi_mul_small (ret := 2597) (m := BitVec.ofNat 64 999)
      hsl18_ok (dlay.dAddr_ok (by omega : base < k)).toRead (Or.inr (Or.inl hsl18_lt_db)) hLW_lt (by omega) hpc20 hx1_20
      ((hr20 .x10 (by decide)).trans ((hr19 .x10 (by decide)).trans ((hr18 .x10 (by decide)).trans hx10_17)))
      ((hr20 .x11 (by decide)).trans ((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans ((hr17 .x11 (by decide)).trans
        (by simpa [FPLayout.dAddr] using hx11_16)))))
      ((hr20 .x12 (by decide)).trans ((hr19 .x12 (by decide)).trans hx12_18))
      ((hr20 .x13 (by decide)).trans hx13_19)
    have hregs21 : FPRegs dlay.toFPLayout s21 := FPRegs.of_leaf hreg21 hregs20
    have hmem_12_21 : MemExcept s12 s21 (fun a => InRange a (dlay.slot 18) (dlay.slot 18 + 8 * FP_L_W)) :=
      (MemExcept.of_mem_eq hm20_12 _).trans (MemExcept.of_memOnlyIn_range hmem21)
    have hmem_s_21 : MemExcept s s21 (TrimMod dlay sp) :=
      hmem_s_12.trans (hmem_12_21.mono fun _ h => Or.inr (Or.inl h))
    have hsl18_val : getS s21 (dlay.slot 18) FP_L_W = 999 * D base := by
      have h1 := getS_mul_small_eq hLW_pos hmul21
      have hdb20 : getS s20 (dlay.dAddr base) FP_L_W = D base := by
        rw [getS_of_mem_eq hm20_12]
        exact (getS_congr fun l hl => hmem_s_12 _ (by have := (dlay.dAddr_ok (by omega : base < k)).lt_pow64; omega)
          (not_trimMod_dAddr dlay (by omega) hl)).trans (hD base (by omega))
      rw [hdb20, show (BitVec.ofNat 64 999).toNat = 999 by decide] at h1
      have he := hD_err base (by omega)
      have hge0 : 0 ≤ D base := by linarith [he.1]
      have hneg : -((2 : Int) ^ (64 * FP_L_W - 1)) ≤ D base * 999 :=
        le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg hge0 (by decide))
      have hlt : D base * 999 < (2 : Int) ^ (64 * FP_L_W - 1) :=
        lt_of_le_of_lt (by linarith [he.1]) he.2.1
      rw [h1 hneg hlt]; ring
    have hsl16_21 : getS s21 (dlay.slot 16) FP_L_W = 1000 * D (cur - 1) := by
      rw [← hsl16_val]
      exact getS_congr fun l hl => hmem_12_21 _ (by have := hsl16_ok.lt_pow64; omega) (by unfold InRange; simp [FPLayout.slot]; omega)
    -- 2597..2604: bi_cmp_s(slot 16, slot 18, FP_L_W)
    obtain ⟨s22, r22, hpc22, hm22, hx10_22, hr22⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2597) (slot := 16)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc21 hregs21.hx18 hregs21.hx22 dec_2597 dec_2598 dec_2599
    obtain ⟨s23, r23, hpc23, hm23, hx11_23, hr23⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2600) (slot := 18)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc22
      ((hr22 .x18 (by decide)).trans hregs21.hx18) ((hr22 .x22 (by decide)).trans hregs21.hx22) dec_2600 dec_2601 dec_2602
    obtain ⟨s24, r24, hpc24, hm24, hx12_24, hr24⟩ := step_mv_bv_ex (idx := 2603) (by omega) hpc23 dec_2603
      ((hr23 .x9 (by decide)).trans ((hr22 .x9 (by decide)).trans hregs21.hx9)) (by decide)
    obtain ⟨s25, r25, hpc25, hm25, hx1_25, hr25⟩ := step_jal_ex (regions := regions) (idx := 2604) (target := lbl_bi_cmp_s) (by omega) hpc24 dec_2604
      (pc_jal_bwd (idx := 2604) (off := 2087460) (target := 181) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm25_21 : s25.mem = s21.mem := hm25.trans (hm24.trans (hm23.trans hm22))
    have hregs25 : FPRegs dlay.toFPLayout s25 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr25 r hne.1).trans ((hr24 r hne.2.2.2).trans ((hr23 r hne.2.2.1).trans (hr22 r hne.2.1)))) hregs21
    obtain ⟨s26, r26, hpc26, hm26, hreg26, hx10_26⟩ := run_bi_cmp_s (ret := 2605)
      hsl16_ok.toRead hsl18_ok.toRead hLW_pos hLW_lt (by omega) hpc25 hx1_25
      ((hr25 .x10 (by decide)).trans ((hr24 .x10 (by decide)).trans ((hr23 .x10 (by decide)).trans hx10_22)))
      ((hr25 .x11 (by decide)).trans ((hr24 .x11 (by decide)).trans hx11_23))
      ((hr25 .x12 (by decide)).trans hx12_24)
    have hregs26 : FPRegs dlay.toFPLayout s26 := FPRegs.of_sregs (fun r hr =>
      hreg26 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs25
    have hm26_21 : s26.mem = s21.mem := hm26.trans hm25_21
    simp only [getS_of_mem_eq hm25_21, hsl16_21, hsl18_val] at hx10_26
    have hrun_s_26 : GuardedRunsLe regions s s26
        (92 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
        (92 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) := by
      have ha := ((((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r7)).thenDo r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
        (GuardedRunsLe.of_exact r11)).thenDo r12
      have hb := (((((((((r13.thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
        (GuardedRunsLe.of_exact r16)).thenDo r17).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo
        (GuardedRunsLe.of_exact r20)).thenDo r21).thenDo r22).thenDo r23
      have hc := (((GuardedRunsLe.of_exact r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo r26)
      exact ((ha.thenDo hb).thenDo hc).mono (by omega) (by omega)
    have hmem_s_26 : MemExcept s s26 (TrimMod dlay sp) := hmem_s_21.trans (MemExcept.of_mem_eq hm26_21 _)
    by_cases hlt : 1000 * D (cur - 1) < 999 * D base
    · -- Break to `lbl_sd_final_p (2611)`!
      have hslt_t : BitVec.slt (s26.getReg .x10) (s26.getReg .x0) = true := by rw [hx10_26, if_pos hlt, getReg_x0]; decide
      obtain ⟨s27, r27, hpc27, hm27, hr27⟩ := step_blt_ex (regions := regions) (idx := 2605) (target := lbl_sd_final_p) (by omega) hpc26 dec_2605
        (Or.inl ⟨hslt_t, pc_branch_fwd (idx := 2605) (off := 24) (target := 2611) (by decide) (by omega)⟩)
      have hregs27 : FPRegs dlay.toFPLayout s27 := FPRegs.of_sregs (fun r _ => hr27 r) hregs26
      have hmem_s_27 : MemExcept s s27 (TrimMod dlay sp) := hmem_s_26.trans (MemExcept.of_mem_eq hm27 _)
      have h56_27 : rdW s27 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 cur := by
        rw [rdW_of_mem_eq hm27, rdW_of_mem_eq hm26_21, hmem_12_21 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by
          have he := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
            FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega),
          MemExcept.of_memOnlyIn_range hmem12 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by
            have he := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
              FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega),
          rdW_of_mem_eq hm11_s, h56]
      have hgs_le := trim_cmp_lt_gsSqR hdet (by omega : base < k) (by omega : cur - 1 < k)
        (hD_err base (by omega)).2.2.2 (hD_err (cur - 1) (by omega)).2.2.1 hlt
      have h1 : 1 * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) ≤
          (rem' + 1) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) := Nat.mul_le_mul_right _ (by omega)
      exact ⟨s27, cur, (hrun_s_26.thenDo (GuardedRunsLe.of_exact r27)).mono (by omega) (by omega),
        hcur_gt.le, le_rfl, hregs27, hmem_s_27, h56_27, fun _ h1 h2 => by omega,
        Or.inr ⟨hcur_gt, hpc27, hgs_le⟩⟩
    · -- Continue trimming: `fp[56] := cur - 1`, loop back to `2574`, apply `ih`!
      have hge : 999 * D base ≤ 1000 * D (cur - 1) := not_lt.mp hlt
      have hslt_f : ¬ BitVec.slt (s26.getReg .x10) (s26.getReg .x0) := by
        rw [hx10_26, if_neg hlt, getReg_x0]; split_ifs <;> decide
      obtain ⟨s27, r27, hpc27, hm27, hr27⟩ := step_blt_ex (regions := regions) (idx := 2605) (target := 2606) (by omega) hpc26 dec_2605 (Or.inr ⟨hslt_f, rfl⟩)
      have hmem_s_27 : MemExcept s s27 (TrimMod dlay sp) := hmem_s_26.trans (MemExcept.of_mem_eq hm27 _)
      have h56_27 : rdW s27 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 cur := by
        rw [rdW_of_mem_eq hm27, rdW_of_mem_eq hm26_21, hmem_12_21 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by
          have he := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
            FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega),
          MemExcept.of_memOnlyIn_range hmem12 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by
            have he := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
              FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega),
          rdW_of_mem_eq hm11_s, h56]
      obtain ⟨s28, r28, hpc28, hm28, hregs28, _, hx6_28, _⟩ := call_load_fp dlay (idx := 2606) (sp := sp + 1)
        (by omega) (by omega) (by omega) hpc27 dec_2606
        (pc_jal_bwd (idx := 2606) (off := 2094404) (target := 1919) (by decide) (by decide) (by omega) (by omega))
        (FPRegs.of_sregs (fun r _ => hr27 r) hregs26)
        ((hmem_s_27 _ (by omega) (not_trimMod_db_ne56 dlay (by omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans hsp_w)
      have hx6_28v : s28.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_28
      obtain ⟨s29, r29, hpc29, hm29, hx28_29, hr29⟩ := step_ld_ex (idx := 2607) (addr := dlay.frameAddr sp + 56) (by omega) hpc28 dec_2607
        (by rw [hx6_28v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
      obtain ⟨s30, r30, hpc30, hm30, hx28_30, hr30⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 2608) (a := cur) (off := 1)
        (by omega) hpc29 dec_2608 (by rw [hx28_29, rdW_of_mem_eq hm28, h56_27]) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
      obtain ⟨s31, r31, hpc31, hsd31_eq, hsd31_ne, hr31⟩ := step_sd_ex (idx := 2609) (addr := dlay.frameAddr sp + 56) (by omega) hpc30 dec_2609
        (by rw [hr30 .x6 (by decide), hr29 .x6 (by decide), hx6_28v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56w.1 hf_56w.2.1 hf_56w.2.2
      obtain ⟨s32, r32, hpc32, hm32, hr32⟩ := step_j_ex (regions := regions) (idx := 2610) (target := lbl_sd_trim_p) (by omega) hpc31 dec_2610
        (pc_jal_bwd (idx := 2610) (off := 2097008) (target := 2574) (by decide) (by decide) (by omega) (by omega))
      have hm30_27 : s30.mem = s27.mem := hm30.trans (hm29.trans hm28)
      have hmem_27_32 : MemExcept s27 s32 (TrimMod dlay sp) := fun a ha hne => by
        rw [rdW_of_mem_eq hm32, hsd31_ne a ha (fun h => hne (Or.inr (Or.inr h))), rdW_of_mem_eq hm30_27]
      have hmem_s_32 : MemExcept s s32 (TrimMod dlay sp) := hmem_s_27.trans hmem_27_32
      have hregs32 : FPRegs dlay.toFPLayout s32 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr32 r).trans ((hr31 r).trans ((hr30 r hne).trans (hr29 r hne)))) hregs28
      have hhdr32' : FrameHdr dlay sp ret 0 base stop b1 cut rep s32 := by
        have hkeep : ∀ off < 56, rdW s32 (dlay.frameAddr sp + off) = rdW s (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_s_32 _ (by unfold FPSlideDualLayout.frameAddr; omega)
            (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega))
        exact ⟨(hkeep 0 (by decide)).trans hhdr.hret, (hkeep 8 (by decide)).trans hhdr.hmode,
               (hkeep 16 (by decide)).trans hhdr.hbase, (hkeep 24 (by decide)).trans hhdr.hstop,
               (hkeep 32 (by decide)).trans hhdr.hb1, (hkeep 40 (by decide)).trans hhdr.hcut,
               (hkeep 48 (by decide)).trans hhdr.hrep⟩
      have h56_32 : rdW s32 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (cut + rem') := by
        have hsub : cur - 1 = cut + rem' := rfl
        rw [rdW_of_mem_eq hm32, hsd31_eq, hx28_30, hsub]
      obtain ⟨sf, trimStop, rf, htlo, hthi, hregsf, hmemf, h56f, htrf, houtf⟩ :=
        ih s32 (by omega) hpc32 hregs32
          ((hmem_s_32 _ (by omega) (not_trimMod_db_ne56 dlay (by omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans hsp_w)
          hhdr32' h56_32
          (fun j hj => (getS_congr fun l hl => hmem_s_32 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega)
            (not_trimMod_dAddr dlay hj hl)).trans (hD j hj))
      have hgs_cur := trim_cmp_ge_gsSqR hdet (by omega : base < k) (by omega : cur - 1 < k)
        (hD_err base (by omega)).2.2.1 (hD_err (cur - 1) (by omega)).2.2.2 hge
      have hiter := ((((((hrun_s_26.thenDo (GuardedRunsLe.of_exact r27)).thenDo r28).thenDo
        (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo
        (GuardedRunsLe.of_exact r31)).thenDo (GuardedRunsLe.of_exact r32)).mono
        (by omega : _ ≤ 140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
        (by omega : _ ≤ 140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
      have hcy_all : (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) +
          (35 + rem' * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ≤
          35 + (rem' + 1) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) := by ring_nf; omega
      refine ⟨sf, trimStop, (hiter.thenDo rf).mono hcy_all hcy_all, htlo, by omega, hregsf, hmem_s_32.trans hmemf, h56f, ?_, houtf⟩
      intro j hj1 hj2
      by_cases hj_last : j = cut + rem'
      · subst hj_last; exact hgs_cur
      · exact htrf j hj1 (by omega)

/-- Verified Dual Tail-Trim loop (`lbl_sd_trim_d = 2619..2656`). -/
private theorem run_sd_trim_d {regions : MemoryRegions} {k inL outL sp ret base stop b1 cut rep : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {R : Fin k → Fin k → Int} {D : Nat → Int}
    (hdet : (Matrix.of R).det ≠ 0) (hsp : sp < 2) (hcut_stop : cut < stop) (hstop : stop ≤ k)
    (hLW_pos : 0 < FP_L_W) (hLW_lt : FP_L_W < 2 ^ 60)
    (hD_err : ∀ r (hr : r < k), 0 < D r ∧ 1000 * D r < (2 : Int) ^ (64 * FP_L_W - 1) ∧
      (9999999 / 10000000 : ℝ) * (gsSqQ R r hr : ℝ) ≤ (D r : ℝ) / (2 : ℝ) ^ FP_P ∧
      (D r : ℝ) / (2 : ℝ) ^ FP_P ≤ (10000001 / 10000000 : ℝ) * (gsSqQ R r hr : ℝ)) :
    ∀ (rem : Nat) (s : State),
      rem ≤ cut →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_trim_d) →
      FPRegs dlay.toFPLayout s →
      rdW s (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) →
      FrameHdr dlay sp ret 1 base stop b1 cut rep s →
      rdW s (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (cut - rem) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      ∃ (sf : State) (trimBase : Nat),
        GuardedRunsLe regions s sf
          (35 + rem * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)))
          (35 + rem * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ∧
        cut - rem ≤ trimBase ∧ trimBase ≤ cut ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (TrimMod dlay sp) ∧
        rdW sf (dlay.frameAddr sp + 56) = BitVec.ofNat 64 trimBase ∧
        (∀ j, cut - rem ≤ j → j < trimBase → (993 / 1000 : ℝ) * gsSqR R j ≤ gsSqR R (stop - 1)) ∧
        ((trimBase = cut ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_trim_clean)) ∨
         (trimBase < cut ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_final_d) ∧
           gsSqR R (stop - 1) ≤ gsSqR R trimBase)) := by
  have hdb_lt := dlay.db_lt_pow64
  have hsl16_ok : BufOk regions (dlay.slot 16) FP_L_W true := by simpa using dlay.slot_ok (idx := 16) (w := 1) (by decide)
  have hsl18_ok : BufOk regions (dlay.slot 18) FP_L_W true := by simpa using dlay.slot_ok (idx := 18) (w := 1) (by decide)
  have hf_56w := dlay.dbHdr_ok.word (show 32 + 10 * sp + 7 < 52 by omega)
  have hf_56r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 7 < 52 by omega)
  have hf_40r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 5 < 52 by omega)
  have hf_24r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 3 < 52 by omega)
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha40 : dlay.db + 8 * (32 + 10 * sp + 5) = dlay.frameAddr sp + 40 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  rw [ha56] at hf_56w hf_56r; rw [ha40] at hf_40r; rw [ha24] at hf_24r
  intro rem
  induction rem with
  | zero =>
    intro s hle hpc hregs hsp_w hhdr h56 hD
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 2619) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_2619
      (pc_jal_bwd (idx := 2619) (off := 2094352) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2620) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_2620
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 2621) (addr := dlay.frameAddr sp + 40) (by omega) hpc2 dec_2621
      (by rw [hr2 .x6 (by decide), hx6_1v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hge_ok : ¬ BitVec.slt (s3.getReg .x28) (s3.getReg .x29) := by
      rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hcut, hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56, Nat.sub_zero]
      intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mp hlt; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 2622) (target := lbl_sd_trim_clean) (by omega) hpc3 dec_2622
      (Or.inl ⟨hge_ok, pc_branch_fwd (idx := 2622) (off := 164) (target := 2663) (by decide) (by omega)⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans hm3_s
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    exact ⟨s4, cut, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      by omega, le_rfl, hregs4, MemExcept.of_mem_eq hm4_s _, (rdW_of_mem_eq hm4_s _).trans (by simpa using h56),
      fun _ h1 h2 => by omega, Or.inl ⟨rfl, hpc4⟩⟩
  | succ rem' ih =>
    intro s hle hpc hregs hsp_w hhdr h56 hD
    let cur := cut - (rem' + 1)
    have hcur_lt : cur < cut := by dsimp [cur]; omega
    have hcur_k : cur < k := by dsimp [cur]; omega
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 2619) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_2619
      (pc_jal_bwd (idx := 2619) (off := 2094352) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2620) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_2620
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 2621) (addr := dlay.frameAddr sp + 40) (by omega) hpc2 dec_2621
      (by rw [hr2 .x6 (by decide), hx6_1v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
    have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 cur := by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56]
    have hx29_3v : s3.getReg .x29 = BitVec.ofNat 64 cut := by rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hcut]
    have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans hx6_1v)
    -- 2622: BGE x28, x29 not taken (cur < cut)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 2622) (target := 2623) (by omega) hpc3 dec_2622
      (Or.inr ⟨by rw [hx28_3, hx29_3v]; exact (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mpr hcur_lt, rfl⟩)
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    -- 2623..2632: slot 16 := 1000 * D[stop - 1]
    obtain ⟨s5a, r5a, hpc5a, hm5a, hx7_5a, hr5a⟩ := step_ld_ex (idx := 2623) (addr := dlay.frameAddr sp + 24) (by omega) hpc4 dec_2623
      (by rw [(hr4 .x6).trans hx6_3, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
      hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 2624) (a := stop) (off := 1)
      (by omega) hpc5a dec_2624 (by rw [hx7_5a, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hhdr.hstop])
      (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_mul_nat_ex (idx := 2625) (by omega) hpc5 dec_2625 hx7_5
      ((hr5 .x18 (by decide)).trans ((hr5a .x18 (by decide)).trans hregs4.hx18)) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 2626) (by omega) hpc6 dec_2626
      ((hr6 .x23 (by decide)).trans ((hr5 .x23 (by decide)).trans ((hr5a .x23 (by decide)).trans hregs4.hx23))) hx7_6 (by decide)
    have hregs7 : FPRegs dlay.toFPLayout s7 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr7 r hne.2).trans ((hr6 r hne.1).trans ((hr5 r hne.1).trans (hr5a r hne.1)))) hregs4
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2627) (slot := 16)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc7 hregs7.hx18 hregs7.hx22 dec_2627 dec_2628 dec_2629
    obtain ⟨s9, r9, hpc9, hm9, hx12_9, hr9⟩ := step_li_nat_ex (regions := regions) (idx := 2630) (rd := .x12) (rd_nat := 1000)
      (by omega) hpc8 dec_2630 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx13_10, hr10⟩ := step_mv_bv_ex (idx := 2631) (by omega) hpc9 dec_2631
      ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans hregs7.hx9)) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (idx := 2632) (target := lbl_bi_mul_small) (by omega) hpc10 dec_2632
      (pc_jal_bwd (idx := 2632) (off := 2089652) (target := 757) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm11_s : s11.mem = s.mem :=
      hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm5a.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))
    have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))) hregs7
    have hsl16_lt_d : dlay.slot 16 + 8 * FP_L_W ≤ dlay.dAddr (stop - 1) := by
      simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
    obtain ⟨s12, r12, hpc12, hreg12, hmem12, hmul12⟩ := run_bi_mul_small (ret := 2633) (m := BitVec.ofNat 64 1000)
      hsl16_ok (dlay.dAddr_ok (by omega : stop - 1 < k)).toRead (Or.inr (Or.inl hsl16_lt_d)) hLW_lt (by omega) hpc11 hx1_11
      ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
      ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans
        (by simpa [FPLayout.dAddr] using hx11_7)))))
      ((hr11 .x12 (by decide)).trans ((hr10 .x12 (by decide)).trans hx12_9))
      ((hr11 .x13 (by decide)).trans hx13_10)
    have hregs12 : FPRegs dlay.toFPLayout s12 := FPRegs.of_leaf hreg12 hregs11
    have hmem_s_12 : MemExcept s s12 (TrimMod dlay sp) :=
      (MemExcept.of_mem_eq hm11_s _).trans ((MemExcept.of_memOnlyIn_range hmem12).mono fun _ h => Or.inl h)
    have hsl16_val : getS s12 (dlay.slot 16) FP_L_W = 1000 * D (stop - 1) := by
      have h1 := getS_mul_small_eq hLW_pos hmul12
      rw [getS_of_mem_eq hm11_s, hD (stop - 1) (by omega), show (BitVec.ofNat 64 1000).toNat = 1000 by decide] at h1
      have he := hD_err (stop - 1) (by omega)
      have hge0 : 0 ≤ D (stop - 1) := by linarith [he.1]
      have hneg : -((2 : Int) ^ (64 * FP_L_W - 1)) ≤ D (stop - 1) * 1000 :=
        le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg hge0 (by decide))
      have hlt : D (stop - 1) * 1000 < (2 : Int) ^ (64 * FP_L_W - 1) := by
        rw [mul_comm]; exact he.2.1
      rw [h1 hneg hlt]; ring
    -- 2633..2642: slot 18 := 999 * D[cur]
    obtain ⟨s13, r13, hpc13, hm13, hregs13, _, hx6_13, _⟩ := call_load_fp dlay (idx := 2633) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc12 dec_2633
      (pc_jal_bwd (idx := 2633) (off := 2094296) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs12
      ((hmem_s_12 _ (by omega) (not_trimMod_db_ne56 dlay (by omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans hsp_w)
    have hx6_13v : s13.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_13
    obtain ⟨s14, r14, hpc14, hm14, hx7_14, hr14⟩ := step_ld_ex (idx := 2634) (addr := dlay.frameAddr sp + 56) (by omega) hpc13 dec_2634
      (by rw [hx6_13v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    have h56_12 : rdW s12 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 cur := by
      rw [MemExcept.of_memOnlyIn_range hmem12 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by
        have he := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
          FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega),
        rdW_of_mem_eq hm11_s, h56]
    have hx7_14v : s14.getReg .x7 = BitVec.ofNat 64 cur := by rw [hx7_14, rdW_of_mem_eq hm13, h56_12]
    obtain ⟨s15, r15, hpc15, hm15, hx7_15, hr15⟩ := step_mul_nat_ex (idx := 2635) (by omega) hpc14 dec_2635 hx7_14v ((hr14 .x18 (by decide)).trans hregs13.hx18) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx11_16, hr16⟩ := step_add_nat_ex (regions := regions) (idx := 2636) (by omega) hpc15 dec_2636
      ((hr15 .x23 (by decide)).trans ((hr14 .x23 (by decide)).trans hregs13.hx23)) hx7_15 (by decide)
    have hregs16 : FPRegs dlay.toFPLayout s16 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr16 r hne.2).trans ((hr15 r hne.1).trans (hr14 r hne.1))) hregs13
    obtain ⟨s17, r17, hpc17, hm17, hx10_17, hr17⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2637) (slot := 18)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc16 hregs16.hx18 hregs16.hx22 dec_2637 dec_2638 dec_2639
    obtain ⟨s18, r18, hpc18, hm18, hx12_18, hr18⟩ := step_li_nat_ex (regions := regions) (idx := 2640) (rd := .x12) (rd_nat := 999)
      (by omega) hpc17 dec_2640 (by decide) (by decide) (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx13_19, hr19⟩ := step_mv_bv_ex (idx := 2641) (by omega) hpc18 dec_2641
      ((hr18 .x9 (by decide)).trans ((hr17 .x9 (by decide)).trans hregs16.hx9)) (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx1_20, hr20⟩ := step_jal_ex (regions := regions) (idx := 2642) (target := lbl_bi_mul_small) (by omega) hpc19 dec_2642
      (pc_jal_bwd (idx := 2642) (off := 2089612) (target := 757) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm20_12 : s20.mem = s12.mem := hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13))))))
    have hregs20 : FPRegs dlay.toFPLayout s20 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr20 r hne.1).trans ((hr19 r hne.2.2.2).trans ((hr18 r hne.2.2.1).trans (hr17 r hne.2.1)))) hregs16
    have hsl18_lt_dc : dlay.slot 18 + 8 * FP_L_W ≤ dlay.dAddr cur := by
      simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
    obtain ⟨s21, r21, hpc21, hreg21, hmem21, hmul21⟩ := run_bi_mul_small (ret := 2643) (m := BitVec.ofNat 64 999)
      hsl18_ok (dlay.dAddr_ok hcur_k).toRead (Or.inr (Or.inl hsl18_lt_dc)) hLW_lt (by omega) hpc20 hx1_20
      ((hr20 .x10 (by decide)).trans ((hr19 .x10 (by decide)).trans ((hr18 .x10 (by decide)).trans hx10_17)))
      ((hr20 .x11 (by decide)).trans ((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans ((hr17 .x11 (by decide)).trans
        (by simpa [FPLayout.dAddr] using hx11_16)))))
      ((hr20 .x12 (by decide)).trans ((hr19 .x12 (by decide)).trans hx12_18))
      ((hr20 .x13 (by decide)).trans hx13_19)
    have hregs21 : FPRegs dlay.toFPLayout s21 := FPRegs.of_leaf hreg21 hregs20
    have hmem_12_21 : MemExcept s12 s21 (fun a => InRange a (dlay.slot 18) (dlay.slot 18 + 8 * FP_L_W)) :=
      (MemExcept.of_mem_eq hm20_12 _).trans (MemExcept.of_memOnlyIn_range hmem21)
    have hmem_s_21 : MemExcept s s21 (TrimMod dlay sp) :=
      hmem_s_12.trans (hmem_12_21.mono fun _ h => Or.inr (Or.inl h))
    have hsl18_val : getS s21 (dlay.slot 18) FP_L_W = 999 * D cur := by
      have h1 := getS_mul_small_eq hLW_pos hmul21
      have hdc20 : getS s20 (dlay.dAddr cur) FP_L_W = D cur := by
        rw [getS_of_mem_eq hm20_12]
        exact (getS_congr fun l hl => hmem_s_12 _ (by have := (dlay.dAddr_ok hcur_k).lt_pow64; omega)
          (not_trimMod_dAddr dlay hcur_k hl)).trans (hD cur hcur_k)
      rw [hdc20, show (BitVec.ofNat 64 999).toNat = 999 by decide] at h1
      have he := hD_err cur hcur_k
      have hge0 : 0 ≤ D cur := by linarith [he.1]
      have hneg : -((2 : Int) ^ (64 * FP_L_W - 1)) ≤ D cur * 999 :=
        le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg hge0 (by decide))
      have hlt : D cur * 999 < (2 : Int) ^ (64 * FP_L_W - 1) :=
        lt_of_le_of_lt (by linarith [he.1]) he.2.1
      rw [h1 hneg hlt]; ring
    have hsl16_21 : getS s21 (dlay.slot 16) FP_L_W = 1000 * D (stop - 1) := by
      rw [← hsl16_val]
      exact getS_congr fun l hl => hmem_12_21 _ (by have := hsl16_ok.lt_pow64; omega) (by unfold InRange; simp [FPLayout.slot]; omega)
    -- 2643..2650: bi_cmp_s(slot 16, slot 18, FP_L_W)
    obtain ⟨s22, r22, hpc22, hm22, hx10_22, hr22⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2643) (slot := 16)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc21 hregs21.hx18 hregs21.hx22 dec_2643 dec_2644 dec_2645
    obtain ⟨s23, r23, hpc23, hm23, hx11_23, hr23⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 2646) (slot := 18)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc22
      ((hr22 .x18 (by decide)).trans hregs21.hx18) ((hr22 .x22 (by decide)).trans hregs21.hx22) dec_2646 dec_2647 dec_2648
    obtain ⟨s24, r24, hpc24, hm24, hx12_24, hr24⟩ := step_mv_bv_ex (idx := 2649) (by omega) hpc23 dec_2649
      ((hr23 .x9 (by decide)).trans ((hr22 .x9 (by decide)).trans hregs21.hx9)) (by decide)
    obtain ⟨s25, r25, hpc25, hm25, hx1_25, hr25⟩ := step_jal_ex (regions := regions) (idx := 2650) (target := lbl_bi_cmp_s) (by omega) hpc24 dec_2650
      (pc_jal_bwd (idx := 2650) (off := 2087276) (target := 181) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm25_21 : s25.mem = s21.mem := hm25.trans (hm24.trans (hm23.trans hm22))
    have hregs25 : FPRegs dlay.toFPLayout s25 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr25 r hne.1).trans ((hr24 r hne.2.2.2).trans ((hr23 r hne.2.2.1).trans (hr22 r hne.2.1)))) hregs21
    obtain ⟨s26, r26, hpc26, hm26, hreg26, hx10_26⟩ := run_bi_cmp_s (ret := 2651)
      hsl16_ok.toRead hsl18_ok.toRead hLW_pos hLW_lt (by omega) hpc25 hx1_25
      ((hr25 .x10 (by decide)).trans ((hr24 .x10 (by decide)).trans ((hr23 .x10 (by decide)).trans hx10_22)))
      ((hr25 .x11 (by decide)).trans ((hr24 .x11 (by decide)).trans hx11_23))
      ((hr25 .x12 (by decide)).trans hx12_24)
    have hregs26 : FPRegs dlay.toFPLayout s26 := FPRegs.of_sregs (fun r hr =>
      hreg26 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs25
    have hm26_21 : s26.mem = s21.mem := hm26.trans hm25_21
    simp only [getS_of_mem_eq hm25_21, hsl16_21, hsl18_val] at hx10_26
    have hrun_s_26 : GuardedRunsLe regions s s26
        (94 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
        (94 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) := by
      have ha := (((((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5a)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
        (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo
        (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo r12
      have hb := (((((((((r13.thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
        (GuardedRunsLe.of_exact r16)).thenDo r17).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo
        (GuardedRunsLe.of_exact r20)).thenDo r21).thenDo r22).thenDo r23
      have hc := (((GuardedRunsLe.of_exact r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo r26)
      exact ((ha.thenDo hb).thenDo hc).mono (by omega) (by omega)
    have hmem_s_26 : MemExcept s s26 (TrimMod dlay sp) := hmem_s_21.trans (MemExcept.of_mem_eq hm26_21 _)
    have h56_26 : rdW s26 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 cur := by
      rw [rdW_of_mem_eq hm26_21, hmem_12_21 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by
        have he := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
          FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega), h56_12]
    by_cases hlt : 1000 * D (stop - 1) < 999 * D cur
    · -- Break to `lbl_sd_final_d (2657)`!
      have hslt_t : BitVec.slt (s26.getReg .x10) (s26.getReg .x0) = true := by rw [hx10_26, if_pos hlt, getReg_x0]; decide
      obtain ⟨s27, r27, hpc27, hm27, hr27⟩ := step_blt_ex (regions := regions) (idx := 2651) (target := lbl_sd_final_d) (by omega) hpc26 dec_2651
        (Or.inl ⟨hslt_t, pc_branch_fwd (idx := 2651) (off := 24) (target := 2657) (by decide) (by omega)⟩)
      have hregs27 : FPRegs dlay.toFPLayout s27 := FPRegs.of_sregs (fun r _ => hr27 r) hregs26
      have hgs_le := trim_cmp_lt_gsSqR hdet hcur_k (by omega : stop - 1 < k)
        (hD_err cur hcur_k).2.2.2 (hD_err (stop - 1) (by omega)).2.2.1 hlt
      have h1 : 1 * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) ≤
          (rem' + 1) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) := Nat.mul_le_mul_right _ (by omega)
      exact ⟨s27, cur, (hrun_s_26.thenDo (GuardedRunsLe.of_exact r27)).mono (by omega) (by omega),
        le_rfl, hcur_lt.le, hregs27, hmem_s_26.trans (MemExcept.of_mem_eq hm27 _), (rdW_of_mem_eq hm27 _).trans h56_26,
        fun _ h1 h2 => by omega, Or.inr ⟨hcur_lt, hpc27, hgs_le⟩⟩
    · -- Continue trimming: `fp[56] := cur + 1`, loop back to `2619`, apply `ih`!
      have hge : 999 * D cur ≤ 1000 * D (stop - 1) := not_lt.mp hlt
      have hslt_f : ¬ BitVec.slt (s26.getReg .x10) (s26.getReg .x0) := by
        rw [hx10_26, if_neg hlt, getReg_x0]; split_ifs <;> decide
      obtain ⟨s27, r27, hpc27, hm27, hr27⟩ := step_blt_ex (regions := regions) (idx := 2651) (target := 2652) (by omega) hpc26 dec_2651 (Or.inr ⟨hslt_f, rfl⟩)
      have hmem_s_27 : MemExcept s s27 (TrimMod dlay sp) := hmem_s_26.trans (MemExcept.of_mem_eq hm27 _)
      obtain ⟨s28, r28, hpc28, hm28, hregs28, _, hx6_28, _⟩ := call_load_fp dlay (idx := 2652) (sp := sp + 1)
        (by omega) (by omega) (by omega) hpc27 dec_2652
        (pc_jal_bwd (idx := 2652) (off := 2094220) (target := 1919) (by decide) (by decide) (by omega) (by omega))
        (FPRegs.of_sregs (fun r _ => hr27 r) hregs26)
        ((hmem_s_27 _ (by omega) (not_trimMod_db_ne56 dlay (by omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans hsp_w)
      have hx6_28v : s28.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_28
      obtain ⟨s29, r29, hpc29, hm29, hx28_29, hr29⟩ := step_ld_ex (idx := 2653) (addr := dlay.frameAddr sp + 56) (by omega) hpc28 dec_2653
        (by rw [hx6_28v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
      obtain ⟨s30, r30, hpc30, hm30, hx28_30, hr30⟩ := step_addi_nat_ex (regions := regions) (idx := 2654) (rd := .x28) (off := 1)
        (by omega) hpc29 dec_2654 (by rw [hx28_29, rdW_of_mem_eq (hm28.trans hm27), h56_26]) (by decide) (by decide) (by decide)
      obtain ⟨s31, r31, hpc31, hsd31_eq, hsd31_ne, hr31⟩ := step_sd_ex (idx := 2655) (addr := dlay.frameAddr sp + 56) (by omega) hpc30 dec_2655
        (by rw [hr30 .x6 (by decide), hr29 .x6 (by decide), hx6_28v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56w.1 hf_56w.2.1 hf_56w.2.2
      obtain ⟨s32, r32, hpc32, hm32, hr32⟩ := step_j_ex (regions := regions) (idx := 2656) (target := lbl_sd_trim_d) (by omega) hpc31 dec_2656
        (pc_jal_bwd (idx := 2656) (off := 2097004) (target := 2619) (by decide) (by decide) (by omega) (by omega))
      have hm30_27 : s30.mem = s27.mem := hm30.trans (hm29.trans hm28)
      have hmem_27_32 : MemExcept s27 s32 (TrimMod dlay sp) := fun a ha hne => by
        rw [rdW_of_mem_eq hm32, hsd31_ne a ha (fun h => hne (Or.inr (Or.inr h))), rdW_of_mem_eq hm30_27]
      have hmem_s_32 : MemExcept s s32 (TrimMod dlay sp) := hmem_s_27.trans hmem_27_32
      have hregs32 : FPRegs dlay.toFPLayout s32 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr32 r).trans ((hr31 r).trans ((hr30 r hne).trans (hr29 r hne)))) hregs28
      have hhdr32' : FrameHdr dlay sp ret 1 base stop b1 cut rep s32 := by
        have hkeep : ∀ off < 56, rdW s32 (dlay.frameAddr sp + off) = rdW s (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_s_32 _ (by unfold FPSlideDualLayout.frameAddr; omega)
            (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega))
        exact ⟨(hkeep 0 (by decide)).trans hhdr.hret, (hkeep 8 (by decide)).trans hhdr.hmode,
               (hkeep 16 (by decide)).trans hhdr.hbase, (hkeep 24 (by decide)).trans hhdr.hstop,
               (hkeep 32 (by decide)).trans hhdr.hb1, (hkeep 40 (by decide)).trans hhdr.hcut,
               (hkeep 48 (by decide)).trans hhdr.hrep⟩
      have h56_32 : rdW s32 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (cut - rem') := by
        rw [rdW_of_mem_eq hm32, hsd31_eq, hx28_30, show cur + 1 = cut - rem' by dsimp [cur]; omega]
      obtain ⟨sf, trimBase, rf, htlo, hthi, hregsf, hmemf, h56f, htrf, houtf⟩ :=
        ih s32 (by omega) hpc32 hregs32
          ((hmem_s_32 _ (by omega) (not_trimMod_db_ne56 dlay (by omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans hsp_w)
          hhdr32' h56_32
          (fun j hj => (getS_congr fun l hl => hmem_s_32 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega)
            (not_trimMod_dAddr dlay hj hl)).trans (hD j hj))
      have hgs_cur := trim_cmp_ge_gsSqR hdet hcur_k (by omega : stop - 1 < k)
        (hD_err cur hcur_k).2.2.1 (hD_err (stop - 1) (by omega)).2.2.2 hge
      have hiter := ((((((hrun_s_26.thenDo (GuardedRunsLe.of_exact r27)).thenDo r28).thenDo
        (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo
        (GuardedRunsLe.of_exact r31)).thenDo (GuardedRunsLe.of_exact r32)).mono
        (by omega : _ ≤ 140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
        (by omega : _ ≤ 140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
      have hcy_all : (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) +
          (35 + rem' * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ≤
          35 + (rem' + 1) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) := by ring_nf; omega
      refine ⟨sf, trimBase, (hiter.thenDo rf).mono hcy_all hcy_all, by omega, hthi, hregsf, hmem_s_32.trans hmemf, h56f, ?_, houtf⟩
      intro j hj1 hj2
      by_cases hj_first : j = cur
      · subst hj_first; exact hgs_cur
      · exact htrf j (by dsimp [cur] at hj1 hj_first; omega) hj2

-- =====================================================================
-- 4. Parameterized Generic Frame Engine (`ChildRunner` & `run_sd_frame`)
-- =====================================================================

/-- Abstract specification for a child call to `lbl_fp_slide_run` (`rep = 1`) at stack depth `sp + 1`
on any sub-block of size `2 ≤ cstop - ca ≤ b1`. Instantiated by Level 0 for Level 1, and by Level 0/1 for Level 2! -/
def ChildRunner {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (b1 sp cyChild : Nat) : Prop :=
  ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {cmode ca cstop cret : Nat} {frs : Fin 2 → SDBoundaries} {s : State},
    (cmode = 0 ∨ cmode = 1) → 2 ≤ cstop - ca → cstop - ca ≤ b1 → cstop ≤ k →
    4096 + 4 * cret < 2 ^ 64 →
    StackDisjoint cmode ca cstop (sp + 1) frs →
    SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
    s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run) →
    s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * cret) →
    s.getReg .x10 = BitVec.ofNat 64 cmode →
    s.getReg .x11 = BitVec.ofNat 64 ca →
    s.getReg .x12 = BitVec.ofNat 64 cstop →
    s.getReg .x13 = BitVec.ofNat 64 1 →
    FPRegs dlay.toFPLayout s →
    SDStatic dlay s →
    HasSDStack dlay (sp + 1) frs s →
    (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
    (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
    (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf cyChild cyChild ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * cret) ∧
      FPRegs dlay.toFPLayout sf ∧
      SDStatic dlay sf ∧
      HasSDStack dlay (sp + 1) frs sf ∧
      MemExcept s sf (SlideRunMod dlay (sp + 1)) ∧
      SameRowLat Rf B0 ∧
      FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      DirtyTrack dlay 993 1000 (sp + 1) frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ ca ∨ cstop ≤ m) → SpanOrDropB 9916 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ ca ∨ cstop ≤ m ∨ m = if cmode = 0 then ca + 1 else cstop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (cmode = 0 → PrimalCleanFP 9919 10000 Rf ca cstop) ∧
      (cmode = 1 → DualCleanFP 9919 10000 Rf ca cstop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j)

/-- Helper: compose `DirtyTrack` over a child step that preserves `bD` on ancestor frame boundaries. -/
private theorem dirtyTrack_compose_frame {regions : MemoryRegions} {k inL outL sp mode base stop : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 2 → SDBoundaries}
    {R0 R1 R2 : Fin k → Fin k → Int} {s0 s1 s2 : State}
    (hdisj : StackDisjoint mode base stop sp frs)
    (hdt1 : DirtyTrack dlay 993 1000 sp frs R0 R1 s0 s1)
    (hdt2 : DirtyTrack dlay 993 1000 sp frs R1 R2 s1 s2)
    (hbD2 : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
      bD (gramMat R2) m ≤ bD (gramMat R1) m) :
    DirtyTrack dlay 993 1000 sp frs R0 R2 s0 s2 := fun slot hsl => by
  obtain ⟨h1a, h0a⟩ := hdt1 slot hsl
  obtain ⟨h1b, h0b⟩ := hdt2 slot hsl
  refine ⟨fun h => h1b (h1a h), fun h0 => ?_⟩
  rcases h0a h0 with ⟨hz1, hsp1⟩ | ⟨h1_1, r, hr, hbd, hdrop1⟩
  · rcases h0b hz1 with ⟨hz2, hsp2⟩ | ⟨h1_2, r, hr, hbd, hdrop2⟩
    · exact Or.inl ⟨hz2, fun r hr hbd => ⟨(hsp2 r hr hbd).1.trans (hsp1 r hr hbd).1, (hsp1 r hr hbd).2.trans (hsp2 r hr hbd).2⟩⟩
    · exact Or.inr ⟨h1_2, r, hr, hbd, by rwa [(hsp1 r hr hbd).1] at hdrop2⟩
  · refine Or.inr ⟨h1b h1_1, r, hr, hbd, ?_⟩
    have hd_fr := hdisj slot hsl
    have hcase : r ≤ base ∨ stop ≤ r ∨ r = if mode = 0 then base + 1 else stop - 1 := by
      rcases hbd with rfl | rfl | rfl; exact hd_fr.1; exact hd_fr.2.1; exact hd_fr.2.2
    have := hbD2 r hr hcase; omega

/-- Helper: compose `SpanOrDropB 9916 10000` when second step never increases `bD` on outer indices. -/
private theorem spanOrDropB_compose_le {k m : Nat} {R0 R1 R2 : Fin k → Fin k → Int} (hm : m ≤ k)
    (hs1 : SpanOrDropB 9916 10000 R0 R1 m hm)
    (hs2 : SpanOrDropB 9916 10000 R1 R2 m hm)
    (hle2 : bD (gramMat R2) m ≤ bD (gramMat R1) m) :
    SpanOrDropB 9916 10000 R0 R2 m hm := by
  rcases hs1 with ⟨heq1, hsp1⟩ | hdrop1
  · rcases hs2 with ⟨heq2, hsp2⟩ | hdrop2
    · exact Or.inl ⟨heq2.trans heq1, hsp1.trans hsp2⟩
    · exact Or.inr (by rwa [heq1] at hdrop2)
  · exact Or.inr (by omega)

/-- Helper: lift `StackDisjoint` from parent `(mode, base, stop)` at `sp` to child `(cmode, ca, cstop)` at `sp + 1`! -/
private theorem stackDisjoint_child {sp mode base stop cut cmode ca cstop : Nat}
    {frs frs' : Fin 2 → SDBoundaries}
    (hsp : sp < 2)
    {hb_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 2, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hca_ge : base ≤ ca) (hcstop_le : cstop ≤ stop)
    (htgt_ok : (if mode = 0 then base + 1 else stop - 1) ≤ ca ∨
               cstop ≤ (if mode = 0 then base + 1 else stop - 1) ∨
               (if mode = 0 then base + 1 else stop - 1) = (if cmode = 0 then ca + 1 else cstop - 1))
    (hcut_ok : cut ≤ ca ∨ cstop ≤ cut ∨ cut = (if cmode = 0 then ca + 1 else cstop - 1)) :
    StackDisjoint cmode ca cstop (sp + 1) frs' := by
  intro sl hsl
  by_cases heq : sl.val = sp
  · have hsl_eq : sl = ⟨sp, hsp⟩ := Fin.ext heq
    rw [hsl_eq, hfrs_sp]
    exact ⟨Or.inl hca_ge, hcut_ok, Or.inr (Or.inl hcstop_le)⟩
  · have hsl_lt : sl.val < sp := by omega
    rw [hfrs_lt sl hsl_lt]
    have hp := hdisj_p sl hsl_lt
    have h1 : ∀ x, (x ≤ base ∨ stop ≤ x ∨ x = if mode = 0 then base + 1 else stop - 1) →
        x ≤ ca ∨ cstop ≤ x ∨ x = if cmode = 0 then ca + 1 else cstop - 1 := fun x hx => by
      rcases hx with h | h | rfl
      · exact Or.inl (le_trans h hca_ge)
      · exact Or.inr (Or.inl (le_trans hcstop_le h))
      · exact htgt_ok
    exact ⟨h1 _ hp.1, h1 _ hp.2.1, h1 _ hp.2.2⟩

/-- Helper: extract strict `bD[base]*bD[cut]*bD[stop]` drop OR full cleanliness preservation from `dirty` flag! -/
private theorem dirty_branch_of_track {regions : MemoryRegions} {k inL outL sp base cut stop : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs' : Fin 2 → SDBoundaries}
    {R0 R1 : Fin k → Fin k → Int} {s0 s1 : State}
    (hdet0 : (Matrix.of R0).det ≠ 0) (hdet1 : (Matrix.of R1).det ≠ 0)
    (hsp : sp < 2) (hb_le : base ≤ k) (hc_le : cut ≤ k) (hs_le : stop ≤ k)
    {hb_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, hb_lt⟩)
    (hdir0 : rdW s0 (dlay.frameDirty sp) = BitVec.ofNat 64 0)
    (hdt : DirtyTrack dlay 993 1000 (sp + 1) frs' R0 R1 s0 s1)
    (hleB : bD (gramMat R1) base ≤ bD (gramMat R0) base)
    (hleC : bD (gramMat R1) cut ≤ bD (gramMat R0) cut)
    (hleS : bD (gramMat R1) stop ≤ bD (gramMat R0) stop) :
    (rdW s1 (dlay.frameDirty sp) = BitVec.ofNat 64 0 →
      (bD (gramMat R1) base = bD (gramMat R0) base ∧ PrefixSpanEqB R0 R1 base hb_le) ∧
      (bD (gramMat R1) cut = bD (gramMat R0) cut ∧ PrefixSpanEqB R0 R1 cut hc_le) ∧
      (bD (gramMat R1) stop = bD (gramMat R0) stop ∧ PrefixSpanEqB R0 R1 stop hs_le)) ∧
    (rdW s1 (dlay.frameDirty sp) ≠ BitVec.ofNat 64 0 →
      (1000 : Int) * (bD (gramMat R1) base * bD (gramMat R1) cut * bD (gramMat R1) stop) <
        (993 : Int) * (bD (gramMat R0) base * bD (gramMat R0) cut * bD (gramMat R0) stop)) := by
  have htr := (hdt ⟨sp, hsp⟩ (by simp)).2 hdir0
  rw [hfrs_sp] at htr
  constructor
  · intro hz
    rcases htr with ⟨_, hpres⟩ | ⟨h1, _⟩
    · exact ⟨hpres base hb_le (Or.inl rfl), hpres cut hc_le (Or.inr (Or.inl rfl)), hpres stop hs_le (Or.inr (Or.inr rfl))⟩
    · rw [hz] at h1; exact absurd h1 (by decide)
  · intro hne
    rcases htr with ⟨hz, _⟩ | ⟨_, r, hr, hbd, hdrop⟩
    · exact absurd hz hne
    · refine bD_triple_drop hdet0 hdet1 hb_le hc_le hs_le hleB hleC hleS ?_
      rcases hbd with rfl | rfl | rfl
      · exact Or.inl hdrop
      · exact Or.inr (Or.inl hdrop)
      · exact Or.inr (Or.inr hdrop)

/-- Verified Phase 1 loop (`lbl_sd_p1_lp = 2495..2520`): runs child calls for `i = cur` down to `b1 + 1`. -/
private theorem run_sd_p1_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {sp ret mode base stop b1 cut rep cyChild : Nat}
    {frs frs' : Fin 2 → SDBoundaries}
    (hsp : sp < 2) (hmode : mode = 0 ∨ mode = 1) (hb1_2 : 2 ≤ b1)
    (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ 2 * b1) (hstop : stop ≤ k)
    (hcut : cut = if mode = 0 then base + b1 else stop - b1)
    {hb_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 2, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hchild : ChildRunner dlay p B0 b1 sp cyChild) :
    ∀ (rem : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      b1 + rem < stop - base →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p1_lp) →
      FPRegs dlay.toFPLayout s →
      SDStatic dlay s →
      HasSDStack dlay (sp + 1) frs' s →
      FrameHdr dlay sp ret mode base stop b1 cut rep s →
      rdW s (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (b1 + rem) →
      rdW s (dlay.frameDirty sp) = BitVec.ofNat 64 0 →
      (mode = 0 → PrimalCleanFP 9919 10000 R base cut ∧
        ∀ r, b1 + rem < r → r < stop - base → DualCleanFP 9919 10000 R cut (base + r + 1)) →
      (mode = 1 → DualCleanFP 9919 10000 R cut stop ∧
        ∀ r, b1 + rem < r → r < stop - base → PrimalCleanFP 9919 10000 R (stop - 1 - r) cut) →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf (30 + rem * (70 + cyChild)) (30 + rem * (70 + cyChild)) ∧
        FPRegs dlay.toFPLayout sf ∧
        SDStatic dlay sf ∧
        HasSDStack dlay (sp + 1) frs' sf ∧
        FrameHdr dlay sp ret mode base stop b1 cut rep sf ∧
        MemExcept s sf (SlideRunMod dlay sp) ∧
        SameRowLat Rf B0 ∧
        FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        DirtyTrack dlay 993 1000 sp frs R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9916 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        ((sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) ∧
            (1000 : Int) * (bD (gramMat Rf) base * bD (gramMat Rf) cut * bD (gramMat Rf) stop) <
              (993 : Int) * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop)) ∨
         (sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p2_init) ∧
            sf.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) ∧
            rdW sf (dlay.frameDirty sp) = BitVec.ofNat 64 0 ∧
            (mode = 0 → PrimalCleanFP 9919 10000 Rf base cut ∧
              ∀ r, b1 < r → r < stop - base → DualCleanFP 9919 10000 Rf cut (base + r + 1)) ∧
            (mode = 1 → DualCleanFP 9919 10000 Rf cut stop ∧
              ∀ r, b1 < r → r < stop - base → PrimalCleanFP 9919 10000 Rf (stop - 1 - r) cut))) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hdb_lt := dlay.db_lt_pow64
  have hf_8r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 1 < 52 by omega)
  have hf_16r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 2 < 52 by omega)
  have hf_24r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 3 < 52 by omega)
  have hf_32r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 4 < 52 by omega)
  have hf_40r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 5 < 52 by omega)
  have hf_56w := dlay.dbHdr_ok.word (show 32 + 10 * sp + 7 < 52 by omega)
  have hf_56r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 7 < 52 by omega)
  have hf_64r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 8 < 52 by omega)
  have ha8 : dlay.db + 8 * (32 + 10 * sp + 1) = dlay.frameAddr sp + 8 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha32 : dlay.db + 8 * (32 + 10 * sp + 4) = dlay.frameAddr sp + 32 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha40 : dlay.db + 8 * (32 + 10 * sp + 5) = dlay.frameAddr sp + 40 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha64 : dlay.db + 8 * (32 + 10 * sp + 8) = dlay.frameDirty sp := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
  rw [ha8] at hf_8r; rw [ha16] at hf_16r; rw [ha24] at hf_24r; rw [ha32] at hf_32r; rw [ha40] at hf_40r; rw [ha56] at hf_56w hf_56r; rw [ha64] at hf_64r
  intro rem
  induction rem with
  | zero =>
    intro R MU D s hlt hlat hinv hpc hregs hst hstk hhdr h56 hdir0 hcl0 hcl1 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 2495) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_2495
      (pc_jal_bwd (idx := 2495) (off := 2094848) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2496) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_2496
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 2497) (addr := dlay.frameAddr sp + 32) (by omega) hpc2 dec_2497
      (by rw [hr2 .x6 (by decide), hx6_1v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
      hf_32r.1 hf_32r.2.1 hf_32r.2.2 (by decide)
    have hge_ok : ¬ BitVec.slt (s3.getReg .x29) (s3.getReg .x28) := by
      rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hb1, hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56, Nat.add_zero]
      intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mp hlt; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 2498) (target := lbl_sd_p2_init) (by omega) hpc3 dec_2498
      (Or.inl ⟨hge_ok, pc_branch_fwd (idx := 2498) (off := 92) (target := 2521) (by decide) (by omega)⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    exact ⟨s4, R, MU, D,
      (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      hregs4, sdStatic_of_mem_eq hst hm4_s, hasSDStack_of_mem_eq hstk hm4_s, hhdr.of_mem_eq hm4_s,
      MemExcept.of_mem_eq hm4_s _, hlat, hinv,
      fun _ _ => ⟨fun h => (rdW_of_mem_eq hm4_s _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm4_s _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R r hr⟩⟩⟩,
      fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R m hm⟩, fun _ _ _ => le_rfl,
      Or.inr ⟨hpc4, (hr4 .x6).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans hx6_1v)),
        (rdW_of_mem_eq hm4_s _).trans hdir0, by simpa only [Nat.add_zero] using hcl0, by simpa only [Nat.add_zero] using hcl1⟩,
      fun r c hr hc => by rw [getS_of_mem_eq hm4_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm4_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm4_s]; exact hMU i j hi hij⟩
  | succ rem' ih =>
    intro R MU D s hlt hlat hinv hpc hregs hst hstk hhdr h56 hdir0 hcl0 hcl1 hB hD hMU
    let i := b1 + (rem' + 1)
    have hi_gt : b1 < i := by dsimp [i]; omega
    have hi_lt : i < stop - base := hlt
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 2495) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_2495
      (pc_jal_bwd (idx := 2495) (off := 2094848) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2496) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_2496
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 2497) (addr := dlay.frameAddr sp + 32) (by omega) hpc2 dec_2497
      (by rw [hr2 .x6 (by decide), hx6_1v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
      hf_32r.1 hf_32r.2.1 hf_32r.2.2 (by decide)
    have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 i := by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56]
    have hx29_3v : s3.getReg .x29 = BitVec.ofNat 64 b1 := by rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hb1]
    have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans hx6_1v)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 2498) (target := 2499) (by omega) hpc3 dec_2498
      (Or.inr ⟨by rw [hx29_3v, hx28_3]; exact (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mpr hi_gt, rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (idx := 2499) (addr := dlay.frameAddr sp + 8) (by omega) hpc4 dec_2499
      (by rw [(hr4 .x6).trans hx6_3, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hx7_5v : s5.getReg .x7 = BitVec.ofNat 64 mode := by rw [hx7_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hhdr.hmode]
    have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr5 .x6 (by decide)).trans ((hr4 .x6).trans hx6_3)
    have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 i := (hr5 .x28 (by decide)).trans ((hr4 .x28).trans hx28_3)
    have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 r hne.1).trans ((hr4 r).trans ((hr3 r hne.2.2).trans (hr2 r hne.2.1)))) hregs1
    -- Branch to setup child args `(cmode, ca, cstop)` reaching `lbl_sd_p1_call (2512)`
    let cmode : Nat := if mode = 0 then 1 else 0
    let ca : Nat := if mode = 0 then cut else stop - 1 - i
    let cstop : Nat := if mode = 0 then base + i + 1 else cut
    have hsetup : ∃ s11 : State, GuardedRunsLe regions s5 s11 8 8 ∧
        s11.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p1_call) ∧ s11.mem = s5.mem ∧
        FPRegs dlay.toFPLayout s11 ∧
        s11.getReg .x10 = BitVec.ofNat 64 cmode ∧
        s11.getReg .x11 = BitVec.ofNat 64 ca ∧
        s11.getReg .x12 = BitVec.ofNat 64 cstop := by
      rcases hmode with rfl | rfl
      · -- mode = 0: 2500 not taken -> 2501..2506 -> 2512
        obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_bne_ex (regions := regions) (idx := 2500) (target := 2501) (by omega) hpc5 dec_2500
          (Or.inr ⟨by rw [hx7_5v, getReg_x0], rfl⟩)
        obtain ⟨t7, rt7, hpct7, hmt7, hx10_7, hrt7⟩ := step_li_nat_ex (regions := regions) (idx := 2501) (rd := .x10) (rd_nat := 1) (by omega) hpct6 dec_2501 (by decide) (by decide) (by decide)
        obtain ⟨t8, rt8, hpct8, hmt8, hx11_8, hrt8⟩ := step_ld_ex (idx := 2502) (addr := dlay.frameAddr sp + 40) (by omega) hpct7 dec_2502
          (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
          hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
        obtain ⟨t9, rt9, hpct9, hmt9, hx12_9, hrt9⟩ := step_ld_ex (idx := 2503) (addr := dlay.frameAddr sp + 16) (by omega) hpct8 dec_2503
          (by rw [hrt8 .x6 (by decide), hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
          hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
        obtain ⟨t10, rt10, hpct10, hmt10, hx12_10, hrt10⟩ := step_add_nat_ex (regions := regions) (idx := 2504) (by omega) hpct9 dec_2504
          (by rw [hx12_9, rdW_of_mem_eq (hmt8.trans (hmt7.trans (hmt6.trans hm5_s))), hhdr.hbase])
          ((hrt9 .x28 (by decide)).trans ((hrt8 .x28 (by decide)).trans ((hrt7 .x28 (by decide)).trans ((hrt6 .x28).trans hx28_5)))) (by decide)
        obtain ⟨t11, rt11, hpct11, hmt11, hx12_11, hrt11⟩ := step_addi_nat_ex (regions := regions) (idx := 2505) (rd := .x12) (off := 1) (by omega) hpct10 dec_2505 hx12_10 (by decide) (by decide) (by decide)
        obtain ⟨t12, rt12, hpct12, hmt12, hrt12⟩ := step_j_ex (regions := regions) (idx := 2506) (target := lbl_sd_p1_call) (by omega) hpct11 dec_2506
          (pc_jal_fwd (idx := 2506) (off := 24) (target := 2512) (by decide) (by omega))
        have hregs12 : FPRegs dlay.toFPLayout t12 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt12 r).trans ((hrt11 r hne.2.2).trans ((hrt10 r hne.2.2).trans ((hrt9 r hne.2.2).trans ((hrt8 r hne.2.1).trans ((hrt7 r hne.1).trans (hrt6 r))))))) hregs5
        exact ⟨t12, (((((((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).thenDo
          (GuardedRunsLe.of_exact rt9)).thenDo (GuardedRunsLe.of_exact rt10)).thenDo (GuardedRunsLe.of_exact rt11)).thenDo
          (GuardedRunsLe.of_exact rt12)).mono (by omega) (by omega),
          hpct12, hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans hmt6))))), hregs12,
          (hrt12 .x10).trans ((hrt11 .x10 (by decide)).trans ((hrt10 .x10 (by decide)).trans ((hrt9 .x10 (by decide)).trans ((hrt8 .x10 (by decide)).trans hx10_7)))),
          (hrt12 .x11).trans ((hrt11 .x11 (by decide)).trans ((hrt10 .x11 (by decide)).trans ((hrt9 .x11 (by decide)).trans (by dsimp [ca]; rw [hx11_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_s)), hhdr.hcut])))),
          (hrt12 .x12).trans hx12_11⟩
      · -- mode = 1: 2500 taken -> 2507..2511 -> 2512
        obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_bne_ex (regions := regions) (idx := 2500) (target := lbl_sd_p1_dual) (by omega) hpc5 dec_2500
          (Or.inl ⟨by rw [hx7_5v, getReg_x0]; decide, pc_branch_fwd (idx := 2500) (off := 28) (target := 2507) (by decide) (by omega)⟩)
        obtain ⟨t7, rt7, hpct7, hmt7, hx10_7, hrt7⟩ := step_li_nat_ex (regions := regions) (idx := 2507) (rd := .x10) (rd_nat := 0) (by omega) hpct6 dec_2507 (by decide) (by decide) (by decide)
        obtain ⟨t8, rt8, hpct8, hmt8, hx11_8, hrt8⟩ := step_ld_ex (idx := 2508) (addr := dlay.frameAddr sp + 24) (by omega) hpct7 dec_2508
          (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
          hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
        obtain ⟨t9, rt9, hpct9, hmt9, hx11_9, hrt9⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 2509) (a := stop) (off := 1) (by omega) hpct8 dec_2509
          (by rw [hx11_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_s)), hhdr.hstop]) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
        obtain ⟨t10, rt10, hpct10, hmt10, hx11_10, hrt10⟩ := step_sub_nat_ex (regions := regions) (idx := 2510) (by omega) hpct9 dec_2510 hx11_9
          ((hrt9 .x28 (by decide)).trans ((hrt8 .x28 (by decide)).trans ((hrt7 .x28 (by decide)).trans ((hrt6 .x28).trans hx28_5)))) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
        obtain ⟨t11, rt11, hpct11, hmt11, hx12_11, hrt11⟩ := step_ld_ex (idx := 2511) (addr := dlay.frameAddr sp + 40) (by omega) hpct10 dec_2511
          (by rw [hrt10 .x6 (by decide), hrt9 .x6 (by decide), hrt8 .x6 (by decide), hrt7 .x6 (by decide), hrt6 .x6, hx6_5,
                  show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
          hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
        have hregs11 : FPRegs dlay.toFPLayout t11 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt11 r hne.2.2).trans ((hrt10 r hne.2.1).trans ((hrt9 r hne.2.1).trans ((hrt8 r hne.2.1).trans ((hrt7 r hne.1).trans (hrt6 r)))))) hregs5
        exact ⟨t11, ((((((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).thenDo
          (GuardedRunsLe.of_exact rt9)).thenDo (GuardedRunsLe.of_exact rt10)).thenDo (GuardedRunsLe.of_exact rt11)).mono (by omega) (by omega),
          hpct11, hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans hmt6)))), hregs11,
          (hrt11 .x10 (by decide)).trans ((hrt10 .x10 (by decide)).trans ((hrt9 .x10 (by decide)).trans ((hrt8 .x10 (by decide)).trans hx10_7))),
          (hrt11 .x11 (by decide)).trans hx11_10,
          by dsimp [cstop]; rw [hx12_11, rdW_of_mem_eq (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans (hmt6.trans hm5_s))))), hhdr.hcut]⟩
    obtain ⟨s11, r_setup, hpc11, hm11_5, hregs11, hx10_11, hx11_11, hx12_11⟩ := hsetup
    have hm11_s : s11.mem = s.mem := hm11_5.trans hm5_s
    -- 2512: ADDI x13, x0, 1; 2513: JAL x1, lbl_fp_slide_run (ret = 2514)
    obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_li_nat_ex (regions := regions) (idx := 2512) (rd := .x13) (rd_nat := 1) (by omega) hpc11 dec_2512 (by decide) (by decide) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regions) (idx := 2513) (target := lbl_fp_slide_run) (by omega) hpc12 dec_2513
      (pc_jal_bwd (idx := 2513) (off := 2096908) (target := 2452) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm13_s : s13.mem = s.mem := hm13.trans (hm12.trans hm11_s)
    have hregs13 : FPRegs dlay.toFPLayout s13 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr13 r hne.1).trans (hr12 r hne.2)) hregs11
    have hdisj_c : StackDisjoint cmode ca cstop (sp + 1) frs' :=
      stackDisjoint_child hsp hfrs_lt hfrs_sp hdisj_p
        (by dsimp [ca]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [cmode, ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
            · left; omega
            · right; left; omega)
        (by dsimp [cmode, ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
            · left; omega
            · right; left; omega)
    obtain ⟨s14, R1, MU1, D1, r14, hpc14, hregs14, hst14, hstk14, hmem14, hlat1, hinv1, hdt1, hsod1, hbD1, hcl0_1, hcl1_1, hB14, hD14, hMU14⟩ :=
      hchild R MU D (cmode := cmode) (ca := ca) (cstop := cstop) (cret := 2514) (frs := frs')
        (by dsimp [cmode]; split_ifs <;> simp)
        (by dsimp [ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by omega) hdisj_c hlat hinv hpc13 hx1_13
        ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans hx10_11))
        ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans hx11_11))
        ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans hx12_11))
        ((hr13 .x13 (by decide)).trans hx13_12) hregs13
        (sdStatic_of_mem_eq hst hm13_s) (hasSDStack_of_mem_eq hstk hm13_s)
        (fun r c hr hc => by rw [getS_of_mem_eq hm13_s]; exact hB r c hr hc)
        (fun j hj => by rw [getS_of_mem_eq hm13_s]; exact hD j hj)
        (fun i j hi hij => by rw [getS_of_mem_eq hm13_s]; exact hMU i j hi hij)
    have hmem_s_14 : MemExcept s s14 (SlideRunMod dlay (sp + 1)) := (MemExcept.of_mem_eq hm13_s _).trans hmem14
    have hhdr14 : FrameHdr dlay sp ret mode base stop b1 cut rep s14 :=
      FrameHdr.of_memExcept_slide (by omega) hsp hhdr hmem_s_14
    have h56_14 : rdW s14 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 i :=
      (hmem_s_14 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_slideRunMod_frame_nonDirty dlay (by omega) (by omega) (by decide))).trans h56
    -- 2514: call_load_fp; 2515: LD x7, 64(x6); 2516: BNE x7, x0, lbl_sd_frame_start
    obtain ⟨s15, r15, hpc15, hm15, hregs15, _, hx6_15, _⟩ := call_load_fp dlay (idx := 2514) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc14 dec_2514
      (pc_jal_bwd (idx := 2514) (off := 2094772) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs14 hstk14.hsp_w
    have hx6_15v : s15.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_15
    obtain ⟨s16, r16, hpc16, hm16, hx7_16, hr16⟩ := step_ld_ex (idx := 2515) (addr := dlay.frameDirty sp) (by omega) hpc15 dec_2515
      (by rw [hx6_15v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hf_64r.1 hf_64r.2.1 hf_64r.2.2 (by decide)
    have hm16_14 : s16.mem = s14.mem := hm16.trans hm15
    have hregs16 : FPRegs dlay.toFPLayout s16 := FPRegs.of_sregs (fun r hr =>
      hr16 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs15
    have hdt_s_14 : DirtyTrack dlay 993 1000 (sp + 1) frs' R R1 s s14 :=
      dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm13_s _) hdt1
    have hdt_s_14_p : DirtyTrack dlay 993 1000 sp frs R R1 s s14 := fun sl hsl => by
      have h := hdt_s_14 sl (by omega); rwa [hfrs_lt sl hsl] at h
    have hcut_le : cut ≤ k := by
      rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega
    have hbD1_all : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat R1) m ≤ bD (gramMat R) m := fun m hm hcase =>
      hbD1 m hm (by
        dsimp [cmode, ca, cstop]
        rcases hmode with rfl | rfl <;> rcases hcase with h | h | h | h <;>
          simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inl (by omega)))
    have hdir_br := dirty_branch_of_track hinv.hdet hinv1.hdet hsp (by omega) hcut_le hstop hfrs_sp hdir0 hdt_s_14
      (hbD1_all base (by omega) (Or.inl le_rfl)) (hbD1_all cut hcut_le (Or.inr (Or.inr (Or.inl rfl))))
      (hbD1_all stop hstop (Or.inr (Or.inl le_rfl)))
    have hrun_step : GuardedRunsLe regions s s16 (64 + cyChild) (64 + cyChild) := by
      have h1 := (((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r_setup).thenDo
        (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo r14
      exact ((h1.thenDo r15).thenDo (GuardedRunsLe.of_exact r16)).mono (by omega) (by omega)
    by_cases hdz : rdW s14 (dlay.frameDirty sp) = BitVec.ofNat 64 0
    · -- Clean (`dirty = 0`): 2516 not taken -> decrement `fp[56]` -> jump to `2495` -> apply `ih`!
      obtain ⟨s17, r17, hpc17, hm17, hr17⟩ := step_bne_ex (regions := regions) (idx := 2516) (target := 2517) (by omega) hpc16 dec_2516
        (Or.inr ⟨by rw [hx7_16, rdW_of_mem_eq hm15, hdz, getReg_x0], rfl⟩)
      have hx6_17 : s17.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr17 .x6).trans ((hr16 .x6 (by decide)).trans hx6_15v)
      obtain ⟨s18, r18, hpc18, hm18, hx28_18, hr18⟩ := step_ld_ex (idx := 2517) (addr := dlay.frameAddr sp + 56) (by omega) hpc17 dec_2517
        (by rw [hx6_17, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
      obtain ⟨s19, r19, hpc19, hm19, hx28_19, hr19⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 2518) (a := i) (off := 1) (by omega) hpc18 dec_2518
        (by rw [hx28_18, rdW_of_mem_eq (hm17.trans hm16_14), h56_14]) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
      obtain ⟨s20, r20, hpc20, hsd20_eq, hsd20_ne, hr20⟩ := step_sd_ex (idx := 2519) (addr := dlay.frameAddr sp + 56) (by omega) hpc19 dec_2519
        (by rw [hr19 .x6 (by decide), hr18 .x6 (by decide), hx6_17, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56w.1 hf_56w.2.1 hf_56w.2.2
      obtain ⟨s21, r21, hpc21, hm21, hr21⟩ := step_j_ex (regions := regions) (idx := 2520) (target := lbl_sd_p1_lp) (by omega) hpc20 dec_2520
        (pc_jal_bwd (idx := 2520) (off := 2097052) (target := 2495) (by decide) (by decide) (by omega) (by omega))
      have hm19_14 : s19.mem = s14.mem := hm19.trans (hm18.trans (hm17.trans hm16_14))
      have hmem_14_21 : MemExcept s14 s21 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by
        rw [rdW_of_mem_eq hm21, hsd20_ne a ha hne, rdW_of_mem_eq hm19_14]
      have hmem_s_21 : MemExcept s s21 (SlideRunMod dlay sp) :=
        (hmem_s_14.mono fun _ => slideRunMod_mono_sp dlay (by omega)).trans
          (hmem_14_21.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange; omega⟩))
      have hregs21 : FPRegs dlay.toFPLayout s21 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr21 r).trans ((hr20 r).trans ((hr19 r hne).trans ((hr18 r hne).trans (hr17 r))))) hregs16
      have hst21 : SDStatic dlay s21 := sdStatic_of_loopMod hst14 (hmem_14_21.mono fun _ h => by
        rw [h]; exact slideRunMod_to_sdLoopMod dlay (Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)))
      have hstk21 : HasSDStack dlay (sp + 1) frs' s21 := by
        have hkeep : ∀ a, a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s21 a = rdW s14 a := fun a hne ha => hmem_14_21 a ha hne
        exact ⟨hstk14.hsp_le,
          (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk14.hsp_w,
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hbase sl hsl),
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hstop sl hsl),
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hcut sl hsl)⟩
      have hhdr21 : FrameHdr dlay sp ret mode base stop b1 cut rep s21 := by
        have hkeep : ∀ off < 56, rdW s21 (dlay.frameAddr sp + off) = rdW s14 (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_14_21 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
        exact ⟨(hkeep 0 (by decide)).trans hhdr14.hret, (hkeep 8 (by decide)).trans hhdr14.hmode,
               (hkeep 16 (by decide)).trans hhdr14.hbase, (hkeep 24 (by decide)).trans hhdr14.hstop,
               (hkeep 32 (by decide)).trans hhdr14.hb1, (hkeep 40 (by decide)).trans hhdr14.hcut,
               (hkeep 48 (by decide)).trans hhdr14.hrep⟩
      have hdir21 : rdW s21 (dlay.frameDirty sp) = BitVec.ofNat 64 0 :=
        (hmem_14_21 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          (by unfold FPSlideDualLayout.frameDirty; omega)).trans hdz
      -- Apply Domino preservation for P0 and all earlier P1!
      obtain ⟨⟨_, hspB⟩, ⟨_, hspC⟩, ⟨_, hspS⟩⟩ := hdir_br.1 hdz
      have hcl0_next : mode = 0 → PrimalCleanFP 9919 10000 R1 base cut ∧
          ∀ r, b1 + rem' < r → r < stop - base → DualCleanFP 9919 10000 R1 cut (base + r + 1) := fun hm0 => by
        subst hm0; obtain ⟨hp0, hdu⟩ := hcl0 rfl
        have hcut0 : cut = base + b1 := by simp [hcut]
        have hp0' := primalCleanFP_of_prefixSpanEqB hinv.hdet hinv1.hdet (by omega) (by omega) hspB hspC
          (hbD1_all (base + 1) (by omega) (Or.inr (Or.inr (Or.inr rfl)))) hp0
        refine ⟨hp0', fun r hr1 hr2 => ?_⟩
        by_cases hri : r = i
        · subst hri; simpa only [cmode, ca, cstop, ↓reduceIte] using hcl1_1 rfl
        · have hdom := fp_dual_domino_down hinv.hdet hinv1.hdet (lo := cut) (rLo := base + i + 1) (rHi := stop)
            (by dsimp [i]; omega) (by dsimp [i]; omega) hstop hspC hspS
            (fun m hm1 hm2 => by
              have := hdu (m - base) (by dsimp [i] at hm1 ⊢; omega) (by omega)
              simpa only [show base + (m - base) + 1 = m + 1 by omega] using this)
            (fun m hm1 hm2 => hsod1 m (by omega) (Or.inr (by simp only [cstop, ↓reduceIte]; omega)))
          exact hdom.2 (base + r) (by dsimp [i] at hr1 hri ⊢; omega) (by omega)
      have hcl1_next : mode = 1 → DualCleanFP 9919 10000 R1 cut stop ∧
          ∀ r, b1 + rem' < r → r < stop - base → PrimalCleanFP 9919 10000 R1 (stop - 1 - r) cut := fun hm1 => by
        subst hm1; obtain ⟨hd0, hpr⟩ := hcl1 rfl
        have hcut1 : cut = stop - b1 := by simp [hcut]
        have hd0' := dualCleanFP_of_prefixSpanEqB hinv.hdet hinv1.hdet (by omega) hstop hspC hspS
          (hbD1_all (stop - 1) (by omega) (Or.inr (Or.inr (Or.inr rfl)))) hd0
        refine ⟨hd0', fun r hr1 hr2 => ?_⟩
        by_cases hri : r = i
        · subst hri; simpa only [cmode, ca, cstop, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using hcl0_1 rfl
        · have hdom := fp_primal_domino_up hinv.hdet hinv1.hdet (rLo := base) (rHi := stop - 1 - i) (hi := cut)
            (by dsimp [i]; omega) (by dsimp [i]; omega) (by omega) hspB hspC
            (fun m hm1 hm2 => by
              have := hpr (stop - 1 - m) (by dsimp [i] at hm2 ⊢; omega) (by omega)
              simpa only [show stop - 1 - (stop - 1 - m) = m by omega] using this)
            (fun m hm1 hm2 => hsod1 (m + 1) (by omega) (Or.inl (by simp only [ca, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega)))
          exact hdom.2 (stop - 1 - r) (by omega) (by dsimp [i] at hr1 hri ⊢; omega)
      have h56_21 : rdW s21 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (b1 + rem') := by
        have hsub : i - 1 = b1 + rem' := rfl
        rw [rdW_of_mem_eq hm21, hsd20_eq, hx28_19, hsub]
      obtain ⟨sf, Rf, MUf, Df, rf, hregsf, hstf, hstkf, hhdrf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, houtf, hBf, hDf, hMUf⟩ :=
        ih R1 MU1 D1 s21 (by omega) hlat1 hinv1 hpc21 hregs21 hst21 hstk21 hhdr21 h56_21 hdir21 hcl0_next hcl1_next
          (fun r c hr hc => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
            have h := not_trimMod_bAddr dlay (sp := sp) hr hc hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hB14 r c hr hc))
          (fun j hj => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
            have h := not_trimMod_dAddr dlay (sp := sp) hj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hD14 j hj))
          (fun r j hr hrj => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.muAddr_ok hr hrj).lt_pow64; omega) (by
            have h := not_trimMod_muAddr dlay (sp := sp) hr hrj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hMU14 r j hr hrj))
      have hdt_s_21 : DirtyTrack dlay 993 1000 sp frs R R1 s s21 :=
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_14_p (fun sl hsl => by
          have hne : dlay.frameDirty sl.val ≠ dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
          have heq := hmem_14_21 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega) hne
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩)
      have hiter := (((((hrun_step.thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
        (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).mono
        (by omega : _ ≤ 70 + cyChild) (by omega : _ ≤ 70 + cyChild)
      have hcy_all : (70 + cyChild) + (30 + rem' * (70 + cyChild)) ≤ 30 + (rem' + 1) * (70 + cyChild) := by ring_nf; omega
      refine ⟨sf, Rf, MUf, Df, (hiter.thenDo rf).mono hcy_all hcy_all, hregsf, hstf, hstkf, hhdrf, hmem_s_21.trans hmemf,
        hlatf, hinvf, dirtyTrack_compose_frame hdisj_p hdt_s_21 hdtf (fun m hm hc => hbDf m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))),
        fun m hm ho => spanOrDropB_compose_le hm (hsod1 m hm (by rcases ho with h|h; left; dsimp [ca]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega; right; dsimp [cstop]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)) (hsodf m hm ho) (hbDf m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
        fun m hm hc => (hbDf m hm hc).trans (hbD1_all m hm hc), ?_, hBf, hDf, hMUf⟩
      rcases houtf with ⟨hpc_r, hdrop_f⟩ | hdone
      · left; refine ⟨hpc_r, ?_⟩
        have hb1 := hbD1_all base (by omega) (Or.inl le_rfl)
        have hc1 := hbD1_all cut hcut_le (Or.inr (Or.inr (Or.inl rfl)))
        have hs1 := hbD1_all stop hstop (Or.inr (Or.inl le_rfl))
        have hprod1 : bD (gramMat R1) base * bD (gramMat R1) cut * bD (gramMat R1) stop ≤
            bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop :=
          mul_le_mul (mul_le_mul hb1 hc1 (bD_gram_pos R1 hinv1.hdet hcut_le).le (bD_gram_pos R hinv.hdet (by omega)).le)
            hs1 (bD_gram_pos R1 hinv1.hdet hstop).le (mul_pos (bD_gram_pos R hinv.hdet (by omega)) (bD_gram_pos R hinv.hdet hcut_le)).le
        linarith
      · exact Or.inr hdone
    · -- Dirty (`dirty ≠ 0`): 2516 taken -> jump to `lbl_sd_frame_start (2477)` with strict drop!
      obtain ⟨s17, r17, hpc17, hm17, hr17⟩ := step_bne_ex (regions := regions) (idx := 2516) (target := lbl_sd_frame_start) (by omega) hpc16 dec_2516
        (Or.inl ⟨by rw [hx7_16, rdW_of_mem_eq hm15, getReg_x0]; exact hdz,
          pc_branch_bwd (idx := 2516) (off := 8036) (target := 2477) (by decide) (by decide) (by omega) (by omega)⟩)
      have hm17_14 : s17.mem = s14.mem := hm17.trans hm16_14
      have hregs17 : FPRegs dlay.toFPLayout s17 := FPRegs.of_sregs (fun r _ => hr17 r) hregs16
      have hcy_d : (64 + cyChild) + 1 ≤ 30 + (rem' + 1) * (70 + cyChild) := by
        have h1 : 1 * (70 + cyChild) ≤ (rem' + 1) * (70 + cyChild) := Nat.mul_le_mul_right _ (by omega); omega
      exact ⟨s17, R1, MU1, D1, (hrun_step.thenDo (GuardedRunsLe.of_exact r17)).mono hcy_d hcy_d,
        hregs17, sdStatic_of_mem_eq hst14 hm17_14, hasSDStack_of_mem_eq hstk14 hm17_14,
        hhdr14.of_mem_eq hm17_14, (hmem_s_14.mono fun _ => slideRunMod_mono_sp dlay (by omega)).trans (MemExcept.of_mem_eq hm17_14 _),
        hlat1, hinv1,
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_14_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm17_14 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm17_14 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
        fun m hm ho => hsod1 m hm (by rcases ho with h|h; left; dsimp [ca]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega; right; dsimp [cstop]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega),
        hbD1_all, Or.inl ⟨hpc17, hdir_br.2 hdz⟩,
        fun r c hr hc => by rw [getS_of_mem_eq hm17_14]; exact hB14 r c hr hc,
        fun j hj => by rw [getS_of_mem_eq hm17_14]; exact hD14 j hj,
        fun r j hr hrj => by rw [getS_of_mem_eq hm17_14]; exact hMU14 r j hr hrj⟩

/-- Verified Phase 2 loop (`lbl_sd_p2_lp = 2523..2547`): runs child calls for `i = rem + 1` down to `2`. -/
private theorem run_sd_p2_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {sp ret mode base stop b1 cut rep cyChild : Nat}
    {frs frs' : Fin 2 → SDBoundaries}
    (hsp : sp < 2) (hmode : mode = 0 ∨ mode = 1) (hb1_2 : 2 ≤ b1)
    (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ 2 * b1) (hstop : stop ≤ k)
    (hcut : cut = if mode = 0 then base + b1 else stop - b1)
    {hb_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 2, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hchild : ChildRunner dlay p B0 b1 sp cyChild) :
    ∀ (rem : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      rem + 1 ≤ b1 →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p2_lp) →
      FPRegs dlay.toFPLayout s →
      SDStatic dlay s →
      HasSDStack dlay (sp + 1) frs' s →
      FrameHdr dlay sp ret mode base stop b1 cut rep s →
      rdW s (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (rem + 1) →
      rdW s (dlay.frameDirty sp) = BitVec.ofNat 64 0 →
      (mode = 0 → PrimalCleanFP 9919 10000 R base cut ∧
        (∀ r, b1 < r → r < stop - base → DualCleanFP 9919 10000 R cut (base + r + 1)) ∧
        (∀ r, rem + 1 < r → r ≤ b1 → DualCleanFP 9919 10000 R (base + 1) (base + r + 1))) →
      (mode = 1 → DualCleanFP 9919 10000 R cut stop ∧
        (∀ r, b1 < r → r < stop - base → PrimalCleanFP 9919 10000 R (stop - 1 - r) cut) ∧
        (∀ r, rem + 1 < r → r ≤ b1 → PrimalCleanFP 9919 10000 R (stop - 1 - r) (stop - 1))) →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf (30 + rem * (70 + cyChild)) (30 + rem * (70 + cyChild)) ∧
        FPRegs dlay.toFPLayout sf ∧
        SDStatic dlay sf ∧
        HasSDStack dlay (sp + 1) frs' sf ∧
        FrameHdr dlay sp ret mode base stop b1 cut rep sf ∧
        MemExcept s sf (SlideRunMod dlay sp) ∧
        SameRowLat Rf B0 ∧
        FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        DirtyTrack dlay 993 1000 sp frs R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9916 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        ((sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) ∧
            (1000 : Int) * (bD (gramMat Rf) base * bD (gramMat Rf) cut * bD (gramMat Rf) stop) <
              (993 : Int) * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop)) ∨
         (sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p3) ∧
            rdW sf (dlay.frameDirty sp) = BitVec.ofNat 64 0 ∧
            (mode = 0 → PrimalCleanFP 9919 10000 Rf base cut ∧
              ∀ r, 2 ≤ r → r < stop - base → DualCleanFP 9919 10000 Rf (base + if r ≤ b1 then 1 else b1) (base + r + 1)) ∧
            (mode = 1 → DualCleanFP 9919 10000 Rf cut stop ∧
              ∀ u, 2 ≤ u → u < stop - base → PrimalCleanFP 9919 10000 Rf (stop - 1 - u) (stop - if u ≤ b1 then 1 else b1)))) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hdb_lt := dlay.db_lt_pow64
  have hf_8r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 1 < 52 by omega)
  have hf_16r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 2 < 52 by omega)
  have hf_24r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 3 < 52 by omega)
  have hf_56w := dlay.dbHdr_ok.word (show 32 + 10 * sp + 7 < 52 by omega)
  have hf_56r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 7 < 52 by omega)
  have hf_64r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 8 < 52 by omega)
  have ha8 : dlay.db + 8 * (32 + 10 * sp + 1) = dlay.frameAddr sp + 8 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha64 : dlay.db + 8 * (32 + 10 * sp + 8) = dlay.frameDirty sp := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
  rw [ha8] at hf_8r; rw [ha16] at hf_16r; rw [ha24] at hf_24r; rw [ha56] at hf_56w hf_56r; rw [ha64] at hf_64r
  intro rem
  induction rem with
  | zero =>
    intro R MU D s hle hlat hinv hpc hregs hst hstk hhdr h56 hdir0 hcl0 hcl1 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 2523) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_2523
      (pc_jal_bwd (idx := 2523) (off := 2094736) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2524) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_2524
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_li_nat_ex (regions := regions) (idx := 2525) (rd := .x29) (rd_nat := 2) (by omega) hpc2 dec_2525 (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_blt_ex (regions := regions) (idx := 2526) (target := lbl_sd_p3) (by omega) hpc3 dec_2526
      (Or.inl ⟨by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56, hx29_3]; decide,
        pc_branch_fwd (idx := 2526) (off := 88) (target := 2548) (by decide) (by omega)⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    refine ⟨s4, R, MU, D,
      (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      hregs4, sdStatic_of_mem_eq hst hm4_s, hasSDStack_of_mem_eq hstk hm4_s, hhdr.of_mem_eq hm4_s,
      MemExcept.of_mem_eq hm4_s _, hlat, hinv,
      fun _ _ => ⟨fun h => (rdW_of_mem_eq hm4_s _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm4_s _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R r hr⟩⟩⟩,
      fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R m hm⟩, fun _ _ _ => le_rfl,
      Or.inr ⟨hpc4, (rdW_of_mem_eq hm4_s _).trans hdir0, ?_, ?_⟩,
      fun r c hr hc => by rw [getS_of_mem_eq hm4_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm4_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm4_s]; exact hMU i j hi hij⟩
    · intro hm0; obtain ⟨hp0, hp1, hp2⟩ := hcl0 hm0
      refine ⟨hp0, fun r hr2 hrlt => ?_⟩
      by_cases hrb : r ≤ b1
      · simp only [hrb, ↓reduceIte]; exact hp2 r (by omega) hrb
      · simp only [hrb, ↓reduceIte]; rw [show base + b1 = cut by subst hm0; simp [hcut]]; exact hp1 r (by omega) hrlt
    · intro hm1; obtain ⟨hd0, hp1, hp2⟩ := hcl1 hm1
      refine ⟨hd0, fun u hu2 hult => ?_⟩
      by_cases hub : u ≤ b1
      · simp only [hub, ↓reduceIte]; exact hp2 u (by omega) hub
      · simp only [hub, ↓reduceIte]; rw [show stop - b1 = cut by subst hm1; simp [hcut]]; exact hp1 u (by omega) hult
  | succ rem' ih =>
    intro R MU D s hle hlat hinv hpc hregs hst hstk hhdr h56 hdir0 hcl0 hcl1 hB hD hMU
    let i := rem' + 2
    have hi_ge2 : 2 ≤ i := by dsimp [i]; omega
    have hi_le : i ≤ b1 := by dsimp [i]; omega
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 2523) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_2523
      (pc_jal_bwd (idx := 2523) (off := 2094736) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2524) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_2524
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_li_nat_ex (regions := regions) (idx := 2525) (rd := .x29) (rd_nat := 2) (by omega) hpc2 dec_2525 (by decide) (by decide) (by decide)
    have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 i := by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56]
    have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans hx6_1v)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_blt_ex (regions := regions) (idx := 2526) (target := 2527) (by omega) hpc3 dec_2526
      (Or.inr ⟨by rw [hx28_3, hx29_3]; intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)).mp hlt; omega, rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (idx := 2527) (addr := dlay.frameAddr sp + 8) (by omega) hpc4 dec_2527
      (by rw [(hr4 .x6).trans hx6_3, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hx7_5v : s5.getReg .x7 = BitVec.ofNat 64 mode := by rw [hx7_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hhdr.hmode]
    have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr5 .x6 (by decide)).trans ((hr4 .x6).trans hx6_3)
    have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 i := (hr5 .x28 (by decide)).trans ((hr4 .x28).trans hx28_3)
    have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 r hne.1).trans ((hr4 r).trans ((hr3 r hne.2.2).trans (hr2 r hne.2.1)))) hregs1
    -- Branch to setup child args `(cmode, ca, cstop)` reaching `lbl_sd_p2_call (2539)`
    let cmode : Nat := if mode = 0 then 1 else 0
    let ca : Nat := if mode = 0 then base + 1 else stop - 1 - i
    let cstop : Nat := if mode = 0 then base + i + 1 else stop - 1
    have hsetup : ∃ s11 : State, GuardedRunsLe regions s5 s11 8 8 ∧
        s11.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p2_call) ∧ s11.mem = s5.mem ∧
        FPRegs dlay.toFPLayout s11 ∧
        s11.getReg .x10 = BitVec.ofNat 64 cmode ∧
        s11.getReg .x11 = BitVec.ofNat 64 ca ∧
        s11.getReg .x12 = BitVec.ofNat 64 cstop := by
      rcases hmode with rfl | rfl
      · -- mode = 0: 2528 not taken -> 2529..2534 -> 2539
        obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_bne_ex (regions := regions) (idx := 2528) (target := 2529) (by omega) hpc5 dec_2528
          (Or.inr ⟨by rw [hx7_5v, getReg_x0], rfl⟩)
        obtain ⟨t7, rt7, hpct7, hmt7, hx10_7, hrt7⟩ := step_li_nat_ex (regions := regions) (idx := 2529) (rd := .x10) (rd_nat := 1) (by omega) hpct6 dec_2529 (by decide) (by decide) (by decide)
        obtain ⟨t8, rt8, hpct8, hmt8, hx11_8, hrt8⟩ := step_ld_ex (idx := 2530) (addr := dlay.frameAddr sp + 16) (by omega) hpct7 dec_2530
          (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
          hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
        have hx11_8v : t8.getReg .x11 = BitVec.ofNat 64 base := by rw [hx11_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_s)), hhdr.hbase]
        obtain ⟨t9, rt9, hpct9, hmt9, hx12_9, hrt9⟩ := step_add_nat_ex (regions := regions) (idx := 2531) (by omega) hpct8 dec_2531 hx11_8v
          ((hrt8 .x28 (by decide)).trans ((hrt7 .x28 (by decide)).trans ((hrt6 .x28).trans hx28_5))) (by decide)
        obtain ⟨t10, rt10, hpct10, hmt10, hx12_10, hrt10⟩ := step_addi_nat_ex (regions := regions) (idx := 2532) (rd := .x12) (off := 1) (by omega) hpct9 dec_2532 hx12_9 (by decide) (by decide) (by decide)
        obtain ⟨t11, rt11, hpct11, hmt11, hx11_11, hrt11⟩ := step_addi_nat_ex (regions := regions) (idx := 2533) (rd := .x11) (off := 1) (by omega) hpct10 dec_2533
          ((hrt10 .x11 (by decide)).trans ((hrt9 .x11 (by decide)).trans hx11_8v)) (by decide) (by decide) (by decide)
        obtain ⟨t12, rt12, hpct12, hmt12, hrt12⟩ := step_j_ex (regions := regions) (idx := 2534) (target := lbl_sd_p2_call) (by omega) hpct11 dec_2534
          (pc_jal_fwd (idx := 2534) (off := 20) (target := 2539) (by decide) (by omega))
        have hregs12 : FPRegs dlay.toFPLayout t12 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt12 r).trans ((hrt11 r hne.2.1).trans ((hrt10 r hne.2.2).trans ((hrt9 r hne.2.2).trans ((hrt8 r hne.2.1).trans ((hrt7 r hne.1).trans (hrt6 r))))))) hregs5
        exact ⟨t12, (((((((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).thenDo
          (GuardedRunsLe.of_exact rt9)).thenDo (GuardedRunsLe.of_exact rt10)).thenDo (GuardedRunsLe.of_exact rt11)).thenDo
          (GuardedRunsLe.of_exact rt12)).mono (by omega) (by omega),
          hpct12, hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans hmt6))))), hregs12,
          (hrt12 .x10).trans ((hrt11 .x10 (by decide)).trans ((hrt10 .x10 (by decide)).trans ((hrt9 .x10 (by decide)).trans ((hrt8 .x10 (by decide)).trans hx10_7)))),
          (hrt12 .x11).trans hx11_11,
          (hrt12 .x12).trans ((hrt11 .x12 (by decide)).trans hx12_10)⟩
      · -- mode = 1: 2528 taken -> 2535..2538 -> 2539
        obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_bne_ex (regions := regions) (idx := 2528) (target := lbl_sd_p2_dual) (by omega) hpc5 dec_2528
          (Or.inl ⟨by rw [hx7_5v, getReg_x0]; decide, pc_branch_fwd (idx := 2528) (off := 28) (target := 2535) (by decide) (by omega)⟩)
        obtain ⟨t7, rt7, hpct7, hmt7, hx10_7, hrt7⟩ := step_li_nat_ex (regions := regions) (idx := 2535) (rd := .x10) (rd_nat := 0) (by omega) hpct6 dec_2535 (by decide) (by decide) (by decide)
        obtain ⟨t8, rt8, hpct8, hmt8, hx12_8, hrt8⟩ := step_ld_ex (idx := 2536) (addr := dlay.frameAddr sp + 24) (by omega) hpct7 dec_2536
          (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
          hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
        obtain ⟨t9, rt9, hpct9, hmt9, hx12_9, hrt9⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 2537) (a := stop) (off := 1) (by omega) hpct8 dec_2537
          (by rw [hx12_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_s)), hhdr.hstop]) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
        obtain ⟨t10, rt10, hpct10, hmt10, hx11_10, hrt10⟩ := step_sub_nat_ex (regions := regions) (idx := 2538) (by omega) hpct9 dec_2538 hx12_9
          ((hrt9 .x28 (by decide)).trans ((hrt8 .x28 (by decide)).trans ((hrt7 .x28 (by decide)).trans ((hrt6 .x28).trans hx28_5)))) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
        have hregs10 : FPRegs dlay.toFPLayout t10 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt10 r hne.2.1).trans ((hrt9 r hne.2.2).trans ((hrt8 r hne.2.2).trans ((hrt7 r hne.1).trans (hrt6 r))))) hregs5
        exact ⟨t10, (((((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).thenDo
          (GuardedRunsLe.of_exact rt9)).thenDo (GuardedRunsLe.of_exact rt10)).mono (by omega) (by omega),
          hpct10, hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans hmt6))), hregs10,
          (hrt10 .x10 (by decide)).trans ((hrt9 .x10 (by decide)).trans ((hrt8 .x10 (by decide)).trans hx10_7)),
          hx11_10, (hrt10 .x12 (by decide)).trans hx12_9⟩
    obtain ⟨s11, r_setup, hpc11, hm11_5, hregs11, hx10_11, hx11_11, hx12_11⟩ := hsetup
    have hm11_s : s11.mem = s.mem := hm11_5.trans hm5_s
    -- 2539: ADDI x13, x0, 1; 2540: JAL x1, lbl_fp_slide_run (ret = 2541)
    obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_li_nat_ex (regions := regions) (idx := 2539) (rd := .x13) (rd_nat := 1) (by omega) hpc11 dec_2539 (by decide) (by decide) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regions) (idx := 2540) (target := lbl_fp_slide_run) (by omega) hpc12 dec_2540
      (pc_jal_bwd (idx := 2540) (off := 2096800) (target := 2452) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm13_s : s13.mem = s.mem := hm13.trans (hm12.trans hm11_s)
    have hregs13 : FPRegs dlay.toFPLayout s13 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr13 r hne.1).trans (hr12 r hne.2)) hregs11
    have hdisj_c : StackDisjoint cmode ca cstop (sp + 1) frs' :=
      stackDisjoint_child hsp hfrs_lt hfrs_sp hdisj_p
        (by dsimp [ca]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega)
        (by dsimp [cstop]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega)
        (by dsimp [cmode, ca, cstop]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
            · left; omega
            · right; left; omega)
        (by dsimp [cmode, ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
            · by_cases heq : i = b1
              · right; right; omega
              · right; left; omega
            · by_cases heq : i = b1
              · right; right; omega
              · left; omega)
    obtain ⟨s14, R1, MU1, D1, r14, hpc14, hregs14, hst14, hstk14, hmem14, hlat1, hinv1, hdt1, hsod1, hbD1, hcl0_1, hcl1_1, hB14, hD14, hMU14⟩ :=
      hchild R MU D (cmode := cmode) (ca := ca) (cstop := cstop) (cret := 2541) (frs := frs')
        (by dsimp [cmode]; split_ifs <;> simp)
        (by dsimp [ca, cstop]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega)
        (by dsimp [ca, cstop]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega)
        (by dsimp [cstop]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega)
        (by omega) hdisj_c hlat hinv hpc13 hx1_13
        ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans hx10_11))
        ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans hx11_11))
        ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans hx12_11))
        ((hr13 .x13 (by decide)).trans hx13_12) hregs13
        (sdStatic_of_mem_eq hst hm13_s) (hasSDStack_of_mem_eq hstk hm13_s)
        (fun r c hr hc => by rw [getS_of_mem_eq hm13_s]; exact hB r c hr hc)
        (fun j hj => by rw [getS_of_mem_eq hm13_s]; exact hD j hj)
        (fun r j hr hrj => by rw [getS_of_mem_eq hm13_s]; exact hMU r j hr hrj)
    have hmem_s_14 : MemExcept s s14 (SlideRunMod dlay (sp + 1)) := (MemExcept.of_mem_eq hm13_s _).trans hmem14
    have hhdr14 : FrameHdr dlay sp ret mode base stop b1 cut rep s14 :=
      FrameHdr.of_memExcept_slide (by omega) hsp hhdr hmem_s_14
    have h56_14 : rdW s14 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 i :=
      (hmem_s_14 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_slideRunMod_frame_nonDirty dlay (by omega) (by omega) (by decide))).trans (by simpa [i] using h56)
    -- 2541..2543: check dirty
    obtain ⟨s15, r15, hpc15, hm15, hregs15, _, hx6_15, _⟩ := call_load_fp dlay (idx := 2541) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc14 dec_2541
      (pc_jal_bwd (idx := 2541) (off := 2094664) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs14 hstk14.hsp_w
    have hx6_15v : s15.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_15
    obtain ⟨s16, r16, hpc16, hm16, hx7_16, hr16⟩ := step_ld_ex (idx := 2542) (addr := dlay.frameDirty sp) (by omega) hpc15 dec_2542
      (by rw [hx6_15v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hf_64r.1 hf_64r.2.1 hf_64r.2.2 (by decide)
    have hm16_14 : s16.mem = s14.mem := hm16.trans hm15
    have hregs16 : FPRegs dlay.toFPLayout s16 := FPRegs.of_sregs (fun r hr =>
      hr16 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs15
    have hdt_s_14 : DirtyTrack dlay 993 1000 (sp + 1) frs' R R1 s s14 :=
      dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm13_s _) hdt1
    have hdt_s_14_p : DirtyTrack dlay 993 1000 sp frs R R1 s s14 := fun sl hsl => by
      have h := hdt_s_14 sl (by omega); rwa [hfrs_lt sl hsl] at h
    have hcut_le : cut ≤ k := by
      rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega
    have hbD1_all : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat R1) m ≤ bD (gramMat R) m := fun m hm hcase =>
      hbD1 m hm (by
        dsimp [cmode, ca, cstop]
        rcases hmode with rfl | rfl <;> rcases hcase with h | h | h | h <;>
          simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · by_cases heq : i = b1
          · exact Or.inr (Or.inr (by omega))
          · exact Or.inr (Or.inl (by omega))
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · by_cases heq : i = b1
          · exact Or.inr (Or.inr (by omega))
          · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega)))
    have hdir_br := dirty_branch_of_track hinv.hdet hinv1.hdet hsp (by omega) hcut_le hstop hfrs_sp hdir0 hdt_s_14
      (hbD1_all base (by omega) (Or.inl le_rfl)) (hbD1_all cut hcut_le (Or.inr (Or.inr (Or.inl rfl))))
      (hbD1_all stop hstop (Or.inr (Or.inl le_rfl)))
    have hrun_step : GuardedRunsLe regions s s16 (64 + cyChild) (64 + cyChild) := by
      have h1 := (((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r_setup).thenDo
        (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo r14
      exact ((h1.thenDo r15).thenDo (GuardedRunsLe.of_exact r16)).mono (by omega) (by omega)
    by_cases hdz : rdW s14 (dlay.frameDirty sp) = BitVec.ofNat 64 0
    · -- Clean (`dirty = 0`): decrement `fp[56]`, loop back to `2523`, apply `ih`!
      obtain ⟨s17, r17, hpc17, hm17, hr17⟩ := step_bne_ex (regions := regions) (idx := 2543) (target := 2544) (by omega) hpc16 dec_2543
        (Or.inr ⟨by rw [hx7_16, rdW_of_mem_eq hm15, hdz, getReg_x0], rfl⟩)
      have hx6_17 : s17.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr17 .x6).trans ((hr16 .x6 (by decide)).trans hx6_15v)
      obtain ⟨s18, r18, hpc18, hm18, hx28_18, hr18⟩ := step_ld_ex (idx := 2544) (addr := dlay.frameAddr sp + 56) (by omega) hpc17 dec_2544
        (by rw [hx6_17, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
      obtain ⟨s19, r19, hpc19, hm19, hx28_19, hr19⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 2545) (a := i) (off := 1) (by omega) hpc18 dec_2545
        (by rw [hx28_18, rdW_of_mem_eq (hm17.trans hm16_14), h56_14]) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
      obtain ⟨s20, r20, hpc20, hsd20_eq, hsd20_ne, hr20⟩ := step_sd_ex (idx := 2546) (addr := dlay.frameAddr sp + 56) (by omega) hpc19 dec_2546
        (by rw [hr19 .x6 (by decide), hr18 .x6 (by decide), hx6_17, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56w.1 hf_56w.2.1 hf_56w.2.2
      obtain ⟨s21, r21, hpc21, hm21, hr21⟩ := step_j_ex (regions := regions) (idx := 2547) (target := lbl_sd_p2_lp) (by omega) hpc20 dec_2547
        (pc_jal_bwd (idx := 2547) (off := 2097056) (target := 2523) (by decide) (by decide) (by omega) (by omega))
      have hm19_14 : s19.mem = s14.mem := hm19.trans (hm18.trans (hm17.trans hm16_14))
      have hmem_14_21 : MemExcept s14 s21 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by
        rw [rdW_of_mem_eq hm21, hsd20_ne a ha hne, rdW_of_mem_eq hm19_14]
      have hmem_s_21 : MemExcept s s21 (SlideRunMod dlay sp) :=
        (hmem_s_14.mono fun _ => slideRunMod_mono_sp dlay (by omega)).trans
          (hmem_14_21.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange; omega⟩))
      have hregs21 : FPRegs dlay.toFPLayout s21 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr21 r).trans ((hr20 r).trans ((hr19 r hne).trans ((hr18 r hne).trans (hr17 r))))) hregs16
      have hst21 : SDStatic dlay s21 := sdStatic_of_loopMod hst14 (hmem_14_21.mono fun _ h => by
        rw [h]; exact slideRunMod_to_sdLoopMod dlay (Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)))
      have hstk21 : HasSDStack dlay (sp + 1) frs' s21 := by
        have hkeep : ∀ a, a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s21 a = rdW s14 a := fun a hne ha => hmem_14_21 a ha hne
        exact ⟨hstk14.hsp_le,
          (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk14.hsp_w,
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hbase sl hsl),
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hstop sl hsl),
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hcut sl hsl)⟩
      have hhdr21 : FrameHdr dlay sp ret mode base stop b1 cut rep s21 := by
        have hkeep : ∀ off < 56, rdW s21 (dlay.frameAddr sp + off) = rdW s14 (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_14_21 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
        exact ⟨(hkeep 0 (by decide)).trans hhdr14.hret, (hkeep 8 (by decide)).trans hhdr14.hmode,
               (hkeep 16 (by decide)).trans hhdr14.hbase, (hkeep 24 (by decide)).trans hhdr14.hstop,
               (hkeep 32 (by decide)).trans hhdr14.hb1, (hkeep 40 (by decide)).trans hhdr14.hcut,
               (hkeep 48 (by decide)).trans hhdr14.hrep⟩
      have hdir21 : rdW s21 (dlay.frameDirty sp) = BitVec.ofNat 64 0 :=
        (hmem_14_21 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          (by unfold FPSlideDualLayout.frameDirty; omega)).trans hdz
      -- Domino preservation for P0, P1, AND earlier P2!
      obtain ⟨⟨_, hspB⟩, ⟨_, hspC⟩, ⟨_, hspS⟩⟩ := hdir_br.1 hdz
      have hcl0_next : mode = 0 → PrimalCleanFP 9919 10000 R1 base cut ∧
          (∀ r, b1 < r → r < stop - base → DualCleanFP 9919 10000 R1 cut (base + r + 1)) ∧
          (∀ r, rem' + 1 < r → r ≤ b1 → DualCleanFP 9919 10000 R1 (base + 1) (base + r + 1)) := fun hm0 => by
        subst hm0; obtain ⟨hp0, hp1, hp2⟩ := hcl0 rfl
        have hcut0 : cut = base + b1 := by simp [hcut]
        -- 1. P0 primal domino gives BOTH P0 preservation AND PrefixSpanEqB at `base + 1`!
        have hp0_dom := fp_primal_domino_step hinv.hdet hinv1.hdet (by omega) (by omega) hspB hspC hp0
          (hsod1 (base + 1) (by omega) (Or.inl (by simp only [ca, ↓reduceIte]; omega)))
        -- 2. P1 downward dual domino gives BOTH P1 preservation AND PrefixSpanEqB at `cut + 1`!
        have hp1_dom := fp_dual_domino_down hinv.hdet hinv1.hdet (lo := cut) (rLo := cut + 1) (rHi := stop)
          (by omega) (by omega) hstop hspC hspS
          (fun m hm1 hm2 => by
            have := hp1 (m - base) (by omega) (by omega)
            simpa only [show base + (m - base) + 1 = m + 1 by omega] using this)
          (fun m hm1 hm2 => hsod1 m (by omega) (Or.inr (by simp only [cstop, ↓reduceIte]; dsimp [i]; omega)))
        have hspC1 : PrefixSpanEqB R R1 (cut + 1) (by omega) := hp1_dom.1 (cut + 1) le_rfl (by omega)
        refine ⟨hp0_dom.2, fun r hr1 hr2 => hp1_dom.2 (base + r) (by omega) (by omega), fun r hr1 hr2 => ?_⟩
        by_cases hri : r = i
        · subst hri; simpa only [cmode, ca, cstop, ↓reduceIte] using hcl1_1 rfl
        · -- `i < r ≤ b1`, so `i < b1` and `base + i + 1 < cut + 1`!
          have hp2_dom := fp_dual_domino_down hinv.hdet hinv1.hdet (lo := base + 1) (rLo := base + i + 1) (rHi := cut + 1)
            (by omega) (by dsimp [i] at hr1 hri ⊢; omega) (by omega) hp0_dom.1.2 hspC1
            (fun m hm1 hm2 => by
              have := hp2 (m - base) (by dsimp [i] at hm1 ⊢; omega) (by omega)
              simpa only [show base + (m - base) + 1 = m + 1 by omega] using this)
            (fun m hm1 hm2 => hsod1 m (by omega) (Or.inr (by simp only [cstop, ↓reduceIte]; omega)))
          exact hp2_dom.2 (base + r) (by dsimp [i] at hr1 hri ⊢; omega) (by omega)
      have hcl1_next : mode = 1 → DualCleanFP 9919 10000 R1 cut stop ∧
          (∀ r, b1 < r → r < stop - base → PrimalCleanFP 9919 10000 R1 (stop - 1 - r) cut) ∧
          (∀ r, rem' + 1 < r → r ≤ b1 → PrimalCleanFP 9919 10000 R1 (stop - 1 - r) (stop - 1)) := fun hm1 => by
        subst hm1; obtain ⟨hd0, hp1, hp2⟩ := hcl1 rfl
        have hcut1 : cut = stop - b1 := by simp [hcut]
        -- 1. D0 dual domino gives BOTH D0 preservation AND PrefixSpanEqB at `stop - 1`!
        have hd0_dom := fp_dual_domino_step hinv.hdet hinv1.hdet (by omega) hstop hspC hspS hd0
          (hsod1 (stop - 1) (by omega) (Or.inr (by simp only [cstop, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega)))
        -- 2. P1 upward primal domino gives BOTH P1 preservation AND PrefixSpanEqB at `cut - 1`!
        have hp1_dom := fp_primal_domino_up hinv.hdet hinv1.hdet (rLo := base) (rHi := cut - 1) (hi := cut)
          (by omega) (by omega) (by omega) hspB hspC
          (fun m hm1 hm2 => by
            have := hp1 (stop - 1 - m) (by omega) (by omega)
            simpa only [show stop - 1 - (stop - 1 - m) = m by omega] using this)
          (fun m hm1 hm2 => hsod1 (m + 1) (by omega) (Or.inl (by simp only [ca, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; dsimp [i]; omega)))
        have hspCm1 : PrefixSpanEqB R R1 (cut - 1) (by omega) := hp1_dom.1 (cut - 1) (by omega) le_rfl
        refine ⟨hd0_dom.2, fun r hr1 hr2 => hp1_dom.2 (stop - 1 - r) (by omega) (by omega), fun r hr1 hr2 => ?_⟩
        by_cases hri : r = i
        · subst hri; simpa only [cmode, ca, cstop, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using hcl0_1 rfl
        · have hp2_dom := fp_primal_domino_up hinv.hdet hinv1.hdet (rLo := cut - 1) (rHi := stop - 1 - i) (hi := stop - 1)
            (by dsimp [i] at hr1 hri ⊢; omega) (by omega) (by omega) hspCm1 hd0_dom.1.2
            (fun m hm1 hm2 => by
              have := hp2 (stop - 1 - m) (by dsimp [i] at hm2 ⊢; omega) (by omega)
              simpa only [show stop - 1 - (stop - 1 - m) = m by omega] using this)
            (fun m hm1 hm2 => hsod1 (m + 1) (by omega) (Or.inl (by simp only [ca, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega)))
          exact hp2_dom.2 (stop - 1 - r) (by omega) (by dsimp [i] at hr1 hri ⊢; omega)
      have h56_21 : rdW s21 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (rem' + 1) := by
        have hsub : i - 1 = rem' + 1 := rfl
        rw [rdW_of_mem_eq hm21, hsd20_eq, hx28_19, hsub]
      obtain ⟨sf, Rf, MUf, Df, rf, hregsf, hstf, hstkf, hhdrf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, houtf, hBf, hDf, hMUf⟩ :=
        ih R1 MU1 D1 s21 (by omega) hlat1 hinv1 hpc21 hregs21 hst21 hstk21 hhdr21 h56_21 hdir21 hcl0_next hcl1_next
          (fun r c hr hc => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
            have h := not_trimMod_bAddr dlay (sp := sp) hr hc hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hB14 r c hr hc))
          (fun j hj => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
            have h := not_trimMod_dAddr dlay (sp := sp) hj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hD14 j hj))
          (fun r j hr hrj => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.muAddr_ok hr hrj).lt_pow64; omega) (by
            have h := not_trimMod_muAddr dlay (sp := sp) hr hrj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hMU14 r j hr hrj))
      have hdt_s_21 : DirtyTrack dlay 993 1000 sp frs R R1 s s21 :=
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_14_p (fun sl hsl => by
          have hne : dlay.frameDirty sl.val ≠ dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
          have heq := hmem_14_21 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega) hne
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩)
      have hiter := (((((hrun_step.thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
        (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).mono
        (by omega : _ ≤ 70 + cyChild) (by omega : _ ≤ 70 + cyChild)
      have hcy_all : (70 + cyChild) + (30 + rem' * (70 + cyChild)) ≤ 30 + (rem' + 1) * (70 + cyChild) := by ring_nf; omega
      refine ⟨sf, Rf, MUf, Df, (hiter.thenDo rf).mono hcy_all hcy_all, hregsf, hstf, hstkf, hhdrf, hmem_s_21.trans hmemf,
        hlatf, hinvf, dirtyTrack_compose_frame hdisj_p hdt_s_21 hdtf (fun m hm hc => hbDf m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))),
        fun m hm ho => spanOrDropB_compose_le hm (hsod1 m hm (by rcases ho with h|h; left; dsimp [ca]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega; right; dsimp [cstop]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)) (hsodf m hm ho) (hbDf m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
        fun m hm hc => (hbDf m hm hc).trans (hbD1_all m hm hc), ?_, hBf, hDf, hMUf⟩
      rcases houtf with ⟨hpc_r, hdrop_f⟩ | hdone
      · left; refine ⟨hpc_r, ?_⟩
        have hb1 := hbD1_all base (by omega) (Or.inl le_rfl)
        have hc1 := hbD1_all cut hcut_le (Or.inr (Or.inr (Or.inl rfl)))
        have hs1 := hbD1_all stop hstop (Or.inr (Or.inl le_rfl))
        have hprod1 : bD (gramMat R1) base * bD (gramMat R1) cut * bD (gramMat R1) stop ≤
            bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop :=
          mul_le_mul (mul_le_mul hb1 hc1 (bD_gram_pos R1 hinv1.hdet hcut_le).le (bD_gram_pos R hinv.hdet (by omega)).le)
            hs1 (bD_gram_pos R1 hinv1.hdet hstop).le (mul_pos (bD_gram_pos R hinv.hdet (by omega)) (bD_gram_pos R hinv.hdet hcut_le)).le
        linarith
      · exact Or.inr hdone
    · -- Dirty (`dirty ≠ 0`): 2543 taken -> `lbl_sd_frame_start (2477)`
      obtain ⟨s17, r17, hpc17, hm17, hr17⟩ := step_bne_ex (regions := regions) (idx := 2543) (target := lbl_sd_frame_start) (by omega) hpc16 dec_2543
        (Or.inl ⟨by rw [hx7_16, rdW_of_mem_eq hm15, getReg_x0]; exact hdz,
          pc_branch_bwd (idx := 2543) (off := 7928) (target := 2477) (by decide) (by decide) (by omega) (by omega)⟩)
      have hm17_14 : s17.mem = s14.mem := hm17.trans hm16_14
      have hregs17 : FPRegs dlay.toFPLayout s17 := FPRegs.of_sregs (fun r _ => hr17 r) hregs16
      have hcy_d : (64 + cyChild) + 1 ≤ 30 + (rem' + 1) * (70 + cyChild) := by
        have h1 : 1 * (70 + cyChild) ≤ (rem' + 1) * (70 + cyChild) := Nat.mul_le_mul_right _ (by omega); omega
      exact ⟨s17, R1, MU1, D1, (hrun_step.thenDo (GuardedRunsLe.of_exact r17)).mono hcy_d hcy_d,
        hregs17, sdStatic_of_mem_eq hst14 hm17_14, hasSDStack_of_mem_eq hstk14 hm17_14,
        hhdr14.of_mem_eq hm17_14, (hmem_s_14.mono fun _ => slideRunMod_mono_sp dlay (by omega)).trans (MemExcept.of_mem_eq hm17_14 _),
        hlat1, hinv1,
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_14_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm17_14 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm17_14 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
        fun m hm ho => hsod1 m hm (by rcases ho with h|h; left; dsimp [ca]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega; right; dsimp [cstop]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega),
        hbD1_all, Or.inl ⟨hpc17, hdir_br.2 hdz⟩,
        fun r c hr hc => by rw [getS_of_mem_eq hm17_14]; exact hB14 r c hr hc,
        fun j hj => by rw [getS_of_mem_eq hm17_14]; exact hD14 j hj,
        fun r j hr hrj => by rw [getS_of_mem_eq hm17_14]; exact hMU14 r j hr hrj⟩

private theorem lll_gsRatio_ge_37_50 {k a q : Nat} {R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {alpha : ℚ} (hinv : FPCholeskyInv R MU D k FP_P alpha) (ha50 : alpha ≤ 50 / 37)
    (haq : a + q ≤ k) :
    ∀ j < q, ((37 : ℝ) / 50) ^ j ≤ gsSqR R (a + j) / gsSqR R a := by
  have hdet := hinv.hdet
  intro j
  induction j with
  | zero =>
    intro hj; rw [pow_zero, Nat.add_zero, div_self (gsSqR_pos R hdet (by omega)).ne']
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have hlov := hinv.hlov (a + j) (by omega)
    have hga : 0 < gsSqR R a := gsSqR_pos R hdet (by omega)
    have hstepQ : gsSqQ R (a + j) (by omega) ≤ (50 / 37 : ℚ) * gsSqQ R (a + j + 1) (by omega) :=
      hlov.trans (mul_le_mul_of_nonneg_right ha50 (bStar_props R hdet (a + j + 1) (by omega)).2.1.le)
    have hstepR : (37 / 50 : ℝ) * gsSqR R (a + j) ≤ gsSqR R (a + j + 1) := by
      rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)]
      have hR : (gsSqQ R (a + j) (by omega) : ℝ) ≤ (50 / 37 : ℝ) * (gsSqQ R (a + j + 1) (by omega) : ℝ) := by
        have hcast := (Rat.cast_le (K := ℝ)).mpr hstepQ
        simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hcast
      linarith
    rw [pow_succ']
    calc (37 / 50 : ℝ) * ((37 / 50 : ℝ) ^ j)
        ≤ (37 / 50 : ℝ) * (gsSqR R (a + j) / gsSqR R a) := mul_le_mul_of_nonneg_left hprev (by norm_num)
      _ = ((37 / 50 : ℝ) * gsSqR R (a + j)) / gsSqR R a := by ring
      _ ≤ gsSqR R (a + j + 1) / gsSqR R a := div_le_div_of_nonneg_right hstepR hga.le

private theorem lll_dualGsRatio_ge_37_50 {k a q : Nat} {R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {alpha : ℚ} (hinv : FPCholeskyInv R MU D k FP_P alpha) (ha50 : alpha ≤ 50 / 37)
    (haq : a + q ≤ k) :
    ∀ j < q, ((37 : ℝ) / 50) ^ j ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)) := by
  have hdet := hinv.hdet
  intro j
  induction j with
  | zero =>
    intro hj; rw [pow_zero, Nat.sub_zero, div_self (gsSqR_pos R hdet (by omega)).ne']
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    let p := a + (q - 1 - (j + 1))
    have hp1 : p + 1 = a + (q - 1 - j) := by dsimp [p]; omega
    have hlov := hinv.hlov p (by dsimp [p]; omega)
    have hstepQ : gsSqQ R p (by dsimp [p]; omega) ≤ (50 / 37 : ℚ) * gsSqQ R (p + 1) (by dsimp [p]; omega) :=
      hlov.trans (mul_le_mul_of_nonneg_right ha50 (bStar_props R hdet (p + 1) (by dsimp [p]; omega)).2.1.le)
    have hstepR : gsSqR R p ≤ (50 / 37 : ℝ) * gsSqR R (p + 1) := by
      rw [gsSqR_eq R (by dsimp [p]; omega), gsSqR_eq R (by dsimp [p]; omega)]
      have hcast := (Rat.cast_le (K := ℝ)).mpr hstepQ
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hcast
    have hgp : 0 < gsSqR R p := gsSqR_pos R hdet (by dsimp [p]; omega)
    have hgl : 0 < gsSqR R (a + (q - 1)) := gsSqR_pos R hdet (by omega)
    have hdiv_step : (37 / 50 : ℝ) * (gsSqR R (a + (q - 1)) / gsSqR R (p + 1)) ≤ gsSqR R (a + (q - 1)) / gsSqR R p := by
      rw [show (37 / 50 : ℝ) * (gsSqR R (a + (q - 1)) / gsSqR R (p + 1)) =
          gsSqR R (a + (q - 1)) / ((50 / 37 : ℝ) * gsSqR R (p + 1)) by field_simp]
      exact div_le_div_of_nonneg_left hgl.le hgp hstepR
    rw [← hp1] at hprev
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left hprev (by norm_num)).trans hdiv_step

/-- Verified Inner Pass Loop (`2477..2570`): runs `P0 → P1 → P2 → P3` up to `rem3 + 1` passes until clean! -/
private theorem run_sd_inner_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL30 nodeCapLLL37 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL30 nodeCapLLL37)
    {sp ret mode base stop b1 maxS rep cyChild nodeCapP3 : Nat}
    {frs frs' : Fin 2 → SDBoundaries}
    (hsp : sp < 2) (hmode : mode = 0 ∨ mode = 1) (hb1_2 : 2 ≤ b1)
    (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ maxS) (hmaxS_le : maxS ≤ 2 * b1)
    (hmaxS_96 : maxS ≤ FP_MAX_Q) (hstop : stop ≤ k)
    (hp3_prof : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ min (2 * b1 - 1) (stop - base) - (b1 - 1) →
      (∀ j < q, 0 < gsRatio j) → (∀ j < q, ((37 : ℝ) / 50) ^ j ≤ gsRatio j) →
      (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < q, gsLoBound q ≤ gsRatio j))
    {hb_lt : base < 2 ^ 63 ∧ (if mode = 0 then base + b1 else stop - b1) < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 2, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, if mode = 0 then base + b1 else stop - b1, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hchild : ChildRunner dlay p B0 b1 sp cyChild) :
    let cut := if mode = 0 then base + b1 else stop - b1
    ∀ (rem3 : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      (993 : Int) ^ rem3 * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop) < (1000 : Int) ^ rem3 →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) →
      FPRegs dlay.toFPLayout s →
      SDStatic dlay s →
      HasSDStack dlay (sp + 1) frs' s →
      FrameHdr dlay sp ret mode base stop b1 cut rep s →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf
          ((rem3 + 1) * cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3)
          ((rem3 + 1) * cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 2570) ∧
        sf.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) ∧
        FPRegs dlay.toFPLayout sf ∧
        SDStatic dlay sf ∧
        HasSDStack dlay (sp + 1) frs' sf ∧
        FrameHdr dlay sp ret mode base stop b1 cut rep sf ∧
        MemExcept s sf (SlideRunMod dlay sp) ∧
        SameRowLat Rf B0 ∧
        FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        DirtyTrack dlay 993 1000 sp frs R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9916 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        (mode = 0 → PrimalCleanFP 9919 10000 Rf base cut ∧
          PrimalCleanFP 9919 10000 Rf (cut - 1) (base + min (2 * b1 - 1) (stop - base)) ∧
          ∀ r, 2 ≤ r → r < stop - base → DualCleanFP 9919 10000 Rf (base + if r ≤ b1 then 1 else b1) (base + r + 1)) ∧
        (mode = 1 → DualCleanFP 9919 10000 Rf cut stop ∧
          DualCleanFP 9919 10000 Rf (stop - min (2 * b1 - 1) (stop - base)) (cut + 1) ∧
          ∀ u, 2 ≤ u → u < stop - base → PrimalCleanFP 9919 10000 Rf (stop - 1 - u) (stop - if u ≤ b1 then 1 else b1)) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro cut
  have hdb_lt := dlay.db_lt_pow64
  have hf_8r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 1 < 52 by omega)
  have hf_16r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 2 < 52 by omega)
  have hf_24r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 3 < 52 by omega)
  have hf_32r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 4 < 52 by omega)
  have hf_40r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 5 < 52 by omega)
  have hf_56w := dlay.dbHdr_ok.word (show 32 + 10 * sp + 7 < 52 by omega)
  have hf_64w := dlay.dbHdr_ok.word (show 32 + 10 * sp + 8 < 52 by omega)
  have hf_64r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 8 < 52 by omega)
  have ha8 : dlay.db + 8 * (32 + 10 * sp + 1) = dlay.frameAddr sp + 8 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha32 : dlay.db + 8 * (32 + 10 * sp + 4) = dlay.frameAddr sp + 32 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha40 : dlay.db + 8 * (32 + 10 * sp + 5) = dlay.frameAddr sp + 40 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha64 : dlay.db + 8 * (32 + 10 * sp + 8) = dlay.frameDirty sp := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
  rw [ha8] at hf_8r; rw [ha16] at hf_16r; rw [ha24] at hf_24r; rw [ha32] at hf_32r; rw [ha40] at hf_40r; rw [ha56] at hf_56w; rw [ha64] at hf_64w hf_64r
  intro rem3
  induction rem3 with
  | zero =>
    intro R MU D s hpow _ hinv
    exfalso
    have h1 := bD_gram_pos R hinv.hdet (by omega : base ≤ k)
    have h2 := bD_gram_pos R hinv.hdet (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega : cut ≤ k)
    have h3 := bD_gram_pos R hinv.hdet hstop
    simp only [pow_zero, one_mul] at hpow
    have h12 : 1 ≤ bD (gramMat R) base * bD (gramMat R) cut := by nlinarith
    nlinarith
  | succ rem3' ih =>
    intro R MU D s hpow hlat hinv hpc hregs hst hstk hhdr hB hD hMU
    -- 2477..2486: Clear dirty (`fp[64] := 0`), setup P0 `(mode, p0a, p0stop, 1)`, call `lbl_fp_slide_run`!
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 2477) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_2477
      (pc_jal_bwd (idx := 2477) (off := 2094920) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hsd2_eq, hsd2_ne, hr2⟩ := step_sd_ex (idx := 2478) (addr := dlay.frameDirty sp) (by omega) hpc1 dec_2478
      (by rw [hx6_1v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hf_64w.1 hf_64w.2.1 hf_64w.2.2
    have hmem_s_2 : MemExcept s s2 (fun a => a = dlay.frameDirty sp) := fun a ha hne => by rw [hsd2_ne a ha hne, rdW_of_mem_eq hm1]
    have hdir2 : rdW s2 (dlay.frameDirty sp) = BitVec.ofNat 64 0 := by rw [hsd2_eq, getReg_x0]
    have hx6_2 : s2.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr2 .x6).trans hx6_1v
    have hregs2 : FPRegs dlay.toFPLayout s2 := FPRegs.of_sregs (fun r _ => hr2 r) hregs1
    have hkeep_2 : ∀ off < 64, rdW s2 (dlay.frameAddr sp + off) = rdW s (dlay.frameAddr sp + off) := fun off hoff =>
      hmem_s_2 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameDirty; omega)
    have hhdr2 : FrameHdr dlay sp ret mode base stop b1 cut rep s2 :=
      ⟨(hkeep_2 0 (by decide)).trans hhdr.hret, (hkeep_2 8 (by decide)).trans hhdr.hmode,
       (hkeep_2 16 (by decide)).trans hhdr.hbase, (hkeep_2 24 (by decide)).trans hhdr.hstop,
       (hkeep_2 32 (by decide)).trans hhdr.hb1, (hkeep_2 40 (by decide)).trans hhdr.hcut,
       (hkeep_2 48 (by decide)).trans hhdr.hrep⟩
    have hst2 : SDStatic dlay s2 := sdStatic_of_loopMod hst (hmem_s_2.mono fun _ h => by
      rw [h]; exact dirtyMod_to_sdLoopMod dlay (by unfold DirtyMod; rcases (show sp = 0 ∨ sp = 1 by omega) with rfl | rfl <;> simp))
    have hstk2 : HasSDStack dlay (sp + 1) frs' s2 := by
      have hk : ∀ a, a ≠ dlay.frameDirty sp → a < 2 ^ 64 → rdW s2 a = rdW s a := fun a hne ha => hmem_s_2 a ha hne
      exact ⟨hstk.hsp_le, (hk _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk.hsp_w,
        fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hbase sl hsl),
        fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hstop sl hsl),
        fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hcut sl hsl)⟩
    -- 2479..2486: Load mode/base/cut -> if mode≠0 set x11:=cut, x12:=stop -> x13:=1 -> JAL lbl_fp_slide_run
    obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_ld_ex (idx := 2479) (addr := dlay.frameAddr sp + 8) (by omega) hpc2 dec_2479
      (by rw [hx6_2, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_ld_ex (idx := 2480) (addr := dlay.frameAddr sp + 16) (by omega) hpc3 dec_2480
      (by rw [hr3 .x6 (by decide), hx6_2, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx12_5, hr5⟩ := step_ld_ex (idx := 2481) (addr := dlay.frameAddr sp + 40) (by omega) hpc4 dec_2481
      (by rw [hr4 .x6 (by decide), hr3 .x6 (by decide), hx6_2, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
    have hm5_2 : s5.mem = s2.mem := hm5.trans (hm4.trans hm3)
    have hx10_5 : s5.getReg .x10 = BitVec.ofNat 64 mode := by rw [hr5 .x10 (by decide), hr4 .x10 (by decide), hx10_3, hhdr2.hmode]
    have hx11_5 : s5.getReg .x11 = BitVec.ofNat 64 base := by rw [hr5 .x11 (by decide), hx11_4, rdW_of_mem_eq hm3, hhdr2.hbase]
    have hx12_5v : s5.getReg .x12 = BitVec.ofNat 64 cut := by rw [hx12_5, rdW_of_mem_eq (hm4.trans hm3), hhdr2.hcut]
    have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans hx6_2))
    have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 r hne.2.2).trans ((hr4 r hne.2.1).trans (hr3 r hne.1))) hregs2
    let p0a : Nat := if mode = 0 then base else cut
    let p0stop : Nat := if mode = 0 then cut else stop
    have hp0_setup : ∃ s8 : State, GuardedRunsLe regions s5 s8 4 4 ∧
        s8.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p0_call) ∧ s8.mem = s5.mem ∧
        FPRegs dlay.toFPLayout s8 ∧
        s8.getReg .x10 = BitVec.ofNat 64 mode ∧
        s8.getReg .x11 = BitVec.ofNat 64 p0a ∧
        s8.getReg .x12 = BitVec.ofNat 64 p0stop := by
      rcases hmode with rfl | rfl
      · obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_beq_ex (regions := regions) (idx := 2482) (target := lbl_sd_p0_call) (by omega) hpc5 dec_2482
          (Or.inl ⟨by rw [hx10_5, getReg_x0], pc_branch_fwd (idx := 2482) (off := 12) (target := 2485) (by decide) (by omega)⟩)
        exact ⟨t6, (GuardedRunsLe.of_exact rt6).mono (by omega) (by omega), hpct6, hmt6,
          FPRegs.of_sregs (fun r _ => hrt6 r) hregs5, (hrt6 .x10).trans hx10_5, (hrt6 .x11).trans hx11_5, (hrt6 .x12).trans hx12_5v⟩
      · obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_beq_ex (regions := regions) (idx := 2482) (target := 2483) (by omega) hpc5 dec_2482
          (Or.inr ⟨by rw [hx10_5, getReg_x0]; decide, rfl⟩)
        obtain ⟨t7, rt7, hpct7, hmt7, hx11_7, hrt7⟩ := step_mv_bv_ex (idx := 2483) (by omega) hpct6 dec_2483 ((hrt6 .x12).trans hx12_5v) (by decide)
        obtain ⟨t8, rt8, hpct8, hmt8, hx12_8, hrt8⟩ := step_ld_ex (idx := 2484) (addr := dlay.frameAddr sp + 24) (by omega) hpct7 dec_2484
          (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
          hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
        have hregs8 : FPRegs dlay.toFPLayout t8 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt8 r hne.2).trans ((hrt7 r hne.1).trans (hrt6 r))) hregs5
        exact ⟨t8, (((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).mono (by omega) (by omega),
          hpct8, hmt8.trans (hmt7.trans hmt6), hregs8,
          (hrt8 .x10 (by decide)).trans ((hrt7 .x10 (by decide)).trans ((hrt6 .x10).trans hx10_5)),
          (hrt8 .x11 (by decide)).trans hx11_7, by dsimp [p0stop]; rw [hx12_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_2)), hhdr2.hstop]⟩
    obtain ⟨s8, r_p0s, hpc8, hm8_5, hregs8, hx10_8, hx11_8, hx12_8⟩ := hp0_setup
    obtain ⟨s9, r9, hpc9, hm9, hx13_9, hr9⟩ := step_li_nat_ex (regions := regions) (idx := 2485) (rd := .x13) (rd_nat := 1) (by omega) hpc8 dec_2485 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx1_10, hr10⟩ := step_jal_ex (regions := regions) (idx := 2486) (target := lbl_fp_slide_run) (by omega) hpc9 dec_2486
      (pc_jal_bwd (idx := 2486) (off := 2097016) (target := 2452) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm10_2 : s10.mem = s2.mem := hm10.trans (hm9.trans (hm8_5.trans hm5_2))
    have hregs10 : FPRegs dlay.toFPLayout s10 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr10 r hne.1).trans (hr9 r hne.2)) hregs8
    have hdisj_p0 : StackDisjoint mode p0a p0stop (sp + 1) frs' :=
      stackDisjoint_child hsp hfrs_lt hfrs_sp hdisj_p
        (by dsimp [p0a, cut]; rcases hmode with rfl | rfl <;> simp <;> omega)
        (by dsimp [p0stop, cut]; rcases hmode with rfl | rfl <;> simp <;> omega)
        (by dsimp [p0a, p0stop]; right; right; rcases hmode with rfl | rfl <;> rfl)
        (by dsimp [p0a, p0stop, cut]; rcases hmode with rfl | rfl <;> simp <;> omega)
    obtain ⟨s11, R1, MU1, D1, r11, hpc11, hregs11, hst11, hstk11, hmem11, hlat1, hinv1, hdt1, hsod1, hbD1, hcl0_1, hcl1_1, hB11, hD11, hMU11⟩ :=
      hchild R MU D (cmode := mode) (ca := p0a) (cstop := p0stop) (cret := 2487) (frs := frs')
        hmode (by dsimp [p0a, p0stop, cut]; rcases hmode with rfl | rfl <;> simp <;> omega)
        (by dsimp [p0a, p0stop, cut]; rcases hmode with rfl | rfl <;> simp <;> omega)
        (by dsimp [p0stop, cut]; rcases hmode with rfl | rfl <;> simp <;> omega)
        (by omega) hdisj_p0 hlat hinv hpc10 hx1_10
        ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8))
        ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans hx11_8))
        ((hr10 .x12 (by decide)).trans ((hr9 .x12 (by decide)).trans hx12_8))
        ((hr10 .x13 (by decide)).trans hx13_9) hregs10
        (sdStatic_of_mem_eq hst2 hm10_2) (hasSDStack_of_mem_eq hstk2 hm10_2)
        (fun r c hr hc => by
          rw [getS_of_mem_eq hm10_2]
          exact (getS_congr fun l hl => hmem_s_2 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega)
            (not_eq_frameDirty_bAddr dlay hr hc hl)).trans (hB r c hr hc))
        (fun j hj => by
          rw [getS_of_mem_eq hm10_2]
          exact (getS_congr fun l hl => hmem_s_2 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega)
            (not_eq_frameDirty_dAddr dlay hj hl)).trans (hD j hj))
        (fun i j hi hij => by
          rw [getS_of_mem_eq hm10_2]
          exact (getS_congr fun l hl => hmem_s_2 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega)
            (not_eq_frameDirty_muAddr dlay hi hij hl)).trans (hMU i j hi hij))
    have hmem_s_11 : MemExcept s s11 (SlideRunMod dlay sp) :=
      (hmem_s_2.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange FPSlideDualLayout.frameDirty; omega⟩)).trans
        (((MemExcept.of_mem_eq hm10_2 _).trans hmem11).mono fun _ => slideRunMod_mono_sp dlay (by omega))
    have hhdr11 : FrameHdr dlay sp ret mode base stop b1 cut rep s11 :=
      FrameHdr.of_memExcept_slide (by omega) hsp hhdr2 ((MemExcept.of_mem_eq hm10_2 _).trans hmem11)
    have hdt_2_11 : DirtyTrack dlay 993 1000 (sp + 1) frs' R R1 s2 s11 :=
      dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm10_2 _) hdt1
    have hdt_s_11_p : DirtyTrack dlay 993 1000 sp frs R R1 s s11 := fun sl hsl => by
      have hne : dlay.frameDirty sl.val ≠ dlay.frameDirty sp := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
      have heq : rdW s2 (dlay.frameDirty sl.val) = rdW s (dlay.frameDirty sl.val) :=
        hmem_s_2 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega) hne
      have h := hdt_2_11 sl (by omega); rw [hfrs_lt sl hsl] at h
      exact ⟨fun h1 => h.1 (heq.trans h1), fun h0 => h.2 (heq.trans h0)⟩
    have hbD1_all : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat R1) m ≤ bD (gramMat R) m := fun m hm hc =>
      hbD1 m hm (by
        dsimp [p0a, p0stop, cut]
        rcases hmode with rfl | rfl <;> rcases hc with h | h | h | h <;>
          simp only [cut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (by omega)))
    have hdir_p0 := dirty_branch_of_track hinv.hdet hinv1.hdet hsp (by omega)
      (by rcases hmode with rfl|rfl <;> simp only [cut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega) hstop
      hfrs_sp hdir2 hdt_2_11
      (hbD1_all base (by omega) (Or.inl le_rfl))
      (hbD1_all cut (by rcases hmode with rfl|rfl <;> simp only [cut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega) (Or.inr (Or.inr (Or.inl rfl))))
      (hbD1_all stop hstop (Or.inr (Or.inl le_rfl)))
    -- 2487..2489: check dirty after P0
    obtain ⟨s12, r12, hpc12, hm12, hregs12, _, hx6_12, _⟩ := call_load_fp dlay (idx := 2487) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc11 dec_2487
      (pc_jal_bwd (idx := 2487) (off := 2094880) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs11 hstk11.hsp_w
    have hx6_12v : s12.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_12
    obtain ⟨s13, r13, hpc13, hm13, hx7_13, hr13⟩ := step_ld_ex (idx := 2488) (addr := dlay.frameDirty sp) (by omega) hpc12 dec_2488
      (by rw [hx6_12v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hf_64r.1 hf_64r.2.1 hf_64r.2.2 (by decide)
    have hm13_11 : s13.mem = s11.mem := hm13.trans hm12
    have hregs13 : FPRegs dlay.toFPLayout s13 := FPRegs.of_sregs (fun r hr =>
      hr13 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs12
    have hrun_p0 : GuardedRunsLe regions s s13 (70 + cyChild) (70 + cyChild) := by
      have ha := ((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r_p0s).thenDo
        (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)
      exact (((ha.thenDo r11).thenDo r12).thenDo (GuardedRunsLe.of_exact r13)).mono (by omega) (by omega)
    -- Helper to close any restart at `lbl_sd_frame_start (2477)` via `ih`!
    have hrestart : ∀ (sr : State) (Rr : Fin k → Fin k → Int) (MUr : Nat → Nat → Int) (Dr : Nat → Int),
        GuardedRunsLe regions s sr (cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3)
          (cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3) →
        sr.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) →
        FPRegs dlay.toFPLayout sr → SDStatic dlay sr → HasSDStack dlay (sp + 1) frs' sr →
        FrameHdr dlay sp ret mode base stop b1 cut rep sr →
        MemExcept s sr (SlideRunMod dlay sp) → SameRowLat Rr B0 → FPCholeskyInv Rr MUr Dr k FP_P p.alpha →
        DirtyTrack dlay 993 1000 sp frs R Rr s sr →
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9916 10000 R Rr m hm) →
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rr) m ≤ bD (gramMat R) m) →
        (1000 : Int) * (bD (gramMat Rr) base * bD (gramMat Rr) cut * bD (gramMat Rr) stop) <
          (993 : Int) * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop) →
        (∀ r c (hr : r < k) (hc : c < k), getS sr (dlay.bAddr r c) FP_L_B = Rr ⟨r, hr⟩ ⟨c, hc⟩) →
        (∀ j < k, getS sr (dlay.dAddr j) FP_L_W = Dr j) →
        (∀ i j, i < k → j < i → getS sr (dlay.muAddr i j) FP_L_MU = MUr i j) →
        ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
          GuardedRunsLe regions s sf
            ((rem3' + 1 + 1) * cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3)
            ((rem3' + 1 + 1) * cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3) ∧
          sf.pc = BitVec.ofNat 64 (4096 + 4 * 2570) ∧ sf.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) ∧
          FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay (sp + 1) frs' sf ∧
          FrameHdr dlay sp ret mode base stop b1 cut rep sf ∧ MemExcept s sf (SlideRunMod dlay sp) ∧
          SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
          DirtyTrack dlay 993 1000 sp frs R Rf s sf ∧
          (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9916 10000 R Rf m hm) ∧
          (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
            bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
          (mode = 0 → PrimalCleanFP 9919 10000 Rf base cut ∧
            PrimalCleanFP 9919 10000 Rf (cut - 1) (base + min (2 * b1 - 1) (stop - base)) ∧
            ∀ r, 2 ≤ r → r < stop - base → DualCleanFP 9919 10000 Rf (base + if r ≤ b1 then 1 else b1) (base + r + 1)) ∧
          (mode = 1 → DualCleanFP 9919 10000 Rf cut stop ∧
            DualCleanFP 9919 10000 Rf (stop - min (2 * b1 - 1) (stop - base)) (cut + 1) ∧
            ∀ u, 2 ≤ u → u < stop - base → PrimalCleanFP 9919 10000 Rf (stop - 1 - u) (stop - if u ≤ b1 then 1 else b1)) ∧
          (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
          (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
          (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
      intro sr Rr MUr Dr hrun_r hpcr hregsr hstr hstkr hhdrr hmemr hlatr hinvr hdtr hsodr hbDr hdropr hBr hDr hMUr
      obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hx6f, hregsf, hstf, hstkf, hhdrf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hcl0f, hcl1f, hBf, hDf, hMUf⟩ :=
        ih Rr MUr Dr sr (pow993_step hpow hdropr) hlatr hinvr hpcr hregsr hstr hstkr hhdrr hBr hDr hMUr
      have hcy : cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3 +
          (rem3' + 1) * cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3 ≤
          (rem3' + 1 + 1) * cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3 := by ring_nf; omega
      exact ⟨sf, Rf, MUf, Df, (hrun_r.thenDo rf).mono hcy hcy, hpcf, hx6f, hregsf, hstf, hstkf, hhdrf, hmemr.trans hmemf,
        hlatf, hinvf, dirtyTrack_compose_frame hdisj_p hdtr hdtf (fun m hm hc => hbDf m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))),
        fun m hm ho => spanOrDropB_compose_le hm (hsodr m hm ho) (hsodf m hm ho) (hbDf m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
        fun m hm hc => (hbDf m hm hc).trans (hbDr m hm hc), hcl0f, hcl1f, hBf, hDf, hMUf⟩
    by_cases hdz0 : rdW s11 (dlay.frameDirty sp) = BitVec.ofNat 64 0
    · -- P0 clean (`dirty = 0`): 2489 not taken -> 2490..2494 (`fp[56] := s - 1`) -> run P1!
      obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_bne_ex (regions := regions) (idx := 2489) (target := 2490) (by omega) hpc13 dec_2489
        (Or.inr ⟨by rw [hx7_13, rdW_of_mem_eq hm12, hdz0, getReg_x0], rfl⟩)
      have hx6_14 : s14.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr14 .x6).trans ((hr13 .x6 (by decide)).trans hx6_12v)
      obtain ⟨s15, r15, hpc15, hm15, hx28_15, hr15⟩ := step_ld_ex (idx := 2490) (addr := dlay.frameAddr sp + 24) (by omega) hpc14 dec_2490
        (by rw [hx6_14, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
      obtain ⟨s16, r16, hpc16, hm16, hx29_16, hr16⟩ := step_ld_ex (idx := 2491) (addr := dlay.frameAddr sp + 16) (by omega) hpc15 dec_2491
        (by rw [hr15 .x6 (by decide), hx6_14, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
      obtain ⟨s17, r17, hpc17, hm17, hx28_17, hr17⟩ := step_sub_nat_ex (regions := regions) (idx := 2492) (by omega) hpc16 dec_2492
        (by rw [hr16 .x28 (by decide), hx28_15, rdW_of_mem_eq (hm14.trans hm13_11), hhdr11.hstop])
        (by rw [hx29_16, rdW_of_mem_eq (hm15.trans (hm14.trans hm13_11)), hhdr11.hbase]) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
      obtain ⟨s18, r18, hpc18, hm18, hx28_18, hr18⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 2493) (a := stop - base) (off := 1)
        (by omega) hpc17 dec_2493 hx28_17 (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
      obtain ⟨s19, r19, hpc19, hsd19_eq, hsd19_ne, hr19⟩ := step_sd_ex (idx := 2494) (addr := dlay.frameAddr sp + 56) (by omega) hpc18 dec_2494
        (by rw [hr18 .x6 (by decide), hr17 .x6 (by decide), hr16 .x6 (by decide), hr15 .x6 (by decide), hx6_14,
                show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
      have hm18_11 : s18.mem = s11.mem := hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13_11))))
      have hmem_11_19 : MemExcept s11 s19 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by
        rw [hsd19_ne a ha hne, rdW_of_mem_eq hm18_11]
      have hregs19 : FPRegs dlay.toFPLayout s19 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr19 r).trans ((hr18 r hne.1).trans ((hr17 r hne.1).trans ((hr16 r hne.2).trans ((hr15 r hne.1).trans (hr14 r)))))) hregs13
      have hst19 : SDStatic dlay s19 := sdStatic_of_loopMod hst11 (hmem_11_19.mono fun _ h => by
        rw [h]; exact slideRunMod_to_sdLoopMod dlay (Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)))
      have hstk19 : HasSDStack dlay (sp + 1) frs' s19 := by
        have hk : ∀ a, a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s19 a = rdW s11 a := fun a hne ha => hmem_11_19 a ha hne
        exact ⟨hstk11.hsp_le, (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk11.hsp_w,
          fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk11.hbase sl hsl),
          fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk11.hstop sl hsl),
          fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk11.hcut sl hsl)⟩
      have hhdr19 : FrameHdr dlay sp ret mode base stop b1 cut rep s19 := by
        have hk : ∀ off < 56, rdW s19 (dlay.frameAddr sp + off) = rdW s11 (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_11_19 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
        exact ⟨(hk 0 (by decide)).trans hhdr11.hret, (hk 8 (by decide)).trans hhdr11.hmode,
               (hk 16 (by decide)).trans hhdr11.hbase, (hk 24 (by decide)).trans hhdr11.hstop,
               (hk 32 (by decide)).trans hhdr11.hb1, (hk 40 (by decide)).trans hhdr11.hcut,
               (hk 48 (by decide)).trans hhdr11.hrep⟩
      have hdir19 : rdW s19 (dlay.frameDirty sp) = BitVec.ofNat 64 0 :=
        (hmem_11_19 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          (by unfold FPSlideDualLayout.frameDirty; omega)).trans hdz0
      -- Run Phase 1 (`run_sd_p1_lp`, `rem = stop - base - 1 - b1`)!
      obtain ⟨s20, R2, MU2, D2, r20, hregs20, hst20, hstk20, hhdr20, hmem20, hlat2, hinv2, hdt2, hsod2, hbD2, hout20, hB20, hD20, hMU20⟩ :=
        run_sd_p1_lp dlay p B0 hsp hmode hb1_2 hs_lo (by omega) hstop rfl hfrs_lt hfrs_sp hdisj_p hchild
          (stop - base - 1 - b1) R1 MU1 D1 s19 (by omega) hlat1 hinv1 hpc19 hregs19 hst19 hstk19 hhdr19
          (by rw [hsd19_eq, hx28_18, show b1 + (stop - base - 1 - b1) = stop - base - 1 by omega]) hdir19
          (fun hm0 => ⟨by simpa only [p0a, p0stop, cut, hm0, ↓reduceIte] using hcl0_1 hm0, fun _ h1 h2 => by omega⟩)
          (fun hm1 => ⟨by simpa only [p0a, p0stop, cut, hm1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using hcl1_1 hm1, fun _ h1 h2 => by omega⟩)
          (fun r c hr hc => (getS_congr fun l hl => hmem_11_19 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
            have h := not_trimMod_bAddr dlay (sp := sp) hr hc hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hB11 r c hr hc))
          (fun j hj => (getS_congr fun l hl => hmem_11_19 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
            have h := not_trimMod_dAddr dlay (sp := sp) hj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hD11 j hj))
          (fun i j hi hij => (getS_congr fun l hl => hmem_11_19 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
            have h := not_trimMod_muAddr dlay (sp := sp) hi hij hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hMU11 i j hi hij))
      have hmem_s_20 : MemExcept s s20 (SlideRunMod dlay sp) :=
        (hmem_s_11.trans (hmem_11_19.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange; omega⟩))).trans hmem20
      have hdt_s_19_p : DirtyTrack dlay 993 1000 sp frs R R1 s s19 :=
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_11_p (fun sl _ => by
          have heq := hmem_11_19 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
            (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩)
      have hdt_s_20_p : DirtyTrack dlay 993 1000 sp frs R R2 s s20 :=
        dirtyTrack_compose_frame hdisj_p hdt_s_19_p hdt2 (fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))))
      have hsod_s_20 : ∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9916 10000 R R2 m hm := fun m hm ho =>
        spanOrDropB_compose_le hm (hsod1 m hm (by rcases ho with h|h; left; dsimp [p0a, cut]; rcases hmode with rfl|rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega; right; dsimp [p0stop, cut]; rcases hmode with rfl|rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega))
          (hsod2 m hm ho) (hbD2 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
      have hbD_s_20 : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat R2) m ≤ bD (gramMat R) m := fun m hm hc => (hbD2 m hm hc).trans (hbD1_all m hm hc)
      have hrun_s_20 : GuardedRunsLe regions s s20 (100 + (stop - base - b1) * (70 + cyChild)) (100 + (stop - base - b1) * (70 + cyChild)) := by
        have h1 := (((((hrun_p0.thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
          (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
          (GuardedRunsLe.of_exact r19)
        have hcy : (70 + cyChild) + 6 + (30 + (stop - base - 1 - b1) * (70 + cyChild)) ≤
            100 + (stop - base - b1) * (70 + cyChild) := by
          have heq : (stop - base - b1) * (70 + cyChild) = (stop - base - 1 - b1) * (70 + cyChild) + (70 + cyChild) := by
            rw [← Nat.succ_mul, show (stop - base - 1 - b1).succ = stop - base - b1 by omega]
          omega
        exact (h1.thenDo r20).mono hcy hcy
      rcases hout20 with ⟨hpc20_r, hdrop20⟩ | ⟨hpc20_p2, hx6_20, hdir20, hcl0_20, hcl1_20⟩
      · -- P1 restarted!
        have hprod1 : bD (gramMat R1) base * bD (gramMat R1) cut * bD (gramMat R1) stop ≤
            bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop :=
          mul_le_mul (mul_le_mul (hbD1_all base (by omega) (Or.inl le_rfl))
            (hbD1_all cut (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) (Or.inr (Or.inr (Or.inl rfl))))
            (bD_gram_pos R1 hinv1.hdet (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega)).le (bD_gram_pos R hinv.hdet (by omega)).le)
            (hbD1_all stop hstop (Or.inr (Or.inl le_rfl))) (bD_gram_pos R1 hinv1.hdet hstop).le
            (mul_pos (bD_gram_pos R hinv.hdet (by omega)) (bD_gram_pos R hinv.hdet (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega))).le
        have hcy_le : 100 + (stop - base - b1) * (70 + cyChild) ≤ cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3 := by
          unfold cySDPass; have : (stop - base - b1) * (70 + cyChild) ≤ maxS * (70 + cyChild) := Nat.mul_le_mul_right _ (by omega); omega
        exact hrestart s20 R2 MU2 D2 (hrun_s_20.mono hcy_le hcy_le) hpc20_r hregs20 hst20 hstk20 hhdr20
          hmem_s_20 hlat2 hinv2 hdt_s_20_p hsod_s_20 hbD_s_20 (by linarith) hB20 hD20 hMU20
      · -- P1 finished cleanly at `lbl_sd_p2_init (2521)`!
        -- 2521: LD x28, 32(x6); 2522: SD x6, x28, 56
        obtain ⟨s21, r21, hpc21, hm21, hx28_21, hr21⟩ := step_ld_ex (idx := 2521) (addr := dlay.frameAddr sp + 32) (by omega) hpc20_p2 dec_2521
          (by rw [hx6_20, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hf_32r.1 hf_32r.2.1 hf_32r.2.2 (by decide)
        obtain ⟨s22, r22, hpc22, hsd22_eq, hsd22_ne, hr22⟩ := step_sd_ex (idx := 2522) (addr := dlay.frameAddr sp + 56) (by omega) hpc21 dec_2522
          (by rw [hr21 .x6 (by decide), hx6_20, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
        have hmem_20_22 : MemExcept s20 s22 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by
          rw [hsd22_ne a ha hne, rdW_of_mem_eq hm21]
        have hregs22 : FPRegs dlay.toFPLayout s22 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr22 r).trans (hr21 r hne)) hregs20
        have hst22 : SDStatic dlay s22 := sdStatic_of_loopMod hst20 (hmem_20_22.mono fun _ h => by
          rw [h]; exact slideRunMod_to_sdLoopMod dlay (Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)))
        have hstk22 : HasSDStack dlay (sp + 1) frs' s22 := by
          have hk : ∀ a, a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s22 a = rdW s20 a := fun a hne ha => hmem_20_22 a ha hne
          exact ⟨hstk20.hsp_le, (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk20.hsp_w,
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk20.hbase sl hsl),
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk20.hstop sl hsl),
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk20.hcut sl hsl)⟩
        have hhdr22 : FrameHdr dlay sp ret mode base stop b1 cut rep s22 := by
          have hk : ∀ off < 56, rdW s22 (dlay.frameAddr sp + off) = rdW s20 (dlay.frameAddr sp + off) := fun off hoff =>
            hmem_20_22 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
          exact ⟨(hk 0 (by decide)).trans hhdr20.hret, (hk 8 (by decide)).trans hhdr20.hmode,
                 (hk 16 (by decide)).trans hhdr20.hbase, (hk 24 (by decide)).trans hhdr20.hstop,
                 (hk 32 (by decide)).trans hhdr20.hb1, (hk 40 (by decide)).trans hhdr20.hcut,
                 (hk 48 (by decide)).trans hhdr20.hrep⟩
        have hdir22 : rdW s22 (dlay.frameDirty sp) = BitVec.ofNat 64 0 :=
          (hmem_20_22 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
            (by unfold FPSlideDualLayout.frameDirty; omega)).trans hdir20
        -- Run Phase 2 (`run_sd_p2_lp`, `rem = b1 - 1`)!
        obtain ⟨s23, R3, MU3, D3, r23, hregs23, hst23, hstk23, hhdr23, hmem23, hlat3, hinv3, hdt3, hsod3, hbD3, hout23, hB23, hD23, hMU23⟩ :=
          run_sd_p2_lp dlay p B0 hsp hmode hb1_2 hs_lo (by omega) hstop rfl hfrs_lt hfrs_sp hdisj_p hchild
            (b1 - 1) R2 MU2 D2 s22 (by omega) hlat2 hinv2 hpc22 hregs22 hst22 hstk22 hhdr22
            (by rw [hsd22_eq, hx28_21, hhdr20.hb1, show b1 - 1 + 1 = b1 by omega]) hdir22
            (fun hm0 => ⟨(hcl0_20 hm0).1, (hcl0_20 hm0).2, fun _ h1 h2 => by omega⟩)
            (fun hm1 => ⟨(hcl1_20 hm1).1, (hcl1_20 hm1).2, fun _ h1 h2 => by omega⟩)
            (fun r c hr hc => (getS_congr fun l hl => hmem_20_22 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
              have h := not_trimMod_bAddr dlay (sp := sp) hr hc hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hB20 r c hr hc))
            (fun j hj => (getS_congr fun l hl => hmem_20_22 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
              have h := not_trimMod_dAddr dlay (sp := sp) hj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hD20 j hj))
            (fun i j hi hij => (getS_congr fun l hl => hmem_20_22 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
              have h := not_trimMod_muAddr dlay (sp := sp) hi hij hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hMU20 i j hi hij))
        have hmem_s_23 : MemExcept s s23 (SlideRunMod dlay sp) :=
          (hmem_s_20.trans (hmem_20_22.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange; omega⟩))).trans hmem23
        have hdt_s_22_p : DirtyTrack dlay 993 1000 sp frs R R2 s s22 :=
          DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_20_p (fun sl _ => by
            have heq := hmem_20_22 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
              (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
            exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R2 r hr⟩⟩⟩)
        have hdt_s_23_p : DirtyTrack dlay 993 1000 sp frs R R3 s s23 :=
          dirtyTrack_compose_frame hdisj_p hdt_s_22_p hdt3 (fun m hm hc => hbD3 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))))
        have hsod_s_23 : ∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9916 10000 R R3 m hm := fun m hm ho =>
          spanOrDropB_compose_le hm (hsod_s_20 m hm ho) (hsod3 m hm ho) (hbD3 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
        have hbD_s_23 : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
            bD (gramMat R3) m ≤ bD (gramMat R) m := fun m hm hc => (hbD3 m hm hc).trans (hbD_s_20 m hm hc)
        have hrun_s_23 : GuardedRunsLe regions s s23 (135 + (stop - base - 1) * (70 + cyChild)) (135 + (stop - base - 1) * (70 + cyChild)) := by
          have hcy : (100 + (stop - base - b1) * (70 + cyChild)) + 2 + (30 + (b1 - 1) * (70 + cyChild)) ≤
              135 + (stop - base - 1) * (70 + cyChild) := by
            have heq : (stop - base - b1) * (70 + cyChild) + (b1 - 1) * (70 + cyChild) = (stop - base - 1) * (70 + cyChild) := by
              rw [← Nat.add_mul, show (stop - base - b1) + (b1 - 1) = stop - base - 1 by omega]
            omega
          exact (((hrun_s_20.thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo r23).mono hcy hcy
        rcases hout23 with ⟨hpc23_r, hdrop23⟩ | ⟨hpc23_p3, hdir23, hcl0_23, hcl1_23⟩
        · -- P2 restarted!
          have hprod2 : bD (gramMat R2) base * bD (gramMat R2) cut * bD (gramMat R2) stop ≤
              bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop :=
            mul_le_mul (mul_le_mul (hbD_s_20 base (by omega) (Or.inl le_rfl))
              (hbD_s_20 cut (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) (Or.inr (Or.inr (Or.inl rfl))))
              (bD_gram_pos R2 hinv2.hdet (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega)).le (bD_gram_pos R hinv.hdet (by omega)).le)
              (hbD_s_20 stop hstop (Or.inr (Or.inl le_rfl))) (bD_gram_pos R2 hinv2.hdet hstop).le
              (mul_pos (bD_gram_pos R hinv.hdet (by omega)) (bD_gram_pos R hinv.hdet (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega))).le
          have hcy_le : 135 + (stop - base - 1) * (70 + cyChild) ≤ cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3 := by
            unfold cySDPass; have : (stop - base - 1) * (70 + cyChild) ≤ maxS * (70 + cyChild) := Nat.mul_le_mul_right _ (by omega); omega
          exact hrestart s23 R3 MU3 D3 (hrun_s_23.mono hcy_le hcy_le) hpc23_r hregs23 hst23 hstk23 hhdr23
            hmem_s_23 hlat3 hinv3 hdt_s_23_p hsod_s_23 hbD_s_23 (by linarith) hB23 hD23 hMU23
        · -- P2 finished cleanly at `lbl_sd_p3 (2548)`! Execute Phase 3 (`2548..2569`)!
          obtain ⟨s24, r24, hpc24, hm24, hregs24, _, hx6_24, _⟩ := call_load_fp dlay (idx := 2548) (sp := sp + 1)
            (by omega) (by omega) (by omega) hpc23_p3 dec_2548
            (pc_jal_bwd (idx := 2548) (off := 2094636) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs23 hstk23.hsp_w
          have hx6_24v : s24.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_24
          obtain ⟨s25, r25, hpc25, hm25, hx10_25, hr25⟩ := step_ld_ex (idx := 2549) (addr := dlay.frameAddr sp + 8) (by omega) hpc24 dec_2549
            (by rw [hx6_24v, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
          obtain ⟨s26, r26, hpc26, hm26, hx28_26, hr26⟩ := step_ld_ex (idx := 2550) (addr := dlay.frameAddr sp + 16) (by omega) hpc25 dec_2550
            (by rw [hr25 .x6 (by decide), hx6_24v, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
          obtain ⟨s27, r27, hpc27, hm27, hx29_27, hr27⟩ := step_ld_ex (idx := 2551) (addr := dlay.frameAddr sp + 24) (by omega) hpc26 dec_2551
            (by rw [hr26 .x6 (by decide), hr25 .x6 (by decide), hx6_24v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
          obtain ⟨s28, r28, hpc28, hm28, hx30_28, hr28⟩ := step_ld_ex (idx := 2552) (addr := dlay.frameAddr sp + 32) (by omega) hpc27 dec_2552
            (by rw [hr27 .x6 (by decide), hr26 .x6 (by decide), hr25 .x6 (by decide), hx6_24v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hf_32r.1 hf_32r.2.1 hf_32r.2.2 (by decide)
          obtain ⟨s29, r29, hpc29, hm29, hx31_29, hr29⟩ := step_ld_ex (idx := 2553) (addr := dlay.frameAddr sp + 40) (by omega) hpc28 dec_2553
            (by rw [hr28 .x6 (by decide), hr27 .x6 (by decide), hr26 .x6 (by decide), hr25 .x6 (by decide), hx6_24v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
          have hm29_23 : s29.mem = s23.mem := hm29.trans (hm28.trans (hm27.trans (hm26.trans (hm25.trans hm24))))
          have hx10_29 : s29.getReg .x10 = BitVec.ofNat 64 mode := by
            rw [hr29 .x10 (by decide), hr28 .x10 (by decide), hr27 .x10 (by decide), hr26 .x10 (by decide), hx10_25, rdW_of_mem_eq hm24, hhdr23.hmode]
          have hx28_29 : s29.getReg .x28 = BitVec.ofNat 64 base := by
            rw [hr29 .x28 (by decide), hr28 .x28 (by decide), hr27 .x28 (by decide), hx28_26, rdW_of_mem_eq (hm25.trans hm24), hhdr23.hbase]
          have hx29_29 : s29.getReg .x29 = BitVec.ofNat 64 stop := by
            rw [hr29 .x29 (by decide), hr28 .x29 (by decide), hx29_27, rdW_of_mem_eq (hm26.trans (hm25.trans hm24)), hhdr23.hstop]
          have hx30_29 : s29.getReg .x30 = BitVec.ofNat 64 b1 := by
            rw [hr29 .x30 (by decide), hx30_28, rdW_of_mem_eq (hm27.trans (hm26.trans (hm25.trans hm24))), hhdr23.hb1]
          have hx31_29v : s29.getReg .x31 = BitVec.ofNat 64 cut := by
            rw [hx31_29, rdW_of_mem_eq (hm28.trans (hm27.trans (hm26.trans (hm25.trans hm24)))), hhdr23.hcut]
          have hregs29 : FPRegs dlay.toFPLayout s29 := FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x10 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr29 r hne.2.2.2.2).trans ((hr28 r hne.2.2.2.1).trans ((hr27 r hne.2.2.1).trans ((hr26 r hne.2.1).trans (hr25 r hne.1))))) hregs24
          -- 2554..2558: `x7 := min (2*b1 - 1) (stop - base)`
          obtain ⟨s30, r30, hpc30, hm30, hx7_30, hr30⟩ := step_sub_nat_ex (regions := regions) (idx := 2554) (by omega) hpc29 dec_2554 hx29_29 hx28_29 (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
          obtain ⟨s31, r31, hpc31, hm31, hx30_31, hr31⟩ := step_slli1_nat_ex (regions := regions) (idx := 2555) (by omega) hpc30 dec_2555 ((hr30 .x30 (by decide)).trans hx30_29) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
          obtain ⟨s32, r32, hpc32, hm32, hx30_32, hr32⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 2556) (a := 2 * b1) (off := 1) (by omega) hpc31 dec_2556 hx30_31 (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
          let p3len : Nat := min (2 * b1 - 1) (stop - base)
          have hp3len_setup : ∃ s34 : State, GuardedRunsLe regions s32 s34 2 2 ∧
              s34.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p3_len_ok) ∧ s34.mem = s32.mem ∧
              s34.getReg .x7 = BitVec.ofNat 64 p3len ∧
              (∀ r, r ≠ .x7 → s34.getReg r = s32.getReg r) := by
            have hx7_32 : s32.getReg .x7 = BitVec.ofNat 64 (stop - base) := (hr32 .x7 (by decide)).trans ((hr31 .x7 (by decide)).trans hx7_30)
            by_cases hle : stop - base ≤ 2 * b1 - 1
            · have hge : ¬ BitVec.slt (s32.getReg .x30) (s32.getReg .x7) := by
                rw [hx30_32, hx7_32]; intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mp hlt; omega
              obtain ⟨t33, rt33, hpct33, hmt33, hrt33⟩ := step_bge_ex (regions := regions) (idx := 2557) (target := lbl_sd_p3_len_ok) (by omega) hpc32 dec_2557
                (Or.inl ⟨hge, pc_branch_fwd (idx := 2557) (off := 8) (target := 2559) (by decide) (by omega)⟩)
              exact ⟨t33, (GuardedRunsLe.of_exact rt33).mono (by omega) (by omega), hpct33, hmt33,
                by rw [hrt33 .x7, hx7_32, show p3len = stop - base by dsimp [p3len]; omega], fun r _ => hrt33 r⟩
            · have hlt : BitVec.slt (s32.getReg .x30) (s32.getReg .x7) = true := by
                rw [hx30_32, hx7_32]; exact (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mpr (by omega)
              obtain ⟨t33, rt33, hpct33, hmt33, hrt33⟩ := step_bge_ex (regions := regions) (idx := 2557) (target := 2558) (by omega) hpc32 dec_2557 (Or.inr ⟨hlt, rfl⟩)
              obtain ⟨t34, rt34, hpct34, hmt34, hx7_34, hrt34⟩ := step_mv_bv_ex (regions := regions) (idx := 2558) (by omega) hpct33 dec_2558 ((hrt33 .x30).trans hx30_32) (by decide)
              exact ⟨t34, ((GuardedRunsLe.of_exact rt33).thenDo (GuardedRunsLe.of_exact rt34)).mono (by omega) (by omega),
                hpct34, hmt34.trans hmt33, by rw [hx7_34, show p3len = 2 * b1 - 1 by dsimp [p3len]; omega], fun r hr => (hrt34 r hr).trans (hrt33 r)⟩
          obtain ⟨s34, r_p3len, hpc34, hm34_32, hx7_34, hr34⟩ := hp3len_setup
          have hm34_23 : s34.mem = s23.mem := hm34_32.trans (hm32.trans (hm31.trans (hm30.trans hm29_23)))
          have hx10_34 : s34.getReg .x10 = BitVec.ofNat 64 mode := (hr34 .x10 (by decide)).trans ((hr32 .x10 (by decide)).trans ((hr31 .x10 (by decide)).trans ((hr30 .x10 (by decide)).trans hx10_29)))
          have hx28_34 : s34.getReg .x28 = BitVec.ofNat 64 base := (hr34 .x28 (by decide)).trans ((hr32 .x28 (by decide)).trans ((hr31 .x28 (by decide)).trans ((hr30 .x28 (by decide)).trans hx28_29)))
          have hx29_34 : s34.getReg .x29 = BitVec.ofNat 64 stop := (hr34 .x29 (by decide)).trans ((hr32 .x29 (by decide)).trans ((hr31 .x29 (by decide)).trans ((hr30 .x29 (by decide)).trans hx29_29)))
          have hx31_34 : s34.getReg .x31 = BitVec.ofNat 64 cut := (hr34 .x31 (by decide)).trans ((hr32 .x31 (by decide)).trans ((hr31 .x31 (by decide)).trans ((hr30 .x31 (by decide)).trans hx31_29v)))
          have hregs34 : FPRegs dlay.toFPLayout s34 := FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x7 ∧ r ≠ .x30 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr34 r hne.1).trans ((hr32 r hne.2).trans ((hr31 r hne.2).trans (hr30 r hne.1)))) hregs29
          -- 2559..2564: setup `(p3a, p3stop)` -> `lbl_sd_p3_call (2565)`
          let p3a : Nat := if mode = 0 then cut - 1 else stop - p3len
          let p3stop : Nat := if mode = 0 then base + p3len else cut + 1
          have hp3_args : ∃ s37 : State, GuardedRunsLe regions s34 s37 4 4 ∧
              s37.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p3_call) ∧ s37.mem = s34.mem ∧
              FPRegs dlay.toFPLayout s37 ∧
              s37.getReg .x10 = BitVec.ofNat 64 mode ∧
              s37.getReg .x11 = BitVec.ofNat 64 p3a ∧
              s37.getReg .x12 = BitVec.ofNat 64 p3stop := by
            rcases hmode with rfl | rfl
            · obtain ⟨t35, rt35, hpct35, hmt35, hrt35⟩ := step_bne_ex (regions := regions) (idx := 2559) (target := 2560) (by omega) hpc34 dec_2559
                (Or.inr ⟨by rw [hx10_34, getReg_x0], rfl⟩)
              obtain ⟨t36, rt36, hpct36, hmt36, hx11_36, hrt36⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 2560) (a := cut) (off := 1)
                (by omega) hpct35 dec_2560 ((hrt35 .x31).trans hx31_34) (by decide) rfl (by decide) (by decide) (by dsimp [cut]; omega) (by dsimp [cut]; have := dlay.hkN; omega)
              obtain ⟨t37, rt37, hpct37, hmt37, hx12_37, hrt37⟩ := step_add_nat_ex (regions := regions) (idx := 2561) (by omega) hpct36 dec_2561
                ((hrt36 .x28 (by decide)).trans ((hrt35 .x28).trans hx28_34)) ((hrt36 .x7 (by decide)).trans ((hrt35 .x7).trans hx7_34)) (by decide)
              obtain ⟨t38, rt38, hpct38, hmt38, hrt38⟩ := step_j_ex (regions := regions) (idx := 2562) (target := lbl_sd_p3_call) (by omega) hpct37 dec_2562
                (pc_jal_fwd (idx := 2562) (off := 12) (target := 2565) (by decide) (by omega))
              have hregs38 : FPRegs dlay.toFPLayout t38 := FPRegs.of_sregs (fun r hr => by
                have hne : r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
                exact (hrt38 r).trans ((hrt37 r hne.2).trans ((hrt36 r hne.1).trans (hrt35 r)))) hregs34
              exact ⟨t38, ((((GuardedRunsLe.of_exact rt35).thenDo (GuardedRunsLe.of_exact rt36)).thenDo (GuardedRunsLe.of_exact rt37)).thenDo (GuardedRunsLe.of_exact rt38)).mono (by omega) (by omega),
                hpct38, hmt38.trans (hmt37.trans (hmt36.trans hmt35)), hregs38,
                (hrt38 .x10).trans ((hrt37 .x10 (by decide)).trans ((hrt36 .x10 (by decide)).trans ((hrt35 .x10).trans hx10_34))),
                (hrt38 .x11).trans ((hrt37 .x11 (by decide)).trans hx11_36), (hrt38 .x12).trans hx12_37⟩
            · obtain ⟨t35, rt35, hpct35, hmt35, hrt35⟩ := step_bne_ex (regions := regions) (idx := 2559) (target := lbl_sd_p3_dual) (by omega) hpc34 dec_2559
                (Or.inl ⟨by rw [hx10_34, getReg_x0]; decide, pc_branch_fwd (idx := 2559) (off := 16) (target := 2563) (by decide) (by omega)⟩)
              obtain ⟨t36, rt36, hpct36, hmt36, hx11_36, hrt36⟩ := step_sub_nat_ex (regions := regions) (idx := 2563) (by omega) hpct35 dec_2563
                ((hrt35 .x29).trans hx29_34) ((hrt35 .x7).trans hx7_34) (by dsimp [p3len]; omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
              obtain ⟨t37, rt37, hpct37, hmt37, hx12_37, hrt37⟩ := step_addi_nat_ex (regions := regions) (idx := 2564) (rd := .x12) (off := 1)
                (by omega) hpct36 dec_2564 ((hrt36 .x31 (by decide)).trans ((hrt35 .x31).trans hx31_34)) (by decide) (by decide) (by decide)
              have hregs37 : FPRegs dlay.toFPLayout t37 := FPRegs.of_sregs (fun r hr => by
                have hne : r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
                exact (hrt37 r hne.2).trans ((hrt36 r hne.1).trans (hrt35 r))) hregs34
              exact ⟨t37, (((GuardedRunsLe.of_exact rt35).thenDo (GuardedRunsLe.of_exact rt36)).thenDo (GuardedRunsLe.of_exact rt37)).mono (by omega) (by omega),
                hpct37, hmt37.trans (hmt36.trans hmt35), hregs37,
                (hrt37 .x10 (by decide)).trans ((hrt36 .x10 (by decide)).trans ((hrt35 .x10).trans hx10_34)),
                (hrt37 .x11 (by decide)).trans hx11_36, hx12_37⟩
          obtain ⟨s37, r_p3a, hpc37, hm37_34, hregs37, hx10_37, hx11_37, hx12_37⟩ := hp3_args
          -- 2565: JAL x1, lbl_fp_direct_step (ret = 2566)
          obtain ⟨s38, r38, hpc38, hm38, hx1_38, hr38⟩ := step_jal_ex (regions := regions) (idx := 2565) (target := lbl_fp_direct_step) (by omega) hpc37 dec_2565
            (pc_jal_bwd (idx := 2565) (off := 2096136) (target := 2311) (by decide) (by decide) (by omega) (by omega)) (by decide)
          have hm38_23 : s38.mem = s23.mem := hm38.trans (hm37_34.trans hm34_23)
          have hregs38 : FPRegs dlay.toFPLayout s38 := FPRegs.of_sregs (fun r hr =>
            hr38 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs37
          have hp3q_eq : p3stop - p3a = p3len - (b1 - 1) := by
            dsimp [p3a, p3stop, cut, p3len]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega
          have hp3q_le_maxS : p3stop - p3a ≤ maxS := by rw [hp3q_eq]; dsimp [p3len]; omega
          have hdisj_p3 : StackDisjoint mode p3a p3stop (sp + 1) frs' :=
            stackDisjoint_child hsp hfrs_lt hfrs_sp hdisj_p
              (by dsimp [p3a, cut, p3len]; rcases hmode with rfl | rfl <;> simp <;> omega)
              (by dsimp [p3stop, cut, p3len]; rcases hmode with rfl | rfl <;> simp <;> omega)
              (by dsimp [p3a, p3stop, cut]; rcases hmode with rfl | rfl <;> simp
                  · left; omega
                  · right; left; omega)
              (by dsimp [p3a, p3stop, cut]; right; right; rcases hmode with rfl | rfl <;> simp <;> omega)
          have hprof3 : (∃ ch : ChernoffProfile (p3stop - p3a)
                (if mode = 0 then (fun j => gsSqR R3 (p3a + j) / gsSqR R3 p3a)
                 else (fun j => gsSqR R3 (p3a + (p3stop - p3a - 1)) / gsSqR R3 (p3a + (p3stop - p3a - 1 - j)))),
              ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
            (∀ j < p3stop - p3a, gsLoBound (p3stop - p3a) ≤
              if mode = 0 then gsSqR R3 (p3a + j) / gsSqR R3 p3a
              else gsSqR R3 (p3a + (p3stop - p3a - 1)) / gsSqR R3 (p3a + (p3stop - p3a - 1 - j))) := by
            rcases hmode with rfl | rfl
            · simp only [ite_true]
              exact hp3_prof (p3stop - p3a) _ (by rw [hp3q_eq]; dsimp [p3len]; omega) (by rw [hp3q_eq])
                (fun j hj => div_pos (gsSqR_pos R3 hinv3.hdet (by dsimp [p3a, p3stop, p3len] at *; omega))
                  (gsSqR_pos R3 hinv3.hdet (by dsimp [p3a, cut] at *; omega)))
                (lll_gsRatio_ge_37_50 hinv3 hA.halpha_50_37 (by dsimp [p3a, p3stop, p3len] at *; omega))
            · simp only [show (1 : Nat) ≠ 0 by decide, ite_false]
              exact hp3_prof (p3stop - p3a) _ (by rw [hp3q_eq]; dsimp [p3len]; omega) (by rw [hp3q_eq])
                (fun j hj => div_pos (gsSqR_pos R3 hinv3.hdet (by dsimp [p3a, p3stop, cut, p3len] at *; omega))
                  (gsSqR_pos R3 hinv3.hdet (by dsimp [p3a, p3stop, cut, p3len] at *; omega)))
                (lll_dualGsRatio_ge_37_50 hinv3 hA.halpha_50_37 (by dsimp [p3a, p3stop, cut, p3len] at *; omega))
          obtain ⟨s39, passed3, R4, MU4, D4, r39, hpc39, hx10_39, hregs39, hst39, hstk39, hmem39, _, _, _,
              hlat4, hinv4, hdt4, hsod4, hbD4, hcl4, hpass4, hB39, hD39, hMU39⟩ :=
            run_fp_direct_step dlay p B0 hA R3 MU3 D3 hmode (by rw [hp3q_eq]; dsimp [p3len]; omega) (by omega)
              (by dsimp [p3stop, cut, p3len]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega) (by omega) le_rfl hdisj_p3
              hlat3 hinv3 hprof3.1 hprof3.2 hpc38 hx1_38 ((hr38 .x10 (by decide)).trans hx10_37)
              ((hr38 .x11 (by decide)).trans hx11_37) ((hr38 .x12 (by decide)).trans hx12_37) hregs38
              (sdStatic_of_mem_eq hst23 hm38_23) (hasSDStack_of_mem_eq hstk23 hm38_23)
              (fun r c hr hc => by rw [getS_of_mem_eq hm38_23]; exact hB23 r c hr hc)
              (fun j hj => by rw [getS_of_mem_eq hm38_23]; exact hD23 j hj)
              (fun i j hi hij => by rw [getS_of_mem_eq hm38_23]; exact hMU23 i j hi hij)
          have hmem_23_39 : MemExcept s23 s39 (SlideRunMod dlay (sp + 1)) :=
            ((MemExcept.of_mem_eq hm38_23 _).trans hmem39).mono fun _ => directStepMod_to_slideRunMod dlay
          have hmem_s_39 : MemExcept s s39 (SlideRunMod dlay sp) :=
            hmem_s_23.trans (hmem_23_39.mono fun _ => slideRunMod_mono_sp dlay (by omega))
          have hhdr39 : FrameHdr dlay sp ret mode base stop b1 cut rep s39 :=
            FrameHdr.of_memExcept_slide (by omega) hsp hhdr23 hmem_23_39
          have hdt_23_39 : DirtyTrack dlay 993 1000 (sp + 1) frs' R3 R4 s23 s39 :=
            dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm38_23 _) hdt4
          have hdt_s_39_p : DirtyTrack dlay 993 1000 sp frs R R4 s s39 :=
            dirtyTrack_compose_frame hdisj_p hdt_s_23_p (fun sl hsl => by have h := hdt_23_39 sl (by omega); rwa [hfrs_lt sl hsl] at h)
              (fun m hm hc => hbD4 m hm (by
                dsimp [p3a, p3stop, cut, p3len]
                rcases hmode with rfl|rfl <;> rcases hc with h|h|h <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
                · exact Or.inl (by omega)
                · exact Or.inr (Or.inl (by omega))
                · exact Or.inl (by omega)
                · exact Or.inl (by omega)
                · exact Or.inr (Or.inl (by omega))
                · exact Or.inr (Or.inl (by omega))))
          have hbD4_all : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
              bD (gramMat R4) m ≤ bD (gramMat R3) m := fun m hm hc =>
            hbD4 m hm (by
              rcases hmode with rfl|rfl <;> rcases hc with h|h|h|h <;>
                simp only [p3a, p3stop, cut, p3len, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
              · exact Or.inl (by omega)
              · exact Or.inr (Or.inl (by omega))
              · exact Or.inr (Or.inr (by omega))
              · exact Or.inl (by omega)
              · exact Or.inl (by omega)
              · exact Or.inr (Or.inl (by omega))
              · exact Or.inr (Or.inr (by omega))
              · exact Or.inr (Or.inl (by omega)))
          have hsod_s_39 : ∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9916 10000 R R4 m hm := fun m hm ho =>
            spanOrDropB_compose_le hm (hsod_s_23 m hm ho)
              (hsod4 m hm (by
                dsimp [p3a, p3stop, cut, p3len]
                rcases hmode with rfl|rfl <;> rcases ho with h|h <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
                · exact Or.inl (by omega)
                · exact Or.inr (by omega)
                · exact Or.inl (by omega)
                · exact Or.inr (by omega)))
              (hbD4_all m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
          have hbD_s_39 : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
              bD (gramMat R4) m ≤ bD (gramMat R) m := fun m hm hc => (hbD4_all m hm hc).trans (hbD_s_23 m hm hc)
          have hrun_s_39 : GuardedRunsLe regions s s39
              (175 + (stop - base - 1) * (70 + cyChild) + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3)
              (175 + (stop - base - 1) * (70 + cyChild) + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3) := by
            have h1 := ((((((((((hrun_s_23.thenDo r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo
              (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
              (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)).thenDo
              (GuardedRunsLe.of_exact r32)).thenDo r_p3len).thenDo r_p3a
            have hstep_le := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nodeCapP3) hp3q_le_maxS
            exact ((h1.thenDo (GuardedRunsLe.of_exact r38)).thenDo r39).mono (by omega) (by omega)
          have hcy_pass_le : (175 + (stop - base - 1) * (70 + cyChild) + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3) + 30 ≤
              cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3 := by
            unfold cySDPass
            have h1 : (stop - base - 1) * (70 + cyChild) + (70 + cyChild) ≤ maxS * (70 + cyChild) := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            omega
          cases passed3
          · -- P3 CLEAN (`passed3 = false`): `R4 = R3`, `dirty` stays `0`, falls through to `2570`!
            obtain ⟨rfl, hcl3_0, hcl3_1⟩ := hcl4 rfl
            obtain ⟨s40, r40, hpc40, hm40, hr40⟩ := step_bne_ex (regions := regions) (idx := 2566) (target := 2567) (by omega) hpc39 dec_2566
              (Or.inr ⟨by rw [hx10_39, getReg_x0]; decide, rfl⟩)
            obtain ⟨s41, r41, hpc41, hm41, hregs41, _, hx6_41, _⟩ := call_load_fp dlay (idx := 2567) (sp := sp + 1)
              (by omega) (by omega) (by omega) hpc40 dec_2567
              (pc_jal_bwd (idx := 2567) (off := 2094560) (target := 1919) (by decide) (by decide) (by omega) (by omega))
              (FPRegs.of_sregs (fun r _ => hr40 r) hregs39) ((rdW_of_mem_eq hm40 _).trans hstk39.hsp_w)
            have hx6_41v : s41.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_41
            obtain ⟨s42, r42, hpc42, hm42, hx7_42, hr42⟩ := step_ld_ex (idx := 2568) (addr := dlay.frameDirty sp) (by omega) hpc41 dec_2568
              (by rw [hx6_41v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
              hf_64r.1 hf_64r.2.1 hf_64r.2.2 (by decide)
            have hdir39 : rdW s39 (dlay.frameDirty sp) = BitVec.ofNat 64 0 := by
              have htr := (hdt_23_39 ⟨sp, hsp⟩ (Nat.lt_succ_self sp)).2 hdir23
              rcases htr with ⟨hz, _⟩ | ⟨_, r, hr, _, hdrop⟩
              · exact hz
              · exfalso; have hpos := bD_gram_pos R4 hinv3.hdet hr; norm_num at hdrop; linarith
            obtain ⟨s43, r43, hpc43, hm43, hr43⟩ := step_bne_ex (regions := regions) (idx := 2569) (target := 2570) (by omega) hpc42 dec_2569
              (Or.inr ⟨by rw [hx7_42, rdW_of_mem_eq (hm41.trans hm40), hdir39, getReg_x0], rfl⟩)
            have hm43_39 : s43.mem = s39.mem := hm43.trans (hm42.trans (hm41.trans hm40))
            have hregs43 : FPRegs dlay.toFPLayout s43 := FPRegs.of_sregs (fun r hr => by
              have hne : r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              exact (hr43 r).trans (hr42 r hne)) hregs41
            have hcy_fin : (175 + (stop - base - 1) * (70 + cyChild) + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3) + 26 ≤
                (rem3' + 1 + 1) * cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3 := by
              have h1 : 1 * cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3 ≤
                  (rem3' + 1 + 1) * cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3 := Nat.mul_le_mul_right _ (by omega)
              omega
            refine ⟨s43, R4, MU4, D4,
              ((((hrun_s_39.thenDo (GuardedRunsLe.of_exact r40)).thenDo r41).thenDo (GuardedRunsLe.of_exact r42)).thenDo (GuardedRunsLe.of_exact r43)).mono hcy_fin hcy_fin,
              hpc43, (hr43 .x6).trans ((hr42 .x6 (by decide)).trans hx6_41v), hregs43,
              sdStatic_of_mem_eq hst39 hm43_39, hasSDStack_of_mem_eq hstk39 hm43_39, hhdr39.of_mem_eq hm43_39,
              hmem_s_39.trans (MemExcept.of_mem_eq hm43_39 _), hlat4, hinv4,
              DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_39_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm43_39 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm43_39 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R4 r hr⟩⟩⟩),
              hsod_s_39, hbD_s_39, ?_, ?_,
              fun r c hr hc => by rw [getS_of_mem_eq hm43_39]; exact hB39 r c hr hc,
              fun j hj => by rw [getS_of_mem_eq hm43_39]; exact hD39 j hj,
              fun i j hi hij => by rw [getS_of_mem_eq hm43_39]; exact hMU39 i j hi hij⟩
            · intro hm0; exact ⟨(hcl0_23 hm0).1, by simpa only [p3a, p3stop, p3len, hm0, ↓reduceIte] using hcl3_0 hm0, (hcl0_23 hm0).2⟩
            · intro hm1; exact ⟨(hcl1_23 hm1).1, by simpa only [p3a, p3stop, p3len, hm1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using hcl3_1 hm1, (hcl1_23 hm1).2⟩
          · -- P3 PROGRESS (`passed3 = true`): 2566 taken -> restart at `lbl_sd_frame_start (2477)` with strict `bD[cut]` drop!
            obtain ⟨s40, r40, hpc40, hm40, hr40⟩ := step_bne_ex (regions := regions) (idx := 2566) (target := lbl_sd_frame_start) (by omega) hpc39 dec_2566
              (Or.inl ⟨by rw [hx10_39, getReg_x0]; decide,
                pc_branch_bwd (idx := 2566) (off := 7836) (target := 2477) (by decide) (by decide) (by omega) (by omega)⟩)
            have hdrop_cut : (1000 : Int) * bD (gramMat R4) cut < (993 : Int) * bD (gramMat R3) cut := by
              have h1 := (hpass4 rfl).1
              have htgt_eq : (if mode = 0 then p3a + 1 else p3stop - 1) = cut := by
                dsimp [p3a, p3stop, cut]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega
              rwa [htgt_eq] at h1
            have hdrop_all : (1000 : Int) * (bD (gramMat R4) base * bD (gramMat R4) cut * bD (gramMat R4) stop) <
                (993 : Int) * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop) := by
              have hc_le : bD (gramMat R3) cut ≤ bD (gramMat R) cut :=
                hbD_s_23 cut (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) (Or.inr (Or.inr (Or.inl rfl)))
              exact bD_triple_drop hinv.hdet hinv4.hdet (by omega) (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) hstop
                (hbD_s_39 base (by omega) (Or.inl le_rfl))
                (hbD_s_39 cut (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) (Or.inr (Or.inr (Or.inl rfl))))
                (hbD_s_39 stop hstop (Or.inr (Or.inl le_rfl))) (Or.inr (Or.inl (by linarith)))
            exact hrestart s40 R4 MU4 D4 ((hrun_s_39.thenDo (GuardedRunsLe.of_exact r40)).mono (by omega) (by omega))
              hpc40 (FPRegs.of_sregs (fun r _ => hr40 r) hregs39) (sdStatic_of_mem_eq hst39 hm40)
              (hasSDStack_of_mem_eq hstk39 hm40) (hhdr39.of_mem_eq hm40)
              (hmem_s_39.trans (MemExcept.of_mem_eq hm40 _)) hlat4 hinv4
              (DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_39_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm40 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm40 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R4 r hr⟩⟩⟩))
              hsod_s_39 hbD_s_39 hdrop_all
              (fun r c hr hc => by rw [getS_of_mem_eq hm40]; exact hB39 r c hr hc)
              (fun j hj => by rw [getS_of_mem_eq hm40]; exact hD39 j hj)
              (fun i j hi hij => by rw [getS_of_mem_eq hm40]; exact hMU39 i j hi hij)
    · -- P0 dirty (`dirty ≠ 0`): 2489 taken -> `lbl_sd_frame_start (2477)`!
      obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_bne_ex (regions := regions) (idx := 2489) (target := lbl_sd_frame_start) (by omega) hpc13 dec_2489
        (Or.inl ⟨by rw [hx7_13, rdW_of_mem_eq hm12, getReg_x0]; exact hdz0,
          pc_branch_bwd (idx := 2489) (off := 8144) (target := 2477) (by decide) (by decide) (by omega) (by omega)⟩)
      have hm14_11 : s14.mem = s11.mem := hm14.trans hm13_11
      have hcy_le : (70 + cyChild) + 1 ≤ cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3 := by
        unfold cySDPass; have : 1 * (70 + cyChild) ≤ maxS * (70 + cyChild) := Nat.mul_le_mul_right _ (by omega); omega
      exact hrestart s14 R1 MU1 D1 ((hrun_p0.thenDo (GuardedRunsLe.of_exact r14)).mono hcy_le hcy_le) hpc14
        (FPRegs.of_sregs (fun r _ => hr14 r) hregs13) (sdStatic_of_mem_eq hst11 hm14_11)
        (hasSDStack_of_mem_eq hstk11 hm14_11) (hhdr11.of_mem_eq hm14_11)
        (hmem_s_11.trans (MemExcept.of_mem_eq hm14_11 _)) hlat1 hinv1
        (DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_11_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm14_11 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm14_11 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩))
        (fun m hm ho => hsod1 m hm (by rcases ho with h|h; left; dsimp [p0a, cut]; rcases hmode with rfl|rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega; right; dsimp [p0stop, cut]; rcases hmode with rfl|rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega))
        hbD1_all (hdir_p0.2 hdz0)
        (fun r c hr hc => by rw [getS_of_mem_eq hm14_11]; exact hB11 r c hr hc)
        (fun j hj => by rw [getS_of_mem_eq hm14_11]; exact hD11 j hj)
        (fun i j hi hij => by rw [getS_of_mem_eq hm14_11]; exact hMU11 i j hi hij)

/-- Verified Frame Pop (`lbl_sd_pop = 2668..2673`). -/
private theorem run_sd_pop {regions : MemoryRegions} {k inL outL sp ret mode base stop b1 cut rep : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {frs frs' : Fin 2 → SDBoundaries} {s : State}
    (hsp : sp < 2) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hfrs_lt : ∀ sl : Fin 2, sl.val < sp → frs' sl = frs sl)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_pop))
    (hregs : FPRegs dlay.toFPLayout s)
    (hst : SDStatic dlay s)
    (hstk : HasSDStack dlay (sp + 1) frs' s)
    (hhdr : FrameHdr dlay sp ret mode base stop b1 cut rep s) :
    ∃ sf : State, GuardedRunsLe regions s sf 30 30 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧
      SDStatic dlay sf ∧
      HasSDStack dlay sp frs sf ∧
      MemExcept s sf (fun a => a = dlay.db + 192) := by
  have hdb_lt := dlay.db_lt_pow64
  have hdb24w := dlay.dbHdr_ok.word (show 24 < 52 by decide)
  have hdb24r := dlay.dbHdr_ok.toRead.word (show 24 < 52 by decide)
  have hf_0r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 0 < 52 by omega)
  have ha0 : dlay.db + 8 * (32 + 10 * sp + 0) = dlay.frameAddr sp + 0 := by unfold FPSlideDualLayout.frameAddr; omega
  rw [ha0] at hf_0r
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, hx6_1, _⟩ := call_load_fp dlay (idx := 2668) (sp := sp + 1)
    (by omega) (by omega) (by omega) hpc dec_2668
    (pc_jal_bwd (idx := 2668) (off := 2094156) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
  have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
  obtain ⟨s2, r2, hpc2, hm2, hx1_2, hr2⟩ := step_ld_ex (idx := 2669) (addr := dlay.frameAddr sp + 0) (by omega) hpc1 dec_2669
    (by rw [hx6_1v, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)]) hf_0r.1 hf_0r.2.1 hf_0r.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 2670) (addr := dlay.db + 192) (by omega) hpc2 dec_2670
    (by rw [hr2 .x5 (by decide), hx5_1, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)]) hdb24r.1 hdb24r.2.1 hdb24r.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 2671) (a := sp + 1) (off := 1) (by omega) hpc3 dec_2671
    (by rw [hx7_3, rdW_of_mem_eq (hm2.trans hm1), hstk.hsp_w]) (by decide) rfl (by decide) (by decide) (by omega) (by omega)
  obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 2672) (addr := dlay.db + 192) (by omega) hpc4 dec_2672
    (by rw [hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hx5_1, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)]) hdb24w.1 hdb24w.2.1 hdb24w.2.2
  obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_ret_ex (regions := regions) (idx := 2673) (target := ret) (by omega) hpc5 dec_2673
    (by rw [hr5 .x1, hr4 .x1 (by decide), hr3 .x1 (by decide), hx1_2, rdW_of_mem_eq hm1, hhdr.hret]) hret
  have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hmem_s_6 : MemExcept s s6 (fun a => a = dlay.db + 192) := fun a ha hne => by
    rw [rdW_of_mem_eq hm6, hsd5_ne a ha hne, rdW_of_mem_eq hm4_s]
  have hregs6 : FPRegs dlay.toFPLayout s6 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr6 r).trans ((hr5 r).trans ((hr4 r hne.2).trans ((hr3 r hne.2).trans (hr2 r hne.1))))) hregs1
  have hstk6 : HasSDStack dlay sp frs s6 := by
    refine ⟨by omega, by rw [rdW_of_mem_eq hm6, hsd5_eq, hx7_4, show sp + 1 - 1 = sp by omega], ?_, ?_, ?_⟩
    · intro sl hsl; rw [← hfrs_lt sl hsl]
      exact (hmem_s_6 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans (hstk.hbase sl (by omega))
    · intro sl hsl; rw [← hfrs_lt sl hsl]
      exact (hmem_s_6 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans (hstk.hstop sl (by omega))
    · intro sl hsl; rw [← hfrs_lt sl hsl]
      exact (hmem_s_6 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans (hstk.hcut sl (by omega))
  exact ⟨s6, (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).mono (by omega) (by omega),
    hpc6, hregs6, sdStatic_of_loopMod hst (hmem_s_6.mono fun _ h => by rw [h]; exact slideRunMod_to_sdLoopMod dlay (sp := sp) (Or.inr (Or.inl rfl))),
    hstk6, hmem_s_6⟩

/-- Verified Outer Loop (`2477..2673`): runs `Inner → Tail-Trim → Final → AfterFinal` until clean (`rep = 1`)
or exits after at most ONE `Final` (`rep = 0`)! -/
private theorem run_sd_outer_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL30 nodeCapLLL37 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL30 nodeCapLLL37)
    {sp ret mode base stop b1 pbCap maxS rep cyChild nodeCapP3 nodeCapFinal : Nat}
    {frs frs' : Fin 2 → SDBoundaries}
    (hsp : sp < 2) (hmode : mode = 0 ∨ mode = 1) (hrep : rep = 0 ∨ rep = 1)
    (hb1_2 : 2 ≤ b1) (hb1_96 : b1 ≤ 96) (hpb_lo : b1 < pbCap) (hpb_hi : pbCap ≤ 2 * b1 - 1)
    (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ maxS) (hmaxS_le : maxS ≤ 2 * b1)
    (hmaxS_96 : maxS ≤ FP_MAX_Q) (hstop : stop ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hcert : FPSlideDualCertProvider b1 pbCap maxS nodeCapFinal)
    (hp3_prof : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ min (2 * b1 - 1) (stop - base) - (b1 - 1) →
      (∀ j < q, 0 < gsRatio j) → (∀ j < q, ((37 : ℝ) / 50) ^ j ≤ gsRatio j) →
      (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < q, gsLoBound q ≤ gsRatio j))
    {hb_lt : base < 2 ^ 63 ∧ (if mode = 0 then base + b1 else stop - b1) < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 2, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, if mode = 0 then base + b1 else stop - b1, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hchild : ChildRunner dlay p B0 b1 sp cyChild) :
    let cut := if mode = 0 then base + b1 else stop - b1
    let cyOne := 40 + (fuel3 + 1) * cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3 +
        cySDTail k maxS maxSwaps BuP BuD nodeCapFinal
    ∀ (rem1 : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      (rep = 1 → (993 : Int) ^ rem1 * bD (gramMat R) (if mode = 0 then base + 1 else stop - 1) < (1000 : Int) ^ rem1) →
      (rep = 0 → rem1 = 0) →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) →
      FPRegs dlay.toFPLayout s →
      SDStatic dlay s →
      HasSDStack dlay (sp + 1) frs' s →
      FrameHdr dlay sp ret mode base stop b1 cut rep s →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf (30 + (rem1 + 1) * cyOne) (30 + (rem1 + 1) * cyOne) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        FPRegs dlay.toFPLayout sf ∧
        SDStatic dlay sf ∧
        HasSDStack dlay sp frs sf ∧
        MemExcept s sf (SlideRunMod dlay sp) ∧
        SameRowLat Rf B0 ∧
        FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        DirtyTrack dlay 993 1000 sp frs R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9916 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        (rep = 1 → (mode = 0 → PrimalCleanFP 9919 10000 Rf base stop) ∧ (mode = 1 → DualCleanFP 9919 10000 Rf base stop)) ∧
        (mode = 0 → PrimalBlockCE R Rf base stop) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro cut cyOne
  have hdb_lt := dlay.db_lt_pow64
  have hf_8r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 1 < 52 by omega)
  have hf_16r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 2 < 52 by omega)
  have hf_24r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 3 < 52 by omega)
  have hf_48r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 6 < 52 by omega)
  have hf_56w := dlay.dbHdr_ok.word (show 32 + 10 * sp + 7 < 52 by omega)
  have hf_56r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 7 < 52 by omega)
  have ha8 : dlay.db + 8 * (32 + 10 * sp + 1) = dlay.frameAddr sp + 8 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha48 : dlay.db + 8 * (32 + 10 * sp + 6) = dlay.frameAddr sp + 48 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  rw [ha8] at hf_8r; rw [ha16] at hf_16r; rw [ha24] at hf_24r; rw [ha48] at hf_48r; rw [ha56] at hf_56w hf_56r
  intro rem1
  induction rem1 with
  | zero =>
    intro R MU D s hpow1 _ hlat hinv hpc hregs hst hstk hhdr hB hD hMU
    by_cases hrep1 : rep = 1
    · exfalso
      have h1 := hpow1 hrep1; simp at h1
      have hidx_le : (if mode = 0 then base + 1 else stop - 1) ≤ k := by rcases hmode with rfl|rfl <;> simp <;> omega
      have hpos := bD_gram_pos R hinv.hdet hidx_le
      omega
    · have hrep0 : rep = 0 := by rcases hrep with h | h; exact h; exact absurd h hrep1
      -- Run `run_sd_inner_lp` -> `Trim` -> `Final` -> `lbl_sd_after_final (2664)` -> ALWAYS exits to `lbl_sd_pop (2668)` since `rep = 0`!
      obtain ⟨s1, R1, MU1, D1, r1, hpc1, hx6_1, hregs1, hst1, hstk1, hhdr1, hmem1, hlat1, hinv1, hdt1, hsod1, hbD1, hcl0_1, hcl1_1, hB1, hD1, hMU1⟩ :=
        run_sd_inner_lp dlay p B0 hA hsp hmode hb1_2 hs_lo hs_hi hmaxS_le hmaxS_96 hstop hp3_prof hfrs_lt hfrs_sp hdisj_p hchild
          fuel3 R MU D s (hA.hfuel3 R MU D hlat hinv base cut stop (by omega) (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) hstop)
          hlat hinv hpc hregs hst hstk hhdr hB hD hMU
      -- 2570: LD x7, 8(x6)
      obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_ld_ex (idx := 2570) (addr := dlay.frameAddr sp + 8) (by omega) hpc1 dec_2570
        (by rw [hx6_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
      have hx7_2v : s2.getReg .x7 = BitVec.ofNat 64 mode := by rw [hx7_2, hhdr1.hmode]
      have hx6_2 : s2.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr2 .x6 (by decide)).trans hx6_1
      have hregs2 : FPRegs dlay.toFPLayout s2 := FPRegs.of_sregs (fun r hr =>
        hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs1
      -- Execute Trim + Final reaching `lbl_sd_after_final (2664)` with `passed` in `x10`!
      have htail : ∃ (sa : State) (passed : Bool) (R2 : Fin k → Fin k → Int) (MU2 : Nat → Nat → Int) (D2 : Nat → Int),
          GuardedRunsLe regions s2 sa (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) ∧
          sa.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_after_final) ∧
          sa.getReg .x10 = BitVec.ofNat 64 (if passed then 1 else 0) ∧
          FPRegs dlay.toFPLayout sa ∧ SDStatic dlay sa ∧ HasSDStack dlay (sp + 1) frs' sa ∧
          FrameHdr dlay sp ret mode base stop b1 cut rep sa ∧
          MemExcept s1 sa (SlideRunMod dlay sp) ∧ SameRowLat R2 B0 ∧ FPCholeskyInv R2 MU2 D2 k FP_P p.alpha ∧
          DirtyTrack dlay 993 1000 sp frs R1 R2 s1 sa ∧
          (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9916 10000 R1 R2 m hm) ∧
          (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
            bD (gramMat R2) m ≤ bD (gramMat R1) m) ∧
          (mode = 0 → PrimalBlockCE R1 R2 base stop) ∧
          (∀ r c (hr : r < k) (hc : c < k), getS sa (dlay.bAddr r c) FP_L_B = R2 ⟨r, hr⟩ ⟨c, hc⟩) ∧
          (∀ j < k, getS sa (dlay.dAddr j) FP_L_W = D2 j) ∧
          (∀ i j, i < k → j < i → getS sa (dlay.muAddr i j) FP_L_MU = MU2 i j) := by
        rcases hmode with rfl | rfl
        · -- PRIMAL (`mode = 0`): 2571 not taken -> 2572..2573 -> `run_sd_trim_p` -> `lbl_sd_trim_clean` or `lbl_sd_final_p`!
          obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bne_ex (regions := regions) (idx := 2571) (target := 2572) (by omega) hpc2 dec_2571
            (Or.inr ⟨by rw [hx7_2v, getReg_x0], rfl⟩)
          obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (idx := 2572) (addr := dlay.frameAddr sp + 24) (by omega) hpc3 dec_2572
            (by rw [(hr3 .x6).trans hx6_2, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
          obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 2573) (addr := dlay.frameAddr sp + 56) (by omega) hpc4 dec_2573
            (by rw [hr4 .x6 (by decide), (hr3 .x6).trans hx6_2, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
          have hm4_1 : s4.mem = s1.mem := hm4.trans (hm3.trans hm2)
          have hmem_1_5 : MemExcept s1 s5 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by rw [hsd5_ne a ha hne, rdW_of_mem_eq hm4_1]
          have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr5 r).trans ((hr4 r hne).trans (hr3 r))) hregs2
          have hhdr5 : FrameHdr dlay sp ret 0 base stop b1 cut rep s5 := by
            have hk : ∀ off < 56, rdW s5 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
              hmem_1_5 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
            exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                   (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                   (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
          have hsp5 : rdW s5 (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) :=
            (hmem_1_5 _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans hstk1.hsp_w
          obtain ⟨s6, trimStop, r6, htlo, hthi, hregs6, hmem6, h56_6, htr6, hout6⟩ :=
            run_sd_trim_p dlay hinv1.hdet hsp (by dsimp [cut]; omega) hstop hA.hLW_pos hA.hLW_lt
              (hA.hD_err R1 MU1 D1 hlat1 hinv1) (stop - cut) s5 (by dsimp [cut]; omega) hpc5 hregs5 hsp5 hhdr5
              (by rw [hsd5_eq, hx28_4, rdW_of_mem_eq (hm3.trans hm2), hhdr1.hstop, show cut + (stop - cut) = stop by dsimp [cut]; omega])
              (fun j hj => (getS_congr fun l hl => hmem_1_5 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega)
                (fun heq => not_trimMod_dAddr dlay (sp := sp) hj hl (Or.inr (Or.inr heq)))).trans (hD1 j hj))
          have hmem_1_6 : MemExcept s1 s6 (TrimMod dlay sp) :=
            (hmem_1_5.mono fun _ h => Or.inr (Or.inr h)).trans hmem6
          have hmem_1_6_sr : MemExcept s1 s6 (SlideRunMod dlay sp) := hmem_1_6.mono fun _ => trimMod_to_slideRunMod dlay hsp
          have hst6 : SDStatic dlay s6 := sdStatic_of_loopMod hst1 (hmem_1_6_sr.mono fun _ => slideRunMod_to_sdLoopMod dlay)
          have hstk6 : HasSDStack dlay (sp + 1) frs' s6 := by
            have hk : ∀ a, dlay.db ≤ a → a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s6 a = rdW s1 a := fun a hge hne ha =>
              hmem_1_6 a ha (not_trimMod_db_ne56 dlay hge hne)
            exact ⟨hstk1.hsp_le, (hk _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk1.hsp_w,
              fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hbase sl hsl),
              fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hstop sl hsl),
              fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hcut sl hsl)⟩
          have hhdr6 : FrameHdr dlay sp ret 0 base stop b1 cut rep s6 := by
            have hk : ∀ off < 56, rdW s6 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
              hmem_1_6 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega))
            exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                   (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                   (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
          have hdt_1_6 : DirtyTrack dlay 993 1000 sp frs R1 R1 s1 s6 := fun sl _ => by
            have heq := hmem_1_6 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
              (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
                (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega))
            exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩
          have hB6 : ∀ r c (hr : r < k) (hc : c < k), getS s6 (dlay.bAddr r c) FP_L_B = R1 ⟨r, hr⟩ ⟨c, hc⟩ := fun r c hr hc =>
            (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (not_trimMod_bAddr dlay hr hc hl)).trans (hB1 r c hr hc)
          have hD6 : ∀ j < k, getS s6 (dlay.dAddr j) FP_L_W = D1 j := fun j hj =>
            (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (not_trimMod_dAddr dlay hj hl)).trans (hD1 j hj)
          have hMU6 : ∀ i j, i < k → j < i → getS s6 (dlay.muAddr i j) FP_L_MU = MU1 i j := fun i j hi hij =>
            (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (not_trimMod_muAddr dlay hi hij hl)).trans (hMU1 i j hi hij)
          have htrim_stop : ∀ j, trimStop ≤ j → j < stop → (993 / 1000 : ℝ) * gsSqR R1 base ≤ gsSqR R1 j := fun j h1 h2 =>
            htr6 j h1 (by dsimp [cut] at *; omega)
          have hcy_trim : 3 + (35 + (stop - cut) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ≤ cySDTrim maxS := by
            unfold cySDTrim; rw [← Nat.add_assoc]; exact Nat.add_le_add (by decide : 3 + 35 ≤ 40) (Nat.mul_le_mul_right _ (by dsimp [cut]; omega))
          rcases hout6 with ⟨rfl, hpc6_cl⟩ | ⟨hgt_cut, hpc6_fin, hgs_trim⟩
          · -- Trimmed all the way to `cut`: `2663: ADDI x10, x0, 0`!
            obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_li_nat_ex (regions := regions) (idx := 2663) (rd := .x10) (rd_nat := 0) (by omega) hpc6_cl dec_2663 (by decide) (by decide) (by decide)
            have hcl_full := primalCleanFP_extend_of_trim hinv1.hdet (by dsimp [cut]; omega) (by dsimp [cut]; omega) hstop (hcl0_1 rfl).1 htrim_stop
            have hrun_2_7 := ((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo (GuardedRunsLe.of_exact r7)
            exact ⟨s7, false, R1, MU1, D1, hrun_2_7.mono (by unfold cySDTail; omega) (by unfold cySDTail; omega),
              hpc7, hx10_7, FPRegs.of_sregs (fun r hr => hr7 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs6,
              sdStatic_of_mem_eq hst6 hm7, hasSDStack_of_mem_eq hstk6 hm7, hhdr6.of_mem_eq hm7,
              hmem_1_6_sr.trans (MemExcept.of_mem_eq hm7 _), hlat1, hinv1,
              DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_1_6 (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm7 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm7 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
              fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R1 m hm⟩, fun _ _ _ => le_rfl,
              fun _ => primalBlockCE_of_clean hinv1.hdet hcl_full,
              fun r c hr hc => by rw [getS_of_mem_eq hm7]; exact hB6 r c hr hc,
              fun j hj => by rw [getS_of_mem_eq hm7]; exact hD6 j hj,
              fun i j hi hij => by rw [getS_of_mem_eq hm7]; exact hMU6 i j hi hij⟩
          · -- `cut < trimStop ≤ stop`: run `lbl_sd_final_p (2611..2616)` with `hcert`!
            obtain ⟨s7, r7, hpc7, hm7, hregs7, _, hx6_7, _⟩ := call_load_fp dlay (idx := 2611) (sp := sp + 1)
              (by omega) (by omega) (by omega) hpc6_fin dec_2611
              (pc_jal_bwd (idx := 2611) (off := 2094384) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs6 hstk6.hsp_w
            have hx6_7v : s7.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_7
            obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_li_nat_ex (regions := regions) (idx := 2612) (rd := .x10) (rd_nat := 0) (by omega) hpc7 dec_2612 (by decide) (by decide) (by decide)
            obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_ld_ex (idx := 2613) (addr := dlay.frameAddr sp + 16) (by omega) hpc8 dec_2613
              (by rw [hr8 .x6 (by decide), hx6_7v, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
            obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_ld_ex (idx := 2614) (addr := dlay.frameAddr sp + 56) (by omega) hpc9 dec_2614
              (by rw [hr9 .x6 (by decide), hr8 .x6 (by decide), hx6_7v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
            obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (idx := 2615) (target := lbl_fp_direct_step) (by omega) hpc10 dec_2615
              (pc_jal_bwd (idx := 2615) (off := 2095936) (target := 2311) (by decide) (by decide) (by omega) (by omega)) (by decide)
            have hm11_6 : s11.mem = s6.mem := hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7)))
            have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
              have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))) hregs7
            -- Build `SlideDualProfileCap` on `[base, trimStop)` and extract ChernoffProfile from `hcert`!
            let s' := trimStop - base
            have hs'_lo : b1 < s' := by dsimp [s', cut] at *; omega
            have hs'_hi : s' ≤ maxS := by dsimp [s', cut] at *; omega
            have hts_le : trimStop ≤ stop := by dsimp [cut] at hthi; omega
            have hprof_sd := slideDualProfileCap_of_cleanFP R1 hinv1.hdet base s' b1 pbCap hb1_2 hb1_96 hpb_lo hpb_hi hs'_lo (by omega) (by dsimp [s']; omega)
              (fun j hj => (hinv1.hlov (base + j) (by dsimp [s'] at hj; omega)).trans
                (mul_le_mul_of_nonneg_right hA.halpha_50_37 (bStar_props R1 hinv1.hdet (base + (j + 1)) (by dsimp [s'] at hj; omega)).2.1.le))
              (by simpa only [cut, ↓reduceIte] using (hcl0_1 rfl).1)
              (primalCleanFP_shrink_right (a := base + (b1 - 1)) (stop' := base + min pbCap s')
                (stop := base + min (2 * b1 - 1) (stop - base)) (by dsimp [s']; omega) (by dsimp [s']; omega) (by omega)
                (by simpa only [cut, ↓reduceIte, show base + b1 - 1 = base + (b1 - 1) by omega] using (hcl0_1 rfl).2.1))
              (fun i hi2 his => (hcl0_1 rfl).2.2 i hi2 (by dsimp [s'] at his; omega))
              (by simpa only [show base + (s' - 1) = trimStop - 1 by dsimp [s']; omega] using hgs_trim)
            obtain ⟨⟨ch, hch_ub, _hch_c1, hch_c, hch_fz⟩, hch_73⟩ :=
              hcert.provide s' (fun u => if u < s' then gsSqR R1 (base + u) / gsSqR R1 base else 1) hs'_lo hs'_hi
                (fun u hu => by simp only [hu, ↓reduceIte]; exact div_pos (gsSqR_pos R1 hinv1.hdet (by dsimp [s'] at hu; omega)) (gsSqR_pos R1 hinv1.hdet (by omega)))
                hprof_sd
            have hprof_fin : (∃ ch : ChernoffProfile (trimStop - base) (fun j => gsSqR R1 (base + j) / gsSqR R1 base),
                ch.nodeUB ≤ nodeCapFinal ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
              (∀ j < trimStop - base, gsLoBound (trimStop - base) ≤ gsSqR R1 (base + j) / gsSqR R1 base) := by
              refine ⟨⟨ChernoffProfile.mk ch.c ch.hc_pos ch.fZ ch.fP ch.hfZ_nn ch.hfP_nn
                (fun r hr => by have := ch.hfZ r hr; simpa [s', hr] using this)
                (fun r hr => by have := ch.hfP r hr; simpa [s', hr] using this)
                ch.nodeUB ch.hnodeUB, hch_ub, hch_c, hch_fz⟩,
                fun j hj => (gsLoBound_le_73 _).trans (by have := hch_73 j hj; simpa [s', hj] using this)⟩
            have hdisj_fin : StackDisjoint 0 base trimStop sp frs := fun sl hsl => by
              have hp := hdisj_p sl hsl
              have h1 : ∀ x, (x ≤ base ∨ stop ≤ x ∨ x = base + 1) → x ≤ base ∨ trimStop ≤ x ∨ x = base + 1 := fun x hx => by
                rcases hx with h | h | h; exact Or.inl h; exact Or.inr (Or.inl (le_trans hts_le h)); exact Or.inr (Or.inr h)
              exact ⟨h1 _ hp.1, h1 _ hp.2.1, h1 _ hp.2.2⟩
            have hdisj_fin' : StackDisjoint 0 base trimStop sp frs' := fun sl hsl => by rw [hfrs_lt sl hsl]; exact hdisj_fin sl hsl
            obtain ⟨s12, passed, R2, MU2, D2, r12, hpc12, hx10_12, hregs12, hst12, hstk12, hmem12, _, _, _,
                hlat2, hinv2, hdt2, hsod2, hbD2, hcl2, hpass2, hB12, hD12, hMU12⟩ :=
              run_fp_direct_step dlay p B0 hA R1 MU1 D1 (Or.inl rfl) (by dsimp [cut] at *; omega) (by omega) (by omega) (by omega)
                (by omega : sp ≤ sp + 1) hdisj_fin' hlat1 hinv1 hprof_fin.1 hprof_fin.2 hpc11 hx1_11
                ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
                ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans (by rw [hx11_9, rdW_of_mem_eq (hm8.trans hm7), hhdr6.hbase])))
                ((hr11 .x12 (by decide)).trans (by rw [hx12_10, rdW_of_mem_eq (hm9.trans (hm8.trans hm7)), h56_6])) hregs11
                (sdStatic_of_mem_eq hst6 hm11_6) (hasSDStack_of_mem_eq hstk6 hm11_6)
                (fun r c hr hc => by rw [getS_of_mem_eq hm11_6]; exact hB6 r c hr hc)
                (fun j hj => by rw [getS_of_mem_eq hm11_6]; exact hD6 j hj)
                (fun i j hi hij => by rw [getS_of_mem_eq hm11_6]; exact hMU6 i j hi hij)
            -- 2616: J lbl_sd_after_final (2664)
            obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_j_ex (regions := regions) (idx := 2616) (target := lbl_sd_after_final) (by omega) hpc12 dec_2616
              (pc_jal_fwd (idx := 2616) (off := 192) (target := 2664) (by decide) (by omega))
            have hmem_6_13_ds : MemExcept s6 s13 (DirectStepMod dlay) :=
              ((MemExcept.of_mem_eq hm11_6 _).trans hmem12).trans (MemExcept.of_mem_eq hm13 _)
            have hmem_1_13 : MemExcept s1 s13 (SlideRunMod dlay sp) :=
              hmem_1_6_sr.trans (hmem_6_13_ds.mono fun _ => directStepMod_to_slideRunMod dlay)
            have hhdr13 : FrameHdr dlay sp ret 0 base stop b1 cut rep s13 := by
              have hk : ∀ off < 64, rdW s13 (dlay.frameAddr sp + off) = rdW s6 (dlay.frameAddr sp + off) := fun off hoff =>
                hmem_6_13_ds _ (by unfold FPSlideDualLayout.frameAddr; omega)
                  (not_directStepMod_ctrl dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)
                    (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; rintro (h|h) <;> omega))
              exact ⟨(hk 0 (by decide)).trans hhdr6.hret, (hk 8 (by decide)).trans hhdr6.hmode,
                     (hk 16 (by decide)).trans hhdr6.hbase, (hk 24 (by decide)).trans hhdr6.hstop,
                     (hk 32 (by decide)).trans hhdr6.hb1, (hk 40 (by decide)).trans hhdr6.hcut, (hk 48 (by decide)).trans hhdr6.hrep⟩
            have hdt_1_13 : DirtyTrack dlay 993 1000 sp frs R1 R2 s1 s13 :=
              dirtyTrack_compose_frame hdisj_p hdt_1_6
                (fun sl hsl => by
                  have h1 := (dirtyTrack_of_mem_right (dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm11_6 _) hdt2)
                    (fun _ _ => rdW_of_mem_eq hm13 _)) sl hsl
                  rwa [hfrs_lt sl hsl] at h1)
                (fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl (le_trans hts_le h)); exact Or.inr (Or.inr h)))
            have hce_fin : PrimalBlockCE R1 R2 base stop := by
              cases passed
              · obtain ⟨rfl, hcl0, _⟩ := hcl2 rfl
                exact primalBlockCE_of_clean hinv1.hdet (primalCleanFP_extend_of_trim hinv1.hdet (by dsimp [cut] at *; omega) hts_le hstop (hcl0 rfl) htrim_stop)
              · exact primalBlockCE_of_postMin hinv1.hdet (primalPostMin_extend_of_trim hinv1.hdet (by dsimp [cut] at *; omega) hts_le hstop ((hpass2 rfl).2 rfl) htrim_stop)
            have hrun_2_13 : GuardedRunsLe regions s2 s13 (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) := by
              have h1 := (((((((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo
                r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
                (GuardedRunsLe.of_exact r11)).thenDo r12
              have h13 : GuardedRunsLe regions s12 s13 1 1 := GuardedRunsLe.of_exact r13
              have hstep_le := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nodeCapFinal) hs'_hi
              dsimp only [s'] at hstep_le
              exact (h1.thenDo h13).mono (by unfold cySDTail; omega) (by unfold cySDTail; omega)
            exact ⟨s13, passed, R2, MU2, D2, hrun_2_13, hpc13, (hr13 .x10).trans hx10_12,
              FPRegs.of_sregs (fun r _ => hr13 r) hregs12, sdStatic_of_mem_eq hst12 hm13,
              hasSDStack_of_mem_eq hstk12 hm13, hhdr13, hmem_1_13, hlat2, hinv2, hdt_1_13,
              fun m hm ho => hsod2 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (le_trans hts_le h)),
              fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl (le_trans hts_le h)); exact Or.inr (Or.inr h)),
              fun _ => hce_fin,
              fun r c hr hc => by rw [getS_of_mem_eq hm13]; exact hB12 r c hr hc,
              fun j hj => by rw [getS_of_mem_eq hm13]; exact hD12 j hj,
              fun i j hi hij => by rw [getS_of_mem_eq hm13]; exact hMU12 i j hi hij⟩
        · -- DUAL (`mode = 1`): 2571 taken -> 2617..2618 -> `run_sd_trim_d` -> `lbl_sd_trim_clean` or `lbl_sd_final_d`!
          obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bne_ex (regions := regions) (idx := 2571) (target := lbl_sd_trim_d_init) (by omega) hpc2 dec_2571
            (Or.inl ⟨by rw [hx7_2v, getReg_x0]; decide, pc_branch_fwd (idx := 2571) (off := 184) (target := 2617) (by decide) (by omega)⟩)
          obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (idx := 2617) (addr := dlay.frameAddr sp + 16) (by omega) hpc3 dec_2617
            (by rw [(hr3 .x6).trans hx6_2, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
          obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 2618) (addr := dlay.frameAddr sp + 56) (by omega) hpc4 dec_2618
            (by rw [hr4 .x6 (by decide), (hr3 .x6).trans hx6_2, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
          have hm4_1 : s4.mem = s1.mem := hm4.trans (hm3.trans hm2)
          have hmem_1_5 : MemExcept s1 s5 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by rw [hsd5_ne a ha hne, rdW_of_mem_eq hm4_1]
          have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr5 r).trans ((hr4 r hne).trans (hr3 r))) hregs2
          have hhdr5 : FrameHdr dlay sp ret 1 base stop b1 cut rep s5 := by
            have hk : ∀ off < 56, rdW s5 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
              hmem_1_5 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
            exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                   (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                   (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
          have hsp5 : rdW s5 (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) :=
            (hmem_1_5 _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans hstk1.hsp_w
          obtain ⟨s6, trimBase, r6, htlo, hthi, hregs6, hmem6, h56_6, _, hout6⟩ :=
            run_sd_trim_d dlay hinv1.hdet hsp (by dsimp [cut]; omega) hstop hA.hLW_pos hA.hLW_lt
              (hA.hD_err R1 MU1 D1 hlat1 hinv1) (cut - base) s5 (by dsimp [cut]; omega) hpc5 hregs5 hsp5 hhdr5
              (by rw [hsd5_eq, hx28_4, rdW_of_mem_eq (hm3.trans hm2), hhdr1.hbase, show cut - (cut - base) = base by dsimp [cut]; omega])
              (fun j hj => (getS_congr fun l hl => hmem_1_5 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega)
                (fun heq => not_trimMod_dAddr dlay (sp := sp) hj hl (Or.inr (Or.inr heq)))).trans (hD1 j hj))
          have hmem_1_6 : MemExcept s1 s6 (TrimMod dlay sp) := (hmem_1_5.mono fun _ h => Or.inr (Or.inr h)).trans hmem6
          have hmem_1_6_sr : MemExcept s1 s6 (SlideRunMod dlay sp) := hmem_1_6.mono fun _ => trimMod_to_slideRunMod dlay hsp
          have hst6 : SDStatic dlay s6 := sdStatic_of_loopMod hst1 (hmem_1_6_sr.mono fun _ => slideRunMod_to_sdLoopMod dlay)
          have hstk6 : HasSDStack dlay (sp + 1) frs' s6 := by
            have hk : ∀ a, dlay.db ≤ a → a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s6 a = rdW s1 a := fun a hge hne ha =>
              hmem_1_6 a ha (not_trimMod_db_ne56 dlay hge hne)
            exact ⟨hstk1.hsp_le, (hk _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk1.hsp_w,
              fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hbase sl hsl),
              fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hstop sl hsl),
              fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hcut sl hsl)⟩
          have hhdr6 : FrameHdr dlay sp ret 1 base stop b1 cut rep s6 := by
            have hk : ∀ off < 56, rdW s6 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
              hmem_1_6 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega))
            exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                   (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                   (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
          have hdt_1_6 : DirtyTrack dlay 993 1000 sp frs R1 R1 s1 s6 := fun sl _ => by
            have heq := hmem_1_6 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
              (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
                (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega))
            exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩
          have hB6 : ∀ r c (hr : r < k) (hc : c < k), getS s6 (dlay.bAddr r c) FP_L_B = R1 ⟨r, hr⟩ ⟨c, hc⟩ := fun r c hr hc =>
            (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (not_trimMod_bAddr dlay hr hc hl)).trans (hB1 r c hr hc)
          have hD6 : ∀ j < k, getS s6 (dlay.dAddr j) FP_L_W = D1 j := fun j hj =>
            (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (not_trimMod_dAddr dlay hj hl)).trans (hD1 j hj)
          have hMU6 : ∀ i j, i < k → j < i → getS s6 (dlay.muAddr i j) FP_L_MU = MU1 i j := fun i j hi hij =>
            (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (not_trimMod_muAddr dlay hi hij hl)).trans (hMU1 i j hi hij)
          have hcy_trim : 3 + (35 + (cut - base) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ≤ cySDTrim maxS := by
            unfold cySDTrim; rw [← Nat.add_assoc]; exact Nat.add_le_add (by decide : 3 + 35 ≤ 40) (Nat.mul_le_mul_right _ (by dsimp [cut]; omega))
          rcases hout6 with ⟨rfl, hpc6_cl⟩ | ⟨hlt_cut, hpc6_fin, hgs_trim⟩
          · obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_li_nat_ex (regions := regions) (idx := 2663) (rd := .x10) (rd_nat := 0) (by omega) hpc6_cl dec_2663 (by decide) (by decide) (by decide)
            have hrun_2_7 := ((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo (GuardedRunsLe.of_exact r7)
            exact ⟨s7, false, R1, MU1, D1, hrun_2_7.mono (by unfold cySDTail; omega) (by unfold cySDTail; omega),
              hpc7, hx10_7, FPRegs.of_sregs (fun r hr => hr7 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs6,
              sdStatic_of_mem_eq hst6 hm7, hasSDStack_of_mem_eq hstk6 hm7, hhdr6.of_mem_eq hm7,
              hmem_1_6_sr.trans (MemExcept.of_mem_eq hm7 _), hlat1, hinv1,
              DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_1_6 (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm7 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm7 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
              fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R1 m hm⟩, fun _ _ _ => le_rfl, fun h => by omega,
              fun r c hr hc => by rw [getS_of_mem_eq hm7]; exact hB6 r c hr hc,
              fun j hj => by rw [getS_of_mem_eq hm7]; exact hD6 j hj,
              fun i j hi hij => by rw [getS_of_mem_eq hm7]; exact hMU6 i j hi hij⟩
          · obtain ⟨s7, r7, hpc7, hm7, hregs7, _, hx6_7, _⟩ := call_load_fp dlay (idx := 2657) (sp := sp + 1)
              (by omega) (by omega) (by omega) hpc6_fin dec_2657
              (pc_jal_bwd (idx := 2657) (off := 2094200) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs6 hstk6.hsp_w
            have hx6_7v : s7.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_7
            obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_li_nat_ex (regions := regions) (idx := 2658) (rd := .x10) (rd_nat := 1) (by omega) hpc7 dec_2658 (by decide) (by decide) (by decide)
            obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_ld_ex (idx := 2659) (addr := dlay.frameAddr sp + 56) (by omega) hpc8 dec_2659
              (by rw [hr8 .x6 (by decide), hx6_7v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
            obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_ld_ex (idx := 2660) (addr := dlay.frameAddr sp + 24) (by omega) hpc9 dec_2660
              (by rw [hr9 .x6 (by decide), hr8 .x6 (by decide), hx6_7v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
            obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (idx := 2661) (target := lbl_fp_direct_step) (by omega) hpc10 dec_2661
              (pc_jal_bwd (idx := 2661) (off := 2095752) (target := 2311) (by decide) (by decide) (by omega) (by omega)) (by decide)
            have hm11_6 : s11.mem = s6.mem := hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7)))
            have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
              have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))) hregs7
            let s' := stop - trimBase
            have htb_ge : base ≤ trimBase := by dsimp [cut] at htlo; omega
            have hs'_lo : b1 < s' := by dsimp [s', cut] at *; omega
            have hs'_hi : s' ≤ maxS := by dsimp [s', cut] at *; omega
            have hprof_sd := slideDualProfileCap_of_cleanFP_dualSlide R1 hinv1.hdet trimBase s' b1 pbCap hb1_2 hb1_96 hpb_lo hpb_hi hs'_lo (by omega) (by dsimp [s']; omega)
              (fun j hj => (hinv1.hlov (trimBase + j) (by dsimp [s'] at hj; omega)).trans
                (mul_le_mul_of_nonneg_right hA.halpha_50_37 (bStar_props R1 hinv1.hdet (trimBase + (j + 1)) (by dsimp [s'] at hj; omega)).2.1.le))
              (by simpa only [show trimBase + (s' - b1) = cut by dsimp [s', cut]; omega, show trimBase + s' = stop by dsimp [s']; omega] using (hcl1_1 rfl).1)
              (by
                have hdb := dualCleanFP_raise_left hinv1.hdet (a := stop - min (2 * b1 - 1) (stop - base))
                  (a' := trimBase + (s' - min pbCap s')) (stop := cut + 1)
                  (by dsimp [s']; omega) (by dsimp [s', cut]; omega) (by dsimp [cut]; omega) (hcl1_1 rfl).2.1
                simpa only [show trimBase + (s' - b1) + 1 = cut + 1 by dsimp [s', cut]; omega] using hdb)
              (fun u hu2 hus => by
                have h := (hcl1_1 rfl).2.2 u hu2 (by dsimp [s'] at hus; omega)
                simpa only [show trimBase + (s' - 1 - u) = stop - 1 - u by dsimp [s']; omega,
                  show trimBase + (s' - if u ≤ b1 then 1 else b1) = stop - if u ≤ b1 then 1 else b1 by dsimp [s']; split_ifs <;> omega] using h)
              (by simpa only [show trimBase + (s' - 1) = stop - 1 by dsimp [s']; omega] using hgs_trim)
            obtain ⟨⟨ch, hch_ub, _hch_c1, hch_c, hch_fz⟩, hch_73⟩ :=
              hcert.provide s' (fun u => if u < s' then gsSqR R1 (trimBase + (s' - 1)) / gsSqR R1 (trimBase + (s' - 1 - u)) else 1) hs'_lo hs'_hi
                (fun u hu => by simp only [hu, ↓reduceIte]; exact div_pos (gsSqR_pos R1 hinv1.hdet (by dsimp [s'] at hu; omega)) (gsSqR_pos R1 hinv1.hdet (by dsimp [s'] at hu; omega)))
                hprof_sd
            have hprof_fin : (∃ ch : ChernoffProfile (stop - trimBase) (fun j => gsSqR R1 (trimBase + (stop - trimBase - 1)) / gsSqR R1 (trimBase + (stop - trimBase - 1 - j))),
                ch.nodeUB ≤ nodeCapFinal ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
              (∀ j < stop - trimBase, gsLoBound (stop - trimBase) ≤ gsSqR R1 (trimBase + (stop - trimBase - 1)) / gsSqR R1 (trimBase + (stop - trimBase - 1 - j))) := by
              refine ⟨⟨ChernoffProfile.mk ch.c ch.hc_pos ch.fZ ch.fP ch.hfZ_nn ch.hfP_nn
                (fun r hr => by have := ch.hfZ r hr; simpa [s', hr] using this)
                (fun r hr => by have := ch.hfP r hr; simpa [s', hr] using this)
                ch.nodeUB ch.hnodeUB, hch_ub, hch_c, hch_fz⟩,
                fun j hj => (gsLoBound_le_73 _).trans (by have := hch_73 j hj; simpa [s', hj] using this)⟩
            have hdisj_fin' : StackDisjoint 1 trimBase stop sp frs' := fun sl hsl => by
              rw [hfrs_lt sl hsl]; have hp := hdisj_p sl hsl
              have h1 : ∀ x, (x ≤ base ∨ stop ≤ x ∨ x = stop - 1) → x ≤ trimBase ∨ stop ≤ x ∨ x = stop - 1 := fun x hx => by
                rcases hx with h | h | h; exact Or.inl (le_trans h htb_ge); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
              exact ⟨h1 _ hp.1, h1 _ hp.2.1, h1 _ hp.2.2⟩
            obtain ⟨s12, passed, R2, MU2, D2, r12, hpc12, hx10_12, hregs12, hst12, hstk12, hmem12, _, _, _,
                hlat2, hinv2, hdt2, hsod2, hbD2, _, _, hB12, hD12, hMU12⟩ :=
              run_fp_direct_step dlay p B0 hA R1 MU1 D1 (Or.inr rfl) (by dsimp [cut] at *; omega) (by omega) hstop (by omega)
                (by omega : sp ≤ sp + 1) hdisj_fin' hlat1 hinv1 hprof_fin.1 hprof_fin.2 hpc11 hx1_11
                ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
                ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans (by rw [hx11_9, rdW_of_mem_eq (hm8.trans hm7), h56_6])))
                ((hr11 .x12 (by decide)).trans (by rw [hx12_10, rdW_of_mem_eq (hm9.trans (hm8.trans hm7)), hhdr6.hstop])) hregs11
                (sdStatic_of_mem_eq hst6 hm11_6) (hasSDStack_of_mem_eq hstk6 hm11_6)
                (fun r c hr hc => by rw [getS_of_mem_eq hm11_6]; exact hB6 r c hr hc)
                (fun j hj => by rw [getS_of_mem_eq hm11_6]; exact hD6 j hj)
                (fun i j hi hij => by rw [getS_of_mem_eq hm11_6]; exact hMU6 i j hi hij)
            obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_j_ex (regions := regions) (idx := 2662) (target := lbl_sd_after_final) (by omega) hpc12 dec_2662
              (pc_jal_fwd (idx := 2662) (off := 8) (target := 2664) (by decide) (by omega))
            have hmem_6_13_ds : MemExcept s6 s13 (DirectStepMod dlay) :=
              ((MemExcept.of_mem_eq hm11_6 _).trans hmem12).trans (MemExcept.of_mem_eq hm13 _)
            have hmem_1_13 : MemExcept s1 s13 (SlideRunMod dlay sp) :=
              hmem_1_6_sr.trans (hmem_6_13_ds.mono fun _ => directStepMod_to_slideRunMod dlay)
            have hhdr13 : FrameHdr dlay sp ret 1 base stop b1 cut rep s13 := by
              have hk : ∀ off < 64, rdW s13 (dlay.frameAddr sp + off) = rdW s6 (dlay.frameAddr sp + off) := fun off hoff =>
                hmem_6_13_ds _ (by unfold FPSlideDualLayout.frameAddr; omega)
                  (not_directStepMod_ctrl dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)
                    (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; rintro (h|h) <;> omega))
              exact ⟨(hk 0 (by decide)).trans hhdr6.hret, (hk 8 (by decide)).trans hhdr6.hmode,
                     (hk 16 (by decide)).trans hhdr6.hbase, (hk 24 (by decide)).trans hhdr6.hstop,
                     (hk 32 (by decide)).trans hhdr6.hb1, (hk 40 (by decide)).trans hhdr6.hcut, (hk 48 (by decide)).trans hhdr6.hrep⟩
            have hdt_1_13 : DirtyTrack dlay 993 1000 sp frs R1 R2 s1 s13 :=
              dirtyTrack_compose_frame hdisj_p hdt_1_6
                (fun sl hsl => by
                  have h1 := (dirtyTrack_of_mem_right (dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm11_6 _) hdt2)
                    (fun _ _ => rdW_of_mem_eq hm13 _)) sl hsl
                  rwa [hfrs_lt sl hsl] at h1)
                (fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl (le_trans h htb_ge); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)))
            have hrun_2_13 : GuardedRunsLe regions s2 s13 (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) := by
              have h1 := (((((((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo
                r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
                (GuardedRunsLe.of_exact r11)).thenDo r12
              have h13 : GuardedRunsLe regions s12 s13 1 1 := GuardedRunsLe.of_exact r13
              have hstep_le := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nodeCapFinal) hs'_hi
              dsimp only [s'] at hstep_le
              exact (h1.thenDo h13).mono (by unfold cySDTail; omega) (by unfold cySDTail; omega)
            exact ⟨s13, passed, R2, MU2, D2, hrun_2_13, hpc13, (hr13 .x10).trans hx10_12,
              FPRegs.of_sregs (fun r _ => hr13 r) hregs12, sdStatic_of_mem_eq hst12 hm13,
              hasSDStack_of_mem_eq hstk12 hm13, hhdr13, hmem_1_13, hlat2, hinv2, hdt_1_13,
              fun m hm ho => hsod2 m hm (by rcases ho with h|h; exact Or.inl (le_trans h htb_ge); exact Or.inr h),
              fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl (le_trans h htb_ge); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)),
              fun h => by omega,
              fun r c hr hc => by rw [getS_of_mem_eq hm13]; exact hB12 r c hr hc,
              fun j hj => by rw [getS_of_mem_eq hm13]; exact hD12 j hj,
              fun i j hi hij => by rw [getS_of_mem_eq hm13]; exact hMU12 i j hi hij⟩
      obtain ⟨sa, passed, R2, MU2, D2, r_tail, hpca, hx10a, hregsa, hsta, hstka, hhdra, hmema, hlat2, hinv2, hdt2, hsod2, hbD2, hce2, hBa, hDa, hMUa⟩ := htail
      -- 2664..2667: since `rep = 0`, BOTH `passed = false` AND `passed = true` reach `lbl_sd_pop (2668)`!
      have hto_pop : ∃ spop : State, GuardedRunsLe regions sa spop 28 28 ∧
          spop.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_pop) ∧ spop.mem = sa.mem ∧ FPRegs dlay.toFPLayout spop := by
        cases passed
        · obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_beq_ex (regions := regions) (idx := 2664) (target := lbl_sd_pop) (by omega) hpca dec_2664
            (Or.inl ⟨by rw [hx10a, getReg_x0]; rfl, pc_branch_fwd (idx := 2664) (off := 16) (target := 2668) (by decide) (by omega)⟩)
          exact ⟨t1, (GuardedRunsLe.of_exact rt1).mono (by omega) (by omega), hpct1, hmt1, FPRegs.of_sregs (fun r _ => hrt1 r) hregsa⟩
        · obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_beq_ex (regions := regions) (idx := 2664) (target := 2665) (by omega) hpca dec_2664
            (Or.inr ⟨by rw [hx10a, getReg_x0]; decide, rfl⟩)
          obtain ⟨t2, rt2, hpct2, hmt2, hregst2, _, hx6_t2, _⟩ := call_load_fp dlay (idx := 2665) (sp := sp + 1)
            (by omega) (by omega) (by omega) hpct1 dec_2665
            (pc_jal_bwd (idx := 2665) (off := 2094168) (target := 1919) (by decide) (by decide) (by omega) (by omega))
            (FPRegs.of_sregs (fun r _ => hrt1 r) hregsa) ((rdW_of_mem_eq hmt1 _).trans hstka.hsp_w)
          obtain ⟨t3, rt3, hpct3, hmt3, hx7_t3, hrt3⟩ := step_ld_ex (idx := 2666) (addr := dlay.frameAddr sp + 48) (by omega) hpct2 dec_2666
            (by rw [show t2.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) by simpa using hx6_t2,
                    show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) hf_48r.1 hf_48r.2.1 hf_48r.2.2 (by decide)
          obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ := step_bne_ex (regions := regions) (idx := 2667) (target := lbl_sd_pop) (by omega) hpct3 dec_2667
            (Or.inr ⟨by rw [hx7_t3, rdW_of_mem_eq (hmt2.trans hmt1), hhdra.hrep, hrep0, getReg_x0], rfl⟩)
          exact ⟨t4, ((((GuardedRunsLe.of_exact rt1).thenDo rt2).thenDo (GuardedRunsLe.of_exact rt3)).thenDo (GuardedRunsLe.of_exact rt4)).mono (by omega) (by omega),
            hpct4, hmt4.trans (hmt3.trans (hmt2.trans hmt1)),
            FPRegs.of_sregs (fun r hr => (hrt4 r).trans (hrt3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregst2⟩
      obtain ⟨spop, r_to_pop, hpc_pop, hm_pop, hregs_pop⟩ := hto_pop
      obtain ⟨sf, r_pop, hpcf, hregsf, hstf, hstkf, hmem_pop⟩ :=
        run_sd_pop dlay hsp hret hfrs_lt hpc_pop hregs_pop (sdStatic_of_mem_eq hsta hm_pop)
          (hasSDStack_of_mem_eq hstka hm_pop) (hhdra.of_mem_eq hm_pop)
      have hmem_a_f : MemExcept sa sf (fun a => a = dlay.db + 192) := (MemExcept.of_mem_eq hm_pop _).trans hmem_pop
      have hmem_s_f : MemExcept s sf (SlideRunMod dlay sp) :=
        (hmem1.trans hmema).trans (hmem_a_f.mono fun _ h => Or.inr (Or.inl h))
      have hdt_s_f : DirtyTrack dlay 993 1000 sp frs R R2 s sf :=
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) (dirtyTrack_compose_frame hdisj_p hdt1 hdt2 hbD2) (fun sl _ => by
          have heq := hmem_a_f (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
            (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R2 r hr⟩⟩⟩)
      have hcy_all : (fuel3 + 1) * cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3 + 1 +
          cySDTail k maxS maxSwaps BuP BuD nodeCapFinal + 28 + 30 ≤ 30 + (0 + 1) * cyOne := by
        dsimp [cyOne]; omega
      exact ⟨sf, R2, MU2, D2, ((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo r_tail).thenDo r_to_pop).thenDo r_pop).mono hcy_all hcy_all,
        hpcf, hregsf, hstf, hstkf, hmem_s_f, hlat2, hinv2, hdt_s_f,
        fun m hm ho => spanOrDropB_compose_le hm (hsod1 m hm ho) (hsod2 m hm ho) (hbD2 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
        fun m hm hc => (hbD2 m hm hc).trans (hbD1 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))),
        fun h => absurd h hrep1,
        fun hm0 => primalBlockCE_of_pre_le hinv1.hdet (hbD1 base (by omega) (Or.inl le_rfl)) (hbD1 stop hstop (Or.inr (Or.inl le_rfl))) (hce2 hm0),
        fun r c hr hc => (getS_congr fun l hl => hmem_a_f _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
          have h := not_trimMod_bAddr dlay (sp := sp) hr hc hl
          have he := dlay.enumEnd_eq; have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
            have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
            have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
            have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
            omega
          have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
          simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
            FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega)).trans (hBa r c hr hc),
        fun j hj => (getS_congr fun l hl => hmem_a_f _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
          have he := dlay.enumEnd_eq; have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
          have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
          simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
            FPLayout.muRowBase, FPLayout.rBase]; omega)).trans (hDa j hj),
        fun i j hi hij => (getS_congr fun l hl => hmem_a_f _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
          have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hij
          have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
          have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
          simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega)).trans (hMUa i j hi hij)⟩
  | succ rem1' ih =>
    intro R MU D s hpow1 hrep0_z hlat hinv hpc hregs hst hstk hhdr hB hD hMU
    have hrep1 : rep = 1 := by rcases hrep with h | h; exact absurd (hrep0_z h) (by omega); exact h
    -- Run `run_sd_inner_lp` -> `Trim` -> `Final`: if `passed = false`, pop; if `passed = true`, loop back with strict `bD[tgt]` drop!
    obtain ⟨s1, R1, MU1, D1, r1, hpc1, hx6_1, hregs1, hst1, hstk1, hhdr1, hmem1, hlat1, hinv1, hdt1, hsod1, hbD1, hcl0_1, hcl1_1, hB1, hD1, hMU1⟩ :=
      run_sd_inner_lp dlay p B0 hA hsp hmode hb1_2 hs_lo hs_hi hmaxS_le hmaxS_96 hstop hp3_prof hfrs_lt hfrs_sp hdisj_p hchild
        fuel3 R MU D s (hA.hfuel3 R MU D hlat hinv base cut stop (by omega) (by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega) hstop)
        hlat hinv hpc hregs hst hstk hhdr hB hD hMU
    obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_ld_ex (idx := 2570) (addr := dlay.frameAddr sp + 8) (by omega) hpc1 dec_2570
      (by rw [hx6_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
    have hx7_2v : s2.getReg .x7 = BitVec.ofNat 64 mode := by rw [hx7_2, hhdr1.hmode]
    have hx6_2 : s2.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr2 .x6 (by decide)).trans hx6_1
    have hregs2 : FPRegs dlay.toFPLayout s2 := FPRegs.of_sregs (fun r hr =>
      hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs1
    -- Execute Trim + Final reaching `lbl_sd_after_final (2664)` with CleanFP (if `passed = false`) or strict `bD[tgt]` drop (if `passed = true`)!
    have htail : ∃ (sa : State) (passed : Bool) (R2 : Fin k → Fin k → Int) (MU2 : Nat → Nat → Int) (D2 : Nat → Int),
        GuardedRunsLe regions s2 sa (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) ∧
        sa.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_after_final) ∧
        sa.getReg .x10 = BitVec.ofNat 64 (if passed then 1 else 0) ∧
        FPRegs dlay.toFPLayout sa ∧ SDStatic dlay sa ∧ HasSDStack dlay (sp + 1) frs' sa ∧
        FrameHdr dlay sp ret mode base stop b1 cut rep sa ∧
        MemExcept s1 sa (SlideRunMod dlay sp) ∧ SameRowLat R2 B0 ∧ FPCholeskyInv R2 MU2 D2 k FP_P p.alpha ∧
        DirtyTrack dlay 993 1000 sp frs R1 R2 s1 sa ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9916 10000 R1 R2 m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat R2) m ≤ bD (gramMat R1) m) ∧
        (passed = false → (mode = 0 → PrimalCleanFP 9919 10000 R2 base stop) ∧ (mode = 1 → DualCleanFP 9919 10000 R2 base stop)) ∧
        (passed = true → (1000 : Int) * bD (gramMat R2) (if mode = 0 then base + 1 else stop - 1) <
          (993 : Int) * bD (gramMat R1) (if mode = 0 then base + 1 else stop - 1)) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sa (dlay.bAddr r c) FP_L_B = R2 ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sa (dlay.dAddr j) FP_L_W = D2 j) ∧
        (∀ i j, i < k → j < i → getS sa (dlay.muAddr i j) FP_L_MU = MU2 i j) := by
      rcases hmode with rfl | rfl
      · -- PRIMAL (`mode = 0`)
        obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bne_ex (regions := regions) (idx := 2571) (target := 2572) (by omega) hpc2 dec_2571
          (Or.inr ⟨by rw [hx7_2v, getReg_x0], rfl⟩)
        obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (idx := 2572) (addr := dlay.frameAddr sp + 24) (by omega) hpc3 dec_2572
          (by rw [(hr3 .x6).trans hx6_2, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
        obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 2573) (addr := dlay.frameAddr sp + 56) (by omega) hpc4 dec_2573
          (by rw [hr4 .x6 (by decide), (hr3 .x6).trans hx6_2, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
        have hm4_1 : s4.mem = s1.mem := hm4.trans (hm3.trans hm2)
        have hmem_1_5 : MemExcept s1 s5 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by rw [hsd5_ne a ha hne, rdW_of_mem_eq hm4_1]
        have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr5 r).trans ((hr4 r hne).trans (hr3 r))) hregs2
        have hhdr5 : FrameHdr dlay sp ret 0 base stop b1 cut rep s5 := by
          have hk : ∀ off < 56, rdW s5 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
            hmem_1_5 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
          exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                 (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                 (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
        have hsp5 : rdW s5 (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) :=
          (hmem_1_5 _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans hstk1.hsp_w
        obtain ⟨s6, trimStop, r6, htlo, hthi, hregs6, hmem6, h56_6, htr6, hout6⟩ :=
          run_sd_trim_p dlay hinv1.hdet hsp (by dsimp [cut]; omega) hstop hA.hLW_pos hA.hLW_lt
            (hA.hD_err R1 MU1 D1 hlat1 hinv1) (stop - cut) s5 (by dsimp [cut]; omega) hpc5 hregs5 hsp5 hhdr5
            (by rw [hsd5_eq, hx28_4, rdW_of_mem_eq (hm3.trans hm2), hhdr1.hstop, show cut + (stop - cut) = stop by dsimp [cut]; omega])
            (fun j hj => (getS_congr fun l hl => hmem_1_5 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega)
              (fun heq => not_trimMod_dAddr dlay (sp := sp) hj hl (Or.inr (Or.inr heq)))).trans (hD1 j hj))
        have hmem_1_6 : MemExcept s1 s6 (TrimMod dlay sp) := (hmem_1_5.mono fun _ h => Or.inr (Or.inr h)).trans hmem6
        have hmem_1_6_sr : MemExcept s1 s6 (SlideRunMod dlay sp) := hmem_1_6.mono fun _ => trimMod_to_slideRunMod dlay hsp
        have hst6 : SDStatic dlay s6 := sdStatic_of_loopMod hst1 (hmem_1_6_sr.mono fun _ => slideRunMod_to_sdLoopMod dlay)
        have hstk6 : HasSDStack dlay (sp + 1) frs' s6 := by
          have hk : ∀ a, dlay.db ≤ a → a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s6 a = rdW s1 a := fun a hge hne ha =>
            hmem_1_6 a ha (not_trimMod_db_ne56 dlay hge hne)
          exact ⟨hstk1.hsp_le, (hk _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk1.hsp_w,
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hbase sl hsl),
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hstop sl hsl),
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hcut sl hsl)⟩
        have hhdr6 : FrameHdr dlay sp ret 0 base stop b1 cut rep s6 := by
          have hk : ∀ off < 56, rdW s6 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
            hmem_1_6 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega))
          exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                 (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                 (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
        have hdt_1_6 : DirtyTrack dlay 993 1000 sp frs R1 R1 s1 s6 := fun sl _ => by
          have heq := hmem_1_6 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
            (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
              (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega))
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩
        have hB6 : ∀ r c (hr : r < k) (hc : c < k), getS s6 (dlay.bAddr r c) FP_L_B = R1 ⟨r, hr⟩ ⟨c, hc⟩ := fun r c hr hc =>
          (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (not_trimMod_bAddr dlay hr hc hl)).trans (hB1 r c hr hc)
        have hD6 : ∀ j < k, getS s6 (dlay.dAddr j) FP_L_W = D1 j := fun j hj =>
          (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (not_trimMod_dAddr dlay hj hl)).trans (hD1 j hj)
        have hMU6 : ∀ i j, i < k → j < i → getS s6 (dlay.muAddr i j) FP_L_MU = MU1 i j := fun i j hi hij =>
          (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (not_trimMod_muAddr dlay hi hij hl)).trans (hMU1 i j hi hij)
        have htrim_stop : ∀ j, trimStop ≤ j → j < stop → (993 / 1000 : ℝ) * gsSqR R1 base ≤ gsSqR R1 j := fun j h1 h2 =>
          htr6 j h1 (by dsimp [cut] at *; omega)
        have hcy_trim : 3 + (35 + (stop - cut) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ≤ cySDTrim maxS := by
          unfold cySDTrim; rw [← Nat.add_assoc]; exact Nat.add_le_add (by decide : 3 + 35 ≤ 40) (Nat.mul_le_mul_right _ (by dsimp [cut]; omega))
        rcases hout6 with ⟨rfl, hpc6_cl⟩ | ⟨hgt_cut, hpc6_fin, hgs_trim⟩
        · obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_li_nat_ex (regions := regions) (idx := 2663) (rd := .x10) (rd_nat := 0) (by omega) hpc6_cl dec_2663 (by decide) (by decide) (by decide)
          have hcl_full := primalCleanFP_extend_of_trim hinv1.hdet (by dsimp [cut]; omega) (by dsimp [cut]; omega) hstop (hcl0_1 rfl).1 htrim_stop
          have hrun_2_7 := ((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo (GuardedRunsLe.of_exact r7)
          exact ⟨s7, false, R1, MU1, D1, hrun_2_7.mono (by unfold cySDTail; omega) (by unfold cySDTail; omega),
            hpc7, hx10_7, FPRegs.of_sregs (fun r hr => hr7 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs6,
            sdStatic_of_mem_eq hst6 hm7, hasSDStack_of_mem_eq hstk6 hm7, hhdr6.of_mem_eq hm7,
            hmem_1_6_sr.trans (MemExcept.of_mem_eq hm7 _), hlat1, hinv1,
            DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_1_6 (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm7 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm7 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
            fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R1 m hm⟩, fun _ _ _ => le_rfl,
            fun _ => ⟨fun _ => hcl_full, fun h => by omega⟩, fun h => Bool.noConfusion h,
            fun r c hr hc => by rw [getS_of_mem_eq hm7]; exact hB6 r c hr hc,
            fun j hj => by rw [getS_of_mem_eq hm7]; exact hD6 j hj,
            fun i j hi hij => by rw [getS_of_mem_eq hm7]; exact hMU6 i j hi hij⟩
        · obtain ⟨s7, r7, hpc7, hm7, hregs7, _, hx6_7, _⟩ := call_load_fp dlay (idx := 2611) (sp := sp + 1)
            (by omega) (by omega) (by omega) hpc6_fin dec_2611
            (pc_jal_bwd (idx := 2611) (off := 2094384) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs6 hstk6.hsp_w
          have hx6_7v : s7.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_7
          obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_li_nat_ex (regions := regions) (idx := 2612) (rd := .x10) (rd_nat := 0) (by omega) hpc7 dec_2612 (by decide) (by decide) (by decide)
          obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_ld_ex (idx := 2613) (addr := dlay.frameAddr sp + 16) (by omega) hpc8 dec_2613
            (by rw [hr8 .x6 (by decide), hx6_7v, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
          obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_ld_ex (idx := 2614) (addr := dlay.frameAddr sp + 56) (by omega) hpc9 dec_2614
            (by rw [hr9 .x6 (by decide), hr8 .x6 (by decide), hx6_7v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
          obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (idx := 2615) (target := lbl_fp_direct_step) (by omega) hpc10 dec_2615
            (pc_jal_bwd (idx := 2615) (off := 2095936) (target := 2311) (by decide) (by decide) (by omega) (by omega)) (by decide)
          have hm11_6 : s11.mem = s6.mem := hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7)))
          have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))) hregs7
          let s' := trimStop - base
          have hs'_lo : b1 < s' := by dsimp [s', cut] at *; omega
          have hs'_hi : s' ≤ maxS := by dsimp [s', cut] at *; omega
          have hts_le : trimStop ≤ stop := by dsimp [cut] at hthi; omega
          have hprof_sd := slideDualProfileCap_of_cleanFP R1 hinv1.hdet base s' b1 pbCap hb1_2 hb1_96 hpb_lo hpb_hi hs'_lo (by omega) (by dsimp [s']; omega)
            (fun j hj => (hinv1.hlov (base + j) (by dsimp [s'] at hj; omega)).trans
              (mul_le_mul_of_nonneg_right hA.halpha_50_37 (bStar_props R1 hinv1.hdet (base + (j + 1)) (by dsimp [s'] at hj; omega)).2.1.le))
            (by simpa only [cut, ↓reduceIte] using (hcl0_1 rfl).1)
            (primalCleanFP_shrink_right (a := base + (b1 - 1)) (stop' := base + min pbCap s')
              (stop := base + min (2 * b1 - 1) (stop - base)) (by dsimp [s']; omega) (by dsimp [s']; omega) (by omega)
              (by simpa only [cut, ↓reduceIte, show base + b1 - 1 = base + (b1 - 1) by omega] using (hcl0_1 rfl).2.1))
            (fun i hi2 his => (hcl0_1 rfl).2.2 i hi2 (by dsimp [s'] at his; omega))
            (by simpa only [show base + (s' - 1) = trimStop - 1 by dsimp [s']; omega] using hgs_trim)
          obtain ⟨⟨ch, hch_ub, _hch_c1, hch_c, hch_fz⟩, hch_73⟩ :=
            hcert.provide s' (fun u => if u < s' then gsSqR R1 (base + u) / gsSqR R1 base else 1) hs'_lo hs'_hi
              (fun u hu => by simp only [hu, ↓reduceIte]; exact div_pos (gsSqR_pos R1 hinv1.hdet (by dsimp [s'] at hu; omega)) (gsSqR_pos R1 hinv1.hdet (by omega)))
              hprof_sd
          have hprof_fin : (∃ ch : ChernoffProfile (trimStop - base) (fun j => gsSqR R1 (base + j) / gsSqR R1 base),
              ch.nodeUB ≤ nodeCapFinal ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
            (∀ j < trimStop - base, gsLoBound (trimStop - base) ≤ gsSqR R1 (base + j) / gsSqR R1 base) := by
            refine ⟨⟨ChernoffProfile.mk ch.c ch.hc_pos ch.fZ ch.fP ch.hfZ_nn ch.hfP_nn
              (fun r hr => by have := ch.hfZ r hr; simpa [s', hr] using this)
              (fun r hr => by have := ch.hfP r hr; simpa [s', hr] using this)
              ch.nodeUB ch.hnodeUB, hch_ub, hch_c, hch_fz⟩,
              fun j hj => (gsLoBound_le_73 _).trans (by have := hch_73 j hj; simpa [s', hj] using this)⟩
          have hdisj_fin' : StackDisjoint 0 base trimStop sp frs' := fun sl hsl => by
            rw [hfrs_lt sl hsl]; have hp := hdisj_p sl hsl
            have h1 : ∀ x, (x ≤ base ∨ stop ≤ x ∨ x = base + 1) → x ≤ base ∨ trimStop ≤ x ∨ x = base + 1 := fun x hx => by
              rcases hx with h | h | h; exact Or.inl h; exact Or.inr (Or.inl (le_trans hts_le h)); exact Or.inr (Or.inr h)
            exact ⟨h1 _ hp.1, h1 _ hp.2.1, h1 _ hp.2.2⟩
          obtain ⟨s12, passed, R2, MU2, D2, r12, hpc12, hx10_12, hregs12, hst12, hstk12, hmem12, _, _, _,
              hlat2, hinv2, hdt2, hsod2, hbD2, hcl2, hpass2, hB12, hD12, hMU12⟩ :=
            run_fp_direct_step dlay p B0 hA R1 MU1 D1 (Or.inl rfl) (by dsimp [cut] at *; omega) (by omega) (by omega) (by omega)
              (by omega : sp ≤ sp + 1) hdisj_fin' hlat1 hinv1 hprof_fin.1 hprof_fin.2 hpc11 hx1_11
              ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
              ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans (by rw [hx11_9, rdW_of_mem_eq (hm8.trans hm7), hhdr6.hbase])))
              ((hr11 .x12 (by decide)).trans (by rw [hx12_10, rdW_of_mem_eq (hm9.trans (hm8.trans hm7)), h56_6])) hregs11
              (sdStatic_of_mem_eq hst6 hm11_6) (hasSDStack_of_mem_eq hstk6 hm11_6)
              (fun r c hr hc => by rw [getS_of_mem_eq hm11_6]; exact hB6 r c hr hc)
              (fun j hj => by rw [getS_of_mem_eq hm11_6]; exact hD6 j hj)
              (fun i j hi hij => by rw [getS_of_mem_eq hm11_6]; exact hMU6 i j hi hij)
          obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_j_ex (regions := regions) (idx := 2616) (target := lbl_sd_after_final) (by omega) hpc12 dec_2616
            (pc_jal_fwd (idx := 2616) (off := 192) (target := 2664) (by decide) (by omega))
          have hmem_6_13_ds : MemExcept s6 s13 (DirectStepMod dlay) :=
            ((MemExcept.of_mem_eq hm11_6 _).trans hmem12).trans (MemExcept.of_mem_eq hm13 _)
          have hmem_1_13 : MemExcept s1 s13 (SlideRunMod dlay sp) :=
            hmem_1_6_sr.trans (hmem_6_13_ds.mono fun _ => directStepMod_to_slideRunMod dlay)
          have hhdr13 : FrameHdr dlay sp ret 0 base stop b1 cut rep s13 := by
            have hk : ∀ off < 64, rdW s13 (dlay.frameAddr sp + off) = rdW s6 (dlay.frameAddr sp + off) := fun off hoff =>
              hmem_6_13_ds _ (by unfold FPSlideDualLayout.frameAddr; omega)
                (not_directStepMod_ctrl dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)
                  (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; rintro (h|h) <;> omega))
            exact ⟨(hk 0 (by decide)).trans hhdr6.hret, (hk 8 (by decide)).trans hhdr6.hmode,
                   (hk 16 (by decide)).trans hhdr6.hbase, (hk 24 (by decide)).trans hhdr6.hstop,
                   (hk 32 (by decide)).trans hhdr6.hb1, (hk 40 (by decide)).trans hhdr6.hcut, (hk 48 (by decide)).trans hhdr6.hrep⟩
          have hdt_1_13 : DirtyTrack dlay 993 1000 sp frs R1 R2 s1 s13 :=
            dirtyTrack_compose_frame hdisj_p hdt_1_6
              (fun sl hsl => by
                have h1 := (dirtyTrack_of_mem_right (dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm11_6 _) hdt2)
                  (fun _ _ => rdW_of_mem_eq hm13 _)) sl hsl
                rwa [hfrs_lt sl hsl] at h1)
              (fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl (le_trans hts_le h)); exact Or.inr (Or.inr h)))
          have hrun_2_13 : GuardedRunsLe regions s2 s13 (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) := by
            have h1 := (((((((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo
              r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
              (GuardedRunsLe.of_exact r11)).thenDo r12
            have hstep_le := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nodeCapFinal) hs'_hi
            dsimp only [s'] at hstep_le
            exact (h1.thenDo (GuardedRunsLe.of_exact r13)).mono (by unfold cySDTail; omega) (by unfold cySDTail; omega)
          exact ⟨s13, passed, R2, MU2, D2, hrun_2_13, hpc13, (hr13 .x10).trans hx10_12,
            FPRegs.of_sregs (fun r _ => hr13 r) hregs12, sdStatic_of_mem_eq hst12 hm13,
            hasSDStack_of_mem_eq hstk12 hm13, hhdr13, hmem_1_13, hlat2, hinv2, hdt_1_13,
            fun m hm ho => hsod2 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (le_trans hts_le h)),
            fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl (le_trans hts_le h)); exact Or.inr (Or.inr h)),
            fun hp0 => by obtain ⟨rfl, h0, _⟩ := hcl2 hp0; exact ⟨fun _ => primalCleanFP_extend_of_trim hinv1.hdet (by dsimp [cut] at *; omega) hts_le hstop (h0 rfl) htrim_stop, fun h => by omega⟩,
            fun hp1 => (hpass2 hp1).1,
            fun r c hr hc => by rw [getS_of_mem_eq hm13]; exact hB12 r c hr hc,
            fun j hj => by rw [getS_of_mem_eq hm13]; exact hD12 j hj,
            fun i j hi hij => by rw [getS_of_mem_eq hm13]; exact hMU12 i j hi hij⟩
      · -- DUAL (`mode = 1`)
        obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bne_ex (regions := regions) (idx := 2571) (target := lbl_sd_trim_d_init) (by omega) hpc2 dec_2571
          (Or.inl ⟨by rw [hx7_2v, getReg_x0]; decide, pc_branch_fwd (idx := 2571) (off := 184) (target := 2617) (by decide) (by omega)⟩)
        obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (idx := 2617) (addr := dlay.frameAddr sp + 16) (by omega) hpc3 dec_2617
          (by rw [(hr3 .x6).trans hx6_2, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
        obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 2618) (addr := dlay.frameAddr sp + 56) (by omega) hpc4 dec_2618
          (by rw [hr4 .x6 (by decide), (hr3 .x6).trans hx6_2, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
        have hm4_1 : s4.mem = s1.mem := hm4.trans (hm3.trans hm2)
        have hmem_1_5 : MemExcept s1 s5 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by rw [hsd5_ne a ha hne, rdW_of_mem_eq hm4_1]
        have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr5 r).trans ((hr4 r hne).trans (hr3 r))) hregs2
        have hhdr5 : FrameHdr dlay sp ret 1 base stop b1 cut rep s5 := by
          have hk : ∀ off < 56, rdW s5 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
            hmem_1_5 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
          exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                 (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                 (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
        have hsp5 : rdW s5 (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) :=
          (hmem_1_5 _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans hstk1.hsp_w
        obtain ⟨s6, trimBase, r6, htlo, hthi, hregs6, hmem6, h56_6, htr6, hout6⟩ :=
          run_sd_trim_d dlay hinv1.hdet hsp (by dsimp [cut]; omega) hstop hA.hLW_pos hA.hLW_lt
            (hA.hD_err R1 MU1 D1 hlat1 hinv1) (cut - base) s5 (by dsimp [cut]; omega) hpc5 hregs5 hsp5 hhdr5
            (by rw [hsd5_eq, hx28_4, rdW_of_mem_eq (hm3.trans hm2), hhdr1.hbase, show cut - (cut - base) = base by dsimp [cut]; omega])
            (fun j hj => (getS_congr fun l hl => hmem_1_5 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega)
              (fun heq => not_trimMod_dAddr dlay (sp := sp) hj hl (Or.inr (Or.inr heq)))).trans (hD1 j hj))
        have hmem_1_6 : MemExcept s1 s6 (TrimMod dlay sp) := (hmem_1_5.mono fun _ h => Or.inr (Or.inr h)).trans hmem6
        have hmem_1_6_sr : MemExcept s1 s6 (SlideRunMod dlay sp) := hmem_1_6.mono fun _ => trimMod_to_slideRunMod dlay hsp
        have hst6 : SDStatic dlay s6 := sdStatic_of_loopMod hst1 (hmem_1_6_sr.mono fun _ => slideRunMod_to_sdLoopMod dlay)
        have hstk6 : HasSDStack dlay (sp + 1) frs' s6 := by
          have hk : ∀ a, dlay.db ≤ a → a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s6 a = rdW s1 a := fun a hge hne ha =>
            hmem_1_6 a ha (not_trimMod_db_ne56 dlay hge hne)
          exact ⟨hstk1.hsp_le, (hk _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk1.hsp_w,
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hbase sl hsl),
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hstop sl hsl),
            fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hcut sl hsl)⟩
        have hhdr6 : FrameHdr dlay sp ret 1 base stop b1 cut rep s6 := by
          have hk : ∀ off < 56, rdW s6 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
            hmem_1_6 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega))
          exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
                 (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
                 (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
        have hdt_1_6 : DirtyTrack dlay 993 1000 sp frs R1 R1 s1 s6 := fun sl _ => by
          have heq := hmem_1_6 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
            (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
              (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega))
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩
        have hB6 : ∀ r c (hr : r < k) (hc : c < k), getS s6 (dlay.bAddr r c) FP_L_B = R1 ⟨r, hr⟩ ⟨c, hc⟩ := fun r c hr hc =>
          (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (not_trimMod_bAddr dlay hr hc hl)).trans (hB1 r c hr hc)
        have hD6 : ∀ j < k, getS s6 (dlay.dAddr j) FP_L_W = D1 j := fun j hj =>
          (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (not_trimMod_dAddr dlay hj hl)).trans (hD1 j hj)
        have hMU6 : ∀ i j, i < k → j < i → getS s6 (dlay.muAddr i j) FP_L_MU = MU1 i j := fun i j hi hij =>
          (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (not_trimMod_muAddr dlay hi hij hl)).trans (hMU1 i j hi hij)
        have htrim_base : ∀ j, base ≤ j → j < trimBase → (993 / 1000 : ℝ) * gsSqR R1 j ≤ gsSqR R1 (stop - 1) := fun j h1 h2 =>
          htr6 j (by dsimp [cut] at *; omega) h2
        have hcy_trim : 3 + (35 + (cut - base) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ≤ cySDTrim maxS := by
          unfold cySDTrim; rw [← Nat.add_assoc]; exact Nat.add_le_add (by decide : 3 + 35 ≤ 40) (Nat.mul_le_mul_right _ (by dsimp [cut]; omega))
        rcases hout6 with ⟨rfl, hpc6_cl⟩ | ⟨hlt_cut, hpc6_fin, hgs_trim⟩
        · obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_li_nat_ex (regions := regions) (idx := 2663) (rd := .x10) (rd_nat := 0) (by omega) hpc6_cl dec_2663 (by decide) (by decide) (by decide)
          have hcl_full := dualCleanFP_extend_of_trim hinv1.hdet (by dsimp [cut]; omega) (by dsimp [cut]; omega) hstop (hcl1_1 rfl).1 htrim_base
          have hrun_2_7 := ((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo (GuardedRunsLe.of_exact r7)
          exact ⟨s7, false, R1, MU1, D1, hrun_2_7.mono (by unfold cySDTail; omega) (by unfold cySDTail; omega),
            hpc7, hx10_7, FPRegs.of_sregs (fun r hr => hr7 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs6,
            sdStatic_of_mem_eq hst6 hm7, hasSDStack_of_mem_eq hstk6 hm7, hhdr6.of_mem_eq hm7,
            hmem_1_6_sr.trans (MemExcept.of_mem_eq hm7 _), hlat1, hinv1,
            DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_1_6 (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm7 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm7 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
            fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R1 m hm⟩, fun _ _ _ => le_rfl,
            fun _ => ⟨fun h => by omega, fun _ => hcl_full⟩, fun h => Bool.noConfusion h,
            fun r c hr hc => by rw [getS_of_mem_eq hm7]; exact hB6 r c hr hc,
            fun j hj => by rw [getS_of_mem_eq hm7]; exact hD6 j hj,
            fun i j hi hij => by rw [getS_of_mem_eq hm7]; exact hMU6 i j hi hij⟩
        · obtain ⟨s7, r7, hpc7, hm7, hregs7, _, hx6_7, _⟩ := call_load_fp dlay (idx := 2657) (sp := sp + 1)
            (by omega) (by omega) (by omega) hpc6_fin dec_2657
            (pc_jal_bwd (idx := 2657) (off := 2094200) (target := 1919) (by decide) (by decide) (by omega) (by omega)) hregs6 hstk6.hsp_w
          have hx6_7v : s7.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_7
          obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_li_nat_ex (regions := regions) (idx := 2658) (rd := .x10) (rd_nat := 1) (by omega) hpc7 dec_2658 (by decide) (by decide) (by decide)
          obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_ld_ex (idx := 2659) (addr := dlay.frameAddr sp + 56) (by omega) hpc8 dec_2659
            (by rw [hr8 .x6 (by decide), hx6_7v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
          obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_ld_ex (idx := 2660) (addr := dlay.frameAddr sp + 24) (by omega) hpc9 dec_2660
            (by rw [hr9 .x6 (by decide), hr8 .x6 (by decide), hx6_7v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
          obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (idx := 2661) (target := lbl_fp_direct_step) (by omega) hpc10 dec_2661
            (pc_jal_bwd (idx := 2661) (off := 2095752) (target := 2311) (by decide) (by decide) (by omega) (by omega)) (by decide)
          have hm11_6 : s11.mem = s6.mem := hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7)))
          have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))) hregs7
          let s' := stop - trimBase
          have htb_ge : base ≤ trimBase := by dsimp [cut] at htlo; omega
          have hs'_lo : b1 < s' := by dsimp [s', cut] at *; omega
          have hs'_hi : s' ≤ maxS := by dsimp [s', cut] at *; omega
          have hprof_sd := slideDualProfileCap_of_cleanFP_dualSlide R1 hinv1.hdet trimBase s' b1 pbCap hb1_2 hb1_96 hpb_lo hpb_hi hs'_lo (by omega) (by dsimp [s']; omega)
            (fun j hj => (hinv1.hlov (trimBase + j) (by dsimp [s'] at hj; omega)).trans
              (mul_le_mul_of_nonneg_right hA.halpha_50_37 (bStar_props R1 hinv1.hdet (trimBase + (j + 1)) (by dsimp [s'] at hj; omega)).2.1.le))
            (by simpa only [show trimBase + (s' - b1) = cut by dsimp [s', cut]; omega, show trimBase + s' = stop by dsimp [s']; omega] using (hcl1_1 rfl).1)
            (by
              have hdb := dualCleanFP_raise_left hinv1.hdet (a := stop - min (2 * b1 - 1) (stop - base))
                (a' := trimBase + (s' - min pbCap s')) (stop := cut + 1)
                (by dsimp [s']; omega) (by dsimp [s', cut]; omega) (by dsimp [cut]; omega) (hcl1_1 rfl).2.1
              simpa only [show trimBase + (s' - b1) + 1 = cut + 1 by dsimp [s', cut]; omega] using hdb)
            (fun u hu2 hus => by
              have h := (hcl1_1 rfl).2.2 u hu2 (by dsimp [s'] at hus; omega)
              simpa only [show trimBase + (s' - 1 - u) = stop - 1 - u by dsimp [s']; omega,
                show trimBase + (s' - if u ≤ b1 then 1 else b1) = stop - if u ≤ b1 then 1 else b1 by dsimp [s']; split_ifs <;> omega] using h)
            (by simpa only [show trimBase + (s' - 1) = stop - 1 by dsimp [s']; omega] using hgs_trim)
          obtain ⟨⟨ch, hch_ub, _hch_c1, hch_c, hch_fz⟩, hch_73⟩ :=
            hcert.provide s' (fun u => if u < s' then gsSqR R1 (trimBase + (s' - 1)) / gsSqR R1 (trimBase + (s' - 1 - u)) else 1) hs'_lo hs'_hi
              (fun u hu => by simp only [hu, ↓reduceIte]; exact div_pos (gsSqR_pos R1 hinv1.hdet (by dsimp [s'] at hu; omega)) (gsSqR_pos R1 hinv1.hdet (by dsimp [s'] at hu; omega)))
              hprof_sd
          have hprof_fin : (∃ ch : ChernoffProfile (stop - trimBase) (fun j => gsSqR R1 (trimBase + (stop - trimBase - 1)) / gsSqR R1 (trimBase + (stop - trimBase - 1 - j))),
              ch.nodeUB ≤ nodeCapFinal ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
            (∀ j < stop - trimBase, gsLoBound (stop - trimBase) ≤ gsSqR R1 (trimBase + (stop - trimBase - 1)) / gsSqR R1 (trimBase + (stop - trimBase - 1 - j))) := by
            refine ⟨⟨ChernoffProfile.mk ch.c ch.hc_pos ch.fZ ch.fP ch.hfZ_nn ch.hfP_nn
              (fun r hr => by have := ch.hfZ r hr; simpa [s', hr] using this)
              (fun r hr => by have := ch.hfP r hr; simpa [s', hr] using this)
              ch.nodeUB ch.hnodeUB, hch_ub, hch_c, hch_fz⟩,
              fun j hj => (gsLoBound_le_73 _).trans (by have := hch_73 j hj; simpa [s', hj] using this)⟩
          have hdisj_fin' : StackDisjoint 1 trimBase stop sp frs' := fun sl hsl => by
            rw [hfrs_lt sl hsl]; have hp := hdisj_p sl hsl
            have h1 : ∀ x, (x ≤ base ∨ stop ≤ x ∨ x = stop - 1) → x ≤ trimBase ∨ stop ≤ x ∨ x = stop - 1 := fun x hx => by
              rcases hx with h | h | h; exact Or.inl (le_trans h htb_ge); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
            exact ⟨h1 _ hp.1, h1 _ hp.2.1, h1 _ hp.2.2⟩
          obtain ⟨s12, passed, R2, MU2, D2, r12, hpc12, hx10_12, hregs12, hst12, hstk12, hmem12, _, _, _,
              hlat2, hinv2, hdt2, hsod2, hbD2, hcl2, hpass2, hB12, hD12, hMU12⟩ :=
            run_fp_direct_step dlay p B0 hA R1 MU1 D1 (Or.inr rfl) (by dsimp [cut] at *; omega) (by omega) hstop (by omega)
              (by omega : sp ≤ sp + 1) hdisj_fin' hlat1 hinv1 hprof_fin.1 hprof_fin.2 hpc11 hx1_11
              ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
              ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans (by rw [hx11_9, rdW_of_mem_eq (hm8.trans hm7), h56_6])))
              ((hr11 .x12 (by decide)).trans (by rw [hx12_10, rdW_of_mem_eq (hm9.trans (hm8.trans hm7)), hhdr6.hstop])) hregs11
              (sdStatic_of_mem_eq hst6 hm11_6) (hasSDStack_of_mem_eq hstk6 hm11_6)
              (fun r c hr hc => by rw [getS_of_mem_eq hm11_6]; exact hB6 r c hr hc)
              (fun j hj => by rw [getS_of_mem_eq hm11_6]; exact hD6 j hj)
              (fun i j hi hij => by rw [getS_of_mem_eq hm11_6]; exact hMU6 i j hi hij)
          obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_j_ex (regions := regions) (idx := 2662) (target := lbl_sd_after_final) (by omega) hpc12 dec_2662
            (pc_jal_fwd (idx := 2662) (off := 8) (target := 2664) (by decide) (by omega))
          have hmem_6_13_ds : MemExcept s6 s13 (DirectStepMod dlay) :=
            ((MemExcept.of_mem_eq hm11_6 _).trans hmem12).trans (MemExcept.of_mem_eq hm13 _)
          have hmem_1_13 : MemExcept s1 s13 (SlideRunMod dlay sp) :=
            hmem_1_6_sr.trans (hmem_6_13_ds.mono fun _ => directStepMod_to_slideRunMod dlay)
          have hhdr13 : FrameHdr dlay sp ret 1 base stop b1 cut rep s13 := by
            have hk : ∀ off < 64, rdW s13 (dlay.frameAddr sp + off) = rdW s6 (dlay.frameAddr sp + off) := fun off hoff =>
              hmem_6_13_ds _ (by unfold FPSlideDualLayout.frameAddr; omega)
                (not_directStepMod_ctrl dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)
                  (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; rintro (h|h) <;> omega))
            exact ⟨(hk 0 (by decide)).trans hhdr6.hret, (hk 8 (by decide)).trans hhdr6.hmode,
                   (hk 16 (by decide)).trans hhdr6.hbase, (hk 24 (by decide)).trans hhdr6.hstop,
                   (hk 32 (by decide)).trans hhdr6.hb1, (hk 40 (by decide)).trans hhdr6.hcut, (hk 48 (by decide)).trans hhdr6.hrep⟩
          have hdt_1_13 : DirtyTrack dlay 993 1000 sp frs R1 R2 s1 s13 :=
            dirtyTrack_compose_frame hdisj_p hdt_1_6
              (fun sl hsl => by
                have h1 := (dirtyTrack_of_mem_right (dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm11_6 _) hdt2)
                  (fun _ _ => rdW_of_mem_eq hm13 _)) sl hsl
                rwa [hfrs_lt sl hsl] at h1)
              (fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl (le_trans h htb_ge); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)))
          have hrun_2_13 : GuardedRunsLe regions s2 s13 (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) (cySDTail k maxS maxSwaps BuP BuD nodeCapFinal) := by
            have h1 := (((((((((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo
              r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
              (GuardedRunsLe.of_exact r11)).thenDo r12
            have hstep_le := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nodeCapFinal) hs'_hi
            dsimp only [s'] at hstep_le
            exact (h1.thenDo (GuardedRunsLe.of_exact r13)).mono (by unfold cySDTail; omega) (by unfold cySDTail; omega)
          exact ⟨s13, passed, R2, MU2, D2, hrun_2_13, hpc13, (hr13 .x10).trans hx10_12,
            FPRegs.of_sregs (fun r _ => hr13 r) hregs12, sdStatic_of_mem_eq hst12 hm13,
            hasSDStack_of_mem_eq hstk12 hm13, hhdr13, hmem_1_13, hlat2, hinv2, hdt_1_13,
            fun m hm ho => hsod2 m hm (by rcases ho with h|h; exact Or.inl (le_trans h htb_ge); exact Or.inr h),
            fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl (le_trans h htb_ge); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)),
            fun hp0 => by obtain ⟨rfl, _, h1⟩ := hcl2 hp0; exact ⟨fun h => by omega, fun _ => dualCleanFP_extend_of_trim hinv1.hdet htb_ge (by dsimp [cut] at *; omega) hstop (h1 rfl) htrim_base⟩,
            fun hp1 => (hpass2 hp1).1,
            fun r c hr hc => by rw [getS_of_mem_eq hm13]; exact hB12 r c hr hc,
            fun j hj => by rw [getS_of_mem_eq hm13]; exact hD12 j hj,
            fun i j hi hij => by rw [getS_of_mem_eq hm13]; exact hMU12 i j hi hij⟩
    obtain ⟨sa, passed, R2, MU2, D2, r_tail, hpca, hx10a, hregsa, hsta, hstka, hhdra, hmema, hlat2, hinv2, hdt2, hsod2, hbD2, hcl2, hdrop2, hBa, hDa, hMUa⟩ := htail
    have hmem_s_a : MemExcept s sa (SlideRunMod dlay sp) := hmem1.trans hmema
    have hdt_s_a : DirtyTrack dlay 993 1000 sp frs R R2 s sa := dirtyTrack_compose_frame hdisj_p hdt1 hdt2 hbD2
    have hsod_s_a : ∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9916 10000 R R2 m hm := fun m hm ho =>
      spanOrDropB_compose_le hm (hsod1 m hm ho) (hsod2 m hm ho) (hbD2 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
    have hbD_s_a : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat R2) m ≤ bD (gramMat R) m := fun m hm hc =>
      (hbD2 m hm hc).trans (hbD1 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))))
    cases passed
    · -- Clean (`passed = false`): 2664 taken -> `run_sd_pop`!
      obtain ⟨spop, r_pop_br, hpc_pop, hm_pop, hr_pop_br⟩ := step_beq_ex (regions := regions) (idx := 2664) (target := lbl_sd_pop) (by omega) hpca dec_2664
        (Or.inl ⟨by rw [hx10a, getReg_x0]; rfl, pc_branch_fwd (idx := 2664) (off := 16) (target := 2668) (by decide) (by omega)⟩)
      obtain ⟨sf, r_pop, hpcf, hregsf, hstf, hstkf, hmem_pop⟩ :=
        run_sd_pop dlay hsp hret hfrs_lt hpc_pop (FPRegs.of_sregs (fun r _ => hr_pop_br r) hregsa)
          (sdStatic_of_mem_eq hsta hm_pop) (hasSDStack_of_mem_eq hstka hm_pop) (hhdra.of_mem_eq hm_pop)
      have hmem_a_f : MemExcept sa sf (fun a => a = dlay.db + 192) := (MemExcept.of_mem_eq hm_pop _).trans hmem_pop
      have hdt_s_f : DirtyTrack dlay 993 1000 sp frs R R2 s sf :=
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_a (fun sl _ => by
          have heq := hmem_a_f (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
            (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R2 r hr⟩⟩⟩)
      have hcy_fin : (fuel3 + 1) * cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3 + 1 +
          cySDTail k maxS maxSwaps BuP BuD nodeCapFinal + 1 + 30 ≤ 30 + (rem1' + 1 + 1) * cyOne := by
        have h1 : 1 * cyOne ≤ (rem1' + 1 + 1) * cyOne := Nat.mul_le_mul_right _ (by omega)
        dsimp [cyOne] at h1 ⊢; omega
      exact ⟨sf, R2, MU2, D2, ((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo r_tail).thenDo (GuardedRunsLe.of_exact r_pop_br)).thenDo r_pop).mono hcy_fin hcy_fin,
        hpcf, hregsf, hstf, hstkf, hmem_s_a.trans (hmem_a_f.mono fun _ h => Or.inr (Or.inl h)),
        hlat2, hinv2, hdt_s_f, hsod_s_a, hbD_s_a, fun _ => hcl2 rfl,
        fun hm0 => primalBlockCE_of_pre_le hinv2.hdet (hbD_s_a base (by omega) (Or.inl le_rfl)) (hbD_s_a stop hstop (Or.inr (Or.inl le_rfl)))
          (primalBlockCE_of_clean hinv2.hdet ((hcl2 rfl).1 hm0)),
        fun r c hr hc => (getS_congr fun l hl => hmem_a_f _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
          have he := dlay.enumEnd_eq; have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
            have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
            have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
            have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
            omega
          have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
          simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
            FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega)).trans (hBa r c hr hc),
        fun j hj => (getS_congr fun l hl => hmem_a_f _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
          have he := dlay.enumEnd_eq; have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
          have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
          simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
            FPLayout.muRowBase, FPLayout.rBase]; omega)).trans (hDa j hj),
        fun i j hi hij => (getS_congr fun l hl => hmem_a_f _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (by
          have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hij
          have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
          have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
          simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega)).trans (hMUa i j hi hij)⟩
    · -- Progress (`passed = true`, `rep = 1`): 2664 not taken -> 2665..2667 taken -> jump to `2477` -> apply `ih`!
      obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_beq_ex (regions := regions) (idx := 2664) (target := 2665) (by omega) hpca dec_2664
        (Or.inr ⟨by rw [hx10a, getReg_x0]; decide, rfl⟩)
      obtain ⟨t2, rt2, hpct2, hmt2, hregst2, _, hx6_t2, _⟩ := call_load_fp dlay (idx := 2665) (sp := sp + 1)
        (by omega) (by omega) (by omega) hpct1 dec_2665
        (pc_jal_bwd (idx := 2665) (off := 2094168) (target := 1919) (by decide) (by decide) (by omega) (by omega))
        (FPRegs.of_sregs (fun r _ => hrt1 r) hregsa) ((rdW_of_mem_eq hmt1 _).trans hstka.hsp_w)
      obtain ⟨t3, rt3, hpct3, hmt3, hx7_t3, hrt3⟩ := step_ld_ex (idx := 2666) (addr := dlay.frameAddr sp + 48) (by omega) hpct2 dec_2666
        (by rw [show t2.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) by simpa using hx6_t2,
                show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) hf_48r.1 hf_48r.2.1 hf_48r.2.2 (by decide)
      obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ := step_bne_ex (regions := regions) (idx := 2667) (target := lbl_sd_frame_start) (by omega) hpct3 dec_2667
        (Or.inl ⟨by rw [hx7_t3, rdW_of_mem_eq (hmt2.trans hmt1), hhdra.hrep, hrep1, getReg_x0]; decide,
          pc_branch_bwd (idx := 2667) (off := 7432) (target := 2477) (by decide) (by decide) (by omega) (by omega)⟩)
      have hmt4_a : t4.mem = sa.mem := hmt4.trans (hmt3.trans (hmt2.trans hmt1))
      have hregs_t4 : FPRegs dlay.toFPLayout t4 := FPRegs.of_sregs (fun r hr =>
        (hrt4 r).trans (hrt3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregst2
      have hdrop_tgt : (1000 : Int) * bD (gramMat R2) (if mode = 0 then base + 1 else stop - 1) <
          (993 : Int) * bD (gramMat R) (if mode = 0 then base + 1 else stop - 1) := by
        have h1 := hdrop2 rfl
        have h2 := hbD1 (if mode = 0 then base + 1 else stop - 1) (by split_ifs <;> omega) (Or.inr (Or.inr (Or.inr rfl)))
        linarith
      obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, hcef, hBf, hDf, hMUf⟩ :=
        ih R2 MU2 D2 t4 (fun _ => pow993_step (hpow1 hrep1) hdrop_tgt) (fun h => by omega) hlat2 hinv2 hpct4 hregs_t4
          (sdStatic_of_mem_eq hsta hmt4_a) (hasSDStack_of_mem_eq hstka hmt4_a) (hhdra.of_mem_eq hmt4_a)
          (fun r c hr hc => by rw [getS_of_mem_eq hmt4_a]; exact hBa r c hr hc)
          (fun j hj => by rw [getS_of_mem_eq hmt4_a]; exact hDa j hj)
          (fun i j hi hij => by rw [getS_of_mem_eq hmt4_a]; exact hMUa i j hi hij)
      have hrun_one : GuardedRunsLe regions s t4 cyOne cyOne := by
        have h1 := (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo r_tail).thenDo (GuardedRunsLe.of_exact rt1)).thenDo rt2).thenDo
          (GuardedRunsLe.of_exact rt3)).thenDo (GuardedRunsLe.of_exact rt4)
        exact h1.mono (by dsimp [cyOne]; omega) (by dsimp [cyOne]; omega)
      have hcy_rec : cyOne + (30 + (rem1' + 1) * cyOne) ≤ 30 + (rem1' + 1 + 1) * cyOne := by ring_nf; omega
      have hdt_s_t4 : DirtyTrack dlay 993 1000 sp frs R R2 s t4 :=
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_a (fun _ _ => ⟨fun h => (rdW_of_mem_eq hmt4_a _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hmt4_a _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R2 r hr⟩⟩⟩)
      exact ⟨sf, Rf, MUf, Df, (hrun_one.thenDo rf).mono hcy_rec hcy_rec, hpcf, hregsf, hstf, hstkf,
        (hmem_s_a.trans (MemExcept.of_mem_eq hmt4_a _)).trans hmemf, hlatf, hinvf,
        dirtyTrack_compose_frame hdisj_p hdt_s_t4 hdtf hbDf,
        fun m hm ho => spanOrDropB_compose_le hm (hsod_s_a m hm ho) (hsodf m hm ho) (hbDf m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
        fun m hm hc => (hbDf m hm hc).trans (hbD_s_a m hm hc), hclf,
        fun hm0 => primalBlockCE_of_pre_le hinv2.hdet (hbD_s_a base (by omega) (Or.inl le_rfl)) (hbD_s_a stop hstop (Or.inr (Or.inl le_rfl))) (hcef hm0),
        hBf, hDf, hMUf⟩

/-- Verified Frame Push + Outer Loop (`lbl_sd_cut_ok = 2462..2673`). -/
private theorem run_sd_push_and_frame {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL30 nodeCapLLL37 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL30 nodeCapLLL37)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {sp ret mode base stop b1 pbCap maxS rep cyChild nodeCapP3 nodeCapFinal : Nat}
    {frs : Fin 2 → SDBoundaries} {s : State}
    (hsp : sp < 2) (hmode : mode = 0 ∨ mode = 1) (hrep : rep = 0 ∨ rep = 1)
    (hb1_2 : 2 ≤ b1) (hb1_96 : b1 ≤ 96) (hpb_lo : b1 < pbCap) (hpb_hi : pbCap ≤ 2 * b1 - 1)
    (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ maxS) (hmaxS_le : maxS ≤ 2 * b1)
    (hmaxS_96 : maxS ≤ FP_MAX_Q) (hstop : stop ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hcert : FPSlideDualCertProvider b1 pbCap maxS nodeCapFinal)
    (hp3_prof : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ min (2 * b1 - 1) (stop - base) - (b1 - 1) →
      (∀ j < q, 0 < gsRatio j) → (∀ j < q, ((37 : ℝ) / 50) ^ j ≤ gsRatio j) →
      (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < q, gsLoBound q ≤ gsRatio j))
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hchild : ChildRunner dlay p B0 b1 sp cyChild)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_cut_ok))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 rep)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 b1)
    (hx31 : s.getReg .x31 = BitVec.ofNat 64 (if mode = 0 then base + b1 else stop - b1))
    (hregs : FPRegs dlay.toFPLayout s)
    (hst : SDStatic dlay s)
    (hstk : HasSDStack dlay sp frs s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf
        (cySDFrame k maxS maxSwaps BuP BuD fuel1 fuel3 cyChild nodeCapP3 nodeCapFinal rep - 15)
        (cySDFrame k maxS maxSwaps BuP BuD fuel1 fuel3 cyChild nodeCapP3 nodeCapFinal rep - 15) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay sp frs sf ∧
      MemExcept s sf (SlideRunMod dlay sp) ∧ SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      DirtyTrack dlay 993 1000 sp frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9916 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (rep = 1 → (mode = 0 → PrimalCleanFP 9919 10000 Rf base stop) ∧ (mode = 1 → DualCleanFP 9919 10000 Rf base stop)) ∧
      (mode = 0 → PrimalBlockCE R Rf base stop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  let cut := if mode = 0 then base + b1 else stop - b1
  have hdb_lt := dlay.db_lt_pow64
  have hdb24w := dlay.dbHdr_ok.word (show 24 < 52 by decide)
  have hdb24r := dlay.dbHdr_ok.toRead.word (show 24 < 52 by decide)
  have hf_w : ∀ off, off < 7 → (dlay.frameAddr sp + 8 * off) + 8 ≤ MEMORY_BYTES ∧
      (dlay.frameAddr sp + 8 * off) % 8 = 0 ∧ regions.permits image (dlay.frameAddr sp + 8 * off) 8 true = true := fun off hoff => by
    have h := dlay.dbHdr_ok.word (show 32 + 10 * sp + off < 52 by omega)
    have ha : dlay.db + 8 * (32 + 10 * sp + off) = dlay.frameAddr sp + 8 * off := by unfold FPSlideDualLayout.frameAddr; omega
    rwa [ha] at h
  -- 2462..2476: push frame at `sp`, set `sd_sp := sp + 1`
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, hr1⟩ := call_load_db dlay (idx := 2462) (by omega) hpc dec_2462
    (pc_jal_bwd (idx := 2462) (off := 2094932) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 2463) (addr := dlay.db + 192) (by omega) hpc1 dec_2463
    (by rw [hx5_1, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)]) hdb24r.1 hdb24r.2.1 hdb24r.2.2 (by decide)
  have hx6_2v : s2.getReg .x6 = BitVec.ofNat 64 sp := by rw [hx6_2, rdW_of_mem_eq hm1, hstk.hsp_w]
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_addi_nat_ex (regions := regions) (idx := 2464) (rd := .x7) (off := 1) (by omega) hpc2 dec_2464 hx6_2v (by decide) (by decide) (by decide)
  obtain ⟨s4, r4, hpc4, hsd4_eq, hsd4_ne, hr4⟩ := step_sd_ex (idx := 2465) (addr := dlay.db + 192) (by omega) hpc3 dec_2465
    (by rw [hr3 .x5 (by decide), hr2 .x5 (by decide), hx5_1, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)]) hdb24w.1 hdb24w.2.1 hdb24w.2.2
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_li_nat_ex (regions := regions) (idx := 2466) (rd := .x7) (rd_nat := 80) (by omega) hpc4 dec_2466 (by decide) (by decide) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_mul_nat_ex (idx := 2467) (by omega) hpc5 dec_2467 ((hr5 .x6 (by decide)).trans ((hr4 .x6).trans ((hr3 .x6 (by decide)).trans hx6_2v))) hx7_5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 2468) (by omega) hpc6 dec_2468
    ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1))))) hx6_6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_addi_nat_ex (regions := regions) (idx := 2469) (rd := .x6) (off := 256) (by omega) hpc7 dec_2469 hx6_7 (by decide) (by decide) (by decide)
  have hx6_8v : s8.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by
    rw [hx6_8]; congr 1; unfold FPSlideDualLayout.frameAddr; ring
  have hkeep_reg : ∀ r, r ≠ .x3 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s8.getReg r = s.getReg r := fun r h3 h5 h6 h7 =>
    (hr8 r h6).trans ((hr7 r h6).trans ((hr6 r h6).trans ((hr5 r h7).trans ((hr4 r).trans ((hr3 r h7).trans ((hr2 r h6).trans (hr1 r h3 h5 h6)))))))
  have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x3 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hkeep_reg r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2) hregs
  have hm8_4 : s8.mem = s4.mem := hm8.trans (hm7.trans (hm6.trans hm5))
  -- 2470..2476: store 7 header words at `fp[0..48]`
  obtain ⟨s9, r9, hpc9, hsd9_eq, hsd9_ne, hr9⟩ := step_sd_ex (idx := 2470) (addr := dlay.frameAddr sp + 0) (by omega) hpc8 dec_2470
    (by rw [hx6_8v, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 0 (by decide)).1 (hf_w 0 (by decide)).2.1 (hf_w 0 (by decide)).2.2
  obtain ⟨s10, r10, hpc10, hsd10_eq, hsd10_ne, hr10⟩ := step_sd_ex (idx := 2471) (addr := dlay.frameAddr sp + 8) (by omega) hpc9 dec_2471
    (by rw [hr9 .x6, hx6_8v, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 1 (by decide)).1 (hf_w 1 (by decide)).2.1 (hf_w 1 (by decide)).2.2
  obtain ⟨s11, r11, hpc11, hsd11_eq, hsd11_ne, hr11⟩ := step_sd_ex (idx := 2472) (addr := dlay.frameAddr sp + 16) (by omega) hpc10 dec_2472
    (by rw [hr10 .x6, hr9 .x6, hx6_8v, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 2 (by decide)).1 (hf_w 2 (by decide)).2.1 (hf_w 2 (by decide)).2.2
  obtain ⟨s12, r12, hpc12, hsd12_eq, hsd12_ne, hr12⟩ := step_sd_ex (idx := 2473) (addr := dlay.frameAddr sp + 24) (by omega) hpc11 dec_2473
    (by rw [hr11 .x6, hr10 .x6, hr9 .x6, hx6_8v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 3 (by decide)).1 (hf_w 3 (by decide)).2.1 (hf_w 3 (by decide)).2.2
  obtain ⟨s13, r13, hpc13, hsd13_eq, hsd13_ne, hr13⟩ := step_sd_ex (idx := 2474) (addr := dlay.frameAddr sp + 32) (by omega) hpc12 dec_2474
    (by rw [hr12 .x6, hr11 .x6, hr10 .x6, hr9 .x6, hx6_8v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 4 (by decide)).1 (hf_w 4 (by decide)).2.1 (hf_w 4 (by decide)).2.2
  obtain ⟨s14, r14, hpc14, hsd14_eq, hsd14_ne, hr14⟩ := step_sd_ex (idx := 2475) (addr := dlay.frameAddr sp + 40) (by omega) hpc13 dec_2475
    (by rw [hr13 .x6, hr12 .x6, hr11 .x6, hr10 .x6, hr9 .x6, hx6_8v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 5 (by decide)).1 (hf_w 5 (by decide)).2.1 (hf_w 5 (by decide)).2.2
  obtain ⟨s15, r15, hpc15, hsd15_eq, hsd15_ne, hr15⟩ := step_sd_ex (idx := 2476) (addr := dlay.frameAddr sp + 48) (by omega) hpc14 dec_2476
    (by rw [hr14 .x6, hr13 .x6, hr12 .x6, hr11 .x6, hr10 .x6, hr9 .x6, hx6_8v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 6 (by decide)).1 (hf_w 6 (by decide)).2.1 (hf_w 6 (by decide)).2.2
  have hmem_s_15_tight : MemExcept s s15 (fun a => a = dlay.db + 192 ∨ InRange a (dlay.frameAddr sp) (dlay.frameAddr sp + 56)) := fun a ha hne => by
    have hnot : ∀ off, off ≤ 48 → a ≠ dlay.frameAddr sp + off := fun off ho heq => hne (Or.inr (by rw [heq]; unfold InRange; omega))
    rw [hsd15_ne a ha (hnot 48 (by omega)), hsd14_ne a ha (hnot 40 (by omega)), hsd13_ne a ha (hnot 32 (by omega)),
        hsd12_ne a ha (hnot 24 (by omega)), hsd11_ne a ha (hnot 16 (by omega)), hsd10_ne a ha (hnot 8 (by omega)),
        hsd9_ne a ha (hnot 0 (by omega)), rdW_of_mem_eq hm8_4, hsd4_ne a ha (fun h => hne (Or.inl h)),
        rdW_of_mem_eq (hm3.trans (hm2.trans hm1))]
  have hmem_s_15 : MemExcept s s15 (SlideRunMod dlay sp) :=
    hmem_s_15_tight.mono fun a h => by
      rcases h with rfl | hrg
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange at hrg ⊢; omega⟩)
  have hregs15 : FPRegs dlay.toFPLayout s15 := FPRegs.of_sregs (fun r _ =>
    (hr15 r).trans ((hr14 r).trans ((hr13 r).trans ((hr12 r).trans ((hr11 r).trans ((hr10 r).trans (hr9 r))))))) hregs8
  have hhdr15 : FrameHdr dlay sp ret mode base stop b1 cut rep s15 := by
    have hne : ∀ o1 o2 : Nat, o1 ≠ o2 → dlay.frameAddr sp + o1 ≠ dlay.frameAddr sp + o2 := fun _ _ h => by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 40 (by decide)),
          hsd13_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 32 (by decide)),
          hsd12_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 24 (by decide)),
          hsd11_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 16 (by decide)),
          hsd10_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 8 (by decide)),
          hsd9_eq, hkeep_reg .x1 (by decide) (by decide) (by decide) (by decide), hra]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 40 (by decide)),
          hsd13_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 32 (by decide)),
          hsd12_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 24 (by decide)),
          hsd11_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 16 (by decide)),
          hsd10_eq, hr9 .x10, hkeep_reg .x10 (by decide) (by decide) (by decide) (by decide), hx10]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 16 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 16 40 (by decide)),
          hsd13_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 16 32 (by decide)),
          hsd12_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 16 24 (by decide)),
          hsd11_eq, hr10 .x11, hr9 .x11, hkeep_reg .x11 (by decide) (by decide) (by decide) (by decide), hx11]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 24 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 24 40 (by decide)),
          hsd13_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 24 32 (by decide)),
          hsd12_eq, hr11 .x12, hr10 .x12, hr9 .x12, hkeep_reg .x12 (by decide) (by decide) (by decide) (by decide), hx12]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 32 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 32 40 (by decide)),
          hsd13_eq, hr12 .x30, hr11 .x30, hr10 .x30, hr9 .x30, hkeep_reg .x30 (by decide) (by decide) (by decide) (by decide), hx30]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 40 48 (by decide)),
          hsd14_eq, hr13 .x31, hr12 .x31, hr11 .x31, hr10 .x31, hr9 .x31, hkeep_reg .x31 (by decide) (by decide) (by decide) (by decide), hx31]
    · rw [hsd15_eq, hr14 .x13, hr13 .x13, hr12 .x13, hr11 .x13, hr10 .x13, hr9 .x13, hkeep_reg .x13 (by decide) (by decide) (by decide) (by decide), hx13]
  have hk63 : k < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  let frs' : Fin 2 → SDBoundaries := fun sl =>
    if sl.val = sp then ⟨base, cut, stop, by omega, by dsimp [cut]; split_ifs <;> omega, by omega⟩
    else frs sl
  have hfrs_lt : ∀ sl : Fin 2, sl.val < sp → frs' sl = frs sl := fun sl hsl => by simp [frs', show sl.val ≠ sp by omega]
  have hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, by omega, by dsimp [cut]; split_ifs <;> omega, by omega⟩ := by simp [frs']
  have hstk15 : HasSDStack dlay (sp + 1) frs' s15 := by
    have hsp15 : rdW s15 (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) := by
      have hne : ∀ off, off ≤ 48 → dlay.db + 192 ≠ dlay.frameAddr sp + off := fun _ _ => by unfold FPSlideDualLayout.frameAddr; omega
      rw [hsd15_ne _ (by omega) (hne 48 (by omega)), hsd14_ne _ (by omega) (hne 40 (by omega)),
          hsd13_ne _ (by omega) (hne 32 (by omega)), hsd12_ne _ (by omega) (hne 24 (by omega)),
          hsd11_ne _ (by omega) (hne 16 (by omega)), hsd10_ne _ (by omega) (hne 8 (by omega)),
          hsd9_ne _ (by omega) (hne 0 (by omega)), rdW_of_mem_eq hm8_4, hsd4_eq, hx7_3]
    refine ⟨by omega, hsp15, ?_, ?_, ?_⟩
    · intro sl hsl; by_cases heq : sl.val = sp
      · have hsl_eq : sl = ⟨sp, hsp⟩ := Fin.ext heq; rw [hsl_eq, hfrs_sp]; exact hhdr15.hbase
      · rw [hfrs_lt sl (by omega)]
        exact (hmem_s_15_tight _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold InRange FPSlideDualLayout.frameAddr; omega)).trans (hstk.hbase sl (by omega))
    · intro sl hsl; by_cases heq : sl.val = sp
      · have hsl_eq : sl = ⟨sp, hsp⟩ := Fin.ext heq; rw [hsl_eq, hfrs_sp]; exact hhdr15.hstop
      · rw [hfrs_lt sl (by omega)]
        exact (hmem_s_15_tight _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold InRange FPSlideDualLayout.frameAddr; omega)).trans (hstk.hstop sl (by omega))
    · intro sl hsl; by_cases heq : sl.val = sp
      · have hsl_eq : sl = ⟨sp, hsp⟩ := Fin.ext heq; rw [hsl_eq, hfrs_sp]; exact hhdr15.hcut
      · rw [hfrs_lt sl (by omega)]
        exact (hmem_s_15_tight _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold InRange FPSlideDualLayout.frameAddr; omega)).trans (hstk.hcut sl (by omega))
  have hst15 : SDStatic dlay s15 := sdStatic_of_loopMod hst (hmem_s_15.mono fun _ => slideRunMod_to_sdLoopMod dlay)
  have hlt_db : ∀ a < dlay.db, ¬ (a = dlay.db + 192 ∨ InRange a (dlay.frameAddr sp) (dlay.frameAddr sp + 56)) := fun a hlt h => by
    unfold InRange FPSlideDualLayout.frameAddr at h; rcases h with h | h <;> omega
  let rem1 := if rep = 0 then 0 else fuel1
  obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, hcef, hBf, hDf, hMUf⟩ :=
    run_sd_outer_lp dlay p B0 hA hsp hmode hrep hb1_2 hb1_96 hpb_lo hpb_hi hs_lo hs_hi hmaxS_le hmaxS_96 hstop hret
      hcert hp3_prof hfrs_lt hfrs_sp hdisj_p hchild rem1 R MU D s15
      (fun hr1 => by simp only [rem1, hr1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; exact hA.hfuel1 R MU D hlat hinv _ (by split_ifs <;> omega))
      (fun hr0 => by simp [rem1, hr0]) hlat hinv hpc15 hregs15 hst15 hstk15 hhdr15
      (fun r c hr hc => (getS_congr fun l hl => hmem_s_15_tight _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (hlt_db _ (by
        have he := dlay.enumEnd_eq; have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
          have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
          have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
          have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
          omega
        have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
        simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
          FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega))).trans (hB r c hr hc))
      (fun j hj => (getS_congr fun l hl => hmem_s_15_tight _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (hlt_db _ (by
        have he := dlay.enumEnd_eq; have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
        have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
        simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
          FPLayout.muRowBase, FPLayout.rBase]; omega))).trans (hD j hj))
      (fun i j hi hij => (getS_congr fun l hl => hmem_s_15_tight _ (by have := (dlay.muAddr_ok hi hij).lt_pow64; omega) (hlt_db _ (by
        have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hij
        have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
        have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
        simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega))).trans (hMU i j hi hij))
  have hrun_push : GuardedRunsLe regions s s15 35 35 := by
    have ha := ((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)
    have hb := ((((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
      (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
      (GuardedRunsLe.of_exact r15)
    exact (ha.thenDo hb).mono (by omega) (by omega)
  have hcy_all : 35 + (30 + (rem1 + 1) * (40 + (fuel3 + 1) * cySDPass k maxS maxSwaps BuP BuD cyChild nodeCapP3 +
      cySDTail k maxS maxSwaps BuP BuD nodeCapFinal)) ≤
      cySDFrame k maxS maxSwaps BuP BuD fuel1 fuel3 cyChild nodeCapP3 nodeCapFinal rep - 15 := by
    unfold cySDFrame; dsimp [rem1]; rcases hrep with rfl | rfl <;> simp <;> omega
  have hdt_s_f : DirtyTrack dlay 993 1000 sp frs R Rf s sf :=
    dirtyTrack_of_mem_left (fun sl _ => hmem_s_15_tight _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
      (by unfold InRange FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)) hdtf
  exact ⟨sf, Rf, MUf, Df, (hrun_push.thenDo rf).mono hcy_all hcy_all, hpcf, hregsf, hstf, hstkf,
    hmem_s_15.trans hmemf, hlatf, hinvf, hdt_s_f,
    hsodf, hbDf, hclf, hcef, hBf, hDf, hMUf⟩

-- =====================================================================
-- 5. Level-0, Level-1, Level-2 & Unified `run_fp_slide_run` (`2452..2673`)
-- =====================================================================

/-- Helper for dispatch header `2452..2461` when `31 ≤ stop - base ≤ 96`! -/
private theorem run_sd_dispatch_ge31 {regions : MemoryRegions} {k inL outL mode base stop : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {s : State}
    (hmode : mode = 0 ∨ mode = 1) (hs31 : 31 ≤ stop - base) (hs96 : stop - base ≤ 96) (hstop : stop ≤ k)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hregs : FPRegs dlay.toFPLayout s) :
    let b1 := if stop - base ≤ 60 then 30 else 60
    ∃ s' : State, GuardedRunsLe regions s s' 12 12 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_cut_ok) ∧ s'.mem = s.mem ∧
      FPRegs dlay.toFPLayout s' ∧
      s'.getReg .x30 = BitVec.ofNat 64 b1 ∧
      s'.getReg .x31 = BitVec.ofNat 64 (if mode = 0 then base + b1 else stop - b1) ∧
      (∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) := by
  intro b1
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := step_sub_nat_ex (regions := regions) (idx := 2452) (by omega) hpc dec_2452 hx12 hx11 (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_li_nat_ex (regions := regions) (idx := 2453) (rd := .x29) (rd_nat := 31) (by omega) hpc1 dec_2453 (by decide) (by decide) (by decide)
  have hx28_2 : s2.getReg .x28 = BitVec.ofNat 64 (stop - base) := (hr2 .x28 (by decide)).trans hx28_1
  obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_blt_ex (regions := regions) (idx := 2454) (target := 2455) (by omega) hpc2 dec_2454
    (Or.inr ⟨by rw [hx28_2, hx29_2]; intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)).mp hlt; omega, rfl⟩)
  obtain ⟨s4, r4, hpc4, hm4, hx30_4, hr4⟩ := step_li_nat_ex (regions := regions) (idx := 2455) (rd := .x30) (rd_nat := 30) (by omega) hpc3 dec_2455 (by decide) (by decide) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx29_5, hr5⟩ := step_li_nat_ex (regions := regions) (idx := 2456) (rd := .x29) (rd_nat := 61) (by omega) hpc4 dec_2456 (by decide) (by decide) (by decide)
  have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 (stop - base) := (hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28).trans hx28_2))
  have hb1_step : ∃ s6 : State, GuardedRunsLe regions s5 s6 2 2 ∧
      s6.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_b1_ok) ∧ s6.mem = s5.mem ∧
      s6.getReg .x30 = BitVec.ofNat 64 b1 ∧ (∀ r, r ≠ .x30 → s6.getReg r = s5.getReg r) := by
    by_cases h60 : stop - base ≤ 60
    · obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_blt_ex (regions := regions) (idx := 2457) (target := lbl_sd_b1_ok) (by omega) hpc5 dec_2457
        (Or.inl ⟨by rw [hx28_5, hx29_5]; exact (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)).mpr (by omega),
          pc_branch_fwd (idx := 2457) (off := 8) (target := 2459) (by decide) (by omega)⟩)
      exact ⟨t6, (GuardedRunsLe.of_exact rt6).mono (by omega) (by omega), hpct6, hmt6,
        by rw [hrt6 .x30, hr5 .x30 (by decide), hx30_4, show b1 = 30 by simp [b1, h60]], fun r _ => hrt6 r⟩
    · obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_blt_ex (regions := regions) (idx := 2457) (target := 2458) (by omega) hpc5 dec_2457
        (Or.inr ⟨by rw [hx28_5, hx29_5]; intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)).mp hlt; omega, rfl⟩)
      obtain ⟨t7, rt7, hpct7, hmt7, hx30_7, hrt7⟩ := step_li_nat_ex (regions := regions) (idx := 2458) (rd := .x30) (rd_nat := 60) (by omega) hpct6 dec_2458 (by decide) (by decide) (by decide)
      exact ⟨t7, ((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).mono (by omega) (by omega), hpct7, hmt7.trans hmt6,
        by rw [hx30_7, show b1 = 60 by simp [b1, h60]], fun r hr => (hrt7 r hr).trans (hrt6 r)⟩
  obtain ⟨s6, r_b1, hpc6, hm6_5, hx30_6, hr6⟩ := hb1_step
  have hk6 : ∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → s6.getReg r = s.getReg r := fun r h28 h29 h30 =>
    (hr6 r h30).trans ((hr5 r h29).trans ((hr4 r h30).trans ((hr3 r).trans ((hr2 r h29).trans (hr1 r h28)))))
  obtain ⟨s7, r7, hpc7, hm7, hx31_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 2459) (by omega) hpc6 dec_2459
    ((hk6 .x11 (by decide) (by decide) (by decide)).trans hx11) hx30_6 (by decide)
  have hcut_step : ∃ s9 : State, GuardedRunsLe regions s7 s9 2 2 ∧
      s9.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_cut_ok) ∧ s9.mem = s7.mem ∧
      s9.getReg .x31 = BitVec.ofNat 64 (if mode = 0 then base + b1 else stop - b1) ∧
      (∀ r, r ≠ .x31 → s9.getReg r = s7.getReg r) := by
    rcases hmode with rfl | rfl
    · obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ := step_beq_ex (regions := regions) (idx := 2460) (target := lbl_sd_cut_ok) (by omega) hpc7 dec_2460
        (Or.inl ⟨by rw [hr7 .x10 (by decide), hk6 .x10 (by decide) (by decide) (by decide), hx10, getReg_x0],
          pc_branch_fwd (idx := 2460) (off := 8) (target := 2462) (by decide) (by omega)⟩)
      exact ⟨t8, (GuardedRunsLe.of_exact rt8).mono (by omega) (by omega), hpct8, hmt8, (hrt8 .x31).trans hx31_7, fun r _ => hrt8 r⟩
    · obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ := step_beq_ex (regions := regions) (idx := 2460) (target := 2461) (by omega) hpc7 dec_2460
        (Or.inr ⟨by rw [hr7 .x10 (by decide), hk6 .x10 (by decide) (by decide) (by decide), hx10, getReg_x0]; decide, rfl⟩)
      obtain ⟨t9, rt9, hpct9, hmt9, hx31_9, hrt9⟩ := step_sub_nat_ex (regions := regions) (idx := 2461) (by omega) hpct8 dec_2461
        ((hrt8 .x12).trans ((hr7 .x12 (by decide)).trans ((hk6 .x12 (by decide) (by decide) (by decide)).trans hx12)))
        ((hrt8 .x30).trans ((hr7 .x30 (by decide)).trans hx30_6)) (by dsimp [b1]; split_ifs <;> omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
      exact ⟨t9, ((GuardedRunsLe.of_exact rt8).thenDo (GuardedRunsLe.of_exact rt9)).mono (by omega) (by omega),
        hpct9, hmt9.trans hmt8, hx31_9, fun r hr => (hrt9 r hr).trans (hrt8 r)⟩
  obtain ⟨s9, r_cut, hpc9, hm9_7, hx31_9, hr9⟩ := hcut_step
  have hk9 : ∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s9.getReg r = s.getReg r := fun r h28 h29 h30 h31 =>
    (hr9 r h31).trans ((hr7 r h31).trans (hk6 r h28 h29 h30))
  have hregs9 : FPRegs dlay.toFPLayout s9 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hk9 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2) hregs
  have hrun := (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r_b1).thenDo (GuardedRunsLe.of_exact r7)).thenDo r_cut
  exact ⟨s9, hrun.mono (by omega) (by omega), hpc9,
    hm9_7.trans (hm7.trans (hm6_5.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))),
    hregs9, (hr9 .x30 (by decide)).trans ((hr7 .x30 (by decide)).trans hx30_6), hx31_9, hk9⟩

/-- **Level-0 `run_fp_slide_run_lvl0`** (`2 ≤ stop - base ≤ 30`, `sp ≤ 2`, `rep ∈ {0, 1}`). -/
theorem run_fp_slide_run_lvl0 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL30 nodeCapLLL37 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL30 nodeCapLLL37)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {mode base stop rep ret sp : Nat} {frs : Fin 2 → SDBoundaries} {s : State}
    (hmode : mode = 0 ∨ mode = 1) (hrep : rep = 0 ∨ rep = 1)
    (hq2 : 2 ≤ stop - base) (hq30 : stop - base ≤ 30) (hstop : stop ≤ k)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdisj : StackDisjoint mode base stop sp frs)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 rep)
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay sp frs s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf (cySlideLvl0 k maxSwaps BuP BuD fuel1 nodeCapLLL30)
        (cySlideLvl0 k maxSwaps BuP BuD fuel1 nodeCapLLL30) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay sp frs sf ∧
      MemExcept s sf (SlideRunMod dlay sp) ∧ SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      DirtyTrack dlay 993 1000 sp frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9916 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (rep = 1 → (mode = 0 → PrimalCleanFP 9919 10000 Rf base stop) ∧ (mode = 1 → DualCleanFP 9919 10000 Rf base stop)) ∧
      (mode = 0 → PrimalBlockCE R Rf base stop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := step_sub_nat_ex (regions := regions) (idx := 2452) (by omega) hpc dec_2452 hx12 hx11 (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_li_nat_ex (regions := regions) (idx := 2453) (rd := .x29) (rd_nat := 31) (by omega) hpc1 dec_2453 (by decide) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_blt_ex (regions := regions) (idx := 2454) (target := lbl_fp_direct_run) (by omega) hpc2 dec_2454
    (Or.inl ⟨by rw [hr2 .x28 (by decide), hx28_1, hx29_2]; exact (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)).mpr (by omega),
      pc_branch_bwd (idx := 2454) (off := 8124) (target := 2437) (by decide) (by decide) (by omega) (by omega)⟩)
  have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hk3 : ∀ r, r ≠ .x28 → r ≠ .x29 → s3.getReg r = s.getReg r := fun r h28 h29 => (hr3 r).trans ((hr2 r h29).trans (hr1 r h28))
  have hregs3 : FPRegs dlay.toFPLayout s3 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hk3 r hne.1 hne.2) hregs
  obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, hcef, hBf, hDf, hMUf⟩ :=
    run_fp_direct_run dlay p B0 hA R MU D hmode hrep hq2 hq30 hstop hret le_rfl hdisj hlat hinv hpc3
      ((hk3 .x1 (by decide) (by decide)).trans hra) ((hk3 .x10 (by decide) (by decide)).trans hx10)
      ((hk3 .x11 (by decide) (by decide)).trans hx11) ((hk3 .x12 (by decide) (by decide)).trans hx12)
      ((hk3 .x13 (by decide) (by decide)).trans hx13) hregs3
      (sdStatic_of_mem_eq hst hm3_s) (hasSDStack_of_mem_eq hstk hm3_s)
      (fun r c hr hc => by rw [getS_of_mem_eq hm3_s]; exact hB r c hr hc)
      (fun j hj => by rw [getS_of_mem_eq hm3_s]; exact hD j hj)
      (fun i j hi hij => by rw [getS_of_mem_eq hm3_s]; exact hMU i j hi hij)
  have hcy := cyDirectRun_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (fuel1 := fuel1) (nc := nodeCapLLL30) hq30
  have hrun := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo rf
  exact ⟨sf, Rf, MUf, Df, hrun.mono (by unfold cySlideLvl0; omega) (by unfold cySlideLvl0; omega),
    hpcf, hregsf, hstf, hstkf, ((MemExcept.of_mem_eq hm3_s _).trans hmemf).mono fun _ => directRunMod_to_slideRunMod dlay,
    hlatf, hinvf,
    dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm3_s _) hdtf,
    hsodf, hbDf, hclf, hcef, hBf, hDf, hMUf⟩

/-- **Level-1 `run_fp_slide_run_lvl1`** (`31 ≤ stop - base ≤ 60`, `sp ≤ 1`, `rep ∈ {0, 1}`). -/
theorem run_fp_slide_run_lvl1 {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL30 nodeCapLLL37 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL30 nodeCapLLL37)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {mode base stop rep ret sp : Nat} {frs : Fin 2 → SDBoundaries} {s : State}
    (hsp : sp < 2) (hmode : mode = 0 ∨ mode = 1) (hrep : rep = 0 ∨ rep = 1)
    (hs31 : 31 ≤ stop - base) (hs60 : stop - base ≤ 60) (hstop : stop ≤ k)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdisj : StackDisjoint mode base stop sp frs)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 rep)
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay sp frs s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf (cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL30)
        (cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL30) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay sp frs sf ∧
      MemExcept s sf (SlideRunMod dlay sp) ∧ SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      DirtyTrack dlay 993 1000 sp frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9916 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (rep = 1 → (mode = 0 → PrimalCleanFP 9919 10000 Rf base stop) ∧ (mode = 1 → DualCleanFP 9919 10000 Rf base stop)) ∧
      (mode = 0 → PrimalBlockCE R Rf base stop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx30_1, hx31_1, hk1⟩ :=
    run_sd_dispatch_ge31 dlay hmode hs31 (by omega) hstop hpc hx10 hx11 hx12 hregs
  have hchild0 : ChildRunner dlay p B0 30 sp (cySlideLvl0 k maxSwaps BuP BuD fuel1 nodeCapLLL30) := by
    intro Rc MUc Dc cmode ca cstop cret frs_c s_c hm hq2 hq30 hst_c hret_c hdisj_c hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hBc hDc hMUc
    obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
      run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc hm (Or.inr rfl) hq2 hq30 hst_c hret_c hdisj_c hlat_c hinv_c
        hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hBc hDc hMUc
    exact ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
  obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, hcef, hBf, hDf, hMUf⟩ :=
    run_sd_push_and_frame dlay p B0 hA R MU D (b1 := 30) (pbCap := 59) (maxS := 60)
      (nodeCapP3 := nodeCapLLL30) (nodeCapFinal := nodeCap30) hsp hmode hrep (by decide) (by decide) (by decide) (by decide)
      (by omega) hs60 (by decide) (by decide) hstop hret fpCertProvider30
      (fun q g hq2 hqle hpos hge => hA.hlll_prof30 q g hq2 (by omega) hpos hge)
      hdisj hchild0 hlat hinv hpc1
      ((hk1 .x1 (by decide) (by decide) (by decide) (by decide)).trans hra)
      ((hk1 .x10 (by decide) (by decide) (by decide) (by decide)).trans hx10)
      ((hk1 .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11)
      ((hk1 .x12 (by decide) (by decide) (by decide) (by decide)).trans hx12)
      ((hk1 .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13)
      (by simpa [hs60] using hx30_1) (by simpa [hs60] using hx31_1)
      hregs1 (sdStatic_of_mem_eq hst hm1) (hasSDStack_of_mem_eq hstk hm1)
      (fun r c hr hc => by rw [getS_of_mem_eq hm1]; exact hB r c hr hc)
      (fun j hj => by rw [getS_of_mem_eq hm1]; exact hD j hj)
      (fun i j hi hij => by rw [getS_of_mem_eq hm1]; exact hMU i j hi hij)
  have hcy_le : 12 + (cySDFrame k 60 maxSwaps BuP BuD fuel1 fuel3 (cySlideLvl0 k maxSwaps BuP BuD fuel1 nodeCapLLL30) nodeCapLLL30 nodeCap30 rep - 15) ≤
      cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL30 := by
    unfold cySlideLvl1 cySDFrame
    rcases hrep with rfl | rfl
    · simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
      have h1 : 1 * (40 + (fuel3 + 1) * cySDPass k 60 maxSwaps BuP BuD (cySlideLvl0 k maxSwaps BuP BuD fuel1 nodeCapLLL30) nodeCapLLL30 +
          cySDTail k 60 maxSwaps BuP BuD nodeCap30) ≤
          (fuel1 + 1) * (40 + (fuel3 + 1) * cySDPass k 60 maxSwaps BuP BuD (cySlideLvl0 k maxSwaps BuP BuD fuel1 nodeCapLLL30) nodeCapLLL30 +
            cySDTail k 60 maxSwaps BuP BuD nodeCap30) := Nat.mul_le_mul_right _ (by omega)
      omega
    · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega
  exact ⟨sf, Rf, MUf, Df, (r1.thenDo rf).mono hcy_le hcy_le, hpcf, hregsf, hstf, hstkf,
    (MemExcept.of_mem_eq hm1 _).trans hmemf, hlatf, hinvf,
    dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm1 _) hdtf,
    hsodf, hbDf, hclf, hcef, hBf, hDf, hMUf⟩

/-- **Unified `run_fp_slide_run` (`2452..2673`)** at top level (`sp = 0`, `rep = 0`, `2 ≤ stop - base ≤ 96`)!
- For `stop - base ≤ 30`: runs in `cySlideLvl0` cycles.
- For `31 ≤ stop - base ≤ 60`: runs in `cySlideLvl1` cycles.
- For `61 ≤ stop - base ≤ 96`: runs in `cySlideLvl2` cycles (executing Level-2 `Final` with `nodeCap60` AT MOST ONCE!). -/
theorem run_fp_slide_run {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL30 nodeCapLLL37 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL30 nodeCapLLL37)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {base stop ret : Nat} {frs : Fin 2 → SDBoundaries} {s : State}
    (hq2 : 2 ≤ stop - base) (hq96 : stop - base ≤ 96) (hstop : stop ≤ k)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInv R MU D k FP_P p.alpha)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 0)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 0)
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay 0 frs s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    let cy :=
      if stop - base ≤ 30 then cySlideLvl0 k maxSwaps BuP BuD fuel1 nodeCapLLL30
      else if stop - base ≤ 60 then cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL30
      else cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL30 nodeCapLLL37
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf cy cy ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 0 frs sf ∧
      MemExcept s sf (SlideRunMod dlay 0) ∧ SameRowLat Rf B0 ∧ FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = base + 1) → bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      PrimalBlockCE R Rf base stop ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro cy
  have hdisj0 : StackDisjoint 0 base stop 0 frs := fun _ h => absurd h (Nat.not_lt_zero _)
  by_cases h30 : stop - base ≤ 30
  · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, _, _, hbDf, _, hcef, hBf, hDf, hMUf⟩ :=
      run_fp_slide_run_lvl0 dlay p B0 hA R MU D (Or.inl rfl) (Or.inl rfl) hq2 h30 hstop hret hdisj0
        hlat hinv hpc hra hx10 hx11 hx12 hx13 hregs hst hstk hB hD hMU
    exact ⟨sf, Rf, MUf, Df, by simpa [cy, h30] using rf, hpcf, hregsf, hstf, hstkf,
      hmemf, hlatf, hinvf, hbDf, hcef rfl, hBf, hDf, hMUf⟩
  · by_cases h60 : stop - base ≤ 60
    · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, _, _, hbDf, _, hcef, hBf, hDf, hMUf⟩ :=
        run_fp_slide_run_lvl1 dlay p B0 hA R MU D (by decide) (Or.inl rfl) (Or.inl rfl) (by omega) h60 hstop hret hdisj0
          hlat hinv hpc hra hx10 hx11 hx12 hx13 hregs hst hstk hB hD hMU
      exact ⟨sf, Rf, MUf, Df, by simpa [cy, h30, h60] using rf, hpcf, hregsf, hstf, hstkf,
        hmemf, hlatf, hinvf, hbDf, hcef rfl, hBf, hDf, hMUf⟩
    · -- Level-2 (`61 ≤ stop - base ≤ 96`, `sp = 0`, `rep = 0`, `b1 = 60`, `pbCap = 96`, `fpCertProvider60`)!
      obtain ⟨s1, r1, hpc1, hm1, hregs1, hx30_1, hx31_1, hk1⟩ :=
        run_sd_dispatch_ge31 dlay (Or.inl rfl) (by omega) hq96 hstop hpc hx10 hx11 hx12 hregs
      let cyC := max (cySlideLvl0 k maxSwaps BuP BuD fuel1 nodeCapLLL30)
                     (cySlideLvl1 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL30)
      have hchild1 : ChildRunner dlay p B0 60 0 cyC := by
        intro Rc MUc Dc cmode ca cstop cret frs_c s_c hm hq2c hq60c hst_c hret_c hdisj_c hlat_c hinv_c hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hBc hDc hMUc
        by_cases hc30 : cstop - ca ≤ 30
        · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
            run_fp_slide_run_lvl0 dlay p B0 hA Rc MUc Dc hm (Or.inr rfl) hq2c hc30 hst_c hret_c hdisj_c hlat_c hinv_c
              hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hBc hDc hMUc
          exact ⟨sf, Rf, MUf, Df, rf.mono (le_max_left _ _) (le_max_left _ _), hpcf, hregsf, hstf, hstkf, hmemf,
            hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
        · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, hclf, _, hBf, hDf, hMUf⟩ :=
            run_fp_slide_run_lvl1 dlay p B0 hA Rc MUc Dc (by decide) hm (Or.inr rfl) (by omega) hq60c hst_c hret_c hdisj_c hlat_c hinv_c
              hpc_c hra_c h10 h11 h12 h13 hrg_c hst_s hstk_s hBc hDc hMUc
          exact ⟨sf, Rf, MUf, Df, rf.mono (le_max_right _ _) (le_max_right _ _), hpcf, hregsf, hstf, hstkf, hmemf,
            hlatf, hinvf, hdtf, hsodf, hbDf, (hclf rfl).1, (hclf rfl).2, hBf, hDf, hMUf⟩
      obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, _, _, hbDf, _, hcef, hBf, hDf, hMUf⟩ :=
        run_sd_push_and_frame dlay p B0 hA R MU D (b1 := 60) (pbCap := 96) (maxS := 96)
          (nodeCapP3 := nodeCapLLL37) (nodeCapFinal := nodeCap60) (by decide) (Or.inl rfl) (Or.inl rfl)
          (by decide) (by decide) (by decide) (by decide) (by omega) hq96 (by decide) (by decide) hstop hret fpCertProvider60
          (fun q g hq2p hqle hpos hge => hA.hlll_prof37 q g hq2p (by omega) hpos hge)
          hdisj0 hchild1 hlat hinv hpc1
          ((hk1 .x1 (by decide) (by decide) (by decide) (by decide)).trans hra)
          ((hk1 .x10 (by decide) (by decide) (by decide) (by decide)).trans hx10)
          ((hk1 .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11)
          ((hk1 .x12 (by decide) (by decide) (by decide) (by decide)).trans hx12)
          ((hk1 .x13 (by decide) (by decide) (by decide) (by decide)).trans hx13)
          (by simpa [h60] using hx30_1) (by simpa [h60] using hx31_1)
          hregs1 (sdStatic_of_mem_eq hst hm1) (hasSDStack_of_mem_eq hstk hm1)
          (fun r c hr hc => by rw [getS_of_mem_eq hm1]; exact hB r c hr hc)
          (fun j hj => by rw [getS_of_mem_eq hm1]; exact hD j hj)
          (fun i j hi hij => by rw [getS_of_mem_eq hm1]; exact hMU i j hi hij)
      have hcy_eq : cy = cySlideLvl2 k maxSwaps BuP BuD fuel1 fuel3 nodeCapLLL30 nodeCapLLL37 := by simp [cy, h30, h60]
      have hcy_le : 12 + (cySDFrame k 96 maxSwaps BuP BuD fuel1 fuel3 cyC nodeCapLLL37 nodeCap60 0 - 15) ≤ cy := by
        rw [hcy_eq]; unfold cySlideLvl2 cySDFrame; dsimp only [cyC]; simp only [↓reduceIte]; omega
      exact ⟨sf, Rf, MUf, Df, (r1.thenDo rf).mono hcy_le hcy_le, hpcf, hregsf, hstf, hstkf,
        (MemExcept.of_mem_eq hm1 _).trans hmemf,
        hlatf, hinvf, hbDf, hcef rfl, hBf, hDf, hMUf⟩

end HermiteSVP.Gen
