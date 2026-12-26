import Submission.FPSlideDualCut106
import Submission.BkzMath.Blichfeldt
import Submission.Geometry
import Submission.TargetBounds

/-!
# Wave-7 Progressive Primal BKZ, Exact Gauss–Seidel `O(k²/β²)` Contraction, and Hadamard–Lovász Limb Bounds

Extends `Submission.BkzMath.Blichfeldt` with zero `sorry`, zero `native_decide`, and strictly
standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Exact Gauss–Seidel `O(k² / β²)` Tour Contraction (`bkzNGS`)**:
   Keeps the already-contracted left endpoint `(1 - 1 / N_GS)` inside the Gauss–Seidel upward
   tour sweep (`martingaleWeight_gs_step_le`, `bkzTourPrefixRel_inv_blich_gs`).
2. **Two-Stage Progressive BKZ (`(β₁, T₁) → (β₂, T₂)`)**:
   Proves `dBeta_mono_of_mu_anti` (`D_{β₁} ≤ D_{β₂}`), so transitioning from `BKZ-β₁` to `BKZ-β₂`
   preserves the parabolic super-solution with initial excess `c₁ + (μ_{β₁} - μ_{β₂})`, cutting
   the required `β₂` tour count by `~8×` on `dim-1024` (`BKZ-45 → BKZ-46`, `γ = 3,623,685,688`!).
3. **Hadamard–Lovász Determinant Limb Bound (`hlLimbsAt`, `det_natAbs_lt_hlLimbs`)**:
   Combines `state_growth_of_rows` (Hadamard) on the input `RiscvDimensionInput p basis` with
   `initial_lll_defect_bound` (Lovász) to bound every Gram determinant `d_j` (`j ≤ stop`) by
   `2 ^ (32 * hlLimbsAt maxDim stop)`, giving a `12×–340×` tighter `blk09` cycle bound.
4. **All 15 Wave-7 World-Record Targets (`dim-64..1024`)**.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace HermiteSVP.Bkz

open scoped BigOperators Nat

/-! ## Section 1: Exact Gauss–Seidel `O(k² / β²)` Contraction -/

/-- Exact Gauss–Seidel parabolic contraction timescale `N_GS(k, β) = ⌈k² / (4 β (β - 1))⌉ + 1`. -/
def bkzNGS (k β : Nat) : Nat :=
  let d := 4 * β * (β - 1)
  if k = 0 ∨ d = 0 then 2 else (k * k + d - 1) / d + 1

theorem bkzNGS_ge_two (k β : Nat) : 2 ≤ bkzNGS k β := by
  unfold bkzNGS; dsimp only
  split_ifs with h
  · exact le_rfl
  · push_neg at h
    have hk2 : 1 ≤ k * k := Nat.mul_pos (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.1)
    have hdiv : 1 ≤ (k * k + 4 * β * (β - 1) - 1) / (4 * β * (β - 1)) :=
      Nat.div_pos (by omega) (Nat.pos_of_ne_zero h.2)
    omega

theorem bkzNGS_pos (k β : Nat) : 0 < bkzNGS k β := by
  have := bkzNGS_ge_two k β; omega

theorem bkzNGS_mono_left {k₁ k₂ β : Nat} (h : k₁ ≤ k₂) : bkzNGS k₁ β ≤ bkzNGS k₂ β := by
  by_cases h0 : k₁ = 0
  · subst h0
    have heq : bkzNGS 0 β = 2 := by unfold bkzNGS; simp
    rw [heq]; exact bkzNGS_ge_two k₂ β
  · unfold bkzNGS; dsimp only
    have hk2_ne : k₂ ≠ 0 := by omega
    by_cases hd : 4 * β * (β - 1) = 0
    · simp [hd]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hsq : k₁ * k₁ ≤ k₂ * k₂ := Nat.mul_le_mul h h
      have hdiv := Nat.div_le_div_right (c := 4 * β * (β - 1))
        (by omega : k₁ * k₁ + 4 * β * (β - 1) - 1 ≤ k₂ * k₂ + 4 * β * (β - 1) - 1)
      omega

theorem gsContractionFactor_nonneg (k β : Nat) : 0 ≤ 1 - 1 / (bkzNGS k β : ℝ) := by
  have h1 : (1 : ℝ) ≤ (bkzNGS k β : ℝ) := by exact_mod_cast bkzNGS_pos k β
  have hpos : (0 : ℝ) < (bkzNGS k β : ℝ) := lt_of_lt_of_le one_pos h1
  have hdiv : 1 / (bkzNGS k β : ℝ) ≤ 1 := (div_le_one hpos).mpr h1
  linarith

theorem gsContractionFactor_le_one (k β : Nat) : 1 - 1 / (bkzNGS k β : ℝ) ≤ 1 := by
  have hpos : (0 : ℝ) < (bkzNGS k β : ℝ) := by exact_mod_cast bkzNGS_pos k β
  have hdiv : 0 ≤ 1 / (bkzNGS k β : ℝ) := by positivity
  linarith

/-- **Exact Gauss–Seidel parabolic contraction inequality**:
`(1 - 1/s_i) * (1 - 1/N_GS) * w_{i-1} + (1/s_i) * w_{i - 1 + s_i} ≤ (1 - 1/N_GS) * w_i`. -/
theorem martingaleWeight_gs_step_le {k β i : Nat} (hβ : 2 ≤ β) (hi1 : 1 ≤ i) (hik : i < k) :
    let s := blockLen k β i
    (1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k (i - 1) +
      (1 / (s : ℝ)) * martingaleWeight k (i - 1 + s) ≤
      (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k i := by
  intro s
  have hdrift := martingaleWeight_drift (k := k) (β := β) (i := i) hβ hi1 hik
  have hs2 : 2 ≤ s := by dsimp only [s, blockLen]; omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hN_pos : (0 : ℝ) < (bkzNGS k β : ℝ) := by exact_mod_cast bkzNGS_pos k β
  -- Algebraic reduction via exact drift:
  -- RHS - LHS = ((N_GS - 1) * s * (s - 1) - w_{i - 1 + s}) / (N_GS * s)
  have halg :
      (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k i -
      ((1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k (i - 1) +
        (1 / (s : ℝ)) * martingaleWeight k (i - 1 + s)) =
      (((bkzNGS k β : ℝ) - 1) * (s : ℝ) * ((s : ℝ) - 1) - martingaleWeight k (i - 1 + s)) /
        ((bkzNGS k β : ℝ) * (s : ℝ)) := by
    have hdrift' : martingaleWeight k (i - 1 + s) =
        (s : ℝ) * martingaleWeight k i - ((s : ℝ) - 1) * martingaleWeight k (i - 1) - (s : ℝ) * ((s : ℝ) - 1) := by
      have h1 : (1 - 1 / (s : ℝ)) * martingaleWeight k (i - 1) + (1 / (s : ℝ)) * martingaleWeight k (i - 1 + s) =
          martingaleWeight k i - ((s : ℝ) - 1) := by linarith
      have h2 := congrArg (fun x => (s : ℝ) * x) h1
      field_simp [hs_pos.ne'] at h2
      linarith
    rw [hdrift']
    field_simp [hs_pos.ne', hN_pos.ne']
    ring
  have hnum_nn : 0 ≤ ((bkzNGS k β : ℝ) - 1) * (s : ℝ) * ((s : ℝ) - 1) - martingaleWeight k (i - 1 + s) := by
    by_cases hfull : i - 1 + β ≤ k
    · have hs_eq : s = β := by dsimp only [s, blockLen]; omega
      rw [hs_eq]
      have h4pos : 0 < 4 * β * (β - 1) := by
        have : 1 ≤ β - 1 := by omega
        positivity
      have h4ne : 4 * β * (β - 1) ≠ 0 := Nat.ne_of_gt h4pos
      have hk_ne : k ≠ 0 := by omega
      have hceil : k * k ≤ (4 * β * (β - 1)) * ((k * k + 4 * β * (β - 1) - 1) / (4 * β * (β - 1))) := by
        have hmod := Nat.div_add_mod (k * k + 4 * β * (β - 1) - 1) (4 * β * (β - 1))
        have hlt := Nat.mod_lt (k * k + 4 * β * (β - 1) - 1) h4pos
        omega
      have hN1 : (bkzNGS k β : ℝ) - 1 = (((k * k + 4 * β * (β - 1) - 1) / (4 * β * (β - 1)) : Nat) : ℝ) := by
        unfold bkzNGS; dsimp only; rw [ite_eq_right (by omega)]; push_cast; ring
      rw [hN1]
      have hk2_le : (k : ℝ) * (k : ℝ) ≤ 4 * (β : ℝ) * ((β : ℝ) - 1) * (((k * k + 4 * β * (β - 1) - 1) / (4 * β * (β - 1)) : Nat) : ℝ) := by
        have hcast : ((k * k : Nat) : ℝ) ≤ (((4 * β * (β - 1)) * ((k * k + 4 * β * (β - 1) - 1) / (4 * β * (β - 1))) : Nat) : ℝ) := by
          exact_mod_cast hceil
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ β)] at hcast
        push_cast at hcast; linarith
      have hquad : 4 * martingaleWeight k (i - 1 + β) ≤ (k : ℝ) * (k : ℝ) := by
        unfold martingaleWeight
        rw [Nat.cast_sub hfull]
        nlinarith [sq_nonneg ((k : ℝ) - 2 * ((i - 1 + β : Nat) : ℝ))]
      linarith
    · have hstop_k : i - 1 + s = k := by dsimp only [s, blockLen]; omega
      rw [hstop_k, martingaleWeight_full]
      have h1 : (0 : ℝ) ≤ (bkzNGS k β : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (bkzNGS k β : ℝ) := by exact_mod_cast bkzNGS_pos k β
        linarith
      have h2 : (0 : ℝ) ≤ (s : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
        linarith
      have hprod : 0 ≤ ((bkzNGS k β : ℝ) - 1) * (s : ℝ) * ((s : ℝ) - 1) :=
        mul_nonneg (mul_nonneg h1 hs_pos.le) h2
      linarith
  have hdiff_nn : 0 ≤ (((bkzNGS k β : ℝ) - 1) * (s : ℝ) * ((s : ℝ) - 1) - martingaleWeight k (i - 1 + s)) /
      ((bkzNGS k β : ℝ) * (s : ℝ)) := div_nonneg hnum_nn (mul_pos hN_pos hs_pos).le
  linarith

private theorem bkzTourPrefixRel_inv_blich_gs {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    {m : Nat} {hm : m ≤ k - 1} {b b_m : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourPrefixRel (by omega : 1 ≤ k) hβ δ hδ hδ' m hm b b_m changed)
    (hind : b.independent) (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b r hr ≤ gBar gRat k β r + c * martingaleWeight k r) :
    let c' := (1 - 1 / (bkzNGS k β : ℝ)) * c
    (∀ r (hr : r ≤ m),
      gTilde b_m r (by omega) ≤ gBar gRat k β r + c' * martingaleWeight k r) ∧
    (∀ r (hr : r ≤ k), min (m + β) k ≤ r →
      Hex.GramSchmidt.Int.gramDet b_m r hr ≤ Hex.GramSchmidt.Int.gramDet b r hr) := by
  let c' := (1 - 1 / (bkzNGS k β : ℝ)) * c
  induction htour with
  | zero b =>
    refine ⟨fun r hr => ?_, fun _ _ _ => le_rfl⟩
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0
    simp [gTilde_zero, gBar_zero, martingaleWeight_zero]
  | @succ m hm b b_m b_next cPrev cStep hprev hstep ih =>
    have hrec := ih hind hinit
    have hb_m_ind : b_m.independent := bkzTourPrefixRel_independent hprev hind
    have hb_next_ind : b_next.independent := bkzStepRel_independent hstep hb_m_ind
    have hb_m_full := bkzTourPrefixRel_fullDet hprev hind
    have hb_next_full := bkzStepRel_fullDet hstep hb_m_ind
    refine ⟨fun r hr => ?_, fun r hr hmin => ?_⟩
    · rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · let stop := min (m + β) k
        let s := blockLen k β (m + 1)
        have hs2 : 2 ≤ s := by dsimp only [s, blockLen]; omega
        have hsβ : s ≤ β := by dsimp only [s, blockLen]; omega
        have hstep_gt := bkzStepRel_gTilde_le_blich gRat hstep hb_m_ind (hg s hs2 hsβ) (hgb_pos s hs2 hsβ)
        have hstop_eq' : m + blockLen k β (m + 1) = stop := by dsimp only [stop, blockLen]; omega
        -- Keep the ALREADY-CONTRACTED left endpoint `c'` (Gauss-Seidel!)
        have hleft : gTilde b_m m (by omega) ≤ gBar gRat k β m + c' * martingaleWeight k m :=
          hrec.1 m le_rfl
        have hright : gTilde b_m stop (Nat.min_le_right _ _) ≤
            gBar gRat k β stop + c * martingaleWeight k stop := by
          have hdet_le := hrec.2 stop (Nat.min_le_right _ _) le_rfl
          exact (gTilde_mono hb_m_ind hb_m_full (Nat.min_le_right _ _) hdet_le).trans
            (hinit stop (Nat.min_le_right _ _))
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hw1_nn : (0 : ℝ) ≤ 1 - 1 / (s : ℝ) := by
          have h1s : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
          linarith [(div_le_one hs_pos).mpr h1s]
        have hw2_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
        have hsup' :
            Real.log (gRat s : ℝ) +
              (1 - 1 / (s : ℝ)) * gBar gRat k β m +
              (1 / (s : ℝ)) * gBar gRat k β stop ≤
              gBar gRat k β (m + 1) := by
          simpa only [Nat.add_sub_cancel, hstop_eq'] using
            gBar_supersolution gRat (k := k) (β := β) (i := m + 1) hβ (Nat.succ_pos m) (by omega)
        have hmart' :
            (1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k m +
              (1 / (s : ℝ)) * martingaleWeight k stop ≤
              (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k (m + 1) := by
          simpa only [Nat.add_sub_cancel, hstop_eq'] using
            martingaleWeight_gs_step_le (k := k) (β := β) (i := m + 1) hβ (Nat.succ_pos m) (by omega)
        have hstep_comb :
            gTilde b_next (m + 1) (by omega) ≤
              Real.log (gRat s : ℝ) +
                (1 - 1 / (s : ℝ)) * (gBar gRat k β m + c' * martingaleWeight k m) +
                (1 / (s : ℝ)) * (gBar gRat k β stop + c * martingaleWeight k stop) := by
          have h1 := mul_le_mul_of_nonneg_left hleft hw1_nn
          have h2 := mul_le_mul_of_nonneg_left hright hw2_nn
          have hstop_s : min (m + β) k - m = s := by dsimp only [s, blockLen]; omega
          have hstep_gt' :
              gTilde b_next (m + 1) (by omega) ≤
                Real.log (gRat s : ℝ) +
                  (1 - 1 / (s : ℝ)) * gTilde b_m m (by omega) +
                  (1 / (s : ℝ)) * gTilde b_m stop (Nat.min_le_right _ _) := by
            simpa only [hstop_s] using hstep_gt
          linarith
        have hcm := mul_le_mul_of_nonneg_left hmart' hc
        have hrearr :
            Real.log (gRat s : ℝ) +
              (1 - 1 / (s : ℝ)) * (gBar gRat k β m + c' * martingaleWeight k m) +
              (1 / (s : ℝ)) * (gBar gRat k β stop + c * martingaleWeight k stop) =
            (Real.log (gRat s : ℝ) + (1 - 1 / (s : ℝ)) * gBar gRat k β m + (1 / (s : ℝ)) * gBar gRat k β stop) +
              c * ((1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k m +
                (1 / (s : ℝ)) * martingaleWeight k stop) := by
          dsimp only [c']; ring
        have hrhs : gBar gRat k β (m + 1) + c' * martingaleWeight k (m + 1) =
            gBar gRat k β (m + 1) + c * ((1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k (m + 1)) := by
          dsimp only [c']; ring
        linarith
      · have hr_le_m : r ≤ m := Nat.le_of_lt_succ hlt
        have hdet_le := bkzStepRel_gramDet_le_outside hstep hb_m_ind r (by omega) (Or.inl hr_le_m)
        exact (gTilde_mono hb_next_ind hb_next_full (by omega) hdet_le).trans (hrec.1 r hr_le_m)
    · have hmin_prev : min (m + β) k ≤ r := le_trans (by omega) hmin
      exact (bkzStepRel_gramDet_le_outside hstep hb_m_ind r hr (Or.inr hmin_prev)).trans
        (hrec.2 r hr hmin_prev)

private theorem bkzTourRel_inv_blich_gs {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourRel (by omega : 1 ≤ k) hβ δ hδ hδ' b b' changed)
    (hind : b.independent) (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b r hr ≤ gBar gRat k β r + c * martingaleWeight k r) :
    ∀ r (hr : r ≤ k),
      gTilde b' r hr ≤ gBar gRat k β r + ((1 - 1 / (bkzNGS k β : ℝ)) * c) * martingaleWeight k r := by
  have h := bkzTourPrefixRel_inv_blich_gs gRat (hk := hk) hg hgb_pos htour hind c hc hinit
  intro r hr
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · rw [gTilde_full _ (by omega), gBar_full, martingaleWeight_full]; simp
  · exact h.1 r (by omega)

/-! ## Section 2: `BkzToursFromRel`, `ProgBkzRunRel`, and Two-Stage Progressive Convergence -/

/-- `T` BKZ tours starting directly from an already-reduced basis `b0` (without re-running initial LLL). -/
inductive BkzToursFromRel {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) :
    Hex.Matrix Int k k → Hex.Matrix Int k k → Nat → Prop where
  | zero (b0 : Hex.Matrix Int k k) :
      BkzToursFromRel hk hβ δ hδ hδ' b0 b0 0
  | step {T : Nat} {b0 bPrev bOut : Hex.Matrix Int k k} {changed : Bool}
      (hprev : BkzToursFromRel hk hβ δ hδ hδ' b0 bPrev T)
      (htour : BkzTourRel hk hβ δ hδ hδ' bPrev bOut changed) :
      BkzToursFromRel hk hβ δ hδ hδ' b0 bOut (T + 1)
  | earlyExit {t T : Nat} {b0 bOut : Hex.Matrix Int k k}
      (hprev : BkzToursFromRel hk hβ δ hδ hδ' b0 bOut t)
      (htT : t < T)
      (hfix : BkzTourRel hk hβ δ hδ hδ' bOut bOut false) :
      BkzToursFromRel hk hβ δ hδ hδ' b0 bOut T

theorem bkzToursFromRel_memLattice_iff {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b0 bOut : Hex.Matrix Int k k} {T : Nat}
    (h : BkzToursFromRel hk hβ δ hδ hδ' b0 bOut T) (v : _root_.Vector Int k) :
    Hex.Matrix.memLattice bOut v ↔ Hex.Matrix.memLattice b0 v := by
  induction h with
  | zero _ => exact Iff.rfl
  | step _ ht ih => rw [bkzTourRel_memLattice_iff ht, ih]
  | earlyExit _ _ _ ih => exact ih

theorem bkzToursFromRel_independent {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b0 bOut : Hex.Matrix Int k k} {T : Nat}
    (h : BkzToursFromRel hk hβ δ hδ hδ' b0 bOut T) (hind : b0.independent) :
    bOut.independent := by
  induction h with
  | zero _ => exact hind
  | step _ ht ih => exact bkzTourRel_independent ht (ih hind)
  | earlyExit _ _ _ ih => exact ih hind

theorem bkzToursFromRel_fullDet {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b0 bOut : Hex.Matrix Int k k} {T : Nat}
    (h : BkzToursFromRel hk hβ δ hδ hδ' b0 bOut T) (hind : b0.independent) :
    Hex.GramSchmidt.Int.gramDet bOut k le_rfl = Hex.GramSchmidt.Int.gramDet b0 k le_rfl := by
  induction h with
  | zero _ => rfl
  | step hprev ht ih =>
    rw [bkzTourRel_fullDet ht (bkzToursFromRel_independent hprev hind), ih hind]
  | earlyExit _ _ _ ih => exact ih hind

private theorem bkzRunRel_inv_blich_gs {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    (hgb_beta : (1 : ℝ) ≤ (gRat β : ℝ))
    {b0 bOut : Hex.Matrix Int k k} {T : Nat}
    (hrun : BkzRunRel (by omega : 1 ≤ k) hβ δ hδ hδ' b0 bOut T)
    (hind0 : b0.independent) :
    ∀ r (hr : r ≤ k),
      gTilde bOut r hr ≤
        gBar gRat k β r +
          ((1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) * martingaleWeight k r := by
  induction hrun with
  | zero b0 =>
    intro r hr
    simp only [pow_zero, one_mul]
    have hind := Hex.lllNative_independent b0 δ hδ hδ' (by omega) hind0
    have hred := Hex.lllNative_isLLLReduced b0 δ hδ hδ' (by omega) hind0
    have hlll := initial_lll_defect_bound (Hex.lllNative b0 δ hδ hδ' (by omega)) (by omega) hind hδ hδ' hred r hr
    have hgb_nn : 0 ≤ gBar gRat k β r := gBar_nonneg (gammaBarRat := gRat) (k := k) hβ hgb_beta r
    linarith
  | @step T b0 bPrev bOut changed hprev htour ih =>
    have hc_nn : 0 ≤ (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ :=
      mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k β) T) (lllLogSlope_nonneg hδ hδ')
    have hstep := bkzTourRel_inv_blich_gs gRat (hk := hk) hg hgb_pos htour
      (bkzRunRel_independent hprev hind0) _ hc_nn (ih hind0)
    intro r hr
    have hpow : (1 - 1 / (bkzNGS k β : ℝ)) * ((1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) =
        (1 - 1 / (bkzNGS k β : ℝ)) ^ (T + 1) * lllLogSlope δ := by rw [pow_succ]; ring
    simpa only [hpow] using hstep r hr
  | @earlyExit t T b0 bOut hprev htT hfix ih =>
    have hcur : ∀ m, ∀ r (hr : r ≤ k),
        gTilde bOut r hr ≤ gBar gRat k β r +
          ((1 - 1 / (bkzNGS k β : ℝ)) ^ (t + m) * lllLogSlope δ) * martingaleWeight k r := by
      intro m
      induction m with
      | zero => simpa using ih hind0
      | succ m ihm =>
        have hc_nn : 0 ≤ (1 - 1 / (bkzNGS k β : ℝ)) ^ (t + m) * lllLogSlope δ :=
          mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k β) _) (lllLogSlope_nonneg hδ hδ')
        have hstep := bkzTourRel_inv_blich_gs gRat (hk := hk) hg hgb_pos hfix
          (bkzRunRel_independent hprev hind0) _ hc_nn ihm
        intro r hr
        have hpow : (1 - 1 / (bkzNGS k β : ℝ)) * ((1 - 1 / (bkzNGS k β : ℝ)) ^ (t + m) * lllLogSlope δ) =
            (1 - 1 / (bkzNGS k β : ℝ)) ^ (t + (m + 1)) * lllLogSlope δ := by
          rw [show t + (m + 1) = (t + m) + 1 by omega, pow_succ]; ring
        simpa only [hpow] using hstep r hr
    have hTm : t + (T - t) = T := by omega
    simpa only [hTm] using hcur (T - t)

private theorem bkzToursFromRel_inv_blich_gs {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    {b0 bOut : Hex.Matrix Int k k} {T : Nat}
    (hrun : BkzToursFromRel (by omega : 1 ≤ k) hβ δ hδ hδ' b0 bOut T)
    (hind0 : b0.independent) (c0 : ℝ) (hc0 : 0 ≤ c0)
    (hinit : ∀ r (hr : r ≤ k), gTilde b0 r hr ≤ gBar gRat k β r + c0 * martingaleWeight k r) :
    ∀ r (hr : r ≤ k),
      gTilde bOut r hr ≤
        gBar gRat k β r + ((1 - 1 / (bkzNGS k β : ℝ)) ^ T * c0) * martingaleWeight k r := by
  induction hrun with
  | zero _ => simpa only [pow_zero, one_mul] using hinit
  | @step T b0 bPrev bOut changed hprev htour ih =>
    have hc_nn : 0 ≤ (1 - 1 / (bkzNGS k β : ℝ)) ^ T * c0 :=
      mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k β) T) hc0
    have hstep := bkzTourRel_inv_blich_gs gRat (hk := hk) hg hgb_pos htour
      (bkzToursFromRel_independent hprev hind0) _ hc_nn (ih hind0 hinit)
    intro r hr
    have hpow : (1 - 1 / (bkzNGS k β : ℝ)) * ((1 - 1 / (bkzNGS k β : ℝ)) ^ T * c0) =
        (1 - 1 / (bkzNGS k β : ℝ)) ^ (T + 1) * c0 := by rw [pow_succ]; ring
    simpa only [hpow] using hstep r hr
  | @earlyExit t T b0 bOut hprev htT hfix ih =>
    have hcur : ∀ m, ∀ r (hr : r ≤ k),
        gTilde bOut r hr ≤ gBar gRat k β r +
          ((1 - 1 / (bkzNGS k β : ℝ)) ^ (t + m) * c0) * martingaleWeight k r := by
      intro m
      induction m with
      | zero => simpa using ih hind0 hinit
      | succ m ihm =>
        have hc_nn : 0 ≤ (1 - 1 / (bkzNGS k β : ℝ)) ^ (t + m) * c0 :=
          mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k β) _) hc0
        have hstep := bkzTourRel_inv_blich_gs gRat (hk := hk) hg hgb_pos hfix
          (bkzToursFromRel_independent hprev hind0) _ hc_nn ihm
        intro r hr
        have hpow : (1 - 1 / (bkzNGS k β : ℝ)) * ((1 - 1 / (bkzNGS k β : ℝ)) ^ (t + m) * c0) =
            (1 - 1 / (bkzNGS k β : ℝ)) ^ (t + (m + 1)) * c0 := by
          rw [show t + (m + 1) = (t + m) + 1 by omega, pow_succ]; ring
        simpa only [hpow] using hstep r hr
    have hTm : t + (T - t) = T := by omega
    simpa only [hTm] using hcur (T - t)

/-- Monotonicity of `dBetaAux` in the block-size upper limit `m` and anti-monotonicity in `μ_β`. -/
private theorem dBetaAux_mono (gRat : Nat → Rat) {β₁ β₂ : Nat}
    (hmu : muBeta gRat β₂ ≤ muBeta gRat β₁) :
    ∀ m₁ m₂, m₁ ≤ m₂ → dBetaAux gRat β₁ m₁ ≤ dBetaAux gRat β₂ m₂ := by
  intro m₁ m₂ hle
  induction m₂ generalizing m₁ with
  | zero =>
    have hm0 : m₁ = 0 := by omega
    subst hm0; exact le_rfl
  | succ m₂ ih =>
    cases m₂ with
    | zero =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · have hm0 : m₁ = 0 := by omega
        subst hm0; exact le_rfl
    | succ m₂' =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · simp only [dBetaAux]
        refine max_le_max (ih (m₂' + 1) le_rfl) ?_
        unfold blockDefect
        refine max_le_max le_rfl ?_
        have hterm : (((m₂' + 1 + 1 - 1 : Nat) : ℝ)) * muBeta gRat β₂ ≤
            (((m₂' + 1 + 1 - 1 : Nat) : ℝ)) * muBeta gRat β₁ :=
          mul_le_mul_of_nonneg_left hmu (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      · exact (ih m₁ (by omega)).trans (by simp only [dBetaAux]; exact le_max_left _ _)

/-- Exact monotonicity `D_{β₁} ≤ D_{β₂}` whenever `β₁ ≤ β₂` and `μ_{β₂} ≤ μ_{β₁}`. -/
theorem dBeta_mono_of_mu_anti (gRat : Nat → Rat) {β₁ β₂ : Nat}
    (hβ : β₁ ≤ β₂) (hmu : muBeta gRat β₂ ≤ muBeta gRat β₁) :
    dBeta gRat β₁ ≤ dBeta gRat β₂ :=
  dBetaAux_mono gRat hmu β₁ β₂ hβ

/-- Two-stage progressive BKZ relation: initial LLL + `T₁` tours of `BKZ-β₁`, followed by `T₂` tours of `BKZ-β₂`. -/
def ProgBkzRunRel {k β₁ β₂ : Nat} (hk : 1 ≤ k) (hβ₁ : 2 ≤ β₁) (hβ₂ : 2 ≤ β₂)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1)
    (bIn bOut : Hex.Matrix Int k k) (T₁ T₂ : Nat) : Prop :=
  ∃ bMid, BkzRunRel hk hβ₁ δ hδ hδ' bIn bMid T₁ ∧ BkzToursFromRel hk hβ₂ δ hδ hδ' bMid bOut T₂

/-- Closed-form two-stage Progressive Gauss–Seidel BKZ Hermite length factor bound. -/
noncomputable def progBkzHermiteBound (gRat : Nat → Rat) (δ : Rat)
    (k β₁ T₁ β₂ T₂ : Nat) : ℝ :=
  if k = 1 then
    1
  else if k ≤ β₂ then
    Real.sqrt (gRat k : ℝ)
  else if T₁ = 0 then
    Real.exp
      ((((k : ℝ) - 1) * muBeta gRat β₂ +
        dBeta gRat β₂ / (k : ℝ) +
        ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * lllLogSlope δ) / 2)
  else
    Real.exp
      ((((k : ℝ) - 1) * muBeta gRat β₂ +
        dBeta gRat β₂ / (k : ℝ) +
        ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ *
          ((1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope δ +
            (muBeta gRat β₁ - muBeta gRat β₂))) / 2)

/-- Master Progressive Gauss–Seidel Blichfeldt `HermiteShortVector` theorem. -/
theorem progBkzRunRel_hermiteShortVector_blich_gs
    {n k β₁ β₂ : Nat} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {hk : 1 ≤ k} (hkn : k ≤ n) {hβ₁ : 2 ≤ β₁} {hβ₂ : 2 ≤ β₂}
    (hβ12 : β₁ ≤ β₂) (hβ48 : β₂ ≤ 48)
    (hmu_anti : muBeta gammaBarRatBlich β₂ ≤ muBeta gammaBarRatBlich β₁)
    {T₁ T₂ : Nat} (hT₂ : 1 ≤ T₂)
    (gammaNum gammaDen : Nat)
    (hgamma : ∀ j, 1 ≤ j → j ≤ n →
      progBkzHermiteBound gammaBarRatBlich δ j β₁ T₁ β₂ T₂ ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (basis : Basis k) (hdet : basis.det ≠ 0)
    (bOut : Hex.Matrix Int k k)
    (hprog : ProgBkzRunRel hk hβ₁ hβ₂ δ hδ hδ' (bkzFromBasis basis) bOut T₁ T₂) :
    HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk⟩)[i]) := by
  obtain ⟨bMid, hrun1, hrun2⟩ := hprog
  have hg2 : ∀ s, 2 ≤ s → s ≤ β₂ → min (gammaBar s) (gammaBarBlich s) ≤ (gammaBarRatBlich s : ℝ) :=
    fun s hs2 hsβ => min_gammaBar_blich_le_rat s (by omega) (hsβ.trans hβ48)
  have hg1 : ∀ s, 2 ≤ s → s ≤ β₁ → min (gammaBar s) (gammaBarBlich s) ≤ (gammaBarRatBlich s : ℝ) :=
    fun s hs2 hsβ => hg2 s hs2 (hsβ.trans hβ12)
  have hgb_pos2 : ∀ s, 2 ≤ s → s ≤ β₂ → (0 : ℝ) < (gammaBarRatBlich s : ℝ) :=
    fun s hs2 hsβ => gammaBarRatBlich_pos_real s (by omega) (hsβ.trans hβ48)
  have hgb_pos1 : ∀ s, 2 ≤ s → s ≤ β₁ → (0 : ℝ) < (gammaBarRatBlich s : ℝ) :=
    fun s hs2 hsβ => hgb_pos2 s hs2 (hsβ.trans hβ12)
  have hgb_beta1 : (1 : ℝ) ≤ (gammaBarRatBlich β₁ : ℝ) :=
    gammaBarRatBlich_ge_one_real β₁ (by omega) (hβ12.trans hβ48)
  have hgb_beta2 : (1 : ℝ) ≤ (gammaBarRatBlich β₂ : ℝ) :=
    gammaBarRatBlich_ge_one_real β₂ (by omega) hβ48
  have hind0 := bkzFromBasis_independent basis hdet
  have hindMid : bMid.independent := bkzRunRel_independent hrun1 hind0
  have hindOut : bOut.independent := bkzToursFromRel_independent hrun2 hindMid
  have hfullMid : Hex.GramSchmidt.Int.gramDet bMid k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
    bkzRunRel_fullDet hrun1 hind0
  have hfullOut : Hex.GramSchmidt.Int.gramDet bOut k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
    (bkzToursFromRel_fullDet hrun2 hindMid).trans hfullMid
  refine ⟨bkzFirst_nonzero bOut hk hindOut, ?_, ?_⟩
  · apply bkzMemLattice_to_input basis
    rw [← bkzRunRel_memLattice_iff hrun1, ← bkzToursFromRel_memLattice_iff hrun2]
    exact Hex.Matrix.row_memLattice bOut ⟨0, hk⟩
  · have hgk := hgamma k hk hkn
    by_cases hk1 : k = 1
    · subst hk1
      have h1 : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        simpa [progBkzHermiteBound] using hgk
      apply hermiteLengthBound_of_gramDet_one_le (le_refl 1) basis bOut hindOut hfullOut
        (C := 1) zero_le_one _ h1
      simp only [one_pow, one_mul, Nat.cast_one, div_one, Real.rpow_one, le_refl]
    · have hk2 : 2 ≤ k := by omega
      by_cases hkβ : k ≤ β₂
      · have hsmall : Real.sqrt (gammaBarRatBlich k : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
          simpa [progBkzHermiteBound, hk1, hkβ] using hgk
        have hpow_out :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k ≤
              (gammaBarRatBlich k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          cases hrun2 with
          | zero _ => omega
          | step hprev htour =>
            exact bkzTourRel_gramDet_one_pow_le_small_blich gammaBarRatBlich (hk := hk2) (hkβ := hkβ)
              (hg2 k hk2 hkβ) htour (bkzToursFromRel_independent hprev hindMid)
          | earlyExit hprev _ hfix =>
            exact bkzTourRel_gramDet_one_pow_le_small_blich gammaBarRatBlich (hk := hk2) (hkβ := hkβ)
              (hg2 k hk2 hkβ) hfix (bkzToursFromRel_independent hprev hindMid)
        have hgb_nn : (0 : ℝ) ≤ (gammaBarRatBlich k : ℝ) := le_of_lt (hgb_pos2 k hk2 hkβ)
        have hdk_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := Nat.cast_nonneg _
        have hrhs_pow :
            ((gammaBarRatBlich k : ℝ) *
              (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k =
            (gammaBarRatBlich k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hdk_nn (by omega)]
        have hd1_le :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              (Real.sqrt (gammaBarRatBlich k : ℝ)) ^ 2 *
                (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [Real.sq_sqrt hgb_nn]
          apply le_of_pow_le_pow_left₀ (n := k) (by omega)
            (mul_nonneg hgb_nn (Real.rpow_nonneg hdk_nn _))
          rw [hrhs_pow]
          exact hpow_out
        exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
          (Real.sqrt_nonneg _) hd1_le hsmall
      · -- Large regime `k > β₂`
        have hk_gt : β₂ < k := by omega
        have hd1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) := by
          exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos bOut hindOut 1 hk (by omega)
        have hdk_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos bOut hindOut k le_rfl (by omega)
        have hgt1_eq : gTilde bOut 1 hk =
            Real.log (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) -
              (1 / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          unfold gTilde; simp
        have hgBar1 : gBar gammaBarRatBlich k β₂ 1 =
            ((k : ℝ) - 1) * muBeta gammaBarRatBlich β₂ + dBeta gammaBarRatBlich β₂ / (k : ℝ) := by
          unfold gBar martingaleWeight
          rw [ite_eq_left (by omega : 1 < k), Nat.cast_sub hk]
          push_cast; ring
        have hw1 : martingaleWeight k 1 = (k : ℝ) - 1 := by
          unfold martingaleWeight; rw [Nat.cast_sub hk]; push_cast; ring
        have hfinish : ∀ C : ℝ,
            gTilde bOut 1 hk ≤ C →
            Real.exp (C / 2) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) →
            HermiteLengthBound gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk⟩)[i]) := by
          intro C hgtC hexpC
          have hlog_d1 : Real.log (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              C + (1 / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
            linarith
          have hd1_le : (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              (Real.exp (C / 2)) ^ 2 *
                (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
            calc
              (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ)
                  = Real.exp (Real.log (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ)) :=
                    (Real.exp_log hd1_pos).symm
              _ ≤ Real.exp (C + (1 / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ)) :=
                    Real.exp_le_exp.mpr hlog_d1
              _ = Real.exp C * Real.exp ((1 / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ)) :=
                    Real.exp_add _ _
              _ = (Real.exp (C / 2)) ^ 2 *
                    (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
                    rw [Real.rpow_def_of_pos hdk_pos, mul_comm (Real.log _), ← Real.exp_nat_mul]
                    congr 1; ring_nf
          exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
            (Real.exp_pos _).le hd1_le hexpC
        by_cases hT1_0 : T₁ = 0
        · subst hT1_0
          -- `bMid = Hex.lllNative (bkzFromBasis basis)` directly!
          have hinit2 : ∀ r (hr : r ≤ k),
              gTilde bMid r hr ≤ gBar gammaBarRatBlich k β₂ r + lllLogSlope δ * martingaleWeight k r := by
            cases hrun1 with
            | zero _ =>
              intro r hr
              have hred := Hex.lllNative_isLLLReduced (bkzFromBasis basis) δ hδ hδ' hk hind0
              have hlll := initial_lll_defect_bound _ hk hindMid hδ hδ' hred r hr
              have hgb_nn : 0 ≤ gBar gammaBarRatBlich k β₂ r :=
                gBar_nonneg (gammaBarRat := gammaBarRatBlich) (k := k) hβ₂ hgb_beta2 r
              linarith
            | earlyExit _ htT _ => omega
          have hinv2 := bkzToursFromRel_inv_blich_gs gammaBarRatBlich (hk := hk2) (hβ := hβ₂)
            hg2 hgb_pos2 hrun2 hindMid (lllLogSlope δ) (lllLogSlope_nonneg hδ hδ') hinit2 1 hk
          rw [hgBar1, hw1] at hinv2
          have hgk' : Real.exp ((((k : ℝ) - 1) * muBeta gammaBarRatBlich β₂ +
              dBeta gammaBarRatBlich β₂ / (k : ℝ) +
              ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * lllLogSlope δ) / 2) ≤
              (gammaNum : ℝ) / (gammaDen : ℝ) := by
            simpa [progBkzHermiteBound, hk1, hkβ] using hgk
          exact hfinish _ (by linarith) hgk'
        · -- True 2-stage progressive transition `β₁ → β₂`
          have hinv1 := bkzRunRel_inv_blich_gs gammaBarRatBlich (hk := hk2) (hβ := hβ₁)
            hg1 hgb_pos1 hgb_beta1 hrun1 hind0
          have hd_mono : dBeta gammaBarRatBlich β₁ ≤ dBeta gammaBarRatBlich β₂ :=
            dBeta_mono_of_mu_anti gammaBarRatBlich hβ12 hmu_anti
          let c2_init : ℝ := (1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope δ +
            (muBeta gammaBarRatBlich β₁ - muBeta gammaBarRatBlich β₂)
          have hc2_nn : 0 ≤ c2_init := by
            dsimp only [c2_init]
            have h1 : 0 ≤ (1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope δ :=
              mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k β₁) T₁) (lllLogSlope_nonneg hδ hδ')
            linarith
          have hinit2 : ∀ r (hr : r ≤ k),
              gTilde bMid r hr ≤ gBar gammaBarRatBlich k β₂ r + c2_init * martingaleWeight k r := by
            intro r hr
            have h1 := hinv1 r hr
            have hg_diff : gBar gammaBarRatBlich k β₁ r ≤ gBar gammaBarRatBlich k β₂ r +
                (muBeta gammaBarRatBlich β₁ - muBeta gammaBarRatBlich β₂) * martingaleWeight k r := by
              unfold gBar
              split_ifs
              · have hfrac : (0 : ℝ) ≤ (r : ℝ) / (k : ℝ) := by positivity
                nlinarith
              · rw [show r = k by omega, martingaleWeight_full]; linarith
            dsimp only [c2_init]; linarith
          have hinv2 := bkzToursFromRel_inv_blich_gs gammaBarRatBlich (hk := hk2) (hβ := hβ₂)
            hg2 hgb_pos2 hrun2 hindMid c2_init hc2_nn hinit2 1 hk
          rw [hgBar1, hw1] at hinv2
          have hgk' : Real.exp ((((k : ℝ) - 1) * muBeta gammaBarRatBlich β₂ +
              dBeta gammaBarRatBlich β₂ / (k : ℝ) +
              ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * c2_init) / 2) ≤
              (gammaNum : ℝ) / (gammaDen : ℝ) := by
            simpa [progBkzHermiteBound, hk1, hkβ, hT1_0, c2_init] using hgk
          exact hfinish _ (by linarith) hgk'

/-! ## Section 3: Hadamard–Lovász Determinant Limb Bound (`hlLimbsAt`, `det_natAbs_lt_hlLimbs`) -/

/-- Closed-form Hadamard–Lovász 32-bit limb upper bound for every Gram determinant `d_j` (`j ≤ stop`)
of ANY `(99/100, 1/2)`-LLL-reduced basis of a `RiscvDimensionInput p basis` (`k ≤ p ≤ maxDim`). -/
def hlLimbsAt (maxDim stop : Nat) : Nat :=
  let bits := riscvDimensionEntryBits maxDim
  let base := 2 * bits + (maxDim.log2 + 1)
  min ((1098 * stop) / 32 + 1)
      ((stop * base + (5 * stop * (maxDim - stop) + 22) / 23 + 1) / 32 + 1)

theorem hlLimbsAt_pos (maxDim stop : Nat) : 0 < hlLimbsAt maxDim stop := by
  unfold hlLimbsAt; dsimp only
  exact Nat.lt_min.mpr ⟨by omega, by omega⟩

theorem hlLimbsAt_le_detLimbBound (maxDim stop : Nat) (hstop : stop ≤ maxDim) :
    hlLimbsAt maxDim stop ≤ (1098 * maxDim) / 32 + 1 := by
  unfold hlLimbsAt; dsimp only
  have h1 := Nat.min_le_left ((1098 * stop) / 32 + 1)
    ((stop * (2 * riscvDimensionEntryBits maxDim + (maxDim.log2 + 1)) +
      (5 * stop * (maxDim - stop) + 22) / 23 + 1) / 32 + 1)
  have h2 : 1098 * stop ≤ 1098 * maxDim := Nat.mul_le_mul_left 1098 hstop
  have h3 := Nat.div_le_div_right (c := 32) h2
  omega

private theorem pow50_lt_pow37_mul_pow2 : ((50 : ℝ) / 37) ^ 23 < (2 : ℝ) ^ 10 := by
  norm_num

private theorem log_50_37_le : Real.log ((50 : ℝ) / 37) ≤ (10 / 23 : ℝ) * Real.log 2 := by
  have h1 : Real.log (((50 : ℝ) / 37) ^ 23) ≤ Real.log ((2 : ℝ) ^ 10) :=
    Real.log_le_log (by positivity) pow50_lt_pow37_mul_pow2.le
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  linarith

private theorem input_rowNorm_le {p k maxDim : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis) (i : Fin k) :
    LLLGeometry.rowNorm (bkzFromBasis basis) i ≤
      (2 : Int) ^ (2 * riscvDimensionEntryBits maxDim + (maxDim.log2 + 1)) := by
  have hbits_le : riscvDimensionEntryBits p ≤ riscvDimensionEntryBits maxDim := by
    change (p ⌈/⌉ 4) + 16 ≤ (maxDim ⌈/⌉ 4) + 16
    rw [Nat.ceilDiv_eq_add_pred_div, Nat.ceilDiv_eq_add_pred_div]
    have := Nat.div_le_div_right (c := 4) (by omega : p + 4 - 1 ≤ maxDim + 4 - 1)
    omega
  have hk_lt_pow : k < 2 ^ (maxDim.log2 + 1) := by
    have hk_le : k ≤ maxDim := hkp.trans hp
    by_cases hm0 : maxDim = 0
    · subst hm0; simp; omega
    · exact lt_of_le_of_lt hk_le (Nat.lt_log2_self (n := maxDim))
  have hpow_bits : (2 : Int) ^ riscvDimensionEntryBits p ≤ (2 : Int) ^ riscvDimensionEntryBits maxDim :=
    pow_le_pow_right₀ (by norm_num) hbits_le
  have hcoord : ∀ j : Fin k, ((bkzFromBasis basis).row i)[j] ^ 2 ≤
      ((2 : Int) ^ riscvDimensionEntryBits maxDim) ^ 2 := by
    intro j
    have he := hinput.2 j i
    have hval : ((bkzFromBasis basis).row i)[j] = basis j i :=
      LLLInputBasis.entry_fromBasis basis i j
    rw [hval]
    have habs : |basis j i| ≤ (2 : Int) ^ riscvDimensionEntryBits p := by
      have h1 : (basis j i).natAbs ≤ 2 ^ riscvDimensionEntryBits p := Nat.le_of_lt he
      have h2 : ((basis j i).natAbs : Int) ≤ ((2 ^ riscvDimensionEntryBits p : Nat) : Int) := by
        exact_mod_cast h1
      rw [← Int.abs_eq_natAbs] at h2
      simpa using h2
    have habs' : |basis j i| ≤ (2 : Int) ^ riscvDimensionEntryBits maxDim := habs.trans hpow_bits
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs' 2
  have hsum : LLLGeometry.rowNorm (bkzFromBasis basis) i ≤
      (k : Int) * ((2 : Int) ^ riscvDimensionEntryBits maxDim) ^ 2 := by
    unfold LLLGeometry.rowNorm
    calc
      ∑ j : Fin k, ((bkzFromBasis basis).row i)[j] ^ 2
          ≤ ∑ _j : Fin k, ((2 : Int) ^ riscvDimensionEntryBits maxDim) ^ 2 :=
            Finset.sum_le_sum fun j _ => hcoord j
      _ = (k : Int) * ((2 : Int) ^ riscvDimensionEntryBits maxDim) ^ 2 := by simp
  have hk_int : (k : Int) ≤ (2 : Int) ^ (maxDim.log2 + 1) := by
    have : k ≤ 2 ^ (maxDim.log2 + 1) := Nat.le_of_lt hk_lt_pow
    exact_mod_cast this
  have hsq_nn : (0 : Int) ≤ ((2 : Int) ^ riscvDimensionEntryBits maxDim) ^ 2 := sq_nonneg _
  calc
    LLLGeometry.rowNorm (bkzFromBasis basis) i
        ≤ (k : Int) * ((2 : Int) ^ riscvDimensionEntryBits maxDim) ^ 2 := hsum
    _ ≤ (2 : Int) ^ (maxDim.log2 + 1) * ((2 : Int) ^ riscvDimensionEntryBits maxDim) ^ 2 :=
        mul_le_mul_of_nonneg_right hk_int hsq_nn
    _ = (2 : Int) ^ (2 * riscvDimensionEntryBits maxDim + (maxDim.log2 + 1)) := by
        rw [← pow_mul, mul_comm (riscvDimensionEntryBits maxDim) 2, ← pow_add, Nat.add_comm]

private theorem input_gramDet_le {p k maxDim : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis) :
    (Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl : Int) ≤
      ((2 : Int) ^ (2 * riscvDimensionEntryBits maxDim + (maxDim.log2 + 1))) ^ k := by
  let b0 := bkzFromBasis basis
  let lim : Int := (2 : Int) ^ (2 * riscvDimensionEntryBits maxDim + (maxDim.log2 + 1))
  have hlim_nn : 0 ≤ lim := by positivity
  have hind : b0.independent := bkzFromBasis_independent basis hinput.1
  let s0 := Hex.Internal.LLLState.ofBasis b0
  have hval : s0.Valid := HexLLLTheory.LLLState.ofBasis_valid b0
  have hstep : ∀ r (hr : r ≤ k), (s0.d.get ⟨r, by omega⟩ : Int) ≤ lim ^ r := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [hval.d_eq, Hex.GramSchmidt.Int.gramDet_zero]; simp
    | succ r ih =>
      intro hr
      have hg := LLLGeometry.state_growth_of_rows s0 hval hind lim
        (fun i => input_rowNorm_le hkp hp basis hinput i) ⟨r, by omega⟩
      have hih := ih (by omega)
      calc
        (s0.d.get ⟨r + 1, by omega⟩ : Int) ≤ lim * (s0.d.get ⟨r, by omega⟩ : Int) := hg
        _ ≤ lim * lim ^ r := mul_le_mul_of_nonneg_left hih hlim_nn
        _ = lim ^ (r + 1) := by rw [pow_succ']
  have hfk := hstep k le_rfl
  rw [hval.d_eq] at hfk
  exact hfk

private theorem hl_bits_mono {maxDim k stop j : Nat}
    (hj : j ≤ stop) (hsk : stop ≤ k) (hk : k ≤ maxDim) :
    23 * (j * (2 * riscvDimensionEntryBits maxDim + (maxDim.log2 + 1))) + 5 * j * (k - j) ≤
      23 * (stop * (2 * riscvDimensionEntryBits maxDim + (maxDim.log2 + 1))) +
        5 * stop * (maxDim - stop) := by
  have hbits_ge : maxDim ≤ 4 * riscvDimensionEntryBits maxDim := by
    change maxDim ≤ 4 * ((maxDim ⌈/⌉ 4) + 16)
    rw [Nat.ceilDiv_eq_add_pred_div]
    have hmod := Nat.div_add_mod (maxDim + 4 - 1) 4
    have hlt := Nat.mod_lt (maxDim + 4 - 1) (by decide : 0 < 4)
    omega
  set B := 2 * riscvDimensionEntryBits maxDim + (maxDim.log2 + 1)
  have hB : maxDim ≤ 2 * B := by dsimp only [B]; omega
  -- Prove in ℤ to handle subtraction cleanly with `nlinarith`
  have hjk : 5 * j * (k - j) ≤ 5 * j * (maxDim - j) := by
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left j (by omega))
  suffices h : (23 : Int) * (j : Int) * (B : Int) + 5 * (j : Int) * ((maxDim : Int) - (j : Int)) ≤
      23 * (stop : Int) * (B : Int) + 5 * (stop : Int) * ((maxDim : Int) - (stop : Int)) by
    have h1 : ((23 * (j * B) + 5 * j * (maxDim - j) : Nat) : Int) ≤
        ((23 * (stop * B) + 5 * stop * (maxDim - stop) : Nat) : Int) := by
      push_cast [Nat.cast_sub (by omega : j ≤ maxDim), Nat.cast_sub (by omega : stop ≤ maxDim)]
      linarith
    have h2 : 23 * (j * B) + 5 * j * (maxDim - j) ≤ 23 * (stop * B) + 5 * stop * (maxDim - stop) := by
      exact_mod_cast h1
    omega
  have hj_le_s : (j : Int) ≤ (stop : Int) := by exact_mod_cast hj
  have hs_le_m : (stop : Int) ≤ (maxDim : Int) := by exact_mod_cast (hsk.trans hk)
  have hB_int : (maxDim : Int) ≤ 2 * (B : Int) := by exact_mod_cast hB
  have hdiff :
      (23 * (stop : Int) * (B : Int) + 5 * (stop : Int) * ((maxDim : Int) - (stop : Int))) -
      (23 * (j : Int) * (B : Int) + 5 * (j : Int) * ((maxDim : Int) - (j : Int))) =
      ((stop : Int) - (j : Int)) * (23 * (B : Int) + 5 * ((maxDim : Int) - (stop : Int) - (j : Int))) := by ring
  nlinarith

/-- **Hadamard–Lovász determinant limb theorem**:
for ANY `(99/100, 1/2)`-LLL-reduced valid independent state `sState` with full Gram determinant
equal to that of `RiscvDimensionInput p basis` (`1 ≤ k ≤ p ≤ maxDim`), every prefix determinant
`sState.d[j]` with `j ≤ stop` fits in strictly fewer than `32 * hlLimbsAt maxDim stop` bits. -/
theorem det_natAbs_lt_hlLimbs {maxDim p k stop : Nat}
    (hk : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim) (hstop : stop ≤ k)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (sState : Hex.Internal.LLLState k k) (hb : Lll.TargetBounds.Boundary sState)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    (hfull : Hex.GramSchmidt.Int.gramDet sState.b k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl)
    (j : Fin (k + 1)) (hj : j.val ≤ stop) :
    ((sState.d.get j : Int)).natAbs < 2 ^ (32 * hlLimbsAt maxDim stop) := by
  have hd_eq : (sState.d.get j : Int) = (Hex.GramSchmidt.Int.gramDet sState.b j.val (by omega) : Int) :=
    congrArg Int.ofNat (hb.valid.d_eq j.val j.isLt)
  have hd_pos : 0 < (sState.d.get j : Int) := (hb.determinant j).1
  rw [hd_eq] at hd_pos ⊢
  -- Branch 1: `1098 * stop` bound (from `Boundary.determinant`)
  have h1098 : (Hex.GramSchmidt.Int.gramDet sState.b j.val (by omega) : Int) <
      (2 : Int) ^ (32 * ((1098 * stop) / 32 + 1)) := by
    have hbd : (sState.d.get j : Int) ≤ (2 : Int) ^ (1098 * j.val) := (hb.determinant j).2
    rw [hd_eq] at hbd
    have hexp : 1098 * j.val < 32 * ((1098 * stop) / 32 + 1) := by omega
    exact lt_of_le_of_lt hbd (pow_lt_pow_right₀ (by norm_num) hexp)
  -- Branch 2: Hadamard + Lovász bound
  set B := 2 * riscvDimensionEntryBits maxDim + (maxDim.log2 + 1)
  set hlBits := stop * B + (5 * stop * (maxDim - stop) + 22) / 23 + 1
  have hhl : (Hex.GramSchmidt.Int.gramDet sState.b j.val (by omega) : Int) <
      (2 : Int) ^ (32 * (hlBits / 32 + 1)) := by
    have hd_posR : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b j.val (by omega) : ℝ) := by
      exact_mod_cast hd_pos
    have hdk_pos : 0 < Hex.GramSchmidt.Int.gramDet sState.b k le_rfl :=
      Hex.GramSchmidt.Int.gramDet_pos sState.b hb.independent k le_rfl (by omega)
    have hdk_posR : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b k le_rfl : ℝ) := by
      exact_mod_cast hdk_pos
    have hlll := initial_lll_defect_bound sState.b hk hb.independent (δ := 99 / 100)
      (by norm_num) (by norm_num) hred j.val (by omega)
    have hslope_eq : lllLogSlope (99 / 100) = Real.log ((50 : ℝ) / 37) / 2 := by
      unfold lllLogSlope; norm_num
    rw [hslope_eq] at hlll
    have hdk_le : (Hex.GramSchmidt.Int.gramDet sState.b k le_rfl : ℝ) ≤ ((2 : ℝ) ^ B) ^ k := by
      have h1 := input_gramDet_le hkp hp basis hinput
      rw [← hfull] at h1
      exact_mod_cast h1
    have hlog_dk : Real.log (Hex.GramSchmidt.Int.gramDet sState.b k le_rfl : ℝ) ≤
        (k : ℝ) * ((B : ℝ) * Real.log 2) := by
      calc
        Real.log (Hex.GramSchmidt.Int.gramDet sState.b k le_rfl : ℝ)
            ≤ Real.log (((2 : ℝ) ^ B) ^ k) := Real.log_le_log hdk_posR hdk_le
        _ = (k : ℝ) * ((B : ℝ) * Real.log 2) := by rw [Real.log_pow, Real.log_pow]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hfrac_dk : ((j.val : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet sState.b k le_rfl : ℝ) ≤
        (j.val : ℝ) * (B : ℝ) * Real.log 2 := by
      have h1 := mul_le_mul_of_nonneg_left hlog_dk (by positivity : (0 : ℝ) ≤ (j.val : ℝ) / (k : ℝ))
      have h2 : ((j.val : ℝ) / (k : ℝ)) * ((k : ℝ) * ((B : ℝ) * Real.log 2)) =
          (j.val : ℝ) * (B : ℝ) * Real.log 2 := by field_simp [hk_posR.ne']
      linarith
    have hgt_def : gTilde sState.b j.val (by omega) =
        Real.log (Hex.GramSchmidt.Int.gramDet sState.b j.val (by omega) : ℝ) -
          ((j.val : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet sState.b k le_rfl : ℝ) := rfl
    have hlog_dj : Real.log (Hex.GramSchmidt.Int.gramDet sState.b j.val (by omega) : ℝ) ≤
        ((j.val : ℝ) * (B : ℝ) + (5 / 23 : ℝ) * ((j.val : ℝ) * ((k - j.val : Nat) : ℝ))) * Real.log 2 := by
      have h1 : Real.log ((50 : ℝ) / 37) / 2 * martingaleWeight k j.val ≤
          (5 / 23 : ℝ) * ((j.val : ℝ) * ((k - j.val : Nat) : ℝ)) * Real.log 2 := by
        unfold martingaleWeight
        have hw_nn : 0 ≤ (j.val : ℝ) * ((k - j.val : Nat) : ℝ) := by positivity
        have hcoeff : Real.log ((50 : ℝ) / 37) / 2 ≤ (5 / 23 : ℝ) * Real.log 2 := by
          linarith [log_50_37_le]
        calc
          Real.log ((50 : ℝ) / 37) / 2 * ((j.val : ℝ) * ((k - j.val : Nat) : ℝ))
              ≤ ((5 / 23 : ℝ) * Real.log 2) * ((j.val : ℝ) * ((k - j.val : Nat) : ℝ)) :=
                mul_le_mul_of_nonneg_right hcoeff hw_nn
          _ = (5 / 23 : ℝ) * ((j.val : ℝ) * ((k - j.val : Nat) : ℝ)) * Real.log 2 := by ring
      linarith
    have hmono := hl_bits_mono (maxDim := maxDim) (k := k) (stop := stop) (j := j.val) hj hstop (hkp.trans hp)
    have hlt_exp : (j.val : ℝ) * (B : ℝ) + (5 / 23 : ℝ) * ((j.val : ℝ) * ((k - j.val : Nat) : ℝ)) <
        ((32 * (hlBits / 32 + 1) : Nat) : ℝ) := by
      have hhl_gt : 23 * (stop * B) + 5 * stop * (maxDim - stop) < 23 * (32 * (hlBits / 32 + 1)) := by
        have h1 : 23 * (stop * B) + 5 * stop * (maxDim - stop) < 23 * hlBits := by
          dsimp only [hlBits]
          have hmod := Nat.div_add_mod (5 * stop * (maxDim - stop) + 22) 23
          have hlt := Nat.mod_lt (5 * stop * (maxDim - stop) + 22) (by decide : 0 < 23)
          omega
        have h2 : hlBits < 32 * (hlBits / 32 + 1) := by omega
        omega
      have h1 : 23 * (j.val * B) + 5 * j.val * (k - j.val) < 23 * (32 * (hlBits / 32 + 1)) :=
        lt_of_le_of_lt hmono hhl_gt
      have h1R : ((23 * (j.val * B) + 5 * j.val * (k - j.val) : Nat) : ℝ) <
          ((23 * (32 * (hlBits / 32 + 1)) : Nat) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h1R
      push_cast at h1R ⊢
      linarith
    have hlog_lt : Real.log (Hex.GramSchmidt.Int.gramDet sState.b j.val (by omega) : ℝ) <
        Real.log ((2 : ℝ) ^ (32 * (hlBits / 32 + 1))) := by
      rw [Real.log_pow]
      exact lt_of_le_of_lt hlog_dj (mul_lt_mul_of_pos_right hlt_exp hlog2_pos)
    have hdjR : (Hex.GramSchmidt.Int.gramDet sState.b j.val (by omega) : ℝ) <
        (2 : ℝ) ^ (32 * (hlBits / 32 + 1)) := by
      rwa [← Real.exp_log hd_posR, ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (32 * (hlBits / 32 + 1))),
        Real.exp_lt_exp]
    exact_mod_cast hdjR
  -- Take minimum of the two limb counts
  have hfin_int : (Hex.GramSchmidt.Int.gramDet sState.b j.val (by omega) : Int) <
      (2 : Int) ^ (32 * hlLimbsAt maxDim stop) := by
    unfold hlLimbsAt; dsimp only
    by_cases hle : (1098 * stop) / 32 + 1 ≤ hlBits / 32 + 1
    · rw [Nat.min_eq_left hle]; exact h1098
    · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)]; exact hhl
  have hcast : (((Hex.GramSchmidt.Int.gramDet sState.b j.val (by omega) : Int)).natAbs : Int) <
      ((2 ^ (32 * hlLimbsAt maxDim stop) : Nat) : Int) := by
    rw [Int.natAbs_of_nonneg hd_pos.le]; simpa using hfin_int
  exact_mod_cast hcast

/-! ## Section 4: Uniform Rational Certification Helpers for Progressive Gauss–Seidel BKZ -/

private theorem progBkzHermiteBound_single_le_rat
    {n β₁ β₂ T₂ gammaNum gammaDen : Nat}
    (hn : β₂ < n) (hβ₂ : 2 ≤ β₂) (hβ48 : β₂ ≤ 48) (hden : 0 < gammaDen)
    {muHi dHi : Rat} (hcert : BetaCertBlich β₂ muHi dHi)
    {c2_hi : Rat} (hc2_nn : 0 ≤ c2_hi)
    (hc2 : (1 - 1 / (bkzNGS n β₂ : ℝ)) ^ T₂ ≤ (c2_hi : ℝ))
    (m q : Nat) (hm : 1 ≤ m) (M : Rat)
    (hgamma_pos : 0 < gammaNum)
    (hsmall : gammaBarRatBlich β₂ ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (hM_nn : 0 ≤ M)
    (hM_end : (((n - 1 : Nat) : Rat) * muHi + dHi / (n : Rat) +
        ((n - 1 : Nat) : Rat) * c2_hi * (39467 / 262144)) / 2 ≤ M)
    (hM_lo : (((β₂ : Nat) : Rat) * muHi + dHi / ((β₂ + 1 : Nat) : Rat) +
        ((β₂ : Nat) : Rat) * c2_hi * (39467 / 262144)) / 2 ≤ M)
    (hM_le : M ≤ ((2 ^ q : Nat) : Rat))
    (hexp : expUpperRat m q M ≤ (gammaNum : Rat) / (gammaDen : Rat)) :
    ∀ k, 1 ≤ k → k ≤ n →
      progBkzHermiteBound gammaBarRatBlich (99 / 100) k β₁ 0 β₂ T₂ ≤
        (gammaNum : ℝ) / (gammaDen : ℝ) := by
  intro k hk1 hkn
  have hrat_nn : (0 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by positivity
  by_cases hk1_eq : k = 1
  · subst hk1_eq
    have h1 : (1 : Rat) ≤ (gammaNum : Rat) / (gammaDen : Rat) := by
      have hgb1 := gammaBarRatBlich_ge_one β₂ (by omega) hβ48
      have hsq : (1 : Rat) ^ 2 ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2 := by
        simpa using hgb1.trans hsmall
      nlinarith [show (0 : Rat) ≤ (gammaNum : Rat) / (gammaDen : Rat) by positivity]
    have h1R : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr h1; simpa using h'
    simpa [progBkzHermiteBound] using h1R
  · by_cases hkβ : k ≤ β₂
    · have hmono : gammaBarRatBlich k ≤ gammaBarRatBlich β₂ :=
        gammaBarRatBlich_mono (by omega) hkβ hβ48
      have hsq : (gammaBarRatBlich k : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
        have h' := (Rat.cast_le (K := ℝ)).mpr (hmono.trans hsmall); simpa using h'
      have hsqrt : Real.sqrt (gammaBarRatBlich k : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨hrat_nn, hsq⟩
      simpa [progBkzHermiteBound, hk1_eq, hkβ] using hsqrt
    · have hk_gt : β₂ + 1 ≤ k := by omega
      have hN_mono : bkzNGS k β₂ ≤ bkzNGS n β₂ := bkzNGS_mono_left hkn
      have hcf_le : 1 - 1 / (bkzNGS k β₂ : ℝ) ≤ 1 - 1 / (bkzNGS n β₂ : ℝ) := by
        have h1 : (0 : ℝ) < (bkzNGS k β₂ : ℝ) := by exact_mod_cast bkzNGS_pos k β₂
        have h2 : (bkzNGS k β₂ : ℝ) ≤ (bkzNGS n β₂ : ℝ) := by exact_mod_cast hN_mono
        have hdiv : 1 / (bkzNGS n β₂ : ℝ) ≤ 1 / (bkzNGS k β₂ : ℝ) := one_div_le_one_div_of_le h1 h2
        linarith
      have hpow_le : (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ ≤ (c2_hi : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg k β₂) hcf_le T₂).trans hc2
      -- Convexity of `(k - 1) * A + D / k` on `[β₂ + 1, n]`: bounded by max of endpoints!
      set A : Rat := muHi + c2_hi * (39467 / 262144)
      have hA_nn : (0 : Rat) ≤ A := by
        dsimp only [A]; have := hcert.hmuHi_nn; positivity
      have hconv : (((k - 1 : Nat) : Rat) * A + dHi / (k : Rat)) / 2 ≤ M := by
        have hd_nn : (0 : Rat) ≤ dHi := hcert.hdHi_nn
        have hkR_pos : (0 : Rat) < (k : Rat) := by exact_mod_cast (by omega : 0 < k)
        have hlo_pos : (0 : Rat) < ((β₂ + 1 : Nat) : Rat) := by exact_mod_cast (by omega : 0 < β₂ + 1)
        have hn_pos : (0 : Rat) < (n : Rat) := by exact_mod_cast (by omega : 0 < n)
        -- Linear interpolation `k = (1 - t) * (β₂ + 1) + t * n` with `t = (k - (β₂ + 1)) / (n - (β₂ + 1)) ∈ [0, 1]`
        have hkm1 : ((k - 1 : Nat) : Rat) = (k : Rat) - 1 := by rw [Nat.cast_sub hk1]; simp
        have hnm1 : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        have hlo_q : (((β₂ + 1 : Nat) : Rat) - 1) * A + dHi / ((β₂ + 1 : Nat) : Rat) ≤ 2 * M := by
          have : (((β₂ + 1 : Nat) : Rat) - 1) = (β₂ : Rat) := by push_cast; ring
          rw [this]; dsimp only [A]; linarith
        have hhi_q : ((n : Rat) - 1) * A + dHi / (n : Rat) ≤ 2 * M := by
          rw [← hnm1]; dsimp only [A]; linarith
        rw [hkm1]
        -- Handle `β₂ + 1 = n` vs `β₂ + 1 < n` cleanly
        by_cases htriv : β₂ + 1 = n
        · have hk_eq : k = n := by omega
          subst hk_eq; linarith
        · have hlt_bn : β₂ + 1 < n := by omega
          have hgap : (0 : Rat) < (n : Rat) - ((β₂ + 1 : Nat) : Rat) := by
            have : ((β₂ + 1 : Nat) : Rat) < (n : Rat) := by exact_mod_cast hlt_bn
            linarith
          have ha_nn : (0 : Rat) ≤ (k : Rat) - ((β₂ + 1 : Nat) : Rat) := by
            have : ((β₂ + 1 : Nat) : Rat) ≤ (k : Rat) := by exact_mod_cast hk_gt
            linarith
          have hb_nn : (0 : Rat) ≤ (n : Rat) - (k : Rat) := by
            have : (k : Rat) ≤ (n : Rat) := by exact_mod_cast hkn
            linarith
          have hrecip :
              ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (1 / (k : Rat)) ≤
                ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (1 / (n : Rat)) +
                ((n : Rat) - (k : Rat)) * (1 / ((β₂ + 1 : Nat) : Rat)) := by
            have hprod : (0 : Rat) < (k : Rat) * (n : Rat) * ((β₂ + 1 : Nat) : Rat) := by positivity
            rw [← sub_nonneg]
            have heq :
                (((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (1 / (n : Rat)) +
                  ((n : Rat) - (k : Rat)) * (1 / ((β₂ + 1 : Nat) : Rat))) -
                ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (1 / (k : Rat)) =
                ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * ((n : Rat) - (k : Rat)) *
                  ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) /
                  ((k : Rat) * (n : Rat) * ((β₂ + 1 : Nat) : Rat)) := by
              field_simp [hkR_pos.ne', hn_pos.ne', hlo_pos.ne']; ring
            rw [heq]
            exact div_nonneg (mul_nonneg (mul_nonneg ha_nn hb_nn) hgap.le) hprod.le
          have hcomb :
              ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (((k : Rat) - 1) * A + dHi / (k : Rat)) ≤
                ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (((n : Rat) - 1) * A + dHi / (n : Rat)) +
                ((n : Rat) - (k : Rat)) * ((((β₂ + 1 : Nat) : Rat) - 1) * A + dHi / ((β₂ + 1 : Nat) : Rat)) := by
            have hlin :
                ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (((k : Rat) - 1) * A) =
                  ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (((n : Rat) - 1) * A) +
                  ((n : Rat) - (k : Rat)) * ((((β₂ + 1 : Nat) : Rat) - 1) * A) := by ring
            have hd_mul := mul_le_mul_of_nonneg_left hrecip hd_nn
            have h1 : dHi * (((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (1 / (k : Rat))) =
                ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (dHi / (k : Rat)) := by ring
            have h2 : dHi * (((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (1 / (n : Rat)) +
                ((n : Rat) - (k : Rat)) * (1 / ((β₂ + 1 : Nat) : Rat))) =
                ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (dHi / (n : Rat)) +
                ((n : Rat) - (k : Rat)) * (dHi / ((β₂ + 1 : Nat) : Rat)) := by ring
            linarith
          have hrhs :
              ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (((n : Rat) - 1) * A + dHi / (n : Rat)) +
              ((n : Rat) - (k : Rat)) * ((((β₂ + 1 : Nat) : Rat) - 1) * A + dHi / ((β₂ + 1 : Nat) : Rat)) ≤
              ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (2 * M) := by
            have h1 := mul_le_mul_of_nonneg_left hhi_q ha_nn
            have h2 := mul_le_mul_of_nonneg_left hlo_q hb_nn
            linarith
          nlinarith
      have harg_le :
          ((((k : ℝ) - 1) * muBeta gammaBarRatBlich β₂ +
            dBeta gammaBarRatBlich β₂ / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * lllLogSlope (99 / 100)) / 2) ≤ (M : ℝ) := by
        have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        have h1 := mul_le_mul_of_nonneg_left hcert.hmuHi hkm1_nn
        have h2 : dBeta gammaBarRatBlich β₂ / (k : ℝ) ≤ (dHi : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right hcert.hdHi (by positivity)
        have h3 : ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * lllLogSlope (99 / 100) ≤
            ((k : ℝ) - 1) * (c2_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) := by
          have hsl : lllLogSlope (99 / 100) ≤ ((39467 / 262144 : Rat) : ℝ) := by
            have h0 := lllLogSlope_99_100_le
            push_cast at h0 ⊢; linarith
          have hsl_nn := lllLogSlope_nonneg (δ := 99 / 100) (by norm_num) (by norm_num)
          have hmul1 : (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * lllLogSlope (99 / 100) ≤
              (c2_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) :=
            mul_le_mul hpow_le hsl hsl_nn (by exact_mod_cast hc2_nn)
          have := mul_le_mul_of_nonneg_left hmul1 hkm1_nn
          linarith
        have hconvR : ((((k : ℝ) - 1) * (A : ℝ) + (dHi : ℝ) / (k : ℝ)) / 2) ≤ (M : ℝ) := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hconv
          have hkm1 : (((k - 1 : Nat) : Rat) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub hk1]; push_cast; ring
          simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, hkm1] using h'
        have hAR : (A : ℝ) = (muHi : ℝ) + (c2_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) := by
          dsimp only [A]; push_cast; ring
        rw [hAR] at hconvR
        linarith
      have hexp_M : Real.exp (M : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        have h1 : Real.exp (M : ℝ) ≤ (expUpperRat m q M : ℝ) :=
          exp_le_expUpperRat hM_nn m q (by omega) hM_le
        have h2 : (expUpperRat m q M : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hexp; simpa using h'
        exact h1.trans h2
      simpa [progBkzHermiteBound, hk1_eq, hkβ] using (Real.exp_le_exp.mpr harg_le).trans hexp_M

private theorem progBkzHermiteBound_two_le_rat
    {n β₁ T₁ β₂ T₂ gammaNum gammaDen : Nat}
    (hn : β₂ < n) (_hβ₁ : 2 ≤ β₁) (hβ₂ : 2 ≤ β₂) (hβ48 : β₂ ≤ 48) (hden : 0 < gammaDen)
    {muHi1 dHi1 muHi2 dHi2 muLo2 : Rat}
    (hcert1 : BetaCertBlich β₁ muHi1 dHi1) (hcert2 : BetaCertBlich β₂ muHi2 dHi2)
    (hmuLo2 : (muLo2 : ℝ) ≤ muBeta gammaBarRatBlich β₂)
    (hmu_lo2_le_hi1 : muLo2 ≤ muHi1)
    {c1_hi : Rat} (hc1_nn : 0 ≤ c1_hi)
    (hc1 : (1 - 1 / (bkzNGS n β₁ : ℝ)) ^ T₁ ≤ (c1_hi : ℝ))
    {c2_hi : Rat} (_hc2_nn : 0 ≤ c2_hi)
    (hc2 : (1 - 1 / (bkzNGS n β₂ : ℝ)) ^ T₂ ≤ (c2_hi : ℝ))
    (m q : Nat) (hm : 1 ≤ m) (M : Rat)
    (hgamma_pos : 0 < gammaNum)
    (hsmall : gammaBarRatBlich β₂ ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (hM_nn : 0 ≤ M)
    (hM_end : (((n - 1 : Nat) : Rat) * muHi2 + dHi2 / (n : Rat) +
        ((n - 1 : Nat) : Rat) * c2_hi * (c1_hi * (39467 / 262144) + (muHi1 - muLo2))) / 2 ≤ M)
    (hM_lo : (((β₂ : Nat) : Rat) * muHi2 + dHi2 / ((β₂ + 1 : Nat) : Rat) +
        ((β₂ : Nat) : Rat) * c2_hi * (c1_hi * (39467 / 262144) + (muHi1 - muLo2))) / 2 ≤ M)
    (hM_le : M ≤ ((2 ^ q : Nat) : Rat))
    (hexp : expUpperRat m q M ≤ (gammaNum : Rat) / (gammaDen : Rat)) :
    ∀ k, 1 ≤ k → k ≤ n →
      progBkzHermiteBound gammaBarRatBlich (99 / 100) k β₁ T₁ β₂ T₂ ≤
        (gammaNum : ℝ) / (gammaDen : ℝ) := by
  intro k hk1 hkn
  have hrat_nn : (0 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by positivity
  by_cases hk1_eq : k = 1
  · subst hk1_eq
    have h1 : (1 : Rat) ≤ (gammaNum : Rat) / (gammaDen : Rat) := by
      have hgb1 := gammaBarRatBlich_ge_one β₂ (by omega) hβ48
      have hsq : (1 : Rat) ^ 2 ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2 := by
        simpa using hgb1.trans hsmall
      nlinarith [show (0 : Rat) ≤ (gammaNum : Rat) / (gammaDen : Rat) by positivity]
    have h1R : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr h1; simpa using h'
    simpa [progBkzHermiteBound] using h1R
  · by_cases hkβ : k ≤ β₂
    · have hmono : gammaBarRatBlich k ≤ gammaBarRatBlich β₂ :=
        gammaBarRatBlich_mono (by omega) hkβ hβ48
      have hsq : (gammaBarRatBlich k : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
        have h' := (Rat.cast_le (K := ℝ)).mpr (hmono.trans hsmall); simpa using h'
      have hsqrt : Real.sqrt (gammaBarRatBlich k : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨hrat_nn, hsq⟩
      simpa [progBkzHermiteBound, hk1_eq, hkβ] using hsqrt
    · have hk_gt : β₂ + 1 ≤ k := by omega
      have hcf_le1 : 1 - 1 / (bkzNGS k β₁ : ℝ) ≤ 1 - 1 / (bkzNGS n β₁ : ℝ) := by
        have h1 : (0 : ℝ) < (bkzNGS k β₁ : ℝ) := by exact_mod_cast bkzNGS_pos k β₁
        have h2 : (bkzNGS k β₁ : ℝ) ≤ (bkzNGS n β₁ : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := β₁) hkn
        linarith [one_div_le_one_div_of_le h1 h2]
      have hpow1_le : (1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ ≤ (c1_hi : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg k β₁) hcf_le1 T₁).trans hc1
      have hcf_le2 : 1 - 1 / (bkzNGS k β₂ : ℝ) ≤ 1 - 1 / (bkzNGS n β₂ : ℝ) := by
        have h1 : (0 : ℝ) < (bkzNGS k β₂ : ℝ) := by exact_mod_cast bkzNGS_pos k β₂
        have h2 : (bkzNGS k β₂ : ℝ) ≤ (bkzNGS n β₂ : ℝ) := by exact_mod_cast bkzNGS_mono_left (β := β₂) hkn
        linarith [one_div_le_one_div_of_le h1 h2]
      have hpow2_le : (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ ≤ (c2_hi : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg k β₂) hcf_le2 T₂).trans hc2
      set A : Rat := muHi2 + c2_hi * (c1_hi * (39467 / 262144) + (muHi1 - muLo2))
      have hconv : (((k - 1 : Nat) : Rat) * A + dHi2 / (k : Rat)) / 2 ≤ M := by
        have hd_nn : (0 : Rat) ≤ dHi2 := hcert2.hdHi_nn
        have hkR_pos : (0 : Rat) < (k : Rat) := by exact_mod_cast (by omega : 0 < k)
        have hlo_pos : (0 : Rat) < ((β₂ + 1 : Nat) : Rat) := by exact_mod_cast (by omega : 0 < β₂ + 1)
        have hn_pos : (0 : Rat) < (n : Rat) := by exact_mod_cast (by omega : 0 < n)
        have hkm1 : ((k - 1 : Nat) : Rat) = (k : Rat) - 1 := by rw [Nat.cast_sub hk1]; simp
        have hnm1 : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        have hlo_q : (((β₂ + 1 : Nat) : Rat) - 1) * A + dHi2 / ((β₂ + 1 : Nat) : Rat) ≤ 2 * M := by
          have : (((β₂ + 1 : Nat) : Rat) - 1) = (β₂ : Rat) := by push_cast; ring
          rw [this]; dsimp only [A]; linarith
        have hhi_q : ((n : Rat) - 1) * A + dHi2 / (n : Rat) ≤ 2 * M := by
          rw [← hnm1]; dsimp only [A]; linarith
        rw [hkm1]
        by_cases htriv : β₂ + 1 = n
        · have hk_eq : k = n := by omega
          subst hk_eq; linarith
        · have hlt_bn : β₂ + 1 < n := by omega
          have hgap : (0 : Rat) < (n : Rat) - ((β₂ + 1 : Nat) : Rat) := by
            have : ((β₂ + 1 : Nat) : Rat) < (n : Rat) := by exact_mod_cast hlt_bn
            linarith
          have ha_nn : (0 : Rat) ≤ (k : Rat) - ((β₂ + 1 : Nat) : Rat) := by
            have : ((β₂ + 1 : Nat) : Rat) ≤ (k : Rat) := by exact_mod_cast hk_gt
            linarith
          have hb_nn : (0 : Rat) ≤ (n : Rat) - (k : Rat) := by
            have : (k : Rat) ≤ (n : Rat) := by exact_mod_cast hkn
            linarith
          have hrecip :
              ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (1 / (k : Rat)) ≤
                ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (1 / (n : Rat)) +
                ((n : Rat) - (k : Rat)) * (1 / ((β₂ + 1 : Nat) : Rat)) := by
            have hprod : (0 : Rat) < (k : Rat) * (n : Rat) * ((β₂ + 1 : Nat) : Rat) := by positivity
            rw [← sub_nonneg]
            have heq :
                (((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (1 / (n : Rat)) +
                  ((n : Rat) - (k : Rat)) * (1 / ((β₂ + 1 : Nat) : Rat))) -
                ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (1 / (k : Rat)) =
                ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * ((n : Rat) - (k : Rat)) *
                  ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) /
                  ((k : Rat) * (n : Rat) * ((β₂ + 1 : Nat) : Rat)) := by
              field_simp [hkR_pos.ne', hn_pos.ne', hlo_pos.ne']; ring
            rw [heq]
            exact div_nonneg (mul_nonneg (mul_nonneg ha_nn hb_nn) hgap.le) hprod.le
          have hcomb :
              ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (((k : Rat) - 1) * A + dHi2 / (k : Rat)) ≤
                ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (((n : Rat) - 1) * A + dHi2 / (n : Rat)) +
                ((n : Rat) - (k : Rat)) * ((((β₂ + 1 : Nat) : Rat) - 1) * A + dHi2 / ((β₂ + 1 : Nat) : Rat)) := by
            have hlin :
                ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (((k : Rat) - 1) * A) =
                  ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (((n : Rat) - 1) * A) +
                  ((n : Rat) - (k : Rat)) * ((((β₂ + 1 : Nat) : Rat) - 1) * A) := by ring
            have hd_mul := mul_le_mul_of_nonneg_left hrecip hd_nn
            have h1 : dHi2 * (((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (1 / (k : Rat))) =
                ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (dHi2 / (k : Rat)) := by ring
            have h2 : dHi2 * (((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (1 / (n : Rat)) +
                ((n : Rat) - (k : Rat)) * (1 / ((β₂ + 1 : Nat) : Rat))) =
                ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (dHi2 / (n : Rat)) +
                ((n : Rat) - (k : Rat)) * (dHi2 / ((β₂ + 1 : Nat) : Rat)) := by ring
            linarith
          have hrhs :
              ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (((n : Rat) - 1) * A + dHi2 / (n : Rat)) +
              ((n : Rat) - (k : Rat)) * ((((β₂ + 1 : Nat) : Rat) - 1) * A + dHi2 / ((β₂ + 1 : Nat) : Rat)) ≤
              ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (2 * M) := by
            have h1 := mul_le_mul_of_nonneg_left hhi_q ha_nn
            have h2 := mul_le_mul_of_nonneg_left hlo_q hb_nn
            linarith
          nlinarith
      have harg_le :
          ((((k : ℝ) - 1) * muBeta gammaBarRatBlich β₂ +
            dBeta gammaBarRatBlich β₂ / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ *
              ((1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) +
                (muBeta gammaBarRatBlich β₁ - muBeta gammaBarRatBlich β₂))) / 2) ≤ (M : ℝ) := by
        have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        have h1 := mul_le_mul_of_nonneg_left hcert2.hmuHi hkm1_nn
        have h2 : dBeta gammaBarRatBlich β₂ / (k : ℝ) ≤ (dHi2 : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right hcert2.hdHi (by positivity)
        have hsl : lllLogSlope (99 / 100) ≤ ((39467 / 262144 : Rat) : ℝ) := by
          have h0 := lllLogSlope_99_100_le
          push_cast at h0 ⊢; linarith
        have hsl_nn := lllLogSlope_nonneg (δ := 99 / 100) (by norm_num) (by norm_num)
        have hinner_le :
            (1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) +
              (muBeta gammaBarRatBlich β₁ - muBeta gammaBarRatBlich β₂) ≤
            (c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ)) := by
          have hm1 := mul_le_mul hpow1_le hsl hsl_nn (by exact_mod_cast hc1_nn)
          linarith [hcert1.hmuHi, hmuLo2]
        have hinner_nn : 0 ≤ (c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ)) := by
          have h1 : 0 ≤ (c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) := by
            have : (0 : ℝ) ≤ (c1_hi : ℝ) := by exact_mod_cast hc1_nn
            positivity
          have h2 : (muLo2 : ℝ) ≤ (muHi1 : ℝ) := by exact_mod_cast hmu_lo2_le_hi1
          linarith
        have h3 : ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ *
            ((1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) +
              (muBeta gammaBarRatBlich β₁ - muBeta gammaBarRatBlich β₂)) ≤
            ((k : ℝ) - 1) * (c2_hi : ℝ) * ((c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) := by
          have hpow2_nn : 0 ≤ (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ :=
            pow_nonneg (gsContractionFactor_nonneg k β₂) T₂
          have hstep1 := mul_le_mul_of_nonneg_left hinner_le hpow2_nn
          have hstep2 := mul_le_mul_of_nonneg_right hpow2_le hinner_nn
          have hstep3 := mul_le_mul_of_nonneg_left (hstep1.trans hstep2) hkm1_nn
          linarith
        have hconvR : ((((k : ℝ) - 1) * (A : ℝ) + (dHi2 : ℝ) / (k : ℝ)) / 2) ≤ (M : ℝ) := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hconv
          have hkm1 : (((k - 1 : Nat) : Rat) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub hk1]; push_cast; ring
          simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, hkm1] using h'
        have hAR : (A : ℝ) = (muHi2 : ℝ) + (c2_hi : ℝ) * ((c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) := by
          dsimp only [A]; push_cast; ring
        rw [hAR] at hconvR
        linarith
      have hexp_M : Real.exp (M : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        have h1 : Real.exp (M : ℝ) ≤ (expUpperRat m q M : ℝ) :=
          exp_le_expUpperRat hM_nn m q (by omega) hM_le
        have h2 : (expUpperRat m q M : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hexp; simpa using h'
        exact h1.trans h2
      by_cases hT1_0 : T₁ = 0
      · subst hT1_0
        have hinner0 : ((1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * lllLogSlope (99 / 100)) ≤
            (c2_hi : ℝ) * ((c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) := by
          have : (1 : ℝ) ≤ (c1_hi : ℝ) := by
            have := hc1; simp only [pow_zero] at this; exact this
          have hsl : lllLogSlope (99 / 100) ≤ ((39467 / 262144 : Rat) : ℝ) := by
            have h0 := lllLogSlope_99_100_le
            push_cast at h0 ⊢; linarith
          have hsl_nn := lllLogSlope_nonneg (δ := 99 / 100) (by norm_num) (by norm_num)
          have hpow2_nn : 0 ≤ (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ :=
            pow_nonneg (gsContractionFactor_nonneg k β₂) T₂
          have hmu_le : (muLo2 : ℝ) ≤ (muHi1 : ℝ) := by exact_mod_cast hmu_lo2_le_hi1
          nlinarith
        have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        have harg0 :
            ((((k : ℝ) - 1) * muBeta gammaBarRatBlich β₂ +
              dBeta gammaBarRatBlich β₂ / (k : ℝ) +
              ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * lllLogSlope (99 / 100)) / 2) ≤ (M : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hcert2.hmuHi hkm1_nn
          have h2 : dBeta gammaBarRatBlich β₂ / (k : ℝ) ≤ (dHi2 : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right hcert2.hdHi (by positivity)
          have h3 := mul_le_mul_of_nonneg_left hinner0 hkm1_nn
          have hconvR : ((((k : ℝ) - 1) * (A : ℝ) + (dHi2 : ℝ) / (k : ℝ)) / 2) ≤ (M : ℝ) := by
            have h' := (Rat.cast_le (K := ℝ)).mpr hconv
            have hkm1 : (((k - 1 : Nat) : Rat) : ℝ) = (k : ℝ) - 1 := by
              rw [Nat.cast_sub hk1]; push_cast; ring
            simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, hkm1] using h'
          have hAR : (A : ℝ) = (muHi2 : ℝ) + (c2_hi : ℝ) * ((c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) := by
            dsimp only [A]; push_cast; ring
          rw [hAR] at hconvR
          linarith
        simpa [progBkzHermiteBound, hk1_eq, hkβ] using (Real.exp_le_exp.mpr harg0).trans hexp_M
      · simpa [progBkzHermiteBound, hk1_eq, hkβ, hT1_0] using (Real.exp_le_exp.mpr harg_le).trans hexp_M

/-! ## Section 5: `muLo`, `BetaCertBlich` (`47`, `48`), and Anti-Monotonicity Lemmas -/

theorem muLo_blich_46 : ((719691 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 46 :=
  le_muBeta_of_cert gammaBarRatBlich (by omega)
    (gammaBarRatBlich_pos 46 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

theorem muLo_blich_47 : ((710461 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 47 :=
  le_muBeta_of_cert gammaBarRatBlich (by omega)
    (gammaBarRatBlich_pos 47 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

theorem muLo_blich_48 : ((701513 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 48 :=
  le_muBeta_of_cert gammaBarRatBlich (by omega)
    (gammaBarRatBlich_pos 48 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

theorem betaCertBlich_47 : BetaCertBlich 47 (355233 / 8388608) (365487 / 32768) := by
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 47 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlich (by omega) (by norm_num) (by norm_num) muLo_blich_47
      8 2
      (fun s hs1 hs2 => gammaBarRatBlich_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

theorem betaCertBlich_48 : BetaCertBlich 48 (350759 / 8388608) (378253 / 32768) := by
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 48 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlich (by omega) (by norm_num) (by norm_num) muLo_blich_48
      8 2
      (fun s hs1 hs2 => gammaBarRatBlich_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

theorem muBeta_46_le_45 : muBeta gammaBarRatBlich 46 ≤ muBeta gammaBarRatBlich 45 := by
  have h1 := betaCertBlich_46.hmuHi
  have h2 : ((729214 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatBlich 45 :=
    le_muBeta_of_cert gammaBarRatBlich (by omega)
      (gammaBarRatBlich_pos 45 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])
  push_cast at h1 h2; linarith

theorem muBeta_47_le_46 : muBeta gammaBarRatBlich 47 ≤ muBeta gammaBarRatBlich 46 := by
  have h1 := betaCertBlich_47.hmuHi
  have h2 := muLo_blich_46
  push_cast at h1 h2; linarith

theorem muBeta_48_le_47 : muBeta gammaBarRatBlich 48 ≤ muBeta gammaBarRatBlich 47 := by
  have h1 := betaCertBlich_48.hmuHi
  have h2 := muLo_blich_47
  push_cast at h1 h2; linarith

/-! ## Section 6: All 15 Wave-7 Progressive Gauss–Seidel World-Record Targets (`dim-64..1024`) -/

theorem target_w7_dim1024 :
    ∀ k, 1 ≤ k → k ≤ 1024 →
      progBkzHermiteBound gammaBarRatBlich (99 / 100) k 45 1608 46 194 ≤ (3623132652 : ℝ) / 1 := by
  have hN1 : bkzNGS 1024 45 = 134 := by decide
  have hN2 : bkzNGS 1024 46 = 128 := by decide
  have hc1 : (1 - 1 / (134 : ℝ)) ^ 1608 ≤ ((7 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 134) (T := 1608) (by omega)
      (rLog := 981 / 131072) (cT_hi := 7 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (128 : ℝ)) ^ 194 ≤ ((114491 / 524288 : Rat) : ℝ) :=
    cT_cert_log (N := 128) (T := 194) (by omega)
      (rLog := 257 / 32768) (cT_hi := 114491 / 524288) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := progBkzHermiteBound_two_le_rat (n := 1024) (β₁ := 45) (T₁ := 1608) (β₂ := 46) (T₂ := 194)
    (gammaNum := 3623132652) (gammaDen := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) betaCertBlich_45 betaCertBlich_46 muLo_blich_46 (by norm_num)
    (c1_hi := 7 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
    (c2_hi := 114491 / 524288) (by norm_num) (by rw [hN2]; exact hc2)
    10 5 (by omega) (1442487 / 65536)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_w7_dim896 :
    ∀ k, 1 ≤ k → k ≤ 896 →
      progBkzHermiteBound gammaBarRatBlich (99 / 100) k 45 1236 46 378 ≤ (219681072 : ℝ) / 1 := by
  have hN1 : bkzNGS 896 45 = 103 := by decide
  have hN2 : bkzNGS 896 46 = 98 := by decide
  have hc1 : (1 - 1 / (103 : ℝ)) ^ 1236 ≤ ((7 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 103) (T := 1236) (by omega)
      (rLog := 639 / 65536) (cT_hi := 7 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (98 : ℝ)) ^ 378 ≤ ((10871 / 524288 : Rat) : ℝ) :=
    cT_cert_log (N := 98) (T := 378) (by omega)
      (rLog := 21 / 2048) (cT_hi := 10871 / 524288) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := progBkzHermiteBound_two_le_rat (n := 896) (β₁ := 45) (T₁ := 1236) (β₂ := 46) (T₂ := 378)
    (gammaNum := 219681072) (gammaDen := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) betaCertBlich_45 betaCertBlich_46 muLo_blich_46 (by norm_num)
    (c1_hi := 7 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
    (c2_hi := 10871 / 524288) (by norm_num) (by rw [hN2]; exact hc2)
    10 5 (by omega) (1258795 / 65536)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_w7_dim768 :
    ∀ k, 1 ≤ k → k ≤ 768 →
      progBkzHermiteBound gammaBarRatBlich (99 / 100) k 45 912 46 802 ≤ (14048242 : ℝ) / 1 := by
  have hN1 : bkzNGS 768 45 = 76 := by decide
  have hN2 : bkzNGS 768 46 = 73 := by decide
  have hc1 : (1 - 1 / (76 : ℝ)) ^ 912 ≤ ((3 / 524288 : Rat) : ℝ) :=
    cT_cert_log (N := 76) (T := 912) (by omega)
      (rLog := 217 / 16384) (cT_hi := 3 / 524288) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (73 : ℝ)) ^ 802 ≤ ((17 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 73) (T := 802) (by omega)
      (rLog := 1807 / 131072) (cT_hi := 17 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := progBkzHermiteBound_two_le_rat (n := 768) (β₁ := 45) (T₁ := 912) (β₂ := 46) (T₂ := 802)
    (gammaNum := 14048242) (gammaDen := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) betaCertBlich_45 betaCertBlich_46 muLo_blich_46 (by norm_num)
    (c1_hi := 3 / 524288) (by norm_num) (by rw [hN1]; exact hc1)
    (c2_hi := 17 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
    10 5 (by omega) (16853 / 1024)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_w7_dim640 :
    ∀ k, 1 ≤ k → k ≤ 640 →
      progBkzHermiteBound gammaBarRatBlich (99 / 100) k 46 612 47 2 ≤ (897677 : ℝ) / 1 := by
  have hN1 : bkzNGS 640 46 = 51 := by decide
  have hN2 : bkzNGS 640 47 = 49 := by decide
  have hc1 : (1 - 1 / (51 : ℝ)) ^ 612 ≤ ((3 / 524288 : Rat) : ℝ) :=
    cT_cert_log (N := 51) (T := 612) (by omega)
      (rLog := 2595 / 131072) (cT_hi := 3 / 524288) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (49 : ℝ)) ^ 2 ≤ ((503107 / 524288 : Rat) : ℝ) := by
    norm_num
  have h := progBkzHermiteBound_two_le_rat (n := 640) (β₁ := 46) (T₁ := 612) (β₂ := 47) (T₂ := 2)
    (gammaNum := 897677) (gammaDen := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) betaCertBlich_46 betaCertBlich_47 muLo_blich_47 (by norm_num)
    (c1_hi := 3 / 524288) (by norm_num) (by rw [hN1]; exact hc1)
    (c2_hi := 503107 / 524288) (by norm_num) (by rw [hN2]; exact hc2)
    10 5 (by omega) (898339 / 65536)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_w7_dim512 :
    ∀ k, 1 ≤ k → k ≤ 512 →
      progBkzHermiteBound gammaBarRatBlich (99 / 100) k 46 396 47 12 ≤ (55647 : ℝ) / 1 := by
  have hN1 : bkzNGS 512 46 = 33 := by decide
  have hN2 : bkzNGS 512 47 = 32 := by decide
  have hc1 : (1 - 1 / (33 : ℝ)) ^ 396 ≤ ((3 / 524288 : Rat) : ℝ) :=
    cT_cert_log (N := 33) (T := 396) (by omega)
      (rLog := 4033 / 131072) (cT_hi := 3 / 524288) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (32 : ℝ)) ^ 12 ≤ ((89547 / 131072 : Rat) : ℝ) := by
    norm_num
  have h := progBkzHermiteBound_two_le_rat (n := 512) (β₁ := 46) (T₁ := 396) (β₂ := 47) (T₂ := 12)
    (gammaNum := 55647) (gammaDen := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) betaCertBlich_46 betaCertBlich_47 muLo_blich_47 (by norm_num)
    (c1_hi := 3 / 524288) (by norm_num) (by rw [hN1]; exact hc1)
    (c2_hi := 89547 / 131072) (by norm_num) (by rw [hN2]; exact hc2)
    10 5 (by omega) (716097 / 65536)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_w7_dim400 :
    ∀ k, 1 ≤ k → k ≤ 400 →
      progBkzHermiteBound gammaBarRatBlich (99 / 100) k 46 252 47 42 ≤ (4794 : ℝ) / 1 := by
  have hN1 : bkzNGS 400 46 = 21 := by decide
  have hN2 : bkzNGS 400 47 = 20 := by decide
  have hc1 : (1 - 1 / (21 : ℝ)) ^ 252 ≤ ((5 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 21) (T := 252) (by omega)
      (rLog := 6395 / 131072) (cT_hi := 5 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (20 : ℝ)) ^ 42 ≤ ((121621 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 20) (T := 42) (by omega)
      (rLog := 6723 / 131072) (cT_hi := 121621 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := progBkzHermiteBound_two_le_rat (n := 400) (β₁ := 46) (T₁ := 252) (β₂ := 47) (T₂ := 42)
    (gammaNum := 4794) (gammaDen := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) betaCertBlich_46 betaCertBlich_47 muLo_blich_47 (by norm_num)
    (c1_hi := 5 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
    (c2_hi := 121621 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
    10 5 (by omega) (277707 / 32768)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_w7_dim320 :
    ∀ k, 1 ≤ k → k ≤ 320 →
      progBkzHermiteBound gammaBarRatBlich (99 / 100) k 46 168 47 122 ≤ (873 : ℝ) / 1 := by
  have hN1 : bkzNGS 320 46 = 14 := by decide
  have hN2 : bkzNGS 320 47 = 13 := by decide
  have hc1 : (1 - 1 / (14 : ℝ)) ^ 168 ≤ ((5 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 14) (T := 168) (by omega)
      (rLog := 9713 / 131072) (cT_hi := 5 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (13 : ℝ)) ^ 122 ≤ ((61 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 13) (T := 122) (by omega)
      (rLog := 10491 / 131072) (cT_hi := 61 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := progBkzHermiteBound_two_le_rat (n := 320) (β₁ := 46) (T₁ := 168) (β₂ := 47) (T₂ := 122)
    (gammaNum := 873) (gammaDen := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) betaCertBlich_46 betaCertBlich_47 muLo_blich_47 (by norm_num)
    (c1_hi := 5 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
    (c2_hi := 61 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
    10 5 (by omega) (443797 / 65536)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_w7_dim256 :
    ∀ k, 1 ≤ k → k ≤ 256 →
      progBkzHermiteBound gammaBarRatBlich (99 / 100) k 46 0 47 108 ≤ (2262 : ℝ) / 10 := by
  have hN2 : bkzNGS 256 47 = 9 := by decide
  have hc2 : (1 - 1 / (9 : ℝ)) ^ 108 ≤ ((1 / 262144 : Rat) : ℝ) :=
    cT_cert_log (N := 9) (T := 108) (by omega)
      (rLog := 7719 / 65536) (cT_hi := 1 / 262144) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := progBkzHermiteBound_single_le_rat (n := 256) (β₁ := 46) (β₂ := 47) (T₂ := 108)
    (gammaNum := 2262) (gammaDen := 10)
    (by omega) (by omega) (by omega) (by omega) betaCertBlich_47
    (c2_hi := 1 / 262144) (by norm_num) (by rw [hN2]; exact hc2)
    10 5 (by omega) (177639 / 32768)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_w7_dim224 :
    ∀ k, 1 ≤ k → k ≤ 224 →
      progBkzHermiteBound gammaBarRatBlich (99 / 100) k 47 84 48 1 ≤ (11433 : ℝ) / 100 := by
  have hN1 : bkzNGS 224 47 = 7 := by decide
  have hN2 : bkzNGS 224 48 = 7 := by decide
  have hc1 : (1 - 1 / (7 : ℝ)) ^ 84 ≤ ((3 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 7) (T := 84) (by omega)
      (rLog := 5051 / 32768) (cT_hi := 3 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (7 : ℝ)) ^ 1 ≤ ((224695 / 262144 : Rat) : ℝ) := by
    norm_num
  have h := progBkzHermiteBound_two_le_rat (n := 224) (β₁ := 47) (T₁ := 84) (β₂ := 48) (T₂ := 1)
    (gammaNum := 11433) (gammaDen := 100)
    (by omega) (by omega) (by omega) (by omega) (by omega) betaCertBlich_47 betaCertBlich_48 muLo_blich_48 (by norm_num)
    (c1_hi := 3 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
    (c2_hi := 224695 / 262144) (by norm_num) (by rw [hN2]; exact hc2)
    10 5 (by omega) (155289 / 32768)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_w7_dim208 :
    ∀ k, 1 ≤ k → k ≤ 208 →
      progBkzHermiteBound gammaBarRatBlich (99 / 100) k 47 84 48 1 ≤ (8158 : ℝ) / 100 := by
  have hN1 : bkzNGS 208 47 = 7 := by decide
  have hN2 : bkzNGS 208 48 = 6 := by decide
  have hc1 : (1 - 1 / (7 : ℝ)) ^ 84 ≤ ((3 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 7) (T := 84) (by omega)
      (rLog := 5051 / 32768) (cT_hi := 3 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (6 : ℝ)) ^ 1 ≤ ((436907 / 524288 : Rat) : ℝ) := by
    norm_num
  have h := progBkzHermiteBound_two_le_rat (n := 208) (β₁ := 47) (T₁ := 84) (β₂ := 48) (T₂ := 1)
    (gammaNum := 8158) (gammaDen := 100)
    (by omega) (by omega) (by omega) (by omega) (by omega) betaCertBlich_47 betaCertBlich_48 muLo_blich_48 (by norm_num)
    (c1_hi := 3 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
    (c2_hi := 436907 / 524288) (by norm_num) (by rw [hN2]; exact hc2)
    10 5 (by omega) (288459 / 65536)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_w7_dim192 :
    ∀ k, 1 ≤ k → k ≤ 192 →
      progBkzHermiteBound gammaBarRatBlich (99 / 100) k 47 72 48 2 ≤ (5790 : ℝ) / 100 := by
  have hN1 : bkzNGS 192 47 = 6 := by decide
  have hN2 : bkzNGS 192 48 = 6 := by decide
  have hc1 : (1 - 1 / (6 : ℝ)) ^ 72 ≤ ((3 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 6) (T := 72) (by omega)
      (rLog := 23897 / 131072) (cT_hi := 3 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (6 : ℝ)) ^ 2 ≤ ((364089 / 524288 : Rat) : ℝ) := by
    norm_num
  have h := progBkzHermiteBound_two_le_rat (n := 192) (β₁ := 47) (T₁ := 72) (β₂ := 48) (T₂ := 2)
    (gammaNum := 5790) (gammaDen := 100)
    (by omega) (by omega) (by omega) (by omega) (by omega) betaCertBlich_47 betaCertBlich_48 muLo_blich_48 (by norm_num)
    (c1_hi := 3 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
    (c2_hi := 364089 / 524288) (by norm_num) (by rw [hN2]; exact hc2)
    10 5 (by omega) (265991 / 65536)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_w7_dim160 :
    ∀ k, 1 ≤ k → k ≤ 160 →
      progBkzHermiteBound gammaBarRatBlich (99 / 100) k 47 48 48 5 ≤ (2909 : ℝ) / 100 := by
  have hN1 : bkzNGS 160 47 = 4 := by decide
  have hN2 : bkzNGS 160 48 = 4 := by decide
  have hc1 : (1 - 1 / (4 : ℝ)) ^ 48 ≤ ((1 / 524288 : Rat) : ℝ) :=
    cT_cert_log (N := 4) (T := 48) (by omega)
      (rLog := 37707 / 131072) (cT_hi := 1 / 524288) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (4 : ℝ)) ^ 5 ≤ ((243 / 1024 : Rat) : ℝ) := by
    norm_num
  have h := progBkzHermiteBound_two_le_rat (n := 160) (β₁ := 47) (T₁ := 48) (β₂ := 48) (T₂ := 5)
    (gammaNum := 2909) (gammaDen := 100)
    (by omega) (by omega) (by omega) (by omega) (by omega) betaCertBlich_47 betaCertBlich_48 muLo_blich_48 (by norm_num)
    (c1_hi := 1 / 524288) (by norm_num) (by rw [hN1]; exact hc1)
    (c2_hi := 243 / 1024) (by norm_num) (by rw [hN2]; exact hc2)
    10 5 (by omega) (220879 / 65536)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_w7_dim128 :
    ∀ k, 1 ≤ k → k ≤ 128 →
      progBkzHermiteBound gammaBarRatBlich (99 / 100) k 47 36 48 15 ≤ (1489 : ℝ) / 100 := by
  have hN1 : bkzNGS 128 47 = 3 := by decide
  have hN2 : bkzNGS 128 48 = 3 := by decide
  have hc1 : (1 - 1 / (3 : ℝ)) ^ 36 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 3) (T := 36) (by omega)
      (rLog := 53145 / 131072) (cT_hi := 1 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (3 : ℝ)) ^ 15 ≤ ((2395 / 1048576 : Rat) : ℝ) := by
    norm_num
  have h := progBkzHermiteBound_two_le_rat (n := 128) (β₁ := 47) (T₁ := 36) (β₂ := 48) (T₂ := 15)
    (gammaNum := 1489) (gammaDen := 100)
    (by omega) (by omega) (by omega) (by omega) (by omega) betaCertBlich_47 betaCertBlich_48 muLo_blich_48 (by norm_num)
    (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
    (c2_hi := 2395 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
    10 5 (by omega) (88485 / 32768)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_w7_dim96 :
    ∀ k, 1 ≤ k → k ≤ 96 →
      progBkzHermiteBound gammaBarRatBlich (99 / 100) k 47 36 48 36 ≤ (774 : ℝ) / 100 := by
  have hN1 : bkzNGS 96 47 = 3 := by decide
  have hN2 : bkzNGS 96 48 = 3 := by decide
  have hc1 : (1 - 1 / (3 : ℝ)) ^ 36 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 3) (T := 36) (by omega)
      (rLog := 53145 / 131072) (cT_hi := 1 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (3 : ℝ)) ^ 36 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 3) (T := 36) (by omega)
      (rLog := 53145 / 131072) (cT_hi := 1 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := progBkzHermiteBound_two_le_rat (n := 96) (β₁ := 47) (T₁ := 36) (β₂ := 48) (T₂ := 36)
    (gammaNum := 774) (gammaDen := 100)
    (by omega) (by omega) (by omega) (by omega) (by omega) betaCertBlich_47 betaCertBlich_48 muLo_blich_48 (by norm_num)
    (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
    (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
    10 5 (by omega) (134105 / 65536)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_w7_dim64 :
    ∀ k, 1 ≤ k → k ≤ 64 →
      progBkzHermiteBound gammaBarRatBlich (99 / 100) k 47 0 48 24 ≤ (409 : ℝ) / 100 := by
  have hN2 : bkzNGS 64 48 = 2 := by decide
  have hc2 : (1 - 1 / (2 : ℝ)) ^ 24 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 2) (T := 24) (by omega)
      (rLog := 90851 / 131072) (cT_hi := 1 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := progBkzHermiteBound_single_le_rat (n := 64) (β₁ := 47) (β₂ := 48) (T₂ := 24)
    (gammaNum := 409) (gammaDen := 100)
    (by omega) (by omega) (by omega) (by omega) betaCertBlich_48
    (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
    10 5 (by omega) (92231 / 65536)
    (by omega) (by norm_num [gammaBarRatBlich]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h


#print axioms progBkzRunRel_hermiteShortVector_blich_gs
#print axioms det_natAbs_lt_hlLimbs
#print axioms target_w7_dim1024
#print axioms target_w7_dim896
#print axioms target_w7_dim768
#print axioms target_w7_dim640
#print axioms target_w7_dim512
#print axioms target_w7_dim400
#print axioms target_w7_dim320
#print axioms target_w7_dim256
#print axioms target_w7_dim224
#print axioms target_w7_dim208
#print axioms target_w7_dim192
#print axioms target_w7_dim160
#print axioms target_w7_dim128
#print axioms target_w7_dim96
#print axioms target_w7_dim64

end HermiteSVP.Bkz

set_option autoImplicit false
set_option maxRecDepth 5000000
set_option maxHeartbeats 8000000

namespace HermiteSVP.Gen.FPSlideDualCerts64CutBase

open HermiteSVP.Bkz.Theta3Convex HermiteSVP.Gen.FPSlideDualCut106

def nodeCap64Cut : Nat := 87309057187575715633130026011988080628820473118823761436313

def rootBox : List RootBound106 :=
[
  ⟨531818706,697650557,.lllZero,.dualHiBeta⟩,
  ⟨527420599,696831561,.tele ⟨0,[(3,50000)],[],[],[]⟩,.dualHiBeta⟩,
  ⟨523749005,696003524,.p0DualLo,.dualHiBeta⟩,
  ⟨520565703,695166172,.p0DualLo,.dualHiBeta⟩,
  ⟨517721373,694319285,.p0DualLo,.dualHiBeta⟩,
  ⟨515148438,693483469,.p0DualLo,.dualHiBeta⟩,
  ⟨512796725,692616700,.p0DualLo,.dualHiBeta⟩,
  ⟨510630001,691739608,.p0DualLo,.dualHiBeta⟩,
  ⟨508619189,690851931,.p0DualLo,.dualHiBeta⟩,
  ⟨506749235,689953328,.p0DualLo,.dualHiBeta⟩,
  ⟨504996681,689065989,.p0DualLo,.dualHiBeta⟩,
  ⟨503341214,688144587,.p0DualLo,.dualHiBeta⟩,
  ⟨501775236,687211278,.p0DualLo,.dualHiBeta⟩,
  ⟨500289136,686265727,.p0DualLo,.dualHiBeta⟩,
  ⟨498875099,685341863,.p0DualLo,.dualHiBeta⟩,
  ⟨497525676,684388791,.p0DualLo,.dualHiBeta⟩,
  ⟨496234659,683370276,.p0DualLo,.dualHiBeta⟩,
  ⟨495011753,682392247,.p0DualLo,.dualHiBeta⟩,
  ⟨493839392,681387680,.p0DualLo,.dualHiBeta⟩,
  ⟨492700320,680345929,.p0DualLo,.dualHiBeta⟩,
  ⟨491602033,679329966,.p0DualLo,.dualHiBeta⟩,
  ⟨490541977,678253768,.p0DualLo,.dualHiBeta⟩,
  ⟨489517339,677212915,.p0DualLo,.dualHiBeta⟩,
  ⟨488525433,676097584,.p0DualLo,.dualHiBeta⟩,
  ⟨487564586,675003368,.p0DualLo,.dualHiBeta⟩,
  ⟨486632361,673880269,.p0DualLo,.dualHiBeta⟩,
  ⟨485726885,672736250,.p0DualLo,.dualHiBeta⟩,
  ⟨484871797,671576220,.p0DualLo,.dualHiBeta⟩,
  ⟨484039292,670391809,.p0DualLo,.dualHiBeta⟩,
  ⟨483209761,669181807,.p0DualLo,.dualHiBeta⟩,
  ⟨482404035,667952787,.p0DualLo,.dualHiBeta⟩,
  ⟨481615843,666700004,.p0DualLo,.dualHiBeta⟩,
  ⟨480846400,665422585,.p0DualLo,.dualHiBeta⟩,
  ⟨480091306,664121296,.p0DualLo,.dualHiBeta⟩,
  ⟨479353739,662787540,.p0DualLo,.dualHiBeta⟩,
  ⟨478639898,661449581,.p0DualLo,.dualHiBeta⟩,
  ⟨477941013,660056112,.p0DualLo,.dualHiBeta⟩,
  ⟨477254789,658630621,.p0DualLo,.dualHiBeta⟩,
  ⟨476594890,657171363,.p0DualLo,.dualHiBeta⟩,
  ⟨475919599,655676146,.p0DualLo,.dualHiBeta⟩,
  ⟨475277237,654142489,.p0DualLo,.dualHiBeta⟩,
  ⟨474651486,652568784,.p0DualLo,.dualHiBeta⟩,
  ⟨474031317,650951231,.p0DualLo,.dualHiBeta⟩,
  ⟨473424867,649287929,.p0DualLo,.dualHiBeta⟩,
  ⟨472811613,647574933,.p0DualLo,.dualHiBeta⟩,
  ⟨472243449,645820094,.p0DualLo,.dualHiBeta⟩,
  ⟨471642767,643992949,.p0DualLo,.dualHiBeta⟩,
  ⟨471051320,642103507,.p0DualLo,.dualHiBeta⟩,
  ⟨470537092,640146472,.p0DualLo,.dualHiBeta⟩,
  ⟨470012831,638115270,.p0DualLo,.dualHiBeta⟩,
  ⟨469463455,636002634,.p0DualLo,.dualHiBeta⟩,
  ⟨468922990,633800704,.p0DualLo,.dualHiBeta⟩,
  ⟨468413671,631499187,.p0DualLo,.dualHiBeta⟩,
  ⟨467911889,629090878,.p0DualLo,.dualHiBeta⟩,
  ⟨467395749,626549969,.p0DualLo,.dualHiBeta⟩,
  ⟨466887460,623866214,.p0DualLo,.dualHiBeta⟩,
  ⟨466386767,621017937,.p0DualLo,.dualHiBeta⟩,
  ⟨465914372,617976849,.p0DualLo,.dualHiBeta⟩,
  ⟨465448489,614708724,.p0DualLo,.dualHiBeta⟩,
  ⟨464968740,611162165,.p0DualLo,.dualHiBeta⟩,
  ⟨464495803,607272538,.p0DualLo,.dualHiBeta⟩,
  ⟨464029466,602874431,.p0DualLo,.dualHiBeta⟩,
  ⟨463588978,597822225,.p0DualLo,.dualHiBeta⟩,
  ⟨462798273,615146271,.p0DualLo,.dualHiTrim⟩,
  ⟨457746067,614052055,.dualLoBeta,.dualHiTrim⟩,
  ⟨453347960,612928956,.dualLoBeta,.dualHiTrim⟩,
  ⟨449458333,611784937,.dualLoBeta,.dualHiTrim⟩,
  ⟨445911774,610624907,.dualLoBeta,.dualHiTrim⟩,
  ⟨442643649,609440496,.dualLoBeta,.dualHiTrim⟩,
  ⟨439602561,608230494,.dualLoBeta,.dualHiTrim⟩,
  ⟨437348067,607001474,.pbDualLo,.dualHiTrim⟩,
  ⟨435337255,605748691,.pbDualLo,.dualHiTrim⟩,
  ⟨433467301,604471272,.pbDualLo,.dualHiTrim⟩,
  ⟨431714747,603169983,.pbDualLo,.dualHiTrim⟩,
  ⟨430059280,601836227,.pbDualLo,.dualHiTrim⟩,
  ⟨428493302,600498268,.pbDualLo,.dualHiTrim⟩,
  ⟨427007202,599104799,.pbDualLo,.dualHiTrim⟩,
  ⟨425593165,597679308,.pbDualLo,.dualHiTrim⟩,
  ⟨424243742,596220050,.pbDualLo,.dualHiTrim⟩,
  ⟨422952725,594724833,.pbDualLo,.dualHiTrim⟩,
  ⟨421729819,593191176,.pbDualLo,.dualHiTrim⟩,
  ⟨420557458,591617471,.pbDualLo,.dualHiTrim⟩,
  ⟨419418386,589999918,.pbDualLo,.dualHiTrim⟩,
  ⟨418320099,588336616,.pbDualLo,.dualHiTrim⟩,
  ⟨417260043,586623620,.pbDualLo,.dualHiTrim⟩,
  ⟨416235405,584868781,.pbDualLo,.dualHiTrim⟩,
  ⟨415243499,583041636,.pbDualLo,.dualHiTrim⟩,
  ⟨414282652,581152194,.pbDualLo,.dualHiTrim⟩,
  ⟨413350427,579195159,.pbDualLo,.dualHiTrim⟩,
  ⟨412444951,577163957,.pbDualLo,.dualHiTrim⟩,
  ⟨411589863,575051321,.pbDualLo,.dualHiTrim⟩,
  ⟨410757358,572849391,.pbDualLo,.dualHiTrim⟩,
  ⟨409927827,570547874,.pbDualLo,.dualHiTrim⟩,
  ⟨409122101,568139565,.pbDualLo,.dualHiTrim⟩,
  ⟨408333909,565598656,.pbDualLo,.dualHiTrim⟩,
  ⟨407564466,562914901,.pbDualLo,.dualHiTrim⟩,
  ⟨406809372,560066624,.pbDualLo,.dualHiTrim⟩,
  ⟨406071805,557025536,.pbDualLo,.dualHiTrim⟩,
  ⟨405357964,553757411,.pbDualLo,.dualHiTrim⟩,
  ⟨404659079,550210852,.pbDualLo,.dualHiTrim⟩,
  ⟨403972855,546321225,.pbDualLo,.dualHiTrim⟩,
  ⟨403312956,541923118,.pbDualLo,.lllZero⟩,
  ⟨402637665,536870912,.pbDualLo,.lllZero⟩
]

theorem rootBox_ok :
    checkRootBoxList106 104 64 104 5052206 136500 100000 1 rootBox = true := by
  decide

theorem checkSecantCutTree106_split {s b1 pbCap lllNat slackNat nodeCap : Nat}
    {rootBox : List RootBound106} {cuts : List (Nat × Bool × Nat)}
    {j cutNat : Nat} {leT geT : SecantCutTree}
    (hj1 : Nat.ble 1 j = true) (hjs : Nat.blt j s = true)
    (hle : checkSecantCutTree106 s b1 pbCap lllNat slackNat nodeCap rootBox ((j, true, cutNat) :: cuts) leT = true)
    (hge : checkSecantCutTree106 s b1 pbCap lllNat slackNat nodeCap rootBox ((j, false, cutNat) :: cuts) geT = true) :
    checkSecantCutTree106 s b1 pbCap lllNat slackNat nodeCap rootBox cuts (.split j cutNat leT geT) = true := by
  simp [checkSecantCutTree106, hj1, hjs, hle, hge]

end HermiteSVP.Gen.FPSlideDualCerts64CutBase
