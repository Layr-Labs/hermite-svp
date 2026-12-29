import Submission.Tower.FullStep0S8Primal

/-!
# Core-10 Prefix-Freezing Helpers for `fpS8Dual28Code` (`FullStep0S8DualSub`)

Exports `S8DualCoreInv`, `s8DualCoreInv_mem`, `step0_bStar_eq_of_unit_row_comb`,
`step0_s8Dual_rel_pair`, `step0_s8Dual_sub_pre`, `step0_s8Dual_pres_head`, and
`step0_s8Dual_sr_step` for `FullStep0S8Dual`.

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

theorem s8d_siegel_18_le_256 : (136 / 100 : ℚ) ^ 18 ≤ (2 : ℚ) ^ 8 := by
  have hnat : 136 ^ 18 ≤ 256 * 100 ^ 18 := by decide
  have hq : (136 : ℚ) ^ 18 ≤ (2 : ℚ) ^ 8 * (100 : ℚ) ^ 18 := by exact_mod_cast hnat
  rw [div_pow, div_le_iff₀ (by positivity)]; exact hq

theorem s8d_1002_siegel_27_le_4096 : (1002 / 1000 : ℚ) * (136 / 100 : ℚ) ^ 27 ≤ (2 : ℚ) ^ 12 := by
  have hnat : 1002 * 136 ^ 27 ≤ 4096 * 1000 * 100 ^ 27 := by decide
  have hq : (1002 : ℚ) * (136 : ℚ) ^ 27 ≤ (2 : ℚ) ^ 12 * (1000 : ℚ) * (100 : ℚ) ^ 27 := by exact_mod_cast hnat
  rw [div_pow, div_mul_div_comm, div_le_iff₀ (by positivity)]
  linarith only [hq]

/-- If `Bf` agrees with `B1` on all rows `≠ r0`, `Bf[r0] = ∑_{j ≤ r0} cs_j B1[j]`,
and `(Matrix.of Bf).det = (Matrix.of B1).det ≠ 0`, then `bStar Bf u = bStar B1 u` for all `u ≤ r0`. -/
theorem step0_bStar_eq_of_unit_row_comb {k r0 : Nat} {B1 Bf : Fin k → Fin k → Int}
    (hr0 : r0 < k) (hdet1 : (Matrix.of B1).det ≠ 0) (hdet_eq : (Matrix.of Bf).det = (Matrix.of B1).det)
    (hfix : ∀ r (hr : r < k), r ≠ r0 → Bf ⟨r, hr⟩ = B1 ⟨r, hr⟩)
    (cs : Fin k → Int) (hcs0 : ∀ j : Fin k, r0 < j.val → cs j = 0)
    (hcs : ∀ col : Fin k, Bf ⟨r0, hr0⟩ col = ∑ j : Fin k, cs j * B1 j col) :
    ∀ u (hu : u ≤ r0), bStar Bf u (by omega) = bStar B1 u (by omega) := by
  have hdetf : (Matrix.of Bf).det ≠ 0 := by rw [hdet_eq]; exact hdet1
  have hpre : ∀ j (hj : j < r0), bStar Bf j (by omega) = bStar B1 j (by omega) := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ihj =>
      intro hj; funext col; rw [bStar, bStar]; dsimp only
      rw [congrFun (hfix j (by omega) (by omega)) col]; congr 1
      refine Finset.sum_congr rfl fun j' _ => ?_
      have hr : (fun c => (Bf ⟨j, by omega⟩ c : ℚ)) = fun c => (B1 ⟨j, by omega⟩ c : ℚ) :=
        funext fun c => by rw [congrFun (hfix j (by omega) (by omega)) c]
      rw [ihj j'.val j'.isLt (by omega), hr]
  intro u hu
  by_cases hlt : u < r0
  · exact hpre u hlt
  · have hue : u = r0 := by omega
    subst u
    have hcs_1 : cs ⟨r0, hr0⟩ = 1 := by
      let M : Matrix (Fin k) (Fin k) Int := (1 : Matrix (Fin k) (Fin k) Int).updateRow ⟨r0, hr0⟩ cs
      have hMB : Matrix.of Bf = M * Matrix.of B1 := by
        ext r col; simp only [Matrix.mul_apply, Matrix.of_apply, M]
        by_cases hr : r = ⟨r0, hr0⟩
        · subst hr; simp only [Matrix.updateRow_self]; exact hcs col
        · simp only [Matrix.updateRow_ne hr, Matrix.one_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          exact congrFun (hfix r.val r.isLt (fun h => hr (Fin.ext h))) col
      have hM_det : M.det = cs ⟨r0, hr0⟩ := by
        rw [Matrix.det_of_lowerTriangular M (fun i j hij => by
          have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
          dsimp only [M]
          by_cases hi : i = ⟨r0, hr0⟩
          · subst hi; rw [Matrix.updateRow_self]; exact hcs0 j (by have := Fin.lt_def.mp hij'; omega)
          · rw [Matrix.updateRow_ne hi]; exact Matrix.one_apply_ne (Fin.ne_of_lt hij'))]
        rw [Finset.prod_eq_single (⟨r0, hr0⟩ : Fin k)]
        · dsimp only [M]; rw [Matrix.updateRow_self]
        · intro i _ hi; dsimp only [M]; rw [Matrix.updateRow_ne hi, Matrix.one_apply_eq]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hd := hdet_eq
      rw [hMB, Matrix.det_mul, hM_det] at hd
      exact mul_right_cancel₀ hdet1 (by linarith only [hd])
    let diff : Fin k → ℚ := fun col => bStar Bf r0 hr0 col - bStar B1 r0 hr0 col
    have hdo : ∀ j (hj : j < k), gsDot diff (bStar B1 j hj) = 0 := fun j hj => by
      by_cases hjt : j < r0
      · unfold gsDot; dsimp only [diff]; simp_rw [sub_mul, Finset.sum_sub_distrib]
        have h1 := (bStar_props Bf hdetf r0 hr0).1 j hjt
        have h2 := (bStar_props B1 hdet1 r0 hr0).1 j hjt
        unfold gsDot at h1 h2
        rw [← hpre j hjt, h1, hpre j hjt, h2, sub_self]
      · unfold gsDot; dsimp only [diff]; simp_rw [sub_mul, Finset.sum_sub_distrib]
        have hb_exp : ∀ col, bStar Bf r0 hr0 col = (Bf ⟨r0, hr0⟩ col : ℚ) -
            ∑ j' : Fin r0, gsMuQ Bf r0 j'.val hr0 (by omega) * bStar B1 j'.val (by omega) col := fun col => by
          have := row_eq_bStar_add_sum Bf hr0 col
          have hs : ∑ j' : Fin r0, gsMuQ Bf r0 j'.val hr0 (by omega) * bStar Bf j'.val (by omega) col =
              ∑ j' : Fin r0, gsMuQ Bf r0 j'.val hr0 (by omega) * bStar B1 j'.val (by omega) col :=
            Finset.sum_congr rfl fun j' _ => by rw [hpre j'.val j'.isLt]
          linarith only [this, hs]
        simp_rw [hb_exp, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
        have hz1 : ∑ j' : Fin r0, ∑ col : Fin k, gsMuQ Bf r0 j'.val hr0 (by omega) *
            bStar B1 j'.val (by omega) col * bStar B1 j hj col = 0 :=
          Finset.sum_eq_zero fun j' _ => by
            simp_rw [mul_assoc, ← Finset.mul_sum]
            have h := (bStar_props B1 hdet1 j hj).1 j'.val (by omega); unfold gsDot at h
            rw [Finset.sum_congr rfl fun col _ => mul_comm _ _, h, mul_zero]
        rw [hz1, sub_zero]
        have hbf_dot : ∑ col : Fin k, (Bf ⟨r0, hr0⟩ col : ℚ) * bStar B1 j hj col =
            ∑ col : Fin k, bStar B1 r0 hr0 col * bStar B1 j hj col := by
          have hcs_cast : ∀ col, (Bf ⟨r0, hr0⟩ col : ℚ) = ∑ r' : Fin k, (cs r' : ℚ) * (B1 r' col : ℚ) := fun col => by
            rw [hcs col]; simp only [Int.cast_sum, Int.cast_mul]
          simp_rw [hcs_cast, Finset.sum_mul]; rw [Finset.sum_comm]
          rw [Finset.sum_eq_single (⟨r0, hr0⟩ : Fin k)
            (fun r' _ hr' => by
              simp_rw [mul_assoc, ← Finset.mul_sum]
              by_cases hgt : r0 < r'.val
              · rw [hcs0 r' hgt, Int.cast_zero, zero_mul]
              · have hlt' : r'.val < j := by have : r'.val ≠ r0 := fun h => hr' (Fin.ext h); omega
                change (cs r' : ℚ) * gsDot (fun col => (B1 ⟨r'.val, r'.isLt⟩ col : ℚ)) (bStar B1 j hj) = 0
                rw [gsDot_row_bStar_of_lt hdet1 hlt' hj, mul_zero])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp_rw [mul_assoc, ← Finset.mul_sum, hcs_1, Int.cast_one, one_mul]
          by_cases hje : j = r0
          · subst hje; exact gsDot_row_bStar_self hdet1 hr0
          · have hlt' : r0 < j := by omega
            rw [show (∑ col : Fin k, (B1 ⟨r0, hr0⟩ col : ℚ) * bStar B1 j hj col) = 0 from
              gsDot_row_bStar_of_lt hdet1 hlt' hj]
            symm; have h := (bStar_props B1 hdet1 j hj).1 r0 hlt'; unfold gsDot at h
            rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]; exact h
        linarith only [hbf_dot]
    have hdz : diff = 0 := by
      have hmul0 : (Matrix.of (fun r c : Fin k => (B1 r c : ℚ))).mulVec diff = 0 := by
        funext j; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
        have hrow := row_eq_bStar_add_sum B1 j.isLt
        simp_rw [hrow, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
        have h1 : ∑ col : Fin k, bStar B1 j.val j.isLt col * diff col = 0 := by
          have := hdo j.val j.isLt; unfold gsDot at this; rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]; exact this
        have h2 : ∑ u' : Fin j.val, ∑ col : Fin k, gsMuQ B1 j.val u'.val j.isLt (by omega) * bStar B1 u'.val (by omega) col * diff col = 0 :=
          Finset.sum_eq_zero fun u' _ => by
            simp_rw [mul_assoc, ← Finset.mul_sum]
            have := hdo u'.val (by omega); unfold gsDot at this; rw [Finset.sum_congr rfl fun col _ => mul_comm _ _, this, mul_zero]
        rw [h1, h2, add_zero]
      have hdetQ : (Matrix.of (fun r c : Fin k => (B1 r c : ℚ))).det ≠ 0 := by
        have hcast : (Matrix.of (fun r c : Fin k => (B1 r c : ℚ))).det = ((Matrix.of B1).det : ℚ) := by
          change ((Matrix.of B1).map (Int.castRingHom ℚ)).det = _; exact (RingHom.map_det (Int.castRingHom ℚ) (Matrix.of B1)).symm
        rw [hcast]; exact_mod_cast hdet1
      have hinv := congrArg ((Matrix.of (fun r c : Fin k => (B1 r c : ℚ)))⁻¹.mulVec) hmul0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetQ), Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      exact hinv
    funext col; have h0 := congrFun hdz col; dsimp only [diff, Pi.zero_apply] at h0; linarith only [h0]

/-- Core-10 Prefix-Freezing invariant for `fpS8Dual28Code` (`0 ≤ t ≤ q - 10`). -/
def S8DualCoreInv (sb k a q : Nat) (haq : a + q ≤ k) (B_init : Fin k → Fin k → Int)
    (G : Nat → ℚ) (s0 : State) (t : Nat) (s : State) : Prop :=
  let B := stateToMat sb k B_init s
  SameRowBlock a q B_init B ∧
  |(Matrix.of B).det| = |(Matrix.of B_init).det| ∧
  (∀ r (hr : r < k) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = B ⟨r, hr⟩ ⟨c, hc⟩) ∧
  (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213) ∧
  (∀ r (hr : r < k), rowSqS B r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
  (∀ r (hr : r < k), ∀ c : Fin k, |(B ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
  FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
    (fun i => getS s (dEntryAddr sb i) 14) a 384 0 (136 / 100) G ∧
  FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
    (fun i => getS s (dEntryAddr sb i) 14) (a + min t (q - 10)) 384 0 (136 / 100)
    (step0GEnv B a (min t (q - 10)) (by omega) G) ∧
  (∀ l, l < t → l < q - 10 →
    gsSq (rowToCol B) (a + l) ≤ ((hmCeil100k (q - l) : ℝ) / 100000) ^ 2 *
      (∏ i ∈ Finset.range (q - l), gsSq (rowToCol B) (a + l + i)) ^ ((1 : ℝ) / ((q - l : Nat) : ℝ))) ∧
  (∀ l (_ : l < t) (_ : l < q - 16), ∃ B_lll : Fin k → Fin k → Int,
    (Matrix.of B_lll).det ≠ 0 ∧ SameRowBlock (a + l) (q - l) B_lll B ∧
    (∀ r (hr : r + 1 < q - l), gsSqQ B_lll (a + l + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + l + r + 1) (by omega)) ∧
    gsSqQ B (a + l) (by omega) ≤ (1002 / 1000 : ℚ) * gsSqQ B_lll (a + l) (by omega)) ∧
  (∀ l (_ : q - 16 ≤ l) (_ : l < t) (_ : l < q - 10), ∀ B' : Fin k → Fin k → Int,
    (Matrix.of B').det ≠ 0 →
    (∀ i : Fin k, i.val < a + l + 1 → B' i = B i) →
    (∃ c : Fin k → Int, (∀ j : Fin k, a + q ≤ j.val → c j = 0) ∧
      ∀ col : Fin k, B' ⟨a + l + 1, by omega⟩ col = ∑ j : Fin k, c j * B j col) →
    gsSqQ B (a + l) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B' (a + l + 1) (by omega)) ∧
  (∀ l (_ : l < t) (_ : l < q - 10), gsSqQ B (a + l) (by omega) ≤ (2 : ℚ) ^ 119) ∧
  DMUPrefixEq sb a s0 s

theorem s8DualCoreInv_mem {sb k a q : Nat} {haq : a + q ≤ k} {B_init : Fin k → Fin k → Int}
    {G : Nat → ℚ} {s0 : State} {t : Nat} {s1 s2 : State}
    (hmem : s1.mem = s2.mem) (hI : S8DualCoreInv sb k a q haq B_init G s0 t s1) :
    S8DualCoreInv sb k a q haq B_init G s0 t s2 := by
  have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
    dsimp only [stateToMat]; split_ifs
    · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    · rfl
  have hM' : (fun i j => getS s2 (muTriAddr sb i j) 7) = fun i j => getS s1 (muTriAddr sb i j) 7 :=
    funext fun i => funext fun j => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
  have hD' : (fun i => getS s2 (dEntryAddr sb i) 14) = fun i => getS s1 (dEntryAddr sb i) 14 :=
    funext fun i => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hI
  dsimp only [S8DualCoreInv]; rw [hB, hM', hD']
  exact ⟨h1, h2, fun r hr c hc => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]).trans (h3 r hr c hc),
    h4, h5, h6, h7, h8, h9, h10, h11, h12, dmuPrefixEq_of_mem hmem h13⟩

/-- Pairwise ratio `gsSqQ B' (a + s) ≤ 2^33 * (136/100)^(u - s) * gsSqQ B' (a + u)` for `s ≤ u ≤ t`
and ANY sub-block `B'` agreeing with `B` on `< a + t`. -/
theorem step0_s8Dual_rel_pair {k a q t : Nat} {B B' : Fin k → Fin k → Int}
    (hq17 : 17 ≤ q) (hq28 : q ≤ 28) (haq : a + q ≤ k) (ht : t ≤ q - 10)
    (hdetB : (Matrix.of B).det ≠ 0) (hdetB' : (Matrix.of B').det ≠ 0)
    (hfix' : ∀ i : Fin k, i.val < a + t → B' i = B i)
    (hspan' : ∀ i : Fin k, a + t ≤ i.val → i.val < a + q →
      ∃ c : Fin k → Int, (∀ j : Fin k, a + q ≤ j.val → c j = 0) ∧
        ∀ col : Fin k, B' i col = ∑ j : Fin k, c j * B j col)
    (hwit : ∀ l (_ : l < t) (_ : l < q - 16), ∃ B_lll : Fin k → Fin k → Int,
      (Matrix.of B_lll).det ≠ 0 ∧ SameRowBlock (a + l) (q - l) B_lll B ∧
      (∀ r (hr : r + 1 < q - l), gsSqQ B_lll (a + l + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + l + r + 1) (by omega)) ∧
      gsSqQ B (a + l) (by omega) ≤ (1002 / 1000 : ℚ) * gsSqQ B_lll (a + l) (by omega))
    (hinter : ∀ l (_ : q - 16 ≤ l) (_ : l < t) (_ : l < q - 10), ∀ B'' : Fin k → Fin k → Int,
      (Matrix.of B'').det ≠ 0 →
      (∀ i : Fin k, i.val < a + l + 1 → B'' i = B i) →
      (∃ c : Fin k → Int, (∀ j : Fin k, a + q ≤ j.val → c j = 0) ∧
        ∀ col : Fin k, B'' ⟨a + l + 1, by omega⟩ col = ∑ j : Fin k, c j * B j col) →
      gsSqQ B (a + l) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B'' (a + l + 1) (by omega)) :
    ∀ s u (_ : s ≤ u) (_ : u ≤ t),
      gsSqQ B' (a + s) (by omega) ≤ (2 : ℚ) ^ 33 * (136 / 100 : ℚ) ^ (u - s) * gsSqQ B' (a + u) (by omega) := by
  intro s u hsu hut
  by_cases heq : s = u
  · subst heq; rw [Nat.sub_self, pow_zero, mul_one]
    have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 33 := one_le_pow₀ (by norm_num)
    have hp := (bStar_props B' hdetB' (a + s) (by omega)).2.1.le
    nlinarith only [h1, hp]
  · have hlt : s < u := by omega
    have hloop2_chain : ∀ x y (_ : q - 16 ≤ x) (_ : x ≤ y) (_ : y ≤ t),
        gsSqQ B' (a + x) (by omega) ≤ (136 / 100 : ℚ) ^ (y - x) * gsSqQ B' (a + y) (by omega) := by
      intro x y hx hxy hy
      have hind : ∀ d x' (_ : y - x' = d) (_ : q - 16 ≤ x') (_ : x' ≤ y),
          gsSqQ B' (a + x') (by omega) ≤ (136 / 100 : ℚ) ^ d * gsSqQ B' (a + y) (by omega) := by
        intro d; induction d with
        | zero =>
          intro x' hd _ hxy'; have : x' = y := by omega
          subst this; rw [pow_zero, one_mul]
        | succ d ih =>
          intro x' hd hx' hxy'
          have h1 : gsSqQ B' (a + x') (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B' (a + (x' + 1)) (by omega) := by
            have heq_l : gsSqQ B' (a + x') (by omega) = gsSqQ B (a + x') (by omega) :=
              step0_gsSq_congr_prefix hdetB hdetB' (by omega) fun i hi hir => hfix' ⟨i, hi⟩ (by dsimp only; omega)
            rw [heq_l]
            have hspan_x1 : ∃ c : Fin k → Int, (∀ j : Fin k, a + q ≤ j.val → c j = 0) ∧
                ∀ col : Fin k, B' ⟨a + x' + 1, by omega⟩ col = ∑ j : Fin k, c j * B j col := by
              by_cases hlt_t : x' + 1 < t
              · refine ⟨fun j => if j.val = a + x' + 1 then 1 else 0, fun j hj => if_neg (by omega), fun col => ?_⟩
                rw [congrFun (hfix' ⟨a + x' + 1, by omega⟩ (by dsimp only; omega)) col,
                    Finset.sum_eq_single (⟨a + x' + 1, by omega⟩ : Fin k)
                      (fun j _ hj => by dsimp only; rw [if_neg (fun h => hj (Fin.ext h)), zero_mul])
                      (fun h => absurd (Finset.mem_univ _) h)]
                dsimp only; rw [if_pos rfl, one_mul]
              · exact hspan' ⟨a + x' + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            simpa only [Nat.add_assoc] using hinter x' hx' (by omega) (by omega) B' hdetB'
              (fun i hi => hfix' i (by omega)) hspan_x1
          have h2 := ih (x' + 1) (by omega) (by omega) (by omega)
          calc gsSqQ B' (a + x') (by omega)
              ≤ (136 / 100 : ℚ) * gsSqQ B' (a + (x' + 1)) (by omega) := h1
            _ ≤ (136 / 100 : ℚ) * ((136 / 100 : ℚ) ^ d * gsSqQ B' (a + y) (by omega)) :=
                mul_le_mul_of_nonneg_left h2 (by norm_num)
            _ = (136 / 100 : ℚ) ^ (d + 1) * gsSqQ B' (a + y) (by omega) := by rw [pow_succ']; ring
      exact hind (y - x) x rfl hx hxy
    have hloop1_tel : ∀ x y (_ : x < y) (_ : y ≤ t) (_ : y ≤ q - 16),
        gsSqQ B' (a + x) (by omega) ≤ (2 : ℚ) ^ 33 * (136 / 100 : ℚ) ^ (y - x) * gsSqQ B' (a + y) (by omega) := by
      intro x y hxy hyt hy16
      exact step0_wedge_telescope_primal_sub (k := k) (a := a) (q := q) (s := x) (t := y)
        hdetB' haq hq28 hxy (by omega) (by omega) (fun l hl1 hl2 => by
          obtain ⟨Bl, hdetl, hblkl, hlovl, hlel⟩ := hwit l (by omega) (by omega)
          obtain ⟨hfixl, hspanl⟩ := step0_subBlock_comp haq (by omega : l ≤ t) (by omega : t ≤ q) hblkl hfix' hspan'
          have heql : gsSqQ B' (a + l) (by omega) = gsSqQ B (a + l) (by omega) :=
            step0_gsSq_congr_prefix hdetB hdetB' (by omega) fun i hi hir => hfix' ⟨i, hi⟩ (by dsimp only; omega)
          exact ⟨Bl, hdetl, hfixl, hspanl, hlovl, heql.symm ▸ hlel⟩)
    by_cases hu16 : u ≤ q - 16
    · exact hloop1_tel s u hlt hut hu16
    · by_cases hs16 : q - 16 ≤ s
      · have h1 := hloop2_chain s u hs16 hsu hut
        have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ 33 := one_le_pow₀ (by norm_num)
        have hnn : 0 ≤ (136 / 100 : ℚ) ^ (u - s) * gsSqQ B' (a + u) (by omega) :=
          mul_nonneg (by positivity) (bStar_props B' hdetB' (a + u) (by omega)).2.1.le
        calc gsSqQ B' (a + s) (by omega)
            ≤ (136 / 100 : ℚ) ^ (u - s) * gsSqQ B' (a + u) (by omega) := h1
          _ ≤ (2 : ℚ) ^ 33 * ((136 / 100 : ℚ) ^ (u - s) * gsSqQ B' (a + u) (by omega)) := by nlinarith only [h2, hnn]
          _ = (2 : ℚ) ^ 33 * (136 / 100 : ℚ) ^ (u - s) * gsSqQ B' (a + u) (by omega) := by ring
      · have h1 := hloop1_tel s (q - 16) (by omega) (by omega) le_rfl
        have h2 := hloop2_chain (q - 16) u le_rfl (by omega) hut
        calc gsSqQ B' (a + s) (by omega)
            ≤ (2 : ℚ) ^ 33 * (136 / 100 : ℚ) ^ (q - 16 - s) * gsSqQ B' (a + (q - 16)) (by omega) := h1
          _ ≤ (2 : ℚ) ^ 33 * (136 / 100 : ℚ) ^ (q - 16 - s) * ((136 / 100 : ℚ) ^ (u - (q - 16)) * gsSqQ B' (a + u) (by omega)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (2 : ℚ) ^ 33 * ((136 / 100 : ℚ) ^ (q - 16 - s) * (136 / 100 : ℚ) ^ (u - (q - 16))) * gsSqQ B' (a + u) (by omega) := by ring
          _ = (2 : ℚ) ^ 33 * (136 / 100 : ℚ) ^ (u - s) * gsSqQ B' (a + u) (by omega) := by
              rw [← pow_add, show (q - 16 - s) + (u - (q - 16)) = u - s by omega]

/-- Sub-block `[a + t, a + q)` preconditions (`Gt`, `Lt`, `eLast = 107`) derived from `S8DualCoreInv`. -/
theorem step0_s8Dual_sub_pre {sb k a q eLast0 t : Nat} {B_init : Fin k → Fin k → Int}
    {L_lo_sq : ℚ} {G : Nat → ℚ} {s0 s : State}
    (hk1 : 1 ≤ k) (hq17 : 17 ≤ q) (hq28 : q ≤ 28) (haq : a + q ≤ k) (ht : t ≤ q - 10)
    (heLast0 : eLast0 ≤ 107)
    (hGk_le : G k ≤ (2 : ℚ) ^ 40) (hG_const : ∀ r, a ≤ r → G r = G a)
    (hL_min : 0 < a → ∀ v, InBlockSpan B_init a (a + q) v → L_lo_sq ≤ gsSqProjQ B_init a (by omega) v)
    (hL_gap : 0 < a → gsSqQ B_init (a - 1) (by omega) * G (a - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G a)
    (hL_lb : 0 < a → (1 : ℚ) / (2 : ℚ) ^ 60 ≤ L_lo_sq)
    (hgs_last0 : ∀ B, (Matrix.of B).det ≠ 0 → SameRowBlock a q B_init B → gsSqQ B (a + q - 1) (by omega) ≤ (2 : ℚ) ^ eLast0)
    (hgs_out0 : ∀ l (hl : l < k), (l < a ∨ a + q ≤ l) → gsSqQ B_init l hl ≤ (2 : ℚ) ^ (eLast0 + 12))
    (hdet0 : (Matrix.of B_init).det ≠ 0) (hGa_ge1 : (1 : ℚ) ≤ G a)
    (hI : S8DualCoreInv sb k a q haq B_init G s0 t s) :
    let B := stateToMat sb k B_init s
    let Gt := step0GEnv B a t (by omega) G
    let Lt : ℚ := if t = 0 then L_lo_sq
      else gsSqQ B (a + t - 1) (by omega) * Gt (a + t - 1) / ((136 / 100 : ℚ) * (2 : ℚ) ^ 33 * G a)
    FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
      (fun i => getS s (dEntryAddr sb i) 14) (a + t) 384 0 (136 / 100) Gt ∧
    Gt k ≤ (2 : ℚ) ^ 73 ∧
    (∀ r, a + t ≤ r → Gt r = Gt (a + t)) ∧
    (0 < a + t → ∀ v, InBlockSpan B (a + t) (a + q) v → Lt ≤ gsSqProjQ B (a + t) (by omega) v) ∧
    (0 < a + t → gsSqQ B (a + t - 1) (by omega) * Gt (a + t - 1) ≤ (136 / 100 : ℚ) * Lt * Gt (a + t)) ∧
    (0 < a + t → (1 : ℚ) / (2 : ℚ) ^ 102 ≤ Lt) ∧
    (∀ B', (Matrix.of B').det ≠ 0 → SameRowBlock (a + t) (q - t) B B' →
      gsSqQ B' (a + t + (q - t) - 1) (by omega) ≤ (2 : ℚ) ^ 107) ∧
    (∀ l (hl : l < k), (l < a + t ∨ a + q ≤ l) → gsSqQ B l hl ≤ (2 : ℚ) ^ (107 + 12)) := by
  obtain ⟨hblk, _, _, _, _, _, hchol_a, hchol_t_min, _, hwit, hinter, hfr119, _⟩ := hI
  set B := stateToMat sb k B_init s
  set Gt := step0GEnv B a t (by omega) G
  set Lt : ℚ := if t = 0 then L_lo_sq
    else gsSqQ B (a + t - 1) (by omega) * Gt (a + t - 1) / ((136 / 100 : ℚ) * (2 : ℚ) ^ 33 * G a)
  have hmin_eq : min t (q - 10) = t := Nat.min_eq_left ht
  have hGmin : step0GEnv B a (min t (q - 10)) (by omega) G = Gt := funext fun r => by
    dsimp only [Gt]; unfold step0GEnv; simp only [hmin_eq]
  have hchol_t : FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
      (fun i => getS s (dEntryAddr sb i) 14) (a + t) 384 0 (136 / 100) Gt := by
    rw [hGmin] at hchol_t_min; rw [hmin_eq] at hchol_t_min; exact hchol_t_min
  have hGa_eq : G a = G k := (hG_const k (by omega)).symm
  have hGa_pos : 0 < G a := by linarith only [hGa_ge1]
  have hL_lb87 : 0 < a → (1 : ℚ) / (2 : ℚ) ^ 102 ≤ L_lo_sq := fun ha =>
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide : 60 ≤ 102))).trans (hL_lb ha)
  have hGt_k : Gt k ≤ (2 : ℚ) ^ 73 := by
    dsimp only [Gt]; rw [step0GEnv_ge_end (by omega) (by omega), hGa_eq]
    calc (2 : ℚ) ^ 33 * G k ≤ (2 : ℚ) ^ 33 * (2 : ℚ) ^ 40 := mul_le_mul_of_nonneg_left hGk_le (by positivity)
      _ = (2 : ℚ) ^ 73 := by rw [← pow_add]
  have hGt_const : ∀ r, a + t ≤ r → Gt r = Gt (a + t) := fun r hr => by
    dsimp only [Gt]; rw [step0GEnv_ge_end (by omega) hr, step0GEnv_ge_end (by omega) le_rfl]
  have hGt_at : Gt (a + t) = (2 : ℚ) ^ 33 * G a := step0GEnv_ge_end (by omega) le_rfl
  have hL_min_t : 0 < a + t → ∀ v, InBlockSpan B (a + t) (a + q) v → Lt ≤ gsSqProjQ B (a + t) (by omega) v := by
    intro hat v hv
    by_cases ht0 : t = 0
    · subst ht0; dsimp only [Lt]; rw [if_pos rfl]
      change InBlockSpan B a (a + q) v at hv
      change L_lo_sq ≤ gsSqProjQ B a (by omega) v
      rw [gsSqProjQ_eq_of_prefix (B1 := B_init) (by omega) (fun i hi hia => hblk.fixLeft ⟨i, hi⟩ hia)]
      exact hL_min (by omega) v (inBlockSpan_of_sameRowBlock hdet0 hchol_a.hdet haq le_rfl hblk hv)
    · dsimp only [Lt]; rw [if_neg ht0]
      obtain ⟨Bv, hdetv, hfixv, hspanv, hgsv⟩ := step0_insert_vec_subBlock hchol_a.hdet haq hv
      rw [← hgsv (by omega), div_le_iff₀ (by positivity : (0 : ℚ) < (136 / 100 : ℚ) * (2 : ℚ) ^ 33 * G a)]
      have hGt_m1 : Gt (a + t - 1) = (Finset.Icc a (a + t - 1)).sup' ⟨a + t - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
          fun s' => if hs' : s' < k then G a * gsSqQ B s' hs' / ((136 / 100 : ℚ) ^ (a + t - 1 - s') * gsSqQ B (a + t - 1) (by omega)) else 0 := by
        dsimp only [Gt]; unfold step0GEnv
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      rw [hGt_m1, mul_comm (gsSqQ B (a + t - 1) _), ← le_div_iff₀ (bStar_props B hchol_a.hdet (a + t - 1) (by omega)).2.1]
      refine Finset.sup'_le _ _ fun s' hs' => ?_
      have ⟨hs1, hs2⟩ := Finset.mem_Icc.mp hs'
      rw [dite_eq_left (by omega : s' < k)]
      have hrel := step0_s8Dual_rel_pair hq17 hq28 haq ht hchol_a.hdet hdetv hfixv hspanv hwit hinter (s' - a) t (by omega) le_rfl
      have heq_s : gsSqQ Bv (a + (s' - a)) (by omega) = gsSqQ B s' (by omega) := by
        rw [step0_gsSq_congr_prefix hchol_a.hdet hdetv (by omega) (fun i hi hir => hfixv ⟨i, hi⟩ (by dsimp only; omega))]
        congr 1; omega
      rw [heq_s] at hrel
      have hden_pos : (0 : ℚ) < (136 / 100 : ℚ) ^ (a + t - 1 - s') * gsSqQ B (a + t - 1) (by omega) :=
        mul_pos (by positivity) (bStar_props B hchol_a.hdet (a + t - 1) (by omega)).2.1
      rw [div_le_div_iff₀ hden_pos (bStar_props B hchol_a.hdet (a + t - 1) (by omega)).2.1]
      have hpow_eq : (136 / 100 : ℚ) ^ (t - (s' - a)) = (136 / 100 : ℚ) * (136 / 100 : ℚ) ^ (a + t - 1 - s') := by
        rw [show t - (s' - a) = (a + t - 1 - s') + 1 by omega, pow_succ']
      rw [hpow_eq] at hrel
      have hmul := mul_le_mul_of_nonneg_left hrel (mul_nonneg hGa_pos.le (bStar_props B hchol_a.hdet (a + t - 1) (by omega)).2.1.le)
      linarith only [hmul]
  have hL_gap_t : 0 < a + t → gsSqQ B (a + t - 1) (by omega) * Gt (a + t - 1) ≤ (136 / 100 : ℚ) * Lt * Gt (a + t) := by
    intro hat
    by_cases ht0 : t = 0
    · subst ht0; dsimp only [Lt]; rw [if_pos rfl]
      change gsSqQ B (a - 1) (by omega) * Gt (a - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * Gt a
      have hG_m1 : Gt (a - 1) = G (a - 1) := step0GEnv_lt (by omega) (by omega)
      have hG_a : Gt a = (2 : ℚ) ^ 33 * G a := step0GEnv_ge_end (by omega) le_rfl
      rw [hG_m1, hG_a,
          step0_gsSq_congr_prefix hdet0 hchol_a.hdet (by omega) (fun i hi hir => hblk.fixLeft ⟨i, hi⟩ (by dsimp only; omega))]
      have h1 := hL_gap (by omega)
      have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ 33 := one_le_pow₀ (by norm_num)
      have hL_nn : 0 ≤ (136 / 100 : ℚ) * L_lo_sq * G a :=
        mul_nonneg (mul_nonneg (by norm_num) ((by positivity : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ 60).trans (hL_lb (by omega)))) hGa_pos.le
      calc gsSqQ B_init (a - 1) (by omega) * G (a - 1)
          ≤ (136 / 100 : ℚ) * L_lo_sq * G a := h1
        _ ≤ (2 : ℚ) ^ 33 * ((136 / 100 : ℚ) * L_lo_sq * G a) := by nlinarith only [h2, hL_nn]
        _ = (136 / 100 : ℚ) * L_lo_sq * ((2 : ℚ) ^ 33 * G a) := by ring
    · dsimp only [Lt]; rw [if_neg ht0, hGt_at]
      have hne : (136 / 100 : ℚ) * (2 : ℚ) ^ 33 * G a ≠ 0 := by positivity
      field_simp [hne]; exact le_rfl
  have hL_lb_t : 0 < a + t → (1 : ℚ) / (2 : ℚ) ^ 102 ≤ Lt := by
    intro hat
    by_cases ht0 : t = 0
    · subst ht0; dsimp only [Lt]; rw [if_pos rfl]; exact hL_lb87 (by omega)
    · dsimp only [Lt]; rw [if_neg ht0]
      have ha_ge : (1 : ℚ) / (2 : ℚ) ^ 60 ≤ gsSqQ B a (by omega) := by
        by_cases ha0 : a = 0
        · subst ha0; exact (by norm_num : (1 : ℚ) / (2 : ℚ) ^ 60 ≤ 1).trans (step0_gsSq_ge_one_zero hchol_a.hdet hk1)
        · exact (hL_lb (by omega)).trans (gsSqQ_ge_of_inBlockSpan hdet0 hchol_a.hdet (by omega) haq hblk (hL_min (by omega)))
      have hmem_a : a ∈ Finset.Icc a (a + t - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hGt_ge : G a * gsSqQ B a (by omega) / ((136 / 100 : ℚ) ^ (a + t - 1 - a) * gsSqQ B (a + t - 1) (by omega)) ≤ Gt (a + t - 1) := by
        dsimp only [Gt]; unfold step0GEnv
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        have hsup := Finset.le_sup' (f := fun s' => if hs' : s' < k then G a * gsSqQ B s' hs' / ((136 / 100 : ℚ) ^ (a + t - 1 - s') * gsSqQ B (a + t - 1) (by omega)) else 0) hmem_a
        rwa [dite_eq_left (by omega : a < k)] at hsup
      have hm1_pos := (bStar_props B hchol_a.hdet (a + t - 1) (by omega)).2.1
      have hnum_ge : G a * gsSqQ B a (by omega) / (136 / 100 : ℚ) ^ (t - 1) ≤ gsSqQ B (a + t - 1) (by omega) * Gt (a + t - 1) := by
        have h1 := mul_le_mul_of_nonneg_left hGt_ge hm1_pos.le
        have h2 : gsSqQ B (a + t - 1) (by omega) * (G a * gsSqQ B a (by omega) / ((136 / 100 : ℚ) ^ (a + t - 1 - a) * gsSqQ B (a + t - 1) (by omega))) =
            G a * gsSqQ B a (by omega) / (136 / 100 : ℚ) ^ (t - 1) := by
          rw [show a + t - 1 - a = t - 1 by omega]; field_simp [hm1_pos.ne']
        exact h2 ▸ h1
      have hpow18 : (136 / 100 : ℚ) ^ t ≤ (2 : ℚ) ^ 8 :=
        (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : t ≤ 18)).trans s8d_siegel_18_le_256
      have h101 : (2 : ℚ) ^ 60 * ((2 : ℚ) ^ 8 * (2 : ℚ) ^ 33) ≤ (2 : ℚ) ^ 102 := by
        rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < (136 / 100 : ℚ) * (2 : ℚ) ^ 33 * G a)]
      refine le_trans ?_ hnum_ge
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < (136 / 100 : ℚ) ^ (t - 1))]
      have hcomb : (136 / 100 : ℚ) * (2 : ℚ) ^ 33 * G a * (136 / 100 : ℚ) ^ (t - 1) =
          G a * ((136 / 100 : ℚ) ^ t * (2 : ℚ) ^ 33) := by
        rw [show (136 / 100 : ℚ) * (2 : ℚ) ^ 33 * G a * (136 / 100 : ℚ) ^ (t - 1) =
            G a * (((136 / 100 : ℚ) * (136 / 100 : ℚ) ^ (t - 1)) * (2 : ℚ) ^ 33) by ring,
            ← pow_succ', show t - 1 + 1 = t by omega]
      rw [mul_assoc, hcomb, one_div_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ 102)]
      have h60_ge : (1 : ℚ) ≤ gsSqQ B a (by omega) * (2 : ℚ) ^ 60 := by
        rwa [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ 60)] at ha_ge
      calc G a * ((136 / 100 : ℚ) ^ t * (2 : ℚ) ^ 33)
          ≤ G a * ((2 : ℚ) ^ 8 * (2 : ℚ) ^ 33) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow18 (by positivity)) hGa_pos.le
        _ = (1 : ℚ) * (G a * ((2 : ℚ) ^ 8 * (2 : ℚ) ^ 33)) := (one_mul _).symm
        _ ≤ (gsSqQ B a (by omega) * (2 : ℚ) ^ 60) * (G a * ((2 : ℚ) ^ 8 * (2 : ℚ) ^ 33)) :=
            mul_le_mul_of_nonneg_right h60_ge (by positivity)
        _ = G a * gsSqQ B a (by omega) * ((2 : ℚ) ^ 60 * ((2 : ℚ) ^ 8 * (2 : ℚ) ^ 33)) := by ring
        _ ≤ G a * gsSqQ B a (by omega) * (2 : ℚ) ^ 102 :=
            mul_le_mul_of_nonneg_left h101 (mul_nonneg hGa_pos.le (bStar_props B hchol_a.hdet a (by omega)).2.1.le)
  refine ⟨hchol_t, hGt_k, hGt_const, hL_min_t, hL_gap_t, hL_lb_t, fun B' hdetB' hblk' => ?_, fun l hl hout => ?_⟩
  · have hblk_all : SameRowBlock a q B_init B' :=
      step0_sameRowBlock_trans hblk (step0_sameRowBlock_of_sub (by omega) (by omega) hblk')
    have heq : gsSqQ B' (a + t + (q - t) - 1) (by omega) = gsSqQ B' (a + q - 1) (by omega) := by congr 1; omega
    rw [heq]; exact (hgs_last0 B' hdetB' hblk_all).trans (pow_le_pow_right₀ (by norm_num) heLast0)
  · by_cases hin : a ≤ l ∧ l < a + q
    · have h1 := hfr119 (l - a) (by omega) (by omega)
      have heq : gsSqQ B (a + (l - a)) (by omega) = gsSqQ B l hl := by congr 1; omega
      rw [heq] at h1; exact h1
    · rw [step0_gsSq_eq_outside_block hdet0 hchol_a.hdet hblk haq hl (by omega)]
      exact (hgs_out0 l hl (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega : eLast0 + 12 ≤ 107 + 12))

/-- Lift the 4 frozen-prefix invariants across any `SameRowBlock (a + t) (q - t) B B'`. -/
theorem step0_s8Dual_pres_head {k a q t : Nat} {B B' : Fin k → Fin k → Int}
    (haq : a + q ≤ k) (ht : t ≤ q - 10)
    (hdetB : (Matrix.of B).det ≠ 0) (hdetB' : (Matrix.of B').det ≠ 0)
    (hblk' : SameRowBlock (a + t) (q - t) B B')
    (hpref : ∀ l, l < t → l < q - 10 →
      gsSq (rowToCol B) (a + l) ≤ ((hmCeil100k (q - l) : ℝ) / 100000) ^ 2 *
        (∏ i ∈ Finset.range (q - l), gsSq (rowToCol B) (a + l + i)) ^ ((1 : ℝ) / ((q - l : Nat) : ℝ)))
    (hwit : ∀ l (_ : l < t) (_ : l < q - 16), ∃ B_lll : Fin k → Fin k → Int,
      (Matrix.of B_lll).det ≠ 0 ∧ SameRowBlock (a + l) (q - l) B_lll B ∧
      (∀ r (hr : r + 1 < q - l), gsSqQ B_lll (a + l + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + l + r + 1) (by omega)) ∧
      gsSqQ B (a + l) (by omega) ≤ (1002 / 1000 : ℚ) * gsSqQ B_lll (a + l) (by omega))
    (hinter : ∀ l (_ : q - 16 ≤ l) (_ : l < t) (_ : l < q - 10), ∀ B'' : Fin k → Fin k → Int,
      (Matrix.of B'').det ≠ 0 →
      (∀ i : Fin k, i.val < a + l + 1 → B'' i = B i) →
      (∃ c : Fin k → Int, (∀ j : Fin k, a + q ≤ j.val → c j = 0) ∧
        ∀ col : Fin k, B'' ⟨a + l + 1, by omega⟩ col = ∑ j : Fin k, c j * B j col) →
      gsSqQ B (a + l) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B'' (a + l + 1) (by omega))
    (hfr : ∀ l (_ : l < t) (_ : l < q - 10), gsSqQ B (a + l) (by omega) ≤ (2 : ℚ) ^ 119) :
    (∀ l, l < t → l < q - 10 →
      gsSq (rowToCol B') (a + l) ≤ ((hmCeil100k (q - l) : ℝ) / 100000) ^ 2 *
        (∏ i ∈ Finset.range (q - l), gsSq (rowToCol B') (a + l + i)) ^ ((1 : ℝ) / ((q - l : Nat) : ℝ))) ∧
    (∀ l (_ : l < t) (_ : l < q - 16), ∃ B_lll : Fin k → Fin k → Int,
      (Matrix.of B_lll).det ≠ 0 ∧ SameRowBlock (a + l) (q - l) B_lll B' ∧
      (∀ r (hr : r + 1 < q - l), gsSqQ B_lll (a + l + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + l + r + 1) (by omega)) ∧
      gsSqQ B' (a + l) (by omega) ≤ (1002 / 1000 : ℚ) * gsSqQ B_lll (a + l) (by omega)) ∧
    (∀ l (_ : q - 16 ≤ l) (_ : l < t) (_ : l < q - 10), ∀ B'' : Fin k → Fin k → Int,
      (Matrix.of B'').det ≠ 0 →
      (∀ i : Fin k, i.val < a + l + 1 → B'' i = B' i) →
      (∃ c : Fin k → Int, (∀ j : Fin k, a + q ≤ j.val → c j = 0) ∧
        ∀ col : Fin k, B'' ⟨a + l + 1, by omega⟩ col = ∑ j : Fin k, c j * B' j col) →
      gsSqQ B' (a + l) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B'' (a + l + 1) (by omega)) ∧
    (∀ l (_ : l < t) (_ : l < q - 10), gsSqQ B' (a + l) (by omega) ≤ (2 : ℚ) ^ 119) := by
  have heq_lt : ∀ l (_ : l < t), gsSqQ B' (a + l) (by omega) = gsSqQ B (a + l) (by omega) := fun l hl =>
    step0_gsSq_congr_prefix hdetB hdetB' (by omega) fun i hi hir => hblk'.fixLeft ⟨i, hi⟩ (by dsimp only; omega)
  refine ⟨fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_, fun l hl1 hl2 hl3 B'' hdet'' hfix'' hspan'' => ?_, fun l hl1 hl2 => by rw [heq_lt l hl1]; exact hfr l hl1 hl2⟩
  · have hsub : SameRowBlock (a + l) (q - l) B B' := step0_sameRowBlock_of_sub (by omega) (by omega) hblk'
    rw [step0_gsSq_prod_congr_block hdetB hdetB' hsub (by omega),
        gsSq_rowToCol_eq_gsSqQ B' hdetB' (by omega), heq_lt l hl1, ← gsSq_rowToCol_eq_gsSqQ B hdetB (by omega)]
    exact hpref l hl1 hl2
  · obtain ⟨Bl, hdetl, hblkl, hlovl, hlel⟩ := hwit l hl1 hl2
    exact ⟨Bl, hdetl, step0_sameRowBlock_trans hblkl (step0_sameRowBlock_of_sub (by omega) (by omega) hblk'), hlovl,
      by rw [heq_lt l hl1]; exact hlel⟩
  · rw [heq_lt l hl2]
    obtain ⟨d, hd0, hd⟩ := hspan''
    have hrow : ∀ j : Fin k, ∃ e : Fin k → Int, (j.val < a + q → ∀ u : Fin k, a + q ≤ u.val → e u = 0) ∧
        ∀ col : Fin k, B' j col = ∑ u : Fin k, e u * B u col := fun j => by
      by_cases hjt : j.val < a + t
      · exact ⟨fun u => if u = j then 1 else 0, fun _ u hu => if_neg (fun h => by subst h; omega), fun col => by
          rw [Finset.sum_eq_single j (fun u _ hu => by dsimp only; rw [if_neg hu, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
          dsimp only; rw [if_pos rfl, one_mul]; exact congrFun (hblk'.fixLeft j hjt) col⟩
      · by_cases hjq : j.val < a + q
        · obtain ⟨e, he0, he⟩ := hblk'.spanBlock j (by omega) (by omega)
          exact ⟨e, fun _ u hu => he0 u (by omega), he⟩
        · exact ⟨fun u => if u = j then 1 else 0, fun h => absurd h hjq, fun col => by
            rw [Finset.sum_eq_single j (fun u _ hu => by dsimp only; rw [if_neg hu, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
            dsimp only; rw [if_pos rfl, one_mul]; exact congrFun (hblk'.fixRight j (by omega)) col⟩
    choose E hE0 hE using hrow
    exact hinter l hl1 hl2 hl3 B'' hdet'' (fun i hi => (hfix'' i hi).trans (hblk'.fixLeft i (by omega)))
      ⟨fun u => ∑ j : Fin k, d j * E j u, fun u hu => Finset.sum_eq_zero fun j _ => by
        by_cases hjq : a + q ≤ j.val; · rw [hd0 j hjq, zero_mul]
        · rw [hE0 j (by omega) u hu, mul_zero],
       fun col => by
        rw [hd col]; simp_rw [hE _ col, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm⟩

/-- 1-row `fpSizeRedRng(a + t, a + t + 1)` step advancing `S8DualCoreInv` from `t` to `t + 1`. -/
theorem step0_s8Dual_sr_step {regions : MemoryRegions} {image : Image}
    {sb k a q t rt : Nat} {U : S8TopBases} {B_init : Fin k → Fin k → Int}
    {L_lo_sq : ℚ} {G : Nat → ℚ} {s0 s1 : State}
    (hU : U.SlicesOk image) (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hq17 : 17 ≤ q) (hq28 : q ≤ 28) (haq : a + q ≤ k) (ht : t < q - 10)
    (hGk_le : G k ≤ (2 : ℚ) ^ 40) (hG_const : ∀ r, a ≤ r → G r = G a)
    (hL_min : 0 < a → ∀ v, InBlockSpan B_init a (a + q) v → L_lo_sq ≤ gsSqProjQ B_init a (by omega) v)
    (hL_gap : 0 < a → gsSqQ B_init (a - 1) (by omega) * G (a - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G a)
    (hdet0 : (Matrix.of B_init).det ≠ 0) (hG_ge1 : ∀ r, (1 : ℚ) ≤ G r) (hG_le : ∀ r ≤ k, G r ≤ G k)
    (hrt : 0x1000 + 4 * rt < 2 ^ 64)
    (hpc1 : s1.pc = pcAt U.M.bSizeRedRng) (hra1 : s1.getReg .x1 = pcAt rt)
    (hx10' : s1.getReg .x10 = BitVec.ofNat 64 sb) (hx11' : s1.getReg .x11 = BitVec.ofNat 64 k)
    (hx12' : s1.getReg .x12 = BitVec.ofNat 64 (a + t)) (hx13' : s1.getReg .x13 = BitVec.ofNat 64 (a + t + 1))
    (hPre : let B1 := stateToMat sb k B_init s1
      SameRowBlock a q B_init B1 ∧
      |(Matrix.of B1).det| = |(Matrix.of B_init).det| ∧
      (∀ r (hr : r < k) c (hc : c < k), getS s1 (bEntryAddr sb k r c) 4 = B1 ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ l (hl : l < k), gsSqQ B1 l hl ≤ (2 : ℚ) ^ 213) ∧
      (∀ r (hr : r < k), rowSqS B1 r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
      (∀ r (hr : r < k), ∀ c : Fin k, |(B1 ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
      FPCholeskyInvTight B1 (fun i j => getS s1 (muTriAddr sb i j) 7)
        (fun i => getS s1 (dEntryAddr sb i) 14) a 384 0 (136 / 100) G ∧
      FPCholeskyInvTight B1 (fun i j => getS s1 (muTriAddr sb i j) 7)
        (fun i => getS s1 (dEntryAddr sb i) 14) (a + t) 384 0 (136 / 100) (step0GEnv B1 a t (by omega) G) ∧
      (∀ l, l < t + 1 → l < q - 10 →
        gsSq (rowToCol B1) (a + l) ≤ ((hmCeil100k (q - l) : ℝ) / 100000) ^ 2 *
          (∏ i ∈ Finset.range (q - l), gsSq (rowToCol B1) (a + l + i)) ^ ((1 : ℝ) / ((q - l : Nat) : ℝ))) ∧
      (∀ l (_ : l < t + 1) (_ : l < q - 16), ∃ B_lll : Fin k → Fin k → Int,
        (Matrix.of B_lll).det ≠ 0 ∧ SameRowBlock (a + l) (q - l) B_lll B1 ∧
        (∀ r (hr : r + 1 < q - l), gsSqQ B_lll (a + l + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + l + r + 1) (by omega)) ∧
        gsSqQ B1 (a + l) (by omega) ≤ (1002 / 1000 : ℚ) * gsSqQ B_lll (a + l) (by omega)) ∧
      (∀ l (_ : q - 16 ≤ l) (_ : l < t + 1) (_ : l < q - 10), ∀ B'' : Fin k → Fin k → Int,
        (Matrix.of B'').det ≠ 0 →
        (∀ i : Fin k, i.val < a + l + 1 → B'' i = B1 i) →
        (∃ c : Fin k → Int, (∀ j : Fin k, a + q ≤ j.val → c j = 0) ∧
          ∀ col : Fin k, B'' ⟨a + l + 1, by omega⟩ col = ∑ j : Fin k, c j * B1 j col) →
        gsSqQ B1 (a + l) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B'' (a + l + 1) (by omega)) ∧
      (∀ l (_ : l < t + 1) (_ : l < q - 10), gsSqQ B1 (a + l) (by omega) ≤ (2 : ℚ) ^ 119) ∧
      DMUPrefixEq sb a s0 s1) :
    ∃ sf : State, GuardedRunsLe regions image s1 sf (10 ^ 18) (10 ^ 18) ∧
      sf.pc = pcAt rt ∧ MemExcept s1 sf (S8WorkMod sb 448) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s1.getReg r) ∧
      S8DualCoreInv sb k a q haq B_init G s0 (t + 1) sf := by
  obtain ⟨hblk1, hdet1, hBm1, hgs1, hrow1, hB156_1, hchol_a1, hchol_t1, hpref1, hwit1, hinter1, hfr1, hdmu1⟩ := hPre
  set B1 := stateToMat sb k B_init s1
  set Gt1 := step0GEnv B1 a (t + 1) (by omega) G
  have hGa_pos : 0 < G a := by linarith only [hG_ge1 a]
  have hGt1_k : Gt1 k ≤ (2 : ℚ) ^ 80 := by
    dsimp only [Gt1]; rw [step0GEnv_ge_end (by omega) (by omega), ← hG_const k (by omega)]
    calc (2 : ℚ) ^ 33 * G k ≤ (2 : ℚ) ^ 33 * (2 : ℚ) ^ 40 := mul_le_mul_of_nonneg_left hGk_le (by positivity)
      _ = (2 : ℚ) ^ 73 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 80 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hrel_t1 : ∀ s' u' (_ : a ≤ s') (_ : s' ≤ u') (_ : u' < a + (t + 1)),
      gsSqQ B1 s' (by omega) ≤ (2 : ℚ) ^ 33 * (136 / 100 : ℚ) ^ (u' - s') * gsSqQ B1 u' (by omega) := fun s' u' h1 h2 h3 => by
    have hr := step0_s8Dual_rel_pair hq17 hq28 haq (by omega : t + 1 ≤ q - 10) hchol_a1.hdet hchol_a1.hdet (fun _ _ => rfl)
      (fun i _ hi2 => ⟨fun j => if j = i then 1 else 0, fun j hj => if_neg (fun h => by subst h; omega), fun col => by
        rw [Finset.sum_eq_single i (fun j _ hj => by dsimp only; rw [if_neg hj, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
        dsimp only; rw [if_pos rfl, one_mul]⟩)
      hwit1 hinter1 (s' - a) (u' - a) (by omega) (by omega)
    have hs_eq : gsSqQ B1 (a + (s' - a)) (by omega) = gsSqQ B1 s' (by omega) := by congr 1; omega
    have hu_eq : gsSqQ B1 (a + (u' - a)) (by omega) = gsSqQ B1 u' (by omega) := by congr 1; omega
    rw [hs_eq, hu_eq, show u' - a - (s' - a) = u' - s' by omega] at hr; exact hr
  have hGt1_k_eq : Gt1 k = (2 : ℚ) ^ 33 * G a := step0GEnv_ge_end (by omega) (by omega)
  have hGt1_le_k : ∀ r ≤ k, Gt1 r ≤ Gt1 k := fun r hr => by
    rw [hGt1_k_eq]
    exact step0GEnv_le_top hchol_a1.hdet (by omega) hGa_pos.le hG_le hG_const hr hrel_t1
  have hGt1_ge1 : ∀ r, (1 : ℚ) ≤ Gt1 r := fun r => by
    dsimp only [Gt1]; by_cases hra : r < a
    · rw [step0GEnv_lt (by omega) hra]; exact hG_ge1 r
    · exact (hG_ge1 a).trans (step0GEnv_ge_Ga hchol_a1.hdet (by omega) hGa_pos.le (by omega))
  have hGt1_eq_lt : ∀ r, r < a + t → Gt1 r = step0GEnv B1 a t (by omega) G r := fun r hr =>
    (step0GEnv_congr_prefix hchol_a1.hdet hchol_a1.hdet (by omega) (by omega) (by omega) hr (fun _ _ _ => rfl)).symm
  have hchol_pre : FPCholeskyInvTight B1 (fun i j => getS s1 (muTriAddr sb i j) 7)
      (fun i => getS s1 (dEntryAddr sb i) 14) (a + t) 384 0 (136 / 100) Gt1 :=
    { hi := hchol_t1.hi, hdet := hchol_t1.hdet, halpha_ge := hchol_t1.halpha_ge, halpha_le := hchol_t1.halpha_le,
      hG_ge1 := hGt1_ge1, hG_le := hGt1_le_k, hG_big := fpCholeskyInvTight_hG_big_80 hk65 hGt1_k,
      hlow0 := fun h => by rw [hGt1_eq_lt 0 h]; exact hchol_t1.hlow0 h,
      hD0_exact := hchol_t1.hD0_exact, hmu := hchol_t1.hmu,
      hlov := fun i hi => by rw [hGt1_eq_lt i (by omega), hGt1_eq_lt (i + 1) hi]; exact hchol_t1.hlov i hi,
      hD_err := fun i hi => by rw [hGt1_eq_lt i hi]; exact hchol_t1.hD_err i hi,
      hMU_err := fun i j hi hj => by rw [hGt1_eq_lt j (by omega)]; exact hchol_t1.hMU_err i j hi hj,
      hMU0_err := hchol_t1.hMU0_err }
  have hB1_eq : stateToMat sb k B1 s1 = B1 := funext fun r => funext fun c => by
    dsimp only [stateToMat, B1]; rw [ite_eq_left r.isLt, ite_eq_left r.isLt]
  have hInv_sr0 : SizeRedRngInvS8 sb k k (a + t) (a + t + 1) (by omega) le_rfl B1 Gt1 (a + t) s1 := by
    dsimp only [SizeRedRngInvS8]; rw [hB1_eq]
    refine ⟨le_rfl, by omega, sameRowLat_refl B1, rfl, fun _ _ _ => rfl, hBm1, hgs1,
      fun r _ hrk => hrow1 r hrk, fun r _ hrk c => hB156_1 r hrk c, ?_, ?_, fun r hr _ => ?_, hchol_pre⟩
    · intro _; simp only [gsSqS_zero]
      by_cases ha0 : a + t = 0
      · have h1 := step0_gsSq_ge_one_zero hchol_a1.hdet hk1
        have hG0 := hGt1_ge1 0; nlinarith only [h1, hG0]
      · have h := hchol_pre.hlow0 (by omega); simp only [gsSqS_zero] at h; exact h
    · intro i hi; simp only [gsSqS_zero]
      by_cases hlt : i + 1 < a + t
      · have h := hchol_pre.hlov i hlt; simp only [gsSqS_zero] at h; exact h
      · by_cases ht0 : t = 0
        · subst ht0
          have hi_eq : i = a - 1 := by omega
          subst hi_eq
          have hGm1 : Gt1 (a - 1) = G (a - 1) := step0GEnv_lt (by omega) (by omega)
          have hgs_eq : gsSqQ B1 (a - 1 + 1) (by omega) = gsSqQ B1 a (by omega) := by congr 1; omega
          have hGt_eq : Gt1 (a - 1 + 1) = Gt1 a := by congr 1; omega
          rw [hgs_eq, hGt_eq, hGm1]
          have hGa_le : G a ≤ Gt1 a := step0GEnv_ge_Ga hchol_a1.hdet (by omega) hGa_pos.le le_rfl
          have hLa : L_lo_sq ≤ gsSqQ B1 a (by omega) :=
            gsSqQ_ge_of_inBlockSpan hdet0 hchol_a1.hdet (by omega) haq hblk1 (hL_min (by omega))
          rw [step0_gsSq_congr_prefix hdet0 hchol_a1.hdet (by omega) (fun u hu hur => hblk1.fixLeft ⟨u, hu⟩ (by dsimp only; omega))]
          calc gsSqQ B_init (a - 1) (by omega) * G (a - 1)
              ≤ (136 / 100 : ℚ) * L_lo_sq * G a := hL_gap (by omega)
            _ ≤ (136 / 100 : ℚ) * gsSqQ B1 a (by omega) * G a :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLa (by norm_num)) hGa_pos.le
            _ ≤ (136 / 100 : ℚ) * gsSqQ B1 a (by omega) * Gt1 a :=
                mul_le_mul_of_nonneg_left hGa_le (mul_nonneg (by norm_num) (bStar_props B1 hchol_a1.hdet a (by omega)).2.1.le)
        · exact step0GEnv_lov hchol_a1.hdet (by omega) (by omega) (by omega)
    · exact ⟨fun j => if j.val = r then 1 else 0, fun j hj => if_neg (by omega), fun col => by
        rw [Finset.sum_eq_single (⟨r, hr⟩ : Fin k) (fun j _ hj => by dsimp only; rw [if_neg (fun h => hj (Fin.ext h)), zero_mul])
            (fun h => absurd (Finset.mem_univ _) h)]
        dsimp only; rw [if_pos rfl, one_mul]⟩
  obtain ⟨sf, rsr, hpcf, hmf, hcsf, hInv_srf⟩ :=
    step0_fpSizeRedRng_s8 hU.hM.hSizeRedRng hU.hM.hL (by have := hU.hM.hbSizeRedR; omega) mem hk1 hk65
      (by omega : a + t ≤ a + t + 1) (by omega : a + t + 1 ≤ k) le_rfl hGt1_k hInv_sr0
      hrt hpc1 hra1 hx10' hx11' hx12' hx13'
  set Bf := stateToMat sb k B_init sf
  have hBf_eq : stateToMat sb k B1 sf = Bf := funext fun r => funext fun c => by
    dsimp only [stateToMat, Bf, B1]; rw [ite_eq_left r.isLt, ite_eq_left r.isLt]
  dsimp only [SizeRedRngInvS8] at hInv_srf; rw [hBf_eq] at hInv_srf
  obtain ⟨_, _, hlat_sr, hdet_sr, hfix_sr, hBm_sr, hgs_sr, hrow_sr, hB156_sr, _, _, hspan_sr, hchol_sr⟩ := hInv_srf
  have hblk_sr : SameRowBlock (a + t) (q - t) B1 Bf :=
    ⟨⟨hlat_sr.2, hlat_sr.1⟩, fun i hi => hfix_sr i.val i.isLt (Or.inl hi),
     fun i hi => hfix_sr i.val i.isLt (Or.inr (by omega)),
     fun i hi1 hi2 => by
       by_cases hit : i.val = a + t
       · obtain ⟨c, hc0, hc⟩ := hspan_sr i.val i.isLt (by omega)
         exact ⟨c, fun j hj => hc0 j (by omega), hc⟩
       · refine ⟨fun j => if j = i then 1 else 0, fun j hj => if_neg (fun h => by subst h; omega), fun col => ?_⟩
         rw [congrFun (hfix_sr i.val i.isLt (Or.inr (by omega))) col,
             Finset.sum_eq_single i (fun j _ hj => by dsimp only; rw [if_neg hj, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
         dsimp only; rw [if_pos rfl, one_mul]⟩
  have hgs_eq_sr : ∀ r (hr : r < k), gsSqQ Bf r hr = gsSqQ B1 r hr :=
    step0_gsSq_eq_of_lowerTri hchol_a1.hdet (by rw [hdet_sr]) fun r => by
      by_cases hlt : r.val < a + t + 1
      · exact hspan_sr r.val r.isLt hlt
      · refine ⟨fun j => if j = r then 1 else 0, fun j hj => if_neg (fun h => by subst h; omega), fun col => ?_⟩
        rw [congrFun (hfix_sr r.val r.isLt (Or.inr (by omega))) col,
            Finset.sum_eq_single r (fun j _ hj => by dsimp only; rw [if_neg hj, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
        dsimp only; rw [if_pos rfl, one_mul]
  have hG_sr_eq : step0GEnv Bf a (t + 1) (by omega) G = Gt1 := funext fun r => by
    dsimp only [Gt1]; unfold step0GEnv
    split_ifs with h1 h2
    · rfl
    · refine Finset.sup'_congr _ rfl fun s' _ => ?_
      split_ifs with hs'
      · rw [hgs_eq_sr s' hs', hgs_eq_sr r (by omega)]
      · rfl
    · rfl
  have hdmu_sr : DMUPrefixEq sb a s1 sf :=
    dmuPrefixEq_mono (by omega : a ≤ a + t) (dmuPrefixEq_of_srRngMod (by have := mem.hsb_lt; omega) hk65 (by omega) (by omega) hmf)
  have hchol_a_f : FPCholeskyInvTight Bf (fun i j => getS sf (muTriAddr sb i j) 7)
      (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
    step0_chol_prefix_congr hchol_a1 hchol_sr.hdet (fun i hi hia => hfix_sr i hi (Or.inl (by omega)))
      hdmu_sr.1 hdmu_sr.2
  have hcy_sr : (a + t + 1 - (a + t)) * SR_RNG_ROW_CYC + 50 ≤ 10 ^ 18 :=
    step0_srRng_cyc_le_1e18 (by omega)
  have hblk_all_f : SameRowBlock a q B_init Bf :=
    step0_sameRowBlock_trans hblk1 (step0_sameRowBlock_of_sub (by omega) (by omega) hblk_sr)
  have hmin_t1 : min (t + 1) (q - 10) = t + 1 := Nat.min_eq_left (by omega)
  refine ⟨sf, rsr.mono hcy_sr hcy_sr, hpcf,
    fun ad had hn => hmf.rdW_eq had (fun hm => hn (step0_s8WorkMod_mono (by decide : 320 ≤ 448)
      ((s8_submods_in_work (lo := a + t) (hi := a + t + 1) hk65 (by omega)).2.2 hm))),
    hcsf, ?_⟩
  have hG_sr_min : step0GEnv Bf a (min (t + 1) (q - 10)) (by omega) G = Gt1 :=
    (funext fun r => by unfold step0GEnv; simp only [hmin_t1]).trans hG_sr_eq
  dsimp only [S8DualCoreInv]; rw [show stateToMat sb k B_init sf = Bf from rfl, hG_sr_min, hmin_t1]
  refine ⟨hblk_all_f, by rw [hdet_sr]; exact hdet1, hBm_sr, hgs_sr, fun r hr => hrow_sr r hr hr,
    fun r hr c => hB156_sr r hr hr c, hchol_a_f, hchol_sr,
    fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_, fun l hl1 hl2 hl3 B'' hdet'' hfix'' hspan'' => ?_,
    fun l hl1 hl2 => by rw [hgs_eq_sr (a + l) (by omega)]; exact hfr1 l hl1 hl2,
    dmuPrefixEq_trans hdmu1 hdmu_sr⟩
  · have hsub : SameRowBlock (a + l) (q - l) B1 Bf := step0_sameRowBlock_of_sub (by omega) (by omega) hblk_sr
    rw [step0_gsSq_prod_congr_block hchol_a1.hdet hchol_sr.hdet hsub (by omega),
        gsSq_rowToCol_eq_gsSqQ Bf hchol_sr.hdet (by omega), hgs_eq_sr (a + l) (by omega),
        ← gsSq_rowToCol_eq_gsSqQ B1 hchol_a1.hdet (by omega)]
    exact hpref1 l hl1 hl2
  · obtain ⟨Bl, hdetl, hblkl, hlovl, hlel⟩ := hwit1 l hl1 hl2
    exact ⟨Bl, hdetl, step0_sameRowBlock_trans hblkl (step0_sameRowBlock_of_sub (by omega) (by omega) hblk_sr), hlovl,
      by rw [hgs_eq_sr (a + l) (by omega)]; exact hlel⟩
  · rw [hgs_eq_sr (a + l) (by omega)]
    by_cases hlt_t : l < t
    · obtain ⟨_, _, hi_f, _⟩ := step0_s8Dual_pres_head haq (by omega : t ≤ q - 10) hchol_a1.hdet hchol_sr.hdet hblk_sr
        (fun l' h1 h2 => hpref1 l' (by omega) h2) (fun l' h1 h2 => hwit1 l' (by omega) h2)
        (fun l' h1 h2 h3 => hinter1 l' h1 (by omega) h3) (fun l' h1 h2 => hfr1 l' (by omega) h2)
      have := hi_f l hl1 hlt_t hl3 B'' hdet'' hfix'' hspan''
      rwa [hgs_eq_sr (a + l) (by omega)] at this
    · have hlt_eq : l = t := by omega
      subst l
      obtain ⟨cs, hcs0, hcs⟩ := hspan_sr (a + t) (by omega) (by omega)
      have hbf_b1 : ∀ u (hu : u ≤ a + t), bStar Bf u (by omega) = bStar B1 u (by omega) :=
        step0_bStar_eq_of_unit_row_comb (by omega) hchol_a1.hdet hdet_sr
          (fun r hr hne => hfix_sr r hr (by omega)) cs hcs0 hcs
      have hbStar_eq : ∀ u (hu : u ≤ a + t), bStar B'' u (by omega) = bStar B1 u (by omega) := by
        intro u; induction u using Nat.strong_induction_on with
        | ind u ihu =>
          intro hu
          have heq_bf : bStar B'' u (by omega) = bStar Bf u (by omega) := by
            funext col; rw [bStar, bStar]; dsimp only
            rw [congrFun (hfix'' ⟨u, by omega⟩ (by dsimp only; omega)) col]; congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            have hr : (fun c => (B'' ⟨u, by omega⟩ c : ℚ)) = fun c => (Bf ⟨u, by omega⟩ c : ℚ) :=
              funext fun c => by rw [congrFun (hfix'' ⟨u, by omega⟩ (by dsimp only; omega)) c]
            rw [ihu j.val j.isLt (by omega), ← hbf_b1 j.val (by omega), hr]
          exact heq_bf.trans (hbf_b1 u hu)
      have hgs_eq_t1 : gsSqQ B'' (a + t + 1) (by omega) = gsSqProjQ B1 (a + t + 1) (by omega) (B'' ⟨a + t + 1, by omega⟩) := by
        have hb_t1 : bStar B'' (a + t + 1) (by omega) = bStarProj B1 (a + t + 1) (by omega) (B'' ⟨a + t + 1, by omega⟩) := by
          funext col; rw [bStar]; unfold bStarProj; dsimp only; congr 1
          refine Finset.sum_congr rfl fun u _ => ?_
          have hu := hbStar_eq u.val (by omega)
          unfold gsSqQ; rw [hu]
        unfold gsSqQ gsSqProjQ; rw [hb_t1]
      obtain ⟨d, hd0, hd⟩ := hspan''
      have hrow : ∀ j : Fin k, ∃ e : Fin k → Int, (j.val < a + q → ∀ u : Fin k, a + q ≤ u.val → e u = 0) ∧
          ∀ col : Fin k, Bf j col = ∑ u : Fin k, e u * B1 u col := fun j => by
        by_cases hjt : j.val < a + t
        · exact ⟨fun u => if u = j then 1 else 0, fun _ u hu => if_neg (fun h => by subst h; omega), fun col => by
            rw [Finset.sum_eq_single j (fun u _ hu => by dsimp only; rw [if_neg hu, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
            dsimp only; rw [if_pos rfl, one_mul]; exact congrFun (hblk_sr.fixLeft j hjt) col⟩
        · by_cases hjq : j.val < a + q
          · obtain ⟨e, he0, he⟩ := hblk_sr.spanBlock j (by omega) (by omega)
            exact ⟨e, fun _ u hu => he0 u (by omega), he⟩
          · exact ⟨fun u => if u = j then 1 else 0, fun h => absurd h hjq, fun col => by
              rw [Finset.sum_eq_single j (fun u _ hu => by dsimp only; rw [if_neg hu, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
              dsimp only; rw [if_pos rfl, one_mul]; exact congrFun (hblk_sr.fixRight j (by omega)) col⟩
      choose E hE0 hE using hrow
      let c' : Fin k → Int := fun u => ∑ j : Fin k, d j * E j u
      have hc'0 : ∀ u : Fin k, a + q ≤ u.val → c' u = 0 := fun u hu => Finset.sum_eq_zero fun j _ => by
        by_cases hjq : a + q ≤ j.val; · rw [hd0 j hjq, zero_mul]
        · rw [hE0 j (by omega) u hu, mul_zero]
      have hv' : ∀ col : Fin k, B'' ⟨a + t + 1, by omega⟩ col = ∑ u : Fin k, c' u * B1 u col := fun col => by
        rw [hd col]; simp_rw [hE _ col, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_; dsimp only [c']; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
      have hex_nz : ∃ u : Fin k, a + t + 1 ≤ u.val ∧ u.val < a + q ∧ c' u ≠ 0 := by
        by_contra hall; push Not at hall
        have hc'lt : ∀ u : Fin k, a + t + 1 ≤ u.val → c' u = 0 := fun u hu => by
          by_cases huq : u.val < a + q; exact hall u hu huq; exact hc'0 u (by omega)
        have h0 := gsSqProjQ_eq_zero_of_lt hchol_a1.hdet (by omega) hc'lt hv'
        have hpos := (bStar_props B'' hdet'' (a + t + 1) (by omega)).2.1
        linarith only [hgs_eq_t1, h0, hpos]
      obtain ⟨Bv, hdetv, hfixv, hspanv, hgsv⟩ := step0_insert_vec_subBlock hchol_a1.hdet haq ⟨c', hc'0, hex_nz, hv'⟩
      rw [hgs_eq_t1, ← hgsv (by omega)]
      exact hinter1 t hl1 (by omega) hl3 Bv hdetv hfixv (hspanv ⟨a + t + 1, by omega⟩ le_rfl (by dsimp only; omega))

end Submission.Tower
