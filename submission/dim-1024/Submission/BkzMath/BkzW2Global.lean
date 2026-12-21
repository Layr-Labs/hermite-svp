import Submission.BkzMath.Wave7Prog
import Submission.BkzMath.CohnElkiesBounds64

/-!
# Wave-2B Global Progressive + Balanced-LLL `BKZ-63/64` Mathematics

Establishes the pure lattice-theoretic foundation for Milestone 2 (`dim-128..1024`):
1. `GenBkzStepRel` / `GenBkzTourPrefixRel` / `GenBkzTourRel` / `GenBkzToursFromRel` /
   `ProgGenBkzRunRel`: generalized outer BKZ transition relation admitting BOTH direct
   `BKZ-40` steps (Stage-A / Stage-B direct `s ≤ 40`) AND 2-stage preconditioned
   Balanced-LLL `BKZ-β` steps (`40 < s ≤ 64`).
2. `GoodBlockInv`: arbitrary-block `[pos, stop)` tail-trimming invariant preserved by
   every inner Stage-1 step/reset on `[pos, m)`, every tail-trim `m → m - 1`, and
   upgraded by Stage-2 exact SVP + LLL re-entry to `GenBkzStepRel` with `gammaBarRatCE64`.
3. `progGenBkzRunRel_hermiteShortVector_ce64_gs`: closed-form 2-stage Progressive
   Gauss–Seidel Hermite bound with `gammaBarRatCE64` and `bkzNGS`.
4. `BetaCertCE64` (`40`, `63`, `64`), `progBkzHermiteBound_ce64_two_le_rat`, and all
   13 kernel-verified target theorems `target_w2_dim{128..1024}`.
5. `precond_l1_sum_le_of_gsVec_trim`: exact `S_0 ≤ ∑ (3/2)^u R_u` preconditioned L1
   coordinate sum bound + 10-constant certificate discharging `TargetBounds.EntryBound`
   (`< 2^544`) for `dim-1024` at full `β = 63` without modifying `TargetBounds.lean`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace HermiteSVP.Bkz.W2Global

open scoped BigOperators Nat
open HermiteSVP HermiteSVP.Bkz

/-! ## Section 1: Generalized Outer BKZ Relations (`GenBkzStepRel` .. `ProgGenBkzRunRel`) -/

/-- One generalized outer BKZ step at `pos` (`pos + 1 < k`) with block size `β` (`2 ≤ β ≤ 64`). -/
structure GenBkzStepRel {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (pos : Nat) (hpos : pos + 1 < k) (b b' : Hex.Matrix Int k k) : Prop where
  ind : b'.independent
  lattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice b' v ↔ Hex.Matrix.memLattice b v
  fullDet : Hex.GramSchmidt.Int.gramDet b' k le_rfl = Hex.GramSchmidt.Int.gramDet b k le_rfl
  det_outside_le : ∀ r (hr : r ≤ k), (r ≤ pos ∨ min (pos + β) k ≤ r) →
    Hex.GramSchmidt.Int.gramDet b' r hr ≤ Hex.GramSchmidt.Int.gramDet b r hr
  det_pos1_pow_le :
    let stop := min (pos + β) k
    let s := stop - pos
    (Hex.GramSchmidt.Int.gramDet b' (pos + 1) (by omega) : ℝ) ^ s ≤
      (gammaBarRatCE64 s : ℝ) ^ s *
        (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) ^ (s - 1) *
        (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ)

theorem genBkzStepRel_gTilde_le_ce64 {k β pos : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    (hβ64 : β ≤ 72) {hpos : pos + 1 < k} {b b' : Hex.Matrix Int k k}
    (hstep : GenBkzStepRel hk hβ pos hpos b b') (hind : b.independent) :
    let stop := min (pos + β) k
    let s := stop - pos
    gTilde b' (pos + 1) (by omega) ≤
      Real.log (gammaBarRatCE64 s : ℝ) +
        (1 - 1 / (s : ℝ)) * gTilde b pos (by omega) +
        (1 / (s : ℝ)) * gTilde b stop (Nat.min_le_right _ _) := by
  intro stop s
  have hs2 : 2 ≤ s := by dsimp [s, stop]; omega
  have hs64 : s ≤ 72 := by dsimp [s, stop]; omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_p1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b' (pos + 1) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b' hstep.ind (pos + 1) (by omega)
  have hd_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind pos (by omega)
  have hd_stop : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind stop (Nat.min_le_right _ _)
  have hgb_pos : (0 : ℝ) < (gammaBarRatCE64 s : ℝ) := gammaBarRatCE64_pos_real (by omega) hs64
  have hpow := hstep.det_pos1_pow_le
  have hlog := Real.log_le_log (pow_pos hd_p1 s) hpow
  rw [Real.log_pow, Real.log_mul (mul_pos (pow_pos hgb_pos s) (pow_pos hd_pos (s - 1))).ne' hd_stop.ne',
      Real.log_mul (pow_pos hgb_pos s).ne' (pow_pos hd_pos (s - 1)).ne',
      Real.log_pow, Real.log_pow] at hlog
  have hdiv : Real.log (Hex.GramSchmidt.Int.gramDet b' (pos + 1) (by omega) : ℝ) ≤
      Real.log (gammaBarRatCE64 s : ℝ) +
        (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) +
        (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hlog hs_pos.le
    have hsm1 : ((s - 1 : Nat) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hsm1] at h1
    have hl : (s : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b' (pos + 1) (by omega) : ℝ) / (s : ℝ) =
        Real.log (Hex.GramSchmidt.Int.gramDet b' (pos + 1) (by omega) : ℝ) := by field_simp [hs_ne]
    have hr : ((s : ℝ) * Real.log (gammaBarRatCE64 s : ℝ) +
        ((s : ℝ) - 1) * Real.log (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) +
        Real.log (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ)) / (s : ℝ) =
        Real.log (gammaBarRatCE64 s : ℝ) +
        (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) +
        (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ) := by
      field_simp [hs_ne]
    linarith
  unfold gTilde
  rw [hstep.fullDet]
  have hstop_cast : (stop : ℝ) = (pos : ℝ) + (s : ℝ) := by
    have : stop = pos + s := by dsimp [s, stop]; omega
    exact_mod_cast this
  have hcomb : ((pos + 1 : Nat) : ℝ) / (k : ℝ) =
      (1 - 1 / (s : ℝ)) * ((pos : ℝ) / (k : ℝ)) + (1 / (s : ℝ)) * ((stop : ℝ) / (k : ℝ)) := by
    rw [hstop_cast]; push_cast; field_simp [hs_ne, hk_ne]; ring
  rw [hcomb]
  linarith

/-- Any standard direct `BkzStepRel` (`β ≤ 72`) lifts directly to `GenBkzStepRel`. -/
theorem genBkzStepRel_of_bkzStepRel {k β pos : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    (hβ64 : β ≤ 72) {hpos : pos + 1 < k} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {ch : Bool}
    (hstep : BkzStepRel hk hβ pos hpos δ hδ hδ' b b' ch) (hind : b.independent) :
    GenBkzStepRel hk hβ pos hpos b b' := by
  refine ⟨bkzStepRel_independent hstep hind, bkzStepRel_memLattice_iff hstep,
    bkzStepRel_fullDet hstep hind,
    fun r hr hout => bkzStepRel_gramDet_le_outside hstep hind r hr hout, ?_⟩
  let stop := min (pos + β) k
  let s := stop - pos
  have hs64 : s ≤ 72 := by dsimp [s, stop]; omega
  cases hstep with
  | improve z hz_ne _ hopt =>
    have hins_ind := euclideanInsert_independent b pos stop z hind
    have hlll_le : (Hex.GramSchmidt.Int.gramDet
        (Hex.lllNative (euclideanInsert b pos stop z) δ hδ hδ' hk) (pos + 1) (by omega) : ℝ) ≤
        (Hex.GramSchmidt.Int.gramDet (euclideanInsert b pos stop z) (pos + 1) (by omega) : ℝ) := by
      exact_mod_cast lllNative_gramDet_le (euclideanInsert b pos stop z) δ hδ hδ' hk hins_ind (pos + 1) (by omega)
    have hpow_le : (Hex.GramSchmidt.Int.gramDet
        (Hex.lllNative (euclideanInsert b pos stop z) δ hδ hδ' hk) (pos + 1) (by omega) : ℝ) ^ s ≤
        (Hex.GramSchmidt.Int.gramDet (euclideanInsert b pos stop z) (pos + 1) (by omega) : ℝ) ^ s :=
      pow_le_pow_left₀
        (by exact_mod_cast (gramDet_pos_all _ (Hex.lllNative_independent _ δ hδ hδ' hk hins_ind) (pos + 1) (by omega)).le)
        hlll_le s
    have hshort := blockClearedNorm_optimal_projected_pow_le_ce64
      b hind pos stop (by dsimp [stop]; omega) (Nat.min_le_right _ _) hs64 z hopt
    have hins_pow := euclideanInsert_gramDet_pow_le gammaBarRatCE64 b pos stop
      (by dsimp [stop]; omega) (Nat.min_le_right _ _) hind z hz_ne hshort
    exact hpow_le.trans (by simpa only [s, stop, mul_comm, mul_left_comm, mul_assoc] using hins_pow)
  | no_improve hopt0 =>
    have hno := no_improve_gramDet_pow_le_ce64
      b hind pos stop (by dsimp [stop]; omega) (Nat.min_le_right _ _) hs64 hopt0
    simpa only [s, stop, mul_comm, mul_left_comm, mul_assoc] using hno

/-- Prefix of a generalized BKZ tour over positions `0 .. m - 1`. -/
inductive GenBkzTourPrefixRel {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β) :
    (m : Nat) → m ≤ k - 1 → Hex.Matrix Int k k → Hex.Matrix Int k k → Prop where
  | zero (b : Hex.Matrix Int k k) :
      GenBkzTourPrefixRel hk hβ 0 (Nat.zero_le _) b b
  | succ {m : Nat} (hm : m + 1 ≤ k - 1) {b0 b_m b_next : Hex.Matrix Int k k}
      (hprev : GenBkzTourPrefixRel hk hβ m (by omega) b0 b_m)
      (hstep : GenBkzStepRel hk hβ m (by omega) b_m b_next) :
      GenBkzTourPrefixRel hk hβ (m + 1) hm b0 b_next

/-- One complete generalized BKZ tour over `0 .. k - 2`. -/
def GenBkzTourRel {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (b b' : Hex.Matrix Int k k) : Prop :=
  GenBkzTourPrefixRel hk hβ (k - 1) le_rfl b b'

theorem genBkzTourPrefixRel_ind {k β m : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β} {hm : m ≤ k - 1}
    {b b' : Hex.Matrix Int k k} (h : GenBkzTourPrefixRel hk hβ m hm b b') (hind : b.independent) :
    b'.independent := by
  induction h with
  | zero _ => exact hind
  | succ _ _ hstep _ => exact hstep.ind

theorem genBkzTourPrefixRel_memLattice_iff {k β m : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β} {hm : m ≤ k - 1}
    {b b' : Hex.Matrix Int k k} (h : GenBkzTourPrefixRel hk hβ m hm b b') :
    ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice b' v ↔ Hex.Matrix.memLattice b v := by
  induction h with
  | zero _ => intro _; exact Iff.rfl
  | succ _ _ hstep ih => intro v; exact (hstep.lattice v).trans (ih v)

theorem genBkzTourPrefixRel_fullDet {k β m : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β} {hm : m ≤ k - 1}
    {b b' : Hex.Matrix Int k k} (h : GenBkzTourPrefixRel hk hβ m hm b b') :
    Hex.GramSchmidt.Int.gramDet b' k le_rfl = Hex.GramSchmidt.Int.gramDet b k le_rfl := by
  induction h with
  | zero _ => rfl
  | succ _ _ hstep ih => exact hstep.fullDet.trans ih

/-- Sequence of `T` generalized BKZ tours starting from an already-reduced basis `b0`. -/
inductive GenBkzToursFromRel {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β) :
    Hex.Matrix Int k k → Hex.Matrix Int k k → Nat → Prop where
  | zero (b : Hex.Matrix Int k k) :
      GenBkzToursFromRel hk hβ b b 0
  | step {T : Nat} {b0 bT bNext : Hex.Matrix Int k k}
      (hprev : GenBkzToursFromRel hk hβ b0 bT T)
      (htour : GenBkzTourRel hk hβ bT bNext) :
      GenBkzToursFromRel hk hβ b0 bNext (T + 1)

theorem genBkzToursFromRel_trans {k β T₁ T₂ : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {b0 b1 b2 : Hex.Matrix Int k k}
    (h1 : GenBkzToursFromRel hk hβ b0 b1 T₁)
    (h2 : GenBkzToursFromRel hk hβ b1 b2 T₂) :
    GenBkzToursFromRel hk hβ b0 b2 (T₁ + T₂) := by
  induction h2 with
  | zero _ => simpa using h1
  | step _ htour ih => exact .step (ih h1) htour

/-- Reflexive repetition of a converged (fixed-point) tour `GenBkzTourRel b b`. -/
theorem genBkzToursFromRel_repeat_fix {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {b : Hex.Matrix Int k k} (hfix : GenBkzTourRel hk hβ b b) :
    ∀ d : Nat, GenBkzToursFromRel hk hβ b b d
  | 0 => .zero b
  | d + 1 => .step (genBkzToursFromRel_repeat_fix hfix d) hfix

theorem genBkzToursFromRel_ind {k β T : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {b b' : Hex.Matrix Int k k} (h : GenBkzToursFromRel hk hβ b b' T) (hind : b.independent) :
    b'.independent := by
  induction h with
  | zero _ => exact hind
  | step _ htour ih => exact genBkzTourPrefixRel_ind htour (ih hind)

theorem genBkzToursFromRel_memLattice_iff {k β T : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {b b' : Hex.Matrix Int k k} (h : GenBkzToursFromRel hk hβ b b' T) :
    ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice b' v ↔ Hex.Matrix.memLattice b v := by
  induction h with
  | zero _ => intro _; exact Iff.rfl
  | step _ htour ih => intro v; exact (genBkzTourPrefixRel_memLattice_iff htour v).trans (ih v)

theorem genBkzToursFromRel_fullDet {k β T : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {b b' : Hex.Matrix Int k k} (h : GenBkzToursFromRel hk hβ b b' T) :
    Hex.GramSchmidt.Int.gramDet b' k le_rfl = Hex.GramSchmidt.Int.gramDet b k le_rfl := by
  induction h with
  | zero _ => rfl
  | step _ htour ih => exact (genBkzTourPrefixRel_fullDet htour).trans ih

/-- Two-stage generalized progressive BKZ run starting from `(99/100)`-LLL-reduced `bInit`. -/
def ProgGenBkzRunRel {k β₁ β₂ : Nat} (hk : 1 ≤ k) (hβ₁ : 2 ≤ β₁) (hβ₂ : 2 ≤ β₂)
    (bIn bOut : Hex.Matrix Int k k) (T₁ T₂ : Nat) : Prop :=
  ∃ bInit bMid : Hex.Matrix Int k k,
    bInit = Hex.lllNative bIn (99 / 100) (by norm_num) (by norm_num) hk ∧
    GenBkzToursFromRel hk hβ₁ bInit bMid T₁ ∧
    GenBkzToursFromRel hk hβ₂ bMid bOut T₂

/-! ## Section 2: Arbitrary-Block `GoodBlockInv` for Outer `BKZ-63/64` Tail-Trimming -/

/-- Block trimming invariant on `[pos, stop)` (`pos < m ≤ stop ≤ k`) for an outer BKZ step. -/
structure GoodBlockInv {k : Nat} (b0 b : Hex.Matrix Int k k) (pos stop m : Nat) : Prop where
  pos_lt : pos < m
  m_le : m ≤ stop
  stop_le : stop ≤ k
  ind : b.independent
  lattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice b v ↔ Hex.Matrix.memLattice b0 v
  fullDet : Hex.GramSchmidt.Int.gramDet b k le_rfl = Hex.GramSchmidt.Int.gramDet b0 k le_rfl
  det_pos_le : Hex.GramSchmidt.Int.gramDet b pos (by omega) ≤
    Hex.GramSchmidt.Int.gramDet b0 pos (by omega)
  det_pos1_le : Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) ≤
    Hex.GramSchmidt.Int.gramDet b0 (pos + 1) (by omega)
  det_outer_le : ∀ r (hr : r ≤ k), (r ≤ pos ∨ stop ≤ r) →
    Hex.GramSchmidt.Int.gramDet b r hr ≤ Hex.GramSchmidt.Int.gramDet b0 r hr
  trim_inv :
    Hex.GramSchmidt.Int.gramDet b m (by omega) *
      (Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega)) ^ (stop - m) ≤
    Hex.GramSchmidt.Int.gramDet b0 stop stop_le *
      (Hex.GramSchmidt.Int.gramDet b0 pos (by omega)) ^ (stop - m)

theorem goodBlockInv_init {k : Nat} (b0 : Hex.Matrix Int k k) (hind : b0.independent)
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ k) :
    GoodBlockInv b0 b0 pos stop stop :=
  ⟨hpos, le_rfl, hstop, hind, fun _ => Iff.rfl, rfl, le_rfl, le_rfl,
   fun _ _ _ => le_rfl, by simp⟩

/-- Inner insertion + LLL re-entry on `[innerPos, innerStop) ⊆ [pos, m)` preserves `GoodBlockInv`. -/
theorem goodBlockInv_step_inner {k pos stop m innerPos innerStop : Nat} {hk : 1 ≤ k}
    {b0 b : Hex.Matrix Int k k} (hinv : GoodBlockInv b0 b pos stop m)
    (hlo : pos ≤ innerPos) (hlt : innerPos < innerStop) (hhi : innerStop ≤ m)
    (z : Fin (innerStop - innerPos) → Int) (hz_ne : z ≠ 0)
    (hle_u0 : blockClearedNorm (Hex.Internal.LLLState.ofBasis b) innerPos innerStop
        (by have := hinv.m_le; have := hinv.stop_le; omega) z ≤
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) innerPos innerStop
        (by have := hinv.m_le; have := hinv.stop_le; omega)
        (blockUnit0 innerPos innerStop)) :
    let bNext := Hex.lllNative (euclideanInsert b innerPos innerStop z) (99 / 100) (by norm_num) (by norm_num) hk
    GoodBlockInv b0 bNext pos stop m := by
  intro bNext
  have hstop_k : innerStop ≤ k := by have := hinv.m_le; have := hinv.stop_le; omega
  let bIns := euclideanInsert b innerPos innerStop z
  have hins_ind : bIns.independent := euclideanInsert_independent b innerPos innerStop z hinv.ind
  have hbNext_ind : bNext.independent := Hex.lllNative_independent bIns (99 / 100) (by norm_num) (by norm_num) hk hins_ind
  have hlat : ∀ v, Hex.Matrix.memLattice bNext v ↔ Hex.Matrix.memLattice b0 v := fun v =>
    ((Hex.lllNative_memLattice_iff bIns (99 / 100) (by norm_num) (by norm_num) hk v).trans
      (euclideanInsert_memLattice_iff b innerPos innerStop z v)).trans (hinv.lattice v)
  have hfull : Hex.GramSchmidt.Int.gramDet bNext k le_rfl = Hex.GramSchmidt.Int.gramDet b0 k le_rfl := by
    have h1 := lllNative_fullDet bIns (99 / 100) (by norm_num) (by norm_num) hk hins_ind
    have h2 := euclideanInsert_gramDet_eq_outside b innerPos innerStop z k le_rfl (Or.inr hstop_k)
    exact (h1.trans h2).trans hinv.fullDet
  have hlll_le : ∀ r (hr : r ≤ k), Hex.GramSchmidt.Int.gramDet bNext r hr ≤ Hex.GramSchmidt.Int.gramDet bIns r hr :=
    fun r hr => lllNative_gramDet_le bIns (99 / 100) (by norm_num) (by norm_num) hk hins_ind r hr
  have hd_out : ∀ r (hr : r ≤ k), (r ≤ pos ∨ m ≤ r) →
      Hex.GramSchmidt.Int.gramDet bNext r hr ≤ Hex.GramSchmidt.Int.gramDet b r hr := by
    intro r hr hout
    have hout' : r ≤ innerPos ∨ innerStop ≤ r := by omega
    exact (hlll_le r hr).trans_eq (euclideanInsert_gramDet_eq_outside b innerPos innerStop z r hr hout')
  have hd_pos1_le_b : Hex.GramSchmidt.Int.gramDet bNext (pos + 1)
      (by have := hinv.pos_lt; have := hinv.m_le; have := hinv.stop_le; omega) ≤
      Hex.GramSchmidt.Int.gramDet b (pos + 1)
      (by have := hinv.pos_lt; have := hinv.m_le; have := hinv.stop_le; omega) := by
    by_cases heq : innerPos = pos
    · subst heq
      have hproj := euclideanInsert_gramDet_le_projected b innerPos innerStop hlt hstop_k hinv.ind z hz_ne
      have hval := HexLLLTheory.LLLState.ofBasis_valid b
      have hproj_le_gso : projectedNormSq b innerPos innerStop z ≤
          ((Hex.GramSchmidt.Int.basis b).row ⟨innerPos, by omega⟩).normSq := by
        have hP_pos : (0 : Rat) < (blockProd (Hex.Internal.LLLState.ofBasis b) innerPos innerStop hstop_k : Rat) := by
          exact_mod_cast blockProd_pos (Hex.Internal.LLLState.ofBasis b) hval hinv.ind innerPos innerStop hstop_k
        have hmul_z := bareiss_clearedNorm_eq_prod_mul_projBlockNormSq
          (Hex.Internal.LLLState.ofBasis b) hval hinv.ind innerPos innerStop hstop_k z
        have hmul_u0 := bareiss_clearedNorm_eq_prod_mul_projBlockNormSq
          (Hex.Internal.LLLState.ofBasis b) hval hinv.ind innerPos innerStop hstop_k (blockUnit0 innerPos innerStop)
        have hpu0 := projBlockNormSq_unit0 b innerPos innerStop hlt hstop_k
        have hleQ : ((blockClearedNorm (Hex.Internal.LLLState.ofBasis b) innerPos innerStop hstop_k z : Int) : Rat) ≤
            ((blockClearedNorm (Hex.Internal.LLLState.ofBasis b) innerPos innerStop hstop_k (blockUnit0 innerPos innerStop) : Int) : Rat) := by
          exact_mod_cast hle_u0
        rw [hmul_z, hmul_u0] at hleQ
        dsimp only [Hex.Internal.LLLState.ofBasis] at hleQ
        rw [hpu0] at hleQ
        rw [projectedNormSq_eq_projBlockNormSq b innerPos innerStop hlt hstop_k z]
        exact le_of_mul_le_mul_left hleQ hP_pos
      have hd_pos_nn : (0 : Rat) ≤ (Hex.GramSchmidt.Int.gramDet b innerPos (by omega) : Rat) := by
        exact_mod_cast (gramDet_pos_all b hinv.ind innerPos (by omega)).le
      have hns := Hex.GramSchmidt.Int.basis_normSq b hinv.ind innerPos (by omega)
      have hd_pos_ne : (Hex.GramSchmidt.Int.gramDet b innerPos (by omega) : Rat) ≠ 0 := by
        exact_mod_cast (gramDet_pos_all b hinv.ind innerPos (by omega)).ne'
      have hins_le_Q : (Hex.GramSchmidt.Int.gramDet bIns (innerPos + 1) (by omega) : Rat) ≤
          (Hex.GramSchmidt.Int.gramDet b (innerPos + 1) (by omega) : Rat) := by
        calc (Hex.GramSchmidt.Int.gramDet bIns (innerPos + 1) (by omega) : Rat)
            ≤ (Hex.GramSchmidt.Int.gramDet b innerPos (by omega) : Rat) * projectedNormSq b innerPos innerStop z := hproj
          _ ≤ (Hex.GramSchmidt.Int.gramDet b innerPos (by omega) : Rat) *
                ((Hex.GramSchmidt.Int.basis b).row ⟨innerPos, by omega⟩).normSq :=
              mul_le_mul_of_nonneg_left hproj_le_gso hd_pos_nn
          _ = (Hex.GramSchmidt.Int.gramDet b (innerPos + 1) (by omega) : Rat) := by
              rw [hns]; field_simp [hd_pos_ne]
      have hins_le : Hex.GramSchmidt.Int.gramDet bIns (innerPos + 1) (by omega) ≤
          Hex.GramSchmidt.Int.gramDet b (innerPos + 1) (by omega) := by exact_mod_cast hins_le_Q
      exact (hlll_le (innerPos + 1) (by omega)).trans hins_le
    · have hout : pos + 1 ≤ innerPos := by omega
      exact (hlll_le (pos + 1) (by have := hinv.pos_lt; have := hinv.m_le; have := hinv.stop_le; omega)).trans_eq
        (euclideanInsert_gramDet_eq_outside b innerPos innerStop z (pos + 1) _ (Or.inl hout))
  have hd_m_le_b := hd_out m (by have := hinv.m_le; have := hinv.stop_le; omega) (Or.inr le_rfl)
  refine ⟨hinv.pos_lt, hinv.m_le, hinv.stop_le, hbNext_ind, hlat, hfull,
    (hd_out pos (by have := hinv.pos_lt; have := hinv.m_le; have := hinv.stop_le; omega) (Or.inl le_rfl)).trans hinv.det_pos_le,
    hd_pos1_le_b.trans hinv.det_pos1_le,
    fun r hr hout => (hd_out r hr (by rcases hout with h1 | h2; exact Or.inl h1; exact Or.inr (hinv.m_le.trans h2))).trans (hinv.det_outer_le r hr hout),
    ?_⟩
  calc Hex.GramSchmidt.Int.gramDet bNext m (by have := hinv.m_le; have := hinv.stop_le; omega) *
        (Hex.GramSchmidt.Int.gramDet bNext (pos + 1) (by have := hinv.pos_lt; have := hinv.m_le; have := hinv.stop_le; omega)) ^ (stop - m)
      ≤ Hex.GramSchmidt.Int.gramDet b m (by have := hinv.m_le; have := hinv.stop_le; omega) *
        (Hex.GramSchmidt.Int.gramDet b (pos + 1) (by have := hinv.pos_lt; have := hinv.m_le; have := hinv.stop_le; omega)) ^ (stop - m) :=
        Nat.mul_le_mul hd_m_le_b (Nat.pow_le_pow_left hd_pos1_le_b _)
    _ ≤ Hex.GramSchmidt.Int.gramDet b0 stop hinv.stop_le *
        (Hex.GramSchmidt.Int.gramDet b0 pos (by have := hinv.pos_lt; have := hinv.m_le; have := hinv.stop_le; omega)) ^ (stop - m) :=
        hinv.trim_inv

/-- Tail-trim step `m → m - 1` when `D[m] * D[pos] > D[m - 1] * D[pos + 1]`. -/
theorem goodBlockInv_trim {k pos stop m : Nat} {b0 b : Hex.Matrix Int k k}
    (hinv : GoodBlockInv b0 b pos stop m) (hm_gt : pos + 1 < m)
    (htrim : Hex.GramSchmidt.Int.gramDet b (m - 1) (by have := hinv.m_le; have := hinv.stop_le; omega) *
        Hex.GramSchmidt.Int.gramDet b (pos + 1) (by have := hinv.pos_lt; have := hinv.m_le; have := hinv.stop_le; omega) ≤
      Hex.GramSchmidt.Int.gramDet b m (by have := hinv.m_le; have := hinv.stop_le; omega) *
        Hex.GramSchmidt.Int.gramDet b pos (by have := hinv.pos_lt; have := hinv.m_le; have := hinv.stop_le; omega)) :
    GoodBlockInv b0 b pos stop (m - 1) := by
  have hm_le' : m - 1 ≤ stop := by have := hinv.m_le; omega
  have hpos_lt' : pos < m - 1 := by omega
  have hexp : stop - (m - 1) = (stop - m) + 1 := by have := hinv.m_le; omega
  refine ⟨hpos_lt', hm_le', hinv.stop_le, hinv.ind, hinv.lattice, hinv.fullDet,
    hinv.det_pos_le, hinv.det_pos1_le, hinv.det_outer_le, ?_⟩
  rw [hexp, pow_succ, pow_succ]
  calc Hex.GramSchmidt.Int.gramDet b (m - 1) _ *
        ((Hex.GramSchmidt.Int.gramDet b (pos + 1) _) ^ (stop - m) * Hex.GramSchmidt.Int.gramDet b (pos + 1) _)
      = (Hex.GramSchmidt.Int.gramDet b (m - 1) _ * Hex.GramSchmidt.Int.gramDet b (pos + 1) _) *
          (Hex.GramSchmidt.Int.gramDet b (pos + 1) _) ^ (stop - m) := by ring
    _ ≤ (Hex.GramSchmidt.Int.gramDet b m _ * Hex.GramSchmidt.Int.gramDet b pos _) *
          (Hex.GramSchmidt.Int.gramDet b (pos + 1) _) ^ (stop - m) :=
        Nat.mul_le_mul_right _ htrim
    _ = (Hex.GramSchmidt.Int.gramDet b m _ * (Hex.GramSchmidt.Int.gramDet b (pos + 1) _) ^ (stop - m)) *
          Hex.GramSchmidt.Int.gramDet b pos _ := by ring
    _ ≤ (Hex.GramSchmidt.Int.gramDet b0 stop hinv.stop_le * (Hex.GramSchmidt.Int.gramDet b0 pos _) ^ (stop - m)) *
          Hex.GramSchmidt.Int.gramDet b0 pos _ :=
        Nat.mul_le_mul hinv.trim_inv hinv.det_pos_le
    _ = Hex.GramSchmidt.Int.gramDet b0 stop hinv.stop_le *
          ((Hex.GramSchmidt.Int.gramDet b0 pos _) ^ (stop - m) * Hex.GramSchmidt.Int.gramDet b0 pos _) := by ring

/-- Stage-2 exact SVP on `[pos, m)` (+ optional LLL re-entry) finishes `GoodBlockInv` into `GenBkzStepRel`! -/
theorem goodBlockInv_finish_ce64 {k β pos m : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β} (hβ64 : β ≤ 72)
    {hpos : pos + 1 < k} {b0 b bNext : Hex.Matrix Int k k}
    (hinv : GoodBlockInv b0 b pos (min (pos + β) k) m)
    (hbNext_ind : bNext.independent)
    (hbNext_lat : ∀ v, Hex.Matrix.memLattice bNext v ↔ Hex.Matrix.memLattice b v)
    (hbNext_full : Hex.GramSchmidt.Int.gramDet bNext k le_rfl = Hex.GramSchmidt.Int.gramDet b k le_rfl)
    (hbNext_out : ∀ r (hr : r ≤ k), (r ≤ pos ∨ m ≤ r) →
      Hex.GramSchmidt.Int.gramDet bNext r hr ≤ Hex.GramSchmidt.Int.gramDet b r hr)
    (hbNext_p1_le : Hex.GramSchmidt.Int.gramDet bNext (pos + 1) (by omega) ≤
      Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega))
    (hbNext_svp :
      (Hex.GramSchmidt.Int.gramDet bNext (pos + 1) (by omega) : ℝ) ^ (m - pos) ≤
        (gammaBarRatCE64 (m - pos) : ℝ) ^ (m - pos) *
          (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) ^ (m - pos - 1) *
          (Hex.GramSchmidt.Int.gramDet b m (by have := hinv.m_le; omega) : ℝ)) :
    GenBkzStepRel hk hβ pos hpos b0 bNext := by
  let stop := min (pos + β) k
  let s := stop - pos
  have hm_lt : pos < m := hinv.pos_lt
  have hm_le : m ≤ stop := hinv.m_le
  have hs64 : s ≤ 72 := by dsimp [s, stop]; omega
  have hmp64 : m - pos ≤ 72 := by omega
  have hsplit : s = (m - pos) + (stop - m) := by dsimp [s]; omega
  have hd_n_p1_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet bNext (pos + 1) (by omega) : ℝ) := by
    exact_mod_cast (gramDet_pos_all bNext hbNext_ind (pos + 1) (by omega)).le
  have hd_b_pos_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) := by
    exact_mod_cast (gramDet_pos_all b hinv.ind pos (by omega)).le
  have hd_b_p1_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) : ℝ) := by
    exact_mod_cast (gramDet_pos_all b hinv.ind (pos + 1) (by omega)).le
  have hd_b0_pos_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) :=
    le_trans hd_b_pos_nn (by exact_mod_cast hinv.det_pos_le)
  have hgb_ge1 : (1 : ℝ) ≤ (gammaBarRatCE64 s : ℝ) := by
    exact_mod_cast gammaBarRatCE64_ge_one (by dsimp [s, stop]; omega) hs64
  have hgb_mono : (gammaBarRatCE64 (m - pos) : ℝ) ≤ (gammaBarRatCE64 s : ℝ) := by
    exact_mod_cast gammaBarRatCE64_mono (by omega) (by dsimp [s]; omega) hs64
  have hgb_pow : (gammaBarRatCE64 (m - pos) : ℝ) ^ (m - pos) ≤ (gammaBarRatCE64 s : ℝ) ^ s := by
    have h1 := pow_le_pow_left₀ (gammaBarRatCE64_pos_real (by omega) hmp64).le hgb_mono (m - pos)
    have h2 := pow_le_pow_right₀ hgb_ge1 (show m - pos ≤ s by dsimp [s]; omega)
    exact h1.trans h2
  have htrimR : (Hex.GramSchmidt.Int.gramDet b m (by omega) : ℝ) *
      (Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) : ℝ) ^ (stop - m) ≤
      (Hex.GramSchmidt.Int.gramDet b0 stop (Nat.min_le_right _ _) : ℝ) *
      (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) ^ (stop - m) := by
    exact_mod_cast hinv.trim_inv
  have hpos_pow_le : (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) ^ (m - pos - 1) ≤
      (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) ^ (m - pos - 1) :=
    pow_le_pow_left₀ hd_b_pos_nn (by exact_mod_cast hinv.det_pos_le) _
  have hp1_pow_le : (Hex.GramSchmidt.Int.gramDet bNext (pos + 1) (by omega) : ℝ) ^ (stop - m) ≤
      (Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) : ℝ) ^ (stop - m) :=
    pow_le_pow_left₀ hd_n_p1_nn (by exact_mod_cast hbNext_p1_le) _
  refine ⟨hbNext_ind, fun v => (hbNext_lat v).trans (hinv.lattice v),
    hbNext_full.trans hinv.fullDet,
    fun r hr hout => (hbNext_out r hr (by rcases hout with h1 | h2; exact Or.inl h1; exact Or.inr (hm_le.trans h2))).trans (hinv.det_outer_le r hr hout),
    ?_⟩
  change (Hex.GramSchmidt.Int.gramDet bNext (pos + 1) (by omega) : ℝ) ^ s ≤
    (gammaBarRatCE64 s : ℝ) ^ s *
      (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) ^ (s - 1) *
      (Hex.GramSchmidt.Int.gramDet b0 stop (Nat.min_le_right _ _) : ℝ)
  have hexp_pos : (m - pos - 1) + (stop - m) = s - 1 := by omega
  have hmul1 : (Hex.GramSchmidt.Int.gramDet bNext (pos + 1) (by omega) : ℝ) ^ s ≤
      ((gammaBarRatCE64 (m - pos) : ℝ) ^ (m - pos) *
        (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) ^ (m - pos - 1) *
        (Hex.GramSchmidt.Int.gramDet b m (by omega) : ℝ)) *
      (Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) : ℝ) ^ (stop - m) := by
    rw [hsplit, pow_add]
    exact mul_le_mul hbNext_svp hp1_pow_le (pow_nonneg hd_n_p1_nn _)
      (mul_nonneg (mul_nonneg (pow_nonneg (gammaBarRatCE64_pos_real (by omega) hmp64).le _)
        (pow_nonneg hd_b_pos_nn _)) (Nat.cast_nonneg _))
  have hmul2 :
      ((gammaBarRatCE64 (m - pos) : ℝ) ^ (m - pos) *
        (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) ^ (m - pos - 1)) *
      ((Hex.GramSchmidt.Int.gramDet b m (by omega) : ℝ) *
        (Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) : ℝ) ^ (stop - m)) ≤
      ((gammaBarRatCE64 s : ℝ) ^ s *
        (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) ^ (m - pos - 1)) *
      ((Hex.GramSchmidt.Int.gramDet b0 stop (Nat.min_le_right _ _) : ℝ) *
        (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) ^ (stop - m)) := by
    have ha : (gammaBarRatCE64 (m - pos) : ℝ) ^ (m - pos) *
        (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) ^ (m - pos - 1) ≤
        (gammaBarRatCE64 s : ℝ) ^ s *
        (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) ^ (m - pos - 1) :=
      mul_le_mul hgb_pow hpos_pow_le (pow_nonneg hd_b_pos_nn _) (pow_nonneg (by linarith) _)
    exact mul_le_mul ha htrimR
      (mul_nonneg (by exact_mod_cast (gramDet_pos_all b hinv.ind m (by omega)).le) (pow_nonneg hd_b_p1_nn _))
      (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hd_b0_pos_nn _))
  calc (Hex.GramSchmidt.Int.gramDet bNext (pos + 1) (by omega) : ℝ) ^ s
      ≤ ((gammaBarRatCE64 (m - pos) : ℝ) ^ (m - pos) *
          (Hex.GramSchmidt.Int.gramDet b pos (by omega) : ℝ) ^ (m - pos - 1)) *
        ((Hex.GramSchmidt.Int.gramDet b m (by omega) : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b (pos + 1) (by omega) : ℝ) ^ (stop - m)) := by linarith
    _ ≤ ((gammaBarRatCE64 s : ℝ) ^ s *
          (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) ^ (m - pos - 1)) *
        ((Hex.GramSchmidt.Int.gramDet b0 stop (Nat.min_le_right _ _) : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) ^ (stop - m)) := hmul2
    _ = (gammaBarRatCE64 s : ℝ) ^ s *
          ((Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) ^ (m - pos - 1) *
           (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) ^ (stop - m)) *
          (Hex.GramSchmidt.Int.gramDet b0 stop (Nat.min_le_right _ _) : ℝ) := by ring
    _ = (gammaBarRatCE64 s : ℝ) ^ s *
          (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) ^ (s - 1) *
          (Hex.GramSchmidt.Int.gramDet b0 stop (Nat.min_le_right _ _) : ℝ) := by
        rw [← pow_add, hexp_pos]

/-! ## Section 3: Two-Stage Progressive Gauss–Seidel `gammaBarRatCE64` Contraction -/

private theorem genBkzTourPrefixRel_inv_ce64_gs {k β : Nat}
    {hk : 2 ≤ k} {hβ : 2 ≤ β} (hβ64 : β ≤ 72)
    {m : Nat} {hm : m ≤ k - 1} {b b_m : Hex.Matrix Int k k}
    (htour : GenBkzTourPrefixRel (by omega : 1 ≤ k) hβ m hm b b_m)
    (hind : b.independent) (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b r hr ≤ gBar gammaBarRatCE64 k β r + c * martingaleWeight k r) :
    let c' := (1 - 1 / (bkzNGS k β : ℝ)) * c
    (∀ r (hr : r ≤ m),
      gTilde b_m r (by omega) ≤ gBar gammaBarRatCE64 k β r + c' * martingaleWeight k r) ∧
    (∀ r (hr : r ≤ k), min (m + β) k ≤ r →
      Hex.GramSchmidt.Int.gramDet b_m r hr ≤ Hex.GramSchmidt.Int.gramDet b r hr) := by
  let c' := (1 - 1 / (bkzNGS k β : ℝ)) * c
  induction htour with
  | zero b =>
    refine ⟨fun r hr => ?_, fun _ _ _ => le_rfl⟩
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0
    simp [gTilde_zero, gBar_zero, martingaleWeight_zero]
  | @succ m hm b b_m b_next hprev hstep ih =>
    have hrec := ih hind hinit
    have hb_m_ind : b_m.independent := genBkzTourPrefixRel_ind hprev hind
    have hb_next_ind : b_next.independent := hstep.ind
    have hb_m_full := genBkzTourPrefixRel_fullDet hprev
    have hb_next_full := hstep.fullDet
    refine ⟨fun r hr => ?_, fun r hr hmin => ?_⟩
    · rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · let stop := min (m + β) k
        let s := blockLen k β (m + 1)
        have hs2 : 2 ≤ s := by dsimp only [s, blockLen]; omega
        have hstep_gt := genBkzStepRel_gTilde_le_ce64 hβ64 hstep hb_m_ind
        have hstop_eq' : m + blockLen k β (m + 1) = stop := by dsimp only [stop, blockLen]; omega
        have hleft : gTilde b_m m (by omega) ≤ gBar gammaBarRatCE64 k β m + c' * martingaleWeight k m :=
          hrec.1 m le_rfl
        have hright : gTilde b_m stop (Nat.min_le_right _ _) ≤
            gBar gammaBarRatCE64 k β stop + c * martingaleWeight k stop := by
          have hdet_le := hrec.2 stop (Nat.min_le_right _ _) le_rfl
          exact (gTilde_mono hb_m_ind hb_m_full (Nat.min_le_right _ _) hdet_le).trans
            (hinit stop (Nat.min_le_right _ _))
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hw1_nn : (0 : ℝ) ≤ 1 - 1 / (s : ℝ) := by
          have h1s : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
          linarith [(div_le_one hs_pos).mpr h1s]
        have hw2_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
        have hsup' :
            Real.log (gammaBarRatCE64 s : ℝ) +
              (1 - 1 / (s : ℝ)) * gBar gammaBarRatCE64 k β m +
              (1 / (s : ℝ)) * gBar gammaBarRatCE64 k β stop ≤
              gBar gammaBarRatCE64 k β (m + 1) := by
          simpa only [Nat.add_sub_cancel, hstop_eq'] using
            gBar_supersolution gammaBarRatCE64 (k := k) (β := β) (i := m + 1) hβ (Nat.succ_pos m) (by omega)
        have hmart' :
            (1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k m +
              (1 / (s : ℝ)) * martingaleWeight k stop ≤
              (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k (m + 1) := by
          simpa only [Nat.add_sub_cancel, hstop_eq'] using
            martingaleWeight_gs_step_le (k := k) (β := β) (i := m + 1) hβ (Nat.succ_pos m) (by omega)
        have hstep_comb :
            gTilde b_next (m + 1) (by omega) ≤
              Real.log (gammaBarRatCE64 s : ℝ) +
                (1 - 1 / (s : ℝ)) * (gBar gammaBarRatCE64 k β m + c' * martingaleWeight k m) +
                (1 / (s : ℝ)) * (gBar gammaBarRatCE64 k β stop + c * martingaleWeight k stop) := by
          have h1 := mul_le_mul_of_nonneg_left hleft hw1_nn
          have h2 := mul_le_mul_of_nonneg_left hright hw2_nn
          have hstop_s : min (m + β) k - m = s := by dsimp only [s, blockLen]; omega
          have hstep_gt' :
              gTilde b_next (m + 1) (by omega) ≤
                Real.log (gammaBarRatCE64 s : ℝ) +
                  (1 - 1 / (s : ℝ)) * gTilde b_m m (by omega) +
                  (1 / (s : ℝ)) * gTilde b_m stop (Nat.min_le_right _ _) := by
            simpa only [hstop_s] using hstep_gt
          linarith
        have hcm := mul_le_mul_of_nonneg_left hmart' hc
        have hrearr :
            Real.log (gammaBarRatCE64 s : ℝ) +
              (1 - 1 / (s : ℝ)) * (gBar gammaBarRatCE64 k β m + c' * martingaleWeight k m) +
              (1 / (s : ℝ)) * (gBar gammaBarRatCE64 k β stop + c * martingaleWeight k stop) =
            (Real.log (gammaBarRatCE64 s : ℝ) + (1 - 1 / (s : ℝ)) * gBar gammaBarRatCE64 k β m +
              (1 / (s : ℝ)) * gBar gammaBarRatCE64 k β stop) +
              c * ((1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k m +
                (1 / (s : ℝ)) * martingaleWeight k stop) := by
          dsimp only [c']; ring
        have hrhs : gBar gammaBarRatCE64 k β (m + 1) + c' * martingaleWeight k (m + 1) =
            gBar gammaBarRatCE64 k β (m + 1) + c * ((1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k (m + 1)) := by
          dsimp only [c']; ring
        linarith
      · have hr_le_m : r ≤ m := Nat.le_of_lt_succ hlt
        have hdet_le := hstep.det_outside_le r (by omega) (Or.inl hr_le_m)
        exact (gTilde_mono hb_next_ind hb_next_full (by omega) hdet_le).trans (hrec.1 r hr_le_m)
    · have hmin_prev : min (m + β) k ≤ r := le_trans (by omega) hmin
      exact (hstep.det_outside_le r hr (Or.inr hmin_prev)).trans (hrec.2 r hr hmin_prev)

private theorem genBkzTourRel_inv_ce64_gs {k β : Nat}
    {hk : 2 ≤ k} {hβ : 2 ≤ β} (hβ64 : β ≤ 72)
    {b b' : Hex.Matrix Int k k} (htour : GenBkzTourRel (by omega : 1 ≤ k) hβ b b')
    (hind : b.independent) (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b r hr ≤ gBar gammaBarRatCE64 k β r + c * martingaleWeight k r) :
    ∀ r (hr : r ≤ k),
      gTilde b' r hr ≤ gBar gammaBarRatCE64 k β r + ((1 - 1 / (bkzNGS k β : ℝ)) * c) * martingaleWeight k r := by
  have h := genBkzTourPrefixRel_inv_ce64_gs (hk := hk) hβ64 htour hind c hc hinit
  intro r hr
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · rw [gTilde_full _ (by omega), gBar_full, martingaleWeight_full]; simp
  · exact h.1 r (by omega)

private theorem genBkzToursFromRel_inv_ce64_gs {k β : Nat}
    {hk : 2 ≤ k} {hβ : 2 ≤ β} (hβ64 : β ≤ 72)
    {b0 bT : Hex.Matrix Int k k} {T : Nat}
    (hrun : GenBkzToursFromRel (by omega : 1 ≤ k) hβ b0 bT T)
    (hind : b0.independent) (c0 : ℝ) (hc0 : 0 ≤ c0)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b0 r hr ≤ gBar gammaBarRatCE64 k β r + c0 * martingaleWeight k r) :
    ∀ r (hr : r ≤ k),
      gTilde bT r hr ≤ gBar gammaBarRatCE64 k β r +
        ((1 - 1 / (bkzNGS k β : ℝ)) ^ T * c0) * martingaleWeight k r := by
  induction hrun with
  | zero b =>
    simpa using hinit
  | @step T b0 bPrev bNext hprev htour ih =>
    have hindT : bPrev.independent := genBkzToursFromRel_ind hprev hind
    have hcf_nn : 0 ≤ 1 - 1 / (bkzNGS k β : ℝ) := gsContractionFactor_nonneg k β
    have hcT_nn : 0 ≤ (1 - 1 / (bkzNGS k β : ℝ)) ^ T * c0 := mul_nonneg (pow_nonneg hcf_nn T) hc0
    have hstep := genBkzTourRel_inv_ce64_gs (hk := hk) hβ64 htour hindT _ hcT_nn (ih hind hinit)
    intro r hr
    have hr' := hstep r hr
    have hpow : (1 - 1 / (bkzNGS k β : ℝ)) * ((1 - 1 / (bkzNGS k β : ℝ)) ^ T * c0) =
        (1 - 1 / (bkzNGS k β : ℝ)) ^ (T + 1) * c0 := by rw [pow_succ]; ring
    simpa only [hpow] using hr'

private theorem genBkzTourRel_small_ce64 {k β : Nat} {hk : 2 ≤ k} {hβ : 2 ≤ β} (hβ64 : β ≤ 72)
    (hkβ : k ≤ β) {b b' : Hex.Matrix Int k k}
    (htour : GenBkzTourRel (by omega : 1 ≤ k) hβ b b') (hind : b.independent) :
    (Hex.GramSchmidt.Int.gramDet b' 1 (by omega) : ℝ) ^ k ≤
      (gammaBarRatCE64 k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet b' k le_rfl : ℝ) := by
  -- Extract step 0 (`pos = 0`, `stop = min β k = k`) from `GenBkzTourPrefixRel`!
  have hprefix : ∀ (m : Nat) (hm : m ≤ k - 1) (bm : Hex.Matrix Int k k),
      GenBkzTourPrefixRel (by omega : 1 ≤ k) hβ m hm b bm →
      1 ≤ m →
      (Hex.GramSchmidt.Int.gramDet bm 1 (by omega) : ℝ) ^ k ≤
        (gammaBarRatCE64 k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bm k le_rfl : ℝ) := by
    clear hind
    intro m hm bm hp
    induction hp with
    | zero _ => intro h1; omega
    | @succ m hm' b0 b_m b_next hprev hstep ih =>
      intro _
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · cases hprev
        have hmin : min (0 + β) k = k := Nat.min_eq_right (by omega)
        have hpow := hstep.det_pos1_pow_le
        dsimp only at hpow
        have hdet_eq := Hex.GramSchmidt.Int.gramDet_subst_val b0 (min (0 + β) k) k (Nat.min_le_right _ _) le_rfl hmin
        have hs_eq : min (0 + β) k - 0 = k := by omega
        rw [hdet_eq, hs_eq, Hex.GramSchmidt.Int.gramDet_zero] at hpow
        simpa [hstep.fullDet] using hpow
      · have hprev_pow := ih (by omega) hm_pos
        have hdet1 : Hex.GramSchmidt.Int.gramDet b_next 1 (by omega) ≤
            Hex.GramSchmidt.Int.gramDet b_m 1 (by omega) :=
          hstep.det_outside_le 1 (by omega) (Or.inl (by omega))
        have hdet1R : (Hex.GramSchmidt.Int.gramDet b_next 1 (by omega) : ℝ) ≤
            (Hex.GramSchmidt.Int.gramDet b_m 1 (by omega) : ℝ) := by exact_mod_cast hdet1
        have hnn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet b_next 1 (by omega) : ℝ) := by
          exact_mod_cast (gramDet_pos_all b_next hstep.ind 1 (by omega)).le
        rw [hstep.fullDet]
        exact (pow_le_pow_left₀ hnn hdet1R k).trans hprev_pow
  exact hprefix (k - 1) le_rfl b' htour (by omega)

/-- Master Two-Stage Generalized Progressive Gauss–Seidel `gammaBarRatCE64` `HermiteShortVector` theorem. -/
theorem progGenBkzRunRel_hermiteShortVector_ce64_gs
    {n k β₁ β₂ : Nat} {hk : 1 ≤ k} (hkn : k ≤ n) {hβ₁ : 2 ≤ β₁} {hβ₂ : 2 ≤ β₂}
    (hβ12 : β₁ ≤ β₂) (hβ64 : β₂ ≤ 72)
    (hmu_anti : muBeta gammaBarRatCE64 β₂ ≤ muBeta gammaBarRatCE64 β₁)
    {T₁ T₂ : Nat} (hT₂ : 1 ≤ T₂)
    (gammaNum gammaDen : Nat)
    (hgamma : ∀ j, 1 ≤ j → j ≤ n →
      progBkzHermiteBound gammaBarRatCE64 (99 / 100) j β₁ T₁ β₂ T₂ ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (basis : Basis k) (hdet : basis.det ≠ 0)
    (bOut : Hex.Matrix Int k k)
    (hprog : ProgGenBkzRunRel hk hβ₁ hβ₂ (bkzFromBasis basis) bOut T₁ T₂) :
    HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk⟩)[i]) := by
  obtain ⟨bInit, bMid, hbInit_eq, hrun1, hrun2⟩ := hprog
  have hind0 := bkzFromBasis_independent basis hdet
  have hindInit : bInit.independent := by
    rw [hbInit_eq]; exact Hex.lllNative_independent _ (99 / 100) (by norm_num) (by norm_num) hk hind0
  have hredInit : Hex.isLLLReduced bInit (99 / 100) (1 / 2) := by
    rw [hbInit_eq]; exact Hex.lllNative_isLLLReduced _ (99 / 100) (by norm_num) (by norm_num) hk hind0
  have hindMid : bMid.independent := genBkzToursFromRel_ind hrun1 hindInit
  have hindOut : bOut.independent := genBkzToursFromRel_ind hrun2 hindMid
  have hfullInit : Hex.GramSchmidt.Int.gramDet bInit k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl := by
    rw [hbInit_eq]; exact lllNative_fullDet _ (99 / 100) (by norm_num) (by norm_num) hk hind0
  have hfullMid : Hex.GramSchmidt.Int.gramDet bMid k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
    (genBkzToursFromRel_fullDet hrun1).trans hfullInit
  have hfullOut : Hex.GramSchmidt.Int.gramDet bOut k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
    (genBkzToursFromRel_fullDet hrun2).trans hfullMid
  have hlatOut : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bOut v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v := by
    intro v
    have h1 := genBkzToursFromRel_memLattice_iff hrun2 v
    have h2 := genBkzToursFromRel_memLattice_iff hrun1 v
    have h3 : Hex.Matrix.memLattice bInit v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v := by
      rw [hbInit_eq]; exact Hex.lllNative_memLattice_iff _ (99 / 100) (by norm_num) (by norm_num) hk v
    exact h1.trans (h2.trans h3)
  refine ⟨bkzFirst_nonzero bOut hk hindOut, ?_, ?_⟩
  · apply bkzMemLattice_to_input basis
    rw [← hlatOut]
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
      · have hsmall : Real.sqrt (gammaBarRatCE64 k : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
          simpa [progBkzHermiteBound, hk1, hkβ] using hgk
        have hpow_out :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k ≤
              (gammaBarRatCE64 k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          cases hrun2 with
          | zero _ => omega
          | step hprev htour =>
            exact genBkzTourRel_small_ce64 (hk := hk2) hβ64 hkβ htour (genBkzToursFromRel_ind hprev hindMid)
        have hgb_nn : (0 : ℝ) ≤ (gammaBarRatCE64 k : ℝ) := (gammaBarRatCE64_pos_real (by omega) (by omega)).le
        have hdk_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := Nat.cast_nonneg _
        have hrhs_pow :
            ((gammaBarRatCE64 k : ℝ) *
              (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k =
            (gammaBarRatCE64 k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hdk_nn (by omega)]
        have hd1_le :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              (Real.sqrt (gammaBarRatCE64 k : ℝ)) ^ 2 *
                (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [Real.sq_sqrt hgb_nn]
          apply le_of_pow_le_pow_left₀ (n := k) (by omega)
            (mul_nonneg hgb_nn (Real.rpow_nonneg hdk_nn _))
          rw [hrhs_pow]
          exact hpow_out
        exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
          (Real.sqrt_nonneg _) hd1_le hsmall
      · -- Large regime `k > β₂`
        have hd1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) := by
          exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos bOut hindOut 1 hk (by omega)
        have hdk_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos bOut hindOut k le_rfl (by omega)
        have hgt1_eq : gTilde bOut 1 hk =
            Real.log (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) -
              (1 / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          unfold gTilde; simp
        have hgBar1 : gBar gammaBarRatCE64 k β₂ 1 =
            ((k : ℝ) - 1) * muBeta gammaBarRatCE64 β₂ + dBeta gammaBarRatCE64 β₂ / (k : ℝ) := by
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
        have hgb_beta1 : (1 : ℝ) ≤ (gammaBarRatCE64 β₁ : ℝ) := by
          exact_mod_cast gammaBarRatCE64_ge_one (by omega) (by omega)
        have hgb_beta2 : (1 : ℝ) ≤ (gammaBarRatCE64 β₂ : ℝ) := by
          exact_mod_cast gammaBarRatCE64_ge_one (by omega) hβ64
        have hslope_nn : (0 : ℝ) ≤ lllLogSlope (99 / 100) := lllLogSlope_nonneg (by norm_num) (by norm_num)
        by_cases hT1_0 : T₁ = 0
        · subst hT1_0
          cases hrun1
          have hinit2 : ∀ r (hr : r ≤ k),
              gTilde bInit r hr ≤ gBar gammaBarRatCE64 k β₂ r + lllLogSlope (99 / 100) * martingaleWeight k r := by
            intro r hr
            have hlll := initial_lll_defect_bound _ hk hindInit (by norm_num) (by norm_num) hredInit r hr
            have hgb_nn : 0 ≤ gBar gammaBarRatCE64 k β₂ r :=
              gBar_nonneg (gammaBarRat := gammaBarRatCE64) (k := k) hβ₂ hgb_beta2 r
            linarith
          have hinv2 := genBkzToursFromRel_inv_ce64_gs (hk := hk2) hβ64 hrun2 hindInit _ hslope_nn hinit2 1 hk
          rw [hgBar1, hw1] at hinv2
          have hgk' : Real.exp ((((k : ℝ) - 1) * muBeta gammaBarRatCE64 β₂ +
              dBeta gammaBarRatCE64 β₂ / (k : ℝ) +
              ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * lllLogSlope (99 / 100)) / 2) ≤
              (gammaNum : ℝ) / (gammaDen : ℝ) := by
            simpa [progBkzHermiteBound, hk1, hkβ] using hgk
          exact hfinish _ (by linarith) hgk'
        · have hinit1 : ∀ r (hr : r ≤ k),
              gTilde bInit r hr ≤ gBar gammaBarRatCE64 k β₁ r + lllLogSlope (99 / 100) * martingaleWeight k r := by
            intro r hr
            have hlll := initial_lll_defect_bound _ hk hindInit (by norm_num) (by norm_num) hredInit r hr
            have hgb_nn : 0 ≤ gBar gammaBarRatCE64 k β₁ r :=
              gBar_nonneg (gammaBarRat := gammaBarRatCE64) (k := k) hβ₁ hgb_beta1 r
            linarith
          have hinv1 := genBkzToursFromRel_inv_ce64_gs (hk := hk2) (hβ12.trans hβ64) hrun1 hindInit _ hslope_nn hinit1
          have hd_mono : dBeta gammaBarRatCE64 β₁ ≤ dBeta gammaBarRatCE64 β₂ :=
            dBeta_mono_of_mu_anti gammaBarRatCE64 hβ12 hmu_anti
          let c2_init : ℝ := (1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) +
            (muBeta gammaBarRatCE64 β₁ - muBeta gammaBarRatCE64 β₂)
          have hc2_nn : 0 ≤ c2_init := by
            dsimp only [c2_init]
            have h1 : 0 ≤ (1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) :=
              mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k β₁) T₁) hslope_nn
            linarith
          have hinit2 : ∀ r (hr : r ≤ k),
              gTilde bMid r hr ≤ gBar gammaBarRatCE64 k β₂ r + c2_init * martingaleWeight k r := by
            intro r hr
            have h1 := hinv1 r hr
            have hg_diff : gBar gammaBarRatCE64 k β₁ r ≤ gBar gammaBarRatCE64 k β₂ r +
                (muBeta gammaBarRatCE64 β₁ - muBeta gammaBarRatCE64 β₂) * martingaleWeight k r := by
              unfold gBar
              split_ifs
              · have hfrac : (0 : ℝ) ≤ (r : ℝ) / (k : ℝ) := by positivity
                nlinarith
              · rw [show r = k by omega, martingaleWeight_full]; linarith
            dsimp only [c2_init]; linarith
          have hinv2 := genBkzToursFromRel_inv_ce64_gs (hk := hk2) hβ64 hrun2 hindMid c2_init hc2_nn hinit2 1 hk
          rw [hgBar1, hw1] at hinv2
          have hgk' : Real.exp ((((k : ℝ) - 1) * muBeta gammaBarRatCE64 β₂ +
              dBeta gammaBarRatCE64 β₂ / (k : ℝ) +
              ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * c2_init) / 2) ≤
              (gammaNum : ℝ) / (gammaDen : ℝ) := by
            simpa [progBkzHermiteBound, hk1, hkβ, hT1_0, c2_init] using hgk
          exact hfinish _ (by linarith) hgk'

/-! ## Section 4: `BetaCertCE64` (`40, 63, 64`) and All 13 Target Certificates (`dim-128..1024`) -/

/-- Exact rational certificate bounding `muBeta gammaBarRatCE64 β` and `dBeta gammaBarRatCE64 β`. -/
structure BetaCertCE64 (β : Nat) (muHi dHi : Rat) : Prop where
  hβ : 2 ≤ β
  hmuHi_nn : 0 ≤ muHi
  hdHi_nn : 0 ≤ dHi
  hmuHi : muBeta gammaBarRatCE64 β ≤ (muHi : ℝ)
  hdHi : dBeta gammaBarRatCE64 β ≤ (dHi : ℝ)

theorem gammaBarRatCE64_pos_rat (s : Nat) (h1 : 1 ≤ s) (h64 : s ≤ 72) :
    0 < gammaBarRatCE64 s := by
  have h := gammaBarRatCE64_ge_one h1 h64
  linarith

theorem muLo_ce64_40 : ((763627 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE64 40 :=
  le_muBeta_of_cert gammaBarRatCE64 (by omega)
    (gammaBarRatCE64_pos_rat 40 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE64, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem muLo_ce64_63 : ((582403 / 16777216 : Rat) : ℝ) ≤ muBeta gammaBarRatCE64 63 :=
  le_muBeta_of_cert gammaBarRatCE64 (by omega)
    (gammaBarRatCE64_pos_rat 63 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE64, gammaBarCENum64, Finset.sum_range_succ, Nat.factorial])

theorem muLo_ce64_64 : ((144131 / 4194304 : Rat) : ℝ) ≤ muBeta gammaBarRatCE64 64 :=
  le_muBeta_of_cert gammaBarRatCE64 (by omega)
    (gammaBarRatCE64_pos_rat 64 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE64, gammaBarCENum64, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE64_40 : BetaCertCE64 40 (190907 / 4194304) (134185 / 16384) := by
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatCE64 (by omega)
      (gammaBarRatCE64_pos_rat 40 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE64, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatCE64 (by omega) (by norm_num) (by norm_num) muLo_ce64_40
      8 2
      (fun s hs1 hs2 => gammaBarRatCE64_pos_rat s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatCE64, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE64_63 : BetaCertCE64 63 (145601 / 4194304) (563547 / 32768) := by
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatCE64 (by omega)
      (gammaBarRatCE64_pos_rat 63 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE64, gammaBarCENum64, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatCE64 (by omega) (by norm_num) (by norm_num) muLo_ce64_63
      8 2
      (fun s hs1 hs2 => gammaBarRatCE64_pos_rat s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatCE64, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE64_64 : BetaCertCE64 64 (288263 / 8388608) (578239 / 32768) := by
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatCE64 (by omega)
      (gammaBarRatCE64_pos_rat 64 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE64, gammaBarCENum64, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatCE64 (by omega) (by norm_num) (by norm_num) muLo_ce64_64
      8 2
      (fun s hs1 hs2 => gammaBarRatCE64_pos_rat s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatCE64, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem muBeta_ce64_63_le_40 : muBeta gammaBarRatCE64 63 ≤ muBeta gammaBarRatCE64 40 := by
  have h1 := betaCertCE64_63.hmuHi
  have h2 := muLo_ce64_40
  push_cast at h1 h2; linarith

theorem muBeta_ce64_64_le_40 : muBeta gammaBarRatCE64 64 ≤ muBeta gammaBarRatCE64 40 := by
  have h1 := betaCertCE64_64.hmuHi
  have h2 := muLo_ce64_40
  push_cast at h1 h2; linarith

theorem muLo_ce64_67 : ((70055 / 2097152 : Rat) : ℝ) ≤ muBeta gammaBarRatCE64 67 :=
  le_muBeta_of_cert gammaBarRatCE64 (by omega)
    (gammaBarRatCE64_pos_rat 67 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE64, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE64_67 : BetaCertCE64 67 (560441 / 16777216) (621487 / 32768) := by
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatCE64 (by omega)
      (gammaBarRatCE64_pos_rat 67 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE64, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatCE64 (by omega) (by norm_num) (by norm_num) muLo_ce64_67
      8 2
      (fun s hs1 hs2 => gammaBarRatCE64_pos_rat s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatCE64, gammaBarCENum64, gammaBarCENum, Finset.sum_range_succ, Nat.factorial])

theorem muBeta_ce64_67_le_40 : muBeta gammaBarRatCE64 67 ≤ muBeta gammaBarRatCE64 40 := by
  have h1 := betaCertCE64_67.hmuHi
  have h2 := muLo_ce64_40
  push_cast at h1 h2; linarith

/-- Master rational verifier for `progBkzHermiteBound gammaBarRatCE64 (99/100)` across all `1 ≤ k ≤ n`. -/
theorem progBkzHermiteBound_ce64_two_le_rat
    {n β₁ T₁ β₂ T₂ gammaNum gammaDen : Nat}
    (hn : β₂ < n) (_hβ₁ : 2 ≤ β₁) (hβ₂ : 2 ≤ β₂) (hβ64 : β₂ ≤ 72) (hden : 0 < gammaDen)
    {muHi1 dHi1 muHi2 dHi2 muLo2 : Rat}
    (hcert1 : BetaCertCE64 β₁ muHi1 dHi1) (hcert2 : BetaCertCE64 β₂ muHi2 dHi2)
    (hmuLo2 : (muLo2 : ℝ) ≤ muBeta gammaBarRatCE64 β₂)
    (hmu_lo2_le_hi1 : muLo2 ≤ muHi1)
    {c1_hi : Rat} (hc1_nn : 0 ≤ c1_hi)
    (hc1 : (1 - 1 / (bkzNGS n β₁ : ℝ)) ^ T₁ ≤ (c1_hi : ℝ))
    {c2_hi : Rat} (_hc2_nn : 0 ≤ c2_hi)
    (hc2 : (1 - 1 / (bkzNGS n β₂ : ℝ)) ^ T₂ ≤ (c2_hi : ℝ))
    (m q : Nat) (hm : 1 ≤ m) (M : Rat)
    (hgamma_pos : 0 < gammaNum)
    (hsmall : gammaBarRatCE64 β₂ ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (hM_nn : 0 ≤ M)
    (hM_end : (((n - 1 : Nat) : Rat) * muHi2 + dHi2 / (n : Rat) +
        ((n - 1 : Nat) : Rat) * c2_hi * (c1_hi * (39467 / 262144) + (muHi1 - muLo2))) / 2 ≤ M)
    (hM_lo : (((β₂ : Nat) : Rat) * muHi2 + dHi2 / ((β₂ + 1 : Nat) : Rat) +
        ((β₂ : Nat) : Rat) * c2_hi * (c1_hi * (39467 / 262144) + (muHi1 - muLo2))) / 2 ≤ M)
    (hM_le : M ≤ ((2 ^ q : Nat) : Rat))
    (hexp : expUpperRat m q M ≤ (gammaNum : Rat) / (gammaDen : Rat)) :
    ∀ k, 1 ≤ k → k ≤ n →
      progBkzHermiteBound gammaBarRatCE64 (99 / 100) k β₁ T₁ β₂ T₂ ≤
        (gammaNum : ℝ) / (gammaDen : ℝ) := by
  intro k hk1 hkn
  have hrat_nn : (0 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by positivity
  by_cases hk1_eq : k = 1
  · subst hk1_eq
    have h1 : (1 : Rat) ≤ (gammaNum : Rat) / (gammaDen : Rat) := by
      have hgb1 := gammaBarRatCE64_ge_one (by omega) hβ64
      have hsq : (1 : Rat) ^ 2 ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2 := by
        simpa using hgb1.trans hsmall
      nlinarith [show (0 : Rat) ≤ (gammaNum : Rat) / (gammaDen : Rat) by positivity]
    have h1R : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr h1; simpa using h'
    simpa [progBkzHermiteBound] using h1R
  · by_cases hkβ : k ≤ β₂
    · have hmono : gammaBarRatCE64 k ≤ gammaBarRatCE64 β₂ :=
        gammaBarRatCE64_mono (by omega) hkβ hβ64
      have hsq : (gammaBarRatCE64 k : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
        have h' := (Rat.cast_le (K := ℝ)).mpr (hmono.trans hsmall); simpa using h'
      have hsqrt : Real.sqrt (gammaBarRatCE64 k : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) :=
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
        have hlo_k : ((β₂ + 1 : Nat) : Rat) ≤ (k : Rat) := by exact_mod_cast hk_gt
        have hk_n : (k : Rat) ≤ (n : Rat) := by exact_mod_cast hkn
        have hlo_n : ((β₂ + 1 : Nat) : Rat) ≤ (n : Rat) := hlo_k.trans hk_n
        have hinv_conv :
            (((n : Rat) - (k : Rat)) * (dHi2 / ((β₂ + 1 : Nat) : Rat)) +
              ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (dHi2 / (n : Rat))) ≥
            ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (dHi2 / (k : Rat)) := by
          have h1 : (0 : Rat) ≤ ((n : Rat) - (k : Rat)) * ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * dHi2 *
              ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) := by
            have := mul_nonneg (sub_nonneg.mpr hk_n) (sub_nonneg.mpr hlo_k)
            exact mul_nonneg (mul_nonneg this hd_nn) (sub_nonneg.mpr hlo_n)
          have hdiff :
              (((n : Rat) - (k : Rat)) * (dHi2 / ((β₂ + 1 : Nat) : Rat)) +
                ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (dHi2 / (n : Rat))) -
              ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (dHi2 / (k : Rat)) =
              ((n : Rat) - (k : Rat)) * ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * dHi2 *
                ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) /
                (((β₂ + 1 : Nat) : Rat) * (n : Rat) * (k : Rat)) := by
            field_simp [hlo_pos.ne', hn_pos.ne', hkR_pos.ne']; ring
          have hden_pos : (0 : Rat) < ((β₂ + 1 : Nat) : Rat) * (n : Rat) * (k : Rat) := by positivity
          linarith [div_nonneg h1 hden_pos.le]
        by_cases hlen0 : (n : Rat) = ((β₂ + 1 : Nat) : Rat)
        · have hk_eq : (k : Rat) = (n : Rat) := le_antisymm hk_n (hlen0 ▸ hlo_k)
          rw [hkm1, hk_eq]; linarith
        · have hlen_pos : (0 : Rat) < (n : Rat) - ((β₂ + 1 : Nat) : Rat) :=
            lt_of_le_of_ne (sub_nonneg.mpr hlo_n) (Ne.symm (sub_ne_zero.mpr hlen0))
          have hw1 : (0 : Rat) ≤ (n : Rat) - (k : Rat) := sub_nonneg.mpr hk_n
          have hw2 : (0 : Rat) ≤ (k : Rat) - ((β₂ + 1 : Nat) : Rat) := sub_nonneg.mpr hlo_k
          have hcomb := add_le_add (mul_le_mul_of_nonneg_left hlo_q hw1) (mul_le_mul_of_nonneg_left hhi_q hw2)
          have hlin : ((n : Rat) - (k : Rat)) * ((((β₂ + 1 : Nat) : Rat) - 1) * A) +
              ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (((n : Rat) - 1) * A) =
              ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (((k : Rat) - 1) * A) := by ring
          have hrhs_s : ((n : Rat) - (k : Rat)) * (2 * M) + ((k : Rat) - ((β₂ + 1 : Nat) : Rat)) * (2 * M) =
              ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (2 * M) := by ring
          have hmul_le : ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (((k : Rat) - 1) * A + dHi2 / (k : Rat)) ≤
              ((n : Rat) - ((β₂ + 1 : Nat) : Rat)) * (2 * M) := by linarith
          have hfinal := le_of_mul_le_mul_left hmul_le hlen_pos
          rw [hkm1]; linarith
      have hslope_le : lllLogSlope (99 / 100) ≤ ((39467 / 262144 : Rat) : ℝ) := by
        unfold lllLogSlope
        have h50 : (1 : ℝ) / (((99 / 100 : Rat) : ℝ) - 1 / 4) = (50 / 37 : ℝ) := by norm_num
        rw [h50]
        have hexp_ge : ((50 / 37 : Rat) : ℝ) ≤ Real.exp (((39467 / 131072 : Rat) : ℝ)) := by
          have h1 : (50 / 37 : Rat) ≤ expLowerScaled 6 2 (39467 / 131072) := by
            norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]
          exact (by exact_mod_cast h1 : ((50 / 37 : Rat) : ℝ) ≤ (expLowerScaled 6 2 (39467 / 131072) : ℝ)).trans
            (expLowerScaled_le_exp (by norm_num) 6 2)
        have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < (50 / 37 : ℝ)) (by simpa using hexp_ge)
        rw [Real.log_exp] at hlog
        push_cast at hlog ⊢; linarith
      have hexp_M : Real.exp (M : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        have h1 := exp_le_expUpperRat hM_nn m q (by omega) hM_le
        have h2 : (expUpperRat m q M : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hexp; simpa using h'
        exact h1.trans h2
      have harg_le :
          (((k : ℝ) - 1) * muBeta gammaBarRatCE64 β₂ + dBeta gammaBarRatCE64 β₂ / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ *
              ((1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) +
                (muBeta gammaBarRatCE64 β₁ - muBeta gammaBarRatCE64 β₂))) / 2 ≤ (M : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        have hslope_nn : (0 : ℝ) ≤ lllLogSlope (99 / 100) := lllLogSlope_nonneg (by norm_num) (by norm_num)
        have hp1_nn : (0 : ℝ) ≤ (1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ := pow_nonneg (gsContractionFactor_nonneg k β₁) T₁
        have hp2_nn : (0 : ℝ) ≤ (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ := pow_nonneg (gsContractionFactor_nonneg k β₂) T₂
        have hterm1 : (1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) ≤
            (c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) :=
          mul_le_mul hpow1_le hslope_le hslope_nn (by exact_mod_cast hc1_nn)
        have hdiff_mu : muBeta gammaBarRatCE64 β₁ - muBeta gammaBarRatCE64 β₂ ≤ (muHi1 : ℝ) - (muLo2 : ℝ) := by
          linarith [hcert1.hmuHi, hmuLo2]
        have hbr_nn : (0 : ℝ) ≤ (c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ)) := by
          have h1 : (0 : ℝ) ≤ (c1_hi : ℝ) := by exact_mod_cast hc1_nn
          have h2 : (0 : ℝ) ≤ ((muHi1 : ℝ) - (muLo2 : ℝ)) := by
            have : (muLo2 : ℝ) ≤ (muHi1 : ℝ) := by exact_mod_cast hmu_lo2_le_hi1
            linarith
          positivity
        have hprod2 : (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ *
            ((1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) +
              (muBeta gammaBarRatCE64 β₁ - muBeta gammaBarRatCE64 β₂)) ≤
            (c2_hi : ℝ) * ((c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) := by
          have hbr_le : (1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) +
              (muBeta gammaBarRatCE64 β₁ - muBeta gammaBarRatCE64 β₂) ≤
              (c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ)) := by linarith
          exact (mul_le_mul_of_nonneg_left hbr_le hp2_nn).trans (mul_le_mul_of_nonneg_right hpow2_le hbr_nn)
        have hmu2 := mul_le_mul_of_nonneg_left hcert2.hmuHi hkm1_nn
        have hd2 := div_le_div_of_nonneg_right hcert2.hdHi hk_pos.le
        have hconvR : ((((k : ℝ) - 1) * (A : ℝ) + (dHi2 : ℝ) / (k : ℝ)) / 2) ≤ (M : ℝ) := by
          have h' := (Rat.cast_le (K := ℝ)).mpr hconv
          have hkm1 : (((k - 1 : Nat) : Rat) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; push_cast; ring
          simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, hkm1] using h'
        have hAR : (A : ℝ) = (muHi2 : ℝ) + (c2_hi : ℝ) * ((c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) := by
          dsimp only [A]; push_cast; ring
        rw [hAR] at hconvR
        have hkm1_prod := mul_le_mul_of_nonneg_left hprod2 hkm1_nn
        linarith
      by_cases hT1_0 : T₁ = 0
      · subst hT1_0
        have h1_c1 : (1 : ℝ) ≤ (c1_hi : ℝ) := by simpa using hc1
        have harg0 :
            (((k : ℝ) - 1) * muBeta gammaBarRatCE64 β₂ + dBeta gammaBarRatCE64 β₂ / (k : ℝ) +
              ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * lllLogSlope (99 / 100)) / 2 ≤ (M : ℝ) := by
          have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            linarith
          have hp2_nn : (0 : ℝ) ≤ (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ := pow_nonneg (gsContractionFactor_nonneg k β₂) T₂
          have hslope_nn : (0 : ℝ) ≤ lllLogSlope (99 / 100) := lllLogSlope_nonneg (by norm_num) (by norm_num)
          have h2 : lllLogSlope (99 / 100) ≤ (c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ)) := by
            have hml : (0 : ℝ) ≤ (muHi1 : ℝ) - (muLo2 : ℝ) := by
              have : (muLo2 : ℝ) ≤ (muHi1 : ℝ) := by exact_mod_cast hmu_lo2_le_hi1
              linarith
            nlinarith
          have hbr_nn : (0 : ℝ) ≤ (c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ)) :=
            le_trans hslope_nn h2
          have hprod2 : (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * lllLogSlope (99 / 100) ≤
              (c2_hi : ℝ) * ((c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) :=
            (mul_le_mul_of_nonneg_left h2 hp2_nn).trans (mul_le_mul_of_nonneg_right hpow2_le hbr_nn)
          have hconvR : ((((k : ℝ) - 1) * (A : ℝ) + (dHi2 : ℝ) / (k : ℝ)) / 2) ≤ (M : ℝ) := by
            have h' := (Rat.cast_le (K := ℝ)).mpr hconv
            have hkm1 : (((k - 1 : Nat) : Rat) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; push_cast; ring
            simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, hkm1] using h'
          have hAR : (A : ℝ) = (muHi2 : ℝ) + (c2_hi : ℝ) * ((c1_hi : ℝ) * ((39467 / 262144 : Rat) : ℝ) + ((muHi1 : ℝ) - (muLo2 : ℝ))) := by
            dsimp only [A]; push_cast; ring
          rw [hAR] at hconvR
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hmu2 := mul_le_mul_of_nonneg_left hcert2.hmuHi hkm1_nn
          have hd2 := div_le_div_of_nonneg_right hcert2.hdHi hk_pos.le
          have hkm1_prod := mul_le_mul_of_nonneg_left hprod2 hkm1_nn
          linarith
        simpa [progBkzHermiteBound, hk1_eq, hkβ] using (Real.exp_le_exp.mpr harg0).trans hexp_M
      · simpa [progBkzHermiteBound, hk1_eq, hkβ, hT1_0] using (Real.exp_le_exp.mpr harg_le).trans hexp_M

/-! ### All 13 Kernel-Verified Wave-2B Target Theorems (`dim-128..1024`) -/

theorem target_w2_dim128 :
    ∀ k, 1 ≤ k → k ≤ 128 →
      progBkzHermiteBound gammaBarRatCE64 (99 / 100) k 40 48 64 24 ≤ (950 : ℝ) / 100 := by
  have hN1 : bkzNGS 128 40 = 4 := by decide
  have hN2 : bkzNGS 128 64 = 3 := by decide
  have hc1 : (1 - 1 / (4 : ℝ)) ^ 48 ≤ ((1 / 524288 : Rat) : ℝ) :=
    cT_cert_log (N := 4) (T := 48) (by omega) (rLog := 37707 / 131072) (cT_hi := 1 / 524288)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (3 : ℝ)) ^ 24 ≤ ((63 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 3) (T := 24) (by omega) (rLog := 53145 / 131072) (cT_hi := 63 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using
    progBkzHermiteBound_ce64_two_le_rat (n := 128) (β₁ := 40) (T₁ := 48) (β₂ := 64) (T₂ := 24)
      (gammaNum := 950) (gammaDen := 100) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE64_40 betaCertCE64_64 muLo_ce64_64 (by norm_num)
      (c1_hi := 1 / 524288) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 63 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      10 2 (by omega) (147526 / 65536) (by omega)
      (by norm_num [gammaBarRatCE64, gammaBarCENum64]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w2_dim160 :
    ∀ k, 1 ≤ k → k ≤ 160 →
      progBkzHermiteBound gammaBarRatCE64 (99 / 100) k 40 72 64 24 ≤ (1624 : ℝ) / 100 := by
  have hN1 : bkzNGS 160 40 = 6 := by decide
  have hN2 : bkzNGS 160 64 = 3 := by decide
  have hc1 : (1 - 1 / (6 : ℝ)) ^ 72 ≤ ((3 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 6) (T := 72) (by omega) (rLog := 23897 / 131072) (cT_hi := 3 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (3 : ℝ)) ^ 24 ≤ ((63 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 3) (T := 24) (by omega) (rLog := 53145 / 131072) (cT_hi := 63 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using
    progBkzHermiteBound_ce64_two_le_rat (n := 160) (β₁ := 40) (T₁ := 72) (β₂ := 64) (T₂ := 24)
      (gammaNum := 1624) (gammaDen := 100) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE64_40 betaCertCE64_64 muLo_ce64_64 (by norm_num)
      (c1_hi := 3 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 63 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      10 2 (by omega) (182656 / 65536) (by omega)
      (by norm_num [gammaBarRatCE64, gammaBarCENum64]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w2_dim192 :
    ∀ k, 1 ≤ k → k ≤ 192 →
      progBkzHermiteBound gammaBarRatCE64 (99 / 100) k 40 84 64 32 ≤ (2788 : ℝ) / 100 := by
  have hN1 : bkzNGS 192 40 = 7 := by decide
  have hN2 : bkzNGS 192 64 = 4 := by decide
  have hc1 : (1 - 1 / (7 : ℝ)) ^ 84 ≤ ((3 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 7) (T := 84) (by omega) (rLog := 5051 / 32768) (cT_hi := 3 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (4 : ℝ)) ^ 32 ≤ ((53 / 524288 : Rat) : ℝ) :=
    cT_cert_log (N := 4) (T := 32) (by omega) (rLog := 37707 / 131072) (cT_hi := 53 / 524288)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using
    progBkzHermiteBound_ce64_two_le_rat (n := 192) (β₁ := 40) (T₁ := 84) (β₂ := 64) (T₂ := 32)
      (gammaNum := 2788) (gammaDen := 100) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE64_40 betaCertCE64_64 muLo_ce64_64 (by norm_num)
      (c1_hi := 3 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 53 / 524288) (by norm_num) (by rw [hN2]; exact hc2)
      10 2 (by omega) (218090 / 65536) (by omega)
      (by norm_num [gammaBarRatCE64, gammaBarCENum64]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w2_dim208 :
    ∀ k, 1 ≤ k → k ≤ 208 →
      progBkzHermiteBound gammaBarRatCE64 (99 / 100) k 40 96 64 32 ≤ (3657 : ℝ) / 100 := by
  have hN1 : bkzNGS 208 40 = 8 := by decide
  have hN2 : bkzNGS 208 64 = 4 := by decide
  have hc1 : (1 - 1 / (8 : ℝ)) ^ 96 ≤ ((3 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 8) (T := 96) (by omega) (rLog := 8751 / 65536) (cT_hi := 3 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (4 : ℝ)) ^ 32 ≤ ((53 / 524288 : Rat) : ℝ) :=
    cT_cert_log (N := 4) (T := 32) (by omega) (rLog := 37707 / 131072) (cT_hi := 53 / 524288)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using
    progBkzHermiteBound_ce64_two_le_rat (n := 208) (β₁ := 40) (T₁ := 96) (β₂ := 64) (T₂ := 32)
      (gammaNum := 3657) (gammaDen := 100) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE64_40 betaCertCE64_64 muLo_ce64_64 (by norm_num)
      (c1_hi := 3 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 53 / 524288) (by norm_num) (by rw [hN2]; exact hc2)
      10 2 (by omega) (235876 / 65536) (by omega)
      (by norm_num [gammaBarRatCE64, gammaBarCENum64]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w2_dim224 :
    ∀ k, 1 ≤ k → k ≤ 224 →
      progBkzHermiteBound gammaBarRatCE64 (99 / 100) k 40 120 64 40 ≤ (4800 : ℝ) / 100 := by
  have hN1 : bkzNGS 224 40 = 10 := by decide
  have hN2 : bkzNGS 224 64 = 5 := by decide
  have hc1 : (1 - 1 / (10 : ℝ)) ^ 120 ≤ ((1 / 262144 : Rat) : ℝ) :=
    cT_cert_log (N := 10) (T := 120) (by omega) (rLog := 13809 / 131072) (cT_hi := 1 / 262144)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (5 : ℝ)) ^ 40 ≤ ((35 / 262144 : Rat) : ℝ) :=
    cT_cert_log (N := 5) (T := 40) (by omega) (rLog := 29247 / 131072) (cT_hi := 35 / 262144)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using
    progBkzHermiteBound_ce64_two_le_rat (n := 224) (β₁ := 40) (T₁ := 120) (β₂ := 64) (T₂ := 40)
      (gammaNum := 4800) (gammaDen := 100) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE64_40 betaCertCE64_64 muLo_ce64_64 (by norm_num)
      (c1_hi := 1 / 262144) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 35 / 262144) (by norm_num) (by rw [hN2]; exact hc2)
      10 2 (by omega) (253697 / 65536) (by omega)
      (by norm_num [gammaBarRatCE64, gammaBarCENum64]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w2_dim256 :
    ∀ k, 1 ≤ k → k ≤ 256 →
      progBkzHermiteBound gammaBarRatCE64 (99 / 100) k 40 144 64 48 ≤ (8277 : ℝ) / 100 := by
  have hN1 : bkzNGS 256 40 = 12 := by decide
  have hN2 : bkzNGS 256 64 = 6 := by decide
  have hc1 : (1 - 1 / (12 : ℝ)) ^ 144 ≤ ((1 / 262144 : Rat) : ℝ) :=
    cT_cert_log (N := 12) (T := 144) (by omega) (rLog := 2851 / 32768) (cT_hi := 1 / 262144)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (6 : ℝ)) ^ 48 ≤ ((83 / 524288 : Rat) : ℝ) :=
    cT_cert_log (N := 6) (T := 48) (by omega) (rLog := 23897 / 131072) (cT_hi := 83 / 524288)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using
    progBkzHermiteBound_ce64_two_le_rat (n := 256) (β₁ := 40) (T₁ := 144) (β₂ := 64) (T₂ := 48)
      (gammaNum := 8277) (gammaDen := 100) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE64_40 betaCertCE64_64 muLo_ce64_64 (by norm_num)
      (c1_hi := 1 / 262144) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 83 / 524288) (by norm_num) (by rw [hN2]; exact hc2)
      10 3 (by omega) (289411 / 65536) (by omega)
      (by norm_num [gammaBarRatCE64, gammaBarCENum64]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w2_dim320 :
    ∀ k, 1 ≤ k → k ≤ 320 →
      progBkzHermiteBound gammaBarRatCE64 (99 / 100) k 40 216 64 64 ≤ (24689 : ℝ) / 100 := by
  have hN1 : bkzNGS 320 40 = 18 := by decide
  have hN2 : bkzNGS 320 64 = 8 := by decide
  have hc1 : (1 - 1 / (18 : ℝ)) ^ 216 ≤ ((5 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 18) (T := 216) (by omega) (rLog := 7491 / 131072) (cT_hi := 5 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (8 : ℝ)) ^ 64 ≤ ((51 / 262144 : Rat) : ℝ) :=
    cT_cert_log (N := 8) (T := 64) (by omega) (rLog := 8751 / 65536) (cT_hi := 51 / 262144)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using
    progBkzHermiteBound_ce64_two_le_rat (n := 320) (β₁ := 40) (T₁ := 216) (β₂ := 64) (T₂ := 64)
      (gammaNum := 24689) (gammaDen := 100) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE64_40 betaCertCE64_64 muLo_ce64_64 (by norm_num)
      (c1_hi := 5 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 51 / 262144) (by norm_num) (by rw [hN2]; exact hc2)
      10 3 (by omega) (361033 / 65536) (by omega)
      (by norm_num [gammaBarRatCE64, gammaBarCENum64]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w2_dim400 :
    ∀ k, 1 ≤ k → k ≤ 400 →
      progBkzHermiteBound gammaBarRatCE64 (99 / 100) k 40 324 64 88 ≤ (97080 : ℝ) / 100 := by
  have hN1 : bkzNGS 400 40 = 27 := by decide
  have hN2 : bkzNGS 400 64 = 11 := by decide
  have hc1 : (1 - 1 / (27 : ℝ)) ^ 324 ≤ ((3 / 524288 : Rat) : ℝ) :=
    cT_cert_log (N := 27) (T := 324) (by omega) (rLog := 2473 / 65536) (cT_hi := 3 / 524288)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (11 : ℝ)) ^ 88 ≤ ((239 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 11) (T := 88) (by omega) (rLog := 3123 / 32768) (cT_hi := 239 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat] using
    progBkzHermiteBound_ce64_two_le_rat (n := 400) (β₁ := 40) (T₁ := 324) (β₂ := 64) (T₂ := 88)
      (gammaNum := 97080) (gammaDen := 100) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE64_40 betaCertCE64_64 muLo_ce64_64 (by norm_num)
      (c1_hi := 3 / 524288) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 239 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      10 3 (by omega) (450764 / 65536) (by omega)
      (by norm_num [gammaBarRatCE64, gammaBarCENum64]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w2_dim512 :
    ∀ k, 1 ≤ k → k ≤ 512 →
      progBkzHermiteBound gammaBarRatCE64 (99 / 100) k 40 528 64 144 ≤ (6621 : ℝ) / 1 := by
  have hN1 : bkzNGS 512 40 = 44 := by decide
  have hN2 : bkzNGS 512 64 = 18 := by decide
  have hc1 : (1 - 1 / (44 : ℝ)) ^ 528 ≤ ((3 / 524288 : Rat) : ℝ) :=
    cT_cert_log (N := 44) (T := 528) (by omega) (rLog := 3013 / 131072) (cT_hi := 3 / 524288)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (18 : ℝ)) ^ 144 ≤ ((35 / 131072 : Rat) : ℝ) :=
    cT_cert_log (N := 18) (T := 144) (by omega) (rLog := 7491 / 131072) (cT_hi := 35 / 131072)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce64_two_le_rat (n := 512) (β₁ := 40) (T₁ := 528) (β₂ := 64) (T₂ := 144)
      (gammaNum := 6621) (gammaDen := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE64_40 betaCertCE64_64 muLo_ce64_64 (by norm_num)
      (c1_hi := 3 / 524288) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 35 / 131072) (by norm_num) (by rw [hN2]; exact hc2)
      10 4 (by omega) (576580 / 65536) (by omega)
      (by norm_num [gammaBarRatCE64, gammaBarCENum64]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w2_dim640 :
    ∀ k, 1 ≤ k → k ≤ 640 →
      progBkzHermiteBound gammaBarRatCE64 (99 / 100) k 40 804 64 216 ≤ (59517 : ℝ) / 1 := by
  have hN1 : bkzNGS 640 40 = 67 := by decide
  have hN2 : bkzNGS 640 64 = 27 := by decide
  have hc1 : (1 - 1 / (67 : ℝ)) ^ 804 ≤ ((3 / 524288 : Rat) : ℝ) :=
    cT_cert_log (N := 67) (T := 804) (by omega) (rLog := 1971 / 131072) (cT_hi := 3 / 524288)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (27 : ℝ)) ^ 216 ≤ ((303 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 27) (T := 216) (by omega) (rLog := 2473 / 65536) (cT_hi := 303 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce64_two_le_rat (n := 640) (β₁ := 40) (T₁ := 804) (β₂ := 64) (T₂ := 216)
      (gammaNum := 59517) (gammaDen := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE64_40 betaCertCE64_64 muLo_ce64_64 (by norm_num)
      (c1_hi := 3 / 524288) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 303 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      10 4 (by omega) (720503 / 65536) (by omega)
      (by norm_num [gammaBarRatCE64, gammaBarCENum64]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w2_dim768 :
    ∀ k, 1 ≤ k → k ≤ 768 →
      progBkzHermiteBound gammaBarRatCE64 (99 / 100) k 40 1152 64 136 ≤ (599453 : ℝ) / 1 := by
  have hN1 : bkzNGS 768 40 = 96 := by decide
  have hN2 : bkzNGS 768 64 = 38 := by decide
  have hc1 : (1 - 1 / (96 : ℝ)) ^ 1152 ≤ ((7 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 96) (T := 1152) (by omega) (rLog := 343 / 32768) (cT_hi := 7 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (38 : ℝ)) ^ 136 ≤ ((27905 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 38) (T := 136) (by omega) (rLog := 3495 / 131072) (cT_hi := 27905 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce64_two_le_rat (n := 768) (β₁ := 40) (T₁ := 1152) (β₂ := 64) (T₂ := 136)
      (gammaNum := 599453) (gammaDen := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE64_40 betaCertCE64_64 muLo_ce64_64 (by norm_num)
      (c1_hi := 7 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 27905 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      10 4 (by omega) (871876 / 65536) (by omega)
      (by norm_num [gammaBarRatCE64, gammaBarCENum64]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w2_dim896 :
    ∀ k, 1 ≤ k → k ≤ 896 →
      progBkzHermiteBound gammaBarRatCE64 (99 / 100) k 40 1400 63 424 ≤ (5641293 : ℝ) / 1 := by
  have hN1 : bkzNGS 896 40 = 130 := by decide
  have hN2 : bkzNGS 896 63 = 53 := by decide
  have hc1 : (1 - 1 / (130 : ℝ)) ^ 1400 ≤ ((11 / 524288 : Rat) : ℝ) :=
    cT_cert_log (N := 130) (T := 1400) (by omega) (rLog := 253 / 32768) (cT_hi := 11 / 524288)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (53 : ℝ)) ^ 424 ≤ ((327 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 53) (T := 424) (by omega) (rLog := 39 / 2048) (cT_hi := 327 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce64_two_le_rat (n := 896) (β₁ := 40) (T₁ := 1400) (β₂ := 63) (T₂ := 424)
      (gammaNum := 5641293) (gammaDen := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE64_40 betaCertCE64_63 muLo_ce64_63 (by norm_num)
      (c1_hi := 11 / 524288) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 327 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      10 4 (by omega) (1018798 / 65536) (by omega)
      (by norm_num [gammaBarRatCE64, gammaBarCENum64]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

theorem target_w2_dim1024 :
    ∀ k, 1 ≤ k → k ≤ 1024 →
      progBkzHermiteBound gammaBarRatCE64 (99 / 100) k 40 2400 67 900 ≤ (26585353 : ℝ) / 1 := by
  have hN1 : bkzNGS 1024 40 = 170 := by decide
  have hN2 : bkzNGS 1024 67 = 61 := by decide
  have hc1 : (1 - 1 / (170 : ℝ)) ^ 2400 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 170) (T := 2400) (by omega) (rLog := 773 / 131072) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have hc2 : (1 - 1 / (61 : ℝ)) ^ 900 ≤ ((1 / 1048576 : Rat) : ℝ) :=
    cT_cert_log (N := 61) (T := 900) (by omega) (rLog := 1083 / 65536) (cT_hi := 1 / 1048576)
      (by norm_num) (by norm_num) 5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]) 6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    progBkzHermiteBound_ce64_two_le_rat (n := 1024) (β₁ := 40) (T₁ := 2400) (β₂ := 67) (T₂ := 900)
      (gammaNum := 26585353) (gammaDen := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      betaCertCE64_40 betaCertCE64_67 muLo_ce64_67 (by norm_num)
      (c1_hi := 1 / 1048576) (by norm_num) (by rw [hN1]; exact hc1)
      (c2_hi := 1 / 1048576) (by norm_num) (by rw [hN2]; exact hc2)
      10 5 (by omega) (1120395 / 65536) (by omega)
      (by norm_num [gammaBarRatCE64, gammaBarCENum64]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

/-! ## Section 5: Preconditioned L1 Coordinate Bound (`dim-1024` at full `β = 63`!) -/

/-- Exact telescoping L1 bound: if `|z_u| ≤ R_u + (1/2) * ∑_{t > u} |z_t|` for all `u < s`,
then `∑_{u < s} |z_u| ≤ ∑_{u < s} (3/2)^u * R_u`! -/
theorem l1_sum_le_geom_weights {s : Nat} (z : Fin s → Int) (R : Nat → ℝ)
    (hstep : ∀ u : Fin s, |(z u : ℝ)| ≤ R u.val + (1 / 2 : ℝ) * ∑ t ∈ Finset.Ioi u, |(z t : ℝ)|) :
    ∑ u : Fin s, |(z u : ℝ)| ≤ ∑ u ∈ Finset.range s, (3 / 2 : ℝ) ^ u * R u := by
  have hsuf : ∀ d : Nat, d ≤ s →
      ∑ u ∈ Finset.univ.filter (fun u : Fin s => s - d ≤ u.val), |(z u : ℝ)| ≤
        ∑ j ∈ Finset.range d, (3 / 2 : ℝ) ^ j * R (s - d + j) := by
    intro d
    induction d with
    | zero =>
      intro _
      have hempty : Finset.univ.filter (fun u : Fin s => s ≤ u.val) = ∅ := by
        ext u; simp
      rw [Nat.sub_zero, hempty]; simp
    | succ d ih =>
      intro hd
      let u0 : Fin s := ⟨s - (d + 1), by omega⟩
      have hsplit : Finset.univ.filter (fun u : Fin s => s - (d + 1) ≤ u.val) =
          insert u0 (Finset.univ.filter (fun u : Fin s => s - d ≤ u.val)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, u0]; omega
      have hnot : u0 ∉ Finset.univ.filter (fun u : Fin s => s - d ≤ u.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, u0]; omega
      have hIoi : Finset.Ioi u0 = Finset.univ.filter (fun u : Fin s => s - d ≤ u.val) := by
        ext u; simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, u0]; omega
      rw [hsplit, Finset.sum_insert hnot]
      have h0 := hstep u0
      rw [hIoi] at h0
      have hih := ih (by omega)
      have hrec : ∑ j ∈ Finset.range (d + 1), (3 / 2 : ℝ) ^ j * R (s - (d + 1) + j) =
          R (s - (d + 1)) + (3 / 2 : ℝ) * ∑ j ∈ Finset.range d, (3 / 2 : ℝ) ^ j * R (s - d + j) := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_zero, one_mul, Nat.add_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hidx : s - (d + 1) + (j + 1) = s - d + j := by omega
        rw [hidx, pow_succ]; ring
      rw [hrec]
      dsimp only [u0] at h0
      linarith
  have hall := hsuf s le_rfl
  have huniv : Finset.univ.filter (fun u : Fin s => s - s ≤ u.val) = Finset.univ := by
    ext u; simp
  rw [huniv] at hall
  simpa only [Nat.sub_self, Nat.zero_add] using hall

/-- Exact per-level shifted coordinate bound using the true Gram–Schmidt ratio
`‖b*_{pos}‖² / ‖b*_{pos+u}‖² = (D[pos+1]/D[pos]) / (D[pos+u+1]/D[pos+u])`. -/
theorem shifted_coord_sq_le_det_ratio {k : Nat} (sState : Hex.Internal.LLLState k k)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ k)
    (z : Fin (stop - pos) → Int)
    (hle : blockClearedNorm sState pos stop hstop z ≤
      blockClearedNorm sState pos stop hstop (blockUnit0 pos stop))
    (u : Fin (stop - pos)) :
    ((z u : ℝ) + ∑ t ∈ Finset.Ioi u,
      ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
        ⟨pos + t.val, by omega⟩ ⟨pos + u.val, by omega⟩ : Rat) : ℝ) * (z t : ℝ)) ^ 2 ≤
      ((Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ)) /
      ((Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val) (by omega) : ℝ)) := by
  have hterm : blockWeight sState pos stop hstop u * (blockNumer sState pos stop hstop z u) ^ 2 ≤
      blockWeight sState pos stop hstop ⟨0, by omega⟩ *
        (blockD1 sState pos stop hstop ⟨0, by omega⟩) ^ 2 := by
    have h1 : blockWeight sState pos stop hstop u * (blockNumer sState pos stop hstop z u) ^ 2 ≤
        blockClearedNorm sState pos stop hstop z :=
      Finset.single_le_sum (fun v _ => mul_nonneg (blockWeight_pos sState hvalid hind pos stop hstop v).le (sq_nonneg _))
        (Finset.mem_univ u)
    exact (h1.trans hle).trans_eq (blockClearedNorm_unit0 sState pos stop hpos hstop)
  have hbu := bareiss_term_eq sState hvalid hind pos stop hstop z u
  have hb0 := bareiss_term_eq sState hvalid hind pos stop hstop (blockUnit0 pos stop) ⟨0, by omega⟩
  have hnum0 : blockNumer sState pos stop hstop (blockUnit0 pos stop) ⟨0, by omega⟩ =
      blockD1 sState pos stop hstop ⟨0, by omega⟩ := by
    unfold blockNumer blockTailSum
    have htail : ∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin (stop - pos)),
        blockNu sState pos stop hstop t ⟨0, by omega⟩ * blockUnit0 pos stop t = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hne : t.val ≠ 0 := by have := Finset.mem_Ioi.mp ht; exact Nat.ne_of_gt this
      simp [blockUnit0, hne]
    rw [htail]; simp [blockUnit0]
  have hcoeff0 : ((blockUnit0 pos stop ⟨0, by omega⟩ : Rat) + ∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin (stop - pos)),
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
        ⟨pos + t.val, by omega⟩ ⟨pos + 0, by omega⟩ * (blockUnit0 pos stop t : Rat)) = 1 := by
    have htail : ∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin (stop - pos)),
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
          ⟨pos + t.val, by omega⟩ ⟨pos + 0, by omega⟩ * (blockUnit0 pos stop t : Rat) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hne : t.val ≠ 0 := by have := Finset.mem_Ioi.mp ht; exact Nat.ne_of_gt this
      simp [blockUnit0, hne]
    rw [htail]; simp [blockUnit0]
  rw [hnum0, hcoeff0, one_pow, one_mul] at hb0
  have hP_pos : (0 : Rat) < (blockProd sState pos stop hstop : Rat) := by
    exact_mod_cast blockProd_pos sState hvalid hind pos stop hstop
  have htermQ : ((blockWeight sState pos stop hstop u * (blockNumer sState pos stop hstop z u) ^ 2 : Int) : Rat) ≤
      ((blockWeight sState pos stop hstop ⟨0, by omega⟩ * (blockD1 sState pos stop hstop ⟨0, by omega⟩) ^ 2 : Int) : Rat) := by
    exact_mod_cast hterm
  rw [hbu, hb0] at htermQ
  have hmulQ := le_of_mul_le_mul_left htermQ hP_pos
  have hns_u := Hex.GramSchmidt.Int.basis_normSq sState.b hind (pos + u.val) (by omega)
  have hns_0 := Hex.GramSchmidt.Int.basis_normSq sState.b hind pos (by omega)
  have hmulR :
      ((z u : ℝ) + ∑ t ∈ Finset.Ioi u,
        ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
          ⟨pos + t.val, by omega⟩ ⟨pos + u.val, by omega⟩ : Rat) : ℝ) * (z t : ℝ)) ^ 2 *
      (((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + u.val, by omega⟩).normSq : ℝ) ≤
      (((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq : ℝ) := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hmulQ
    simpa [Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_sum, Rat.cast_intCast] using hc
  have hns_uR : ((((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + u.val, by omega⟩).normSq : Rat) : ℝ) =
      (Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val) (by omega) : ℝ) := by
    have hc := congrArg (fun q : Rat => (q : ℝ)) hns_u; simpa using hc
  have hns_0R : ((((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq : Rat) : ℝ) =
      (Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ) := by
    have hc := congrArg (fun q : Rat => (q : ℝ)) hns_0; simpa using hc
  rw [hns_uR, hns_0R] at hmulR
  have hden_pos : (0 : ℝ) <
      (Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val) (by omega) : ℝ) := by
    have h1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val + 1) (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all sState.b hind (pos + u.val + 1) (by omega)
    have h2 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val) (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all sState.b hind (pos + u.val) (by omega)
    exact div_pos h1 h2
  rw [le_div_iff₀ hden_pos]
  exact hmulR

/-- Joint quadratic ellipsoid bound summing all `s` Gram–Schmidt coordinates simultaneously:
`∑_{u < s} (z_u + ∑_{t > u} μ_{t,u} z_t)^2 / ratio_u ≤ 1`! -/
theorem shifted_coord_weighted_sum_le_one {k : Nat} (sState : Hex.Internal.LLLState k k)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ k)
    (z : Fin (stop - pos) → Int)
    (hle : blockClearedNorm sState pos stop hstop z ≤
      blockClearedNorm sState pos stop hstop (blockUnit0 pos stop)) :
    ∑ u : Fin (stop - pos),
      ((z u : ℝ) + ∑ t ∈ Finset.Ioi u,
        ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
          ⟨pos + t.val, by omega⟩ ⟨pos + u.val, by omega⟩ : Rat) : ℝ) * (z t : ℝ)) ^ 2 /
      (((Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ)) /
      ((Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val) (by omega) : ℝ))) ≤ 1 := by
  have hb0 := bareiss_term_eq sState hvalid hind pos stop hstop (blockUnit0 pos stop) ⟨0, by omega⟩
  have hnum0 : blockNumer sState pos stop hstop (blockUnit0 pos stop) ⟨0, by omega⟩ =
      blockD1 sState pos stop hstop ⟨0, by omega⟩ := by
    unfold blockNumer blockTailSum
    have htail : ∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin (stop - pos)),
        blockNu sState pos stop hstop t ⟨0, by omega⟩ * blockUnit0 pos stop t = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hne : t.val ≠ 0 := by have := Finset.mem_Ioi.mp ht; exact Nat.ne_of_gt this
      simp [blockUnit0, hne]
    rw [htail]; simp [blockUnit0]
  have hcoeff0 : ((blockUnit0 pos stop ⟨0, by omega⟩ : Rat) + ∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin (stop - pos)),
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
        ⟨pos + t.val, by omega⟩ ⟨pos + 0, by omega⟩ * (blockUnit0 pos stop t : Rat)) = 1 := by
    have htail : ∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin (stop - pos)),
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
          ⟨pos + t.val, by omega⟩ ⟨pos + 0, by omega⟩ * (blockUnit0 pos stop t : Rat) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hne : t.val ≠ 0 := by have := Finset.mem_Ioi.mp ht; exact Nat.ne_of_gt this
      simp [blockUnit0, hne]
    rw [htail]; simp [blockUnit0]
  rw [hnum0, hcoeff0, one_pow, one_mul] at hb0
  have hsumQ : ((blockClearedNorm sState pos stop hstop z : Int) : Rat) =
      (blockProd sState pos stop hstop : Rat) * ∑ u : Fin (stop - pos),
        ((z u : Rat) + ∑ t ∈ Finset.Ioi u,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
            ⟨pos + t.val, by omega⟩ ⟨pos + u.val, by omega⟩ * (z t : Rat)) ^ 2 *
        ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + u.val, by omega⟩).normSq := by
    unfold blockClearedNorm
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact bareiss_term_eq sState hvalid hind pos stop hstop z u
  have hunitQ : ((blockClearedNorm sState pos stop hstop (blockUnit0 pos stop) : Int) : Rat) =
      (blockProd sState pos stop hstop : Rat) *
        ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq := by
    rw [blockClearedNorm_unit0 sState pos stop hpos hstop]
    exact hb0
  have hleQ : ((blockClearedNorm sState pos stop hstop z : Int) : Rat) ≤
      ((blockClearedNorm sState pos stop hstop (blockUnit0 pos stop) : Int) : Rat) := by
    exact_mod_cast hle
  rw [hsumQ, hunitQ] at hleQ
  have hP_pos : (0 : Rat) < (blockProd sState pos stop hstop : Rat) := by
    exact_mod_cast blockProd_pos sState hvalid hind pos stop hstop
  have hmulQ := le_of_mul_le_mul_left hleQ hP_pos
  have hmulR :
      ∑ u : Fin (stop - pos),
        ((z u : ℝ) + ∑ t ∈ Finset.Ioi u,
          ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
            ⟨pos + t.val, by omega⟩ ⟨pos + u.val, by omega⟩ : Rat) : ℝ) * (z t : ℝ)) ^ 2 *
        (((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + u.val, by omega⟩).normSq : ℝ) ≤
      (((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq : ℝ) := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hmulQ
    simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_intCast] using hc
  have hns_0R : ((((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq : Rat) : ℝ) =
      (Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ) := by
    have hc := congrArg (fun q : Rat => (q : ℝ)) (Hex.GramSchmidt.Int.basis_normSq sState.b hind pos (by omega))
    simpa using hc
  have h0_pos : (0 : ℝ) <
      (Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ) := by
    have h1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all sState.b hind (pos + 1) (by omega)
    have h2 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all sState.b hind pos (by omega)
    exact div_pos h1 h2
  have hdiv := (div_le_one h0_pos).mpr (hmulR.trans_eq hns_0R)
  rw [Finset.sum_div] at hdiv
  refine (Finset.sum_congr rfl fun u _ => ?_).symm.trans_le hdiv
  have hns_uR : ((((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + u.val, by omega⟩).normSq : Rat) : ℝ) =
      (Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val) (by omega) : ℝ) := by
    have hc := congrArg (fun q : Rat => (q : ℝ)) (Hex.GramSchmidt.Int.basis_normSq sState.b hind (pos + u.val) (by omega))
    simpa using hc
  have hu_pos : (0 : ℝ) <
      (Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val) (by omega) : ℝ) := by
    have h1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val + 1) (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all sState.b hind (pos + u.val + 1) (by omega)
    have h2 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b (pos + u.val) (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all sState.b hind (pos + u.val) (by omega)
    exact div_pos h1 h2
  rw [hns_uR]
  field_simp [h0_pos.ne', hu_pos.ne']

/-- Log-ratio upper bound from `WindowBkzRunRel` (`gTildeWin`) + LLL + tail-trim `D[hi]*D[lo] ≤ D[hi-1]*D[lo+1]`:
for any `a ≤ u < s`, `-ln R_u` is bounded by BOTH `u * ln(50/37)` AND
`((s - a) * g_1 + g_a + ((u-a)(u-a+1)/2 + (s-1-u)(s-2-u)/2) * ln(50/37)) / (u - a + 1)`! -/
theorem neg_log_det_ratio_le_of_gsVec_trim {k lo hi : Nat} (b : Hex.Matrix Int k k)
    (hind : b.independent) (hred : Hex.isLLLReduced b (99 / 100) (1 / 2))
    (hlen : 2 ≤ hi - lo) (hhi : hi ≤ k)
    (htrim : Hex.GramSchmidt.Int.gramDet b hi hhi * Hex.GramSchmidt.Int.gramDet b lo (by omega) ≤
      Hex.GramSchmidt.Int.gramDet b (hi - 1) (by omega) * Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega))
    (y : Nat → ℝ) (hy : ∀ r (hr : r ≤ hi - lo), gTildeWin b lo hi (by omega) hhi r hr ≤ y r)
    (u : Nat) (hu : u < hi - lo) :
    let s := hi - lo
    let ratio := ((Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) /
      ((Hex.GramSchmidt.Int.gramDet b (lo + u + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet b (lo + u) (by omega) : ℝ))
    (Real.log ratio ≤ (u : ℝ) * Real.log ((50 : ℝ) / 37)) ∧
    (∀ a, a ≤ u →
      ((u - a + 1 : Nat) : ℝ) * Real.log ratio ≤
        ((s - a : Nat) : ℝ) * y 1 + y a +
          ((((u - a) * (u - a + 1) + (s - 1 - u) * (s - 2 - u)) / 2 : Nat) : ℝ) *
            Real.log ((50 : ℝ) / 37)) := by
  intro s ratio
  have hlnq_nn : (0 : ℝ) ≤ Real.log ((50 : ℝ) / 37) := Real.log_nonneg (by norm_num)
  -- Helper: `phi t = ln(‖b*_{lo}‖² / ‖b*_{lo+t}‖²)` for `t < s`
  let phi : Nat → ℝ := fun t =>
    if ht : t < s then
      (Real.log (Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) -
        Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) -
      (Real.log (Hex.GramSchmidt.Int.gramDet b (lo + t + 1) (by omega) : ℝ) -
        Real.log (Hex.GramSchmidt.Int.gramDet b (lo + t) (by omega) : ℝ))
    else 0
  have hphi_eq_ratio : phi u = Real.log ratio := by
    dsimp only [phi, ratio]
    rw [dif_pos hu]
    have h1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all b hind (lo + 1) (by omega)
    have h0 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all b hind lo (by omega)
    have hu1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b (lo + u + 1) (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all b hind (lo + u + 1) (by omega)
    have hu0 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b (lo + u) (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all b hind (lo + u) (by omega)
    rw [Real.log_div (div_pos h1 h0).ne' (div_pos hu1 hu0).ne',
        Real.log_div h1.ne' h0.ne', Real.log_div hu1.ne' hu0.ne']
  -- LLL step: `phi (t + 1) - phi t ≤ ln(50/37)` for `t + 1 < s`
  have hphi_step : ∀ t, t + 1 < s → phi (t + 1) ≤ phi t + Real.log ((50 : ℝ) / 37) := by
    intro t ht1
    have hδη : (1 / 2 : Rat) * (1 / 2) < (99 / 100 : Rat) := by norm_num
    have htele := Hex.Internal.LLLCore.teleBoundAdd b hred hδη (lo + t) 1 (by omega)
    have hteleR : ((((Hex.GramSchmidt.Int.basis b).row ⟨lo + t, by omega⟩).normSq : Rat) : ℝ) ≤
        ((50 : ℝ) / 37) * ((((Hex.GramSchmidt.Int.basis b).row ⟨lo + t + 1, by omega⟩).normSq : Rat) : ℝ) := by
      have hc := (Rat.cast_le (K := ℝ)).mpr htele
      have hr : ((((99 / 100 : Rat) - (1 / 2 : Rat) * (1 / 2))⁻¹ : Rat) : ℝ) = (50 : ℝ) / 37 := by norm_num
      have hr2 : (((1 / ((99 / 100 : Rat) - (1 / 2 : Rat) * (1 / 2)) : Rat)) : ℝ) = (50 : ℝ) / 37 := by norm_num
      simpa only [Hex.Internal.LLLCore.basisNormSq, pow_one, Rat.cast_mul, hr, hr2] using hc
    have hns0 : ((((Hex.GramSchmidt.Int.basis b).row ⟨lo + t, by omega⟩).normSq : Rat) : ℝ) =
        (Hex.GramSchmidt.Int.gramDet b (lo + t + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b (lo + t) (by omega) : ℝ) := by
      have hc := congrArg (fun q : Rat => (q : ℝ)) (Hex.GramSchmidt.Int.basis_normSq b hind (lo + t) (by omega))
      simpa using hc
    have hns1 : ((((Hex.GramSchmidt.Int.basis b).row ⟨lo + t + 1, by omega⟩).normSq : Rat) : ℝ) =
        (Hex.GramSchmidt.Int.gramDet b (lo + (t + 1) + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b (lo + (t + 1)) (by omega) : ℝ) := by
      have hc := congrArg (fun q : Rat => (q : ℝ)) (Hex.GramSchmidt.Int.basis_normSq b hind (lo + (t + 1)) (by omega))
      have hf : (⟨lo + t + 1, by omega⟩ : Fin k) = ⟨lo + (t + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hf]; simpa using hc
    rw [hns0, hns1] at hteleR
    have hd0 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b (lo + t) (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all b hind (lo + t) (by omega)
    have hd1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b (lo + t + 1) (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all b hind (lo + t + 1) (by omega)
    have hd2 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b (lo + (t + 1) + 1) (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all b hind (lo + (t + 1) + 1) (by omega)
    have hd1' : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b (lo + (t + 1)) (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all b hind (lo + (t + 1)) (by omega)
    have hlog := Real.log_le_log (div_pos hd1 hd0) hteleR
    rw [Real.log_div hd1.ne' hd0.ne', Real.log_mul (by norm_num) (div_pos hd2 hd1').ne',
        Real.log_div hd2.ne' hd1'.ne'] at hlog
    dsimp only [phi]
    simp only [ht1, show t < s by omega, ↓reduceDIte]
    linarith
  -- Multi-step LLL: `phi j - phi i ≤ (j - i) * ln(50/37)` for `i ≤ j < s`
  have hphi_diff : ∀ i j, i ≤ j → j < s → phi j ≤ phi i + ((j - i : Nat) : ℝ) * Real.log ((50 : ℝ) / 37) := by
    intro i j hij hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := hphi_step (i + d) (by omega)
      have h2 := ih (by omega) (by omega)
      have hadd : i + (d + 1) = (i + d) + 1 := by omega
      have hsub1 : i + (d + 1) - i = d + 1 := by omega
      have hsub2 : i + d - i = d := by omega
      rw [hsub1, hadd]; rw [hsub2] at h2; push_cast; linarith
  -- Base `phi 0 = 0` and tail-trim `0 ≤ phi (s - 1)`
  have hphi_zero : phi 0 = 0 := by dsimp only [phi]; simp [show 0 < s by omega]
  have hphi_last_nn : 0 ≤ phi (s - 1) := by
    dsimp only [phi]; simp only [show s - 1 < s by omega, ↓reduceDIte]
    have h1 : lo + (s - 1) + 1 = hi := by omega
    have h2 : lo + (s - 1) = hi - 1 := by omega
    rw [Hex.GramSchmidt.Int.gramDet_subst_val b (lo + (s - 1) + 1) hi (by omega) hhi h1,
        Hex.GramSchmidt.Int.gramDet_subst_val b (lo + (s - 1)) (hi - 1) (by omega) (by omega) h2]
    have hd_lo : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all b hind lo (by omega)
    have hd_p1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all b hind (lo + 1) (by omega)
    have hd_hi : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) := by
      exact_mod_cast gramDet_pos_all b hind hi hhi
    have hd_hm1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b (hi - 1) (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all b hind (hi - 1) (by omega)
    have htrimR : (Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) * (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ) ≤
        (Hex.GramSchmidt.Int.gramDet b (hi - 1) (by omega) : ℝ) * (Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) := by
      exact_mod_cast htrim
    have hlog := Real.log_le_log (mul_pos hd_hi hd_lo) htrimR
    rw [Real.log_mul hd_hi.ne' hd_lo.ne', Real.log_mul hd_hm1.ne' hd_p1.ne'] at hlog
    linarith
  constructor
  · rw [← hphi_eq_ratio]
    have h := hphi_diff 0 u (Nat.zero_le u) hu
    simpa [hphi_zero] using h
  · intro a hau
    -- Exact telescoping sum `∑_{t ∈ Ico a s} phi t = (s - a) * gTildeWin 1 + gTildeWin a`!
    have hsum_eq : ∑ t ∈ Finset.Ico a s, phi t =
        ((s - a : Nat) : ℝ) * gTildeWin b lo hi (by omega) hhi 1 (by omega) +
        gTildeWin b lo hi (by omega) hhi a (by omega) := by
      have htel : ∀ m (hm : a + m ≤ s),
          ∑ t ∈ Finset.Ico a (a + m), phi t =
            (m : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) -
              Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) -
            (Real.log (Hex.GramSchmidt.Int.gramDet b (lo + a + m) (by omega) : ℝ) -
              Real.log (Hex.GramSchmidt.Int.gramDet b (lo + a) (by omega) : ℝ)) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          rw [show a + (m + 1) = (a + m) + 1 by omega,
              Finset.sum_Ico_succ_top (by omega : a ≤ a + m), ih (by omega)]
          have hlt : a + m < s := by omega
          dsimp only [phi]; simp only [hlt, ↓reduceDIte]
          have heq1 : lo + (a + m) + 1 = lo + a + (m + 1) := by omega
          have heq2 : lo + (a + m) = lo + a + m := by omega
          rw [Hex.GramSchmidt.Int.gramDet_subst_val b (lo + (a + m) + 1) (lo + a + (m + 1)) (by omega) (by omega) heq1,
              Hex.GramSchmidt.Int.gramDet_subst_val b (lo + (a + m)) (lo + a + m) (by omega) (by omega) heq2]
          push_cast; ring
      have hsm : a + (s - a) = s := by omega
      have h := htel (s - a) (by omega)
      have hIco : Finset.Ico a (a + (s - a)) = Finset.Ico a s := by rw [hsm]
      rw [hIco] at h
      have hlo_hi : lo + a + (s - a) = hi := by omega
      rw [Hex.GramSchmidt.Int.gramDet_subst_val b (lo + a + (s - a)) hi (by omega) hhi hlo_hi] at h
      rw [h]
      unfold gTildeWin
      have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsa : ((s - a : Nat) : ℝ) = (s : ℝ) - (a : ℝ) := by rw [Nat.cast_sub (by omega)]
      simp only [show hi - lo = s from rfl, Nat.cast_one]
      rw [hsa]; field_simp [hs_ne]; ring
    have hsum_ub : ∑ t ∈ Finset.Ico a s, phi t ≤ ((s - a : Nat) : ℝ) * y 1 + y a := by
      rw [hsum_eq]
      have h1 := mul_le_mul_of_nonneg_left (hy 1 (by omega)) (Nat.cast_nonneg (s - a))
      have h2 := hy a (by omega)
      linarith
    -- Lower bound `∑_{t ∈ Ico a s} phi t = ∑_{t ∈ Ico a (u+1)} phi t + ∑_{t ∈ Ico (u+1) s} phi t`!
    have hsplit_sum : ∑ t ∈ Finset.Ico a s, phi t =
        (∑ t ∈ Finset.Ico a (u + 1), phi t) + (∑ t ∈ Finset.Ico (u + 1) s, phi t) :=
      (Finset.sum_Ico_consecutive phi (by omega) (by omega)).symm
    have hleft_lb : ((u - a + 1 : Nat) : ℝ) * phi u -
        (((u - a) * (u - a + 1) / 2 : Nat) : ℝ) * Real.log ((50 : ℝ) / 37) ≤
        ∑ t ∈ Finset.Ico a (u + 1), phi t := by
      have hterm : ∀ t ∈ Finset.Ico a (u + 1),
          phi u - ((u - t : Nat) : ℝ) * Real.log ((50 : ℝ) / 37) ≤ phi t := fun t ht => by
        have ht' := Finset.mem_Ico.mp ht
        linarith [hphi_diff t u (by omega) hu]
      have h1 := Finset.sum_le_sum hterm
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.sum_mul] at h1
      have hcard : u + 1 - a = u - a + 1 := by omega
      rw [hcard] at h1
      have htri : ∑ t ∈ Finset.Ico a (u + 1), ((u - t : Nat) : ℝ) = (((u - a) * (u - a + 1) / 2 : Nat) : ℝ) := by
        have hnat : ∑ t ∈ Finset.Ico a (u + 1), (u - t) = (u - a) * (u - a + 1) / 2 := by
          have hbij : ∑ t ∈ Finset.Ico a (u + 1), (u - t) = ∑ j ∈ Finset.range (u - a + 1), j := by
            refine Finset.sum_bij (fun t _ => u - t) (fun t ht => ?_) (fun t1 ht1 t2 ht2 h => ?_) (fun j hj => ?_) (fun _ _ => rfl)
            · rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega
            · rw [Finset.mem_Ico] at ht1 ht2; omega
            · rw [Finset.mem_range] at hj; exact ⟨u - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          rw [hbij, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]
        exact_mod_cast hnat
      rw [htri] at h1; exact h1
    have hright_lb : -((((s - 1 - u) * (s - 2 - u) / 2 : Nat) : ℝ) * Real.log ((50 : ℝ) / 37)) ≤
        ∑ t ∈ Finset.Ico (u + 1) s, phi t := by
      have hterm : ∀ t ∈ Finset.Ico (u + 1) s,
          -(((s - 1 - t : Nat) : ℝ) * Real.log ((50 : ℝ) / 37)) ≤ phi t := fun t ht => by
        have ht' := Finset.mem_Ico.mp ht
        linarith [hphi_diff t (s - 1) (by omega) (by omega), hphi_last_nn]
      have h1 := Finset.sum_le_sum hterm
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at h1
      have htri : ∑ t ∈ Finset.Ico (u + 1) s, ((s - 1 - t : Nat) : ℝ) =
          (((s - 1 - u) * (s - 2 - u) / 2 : Nat) : ℝ) := by
        have hnat : ∑ t ∈ Finset.Ico (u + 1) s, (s - 1 - t) = (s - 1 - u) * (s - 2 - u) / 2 := by
          have hbij : ∑ t ∈ Finset.Ico (u + 1) s, (s - 1 - t) = ∑ j ∈ Finset.range (s - 1 - u), j := by
            refine Finset.sum_bij (fun t _ => s - 1 - t) (fun t ht => ?_) (fun t1 ht1 t2 ht2 h => ?_) (fun j hj => ?_) (fun _ _ => rfl)
            · rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega
            · rw [Finset.mem_Ico] at ht1 ht2; omega
            · rw [Finset.mem_range] at hj; exact ⟨s - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          rw [hbij, Finset.sum_range_id]
          cases hsu : s - 1 - u with
          | zero => simp [show s - 2 - u = 0 by omega]
          | succ m =>
            have : s - 2 - u = m := by omega
            rw [this]; simp [mul_comm]
        exact_mod_cast hnat
      rw [htri] at h1; exact h1
    have hdiv_sum : ((u - a) * (u - a + 1) / 2 : Nat) + ((s - 1 - u) * (s - 2 - u) / 2 : Nat) =
        ((u - a) * (u - a + 1) + (s - 1 - u) * (s - 2 - u)) / 2 := by
      have he1 : 2 ∣ (u - a) * (u - a + 1) := Nat.even_mul_succ_self (u - a) |>.two_dvd
      have he2 : 2 ∣ (s - 1 - u) * (s - 2 - u) := by
        cases hsu : s - 1 - u with
        | zero => simp
        | succ m =>
          have : s - 2 - u = m := by omega
          rw [this, mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd
      omega
    have hdiv_cast : (((u - a) * (u - a + 1) / 2 : Nat) : ℝ) + (((s - 1 - u) * (s - 2 - u) / 2 : Nat) : ℝ) =
        ((((u - a) * (u - a + 1) + (s - 1 - u) * (s - 2 - u)) / 2 : Nat) : ℝ) := by
      exact_mod_cast hdiv_sum
    have hfac : (((u - a) * (u - a + 1) / 2 : Nat) : ℝ) * Real.log ((50 : ℝ) / 37) +
        (((s - 1 - u) * (s - 2 - u) / 2 : Nat) : ℝ) * Real.log ((50 : ℝ) / 37) =
        ((((u - a) * (u - a + 1) + (s - 1 - u) * (s - 2 - u)) / 2 : Nat) : ℝ) * Real.log ((50 : ℝ) / 37) := by
      rw [← add_mul, hdiv_cast]
    have hcomb := add_le_add hleft_lb hright_lb
    rw [← hsplit_sum] at hcomb
    rw [← hphi_eq_ratio]
    linarith

/-- Pure-`Nat` per-level fixed-point log bound `X(s, u)` (at scale `2^24 = 16777216`) from
`gsIterList s 40 2525888 lnGbCENat64 4`. -/
def precondLogBoundNat (s u : Nat) : Nat :=
  let y := gsIterList s 40 2525888 lnGbCENat64 4
  let y1 := y.getD 1 0
  let lnq := 5051776
  (List.range (u + 1)).foldl (fun best a =>
    let tri := ((u - a) * (u - a + 1) + (s - 1 - u) * (s - 2 - u)) / 2
    let cand := ((s - a) * y1 + y.getD a 0 + tri * lnq + (u - a)) / (u - a + 1)
    min best cand) (u * lnq)

private theorem foldl_min_le_init (l : List Nat) (f : Nat → Nat) (init : Nat) :
    l.foldl (fun b a => min b (f a)) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (ih (min init (f x))).trans (Nat.min_le_left _ _)

private theorem foldl_min_le_mem (l : List Nat) (f : Nat → Nat) (init : Nat) {a : Nat} (ha : a ∈ l) :
    l.foldl (fun b x => min b (f x)) init ≤ f a := by
  induction l generalizing init with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact (foldl_min_le_init xs f (min init (f a))).trans (Nat.min_le_right _ _)
    · exact ih (min init (f x)) hmem

private theorem foldl_min_exists (l : List Nat) (f : Nat → Nat) (init : Nat) :
    l.foldl (fun b a => min b (f a)) init = init ∨
    ∃ a ∈ l, l.foldl (fun b a => min b (f a)) init = f a := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (min init (f x)) with h | ⟨a, ha, heq⟩
    · rcases min_choice init (f x) with hmin | hmin
      · exact Or.inl (h.trans hmin)
      · exact Or.inr ⟨x, List.mem_cons_self, h.trans hmin⟩
    · exact Or.inr ⟨a, List.mem_cons_of_mem x ha, heq⟩

/-- `ln(50/37) ≤ 5051776 / 16777216` (from `2 * 2525888 = 5051776`). -/
theorem log_50_37_le_fixed24 : Real.log ((50 : ℝ) / 37) ≤ (5051776 : ℝ) / 16777216 := by
  have h1 : (50 / 37 : Rat) ≤ expLowerScaled 6 2 (5051776 / 16777216) := by
    norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have h2 : ((50 / 37 : Rat) : ℝ) ≤ Real.exp (((5051776 / 16777216 : Rat) : ℝ)) :=
    (by exact_mod_cast h1 : ((50 / 37 : Rat) : ℝ) ≤ (expLowerScaled 6 2 (5051776 / 16777216) : ℝ)).trans
      (expLowerScaled_le_exp (by norm_num) 6 2)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < (50 / 37 : ℝ)) (by simpa using h2)
  rw [Real.log_exp] at hlog
  push_cast at hlog ⊢; exact hlog

/-- For any `s ∈ 41..63`, every `u < s` has `Real.log ratio ≤ precondLogBoundNat s u / 16777216`. -/
theorem log_det_ratio_le_precondLogBoundNat {k lo hi : Nat} {hk : 1 ≤ k}
    (b0 b : Hex.Matrix Int k k) (hind0 : b0.independent)
    (hred : Hex.isLLLReduced b (99 / 100) (1 / 2))
    (hlen : 2 ≤ hi - lo) (hhi : hi ≤ k)
    (hrun : WindowBkzRunRel hk (by omega : 2 ≤ 40) lo hi hhi (99 / 100) (by norm_num) (by norm_num) b0 b 4)
    (htrim : Hex.GramSchmidt.Int.gramDet b hi hhi * Hex.GramSchmidt.Int.gramDet b lo (by omega) ≤
      Hex.GramSchmidt.Int.gramDet b (hi - 1) (by omega) * Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega))
    (u : Nat) (hu : u < hi - lo) :
    Real.log (((Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) /
      ((Hex.GramSchmidt.Int.gramDet b (lo + u + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet b (lo + u) (by omega) : ℝ))) ≤
      (precondLogBoundNat (hi - lo) u : ℝ) / 16777216 := by
  have hind := windowBkzRunRel_independent hrun hind0
  let y := gsIterList (hi - lo) 40 2525888 lnGbCENat64 4
  have hy : ∀ r (hr : r ≤ hi - lo), gTildeWin b lo hi (by omega) hhi r hr ≤ (y.getD r 0 : ℝ) / 16777216 :=
    windowBkzRunRel_ce64_gsVec_le (by omega) hlen hhi hrun hind0
  have hneg := neg_log_det_ratio_le_of_gsVec_trim b hind hred hlen hhi htrim (fun r => (y.getD r 0 : ℝ) / 16777216) hy u hu
  have hlnq := log_50_37_le_fixed24
  let ratio : ℝ :=
    ((Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) /
      (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) /
    ((Hex.GramSchmidt.Int.gramDet b (lo + u + 1) (by omega) : ℝ) /
      (Hex.GramSchmidt.Int.gramDet b (lo + u) (by omega) : ℝ))
  change Real.log ratio ≤ (precondLogBoundNat (hi - lo) u : ℝ) / 16777216
  unfold precondLogBoundNat
  dsimp only
  rcases foldl_min_exists (List.range (u + 1))
    (fun a => ((hi - lo - a) * y.getD 1 0 + y.getD a 0 +
      (((u - a) * (u - a + 1) + (hi - lo - 1 - u) * (hi - lo - 2 - u)) / 2) * 5051776 + (u - a)) / (u - a + 1))
    (u * 5051776) with h0 | ⟨a, ha_mem, ha_eq⟩
  · rw [h0]; push_cast
    calc Real.log ratio ≤ (u : ℝ) * Real.log ((50 : ℝ) / 37) := hneg.1
      _ ≤ (u : ℝ) * ((5051776 : ℝ) / 16777216) := mul_le_mul_of_nonneg_left hlnq (Nat.cast_nonneg u)
      _ = (u : ℝ) * 5051776 / 16777216 := by ring
  · rw [ha_eq]
    have hau : a ≤ u := Nat.lt_succ_iff.mp (List.mem_range.mp ha_mem)
    have h2 : ((u - a + 1 : Nat) : ℝ) * Real.log ratio ≤
        ((hi - lo - a : Nat) : ℝ) * ((y.getD 1 0 : ℝ) / 16777216) +
        (y.getD a 0 : ℝ) / 16777216 +
        ((((u - a) * (u - a + 1) + (hi - lo - 1 - u) * (hi - lo - 2 - u)) / 2 : Nat) : ℝ) *
          Real.log ((50 : ℝ) / 37) := hneg.2 a hau
    let tri : Nat := ((u - a) * (u - a + 1) + (hi - lo - 1 - u) * (hi - lo - 2 - u)) / 2
    let num : Nat := (hi - lo - a) * y.getD 1 0 + y.getD a 0 + tri * 5051776
    let den : Nat := u - a + 1
    have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (show 0 < den by omega)
    have hceil : (num : Nat) ≤ ((num + (u - a)) / den) * den := by
      have hdiv := Nat.div_add_mod (num + (u - a)) den
      have hmod := Nat.mod_lt (num + (u - a)) (show 0 < den by omega)
      have hdm : den * ((num + (u - a)) / den) = ((num + (u - a)) / den) * den := Nat.mul_comm _ _
      omega
    have hceilR : (num : ℝ) ≤ (((num + (u - a)) / den : Nat) : ℝ) * (den : ℝ) := by exact_mod_cast hceil
    have hnum_le : ((hi - lo - a : Nat) : ℝ) * ((y.getD 1 0 : ℝ) / 16777216) +
        (y.getD a 0 : ℝ) / 16777216 + (tri : ℝ) * Real.log ((50 : ℝ) / 37) ≤
        (num : ℝ) / 16777216 := by
      have htr := mul_le_mul_of_nonneg_left hlnq (Nat.cast_nonneg tri)
      dsimp only [num]; push_cast; linarith
    have hcomb : (den : ℝ) * Real.log ratio ≤ (((num + (u - a)) / den : Nat) : ℝ) / 16777216 * (den : ℝ) := by
      calc (den : ℝ) * Real.log ratio
          ≤ (num : ℝ) / 16777216 := h2.trans hnum_le
        _ ≤ (((num + (u - a)) / den : Nat) : ℝ) * (den : ℝ) / 16777216 := by linarith
        _ = (((num + (u - a)) / den : Nat) : ℝ) / 16777216 * (den : ℝ) := by ring
    exact le_of_mul_le_mul_left (by linarith : (den : ℝ) * Real.log ratio ≤ (den : ℝ) * ((((num + (u - a)) / den : Nat) : ℝ) / 16777216)) hden_pos

/-- Exact Cauchy–Schwarz `L1^2` upper bound for `41 ≤ s ≤ 67` in `dim-1024`:
`((∑_{u < s} |z_u|) : ℝ)^2 ≤ precondL1SqBoundRat s` where
`precondL1SqBoundRat s * 50^1023 * 1024 < 37^1023 * 2^544`! -/
private def precondBucketCut (s : Nat) : Nat → Nat
  | 0 => 0
  | 1 => if s ≤ 62 then s else if s ≤ 65 then 53 else if s = 66 then 56 else 52
  | 2 => if s ≤ 62 then s else if s ≤ 65 then 61 else if s = 66 then 60 else 56
  | 3 => if s ≤ 65 then s else if s = 66 then 63 else 58
  | 4 => if s ≤ 66 then s else 60
  | 5 => if s ≤ 66 then s else 61
  | 6 => if s ≤ 66 then s else 62
  | 7 => if s ≤ 66 then s else 63
  | 8 => if s ≤ 66 then s else 64
  | 9 => if s ≤ 66 then s else 65
  | 10 => if s ≤ 66 then s else 66
  | _ => s

private def precondBucketIdxAux (s u : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => if u < precondBucketCut s (b + 1) then precondBucketIdxAux s u b else b + 1

private def precondBucketIdx (s u : Nat) : Nat := precondBucketIdxAux s u 10

private def precondX65 : Nat → Nat | 0 => 209332822 | 1 => 177101117 | _ => 145095892
private def precondX66 : Nat → Nat | 0 => 212174592 | 1 => 172080404 | 2 => 156382336 | _ => 141193764
private def precondX67 : Nat → Nat
  | 0 => 216623278 | 1 => 191327322 | 2 => 177820623 | 3 => 170429861
  | 4 => 162543976 | 5 => 158320660 | 6 => 153751458 | 7 => 148728052
  | 8 => 142964349 | 9 => 135666287 | _ => 121222866

private def precondR65 : Nat → Nat | 0 => 51215 | 1 => 19599 | _ => 7551
private def precondR66 : Nat → Nat | 0 => 55741 | 1 => 16875 | 2 => 10570 | _ => 6722
private def precondR67 : Nat → Nat
  | 0 => 63644 | 1 => 29947 | 2 => 20024 | 3 => 16065
  | 4 => 12701 | 5 => 11199 | 6 => 9773  | 7 => 8414
  | 8 => 7086  | 9 => 5701  | _ => 3707

private def precondBucketX (s b : Nat) : Nat :=
  if s ≤ 62 then 199799316
  else if s ≤ 65 then precondX65 b
  else if s = 66 then precondX66 b
  else precondX67 b

private def precondBucketR (s b : Nat) : Nat :=
  if s ≤ 62 then 38548
  else if s ≤ 65 then precondR65 b
  else if s = 66 then precondR66 b
  else precondR67 b

private theorem precondBucketX_ok :
    (List.range 68).all (fun s =>
      if 41 ≤ s then
        (List.range s).all (fun u =>
          decide (precondLogBoundNat s u ≤ precondBucketX s (precondBucketIdx s u)))
      else true) = true := by decide

private theorem precondBucketCut_mono (s : Nat) (hs1 : 41 ≤ s) (hs2 : s ≤ 67) :
    ∀ b < 11, precondBucketCut s b ≤ precondBucketCut s (b + 1) := by
  intro b hb
  interval_cases b <;> simp only [precondBucketCut] <;> split_ifs <;> omega

private theorem precondBucketIdxAux_eq (s u : Nat) (hs1 : 41 ≤ s) (hs2 : s ≤ 67) :
    ∀ n ≤ 10, ∀ b ≤ n, precondBucketCut s b ≤ u → u < precondBucketCut s (b + 1) →
      precondBucketIdxAux s u n = b := by
  intro n
  induction n with
  | zero => intro _ b hb _ _; simp only [precondBucketIdxAux]; omega
  | succ n ih =>
    intro hn b hb hlo hhi
    unfold precondBucketIdxAux
    rcases Nat.eq_or_lt_of_le hb with rfl | hlt
    · rw [ite_eq_right (by omega)]
    · have hle : precondBucketCut s (b + 1) ≤ precondBucketCut s (n + 1) := by
        have hstep : ∀ d, b + 1 + d ≤ 11 → precondBucketCut s (b + 1) ≤ precondBucketCut s (b + 1 + d) := by
          intro d
          induction d with
          | zero => intro _; exact le_rfl
          | succ d ihd =>
            intro hd
            exact (ihd (by omega)).trans (precondBucketCut_mono s hs1 hs2 (b + 1 + d) (by omega))
        have h := hstep (n + 1 - (b + 1)) (by omega)
        rwa [Nat.add_sub_cancel' (by omega)] at h
      rw [ite_eq_left (by omega)]
      exact ih (by omega) b (by omega) hlo hhi

private theorem precondBucketR_pos (s b : Nat) : 0 < precondBucketR s b := by
  unfold precondBucketR
  split_ifs
  · decide
  · rcases b with _ | _ | _ <;> simp [precondR65]
  · rcases b with _ | _ | _ | _ <;> simp [precondR66]
  · rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [precondR67]

private theorem exp_half_bucket_le (s b : Nat) (hs1 : 41 ≤ s) (hs2 : s ≤ 67) (hb : b < 11) :
    Real.exp ((precondBucketX s b : ℝ) / 33554432) ≤ (precondBucketR s b : ℝ) / 100 := by
  have hcert : ∀ X R : Nat, (X : Rat) / 33554432 ≤ (2 ^ 3 : Nat) →
      expUpperRat 8 3 ((X : Rat) / 33554432) ≤ (R : Rat) / 100 →
      Real.exp ((X : ℝ) / 33554432) ≤ (R : ℝ) / 100 := by
    intro X R hle hup
    have h1 := exp_le_expUpperRat (x := (X : Rat) / 33554432) (by positivity) 8 3 (by omega) hle
    have h2 : (expUpperRat 8 3 ((X : Rat) / 33554432) : ℝ) ≤ (R : ℝ) / 100 := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hup; simpa using h'
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h1.trans h2
  by_cases h62 : s ≤ 62
  · simp only [precondBucketX, precondBucketR, h62, ↓reduceIte]
    exact hcert 199799316 38548 (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  · by_cases h65 : s ≤ 65
    · simp only [precondBucketX, precondBucketR, h62, h65, ↓reduceIte]
      rcases (show b = 0 ∨ b = 1 ∨ 2 ≤ b by omega) with rfl | rfl | hb2
      · simp only [precondX65, precondR65]
        exact hcert 209332822 51215 (by norm_num)
          (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      · simp only [precondX65, precondR65]
        exact hcert 177101117 19599 (by norm_num)
          (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
        simp only [precondX65, precondR65]
        exact hcert 145095892 7551 (by norm_num)
          (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
    · by_cases h66 : s = 66
      · subst h66
        simp only [precondBucketX, precondBucketR, show ¬ (66 ≤ 62) by decide, show ¬ (66 ≤ 65) by decide, ↓reduceIte]
        rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ 3 ≤ b by omega) with rfl | rfl | rfl | hb3
        · simp only [precondX66, precondR66]
          exact hcert 212174592 55741 (by norm_num)
            (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
        · simp only [precondX66, precondR66]
          exact hcert 172080404 16875 (by norm_num)
            (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
        · simp only [precondX66, precondR66]
          exact hcert 156382336 10570 (by norm_num)
            (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
        · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 3 := ⟨b - 3, by omega⟩
          simp only [precondX66, precondR66]
          exact hcert 141193764 6722 (by norm_num)
            (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      · have hs67 : s = 67 := by omega
        subst hs67
        interval_cases b <;>
          exact hcert (precondBucketX 67 _) (precondBucketR 67 _)
            (by norm_num [precondBucketX, precondX67])
            (by norm_num [precondBucketX, precondBucketR, precondX67, precondR67, expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])

/-- Closed-form rational `L1^2` upper bound `precondL1SqBoundRat s` for `41 ≤ s ≤ 67`. -/
def precondL1SqBoundRat (s : Nat) : Rat :=
  ∑ b ∈ Finset.range 11,
    ((4 : Rat) / 5) * (((9 : Rat) / 4) ^ precondBucketCut s (b + 1) - ((9 : Rat) / 4) ^ precondBucketCut s b) *
      (((precondBucketR s b : Rat) / 100) ^ 2)

private theorem sum_pow_9_4_Ico (a b : Nat) (hab : a ≤ b) :
    ∑ u ∈ Finset.Ico a b, (9 / 4 : ℝ) ^ u = (4 / 5 : ℝ) * ((9 / 4 : ℝ) ^ b - (9 / 4 : ℝ) ^ a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega : a ≤ a + d), ih (by omega), pow_succ]; ring

private theorem sum_range_eq_sum_buckets (s : Nat) (hs1 : 41 ≤ s) (hs2 : s ≤ 67) (f : Nat → ℝ) :
    ∑ u ∈ Finset.range s, f u =
      ∑ b ∈ Finset.range 11, ∑ u ∈ Finset.Ico (precondBucketCut s b) (precondBucketCut s (b + 1)), f u := by
  have haux : ∀ m ≤ 11,
      ∑ u ∈ Finset.range (precondBucketCut s m), f u =
        ∑ b ∈ Finset.range m, ∑ u ∈ Finset.Ico (precondBucketCut s b) (precondBucketCut s (b + 1)), f u := by
    intro m
    induction m with
    | zero => intro _; simp [precondBucketCut]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ← ih (by omega), Finset.range_eq_Ico, Finset.range_eq_Ico]
      exact (Finset.sum_Ico_consecutive f (Nat.zero_le _) (precondBucketCut_mono s hs1 hs2 m (by omega))).symm
  simpa [precondBucketCut] using haux 11 le_rfl

/-- Master Cauchy–Schwarz Preconditioned `L1^2` Coordinate Bound for `41 ≤ s ≤ 67`:
any optimal vector `z` on a Stage-1-reduced, tail-trimmed block `[pos, stop)` satisfies
`((∑ u, (z u).natAbs : Nat) : ℝ) ^ 2 ≤ precondL1SqBoundRat (stop - pos)`! -/
theorem precond_l1_sq_le_of_gsVec_trim {k lo hi : Nat} {hk : 1 ≤ k}
    (b0 : Hex.Matrix Int k k) (hind0 : b0.independent)
    (sState : Hex.Internal.LLLState k k) (hvalid : sState.Valid)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    (hs41 : 41 ≤ hi - lo) (hs67 : hi - lo ≤ 67) (hhi : hi ≤ k)
    (hrun : WindowBkzRunRel hk (by omega : 2 ≤ 40) lo hi hhi (99 / 100) (by norm_num) (by norm_num) b0 sState.b 4)
    (htrim : Hex.GramSchmidt.Int.gramDet sState.b hi hhi * Hex.GramSchmidt.Int.gramDet sState.b lo (by omega) ≤
      Hex.GramSchmidt.Int.gramDet sState.b (hi - 1) (by omega) * Hex.GramSchmidt.Int.gramDet sState.b (lo + 1) (by omega))
    (z : Fin (hi - lo) → Int)
    (hle : blockClearedNorm sState lo hi hhi z ≤
      blockClearedNorm sState lo hi hhi (blockUnit0 lo hi)) :
    ((∑ u : Fin (hi - lo), (z u).natAbs : Nat) : ℝ) ^ 2 ≤ (precondL1SqBoundRat (hi - lo) : ℝ) := by
  let s := hi - lo
  have hind := windowBkzRunRel_independent hrun hind0
  let tailSum : Fin s → ℝ := fun u => ∑ t ∈ Finset.Ioi u,
    ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
      ⟨lo + t.val, by omega⟩ ⟨lo + u.val, by omega⟩ : Rat) : ℝ) * (z t : ℝ)
  let W : Nat → ℝ := fun u => if hu : u < s then |(z ⟨u, hu⟩ : ℝ) + tailSum ⟨u, hu⟩| else 0
  have hstep : ∀ u : Fin s, |(z u : ℝ)| ≤ W u.val + (1 / 2 : ℝ) * ∑ t ∈ Finset.Ioi u, |(z t : ℝ)| := by
    intro u
    have htri : |(z u : ℝ)| ≤ |(z u : ℝ) + tailSum u| + |tailSum u| := by
      have := abs_sub ((z u : ℝ) + tailSum u) (tailSum u)
      simpa only [add_sub_cancel_right] using this
    have htail_le : |tailSum u| ≤ (1 / 2 : ℝ) * ∑ t ∈ Finset.Ioi u, |(z t : ℝ)| := by
      calc |tailSum u|
          ≤ ∑ t ∈ Finset.Ioi u,
              |((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
                ⟨lo + t.val, by omega⟩ ⟨lo + u.val, by omega⟩ : Rat) : ℝ) * (z t : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Finset.Ioi u, (1 / 2 : ℝ) * |(z t : ℝ)| := by
            refine Finset.sum_le_sum fun t ht => ?_
            rw [abs_mul]
            have hgt : u.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
            have hsr := hred.1 (lo + t.val) (lo + u.val) (by omega) (by omega)
            have hμ_sq : (((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
                ⟨lo + t.val, by omega⟩ ⟨lo + u.val, by omega⟩ : Rat) : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
              have hq : (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
                ⟨lo + t.val, by omega⟩ ⟨lo + u.val, by omega⟩) ^ 2 ≤ (1 / 2 : Rat) ^ 2 := by
                rw [pow_two, pow_two]; exact hsr
              have hc := (Rat.cast_le (K := ℝ)).mpr hq; simpa using hc
            have hμ_abs : |((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
                ⟨lo + t.val, by omega⟩ ⟨lo + u.val, by omega⟩ : Rat) : ℝ)| ≤ 1 / 2 := by
              nlinarith [sq_abs ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
                ⟨lo + t.val, by omega⟩ ⟨lo + u.val, by omega⟩ : Rat) : ℝ)]
            exact mul_le_mul_of_nonneg_right hμ_abs (abs_nonneg _)
        _ = (1 / 2 : ℝ) * ∑ t ∈ Finset.Ioi u, |(z t : ℝ)| := by rw [Finset.mul_sum]
    have hWu : W u.val = |(z u : ℝ) + tailSum u| := by simp [W, u.isLt]
    linarith
  have hl1 := l1_sum_le_geom_weights z W hstep
  have hl1_cast : ((∑ u : Fin s, (z u).natAbs : Nat) : ℝ) = ∑ u : Fin s, |(z u : ℝ)| := by
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hsum_fin : ∑ u ∈ Finset.range s, (3 / 2 : ℝ) ^ u * W u =
      ∑ u : Fin s, (3 / 2 : ℝ) ^ u.val * |(z u : ℝ) + tailSum u| := by
    rw [← Fin.sum_univ_eq_sum_range (fun u => (3 / 2 : ℝ) ^ u * W u) s]
    refine Finset.sum_congr rfl fun u _ => by simp [W, u.isLt]
  rw [hsum_fin] at hl1
  let rv : Fin s → ℝ := fun u => (precondBucketR s (precondBucketIdx s u.val) : ℝ) / 100
  have hrv_pos : ∀ u : Fin s, 0 < rv u := fun u =>
    div_pos (by exact_mod_cast precondBucketR_pos s (precondBucketIdx s u.val)) (by norm_num)
  have hratio_le : ∀ u : Fin s,
      ((Hex.GramSchmidt.Int.gramDet sState.b (lo + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b lo (by omega) : ℝ)) /
      ((Hex.GramSchmidt.Int.gramDet sState.b (lo + u.val + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b (lo + u.val) (by omega) : ℝ)) ≤ (rv u) ^ 2 := by
    intro u
    have hlog := log_det_ratio_le_precondLogBoundNat b0 sState.b hind0 hred (by omega) hhi hrun htrim u.val u.isLt
    have hchk_s := List.all_eq_true.mp precondBucketX_ok s (List.mem_range.mpr (by omega))
    have hs41' : 41 ≤ s := hs41
    simp only [hs41', ↓reduceIte] at hchk_s
    have hchk_u := List.all_eq_true.mp hchk_s u.val (List.mem_range.mpr u.isLt)
    have hx_le : precondLogBoundNat s u.val ≤ precondBucketX s (precondBucketIdx s u.val) := of_decide_eq_true hchk_u
    have hb_lt : precondBucketIdx s u.val < 11 := by
      have haux : ∀ n, precondBucketIdxAux s u.val n ≤ n := by
        intro n; induction n with
        | zero => exact le_rfl
        | succ n ih => unfold precondBucketIdxAux; split_ifs; exact (ih.trans (Nat.le_succ n)); exact le_rfl
      exact Nat.lt_succ_of_le (haux 10)
    have hexp_half := exp_half_bucket_le s (precondBucketIdx s u.val) hs41 hs67 hb_lt
    have hratio_pos : (0 : ℝ) <
        ((Hex.GramSchmidt.Int.gramDet sState.b (lo + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet sState.b lo (by omega) : ℝ)) /
        ((Hex.GramSchmidt.Int.gramDet sState.b (lo + u.val + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet sState.b (lo + u.val) (by omega) : ℝ)) := by
      have h1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b (lo + 1) (by omega) : ℝ) := by
        exact_mod_cast gramDet_pos_all sState.b hind (lo + 1) (by omega)
      have h0 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b lo (by omega) : ℝ) := by
        exact_mod_cast gramDet_pos_all sState.b hind lo (by omega)
      have hu1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b (lo + u.val + 1) (by omega) : ℝ) := by
        exact_mod_cast gramDet_pos_all sState.b hind (lo + u.val + 1) (by omega)
      have hu0 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b (lo + u.val) (by omega) : ℝ) := by
        exact_mod_cast gramDet_pos_all sState.b hind (lo + u.val) (by omega)
      exact div_pos (div_pos h1 h0) (div_pos hu1 hu0)
    have hlog_le : Real.log (((Hex.GramSchmidt.Int.gramDet sState.b (lo + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet sState.b lo (by omega) : ℝ)) /
        ((Hex.GramSchmidt.Int.gramDet sState.b (lo + u.val + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet sState.b (lo + u.val) (by omega) : ℝ))) ≤
        (precondBucketX s (precondBucketIdx s u.val) : ℝ) / 16777216 :=
      hlog.trans (div_le_div_of_nonneg_right (by exact_mod_cast hx_le) (by norm_num))
    have h1 : (((Hex.GramSchmidt.Int.gramDet sState.b (lo + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet sState.b lo (by omega) : ℝ)) /
        ((Hex.GramSchmidt.Int.gramDet sState.b (lo + u.val + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet sState.b (lo + u.val) (by omega) : ℝ))) ≤
        Real.exp ((precondBucketX s (precondBucketIdx s u.val) : ℝ) / 16777216) := by
      rw [← Real.exp_log hratio_pos]; exact Real.exp_le_exp.mpr hlog_le
    have h2 : Real.exp ((precondBucketX s (precondBucketIdx s u.val) : ℝ) / 16777216) =
        (Real.exp ((precondBucketX s (precondBucketIdx s u.val) : ℝ) / 33554432)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : (Real.exp ((precondBucketX s (precondBucketIdx s u.val) : ℝ) / 33554432)) ^ 2 ≤ (rv u) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 2
    linarith
  let f : Fin s → ℝ := fun u => (3 / 2 : ℝ) ^ u.val * rv u
  let g : Fin s → ℝ := fun u => |(z u : ℝ) + tailSum u| / rv u
  have hfg : ∑ u : Fin s, (3 / 2 : ℝ) ^ u.val * |(z u : ℝ) + tailSum u| = ∑ u : Fin s, f u * g u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [f, g]
    have hne := (hrv_pos u).ne'
    field_simp [hne]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hg_sum : ∑ u : Fin s, (g u) ^ 2 ≤ 1 := by
    have hterm : ∀ u : Fin s, (g u) ^ 2 ≤
        ((z u : ℝ) + tailSum u) ^ 2 /
        (((Hex.GramSchmidt.Int.gramDet sState.b (lo + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet sState.b lo (by omega) : ℝ)) /
        ((Hex.GramSchmidt.Int.gramDet sState.b (lo + u.val + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet sState.b (lo + u.val) (by omega) : ℝ))) := by
      intro u
      dsimp only [g]
      rw [div_pow, sq_abs]
      have hratio_pos : (0 : ℝ) <
          ((Hex.GramSchmidt.Int.gramDet sState.b (lo + 1) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet sState.b lo (by omega) : ℝ)) /
          ((Hex.GramSchmidt.Int.gramDet sState.b (lo + u.val + 1) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet sState.b (lo + u.val) (by omega) : ℝ)) := by
        have h1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b (lo + 1) (by omega) : ℝ) := by
          exact_mod_cast gramDet_pos_all sState.b hind (lo + 1) (by omega)
        have h0 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b lo (by omega) : ℝ) := by
          exact_mod_cast gramDet_pos_all sState.b hind lo (by omega)
        have hu1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b (lo + u.val + 1) (by omega) : ℝ) := by
          exact_mod_cast gramDet_pos_all sState.b hind (lo + u.val + 1) (by omega)
        have hu0 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b (lo + u.val) (by omega) : ℝ) := by
          exact_mod_cast gramDet_pos_all sState.b hind (lo + u.val) (by omega)
        exact div_pos (div_pos h1 h0) (div_pos hu1 hu0)
      exact div_le_div_of_nonneg_left (sq_nonneg _) hratio_pos (hratio_le u)
    exact (Finset.sum_le_sum fun u _ => hterm u).trans
      (shifted_coord_weighted_sum_le_one sState hvalid hind lo hi (by omega) hhi z hle)
  have hf_sum : ∑ u : Fin s, (f u) ^ 2 = (precondL1SqBoundRat s : ℝ) := by
    have h1 : ∑ u : Fin s, (f u) ^ 2 =
        ∑ u ∈ Finset.range s, (9 / 4 : ℝ) ^ u * ((precondBucketR s (precondBucketIdx s u) : ℝ) / 100) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun u => (9 / 4 : ℝ) ^ u * ((precondBucketR s (precondBucketIdx s u) : ℝ) / 100) ^ 2) s]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [f, rv]
      rw [mul_pow, ← pow_mul, mul_comm u.val 2, pow_mul]; norm_num
    rw [h1, sum_range_eq_sum_buckets s hs41 hs67]
    unfold precondL1SqBoundRat
    push_cast
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb11 : b < 11 := Finset.mem_range.mp hb
    have hcongr : ∑ u ∈ Finset.Ico (precondBucketCut s b) (precondBucketCut s (b + 1)),
        (9 / 4 : ℝ) ^ u * ((precondBucketR s (precondBucketIdx s u) : ℝ) / 100) ^ 2 =
        (∑ u ∈ Finset.Ico (precondBucketCut s b) (precondBucketCut s (b + 1)), (9 / 4 : ℝ) ^ u) *
          ((precondBucketR s b : ℝ) / 100) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu' := Finset.mem_Ico.mp hu
      have hidx : precondBucketIdx s u = b :=
        precondBucketIdxAux_eq s u hs41 hs67 10 le_rfl b (by omega) hu'.1 hu'.2
      rw [hidx]
    rw [hcongr, sum_pow_9_4_Ico _ _ (precondBucketCut_mono s hs41 hs67 b hb11)]
  have hsq_l1 : ((∑ u : Fin s, (z u).natAbs : Nat) : ℝ) ^ 2 ≤ (∑ u : Fin s, f u * g u) ^ 2 := by
    rw [hl1_cast, ← hfg]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hl1 2
  have hf_nn : 0 ≤ ∑ u : Fin s, (f u) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ((∑ u : Fin s, (z u).natAbs : Nat) : ℝ) ^ 2
      ≤ (∑ u : Fin s, f u * g u) ^ 2 := hsq_l1
    _ ≤ (∑ u : Fin s, (f u) ^ 2) * (∑ u : Fin s, (g u) ^ 2) := hcs
    _ ≤ (∑ u : Fin s, (f u) ^ 2) * 1 := mul_le_mul_of_nonneg_left hg_sum hf_nn
    _ = (precondL1SqBoundRat s : ℝ) := by rw [mul_one, hf_sum]

/-- Verified arithmetic check: for ALL `41 ≤ s ≤ 67`,
`precondL1SqBoundRat s ≤ 940000000000000000000000000` AND
`precondL1SqBoundRat s * 50^1023 * 1024 < 37^1023 * 2^544`! -/
theorem precondL1SqBoundRat_le_cap (s : Nat) (hs1 : 41 ≤ s) (hs2 : s ≤ 67) :
    precondL1SqBoundRat s ≤ (940000000000000000000000000 : Rat) := by
  have hpow_mono : ∀ {a b : Nat}, a ≤ b → ((9 : Rat) / 4) ^ a ≤ ((9 : Rat) / 4) ^ b :=
    fun hab => pow_le_pow_right₀ (by norm_num) hab
  by_cases h62 : s ≤ 62
  · have hsimp : precondL1SqBoundRat s =
        ((4 : Rat) / 5) * (((9 : Rat) / 4) ^ s - 1) * (((38548 : Rat) / 100) ^ 2) := by
      unfold precondL1SqBoundRat
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        precondBucketCut, precondBucketR, h62, show s ≤ 65 by omega, show s ≤ 66 by omega,
        ↓reduceIte, pow_zero, sub_self, mul_zero, zero_mul, add_zero, Nat.cast_ofNat]
    rw [hsimp]
    have h62_ok : ((4 : Rat) / 5) * (((9 : Rat) / 4) ^ 62 - 1) * (((38548 : Rat) / 100) ^ 2) ≤
        (940000000000000000000000000 : Rat) := by norm_num
    have hle := hpow_mono h62
    have hcoeff : (0 : Rat) ≤ ((4 : Rat) / 5) * (((38548 : Rat) / 100) ^ 2) := by positivity
    nlinarith
  · by_cases h65 : s ≤ 65
    · have hsimp : precondL1SqBoundRat s =
          ((4 : Rat) / 5) * (((9 : Rat) / 4) ^ 53 - 1) * (((51215 : Rat) / 100) ^ 2) +
          ((4 : Rat) / 5) * (((9 : Rat) / 4) ^ 61 - ((9 : Rat) / 4) ^ 53) * (((19599 : Rat) / 100) ^ 2) +
          ((4 : Rat) / 5) * (((9 : Rat) / 4) ^ s - ((9 : Rat) / 4) ^ 61) * (((7551 : Rat) / 100) ^ 2) := by
        unfold precondL1SqBoundRat
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          precondBucketCut, precondBucketR, precondR65, h62, h65, show s ≤ 66 by omega, ↓reduceIte,
          pow_zero, sub_self, mul_zero, zero_mul, add_zero, Nat.cast_ofNat]
      rw [hsimp]
      have h65_ok :
          ((4 : Rat) / 5) * (((9 : Rat) / 4) ^ 53 - 1) * (((51215 : Rat) / 100) ^ 2) +
          ((4 : Rat) / 5) * (((9 : Rat) / 4) ^ 61 - ((9 : Rat) / 4) ^ 53) * (((19599 : Rat) / 100) ^ 2) +
          ((4 : Rat) / 5) * (((9 : Rat) / 4) ^ 65 - ((9 : Rat) / 4) ^ 61) * (((7551 : Rat) / 100) ^ 2) ≤
          (940000000000000000000000000 : Rat) := by norm_num
      have hle := hpow_mono h65
      have hcoeff : (0 : Rat) ≤ ((4 : Rat) / 5) * (((7551 : Rat) / 100) ^ 2) := by positivity
      nlinarith
    · by_cases h66 : s = 66
      · subst h66
        norm_num [precondL1SqBoundRat, Finset.sum_range_succ, precondBucketCut, precondBucketR, precondR66]
      · have hs67 : s = 67 := by omega
        subst hs67
        norm_num [precondL1SqBoundRat, Finset.sum_range_succ, precondBucketCut, precondBucketR, precondR67]

theorem precondL1SqBoundRat_dim1024_ok :
    ∀ s, 41 ≤ s → s ≤ 67 →
      precondL1SqBoundRat s * ((50 ^ 1023 * 1024 : Nat) : Rat) <
        ((37 ^ 1023 * 2 ^ 544 : Nat) : Rat) := by
  have hcap_nat : 940000000000000000000000000 * (50 ^ 1023 * 1024) < 37 ^ 1023 * 2 ^ 544 := by decide
  have hcap_rat : (940000000000000000000000000 : Rat) * ((50 ^ 1023 * 1024 : Nat) : Rat) <
      ((37 ^ 1023 * 2 ^ 544 : Nat) : Rat) := by exact_mod_cast hcap_nat
  intro s hs1 hs2
  have hle := precondL1SqBoundRat_le_cap s hs1 hs2
  have hmul : precondL1SqBoundRat s * ((50 ^ 1023 * 1024 : Nat) : Rat) ≤
      (940000000000000000000000000 : Rat) * ((50 ^ 1023 * 1024 : Nat) : Rat) :=
    mul_le_mul_of_nonneg_right hle (by positivity)
  exact lt_of_le_of_lt hmul hcap_rat

end HermiteSVP.Bkz.W2Global

#print axioms HermiteSVP.Bkz.W2Global.goodBlockInv_step_inner
#print axioms HermiteSVP.Bkz.W2Global.goodBlockInv_trim
#print axioms HermiteSVP.Bkz.W2Global.goodBlockInv_finish_ce64
#print axioms HermiteSVP.Bkz.W2Global.progGenBkzRunRel_hermiteShortVector_ce64_gs
#print axioms HermiteSVP.Bkz.W2Global.target_w2_dim128
#print axioms HermiteSVP.Bkz.W2Global.target_w2_dim256
#print axioms HermiteSVP.Bkz.W2Global.target_w2_dim512
#print axioms HermiteSVP.Bkz.W2Global.target_w2_dim768
#print axioms HermiteSVP.Bkz.W2Global.target_w2_dim1024
#print axioms HermiteSVP.Bkz.W2Global.precond_l1_sq_le_of_gsVec_trim
#print axioms HermiteSVP.Bkz.W2Global.precondL1SqBoundRat_dim1024_ok
