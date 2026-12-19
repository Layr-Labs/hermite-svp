import Submission.Bkz.BkzEnumBlocks
import Submission.Bkz.BkzChernoffPrecond

/-!
# RV64IM Execution Proof for BKZ Schnorr–Euchner Enumeration Tree (`ref-dim-512-99`, native `δ = 99/100`)

Composes `BkzEnumWeights` (`blk03..blk05`) and `BkzEnumBlocks` (`blk06..blk15`) into:
1. Mutual/layered recursive subtree theorems `zigzagSubtree_at` and `symSubtree_at`
   using the native `δ = 99/100` (`α = 50/37`) branch bound `levelBranchBound (50 / 37) u`
   and exact telescoping cycle/step bound
   `3 * enumNodeCycles cfg * maxEnumNodes (50 / 37) (u + 1) - enumNodeCycles cfg`.
2. Master theorem `bkz_enum_at` executing `IDX_COMPUTE_WEIGHTS` (`3621`) through
   `IDX_ENUM_DONE` (`4879`) to `IDX_INSERT_COPY_NEG` (`4882`, when `found = true`) or
   `IDX_NO_IMPROVE` (`5361`, when `found = false`), proving global optimality over
   `ℤ^s \ {0}` in `BlockEnumeration.blockClearedNorm`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace HermiteSVP.Bkz.EnumExecution

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll ControlLoop64 StraightExecution CellLayout64 CellHeap64 CellControl64
open HermiteSVP.Bkz HermiteSVP.Bkz.Encode HermiteSVP.Bkz.Layout
open HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.Chernoff

/-! ## Section 3: Exact Enumeration Tree Induction (`zigzagSubtree_at`, `symSubtree_at`) and Master Theorem `bkz_enum_at` -/

/-- Per-level node cycle bounds for block `[pos, stop)` using exact per-index limb bound
`L(u) = detLimbAt cfg.maxDim (pos + u + 1)` and per-block limb bound `M = blockLimbAt cfg pos stop`. -/
def enumLeaf0Cycles (cfg : BkzConfig) (pos stop : Nat) : Nat :=
  4 + blk07CyclesBoundAt cfg (detLimbAt cfg.maxDim (pos + 1)) +
    blk08CyclesBoundAt (detLimbAt cfg.maxDim (pos + 1)) +
    blk09CyclesBoundAt (detLimbAt cfg.maxDim (pos + 1)) (blockLimbAt cfg pos stop) +
    max 10 (blk10CyclesBoundAt cfg (blockLimbAt cfg pos stop))

def enumZigPreCycles (cfg : BkzConfig) (pos _stop u : Nat) : Nat :=
  4 + blk07CyclesBoundAt cfg (detLimbAt cfg.maxDim (pos + u + 1)) +
    blk08CyclesBoundAt (detLimbAt cfg.maxDim (pos + u + 1))

def enumPruneCycles (cfg : BkzConfig) (pos stop u : Nat) : Nat :=
  blk09CyclesBoundAt (detLimbAt cfg.maxDim (pos + u + 1)) (blockLimbAt cfg pos stop) + 10

def enumZigAccCycles (cfg : BkzConfig) (pos stop u : Nat) : Nat :=
  blk09CyclesBoundAt (detLimbAt cfg.maxDim (pos + u + 1)) (blockLimbAt cfg pos stop) +
    16 + blk14CyclesBoundAt (detLimbAt cfg.maxDim (pos + u + 1))

def enumSymPreCycles (cfg : BkzConfig) (pos _stop u : Nat) : Nat :=
  48 + 16 + blk13CyclesBoundAt (detLimbAt cfg.maxDim (pos + u + 1))

def enumSymAccCycles (cfg : BkzConfig) (pos stop u : Nat) : Nat :=
  blk09CyclesBoundAt (detLimbAt cfg.maxDim (pos + u + 1)) (blockLimbAt cfg pos stop) +
    16 + blk13CyclesBoundAt (detLimbAt cfg.maxDim (pos + u + 1))

/-- Weighted Chernoff cycle recurrence for a zigzag subtree rooted at level `u` in `[pos, stop)`. -/
def chernoffTH (cfg : BkzConfig) (pos stop : Nat) (fZ : Nat → Rat) : Nat → Rat
  | 0 => (enumLeaf0Cycles cfg pos stop : Rat)
  | u + 1 =>
      ((enumZigPreCycles cfg pos stop (u + 1) + enumPruneCycles cfg pos stop (u + 1) : Nat) : Rat) +
        fZ (u + 1) * ((enumZigAccCycles cfg pos stop (u + 1) : Rat) + chernoffTH cfg pos stop fZ u)

/-- Weighted Chernoff cycle recurrence for the symmetry-broken enumeration tree rooted at level `u`. -/
def chernoffTS (cfg : BkzConfig) (pos stop : Nat) (fZ fP : Nat → Rat) : Nat → Rat
  | 0 => 6
  | u + 1 =>
      ((enumSymPreCycles cfg pos stop (u + 1) + enumPruneCycles cfg pos stop (u + 1) : Nat) : Rat) +
        chernoffTS cfg pos stop fZ fP u +
        fP (u + 1) * ((enumSymAccCycles cfg pos stop (u + 1) : Rat) + chernoffTH cfg pos stop fZ u)

private lemma blk09CyclesBoundAt_mono_M {L M₁ M₂ : Nat} (h : M₁ ≤ M₂) :
    blk09CyclesBoundAt L M₁ ≤ blk09CyclesBoundAt L M₂ := by
  unfold blk09CyclesBoundAt
  have h1 : 14 * (2 * L + 4) * M₁ ≤ 14 * (2 * L + 4) * M₂ := Nat.mul_le_mul_left _ h
  omega

private lemma blk10CyclesBoundAt_mono_M {cfg : BkzConfig} {M₁ M₂ : Nat} (h : M₁ ≤ M₂) :
    blk10CyclesBoundAt cfg M₁ ≤ blk10CyclesBoundAt cfg M₂ := by
  unfold blk10CyclesBoundAt; omega

theorem chernoffTH_nonneg (cfg : BkzConfig) (pos stop : Nat) (fZ : Nat → Rat)
    (hfZ : ∀ u, 0 ≤ fZ u) : ∀ u, 0 ≤ chernoffTH cfg pos stop fZ u
  | 0 => Nat.cast_nonneg _
  | u + 1 => by
      unfold chernoffTH
      exact add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (hfZ (u + 1)) (add_nonneg (Nat.cast_nonneg _) (chernoffTH_nonneg cfg pos stop fZ hfZ u)))

theorem chernoffTH_mono_stop {cfg : BkzConfig} {pos stop₁ stop₂ : Nat} {fZ : Nat → Rat}
    (hfZ : ∀ u, 0 ≤ fZ u) (hstop : stop₁ ≤ stop₂) :
    ∀ u, chernoffTH cfg pos stop₁ fZ u ≤ chernoffTH cfg pos stop₂ fZ u
  | 0 => by
      unfold chernoffTH enumLeaf0Cycles
      have hM := blockLimbAt_mono_stop (cfg := cfg) (pos := pos) hstop
      have h09 := blk09CyclesBoundAt_mono_M (L := detLimbAt cfg.maxDim (pos + 1)) hM
      have h10 := blk10CyclesBoundAt_mono_M (cfg := cfg) hM
      exact_mod_cast (show 4 + blk07CyclesBoundAt cfg (detLimbAt cfg.maxDim (pos + 1)) +
        blk08CyclesBoundAt (detLimbAt cfg.maxDim (pos + 1)) +
        blk09CyclesBoundAt (detLimbAt cfg.maxDim (pos + 1)) (blockLimbAt cfg pos stop₁) +
        max 10 (blk10CyclesBoundAt cfg (blockLimbAt cfg pos stop₁)) ≤
        4 + blk07CyclesBoundAt cfg (detLimbAt cfg.maxDim (pos + 1)) +
        blk08CyclesBoundAt (detLimbAt cfg.maxDim (pos + 1)) +
        blk09CyclesBoundAt (detLimbAt cfg.maxDim (pos + 1)) (blockLimbAt cfg pos stop₂) +
        max 10 (blk10CyclesBoundAt cfg (blockLimbAt cfg pos stop₂)) by omega)
  | u + 1 => by
      unfold chernoffTH
      have hM := blockLimbAt_mono_stop (cfg := cfg) (pos := pos) hstop
      have h09 := blk09CyclesBoundAt_mono_M (L := detLimbAt cfg.maxDim (pos + (u + 1) + 1)) hM
      have hp : enumZigPreCycles cfg pos stop₁ (u + 1) + enumPruneCycles cfg pos stop₁ (u + 1) ≤
          enumZigPreCycles cfg pos stop₂ (u + 1) + enumPruneCycles cfg pos stop₂ (u + 1) := by
        unfold enumZigPreCycles enumPruneCycles; omega
      have ha : enumZigAccCycles cfg pos stop₁ (u + 1) ≤ enumZigAccCycles cfg pos stop₂ (u + 1) := by
        unfold enumZigAccCycles; omega
      have hih := chernoffTH_mono_stop (cfg := cfg) (pos := pos) hfZ hstop u
      have hpR : ((enumZigPreCycles cfg pos stop₁ (u + 1) + enumPruneCycles cfg pos stop₁ (u + 1) : Nat) : Rat) ≤
          ((enumZigPreCycles cfg pos stop₂ (u + 1) + enumPruneCycles cfg pos stop₂ (u + 1) : Nat) : Rat) := by
        exact_mod_cast hp
      have haR : (enumZigAccCycles cfg pos stop₁ (u + 1) : Rat) ≤ (enumZigAccCycles cfg pos stop₂ (u + 1) : Rat) := by
        exact_mod_cast ha
      exact add_le_add hpR (mul_le_mul_of_nonneg_left (add_le_add haR hih) (hfZ (u + 1)))

theorem chernoffTS_mono_stop {cfg : BkzConfig} {pos stop₁ stop₂ : Nat} {fZ fP : Nat → Rat}
    (hfZ : ∀ u, 0 ≤ fZ u) (hfP : ∀ u, 0 ≤ fP u) (hstop : stop₁ ≤ stop₂) :
    ∀ u, chernoffTS cfg pos stop₁ fZ fP u ≤ chernoffTS cfg pos stop₂ fZ fP u
  | 0 => le_rfl
  | u + 1 => by
      unfold chernoffTS
      have hM := blockLimbAt_mono_stop (cfg := cfg) (pos := pos) hstop
      have h09 := blk09CyclesBoundAt_mono_M (L := detLimbAt cfg.maxDim (pos + (u + 1) + 1)) hM
      have hp : enumSymPreCycles cfg pos stop₁ (u + 1) + enumPruneCycles cfg pos stop₁ (u + 1) ≤
          enumSymPreCycles cfg pos stop₂ (u + 1) + enumPruneCycles cfg pos stop₂ (u + 1) := by
        unfold enumSymPreCycles enumPruneCycles; omega
      have ha : enumSymAccCycles cfg pos stop₁ (u + 1) ≤ enumSymAccCycles cfg pos stop₂ (u + 1) := by
        unfold enumSymAccCycles; omega
      have hih := chernoffTS_mono_stop (cfg := cfg) (pos := pos) hfZ hfP hstop u
      have hth := chernoffTH_mono_stop (cfg := cfg) (pos := pos) hfZ hstop u
      have hpR : ((enumSymPreCycles cfg pos stop₁ (u + 1) + enumPruneCycles cfg pos stop₁ (u + 1) : Nat) : Rat) ≤
          ((enumSymPreCycles cfg pos stop₂ (u + 1) + enumPruneCycles cfg pos stop₂ (u + 1) : Nat) : Rat) := by
        exact_mod_cast hp
      have haR : (enumSymAccCycles cfg pos stop₁ (u + 1) : Rat) ≤ (enumSymAccCycles cfg pos stop₂ (u + 1) : Rat) := by
        exact_mod_cast ha
      exact add_le_add (add_le_add hpR hih) (mul_le_mul_of_nonneg_left (add_le_add haR hth) (hfP (u + 1)))

theorem chernoffTS_mono_u {cfg : BkzConfig} {pos stop : Nat} {fZ fP : Nat → Rat}
    (hfZ : ∀ u, 0 ≤ fZ u) (hfP : ∀ u, 0 ≤ fP u) {u₁ u₂ : Nat} (hu : u₁ ≤ u₂) :
    chernoffTS cfg pos stop fZ fP u₁ ≤ chernoffTS cfg pos stop fZ fP u₂ := by
  induction hu with
  | refl => exact le_rfl
  | @step m _ ih =>
      refine ih.trans ?_
      change chernoffTS cfg pos stop fZ fP m ≤
        ((enumSymPreCycles cfg pos stop (m + 1) + enumPruneCycles cfg pos stop (m + 1) : Nat) : Rat) +
          chernoffTS cfg pos stop fZ fP m +
          fP (m + 1) * ((enumSymAccCycles cfg pos stop (m + 1) : Rat) + chernoffTH cfg pos stop fZ m)
      have h1 : (0 : Rat) ≤ ((enumSymPreCycles cfg pos stop (m + 1) + enumPruneCycles cfg pos stop (m + 1) : Nat) : Rat) :=
        Nat.cast_nonneg _
      have h2 : (0 : Rat) ≤ fP (m + 1) * ((enumSymAccCycles cfg pos stop (m + 1) : Rat) + chernoffTH cfg pos stop fZ m) :=
        mul_nonneg (hfP (m + 1)) (add_nonneg (Nat.cast_nonneg _) (chernoffTH_nonneg cfg pos stop fZ hfZ m))
      linarith

theorem chernoffTS_mono_stop_u {cfg : BkzConfig} {pos stop₁ stop₂ u₁ u₂ : Nat} {fZ fP : Nat → Rat}
    (hfZ : ∀ u, 0 ≤ fZ u) (hfP : ∀ u, 0 ≤ fP u) (hstop : stop₁ ≤ stop₂) (hu : u₁ ≤ u₂) :
    chernoffTS cfg pos stop₁ fZ fP u₁ ≤ chernoffTS cfg pos stop₂ fZ fP u₂ :=
  (chernoffTS_mono_stop hfZ hfP hstop u₁).trans (chernoffTS_mono_u hfZ hfP hu)

/-- Real-valued weighted Chernoff cycle recurrence for a zigzag subtree rooted at level `u`. -/
noncomputable def chernoffTHR (cfg : BkzConfig) (pos stop : Nat) (fZ : Nat → ℝ) : Nat → ℝ
  | 0 => (enumLeaf0Cycles cfg pos stop : ℝ)
  | u + 1 =>
      ((enumZigPreCycles cfg pos stop (u + 1) + enumPruneCycles cfg pos stop (u + 1) : Nat) : ℝ) +
        fZ (u + 1) * ((enumZigAccCycles cfg pos stop (u + 1) : ℝ) + chernoffTHR cfg pos stop fZ u)

/-- Real-valued weighted Chernoff cycle recurrence for the symmetry-broken tree rooted at level `u`. -/
noncomputable def chernoffTSR (cfg : BkzConfig) (pos stop : Nat) (fZ fP : Nat → ℝ) : Nat → ℝ
  | 0 => 6
  | u + 1 =>
      ((enumSymPreCycles cfg pos stop (u + 1) + enumPruneCycles cfg pos stop (u + 1) : Nat) : ℝ) +
        chernoffTSR cfg pos stop fZ fP u +
        fP (u + 1) * ((enumSymAccCycles cfg pos stop (u + 1) : ℝ) + chernoffTHR cfg pos stop fZ u)

theorem chernoffTHR_nonneg (cfg : BkzConfig) (pos stop : Nat) (fZ : Nat → ℝ)
    (hfZ : ∀ u, 0 ≤ fZ u) : ∀ u, 0 ≤ chernoffTHR cfg pos stop fZ u
  | 0 => Nat.cast_nonneg _
  | u + 1 => by
      unfold chernoffTHR
      exact add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (hfZ (u + 1)) (add_nonneg (Nat.cast_nonneg _) (chernoffTHR_nonneg cfg pos stop fZ hfZ u)))

theorem chernoffTHR_of_rat (cfg : BkzConfig) (pos stop : Nat) (fZ : Nat → Rat) :
    ∀ u, chernoffTHR cfg pos stop (fun k => (fZ k : ℝ)) u = (chernoffTH cfg pos stop fZ u : ℝ)
  | 0 => by simp [chernoffTHR, chernoffTH]
  | u + 1 => by
      simp only [chernoffTHR, chernoffTH, chernoffTHR_of_rat cfg pos stop fZ u]
      push_cast; rfl

theorem chernoffTSR_of_rat (cfg : BkzConfig) (pos stop : Nat) (fZ fP : Nat → Rat) :
    ∀ u, chernoffTSR cfg pos stop (fun k => (fZ k : ℝ)) (fun k => (fP k : ℝ)) u =
      (chernoffTS cfg pos stop fZ fP u : ℝ)
  | 0 => by simp [chernoffTSR, chernoffTS]
  | u + 1 => by
      simp only [chernoffTSR, chernoffTS, chernoffTSR_of_rat cfg pos stop fZ fP u,
        chernoffTHR_of_rat cfg pos stop fZ u]
      push_cast; rfl

/-- Uniform per-node cycle upper bound for any block `[pos, stop)` (`s = stop - pos`),
computed at the largest limb index `stop` (monotone in `u < stop - pos`). -/
def enumNodeCapAt (cfg : BkzConfig) (pos stop : Nat) : Nat :=
  let L := detLimbAt cfg.maxDim stop
  let M := blockLimbAt cfg pos stop
  max 6 (max
    (4 + blk07CyclesBoundAt cfg L + blk08CyclesBoundAt L + blk09CyclesBoundAt L M + max 10 (blk10CyclesBoundAt cfg M))
    (max (4 + blk07CyclesBoundAt cfg L + blk08CyclesBoundAt L + blk09CyclesBoundAt L M + 10)
      (max (blk09CyclesBoundAt L M + 16 + blk14CyclesBoundAt L)
        (max (48 + 16 + blk13CyclesBoundAt L + blk09CyclesBoundAt L M + 10)
             (blk09CyclesBoundAt L M + 16 + blk13CyclesBoundAt L)))))

private lemma detLimbAt_mono {maxDim i j : Nat} (hmax : maxDim ≤ 64) (h : i ≤ j) (hj : j ≤ maxDim) :
    detLimbAt maxDim i ≤ detLimbAt maxDim j := by
  unfold detLimbAt
  have h1 := detBitExp_mono_j hmax h hj
  omega

private lemma blk07CyclesBoundAt_mono {cfg : BkzConfig} {L₁ L₂ : Nat} (h : L₁ ≤ L₂) :
    blk07CyclesBoundAt cfg L₁ ≤ blk07CyclesBoundAt cfg L₂ := by
  unfold blk07CyclesBoundAt blk07BodyBoundAt; gcongr

private lemma blk08CyclesBoundAt_mono {L₁ L₂ : Nat} (h : L₁ ≤ L₂) :
    blk08CyclesBoundAt L₁ ≤ blk08CyclesBoundAt L₂ := by
  unfold blk08CyclesBoundAt; gcongr

private lemma blk09CyclesBoundAt_mono_L {L₁ L₂ M : Nat} (h : L₁ ≤ L₂) :
    blk09CyclesBoundAt L₁ M ≤ blk09CyclesBoundAt L₂ M := by
  unfold blk09CyclesBoundAt; gcongr

private lemma blk13CyclesBoundAt_mono {L₁ L₂ : Nat} (h : L₁ ≤ L₂) :
    blk13CyclesBoundAt L₁ ≤ blk13CyclesBoundAt L₂ := by
  unfold blk13CyclesBoundAt; omega

private lemma blk14CyclesBoundAt_mono {L₁ L₂ : Nat} (h : L₁ ≤ L₂) :
    blk14CyclesBoundAt L₁ ≤ blk14CyclesBoundAt L₂ := by
  unfold blk14CyclesBoundAt; omega

theorem enumNodeCapAt_mono_stop {cfg : BkzConfig} {pos stop₁ stop₂ : Nat}
    (hmax : cfg.maxDim ≤ 64) (h12 : stop₁ ≤ stop₂) (h2 : stop₂ ≤ cfg.maxDim) :
    enumNodeCapAt cfg pos stop₁ ≤ enumNodeCapAt cfg pos stop₂ := by
  unfold enumNodeCapAt; dsimp only
  have hL := detLimbAt_mono hmax h12 h2
  have hM := blockLimbAt_mono_stop (cfg := cfg) (pos := pos) h12
  have h07 := blk07CyclesBoundAt_mono (cfg := cfg) hL
  have h08 := blk08CyclesBoundAt_mono hL
  have h09 := (blk09CyclesBoundAt_mono_L (M := blockLimbAt cfg pos stop₁) hL).trans
    (blk09CyclesBoundAt_mono_M (L := detLimbAt cfg.maxDim stop₂) hM)
  have h10 := blk10CyclesBoundAt_mono_M (cfg := cfg) hM
  have h13 := blk13CyclesBoundAt_mono hL
  have h14 := blk14CyclesBoundAt_mono hL
  omega

theorem chernoffTHR_le_mul_HR {cfg : BkzConfig} {pos stop : Nat}
    (hmax : cfg.maxDim ≤ 64) (hpos : pos < stop) (hstop : stop ≤ cfg.maxDim)
    {fZ : Nat → ℝ} (hfZ : ∀ u, 0 ≤ fZ u) :
    ∀ u, u < stop - pos →
      (enumNodeCapAt cfg pos stop : ℝ) + chernoffTHR cfg pos stop fZ u ≤
        2 * (enumNodeCapAt cfg pos stop : ℝ) * chernoffHR fZ (u + 1)
  | 0, _ => by
      unfold chernoffTHR chernoffHR
      have hL : detLimbAt cfg.maxDim (pos + 1) ≤ detLimbAt cfg.maxDim stop := detLimbAt_mono hmax (by omega) hstop
      have h07 := blk07CyclesBoundAt_mono (cfg := cfg) hL
      have h08 := blk08CyclesBoundAt_mono hL
      have h09 := blk09CyclesBoundAt_mono_L (M := blockLimbAt cfg pos stop) hL
      have hle : enumLeaf0Cycles cfg pos stop ≤ enumNodeCapAt cfg pos stop := by
        unfold enumLeaf0Cycles enumNodeCapAt; dsimp only; omega
      have hleR : (enumLeaf0Cycles cfg pos stop : ℝ) ≤ (enumNodeCapAt cfg pos stop : ℝ) := by exact_mod_cast hle
      linarith
  | u + 1, hu => by
      unfold chernoffTHR chernoffHR
      have ih := chernoffTHR_le_mul_HR hmax hpos hstop hfZ u (by omega)
      have hL : detLimbAt cfg.maxDim (pos + (u + 1) + 1) ≤ detLimbAt cfg.maxDim stop := detLimbAt_mono hmax (by omega) hstop
      have h07 := blk07CyclesBoundAt_mono (cfg := cfg) hL
      have h08 := blk08CyclesBoundAt_mono hL
      have h09 := blk09CyclesBoundAt_mono_L (M := blockLimbAt cfg pos stop) hL
      have h14 := blk14CyclesBoundAt_mono hL
      have hpre : enumZigPreCycles cfg pos stop (u + 1) + enumPruneCycles cfg pos stop (u + 1) ≤
          enumNodeCapAt cfg pos stop := by unfold enumZigPreCycles enumPruneCycles enumNodeCapAt; dsimp only; omega
      have hacc : enumZigAccCycles cfg pos stop (u + 1) ≤ enumNodeCapAt cfg pos stop := by
        unfold enumZigAccCycles enumNodeCapAt; dsimp only; omega
      have hpreR : ((enumZigPreCycles cfg pos stop (u + 1) + enumPruneCycles cfg pos stop (u + 1) : Nat) : ℝ) ≤
          (enumNodeCapAt cfg pos stop : ℝ) := by exact_mod_cast hpre
      have haccR : (enumZigAccCycles cfg pos stop (u + 1) : ℝ) ≤ (enumNodeCapAt cfg pos stop : ℝ) := by
        exact_mod_cast hacc
      have hmul : fZ (u + 1) * ((enumZigAccCycles cfg pos stop (u + 1) : ℝ) + chernoffTHR cfg pos stop fZ u) ≤
          fZ (u + 1) * (2 * (enumNodeCapAt cfg pos stop : ℝ) * chernoffHR fZ (u + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (hfZ (u + 1))
      linarith

theorem chernoffTSR_le_mul_SR {cfg : BkzConfig} {pos stop : Nat}
    (hmax : cfg.maxDim ≤ 64) (hpos : pos < stop) (hstop : stop ≤ cfg.maxDim)
    {fZ fP : Nat → ℝ} (hfZ : ∀ u, 0 ≤ fZ u) (hfP : ∀ u, 0 ≤ fP u) :
    ∀ u, u < stop - pos →
      chernoffTSR cfg pos stop fZ fP u ≤
        2 * (enumNodeCapAt cfg pos stop : ℝ) * chernoffSR fZ fP u
  | 0, _ => by
      unfold chernoffTSR chernoffSR
      have h6 : 6 ≤ enumNodeCapAt cfg pos stop := by unfold enumNodeCapAt; dsimp only; omega
      have h6R : (6 : ℝ) ≤ (enumNodeCapAt cfg pos stop : ℝ) := by exact_mod_cast h6
      linarith
  | u + 1, hu => by
      unfold chernoffTSR chernoffSR
      have ihS := chernoffTSR_le_mul_SR hmax hpos hstop hfZ hfP u (by omega)
      have ihH := chernoffTHR_le_mul_HR hmax hpos hstop hfZ u (by omega)
      have hL : detLimbAt cfg.maxDim (pos + (u + 1) + 1) ≤ detLimbAt cfg.maxDim stop := detLimbAt_mono hmax (by omega) hstop
      have h09 := blk09CyclesBoundAt_mono_L (M := blockLimbAt cfg pos stop) hL
      have h13 := blk13CyclesBoundAt_mono hL
      have hpre : enumSymPreCycles cfg pos stop (u + 1) + enumPruneCycles cfg pos stop (u + 1) ≤
          enumNodeCapAt cfg pos stop := by unfold enumSymPreCycles enumPruneCycles enumNodeCapAt; dsimp only; omega
      have hacc : enumSymAccCycles cfg pos stop (u + 1) ≤ enumNodeCapAt cfg pos stop := by
        unfold enumSymAccCycles enumNodeCapAt; dsimp only; omega
      have hpreR : ((enumSymPreCycles cfg pos stop (u + 1) + enumPruneCycles cfg pos stop (u + 1) : Nat) : ℝ) ≤
          (enumNodeCapAt cfg pos stop : ℝ) := by exact_mod_cast hpre
      have haccR : (enumSymAccCycles cfg pos stop (u + 1) : ℝ) ≤ (enumNodeCapAt cfg pos stop : ℝ) := by
        exact_mod_cast hacc
      have hC_nn : (0 : ℝ) ≤ (enumNodeCapAt cfg pos stop : ℝ) := Nat.cast_nonneg _
      have hmul : fP (u + 1) * ((enumSymAccCycles cfg pos stop (u + 1) : ℝ) + chernoffTHR cfg pos stop fZ u) ≤
          fP (u + 1) * (2 * (enumNodeCapAt cfg pos stop : ℝ) * chernoffHR fZ (u + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (hfP (u + 1))
      linarith

private theorem zzVal_injective (z0 : Int) {s0 : Int} (hs0 : s0 = 1 ∨ s0 = -1) :
    Function.Injective (zzVal z0 s0) := by
  intro m₁ m₂ h
  unfold zzVal at h
  rcases hs0 with rfl | rfl <;>
  · by_cases h1 : m₁ % 2 = 0 <;> by_cases h2 : m₂ % 2 = 0 <;> simp only [h1, h2, ↓reduceIte] at h <;> omega

/-- Total step and cycle bound for blocks `3..15` (`bkz_compute_weights` through `bkz_enum_done`)
parameterized by any certified tree cycle upper bound `treeUB`. -/
def enumCyclesBoundAt (cfg : BkzConfig) (treeUB : Nat) : Nat :=
  blk03CyclesBound cfg + blk04CyclesBound cfg + treeUB + 64

private theorem blockTailSum_update_self {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) (z : Fin (stop - pos) → Int)
    (u : Fin (stop - pos)) (v : Int) :
    blockTailSum sState pos stop hstop (Function.update z u v) u =
      blockTailSum sState pos stop hstop z u :=
  blockTailSum_congr_suffix sState pos stop hstop u fun t ht => by
    have hne : t ≠ u := Fin.ne_of_gt ht
    simp [Function.update, hne]

private theorem blockNumer_update_self {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) (z : Fin (stop - pos) → Int)
    (u : Fin (stop - pos)) (v : Int) :
    blockNumer sState pos stop hstop (Function.update z u v) u =
      blockD1 sState pos stop hstop u * v + blockTailSum sState pos stop hstop z u := by
  unfold blockNumer
  rw [Function.update_self, blockTailSum_update_self]

/-- Any interval `[lo, hi]` whose endpoints satisfy the RV64IM level-`u` cleared-norm bound has
at most `levelBranchBound (50 / 37) u` integer points under native `δ = 99/100`. -/
private theorem rv_level_branch_count {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (u : Fin (stop - pos)) (z : Fin (stop - pos) → Int) {lo hi : Int} (hle : lo ≤ hi)
    (hlo : rvWeight sState pos stop ctx.stopLe u *
        (blockD1 sState pos stop ctx.stopLe u * lo + blockTailSum sState pos stop ctx.stopLe z u) ^ 2 ≤
      rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop))
    (hhi : rvWeight sState pos stop ctx.stopLe u *
        (blockD1 sState pos stop ctx.stopLe u * hi + blockTailSum sState pos stop ctx.stopLe z u) ^ 2 ≤
      rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop)) :
    (hi - lo).toNat + 1 ≤ levelBranchBound (50 / 37) u.val := by
  have hs_ge2 := ctx.s_ge_two
  have htel := rvTelFactor_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe
  have hconv : ∀ v : Int,
      rvWeight sState pos stop ctx.stopLe u *
        (blockD1 sState pos stop ctx.stopLe u * v + blockTailSum sState pos stop ctx.stopLe z u) ^ 2 ≤
      rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) →
      |((v : ℝ) + ∑ t ∈ Finset.Ioi u,
        ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
          ⟨pos + t.val, by have := ctx.stopLe; omega⟩
          ⟨pos + u.val, by have := ctx.stopLe; omega⟩ : Rat) : ℝ) * (z t : ℝ))| ≤
      Real.sqrt ((((50 / 37 : Rat) : ℝ)) ^ u.val) := by
    intro v hv
    let zv := Function.update z u v
    have hterm : blockWeight sState pos stop ctx.stopLe u *
        (blockNumer sState pos stop ctx.stopLe zv u) ^ 2 ≤
      blockWeight sState pos stop ctx.stopLe ⟨0, by omega⟩ *
        (blockD1 sState pos stop ctx.stopLe ⟨0, by omega⟩) ^ 2 := by
      rw [blockNumer_update_self, ← rvTelFactor_mul_rvWeight, ← rvTelFactor_mul_rvWeight, mul_assoc, mul_assoc]
      have hmul := mul_le_mul_of_nonneg_left hv htel.le
      rw [rvClearedNorm_unit0 sState ctx.boundary.valid ctx.boundary.independent pos stop (by omega) ctx.stopLe] at hmul
      exact hmul
    have hcb := level_shifted_coord_bound sState ctx.boundary.valid ctx.boundary.independent
      (δ := 99 / 100) (by norm_num) (by norm_num) ctx.reduced pos stop (by omega) ctx.stopLe zv u hterm
    dsimp only at hcb
    have hα_eq : (((1 : Rat) / ((99 : Rat) / 100 - 1 / 4) : Rat) : ℝ) = ((50 / 37 : Rat) : ℝ) := by norm_num
    rw [hα_eq] at hcb
    have hzv_u : zv u = v := Function.update_self u v z
    have hsum_eq : ∑ t ∈ Finset.Ioi u,
        ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
          ⟨pos + t.val, by have := ctx.stopLe; omega⟩
          ⟨pos + u.val, by have := ctx.stopLe; omega⟩ : Rat) : ℝ) * (zv t : ℝ) =
      ∑ t ∈ Finset.Ioi u,
        ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
          ⟨pos + t.val, by have := ctx.stopLe; omega⟩
          ⟨pos + u.val, by have := ctx.stopLe; omega⟩ : Rat) : ℝ) * (z t : ℝ) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hne : t ≠ u := Fin.ne_of_gt (Finset.mem_Ioi.mp ht)
      simp [zv, Function.update, hne]
    rw [hzv_u, hsum_eq] at hcb
    exact hcb
  have hlo' := hconv lo hlo
  have hhi' := hconv hi hhi
  have hcnt := int_interval_count_le (Real.sqrt_nonneg ((((50 / 37 : Rat) : ℝ)) ^ u.val)) hlo' hhi' hle
  rw [levelBranchBound_eq_floor (α := 50 / 37) (by norm_num) u.val]
  exact hcnt

/-! ### Chernoff–Gaussian Potential Helpers -/

private noncomputable def chernoffPhi {k : Nat} (sState : Hex.Internal.LLLState k k)
    (pos stop : Nat) (hstop : stop ≤ k) (c : ℝ) (P : Int) : ℝ :=
  Real.exp (c * ((rvClearedNorm sState pos stop hstop (blockUnit0 pos stop) : ℝ) - (P : ℝ)) /
    (rvClearedNorm sState pos stop hstop (blockUnit0 pos stop) : ℝ))

private lemma chernoffPhi_pos {k : Nat} (sState : Hex.Internal.LLLState k k)
    (pos stop : Nat) (hstop : stop ≤ k) (c : ℝ) (P : Int) :
    0 < chernoffPhi sState pos stop hstop c P :=
  Real.exp_pos _

private lemma chernoffPhi_ge_one {k : Nat} (sState : Hex.Internal.LLLState k k)
    (pos stop : Nat) (hstop : stop ≤ k) {c : ℝ} (hc : 0 < c)
    (hR0 : 0 < rvClearedNorm sState pos stop hstop (blockUnit0 pos stop))
    {P : Int} (hP : P ≤ rvClearedNorm sState pos stop hstop (blockUnit0 pos stop)) :
    1 ≤ chernoffPhi sState pos stop hstop c P := by
  unfold chernoffPhi
  have hR0R : (0 : ℝ) < (rvClearedNorm sState pos stop hstop (blockUnit0 pos stop) : ℝ) := by
    exact_mod_cast hR0
  have hPR : (P : ℝ) ≤ (rvClearedNorm sState pos stop hstop (blockUnit0 pos stop) : ℝ) := by
    exact_mod_cast hP
  exact Real.one_le_exp (div_nonneg (mul_nonneg hc.le (by linarith)) hR0R.le)

private lemma chernoffPhi_zero {k : Nat} (sState : Hex.Internal.LLLState k k)
    (pos stop : Nat) (hstop : stop ≤ k) (c : ℝ)
    (hR0 : 0 < rvClearedNorm sState pos stop hstop (blockUnit0 pos stop)) :
    chernoffPhi sState pos stop hstop c 0 = Real.exp c := by
  unfold chernoffPhi
  have hR0R : (0 : ℝ) < (rvClearedNorm sState pos stop hstop (blockUnit0 pos stop) : ℝ) := by
    exact_mod_cast hR0
  simp only [Int.cast_zero, sub_zero]
  rw [mul_div_cancel_right₀ c hR0R.ne']

/-- Native `δ = 99/100` (`α = 50/37`) Lovász norm ratio in RV64IM cleared-norm coordinates:
`R_0 ≤ (50/37)^u * W_u * D_u^2`. -/
private theorem rvWeight_mul_D_sq_ge {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (u : Fin (stop - pos)) :
    (rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) : ℝ) ≤
      ((50 : ℝ) / 37) ^ u.val *
        ((rvWeight sState pos stop ctx.stopLe u : ℝ) *
          (blockD1 sState pos stop ctx.stopLe u : ℝ) ^ 2) := by
  have hs_ge2 := ctx.s_ge_two
  have htel := rvTelFactor_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe
  have hP_pos : (0 : Rat) < (blockProd sState pos stop ctx.stopLe : Rat) := by
    exact_mod_cast blockProd_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe
  -- Bareiss identity at `u` for the unit vector `e_u`
  let eu : Fin (stop - pos) → Int := Function.update (fun _ => 0) u 1
  have hbu := bareiss_term_eq sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe eu u
  have hnum_u : blockNumer sState pos stop ctx.stopLe eu u = blockD1 sState pos stop ctx.stopLe u := by
    unfold blockNumer blockTailSum
    have htail : ∑ t ∈ Finset.Ioi u, blockNu sState pos stop ctx.stopLe t u * eu t = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hne : t ≠ u := Fin.ne_of_gt (Finset.mem_Ioi.mp ht)
      simp [eu, Function.update, hne]
    rw [htail]; simp [eu]
  have hcoeff_u : ((eu u : Rat) + ∑ t ∈ Finset.Ioi u,
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
        ⟨pos + t.val, by have := ctx.stopLe; omega⟩ ⟨pos + u.val, by have := ctx.stopLe; omega⟩ *
      (eu t : Rat)) = 1 := by
    have htail : ∑ t ∈ Finset.Ioi u,
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
          ⟨pos + t.val, by have := ctx.stopLe; omega⟩ ⟨pos + u.val, by have := ctx.stopLe; omega⟩ *
        (eu t : Rat) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hne : t ≠ u := Fin.ne_of_gt (Finset.mem_Ioi.mp ht)
      simp [eu, Function.update, hne]
    rw [htail]; simp [eu]
  rw [hnum_u, hcoeff_u, one_pow, one_mul] at hbu
  -- Bareiss identity at `0` for `blockUnit0`
  have hb0 := bareiss_term_eq sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe
    (blockUnit0 pos stop) ⟨0, by omega⟩
  have hnum0 : blockNumer sState pos stop ctx.stopLe (blockUnit0 pos stop) ⟨0, by omega⟩ =
      blockD1 sState pos stop ctx.stopLe ⟨0, by omega⟩ := by
    unfold blockNumer blockTailSum
    have htail : ∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin (stop - pos)),
        blockNu sState pos stop ctx.stopLe t ⟨0, by omega⟩ * blockUnit0 pos stop t = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hgt : 0 < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
      simp [blockUnit0, Nat.ne_of_gt hgt]
    rw [htail]; simp [blockUnit0]
  have hcoeff0 : ((blockUnit0 pos stop ⟨0, by omega⟩ : Rat) +
      ∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin (stop - pos)),
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
          ⟨pos + t.val, by have := ctx.stopLe; omega⟩ ⟨pos + 0, by have := ctx.stopLe; omega⟩ *
        (blockUnit0 pos stop t : Rat)) = 1 := by
    have htail : ∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin (stop - pos)),
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
          ⟨pos + t.val, by have := ctx.stopLe; omega⟩ ⟨pos + 0, by have := ctx.stopLe; omega⟩ *
        (blockUnit0 pos stop t : Rat) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hgt : 0 < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
      simp [blockUnit0, Nat.ne_of_gt hgt]
    rw [htail]; simp [blockUnit0]
  rw [hnum0, hcoeff0] at hb0
  have hb0' : ((blockWeight sState pos stop ctx.stopLe ⟨0, by omega⟩ *
      (blockD1 sState pos stop ctx.stopLe ⟨0, by omega⟩) ^ 2 : Int) : Rat) =
      (blockProd sState pos stop ctx.stopLe : Rat) *
        ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by have := ctx.stopLe; omega⟩).normSq := by
    simpa only [one_pow, one_mul, Nat.add_zero] using hb0
  -- Lovász telescoping `‖b*_{pos}‖^2 ≤ (50/37)^u * ‖b*_{pos+u}‖^2`
  have htele := Hex.Internal.LLLCore.teleBoundAdd sState.b ctx.reduced (by norm_num) pos u.val
    (by have := ctx.stopLe; omega)
  have hα_eq : (1 : Rat) / ((99 : Rat) / 100 - (1 / 2) * (1 / 2)) = (50 : Rat) / 37 := by norm_num
  rw [hα_eq] at htele
  have hmulP :
      ((blockWeight sState pos stop ctx.stopLe ⟨0, by omega⟩ *
        (blockD1 sState pos stop ctx.stopLe ⟨0, by omega⟩) ^ 2 : Int) : Rat) ≤
      ((50 : Rat) / 37) ^ u.val *
        ((blockWeight sState pos stop ctx.stopLe u *
          (blockD1 sState pos stop ctx.stopLe u) ^ 2 : Int) : Rat) := by
    rw [hb0', hbu]
    have h1 := mul_le_mul_of_nonneg_left htele hP_pos.le
    unfold Hex.Internal.LLLCore.basisNormSq at h1
    linarith
  have hmulP_real :
      ((blockWeight sState pos stop ctx.stopLe ⟨0, by omega⟩ *
        (blockD1 sState pos stop ctx.stopLe ⟨0, by omega⟩) ^ 2 : Int) : ℝ) ≤
      ((50 : ℝ) / 37) ^ u.val *
        ((blockWeight sState pos stop ctx.stopLe u *
          (blockD1 sState pos stop ctx.stopLe u) ^ 2 : Int) : ℝ) := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hmulP
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast] using hc
  -- Cancel the positive telescoping factor `rvTelFactor`
  have htelR : (0 : ℝ) < (rvTelFactor sState pos stop ctx.stopLe : ℝ) := by exact_mod_cast htel
  have h0_eq : ((blockWeight sState pos stop ctx.stopLe ⟨0, by omega⟩ *
      (blockD1 sState pos stop ctx.stopLe ⟨0, by omega⟩) ^ 2 : Int) : ℝ) =
      (rvTelFactor sState pos stop ctx.stopLe : ℝ) *
        (rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) : ℝ) := by
    have h := rvClearedNorm_unit0 sState ctx.boundary.valid ctx.boundary.independent pos stop (by omega) ctx.stopLe
    have h2 := rvTelFactor_mul_rvWeight sState pos stop ctx.stopLe ⟨0, by omega⟩
    have h3 : blockWeight sState pos stop ctx.stopLe ⟨0, by omega⟩ *
        (blockD1 sState pos stop ctx.stopLe ⟨0, by omega⟩) ^ 2 =
        rvTelFactor sState pos stop ctx.stopLe *
          rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
      rw [h, ← h2, mul_assoc]
    exact_mod_cast h3
  have hu_eq : ((blockWeight sState pos stop ctx.stopLe u *
      (blockD1 sState pos stop ctx.stopLe u) ^ 2 : Int) : ℝ) =
      (rvTelFactor sState pos stop ctx.stopLe : ℝ) *
        ((rvWeight sState pos stop ctx.stopLe u : ℝ) *
          (blockD1 sState pos stop ctx.stopLe u : ℝ) ^ 2) := by
    have h2 := rvTelFactor_mul_rvWeight sState pos stop ctx.stopLe u
    have h3 : blockWeight sState pos stop ctx.stopLe u *
        (blockD1 sState pos stop ctx.stopLe u) ^ 2 =
        rvTelFactor sState pos stop ctx.stopLe *
          (rvWeight sState pos stop ctx.stopLe u * (blockD1 sState pos stop ctx.stopLe u) ^ 2) := by
      rw [← h2, mul_assoc]
    push_cast [h3]; ring
  rw [h0_eq, hu_eq] at hmulP_real
  have hcomb : (rvTelFactor sState pos stop ctx.stopLe : ℝ) *
      (rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) : ℝ) ≤
      (rvTelFactor sState pos stop ctx.stopLe : ℝ) *
        (((50 : ℝ) / 37) ^ u.val *
          ((rvWeight sState pos stop ctx.stopLe u : ℝ) *
            (blockD1 sState pos stop ctx.stopLe u : ℝ) ^ 2)) := by linarith
  exact le_of_mul_le_mul_left hcomb htelR

/-- Exact Gram–Schmidt norm-squared ratio `‖b*_{pos+u}‖² / ‖b*_{pos}‖²` for block `[pos, stop)`,
defined directly in terms of cleared weights `rvWeight` and `blockD1`. -/
noncomputable def blockGsRatio {k : Nat} (sState : Hex.Internal.LLLState k k)
    (pos stop : Nat) (hstop : stop ≤ k) (u : Nat) : ℝ :=
  if hu : u < stop - pos then
    ((rvWeight sState pos stop hstop ⟨u, hu⟩ : ℝ) *
      (blockD1 sState pos stop hstop ⟨u, hu⟩ : ℝ) ^ 2) /
    (rvClearedNorm sState pos stop hstop (blockUnit0 pos stop) : ℝ)
  else 1

theorem blockGsRatio_pos {k : Nat} (sState : Hex.Internal.LLLState k k)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ k) (u : Nat) (hu : u < stop - pos) :
    0 < blockGsRatio sState pos stop hstop u := by
  unfold blockGsRatio; simp only [hu, ↓reduceDIte]
  have hW : 0 < (rvWeight sState pos stop hstop ⟨u, hu⟩ : ℝ) := by
    exact_mod_cast rvWeight_pos sState hvalid hind pos stop hstop ⟨u, hu⟩
  have hD : 0 < (blockD1 sState pos stop hstop ⟨u, hu⟩ : ℝ) := by
    exact_mod_cast blockD1_pos sState hvalid hind pos stop hstop ⟨u, hu⟩
  have hR0 : 0 < (rvClearedNorm sState pos stop hstop (blockUnit0 pos stop) : ℝ) := by
    exact_mod_cast rvClearedNorm_pos_of_ne_zero sState hvalid hind pos stop hstop (blockUnit0_ne_zero (by omega))
  positivity

theorem blockGsRatio_zero {k : Nat} (sState : Hex.Internal.LLLState k k)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ k) :
    blockGsRatio sState pos stop hstop 0 = 1 := by
  have h0 : 0 < stop - pos := by omega
  unfold blockGsRatio; simp only [h0, ↓reduceDIte]
  rw [rvClearedNorm_unit0 sState hvalid hind pos stop hpos hstop]
  have hW : 0 < (rvWeight sState pos stop hstop ⟨0, h0⟩ : ℝ) := by
    exact_mod_cast rvWeight_pos sState hvalid hind pos stop hstop ⟨0, h0⟩
  have hD : 0 < (blockD1 sState pos stop hstop ⟨0, h0⟩ : ℝ) := by
    exact_mod_cast blockD1_pos sState hvalid hind pos stop hstop ⟨0, h0⟩
  push_cast
  exact div_self (by positivity)

private lemma blockWeight_mul_D1_sq_eq {k : Nat} (sState : Hex.Internal.LLLState k k)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hstop : stop ≤ k) (u : Fin (stop - pos)) :
    ((blockWeight sState pos stop hstop u * (blockD1 sState pos stop hstop u) ^ 2 : Int) : Rat) =
      (blockProd sState pos stop hstop : Rat) *
        ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + u.val, by omega⟩).normSq := by
  let eu : Fin (stop - pos) → Int := Function.update (fun _ => 0) u 1
  have hbu := bareiss_term_eq sState hvalid hind pos stop hstop eu u
  have hnum : blockNumer sState pos stop hstop eu u = blockD1 sState pos stop hstop u := by
    unfold blockNumer blockTailSum
    have htail : ∑ t ∈ Finset.Ioi u, blockNu sState pos stop hstop t u * eu t = 0 :=
      Finset.sum_eq_zero fun t ht => by simp [eu, Function.update, Fin.ne_of_gt (Finset.mem_Ioi.mp ht)]
    rw [htail]; simp [eu]
  have hcoeff : ((eu u : Rat) + ∑ t ∈ Finset.Ioi u,
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
        ⟨pos + t.val, by omega⟩ ⟨pos + u.val, by omega⟩ * (eu t : Rat)) = 1 := by
    have htail : ∑ t ∈ Finset.Ioi u,
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
          ⟨pos + t.val, by omega⟩ ⟨pos + u.val, by omega⟩ * (eu t : Rat) = 0 :=
      Finset.sum_eq_zero fun t ht => by simp [eu, Function.update, Fin.ne_of_gt (Finset.mem_Ioi.mp ht)]
    rw [htail]; simp [eu]
  rw [hnum, hcoeff, one_pow, one_mul] at hbu
  exact hbu

theorem blockGsRatio_eq_gramDet {k : Nat} (sState : Hex.Internal.LLLState k k)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ k) (u : Nat) (hu : u < stop - pos) :
    blockGsRatio sState pos stop hstop u =
      ((Hex.GramSchmidt.Int.gramDet sState.b (pos + u + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b (pos + u) (by omega) : ℝ)) /
      ((Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ)) := by
  unfold blockGsRatio; simp only [hu, ↓reduceDIte]
  have htel_pos : (0 : ℝ) < (rvTelFactor sState pos stop hstop : ℝ) := by
    exact_mod_cast rvTelFactor_pos sState hvalid hind pos stop hstop
  have hP_pos : (0 : ℝ) < (blockProd sState pos stop hstop : ℝ) := by
    exact_mod_cast blockProd_pos sState hvalid hind pos stop hstop
  have htel_u : (rvTelFactor sState pos stop hstop : ℝ) *
      ((rvWeight sState pos stop hstop ⟨u, hu⟩ : ℝ) * (blockD1 sState pos stop hstop ⟨u, hu⟩ : ℝ) ^ 2) =
      (blockProd sState pos stop hstop : ℝ) *
        ((Hex.GramSchmidt.Int.gramDet sState.b (pos + u + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet sState.b (pos + u) (by omega) : ℝ)) := by
    have hm := rvTelFactor_mul_rvWeight sState pos stop hstop ⟨u, hu⟩
    have hmR : (rvTelFactor sState pos stop hstop : ℝ) * (rvWeight sState pos stop hstop ⟨u, hu⟩ : ℝ) =
        (blockWeight sState pos stop hstop ⟨u, hu⟩ : ℝ) := by exact_mod_cast hm
    have hbw : ((blockWeight sState pos stop hstop ⟨u, hu⟩ : ℝ) *
        (blockD1 sState pos stop hstop ⟨u, hu⟩ : ℝ) ^ 2) =
        (blockProd sState pos stop hstop : ℝ) *
          ((((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + u, by omega⟩).normSq : Rat) : ℝ) := by
      have hq := blockWeight_mul_D1_sq_eq sState hvalid hind pos stop hstop ⟨u, hu⟩
      have hc := congrArg (fun q : Rat => (q : ℝ)) hq; simpa using hc
    have hns := Hex.GramSchmidt.Int.basis_normSq sState.b hind (pos + u) (by omega)
    have hnsR : ((((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + u, by omega⟩).normSq : Rat) : ℝ) =
        (Hex.GramSchmidt.Int.gramDet sState.b (pos + u + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet sState.b (pos + u) (by omega) : ℝ) := by
      have hc := congrArg (fun q : Rat => (q : ℝ)) hns; simpa using hc
    rw [← mul_assoc, hmR, hbw, hnsR]
  have htel_0 : (rvTelFactor sState pos stop hstop : ℝ) *
      (rvClearedNorm sState pos stop hstop (blockUnit0 pos stop) : ℝ) =
      (blockProd sState pos stop hstop : ℝ) *
        ((Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ)) := by
    rw [rvClearedNorm_unit0 sState hvalid hind pos stop hpos hstop]
    have hm := rvTelFactor_mul_rvWeight sState pos stop hstop ⟨0, by omega⟩
    have hmR : (rvTelFactor sState pos stop hstop : ℝ) * (rvWeight sState pos stop hstop ⟨0, by omega⟩ : ℝ) =
        (blockWeight sState pos stop hstop ⟨0, by omega⟩ : ℝ) := by exact_mod_cast hm
    have hbw : ((blockWeight sState pos stop hstop ⟨0, by omega⟩ : ℝ) *
        (blockD1 sState pos stop hstop ⟨0, by omega⟩ : ℝ) ^ 2) =
        (blockProd sState pos stop hstop : ℝ) *
          ((((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq : Rat) : ℝ) := by
      have hq := blockWeight_mul_D1_sq_eq sState hvalid hind pos stop hstop ⟨0, by omega⟩
      have hc := congrArg (fun q : Rat => (q : ℝ)) hq; simpa using hc
    have hns := Hex.GramSchmidt.Int.basis_normSq sState.b hind pos (by omega)
    have hnsR : ((((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq : Rat) : ℝ) =
        (Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ) := by
      have hc := congrArg (fun q : Rat => (q : ℝ)) hns; simpa using hc
    push_cast; rw [← mul_assoc, hmR, hbw, hnsR]
  calc ((rvWeight sState pos stop hstop ⟨u, hu⟩ : ℝ) * (blockD1 sState pos stop hstop ⟨u, hu⟩ : ℝ) ^ 2) /
          (rvClearedNorm sState pos stop hstop (blockUnit0 pos stop) : ℝ)
      = ((rvTelFactor sState pos stop hstop : ℝ) *
          ((rvWeight sState pos stop hstop ⟨u, hu⟩ : ℝ) * (blockD1 sState pos stop hstop ⟨u, hu⟩ : ℝ) ^ 2)) /
        ((rvTelFactor sState pos stop hstop : ℝ) *
          (rvClearedNorm sState pos stop hstop (blockUnit0 pos stop) : ℝ)) := by
          rw [mul_div_mul_left _ _ htel_pos.ne']
    _ = ((blockProd sState pos stop hstop : ℝ) *
          ((Hex.GramSchmidt.Int.gramDet sState.b (pos + u + 1) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet sState.b (pos + u) (by omega) : ℝ))) /
        ((blockProd sState pos stop hstop : ℝ) *
          ((Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ))) := by rw [htel_u, htel_0]
    _ = ((Hex.GramSchmidt.Int.gramDet sState.b (pos + u + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet sState.b (pos + u) (by omega) : ℝ)) /
        ((Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ)) := by
          rw [mul_div_mul_left _ _ hP_pos.ne']

theorem blockGsRatio_lll_pow {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState) (u : Nat) (hu : u < stop - pos) :
    ((37 : ℝ) / 50) ^ u ≤ blockGsRatio sState pos stop ctx.stopLe u := by
  have hs_ge2 := ctx.s_ge_two
  unfold blockGsRatio; simp only [hu, ↓reduceDIte]
  have hR0_pos : 0 < (rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) : ℝ) := by
    exact_mod_cast rvClearedNorm_pos_of_ne_zero sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe
      (blockUnit0_ne_zero (by omega))
  rw [le_div_iff₀ hR0_pos]
  have hrat := rvWeight_mul_D_sq_ge ctx ⟨u, hu⟩
  have hprod : ((37 : ℝ) / 50) ^ u * ((50 : ℝ) / 37) ^ u = 1 := by rw [← mul_pow]; norm_num
  have h1 := mul_le_mul_of_nonneg_left hrat (by positivity : (0 : ℝ) ≤ ((37 : ℝ) / 50) ^ u)
  calc ((37 : ℝ) / 50) ^ u * (rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) : ℝ)
      ≤ ((37 : ℝ) / 50) ^ u * (((50 : ℝ) / 37) ^ u *
          ((rvWeight sState pos stop ctx.stopLe ⟨u, hu⟩ : ℝ) * (blockD1 sState pos stop ctx.stopLe ⟨u, hu⟩ : ℝ) ^ 2)) := h1
    _ = (((37 : ℝ) / 50) ^ u * ((50 : ℝ) / 37) ^ u) *
          ((rvWeight sState pos stop ctx.stopLe ⟨u, hu⟩ : ℝ) * (blockD1 sState pos stop ctx.stopLe ⟨u, hu⟩ : ℝ) ^ 2) := by ring
    _ = (rvWeight sState pos stop ctx.stopLe ⟨u, hu⟩ : ℝ) * (blockD1 sState pos stop ctx.stopLe ⟨u, hu⟩ : ℝ) ^ 2 := by
        rw [hprod, one_mul]

theorem blockGsRatio_lll_step {k : Nat} (sState : Hex.Internal.LLLState k k)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ k)
    (u : Nat) (hu : u < stop - pos - 1) :
    ((37 : ℝ) / 50) * blockGsRatio sState pos stop hstop u ≤
      blockGsRatio sState pos stop hstop (u + 1) := by
  rw [blockGsRatio_eq_gramDet sState hvalid hind pos stop hpos hstop u (by omega),
      blockGsRatio_eq_gramDet sState hvalid hind pos stop hpos hstop (u + 1) (by omega)]
  have hδη : (1 / 2 : Rat) * (1 / 2) < (99 / 100 : Rat) := by norm_num
  have htele := Hex.Internal.LLLCore.teleBoundAdd sState.b hred hδη (pos + u) 1 (by omega)
  have hteleR : ((((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + u, by omega⟩).normSq : Rat) : ℝ) ≤
      ((50 : ℝ) / 37) * ((((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + u + 1, by omega⟩).normSq : Rat) : ℝ) := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr htele
    have hrat : ((((99 / 100 : Rat) - (1 / 2 : Rat) * (1 / 2))⁻¹ : Rat) : ℝ) = (50 : ℝ) / 37 := by norm_num
    have hrat2 : (((1 / ((99 / 100 : Rat) - (1 / 2 : Rat) * (1 / 2)) : Rat)) : ℝ) = (50 : ℝ) / 37 := by norm_num
    simpa only [Hex.Internal.LLLCore.basisNormSq, pow_one, Rat.cast_mul, hrat, hrat2] using hcast
  have hns0 : ((((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + u, by omega⟩).normSq : Rat) : ℝ) =
      (Hex.GramSchmidt.Int.gramDet sState.b (pos + u + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b (pos + u) (by omega) : ℝ) := by
    have hc := congrArg (fun q : Rat => (q : ℝ)) (Hex.GramSchmidt.Int.basis_normSq sState.b hind (pos + u) (by omega))
    simpa using hc
  have hns1 : ((((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + u + 1, by omega⟩).normSq : Rat) : ℝ) =
      (Hex.GramSchmidt.Int.gramDet sState.b (pos + (u + 1) + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b (pos + (u + 1)) (by omega) : ℝ) := by
    have hc := congrArg (fun q : Rat => (q : ℝ)) (Hex.GramSchmidt.Int.basis_normSq sState.b hind (pos + (u + 1)) (by omega))
    have hf : (⟨pos + u + 1, by omega⟩ : Fin k) = ⟨pos + (u + 1), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hf]; simpa using hc
  rw [hns0, hns1] at hteleR
  have hd0 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all sState.b hind pos (by omega)
  have hd1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all sState.b hind (pos + 1) (by omega)
  have hden_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℝ) /
      (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ) := div_pos hd1 hd0
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hden_pos.le

theorem blockGsRatio_trim {k : Nat} (sState : Hex.Internal.LLLState k k)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ k)
    (htrim : Hex.GramSchmidt.Int.gramDet sState.b stop hstop *
        Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) ≤
      Hex.GramSchmidt.Int.gramDet sState.b (stop - 1) (by omega) *
        Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega)) :
    blockGsRatio sState pos stop hstop (stop - pos - 1) ≤ 1 := by
  rw [blockGsRatio_eq_gramDet sState hvalid hind pos stop hpos hstop (stop - pos - 1) (by omega)]
  have h1 : pos + (stop - pos - 1) + 1 = stop := by omega
  have h2 : pos + (stop - pos - 1) = stop - 1 := by omega
  rw [Hex.GramSchmidt.Int.gramDet_subst_val sState.b (pos + (stop - pos - 1) + 1) stop (by omega) hstop h1,
      Hex.GramSchmidt.Int.gramDet_subst_val sState.b (pos + (stop - pos - 1)) (stop - 1) (by omega) (by omega) h2]
  have hd_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all sState.b hind pos (by omega)
  have hd_p1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all sState.b hind (pos + 1) (by omega)
  have hd_sm1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b (stop - 1) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all sState.b hind (stop - 1) (by omega)
  have htrimR : (Hex.GramSchmidt.Int.gramDet sState.b stop hstop : ℝ) *
      (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ) ≤
      (Hex.GramSchmidt.Int.gramDet sState.b (stop - 1) (by omega) : ℝ) *
      (Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℝ) := by exact_mod_cast htrim
  rw [div_le_one (div_pos hd_p1 hd_pos), div_le_div_iff₀ hd_sm1 hd_pos]
  linarith

theorem blockGsRatio_prod {k : Nat} (sState : Hex.Internal.LLLState k k)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ k) :
    ∏ u ∈ Finset.range (stop - pos), blockGsRatio sState pos stop hstop u =
      ((Hex.GramSchmidt.Int.gramDet sState.b stop hstop : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ)) /
      ((Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ)) ^ (stop - pos) := by
  let stepR : Nat → ℝ := fun u =>
    if h : pos + u + 1 ≤ k then
      (Hex.GramSchmidt.Int.gramDet sState.b (pos + u + 1) h : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b (pos + u) (by omega) : ℝ)
    else 1
  have hcongr : ∏ u ∈ Finset.range (stop - pos), blockGsRatio sState pos stop hstop u =
      ∏ u ∈ Finset.range (stop - pos),
        stepR u /
        ((Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ)) := by
    refine Finset.prod_congr rfl fun u hu => ?_
    have hu' : u < stop - pos := Finset.mem_range.mp hu
    have hle : pos + u + 1 ≤ k := by omega
    rw [blockGsRatio_eq_gramDet sState hvalid hind pos stop hpos hstop u hu']
    simp only [stepR, hle, ↓reduceDIte]
  rw [hcongr, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  congr 1
  have htel : ∀ m (hm : pos + m ≤ k),
      ∏ u ∈ Finset.range m, stepR u =
      (Hex.GramSchmidt.Int.gramDet sState.b (pos + m) hm : ℝ) /
        (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hd_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ) := by
        exact_mod_cast gramDet_pos_all sState.b hind pos (by omega)
      simp [div_self hd_pos.ne']
    | succ m ih =>
      intro hm
      rw [Finset.prod_range_succ, ih (by omega)]
      have hle : pos + m + 1 ≤ k := by omega
      simp only [stepR, hle, ↓reduceDIte]
      have hd_m : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet sState.b (pos + m) (by omega) : ℝ) := by
        exact_mod_cast gramDet_pos_all sState.b hind (pos + m) (by omega)
      have hsub : pos + (m + 1) = pos + m + 1 := by omega
      rw [Hex.GramSchmidt.Int.gramDet_subst_val sState.b (pos + (m + 1)) (pos + m + 1) hm hle hsub]
      field_simp [hd_m.ne']
  have hadd : pos + (stop - pos) = stop := by omega
  rw [htel (stop - pos) (by omega),
      Hex.GramSchmidt.Int.gramDet_subst_val sState.b (pos + (stop - pos)) stop (by omega) hstop hadd]

/-- One-step Chernoff potential decay along an accepted child at level `u` (exact `blockGsRatio`!). -/
private theorem chernoffPhi_step_le {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    {c : ℝ} (hc : 0 < c) (u : Fin (stop - pos)) (P v C : Int) :
    chernoffPhi sState pos stop ctx.stopLe c
      (P + rvWeight sState pos stop ctx.stopLe u * (blockD1 sState pos stop ctx.stopLe u * v + C) ^ 2) ≤
    chernoffPhi sState pos stop ctx.stopLe c P *
      Real.exp (-(c * blockGsRatio sState pos stop ctx.stopLe u.val) *
        ((v : ℝ) + (C : ℝ) / (blockD1 sState pos stop ctx.stopLe u : ℝ)) ^ 2) := by
  have hs_ge2 := ctx.s_ge_two
  let R0 : ℝ := (rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) : ℝ)
  let W : ℝ := (rvWeight sState pos stop ctx.stopLe u : ℝ)
  let D : ℝ := (blockD1 sState pos stop ctx.stopLe u : ℝ)
  have hR0_pos : 0 < R0 := by
    have h := rvClearedNorm_pos_of_ne_zero sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe
      (blockUnit0_ne_zero (by omega))
    dsimp only [R0]; exact_mod_cast h
  have hD_pos : 0 < D := by
    dsimp only [D]; exact_mod_cast blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe u
  have hgs_eq : blockGsRatio sState pos stop ctx.stopLe u.val = W * D ^ 2 / R0 := by
    unfold blockGsRatio; simp only [u.isLt, ↓reduceDIte, W, D, R0]
  have hterm_eq : c * blockGsRatio sState pos stop ctx.stopLe u.val * ((v : ℝ) + (C : ℝ) / D) ^ 2 =
      c * (W * (D * (v : ℝ) + (C : ℝ)) ^ 2) / R0 := by
    rw [hgs_eq]
    have hfact : D * (v : ℝ) + (C : ℝ) = D * ((v : ℝ) + (C : ℝ) / D) := by field_simp [hD_pos.ne']
    rw [hfact, mul_pow]
    field_simp [hR0_pos.ne']
  unfold chernoffPhi
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  dsimp only [R0, W, D] at hR0_pos hterm_eq ⊢
  have hsplit : c * (R0 - ((P : ℝ) + W * (D * (v : ℝ) + (C : ℝ)) ^ 2)) / R0 =
      c * (R0 - (P : ℝ)) / R0 - c * (W * (D * (v : ℝ) + (C : ℝ)) ^ 2) / R0 := by ring
  rw [hsplit, ← hterm_eq]
  linarith

private theorem zigzag_gauss_sum_le {s : Nat} {gsRatio : Nat → ℝ} (ch : ChernoffProfile s gsRatio)
    {u : Nat} (hu : u < s) (hgu : 0 < gsRatio u) (B : Nat) (z0 s0v : Int) (hs0 : s0v = 1 ∨ s0v = -1) (sh : ℝ) :
    ∑ j ∈ Finset.Ico 0 B,
      Real.exp (-(ch.c * gsRatio u) * ((zzVal z0 s0v j : ℝ) + sh) ^ 2) ≤
      ch.fZ u := by
  have ha : 0 < ch.c * gsRatio u := mul_pos ch.hc_pos hgu
  have hinj : Set.InjOn (zzVal z0 s0v) (Finset.Ico 0 B : Set Nat) :=
    fun _ _ _ _ h => zzVal_injective z0 hs0 h
  rw [← Finset.sum_image hinj (f := fun v : Int => Real.exp (-(ch.c * gsRatio u) * ((v : ℝ) + sh) ^ 2))]
  exact (finset_sum_exp_neg_sq_le_theta3 ha sh ((Finset.Ico 0 B).image (zzVal z0 s0v))).trans (ch.hfZ u hu)

private theorem symPos_gauss_sum_le {s : Nat} {gsRatio : Nat → ℝ} (ch : ChernoffProfile s gsRatio)
    {u : Nat} (hu : u < s) (hgu : 0 < gsRatio u) (B : Nat) :
    ∑ k ∈ Finset.Ico 1 B,
      Real.exp (-(ch.c * gsRatio u) * (k : ℝ) ^ 2) ≤
      ch.fP u := by
  have ha : 0 < ch.c * gsRatio u := mul_pos ch.hc_pos hgu
  exact (finset_sum_pos_exp_neg_sq_le_theta3 ha (Finset.Ico 1 B)
    (fun k hk => (Finset.mem_Ico.mp hk).1)).trans (ch.hfP u hu)

/-- Semantic incumbent tracked through blocks `6..15`. -/
structure EnumIncumbent {k : Nat} (sState : Hex.Internal.LLLState k k)
    (pos stop : Nat) (hstop : stop ≤ k) where
  found : Bool
  bestZ : Fin (stop - pos) → Int
  bestZ_ne : bestZ ≠ 0
  bestZ_le_init : rvClearedNorm sState pos stop hstop bestZ ≤
    rvClearedNorm sState pos stop hstop (blockUnit0 pos stop)
  bestZ_lt_of_found : found = true →
    rvClearedNorm sState pos stop hstop bestZ <
    rvClearedNorm sState pos stop hstop (blockUnit0 pos stop)
  bestZ_eq_of_not_found : found = false → bestZ = blockUnit0 pos stop

def EnumIncumbent.norm {k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    {hstop : stop ≤ k} (inc : EnumIncumbent sState pos stop hstop) : Int :=
  rvClearedNorm sState pos stop hstop inc.bestZ

def EnumIncumbent.budget {k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    {hstop : stop ≤ k} (inc : EnumIncumbent sState pos stop hstop) : Int :=
  inc.norm - 1

theorem EnumIncumbent.norm_pos {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (inc : EnumIncumbent sState pos stop ctx.stopLe) : 0 < inc.norm :=
  rvClearedNorm_pos_of_ne_zero sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe inc.bestZ_ne

theorem EnumIncumbent.budget_nonneg {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (inc : EnumIncumbent sState pos stop ctx.stopLe) : 0 ≤ inc.budget := by
  unfold EnumIncumbent.budget; have := inc.norm_pos ctx; omega

theorem EnumIncumbent.budget_lt_pow {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (inc : EnumIncumbent sState pos stop ctx.stopLe) :
    inc.budget < (2 : Int) ^ (32 * blockLimbAt cfg pos stop) := by
  have hib := rvInitNorm_lt_blockLimbAt ctx.maxDim_le_256 ctx.kLe ctx.posLt ctx.stopLe ctx.boundary ctx.detPow
  have hinit_eq := rvClearedNorm_unit0 sState ctx.boundary.valid ctx.boundary.independent pos stop
    (by have := ctx.s_ge_two; omega) ctx.stopLe
  have hle := inc.bestZ_le_init
  unfold EnumIncumbent.budget EnumIncumbent.norm
  linarith

/-- Initial incumbent (`e_0`, `found = false`). -/
def EnumIncumbent.init {k : Nat} (sState : Hex.Internal.LLLState k k)
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ k) : EnumIncumbent sState pos stop hstop where
  found := false
  bestZ := blockUnit0 pos stop
  bestZ_ne := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [blockUnit0] at h0
  bestZ_le_init := le_rfl
  bestZ_lt_of_found := fun h => Bool.noConfusion h
  bestZ_eq_of_not_found := fun _ => rfl

/-- Improved incumbent when a strictly shorter nonzero vector `z'` beats `inc.budget`. -/
def EnumIncumbent.improve {k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    {hstop : stop ≤ k} (inc : EnumIncumbent sState pos stop hstop)
    (z' : Fin (stop - pos) → Int) (hz'_ne : z' ≠ 0)
    (hle : rvClearedNorm sState pos stop hstop z' ≤ inc.budget) : EnumIncumbent sState pos stop hstop where
  found := true
  bestZ := z'
  bestZ_ne := hz'_ne
  bestZ_le_init := by
    have h1 := inc.bestZ_le_init
    unfold EnumIncumbent.budget EnumIncumbent.norm at hle
    omega
  bestZ_lt_of_found := fun _ => by
    have h1 := inc.bestZ_le_init
    unfold EnumIncumbent.budget EnumIncumbent.norm at hle
    omega
  bestZ_eq_of_not_found := fun h => Bool.noConfusion h

/-- Cells and words guaranteed unchanged across any enumeration subtree rooted at level `≤ u`. -/
structure EnumFrame (s u : Nat) (cells0 cells1 : AnyCell → Int)
    (words0 words1 : BkzWord → Word) : Prop where
  baseNonWide : BaseNonWideEq cells0 cells1
  bkzW : ∀ v < s, cells1 (.bkz ⟨.bkzW, v⟩) = cells0 (.bkz ⟨.bkzW, v⟩)
  bkzC_gt : ∀ v, u < v → cells1 (.bkz ⟨.bkzC, v⟩) = cells0 (.bkz ⟨.bkzC, v⟩)
  bkzPartial_gt : ∀ v, u < v → cells1 (.bkz ⟨.bkzPartial, v⟩) = cells0 (.bkz ⟨.bkzPartial, v⟩)
  persist : PersistEq words0 words1
  words_gt : ∀ bw : BkzWord,
    (bw.kind = .bkzZ ∨ bw.kind = .bkzMode ∨ bw.kind = .bkzStep) → u < bw.index →
    words1 bw = words0 bw

theorem EnumFrame.refl (s u : Nat) (cells : AnyCell → Int) (words : BkzWord → Word) :
    EnumFrame s u cells cells words words :=
  ⟨BaseNonWideEq.refl cells, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    PersistEq.refl words, fun _ _ _ => rfl⟩

theorem EnumFrame.trans {s u : Nat} {c0 c1 c2 : AnyCell → Int} {w0 w1 w2 : BkzWord → Word}
    (h1 : EnumFrame s u c0 c1 w0 w1) (h2 : EnumFrame s u c1 c2 w1 w2) :
    EnumFrame s u c0 c2 w0 w2 :=
  ⟨h1.baseNonWide.trans h2.baseNonWide,
    fun v hv => (h2.bkzW v hv).trans (h1.bkzW v hv),
    fun v hv => (h2.bkzC_gt v hv).trans (h1.bkzC_gt v hv),
    fun v hv => (h2.bkzPartial_gt v hv).trans (h1.bkzPartial_gt v hv),
    h1.persist.trans h2.persist,
    fun bw hk hi => (h2.words_gt bw hk hi).trans (h1.words_gt bw hk hi)⟩

theorem EnumFrame.weaken {s u₁ u₂ : Nat} (hle : u₁ ≤ u₂)
    {c0 c1 : AnyCell → Int} {w0 w1 : BkzWord → Word}
    (h : EnumFrame s u₁ c0 c1 w0 w1) : EnumFrame s u₂ c0 c1 w0 w1 :=
  ⟨h.baseNonWide, h.bkzW, fun v hv => h.bkzC_gt v (by omega),
    fun v hv => h.bkzPartial_gt v (by omega), h.persist,
    fun bw hk hi => h.words_gt bw hk (by omega)⟩

/-- Common machine-state invariant at level `u` across `ENTER`, `TEST_N`, and `BACKTRACK`. -/
structure EnumCommonInv {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (u topNz : Nat) (z : Fin (stop - pos) → Int)
    (inc : EnumIncumbent sState pos stop ctx.stopLe)
    (live : BkzCell → Prop) (cells : AnyCell → Int) (words : BkzWord → Word)
    (st : State) : Prop where
  realizes : RealizesLive cfg st heap live cells words
  nat : HasNativeBase cells sState
  liveW : ∀ v < stop - pos, live ⟨.bkzW, v⟩
  liveBud : live ⟨.bkzBudget, 0⟩
  liveP : live ⟨.bkzPartial, u + 1⟩
  valW : ∀ v : Fin (stop - pos), cells (.bkz ⟨.bkzW, v.val⟩) = rvWeight sState pos stop ctx.stopLe v
  valBud : cells (.bkz ⟨.bkzBudget, 0⟩) = inc.budget
  valP : cells (.bkz ⟨.bkzPartial, u + 1⟩) = rvSuffixNorm sState pos stop ctx.stopLe (u + 1) z
  pLeInit : rvSuffixNorm sState pos stop ctx.stopLe (u + 1) z ≤
    rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop)
  valBestZ : ∀ v : Fin (stop - pos), words ⟨.bkzBestZ, v.val⟩ = BitVec.ofInt 64 (inc.bestZ v)
  valZ_gt : ∀ t : Fin (stop - pos), u < t.val → words ⟨.bkzZ, t.val⟩ = BitVec.ofInt 64 (z t)
  slotPos : st.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos
  slotS : st.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos)
  slotFound : st.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 (if inc.found then 1 else 0)
  slotU : st.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u
  slotTop : st.getMem (slotAddress heap SLOT_TOP_NZ) = BitVec.ofNat 64 topNz
  reg29 : st.getReg .x29 = BitVec.ofNat 64 heap

private theorem EnumCommonInv.p_lt_pow {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u topNz : Nat} {sState : Hex.Internal.LLLState k k}
    {ctx : EnumCtx cfg regions heap k pos stop sState}
    {z : Fin (stop - pos) → Int} {inc : EnumIncumbent sState pos stop ctx.stopLe}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word} {st : State}
    (inv : EnumCommonInv ctx u topNz z inc live cells words st) :
    rvSuffixNorm sState pos stop ctx.stopLe (u + 1) z <
      (2 : Int) ^ (32 * blockLimbAt cfg pos stop) := by
  have hib := rvInitNorm_lt_blockLimbAt ctx.maxDim_le_256 ctx.kLe ctx.posLt ctx.stopLe ctx.boundary ctx.detPow
  have hinit_eq := rvClearedNorm_unit0 sState ctx.boundary.valid ctx.boundary.independent pos stop
    (by have := ctx.s_ge_two; omega) ctx.stopLe
  linarith [inv.pLeInit]

private theorem EnumCommonInv.z_gt_51 {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u topNz : Nat} {sState : Hex.Internal.LLLState k k}
    {ctx : EnumCtx cfg regions heap k pos stop sState}
    (hβ64 : cfg.beta ≤ 64)
    {z : Fin (stop - pos) → Int} {inc : EnumIncumbent sState pos stop ctx.stopLe}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word} {st : State}
    (inv : EnumCommonInv ctx u topNz z inc live cells words st) :
    ∀ t : Fin (stop - pos), u < t.val → |z t| < (2 : Int) ^ 51 :=
  fun t ht => suffix_coord_lt_two_pow_51 ctx hβ64 (u + 1) z inv.pLeInit t (by omega)

/-- Helper bound: `|D * v + C|.natAbs < 2 ^ (32 * (L(u) + 2))` when `|v| ≤ 2^48` and `2 * |C| ≤ 50 * 2^42 * D`. -/
private theorem numer_natAbs_lt_limb {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState) (hus : u < stop - pos)
    {v C : Int}
    (hv : |v| ≤ (2 : Int) ^ 58)
    (hC : 2 * |C| ≤ 64 * (2 : Int) ^ 51 * blockD1 sState pos stop ctx.stopLe ⟨u, hus⟩) :
    (blockD1 sState pos stop ctx.stopLe ⟨u, hus⟩ * v + C).natAbs <
      2 ^ (32 * (detLimbAt cfg.maxDim (pos + u + 1) + 2)) := by
  let L := detLimbAt cfg.maxDim (pos + u + 1)
  let D := blockD1 sState pos stop ctx.stopLe ⟨u, hus⟩
  have hD_pos : 0 < D := blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe ⟨u, hus⟩
  have hD_lt_nat := det_natAbs_lt_limbAt ctx.maxDim_le_256 ctx.kLe ctx.boundary ctx.detPow ⟨pos + u + 1, by have := ctx.stopLe; omega⟩
  have hD_lt : D < (2 : Int) ^ (32 * L) := by
    unfold D blockD1
    have hnat : sState.d.get ⟨pos + u + 1, by have := ctx.stopLe; omega⟩ < 2 ^ (32 * L) := by
      simpa using hD_lt_nat
    have hcast : ((sState.d.get ⟨pos + u + 1, by have := ctx.stopLe; omega⟩ : Nat) : Int) <
        ((2 ^ (32 * L) : Nat) : Int) := by exact_mod_cast hnat
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hDv : |D * v| ≤ D * (2 : Int) ^ 58 := by
    rw [abs_mul, abs_of_pos hD_pos]; exact mul_le_mul_of_nonneg_left hv hD_pos.le
  have habs : |D * v + C| < (2 : Int) ^ (32 * (L + 2)) := by
    have h1 : |D * v + C| ≤ |D * v| + |C| := abs_add_le _ _
    have h2 : |D * v| + |C| < D * (2 : Int) ^ 64 := by
      have : (2 : Int) ^ 58 + 32 * (2 : Int) ^ 51 < (2 : Int) ^ 64 := by norm_num
      nlinarith
    have h3 : D * (2 : Int) ^ 64 < (2 : Int) ^ (32 * L) * (2 : Int) ^ 64 :=
      mul_lt_mul_of_pos_right hD_lt (by positivity)
    have h4 : (2 : Int) ^ (32 * L) * (2 : Int) ^ 64 =
        (2 : Int) ^ (32 * (L + 2)) := by
      rw [← pow_add, show 32 * L + 64 = 32 * (L + 2) by ring]
    linarith
  have hcast : ((D * v + C).natAbs : Int) < ((2 ^ (32 * (L + 2)) : Nat) : Int) := by
    rw [← Int.abs_eq_natAbs]; exact_mod_cast habs
  exact_mod_cast hcast

private theorem zzVal_sub_abs_le (z0 s0v : Int) (hs0 : s0v = 1 ∨ s0v = -1) (m : Nat) :
    |zzVal z0 s0v m - z0| ≤ (m : Int) := by
  unfold zzVal
  rcases hs0 with rfl | rfl <;> split_ifs <;> rw [abs_le] <;> simp only [mul_one, mul_neg_one] <;> omega

private noncomputable def zzExpTerm (c g : ℝ) (D C : Int) (j : Nat) : ℝ :=
  Real.exp (-(c * g) * ((zzVal (z0_rv D C) (s0_rv D C) j : ℝ) + (C : ℝ) / (D : ℝ)) ^ 2)

private noncomputable def posExpTerm (c g : ℝ) (k : Nat) : ℝ :=
  Real.exp (-(c * g) * (k : ℝ) ^ 2)

/-- Recursive hypothesis signature for `zigzagSubtree_at` at a child level `u`. -/
private def ZigzagSubtreeSpec {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState) (ch : ChernoffProfile (stop - pos) (blockGsRatio sState pos stop ctx.stopLe)) (u : Nat) : Prop :=
  ∀ (hus : u < stop - pos) (topNz : Nat) (hu_top : u < topNz) (htop_s : topNz < stop - pos)
    (z : Fin (stop - pos) → Int)
    (hz_nz : ∃ t : Fin (stop - pos), u < t.val ∧ z t ≠ 0)
    (inc : EnumIncumbent sState pos stop ctx.stopLe)
    (live : BkzCell → Prop) (cells : AnyCell → Int) (words : BkzWord → Word)
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_ENTER)
    (inv : EnumCommonInv ctx u topNz z inc live cells words s0),
    ∃ t bs bc inc' live' cells' words',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      (bs : ℝ) ≤ chernoffTHR cfg pos stop ch.fZ u *
        chernoffPhi sState pos stop ctx.stopLe ch.c (rvSuffixNorm sState pos stop ctx.stopLe (u + 1) z) ∧
      (bc : ℝ) ≤ chernoffTHR cfg pos stop ch.fZ u *
        chernoffPhi sState pos stop ctx.stopLe ch.c (rvSuffixNorm sState pos stop ctx.stopLe (u + 1) z) ∧
      t.pc = pcAt IDX_ENUM_BACKTRACK ∧
      EnumCommonInv ctx u topNz z inc' live' cells' words' t ∧
      EnumFrame (stop - pos) u cells cells' words words' ∧
      (∀ bc : BkzCell, live bc → live' bc) ∧
      SlotsBelowEq heap 53 s0 t ∧
      t.getReg .x30 = s0.getReg .x30 ∧
      inc'.norm ≤ inc.norm ∧
      (∀ w : Fin (stop - pos) → Int,
        (∀ t : Fin (stop - pos), u < t.val → w t = z t) →
        inc'.norm ≤ rvClearedNorm sState pos stop ctx.stopLe w)

/-- Inner zigzag coordinate loop at level `u' + 1`, proved by induction on remaining fuel `fuel`
where `m + fuel = levelBranchBound (50 / 37) (u' + 1)`. -/
private theorem zigzagLoop_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u' : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (ch : ChernoffProfile (stop - pos) (blockGsRatio sState pos stop ctx.stopLe))
    (hβ64 : cfg.beta ≤ 64)
    (hu1s : u' + 1 < stop - pos) (topNz : Nat) (hu_top : u' + 1 < topNz) (htop_s : topNz < stop - pos)
    (z : Fin (stop - pos) → Int)
    (hz_nz : ∃ t : Fin (stop - pos), u' + 1 < t.val ∧ z t ≠ 0)
    (hChild : ZigzagSubtreeSpec ctx ch u')
    (fuel : Nat) :
    ∀ (m : Nat) (hm_eq : m + fuel = levelBranchBound (50 / 37) (u' + 1))
      (inc : EnumIncumbent sState pos stop ctx.stopLe)
      (live : BkzCell → Prop) (cells : AnyCell → Int) (words : BkzWord → Word)
      (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_TEST_N)
      (inv : EnumCommonInv ctx (u' + 1) topNz z inc live cells words s0)
      (hLiveC : live ⟨.bkzC, u' + 1⟩)
      (hValC : cells (.bkz ⟨.bkzC, u' + 1⟩) = blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩)
      (hMode : words ⟨.bkzMode, u' + 1⟩ = BitVec.ofNat 64 1)
      (hZcur : words ⟨.bkzZ, u' + 1⟩ = BitVec.ofInt 64
        (zzVal (z0_rv (blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩) (blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩))
               (s0_rv (blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩) (blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩)) m))
      (hScur : words ⟨.bkzStep, u' + 1⟩ = BitVec.ofInt 64
        (zzStep (s0_rv (blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩) (blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩)) m))
      (hW1 : cells (.base ⟨.wide, 1⟩) =
        blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩ *
          zzVal (z0_rv (blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩) (blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩))
                (s0_rv (blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩) (blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩)) m +
        blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩),
      ∃ t bs bc inc' live' cells' words',
        Cps (bkzImage cfg) regions s0 t bs bc ∧
        (bs : ℝ) ≤ ((enumPruneCycles cfg pos stop (u' + 1) : ℝ) +
          ((enumZigAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
          ∑ j ∈ Finset.Ico m (levelBranchBound (50 / 37) (u' + 1)),
            zzExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) (blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩)
              (blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩) j) *
          chernoffPhi sState pos stop ctx.stopLe ch.c (rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) z) ∧
        (bc : ℝ) ≤ ((enumPruneCycles cfg pos stop (u' + 1) : ℝ) +
          ((enumZigAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
          ∑ j ∈ Finset.Ico m (levelBranchBound (50 / 37) (u' + 1)),
            zzExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) (blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩)
              (blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩) j) *
          chernoffPhi sState pos stop ctx.stopLe ch.c (rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) z) ∧
        t.pc = pcAt IDX_ENUM_BACKTRACK ∧
        EnumCommonInv ctx (u' + 1) topNz z inc' live' cells' words' t ∧
        EnumFrame (stop - pos) (u' + 1) cells cells' words words' ∧
        (∀ bc : BkzCell, live bc → live' bc) ∧
        SlotsBelowEq heap 53 s0 t ∧
        t.getReg .x30 = s0.getReg .x30 ∧
        inc'.norm ≤ inc.norm ∧
        (∀ w : Fin (stop - pos) → Int,
          (∀ t : Fin (stop - pos), u' + 1 < t.val → w t = z t) →
          (∃ j ≥ m, w ⟨u' + 1, hu1s⟩ =
            zzVal (z0_rv (blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩) (blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩))
                  (s0_rv (blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩) (blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩)) j) →
          inc'.norm ≤ rvClearedNorm sState pos stop ctx.stopLe w) := by
  let s := stop - pos
  let uFin : Fin s := ⟨u' + 1, hu1s⟩
  let D := blockD1 sState pos stop ctx.stopLe uFin
  let C := blockTailSum sState pos stop ctx.stopLe z uFin
  let z0 := z0_rv D C
  let s0v := s0_rv D C
  let B := levelBranchBound (50 / 37) (u' + 1)
  have hs_le64 : s ≤ 64 := le_trans ctx.sLe hβ64
  have hD_pos : 0 < D := blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
  have hs0_cases : s0v = 1 ∨ s0v = -1 := s0_rv_cases D C
  have hB_lt20 : B < 2 ^ 20 := levelBranchBound_99_lt_pow20 (by omega)
  have hcR : (0 : ℝ) < ch.c := ch.hc_pos
  have hR0_pos : 0 < rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) :=
    rvClearedNorm_pos_of_ne_zero sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe
      (blockUnit0_ne_zero (by have := ctx.s_ge_two; omega))
  have hTH_nn : (0 : ℝ) ≤ chernoffTHR cfg pos stop ch.fZ u' :=
    chernoffTHR_nonneg cfg pos stop ch.fZ ch.hfZ_nn u'
  induction fuel with
  | zero =>
    intro m hm_eq inc live cells words s0 hpc inv hLiveC hValC hMode hZcur hScur hW1
    have hm_B : m = B := by omega
    have hC_bound : 2 * |C| ≤ 64 * (2 : Int) ^ 51 * D := by
      have h := partialTailSum_abs_bound ctx hβ64 z uFin s (inv.z_gt_51 hβ64)
      rw [partialTailSum_top] at h; exact h
    have hz0_57 : |z0| ≤ (2 : Int) ^ 57 := (z0_rv_abs_le_pow57 hD_pos hC_bound).le
    have hzz_58 : |zzVal z0 s0v m| ≤ (2 : Int) ^ 58 := by
      have h1 : |zzVal z0 s0v m - z0| ≤ (m : Int) := zzVal_sub_abs_le z0 s0v hs0_cases m
      have h2 := abs_sub_abs_le_abs_sub (zzVal z0 s0v m) z0
      have hm_le : (m : Int) < (2 : Int) ^ 20 := by exact_mod_cast (by omega : m < 2 ^ 20)
      linarith [show (2 : Int) ^ 57 + (2 : Int) ^ 20 ≤ (2 : Int) ^ 58 by norm_num]
    have hN_nat : (D * zzVal z0 s0v m + C).natAbs < 2 ^ (32 * (detLimbAt cfg.maxDim (pos + (u' + 1) + 1) + 2)) :=
      numer_natAbs_lt_limb ctx hu1s hzz_58 hC_bound
    let pPrev := rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) z
    let newP := pPrev + rvWeight sState pos stop ctx.stopLe uFin * (D * zzVal z0 s0v m + C) ^ 2
    -- At `m = B`, `inc.budget < newP` MUST hold (otherwise `B + 1 ≤ B`!).
    have hprune : inc.budget < newP := by
      by_contra hle; push Not at hle
      have hpPrev_nn : 0 ≤ pPrev := rvSuffixNorm_nonneg sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe (u' + 2) z
      have hbud_lt : inc.budget < rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
        unfold EnumIncumbent.budget EnumIncumbent.norm; linarith [inc.bestZ_le_init]
      have hterm_m : rvWeight sState pos stop ctx.stopLe uFin * (D * zzVal z0 s0v m + C) ^ 2 ≤
          rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by linarith
      obtain ⟨lo, hi, hlo_le, hcnt_eq, ⟨j1, hj1, hj1_eq⟩, ⟨j2, hj2, hj2_eq⟩⟩ :=
        zzVal_interval_bounds (M := m + 1) z0 hs0_cases (by omega)
      have hbound_j : ∀ j ≤ m, rvWeight sState pos stop ctx.stopLe uFin * (D * zzVal z0 s0v j + C) ^ 2 ≤
          rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
        intro j hj
        have hsq := zzVal_sq_mono hD_pos C hj
        have hw_pos := rvWeight_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
        exact (mul_le_mul_of_nonneg_left hsq hw_pos.le).trans hterm_m
      have hlo_b := hbound_j j1 (by omega); rw [hj1_eq] at hlo_b
      have hhi_b := hbound_j j2 (by omega); rw [hj2_eq] at hhi_b
      have hbr := rv_level_branch_count ctx uFin z hlo_le hlo_b hhi_b
      dsimp only [B, uFin] at hm_B hbr
      omega
    obtain ⟨s1, bs1, bc1, live1, cells1, hcps1, hbs1, hbc1, hreal1, hlm1, hbnw1, hsl1, htop1, h29_1, h30_1, hbr1⟩ :=
      blk09_enumTestN_at ctx hu1s (D * zzVal z0 s0v m + C) pPrev inc.budget
        hN_nat (rvSuffixNorm_nonneg sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe (u' + 2) z)
        inv.p_lt_pow (inc.budget_nonneg ctx) (inc.budget_lt_pow ctx)
        (inv.liveW (u' + 1) hu1s) inv.liveP inv.liveBud hW1 (inv.valW uFin) inv.valP inv.valBud
        s0 hpc inv.reg29 inv.slotU inv.realizes
    have hprune' : inc.budget < pPrev + rvWeight sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩ * (D * zzVal z0 s0v m + C) ^ 2 := hprune
    rw [ite_eq_left hprune'] at hbr1
    obtain ⟨hpc1, hU1, hbkz1⟩ := hbr1
    obtain ⟨s2, bs2, hcps2, hbs2, hpc2, hreal2, htop2, hsl2, h29_2, h30_2⟩ :=
      blk11_enumPrune_at ctx (by omega) (by omega) s1 hpc1 (h29_1.trans inv.reg29)
        ((hsl1 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS) hU1 (htop1.trans inv.slotTop) hreal1
    have htop_eq : s2.getMem (slotAddress heap SLOT_TOP_NZ) = BitVec.ofNat 64 topNz := by
      rw [htop2, show (if u' + 1 = topNz then stop - pos else topNz) = topNz by simp [Nat.ne_of_lt hu_top]]
    have hsl_02 : SlotsBelowEq heap 53 s0 s2 :=
      (hsl1.mono (by omega)).trans (hsl2.mono (by omega))
    have hinv2 : EnumCommonInv ctx (u' + 1) topNz z inc live1 cells1 words s2 :=
      ⟨hreal2, inv.nat.of_nonWideEq hbnw1, fun v hv => hlm1 _ (inv.liveW v hv), hlm1 _ inv.liveBud,
        hlm1 _ inv.liveP, fun v => (hbkz1 _).trans (inv.valW v), (hbkz1 _).trans inv.valBud,
        (hbkz1 _).trans inv.valP, inv.pLeInit, inv.valBestZ, inv.valZ_gt,
        (hsl_02 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
        (hsl_02 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
        ((hsl2 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((hsl1 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans inv.slotFound)),
        (hsl2 SLOT_U (by unfold SLOT_U; omega)).trans hU1, htop_eq,
        h29_2.trans (h29_1.trans inv.reg29)⟩
    have hphi_ge1 : 1 ≤ chernoffPhi sState pos stop ctx.stopLe ch.c pPrev :=
      chernoffPhi_ge_one sState pos stop ctx.stopLe hcR hR0_pos inv.pLeInit
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico m (levelBranchBound (50 / 37) (u' + 1)),
        zzExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) D C j :=
      Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
    have hbs_nat : bs1 + bs2 ≤ enumPruneCycles cfg pos stop (u' + 1) := by unfold enumPruneCycles; omega
    have hbc_nat : bc1 + bs2 ≤ enumPruneCycles cfg pos stop (u' + 1) := by unfold enumPruneCycles; omega
    have hbs_r : ((bs1 + bs2 : Nat) : ℝ) ≤ (enumPruneCycles cfg pos stop (u' + 1) : ℝ) := by exact_mod_cast hbs_nat
    have hbc_r : ((bc1 + bs2 : Nat) : ℝ) ≤ (enumPruneCycles cfg pos stop (u' + 1) : ℝ) := by exact_mod_cast hbc_nat
    have hmul_ge : (enumPruneCycles cfg pos stop (u' + 1) : ℝ) ≤
        ((enumPruneCycles cfg pos stop (u' + 1) : ℝ) +
          ((enumZigAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
          ∑ j ∈ Finset.Ico m (levelBranchBound (50 / 37) (u' + 1)),
            zzExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) D C j) *
        chernoffPhi sState pos stop ctx.stopLe ch.c pPrev := by
      have h1 : (0 : ℝ) ≤ ((enumZigAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
          ∑ j ∈ Finset.Ico m (levelBranchBound (50 / 37) (u' + 1)), zzExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) D C j :=
        mul_nonneg (add_nonneg (Nat.cast_nonneg _) hTH_nn) hsum_nn
      nlinarith [Nat.cast_nonneg (α := ℝ) (enumPruneCycles cfg pos stop (u' + 1))]
    refine ⟨s2, _, _, inc, live1, cells1, words, hcps1.trans hcps2,
      by dsimp only [pPrev, D, C, uFin] at hmul_ge; linarith,
      by dsimp only [pPrev, D, C, uFin] at hmul_ge; linarith,
      hpc2, hinv2,
      ⟨hbnw1, fun _ _ => hbkz1 _, fun _ _ => hbkz1 _, fun _ _ => hbkz1 _, PersistEq.refl words, fun _ _ _ => rfl⟩,
      hlm1, hsl_02, h30_2.trans h30_1, le_rfl, ?_⟩
    intro w hw_gt ⟨j, hj_ge, hj_eq⟩
    have hsq := zzVal_sq_mono hD_pos C hj_ge
    have hw_pos := rvWeight_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
    have hterm_le : rvWeight sState pos stop ctx.stopLe uFin * (D * zzVal z0 s0v m + C) ^ 2 ≤
        rvWeight sState pos stop ctx.stopLe uFin * (blockNumer sState pos stop ctx.stopLe w uFin) ^ 2 := by
      have hnum : blockNumer sState pos stop ctx.stopLe w uFin = D * zzVal z0 s0v j + C := by
        unfold blockNumer; rw [hj_eq, blockTailSum_congr_suffix sState pos stop ctx.stopLe uFin (fun t ht => hw_gt t ht)]
      rw [hnum]; exact mul_le_mul_of_nonneg_left hsq hw_pos.le
    have hpPrev_eq : rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) w = pPrev :=
      rvSuffixNorm_congr sState pos stop ctx.stopLe (u' + 2) (fun t ht => hw_gt t (by omega))
    have hstep := rvSuffixNorm_step sState pos stop ctx.stopLe (u' + 1) hu1s w
    have hle_norm := rvSuffixNorm_le_rvClearedNorm sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe (u' + 1) w
    unfold EnumIncumbent.budget at hprune; linarith
  | succ fuel ih =>
    intro m hm_eq inc live cells words s0 hpc inv hLiveC hValC hMode hZcur hScur hW1
    have hC_bound : 2 * |C| ≤ 64 * (2 : Int) ^ 51 * D := by
      have h := partialTailSum_abs_bound ctx hβ64 z uFin s (inv.z_gt_51 hβ64)
      rw [partialTailSum_top] at h; exact h
    have hz0_57 : |z0| ≤ (2 : Int) ^ 57 := (z0_rv_abs_le_pow57 hD_pos hC_bound).le
    have hzz_58 : |zzVal z0 s0v m| ≤ (2 : Int) ^ 58 := by
      have h1 : |zzVal z0 s0v m - z0| ≤ (m : Int) := zzVal_sub_abs_le z0 s0v hs0_cases m
      have h2 := abs_sub_abs_le_abs_sub (zzVal z0 s0v m) z0
      have hm_le : (m : Int) < (2 : Int) ^ 20 := by exact_mod_cast (by omega : m < 2 ^ 20)
      linarith [show (2 : Int) ^ 57 + (2 : Int) ^ 20 ≤ (2 : Int) ^ 58 by norm_num]
    have hN_nat : (D * zzVal z0 s0v m + C).natAbs < 2 ^ (32 * (detLimbAt cfg.maxDim (pos + (u' + 1) + 1) + 2)) :=
      numer_natAbs_lt_limb ctx hu1s hzz_58 hC_bound
    let pPrev := rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) z
    let newP := pPrev + rvWeight sState pos stop ctx.stopLe uFin * (D * zzVal z0 s0v m + C) ^ 2
    obtain ⟨s1, bs1, bc1, live1, cells1, hcps1, hbs1, hbc1, hreal1, hlm1, hbnw1, hsl1, htop1, h29_1, h30_1, hbr1⟩ :=
      blk09_enumTestN_at ctx hu1s (D * zzVal z0 s0v m + C) pPrev inc.budget
        hN_nat (rvSuffixNorm_nonneg sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe (u' + 2) z)
        inv.p_lt_pow (inc.budget_nonneg ctx) (inc.budget_lt_pow ctx)
        (inv.liveW (u' + 1) hu1s) inv.liveP inv.liveBud hW1 (inv.valW uFin) inv.valP inv.valBud
        s0 hpc inv.reg29 inv.slotU inv.realizes
    by_cases hprune : inc.budget < newP
    · -- Prune branch: `blk09 → blk11 → BACKTRACK`
      have hprune' : inc.budget < pPrev + rvWeight sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩ * (D * zzVal z0 s0v m + C) ^ 2 := hprune
      rw [ite_eq_left hprune'] at hbr1
      obtain ⟨hpc1, hU1, hbkz1⟩ := hbr1
      obtain ⟨s2, bs2, hcps2, hbs2, hpc2, hreal2, htop2, hsl2, h29_2, h30_2⟩ :=
        blk11_enumPrune_at ctx (by omega) (by omega) s1 hpc1 (h29_1.trans inv.reg29)
          ((hsl1 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS) hU1 (htop1.trans inv.slotTop) hreal1
      have htop_eq : s2.getMem (slotAddress heap SLOT_TOP_NZ) = BitVec.ofNat 64 topNz := by
        rw [htop2, show (if u' + 1 = topNz then stop - pos else topNz) = topNz by simp [Nat.ne_of_lt hu_top]]
      have hsl_02 : SlotsBelowEq heap 53 s0 s2 :=
        (hsl1.mono (by omega)).trans (hsl2.mono (by omega))
      have hinv2 : EnumCommonInv ctx (u' + 1) topNz z inc live1 cells1 words s2 :=
        ⟨hreal2, inv.nat.of_nonWideEq hbnw1, fun v hv => hlm1 _ (inv.liveW v hv), hlm1 _ inv.liveBud,
          hlm1 _ inv.liveP, fun v => (hbkz1 _).trans (inv.valW v), (hbkz1 _).trans inv.valBud,
          (hbkz1 _).trans inv.valP, inv.pLeInit, inv.valBestZ, inv.valZ_gt,
          (hsl_02 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
          (hsl_02 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
          (hsl2 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((hsl1 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans inv.slotFound),
          (hsl2 SLOT_U (by unfold SLOT_U; omega)).trans hU1, htop_eq,
          h29_2.trans (h29_1.trans inv.reg29)⟩
      have hphi_ge1 : 1 ≤ chernoffPhi sState pos stop ctx.stopLe ch.c pPrev :=
        chernoffPhi_ge_one sState pos stop ctx.stopLe hcR hR0_pos inv.pLeInit
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico m (levelBranchBound (50 / 37) (u' + 1)),
          zzExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) D C j :=
        Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
      have hbs_nat : bs1 + bs2 ≤ enumPruneCycles cfg pos stop (u' + 1) := by unfold enumPruneCycles; omega
      have hbc_nat : bc1 + bs2 ≤ enumPruneCycles cfg pos stop (u' + 1) := by unfold enumPruneCycles; omega
      have hbs_r : ((bs1 + bs2 : Nat) : ℝ) ≤ (enumPruneCycles cfg pos stop (u' + 1) : ℝ) := by exact_mod_cast hbs_nat
      have hbc_r : ((bc1 + bs2 : Nat) : ℝ) ≤ (enumPruneCycles cfg pos stop (u' + 1) : ℝ) := by exact_mod_cast hbc_nat
      have hmul_ge : (enumPruneCycles cfg pos stop (u' + 1) : ℝ) ≤
          ((enumPruneCycles cfg pos stop (u' + 1) : ℝ) +
            ((enumZigAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
            ∑ j ∈ Finset.Ico m (levelBranchBound (50 / 37) (u' + 1)),
              zzExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) D C j) *
          chernoffPhi sState pos stop ctx.stopLe ch.c pPrev := by
        have h1 : (0 : ℝ) ≤ ((enumZigAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
            ∑ j ∈ Finset.Ico m (levelBranchBound (50 / 37) (u' + 1)), zzExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) D C j :=
          mul_nonneg (add_nonneg (Nat.cast_nonneg _) hTH_nn) hsum_nn
        nlinarith [Nat.cast_nonneg (α := ℝ) (enumPruneCycles cfg pos stop (u' + 1))]
      refine ⟨s2, _, _, inc, live1, cells1, words, hcps1.trans hcps2,
        by dsimp only [pPrev, D, C, uFin] at hmul_ge; linarith,
        by dsimp only [pPrev, D, C, uFin] at hmul_ge; linarith,
        hpc2, hinv2,
        ⟨hbnw1, fun _ _ => hbkz1 _, fun _ _ => hbkz1 _, fun _ _ => hbkz1 _, PersistEq.refl words, fun _ _ _ => rfl⟩,
        hlm1, hsl_02, h30_2.trans h30_1, le_rfl, ?_⟩
      intro w hw_gt ⟨j, hj_ge, hj_eq⟩
      have hsq := zzVal_sq_mono hD_pos C hj_ge
      have hw_pos := rvWeight_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
      have hterm_le : rvWeight sState pos stop ctx.stopLe uFin * (D * zzVal z0 s0v m + C) ^ 2 ≤
          rvWeight sState pos stop ctx.stopLe uFin * (blockNumer sState pos stop ctx.stopLe w uFin) ^ 2 := by
        have hnum : blockNumer sState pos stop ctx.stopLe w uFin = D * zzVal z0 s0v j + C := by
          unfold blockNumer; rw [hj_eq, blockTailSum_congr_suffix sState pos stop ctx.stopLe uFin (fun t ht => hw_gt t ht)]
        rw [hnum]; exact mul_le_mul_of_nonneg_left hsq hw_pos.le
      have hpPrev_eq : rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) w = pPrev :=
        rvSuffixNorm_congr sState pos stop ctx.stopLe (u' + 2) (fun t ht => hw_gt t (by omega))
      have hstep := rvSuffixNorm_step sState pos stop ctx.stopLe (u' + 1) hu1s w
      have hle_norm := rvSuffixNorm_le_rvClearedNorm sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe (u' + 1) w
      unfold EnumIncumbent.budget at hprune; linarith
    · -- Accept branch: `blk09 → hChild (at u') → blk12_cont (mode=1) → blk14 → ih (m+1, fuel)`
      have hprune' : ¬ (inc.budget < pPrev + rvWeight sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩ * (D * zzVal z0 s0v m + C) ^ 2) := hprune
      rw [ite_eq_right hprune', ite_eq_right (Nat.succ_ne_zero u')] at hbr1
      obtain ⟨hpc1, hU1, hLiveP1, hValP1, hbkz1⟩ := hbr1
      let zChild : Fin s → Int := Function.update z uFin (zzVal z0 s0v m)
      have hzChild_suf : rvSuffixNorm sState pos stop ctx.stopLe (u' + 1) zChild = newP := by
        rw [rvSuffixNorm_step sState pos stop ctx.stopLe (u' + 1) hu1s zChild]
        have hp_eq : rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) zChild = pPrev :=
          rvSuffixNorm_congr sState pos stop ctx.stopLe (u' + 2) fun t ht => by
            have hne : t ≠ uFin := by intro h; rw [h] at ht; dsimp [uFin] at ht; omega
            simp [zChild, Function.update, hne]
        rw [hp_eq, blockNumer_update_self]
      have hzChild_le : rvSuffixNorm sState pos stop ctx.stopLe (u' + 1) zChild ≤
          rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
        rw [hzChild_suf]; unfold EnumIncumbent.budget EnumIncumbent.norm at hprune; linarith [inc.bestZ_le_init]
      have hzChild_nz : ∃ t : Fin s, u' < t.val ∧ zChild t ≠ 0 := by
        obtain ⟨t, ht, htz⟩ := hz_nz
        refine ⟨t, by omega, ?_⟩
        have hne : t ≠ uFin := by intro h; rw [h] at ht; dsimp [uFin] at ht; omega
        simp [zChild, Function.update, hne, htz]
      have hinv1 : EnumCommonInv ctx u' topNz zChild inc live1 cells1 words s1 := by
        refine ⟨hreal1, inv.nat.of_nonWideEq hbnw1, fun v hv => hlm1 _ (inv.liveW v hv),
          hlm1 _ inv.liveBud, hLiveP1, fun v => (hbkz1 _ (by intro h; cases h)).trans (inv.valW v),
          (hbkz1 _ (by intro h; cases h)).trans inv.valBud, hValP1.trans hzChild_suf.symm, hzChild_le,
          inv.valBestZ, ?_,
          (hsl1 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
          (hsl1 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
          (hsl1 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans inv.slotFound,
          hU1, htop1.trans inv.slotTop, h29_1.trans inv.reg29⟩
        intro t ht
        by_cases htu : t = uFin
        · subst htu; simp only [zChild, Function.update_self]; exact hZcur
        · have hgt : u' + 1 < t.val := by have : t.val ≠ u' + 1 := fun h => htu (Fin.ext h); omega
          simp only [zChild, Function.update, htu, ↓reduceIte]; exact inv.valZ_gt t hgt
      -- Invoke child subtree at `u'`
      obtain ⟨s2, bs2, bc2, inc2, live2, cells2, words2, hcps2, hbs2, hbc2, hpc2, hinv2, hfr2, hlm2, hsl2, h30_2, hnorm2, hopt2⟩ :=
        hChild (by omega) topNz (by omega) htop_s zChild hzChild_nz inc live1 cells1 words s1 hpc1 hinv1
      -- Backtrack from `u'` to `u' + 1` via `blk12_enumBacktrack_cont_at` (`mode = 1`)
      have hMode2 : words2 ⟨.bkzMode, u' + 1⟩ = BitVec.ofNat 64 1 :=
        (hfr2.words_gt ⟨.bkzMode, u' + 1⟩ (Or.inr (Or.inl rfl)) (by dsimp; omega)).trans hMode
      obtain ⟨s3, bs3, hcps3, hbs3, hpc3, hU3, htop3, hreal3, hsl3, h29_3, h30_3⟩ :=
        blk12_enumBacktrack_cont_at ctx hu1s (Or.inr rfl) hMode2 s2 hpc2 hinv2.reg29 hinv2.slotS hinv2.slotU hinv2.realizes
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hpc3
      -- Advance zigzag via `blk14_enumAdvZigzag_at`
      have hLiveC2 : live2 ⟨.bkzC, u' + 1⟩ := hlm2 _ (hlm1 _ hLiveC)
      have hValC2 : cells2 (.bkz ⟨.bkzC, u' + 1⟩) = C :=
        (hfr2.bkzC_gt (u' + 1) (by omega)).trans ((hbkz1 _ (by intro h; cases h)).trans hValC)
      have hZcur2 : words2 ⟨.bkzZ, u' + 1⟩ = BitVec.ofInt 64 (zzVal z0 s0v m) :=
        (hfr2.words_gt ⟨.bkzZ, u' + 1⟩ (Or.inl rfl) (by dsimp; omega)).trans hZcur
      have hScur2 : words2 ⟨.bkzStep, u' + 1⟩ = BitVec.ofInt 64 (zzStep s0v m) :=
        (hfr2.words_gt ⟨.bkzStep, u' + 1⟩ (Or.inr (Or.inr rfl)) (by dsimp; omega)).trans hScur
      have hstep_small : |zzStep s0v m| < (2 : Int) ^ 60 := by
        rw [zzStep_abs hs0_cases]; exact_mod_cast (by omega : m + 1 < 2 ^ 60)
      have hzNext_small : |zzVal z0 s0v m + zzStep s0v m| < (2 : Int) ^ 60 := by
        have h1 := abs_add_le (zzVal z0 s0v m) (zzStep s0v m)
        linarith [show (2 : Int) ^ 58 + (2 : Int) ^ 60 / 2 < (2 : Int) ^ 60 by norm_num,
                  show |zzStep s0v m| ≤ (2 : Int) ^ 20 by rw [zzStep_abs hs0_cases]; exact_mod_cast (by omega : m + 1 ≤ 2 ^ 20)]
      have hC_nat : C.natAbs < 2 ^ (32 * (detLimbAt cfg.maxDim (pos + (u' + 1) + 1) + 2)) := by
        have h := partialTailSum_natAbs_lt ctx hβ64 z uFin s (inv.z_gt_51 hβ64)
        rw [partialTailSum_top] at h; exact h
      obtain ⟨s4, bs4, bc4, live4, cells4, words4, hcps4, hbs4, hbc4, hpc4, hreal4, hlm4, hbnw4, hW1_4, hbkz4,
          hZ4, hSt4, hwOth4, hcf4, h29_4, h30_4⟩ :=
        blk14_enumAdvZigzag_at ctx hu1s (zzVal z0 s0v m) (zzStep s0v m) C hstep_small hzNext_small hC_nat
          hinv2.nat hLiveC2 hValC2 hZcur2 hScur2 s3 hpc3 (h29_3.trans hinv2.reg29)
          ((hsl3 SLOT_POS (by unfold SLOT_POS; omega)).trans hinv2.slotPos) hU3 hreal3
      -- Rebuild invariant for `ih (m + 1)`
      have hsl_04 : SlotsBelowEq heap 53 s0 s4 :=
        (((hsl1.mono (by omega)).trans hsl2).trans (hsl3.mono (by omega))).trans (SlotsBelowEq.of_controlFrame (by omega) hcf4)
      have hinv4 : EnumCommonInv ctx (u' + 1) topNz z inc2 live4 cells4 words4 s4 := by
        refine ⟨hreal4, hinv2.nat.of_nonWideEq hbnw4,
          fun v hv => hlm4 _ (hinv2.liveW v hv), hlm4 _ hinv2.liveBud,
          hlm4 _ (hlm2 _ (hlm1 _ inv.liveP)),
          fun v => (hbkz4 _ (by intro h; cases h)).trans (hinv2.valW v),
          (hbkz4 _ (by intro h; cases h)).trans hinv2.valBud,
          (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzPartial_gt (u' + 2) (by omega)).trans ((hbkz1 _ (by intro h; cases h)).trans inv.valP)),
          inv.pLeInit,
          fun v => (hwOth4 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans (hinv2.valBestZ v),
          fun t ht => (hwOth4 _ (by intro h; injection h; omega) (by intro h; cases h) (by intro h; cases h)).trans
            ((hfr2.words_gt ⟨.bkzZ, t.val⟩ (Or.inl rfl) (by dsimp; omega)).trans (inv.valZ_gt t ht)),
          (hsl_04 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
          (hsl_04 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
          (hcf4 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((hsl3 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans hinv2.slotFound),
          (hcf4 SLOT_U (by unfold SLOT_U; omega)).trans hU3,
          (hcf4 SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega)).trans (htop3.trans hinv2.slotTop),
          h29_4.trans (h29_3.trans hinv2.reg29)⟩
      have hLiveC4 : live4 ⟨.bkzC, u' + 1⟩ := hlm4 _ hLiveC2
      have hValC4 : cells4 (.bkz ⟨.bkzC, u' + 1⟩) = C := (hbkz4 _ (by intro h; cases h)).trans hValC2
      have hMode4 : words4 ⟨.bkzMode, u' + 1⟩ = BitVec.ofNat 64 1 :=
        (hwOth4 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans hMode2
      have hZ4' : words4 ⟨.bkzZ, u' + 1⟩ = BitVec.ofInt 64 (zzVal z0 s0v (m + 1)) := by
        rw [hZ4, zzVal_succ]
      have hSt4' : words4 ⟨.bkzStep, u' + 1⟩ = BitVec.ofInt 64 (zzStep s0v (m + 1)) := by
        rw [hSt4, zzStep_succ hs0_cases]
      have hW1_4' : cells4 (.base ⟨.wide, 1⟩) = D * zzVal z0 s0v (m + 1) + C := by
        rw [hW1_4, zzVal_succ]
      -- Recursive call `ih (m + 1)`
      obtain ⟨s5, bs5, bc5, inc5, live5, cells5, words5, hcps5, hbs5, hbc5, hpc5, hinv5, hfr5, hlm5, hsl5, h30_5, hnorm5, hopt5⟩ :=
        ih (m + 1) (by omega) inc2 live4 cells4 words4 s4 hpc4 hinv4 hLiveC4 hValC4 hMode4 hZ4' hSt4' hW1_4'
      -- Assemble frame `cells → cells4`
      have hfr_04 : EnumFrame s (u' + 1) cells cells4 words words4 := by
        refine ⟨(hbnw1.trans hfr2.baseNonWide).trans hbnw4,
          fun v hv => (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzW v hv).trans (hbkz1 _ (by intro h; cases h))),
          fun v hv => (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzC_gt v (by omega)).trans (hbkz1 _ (by intro h; cases h))),
          fun v hv => (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzPartial_gt v (by omega)).trans (hbkz1 _ (by intro h; injection h; omega))),
          hfr2.persist.trans (fun j hj => hwOth4 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)),
          fun bw hk hi => ?_⟩
        have hne1 : bw ≠ ⟨.bkzZ, u' + 1⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
        have hne2 : bw ≠ ⟨.bkzStep, u' + 1⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
        have hne3 : bw.kind ≠ .bkzScalarTmp := by rcases hk with h | h | h <;> simp [h]
        exact (hwOth4 bw hne1 hne2 hne3).trans (hfr2.words_gt bw hk (by omega))
      -- Exact weighted Chernoff–Gaussian cycle accounting:
      have hphi_new_ge1 : 1 ≤ chernoffPhi sState pos stop ctx.stopLe ch.c newP :=
        chernoffPhi_ge_one sState pos stop ctx.stopLe hcR hR0_pos (hzChild_suf ▸ hzChild_le)
      have hphi_step : chernoffPhi sState pos stop ctx.stopLe ch.c newP ≤
          chernoffPhi sState pos stop ctx.stopLe ch.c pPrev * zzExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) D C m :=
        chernoffPhi_step_le ctx hcR uFin pPrev (zzVal z0 s0v m) C
      have hbs_ov : ((bs1 + bs3 + bs4 : Nat) : ℝ) ≤ (enumZigAccCycles cfg pos stop (u' + 1) : ℝ) := by
        have : bs1 + bs3 + bs4 ≤ enumZigAccCycles cfg pos stop (u' + 1) := by unfold enumZigAccCycles; omega
        exact_mod_cast this
      have hbc_ov : ((bc1 + bs3 + bc4 : Nat) : ℝ) ≤ (enumZigAccCycles cfg pos stop (u' + 1) : ℝ) := by
        have : bc1 + bs3 + bc4 ≤ enumZigAccCycles cfg pos stop (u' + 1) := by unfold enumZigAccCycles; omega
        exact_mod_cast this
      rw [hzChild_suf] at hbs2 hbc2
      have hheadS : ((bs1 + bs2 + bs3 + bs4 : Nat) : ℝ) ≤
          ((enumZigAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
            zzExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) D C m * chernoffPhi sState pos stop ctx.stopLe ch.c pPrev := by
        have h1 : ((bs1 + bs2 + bs3 + bs4 : Nat) : ℝ) = ((bs1 + bs3 + bs4 : Nat) : ℝ) + (bs2 : ℝ) := by
          push_cast; ring
        have h2 : ((bs1 + bs3 + bs4 : Nat) : ℝ) ≤ (enumZigAccCycles cfg pos stop (u' + 1) : ℝ) *
            chernoffPhi sState pos stop ctx.stopLe ch.c newP := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (enumZigAccCycles cfg pos stop (u' + 1))]
        have h3 : ((bs1 + bs2 + bs3 + bs4 : Nat) : ℝ) ≤
            ((enumZigAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
              chernoffPhi sState pos stop ctx.stopLe ch.c newP := by linarith
        have h4 : 0 ≤ (enumZigAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u' :=
          add_nonneg (Nat.cast_nonneg _) hTH_nn
        have h5 := mul_le_mul_of_nonneg_left hphi_step h4
        linarith
      have hheadC : ((bc1 + bc2 + bs3 + bc4 : Nat) : ℝ) ≤
          ((enumZigAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
            zzExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) D C m * chernoffPhi sState pos stop ctx.stopLe ch.c pPrev := by
        have h1 : ((bc1 + bc2 + bs3 + bc4 : Nat) : ℝ) = ((bc1 + bs3 + bc4 : Nat) : ℝ) + (bc2 : ℝ) := by
          push_cast; ring
        have h2 : ((bc1 + bs3 + bc4 : Nat) : ℝ) ≤ (enumZigAccCycles cfg pos stop (u' + 1) : ℝ) *
            chernoffPhi sState pos stop ctx.stopLe ch.c newP := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (enumZigAccCycles cfg pos stop (u' + 1))]
        have h3 : ((bc1 + bc2 + bs3 + bc4 : Nat) : ℝ) ≤
            ((enumZigAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
              chernoffPhi sState pos stop ctx.stopLe ch.c newP := by linarith
        have h4 : 0 ≤ (enumZigAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u' :=
          add_nonneg (Nat.cast_nonneg _) hTH_nn
        have h5 := mul_le_mul_of_nonneg_left hphi_step h4
        linarith
      have hIco_split : ∑ j ∈ Finset.Ico m (levelBranchBound (50 / 37) (u' + 1)),
            zzExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) D C j =
          zzExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) D C m +
            ∑ j ∈ Finset.Ico (m + 1) (levelBranchBound (50 / 37) (u' + 1)),
              zzExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) D C j := by
        rw [← Finset.sum_eq_sum_Ico_succ_bot (by omega : m < levelBranchBound (50 / 37) (u' + 1))]
      refine ⟨s5, _, _, inc5, live5, cells5, words5,
        (((hcps1.trans hcps2).trans hcps3).trans hcps4).trans hcps5,
        by have htot : ((bs1 + bs2 + bs3 + bs4 + bs5 : Nat) : ℝ) =
             ((bs1 + bs2 + bs3 + bs4 : Nat) : ℝ) + (bs5 : ℝ) := by push_cast; ring
           dsimp only [pPrev, D, C, uFin] at hheadS hIco_split
           rw [htot, hIco_split]; linarith,
        by have htot : ((bc1 + bc2 + bs3 + bc4 + bc5 : Nat) : ℝ) =
             ((bc1 + bc2 + bs3 + bc4 : Nat) : ℝ) + (bc5 : ℝ) := by push_cast; ring
           dsimp only [pPrev, D, C, uFin] at hheadC hIco_split
           rw [htot, hIco_split]; linarith,
        hpc5, hinv5, hfr_04.trans hfr5,
        fun bc h => hlm5 _ (hlm4 _ (hlm2 _ (hlm1 _ h))), hsl_04.trans hsl5,
        h30_5.trans (h30_4.trans (h30_3.trans (h30_2.trans h30_1))), hnorm5.trans hnorm2, ?_⟩
      intro w hw_gt ⟨j, hj_ge, hj_eq⟩
      by_cases hjm : j = m
      · subst hjm
        have hagree : ∀ t : Fin s, u' < t.val → w t = zChild t := by
          intro t ht
          by_cases htu : t = uFin
          · subst htu; simp only [zChild, Function.update_self]; exact hj_eq
          · have hgt : u' + 1 < t.val := by have : t.val ≠ u' + 1 := fun h => htu (Fin.ext h); omega
            simp only [zChild, Function.update, htu, ↓reduceIte]; exact hw_gt t hgt
        exact hnorm5.trans (hopt2 w hagree)
      · exact hopt5 w hw_gt ⟨j, by omega, hj_eq⟩

/-- Exact execution and optimality of a zigzag subtree rooted at `IDX_ENUM_ENTER` (level `u < topNz < s`). -/
theorem zigzagSubtree_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState) (ch : ChernoffProfile (stop - pos) (blockGsRatio sState pos stop ctx.stopLe))
    (hβ64 : cfg.beta ≤ 64) (u : Nat) :
    ZigzagSubtreeSpec ctx ch u := by
  let s := stop - pos
  have hcR : (0 : ℝ) < ch.c := ch.hc_pos
  have hR0_pos : 0 < rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) :=
    rvClearedNorm_pos_of_ne_zero sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe
      (blockUnit0_ne_zero (by have := ctx.s_ge_two; omega))
  induction u with
  | zero =>
    intro hus topNz hu_top htop_s z hz_nz inc live cells words s0 hpc inv
    let uFin : Fin s := ⟨0, hus⟩
    let D := blockD1 sState pos stop ctx.stopLe uFin
    let C := blockTailSum sState pos stop ctx.stopLe z uFin
    let z0 := z0_rv D C
    let s0v := s0_rv D C
    have hs_le64 : s ≤ 64 := le_trans ctx.sLe hβ64
    have hD_pos : 0 < D := blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
    have hs0_cases : s0v = 1 ∨ s0v = -1 := s0_rv_cases D C
    have hC_bound : 2 * |C| ≤ 64 * (2 : Int) ^ 51 * D := by
      have h := partialTailSum_abs_bound ctx hβ64 z uFin s (inv.z_gt_51 hβ64)
      rw [partialTailSum_top] at h; exact h
    have hz0_57 : |z0| ≤ (2 : Int) ^ 57 := (z0_rv_abs_le_pow57 hD_pos hC_bound).le
    -- `blk06_zigzag → blk07 → blk08 → blk09`
    obtain ⟨s1, hcps1, hpc1, hm1, h29_1, h30_1⟩ :=
      blk06_enumEnter_zigzag_at ctx (by omega) (by omega) s0 hpc inv.reg29 inv.slotTop inv.slotS
    obtain ⟨s2, bs2, bc2, live2, cells2, words2, hcps2, hbs2, hbc2, hpc2, hreal2, hlm2, hLiveC2, hbnw2, hValC2,
        hbkz2, hMode2, hwOth2, hsl2, htop2, h29_2, h30_2⟩ :=
      blk07_enumEnterZigzag_at ctx hβ64 hus z (inv.z_gt_51 hβ64) inv.valZ_gt inv.nat s1 hpc1 (h29_1.trans inv.reg29)
        ((congrFun hm1 _).trans inv.slotPos) ((congrFun hm1 _).trans inv.slotS) ((congrFun hm1 _).trans inv.slotU)
        (inv.realizes.of_mem_eq hm1)
    have hnat2 := inv.nat.of_nonWideEq hbnw2
    obtain ⟨s3, bs3, bc3, live3, cells3, words3, hcps3, hbs3, hbc3, hpc3, hreal3, hlm3, hbnw3, hW1_3,
        hbkz3, hZ3, hSt3, hwOth3, hsl3, h29_3, h30_3⟩ :=
      blk08_enumCenter_at ctx hus C hC_bound hnat2 hLiveC2 hValC2 s2 hpc2 (h29_2.trans (h29_1.trans inv.reg29))
        ((hsl2 SLOT_POS (by unfold SLOT_POS; omega)).trans ((congrFun hm1 _).trans inv.slotPos))
        ((hsl2 SLOT_U (by unfold SLOT_U; omega)).trans ((congrFun hm1 _).trans inv.slotU)) hreal2
    have hN_nat : (D * z0 + C).natAbs < 2 ^ (32 * (detLimbAt cfg.maxDim (pos + 0 + 1) + 2)) :=
      numer_natAbs_lt_limb ctx hus (by linarith [show (2 : Int) ^ 57 ≤ (2 : Int) ^ 58 by norm_num]) hC_bound
    let pPrev := rvSuffixNorm sState pos stop ctx.stopLe 1 z
    let newP := pPrev + rvWeight sState pos stop ctx.stopLe uFin * (D * z0 + C) ^ 2
    have hValW3 : cells3 (.bkz ⟨.bkzW, 0⟩) = rvWeight sState pos stop ctx.stopLe uFin :=
      (hbkz3 _ (by intro h; cases h)).trans ((hbkz2 _ (by intro h; cases h) (by intro h; cases h)).trans (inv.valW uFin))
    have hValP3 : cells3 (.bkz ⟨.bkzPartial, 1⟩) = pPrev :=
      (hbkz3 _ (by intro h; cases h)).trans ((hbkz2 _ (by intro h; cases h) (by intro h; cases h)).trans inv.valP)
    have hValBud3 : cells3 (.bkz ⟨.bkzBudget, 0⟩) = inc.budget :=
      (hbkz3 _ (by intro h; cases h)).trans ((hbkz2 _ (by intro h; cases h) (by intro h; cases h)).trans inv.valBud)
    have hU3 : s3.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 0 :=
      (hsl3 SLOT_U (by unfold SLOT_U; omega)).trans ((hsl2 SLOT_U (by unfold SLOT_U; omega)).trans ((congrFun hm1 _).trans inv.slotU))
    have hTop3 : s3.getMem (slotAddress heap SLOT_TOP_NZ) = BitVec.ofNat 64 topNz :=
      (hsl3 SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega)).trans (htop2.trans ((congrFun hm1 _).trans inv.slotTop))
    obtain ⟨s4, bs4, bc4, live4, cells4, hcps4, hbs4, hbc4, hreal4, hlm4, hbnw4, hsl4, htop4, h29_4, h30_4, hbr4⟩ :=
      blk09_enumTestN_at ctx hus (D * z0 + C) pPrev inc.budget
        hN_nat (rvSuffixNorm_nonneg sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe 1 z)
        inv.p_lt_pow (inc.budget_nonneg ctx) (inc.budget_lt_pow ctx)
        (hlm3 _ (hlm2 _ (inv.liveW 0 hus))) (hlm3 _ (hlm2 _ inv.liveP)) (hlm3 _ (hlm2 _ inv.liveBud))
        hW1_3 hValW3 hValP3 hValBud3 s3 hpc3 (h29_3.trans (h29_2.trans (h29_1.trans inv.reg29))) hU3 hreal3
    have hsl_04 : SlotsBelowEq heap 53 s0 s4 :=
      (((SlotsBelowEq.of_mem_eq hm1).trans (hsl2.mono (by omega))).trans (hsl3.mono (by omega))).trans (hsl4.mono (by omega))
    have hS4 : s4.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s :=
      (hsl_04 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS
    have hPos4 : s4.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos :=
      (hsl_04 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos
    have hFound4 : s4.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 (if inc.found then 1 else 0) :=
      (hsl4 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans
        ((hsl3 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans
          ((hsl2 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((congrFun hm1 _).trans inv.slotFound)))
    have hnat4 := (hnat2.of_nonWideEq hbnw3).of_nonWideEq hbnw4
    -- Helper: `newP ≤ rvClearedNorm w` for EVERY `w` agreeing with `z` on `t > 0`
    have hnewP_min : ∀ w : Fin s → Int, (∀ t : Fin s, 0 < t.val → w t = z t) →
        newP ≤ rvClearedNorm sState pos stop ctx.stopLe w := by
      intro w hw_gt
      obtain ⟨j, hj_eq⟩ := zzVal_surjective z0 hs0_cases (w uFin)
      have hsq := zzVal_sq_mono hD_pos C (Nat.zero_le j)
      rw [zzVal_zero] at hsq
      have hnum : blockNumer sState pos stop ctx.stopLe w uFin = D * zzVal z0 s0v j + C := by
        unfold blockNumer; rw [← hj_eq, blockTailSum_congr_suffix sState pos stop ctx.stopLe uFin (fun t ht => hw_gt t ht)]
      have hw_pos := rvWeight_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
      have hterm := mul_le_mul_of_nonneg_left hsq hw_pos.le
      rw [← hnum] at hterm
      have hpPrev_eq : rvSuffixNorm sState pos stop ctx.stopLe 1 w = pPrev :=
        rvSuffixNorm_congr sState pos stop ctx.stopLe 1 (fun t ht => hw_gt t (by omega))
      rw [← rvSuffixNorm_zero, rvSuffixNorm_step sState pos stop ctx.stopLe 0 hus w, hpPrev_eq]
      dsimp only [newP]; linarith
    have hw_03_gt : ∀ bw : BkzWord, (bw.kind = .bkzZ ∨ bw.kind = .bkzMode ∨ bw.kind = .bkzStep) → 0 < bw.index →
        words3 bw = words bw := by
      intro bw hk hi
      have h1 : bw ≠ ⟨.bkzZ, 0⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
      have h2 : bw ≠ ⟨.bkzStep, 0⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
      have h3 : bw ≠ ⟨.bkzMode, 0⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
      have h4 : bw.kind ≠ .bkzScalarTmp := by rcases hk with h | h | h <;> simp [h]
      exact (hwOth3 bw h1 h2 h4).trans (hwOth2 bw h3 h4)
    have hper_03 : PersistEq words words3 :=
      fun j hj => (hwOth3 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans
        (hwOth2 _ (by intro h; cases h) (by intro h; cases h))
    by_cases hprune : inc.budget < newP
    · -- Pruned at `u = 0`: `blk11 → BACKTRACK`
      have hprune' : inc.budget < pPrev + rvWeight sState pos stop ctx.stopLe ⟨0, hus⟩ * (D * z0 + C) ^ 2 := hprune
      rw [ite_eq_left hprune'] at hbr4
      obtain ⟨hpc4, hU4, hbkz4⟩ := hbr4
      obtain ⟨s5, bs5, hcps5, hbs5, hpc5, hreal5, htop5, hsl5, h29_5, h30_5⟩ :=
        blk11_enumPrune_at ctx (by omega) (by omega) s4 hpc4 (h29_4.trans (h29_3.trans (h29_2.trans (h29_1.trans inv.reg29))))
          hS4 hU4 (htop4.trans hTop3) hreal4
      have htop_eq : s5.getMem (slotAddress heap SLOT_TOP_NZ) = BitVec.ofNat 64 topNz := by
        rw [htop5, show (if 0 = topNz then stop - pos else topNz) = topNz by simp [Nat.ne_of_lt hu_top]]
      have hbkz_all : ∀ bc : BkzCell, bc ≠ ⟨.bkzC, 0⟩ → bc ≠ ⟨.bkzSmall, 0⟩ → cells4 (.bkz bc) = cells (.bkz bc) :=
        fun bc h1 h2 => (hbkz4 bc).trans ((hbkz3 bc h2).trans (hbkz2 bc h1 h2))
      have hinv5 : EnumCommonInv ctx 0 topNz z inc live4 cells4 words3 s5 :=
        ⟨hreal5, hnat4, fun v hv => hlm4 _ (hlm3 _ (hlm2 _ (inv.liveW v hv))),
          hlm4 _ (hlm3 _ (hlm2 _ inv.liveBud)), hlm4 _ (hlm3 _ (hlm2 _ inv.liveP)),
          fun v => (hbkz_all _ (by intro h; cases h) (by intro h; cases h)).trans (inv.valW v),
          (hbkz_all _ (by intro h; cases h) (by intro h; cases h)).trans inv.valBud,
          (hbkz_all _ (by intro h; cases h) (by intro h; cases h)).trans inv.valP, inv.pLeInit,
          fun v => (hwOth3 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans
            ((hwOth2 _ (by intro h; cases h) (by intro h; cases h)).trans (inv.valBestZ v)),
          fun t ht => (hw_03_gt ⟨.bkzZ, t.val⟩ (Or.inl rfl) ht).trans (inv.valZ_gt t ht),
          (hsl5 SLOT_POS (by unfold SLOT_POS; omega)).trans hPos4,
          (hsl5 SLOT_S (by unfold SLOT_S; omega)).trans hS4,
          (hsl5 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans hFound4,
          (hsl5 SLOT_U (by unfold SLOT_U; omega)).trans hU4, htop_eq,
          h29_5.trans (h29_4.trans (h29_3.trans (h29_2.trans (h29_1.trans inv.reg29))))⟩
      have hphi_ge1 : 1 ≤ chernoffPhi sState pos stop ctx.stopLe ch.c pPrev :=
        chernoffPhi_ge_one sState pos stop ctx.stopLe hcR hR0_pos inv.pLeInit
      have hTH0 : chernoffTHR cfg pos stop ch.fZ 0 = (enumLeaf0Cycles cfg pos stop : ℝ) := by
        simp [chernoffTHR]
      have hbs_r : ((4 + bs2 + bs3 + bs4 + bs5 : Nat) : ℝ) ≤ (enumLeaf0Cycles cfg pos stop : ℝ) := by
        have : 4 + bs2 + bs3 + bs4 + bs5 ≤ enumLeaf0Cycles cfg pos stop := by
          unfold enumLeaf0Cycles; simp only [Nat.add_zero] at hbs2 hbs3 hbs4; omega
        exact_mod_cast this
      have hbc_r : ((4 + bc2 + bc3 + bc4 + bs5 : Nat) : ℝ) ≤ (enumLeaf0Cycles cfg pos stop : ℝ) := by
        have : 4 + bc2 + bc3 + bc4 + bs5 ≤ enumLeaf0Cycles cfg pos stop := by
          unfold enumLeaf0Cycles; simp only [Nat.add_zero] at hbc2 hbc3 hbc4; omega
        exact_mod_cast this
      have hL0_nn : (0 : ℝ) ≤ (enumLeaf0Cycles cfg pos stop : ℝ) := Nat.cast_nonneg _
      refine ⟨s5, _, _, inc, live4, cells4, words3,
        (((hcps1.trans hcps2).trans hcps3).trans hcps4).trans hcps5,
        by rw [hTH0]; nlinarith,
        by rw [hTH0]; nlinarith,
        hpc5, hinv5,
        ⟨(hbnw2.trans hbnw3).trans hbnw4,
          fun _ _ => hbkz_all _ (by intro h; cases h) (by intro h; cases h),
          fun v hv => hbkz_all _ (by intro h; injection h; omega) (by intro h; cases h),
          fun _ _ => hbkz_all _ (by intro h; cases h) (by intro h; cases h),
          hper_03, hw_03_gt⟩,
        fun bc h => hlm4 _ (hlm3 _ (hlm2 _ h)),
        hsl_04.trans (hsl5.mono (by omega)),
        h30_5.trans (h30_4.trans (h30_3.trans (h30_2.trans h30_1))), le_rfl, ?_⟩
      intro w hw_gt
      have hmin := hnewP_min w hw_gt
      unfold EnumIncumbent.budget at hprune; linarith
    · -- Improved at `u = 0`: `blk10 → BACKTRACK`
      have hprune' : ¬ (inc.budget < pPrev + rvWeight sState pos stop ctx.stopLe ⟨0, hus⟩ * (D * z0 + C) ^ 2) := hprune
      rw [ite_eq_right hprune', ite_eq_left rfl] at hbr4
      obtain ⟨hpc4, hU4, hW2_4, hbkz4⟩ := hbr4
      let zNew : Fin s → Int := Function.update z uFin z0
      have hzNew_ne : zNew ≠ 0 := by
        obtain ⟨t, ht, htz⟩ := hz_nz
        intro h0
        have hne : t ≠ uFin := by intro h; rw [h] at ht; dsimp [uFin] at ht; omega
        have ht0 := congrFun h0 t
        simp [zNew, Function.update, hne] at ht0
        exact htz ht0
      have hnewP_eq : rvClearedNorm sState pos stop ctx.stopLe zNew = newP := by
        rw [← rvSuffixNorm_zero, rvSuffixNorm_step sState pos stop ctx.stopLe 0 hus zNew]
        have hp_eq : rvSuffixNorm sState pos stop ctx.stopLe 1 zNew = pPrev :=
          rvSuffixNorm_congr sState pos stop ctx.stopLe 1 fun t ht => by
            have hne : t ≠ uFin := by intro h; rw [h] at ht; dsimp [uFin] at ht; omega
            simp [zNew, Function.update, hne]
        rw [hp_eq, blockNumer_update_self]
      have hnewP_pos : 0 < newP := by
        rw [← hnewP_eq]; exact rvClearedNorm_pos_of_ne_zero sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe hzNew_ne
      have hnewP_lt : newP < (2 : Int) ^ (32 * blockLimbAt cfg pos stop) := by
        have hbud := inc.budget_lt_pow ctx
        have hle : newP ≤ inc.budget := by omega
        linarith
      obtain ⟨s5, bs5, bc5, words5, hcps5, hbs5, hbc5, hpc5, hreal5, hBest5, hwOth5, hFound5, hU5, hTop5, hsl5, h29_5, h30_5⟩ :=
        blk10_enumNewBest_at ctx newP hnewP_pos hnewP_lt hnat4 hW2_4 s4 hpc4
          (h29_4.trans (h29_3.trans (h29_2.trans (h29_1.trans inv.reg29)))) hS4 hreal4
      let incNew : EnumIncumbent sState pos stop ctx.stopLe := inc.improve zNew hzNew_ne (by rw [hnewP_eq]; omega)
      have hbkz_all : ∀ bc : BkzCell, bc ≠ ⟨.bkzC, 0⟩ → bc ≠ ⟨.bkzSmall, 0⟩ → cells4 (.bkz bc) = cells (.bkz bc) :=
        fun bc h1 h2 => (hbkz4 bc).trans ((hbkz3 bc h2).trans (hbkz2 bc h1 h2))
      let cells5 := updateMap cells4 (.bkz ⟨.bkzBudget, 0⟩) (newP - 1)
      have hinv5 : EnumCommonInv ctx 0 topNz z incNew (addLive live4 (.bkz ⟨.bkzBudget, 0⟩)) cells5 words5 s5 := by
        refine ⟨hreal5, hnat4.of_nonWideEq BaseNonWideEq.update_bkz,
          fun v hv => Or.inl (hlm4 _ (hlm3 _ (hlm2 _ (inv.liveW v hv)))), Or.inr rfl,
          Or.inl (hlm4 _ (hlm3 _ (hlm2 _ inv.liveP))),
          fun v => by
            have hne : AnyCell.bkz ⟨.bkzW, v.val⟩ ≠ AnyCell.bkz ⟨.bkzBudget, 0⟩ := by intro h; cases h
            simp only [cells5, updateMap, hne, ↓reduceIte]
            exact (hbkz_all _ (by intro h; cases h) (by intro h; cases h)).trans (inv.valW v),
          by simp only [cells5, updateMap, ↓reduceIte]; unfold EnumIncumbent.budget EnumIncumbent.norm incNew EnumIncumbent.improve; rw [hnewP_eq],
          by
            have hne : AnyCell.bkz ⟨.bkzPartial, 1⟩ ≠ AnyCell.bkz ⟨.bkzBudget, 0⟩ := by intro h; cases h
            simp only [cells5, updateMap, hne, ↓reduceIte]
            exact (hbkz_all _ (by intro h; cases h) (by intro h; cases h)).trans inv.valP,
          inv.pLeInit, ?_,
          fun t ht => (hwOth5 _ (by intro h; cases h)).trans ((hw_03_gt ⟨.bkzZ, t.val⟩ (Or.inl rfl) ht).trans (inv.valZ_gt t ht)),
          (hsl5 SLOT_POS (by unfold SLOT_POS; omega)).trans hPos4,
          (hsl5 SLOT_S (by unfold SLOT_S; omega)).trans hS4, hFound5,
          hU5.trans hU4, hTop5.trans (htop4.trans hTop3),
          h29_5.trans (h29_4.trans (h29_3.trans (h29_2.trans (h29_1.trans inv.reg29))))⟩
        intro v
        rw [hBest5 v.val v.isLt]
        by_cases hv0 : v = uFin
        · subst hv0; simp only [incNew, EnumIncumbent.improve, zNew, Function.update_self]; exact hZ3
        · have hgt : 0 < v.val := by have : v.val ≠ 0 := fun h => hv0 (Fin.ext h); omega
          simp only [incNew, EnumIncumbent.improve, zNew, Function.update, hv0, ↓reduceIte]
          exact (hw_03_gt ⟨.bkzZ, v.val⟩ (Or.inl rfl) hgt).trans (inv.valZ_gt v hgt)
      have hphi_ge1 : 1 ≤ chernoffPhi sState pos stop ctx.stopLe ch.c pPrev :=
        chernoffPhi_ge_one sState pos stop ctx.stopLe hcR hR0_pos inv.pLeInit
      have hTH0 : chernoffTHR cfg pos stop ch.fZ 0 = (enumLeaf0Cycles cfg pos stop : ℝ) := by
        simp [chernoffTHR]
      have hbs_r : ((4 + bs2 + bs3 + bs4 + bs5 : Nat) : ℝ) ≤ (enumLeaf0Cycles cfg pos stop : ℝ) := by
        have : 4 + bs2 + bs3 + bs4 + bs5 ≤ enumLeaf0Cycles cfg pos stop := by
          unfold enumLeaf0Cycles; simp only [Nat.add_zero] at hbs2 hbs3 hbs4; omega
        exact_mod_cast this
      have hbc_r : ((4 + bc2 + bc3 + bc4 + bc5 : Nat) : ℝ) ≤ (enumLeaf0Cycles cfg pos stop : ℝ) := by
        have : 4 + bc2 + bc3 + bc4 + bc5 ≤ enumLeaf0Cycles cfg pos stop := by
          unfold enumLeaf0Cycles; simp only [Nat.add_zero] at hbc2 hbc3 hbc4; omega
        exact_mod_cast this
      have hL0_nn : (0 : ℝ) ≤ (enumLeaf0Cycles cfg pos stop : ℝ) := Nat.cast_nonneg _
      refine ⟨s5, _, _, incNew, addLive live4 (.bkz ⟨.bkzBudget, 0⟩), cells5, words5,
        (((hcps1.trans hcps2).trans hcps3).trans hcps4).trans hcps5,
        by rw [hTH0]; nlinarith,
        by rw [hTH0]; nlinarith,
        hpc5, hinv5,
        ⟨((hbnw2.trans hbnw3).trans hbnw4).trans BaseNonWideEq.update_bkz,
          fun v _ => by
            have hne : AnyCell.bkz ⟨.bkzW, v⟩ ≠ AnyCell.bkz ⟨.bkzBudget, 0⟩ := by intro h; cases h
            simp only [cells5, updateMap, hne, ↓reduceIte]
            exact hbkz_all _ (by intro h; cases h) (by intro h; cases h),
          fun v hv => by
            have hne : AnyCell.bkz ⟨.bkzC, v⟩ ≠ AnyCell.bkz ⟨.bkzBudget, 0⟩ := by intro h; cases h
            simp only [cells5, updateMap, hne, ↓reduceIte]
            exact hbkz_all _ (by intro h; injection h; omega) (by intro h; cases h),
          fun v _ => by
            have hne : AnyCell.bkz ⟨.bkzPartial, v⟩ ≠ AnyCell.bkz ⟨.bkzBudget, 0⟩ := by intro h; cases h
            simp only [cells5, updateMap, hne, ↓reduceIte]
            exact hbkz_all _ (by intro h; cases h) (by intro h; cases h),
          hper_03.trans (fun j hj => hwOth5 _ (by intro h; cases h)),
          fun bw hk hi => (hwOth5 bw (by rcases hk with h | h | h <;> simp [h])).trans (hw_03_gt bw hk hi)⟩,
        fun bc h => Or.inl (hlm4 _ (hlm3 _ (hlm2 _ h))), hsl_04.trans hsl5,
        h30_5.trans (h30_4.trans (h30_3.trans (h30_2.trans h30_1))),
        by unfold EnumIncumbent.budget at hprune; unfold EnumIncumbent.norm at hprune ⊢; dsimp only [incNew, EnumIncumbent.improve]; rw [hnewP_eq]; omega,
        fun w hw_gt => by unfold EnumIncumbent.norm incNew EnumIncumbent.improve; rw [hnewP_eq]; exact hnewP_min w hw_gt⟩
  | succ u' ih =>
    intro hu1s topNz hu_top htop_s z hz_nz inc live cells words s0 hpc inv
    let uFin : Fin s := ⟨u' + 1, hu1s⟩
    let D := blockD1 sState pos stop ctx.stopLe uFin
    let C := blockTailSum sState pos stop ctx.stopLe z uFin
    let z0 := z0_rv D C
    let s0v := s0_rv D C
    let B := levelBranchBound (50 / 37) (u' + 1)
    let M := maxEnumNodes (50 / 37) (u' + 1)
    have hD_pos : 0 < D := blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
    have hs0_cases : s0v = 1 ∨ s0v = -1 := s0_rv_cases D C
    have hC_bound : 2 * |C| ≤ 64 * (2 : Int) ^ 51 * D := by
      have h := partialTailSum_abs_bound ctx hβ64 z uFin s (inv.z_gt_51 hβ64)
      rw [partialTailSum_top] at h; exact h
    -- `blk06_zigzag → blk07 → blk08`
    obtain ⟨s1, hcps1, hpc1, hm1, h29_1, h30_1⟩ :=
      blk06_enumEnter_zigzag_at ctx (by omega) (by have := ctx.sLe; omega) s0 hpc inv.reg29 inv.slotTop inv.slotS
    obtain ⟨s2, bs2, bc2, live2, cells2, words2, hcps2, hbs2, hbc2, hpc2, hreal2, hlm2, hLiveC2, hbnw2, hValC2,
        hbkz2, hMode2, hwOth2, hsl2, htop2, h29_2, h30_2⟩ :=
      blk07_enumEnterZigzag_at ctx hβ64 hu1s z (inv.z_gt_51 hβ64) inv.valZ_gt inv.nat s1 hpc1 (h29_1.trans inv.reg29)
        ((congrFun hm1 _).trans inv.slotPos) ((congrFun hm1 _).trans inv.slotS) ((congrFun hm1 _).trans inv.slotU)
        (inv.realizes.of_mem_eq hm1)
    have hnat2 := inv.nat.of_nonWideEq hbnw2
    obtain ⟨s3, bs3, bc3, live3, cells3, words3, hcps3, hbs3, hbc3, hpc3, hreal3, hlm3, hbnw3, hW1_3,
        hbkz3, hZ3, hSt3, hwOth3, hsl3, h29_3, h30_3⟩ :=
      blk08_enumCenter_at ctx hu1s C hC_bound hnat2 hLiveC2 hValC2 s2 hpc2 (h29_2.trans (h29_1.trans inv.reg29))
        ((hsl2 SLOT_POS (by unfold SLOT_POS; omega)).trans ((congrFun hm1 _).trans inv.slotPos))
        ((hsl2 SLOT_U (by unfold SLOT_U; omega)).trans ((congrFun hm1 _).trans inv.slotU)) hreal2
    have hsl_03 : SlotsBelowEq heap 53 s0 s3 :=
      ((SlotsBelowEq.of_mem_eq hm1).trans (hsl2.mono (by omega))).trans (hsl3.mono (by omega))
    have hw_03_gt : ∀ bw : BkzWord, (bw.kind = .bkzZ ∨ bw.kind = .bkzMode ∨ bw.kind = .bkzStep) → u' + 1 < bw.index →
        words3 bw = words bw := by
      intro bw hk hi
      have h1 : bw ≠ ⟨.bkzZ, u' + 1⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
      have h2 : bw ≠ ⟨.bkzStep, u' + 1⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
      have h3 : bw ≠ ⟨.bkzMode, u' + 1⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
      have h4 : bw.kind ≠ .bkzScalarTmp := by rcases hk with h | h | h <;> simp [h]
      exact (hwOth3 bw h1 h2 h4).trans (hwOth2 bw h3 h4)
    have hinv3 : EnumCommonInv ctx (u' + 1) topNz z inc live3 cells3 words3 s3 :=
      ⟨hreal3, hnat2.of_nonWideEq hbnw3,
        fun v hv => hlm3 _ (hlm2 _ (inv.liveW v hv)), hlm3 _ (hlm2 _ inv.liveBud), hlm3 _ (hlm2 _ inv.liveP),
        fun v => (hbkz3 _ (by intro h; cases h)).trans ((hbkz2 _ (by intro h; cases h) (by intro h; cases h)).trans (inv.valW v)),
        (hbkz3 _ (by intro h; cases h)).trans ((hbkz2 _ (by intro h; cases h) (by intro h; cases h)).trans inv.valBud),
        (hbkz3 _ (by intro h; cases h)).trans ((hbkz2 _ (by intro h; cases h) (by intro h; cases h)).trans inv.valP),
        inv.pLeInit,
        fun v => (hwOth3 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans
          ((hwOth2 _ (by intro h; cases h) (by intro h; cases h)).trans (inv.valBestZ v)),
        fun t ht => (hw_03_gt ⟨.bkzZ, t.val⟩ (Or.inl rfl) ht).trans (inv.valZ_gt t ht),
        (hsl_03 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
        (hsl_03 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
        (hsl3 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((hsl2 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((congrFun hm1 _).trans inv.slotFound)),
        (hsl3 SLOT_U (by unfold SLOT_U; omega)).trans ((hsl2 SLOT_U (by unfold SLOT_U; omega)).trans ((congrFun hm1 _).trans inv.slotU)),
        (hsl3 SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega)).trans (htop2.trans ((congrFun hm1 _).trans inv.slotTop)),
        h29_3.trans (h29_2.trans (h29_1.trans inv.reg29))⟩
    -- Enter `zigzagLoop_at` with `m := 0`, `fuel := B`
    obtain ⟨s4, bs4, bc4, inc4, live4, cells4, words4, hcps4, hbs4, hbc4, hpc4, hinv4, hfr4, hlm4, hsl4, h30_4, hnorm4, hopt4⟩ :=
      zigzagLoop_at ctx ch hβ64 hu1s topNz hu_top htop_s z hz_nz ih B 0 (Nat.zero_add B) inc live3 cells3 words3 s3 hpc3 hinv3
        (hlm3 _ hLiveC2) ((hbkz3 _ (by intro h; cases h)).trans hValC2)
        ((hwOth3 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans hMode2)
        (by rw [hZ3, zzVal_zero]) (by rw [hSt3, zzStep_zero]) (by rw [hW1_3, zzVal_zero])
    have hfr_03 : EnumFrame s (u' + 1) cells cells3 words words3 :=
      ⟨hbnw2.trans hbnw3,
        fun _ _ => (hbkz3 _ (by intro h; cases h)).trans (hbkz2 _ (by intro h; cases h) (by intro h; cases h)),
        fun v hv => (hbkz3 _ (by intro h; cases h)).trans (hbkz2 _ (by intro h; injection h; omega) (by intro h; cases h)),
        fun _ _ => (hbkz3 _ (by intro h; cases h)).trans (hbkz2 _ (by intro h; cases h) (by intro h; cases h)),
        fun j hj => (hwOth3 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans
          (hwOth2 _ (by intro h; cases h) (by intro h; cases h)),
        hw_03_gt⟩
    -- Exact weighted Chernoff–Gaussian recurrence step:
    have hphi_ge1 : 1 ≤ chernoffPhi sState pos stop ctx.stopLe ch.c
        (rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) z) :=
      chernoffPhi_ge_one sState pos stop ctx.stopLe hcR hR0_pos inv.pLeInit
    have hphi_nn : 0 ≤ chernoffPhi sState pos stop ctx.stopLe ch.c
        (rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) z) := by linarith
    have hgauss : ∑ j ∈ Finset.Ico 0 B, zzExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) D C j ≤ ch.fZ (u' + 1) :=
      zigzag_gauss_sum_le ch hu1s (blockGsRatio_pos sState ctx.boundary.valid ctx.boundary.independent pos stop (by have := ctx.s_ge_two; omega) ctx.stopLe (u' + 1) hu1s) B z0 s0v hs0_cases ((C : ℝ) / (D : ℝ))
    have hTH_nn : (0 : ℝ) ≤ chernoffTHR cfg pos stop ch.fZ u' :=
      chernoffTHR_nonneg cfg pos stop ch.fZ ch.hfZ_nn u'
    have hTH_rec : chernoffTHR cfg pos stop ch.fZ (u' + 1) =
        (enumZigPreCycles cfg pos stop (u' + 1) : ℝ) + (enumPruneCycles cfg pos stop (u' + 1) : ℝ) +
          ch.fZ (u' + 1) * ((enumZigAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') := by
      simp only [chernoffTHR]; push_cast; ring
    have hpreS : ((4 + bs2 + bs3 : Nat) : ℝ) ≤ (enumZigPreCycles cfg pos stop (u' + 1) : ℝ) := by
      have : 4 + bs2 + bs3 ≤ enumZigPreCycles cfg pos stop (u' + 1) := by unfold enumZigPreCycles; omega
      exact_mod_cast this
    have hpreC : ((4 + bc2 + bc3 : Nat) : ℝ) ≤ (enumZigPreCycles cfg pos stop (u' + 1) : ℝ) := by
      have : 4 + bc2 + bc3 ≤ enumZigPreCycles cfg pos stop (u' + 1) := by unfold enumZigPreCycles; omega
      exact_mod_cast this
    have hfac_le : ((enumPruneCycles cfg pos stop (u' + 1) : ℝ) +
        ((enumZigAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
        ∑ j ∈ Finset.Ico 0 B, zzExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) D C j) *
        chernoffPhi sState pos stop ctx.stopLe ch.c (rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) z) ≤
      ((enumPruneCycles cfg pos stop (u' + 1) : ℝ) +
        ((enumZigAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') * ch.fZ (u' + 1)) *
        chernoffPhi sState pos stop ctx.stopLe ch.c (rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) z) := by
      have h1 : ((enumZigAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
          ∑ j ∈ Finset.Ico 0 B, zzExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) D C j ≤
          ((enumZigAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') * ch.fZ (u' + 1) :=
        mul_le_mul_of_nonneg_left hgauss (add_nonneg (Nat.cast_nonneg _) hTH_nn)
      exact mul_le_mul_of_nonneg_right (by linarith) hphi_nn
    refine ⟨s4, _, _, inc4, live4, cells4, words4,
      ((hcps1.trans hcps2).trans hcps3).trans hcps4,
      by rw [hTH_rec]
         have hpre' : ((4 + bs2 + bs3 : Nat) : ℝ) ≤ (enumZigPreCycles cfg pos stop (u' + 1) : ℝ) *
           chernoffPhi sState pos stop ctx.stopLe ch.c (rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) z) := by
           nlinarith [Nat.cast_nonneg (α := ℝ) (enumZigPreCycles cfg pos stop (u' + 1))]
         have htot : ((4 + bs2 + bs3 + bs4 : Nat) : ℝ) = ((4 + bs2 + bs3 : Nat) : ℝ) + (bs4 : ℝ) := by push_cast; ring
         linarith,
      by rw [hTH_rec]
         have hpre' : ((4 + bc2 + bc3 : Nat) : ℝ) ≤ (enumZigPreCycles cfg pos stop (u' + 1) : ℝ) *
           chernoffPhi sState pos stop ctx.stopLe ch.c (rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) z) := by
           nlinarith [Nat.cast_nonneg (α := ℝ) (enumZigPreCycles cfg pos stop (u' + 1))]
         have htot : ((4 + bc2 + bc3 + bc4 : Nat) : ℝ) = ((4 + bc2 + bc3 : Nat) : ℝ) + (bc4 : ℝ) := by push_cast; ring
         linarith,
      hpc4, hinv4, hfr_03.trans hfr4,
      fun bc h => hlm4 _ (hlm3 _ (hlm2 _ h)), hsl_03.trans hsl4,
      h30_4.trans (h30_3.trans (h30_2.trans h30_1)), hnorm4, ?_⟩
    intro w hw_gt
    obtain ⟨j, hj⟩ := zzVal_surjective z0 hs0_cases (w uFin)
    exact hopt4 w hw_gt ⟨j, Nat.zero_le j, hj.symm⟩

/-- Positive-coordinate loop for the symmetry-broken top level `u' + 1`, proved by induction on
remaining fuel `fuel` where `kVal + fuel = levelBranchBound (50 / 37) (u' + 1)` and `1 ≤ kVal`. -/
private theorem symPosLoop_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u' : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (ch : ChernoffProfile (stop - pos) (blockGsRatio sState pos stop ctx.stopLe))
    (hβ64 : cfg.beta ≤ 64)
    (hu1s : u' + 1 < stop - pos) (fuel : Nat) :
    ∀ (kVal : Nat) (hk1 : 1 ≤ kVal) (hk_eq : kVal + fuel = levelBranchBound (50 / 37) (u' + 1))
      (inc : EnumIncumbent sState pos stop ctx.stopLe)
      (live : BkzCell → Prop) (cells : AnyCell → Int) (words : BkzWord → Word)
      (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_TEST_N)
      (inv : EnumCommonInv ctx (u' + 1) (u' + 1) (fun _ => 0) inc live cells words s0)
      (hMode : words ⟨.bkzMode, u' + 1⟩ = BitVec.ofNat 64 0)
      (hZcur : words ⟨.bkzZ, u' + 1⟩ = BitVec.ofInt 64 (kVal : Int))
      (hW1 : cells (.base ⟨.wide, 1⟩) = blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩ * (kVal : Int)),
      ∃ t bs bc inc' live' cells' words',
        Cps (bkzImage cfg) regions s0 t bs bc ∧
        (bs : ℝ) ≤ ((enumPruneCycles cfg pos stop (u' + 1) : ℝ) +
          ((enumSymAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
          ∑ k ∈ Finset.Ico kVal (levelBranchBound (50 / 37) (u' + 1)),
            posExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) k) *
          Real.exp ch.c ∧
        (bc : ℝ) ≤ ((enumPruneCycles cfg pos stop (u' + 1) : ℝ) +
          ((enumSymAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
          ∑ k ∈ Finset.Ico kVal (levelBranchBound (50 / 37) (u' + 1)),
            posExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) k) *
          Real.exp ch.c ∧
        t.pc = pcAt IDX_ENUM_BACKTRACK ∧
        EnumCommonInv ctx (u' + 1) (stop - pos) (fun _ => 0) inc' live' cells' words' t ∧
        EnumFrame (stop - pos) (u' + 1) cells cells' words words' ∧
        (∀ bc : BkzCell, live bc → live' bc) ∧
        SlotsBelowEq heap 53 s0 t ∧
        t.getReg .x30 = s0.getReg .x30 ∧
        inc'.norm ≤ inc.norm ∧
        (∀ w : Fin (stop - pos) → Int,
          (∀ t : Fin (stop - pos), u' + 1 < t.val → w t = 0) →
          (kVal : Int) ≤ w ⟨u' + 1, hu1s⟩ →
          inc'.norm ≤ rvClearedNorm sState pos stop ctx.stopLe w) := by
  let s := stop - pos
  let uFin : Fin s := ⟨u' + 1, hu1s⟩
  let D := blockD1 sState pos stop ctx.stopLe uFin
  let B := levelBranchBound (50 / 37) (u' + 1)
  have hs_le64 : s ≤ 64 := le_trans ctx.sLe hβ64
  have hD_pos : 0 < D := blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
  have hB_lt20 : B < 2 ^ 20 := levelBranchBound_99_lt_pow20 (by omega)
  have hcR : (0 : ℝ) < ch.c := ch.hc_pos
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp ch.c := Real.one_le_exp hcR.le
  have hR0_pos : 0 < rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) :=
    rvClearedNorm_pos_of_ne_zero sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe
      (blockUnit0_ne_zero (by have := ctx.s_ge_two; omega))
  have hTH_nn : (0 : ℝ) ≤ chernoffTHR cfg pos stop ch.fZ u' :=
    chernoffTHR_nonneg cfg pos stop ch.fZ ch.hfZ_nn u'
  have htail0 : blockTailSum sState pos stop ctx.stopLe (fun _ => 0) uFin = 0 := by
    unfold blockTailSum; simp
  have hpPrev0 : rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) (fun _ => 0) = 0 := by
    unfold rvSuffixNorm; refine Finset.sum_eq_zero fun v _ => ?_
    have hnum : blockNumer sState pos stop ctx.stopLe (fun _ => 0) v = 0 := by
      unfold blockNumer blockTailSum; simp
    rw [hnum]; ring
  induction fuel with
  | zero =>
    intro kVal hk1 hk_eq inc live cells words s0 hpc inv hMode hZcur hW1
    have hk_B : kVal = B := by omega
    have hN_nat : (D * (kVal : Int)).natAbs < 2 ^ (32 * (detLimbAt cfg.maxDim (pos + (u' + 1) + 1) + 2)) := by
      have h := numer_natAbs_lt_limb ctx hu1s (v := (kVal : Int)) (C := 0)
        (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (by omega : kVal ≤ 2 ^ 58))
        (by simp; positivity)
      simpa only [add_zero] using h
    let newP := (0 : Int) + rvWeight sState pos stop ctx.stopLe uFin * (D * (kVal : Int)) ^ 2
    -- At `kVal = B`, `inc.budget < newP` MUST hold (else interval `[0, B]` has `B + 1 ≤ B` points!).
    have hprune : inc.budget < newP := by
      by_contra hle; push Not at hle
      have hbud_lt : inc.budget < rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
        unfold EnumIncumbent.budget EnumIncumbent.norm; linarith [inc.bestZ_le_init]
      have hlo_b : rvWeight sState pos stop ctx.stopLe uFin * (D * 0 + blockTailSum sState pos stop ctx.stopLe (fun _ => 0) uFin) ^ 2 ≤
          rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
        rw [htail0]; simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        have := (EnumIncumbent.init sState pos stop (by have := ctx.s_ge_two; omega) ctx.stopLe).norm_pos ctx
        unfold EnumIncumbent.norm EnumIncumbent.init at this; linarith
      have hhi_b : rvWeight sState pos stop ctx.stopLe uFin * (D * (kVal : Int) + blockTailSum sState pos stop ctx.stopLe (fun _ => 0) uFin) ^ 2 ≤
          rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
        rw [htail0, add_zero]; dsimp only [newP] at hle; linarith
      have hbr := rv_level_branch_count ctx uFin (fun _ => 0) (Nat.cast_nonneg kVal) hlo_b hhi_b
      have hsub : ((kVal : Int) - 0).toNat = kVal := by omega
      dsimp only [B, uFin] at hk_B hbr
      rw [hsub] at hbr; omega
    obtain ⟨s1, bs1, bc1, live1, cells1, hcps1, hbs1, hbc1, hreal1, hlm1, hbnw1, hsl1, htop1, h29_1, h30_1, hbr1⟩ :=
      blk09_enumTestN_at ctx hu1s (D * (kVal : Int)) 0 inc.budget
        hN_nat le_rfl (by positivity) (inc.budget_nonneg ctx) (inc.budget_lt_pow ctx)
        (inv.liveW (u' + 1) hu1s) inv.liveP inv.liveBud hW1 (inv.valW uFin) (inv.valP.trans hpPrev0) inv.valBud
        s0 hpc inv.reg29 inv.slotU inv.realizes
    have hprune' : inc.budget < 0 + rvWeight sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩ * (D * (kVal : Int)) ^ 2 := hprune
    rw [ite_eq_left hprune'] at hbr1
    obtain ⟨hpc1, hU1, hbkz1⟩ := hbr1
    obtain ⟨s2, bs2, hcps2, hbs2, hpc2, hreal2, htop2, hsl2, h29_2, h30_2⟩ :=
      blk11_enumPrune_at ctx (by omega) (by omega) s1 hpc1 (h29_1.trans inv.reg29)
        ((hsl1 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS) hU1 (htop1.trans inv.slotTop) hreal1
    simp only [↓reduceIte] at htop2
    have hsl_02 : SlotsBelowEq heap 53 s0 s2 := (hsl1.mono (by omega)).trans (hsl2.mono (by omega))
    have hinv2 : EnumCommonInv ctx (u' + 1) s (fun _ => 0) inc live1 cells1 words s2 :=
      ⟨hreal2, inv.nat.of_nonWideEq hbnw1, fun v hv => hlm1 _ (inv.liveW v hv), hlm1 _ inv.liveBud,
        hlm1 _ inv.liveP, fun v => (hbkz1 _).trans (inv.valW v), (hbkz1 _).trans inv.valBud,
        (hbkz1 _).trans inv.valP, inv.pLeInit, inv.valBestZ, inv.valZ_gt,
        (hsl_02 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
        (hsl_02 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
        (hsl2 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((hsl1 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans inv.slotFound),
        (hsl2 SLOT_U (by unfold SLOT_U; omega)).trans hU1, htop2,
        h29_2.trans (h29_1.trans inv.reg29)⟩
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico kVal (levelBranchBound (50 / 37) (u' + 1)),
        posExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) k :=
      Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
    have hbs_r : ((bs1 + bs2 : Nat) : ℝ) ≤ (enumPruneCycles cfg pos stop (u' + 1) : ℝ) := by
      have : bs1 + bs2 ≤ enumPruneCycles cfg pos stop (u' + 1) := by unfold enumPruneCycles; omega
      exact_mod_cast this
    have hbc_r : ((bc1 + bs2 : Nat) : ℝ) ≤ (enumPruneCycles cfg pos stop (u' + 1) : ℝ) := by
      have : bc1 + bs2 ≤ enumPruneCycles cfg pos stop (u' + 1) := by unfold enumPruneCycles; omega
      exact_mod_cast this
    have hmul_ge : (enumPruneCycles cfg pos stop (u' + 1) : ℝ) ≤
        ((enumPruneCycles cfg pos stop (u' + 1) : ℝ) +
          ((enumSymAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
          ∑ k ∈ Finset.Ico kVal (levelBranchBound (50 / 37) (u' + 1)),
            posExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) k) * Real.exp ch.c := by
      have h1 : (0 : ℝ) ≤ ((enumSymAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
          ∑ k ∈ Finset.Ico kVal (levelBranchBound (50 / 37) (u' + 1)), posExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) k :=
        mul_nonneg (add_nonneg (Nat.cast_nonneg _) hTH_nn) hsum_nn
      nlinarith [Nat.cast_nonneg (α := ℝ) (enumPruneCycles cfg pos stop (u' + 1))]
    refine ⟨s2, _, _, inc, live1, cells1, words, hcps1.trans hcps2,
      by linarith, by linarith,
      hpc2, hinv2,
      ⟨hbnw1, fun _ _ => hbkz1 _, fun _ _ => hbkz1 _, fun _ _ => hbkz1 _, PersistEq.refl words, fun _ _ _ => rfl⟩,
      hlm1, hsl_02, h30_2.trans h30_1, le_rfl, ?_⟩
    intro w hw_gt hw_ge
    have hnum : blockNumer sState pos stop ctx.stopLe w uFin = D * w uFin := by
      unfold blockNumer
      rw [blockTailSum_congr_suffix sState pos stop ctx.stopLe uFin (fun t ht => hw_gt t ht), htail0, add_zero]
    have hsq : (D * (kVal : Int)) ^ 2 ≤ (D * w uFin) ^ 2 := by
      have h1 : 0 ≤ D * (kVal : Int) := mul_nonneg hD_pos.le (Nat.cast_nonneg _)
      have h2 : D * (kVal : Int) ≤ D * w uFin := mul_le_mul_of_nonneg_left hw_ge hD_pos.le
      nlinarith
    have hw_pos := rvWeight_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
    have hpPrev_w : rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) w = 0 :=
      (rvSuffixNorm_congr sState pos stop ctx.stopLe (u' + 2) (fun t ht => hw_gt t (by omega))).trans hpPrev0
    have hstep := rvSuffixNorm_step sState pos stop ctx.stopLe (u' + 1) hu1s w
    have hle_norm := rvSuffixNorm_le_rvClearedNorm sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe (u' + 1) w
    rw [hpPrev_w, hnum] at hstep
    have hmul := mul_le_mul_of_nonneg_left hsq hw_pos.le
    unfold EnumIncumbent.budget at hprune; dsimp only [newP] at hprune; linarith
  | succ fuel ih =>
    intro kVal hk1 hk_eq inc live cells words s0 hpc inv hMode hZcur hW1
    have hN_nat : (D * (kVal : Int)).natAbs < 2 ^ (32 * (detLimbAt cfg.maxDim (pos + (u' + 1) + 1) + 2)) := by
      have h := numer_natAbs_lt_limb ctx hu1s (v := (kVal : Int)) (C := 0)
        (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (by omega : kVal ≤ 2 ^ 58))
        (by simp; positivity)
      simpa only [add_zero] using h
    let newP := (0 : Int) + rvWeight sState pos stop ctx.stopLe uFin * (D * (kVal : Int)) ^ 2
    obtain ⟨s1, bs1, bc1, live1, cells1, hcps1, hbs1, hbc1, hreal1, hlm1, hbnw1, hsl1, htop1, h29_1, h30_1, hbr1⟩ :=
      blk09_enumTestN_at ctx hu1s (D * (kVal : Int)) 0 inc.budget
        hN_nat le_rfl (by positivity) (inc.budget_nonneg ctx) (inc.budget_lt_pow ctx)
        (inv.liveW (u' + 1) hu1s) inv.liveP inv.liveBud hW1 (inv.valW uFin) (inv.valP.trans hpPrev0) inv.valBud
        s0 hpc inv.reg29 inv.slotU inv.realizes
    by_cases hprune : inc.budget < newP
    · -- Pruned at `kVal`: `blk11` resets `SLOT_TOP_NZ := s` and jumps to `BACKTRACK`
      have hprune' : inc.budget < 0 + rvWeight sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩ * (D * (kVal : Int)) ^ 2 := hprune
      rw [ite_eq_left hprune'] at hbr1
      obtain ⟨hpc1, hU1, hbkz1⟩ := hbr1
      obtain ⟨s2, bs2, hcps2, hbs2, hpc2, hreal2, htop2, hsl2, h29_2, h30_2⟩ :=
        blk11_enumPrune_at ctx (by omega) (by omega) s1 hpc1 (h29_1.trans inv.reg29)
          ((hsl1 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS) hU1 (htop1.trans inv.slotTop) hreal1
      simp only [↓reduceIte] at htop2
      have hsl_02 : SlotsBelowEq heap 53 s0 s2 := (hsl1.mono (by omega)).trans (hsl2.mono (by omega))
      have hinv2 : EnumCommonInv ctx (u' + 1) s (fun _ => 0) inc live1 cells1 words s2 :=
        ⟨hreal2, inv.nat.of_nonWideEq hbnw1, fun v hv => hlm1 _ (inv.liveW v hv), hlm1 _ inv.liveBud,
          hlm1 _ inv.liveP, fun v => (hbkz1 _).trans (inv.valW v), (hbkz1 _).trans inv.valBud,
          (hbkz1 _).trans inv.valP, inv.pLeInit, inv.valBestZ, inv.valZ_gt,
          (hsl_02 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
          (hsl_02 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
          (hsl2 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((hsl1 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans inv.slotFound),
          (hsl2 SLOT_U (by unfold SLOT_U; omega)).trans hU1, htop2,
          h29_2.trans (h29_1.trans inv.reg29)⟩
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico kVal (levelBranchBound (50 / 37) (u' + 1)),
          posExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) k :=
        Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
      have hbs_r : ((bs1 + bs2 : Nat) : ℝ) ≤ (enumPruneCycles cfg pos stop (u' + 1) : ℝ) := by
        have : bs1 + bs2 ≤ enumPruneCycles cfg pos stop (u' + 1) := by unfold enumPruneCycles; omega
        exact_mod_cast this
      have hbc_r : ((bc1 + bs2 : Nat) : ℝ) ≤ (enumPruneCycles cfg pos stop (u' + 1) : ℝ) := by
        have : bc1 + bs2 ≤ enumPruneCycles cfg pos stop (u' + 1) := by unfold enumPruneCycles; omega
        exact_mod_cast this
      have hmul_ge : (enumPruneCycles cfg pos stop (u' + 1) : ℝ) ≤
          ((enumPruneCycles cfg pos stop (u' + 1) : ℝ) +
            ((enumSymAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
            ∑ k ∈ Finset.Ico kVal (levelBranchBound (50 / 37) (u' + 1)),
              posExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) k) * Real.exp ch.c := by
        have h1 : (0 : ℝ) ≤ ((enumSymAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
            ∑ k ∈ Finset.Ico kVal (levelBranchBound (50 / 37) (u' + 1)), posExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) k :=
          mul_nonneg (add_nonneg (Nat.cast_nonneg _) hTH_nn) hsum_nn
        nlinarith [Nat.cast_nonneg (α := ℝ) (enumPruneCycles cfg pos stop (u' + 1))]
      refine ⟨s2, _, _, inc, live1, cells1, words, hcps1.trans hcps2,
        by linarith, by linarith,
        hpc2, hinv2,
        ⟨hbnw1, fun _ _ => hbkz1 _, fun _ _ => hbkz1 _, fun _ _ => hbkz1 _, PersistEq.refl words, fun _ _ _ => rfl⟩,
        hlm1, hsl_02, h30_2.trans h30_1, le_rfl, ?_⟩
      intro w hw_gt hw_ge
      have hnum : blockNumer sState pos stop ctx.stopLe w uFin = D * w uFin := by
        unfold blockNumer
        rw [blockTailSum_congr_suffix sState pos stop ctx.stopLe uFin (fun t ht => hw_gt t ht), htail0, add_zero]
      have hsq : (D * (kVal : Int)) ^ 2 ≤ (D * w uFin) ^ 2 := by
        have h1 : 0 ≤ D * (kVal : Int) := mul_nonneg hD_pos.le (Nat.cast_nonneg _)
        have h2 : D * (kVal : Int) ≤ D * w uFin := mul_le_mul_of_nonneg_left hw_ge hD_pos.le
        nlinarith
      have hw_pos := rvWeight_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
      have hpPrev_w : rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) w = 0 :=
        (rvSuffixNorm_congr sState pos stop ctx.stopLe (u' + 2) (fun t ht => hw_gt t (by omega))).trans hpPrev0
      have hstep := rvSuffixNorm_step sState pos stop ctx.stopLe (u' + 1) hu1s w
      have hle_norm := rvSuffixNorm_le_rvClearedNorm sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe (u' + 1) w
      rw [hpPrev_w, hnum] at hstep
      have hmul := mul_le_mul_of_nonneg_left hsq hw_pos.le
      unfold EnumIncumbent.budget at hprune; dsimp only [newP] at hprune; linarith
    · -- Accepted at `kVal`: `blk09 → zigzagSubtree_at u' → blk12_cont (mode=0) → blk13 → ih (kVal + 1)`
      have hprune' : ¬ (inc.budget < 0 + rvWeight sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩ * (D * (kVal : Int)) ^ 2) := hprune
      rw [ite_eq_right hprune', ite_eq_right (Nat.succ_ne_zero u')] at hbr1
      obtain ⟨hpc1, hU1, hLiveP1, hValP1, hbkz1⟩ := hbr1
      let zChild : Fin s → Int := Function.update (fun _ => 0) uFin (kVal : Int)
      have hzChild_suf : rvSuffixNorm sState pos stop ctx.stopLe (u' + 1) zChild = newP := by
        rw [rvSuffixNorm_step sState pos stop ctx.stopLe (u' + 1) hu1s zChild]
        have hp_eq : rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) zChild = 0 :=
          (rvSuffixNorm_congr sState pos stop ctx.stopLe (u' + 2) fun t ht => by
            have hne : t ≠ uFin := by intro h; rw [h] at ht; dsimp [uFin] at ht; omega
            simp [zChild, Function.update, hne]).trans hpPrev0
        rw [hp_eq, blockNumer_update_self, htail0, add_zero]
      have hzChild_le : rvSuffixNorm sState pos stop ctx.stopLe (u' + 1) zChild ≤
          rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
        rw [hzChild_suf]; unfold EnumIncumbent.budget EnumIncumbent.norm at hprune; linarith [inc.bestZ_le_init]
      have hzChild_nz : ∃ t : Fin s, u' < t.val ∧ zChild t ≠ 0 :=
        ⟨uFin, by dsimp [uFin]; omega, by simp [zChild]; omega⟩
      have hinv1 : EnumCommonInv ctx u' (u' + 1) zChild inc live1 cells1 words s1 := by
        refine ⟨hreal1, inv.nat.of_nonWideEq hbnw1, fun v hv => hlm1 _ (inv.liveW v hv),
          hlm1 _ inv.liveBud, hLiveP1, fun v => (hbkz1 _ (by intro h; cases h)).trans (inv.valW v),
          (hbkz1 _ (by intro h; cases h)).trans inv.valBud, hValP1.trans hzChild_suf.symm, hzChild_le,
          inv.valBestZ, ?_,
          (hsl1 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
          (hsl1 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
          (hsl1 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans inv.slotFound,
          hU1, htop1.trans inv.slotTop, h29_1.trans inv.reg29⟩
        intro t ht
        by_cases htu : t = uFin
        · subst htu; simp only [zChild, Function.update_self]; exact hZcur
        · have hgt : u' + 1 < t.val := by have : t.val ≠ u' + 1 := fun h => htu (Fin.ext h); omega
          simp only [zChild, Function.update, htu, ↓reduceIte]; exact inv.valZ_gt t hgt
      -- Run `zigzagSubtree_at u'` with `topNz = u' + 1`
      obtain ⟨s2, bs2, bc2, inc2, live2, cells2, words2, hcps2, hbs2, hbc2, hpc2, hinv2, hfr2, hlm2, hsl2, h30_2, hnorm2, hopt2⟩ :=
        zigzagSubtree_at ctx ch hβ64 u' (by omega) (u' + 1) (by omega) hu1s zChild hzChild_nz inc live1 cells1 words s1 hpc1 hinv1
      -- Backtrack from `u'` to `u' + 1` via `blk12_enumBacktrack_cont_at` (`mode = 0`)
      have hMode2 : words2 ⟨.bkzMode, u' + 1⟩ = BitVec.ofNat 64 0 :=
        (hfr2.words_gt ⟨.bkzMode, u' + 1⟩ (Or.inr (Or.inl rfl)) (by dsimp; omega)).trans hMode
      obtain ⟨s3, bs3, hcps3, hbs3, hpc3, hU3, htop3, hreal3, hsl3, h29_3, h30_3⟩ :=
        blk12_enumBacktrack_cont_at ctx hu1s (Or.inl rfl) hMode2 s2 hpc2 hinv2.reg29 hinv2.slotS hinv2.slotU hinv2.realizes
      simp only [↓reduceIte] at hpc3
      -- Advance symmetric coordinate via `blk13_enumAdvSym_at` (`kVal → kVal + 1`)
      have hZcur2 : words2 ⟨.bkzZ, u' + 1⟩ = BitVec.ofInt 64 (kVal : Int) :=
        (hfr2.words_gt ⟨.bkzZ, u' + 1⟩ (Or.inl rfl) (by dsimp; omega)).trans hZcur
      have hkNext_small : |((kVal : Int) + 1)| < (2 : Int) ^ 60 := by
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : kVal + 1 < 2 ^ 60)
      obtain ⟨s4, bs4, bc4, live4, cells4, words4, hcps4, hbs4, hbc4, hpc4, hreal4, hlm4, hbnw4, hW1_4, hbkz4,
          hZ4, hwOth4, hTop4, hsl4, h29_4, h30_4⟩ :=
        blk13_enumAdvSym_at ctx hu1s (kVal : Int) hkNext_small hinv2.nat hZcur2 s3 hpc3 (h29_3.trans hinv2.reg29)
          ((hsl3 SLOT_POS (by unfold SLOT_POS; omega)).trans hinv2.slotPos) hU3 hreal3
      have hsl_04 : SlotsBelowEq heap 53 s0 s4 :=
        (((hsl1.mono (by omega)).trans hsl2).trans (hsl3.mono (by omega))).trans (hsl4.mono (by omega))
      have hinv4 : EnumCommonInv ctx (u' + 1) (u' + 1) (fun _ => 0) inc2 live4 cells4 words4 s4 :=
        ⟨hreal4, hinv2.nat.of_nonWideEq hbnw4,
          fun v hv => hlm4 _ (hinv2.liveW v hv), hlm4 _ hinv2.liveBud,
          hlm4 _ (hlm2 _ (hlm1 _ inv.liveP)),
          fun v => (hbkz4 _ (by intro h; cases h)).trans (hinv2.valW v),
          (hbkz4 _ (by intro h; cases h)).trans hinv2.valBud,
          (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzPartial_gt (u' + 2) (by omega)).trans ((hbkz1 _ (by intro h; cases h)).trans inv.valP)),
          inv.pLeInit,
          fun v => (hwOth4 _ (by intro h; cases h) (by intro h; cases h)).trans (hinv2.valBestZ v),
          fun t ht => (hwOth4 _ (by intro h; injection h; omega) (by intro h; cases h)).trans
            ((hfr2.words_gt ⟨.bkzZ, t.val⟩ (Or.inl rfl) (by dsimp; omega)).trans (inv.valZ_gt t ht)),
          (hsl_04 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
          (hsl_04 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
          (hsl4 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((hsl3 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans hinv2.slotFound),
          (hsl4 SLOT_U (by unfold SLOT_U; omega)).trans hU3, hTop4,
          h29_4.trans (h29_3.trans hinv2.reg29)⟩
      have hMode4 : words4 ⟨.bkzMode, u' + 1⟩ = BitVec.ofNat 64 0 :=
        (hwOth4 _ (by intro h; cases h) (by intro h; cases h)).trans hMode2
      have hZ4' : words4 ⟨.bkzZ, u' + 1⟩ = BitVec.ofInt 64 ((kVal + 1 : Nat) : Int) := by
        rw [hZ4]; push_cast; rfl
      have hW1_4' : cells4 (.base ⟨.wide, 1⟩) = D * ((kVal + 1 : Nat) : Int) := by
        rw [hW1_4]; push_cast; rfl
      obtain ⟨s5, bs5, bc5, inc5, live5, cells5, words5, hcps5, hbs5, hbc5, hpc5, hinv5, hfr5, hlm5, hsl5, h30_5, hnorm5, hopt5⟩ :=
        ih (kVal + 1) (by omega) (by omega) inc2 live4 cells4 words4 s4 hpc4 hinv4 hMode4 hZ4' hW1_4'
      have hfr_04 : EnumFrame s (u' + 1) cells cells4 words words4 := by
        refine ⟨(hbnw1.trans hfr2.baseNonWide).trans hbnw4,
          fun v hv => (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzW v hv).trans (hbkz1 _ (by intro h; cases h))),
          fun v hv => (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzC_gt v (by omega)).trans (hbkz1 _ (by intro h; cases h))),
          fun v hv => (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzPartial_gt v (by omega)).trans (hbkz1 _ (by intro h; injection h; omega))),
          hfr2.persist.trans (fun j hj => hwOth4 _ (by intro h; cases h) (by intro h; cases h)),
          fun bw hk hi => ?_⟩
        have hne1 : bw ≠ ⟨.bkzZ, u' + 1⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
        have hne2 : bw.kind ≠ .bkzScalarTmp := by rcases hk with h | h | h <;> simp [h]
        exact (hwOth4 bw hne1 hne2).trans (hfr2.words_gt bw hk (by omega))
      have hphi_new_ge1 : 1 ≤ chernoffPhi sState pos stop ctx.stopLe ch.c newP :=
        chernoffPhi_ge_one sState pos stop ctx.stopLe hcR hR0_pos (hzChild_suf ▸ hzChild_le)
      have hphi_step : chernoffPhi sState pos stop ctx.stopLe ch.c newP ≤
          Real.exp ch.c * posExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) kVal := by
        have h := chernoffPhi_step_le ctx hcR uFin 0 (kVal : Int) 0
        rw [chernoffPhi_zero sState pos stop ctx.stopLe ch.c hR0_pos] at h
        simpa only [add_zero, Int.cast_zero, zero_div, Int.cast_natCast, posExpTerm] using h
      have hbs_ov : ((bs1 + bs3 + bs4 : Nat) : ℝ) ≤ (enumSymAccCycles cfg pos stop (u' + 1) : ℝ) := by
        have : bs1 + bs3 + bs4 ≤ enumSymAccCycles cfg pos stop (u' + 1) := by unfold enumSymAccCycles; omega
        exact_mod_cast this
      have hbc_ov : ((bc1 + bs3 + bc4 : Nat) : ℝ) ≤ (enumSymAccCycles cfg pos stop (u' + 1) : ℝ) := by
        have : bc1 + bs3 + bc4 ≤ enumSymAccCycles cfg pos stop (u' + 1) := by unfold enumSymAccCycles; omega
        exact_mod_cast this
      rw [hzChild_suf] at hbs2 hbc2
      have hheadS : ((bs1 + bs2 + bs3 + bs4 : Nat) : ℝ) ≤
          ((enumSymAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
            posExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) kVal * Real.exp ch.c := by
        have h1 : ((bs1 + bs2 + bs3 + bs4 : Nat) : ℝ) = ((bs1 + bs3 + bs4 : Nat) : ℝ) + (bs2 : ℝ) := by
          push_cast; ring
        have h2 : ((bs1 + bs3 + bs4 : Nat) : ℝ) ≤ (enumSymAccCycles cfg pos stop (u' + 1) : ℝ) *
            chernoffPhi sState pos stop ctx.stopLe ch.c newP := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (enumSymAccCycles cfg pos stop (u' + 1))]
        have h3 : ((bs1 + bs2 + bs3 + bs4 : Nat) : ℝ) ≤
            ((enumSymAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
              chernoffPhi sState pos stop ctx.stopLe ch.c newP := by linarith
        have h4 : 0 ≤ (enumSymAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u' :=
          add_nonneg (Nat.cast_nonneg _) hTH_nn
        have h5 := mul_le_mul_of_nonneg_left hphi_step h4
        linarith
      have hheadC : ((bc1 + bc2 + bs3 + bc4 : Nat) : ℝ) ≤
          ((enumSymAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
            posExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) kVal * Real.exp ch.c := by
        have h1 : ((bc1 + bc2 + bs3 + bc4 : Nat) : ℝ) = ((bc1 + bs3 + bc4 : Nat) : ℝ) + (bc2 : ℝ) := by
          push_cast; ring
        have h2 : ((bc1 + bs3 + bc4 : Nat) : ℝ) ≤ (enumSymAccCycles cfg pos stop (u' + 1) : ℝ) *
            chernoffPhi sState pos stop ctx.stopLe ch.c newP := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (enumSymAccCycles cfg pos stop (u' + 1))]
        have h3 : ((bc1 + bc2 + bs3 + bc4 : Nat) : ℝ) ≤
            ((enumSymAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
              chernoffPhi sState pos stop ctx.stopLe ch.c newP := by linarith
        have h4 : 0 ≤ (enumSymAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u' :=
          add_nonneg (Nat.cast_nonneg _) hTH_nn
        have h5 := mul_le_mul_of_nonneg_left hphi_step h4
        linarith
      have hIco_split : ∑ k ∈ Finset.Ico kVal (levelBranchBound (50 / 37) (u' + 1)),
            posExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) k =
          posExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) kVal +
            ∑ k ∈ Finset.Ico (kVal + 1) (levelBranchBound (50 / 37) (u' + 1)),
              posExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) k := by
        rw [← Finset.sum_eq_sum_Ico_succ_bot (by omega : kVal < levelBranchBound (50 / 37) (u' + 1))]
      refine ⟨s5, _, _, inc5, live5, cells5, words5,
        (((hcps1.trans hcps2).trans hcps3).trans hcps4).trans hcps5,
        by have htot : ((bs1 + bs2 + bs3 + bs4 + bs5 : Nat) : ℝ) =
             ((bs1 + bs2 + bs3 + bs4 : Nat) : ℝ) + (bs5 : ℝ) := by push_cast; ring
           rw [htot, hIco_split]; linarith,
        by have htot : ((bc1 + bc2 + bs3 + bc4 + bc5 : Nat) : ℝ) =
             ((bc1 + bc2 + bs3 + bc4 : Nat) : ℝ) + (bc5 : ℝ) := by push_cast; ring
           rw [htot, hIco_split]; linarith,
        hpc5, hinv5, hfr_04.trans hfr5,
        fun bc h => hlm5 _ (hlm4 _ (hlm2 _ (hlm1 _ h))), hsl_04.trans hsl5,
        h30_5.trans (h30_4.trans (h30_3.trans (h30_2.trans h30_1))), hnorm5.trans hnorm2, ?_⟩
      intro w hw_gt hw_ge
      by_cases hwk : w uFin = (kVal : Int)
      · have hagree : ∀ t : Fin s, u' < t.val → w t = zChild t := by
          intro t ht
          by_cases htu : t = uFin
          · subst htu; simp only [zChild, Function.update_self]; exact hwk
          · have hgt : u' + 1 < t.val := by have : t.val ≠ u' + 1 := fun h => htu (Fin.ext h); omega
            simp only [zChild, Function.update, htu]; exact hw_gt t hgt
        exact hnorm5.trans (hopt2 w hagree)
      · exact hopt5 w hw_gt (by dsimp [uFin] at hwk; push_cast; omega)

/-- Exact execution and optimality of the symmetry-broken subtree rooted at `IDX_ENUM_ENTER`
with `SLOT_TOP_NZ = s` and all coordinates above `u` equal to `0`. -/
theorem symSubtree_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState) (ch : ChernoffProfile (stop - pos) (blockGsRatio sState pos stop ctx.stopLe))
    (hβ64 : cfg.beta ≤ 64) (u : Nat) :
    ∀ (hus : u < stop - pos)
      (inc : EnumIncumbent sState pos stop ctx.stopLe)
      (live : BkzCell → Prop) (cells : AnyCell → Int) (words : BkzWord → Word)
      (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_ENTER)
      (inv : EnumCommonInv ctx u (stop - pos) (fun _ => 0) inc live cells words s0),
      ∃ t bs bc inc' live' cells' words',
        Cps (bkzImage cfg) regions s0 t bs bc ∧
        (bs : ℝ) ≤ chernoffTSR cfg pos stop ch.fZ ch.fP u * Real.exp ch.c ∧
        (bc : ℝ) ≤ chernoffTSR cfg pos stop ch.fZ ch.fP u * Real.exp ch.c ∧
        t.pc = pcAt IDX_ENUM_BACKTRACK ∧
        EnumCommonInv ctx u (stop - pos) (fun _ => 0) inc' live' cells' words' t ∧
        EnumFrame (stop - pos) u cells cells' words words' ∧
        (∀ bc : BkzCell, live bc → live' bc) ∧
        SlotsBelowEq heap 53 s0 t ∧
        t.getReg .x30 = s0.getReg .x30 ∧
        inc'.norm ≤ inc.norm ∧
        (∀ w : Fin (stop - pos) → Int, w ≠ 0 →
          (∀ t : Fin (stop - pos), u < t.val → w t = 0) →
          inc'.norm ≤ rvClearedNorm sState pos stop ctx.stopLe w) := by
  let s := stop - pos
  have hcR : (0 : ℝ) < ch.c := ch.hc_pos
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp ch.c := Real.one_le_exp hcR.le
  induction u with
  | zero =>
    intro hus inc live cells words s0 hpc inv
    obtain ⟨s1, hcps1, hpc1, hm1, h29_1, h30_1⟩ :=
      blk06_enumEnter_sym0_at ctx s0 hpc inv.reg29 inv.slotTop inv.slotS inv.slotU
    have hTS0 : chernoffTSR cfg pos stop ch.fZ ch.fP 0 = 6 := by simp [chernoffTSR]
    have hinv1 : EnumCommonInv ctx 0 s (fun _ => 0) inc live cells words s1 :=
      ⟨inv.realizes.of_mem_eq hm1, inv.nat, inv.liveW, inv.liveBud, inv.liveP, inv.valW, inv.valBud,
        inv.valP, inv.pLeInit, inv.valBestZ, inv.valZ_gt,
        (congrFun hm1 _).trans inv.slotPos, (congrFun hm1 _).trans inv.slotS,
        (congrFun hm1 _).trans inv.slotFound, (congrFun hm1 _).trans inv.slotU,
        (congrFun hm1 _).trans inv.slotTop, h29_1.trans inv.reg29⟩
    refine ⟨s1, 6, 6, inc, live, cells, words, hcps1,
      by rw [hTS0]; push_cast; nlinarith,
      by rw [hTS0]; push_cast; nlinarith,
      hpc1, hinv1, EnumFrame.refl s 0 cells words, fun _ h => h, SlotsBelowEq.of_mem_eq hm1, h30_1, le_rfl, ?_⟩
    intro w hw_ne hw_gt
    -- Since `w ≠ 0` and `∀ t > 0, w t = 0`, we have `w 0 ≠ 0`, so `(w 0)^2 ≥ 1`, hence `rvClearedNorm w ≥ initNorm ≥ inc.norm`.
    have hw0_ne : w ⟨0, hus⟩ ≠ 0 := by
      intro h0; apply hw_ne; funext t
      by_cases ht0 : t.val = 0
      · exact (congrArg w (Fin.ext ht0)).trans h0
      · exact hw_gt t (by omega)
    have hsq1 : 1 ≤ (w ⟨0, hus⟩) ^ 2 := by
      rcases Int.lt_or_gt_of_ne hw0_ne with h | h <;> nlinarith
    have hnorm_w : rvClearedNorm sState pos stop ctx.stopLe w =
        (w ⟨0, hus⟩) ^ 2 * rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
      have h1 : rvSuffixNorm sState pos stop ctx.stopLe 1 w = 0 := by
        unfold rvSuffixNorm; refine Finset.sum_eq_zero fun v hv => ?_
        have hv1 : 1 ≤ v.val := (Finset.mem_filter.mp hv).2
        have hnum : blockNumer sState pos stop ctx.stopLe w v = 0 := by
          unfold blockNumer blockTailSum
          rw [hw_gt v (by omega), mul_zero, zero_add]
          exact Finset.sum_eq_zero fun t ht => by
            have : 0 < t.val := by have := Finset.mem_Ioi.mp ht; omega
            rw [hw_gt t this, mul_zero]
        rw [hnum]; ring
      rw [← rvSuffixNorm_zero, rvSuffixNorm_step sState pos stop ctx.stopLe 0 hus w, h1, zero_add]
      have htail0 : blockTailSum sState pos stop ctx.stopLe w ⟨0, hus⟩ = 0 := by
        unfold blockTailSum; exact Finset.sum_eq_zero fun t ht => by
          have : 0 < t.val := by have := Finset.mem_Ioi.mp ht; omega
          rw [hw_gt t this, mul_zero]
      unfold blockNumer; rw [htail0, add_zero]
      rw [rvClearedNorm_unit0 sState ctx.boundary.valid ctx.boundary.independent pos stop (by omega) ctx.stopLe]
      ring
    have hinit_pos : 0 < rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) :=
      (EnumIncumbent.init sState pos stop (by omega) ctx.stopLe).norm_pos ctx
    rw [hnorm_w]
    have hmul := mul_le_mul_of_nonneg_right hsq1 hinit_pos.le
    rw [one_mul] at hmul
    exact inc.bestZ_le_init.trans hmul
  | succ u' ih =>
    intro hu1s inc live cells words s0 hpc inv
    let uFin : Fin s := ⟨u' + 1, hu1s⟩
    let D := blockD1 sState pos stop ctx.stopLe uFin
    let B := levelBranchBound (50 / 37) (u' + 1)
    let M := maxEnumNodes (50 / 37) (u' + 1)
    have hB_pos : 1 ≤ B := levelBranchBound_99_pos (u' + 1)
    have hM_pos : 1 ≤ M := maxEnumNodes_pos (50 / 37) (u' + 1)
    have hp0_eq : rvSuffixNorm sState pos stop ctx.stopLe (u' + 1) (fun _ => 0) = 0 := by
      unfold rvSuffixNorm; refine Finset.sum_eq_zero fun v _ => ?_
      have hnum : blockNumer sState pos stop ctx.stopLe (fun _ => 0) v = 0 := by
        unfold blockNumer blockTailSum; simp
      rw [hnum]; ring
    have hp0_le : rvSuffixNorm sState pos stop ctx.stopLe (u' + 1) (fun _ => 0) ≤
        rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
      rw [hp0_eq]; exact ((EnumIncumbent.init sState pos stop (by omega) ctx.stopLe).norm_pos ctx).le
    -- Step A: `blk06_enumEnter_sym_at` (sets `bkzZ[u'+1] := 0`, `bkzMode[u'+1] := 0`, `bkzPartial[u'+1] := 0`, `SLOT_U := u'`)
    obtain ⟨s1, hcps1, hpc1, hU1, hTop1, hreal1, hsl1, h29_1, h30_1⟩ :=
      blk06_enumEnter_sym_at ctx (by omega) hu1s s0 hpc inv.reg29 inv.slotTop inv.slotS inv.slotU inv.realizes
    let live1 := addLive live (.bkz ⟨.bkzPartial, u' + 1⟩)
    let cells1 := updateMap cells (.bkz ⟨.bkzPartial, u' + 1⟩) 0
    let words1 := updateMap (updateMap words ⟨.bkzZ, u' + 1⟩ 0#64) ⟨.bkzMode, u' + 1⟩ 0#64
    have hinv1 : EnumCommonInv ctx u' s (fun _ => 0) inc live1 cells1 words1 s1 := by
      refine ⟨hreal1, inv.nat.of_nonWideEq BaseNonWideEq.update_bkz,
        fun v hv => Or.inl (inv.liveW v hv), Or.inl inv.liveBud, Or.inr rfl,
        fun v => by
          have hne : AnyCell.bkz ⟨.bkzW, v.val⟩ ≠ AnyCell.bkz ⟨.bkzPartial, u' + 1⟩ := by intro h; cases h
          simp only [cells1, updateMap, hne, ↓reduceIte]; exact inv.valW v,
        by
          have hne : AnyCell.bkz ⟨.bkzBudget, 0⟩ ≠ AnyCell.bkz ⟨.bkzPartial, u' + 1⟩ := by intro h; cases h
          simp only [cells1, updateMap, hne, ↓reduceIte]; exact inv.valBud,
        by simp only [cells1, updateMap, ↓reduceIte]; exact hp0_eq.symm, hp0_le,
        fun v => by
          have h1 : (⟨.bkzBestZ, v.val⟩ : BkzWord) ≠ ⟨.bkzMode, u' + 1⟩ := by intro h; cases h
          have h2 : (⟨.bkzBestZ, v.val⟩ : BkzWord) ≠ ⟨.bkzZ, u' + 1⟩ := by intro h; cases h
          simp only [words1, updateMap, h1, h2, ↓reduceIte]; exact inv.valBestZ v, ?_,
        (hsl1 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
        (hsl1 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
        (hsl1 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans inv.slotFound,
        by simpa only [Nat.add_sub_cancel] using hU1, hTop1, h29_1.trans inv.reg29⟩
      intro t ht
      have h1 : (⟨.bkzZ, t.val⟩ : BkzWord) ≠ ⟨.bkzMode, u' + 1⟩ := by intro h; cases h
      by_cases htu : t.val = u' + 1
      · have heq : (⟨.bkzZ, t.val⟩ : BkzWord) = ⟨.bkzZ, u' + 1⟩ := by rw [htu]
        simp only [words1, updateMap, heq, ↓reduceIte]; rfl
      · have h2 : (⟨.bkzZ, t.val⟩ : BkzWord) ≠ ⟨.bkzZ, u' + 1⟩ := by intro h; injection h; exact htu ‹_›
        simp only [words1, updateMap, h1, h2, ↓reduceIte]; exact inv.valZ_gt t (by omega)
    -- Step B: recursive `symSubtree_at u'`
    obtain ⟨s2, bs2, bc2, inc2, live2, cells2, words2, hcps2, hbs2, hbc2, hpc2, hinv2, hfr2, hlm2, hsl2, h30_2, hnorm2, hopt2⟩ :=
      ih (by omega) inc live1 cells1 words1 s1 hpc1 hinv1
    -- Step C: `blk12_enumBacktrack_cont_at` (`mode = 0`, `SLOT_U := u' + 1`)
    have hMode2 : words2 ⟨.bkzMode, u' + 1⟩ = BitVec.ofNat 64 0 :=
      (hfr2.words_gt ⟨.bkzMode, u' + 1⟩ (Or.inr (Or.inl rfl)) (by dsimp; omega)).trans (by simp [words1, updateMap])
    obtain ⟨s3, bs3, hcps3, hbs3, hpc3, hU3, htop3, hreal3, hsl3, h29_3, h30_3⟩ :=
      blk12_enumBacktrack_cont_at ctx hu1s (Or.inl rfl) hMode2 s2 hpc2 hinv2.reg29 hinv2.slotS hinv2.slotU hinv2.realizes
    simp only [↓reduceIte] at hpc3
    -- Step D: `blk13_enumAdvSym_at` (`zCur = 0 → 1`, `SLOT_TOP_NZ := u' + 1`, `wide[1] := D * 1`)
    have hZcur2 : words2 ⟨.bkzZ, u' + 1⟩ = BitVec.ofInt 64 0 := by
      have h1 := hfr2.words_gt ⟨.bkzZ, u' + 1⟩ (Or.inl rfl) (by dsimp; omega)
      have hne : (⟨.bkzZ, u' + 1⟩ : BkzWord) ≠ ⟨.bkzMode, u' + 1⟩ := by intro h; cases h
      rw [h1]; simp only [words1, updateMap, hne, ↓reduceIte]; rfl
    obtain ⟨s4, bs4, bc4, live4, cells4, words4, hcps4, hbs4, hbc4, hpc4, hreal4, hlm4, hbnw4, hW1_4, hbkz4,
        hZ4, hwOth4, hTop4, hsl4, h29_4, h30_4⟩ :=
      blk13_enumAdvSym_at ctx hu1s 0 (by norm_num) hinv2.nat hZcur2 s3 hpc3 (h29_3.trans hinv2.reg29)
        ((hsl3 SLOT_POS (by unfold SLOT_POS; omega)).trans hinv2.slotPos) hU3 hreal3
    have hsl_04 : SlotsBelowEq heap 53 s0 s4 :=
      (((hsl1.mono (by omega)).trans hsl2).trans (hsl3.mono (by omega))).trans (hsl4.mono (by omega))
    have hinv4 : EnumCommonInv ctx (u' + 1) (u' + 1) (fun _ => 0) inc2 live4 cells4 words4 s4 :=
      ⟨hreal4, hinv2.nat.of_nonWideEq hbnw4,
        fun v hv => hlm4 _ (hinv2.liveW v hv), hlm4 _ hinv2.liveBud,
        hlm4 _ (hlm2 _ (Or.inl inv.liveP)),
        fun v => (hbkz4 _ (by intro h; cases h)).trans (hinv2.valW v),
        (hbkz4 _ (by intro h; cases h)).trans hinv2.valBud,
        (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzPartial_gt (u' + 2) (by omega)).trans
          (by have hne : AnyCell.bkz ⟨.bkzPartial, u' + 2⟩ ≠ AnyCell.bkz ⟨.bkzPartial, u' + 1⟩ := by intro h; injection h with h'; injection h'; omega
              simp only [cells1, updateMap, hne, ↓reduceIte]; exact inv.valP)),
        inv.pLeInit,
        fun v => (hwOth4 _ (by intro h; cases h) (by intro h; cases h)).trans (hinv2.valBestZ v),
        fun t ht => (hwOth4 _ (by intro h; injection h; omega) (by intro h; cases h)).trans
          ((hfr2.words_gt ⟨.bkzZ, t.val⟩ (Or.inl rfl) (by dsimp; omega)).trans
            (by have h1 : (⟨.bkzZ, t.val⟩ : BkzWord) ≠ ⟨.bkzMode, u' + 1⟩ := by intro h; cases h
                have h2 : (⟨.bkzZ, t.val⟩ : BkzWord) ≠ ⟨.bkzZ, u' + 1⟩ := by intro h; injection h; omega
                simp only [words1, updateMap, h1, h2, ↓reduceIte]; exact inv.valZ_gt t ht)),
        (hsl_04 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
        (hsl_04 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
        (hsl4 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((hsl3 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans hinv2.slotFound),
        (hsl4 SLOT_U (by unfold SLOT_U; omega)).trans hU3, hTop4,
        h29_4.trans (h29_3.trans hinv2.reg29)⟩
    have hMode4 : words4 ⟨.bkzMode, u' + 1⟩ = BitVec.ofNat 64 0 :=
      (hwOth4 _ (by intro h; cases h) (by intro h; cases h)).trans hMode2
    have hZ4' : words4 ⟨.bkzZ, u' + 1⟩ = BitVec.ofInt 64 ((1 : Nat) : Int) := by simpa using hZ4
    have hW1_4' : cells4 (.base ⟨.wide, 1⟩) = D * ((1 : Nat) : Int) := by simpa using hW1_4
    -- Step E: `symPosLoop_at` (`kVal := 1`, `fuel := B - 1`)
    obtain ⟨s5, bs5, bc5, inc5, live5, cells5, words5, hcps5, hbs5, hbc5, hpc5, hinv5, hfr5, hlm5, hsl5, h30_5, hnorm5, hopt5⟩ :=
      symPosLoop_at ctx ch hβ64 hu1s (B - 1) 1 le_rfl (by omega) inc2 live4 cells4 words4 s4 hpc4 hinv4 hMode4 hZ4' hW1_4'
    have hfr_04 : EnumFrame s (u' + 1) cells cells4 words words4 := by
      refine ⟨(BaseNonWideEq.update_bkz.trans hfr2.baseNonWide).trans hbnw4,
        fun v hv => (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzW v hv).trans
          (by have hne : AnyCell.bkz ⟨.bkzW, v⟩ ≠ AnyCell.bkz ⟨.bkzPartial, u' + 1⟩ := by intro h; cases h
              simp only [cells1, updateMap, hne, ↓reduceIte])),
        fun v hv => (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzC_gt v (by omega)).trans
          (by have hne : AnyCell.bkz ⟨.bkzC, v⟩ ≠ AnyCell.bkz ⟨.bkzPartial, u' + 1⟩ := by intro h; cases h
              simp only [cells1, updateMap, hne, ↓reduceIte])),
        fun v hv => (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzPartial_gt v (by omega)).trans
          (by have hne : AnyCell.bkz ⟨.bkzPartial, v⟩ ≠ AnyCell.bkz ⟨.bkzPartial, u' + 1⟩ := by intro h; injection h with h'; injection h'; omega
              simp only [cells1, updateMap, hne, ↓reduceIte])),
        ((PersistEq.update_nonPersist (by intro h; cases h)).trans (PersistEq.update_nonPersist (by intro h; cases h))).trans
          (hfr2.persist.trans (fun j hj => hwOth4 _ (by intro h; cases h) (by intro h; cases h))),
        fun bw hk hi => ?_⟩
      have h1 : bw ≠ ⟨.bkzZ, u' + 1⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
      have h2 : bw ≠ ⟨.bkzMode, u' + 1⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
      have h3 : bw.kind ≠ .bkzScalarTmp := by rcases hk with h | h | h <;> simp [h]
      exact (hwOth4 bw h1 h3).trans ((hfr2.words_gt bw hk (by omega)).trans
        (by simp only [words1, updateMap, h1, h2, ↓reduceIte]))
    -- Exact weighted Chernoff–Gaussian recurrence step:
    have hgauss : ∑ k ∈ Finset.Ico 1 B, posExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) k ≤ ch.fP (u' + 1) :=
      symPos_gauss_sum_le ch hu1s (blockGsRatio_pos sState ctx.boundary.valid ctx.boundary.independent pos stop (by have := ctx.s_ge_two; omega) ctx.stopLe (u' + 1) hu1s) B
    have hTH_nn : (0 : ℝ) ≤ chernoffTHR cfg pos stop ch.fZ u' :=
      chernoffTHR_nonneg cfg pos stop ch.fZ ch.hfZ_nn u'
    have hTS_rec : chernoffTSR cfg pos stop ch.fZ ch.fP (u' + 1) =
        (enumSymPreCycles cfg pos stop (u' + 1) : ℝ) + (enumPruneCycles cfg pos stop (u' + 1) : ℝ) +
          chernoffTSR cfg pos stop ch.fZ ch.fP u' +
          ch.fP (u' + 1) * ((enumSymAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') := by
      simp only [chernoffTSR]; push_cast; ring
    have hexp_nn : (0 : ℝ) ≤ Real.exp ch.c := (Real.exp_pos _).le
    have hheadS_ov : ((47 + bs3 + bs4 : Nat) : ℝ) ≤ (enumSymPreCycles cfg pos stop (u' + 1) : ℝ) := by
      have : 47 + bs3 + bs4 ≤ enumSymPreCycles cfg pos stop (u' + 1) := by unfold enumSymPreCycles; omega
      exact_mod_cast this
    have hheadC_ov : ((48 + bs3 + bc4 : Nat) : ℝ) ≤ (enumSymPreCycles cfg pos stop (u' + 1) : ℝ) := by
      have : 48 + bs3 + bc4 ≤ enumSymPreCycles cfg pos stop (u' + 1) := by unfold enumSymPreCycles; omega
      exact_mod_cast this
    have hfac_le : ((enumPruneCycles cfg pos stop (u' + 1) : ℝ) +
        ((enumSymAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
        ∑ k ∈ Finset.Ico 1 B, posExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) k) * Real.exp ch.c ≤
      ((enumPruneCycles cfg pos stop (u' + 1) : ℝ) +
        ((enumSymAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') * ch.fP (u' + 1)) *
        Real.exp ch.c := by
      have h1 : ((enumSymAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') *
          ∑ k ∈ Finset.Ico 1 B, posExpTerm ch.c (blockGsRatio sState pos stop ctx.stopLe (u' + 1)) k ≤
          ((enumSymAccCycles cfg pos stop (u' + 1) : ℝ) + chernoffTHR cfg pos stop ch.fZ u') * ch.fP (u' + 1) :=
        mul_le_mul_of_nonneg_left hgauss (add_nonneg (Nat.cast_nonneg _) hTH_nn)
      exact mul_le_mul_of_nonneg_right (by linarith) hexp_nn
    refine ⟨s5, _, _, inc5, live5, cells5, words5,
      (((hcps1.trans hcps2).trans hcps3).trans hcps4).trans hcps5,
      by rw [hTS_rec]
         have hov : ((47 + bs3 + bs4 : Nat) : ℝ) ≤ (enumSymPreCycles cfg pos stop (u' + 1) : ℝ) * Real.exp ch.c := by
           nlinarith [Nat.cast_nonneg (α := ℝ) (enumSymPreCycles cfg pos stop (u' + 1))]
         have htot : ((47 + bs2 + bs3 + bs4 + bs5 : Nat) : ℝ) =
           ((47 + bs3 + bs4 : Nat) : ℝ) + (bs2 : ℝ) + (bs5 : ℝ) := by push_cast; ring
         linarith,
      by rw [hTS_rec]
         have hov : ((48 + bs3 + bc4 : Nat) : ℝ) ≤ (enumSymPreCycles cfg pos stop (u' + 1) : ℝ) * Real.exp ch.c := by
           nlinarith [Nat.cast_nonneg (α := ℝ) (enumSymPreCycles cfg pos stop (u' + 1))]
         have htot : ((48 + bc2 + bs3 + bc4 + bc5 : Nat) : ℝ) =
           ((48 + bs3 + bc4 : Nat) : ℝ) + (bc2 : ℝ) + (bc5 : ℝ) := by push_cast; ring
         linarith,
      hpc5, hinv5, hfr_04.trans hfr5,
      fun bc h => hlm5 _ (hlm4 _ (hlm2 _ (Or.inl h))), hsl_04.trans hsl5,
      h30_5.trans (h30_4.trans (h30_3.trans (h30_2.trans h30_1))), hnorm5.trans hnorm2, ?_⟩
    intro w hw_ne hw_gt
    rcases lt_trichotomy (w uFin) 0 with hneg | hzero | hpos
    · -- `w (u'+1) < 0`: negate `w` by symmetry (`rvClearedNorm_neg`) and apply `hopt5`!
      let w' : Fin s → Int := fun i => -w i
      rw [← rvClearedNorm_neg sState pos stop ctx.stopLe w]
      exact hopt5 w' (fun t ht => by simp [w', hw_gt t ht]) (by dsimp [w', uFin] at hneg ⊢; omega)
    · -- `w (u'+1) = 0`: apply `hopt2`!
      have hw_gt' : ∀ t : Fin s, u' < t.val → w t = 0 := by
        intro t ht
        by_cases htu : t = uFin
        · subst htu; exact hzero
        · exact hw_gt t (by have : t.val ≠ u' + 1 := fun h => htu (Fin.ext h); omega)
      exact hnorm5.trans (hopt2 w hw_ne hw_gt')
    · -- `w (u'+1) > 0`: apply `hopt5` directly!
      exact hopt5 w hw_gt (by dsimp [uFin] at hpos ⊢; omega)

/-! ### Master Theorems `bkz_enum_at_profile`, `bkz_enum_at_profile_cap`, and `bkz_enum_at` -/

theorem bkz_enum_at_profile {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (ch : ChernoffProfile (stop - pos) (blockGsRatio sState pos stop ctx.stopLe))
    (hβ64 : cfg.beta ≤ 64)
    (treeUB : Nat)
    (htreeUB : Real.exp ch.c * chernoffTSR cfg pos stop ch.fZ ch.fP (stop - pos - 1) ≤ (treeUB : ℝ))
    {baseCells : Cell → Int} {words0 : BkzWord → Word}
    (hview : Controller64.NativeView (CellPlan64.project baseCells) sState)
    (hC1 : baseCells ⟨.constant, 1⟩ = 1)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_COMPUTE_WEIGHTS)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hStop : s0.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stop)
    (hS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hFound0 : s0.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 0)
    (hBaseReal0 : CellHeap64.Realizes s0 heap baseCells)
    (hWords0 : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words0 w) :
    ∃ (found : Bool) (zBest : Fin (stop - pos) → Int)
      (t : State) (steps cycles : Nat) (baseCells' : Cell → Int) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t steps cycles ∧
      steps ≤ enumCyclesBoundAt cfg treeUB ∧
      cycles ≤ enumCyclesBoundAt cfg treeUB ∧
      t.pc = pcAt (if found then IDX_INSERT_COPY_NEG else IDX_NO_IMPROVE) ∧
      CellHeap64.Realizes t heap baseCells' ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      (∀ c : Cell, c.kind ≠ .wide → baseCells' c = baseCells c) ∧
      PersistEq words0 words' ∧
      SlotsBelowEq heap 53 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s0.getReg .x30 ∧
      (∀ u : Fin (stop - pos), words' ⟨.bkzBestZ, u.val⟩ = BitVec.ofInt 64 (zBest u)) ∧
      zBest ≠ 0 ∧
      (∀ u : Fin (stop - pos), |zBest u| < (2 : Int) ^ 51) ∧
      (∀ w : Fin (stop - pos) → Int, w ≠ 0 →
        blockClearedNorm sState pos stop ctx.stopLe zBest ≤
          blockClearedNorm sState pos stop ctx.stopLe w) ∧
      (found = true →
        blockClearedNorm sState pos stop ctx.stopLe zBest <
          blockClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop)) ∧
      (found = false → zBest = blockUnit0 pos stop) := by
  have hs_ge2 := ctx.s_ge_two
  let s := stop - pos
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words0 :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal0 c hp | bkz _ => exact False.elim hl, hWords0⟩
  have hnat0 : HasNativeBase cells0 sState := ⟨hview, hC1⟩
  obtain ⟨s1, bs1, bc1, cells1, hcps1, hbs1, hbc1, hpc1, hreal1, hbnw1, hW1, _, hsl1, h29_1, h30_1⟩ :=
    blk03_computeWeights_at ctx hnat0 s0 hpc0 h29 hPos hStop hS hreal0
  obtain ⟨s2, bs2, bc2, cells2, words2, hcps2, hbs2, hbc2, hpc2, hreal2, hbnw2, hW2, hBud2, hParS2, hBZ2, hper2, hsl2, h29_2, h30_2⟩ :=
    blk04_budgetInit_at ctx (hnat0.of_nonWideEq hbnw1) hW1 s1 hpc1 (h29_1.trans h29)
      ((hsl1 SLOT_POS (by unfold SLOT_POS; omega)).trans hPos)
      ((hsl1 SLOT_S (by unfold SLOT_S; omega)).trans hS) hreal1
  obtain ⟨s3, hcps3, hpc3, hTop3, hU3, hreal3, hsl3, h29_3, h30_3⟩ :=
    blk05_enumInit_at ctx s2 hpc2 (h29_2.trans (h29_1.trans h29))
      ((hsl2 SLOT_S (by unfold SLOT_S; omega)).trans ((hsl1 SLOT_S (by unfold SLOT_S; omega)).trans hS)) hreal2
  let inc0 : EnumIncumbent sState pos stop ctx.stopLe := EnumIncumbent.init sState pos stop (by omega) ctx.stopLe
  have hsl_03_54 : SlotsBelowEq heap 54 s0 s3 := (hsl1.trans hsl2).trans hsl3
  have hs1_eq : s - 1 + 1 = s := by omega
  have hinv3 : EnumCommonInv ctx (s - 1) s (fun _ => 0) inc0 (liveWithInit (fun _ => False) s) cells2 words2 s3 := by
    refine ⟨hreal3, (hnat0.of_nonWideEq hbnw1).of_nonWideEq hbnw2,
      fun v hv => Or.inl (Or.inr ⟨rfl, hv⟩), Or.inr (Or.inl rfl),
      by rw [hs1_eq]; exact Or.inr (Or.inr rfl), hW2, hBud2,
      by rw [hs1_eq, rvSuffixNorm_top]; exact hParS2,
      by rw [hs1_eq, rvSuffixNorm_top]; exact (inc0.norm_pos ctx).le, hBZ2,
      fun t ht => absurd ht (by have := t.isLt; omega),
      (hsl_03_54 SLOT_POS (by unfold SLOT_POS; omega)).trans hPos,
      (hsl_03_54 SLOT_S (by unfold SLOT_S; omega)).trans hS,
      (hsl_03_54 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans hFound0,
      hU3, hTop3, h29_3.trans (h29_2.trans (h29_1.trans h29))⟩
  obtain ⟨s4, bs4, bc4, inc4, live4, cells4, words4, hcps4, hbs4, hbc4, hpc4, hinv4, hfr4, _, hsl4, h30_4, _, hopt4⟩ :=
    symSubtree_at ctx ch hβ64 (s - 1) (by omega) inc0 (liveWithInit (fun _ => False) s) cells2 words2 s3 hpc3 hinv3
  obtain ⟨s5, hcps5, hpc5, hreal5, hsl5, h29_5, h30_5⟩ :=
    blk12_enumBacktrack_done_at ctx s4 hpc4 hinv4.reg29 hinv4.slotS hinv4.slotU hinv4.realizes
  obtain ⟨s6, bs6, hcps6, hbs6, hpc6, hm6, h29_6, h30_6⟩ :=
    blk15_enumDone_at ctx inc4.found s5 hpc5 (h29_5.trans hinv4.reg29)
      ((hsl5 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans hinv4.slotFound)
  have hopt_block : ∀ w : Fin s → Int, w ≠ 0 →
      blockClearedNorm sState pos stop ctx.stopLe inc4.bestZ ≤
        blockClearedNorm sState pos stop ctx.stopLe w := by
    intro w hw_ne
    rw [← rvClearedNorm_le_iff sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe]
    exact hopt4 w hw_ne (fun t ht => absurd ht (by have := t.isLt; omega))
  have hlt_block : inc4.found = true →
      blockClearedNorm sState pos stop ctx.stopLe inc4.bestZ <
        blockClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
    intro hf
    rw [← rvClearedNorm_lt_iff sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe]
    exact inc4.bestZ_lt_of_found hf
  have hbest_51 : ∀ u : Fin s, |inc4.bestZ u| < (2 : Int) ^ 51 := fun u =>
    suffix_coord_lt_two_pow_51 ctx hβ64 0 inc4.bestZ (by rw [rvSuffixNorm_zero]; exact inc4.bestZ_le_init) u (Nat.zero_le _)
  have hbs4_nat : bs4 ≤ treeUB :=
    Nat.cast_le (α := ℝ).mp (hbs4.trans (by rw [mul_comm]; exact htreeUB))
  have hbc4_nat : bc4 ≤ treeUB :=
    Nat.cast_le (α := ℝ).mp (hbc4.trans (by rw [mul_comm]; exact htreeUB))
  have hreal6 := hreal5.of_mem_eq hm6
  refine ⟨inc4.found, inc4.bestZ, s6, _, _, fun c => cells4 (.base c), words4,
    ((((hcps1.trans hcps2).trans hcps3).trans hcps4).trans hcps5).trans hcps6,
    by unfold enumCyclesBoundAt; omega,
    by unfold enumCyclesBoundAt; omega,
    hpc6, hreal6.toBase, hreal6.wordVal,
    fun c hne => ((hbnw1.trans hbnw2).trans hfr4.baseNonWide) c hne,
    hper2.trans hfr4.persist,
    (((hsl_03_54.mono (by omega)).trans hsl4).trans (hsl5.mono (by omega))).trans (SlotsBelowEq.of_mem_eq hm6),
    h29_6.trans (h29_5.trans hinv4.reg29),
    h30_6.trans (h30_5.trans (h30_4.trans (h30_3.trans (h30_2.trans h30_1)))),
    hinv4.valBestZ, inc4.bestZ_ne, hbest_51, hopt_block, hlt_block, inc4.bestZ_eq_of_not_found⟩

/-- Convenience wrapper for uniform-node-cap `ChernoffProfile` bounds:
automatically derives `treeUB = 2 * enumNodeCapAt cfg pos stop * ch.nodeUB`! -/
theorem bkz_enum_at_profile_cap {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (ch : ChernoffProfile (stop - pos) (blockGsRatio sState pos stop ctx.stopLe))
    (hβ64 : cfg.beta ≤ 64)
    {baseCells : Cell → Int} {words0 : BkzWord → Word}
    (hview : Controller64.NativeView (CellPlan64.project baseCells) sState)
    (hC1 : baseCells ⟨.constant, 1⟩ = 1)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_COMPUTE_WEIGHTS)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hStop : s0.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stop)
    (hS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hFound0 : s0.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 0)
    (hBaseReal0 : CellHeap64.Realizes s0 heap baseCells)
    (hWords0 : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words0 w) :
    ∃ (found : Bool) (zBest : Fin (stop - pos) → Int)
      (t : State) (steps cycles : Nat) (baseCells' : Cell → Int) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t steps cycles ∧
      steps ≤ enumCyclesBoundAt cfg (2 * enumNodeCapAt cfg pos stop * ch.nodeUB) ∧
      cycles ≤ enumCyclesBoundAt cfg (2 * enumNodeCapAt cfg pos stop * ch.nodeUB) ∧
      t.pc = pcAt (if found then IDX_INSERT_COPY_NEG else IDX_NO_IMPROVE) ∧
      CellHeap64.Realizes t heap baseCells' ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      (∀ c : Cell, c.kind ≠ .wide → baseCells' c = baseCells c) ∧
      PersistEq words0 words' ∧
      SlotsBelowEq heap 53 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s0.getReg .x30 ∧
      (∀ u : Fin (stop - pos), words' ⟨.bkzBestZ, u.val⟩ = BitVec.ofInt 64 (zBest u)) ∧
      zBest ≠ 0 ∧
      (∀ u : Fin (stop - pos), |zBest u| < (2 : Int) ^ 51) ∧
      (∀ w : Fin (stop - pos) → Int, w ≠ 0 →
        blockClearedNorm sState pos stop ctx.stopLe zBest ≤
          blockClearedNorm sState pos stop ctx.stopLe w) ∧
      (found = true →
        blockClearedNorm sState pos stop ctx.stopLe zBest <
          blockClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop)) ∧
      (found = false → zBest = blockUnit0 pos stop) := by
  have hs_ge2 := ctx.s_ge_two
  have htree : Real.exp ch.c * chernoffTSR cfg pos stop ch.fZ ch.fP (stop - pos - 1) ≤
      ((2 * enumNodeCapAt cfg pos stop * ch.nodeUB : Nat) : ℝ) := by
    have hSR := chernoffTSR_le_mul_SR (cfg := cfg) (pos := pos) (stop := stop)
      ctx.cfgValid.2.1 (by omega) (ctx.stopLe.trans ctx.kLe)
      ch.hfZ_nn ch.hfP_nn (stop - pos - 1) (by omega)
    have h1 := mul_le_mul_of_nonneg_left hSR (Real.exp_pos ch.c).le
    have h2 : Real.exp ch.c * (2 * (enumNodeCapAt cfg pos stop : ℝ) * chernoffSR ch.fZ ch.fP (stop - pos - 1)) =
        (2 * (enumNodeCapAt cfg pos stop : ℝ)) * (Real.exp ch.c * chernoffSR ch.fZ ch.fP (stop - pos - 1)) := by ring
    have h3 := mul_le_mul_of_nonneg_left ch.hnodeUB (by positivity : (0 : ℝ) ≤ 2 * (enumNodeCapAt cfg pos stop : ℝ))
    push_cast
    linarith
  exact bkz_enum_at_profile ctx ch hβ64 (2 * enumNodeCapAt cfg pos stop * ch.nodeUB) htree
    hview hC1 s0 hpc0 h29 hPos hStop hS hFound0 hBaseReal0 hWords0

/-- Backwards-compatible wrapper for LLL-only `ChernoffSpec bLim` (with `stop - pos ≤ bLim`). -/
theorem bkz_enum_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop bLim : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState) (ch : ChernoffSpec bLim)
    (hsLim : stop - pos ≤ bLim)
    (hβ64 : cfg.beta ≤ 64)
    (treeUB : Nat)
    (htreeUB : Real.exp (ch.c : ℝ) * (chernoffTS cfg pos stop ch.fZ ch.fP (stop - pos - 1) : ℝ) ≤ (treeUB : ℝ))
    {baseCells : Cell → Int} {words0 : BkzWord → Word}
    (hview : Controller64.NativeView (CellPlan64.project baseCells) sState)
    (hC1 : baseCells ⟨.constant, 1⟩ = 1)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_COMPUTE_WEIGHTS)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hStop : s0.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stop)
    (hS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hFound0 : s0.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 0)
    (hBaseReal0 : CellHeap64.Realizes s0 heap baseCells)
    (hWords0 : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words0 w) :
    ∃ (found : Bool) (zBest : Fin (stop - pos) → Int)
      (t : State) (steps cycles : Nat) (baseCells' : Cell → Int) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t steps cycles ∧
      steps ≤ enumCyclesBoundAt cfg treeUB ∧
      cycles ≤ enumCyclesBoundAt cfg treeUB ∧
      t.pc = pcAt (if found then IDX_INSERT_COPY_NEG else IDX_NO_IMPROVE) ∧
      CellHeap64.Realizes t heap baseCells' ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      (∀ c : Cell, c.kind ≠ .wide → baseCells' c = baseCells c) ∧
      PersistEq words0 words' ∧
      SlotsBelowEq heap 53 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s0.getReg .x30 ∧
      (∀ u : Fin (stop - pos), words' ⟨.bkzBestZ, u.val⟩ = BitVec.ofInt 64 (zBest u)) ∧
      zBest ≠ 0 ∧
      (∀ u : Fin (stop - pos), |zBest u| < (2 : Int) ^ 51) ∧
      (∀ w : Fin (stop - pos) → Int, w ≠ 0 →
        blockClearedNorm sState pos stop ctx.stopLe zBest ≤
          blockClearedNorm sState pos stop ctx.stopLe w) ∧
      (found = true →
        blockClearedNorm sState pos stop ctx.stopLe zBest <
          blockClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop)) ∧
      (found = false → zBest = blockUnit0 pos stop) := by
  have hs_ge2 := ctx.s_ge_two
  let prof := ch.toProfile (by omega) hsLim (fun u hu => blockGsRatio_lll_pow ctx u hu)
  have htree' : Real.exp prof.c * chernoffTSR cfg pos stop prof.fZ prof.fP (stop - pos - 1) ≤ (treeUB : ℝ) := by
    dsimp only [prof, ChernoffSpec.toProfile]
    rw [chernoffTSR_of_rat]
    exact htreeUB
  exact bkz_enum_at_profile ctx prof hβ64 treeUB htree'
    hview hC1 s0 hpc0 h29 hPos hStop hS hFound0 hBaseReal0 hWords0

#print axioms zigzagSubtree_at
#print axioms symSubtree_at
#print axioms bkz_enum_at_profile
#print axioms bkz_enum_at_profile_cap
#print axioms bkz_enum_at

end HermiteSVP.Bkz.EnumExecution
