import Submission.Bkz.BkzW3MathBridge
import Submission.W4.W4LllPrefix
import Submission.W4.W4LllSuffix
import Submission.Bkz.BkzSlideDualFastCheck
import Submission.Bkz.BkzW3ControlBlocks

/-!
# End-to-End Wave-3 Recursive `SlideDual` / `DualSlide` Coroutine (`bkzImage cfg`, `w3Mode = true`)

Composes the full Wave-3 RV64IM coroutine (`8545` instructions, `34180` bytes) end-to-end:
1. **Section 1 — Limb Helpers, Tight `hlResetFuel`, Coordinate Bounds, Primal Insert Lift, & Invariants**:
   - `hlLimbsAt_add_two_le_det`: proves `hlLimbsAt maxDim stop + 2 ≤ detLimbBound cfg` unconditionally
     for all `1 ≤ maxDim ≤ 1024`, `stop ≤ maxDim ≤ cfg.maxDim`, enabling tight `L_dual = L0 + 2`
     throughout `blk36_dualBackSub_at` and `blk39_w3EnumDone_at`.
   - `hlResetFuel1` / `hlResetFuel3`: tight Hadamard-LLL determinant-drop fuel (4×–23× tighter than
     the naive `2196 * maxDim` bound!).
   - `W3CoreInv` and `W3SubRel` (with `outside_span_or_drop` and `target_span_or_drop`, closed under
     composition and powering Barrier Domino Induction across Phases 0–3).
2. **Section 2 — Unified Direct Solver (`w3_direct_step_at`, `w3_direct_repeat_at`, `w3_direct_launch_at`)**:
   - Handles BOTH `mode = false` (Primal) and `mode = true` (Dual), BOTH `rep = false` and `rep = true`,
     and BOTH Level-0 Direct (`s ≤ cfg.betaLvl1 ≤ 64`, `Y = 13500`) and Phase-4 Final Direct
     (`s ≤ 90`, `SlideDualCert`, `Y = 64`), with `postInsert_primal_halfExp_544` / `postInsert_dual_halfExp_544`.
3. **Section 3 — Parametric `SlideDual` / `DualSlide` Frame Coroutine (`w3_frame_run_at`)**:
   - Proves Barrier Domino Induction (Phases 0 → 1 → 2 → 3 → trim → Phase 4 final direct) once for
     both `mode = 0` (`SlideDual`) and `mode = 1` (`DualSlide`), instantiated at Level-1 (`b1 = cfg.betaLvl1`)
     and Level-2 (`b1 = cfg.betaLvl2`).
4. **Section 4 — Progressive Outer Loop (`0 ≤ cfg.tours1 < cfg.tours`), `w3_execute_at`, & `w3_prefix_certificate`**:
   - Unified master theorem supporting BOTH Global BKZ (`tours1 > 0, tours > tours1`) AND Exact SVP
     (`tours1 = 0, tours = 1, beta = maxDim`).
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz.W3Coroutine

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll ControlLoop64 StraightExecution CellLayout64 CellHeap64 CellControl64
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Encode HermiteSVP.Bkz.Layout
open HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution HermiteSVP.Bkz.Chernoff
open HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Bkz.SlideDualFastCheck HermiteSVP.Bkz.DualEnumModel HermiteSVP.Bkz.DualSvp
open HermiteSVP.Bkz.DualInsert
open HermiteSVP.Bkz.W2Global HermiteSVP.Bkz.W2GlobalBlocks HermiteSVP.Bkz.W2GlobalCoroutine
open HermiteSVP.Bkz.W3LiveState HermiteSVP.Bkz.W3Macros HermiteSVP.Bkz.W3DualModel
open HermiteSVP.Bkz.W3DualPrep HermiteSVP.Bkz.W3DualInsert HermiteSVP.Bkz.W3ControlBlocks
open HermiteSVP.Bkz.W3MathBridge

/-! ## Section 1: Limb Helpers, Tight Reset Fuel, Coord Bounds, Primal Insert Lift, & Invariants -/

/-- Tight `hlLimbsAt maxDim stop + 2 ≤ detLimbBound cfg` for all `1 ≤ maxDim ≤ 1024`,
`stop ≤ maxDim ≤ cfg.maxDim`. -/
theorem hlLimbsAt_add_two_le_det {maxDim stop : Nat} {cfg : BkzConfig}
    (hm1 : 1 ≤ maxDim) (hm1024 : maxDim ≤ 1024)
    (hstop : stop ≤ maxDim) (hdim : maxDim ≤ cfg.maxDim) :
    hlLimbsAt maxDim stop + 2 ≤ detLimbBound cfg := by
  unfold hlLimbsAt detLimbBound
  dsimp only
  refine le_trans (Nat.add_le_add_right (Nat.min_le_right _ _) 2) ?_
  have hbits : riscvDimensionEntryBits maxDim ≤ 272 := by
    unfold riscvDimensionEntryBits BASIS_ROUNDING_BITS BASIS_DIMENSION_DIVISOR
    have hq : maxDim ⌈/⌉ 4 ≤ 256 :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).mpr (by omega)
    omega
  have hlog : maxDim.log2 ≤ 10 := by
    have hlt : maxDim < 2 ^ 11 := by omega
    exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr hlt)
  have hbase : 2 * riscvDimensionEntryBits maxDim + (maxDim.log2 + 1) ≤ 555 := by omega
  have hterm1 : stop * (2 * riscvDimensionEntryBits maxDim + (maxDim.log2 + 1)) ≤ 555 * maxDim := by
    calc stop * (2 * riscvDimensionEntryBits maxDim + (maxDim.log2 + 1))
        ≤ maxDim * 555 := Nat.mul_le_mul hstop hbase
      _ = 555 * maxDim := Nat.mul_comm _ _
  have hterm2 : (5 * stop * (maxDim - stop) + 22) / 23 ≤ 223 * maxDim + 1 := by
    have h1 : 5 * stop * (maxDim - stop) ≤ 5120 * maxDim := by
      have hs : stop ≤ maxDim := hstop
      have hd : maxDim - stop ≤ 1024 := by omega
      calc 5 * stop * (maxDim - stop)
          = stop * (5 * (maxDim - stop)) := by ring
        _ ≤ maxDim * 5120 := Nat.mul_le_mul hs (by omega)
        _ = 5120 * maxDim := Nat.mul_comm _ _
    omega
  have hnum : stop * (2 * riscvDimensionEntryBits maxDim + (maxDim.log2 + 1)) +
      (5 * stop * (maxDim - stop) + 22) / 23 + 1 ≤ 778 * maxDim + 2 := by omega
  have hdiv : (stop * (2 * riscvDimensionEntryBits maxDim + (maxDim.log2 + 1)) +
      (5 * stop * (maxDim - stop) + 22) / 23 + 1) / 32 ≤ (778 * maxDim + 2) / 32 :=
    Nat.div_le_div_right hnum
  have hcmp : (778 * maxDim + 2) / 32 + 2 ≤ (1098 * cfg.maxDim) / 32 := by
    have h1 : 778 * maxDim + 2 + 64 ≤ 1098 * cfg.maxDim := by omega
    omega
  omega

/-- Tight monotonicity of `hlLimbsAt` copied into public scope for `BkzW3Coroutine`. -/
theorem w3_hlLimbsAt_mono {maxDim s₁ s₂ : Nat} (h12 : s₁ ≤ s₂) (h2m : s₂ ≤ maxDim) :
    hlLimbsAt maxDim s₁ ≤ hlLimbsAt maxDim s₂ := by
  unfold hlLimbsAt; dsimp only
  refine min_le_min (Nat.add_le_add_right (Nat.div_le_div_right (c := 32) (Nat.mul_le_mul_left 1098 h12)) 1) ?_
  let bits := riscvDimensionEntryBits maxDim
  let base := 2 * bits + (maxDim.log2 + 1)
  have hbits : 16 ≤ bits := by unfold bits riscvDimensionEntryBits BASIS_ROUNDING_BITS; omega
  have hbase : 32 ≤ base := by dsimp [base]; omega
  have h1 : s₁ * base + (5 * s₁ * (maxDim - s₁) + 22) / 23 ≤ s₂ * base + (5 * s₂ * (maxDim - s₂) + 22) / 23 := by
    have hdiff_nat : 5 * s₁ * (maxDim - s₁) ≤ 5 * s₂ * (maxDim - s₂) + 23 * ((s₂ - s₁) * base) := by
      rw [Nat.mul_assoc 5 s₁, Nat.mul_assoc 5 s₂]
      by_cases hle : s₁ * (maxDim - s₁) ≤ s₂ * (maxDim - s₂)
      · exact (Nat.mul_le_mul_left 5 hle).trans (Nat.le_add_right _ _)
      · have hsub : s₁ * (maxDim - s₁) ≤ s₂ * (maxDim - s₂) + (s₂ - s₁) * maxDim := by
          have hs1_le : s₁ * s₁ ≤ s₁ * maxDim := Nat.mul_le_mul_left s₁ (h12.trans h2m)
          have h1 : s₁ * (maxDim - s₁) + s₁ * s₁ = s₁ * maxDim := by
            rw [Nat.mul_sub_left_distrib, Nat.sub_add_cancel hs1_le]
          have h2 : s₂ * (maxDim - s₂) + s₂ * s₂ = s₂ * maxDim := by
            rw [Nat.mul_sub_left_distrib, Nat.sub_add_cancel (Nat.mul_le_mul_left s₂ h2m)]
          have h3 : s₁ * maxDim + (s₂ - s₁) * maxDim = s₂ * maxDim := by
            rw [← Nat.add_mul, Nat.add_sub_of_le h12]
          have hsq_diff : s₂ * s₂ ≤ s₁ * s₁ + 2 * ((s₂ - s₁) * maxDim) := by
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
            rw [Nat.add_sub_cancel_left]
            have h2m' : s₁ + (s₁ + d) ≤ 2 * maxDim := by omega
            calc (s₁ + d) * (s₁ + d)
                = s₁ * s₁ + d * (s₁ + (s₁ + d)) := by ring
              _ ≤ s₁ * s₁ + d * (2 * maxDim) := Nat.add_le_add_left (Nat.mul_le_mul_left d h2m') _
              _ = s₁ * s₁ + 2 * (d * maxDim) := by ring
          omega
        have h_bm : 5 * maxDim ≤ 23 * base := by
          have hq : maxDim ≤ 4 * (maxDim ⌈/⌉ BASIS_DIMENSION_DIVISOR) :=
            (gc_mul_ceilDiv (by decide : 0 < BASIS_DIMENSION_DIVISOR)).le_u_l maxDim
          have hb : maxDim ≤ 4 * bits := by unfold bits riscvDimensionEntryBits BASIS_ROUNDING_BITS; omega
          have h2b : 2 * bits ≤ base := by dsimp [base]; omega
          omega
        calc 5 * (s₁ * (maxDim - s₁))
            ≤ 5 * (s₂ * (maxDim - s₂) + (s₂ - s₁) * maxDim) := Nat.mul_le_mul_left 5 hsub
          _ = 5 * (s₂ * (maxDim - s₂)) + (s₂ - s₁) * (5 * maxDim) := by ring
          _ ≤ 5 * (s₂ * (maxDim - s₂)) + (s₂ - s₁) * (23 * base) := Nat.add_le_add_left (Nat.mul_le_mul_left _ h_bm) _
          _ = 5 * (s₂ * (maxDim - s₂)) + 23 * ((s₂ - s₁) * base) := by ring
    have hdiv := Nat.div_le_div_right (c := 23) (show 5 * s₁ * (maxDim - s₁) + 22 ≤ 5 * s₂ * (maxDim - s₂) + 22 + 23 * ((s₂ - s₁) * base) by omega)
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 23)] at hdiv
    have hsb : s₁ * base + (s₂ - s₁) * base = s₂ * base := by rw [← Nat.add_mul, Nat.add_sub_of_le h12]
    omega
  exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add_right h1 1)) 1

theorem w3_enumCyclesBoundOf_mono_L {cfg : BkzConfig} {L₁ L₂ nodeUB : Nat} (h : L₁ ≤ L₂) :
    enumCyclesBoundOf cfg L₁ nodeUB ≤ enumCyclesBoundOf cfg L₂ nodeUB := by
  unfold enumCyclesBoundOf enumNodeCycles
  have h07 : blk07CyclesBound cfg L₁ ≤ blk07CyclesBound cfg L₂ := by
    unfold blk07CyclesBound blk07BodyBound; gcongr
  have h08 : blk08CyclesBound L₁ ≤ blk08CyclesBound L₂ := by
    unfold blk08CyclesBound; dsimp only; gcongr
  have h09 : blk09CyclesBound cfg L₁ ≤ blk09CyclesBound cfg L₂ := by
    unfold blk09CyclesBound; dsimp only; gcongr
  have h10 : blk10CyclesBound cfg L₁ ≤ blk10CyclesBound cfg L₂ := by
    unfold blk10CyclesBound; dsimp only; gcongr
  have h13 : blk13CyclesBound L₁ ≤ blk13CyclesBound L₂ := by unfold blk13CyclesBound; omega
  have h14 : blk14CyclesBound L₁ ≤ blk14CyclesBound L₂ := by unfold blk14CyclesBound; omega
  gcongr

theorem w3_enumCyclesBoundOf_mono_node {cfg : BkzConfig} {L n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    enumCyclesBoundOf cfg L n₁ ≤ enumCyclesBoundOf cfg L n₂ := by
  unfold enumCyclesBoundOf; gcongr

/-- Tight 1-determinant and 3-determinant `(99/100)`-drop fuels using `hlLimbsAt maxDim maxDim`
(4× tighter at `dim-1024`, 23× tighter at `dim-96`!). -/
def hlResetFuel1 (maxDim : Nat) : Nat := 69 * (32 * hlLimbsAt maxDim maxDim)
def hlResetFuel3 (maxDim : Nat) : Nat := 69 * (96 * hlLimbsAt maxDim maxDim)

private theorem pow99_69_mul_2_lt' : 99 ^ 69 * 2 < 100 ^ 69 := by decide

private theorem pow99_69_mul_pow2_lt (B : Nat) (hB : 0 < B) :
    99 ^ (69 * B) * 2 ^ B < 100 ^ (69 * B) := by
  rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.pow_lt_pow_left pow99_69_mul_2_lt' (by omega)

theorem hl_det1_init_reset_fuel {maxDim p k r : Nat}
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim) (hr : r ≤ k)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (sState : Hex.Internal.LLLState k k) (hbound : TargetBounds.Boundary sState)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    (hfull : Hex.GramSchmidt.Int.gramDet sState.b k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl) :
    99 ^ hlResetFuel1 maxDim * Hex.GramSchmidt.Int.gramDet sState.b r hr < 100 ^ hlResetFuel1 maxDim := by
  have hd_lt := det_natAbs_lt_hlLimbs hk1 hkp hp le_rfl basis hinput sState hbound hred hfull ⟨r, by omega⟩ hr
  have hd_eq : ((sState.d.get ⟨r, by omega⟩ : Int)).natAbs = Hex.GramSchmidt.Int.gramDet sState.b r hr := by
    rw [hbound.valid.d_eq r (Nat.lt_succ_of_le hr)]; simp
  rw [hd_eq] at hd_lt
  have hmono : hlLimbsAt maxDim k ≤ hlLimbsAt maxDim maxDim := w3_hlLimbsAt_mono (hkp.trans hp) le_rfl
  have hd_lt' : Hex.GramSchmidt.Int.gramDet sState.b r hr < 2 ^ (32 * hlLimbsAt maxDim maxDim) :=
    lt_of_lt_of_le hd_lt (Nat.pow_le_pow_right (by decide) (by omega))
  have hB : 0 < 32 * hlLimbsAt maxDim maxDim := by have := hlLimbsAt_pos maxDim maxDim; omega
  calc 99 ^ hlResetFuel1 maxDim * Hex.GramSchmidt.Int.gramDet sState.b r hr
      < 99 ^ (69 * (32 * hlLimbsAt maxDim maxDim)) * 2 ^ (32 * hlLimbsAt maxDim maxDim) :=
        Nat.mul_lt_mul_of_pos_left hd_lt' (Nat.pow_pos (by decide))
    _ < 100 ^ (69 * (32 * hlLimbsAt maxDim maxDim)) := pow99_69_mul_pow2_lt _ hB

theorem hl_det3_init_reset_fuel {maxDim p k r1 r2 r3 : Nat}
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim) (hr1 : r1 ≤ k) (hr2 : r2 ≤ k) (hr3 : r3 ≤ k)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (sState : Hex.Internal.LLLState k k) (hbound : TargetBounds.Boundary sState)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    (hfull : Hex.GramSchmidt.Int.gramDet sState.b k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl) :
    99 ^ hlResetFuel3 maxDim *
      (Hex.GramSchmidt.Int.gramDet sState.b r1 hr1 *
       Hex.GramSchmidt.Int.gramDet sState.b r2 hr2 *
       Hex.GramSchmidt.Int.gramDet sState.b r3 hr3) < 100 ^ hlResetFuel3 maxDim := by
  have hmono : hlLimbsAt maxDim k ≤ hlLimbsAt maxDim maxDim := w3_hlLimbsAt_mono (hkp.trans hp) le_rfl
  have hlt1 : ∀ r (hr : r ≤ k), Hex.GramSchmidt.Int.gramDet sState.b r hr < 2 ^ (32 * hlLimbsAt maxDim maxDim) := fun r hr => by
    have hd := det_natAbs_lt_hlLimbs hk1 hkp hp le_rfl basis hinput sState hbound hred hfull ⟨r, by omega⟩ hr
    rw [hbound.valid.d_eq r (Nat.lt_succ_of_le hr)] at hd
    exact lt_of_lt_of_le (by simpa using hd) (Nat.pow_le_pow_right (by decide) (by omega))
  have h12 : Hex.GramSchmidt.Int.gramDet sState.b r1 hr1 * Hex.GramSchmidt.Int.gramDet sState.b r2 hr2 <
      2 ^ (32 * hlLimbsAt maxDim maxDim) * 2 ^ (32 * hlLimbsAt maxDim maxDim) :=
    Nat.mul_lt_mul'' (hlt1 r1 hr1) (hlt1 r2 hr2)
  have h123 : Hex.GramSchmidt.Int.gramDet sState.b r1 hr1 * Hex.GramSchmidt.Int.gramDet sState.b r2 hr2 *
      Hex.GramSchmidt.Int.gramDet sState.b r3 hr3 < 2 ^ (96 * hlLimbsAt maxDim maxDim) := by
    have hmul := Nat.mul_lt_mul'' h12 (hlt1 r3 hr3)
    have hpow : 2 ^ (32 * hlLimbsAt maxDim maxDim) * 2 ^ (32 * hlLimbsAt maxDim maxDim) *
        2 ^ (32 * hlLimbsAt maxDim maxDim) = 2 ^ (96 * hlLimbsAt maxDim maxDim) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rwa [hpow] at hmul
  have hB : 0 < 96 * hlLimbsAt maxDim maxDim := by have := hlLimbsAt_pos maxDim maxDim; omega
  calc 99 ^ hlResetFuel3 maxDim *
        (Hex.GramSchmidt.Int.gramDet sState.b r1 hr1 *
         Hex.GramSchmidt.Int.gramDet sState.b r2 hr2 *
         Hex.GramSchmidt.Int.gramDet sState.b r3 hr3)
      < 99 ^ (69 * (96 * hlLimbsAt maxDim maxDim)) * 2 ^ (96 * hlLimbsAt maxDim maxDim) :=
        Nat.mul_lt_mul_of_pos_left h123 (Nat.pow_pos (by decide))
    _ < 100 ^ (69 * (96 * hlLimbsAt maxDim maxDim)) := pow99_69_mul_pow2_lt _ hB

theorem reset_fuel_drop_triple {a0 a1 b0 b1 c0 c1 : Nat}
    (ha0 : 0 < a0) (hb0 : 0 < b0) (hc0 : 0 < c0)
    (ha : a1 ≤ a0) (hb : b1 ≤ b0) (hc : c1 ≤ c0)
    (hdrop : 100 * a1 < 99 * a0 ∨ 100 * b1 < 99 * b0 ∨ 100 * c1 < 99 * c0) :
    100 * (a1 * b1 * c1) < 99 * (a0 * b0 * c0) := by
  rcases hdrop with h | h | h
  · exact reset_fuel_drop_prod (Nat.mul_pos ha0 hb0) hc0 (Nat.mul_le_mul ha hb) hc
      (Or.inl (reset_fuel_drop_prod ha0 hb0 ha hb (Or.inl h)))
  · exact reset_fuel_drop_prod (Nat.mul_pos ha0 hb0) hc0 (Nat.mul_le_mul ha hb) hc
      (Or.inl (reset_fuel_drop_prod ha0 hb0 ha hb (Or.inr h)))
  · exact reset_fuel_drop_prod (Nat.mul_pos ha0 hb0) hc0 (Nat.mul_le_mul ha hb) hc (Or.inr h)

/-- Helper: `Controller64.NativeView` + `constOne` directly yields `HasNativeBase`. -/
theorem hasNativeBase_of_nativeView {k : Nat} {cells : AnyCell → Int} {sState : Hex.Internal.LLLState k k}
    (hview : Controller64.NativeView (CellPlan64.project (fun c => cells (.base c))) sState)
    (hconst : cells (.base constantOne) = 1) :
    HasNativeBase cells sState :=
  ⟨hview, hconst⟩

theorem hasBasisMat_of_nativeView {k : Nat} {cells : AnyCell → Int} {sState : Hex.Internal.LLLState k k}
    (hview : Controller64.NativeView (CellPlan64.project (fun c => cells (.base c))) sState) :
    HasBasisMat k sState.b cells := fun r c => hview.basis r c

theorem nativeView_of_baseNonWideEq {k : Nat} {cells1 cells2 : AnyCell → Int}
    {sState : Hex.Internal.LLLState k k}
    (hbnw : BaseNonWideEq cells1 cells2)
    (hview : Controller64.NativeView (CellPlan64.project (fun c => cells1 (.base c))) sState) :
    Controller64.NativeView (CellPlan64.project (fun c => cells2 (.base c))) sState :=
  ⟨fun i j => (hbnw ⟨.basis, 1024 * i.val + j.val⟩ (by intro h; cases h)).trans (hview.basis i j),
   fun i j hlt => (hbnw ⟨.nu, 1024 * i.val + j.val⟩ (by intro h; cases h)).trans (hview.coefficient i j hlt),
   fun j => (hbnw ⟨.determinant, j.val⟩ (by intro h; cases h)).trans (hview.determinant j)⟩

/-- Coordinate bound from `projectedNormSq B pos stop z ≤ projectedNormSq B pos stop (blockUnit0 pos stop)`
and `∀ t, 1 / Y^2 ≤ blockGsRatio sState pos stop hstop t.val`. -/
theorem primal_coord_bound_of_Y' {k pos stop : Nat}
    (hpos : pos < stop) (hstop : stop ≤ k)
    (sState : Hex.Internal.LLLState k k) (hvalid : sState.Valid) (hind : sState.b.independent)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    (Y : ℚ) (hY : 0 < Y)
    (hgs : ∀ t : Fin (stop - pos), (1 : ℝ) / (Y : ℝ) ^ 2 ≤ blockGsRatio sState pos stop hstop t.val)
    {z : Fin (stop - pos) → Int}
    (hle : mClearedNorm (primalModel sState pos stop (by omega) hstop) z ≤
      mClearedNorm (primalModel sState pos stop (by omega) hstop) (mUnit0 (stop - pos))) :
    ∀ u : Fin (stop - pos), ((|z u| : Int) : ℚ) ≤ Y * ((3 : ℚ) / 2) ^ (stop - pos - 1 - u.val) := by
  let s := stop - pos
  have hproj_le : projectedNormSq sState.b pos stop z ≤
      projectedNormSq sState.b pos stop (blockUnit0 pos stop) := by
    have h1 : rvClearedNorm sState pos stop hstop z ≤
        rvClearedNorm sState pos stop hstop (blockUnit0 pos stop) := by
      simpa only [mClearedNorm_primal, mUnit0_eq_blockUnit0] using hle
    have h2 : blockClearedNorm sState pos stop hstop z ≤
        blockClearedNorm sState pos stop hstop (blockUnit0 pos stop) :=
      (rvClearedNorm_le_iff sState hvalid hind pos stop hstop z (blockUnit0 pos stop)).mp h1
    have hP := blockProd_pos sState hvalid hind pos stop hstop
    have hq : (blockClearedNorm sState pos stop hstop z : ℚ) ≤
        (blockClearedNorm sState pos stop hstop (blockUnit0 pos stop) : ℚ) := by exact_mod_cast h2
    rw [bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind pos stop hstop,
        bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind pos stop hstop,
        ← projectedNormSq_eq_projBlockNormSq sState.b pos stop (by omega) hstop,
        ← projectedNormSq_eq_projBlockNormSq sState.b pos stop (by omega) hstop] at hq
    have hPQ : (0 : ℚ) < (blockProd sState pos stop hstop : ℚ) := by exact_mod_cast hP
    nlinarith only [hq, hPQ]
  have hu0_eq : projectedNormSq sState.b pos stop (blockUnit0 pos stop) =
      ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq := by
    rw [projectedNormSq_eq_upperTriangular sState.b pos stop hpos hstop (blockUnit0 pos stop)]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin s)]
    · have htail : ∀ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin s),
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
            ⟨pos + t.val, by omega⟩ ⟨pos + 0, by omega⟩ * (blockUnit0 pos stop t : ℚ) = 0 := by
        intro t ht
        have hpos_t : 0 < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
        simp [blockUnit0, Nat.ne_of_gt hpos_t]
      rw [Finset.sum_eq_zero htail]
      simp [blockUnit0]
    · intro u _ hu0
      have hpos_u : 0 < u.val := Nat.pos_of_ne_zero fun h => hu0 (Fin.ext h)
      have htail : ∀ t ∈ Finset.Ioi u,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
            ⟨pos + t.val, by omega⟩ ⟨pos + u.val, by omega⟩ * (blockUnit0 pos stop t : ℚ) = 0 := by
        intro t ht
        have hlt : u.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
        simp [blockUnit0, show t.val ≠ 0 by omega]
      rw [Finset.sum_eq_zero htail]
      simp [blockUnit0, Nat.ne_of_gt hpos_u]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hu0_eq, projectedNormSq_eq_upperTriangular sState.b pos stop hpos hstop z] at hproj_le
  -- Each orthogonal coordinate `y_t = z t + ∑_{r > t} μ_{pos+r, pos+t} * z r` satisfies `|y_t| ≤ Y`
  let yVal : Fin s → ℚ := fun t =>
    (z t : ℚ) + ∑ r ∈ Finset.Ioi t,
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
        ⟨pos + r.val, by omega⟩ ⟨pos + t.val, by omega⟩ * (z r : ℚ)
  have hy_bound : ∀ t : Fin s, |yVal t| ≤ Y := by
    intro t
    have hterm : (yVal t) ^ 2 * ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + t.val, by omega⟩).normSq ≤
        ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq :=
      (Finset.single_le_sum
        (f := fun u : Fin s => (yVal u) ^ 2 * ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + u.val, by omega⟩).normSq)
        (fun u _ => mul_nonneg (sq_nonneg _) (gso_normSq_pos sState.b hind ⟨pos + u.val, by omega⟩).le)
        (Finset.mem_univ t)).trans hproj_le
    have hgr := hgs t
    rw [blockGsRatio_eq_gramDet sState hvalid hind pos stop hpos hstop t.val t.isLt] at hgr
    have hgt := gso_normSq_eq_div_gramDet sState.b hind ⟨pos + t.val, by omega⟩
    have hg0 := gso_normSq_eq_div_gramDet sState.b hind ⟨pos, by omega⟩
    have hratio_eq : ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + t.val, by omega⟩).normSq /
        ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq =
        ((Hex.GramSchmidt.Int.gramDet sState.b (pos + t.val + 1) (by omega) : ℚ) /
          (Hex.GramSchmidt.Int.gramDet sState.b (pos + t.val) (by omega) : ℚ)) /
        ((Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℚ) /
          (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℚ)) := by
      rw [hgt, hg0]
    have hgrQ : (1 : ℚ) / Y ^ 2 ≤
        ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + t.val, by omega⟩).normSq /
        ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq := by
      have hcast : ((1 : ℚ) / Y ^ 2 : ℝ) ≤
          ((((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + t.val, by omega⟩).normSq /
            ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq : ℚ) : ℝ) := by
        rw [hratio_eq]; push_cast; exact hgr
      exact_mod_cast hcast
    have hg0_pos : 0 < ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq :=
      gso_normSq_pos sState.b hind ⟨pos, by omega⟩
    have hgt_pos : 0 < ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + t.val, by omega⟩).normSq :=
      gso_normSq_pos sState.b hind ⟨pos + t.val, by omega⟩
    have hsq : (yVal t) ^ 2 ≤ Y ^ 2 := by
      have h1 : ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq /
          ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + t.val, by omega⟩).normSq ≤ Y ^ 2 := by
        rw [div_le_iff₀ hgt_pos]
        rw [div_le_div_iff₀ (sq_pos_of_pos hY) hg0_pos] at hgrQ
        linarith
      have h2 : (yVal t) ^ 2 ≤ ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq /
          ((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + t.val, by omega⟩).normSq :=
        (le_div_iff₀ hgt_pos).mpr hterm
      exact h2.trans h1
    have habs_sq : |yVal t| ^ 2 ≤ Y ^ 2 := by rw [sq_abs]; exact hsq
    nlinarith only [habs_sq, abs_nonneg (yVal t), hY]
  have hmu_half : ∀ r t : Fin s, t < r →
      |Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
        ⟨pos + r.val, by omega⟩ ⟨pos + t.val, by omega⟩| ≤ (1 : ℚ) / 2 := by
    intro r t hlt
    have hsr := hred.1 (pos + r.val) (pos + t.val) (by omega) (by omega)
    dsimp only at hsr
    have hsq : |Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
        ⟨pos + r.val, by omega⟩ ⟨pos + t.val, by omega⟩| ^ 2 ≤ ((1 : ℚ) / 2) ^ 2 := by
      rw [sq_abs, sq, sq]; exact hsr
    nlinarith only [hsq, abs_nonneg (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
        ⟨pos + r.val, by omega⟩ ⟨pos + t.val, by omega⟩)]
  have hind_d : ∀ d (u : Fin s), s - 1 - u.val = d → ((|z u| : Int) : ℚ) ≤ Y * ((3 : ℚ) / 2) ^ d := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro u hdu
      have hzu : (z u : ℚ) = yVal u - ∑ r ∈ Finset.Ioi u,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
            ⟨pos + r.val, by omega⟩ ⟨pos + u.val, by omega⟩ * (z r : ℚ) := by
        dsimp only [yVal]; ring
      have htri : |(z u : ℚ)| ≤ |yVal u| +
          |∑ r ∈ Finset.Ioi u,
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
              ⟨pos + r.val, by omega⟩ ⟨pos + u.val, by omega⟩ * (z r : ℚ)| := by
        rw [hzu]; exact abs_sub _ _
      have htail : |∑ r ∈ Finset.Ioi u,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
            ⟨pos + r.val, by omega⟩ ⟨pos + u.val, by omega⟩ * (z r : ℚ)| ≤
          Y * (((3 : ℚ) / 2) ^ d - 1) := by
        have h1 := Finset.abs_sum_le_sum_abs (s := Finset.Ioi u)
          (f := fun r => Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
            ⟨pos + r.val, by omega⟩ ⟨pos + u.val, by omega⟩ * (z r : ℚ))
        have hterm : ∀ r ∈ Finset.Ioi u,
            |Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
              ⟨pos + r.val, by omega⟩ ⟨pos + u.val, by omega⟩ * (z r : ℚ)| ≤
              ((1 : ℚ) / 2) * (Y * ((3 : ℚ) / 2) ^ (s - 1 - r.val)) := by
          intro r hr
          have hur : u < r := Finset.mem_Ioi.mp hr
          rw [abs_mul]
          have hzr := ih (s - 1 - r.val) (by omega) r rfl
          rw [Int.cast_abs] at hzr
          exact mul_le_mul (hmu_half r u hur) hzr (abs_nonneg _) (by norm_num)
        have hsum_eq : (∑ r ∈ Finset.Ioi u, ((1 : ℚ) / 2) * (Y * ((3 : ℚ) / 2) ^ (s - 1 - r.val))) =
            Y * (((1 : ℚ) / 2) * ∑ j ∈ Finset.range d, ((3 : ℚ) / 2) ^ j) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          have hbij : (∑ r ∈ Finset.Ioi u, ((3 : ℚ) / 2) ^ (s - 1 - r.val)) =
              ∑ j ∈ Finset.range d, ((3 : ℚ) / 2) ^ j := by
            refine Finset.sum_nbij (fun r => s - 1 - r.val) ?_ ?_ ?_ ?_
            · intro r hr; have := Finset.mem_Ioi.mp hr; exact Finset.mem_range.mpr (by omega)
            · intro r₁ _ r₂ _ heq; dsimp only at heq; exact Fin.ext (by omega)
            · intro j hj; have hjd := Finset.mem_range.mp hj
              exact ⟨⟨s - 1 - j, by omega⟩, Finset.mem_Ioi.mpr (show u.val < s - 1 - j by omega), by dsimp; omega⟩
            · intro _ _; rfl
          rw [hbij]; ring
        have hgeom : ∀ m : Nat, ((1 : ℚ) / 2) * (∑ j ∈ Finset.range m, ((3 : ℚ) / 2) ^ j) = ((3 : ℚ) / 2) ^ m - 1 := by
          intro m; induction m with | zero => simp | succ m ihm => rw [Finset.sum_range_succ, mul_add, ihm]; ring
        calc _ ≤ _ := h1
          _ ≤ _ := Finset.sum_le_sum hterm
          _ = Y * (((1 : ℚ) / 2) * ∑ j ∈ Finset.range d, ((3 : ℚ) / 2) ^ j) := hsum_eq
          _ = Y * (((3 : ℚ) / 2) ^ d - 1) := by rw [hgeom d]
      rw [Int.cast_abs]
      linarith [hy_bound u]
  intro u
  exact hind_d (s - 1 - u.val) u rfl

/-- Dual coordinate bound `< 2^28` for `s ≤ 96` whenever `mClearedNorm (dualModel ...) z ≤ init`. -/
theorem dual_coord_natAbs_lt_pow28' {k pos stop : Nat}
    (hpos : pos + 2 ≤ stop) (hstop : stop ≤ k) (hs96 : stop - pos ≤ 96)
    (sState : Hex.Internal.LLLState k k) (hvalid : sState.Valid) (hind : sState.b.independent)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    {z : Fin (stop - pos) → Int}
    (hle : mClearedNorm (dualModel sState pos stop (by omega) hstop) z ≤
      mClearedNorm (dualModel sState pos stop (by omega) hstop) (mUnit0 (stop - pos))) :
    ∀ u : Fin (stop - pos), (z u).natAbs < 2 ^ 28 := by
  have hsize : ∀ i j : Fin k, j.val < i.val → |gsoCoeffMat sState.b i j| ≤ (1 : ℚ) / 2 := by
    intro i j hlt
    have hsr := hred.1 i.val j.val i.isLt hlt
    dsimp only at hsr
    have hsq : |gsoCoeffMat sState.b i j| ^ 2 ≤ ((1 : ℚ) / 2) ^ 2 := by rw [sq_abs, sq, sq]; exact hsr
    nlinarith only [hsq, abs_nonneg (gsoCoeffMat sState.b i j)]
  have hlll_q : ∀ j, (hj : j + 1 < k) →
      ((37 : ℚ) / 50) * ((Hex.GramSchmidt.Int.basis sState.b).row ⟨j, by omega⟩).normSq ≤
        ((Hex.GramSchmidt.Int.basis sState.b).row ⟨j + 1, hj⟩).normSq := by
    intro j hj
    have hlov := hred.2 j hj
    have hsr := hred.1 (j + 1) j hj (by omega)
    dsimp only [Hex.Internal.LLLCore.basisNormSq] at hlov hsr
    have hprev := gso_normSq_pos sState.b hind ⟨j, by omega⟩
    nlinarith only [hlov, hsr, hprev]
  have hdn_le : dualNormSq sState.b pos stop hstop z ≤
      dualNormSq sState.b pos stop hstop (dualUnit0 (stop - pos)) := by
    rw [mClearedNorm_dual_eq sState hvalid pos stop hpos hstop z,
        mClearedNorm_dual_eq sState hvalid pos stop hpos hstop (mUnit0 (stop - pos)),
        mUnit0_eq_dualUnit0] at hle
    have hq : (dualClearedNorm sState.b pos stop hstop z : ℚ) ≤
        (dualClearedNorm sState.b pos stop hstop (dualUnit0 (stop - pos)) : ℚ) := by exact_mod_cast hle
    rw [dualClearedNorm_eq_prod_mul_dualNormSq sState.b hind pos stop hstop z,
        dualClearedNorm_eq_prod_mul_dualNormSq sState.b hind pos stop hstop (dualUnit0 (stop - pos))] at hq
    have hPpos : (0 : ℚ) < ∏ j ∈ Finset.Icc pos stop,
        if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet sState.b j hj : ℚ) else 1 :=
      Finset.prod_pos fun j _ => by
        split_ifs with hj
        · exact_mod_cast gramDet_pos_all sState.b hind j hj
        · exact one_pos
    exact le_of_mul_le_mul_left hq hPpos
  have hy_bound : ∀ t : Fin (stop - pos),
      (dualYCoord sState.b pos stop hstop z t) ^ 2 ≤ ((50 : ℚ) / 37) ^ t.val := by
    intro t
    have hterm : (dualYCoord sState.b pos stop hstop z t) ^ 2 /
        ((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1 - t.val, by omega⟩).normSq ≤
        dualNormSq sState.b pos stop hstop z := by
      have hterm0 : (dualYCoord sState.b pos stop hstop z t) ^ 2 *
          ((Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 - t.val) (by omega) : ℚ) /
            (Hex.GramSchmidt.Int.gramDet sState.b (stop - t.val) (by omega) : ℚ)) ≤
          dualNormSq sState.b pos stop hstop z := by
        unfold dualNormSq dualYCoord
        exact Finset.single_le_sum
          (f := fun u : Fin (stop - pos) =>
            (∑ r ∈ Finset.Ici u,
              gsoInv sState.b ⟨stop - 1 - u.val, by omega⟩ ⟨stop - 1 - r.val, by omega⟩ * (z r : ℚ)) ^ 2 *
              ((Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 - u.val) (by omega) : ℚ) /
                (Hex.GramSchmidt.Int.gramDet sState.b (stop - u.val) (by omega) : ℚ)))
          (fun u _ => mul_nonneg (sq_nonneg _)
            (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          (Finset.mem_univ t)
      have hgt_eq : ((Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 - t.val) (by omega) : ℚ) /
          (Hex.GramSchmidt.Int.gramDet sState.b (stop - t.val) (by omega) : ℚ)) =
          1 / ((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1 - t.val, by omega⟩).normSq := by
        have hg := gso_normSq_eq_div_gramDet sState.b hind ⟨stop - 1 - t.val, by omega⟩
        have hdg : Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 - t.val + 1) (by omega) =
            Hex.GramSchmidt.Int.gramDet sState.b (stop - t.val) (by omega) :=
          Hex.GramSchmidt.Int.gramDet_subst_val sState.b _ _ _ _ (by omega)
        rw [hdg] at hg
        have hd1 : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 - t.val) (by omega) : ℚ) := by
          exact_mod_cast gramDet_pos_all sState.b hind (stop - 1 - t.val) (by omega)
        have hd2 : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet sState.b (stop - t.val) (by omega) : ℚ) := by
          exact_mod_cast gramDet_pos_all sState.b hind (stop - t.val) (by omega)
        rw [hg]; field_simp [hd1.ne', hd2.ne']
      rw [hgt_eq, mul_one_div] at hterm0
      exact hterm0
    have hu0 : dualNormSq sState.b pos stop hstop (dualUnit0 (stop - pos)) =
        1 / ((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1, by omega⟩).normSq := by
      rw [dualNormSq_unit0 sState.b pos stop (by omega) hstop]
      have hg := gso_normSq_eq_div_gramDet sState.b hind ⟨stop - 1, by omega⟩
      have hdg : Hex.GramSchmidt.Int.gramDet sState.b (stop - 1 + 1) (by omega) =
          Hex.GramSchmidt.Int.gramDet sState.b stop hstop :=
        Hex.GramSchmidt.Int.gramDet_subst_val sState.b _ _ _ _ (by omega)
      rw [hdg] at hg
      have hd1 : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet sState.b (stop - 1) (by omega) : ℚ) := by
        exact_mod_cast gramDet_pos_all sState.b hind (stop - 1) (by omega)
      have hd2 : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet sState.b stop hstop : ℚ) := by
        exact_mod_cast gramDet_pos_all sState.b hind stop hstop
      rw [hg]; field_simp [hd1.ne', hd2.ne']
    have hle1 := (hterm.trans hdn_le).trans_eq hu0
    have hgt_pos := gso_normSq_pos sState.b hind ⟨stop - 1 - t.val, by omega⟩
    have hgl_pos := gso_normSq_pos sState.b hind ⟨stop - 1, by omega⟩
    have hstep : ∀ m, m < stop - pos →
        ((37 : ℚ) / 50) ^ m * ((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1 - m, by omega⟩).normSq ≤
          ((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1, by omega⟩).normSq := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        have h2 := hlll_q (stop - 1 - (m + 1)) (by omega)
        have hrow : ((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1 - (m + 1) + 1, by omega⟩).normSq =
            ((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1 - m, by omega⟩).normSq := by
          congr 2; exact Fin.ext (by dsimp; omega)
        rw [hrow] at h2; rw [pow_succ, mul_assoc]
        exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
    have hst := hstep t.val t.isLt
    have hdiv_le : ((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1 - t.val, by omega⟩).normSq /
        ((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1, by omega⟩).normSq ≤ ((50 : ℚ) / 37) ^ t.val := by
      rw [div_le_iff₀ hgl_pos]
      have hinv : ((37 : ℚ) / 50) ^ t.val * ((50 : ℚ) / 37) ^ t.val = 1 := by
        rw [← mul_pow]; norm_num
      have hpos37 : (0 : ℚ) < ((37 : ℚ) / 50) ^ t.val := by positivity
      have hmul := mul_le_mul_of_nonneg_right hst (by positivity : (0 : ℚ) ≤ ((50 : ℚ) / 37) ^ t.val)
      have hcalc : ((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1 - t.val, by omega⟩).normSq =
          ((37 : ℚ) / 50) ^ t.val * ((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1 - t.val, by omega⟩).normSq *
            ((50 : ℚ) / 37) ^ t.val := by
        calc _ = 1 * _ := (one_mul _).symm
          _ = (((37 : ℚ) / 50) ^ t.val * ((50 : ℚ) / 37) ^ t.val) * _ := by rw [hinv]
          _ = _ := by ring
      rw [hcalc, mul_comm (((50 : ℚ) / 37) ^ t.val)]
      exact hmul
    rw [div_le_div_iff₀ hgt_pos hgl_pos, one_mul] at hle1
    have h2 : (dualYCoord sState.b pos stop hstop z t) ^ 2 ≤
        ((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1 - t.val, by omega⟩).normSq /
        ((Hex.GramSchmidt.Int.basis sState.b).row ⟨stop - 1, by omega⟩).normSq :=
      (le_div_iff₀ hgl_pos).mpr hle1
    exact h2.trans hdiv_le
  intro u
  have habs := dual_coord_abs_lt_pow28 sState.b hsize pos stop hstop hs96 z u (fun t _ => hy_bound t)
  rw [Int.abs_eq_natAbs] at habs
  exact_mod_cast habs

/-- Congruence for `SlideDualProfile` on `j < s`. -/
theorem slideDualProfile_congr {s β₁ slackNat : Nat} {d₁ d₂ : Nat → ℝ}
    (heq : ∀ j < s, d₁ j = d₂ j) (h : SlideDualProfile s β₁ slackNat d₁) :
    SlideDualProfile s β₁ slackNat d₂ where
  hβ := h.hβ
  hβ96 := h.hβ96
  hs_lo := h.hs_lo
  hs_hi := h.hs_hi
  hd0 := by rw [← heq 0 (by have := h.hβ; have := h.hs_lo; omega)]; exact h.hd0
  hlll := fun j hj => by
    rw [← heq j (by omega), ← heq (j + 1) (by omega)]; exact h.hlll j hj
  htrim := by rw [← heq (s - 1) (by have := h.hβ; have := h.hs_lo; omega)]; exact h.htrim
  hp0 := by
    have hsum : ∑ j ∈ Finset.Ico 1 β₁, d₂ j = ∑ j ∈ Finset.Ico 1 β₁, d₁ j :=
      Finset.sum_congr rfl fun j hj => (heq j (by have := (Finset.mem_Ico.mp hj).2; have := h.hs_lo; omega)).symm
    rw [hsum]; exact h.hp0
  hpb := by
    let stop := min (2 * β₁ - 1) s
    have hsum : ∑ j ∈ Finset.Ico β₁ stop, d₂ j = ∑ j ∈ Finset.Ico β₁ stop, d₁ j :=
      Finset.sum_congr rfl fun j hj => (heq j (by have := (Finset.mem_Ico.mp hj).2; dsimp [stop] at this; omega)).symm
    have h1 : d₂ (β₁ - 1) = d₁ (β₁ - 1) := (heq (β₁ - 1) (by have := h.hs_lo; omega)).symm
    dsimp only; rw [hsum, h1]; exact h.hpb
  hdual := fun i hi2 his => by
    let lo := if i ≤ β₁ then 1 else β₁
    have hsum : ∑ j ∈ Finset.Ico lo i, d₂ j = ∑ j ∈ Finset.Ico lo i, d₁ j :=
      Finset.sum_congr rfl fun j hj => (heq j (by have := (Finset.mem_Ico.mp hj).2; omega)).symm
    have hi_eq : d₂ i = d₁ i := (heq i his).symm
    dsimp only; rw [hsum, hi_eq]; exact h.hdual i hi2 his

theorem blockGsRatio_eq_gsoNormR_div {k : Nat} (sState : Hex.Internal.LLLState k k)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hpos : pos < stop) (hstop : stop ≤ k) (u : Nat) (hu : u < stop - pos) :
    blockGsRatio sState pos stop hstop u = gsoNormR sState.b (pos + u) / gsoNormR sState.b pos := by
  rw [blockGsRatio_eq_gramDet sState hvalid hind pos stop hpos hstop u hu]
  unfold gsoNormR
  rw [dite_eq_left (by omega), dite_eq_left (by omega)]
  have h1 := gso_normSq_eq_div_gramDet sState.b hind ⟨pos + u, by omega⟩
  have h2 := gso_normSq_eq_div_gramDet sState.b hind ⟨pos, by omega⟩
  have h1r : ((((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos + u, by omega⟩).normSq : ℚ) : ℝ) =
      (Hex.GramSchmidt.Int.gramDet sState.b (pos + u + 1) (by omega) : ℝ) /
      (Hex.GramSchmidt.Int.gramDet sState.b (pos + u) (by omega) : ℝ) := by
    rw [h1]; push_cast; rfl
  have h2r : ((((Hex.GramSchmidt.Int.basis sState.b).row ⟨pos, by omega⟩).normSq : ℚ) : ℝ) =
      (Hex.GramSchmidt.Int.gramDet sState.b (pos + 1) (by omega) : ℝ) /
      (Hex.GramSchmidt.Int.gramDet sState.b pos (by omega) : ℝ) := by
    rw [h2]; push_cast; rfl
  rw [h1r, h2r]

theorem gsoNormR_lll_step {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (hred : Hex.isLLLReduced B (99 / 100) (1 / 2)) (j : Nat) (hj : j + 1 < k) :
    ((37 : ℝ) / 50) * gsoNormR B j ≤ gsoNormR B (j + 1) := by
  unfold gsoNormR
  rw [dite_eq_left (by omega), dite_eq_left hj]
  have hlov := hred.2 j hj
  have hsr := hred.1 (j + 1) j hj (by omega)
  dsimp only [Hex.Internal.LLLCore.basisNormSq] at hlov hsr
  have hprev := gso_normSq_pos B hind ⟨j, by omega⟩
  have hq : ((37 : ℚ) / 50) * ((Hex.GramSchmidt.Int.basis B).row ⟨j, by omega⟩).normSq ≤
      ((Hex.GramSchmidt.Int.basis B).row ⟨j + 1, hj⟩).normSq := by
    nlinarith only [hlov, hsr, hprev]
  have hr : ((((37 : ℚ) / 50) * ((Hex.GramSchmidt.Int.basis B).row ⟨j, by omega⟩).normSq : ℚ) : ℝ) ≤
      (((Hex.GramSchmidt.Int.basis B).row ⟨j + 1, hj⟩).normSq : ℝ) := by exact_mod_cast hq
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hr

theorem gsoNormR_le_of_det_mul {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    {a b : Nat} (ha : a < k) (hb : b < k)
    (hmul : Hex.GramSchmidt.Int.gramDet B (a + 1) ha * Hex.GramSchmidt.Int.gramDet B b (by omega) ≤
      Hex.GramSchmidt.Int.gramDet B a (by omega) * Hex.GramSchmidt.Int.gramDet B (b + 1) hb) :
    gsoNormR B a ≤ gsoNormR B b := by
  unfold gsoNormR
  rw [dite_eq_left ha, dite_eq_left hb]
  have h1 := gso_normSq_eq_div_gramDet B hind ⟨a, ha⟩
  have h2 := gso_normSq_eq_div_gramDet B hind ⟨b, hb⟩
  have ha0 : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℚ) := by
    exact_mod_cast gramDet_pos_all B hind a (by omega)
  have hb0 : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B b (by omega) : ℚ) := by
    exact_mod_cast gramDet_pos_all B hind b (by omega)
  have hq : ((Hex.GramSchmidt.Int.basis B).row ⟨a, ha⟩).normSq ≤
      ((Hex.GramSchmidt.Int.basis B).row ⟨b, hb⟩).normSq := by
    rw [h1, h2, div_le_div_iff₀ ha0 hb0]
    have hmul' : (Hex.GramSchmidt.Int.gramDet B (a + 1) ha : ℚ) * (Hex.GramSchmidt.Int.gramDet B b (by omega) : ℚ) ≤
        (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℚ) * (Hex.GramSchmidt.Int.gramDet B (b + 1) hb : ℚ) := by
      exact_mod_cast hmul
    linarith only [hmul']
  exact_mod_cast hq

/-- Lift `InsertExecution.bkz_insert_only_at` cleanly into `W3Realizes` on `bkzExtRegs`,
framing ALL `w3Live`, `w3Cells`, and `w3Words` identically via `bkzTightRegs` + `w3_lift_bkz_cps`,
and composing `blk19_tramp_at` + `w3_hook_afterInsert_at` to land at `IDX_W3_AFTER_INSERT`! -/
theorem w3_exec_primal_insert_at {maxDim S a b p k pos stop : Nat} {cfg : BkzConfig}
    (hs : W3SpaceOk maxDim cfg S a b) (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hpos : pos + 2 ≤ stop) (hstop : stop ≤ k) (hlen : stop - pos ≤ cfg.beta)
    (bMat : Hex.Matrix Int k k) (zBest : Fin (stop - pos) → Int)
    (hB0Fit : (∀ u : Fin (stop - pos), InsertExecution.RowEntryLe bMat ⟨pos + u.val, by omega⟩ (2 ^ 390)) ∧
      max 1 (InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs zBest) (stop - pos)) * 2 ^ 390 < 2 ^ (32 * 19))
    (hSumBound : InsertExecution.sweepSum (stop - pos) (InsertExecution.zAbs zBest) (stop - pos) < 2 ^ 60)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hBas : HasBasisMat k bMat cells)
    (hBestZ : ∀ u : Fin (stop - pos), words ⟨.bkzBestZ, u.val⟩ = BitVec.ofInt 64 (zBest u))
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_INSERT_COPY_NEG)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b))
    (h30 : s0.getReg .x30 = BitVec.ofNat 64 k)
    (hdim : s0.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k)
    (hPos : s0.getMem (slotAddress (bkzHeap p k a b) SLOT_POS) = BitVec.ofNat 64 pos)
    (hS : s0.getMem (slotAddress (bkzHeap p k a b) SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hreal0 : W3Realizes cfg s0 (bkzHeap p k a b) live w3Live cells w3Cells words w3Words) :
    let bIns := euclideanInsert bMat pos stop zBest
    ∃ (t : State) (steps cycles : Nat) (cells' : AnyCell → Int) (words' : BkzWord → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ insertCyclesCap cfg + 2 ∧ cycles ≤ insertCyclesCap cfg + 2 ∧
      t.pc = pcAt IDX_W3_AFTER_INSERT ∧
      W3Realizes cfg t (bkzHeap p k a b) (fun _ => False) w3Live cells' w3Cells words' w3Words ∧
      Initializer64.StoresBasis (CellPlan64.project (fun c => cells' (.base c))) bIns ∧
      (∀ c : Cell, c.kind ≠ .basis → c.kind ≠ .wide → cells' (.base c) = cells (.base c)) ∧
      SlotsBelowEq (bkzHeap p k a b) 54 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
      t.getReg .x30 = BitVec.ofNat 64 k := by
  dsimp only
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hk_cfg : k ≤ cfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have ⟨hFuelCap, hFuelTerm⟩ := pairFuel_cap_and_term (k := k) zBest hSumBound
  obtain ⟨t1, st1, cy1, baseCells', words', hc1, hst1, hcy1, hpc1, hReal1, hWords1, hBas1, hCFr, _, hSl54, h29_1, h30_1⟩ :=
    InsertExecution.bkz_insert_only_at (pairCap := 122) hs.cfg_valid hk1 hk1024 (by omega) hlen (by omega)
      bMat zBest pairFuel hB0Fit.1 hB0Fit.2 hSumBound hFuelCap hFuelTerm
      (fun i j => hBas i j) hBestZ (bkzBlockSlices cfg)
      s0 hpc0 h29 h30 hdim hPos hS hreal0.bkz.toBase (fun w hw => hreal0.bkz.wordVal w hw)
      (hs.bkzTightAccess hkp hp)
  let cells1 : AnyCell → Int := fun | .base c => baseCells' c | .bkz _ => 0
  have hBkzReal1 : RealizesLive cfg t1 (bkzHeap p k a b) (fun _ => False) cells1 words' :=
    ⟨fun ac hac hl => by cases ac with | base c => exact hReal1 c hac | bkz c => exact False.elim hl,
     fun w hw => hWords1 w hw⟩
  obtain ⟨hc1_ext, hW3Real1⟩ := w3_lift_bkz_cps (hs.bkzTightRegs_sub hkp hp)
    (hs.w3_layout_facts hkp hp).2 hreal0 hc1 hBkzReal1
  obtain ⟨t2, hc2, hpc2, hm2, hr2⟩ := blk19_tramp_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S a b)) t1 hpc1
  obtain ⟨t3, hc3, hpc3, hm3, hr3⟩ := w3_hook_afterInsert_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S a b)) hs.w3_on t2 hpc2
  have hm13 : t3.mem = t1.mem := hm3.trans hm2
  have hbIns_eq : InsertExecution.euclidInsert pairFuel bMat pos (pos + (stop - pos)) (fun u => zBest ⟨u.val, by omega⟩) =
      euclideanInsert bMat pos stop zBest := by
    rw [euclidInsert_eq_euclideanInsert]
    have hgen : ∀ (stop' : Nat) (heq : stop' = stop) (z' : Fin (stop' - pos) → Int)
        (hz' : ∀ u : Fin (stop' - pos), z' u = zBest ⟨u.val, by omega⟩),
        euclideanInsert bMat pos stop' z' = euclideanInsert bMat pos stop zBest := by
      intro stop' heq z' hz'; subst heq; have : z' = zBest := funext fun u => hz' u; subst this; rfl
    exact hgen (pos + (stop - pos)) (by omega) _ (fun _ => rfl)
  have hst_le_cy : (stop - pos) * (k * 359 + 62) + (stop - pos - 1) * (122 * (k * 3865 + 140) + 40) + 35 ≤
      (stop - pos) * (k * 363 + 62) + (stop - pos - 1) * (122 * (k * 3875 + 150) + 40) + 35 := by
    gcongr <;> omega
  have hCap : (stop - pos) * (k * 363 + 62) + (stop - pos - 1) * (122 * (k * 3875 + 150) + 40) + 35 ≤
      insertCyclesCap cfg := by
    unfold insertCyclesCap
    have h1 : (stop - pos) * (k * 363 + 62) ≤ cfg.beta * (cfg.maxDim * 363 + 62) :=
      Nat.mul_le_mul hlen (Nat.add_le_add_right (Nat.mul_le_mul_right 363 hk_cfg) 62)
    have h2 : (stop - pos - 1) * (122 * (k * 3875 + 150) + 40) ≤ cfg.beta * (122 * (cfg.maxDim * 3875 + 150) + 40) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left 122 (Nat.add_le_add_right (Nat.mul_le_mul_right 3875 hk_cfg) 150)) 40)
    omega
  refine ⟨t3, _, _, cells1, words', (hc1_ext.trans hc2).trans hc3, by omega, by omega,
    hpc3, hW3Real1.of_mem_eq hm13, ?_, hCFr,
    fun slot hsl => (getMem_of_mem_eq hm13 _).trans (hSl54 slot hsl),
    (hr3 .x29).trans ((hr2 .x29).trans h29_1), (hr3 .x30).trans ((hr2 .x30).trans h30_1)⟩
  intro i j
  change baseCells' (CellStaging64.basis i.val j.val) = ((euclideanInsert bMat pos stop zBest).row i)[j]
  rw [hBas1 i j, hbIns_eq]

/-! ### Core State Invariant (`W3CoreInv`) & Sub-Solver Mathematical Relation (`W3SubRel`) -/

/-- Shared Wave-3 state invariant holding at every control-flow boundary (`IDX_W3_OUTER_LOOP`,
`IDX_W3_LAUNCH_SUB`, `IDX_W3_W3_LS_DIRECT`, `IDX_W3_FRAME_START`, `IDX_W3_FRAME_STEP`). -/
structure W3CoreInv {maxDim S a b p k : Nat} (cfg : BkzConfig)
    (basis : Basis k) (bMat : Hex.Matrix Int k k) (s : State)
    (live : BkzCell → Prop) (w3Live : W3Cell → Prop)
    (cells : AnyCell → Int) (w3Cells : W3Cell → Int)
    (words : BkzWord → Word) (w3Words : W3Word → Word) : Prop where
  reg29 : s.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b)
  reg30 : s.getReg .x30 = BitVec.ofNat 64 k
  slotDest : s.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k)
  slotDim : s.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k
  realizes : W3Realizes cfg s (bkzHeap p k a b) live w3Live cells w3Cells words w3Words
  consts : CellLovasz64.Constants (fun c => cells (.base c))
  constOne : cells (.base constantOne) = 1
  nativeState : ∃ sState : Hex.Internal.LLLState k k,
    sState.b = bMat ∧ TargetBounds.Boundary sState ∧
    Hex.isLLLReduced bMat (99 / 100) (1 / 2) ∧
    Controller64.NativeView (CellPlan64.project (fun c => cells (.base c))) sState
  memLattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bMat v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v
  fullDet : Hex.GramSchmidt.Int.gramDet bMat k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl

/-- Composable span-or-99%-drop property for a single rank `r ≤ k`. -/
def SpanOrDrop99 {k : Nat} (b0 b1 : Hex.Matrix Int k k) (r : Nat) (hr : r ≤ k) : Prop :=
  (Hex.GramSchmidt.Int.gramDet b1 r hr = Hex.GramSchmidt.Int.gramDet b0 r hr ∧ PrefixSpanEq b0 b1 r hr) ∨
  100 * Hex.GramSchmidt.Int.gramDet b1 r hr < 99 * Hex.GramSchmidt.Int.gramDet b0 r hr

theorem SpanOrDrop99.refl {k : Nat} (b : Hex.Matrix Int k k) (r : Nat) (hr : r ≤ k) :
    SpanOrDrop99 b b r hr :=
  Or.inl ⟨rfl, PrefixSpanEq.refl b r hr⟩

theorem SpanOrDrop99.le {k : Nat} {b0 b1 : Hex.Matrix Int k k} {r : Nat} {hr : r ≤ k}
    (h : SpanOrDrop99 b0 b1 r hr) :
    Hex.GramSchmidt.Int.gramDet b1 r hr ≤ Hex.GramSchmidt.Int.gramDet b0 r hr := by
  rcases h with ⟨heq, _⟩ | hlt <;> omega

theorem SpanOrDrop99.trans {k : Nat} {b0 b1 b2 : Hex.Matrix Int k k} {r : Nat} {hr : r ≤ k}
    (h12 : SpanOrDrop99 b0 b1 r hr) (h23 : SpanOrDrop99 b1 b2 r hr) :
    SpanOrDrop99 b0 b2 r hr := by
  rcases h12 with ⟨heq1, hsp1⟩ | hlt1
  · rcases h23 with ⟨heq2, hsp2⟩ | hlt2
    · exact Or.inl ⟨heq2.trans heq1, hsp1.trans hsp2⟩
    · exact Or.inr (by omega)
  · have hle2 := h23.le
    exact Or.inr (by omega)

theorem SpanOrDrop99.eq_and_span_of_ge {k : Nat} {b0 b1 : Hex.Matrix Int k k} {r : Nat} {hr : r ≤ k}
    (h : SpanOrDrop99 b0 b1 r hr)
    (hge : 99 * Hex.GramSchmidt.Int.gramDet b0 r hr ≤ 100 * Hex.GramSchmidt.Int.gramDet b1 r hr) :
    Hex.GramSchmidt.Int.gramDet b1 r hr = Hex.GramSchmidt.Int.gramDet b0 r hr ∧ PrefixSpanEq b0 b1 r hr := by
  rcases h with h1 | hlt
  · exact h1
  · omega

/-- **One-Sided Prefix Preservation Property** (`cut ≤ base`):
whenever `gramDet b1 cut = gramDet b0 cut`, every prefix `r ≤ cut` preserves BOTH `gramDet`
and `PrefixSpanEq`. Closed under weakening (`base ≤ base'`) and composition across any sequence
of sub-solvers whose `outside` inequalities keep `gramDet b cut` monotone non-increasing! -/
def PrefixEqOfCutEq {k : Nat} (base : Nat) (hbase : base ≤ k) (b0 b1 : Hex.Matrix Int k k) : Prop :=
  ∀ cut (hcut : cut ≤ base),
    Hex.GramSchmidt.Int.gramDet b1 cut (by omega) = Hex.GramSchmidt.Int.gramDet b0 cut (by omega) →
    ∀ r (hr : r ≤ cut),
      Hex.GramSchmidt.Int.gramDet b1 r (by omega) = Hex.GramSchmidt.Int.gramDet b0 r (by omega) ∧
      PrefixSpanEq b0 b1 r (by omega)

theorem PrefixEqOfCutEq.refl {k : Nat} (base : Nat) (hbase : base ≤ k) (b0 : Hex.Matrix Int k k) :
    PrefixEqOfCutEq base hbase b0 b0 :=
  fun _ _ _ r hr => ⟨rfl, PrefixSpanEq.refl b0 r (by omega)⟩

theorem PrefixEqOfCutEq.weaken {k base1 base2 : Nat} {hb1 : base1 ≤ k} {hb2 : base2 ≤ k}
    {b0 b1 : Hex.Matrix Int k k} (hle : base1 ≤ base2)
    (h : PrefixEqOfCutEq base2 hb2 b0 b1) : PrefixEqOfCutEq base1 hb1 b0 b1 :=
  fun cut hcut heq r hr => h cut (by omega) heq r hr

theorem PrefixEqOfCutEq.trans {k base : Nat} {hbase : base ≤ k}
    {b0 b1 b2 : Hex.Matrix Int k k}
    (h1_out : ∀ r (hr : r ≤ k), r ≤ base → Hex.GramSchmidt.Int.gramDet b1 r hr ≤ Hex.GramSchmidt.Int.gramDet b0 r hr)
    (h2_out : ∀ r (hr : r ≤ k), r ≤ base → Hex.GramSchmidt.Int.gramDet b2 r hr ≤ Hex.GramSchmidt.Int.gramDet b1 r hr)
    (h1 : PrefixEqOfCutEq base hbase b0 b1)
    (h2 : PrefixEqOfCutEq base hbase b1 b2) :
    PrefixEqOfCutEq base hbase b0 b2 := by
  intro cut hcut hEq r hr
  have hle1 := h1_out cut (by omega) hcut
  have hle2 := h2_out cut (by omega) hcut
  have hEq1 : Hex.GramSchmidt.Int.gramDet b1 cut (by omega) = Hex.GramSchmidt.Int.gramDet b0 cut (by omega) := by omega
  have hEq2 : Hex.GramSchmidt.Int.gramDet b2 cut (by omega) = Hex.GramSchmidt.Int.gramDet b1 cut (by omega) := by omega
  have ⟨hd1, hs1⟩ := h1 cut hcut hEq1 r hr
  have ⟨hd2, hs2⟩ := h2 cut hcut hEq2 r hr
  exact ⟨hd2.trans hd1, hs1.trans hs2⟩

private theorem dualInsert_row_outside {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (a b : Nat) (h2 : 2 ≤ b - a) (hb : b ≤ k)
    (z : Fin (b - a) → Int) (hz : z ≠ 0)
    (r : Fin k) (hr : r.val < a ∨ b ≤ r.val) :
    (dualInsert B a b z).row r = B.row r := by
  let Z := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun u : Fin (b - a) => (z u).natAbs)
  have hZ : ∀ u : Fin (b - a), (z u).natAbs ≤ Z := fun u => Finset.le_sup' (fun u => (z u).natAbs) (Finset.mem_univ u)
  obtain ⟨⟨E, hE, hEB⟩, _, _, _⟩ := dualInsert_master B hind a b h2 hb z hz Z hZ
  apply _root_.Vector.ext
  intro j hj
  have h1 := congrArg (fun M => M r ⟨j, hj⟩) hEB
  rw [Matrix.mul_apply] at h1
  simp only [HexMatrixTheory.matrixEquiv_apply] at h1
  rw [Finset.sum_eq_single r] at h1
  · rw [hE.outside_row r hr r, ite_eq_left rfl, one_mul] at h1
    change ((dualInsert B a b z).row r)[(⟨j, hj⟩ : Fin k)] = (B.row r)[(⟨j, hj⟩ : Fin k)]
    rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_row]
    exact h1.symm
  · intro u _ hur; rw [hE.outside_row r hr u, ite_eq_right (Ne.symm hur), zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ r))

private theorem prefixEq_of_lllNative_eq {k base : Nat} (hk1 : 1 ≤ k) (hbase : base ≤ k)
    (b0 bIns b1 : Hex.Matrix Int k k)
    (hRed : Hex.isLLLReduced b0 (99 / 100) (1 / 2))
    (hIndIns : bIns.independent)
    (hRows : ∀ i : Fin k, i.val < base → bIns.row i = b0.row i)
    (hb1 : b1 = Hex.lllNative bIns (99 / 100) (by norm_num) (by norm_num) hk1) :
    PrefixEqOfCutEq base hbase b0 b1 := by
  subst hb1
  intro cut hcut hEq r hr
  exact HermiteSVP.W4.LllPrefix.lllNative_prefix_eq_of_det_eq b0 bIns hk1
    hRed hIndIns cut (by omega) (fun i hi => hRows i (by omega)) hEq r hr

/-- **One-Sided Suffix Preservation Property** (`stop ≤ cut`):
whenever `gramDet b1 cut = gramDet b0 cut`, every suffix `r ≥ cut` preserves BOTH `gramDet`
and `PrefixSpanEq`. Exact symmetric twin of `PrefixEqOfCutEq`! -/
def SuffixEqOfCutEq {k : Nat} (stop : Nat) (hstop : stop ≤ k) (b0 b1 : Hex.Matrix Int k k) : Prop :=
  ∀ cut (hcut1 : stop ≤ cut) (hcut2 : cut ≤ k),
    Hex.GramSchmidt.Int.gramDet b1 cut hcut2 = Hex.GramSchmidt.Int.gramDet b0 cut hcut2 →
    ∀ r (hr1 : cut ≤ r) (hr2 : r ≤ k),
      Hex.GramSchmidt.Int.gramDet b1 r hr2 = Hex.GramSchmidt.Int.gramDet b0 r hr2 ∧
      PrefixSpanEq b0 b1 r hr2

theorem SuffixEqOfCutEq.refl {k : Nat} (stop : Nat) (hstop : stop ≤ k) (b0 : Hex.Matrix Int k k) :
    SuffixEqOfCutEq stop hstop b0 b0 :=
  fun _ _ _ _ r _ hr2 => ⟨rfl, PrefixSpanEq.refl b0 r hr2⟩

theorem SuffixEqOfCutEq.weaken {k stop1 stop2 : Nat} {hs1 : stop1 ≤ k} {hs2 : stop2 ≤ k}
    {b0 b1 : Hex.Matrix Int k k} (hle : stop1 ≤ stop2)
    (h : SuffixEqOfCutEq stop1 hs1 b0 b1) : SuffixEqOfCutEq stop2 hs2 b0 b1 :=
  fun cut hcut1 hcut2 heq r hr1 hr2 => h cut (by omega) hcut2 heq r hr1 hr2

theorem SuffixEqOfCutEq.trans {k stop : Nat} {hstop : stop ≤ k}
    {b0 b1 b2 : Hex.Matrix Int k k}
    (h1_out : ∀ r (hr : r ≤ k), stop ≤ r → Hex.GramSchmidt.Int.gramDet b1 r hr ≤ Hex.GramSchmidt.Int.gramDet b0 r hr)
    (h2_out : ∀ r (hr : r ≤ k), stop ≤ r → Hex.GramSchmidt.Int.gramDet b2 r hr ≤ Hex.GramSchmidt.Int.gramDet b1 r hr)
    (h1 : SuffixEqOfCutEq stop hstop b0 b1)
    (h2 : SuffixEqOfCutEq stop hstop b1 b2) :
    SuffixEqOfCutEq stop hstop b0 b2 := by
  intro cut hcut1 hcut2 hEq r hr1 hr2
  have hle1 := h1_out cut hcut2 hcut1
  have hle2 := h2_out cut hcut2 hcut1
  have hEq1 : Hex.GramSchmidt.Int.gramDet b1 cut hcut2 = Hex.GramSchmidt.Int.gramDet b0 cut hcut2 := by omega
  have hEq2 : Hex.GramSchmidt.Int.gramDet b2 cut hcut2 = Hex.GramSchmidt.Int.gramDet b1 cut hcut2 := by omega
  have ⟨hd1, hs1⟩ := h1 cut hcut1 hcut2 hEq1 r hr1 hr2
  have ⟨hd2, hs2⟩ := h2 cut hcut1 hcut2 hEq2 r hr1 hr2
  exact ⟨hd2.trans hd1, hs1.trans hs2⟩

private theorem suffixEq_of_lllNative_eq {k stop : Nat} (hk1 : 1 ≤ k) (hstop : stop ≤ k)
    (b0 bIns b1 : Hex.Matrix Int k k)
    (hInd0 : b0.independent)
    (hRed : Hex.isLLLReduced b0 (99 / 100) (1 / 2))
    (hIndIns : bIns.independent)
    (hSuf : ∀ r (hr : r ≤ k), stop ≤ r →
      Hex.GramSchmidt.Int.gramDet bIns r hr = Hex.GramSchmidt.Int.gramDet b0 r hr ∧
      PrefixSpanEq b0 bIns r hr)
    (hb1 : b1 = Hex.lllNative bIns (99 / 100) (by norm_num) (by norm_num) hk1) :
    SuffixEqOfCutEq stop hstop b0 b1 := by
  subst hb1
  intro cut hcut1 hcut2 hEq r hr1 hr2
  exact HermiteSVP.W4.LllSuffix.lllNative_suffix_eq_of_det_eq b0 bIns hk1
    hInd0 hRed hIndIns cut hcut2 (fun u hu hcu => hSuf u hu (by omega)) hEq r hr2 hr1

/-- Exact mathematical postcondition of EVERY Wave-3 sub-solver call `(base, stop, mode, rep)` —
uniformly satisfied by Level-0 Direct, Level-1 Frame, and Level-2 Frame! -/
structure W3SubRel {k : Nat} (base stop : Nat) (hpos : base + 2 ≤ stop) (hstop : stop ≤ k)
    (mode rep : Bool) (och0 och1 lastCh : Bool) (b0 b1 : Hex.Matrix Int k k) : Prop where
  ind : b1.independent
  och_mono : och0 = true → och1 = true
  unchanged_eq : och1 = false → b1 = b0 ∧ och0 = false
  outside : ∀ r (hr : r ≤ k), (r ≤ base ∨ stop ≤ r) → SpanOrDrop99 b0 b1 r hr
  target_sod : SpanOrDrop99 b0 b1 (if mode then stop - 1 else base + 1) (by split_ifs <;> omega)
  target_drop_of_lastCh : lastCh = true →
    100 * Hex.GramSchmidt.Int.gramDet b1 (if mode then stop - 1 else base + 1) (by split_ifs <;> omega) <
      99 * Hex.GramSchmidt.Int.gramDet b0 (if mode then stop - 1 else base + 1) (by split_ifs <;> omega)
  clean_of_not_lastCh : lastCh = false →
    if mode then DualClean99 b1 base stop hstop else PrimalClean99 b1 base stop
  clean_of_rep : rep = true →
    if mode then DualClean99 b1 base stop hstop else PrimalClean99 b1 base stop
  primal_svp : mode = false →
    (Hex.GramSchmidt.Int.gramDet b1 (base + 1) (by omega) : ℝ) ^ (stop - base) ≤
      (gammaBarRatCE96_99 (stop - base) : ℝ) ^ (stop - base) *
        (Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℝ) ^ (stop - base - 1) *
        (Hex.GramSchmidt.Int.gramDet b0 stop hstop : ℝ)
  prefix_eq_of_cut_eq : PrefixEqOfCutEq base (by omega) b0 b1
  suffix_eq_of_cut_eq : SuffixEqOfCutEq stop hstop b0 b1

/-- Certificate provider for all `SlideDualCert`s with `β₁ = b1` and `s ∈ (b1, sMax]` under `nodeCap`. -/
structure SlideDualCertProvider (b1 sMax nodeCap : Nat) : Prop where
  get : ∀ s, b1 < s → s ≤ sMax →
    ∃ cert : SlideDualCert,
      cert.s = s ∧ cert.β₁ = b1 ∧ cert.slackNat = 168621 ∧
      checkSlideDualCertFast cert = true ∧ slideCertLoNegOk cert = true ∧
      cert.nodeUB ≤ nodeCap

/-- Framing condition on `w3Words` preserved by every sub-solver at stack depth `sp`.
(When `sp = 0`, `W3P_OUTER_POS` advances by `1` and `W3P_ACTIVE = 1`;
when `sp ≥ 1`, ALL frame slots `< sp` and `W3P_OUTER_TOUR`, `W3P_OUTER_POS`, `W3P_SP` are preserved!) -/
def W3SubWordsFrame (sp : Nat) (w0 w1 : W3Word → Word) : Prop :=
  w1 ⟨.w3Persist, W3P_OUTER_TOUR⟩ = w0 ⟨.w3Persist, W3P_OUTER_TOUR⟩ ∧
  w1 ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp ∧
  (∀ slot < sp, ∀ f < 8,
    w1 ⟨.w3Persist, W3P_FRAME_BASE + 8 * slot + f⟩ = w0 ⟨.w3Persist, W3P_FRAME_BASE + 8 * slot + f⟩)

/-- Framing condition on `w3Cells` (`w3SavedDet` for all active stack slots `< sp`). -/
def W3SubCellsFrame (sp : Nat) (w3Live0 w3Live1 : W3Cell → Prop) (wc0 wc1 : W3Cell → Int) : Prop :=
  (∀ c : W3Cell, w3Live0 c → w3Live1 c) ∧
  (∀ slot < sp, ∀ j < 3, wc1 ⟨.w3SavedDet, 3 * slot + j⟩ = wc0 ⟨.w3SavedDet, 3 * slot + j⟩)

theorem W3SubCellsFrame.refl (sp : Nat) (w3Live : W3Cell → Prop) (wc : W3Cell → Int) :
    W3SubCellsFrame sp w3Live w3Live wc wc :=
  ⟨fun _ h => h, fun _ _ _ _ => rfl⟩

theorem W3SubCellsFrame.trans {sp : Nat} {l0 l1 l2 : W3Cell → Prop} {c0 c1 c2 : W3Cell → Int}
    (h1 : W3SubCellsFrame sp l0 l1 c0 c1) (h2 : W3SubCellsFrame sp l1 l2 c1 c2) :
    W3SubCellsFrame sp l0 l2 c0 c2 :=
  ⟨fun c h => h2.1 c (h1.1 c h), fun slot hs j hj => (h2.2 slot hs j hj).trans (h1.2 slot hs j hj)⟩

theorem W3SubCellsFrame.weaken {sp₁ sp₂ : Nat} (hle : sp₁ ≤ sp₂)
    {l0 l1 : W3Cell → Prop} {c0 c1 : W3Cell → Int}
    (h : W3SubCellsFrame sp₂ l0 l1 c0 c1) : W3SubCellsFrame sp₁ l0 l1 c0 c1 :=
  ⟨h.1, fun slot hs j hj => h.2 slot (by omega) j hj⟩

/-! ## Section 2: Cycle Caps & Unified Direct Solver (`w3_direct_step_at`, `w3_direct_repeat_at`, `w3_direct_launch_at`) -/

theorem init_add_native_le_coreBudget :
    CapacityBudget.initCap + CellOuter64.nativeBudget + 1000 ≤ CellRiscv64.coreBudget := by
  unfold CellRiscv64.coreBudget; omega

/-- Upper bound for ONE direct enumeration + optional insert + LLL re-entry step. -/
def w3DirectStepCap (cfg : BkzConfig) (maxDim stop nodeUB : Nat) : Nat :=
  let L0 := hlLimbsAt maxDim stop
  let Ld := L0 + 2
  blk36CyclesBound cfg.beta Ld +
  enumCyclesBoundOf cfg L0 nodeUB +
  blk39CyclesBound cfg cfg.beta Ld +
  max (insertCyclesCap cfg + 2) (blk38CyclesBound maxDim cfg.beta 28) +
  CellRiscv64.coreBudget + 500

/-- Upper bound for a direct call with `rep` (`rep = false`: 1 step; `rep = true`: `hlResetFuel1 + 1` steps). -/
def w3DirectRunCap (cfg : BkzConfig) (maxDim node0 : Nat) (rep : Bool) : Nat :=
  let stepCap := w3DirectStepCap cfg maxDim maxDim node0
  (if rep then hlResetFuel1 maxDim + 1 else 1) * stepCap + 100

theorem w3DirectStepCap_mono {cfg : BkzConfig} {maxDim stop1 stop2 n1 n2 : Nat}
    (hs : stop1 ≤ stop2) (hsm : stop2 ≤ maxDim) (hn : n1 ≤ n2) :
    w3DirectStepCap cfg maxDim stop1 n1 ≤ w3DirectStepCap cfg maxDim stop2 n2 := by
  unfold w3DirectStepCap
  dsimp only
  have hL : hlLimbsAt maxDim stop1 ≤ hlLimbsAt maxDim stop2 := w3_hlLimbsAt_mono hs hsm
  have hLd : hlLimbsAt maxDim stop1 + 2 ≤ hlLimbsAt maxDim stop2 + 2 := by omega
  have h37 : blk37CyclesBound cfg.beta (hlLimbsAt maxDim stop1 + 2) ≤
      blk37CyclesBound cfg.beta (hlLimbsAt maxDim stop2 + 2) := by
    unfold blk37CyclesBound; gcongr
  have hfl : Digit32Floor.budget (2 * (hlLimbsAt maxDim stop1 + 2) + 2) (hlLimbsAt maxDim stop1 + 2) ≤
      Digit32Floor.budget (2 * (hlLimbsAt maxDim stop2 + 2) + 2) (hlLimbsAt maxDim stop2 + 2) := by
    unfold Digit32Floor.budget
    have h1 : 2 * (hlLimbsAt maxDim stop1 + 2) + 2 - (hlLimbsAt maxDim stop1 + 2) + 1 =
        hlLimbsAt maxDim stop1 + 5 := by omega
    have h2 : 2 * (hlLimbsAt maxDim stop2 + 2) + 2 - (hlLimbsAt maxDim stop2 + 2) + 1 =
        hlLimbsAt maxDim stop2 + 5 := by omega
    rw [h1, h2]; gcongr
  have h36 : blk36CyclesBound cfg.beta (hlLimbsAt maxDim stop1 + 2) ≤
      blk36CyclesBound cfg.beta (hlLimbsAt maxDim stop2 + 2) := by
    unfold blk36CyclesBound; gcongr
  have hen : enumCyclesBoundOf cfg (hlLimbsAt maxDim stop1) n1 ≤
      enumCyclesBoundOf cfg (hlLimbsAt maxDim stop2) n2 :=
    (w3_enumCyclesBoundOf_mono_L hL).trans (w3_enumCyclesBoundOf_mono_node hn)
  have h39 : blk39CyclesBound cfg cfg.beta (hlLimbsAt maxDim stop1 + 2) ≤
      blk39CyclesBound cfg cfg.beta (hlLimbsAt maxDim stop2 + 2) := by
    unfold blk39CyclesBound; gcongr
  omega

/-- Single-step fuel drop helper: `99^(f+1) * a0 < 100^(f+1)` and `100 * a1 < 99 * a0` implies `99^f * a1 < 100^f`. -/
theorem w3_fuel_drop_step {f a0 a1 : Nat}
    (h0 : 99 ^ (f + 1) * a0 < 100 ^ (f + 1))
    (hdrop : 100 * a1 < 99 * a0) :
    99 ^ f * a1 < 100 ^ f := by
  have h1 : 100 * (99 ^ f * a1) < 100 * 100 ^ f := by
    calc 100 * (99 ^ f * a1)
        = 99 ^ f * (100 * a1) := by ring
      _ < 99 ^ f * (99 * a0) := Nat.mul_lt_mul_of_pos_left hdrop (Nat.pow_pos (by decide))
      _ = 99 ^ (f + 1) * a0 := by rw [pow_succ]; ring
      _ < 100 ^ (f + 1) := h0
      _ = 100 * 100 ^ f := by rw [pow_succ]; ring
  exact Nat.lt_of_mul_lt_mul_left h1

theorem W3SubWordsFrame.refl (sp : Nat) (w : W3Word → Word)
    (hsp : w ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp) : W3SubWordsFrame sp w w :=
  ⟨rfl, hsp, fun _ _ _ _ => rfl⟩

theorem W3SubWordsFrame.trans {sp : Nat} {w0 w1 w2 : W3Word → Word}
    (h1 : W3SubWordsFrame sp w0 w1) (h2 : W3SubWordsFrame sp w1 w2) :
    W3SubWordsFrame sp w0 w2 :=
  ⟨h2.1.trans h1.1, h2.2.1, fun slot hs f hf => (h2.2.2 slot hs f hf).trans (h1.2.2 slot hs f hf)⟩

/-- **Unified Single Direct Pass** starting at `IDX_W3_LAUNCH_SUB` (`fromLaunch = true`) or
`IDX_W3_W3_LS_DIRECT` (`fromLaunch = false`) for ANY `(base, stop, mode, rep, sp)`:
executes `blk42_w3LaunchSub_direct[_entry]_at` → optional `blk36_dualBackSub_at` → `bkz_enum_model_core_at` →
`w3_hook_enumDone_at` → `blk39_w3EnumDone_at` → either (`passed = false`: `blk44_afterNoImp_at` → exit!) or
(`passed = true`: Primal/Dual insert → `blk44_afterInsert_at` → `w3_reenter_lll_at` → `blk40_w3Entry_dispatch_at` →
optional `blk44_subResume_at` → either loop back to `IDX_W3_W3_LS_DIRECT` if `rep = true`, or exit)! -/
theorem w3_direct_step_at {maxDim S a b p k base stop sp outerPos : Nat} {cfg : BkzConfig}
    {mode rep och0 : Bool} (fromLaunch : Bool)
    (hs : W3SpaceOk maxDim cfg S a b)
    (hLaunch : fromLaunch = true → stop - base ≤ cfg.betaLvl1 ∧ cfg.betaLvl1 < 2 ^ 33)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hpos : base + 2 ≤ stop) (hstop : stop ≤ k)
    (hsB : stop - base ≤ cfg.beta) (hsD : stop - base ≤ dualNuDim cfg) (hs96 : stop - base ≤ 96)
    (hsp : sp ≤ 2) (hop : outerPos < 2 ^ 63)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (b0 : Hex.Matrix Int k k) (s0 : State)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (core0 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b0 s0
      live w3Live cells w3Cells words w3Words)
    (hpc0 : s0.pc = pcAt (if fromLaunch then IDX_W3_LAUNCH_SUB else IDX_W3_W3_LS_DIRECT))
    (h21 : s0.getReg .x21 = BitVec.ofNat 64 base)
    (h22 : s0.getReg .x22 = BitVec.ofNat 64 stop)
    (h23 : s0.getReg .x23 = BitVec.ofNat 64 (if mode then 1 else 0))
    (h24 : s0.getReg .x24 = BitVec.ofNat 64 (if rep then 1 else 0))
    (hWAct : sp = 0 → rep = false → w3Words ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hWPos : w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos)
    (hWOCh : w3Words ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0))
    (nodeCap : Nat)
    (hModelAndCh : ∀ (sState : Hex.Internal.LLLState k k),
      sState.b = b0 → TargetBounds.Boundary sState → Hex.isLLLReduced b0 (99 / 100) (1 / 2) →
      let L0 := hlLimbsAt maxDim stop
      let mod : EnumModel (stop - base) :=
        if mode then dualModel sState base stop (by omega) hstop
        else primalModel sState base stop (by omega) hstop
      EnumCtx cfg L0 (some (bkzTightRegs cfg p k a b)) (bkzHeap p k a b) k base stop sState →
      Nonempty (EnumModelCtx cfg L0 (some (bkzTightRegs cfg p k a b)) (bkzHeap p k a b) base stop mod) ∧
      (∃ ch : ChernoffProfile (stop - base) (mGsRatio mod), ch.nodeUB ≤ nodeCap) ∧
      (mode = false → ∃ Y : ℚ, 0 < Y ∧
        (∀ t : Fin (stop - base), (1 : ℝ) / (Y : ℝ) ^ 2 ≤ blockGsRatio sState base stop hstop t.val) ∧
        3 * Y * ((3 : ℚ) / 2) ^ (stop - base - 1) < (2 : ℚ) ^ 60)) :
    ∃ (b1 : Hex.Matrix Int k k) (passed : Bool) (t : State) (steps cycles : Nat)
      (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
      (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
      (words' : BkzWord → Word) (w3Words' : W3Word → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ w3DirectStepCap cfg maxDim stop nodeCap ∧
      cycles ≤ w3DirectStepCap cfg maxDim stop nodeCap ∧
      t.pc = pcAt (if passed ∧ rep then IDX_W3_W3_LS_DIRECT
                   else if sp = 0 then IDX_W3_OUTER_LOOP else IDX_W3_FRAME_STEP) ∧
      W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b1 t
        live' w3Live' cells' w3Cells' words' w3Words' ∧
      W3SubWordsFrame sp w3Words w3Words' ∧
      W3SubCellsFrame sp w3Live w3Live' w3Cells w3Cells' ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 || passed then 1 else 0) ∧
      w3Words' ⟨.w3Persist, W3P_RET_FLAG⟩ = BitVec.ofNat 64 (if passed then 1 else 0) ∧
      (sp = 0 → !(passed && rep) = true →
        w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 (outerPos + 1)) ∧
      (sp ≠ 0 → w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos) ∧
      (passed = true → rep = true →
        w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos ∧
        t.getReg .x21 = BitVec.ofNat 64 base ∧
        t.getReg .x22 = BitVec.ofNat 64 stop ∧
        t.getReg .x23 = BitVec.ofNat 64 (if mode then 1 else 0) ∧
        t.getReg .x24 = BitVec.ofNat 64 1) ∧
      (passed = false → b1 = b0) ∧
      (passed = false → if mode then DualClean99 b1 base stop hstop else PrimalClean99 b1 base stop) ∧
      (passed = true →
        100 * Hex.GramSchmidt.Int.gramDet b1 (if mode then stop - 1 else base + 1) (by split_ifs <;> omega) <
          99 * Hex.GramSchmidt.Int.gramDet b0 (if mode then stop - 1 else base + 1) (by split_ifs <;> omega)) ∧
      (∀ r (hr : r ≤ k), (r ≤ base ∨ stop ≤ r) → SpanOrDrop99 b0 b1 r hr) ∧
      SpanOrDrop99 b0 b1 (if mode then stop - 1 else base + 1) (by split_ifs <;> omega) ∧
      (mode = false →
        (Hex.GramSchmidt.Int.gramDet b1 (base + 1) (by omega) : ℝ) ^ (stop - base) ≤
          (gammaBarRatCE96_99 (stop - base) : ℝ) ^ (stop - base) *
            (Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℝ) ^ (stop - base - 1) *
            (Hex.GramSchmidt.Int.gramDet b0 stop hstop : ℝ)) ∧
      PrefixEqOfCutEq base (by omega) b0 b1 ∧
      SuffixEqOfCutEq stop hstop b0 b1 := by
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hk_cfg : k ≤ cfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hm1 : 1 ≤ maxDim := by omega
  have acc := hs.w3Access hkp hp
  have accT := hs.bkzTightAccess hkp hp
  have hsubT := hs.bkzTightRegs_sub hkp hp
  have hspace := (hs.w3_layout_facts hkp hp).2
  let L0 := hlLimbsAt maxDim stop
  let Ld := L0 + 2
  have hL0_pos : 0 < L0 := hlLimbsAt_pos maxDim stop
  have hLd_pos : 0 < Ld := by dsimp [Ld]; omega
  have hLd_le : Ld ≤ detLimbBound cfg := hlLimbsAt_add_two_le_det hm1 hs.maxDim_le (hstop.trans (hkp.trans hp)) hs.dim_le_cfg
  have hL0_le : L0 ≤ detLimbBound cfg := by omega
  obtain ⟨sState, hb0, hBound, hRed, hView⟩ := core0.nativeState
  have hind0 : sState.b.independent := hBound.independent
  have hnat0 : HasNativeBase cells sState := hasNativeBase_of_nativeView hView core0.constOne
  have hdetL0 : ∀ j : Fin (k + 1), j.val ≤ stop → ((sState.d.get j : Int)).natAbs < 2 ^ (32 * L0) :=
    fun j hj => det_natAbs_lt_hlLimbs hk1 hkp hp hstop basis hinput sState hBound (hb0 ▸ hRed) (hb0 ▸ core0.fullDet) j hj
  have hctx : EnumCtx cfg L0 (some (bkzTightRegs cfg p k a b)) (bkzHeap p k a b) k base stop sState :=
    ⟨hs.cfg_valid, hL0_pos, hL0_le, hk_cfg, hpos, hstop, hsB, hBound, hdetL0, hb0 ▸ hRed, accT⟩
  obtain ⟨⟨ctxM⟩, ⟨ch, hch_le⟩, hPrimalY⟩ := hModelAndCh sState hb0 hBound hRed hctx
  -- Step 1: `blk42_w3LaunchSub_direct[_entry]_at` → `IDX_W3_DUAL_PREP` or `IDX_COMPUTE_WEIGHTS`
  have hStep1 : ∃ s1 bs1 w3W1,
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 s1 bs1 bs1 ∧ bs1 ≤ 40 ∧
      s1.pc = pcAt (if mode then IDX_W3_DUAL_PREP else IDX_COMPUTE_WEIGHTS) ∧
      W3Realizes cfg s1 (bkzHeap p k a b) live w3Live cells w3Cells words w3W1 ∧
      w3W1 ⟨.w3Persist, W3P_IN_DUAL⟩ = BitVec.ofNat 64 (if mode then 1 else 0) ∧
      w3W1 ⟨.w3Persist, W3P_SUB_MODE⟩ = BitVec.ofNat 64 (if rep then 1 else 0) ∧
      w3W1 ⟨.w3Persist, W3P_SUB_BASE⟩ = BitVec.ofNat 64 base ∧
      w3W1 ⟨.w3Persist, W3P_SUB_STOP⟩ = BitVec.ofNat 64 stop ∧
      w3W1 ⟨.w3Persist, W3P_ACTIVE⟩ = (if sp ≠ 0 ∨ rep = true then BitVec.ofNat 64 2 else w3Words ⟨.w3Persist, W3P_ACTIVE⟩) ∧
      (∀ w : W3Word, w ≠ ⟨.w3Persist, W3P_ACTIVE⟩ → w ≠ ⟨.w3Persist, W3P_IN_DUAL⟩ →
        w ≠ ⟨.w3Persist, W3P_SUB_MODE⟩ → w ≠ ⟨.w3Persist, W3P_SUB_BASE⟩ → w ≠ ⟨.w3Persist, W3P_SUB_STOP⟩ →
        w3W1 w = w3Words w) ∧
      s1.getMem (slotAddress (bkzHeap p k a b) SLOT_POS) = BitVec.ofNat 64 base ∧
      s1.getMem (slotAddress (bkzHeap p k a b) SLOT_STOP) = BitVec.ofNat 64 stop ∧
      s1.getMem (slotAddress (bkzHeap p k a b) SLOT_S) = BitVec.ofNat 64 (stop - base) ∧
      s1.getMem (slotAddress (bkzHeap p k a b) SLOT_FOUND) = 0#64 ∧
      SlotsBelowEq (bkzHeap p k a b) 49 s0 s1 ∧
      s1.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧ s1.getReg .x30 = s0.getReg .x30 := by
    cases fromLaunch with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hpc0
      obtain ⟨s1, bs1, w3W1, hc1, hbs1, hrest⟩ :=
        blk42_w3LaunchSub_direct_entry_at hs.cfg_valid hs.w3_on hpos (by omega) hsp hWSp acc s0 hpc0
          h21 h22 h23 h24 core0.reg29 core0.realizes
      exact ⟨s1, bs1, w3W1, hc1, by omega, hrest⟩
    | true =>
      simp only [↓reduceIte] at hpc0
      obtain ⟨hleL1, hb1Lt⟩ := hLaunch rfl
      exact blk42_w3LaunchSub_direct_at hs.cfg_valid hs.w3_on hpos (by omega) hsp hleL1 hb1Lt hWSp acc s0 hpc0
        h21 h22 h23 h24 core0.reg29 core0.realizes
  obtain ⟨s1, bs1, w3W1, hc1, hbs1, hpc1, hreal1, h1_inD, h1_subM, h1_subB, h1_subS, h1_act, h1_oth,
      h1_pos, h1_stop, h1_s, h1_found, hsl01, h1_29, h1_30⟩ := hStep1
  have h1_30' : s1.getReg .x30 = BitVec.ofNat 64 k := h1_30.trans core0.reg30
  have h1_dest : s1.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
    (hsl01 1 (by decide)).trans core0.slotDest
  have h1_dim : s1.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
    (hsl01 2 (by decide)).trans core0.slotDim
  -- Step 2: Optional `blk36_dualBackSub_at` (`mode = true`) → `IDX_COMPUTE_WEIGHTS`
  have hDetLd : ∀ j, j ≤ stop - base → (cells (.base ⟨.determinant, base + j⟩)).natAbs < 2 ^ (32 * Ld) := by
    intro j hj
    rw [hnat0.det_eq (base + j) (by omega)]
    exact lt_of_lt_of_le (hdetL0 ⟨base + j, by omega⟩ (by dsimp; omega))
      (Nat.pow_le_pow_right (by decide) (by dsimp [Ld]; omega))
  have hNuLd : ∀ r u, u < r → r < stop - base →
      (cells (.base ⟨.nu, 1024 * (base + r) + (base + u)⟩)).natAbs < 2 ^ (32 * Ld) := by
    intro r u hur hrs
    rw [hnat0.nu_eq (base + r) (base + u) (by omega) (by omega)]
    have hnu := hctx.nu_natAbs_lt_L ⟨base + r, by omega⟩ ⟨base + u, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    exact lt_of_lt_of_le hnu (Nat.pow_le_pow_right (by decide) (by dsimp [Ld]; omega))
  have hDualLd : ∀ u d (hd : d ≤ u) (hu : u < stop - base),
      (dualNuInt sState.b ⟨base + u, by omega⟩ d (by dsimp; omega)).natAbs < 2 ^ (32 * Ld) := by
    intro u d hd hu
    have hsize : ∀ i j : Fin k, j.val < i.val → |gsoCoeffMat sState.b i j| ≤ (1 : ℚ) / 2 := by
      intro i j hlt
      have hsr := (hb0 ▸ hRed).1 i.val j.val i.isLt hlt
      dsimp only at hsr
      have hsq : |gsoCoeffMat sState.b i j| ^ 2 ≤ ((1 : ℚ) / 2) ^ 2 := by rw [sq_abs, sq, sq]; exact hsr
      nlinarith only [hsq, abs_nonneg (gsoCoeffMat sState.b i j)]
    have h1 := dualNuInt_natAbs_lt_pow56 sState.b hind0 hsize ⟨base + u, by omega⟩ d (by dsimp; omega) (by omega)
    have hd_lt := hdetL0 ⟨base + u, by omega⟩ (by dsimp; omega)
    rw [hBound.valid.d_eq (base + u) (by omega)] at hd_lt
    have hd_lt' : Hex.GramSchmidt.Int.gramDet sState.b (base + u) (by omega) < 2 ^ (32 * L0) := by simpa using hd_lt
    have hpow : 2 ^ 56 * 2 ^ (32 * L0) ≤ 2 ^ (32 * Ld) := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by dsimp [Ld]; omega)
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ hd_lt'.le)) hpow
  let mod : EnumModel (stop - base) :=
    if mode then dualModel sState base stop (by omega) hstop
    else primalModel sState base stop (by omega) hstop
  have hPrep : ∃ s2 bs2 bc2 w3Live2 cells2 w3Cells2,
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s1 s2 bs2 bc2 ∧
      bs2 ≤ blk36CyclesBound cfg.beta Ld ∧ bc2 ≤ blk36CyclesBound cfg.beta Ld ∧
      s2.pc = pcAt IDX_COMPUTE_WEIGHTS ∧
      W3Realizes cfg s2 (bkzHeap p k a b) live w3Live2 cells2 w3Cells2 words w3W1 ∧
      W3SubCellsFrame sp w3Live w3Live2 w3Cells w3Cells2 ∧
      HasBlockMem cells2 base stop mod ∧
      cells2 (.base constantOne) = 1 ∧
      CellLovasz64.Constants (fun c => cells2 (.base c)) ∧
      (mode = false → cells2 = cells ∧ w3Cells2 = w3Cells) ∧
      (mode = true →
        (∀ a' b', b' < a' → a' < stop - base → w3Live2 ⟨.w3DualNu, a' * dualNuDim cfg + b'⟩) ∧
        (∀ a' b', b' < a' → a' < stop - base →
          w3Cells2 ⟨.w3DualNu, a' * dualNuDim cfg + b'⟩ =
            cells (.base ⟨.nu, 1024 * (stop - 1 - b') + (stop - 1 - a')⟩)) ∧
        (∃ w3Pre : W3Cell → Int,
          BaseNonWideEq (toggleBaseCells cfg base stop cells w3Pre) cells2 ∧
          w3Cells2 = toggleW3Cells cfg base stop cells w3Pre ∧
          (∀ a' b', b' < a' → a' < stop - base →
            (w3Pre ⟨.w3DualNu, a' * dualNuDim cfg + b'⟩).natAbs < 2 ^ (32 * Ld)))) ∧
      SlotsBelowEq (bkzHeap p k a b) 54 s1 s2 ∧
      s2.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
      s2.getReg .x30 = BitVec.ofNat 64 k := by
    cases mode with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hpc1 ⊢
      have hbm : HasBlockMem cells base stop (primalModel sState base stop (by omega) hstop) :=
        hnat0.toBlockMem base stop (by omega) hstop
      refine ⟨s1, 0, 0, w3Live, cells, w3Cells, Cps.refl _ _ _, Nat.zero_le _, Nat.zero_le _,
        hpc1, hreal1, W3SubCellsFrame.refl sp w3Live w3Cells, hbm, core0.constOne, core0.consts,
        fun _ => ⟨rfl, rfl⟩, False.elim, SlotsBelowEq.refl _ _ _, h1_29, h1_30'⟩
    | true =>
      simp only [↓reduceIte] at hpc1 ⊢
      obtain ⟨s2, bs2, bc2, w3Live2, cells2, w3Cells2, hc2, hbs2, hbc2, hpc2, hreal2,
          hlive2_mono, hlive2_dn, hwc2_oth, _, hwc2_dn, hbm2, hpre2, hsl12, h2_29, h2_30⟩ :=
        blk36_dualBackSub_at hs.cfg_valid hs.w3_on hLd_pos hLd_le hpos hstop hk1024 hsD hs96
          hBound.valid hind0 hnat0 hDetLd hNuLd hDualLd acc s1 hpc1 h1_29 h1_pos h1_stop h1_s hreal1
      have hblk36_mono : blk36CyclesBound (stop - base) Ld ≤ blk36CyclesBound cfg.beta Ld := by
        unfold blk36CyclesBound blk37CyclesBound; gcongr
      obtain ⟨w3Pre, hbnw_pre, hwc2_eq, hw3Pre_bd⟩ := hpre2
      have hc2_const : ∀ c : Cell, c.kind = .constant → cells2 (.base c) = cells (.base c) := fun c hc => by
        rw [hbnw_pre c (by rw [hc]; decide)]
        cases c with | mk knd idx => cases hc; rfl
      refine ⟨s2, bs2, bc2, w3Live2, cells2, w3Cells2, hc2, hbs2.trans hblk36_mono, hbc2.trans hblk36_mono,
        hpc2, hreal2, ⟨hlive2_mono, fun slot _ j _ => hwc2_oth ⟨.w3SavedDet, 3 * slot + j⟩ (by intro h; cases h)⟩,
        hbm2, (hc2_const constantOne rfl).trans core0.constOne,
        ⟨(hc2_const _ rfl).trans core0.consts.1, (hc2_const _ rfl).trans core0.consts.2⟩,
        fun h => Bool.noConfusion h, fun _ => ⟨hlive2_dn, hwc2_dn, ⟨w3Pre, hbnw_pre, hwc2_eq, hw3Pre_bd⟩⟩,
        hsl12, h2_29, h2_30.trans h1_30'⟩
  obtain ⟨s2, bs2, bc2, w3Live2, cells2, w3Cells2, hc2, hbs2, hbc2, hpc2, hreal2,
      hcf02, hbm2, hC1_2, hCo2, hModeF2, hModeT2, hsl12, h2_29, h2_30⟩ := hPrep
  -- Step 3: `bkz_enum_model_core_at` on `bkzTightRegs` + `w3_lift_bkz_cps` → `IDX_ENUM_DONE`
  have hbm2' : HasBlockMem (fun | .base c => cells2 (.base c) | .bkz _ => 0) base stop mod :=
    ⟨hbm2.det_eq, hbm2.nu_eq, hbm2.const_one⟩
  obtain ⟨found, zBest, s3, st3, cy3, live3, cells3, words3, hc3_t, hst3, hcy3, hpc3, hBkzReal3,
      hLiveW3, hLiveBud3, hValW3, hValBud3, hFound3, hNonWide3, _, hsl23, h3_29, h3_30,
      hBestZ3, hzNe, _, hOpt3, hLt3, hEqU0⟩ :=
    bkz_enum_model_core_at ctxM ch hbm2' s2 hpc2 h2_29
      ((hsl12 SLOT_POS (by unfold SLOT_POS; decide)).trans h1_pos)
      ((hsl12 SLOT_STOP (by unfold SLOT_STOP; decide)).trans h1_stop)
      ((hsl12 SLOT_S (by unfold SLOT_S; decide)).trans h1_s)
      ((hsl12 SLOT_FOUND (by unfold SLOT_FOUND; decide)).trans h1_found)
      hreal2.bkz.toBase (fun w hw => hreal2.bkz.wordVal w hw)
  obtain ⟨hc3, hreal3⟩ := w3_lift_bkz_cps hsubT hspace hreal2 hc3_t hBkzReal3
  have hst3' : st3 ≤ enumCyclesBoundOf cfg L0 nodeCap :=
    le_trans (hst3.trans (Nat.sub_le _ _)) (w3_enumCyclesBoundOf_mono_node hch_le)
  have hcy3' : cy3 ≤ enumCyclesBoundOf cfg L0 nodeCap :=
    le_trans (hcy3.trans (Nat.sub_le _ _)) (w3_enumCyclesBoundOf_mono_node hch_le)
  -- Step 4: `w3_hook_enumDone_at` (`IDX_ENUM_DONE` → `IDX_W3_ENUM_DONE`)
  obtain ⟨s3b, hc3b, hpc3b, hm3b, hr3b⟩ := w3_hook_enumDone_at (cfg := cfg) (regions := some (bkzExtRegs cfg p k S a b)) hs.w3_on s3 hpc3
  -- Step 5: `blk39_w3EnumDone_at` (`IDX_W3_ENUM_DONE` → `IDX_W3_DUAL_INSERT` / `IDX_INSERT_COPY_NEG` / `IDX_W3_AFTER_NOIMP`)
  have hDetP1_3 : (cells3 (.base ⟨.determinant, base + 1⟩)).natAbs < 2 ^ (32 * Ld) := by
    rw [hNonWide3 ⟨.determinant, base + 1⟩ (by intro h; cases h)]
    cases mode with
    | false => rw [(hModeF2 rfl).1]; exact hDetLd 1 (by omega)
    | true =>
      obtain ⟨_, _, w3Pre, hbnw_pre, _, _⟩ := hModeT2 rfl
      rw [hbnw_pre ⟨.determinant, base + 1⟩ (by intro h; cases h), toggleBaseCells_det (by omega) cells w3Pre 1 (by omega)]
      have hidx : stop - 1 = base + (stop - base - 1) := by omega
      rw [hidx]; exact hDetLd (stop - base - 1) (by omega)
  have hDualPre3 : mode = true →
      (∀ a' b', b' < a' → a' < stop - base → w3Live2 ⟨.w3DualNu, a' * dualNuDim cfg + b'⟩) ∧
      (∀ r u, u < r → r < stop - base →
        (cells3 (.base ⟨.nu, 1024 * (base + r) + (base + u)⟩)).natAbs < 2 ^ (32 * Ld)) ∧
      (∀ a' b', b' < a' → a' < stop - base →
        (w3Cells2 ⟨.w3DualNu, a' * dualNuDim cfg + b'⟩).natAbs < 2 ^ (32 * Ld)) ∧
      (∀ j, j ≤ stop - base → (cells3 (.base ⟨.determinant, base + j⟩)).natAbs < 2 ^ (32 * Ld)) := by
    intro hmT
    obtain ⟨hlive_dn, hwc2_dn, w3Pre, hbnw_pre, _, hw3Pre_bd⟩ := hModeT2 hmT
    refine ⟨hlive_dn, ?_, ?_, ?_⟩
    · intro r u hur hrs
      rw [hNonWide3 ⟨.nu, 1024 * (base + r) + (base + u)⟩ (by intro h; cases h),
          hbnw_pre ⟨.nu, 1024 * (base + r) + (base + u)⟩ (by intro h; cases h),
          toggleBaseCells_nu (by omega) cells w3Pre hur hrs]
      exact hw3Pre_bd (stop - base - 1 - u) (stop - base - 1 - r) (by omega) (by omega)
    · intro a' b' hba has
      rw [hwc2_dn a' b' hba has]
      have h1 : stop - 1 - b' = base + (stop - base - 1 - b') := by omega
      have h2 : stop - 1 - a' = base + (stop - base - 1 - a') := by omega
      rw [h1, h2]; exact hNuLd _ _ (by omega) (by omega)
    · intro j hj
      rw [hNonWide3 ⟨.determinant, base + j⟩ (by intro h; cases h),
          hbnw_pre ⟨.determinant, base + j⟩ (by intro h; cases h),
          toggleBaseCells_det (by omega) cells w3Pre j hj]
      have h1 : stop - j = base + (stop - base - j) := by omega
      rw [h1]; exact hDetLd (stop - base - j) (by omega)
  have hsl_1_3b : SlotsBelowEq (bkzHeap p k a b) 53 s1 s3b :=
    fun slot hs => (getMem_of_mem_eq hm3b _).trans ((hsl23 slot hs).trans (hsl12 slot (by omega)))
  obtain ⟨s4, bs4, bc4, live4, cells4, hc4, hbs4, hbc4, hpc4, hreal4, _, hbnw4, _, hsl34, h4_29, h4_30⟩ :=
    blk39_w3EnumDone_at hs.cfg_valid hs.w3_on hLd_pos hLd_le hpos (by omega) hsD acc
      ((hNonWide3 constantOne (by decide)).trans hC1_2) hLiveBud3 hLiveW3 hDetP1_3 mode h1_inD hDualPre3 found
      s3b hpc3b ((hr3b .x29).trans h3_29)
      ((hsl_1_3b SLOT_POS (by unfold SLOT_POS; decide)).trans h1_pos)
      ((hsl_1_3b SLOT_STOP (by unfold SLOT_STOP; decide)).trans h1_stop)
      ((hsl_1_3b SLOT_S (by unfold SLOT_S; decide)).trans h1_s)
      ((getMem_of_mem_eq hm3b _).trans hFound3) (hreal3.of_mem_eq hm3b)
  have hblk39_mono : blk39CyclesBound cfg (stop - base) Ld ≤ blk39CyclesBound cfg cfg.beta Ld := by
    unfold blk39CyclesBound blk37CyclesBound; gcongr
  have h4_30' : s4.getReg .x30 = BitVec.ofNat 64 k := h4_30.trans ((hr3b .x30).trans (h3_30.trans h2_30))
  have hsl_1_4 : SlotsBelowEq (bkzHeap p k a b) 53 s1 s4 := hsl_1_3b.trans (fun slot hs => hsl34 slot (by omega))
  have h4_dest : s4.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
    (hsl_1_4 1 (by decide)).trans h1_dest
  have h4_dim : s4.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
    (hsl_1_4 2 (by decide)).trans h1_dim
  -- Restore `HasNativeBase cells4 sState`, `HasBasisMat`, `Constants`, `constOne`, and `w3SavedDet` framing!
  have hRestored : Controller64.NativeView (CellPlan64.project (fun c => cells4 (.base c))) sState ∧
      CellLovasz64.Constants (fun c => cells4 (.base c)) ∧ cells4 (.base constantOne) = 1 := by
    cases mode with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbnw4
      have hbnw04 : BaseNonWideEq cells cells4 := fun c hnw =>
        (hbnw4 c hnw).trans ((hNonWide3 c hnw).trans (by rw [(hModeF2 rfl).1]))
      exact ⟨nativeView_of_baseNonWideEq hbnw04 hView,
        ⟨(hbnw04 _ (by decide)).trans core0.consts.1, (hbnw04 _ (by decide)).trans core0.consts.2⟩,
        (hbnw04 constantOne (by decide)).trans core0.constOne⟩
    | true =>
      simp only [↓reduceIte] at hbnw4
      obtain ⟨_, _, w3Pre, hbnw_pre, hwc2_eq, _⟩ := hModeT2 rfl
      have hbnw_pre3 : BaseNonWideEq (toggleBaseCells cfg base stop cells w3Pre) cells3 :=
        fun c hnw => (hNonWide3 c hnw).trans (hbnw_pre c hnw)
      rw [hwc2_eq] at hbnw4
      have hnat_tog := toggle_restores_nativeBase (by omega) hstop hk1024 hsD hnat0 hbnw_pre3
      have hnat4 : HasNativeBase cells4 sState := HasNativeBase.of_nonWideEq hnat_tog hbnw4
      have hc4_const : ∀ c : Cell, c.kind = .constant → cells4 (.base c) = cells (.base c) := fun c hc => by
        rw [hbnw4 c (by rw [hc]; decide)]
        cases c with | mk knd idx =>
        cases knd <;> try cases hc
        change cells3 (.base ⟨.constant, idx⟩) = _
        rw [hNonWide3 ⟨.constant, idx⟩ (by intro h; cases h), hbnw_pre ⟨.constant, idx⟩ (by intro h; cases h)]
        rfl
      exact ⟨hnat4.1,
        ⟨(hc4_const _ rfl).trans core0.consts.1, (hc4_const _ rfl).trans core0.consts.2⟩,
        hnat4.2⟩
  have hcf04 : W3SubCellsFrame sp w3Live w3Live2 w3Cells
      (if mode then toggleW3Cells cfg base stop cells3 w3Cells2 else w3Cells2) := by
    refine ⟨hcf02.1, fun slot hslot j hj => ?_⟩
    cases mode with
    | false => exact hcf02.2 slot hslot j hj
    | true => exact hcf02.2 slot hslot j hj
  -- Match `passed` to the exact mathematical `(99/100)` improvement condition!
  let passed : Bool := found && decide (100 * (cells3 (.bkz ⟨.bkzBudget, 0⟩) + 1) <
    99 * (cells3 (.bkz ⟨.bkzW, 0⟩) * (cells3 (.base ⟨.determinant, base + 1⟩) * cells3 (.base ⟨.determinant, base + 1⟩))))
  have hdet1_eq : cells3 (.base ⟨.determinant, base + 1⟩) = mD1 mod ⟨0, by omega⟩ := by
    rw [hNonWide3 ⟨.determinant, base + 1⟩ (by intro h; cases h)]
    exact hbm2.det_eq ⟨1, by omega⟩
  have hinit_eq : cells3 (.bkz ⟨.bkzW, 0⟩) * (cells3 (.base ⟨.determinant, base + 1⟩) * cells3 (.base ⟨.determinant, base + 1⟩)) =
      mClearedNorm mod (mUnit0 (stop - base)) := by
    rw [hValW3, hdet1_eq, mClearedNorm_unit0 mod (by omega), sq]
  have hbud_eq : cells3 (.bkz ⟨.bkzBudget, 0⟩) + 1 = mClearedNorm mod zBest := by
    rw [hValBud3]; ring
  have hpassed_iff : passed = true ↔
      100 * mClearedNorm mod zBest < 99 * mClearedNorm mod (mUnit0 (stop - base)) := by
    dsimp only [passed]; rw [hbud_eq, hinit_eq, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro hlt
      refine ⟨?_, hlt⟩
      cases hf : found with
      | true => rfl
      | false =>
        have hz0 := hEqU0 hf
        rw [hz0] at hlt
        have hposN := mClearedNorm_pos_of_ne_zero mod ctxM.dPos (mUnit0_ne_zero (by omega : 0 < stop - base))
        omega
  have hc_04 := (((hc1.trans hc2).trans hc3).trans hc3b).trans hc4
  -- Branch on `passed = false` vs `passed = true`!
  cases hpB : passed with
  | false =>
    have hnoImp : ¬ (100 * mClearedNorm mod zBest < 99 * mClearedNorm mod (mUnit0 (stop - base))) :=
      fun h => by have := hpassed_iff.mpr h; rw [hpB] at this; exact Bool.noConfusion this
    have hclean : if mode then DualClean99 b0 base stop hstop else PrimalClean99 b0 base stop := by
      cases mode with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hOpt3 hnoImp ⊢
        rw [← hb0]
        exact primalClean99_of_enum_noImp sState hBound.valid hind0 base stop hpos hstop zBest hOpt3 hnoImp
      | true =>
        simp only [↓reduceIte] at hOpt3 hnoImp ⊢
        rw [← hb0]
        exact dualClean99_of_enum_noImp sState hBound.valid base stop hpos hstop zBest hOpt3 hnoImp
    have hsvpF : mode = false →
        (Hex.GramSchmidt.Int.gramDet b0 (base + 1) (by omega) : ℝ) ^ (stop - base) ≤
          (gammaBarRatCE96_99 (stop - base) : ℝ) ^ (stop - base) *
            (Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℝ) ^ (stop - base - 1) *
            (Hex.GramSchmidt.Int.gramDet b0 stop hstop : ℝ) := by
      intro hmF; subst hmF
      simp only [Bool.false_eq_true, ↓reduceIte] at hclean
      have h1 := primalClean99_gramDet_pow_le_ce96 b0 (hb0 ▸ hind0) base stop (by omega) hstop hs96 hclean
      dsimp only at h1
      have hD0_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℝ) := by
        exact_mod_cast gramDet_pos_all b0 (hb0 ▸ hind0) base (by omega)
      have hgb : (100 / 99 : ℝ) * (gammaBarRatCE96 (stop - base) : ℝ) = (gammaBarRatCE96_99 (stop - base) : ℝ) := by
        unfold gammaBarRatCE96_99; push_cast; rfl
      rw [hgb, div_pow, div_le_iff₀ (pow_pos hD0_pos _)] at h1
      have hpow : (Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℝ) ^ (stop - base) =
          (Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℝ) ^ (stop - base - 1) *
          (Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℝ) := by
        conv_lhs => rw [show stop - base = (stop - base - 1) + 1 by omega, pow_succ]
      rw [hpow] at h1
      calc _ ≤ _ := h1
        _ = _ := by field_simp [hD0_pos.ne']
    change s4.pc = pcAt (if passed then _ else IDX_W3_AFTER_NOIMP) at hpc4
    rw [hpB] at hpc4; simp only [Bool.false_eq_true, ↓reduceIte] at hpc4
    -- `blk44_afterNoImp_at`!
    have hW1_sp : w3W1 ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp :=
      (h1_oth _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hWSp
    have hW1_pos : w3W1 ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos :=
      (h1_oth _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hWPos
    obtain ⟨s5, bs5, w3W5, hc5, hbs5, hpc5, hreal5, h5_lc, h5_sp0, h5_spne, hctrl5, h5_29, h5_30⟩ :=
      blk44_afterNoImp_at hs.cfg_valid hs.w3_on hsp hop hW1_sp hW1_pos acc s4 hpc4 h4_29 hreal4
    have hwf : W3SubWordsFrame sp w3Words w3W5 := by
      refine ⟨?_, ?_, fun slot hslot f hf => ?_⟩
      · have h1 : w3W1 ⟨.w3Persist, W3P_OUTER_TOUR⟩ = w3Words ⟨.w3Persist, W3P_OUTER_TOUR⟩ :=
          h1_oth _ (by decide) (by decide) (by decide) (by decide) (by decide)
        by_cases hsp0 : sp = 0
        · exact ((h5_sp0 hsp0).2.2 _ (by decide) (by decide) (by decide)).trans h1
        · exact (h5_spne hsp0 _ (by decide)).trans h1
      · by_cases hsp0 : sp = 0
        · exact ((h5_sp0 hsp0).2.2 _ (by decide) (by decide) (by decide)).trans hW1_sp
        · exact (h5_spne hsp0 _ (by decide)).trans hW1_sp
      · have hne1 : (W3Word.mk .w3Persist (W3P_FRAME_BASE + 8 * slot + f)) ≠ ⟨.w3Persist, W3P_ACTIVE⟩ := by
          intro h; injection h with _ hi; unfold W3P_FRAME_BASE W3P_ACTIVE at hi; omega
        have hne2 : (W3Word.mk .w3Persist (W3P_FRAME_BASE + 8 * slot + f)) ≠ ⟨.w3Persist, W3P_IN_DUAL⟩ := by
          intro h; injection h with _ hi; unfold W3P_FRAME_BASE W3P_IN_DUAL at hi; omega
        have hne3 : (W3Word.mk .w3Persist (W3P_FRAME_BASE + 8 * slot + f)) ≠ ⟨.w3Persist, W3P_SUB_MODE⟩ := by
          intro h; injection h with _ hi; unfold W3P_FRAME_BASE W3P_SUB_MODE at hi; omega
        have hne4 : (W3Word.mk .w3Persist (W3P_FRAME_BASE + 8 * slot + f)) ≠ ⟨.w3Persist, W3P_SUB_BASE⟩ := by
          intro h; injection h with _ hi; unfold W3P_FRAME_BASE W3P_SUB_BASE at hi; omega
        have hne5 : (W3Word.mk .w3Persist (W3P_FRAME_BASE + 8 * slot + f)) ≠ ⟨.w3Persist, W3P_SUB_STOP⟩ := by
          intro h; injection h with _ hi; unfold W3P_FRAME_BASE W3P_SUB_STOP at hi; omega
        have hne6 : (W3Word.mk .w3Persist (W3P_FRAME_BASE + 8 * slot + f)) ≠ ⟨.w3Persist, W3P_OUTER_POS⟩ := by
          intro h; injection h with _ hi; unfold W3P_FRAME_BASE W3P_OUTER_POS at hi; omega
        have hne7 : (W3Word.mk .w3Persist (W3P_FRAME_BASE + 8 * slot + f)) ≠ ⟨.w3Persist, W3P_RET_FLAG⟩ := by
          intro h; injection h with _ hi; unfold W3P_FRAME_BASE W3P_RET_FLAG at hi; omega
        have h1 := h1_oth _ hne1 hne2 hne3 hne4 hne5
        by_cases hsp0 : sp = 0
        · exact ((h5_sp0 hsp0).2.2 _ hne1 hne6 hne7).trans h1
        · exact (h5_spne hsp0 _ hne7).trans h1
    have h5_och : w3W5 ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 || false then 1 else 0) := by
      simp only [Bool.or_false]
      have h1 : w3W1 ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0) :=
        (h1_oth _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hWOCh
      by_cases hsp0 : sp = 0
      · exact ((h5_sp0 hsp0).2.2 _ (by decide) (by decide) (by decide)).trans h1
      · exact (h5_spne hsp0 _ (by decide)).trans h1
    refine ⟨b0, false, s5, _, _, live4, w3Live2, cells4, _, words3, w3W5,
      hc_04.trans hc5, by unfold w3DirectStepCap; dsimp only [L0, Ld] at *; omega,
      by unfold w3DirectStepCap; dsimp only [L0, Ld] at *; omega,
      by simp only [Bool.false_eq_true, false_and, ↓reduceIte]; exact hpc5,
      ⟨h5_29, h5_30.trans h4_30', (hctrl5 1 (by decide)).trans h4_dest, (hctrl5 2 (by decide)).trans h4_dim,
       hreal5, hRestored.2.1, hRestored.2.2, ⟨sState, hb0, hBound, hRed, hRestored.1⟩,
       core0.memLattice, core0.fullDet⟩,
      hwf, hcf04, h5_och, by simpa using h5_lc,
      fun hsp0 _ => ⟨(h5_sp0 hsp0).1, (h5_sp0 hsp0).2.1⟩,
      fun hspne => (h5_spne hspne _ (by decide)).trans hW1_pos,
      fun h => Bool.noConfusion h, fun _ => rfl, fun _ => hclean,
      fun h => Bool.noConfusion h, fun r hr _ => SpanOrDrop99.refl b0 r hr,
      SpanOrDrop99.refl b0 _ _, hsvpF, PrefixEqOfCutEq.refl base (by omega) b0,
      SuffixEqOfCutEq.refl stop hstop b0⟩
  | true =>
    have himp : 100 * mClearedNorm mod zBest < 99 * mClearedNorm mod (mUnit0 (stop - base)) :=
      hpassed_iff.mp hpB
    have hle_u0 : mClearedNorm mod zBest ≤ mClearedNorm mod (mUnit0 (stop - base)) := by
      have hposN := mClearedNorm_pos_of_ne_zero mod ctxM.dPos (mUnit0_ne_zero (by omega : 0 < stop - base))
      omega
    change s4.pc = pcAt (if passed then (if mode then IDX_W3_DUAL_INSERT else IDX_INSERT_COPY_NEG) else _) at hpc4
    rw [hpB, if_pos rfl] at hpc4
    -- Step 6: Execute Primal Insert (`mode = false`) or Dual Insert (`mode = true`) → `IDX_W3_AFTER_INSERT`!
    have hIns : ∃ (bIns : Hex.Matrix Int k k) (s5 : State) (st5 cy5 : Nat)
        (live5 : BkzCell → Prop) (cells5 : AnyCell → Int) (words5 : BkzWord → Word) (w3W5 : W3Word → Word),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s4 s5 st5 cy5 ∧
        st5 ≤ max (insertCyclesCap cfg + 2) (blk38CyclesBound maxDim cfg.beta 28) ∧
        cy5 ≤ max (insertCyclesCap cfg + 2) (blk38CyclesBound maxDim cfg.beta 28) ∧
        s5.pc = pcAt IDX_W3_AFTER_INSERT ∧
        W3Realizes cfg s5 (bkzHeap p k a b) live5 w3Live2 cells5
          (if mode then toggleW3Cells cfg base stop cells3 w3Cells2 else w3Cells2) words5 w3W5 ∧
        (∀ w : W3Word, w.kind = .w3Persist → w3W5 w = w3W1 w) ∧
        Initializer64.StoresBasis (CellPlan64.project (fun c => cells5 (.base c))) bIns ∧
        CellLovasz64.Constants (fun c => cells5 (.base c)) ∧
        cells5 (.base constantOne) = 1 ∧
        TargetBounds.EntryBound bIns ∧
        bIns.independent ∧
        (∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bIns v ↔ Hex.Matrix.memLattice b0 v) ∧
        Hex.GramSchmidt.Int.gramDet bIns k le_rfl = Hex.GramSchmidt.Int.gramDet b0 k le_rfl ∧
        (∀ r (hr : r ≤ k), (r ≤ base ∨ stop ≤ r) →
          Hex.GramSchmidt.Int.gramDet bIns r hr = Hex.GramSchmidt.Int.gramDet b0 r hr ∧ PrefixSpanEq b0 bIns r hr) ∧
        (∀ i : Fin k, i.val < base → bIns.row i = b0.row i) ∧
        100 * Hex.GramSchmidt.Int.gramDet bIns (if mode then stop - 1 else base + 1) (by split_ifs <;> omega) <
          99 * Hex.GramSchmidt.Int.gramDet b0 (if mode then stop - 1 else base + 1) (by split_ifs <;> omega) ∧
        (mode = false →
          (Hex.GramSchmidt.Int.gramDet bIns (base + 1) (by omega) : ℝ) ^ (stop - base) ≤
            (gammaBarRatCE96_99 (stop - base) : ℝ) ^ (stop - base) *
              (Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℝ) ^ (stop - base - 1) *
              (Hex.GramSchmidt.Int.gramDet b0 stop hstop : ℝ)) ∧
        SlotsBelowEq (bkzHeap p k a b) 54 s4 s5 ∧
        s5.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
        s5.getReg .x30 = BitVec.ofNat 64 k := by
      cases mode with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hpc4 himp hle_u0 hOpt3 ⊢
        obtain ⟨Y, hY, hgsY, hY3⟩ := hPrimalY rfl
        have hcoordY := primal_coord_bound_of_Y' (by omega) hstop sState hBound.valid hind0 (hb0 ▸ hRed) Y hY hgsY hle_u0
        have hSum60 : InsertExecution.sweepSum (stop - base) (InsertExecution.zAbs zBest) (stop - base) < 2 ^ 60 :=
          sweepSum_lt_pow60_of_coord_Y (by omega) zBest Y hY hcoordY hY3
        obtain ⟨hRow390, hFit19, hEntryIns⟩ := postInsert_primal_halfExp_544 hkp (hp.trans hs.maxDim_le)
          basis hinput b0 core0.memLattice hRed base stop (by omega) hstop zBest hzNe hSum60
        obtain ⟨s5, st5, cy5, cells5, words5, hc5, hst5, hcy5, hpc5, hreal5, hstB5, hCFr5, hsl45, h5_29, h5_30⟩ :=
          w3_exec_primal_insert_at hs hk1 hkp hp hpos hstop hsB b0 zBest ⟨hRow390, hFit19⟩ hSum60
            (hb0 ▸ hasBasisMat_of_nativeView hRestored.1) hBestZ3 s4 hpc4 h4_29 h4_30' h4_dim
            ((hsl_1_4 SLOT_POS (by unfold SLOT_POS; decide)).trans h1_pos)
            ((hsl_1_4 SLOT_S (by unfold SLOT_S; decide)).trans h1_s) hreal4
        have hdrop_proj := primal_strict_drop99_of_enum_imp sState hBound.valid hind0 base stop hpos hstop zBest himp
        have hdrop_det : 100 * Hex.GramSchmidt.Int.gramDet (euclideanInsert b0 base stop zBest) (base + 1) (by omega) <
            99 * Hex.GramSchmidt.Int.gramDet b0 (base + 1) (by omega) := by
          rw [hb0] at hdrop_proj
          have h1 := euclideanInsert_gramDet_le_projected b0 base stop (by omega) hstop (hb0 ▸ hind0) zBest hzNe
          have hu0_eq : projectedNormSq b0 base stop (blockUnit0 base stop) =
              (Hex.GramSchmidt.Int.gramDet b0 (base + 1) (by omega) : ℚ) /
              (Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℚ) := by
            rw [projectedNormSq_eq_upperTriangular b0 base stop (by omega) hstop (blockUnit0 base stop)]
            rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (stop - base))]
            · have ht : ∀ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin (stop - base)),
                  Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b0) ⟨base + t.val, by omega⟩ ⟨base + 0, by omega⟩ *
                    (blockUnit0 base stop t : ℚ) = 0 := fun t ht => by
                have hlt : 0 < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht); simp [blockUnit0, show t.val ≠ 0 by omega]
              rw [Finset.sum_eq_zero ht]; simp [blockUnit0, gso_normSq_eq_div_gramDet b0 (hb0 ▸ hind0) ⟨base, by omega⟩]
            · intro u _ hu0
              have hu : 0 < u.val := Nat.pos_of_ne_zero fun h => hu0 (Fin.ext h)
              have ht : ∀ t ∈ Finset.Ioi u,
                  Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b0) ⟨base + t.val, by omega⟩ ⟨base + u.val, by omega⟩ *
                    (blockUnit0 base stop t : ℚ) = 0 := fun t ht => by
                have hlt : u.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht); simp [blockUnit0, show t.val ≠ 0 by omega]
              rw [Finset.sum_eq_zero ht]; simp [blockUnit0, Nat.ne_of_gt hu]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hDb_pos : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℚ) := by
            exact_mod_cast gramDet_pos_all b0 (hb0 ▸ hind0) base (by omega)
          have hq : (100 : ℚ) * (Hex.GramSchmidt.Int.gramDet (euclideanInsert b0 base stop zBest) (base + 1) (by omega) : ℚ) <
              99 * (Hex.GramSchmidt.Int.gramDet b0 (base + 1) (by omega) : ℚ) := by
            calc (100 : ℚ) * (Hex.GramSchmidt.Int.gramDet (euclideanInsert b0 base stop zBest) (base + 1) (by omega) : ℚ)
                ≤ 100 * ((Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℚ) * projectedNormSq b0 base stop zBest) :=
                  mul_le_mul_of_nonneg_left h1 (by norm_num)
              _ = (Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℚ) * (100 * projectedNormSq b0 base stop zBest) := by ring
              _ < (Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℚ) * (99 * projectedNormSq b0 base stop (blockUnit0 base stop)) :=
                  mul_lt_mul_of_pos_left hdrop_proj hDb_pos
              _ = 99 * (Hex.GramSchmidt.Int.gramDet b0 (base + 1) (by omega) : ℚ) := by
                  rw [hu0_eq]; field_simp [hDb_pos.ne']
          exact_mod_cast hq
        have hsvp_ins : (Hex.GramSchmidt.Int.gramDet (euclideanInsert b0 base stop zBest) (base + 1) (by omega) : ℝ) ^ (stop - base) ≤
            (gammaBarRatCE96_99 (stop - base) : ℝ) ^ (stop - base) *
              (Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℝ) ^ (stop - base - 1) *
              (Hex.GramSchmidt.Int.gramDet b0 stop hstop : ℝ) := by
          have hopt_of : ∀ w : Fin (stop - base) → Int, w ≠ 0 →
              blockClearedNorm (Hex.Internal.LLLState.ofBasis b0) base stop hstop zBest ≤
                blockClearedNorm (Hex.Internal.LLLState.ofBasis b0) base stop hstop w := fun w hw => by
            have hofV := HexLLLTheory.LLLState.ofBasis_valid b0
            rw [blockClearedNorm_eq_of_valid _ sState hofV hBound.valid hb0.symm base stop hstop zBest,
                blockClearedNorm_eq_of_valid _ sState hofV hBound.valid hb0.symm base stop hstop w]
            exact (rvClearedNorm_le_iff sState hBound.valid hind0 base stop hstop zBest w).mp (by simpa only [mClearedNorm_primal] using hOpt3 w hw)
          have hshort := blockClearedNorm_optimal_projected_pow_le_ce96 b0 (hb0 ▸ hind0) base stop (by omega) hstop hs96 zBest hopt_of
          have hce := euclideanInsert_gramDet_pow_le gammaBarRatCE96 b0 base stop (by omega) hstop (hb0 ▸ hind0) zBest hzNe hshort
          have hle_gb : (gammaBarRatCE96 (stop - base) : ℝ) ≤ (gammaBarRatCE96_99 (stop - base) : ℝ) := by
            unfold gammaBarRatCE96_99
            have hpos_g := gammaBarRatCE96_pos_real (by omega : 1 ≤ stop - base) hs96
            push_cast; linarith
          have hpow_le := pow_le_pow_left₀ (gammaBarRatCE96_pos_real (by omega) hs96).le hle_gb (stop - base)
          have hnn1 : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℝ) ^ (stop - base - 1) := by positivity
          have hnn2 : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet b0 stop hstop : ℝ) := by positivity
          exact hce.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le hnn1) hnn2)
        refine ⟨euclideanInsert b0 base stop zBest, s5, st5, cy5, fun _ => False, cells5, words5, w3W1,
          hc5, hst5.trans (le_max_left _ _), hcy5.trans (le_max_left _ _), hpc5, hreal5, fun _ _ => rfl, hstB5,
          ⟨(hCFr5 _ (by decide) (by decide)).trans hRestored.2.1.1, (hCFr5 _ (by decide) (by decide)).trans hRestored.2.1.2⟩,
          (hCFr5 constantOne (by decide) (by decide)).trans hRestored.2.2,
          hEntryIns, euclideanInsert_independent b0 base stop zBest (hb0 ▸ hind0),
          euclideanInsert_memLattice_iff b0 base stop zBest,
          euclideanInsert_fullDet b0 base stop hstop zBest,
          fun r hr hout => ⟨euclideanInsert_gramDet_eq_outside b0 base stop zBest r hr hout,
            euclideanInsert_prefixSpanEq_outside b0 base stop zBest r hr hout⟩,
          fun i hi => euclideanInsert_row_outside b0 base stop (by omega) hstop zBest i (Or.inl hi),
          hdrop_det, fun _ => hsvp_ins, hsl45, h5_29, h5_30⟩
      | true =>
        simp only [↓reduceIte] at hpc4 himp hle_u0 ⊢
        have hZ28 := dual_coord_natAbs_lt_pow28' hpos hstop hs96 sState hBound.valid hind0 (hb0 ▸ hRed) hle_u0
        obtain ⟨hEntry390, hcapDual, hEntryIns⟩ := postInsert_dual_halfExp_544 hkp (hp.trans hs.maxDim_le)
          basis hinput b0 (hb0 ▸ hind0) core0.memLattice hRed base stop (by omega) hstop zBest hzNe hZ28
        obtain ⟨s5, st5, cy5, live5, cells5, words5, w3W5, hc5, hst5, hcy5, hpc5, hreal5, _, hB5, hnbw5, _, _, hWO5, hsl45, h5_29, h5_30⟩ :=
          blk38_dualInsert_at hs.cfg_valid hs.w3_on hpos hstop hk1024 hsB hsD (by decide : 28 ≤ 62)
            (by positivity) hcapDual acc b0 (hb0 ▸ hasBasisMat_of_nativeView hRestored.1) hEntry390 zBest hzNe hBestZ3 hZ28
            s4 hpc4 h4_29 h4_dim
            ((hsl_1_4 SLOT_POS (by unfold SLOT_POS; decide)).trans h1_pos)
            ((hsl_1_4 SLOT_S (by unfold SLOT_S; decide)).trans h1_s) hreal4
        have hblk38_mono : blk38CyclesBound k (stop - base) 28 ≤ blk38CyclesBound maxDim cfg.beta 28 := by
          unfold blk38CyclesBound; have hkm : k ≤ maxDim := hkp.trans hp; gcongr
        have hdrop_det : 100 * Hex.GramSchmidt.Int.gramDet (dualInsert b0 base stop zBest) (stop - 1) (by omega) <
            99 * Hex.GramSchmidt.Int.gramDet b0 (stop - 1) (by omega) := by
          rw [← hb0]
          exact dualInsert_strict_drop99_of_enum_imp sState hBound.valid hind0 base stop hpos hstop zBest hzNe himp
        refine ⟨dualInsert b0 base stop zBest, s5, st5, cy5, live5, cells5, words5, w3W5,
          hc5, (hst5.trans hblk38_mono).trans (le_max_right _ _), (hcy5.trans hblk38_mono).trans (le_max_right _ _),
          hpc5, hreal5, fun w hw => hWO5 w (by rw [hw]; decide),
          fun i j => hB5 i j,
          ⟨(hnbw5 _ (by decide) (by decide)).trans hRestored.2.1.1, (hnbw5 _ (by decide) (by decide)).trans hRestored.2.1.2⟩,
          (hnbw5 constantOne (by decide) (by decide)).trans hRestored.2.2,
          hEntryIns, dualInsert_independent b0 (hb0 ▸ hind0) base stop (by omega) hstop zBest hzNe,
          dualInsert_memLattice_iff b0 (hb0 ▸ hind0) base stop (by omega) hstop zBest hzNe,
          dualInsert_gramDet_eq_outside b0 (hb0 ▸ hind0) base stop (by omega) hstop zBest hzNe k le_rfl (Or.inr hstop),
          fun r hr hout => ⟨dualInsert_gramDet_eq_outside b0 (hb0 ▸ hind0) base stop (by omega) hstop zBest hzNe r hr hout,
            dualInsert_prefixSpanEq_outside b0 (hb0 ▸ hind0) base stop (by omega) hstop zBest hzNe r hr hout⟩,
          fun i hi => dualInsert_row_outside b0 (hb0 ▸ hind0) base stop (by omega) hstop zBest hzNe i (Or.inl hi),
          hdrop_det, fun h => Bool.noConfusion h, hsl45, h5_29, h5_30.trans h4_30'⟩
    obtain ⟨bIns, s5, st5, cy5, live5, cells5, words5, w3W5, hc5, hst5, hcy5, hpc5, hreal5, hW5_per,
        hstB5, hCo5, hC1_5, hEntIns, hIndIns, hLatIns, hFullIns, hOutIns, hRowsIns, hDropIns, hSvpIns, hsl45, h5_29, h5_30⟩ := hIns
    -- Step 7: `blk44_afterInsert_at` (`IDX_W3_AFTER_INSERT` → `REENTRY_INIT_IDX`)
    let act : Nat := if sp ≠ 0 ∨ rep = true then 2 else 1
    have hact_12 : act = 1 ∨ act = 2 := by dsimp [act]; split_ifs <;> simp
    have hW5_act : w3W5 ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 act := by
      rw [hW5_per _ rfl, h1_act]; dsimp [act]
      by_cases h : sp ≠ 0 ∨ rep = true
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
        have hsp0 : sp = 0 := by by_contra hne; exact h (Or.inl hne)
        have hrepF : rep = false := by cases rep with | false => rfl | true => exact False.elim (h (Or.inr rfl))
        exact hWAct hsp0 hrepF
    have hW5_pos : w3W5 ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos := by
      rw [hW5_per _ rfl, h1_oth _ (by decide) (by decide) (by decide) (by decide) (by decide), hWPos]
    obtain ⟨s6, bs6, w3W6, hc6, hbs6, hpc6, hreal6, h6_och, h6_lc, h6_pos, h6_oth, hctrl6, h6_29, h6_30⟩ :=
      blk44_afterInsert_at hs.cfg_valid hs.w3_on hact_12 hop hW5_act hW5_pos acc s5 hpc5 h5_29 hreal5
    -- Step 8: `w3_reenter_lll_at` (`REENTRY_INIT_IDX` → `IDX_W3_ENTRY`)
    have h6_dest : s6.getMem (slotAddress (bkzHeap p k a b) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
      (hctrl6 1 (by decide)).trans ((hsl45 1 (by decide)).trans h4_dest)
    have h6_dim : s6.getMem (slotAddress (bkzHeap p k a b) 2) = BitVec.ofNat 64 k :=
      (hctrl6 2 (by decide)).trans ((hsl45 2 (by decide)).trans h4_dim)
    obtain ⟨s7, st7, cy7, cells7, sState7, hc7, hst7, hcy7, hpc7, hreal7, h7_29, h7_30, h7_dest, h7_dim,
        hCo7, hC1_7, hb7, hBound7, hRed7, hView7⟩ :=
      w3_reenter_lll_at hs hk1 hkp hp bIns hEntIns hIndIns hstB5 hCo5 hC1_5 s6 hpc6 h6_29 (h6_30.trans h5_30)
        h6_dest h6_dim hreal6
    have hcb := init_add_native_le_coreBudget
    -- Step 9: `blk40_w3Entry_dispatch_at` (`IDX_W3_ENTRY` → `IDX_W3_OUTER_LOOP` or `IDX_W3_SUB_RESUME`)
    have hW6_act : w3W6 ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 act :=
      (h6_oth _ (by decide) (by decide) (by decide)).trans hW5_act
    obtain ⟨s8, bs8, hc8, hbs8, hpc8, hm8, h8_29, h8_30⟩ :=
      blk40_w3Entry_dispatch_at hs.cfg_valid hs.w3_on hact_12 hW6_act acc s7 hpc7 h7_29 hreal7
    -- Mathematical properties of `b1 := sState7.b = Hex.lllNative bIns (99/100) ...`!
    have hLat7 : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice sState7.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v := fun v => by
      rw [hb7]
      exact (Hex.lllNative_memLattice_iff bIns (99 / 100) (by norm_num) (by norm_num) hk1 v).trans
        ((hLatIns v).trans (core0.memLattice v))
    have hFull7 : Hex.GramSchmidt.Int.gramDet sState7.b k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl := by
      rw [hb7, lllNative_fullDet bIns (99 / 100) (by norm_num) (by norm_num) hk1 hIndIns, hFullIns, core0.fullDet]
    have hOut7 : ∀ r (hr : r ≤ k), (r ≤ base ∨ stop ≤ r) → SpanOrDrop99 b0 sState7.b r hr := fun r hr hout => by
      have h1 : SpanOrDrop99 b0 bIns r hr := Or.inl (hOutIns r hr hout)
      have h2 : SpanOrDrop99 bIns sState7.b r hr := by
        rw [hb7]; exact lllNative_gramDet_eq_or_drop_99_span bIns hk1 hIndIns r hr
      exact h1.trans h2
    have hDrop7 : 100 * Hex.GramSchmidt.Int.gramDet sState7.b (if mode then stop - 1 else base + 1) (by split_ifs <;> omega) <
        99 * Hex.GramSchmidt.Int.gramDet b0 (if mode then stop - 1 else base + 1) (by split_ifs <;> omega) := by
      have h2 : SpanOrDrop99 bIns sState7.b (if mode then stop - 1 else base + 1) (by split_ifs <;> omega) := by
        rw [hb7]; exact lllNative_gramDet_eq_or_drop_99_span bIns hk1 hIndIns _ _
      have hle2 := h2.le
      omega
    have hSvp7 : mode = false →
        (Hex.GramSchmidt.Int.gramDet sState7.b (base + 1) (by omega) : ℝ) ^ (stop - base) ≤
          (gammaBarRatCE96_99 (stop - base) : ℝ) ^ (stop - base) *
            (Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℝ) ^ (stop - base - 1) *
            (Hex.GramSchmidt.Int.gramDet b0 stop hstop : ℝ) := fun hmF => by
      have hle2 : Hex.GramSchmidt.Int.gramDet sState7.b (base + 1) (by omega) ≤
          Hex.GramSchmidt.Int.gramDet bIns (base + 1) (by omega) := by
        have h := lllNative_gramDet_eq_or_drop_99_span bIns hk1 hIndIns (base + 1) (by omega)
        rw [hb7]; exact (show SpanOrDrop99 bIns _ _ _ from h).le
      have hpow : (Hex.GramSchmidt.Int.gramDet sState7.b (base + 1) (by omega) : ℝ) ^ (stop - base) ≤
          (Hex.GramSchmidt.Int.gramDet bIns (base + 1) (by omega) : ℝ) ^ (stop - base) :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hle2) _
      exact hpow.trans (hSvpIns hmF)
    have hPref7 : PrefixEqOfCutEq base (by omega) b0 sState7.b :=
      prefixEq_of_lllNative_eq hk1 (by omega) b0 bIns sState7.b hRed hIndIns hRowsIns hb7
    have hSuf7 : SuffixEqOfCutEq stop hstop b0 sState7.b :=
      suffixEq_of_lllNative_eq hk1 hstop b0 bIns sState7.b (hb0 ▸ hind0) hRed hIndIns
        (fun r hr hge => hOutIns r hr (Or.inr hge)) hb7
    have hwf6 : W3SubWordsFrame sp w3Words w3W6 := by
      refine ⟨?_, ?_, fun slot hslot f hf => ?_⟩
      · exact (h6_oth _ (by decide) (by decide) (by decide)).trans
          ((hW5_per _ rfl).trans (h1_oth _ (by decide) (by decide) (by decide) (by decide) (by decide)))
      · exact (h6_oth _ (by decide) (by decide) (by decide)).trans
          ((hW5_per _ rfl).trans ((h1_oth _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hWSp))
      · have hne_o : ∀ idx < 10, (W3Word.mk .w3Persist (W3P_FRAME_BASE + 8 * slot + f)) ≠ ⟨.w3Persist, idx⟩ := fun idx hidx h => by
          injection h with _ hi; unfold W3P_FRAME_BASE at hi; omega
        exact (h6_oth _ (hne_o _ (by unfold W3P_OUTER_CHANGED; decide)) (hne_o _ (by unfold W3P_RET_FLAG; decide))
            (hne_o _ (by unfold W3P_OUTER_POS; decide))).trans
          ((hW5_per _ rfl).trans (h1_oth _ (hne_o _ (by unfold W3P_ACTIVE; decide)) (hne_o _ (by unfold W3P_IN_DUAL; decide))
            (hne_o _ (by unfold W3P_SUB_MODE; decide)) (hne_o _ (by unfold W3P_SUB_BASE; decide)) (hne_o _ (by unfold W3P_SUB_STOP; decide))))
    have hc_08 := (((hc_04.trans hc5).trans hc6).trans hc7).trans hc8
    -- Subcase A: `sp = 0 ∧ rep = false` (`act = 1`, already at `IDX_W3_OUTER_LOOP`!)
    by_cases hdir : sp = 0 ∧ rep = false
    · obtain ⟨hsp0, hrepF⟩ := hdir
      have hact1 : act = 1 := by dsimp [act]; rw [ite_eq_right (by simp [hsp0, hrepF])]
      rw [ite_eq_left hact1] at hpc8
      rw [hact1] at hW6_act h6_pos; simp only [↓reduceIte] at h6_pos
      refine ⟨sState7.b, true, s8, _, _, live5, w3Live2, cells7, _, words5, w3W6,
        hc_08, by unfold w3DirectStepCap; dsimp only [L0, Ld] at *; omega,
        by unfold w3DirectStepCap; dsimp only [L0, Ld] at *; omega,
        by simp only [hsp0, hrepF, Bool.false_eq_true, and_false, ↓reduceIte]; exact hpc8,
        ⟨h8_29, (h8_30.trans h7_30), (getMem_of_mem_eq hm8 _).trans h7_dest, (getMem_of_mem_eq hm8 _).trans h7_dim,
         hreal7.of_mem_eq hm8, hCo7, hC1_7, ⟨sState7, rfl, hBound7, hRed7, hView7⟩, hLat7, hFull7⟩,
        hwf6, hcf04, by simp only [Bool.or_true, ↓reduceIte]; exact h6_och,
        by simp only [↓reduceIte]; exact h6_lc,
        fun _ _ => ⟨hW6_act, h6_pos⟩, fun hne => absurd hsp0 hne,
        fun _ hr => by rw [hrepF] at hr; exact Bool.noConfusion hr,
        fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
        fun _ => hDrop7, hOut7, Or.inr hDrop7, hSvp7, hPref7, hSuf7⟩
    · -- Subcase B: `sp ≠ 0 ∨ rep = true` (`act = 2`, run `blk44_subResume_at`!)
      have hact2 : act = 2 := by
        dsimp [act]
        refine ite_eq_left ?_
        by_cases hsp0 : sp = 0
        · exact Or.inr (by cases rep with | true => rfl | false => exact absurd ⟨hsp0, rfl⟩ hdir)
        · exact Or.inl hsp0
      have hact_ne1 : act ≠ 1 := by omega
      rw [ite_eq_right hact_ne1] at hpc8
      rw [ite_eq_right hact_ne1] at h6_pos
      have hW6_sp : w3W6 ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp := hwf6.2.1
      have hW6_inD : w3W6 ⟨.w3Persist, W3P_IN_DUAL⟩ = BitVec.ofNat 64 (if mode then 1 else 0) :=
        (h6_oth _ (by decide) (by decide) (by decide)).trans ((hW5_per _ rfl).trans h1_inD)
      have hW6_rep : w3W6 ⟨.w3Persist, W3P_SUB_MODE⟩ = BitVec.ofNat 64 (if rep then 1 else 0) :=
        (h6_oth _ (by decide) (by decide) (by decide)).trans ((hW5_per _ rfl).trans h1_subM)
      have hW6_sb : w3W6 ⟨.w3Persist, W3P_SUB_BASE⟩ = BitVec.ofNat 64 base :=
        (h6_oth _ (by decide) (by decide) (by decide)).trans ((hW5_per _ rfl).trans h1_subB)
      have hW6_ss : w3W6 ⟨.w3Persist, W3P_SUB_STOP⟩ = BitVec.ofNat 64 stop :=
        (h6_oth _ (by decide) (by decide) (by decide)).trans ((hW5_per _ rfl).trans h1_subS)
      obtain ⟨s9, bs9, w3W9, hc9, hbs9, hpc9, hreal9, h9_repT, h9_repF0, h9_repFne, hctrl9, h9_29, h9_30⟩ :=
        blk44_subResume_at hs.cfg_valid hs.w3_on hsp hop hW6_sp h6_pos hW6_inD hW6_rep hW6_sb hW6_ss acc
          s8 hpc8 h8_29 (hreal7.of_mem_eq hm8)
      have h9_eq6 : w3W9 = w3W6 := by
        cases rep with
        | true => exact (h9_repT rfl).1
        | false =>
          have hspne : sp ≠ 0 := by intro h0; exact hdir ⟨h0, rfl⟩
          exact h9_repFne rfl hspne
      rw [h9_eq6] at hreal9
      refine ⟨sState7.b, true, s9, _, _, live5, w3Live2, cells7, _, words5, w3W6,
        hc_08.trans hc9, by unfold w3DirectStepCap; dsimp only [L0, Ld] at *; omega,
        by unfold w3DirectStepCap; dsimp only [L0, Ld] at *; omega,
        by cases rep with
          | true => simpa only [and_self, ↓reduceIte] using hpc9
          | false => simpa only [Bool.false_eq_true, and_false, ↓reduceIte] using hpc9,
        ⟨h9_29, h9_30.trans (h8_30.trans h7_30),
         (hctrl9 1 (by decide)).trans ((getMem_of_mem_eq hm8 _).trans h7_dest),
         (hctrl9 2 (by decide)).trans ((getMem_of_mem_eq hm8 _).trans h7_dim),
         hreal9, hCo7, hC1_7, ⟨sState7, rfl, hBound7, hRed7, hView7⟩, hLat7, hFull7⟩,
        hwf6, hcf04, by simp only [Bool.or_true, ↓reduceIte]; exact h6_och,
        by simp only [↓reduceIte]; exact h6_lc,
        fun hsp0 hnot => by cases rep with | false => exact absurd ⟨hsp0, rfl⟩ hdir | true => exact Bool.noConfusion hnot,
        fun _ => h6_pos,
        fun _ hrepT => ⟨h6_pos, (h9_repT hrepT).2.1, (h9_repT hrepT).2.2.1, (h9_repT hrepT).2.2.2.1, (h9_repT hrepT).2.2.2.2⟩,
        fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
        fun _ => hDrop7, hOut7, Or.inr hDrop7, hSvp7, hPref7, hSuf7⟩

/-- Helper: Level-0 `EnumModelCtx` + `ChernoffProfile` + `Y = 13500` provider (`s ≤ cfg.betaLvl1 ≤ 64`). -/
private theorem w3_level0_model_provider {maxDim S a b p k base stop : Nat} {cfg : BkzConfig}
    (hs : W3SpaceOk maxDim cfg S a b)
    (hb1_64 : cfg.betaLvl1 ≤ 64)
    (ch0 : ChernoffSpec cfg.betaLvl1)
    (hpos : base + 2 ≤ stop) (hstop : stop ≤ k) (hsL1 : stop - base ≤ cfg.betaLvl1)
    (mode : Bool) (bCur : Hex.Matrix Int k k) (sState : Hex.Internal.LLLState k k)
    (_hbCur : sState.b = bCur) (_hB : TargetBounds.Boundary sState) (_hR : Hex.isLLLReduced bCur (99 / 100) (1 / 2))
    (hctx : EnumCtx cfg (hlLimbsAt maxDim stop) (some (bkzTightRegs cfg p k a b)) (bkzHeap p k a b) k base stop sState) :
    let L0 := hlLimbsAt maxDim stop
    let mod : EnumModel (stop - base) :=
      if mode then dualModel sState base stop (by omega) hstop
      else primalModel sState base stop (by omega) hstop
    Nonempty (EnumModelCtx cfg L0 (some (bkzTightRegs cfg p k a b)) (bkzHeap p k a b) base stop mod) ∧
    (∃ ch : ChernoffProfile (stop - base) (mGsRatio mod), ch.nodeUB ≤ ch0.nodeUB) ∧
    (mode = false → ∃ Y : ℚ, 0 < Y ∧
      (∀ t : Fin (stop - base), (1 : ℝ) / (Y : ℝ) ^ 2 ≤ blockGsRatio sState base stop hstop t.val) ∧
      3 * Y * ((3 : ℚ) / 2) ^ (stop - base - 1) < (2 : ℚ) ^ 60) := by
  have hs64 : stop - base ≤ 64 := le_trans hsL1 hb1_64
  have hs96 : stop - base ≤ 96 := by omega
  have hctxM : EnumModelCtx cfg (hlLimbsAt maxDim stop) (some (bkzTightRegs cfg p k a b)) (bkzHeap p k a b) base stop
      (if mode then dualModel sState base stop (by omega) hstop else primalModel sState base stop (by omega) hstop) := by
    cases mode with
    | false => exact EnumModelCtx.ofPrimal64 hctx hs64
    | true => exact EnumModelCtx.ofDual hctx hs96
  refine ⟨⟨hctxM⟩, ⟨ch0.toProfile (by omega) hsL1 (fun u hu => hctxM.gsRatio_lll ⟨u, hu⟩), le_rfl⟩, ?_⟩
  intro _
  refine ⟨13500, by norm_num, fun t => ?_, three_mul_13500_three_halves_lt_pow60 hs64⟩
  have h1 := blockGsRatio_lll_pow hctx t.val t.isLt
  have hpow : ((37 : ℝ) / 50) ^ 63 ≤ ((37 : ℝ) / 50) ^ t.val :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := t.isLt; omega)
  have hnum : (1 : ℝ) / (13500 : ℝ) ^ 2 ≤ ((37 : ℝ) / 50) ^ 63 := by norm_num
  exact (hnum.trans hpow).trans h1

/-- Inner repeat loop (`rep = true`) starting at `IDX_W3_W3_LS_DIRECT` by induction on `fuel`
(measuring `(99/100)` drops of `D[tgt]`). -/
private theorem w3_direct_repeat_at {maxDim S a b p k base stop sp outerPos : Nat} {cfg : BkzConfig}
    {mode : Bool}
    (hs : W3SpaceOk maxDim cfg S a b)
    (hb1_64 : cfg.betaLvl1 ≤ 64)
    (ch0 : ChernoffSpec cfg.betaLvl1)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hpos : base + 2 ≤ stop) (hstop : stop ≤ k)
    (hsL1 : stop - base ≤ cfg.betaLvl1) (hsB : stop - base ≤ cfg.beta) (hsD : stop - base ≤ dualNuDim cfg)
    (hsp : sp ≤ 2) (hop : outerPos < 2 ^ 63)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (fuel : Nat) :
    ∀ (och0 : Bool) (b0 : Hex.Matrix Int k k) (s0 : State)
      (live : BkzCell → Prop) (w3Live : W3Cell → Prop)
      (cells : AnyCell → Int) (w3Cells : W3Cell → Int)
      (words : BkzWord → Word) (w3Words : W3Word → Word),
      W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b0 s0
        live w3Live cells w3Cells words w3Words →
      s0.pc = pcAt IDX_W3_W3_LS_DIRECT →
      s0.getReg .x21 = BitVec.ofNat 64 base →
      s0.getReg .x22 = BitVec.ofNat 64 stop →
      s0.getReg .x23 = BitVec.ofNat 64 (if mode then 1 else 0) →
      s0.getReg .x24 = BitVec.ofNat 64 1 →
      w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp →
      w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos →
      w3Words ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0) →
      99 ^ fuel * Hex.GramSchmidt.Int.gramDet b0 (if mode then stop - 1 else base + 1) (by split_ifs <;> omega) < 100 ^ fuel →
      ∃ (b1 : Hex.Matrix Int k k) (och1 : Bool) (t : State) (steps cycles : Nat)
        (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
        (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
        (words' : BkzWord → Word) (w3Words' : W3Word → Word),
        Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
        steps ≤ fuel * w3DirectStepCap cfg maxDim maxDim ch0.nodeUB ∧
        cycles ≤ fuel * w3DirectStepCap cfg maxDim maxDim ch0.nodeUB ∧
        t.pc = pcAt (if sp = 0 then IDX_W3_OUTER_LOOP else IDX_W3_FRAME_STEP) ∧
        W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b1 t
          live' w3Live' cells' w3Cells' words' w3Words' ∧
        W3SubWordsFrame sp w3Words w3Words' ∧
        W3SubCellsFrame sp w3Live w3Live' w3Cells w3Cells' ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och1 then 1 else 0) ∧
        w3Words' ⟨.w3Persist, W3P_RET_FLAG⟩ = 0#64 ∧
        (sp = 0 → w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
          w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 (outerPos + 1)) ∧
        (sp ≠ 0 → w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos) ∧
        W3SubRel base stop hpos hstop mode true och0 och1 false b0 b1 := by
  have hs96 : stop - base ≤ 96 := by omega
  have hstep_le : w3DirectStepCap cfg maxDim stop ch0.nodeUB ≤ w3DirectStepCap cfg maxDim maxDim ch0.nodeUB :=
    w3DirectStepCap_mono (hstop.trans (hkp.trans hp)) le_rfl le_rfl
  induction fuel with
  | zero =>
    intro _ b0 _ _ _ _ _ _ _ core0 _ _ _ _ _ _ _ _ hfuel
    obtain ⟨sSt, hb0, hB, _, _⟩ := core0.nativeState
    have hposD := gramDet_pos_all b0 (hb0 ▸ hB.independent) (if mode then stop - 1 else base + 1) (by split_ifs <;> omega)
    simp at hfuel; omega
  | succ f ih =>
    intro och0 b0 s0 live w3Live cells w3Cells words w3Words core0 hpc0 h21 h22 h23 h24 hWSp hWPos hWOCh hfuel
    obtain ⟨b1, passed, s1, st1, cy1, live1, w3Live1, cells1, w3Cells1, words1, w3W1,
        hc1, hst1, hcy1, hpc1, core1, hwf1, hcf1, h1_och, h1_lc, h1_sp0, h1_spne, h1_loop,
        h1_eq, h1_clean, h1_drop, h1_out, h1_tgt, h1_svp, h1_pref, h1_suf⟩ :=
      w3_direct_step_at (mode := mode) (rep := true) (och0 := och0) false hs (fun h => Bool.noConfusion h)
        hk1 hkp hp hpos hstop hsB hsD hs96 hsp hop basis hinput b0 s0 core0 hpc0 h21 h22 h23 h24
        (fun _ h => Bool.noConfusion h) hWSp hWPos hWOCh ch0.nodeUB
        (fun sSt hb hB hR hctx => w3_level0_model_provider hs hb1_64 ch0 hpos hstop hsL1 mode b0 sSt hb hB hR hctx)
    have hst1' : st1 ≤ w3DirectStepCap cfg maxDim maxDim ch0.nodeUB := hst1.trans hstep_le
    have hcy1' : cy1 ≤ w3DirectStepCap cfg maxDim maxDim ch0.nodeUB := hcy1.trans hstep_le
    cases passed with
    | false =>
      simp only [Bool.false_eq_true, false_and, ↓reduceIte, Bool.or_false] at hpc1 h1_och h1_lc
      have hb1_eq : b1 = b0 := h1_eq rfl
      obtain ⟨sSt1, hb1s, hB1, _, _⟩ := core1.nativeState
      have hmul_le : w3DirectStepCap cfg maxDim maxDim ch0.nodeUB ≤ (f + 1) * w3DirectStepCap cfg maxDim maxDim ch0.nodeUB :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos f)
      refine ⟨b1, och0, s1, st1, cy1, live1, w3Live1, cells1, w3Cells1, words1, w3W1,
        hc1, hst1'.trans hmul_le, hcy1'.trans hmul_le, hpc1, core1, hwf1, hcf1, h1_och, h1_lc,
        fun h0 => h1_sp0 h0 rfl, h1_spne,
        ⟨hb1s ▸ hB1.independent, id, fun h => ⟨hb1_eq, h⟩, h1_out, h1_tgt,
         fun h => Bool.noConfusion h, fun _ => h1_clean rfl, fun _ => h1_clean rfl, h1_svp, h1_pref, h1_suf⟩⟩
    | true =>
      simp only [and_self, ↓reduceIte, Bool.or_true] at hpc1 h1_och
      obtain ⟨h1_pos_eq, h1_21, h1_22, h1_23, h1_24⟩ := h1_loop rfl rfl
      have hfuel1 : 99 ^ f * Hex.GramSchmidt.Int.gramDet b1 (if mode then stop - 1 else base + 1) (by split_ifs <;> omega) < 100 ^ f :=
        w3_fuel_drop_step hfuel (h1_drop rfl)
      obtain ⟨b2, och2, s2, st2, cy2, live2, w3Live2, cells2, w3Cells2, words2, w3W2,
          hc2, hst2, hcy2, hpc2, core2, hwf2, hcf2, h2_och, h2_lc, h2_sp0, h2_spne, hrel2⟩ :=
        ih true b1 s1 live1 w3Live1 cells1 w3Cells1 words1 w3W1 core1 hpc1 h1_21 h1_22 h1_23 h1_24
          hwf1.2.1 h1_pos_eq h1_och hfuel1
      have hoch2 : och2 = true := hrel2.och_mono rfl
      have hmul : w3DirectStepCap cfg maxDim maxDim ch0.nodeUB + f * w3DirectStepCap cfg maxDim maxDim ch0.nodeUB =
          (f + 1) * w3DirectStepCap cfg maxDim maxDim ch0.nodeUB := by ring
      have hsvp_all : mode = false →
          (Hex.GramSchmidt.Int.gramDet b2 (base + 1) (by omega) : ℝ) ^ (stop - base) ≤
            (gammaBarRatCE96_99 (stop - base) : ℝ) ^ (stop - base) *
              (Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℝ) ^ (stop - base - 1) *
              (Hex.GramSchmidt.Int.gramDet b0 stop hstop : ℝ) := fun hmF => by
        have h1 := hrel2.primal_svp hmF
        have hDb : (Hex.GramSchmidt.Int.gramDet b1 base (by omega) : ℝ) ≤
            (Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℝ) := by
          exact_mod_cast (h1_out base (by omega) (Or.inl le_rfl)).le
        have hDs : (Hex.GramSchmidt.Int.gramDet b1 stop hstop : ℝ) ≤
            (Hex.GramSchmidt.Int.gramDet b0 stop hstop : ℝ) := by
          exact_mod_cast (h1_out stop hstop (Or.inr le_rfl)).le
        have hgb_nn : (0 : ℝ) ≤ (gammaBarRatCE96_99 (stop - base) : ℝ) ^ (stop - base) :=
          pow_nonneg (gammaBarRatCE96_99_pos_real (by omega) hs96).le _
        have hpow_b := pow_le_pow_left₀ (Nat.cast_nonneg _) hDb (stop - base - 1)
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow_b hgb_nn) hDs (Nat.cast_nonneg _) (by positivity))
      refine ⟨b2, och2, s2, st1 + st2, cy1 + cy2, live2, w3Live2, cells2, w3Cells2, words2, w3W2,
        hc1.trans hc2, by omega, by omega, hpc2, core2, hwf1.trans hwf2, hcf1.trans hcf2,
        h2_och, h2_lc, h2_sp0, h2_spne,
        ⟨hrel2.ind, fun _ => hoch2, fun h => by rw [hoch2] at h; exact Bool.noConfusion h,
         fun r hr hout => (h1_out r hr hout).trans (hrel2.outside r hr hout),
         h1_tgt.trans hrel2.target_sod, fun h => Bool.noConfusion h,
         fun _ => hrel2.clean_of_rep rfl, fun _ => hrel2.clean_of_rep rfl, hsvp_all,
         h1_pref.trans (fun r hr hle => (h1_out r hr (Or.inl hle)).le)
           (fun r hr hle => (hrel2.outside r hr (Or.inl hle)).le) hrel2.prefix_eq_of_cut_eq,
         h1_suf.trans (fun r hr hge => (h1_out r hr (Or.inr hge)).le)
           (fun r hr hge => (hrel2.outside r hr (Or.inr hge)).le) hrel2.suffix_eq_of_cut_eq⟩⟩

/-- **Level-0 Direct Runner** (`stop - base ≤ cfg.betaLvl1 ≤ 64`, `rep ∈ {false, true}`, `sp ≤ 2`)
starting at `IDX_W3_LAUNCH_SUB` (`blk42_w3LaunchSub_direct_at`) and looping until clean when `rep = true`
(at most `hlResetFuel1 maxDim + 1` steps total)! -/
theorem w3_direct_launch_at {maxDim S a b p k base stop sp outerPos : Nat} {cfg : BkzConfig}
    {mode rep och0 : Bool}
    (hs : W3SpaceOk maxDim cfg S a b)
    (hb1_64 : cfg.betaLvl1 ≤ 64) (hb1_lt : cfg.betaLvl1 < 2 ^ 33)
    (ch0 : ChernoffSpec cfg.betaLvl1)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hpos : base + 2 ≤ stop) (hstop : stop ≤ k)
    (hsL1 : stop - base ≤ cfg.betaLvl1) (hsB : stop - base ≤ cfg.beta) (hsD : stop - base ≤ dualNuDim cfg)
    (hsp : sp ≤ 2) (hop : outerPos < 2 ^ 63)
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (b0 : Hex.Matrix Int k k) (s0 : State)
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (core0 : W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b0 s0
      live w3Live cells w3Cells words w3Words)
    (hpc0 : s0.pc = pcAt IDX_W3_LAUNCH_SUB)
    (h21 : s0.getReg .x21 = BitVec.ofNat 64 base)
    (h22 : s0.getReg .x22 = BitVec.ofNat 64 stop)
    (h23 : s0.getReg .x23 = BitVec.ofNat 64 (if mode then 1 else 0))
    (h24 : s0.getReg .x24 = BitVec.ofNat 64 (if rep then 1 else 0))
    (hWAct : sp = 0 → rep = false → w3Words ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1)
    (hWSp : w3Words ⟨.w3Persist, W3P_SP⟩ = BitVec.ofNat 64 sp)
    (hWPos : w3Words ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos)
    (hWOCh : w3Words ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och0 then 1 else 0)) :
    ∃ (b1 : Hex.Matrix Int k k) (och1 lastCh : Bool) (t : State) (steps cycles : Nat)
      (live' : BkzCell → Prop) (w3Live' : W3Cell → Prop)
      (cells' : AnyCell → Int) (w3Cells' : W3Cell → Int)
      (words' : BkzWord → Word) (w3Words' : W3Word → Word),
      Cps (bkzImage cfg) (some (bkzExtRegs cfg p k S a b)) s0 t steps cycles ∧
      steps ≤ w3DirectRunCap cfg maxDim ch0.nodeUB rep ∧
      cycles ≤ w3DirectRunCap cfg maxDim ch0.nodeUB rep ∧
      t.pc = pcAt (if sp = 0 then IDX_W3_OUTER_LOOP else IDX_W3_FRAME_STEP) ∧
      W3CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) cfg basis b1 t
        live' w3Live' cells' w3Cells' words' w3Words' ∧
      W3SubWordsFrame sp w3Words w3Words' ∧
      W3SubCellsFrame sp w3Live w3Live' w3Cells w3Cells' ∧
      w3Words' ⟨.w3Persist, W3P_OUTER_CHANGED⟩ = BitVec.ofNat 64 (if och1 then 1 else 0) ∧
      w3Words' ⟨.w3Persist, W3P_RET_FLAG⟩ = BitVec.ofNat 64 (if lastCh then 1 else 0) ∧
      (sp = 0 → w3Words' ⟨.w3Persist, W3P_ACTIVE⟩ = BitVec.ofNat 64 1 ∧
        w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 (outerPos + 1)) ∧
      (sp ≠ 0 → w3Words' ⟨.w3Persist, W3P_OUTER_POS⟩ = BitVec.ofNat 64 outerPos) ∧
      (rep = false → lastCh = false → b1 = b0) ∧
      W3SubRel base stop hpos hstop mode rep och0 och1 lastCh b0 b1 := by
  have hs96 : stop - base ≤ 96 := by omega
  have hstep_le : w3DirectStepCap cfg maxDim stop ch0.nodeUB ≤ w3DirectStepCap cfg maxDim maxDim ch0.nodeUB :=
    w3DirectStepCap_mono (hstop.trans (hkp.trans hp)) le_rfl le_rfl
  obtain ⟨b1, passed, s1, st1, cy1, live1, w3Live1, cells1, w3Cells1, words1, w3W1,
      hc1, hst1, hcy1, hpc1, core1, hwf1, hcf1, h1_och, h1_lc, h1_sp0, h1_spne, h1_loop,
      h1_eq, h1_clean, h1_drop, h1_out, h1_tgt, h1_svp, h1_pref, h1_suf⟩ :=
    w3_direct_step_at (mode := mode) (rep := rep) (och0 := och0) true hs (fun _ => ⟨hsL1, hb1_lt⟩)
      hk1 hkp hp hpos hstop hsB hsD hs96 hsp hop basis hinput b0 s0 core0 hpc0 h21 h22 h23 h24
      hWAct hWSp hWPos hWOCh ch0.nodeUB
      (fun sSt hb hB hR hctx => w3_level0_model_provider hs hb1_64 ch0 hpos hstop hsL1 mode b0 sSt hb hB hR hctx)
  have hst1' : st1 ≤ w3DirectStepCap cfg maxDim maxDim ch0.nodeUB := hst1.trans hstep_le
  have hcy1' : cy1 ≤ w3DirectStepCap cfg maxDim maxDim ch0.nodeUB := hcy1.trans hstep_le
  by_cases hcont : passed = true ∧ rep = true
  · obtain ⟨hpT, hrT⟩ := hcont
    subst hrT
    simp only [hpT, and_self, ↓reduceIte, Bool.or_true] at hpc1 h1_och
    obtain ⟨h1_pos_eq, h1_21, h1_22, h1_23, h1_24⟩ := h1_loop hpT rfl
    obtain ⟨sSt1, hb1s, hB1, hR1, _⟩ := core1.nativeState
    have hfuel1 : 99 ^ hlResetFuel1 maxDim *
        Hex.GramSchmidt.Int.gramDet b1 (if mode then stop - 1 else base + 1) (by split_ifs <;> omega) <
        100 ^ hlResetFuel1 maxDim := by
      rw [← hb1s]
      exact hl_det1_init_reset_fuel hk1 hkp hp (by split_ifs <;> omega) basis hinput sSt1 hB1 (hb1s ▸ hR1) (hb1s ▸ core1.fullDet)
    obtain ⟨b2, och2, s2, st2, cy2, live2, w3Live2, cells2, w3Cells2, words2, w3W2,
        hc2, hst2, hcy2, hpc2, core2, hwf2, hcf2, h2_och, h2_lc, h2_sp0, h2_spne, hrel2⟩ :=
      w3_direct_repeat_at hs hb1_64 ch0 hk1 hkp hp hpos hstop hsL1 hsB hsD hsp hop basis hinput
        (hlResetFuel1 maxDim) true b1 s1 live1 w3Live1 cells1 w3Cells1 words1 w3W1
        core1 hpc1 h1_21 h1_22 h1_23 h1_24 hwf1.2.1 h1_pos_eq h1_och hfuel1
    have hoch2 : och2 = true := hrel2.och_mono rfl
    have hcap_eq : w3DirectRunCap cfg maxDim ch0.nodeUB true =
        w3DirectStepCap cfg maxDim maxDim ch0.nodeUB + hlResetFuel1 maxDim * w3DirectStepCap cfg maxDim maxDim ch0.nodeUB + 100 := by
      unfold w3DirectRunCap; dsimp only; simp only [↓reduceIte]; ring
    have hsvp_all : mode = false →
        (Hex.GramSchmidt.Int.gramDet b2 (base + 1) (by omega) : ℝ) ^ (stop - base) ≤
          (gammaBarRatCE96_99 (stop - base) : ℝ) ^ (stop - base) *
            (Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℝ) ^ (stop - base - 1) *
            (Hex.GramSchmidt.Int.gramDet b0 stop hstop : ℝ) := fun hmF => by
      have h1 := hrel2.primal_svp hmF
      have hDb : (Hex.GramSchmidt.Int.gramDet b1 base (by omega) : ℝ) ≤
          (Hex.GramSchmidt.Int.gramDet b0 base (by omega) : ℝ) := by
        exact_mod_cast (h1_out base (by omega) (Or.inl le_rfl)).le
      have hDs : (Hex.GramSchmidt.Int.gramDet b1 stop hstop : ℝ) ≤
          (Hex.GramSchmidt.Int.gramDet b0 stop hstop : ℝ) := by
        exact_mod_cast (h1_out stop hstop (Or.inr le_rfl)).le
      have hgb_nn : (0 : ℝ) ≤ (gammaBarRatCE96_99 (stop - base) : ℝ) ^ (stop - base) :=
        pow_nonneg (gammaBarRatCE96_99_pos_real (by omega) hs96).le _
      have hpow_b := pow_le_pow_left₀ (Nat.cast_nonneg _) hDb (stop - base - 1)
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow_b hgb_nn) hDs (Nat.cast_nonneg _) (by positivity))
    refine ⟨b2, och2, false, s2, st1 + st2, cy1 + cy2, live2, w3Live2, cells2, w3Cells2, words2, w3W2,
      hc1.trans hc2, by omega, by omega, hpc2, core2, hwf1.trans hwf2, hcf1.trans hcf2,
      h2_och, by simpa using h2_lc, h2_sp0, h2_spne, fun h _ => Bool.noConfusion h,
      ⟨hrel2.ind, fun _ => hoch2, fun h => by rw [hoch2] at h; exact Bool.noConfusion h,
       fun r hr hout => (h1_out r hr hout).trans (hrel2.outside r hr hout),
       h1_tgt.trans hrel2.target_sod, fun h => Bool.noConfusion h,
       fun _ => hrel2.clean_of_rep rfl, fun _ => hrel2.clean_of_rep rfl, hsvp_all,
       h1_pref.trans (fun r hr hle => (h1_out r hr (Or.inl hle)).le)
         (fun r hr hle => (hrel2.outside r hr (Or.inl hle)).le) hrel2.prefix_eq_of_cut_eq,
       h1_suf.trans (fun r hr hge => (h1_out r hr (Or.inr hge)).le)
         (fun r hr hge => (hrel2.outside r hr (Or.inr hge)).le) hrel2.suffix_eq_of_cut_eq⟩⟩
  · have hnot : !(passed && rep) = true := by
      cases passed with
      | false => rfl
      | true => cases rep with | false => rfl | true => exact absurd ⟨rfl, rfl⟩ hcont
    have hpc1' : s1.pc = pcAt (if sp = 0 then IDX_W3_OUTER_LOOP else IDX_W3_FRAME_STEP) := by
      cases passed with
      | false => simpa only [Bool.false_eq_true, false_and, ↓reduceIte] using hpc1
      | true => cases rep with
        | false => simpa only [Bool.false_eq_true, and_false, ↓reduceIte] using hpc1
        | true => exact absurd ⟨rfl, rfl⟩ hcont
    have hcap_le : w3DirectStepCap cfg maxDim maxDim ch0.nodeUB ≤ w3DirectRunCap cfg maxDim ch0.nodeUB rep := by
      unfold w3DirectRunCap; dsimp only
      cases rep with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_add_right _ _)
    obtain ⟨sSt1, hb1s, hB1, _, _⟩ := core1.nativeState
    refine ⟨b1, och0 || passed, passed, s1, st1, cy1, live1, w3Live1, cells1, w3Cells1, words1, w3W1,
      hc1, hst1'.trans hcap_le, hcy1'.trans hcap_le, hpc1', core1, hwf1, hcf1, h1_och, h1_lc,
      fun h0 => h1_sp0 h0 hnot, h1_spne, fun _ hpF => h1_eq hpF,
      ⟨hb1s ▸ hB1.independent, fun h => by simp [h],
       fun h => by
         have hpF : passed = false := by cases passed with | false => rfl | true => simp only [Bool.or_true] at h; exact Bool.noConfusion h
         have hoF : och0 = false := by cases och0 with | false => rfl | true => simp only [Bool.true_or] at h; exact Bool.noConfusion h
         exact ⟨h1_eq hpF, hoF⟩,
       h1_out, h1_tgt, h1_drop, h1_clean,
       fun hrT => h1_clean (by cases passed with | false => rfl | true => exact absurd ⟨rfl, hrT⟩ hcont), h1_svp, h1_pref, h1_suf⟩⟩

/-! ## Section 3: Barrier Domino Induction & Parametric `SlideDual` / `DualSlide` Frame Coroutine -/

/-- Exact cleanliness postcondition established at `IDX_W3_PH_4_TRIM` for BOTH `SlideDual` (`mode = 0`)
and `DualSlide` (`mode = 1`). -/
def W3FrameClean {k : Nat} (B : Hex.Matrix Int k k) (mode base stop b1 : Nat) (hb1 : 1 ≤ b1) (hstop : stop ≤ k) : Prop :=
  if mode = 0 then
    PrimalClean99 B base (base + b1) ∧
    PrimalClean99 B (base + b1 - 1) (base + min (2 * b1 - 1) (stop - base)) ∧
    (∀ i, 2 ≤ i → (hi : i < stop - base) →
      DualClean99 B (base + if i ≤ b1 then 1 else b1) (base + i + 1) (by omega))
  else
    DualClean99 B (stop - b1) stop hstop ∧
    (∀ _ : 1 ≤ stop, DualClean99 B (stop - min (2 * b1 - 1) (stop - base)) (stop - b1 + 1) (by omega)) ∧
    (∀ u, 2 ≤ u → u < stop - base →
      PrimalClean99 B (stop - 1 - u) (stop - if u ≤ b1 then 1 else b1))

/-- **Downward Dual Domino Lemma (`mode = 0`, Phases 1 & 2)**:
propagates `DualClean99 B lo (base + i + 1)` AND `(D'[r] = D[r] ∧ PrefixSpanEq B B' r)`
downward from `i = hi` to `i = loIdx`. -/
theorem w3_domino_dual_descend {k : Nat} (B B' : Hex.Matrix Int k k)
    (hind : B.independent) (hind' : B'.independent)
    (base lo loIdx hi : Nat) (hlo : lo ≤ base + loIdx) (hlo_k : lo ≤ k) (hhi : base + hi + 1 ≤ k)
    (hpa : PrefixSpanEq B B' lo hlo_k)
    (htop : Hex.GramSchmidt.Int.gramDet B' (base + hi + 1) hhi =
      Hex.GramSchmidt.Int.gramDet B (base + hi + 1) hhi ∧
      PrefixSpanEq B B' (base + hi + 1) hhi)
    (hclean : ∀ i, loIdx ≤ i → (hi' : i ≤ hi) → DualClean99 B lo (base + i + 1) (by omega))
    (hsod : ∀ i, loIdx ≤ i → (hi' : i ≤ hi) → SpanOrDrop99 B B' (base + i) (by omega)) :
    (∀ i, loIdx ≤ i → (hi' : i ≤ hi) → DualClean99 B' lo (base + i + 1) (by omega)) ∧
    (∀ (hle : loIdx ≤ hi),
      Hex.GramSchmidt.Int.gramDet B' (base + loIdx) (by omega) =
        Hex.GramSchmidt.Int.gramDet B (base + loIdx) (by omega) ∧
      PrefixSpanEq B B' (base + loIdx) (by omega)) := by
  by_cases hle : loIdx ≤ hi
  · have haux : ∀ d (hd : d ≤ hi - loIdx),
        (∀ i, hi - d ≤ i → (hi' : i ≤ hi) → DualClean99 B' lo (base + i + 1) (by omega)) ∧
        Hex.GramSchmidt.Int.gramDet B' (base + (hi - d)) (by omega) =
          Hex.GramSchmidt.Int.gramDet B (base + (hi - d)) (by omega) ∧
        PrefixSpanEq B B' (base + (hi - d)) (by omega) := by
      intro d
      induction d with
      | zero =>
        intro _
        have hstep := dualClean99_of_prefixSpanEq B B' hind hind' lo (base + hi + 1) (by omega) hhi
          (hclean hi hle le_rfl) hpa htop.2 htop.1 (hsod hi hle le_rfl).le
        have hsp := (hsod hi hle le_rfl).eq_and_span_of_ge hstep.2
        refine ⟨fun i hi1 hi2 => ?_, by simpa using hsp.1, by simpa using hsp.2⟩
        have heq : i = hi := by omega
        subst heq; exact hstep.1
      | succ d ih =>
        intro hd
        have ⟨ih_cl, ih_det, ih_sp⟩ := ih (by omega)
        let idx := hi - (d + 1)
        have hidx1 : base + idx + 1 = base + (hi - d) := by dsimp [idx]; omega
        have hdet_r : Hex.GramSchmidt.Int.gramDet B' (base + idx + 1) (by omega) =
            Hex.GramSchmidt.Int.gramDet B (base + idx + 1) (by omega) := by
          rw [Hex.GramSchmidt.Int.gramDet_subst_val B' _ _ _ _ hidx1,
              Hex.GramSchmidt.Int.gramDet_subst_val B _ _ _ _ hidx1]; exact ih_det
        have hsp_r : PrefixSpanEq B B' (base + idx + 1) (by omega) := by
          have hgen : ∀ r₁ r₂ (h1 : r₁ ≤ k) (h2 : r₂ ≤ k), r₁ = r₂ → PrefixSpanEq B B' r₁ h1 → PrefixSpanEq B B' r₂ h2 := by
            intro r₁ r₂ _ _ heq h; subst heq; exact h
          exact hgen _ _ _ _ hidx1.symm ih_sp
        have hstep := dualClean99_of_prefixSpanEq B B' hind hind' lo (base + idx + 1) (by omega) (by omega)
          (hclean idx (by dsimp [idx]; omega) (by dsimp [idx]; omega)) hpa hsp_r hdet_r
          (hsod idx (by dsimp [idx]; omega) (by dsimp [idx]; omega)).le
        have hsp := (hsod idx (by dsimp [idx]; omega) (by dsimp [idx]; omega)).eq_and_span_of_ge hstep.2
        refine ⟨fun i hi1 hi2 => ?_, hsp.1, hsp.2⟩
        by_cases heq : i = idx
        · subst heq; exact hstep.1
        · exact ih_cl i (by dsimp [idx] at *; omega) hi2
    have ⟨hcl, hdet, hsp⟩ := haux (hi - loIdx) le_rfl
    have hsub : hi - (hi - loIdx) = loIdx := by omega
    refine ⟨fun i hi1 hi2 => hcl i (by omega) hi2, fun _ => ?_⟩
    exact ⟨by rw [Hex.GramSchmidt.Int.gramDet_subst_val B' _ _ _ _ (show base + loIdx = base + (hi - (hi - loIdx)) by omega),
                  Hex.GramSchmidt.Int.gramDet_subst_val B _ _ _ _ (show base + loIdx = base + (hi - (hi - loIdx)) by omega)]; exact hdet,
           by have hgen : ∀ r₁ r₂ (h1 : r₁ ≤ k) (h2 : r₂ ≤ k), r₁ = r₂ → PrefixSpanEq B B' r₁ h1 → PrefixSpanEq B B' r₂ h2 := by
                intro r₁ r₂ _ _ heq h; subst heq; exact h
              exact hgen _ _ _ _ (show base + (hi - (hi - loIdx)) = base + loIdx by omega) hsp⟩
  · exact ⟨fun i hi1 hi2 => by omega, fun h => absurd h hle⟩

/-- **Downward Primal Domino Lemma (`mode = 1`, Phases 1 & 2)**:
propagates `PrimalClean99 B (stop - 1 - i) hiR` AND `(D'[r] = D[r] ∧ PrefixSpanEq B B' r)`
downward from `i = hi` to `i = loIdx`. -/
theorem w3_domino_primal_descend {k : Nat} (B B' : Hex.Matrix Int k k)
    (hind : B.independent) (hind' : B'.independent)
    (stop hiR loIdx hi : Nat) (hstop : stop ≤ k) (hhiR : hiR ≤ k) (hlo : stop - loIdx ≤ hiR) (hhi_lt : hi + 1 ≤ stop)
    (hpc : PrefixSpanEq B B' hiR hhiR)
    (htop : Hex.GramSchmidt.Int.gramDet B' (stop - 1 - hi) (by omega) =
      Hex.GramSchmidt.Int.gramDet B (stop - 1 - hi) (by omega) ∧
      PrefixSpanEq B B' (stop - 1 - hi) (by omega))
    (hclean : ∀ i, loIdx ≤ i → i ≤ hi → PrimalClean99 B (stop - 1 - i) hiR)
    (hsod : ∀ i, loIdx ≤ i → i ≤ hi → SpanOrDrop99 B B' (stop - i) (by omega)) :
    (∀ i, loIdx ≤ i → i ≤ hi → PrimalClean99 B' (stop - 1 - i) hiR) ∧
    (loIdx ≤ hi →
      Hex.GramSchmidt.Int.gramDet B' (stop - loIdx) (by omega) =
        Hex.GramSchmidt.Int.gramDet B (stop - loIdx) (by omega) ∧
      PrefixSpanEq B B' (stop - loIdx) (by omega)) := by
  by_cases hle : loIdx ≤ hi
  · have haux : ∀ d (hd : d ≤ hi - loIdx),
        (∀ i, hi - d ≤ i → i ≤ hi → PrimalClean99 B' (stop - 1 - i) hiR) ∧
        Hex.GramSchmidt.Int.gramDet B' (stop - (hi - d)) (by omega) =
          Hex.GramSchmidt.Int.gramDet B (stop - (hi - d)) (by omega) ∧
        PrefixSpanEq B B' (stop - (hi - d)) (by omega) := by
      intro d
      induction d with
      | zero =>
        intro _
        have hstep := primalClean99_of_prefixSpanEq B B' hind hind' (stop - 1 - hi) hiR (by omega) hhiR
          (hclean hi hle le_rfl) htop.2 hpc htop.1
          (by have h1 := (hsod hi hle le_rfl).le
              have heq : stop - 1 - hi + 1 = stop - hi := by omega
              rw [Hex.GramSchmidt.Int.gramDet_subst_val B' _ _ _ _ heq,
                  Hex.GramSchmidt.Int.gramDet_subst_val B _ _ _ _ heq]; exact h1)
        have hge : 99 * Hex.GramSchmidt.Int.gramDet B (stop - hi) (by omega) ≤
            100 * Hex.GramSchmidt.Int.gramDet B' (stop - hi) (by omega) := by
          have heq : stop - 1 - hi + 1 = stop - hi := by omega
          have h2 := hstep.2
          rw [Hex.GramSchmidt.Int.gramDet_subst_val B _ _ _ _ heq,
              Hex.GramSchmidt.Int.gramDet_subst_val B' _ _ _ _ heq] at h2
          exact h2
        have hsp := (hsod hi hle le_rfl).eq_and_span_of_ge hge
        refine ⟨fun i hi1 hi2 => ?_, by simpa using hsp.1, by simpa using hsp.2⟩
        have heq : i = hi := by omega
        subst heq; exact hstep.1
      | succ d ih =>
        intro hd
        have ⟨ih_cl, ih_det, ih_sp⟩ := ih (by omega)
        let idx := hi - (d + 1)
        have hidx_eq : stop - 1 - idx = stop - (hi - d) := by dsimp [idx]; omega
        have hdet_l : Hex.GramSchmidt.Int.gramDet B' (stop - 1 - idx) (by omega) =
            Hex.GramSchmidt.Int.gramDet B (stop - 1 - idx) (by omega) := by
          rw [Hex.GramSchmidt.Int.gramDet_subst_val B' _ _ _ _ hidx_eq,
              Hex.GramSchmidt.Int.gramDet_subst_val B _ _ _ _ hidx_eq]; exact ih_det
        have hsp_l : PrefixSpanEq B B' (stop - 1 - idx) (by omega) := by
          have hgen : ∀ r₁ r₂ (h1 : r₁ ≤ k) (h2 : r₂ ≤ k), r₁ = r₂ → PrefixSpanEq B B' r₁ h1 → PrefixSpanEq B B' r₂ h2 := by
            intro r₁ r₂ _ _ heq h; subst heq; exact h
          exact hgen _ _ _ _ hidx_eq.symm ih_sp
        have hidx1 : stop - 1 - idx + 1 = stop - idx := by dsimp [idx]; omega
        have hstep := primalClean99_of_prefixSpanEq B B' hind hind' (stop - 1 - idx) hiR (by omega) hhiR
          (hclean idx (by dsimp [idx]; omega) (by dsimp [idx]; omega)) hsp_l hpc hdet_l
          (by have h1 := (hsod idx (by dsimp [idx]; omega) (by dsimp [idx]; omega)).le
              rw [Hex.GramSchmidt.Int.gramDet_subst_val B' _ _ _ _ hidx1,
                  Hex.GramSchmidt.Int.gramDet_subst_val B _ _ _ _ hidx1]; exact h1)
        have hge : 99 * Hex.GramSchmidt.Int.gramDet B (stop - idx) (by omega) ≤
            100 * Hex.GramSchmidt.Int.gramDet B' (stop - idx) (by omega) := by
          have h2 := hstep.2
          rw [Hex.GramSchmidt.Int.gramDet_subst_val B _ _ _ _ hidx1,
              Hex.GramSchmidt.Int.gramDet_subst_val B' _ _ _ _ hidx1] at h2
          exact h2
        have hsp := (hsod idx (by dsimp [idx]; omega) (by dsimp [idx]; omega)).eq_and_span_of_ge hge
        refine ⟨fun i hi1 hi2 => ?_, hsp.1, hsp.2⟩
        by_cases heq : i = idx
        · subst heq; exact hstep.1
        · exact ih_cl i (by dsimp [idx] at *; omega) hi2
    have ⟨hcl, hdet, hsp⟩ := haux (hi - loIdx) le_rfl
    refine ⟨fun i hi1 hi2 => hcl i (by omega) hi2, fun _ => ?_⟩
    exact ⟨by rw [Hex.GramSchmidt.Int.gramDet_subst_val B' _ _ _ _ (show stop - loIdx = stop - (hi - (hi - loIdx)) by omega),
                  Hex.GramSchmidt.Int.gramDet_subst_val B _ _ _ _ (show stop - loIdx = stop - (hi - (hi - loIdx)) by omega)]; exact hdet,
           by have hgen : ∀ r₁ r₂ (h1 : r₁ ≤ k) (h2 : r₂ ≤ k), r₁ = r₂ → PrefixSpanEq B B' r₁ h1 → PrefixSpanEq B B' r₂ h2 := by
                intro r₁ r₂ _ _ heq h; subst heq; exact h
              exact hgen _ _ _ _ (show stop - (hi - (hi - loIdx)) = stop - loIdx by omega) hsp⟩
  · exact ⟨fun i hi1 hi2 => by omega, fun h => absurd h hle⟩

theorem w3_gsoNormR_pos {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (j : Nat) (hj : j < k) : 0 < gsoNormR B j := by
  unfold gsoNormR
  rw [dite_eq_left hj]
  exact_mod_cast gso_normSq_pos B hind ⟨j, hj⟩

private lemma w3_exp_le_64sq (x : ℝ) (hx : x ≤ (139000000 : ℝ) / 16777216) :
    Real.exp x ≤ 64 ^ 2 := by
  have hx1 : x ≤ 8 + (2851 : ℝ) / 10000 := by linarith
  have h1 : Real.exp 1 ≤ (2718281829 : ℝ) / 1000000000 := by linarith [Real.exp_one_lt_d9]
  have hpow8 : Real.exp 8 ≤ ((2718281829 : ℝ) / 1000000000) ^ 8 := by
    rw [show (8 : ℝ) = ((8 : Nat) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le h1 8
  have ht : (0 : ℝ) < 1 - (2851 : ℝ) / 40000 := by norm_num
  have hstep : Real.exp ((2851 : ℝ) / 40000) ≤ 1 / (1 - (2851 : ℝ) / 40000) := by
    have hadd := Real.add_one_le_exp (-((2851 : ℝ) / 40000))
    have hinv : Real.exp ((2851 : ℝ) / 40000) * Real.exp (-((2851 : ℝ) / 40000)) = 1 := by
      rw [← Real.exp_add]; simp
    rw [le_div_iff₀ ht]; nlinarith [Real.exp_pos ((2851 : ℝ) / 40000)]
  have hpow4 : Real.exp ((2851 : ℝ) / 10000) ≤ (1 / (1 - (2851 : ℝ) / 40000)) ^ 4 := by
    rw [show (2851 : ℝ) / 10000 = ((4 : Nat) : ℝ) * ((2851 : ℝ) / 40000) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hstep 4
  calc Real.exp x
      ≤ Real.exp (8 + (2851 : ℝ) / 10000) := Real.exp_le_exp.mpr hx1
    _ = Real.exp 8 * Real.exp ((2851 : ℝ) / 10000) := Real.exp_add _ _
    _ ≤ ((2718281829 : ℝ) / 1000000000) ^ 8 * (1 / (1 - (2851 : ℝ) / 40000)) ^ 4 :=
        mul_le_mul hpow8 hpow4 (Real.exp_pos _).le (by positivity)
    _ ≤ 64 ^ 2 := by norm_num

private lemma w3_checkSlideCoordsFast_getElem {s β₁ stop Lb slackNat dBox sAlpha lnLo lnHi : Nat} :
    ∀ (j0 : Nat) (l : List SlideCoordCert),
      checkSlideCoordsFast s β₁ stop Lb slackNat dBox sAlpha lnLo lnHi j0 l = true →
      ∀ (k : Nat) (hk : k < l.length),
        checkSlideCoordFast s β₁ stop Lb slackNat dBox sAlpha lnLo lnHi (j0 + k) l[k] = true
  | _, [], _, _, hk => by simp at hk
  | j0, cc :: rest, h, 0, _ => by
      unfold checkSlideCoordsFast at h
      cases hc : checkSlideCoordFast s β₁ stop Lb slackNat dBox sAlpha lnLo lnHi j0 cc with
      | false => rw [hc] at h; exact Bool.noConfusion h
      | true => simpa using hc
  | j0, cc :: rest, h, k + 1, hk => by
      unfold checkSlideCoordsFast at h
      cases hc : checkSlideCoordFast s β₁ stop Lb slackNat dBox sAlpha lnLo lnHi j0 cc with
      | false => rw [hc] at h; exact Bool.noConfusion h
      | true =>
        rw [hc] at h; dsimp only [] at h
        have ih := w3_checkSlideCoordsFast_getElem (j0 + 1) rest h k (by simpa using hk)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private lemma w3_slideDualProfile_lo_lll {s β₁ slackNat : Nat} {d : Nat → ℝ}
    (hprof : SlideDualProfile s β₁ slackNat d) :
    ∀ j, j < s → -d j ≤ ((j * 5051776 : Nat) : ℝ) / 16777216
  | 0, _ => by simp [hprof.hd0]
  | j + 1, hjs => by
      have ih := w3_slideDualProfile_lo_lll hprof j (by omega)
      have hstep := hprof.hlll j (by omega)
      push_cast at ih ⊢; linarith

private theorem slideDualCertFast_gsRatio_ge_inv_64sq (cert : SlideDualCert)
    (hchk : checkSlideDualCertFast cert = true)
    (hlo : slideCertLoNegOk cert = true)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < cert.s, 0 < gsRatio j)
    (hprof : SlideDualProfile cert.s cert.β₁ cert.slackNat (fun j => Real.log (gsRatio j))) :
    ∀ j < cert.s, (1 : ℝ) / 64 ^ 2 ≤ gsRatio j := by
  unfold checkSlideDualCertFast at hchk
  dsimp only [] at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hβ3_b, hβ96_b⟩, hs_lo_b⟩, hs_hi_b⟩, hdBox_b⟩, _⟩, _⟩, hlen_b⟩, _⟩, hcoords_b⟩, _⟩, _⟩, _⟩
  have hβ3 : 3 ≤ cert.β₁ := Nat.le_of_ble_eq_true hβ3_b
  have hβ96 : cert.β₁ ≤ 96 := Nat.le_of_ble_eq_true hβ96_b
  have hs_lo : cert.β₁ < cert.s := Nat.le_of_ble_eq_true hs_lo_b
  have hs_hi : cert.s ≤ 2 * cert.β₁ := Nat.le_of_ble_eq_true hs_hi_b
  have hdBox_pos : 0 < cert.dBox := Nat.le_of_ble_eq_true hdBox_b
  have hlen : cert.coords.length = cert.s - 1 := Nat.eq_of_beq_eq_true hlen_b
  set stop := match Nat.ble (Nat.sub (Nat.mul 2 cert.β₁) 1) cert.s with | true => Nat.sub (Nat.mul 2 cert.β₁) 1 | false => cert.s
  set Lb := Nat.sub stop (Nat.sub cert.β₁ 1)
  have hstop_eq : stop = (if Nat.ble (2 * cert.β₁ - 1) cert.s then 2 * cert.β₁ - 1 else cert.s) := by
    dsimp only [stop]; cases Nat.ble (2 * cert.β₁ - 1) cert.s <;> rfl
  have hLb_eq : Lb = stop - (cert.β₁ - 1) := rfl
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0
    have hlog0 : Real.log (gsRatio 0) = 0 := hprof.hd0
    have h1 : gsRatio 0 = 1 := by
      have := congrArg Real.exp hlog0
      rwa [Real.exp_log (hpos 0 hj), Real.exp_zero] at this
    rw [h1]; norm_num
  · have hj1 : 1 ≤ j := by omega
    have hi : j - 1 < cert.coords.length := by omega
    have hcc := w3_checkSlideCoordsFast_getElem 1 cert.coords hcoords_b (j - 1) hi
    rw [show 1 + (j - 1) = j by omega] at hcc
    set cc := cert.coords[j - 1]
    change checkSlideCoordFast cert.s cert.β₁ stop Lb cert.slackNat cert.dBox cert.sAlpha cert.lnCDivPiLo cert.lnCDivPiHi j cc = true at hcc
    unfold checkSlideCoordFast at hcc
    cases hα_b : Nat.ble cc.alphaNum cert.sAlpha with
    | false => rw [hα_b] at hcc; exact Bool.noConfusion hcc
    | true =>
      rw [hα_b] at hcc; dsimp only [] at hcc
      split at hcc
      · exact Bool.noConfusion hcc
      · rename_i hlo_def
        have hdBoxR : (0 : ℝ) < (cert.dBox : ℝ) := by exact_mod_cast hdBox_pos
        have hneg_le : -Real.log (gsRatio j) ≤ (cc.loNeg : ℝ) / 16777216 := by
          have hunit : splitUnitCheckFast cert.s cert.β₁ stop Lb cert.slackNat cert.dBox j false cc.loT0 cc.loP0 cc.loPb cc.loD (cc.loNeg * cert.dBox) = true →
              -Real.log (gsRatio j) ≤ (cc.loNeg : ℝ) / 16777216 := by
            intro hsp
            have hsound := slideTeleCheckNat_sound hprof cert.dBox (.unitNeg j) cc.loT0 cc.loP0 cc.loPb cc.loD (cc.loNeg * cert.dBox)
              (splitUnitCheckFast_sound hβ3 hβ96 hs_lo hs_hi hstop_eq hLb_eq hsp)
            have hsum_eq : (∑ u ∈ Finset.Ico 1 cert.s, HermiteSVP.Bkz.ChernoffFarkas.weightValR (.unitNeg j) 1 u * Real.log (gsRatio u)) = -Real.log (gsRatio j) := by
              rw [Finset.sum_eq_single j]
              · simp [HermiteSVP.Bkz.ChernoffFarkas.weightValR]
              · intro u _ hne; simp [HermiteSVP.Bkz.ChernoffFarkas.weightValR, hne]
              · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hj1, hj⟩) hnot
            rw [hsum_eq] at hsound; push_cast at hsound
            nlinarith [show ((cc.loNeg : ℝ) * (cert.dBox : ℝ)) / 16777216 = (cert.dBox : ℝ) * ((cc.loNeg : ℝ) / 16777216) by ring]
          cases hloD : cc.loD with
          | cons _ _ => rw [hloD] at hlo_def; exact hunit (by rw [hloD]; simpa using hlo_def)
          | nil =>
            cases hloP0 : Nat.beq cc.loP0 0 with
            | false => rw [hloD, hloP0] at hlo_def; exact hunit (by rw [hloD]; simpa using hlo_def)
            | true =>
              cases hloPb : Nat.beq cc.loPb 0 with
              | false => rw [hloD, hloP0, hloPb] at hlo_def; exact hunit (by rw [hloD]; simpa using hlo_def)
              | true =>
                simp only [hloD, hloP0, hloPb] at hlo_def
                have hleN : j * 5051776 ≤ cc.loNeg := Nat.le_of_ble_eq_true hlo_def
                have hlll := w3_slideDualProfile_lo_lll hprof j hj
                have hleR : ((j * 5051776 : Nat) : ℝ) ≤ (cc.loNeg : ℝ) := by exact_mod_cast hleN
                linarith
        have hlo_cc : cc.loNeg ≤ 139000000 := by
          unfold slideCertLoNegOk at hlo
          rw [List.all_eq_true] at hlo
          exact Nat.le_of_ble_eq_true (hlo cc (List.getElem_mem hi))
        have hlo_real : -Real.log (gsRatio j) ≤ (139000000 : ℝ) / 16777216 :=
          hneg_le.trans (div_le_div_of_nonneg_right (by exact_mod_cast hlo_cc) (by norm_num))
        have hexp_neg : Real.exp (-Real.log (gsRatio j)) ≤ 64 ^ 2 := w3_exp_le_64sq _ hlo_real
        rw [Real.exp_neg, Real.exp_log (hpos j hj)] at hexp_neg
        have hgpos := hpos j hj
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 64 ^ 2)]
        have hmul := mul_le_mul_of_nonneg_left hexp_neg hgpos.le
        rw [mul_inv_cancel₀ hgpos.ne'] at hmul
        linarith

/-- **Phase-4 Final Direct Model & `SlideDualCert` Provider (Primal / `mode = 0`)**. -/
theorem w3_phase4_model_provider_primal {maxDim S a b p k base stop b1 sMax nodeFinal trimEnd : Nat}
    {cfg : BkzConfig}
    (hb1_2 : 2 ≤ b1) (hb1_96 : b1 ≤ 96)
    (hstop : stop ≤ k) (hss : stop - base ≤ sMax) (hs_2b1 : stop - base ≤ 2 * b1)
    (hsMax90 : sMax ≤ 90)
    (hCert : SlideDualCertProvider b1 sMax nodeFinal)
    (bCur : Hex.Matrix Int k k)
    (hclean : W3FrameClean bCur 0 base stop b1 (by omega) hstop)
    (hTrimRng : base + b1 < trimEnd ∧ trimEnd ≤ stop)
    (hTrimIneq :
      Hex.GramSchmidt.Int.gramDet bCur trimEnd (by omega) * Hex.GramSchmidt.Int.gramDet bCur base (by omega) ≤
      Hex.GramSchmidt.Int.gramDet bCur (trimEnd - 1) (by omega) * Hex.GramSchmidt.Int.gramDet bCur (base + 1) (by omega))
    (sState : Hex.Internal.LLLState k k) (hbCur : sState.b = bCur)
    (hB : TargetBounds.Boundary sState) (hR : Hex.isLLLReduced bCur (99 / 100) (1 / 2)) :
    let L0 := hlLimbsAt maxDim trimEnd
    let mod : EnumModel (trimEnd - base) := primalModel sState base trimEnd (by omega) (by omega)
    EnumCtx cfg L0 (some (bkzTightRegs cfg p k a b)) (bkzHeap p k a b) k base trimEnd sState →
    Nonempty (EnumModelCtx cfg L0 (some (bkzTightRegs cfg p k a b)) (bkzHeap p k a b) base trimEnd mod) ∧
    (∃ ch : ChernoffProfile (trimEnd - base) (mGsRatio mod), ch.nodeUB ≤ nodeFinal) ∧
    (false = false → ∃ Y : ℚ, 0 < Y ∧
      (∀ t : Fin (trimEnd - base), (1 : ℝ) / (Y : ℝ) ^ 2 ≤ blockGsRatio sState base trimEnd (by omega) t.val) ∧
      3 * Y * ((3 : ℚ) / 2) ^ (trimEnd - base - 1) < (2 : ℚ) ^ 60) := by
  intro L0 mod hctx
  have hind : bCur.independent := hbCur ▸ hB.independent
  simp only [W3FrameClean, ↓reduceIte] at hclean
  obtain ⟨hP0, hPb_full, hDual_full⟩ := hclean
  let sT := trimEnd - base
  have hsT_lo : b1 < sT := by dsimp [sT]; omega
  have hsT_le : sT ≤ sMax := by dsimp [sT]; omega
  have hsT_2b1 : sT ≤ 2 * b1 := by dsimp [sT]; omega
  have hsT_90 : sT ≤ 90 := le_trans hsT_le hsMax90
  have hPb : PrimalClean99 bCur (base + (b1 - 1)) (base + min (2 * b1 - 1) sT) := by
    have hsub := primalClean99_subblock bCur (a := base + b1 - 1)
      (b := base + min (2 * b1 - 1) (stop - base)) (b' := base + min (2 * b1 - 1) sT)
      (by dsimp [sT]; omega) (by dsimp [sT]; omega) (by omega) hPb_full
    simpa only [show base + b1 - 1 = base + (b1 - 1) by omega] using hsub
  have hDual : ∀ i, 2 ≤ i → (hi : i < sT) →
      DualClean99 bCur (base + if i ≤ b1 then 1 else b1) (base + i + 1) (by omega) :=
    fun i hi2 hiT => hDual_full i hi2 (by dsimp [sT] at hiT; omega)
  have hCutLov : ((37 : ℝ) / 50) * gsoNormR bCur (base + (b1 - 1)) ≤ gsoNormR bCur (base + b1) := by
    have h := gsoNormR_lll_step bCur hind hR (base + (b1 - 1)) (by omega)
    rwa [show base + (b1 - 1) + 1 = base + b1 by omega] at h
  have hTrimR : gsoNormR bCur (base + (sT - 1)) ≤ gsoNormR bCur base := by
    have h := gsoNormR_le_of_det_mul bCur hind (a := trimEnd - 1) (b := base) (by omega) (by omega)
      (by simpa only [show trimEnd - 1 + 1 = trimEnd by omega] using hTrimIneq)
    rwa [show base + (sT - 1) = trimEnd - 1 by dsimp [sT]; omega]
  have hprof0 := slideDualProfile_of_clean_lattice bCur hind base sT b1 hb1_2 hb1_96 hsT_lo hsT_2b1
    (by dsimp [sT]; omega) hP0 hPb hDual hCutLov hTrimR
  obtain ⟨cert, hcs, hcb1, hcsl, hchk, hloOk, hnode⟩ := hCert.get sT hsT_lo hsT_le
  have hgs_eq : ∀ j < sT, mGsRatio (primalModel sState base trimEnd (by omega) (by omega)) j =
      gsoNormR bCur (base + j) / gsoNormR bCur base := fun j hj => by
    rw [mGsRatio_primal, blockGsRatio_eq_gsoNormR_div sState hB.valid hB.independent base trimEnd (by omega) (by omega) j hj, hbCur]
  have hprofM : SlideDualProfile cert.s cert.β₁ cert.slackNat
      (fun j => Real.log (mGsRatio (primalModel sState base trimEnd (by omega) (by omega)) j)) := by
    rw [hcs, hcb1, hcsl]
    exact slideDualProfile_congr (fun j hj => congrArg Real.log (hgs_eq j hj).symm) hprof0
  have hposM : ∀ j < cert.s, 0 < mGsRatio (primalModel sState base trimEnd (by omega) (by omega)) j := fun j hj => by
    rw [hgs_eq j (hcs ▸ hj)]
    exact div_pos (w3_gsoNormR_pos bCur hind _ (by rw [hcs] at hj; dsimp [sT] at hj; omega))
      (w3_gsoNormR_pos bCur hind _ (by omega))
  have hgs64 : ∀ j < sT, (1 : ℝ) / 64 ^ 2 ≤ blockGsRatio sState base trimEnd (by omega) j := fun j hj => by
    have h1 := slideDualCertFast_gsRatio_ge_inv_64sq cert hchk hloOk hposM hprofM j (hcs ▸ hj)
    rwa [mGsRatio_primal] at h1
  have hY3 : 3 * (64 : ℚ) * ((3 : ℚ) / 2) ^ (trimEnd - base - 1) < (2 : ℚ) ^ 60 :=
    three_mul_64_three_halves_lt_pow60 hsT_90
  have hctxM : EnumModelCtx cfg L0 (some (bkzTightRegs cfg p k a b)) (bkzHeap p k a b) base trimEnd
      (primalModel sState base trimEnd (by omega) (by omega)) :=
    EnumModelCtx.ofPrimalY hctx (by omega) 64 (by norm_num)
      (fun t => by have h := hgs64 t.val t.isLt; simpa only [Rat.cast_ofNat] using h)
      (by linarith only [hY3])
  let hchProf := mkSlideDualChernoffProfileFast cert hchk hposM hprofM
  have hchCast : ∃ ch : ChernoffProfile sT (mGsRatio (primalModel sState base trimEnd (by omega) (by omega))), ch.nodeUB ≤ nodeFinal := by
    have hgen : ∀ (n : Nat) (hn : cert.s = n)
        (c : ChernoffProfile cert.s (mGsRatio (primalModel sState base trimEnd (by omega) (by omega)))),
        c.nodeUB ≤ nodeFinal →
        ∃ ch : ChernoffProfile n (mGsRatio (primalModel sState base trimEnd (by omega) (by omega))), ch.nodeUB ≤ nodeFinal := by
      intro n hn c hle; subst hn; exact ⟨c, hle⟩
    exact hgen sT hcs hchProf (by dsimp only [hchProf]; rw [mkSlideDualChernoffProfileFast_nodeUB]; exact hnode)
  exact ⟨⟨hctxM⟩, hchCast, fun _ => ⟨64, by norm_num, fun t => by have h := hgs64 t.val t.isLt; simpa only [Rat.cast_ofNat] using h, hY3⟩⟩

/-- **Phase-4 Final Direct Model & `SlideDualCert` Provider (Dual / `mode = 1`)**. -/
theorem w3_phase4_model_provider_dual {maxDim S a b p k base stop b1 sMax nodeFinal trimEnd : Nat}
    {cfg : BkzConfig}
    (hb1_2 : 2 ≤ b1) (hb1_96 : b1 ≤ 96)
    (hstop : stop ≤ k) (hss : stop - base ≤ sMax) (hs_2b1 : stop - base ≤ 2 * b1)
    (hsMax96 : sMax ≤ 96)
    (hCert : SlideDualCertProvider b1 sMax nodeFinal)
    (bCur : Hex.Matrix Int k k)
    (hclean : W3FrameClean bCur 1 base stop b1 (by omega) hstop)
    (hTrimRng : base ≤ trimEnd ∧ trimEnd < stop - b1)
    (hTrimIneq :
      Hex.GramSchmidt.Int.gramDet bCur stop hstop * Hex.GramSchmidt.Int.gramDet bCur trimEnd (by omega) ≤
      Hex.GramSchmidt.Int.gramDet bCur (stop - 1) (by omega) * Hex.GramSchmidt.Int.gramDet bCur (trimEnd + 1) (by omega))
    (sState : Hex.Internal.LLLState k k) (hbCur : sState.b = bCur)
    (hB : TargetBounds.Boundary sState) (hR : Hex.isLLLReduced bCur (99 / 100) (1 / 2)) :
    let L0 := hlLimbsAt maxDim stop
    let mod : EnumModel (stop - trimEnd) := dualModel sState trimEnd stop (by omega) hstop
    EnumCtx cfg L0 (some (bkzTightRegs cfg p k a b)) (bkzHeap p k a b) k trimEnd stop sState →
    Nonempty (EnumModelCtx cfg L0 (some (bkzTightRegs cfg p k a b)) (bkzHeap p k a b) trimEnd stop mod) ∧
    (∃ ch : ChernoffProfile (stop - trimEnd) (mGsRatio mod), ch.nodeUB ≤ nodeFinal) ∧
    (true = false → ∃ Y : ℚ, 0 < Y ∧
      (∀ t : Fin (stop - trimEnd), (1 : ℝ) / (Y : ℝ) ^ 2 ≤ blockGsRatio sState trimEnd stop hstop t.val) ∧
      3 * Y * ((3 : ℚ) / 2) ^ (stop - trimEnd - 1) < (2 : ℚ) ^ 60) := by
  intro L0 mod hctx
  have hind : bCur.independent := hbCur ▸ hB.independent
  simp only [W3FrameClean, Nat.one_ne_zero, ↓reduceIte] at hclean
  obtain ⟨hD0, hDb_full, hPrimal_full⟩ := hclean
  let sT := stop - trimEnd
  have hsT_lo : b1 < sT := by dsimp [sT]; omega
  have hsT_le : sT ≤ sMax := by dsimp [sT]; omega
  have hsT_2b1 : sT ≤ 2 * b1 := by dsimp [sT]; omega
  have hDb : DualClean99 bCur (trimEnd + (sT - min (2 * b1 - 1) sT)) (trimEnd + (sT - b1) + 1) (by dsimp [sT]; omega) := by
    have hsub := dualClean99_subblock bCur hind
      (a := stop - min (2 * b1 - 1) (stop - base)) (a' := stop - min (2 * b1 - 1) sT) (b := stop - b1 + 1)
      (by dsimp [sT]; omega) (by dsimp [sT]; omega) (by omega) (hDb_full (by omega))
    have ha : stop - min (2 * b1 - 1) sT = trimEnd + (sT - min (2 * b1 - 1) sT) := by dsimp [sT]; omega
    have hb' : stop - b1 + 1 = trimEnd + (sT - b1) + 1 := by dsimp [sT]; omega
    have hgen : ∀ a₁ a₂ b₁ b₂ (h1 : b₁ ≤ k) (h2 : b₂ ≤ k), a₁ = a₂ → b₁ = b₂ → DualClean99 bCur a₁ b₁ h1 → DualClean99 bCur a₂ b₂ h2 := by
      intro a₁ a₂ b₁ b₂ _ _ h1 h2 hc; subst h1; subst h2; exact hc
    exact hgen _ _ _ _ _ _ ha hb' hsub
  have hD0' : DualClean99 bCur (trimEnd + (sT - b1)) (trimEnd + sT) (by dsimp [sT]; omega) := by
    have hgen : ∀ a₁ a₂ b₁ b₂ (h1 : b₁ ≤ k) (h2 : b₂ ≤ k), a₁ = a₂ → b₁ = b₂ → DualClean99 bCur a₁ b₁ h1 → DualClean99 bCur a₂ b₂ h2 := by
      intro a₁ a₂ b₁ b₂ _ _ h1 h2 hc; subst h1; subst h2; exact hc
    exact hgen _ _ _ _ _ _ (by dsimp [sT]; omega) (by dsimp [sT]; omega) hD0
  have hPrimal : ∀ u, 2 ≤ u → u < sT →
      PrimalClean99 bCur (trimEnd + (sT - 1 - u)) (trimEnd + (sT - if u ≤ b1 then 1 else b1)) := fun u hu2 huT => by
    have h1 := hPrimal_full u hu2 (by dsimp [sT] at huT; omega)
    have ha : stop - 1 - u = trimEnd + (sT - 1 - u) := by dsimp [sT]; omega
    have hb' : stop - (if u ≤ b1 then 1 else b1) = trimEnd + (sT - if u ≤ b1 then 1 else b1) := by
      dsimp [sT]; split_ifs <;> omega
    rwa [ha, hb'] at h1
  have hCutLov : ((37 : ℝ) / 50) * gsoNormR bCur (trimEnd + (sT - b1 - 1)) ≤ gsoNormR bCur (trimEnd + (sT - b1)) := by
    have h := gsoNormR_lll_step bCur hind hR (trimEnd + (sT - b1 - 1)) (by dsimp [sT]; omega)
    rwa [show trimEnd + (sT - b1 - 1) + 1 = trimEnd + (sT - b1) by dsimp [sT]; omega] at h
  have hTrimR : gsoNormR bCur (trimEnd + (sT - 1)) ≤ gsoNormR bCur trimEnd := by
    have h := gsoNormR_le_of_det_mul bCur hind (a := stop - 1) (b := trimEnd) (by omega) (by omega)
      (by simpa only [show stop - 1 + 1 = stop by omega] using hTrimIneq)
    rwa [show trimEnd + (sT - 1) = stop - 1 by dsimp [sT]; omega]
  have hprof0 := slideDualProfile_of_clean_dualSlide_lattice bCur hind trimEnd sT b1 hb1_2 hb1_96 hsT_lo hsT_2b1
    (by dsimp [sT]; omega) hD0' hDb hPrimal hCutLov hTrimR
  obtain ⟨cert, hcs, hcb1, hcsl, hchk, _, hnode⟩ := hCert.get sT hsT_lo hsT_le
  have hgs_eq : ∀ j < sT, mGsRatio (dualModel sState trimEnd stop (by omega) hstop) j =
      gsoNormR bCur (trimEnd + (sT - 1)) / gsoNormR bCur (trimEnd + (sT - 1 - j)) := fun j hj => by
    rw [mGsRatio_dual_eq sState hB.valid hB.independent trimEnd stop (by omega) hstop j hj]
    have heq1 : trimEnd + (sT - 1) = stop - 1 := by dsimp [sT]; omega
    have heq2 : trimEnd + (sT - 1 - j) = stop - 1 - j := by dsimp [sT]; omega
    rw [← hbCur, heq1, heq2]
  have hprofM : SlideDualProfile cert.s cert.β₁ cert.slackNat
      (fun j => Real.log (mGsRatio (dualModel sState trimEnd stop (by omega) hstop) j)) := by
    rw [hcs, hcb1, hcsl]
    exact slideDualProfile_congr (fun j hj => congrArg Real.log (hgs_eq j hj).symm) hprof0
  have hposM : ∀ j < cert.s, 0 < mGsRatio (dualModel sState trimEnd stop (by omega) hstop) j := fun j hj => by
    rw [hgs_eq j (hcs ▸ hj)]
    exact div_pos (w3_gsoNormR_pos bCur hind _ (by dsimp [sT]; omega))
      (w3_gsoNormR_pos bCur hind _ (by rw [hcs] at hj; dsimp [sT] at hj; omega))
  have hctxM := EnumModelCtx.ofDual hctx (by omega)
  let hchProf := mkSlideDualChernoffProfileFast cert hchk hposM hprofM
  have hchCast : ∃ ch : ChernoffProfile sT (mGsRatio (dualModel sState trimEnd stop (by omega) hstop)), ch.nodeUB ≤ nodeFinal := by
    have hgen : ∀ (n : Nat) (hn : cert.s = n)
        (c : ChernoffProfile cert.s (mGsRatio (dualModel sState trimEnd stop (by omega) hstop))),
        c.nodeUB ≤ nodeFinal →
        ∃ ch : ChernoffProfile n (mGsRatio (dualModel sState trimEnd stop (by omega) hstop)), ch.nodeUB ≤ nodeFinal := by
      intro n hn c hle; subst hn; exact ⟨c, hle⟩
    exact hgen sT hcs hchProf (by dsimp only [hchProf]; rw [mkSlideDualChernoffProfileFast_nodeUB]; exact hnode)
  exact ⟨⟨hctxM⟩, hchCast, fun h => Bool.noConfusion h⟩

end HermiteSVP.Bkz.W3Coroutine
