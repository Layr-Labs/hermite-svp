import Submission.Bkz.BkzW3Macros
import Submission.Bkz.BkzW3DualModel

/-!
# Wave-3 Dual-SVP Preparation, Involution Toggle & Post-Enum Handler (`blk36`, `blk37`, `blk39`)

Proves exact RV64IM semantics & cycle bounds for the three Wave-3 Dual-SVP arithmetic/control blocks:
1. **`blk37_leafDualToggle_at`** (`LEAF_DUAL_TOGGLE = 6297..6523`):
   Exact involution swapping `nu[pos + r, pos + u] ↔ w3DualNu[(s - 1 - u) * D + (s - 1 - r)]`
   for `0 ≤ u < r < s` and reversing `det[pos + j] ↔ det[stop - j]` for `0 ≤ j ≤ s`.
   - Forward corollary (`toggle_to_dualModel`): establishes `HasBlockMem ... (dualModel ...)` from
     `HasNativeBase` + `w3DualNu = dualNuInt`.
   - Backward corollary (`toggle_involution`): second call restores `HasNativeBase` identically!
2. **`blk36_dualBackSub_at`** (`IDX_W3_DUAL_PREP = 6004..6296`):
   Computes the exact Bareiss-free integer dual GSO table
   `w3DualNu[u * D + i] = DualSvpMath.dualNuInt sState.b ⟨pos + u, _⟩ (u - i)` for `0 ≤ i ≤ u < s`
   (using `wide[3]` as `LEAF_FLOOR` staging cell before copying the `(≤ L)`-limb quotient into
   `w3DualNu`), invokes `blk37_leafDualToggle_at`, and jumps to `IDX_COMPUTE_WEIGHTS` with
   `HasBlockMem ... (dualModel ...)`.
3. **`blk39_w3EnumDone_at`** (`IDX_W3_ENUM_DONE = 6957..7175`):
   Evaluates the strict `99/100` improvement gate
   `passed := found ∧ 100 * (bkzBudget[0] + 1) < 99 * (bkzW[0] * det[pos + 1]^2)`,
   calls `blk37_leafDualToggle_at` if `w3Persist[W3P_IN_DUAL] = 1` (restoring `HasNativeBase`),
   and dispatches to `IDX_W3_AFTER_NOIMP`, `IDX_INSERT_COPY_NEG`, or `IDX_W3_DUAL_INSERT`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace HermiteSVP.Bkz.W3DualPrep

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic StraightExecution ControlLoop64 CellLayout64 CellHeap64
  CellControl64 Digit32MemorySplice SignedMemory
open HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState HermiteSVP.Bkz.EnumWeights
open HermiteSVP.Bkz.W3LiveState HermiteSVP.Bkz.W3Macros HermiteSVP.Bkz.W3DualModel
open HermiteSVP.Bkz.DualEnumModel HermiteSVP.Bkz.DualSvp HermiteSVP.Bkz.EnumExecution

/-! ## Section 1: Small Helpers (`usedLength`, `fdiv`, Slot & Frame Utilities) -/

theorem _root_.RiscvZkvm.Rv64.MachineState.getReg_x0 (s : RiscvZkvm.Rv64.MachineState) :
    s.getReg .x0 = 0#64 := rfl

theorem getMem_of_mem_eq {s t : State} (h : s.mem = t.mem) (a : Word) :
    s.getMem a = t.getMem a := by
  simp [MachineState.getMem, h]

theorem _root_.HermiteSVP.Bkz.W3LiveState.W3Realizes.usedLength_le_base {cfg : BkzConfig} {s : State} {heap L : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (h : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (c : Cell) (hp : c.placed) (hL : 0 < L)
    (habs : (cells (.base c)).natAbs < 2 ^ (32 * L)) :
    Digit32Cell.usedLength s (c.pointer heap) ≤ L := by
  have hv := h.bkz.cellValid (.base c) hp trivial
  dsimp only [AnyCell.pointer, AnyCell.capacity] at hv
  exact usedLength_le_of_natAbs_lt hv.1 hL (hv.2.symm ▸ habs)

theorem _root_.HermiteSVP.Bkz.W3LiveState.W3Realizes.usedLength_le_bkz {cfg : BkzConfig} {s : State} {heap L : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (h : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (c : BkzCell) (hp : c.placed cfg) (hl : live c) (hL : 0 < L)
    (habs : (cells (.bkz c)).natAbs < 2 ^ (32 * L)) :
    Digit32Cell.usedLength s (c.pointer cfg heap) ≤ L := by
  have hv := h.bkz.cellValid (.bkz c) hp hl
  dsimp only [AnyCell.pointer, AnyCell.capacity] at hv
  exact usedLength_le_of_natAbs_lt hv.1 hL (hv.2.symm ▸ habs)

theorem _root_.HermiteSVP.Bkz.W3LiveState.W3Realizes.usedLength_le_w3 {cfg : BkzConfig} {s : State} {heap L : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (h : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (c : W3Cell) (hp : c.placed cfg) (hl : w3Live c) (hL : 0 < L)
    (habs : (w3Cells c).natAbs < 2 ^ (32 * L)) :
    Digit32Cell.usedLength s (c.pointer cfg heap) ≤ L := by
  have hv := h.w3CellValid c hp hl
  exact usedLength_le_of_natAbs_lt hv.1 hL (hv.2.symm ▸ habs)

theorem natAbs_lt_of_valid {s : State} {ptr : Word} {cap : Nat}
    (hv : Digit32Cell.Valid s ptr cap) :
    (Digit32Cell.value s ptr).natAbs < 2 ^ (32 * cap) := by
  have hval_abs : (Digit32Cell.value s ptr).natAbs = Digit32.value (Digit32Cell.words s ptr) := by
    unfold Digit32Cell.value Digit32Cell.signedValue
    cases Digit32Cell.sign s ptr <;> simp
  rw [hval_abs]
  have hlt : ∀ ws : List Word, Digit32.Digits ws → Digit32.value ws < (2 ^ 32) ^ ws.length := by
    intro ws; induction ws with
    | nil => intro _; simp [Digit32.value]
    | cons w tl ih =>
      intro hd
      have hbase : Digit32.base = 2 ^ 32 := rfl
      simp only [Digit32.value, hbase, List.length_cons, pow_succ]
      have hw : w.toNat < 2 ^ 32 := hd w List.mem_cons_self
      have htl := ih (fun x hx => hd x (List.mem_cons_of_mem w hx))
      have hmul : 2 ^ 32 * Digit32.value tl + 2 ^ 32 ≤ 2 ^ 32 * (2 ^ 32) ^ tl.length := by
        rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ htl
      calc w.toNat + 2 ^ 32 * Digit32.value tl
          < 2 ^ 32 + 2 ^ 32 * Digit32.value tl := Nat.add_lt_add_right hw _
        _ = 2 ^ 32 * Digit32.value tl + 2 ^ 32 := Nat.add_comm _ _
        _ ≤ 2 ^ 32 * (2 ^ 32) ^ tl.length := hmul
        _ = (2 ^ 32) ^ tl.length * 2 ^ 32 := Nat.mul_comm _ _
  have h1 := hlt _ hv.digits
  unfold Digit32Cell.words at h1
  rw [LimbMemory.readWords_length, ← Nat.pow_mul] at h1
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by have := hv.fits; omega))

theorem _root_.HermiteSVP.Bkz.W3LiveState.W3Realizes.natAbs_lt_cap_bkz {cfg : BkzConfig} {s : State} {heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (h : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (c : BkzCell) (hp : c.placed cfg) (hl : live c) :
    (cells (.bkz c)).natAbs < 2 ^ (32 * c.kind.capacity cfg) := by
  have hv := h.bkz.cellValid (.bkz c) hp hl
  dsimp only [AnyCell.pointer, AnyCell.capacity] at hv
  rw [← hv.2]
  exact natAbs_lt_of_valid hv.1

theorem fdiv_eq_of_mul_eq {a b w : Int} (hb : 0 < b) (h : a = w * b) : a.fdiv b = w := by
  rw [h, Int.mul_fdiv_cancel _ (ne_of_gt hb)]

theorem nu_placed_of_lt {r c : Nat} (hr : r < 1024) (hc : c < 1024) :
    (Cell.mk .nu (1024 * r + c)).placed := by
  change 1024 * r + c < 1048576; omega

theorem det_placed_of_le {j : Nat} (hj : j ≤ 1024) :
    (Cell.mk .determinant j).placed := by
  change j < 1025; omega

theorem wide_placed_of_lt {i : Nat} (hi : i < 4) :
    (Cell.mk .wide i).placed := by
  change i < 4; omega

theorem w3DualNu_placed {cfg : BkzConfig} {a b : Nat}
    (ha : a < dualNuDim cfg) (hb : b < dualNuDim cfg) :
    (W3Cell.mk .w3DualNu (a * dualNuDim cfg + b)).placed cfg := by
  change a * dualNuDim cfg + b < dualNuDim cfg * dualNuDim cfg
  have h1 : a * dualNuDim cfg + b < (a + 1) * dualNuDim cfg := by rw [Nat.add_mul, Nat.one_mul]; omega
  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ ha)

theorem w3DualNu_idx_inj {D a₁ b₁ a₂ b₂ : Nat} (hb₁ : b₁ < D) (hb₂ : b₂ < D)
    (h : a₁ * D + b₁ = a₂ * D + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hD : 0 < D := by omega
  have hdiv : (a₁ * D + b₁) / D = (a₂ * D + b₂) / D := congrArg (· / D) h
  rw [Nat.mul_comm a₁ D, Nat.mul_comm a₂ D, Nat.mul_add_div hD, Nat.mul_add_div hD,
      Nat.div_eq_of_lt hb₁, Nat.div_eq_of_lt hb₂, Nat.add_zero, Nat.add_zero] at hdiv
  rw [hdiv] at h
  exact ⟨hdiv, by omega⟩

theorem nu_idx_inj {r₁ c₁ r₂ c₂ : Nat} (hc₁ : c₁ < 1024) (hc₂ : c₂ < 1024)
    (h : 1024 * r₁ + c₁ = 1024 * r₂ + c₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  omega

/-- Pure cell-map transformation for `blk37_leafDualToggle` on `[pos, stop)`:
swaps `nu[pos+r, pos+u] ↔ w3DualNu[(s-1-u)*D + (s-1-r)]` for `0 ≤ u < r < s`
and reverses `det[pos+j] ↔ det[stop-j]` for `0 ≤ j ≤ s`. -/
def toggleBaseCells (cfg : BkzConfig) (pos stop : Nat)
    (cells : AnyCell → Int) (w3Cells : W3Cell → Int) : AnyCell → Int :=
  fun ac =>
    match ac with
    | .base ⟨.determinant, idx⟩ =>
        if pos ≤ idx ∧ idx ≤ stop then cells (.base ⟨.determinant, stop - (idx - pos)⟩)
        else cells (.base ⟨.determinant, idx⟩)
    | .base ⟨.nu, idx⟩ =>
        let r := idx / 1024
        let u := idx % 1024
        if pos ≤ u ∧ u < r ∧ r < stop then
          w3Cells ⟨.w3DualNu, (stop - 1 - u) * dualNuDim cfg + (stop - 1 - r)⟩
        else cells (.base ⟨.nu, idx⟩)
    | _ => cells ac

def toggleW3Cells (cfg : BkzConfig) (pos stop : Nat)
    (cells : AnyCell → Int) (w3Cells : W3Cell → Int) : W3Cell → Int :=
  fun wc =>
    match wc with
    | ⟨.w3DualNu, idx⟩ =>
        let D := dualNuDim cfg
        if hD : 0 < D then
          let a := idx / D
          let b := idx % D
          if b < a ∧ a < stop - pos then
            cells (.base ⟨.nu, 1024 * (stop - 1 - b) + (stop - 1 - a)⟩)
          else w3Cells ⟨.w3DualNu, idx⟩
        else w3Cells ⟨.w3DualNu, idx⟩
    | _ => w3Cells wc

theorem toggleBaseCells_det {cfg : BkzConfig} {pos stop : Nat} (hpos : pos ≤ stop)
    (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (j : Nat) (hj : j ≤ stop - pos) :
    toggleBaseCells cfg pos stop cells w3Cells (.base ⟨.determinant, pos + j⟩) =
      cells (.base ⟨.determinant, stop - j⟩) := by
  dsimp only [toggleBaseCells]
  rw [ite_eq_left (by omega : pos ≤ pos + j ∧ pos + j ≤ stop)]
  congr 1; congr 1; congr 1; omega

theorem toggleBaseCells_nu {cfg : BkzConfig} {pos stop : Nat} (hstop : stop ≤ 1024)
    (cells : AnyCell → Int) (w3Cells : W3Cell → Int)
    {r u : Nat} (hur : u < r) (hrs : r < stop - pos) :
    toggleBaseCells cfg pos stop cells w3Cells (.base ⟨.nu, 1024 * (pos + r) + (pos + u)⟩) =
      w3Cells ⟨.w3DualNu, (stop - pos - 1 - u) * dualNuDim cfg + (stop - pos - 1 - r)⟩ := by
  dsimp only [toggleBaseCells]
  have hpu : pos + u < 1024 := by omega
  have hdiv : (1024 * (pos + r) + (pos + u)) / 1024 = pos + r := by
    rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hpu, Nat.add_zero]
  have hmod : (1024 * (pos + r) + (pos + u)) % 1024 = pos + u := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hpu]
  simp only [hdiv, hmod, ite_eq_left (by omega : pos ≤ pos + u ∧ pos + u < pos + r ∧ pos + r < stop)]
  congr 1; congr 1
  have h1 : stop - 1 - (pos + u) = stop - pos - 1 - u := by omega
  have h2 : stop - 1 - (pos + r) = stop - pos - 1 - r := by omega
  rw [h1, h2]

theorem toggleW3Cells_dualNu {cfg : BkzConfig} {pos stop : Nat}
    (hsD : stop - pos ≤ dualNuDim cfg)
    (cells : AnyCell → Int) (w3Cells : W3Cell → Int)
    {a b : Nat} (hba : b < a) (has : a < stop - pos) :
    toggleW3Cells cfg pos stop cells w3Cells ⟨.w3DualNu, a * dualNuDim cfg + b⟩ =
      cells (.base ⟨.nu, 1024 * (stop - 1 - b) + (stop - 1 - a)⟩) := by
  dsimp only [toggleW3Cells]
  have hD : 0 < dualNuDim cfg := by omega
  have hbD : b < dualNuDim cfg := by omega
  have hdiv : (a * dualNuDim cfg + b) / dualNuDim cfg = a := by
    rw [Nat.mul_comm a (dualNuDim cfg), Nat.mul_add_div hD, Nat.div_eq_of_lt hbD, Nat.add_zero]
  have hmod : (a * dualNuDim cfg + b) % dualNuDim cfg = b := by
    rw [Nat.mul_comm a (dualNuDim cfg), Nat.mul_add_mod, Nat.mod_eq_of_lt hbD]
  simp only [dite_eq_left hD, hdiv, hmod, ite_eq_left (by omega : b < a ∧ a < stop - pos)]

theorem toggle_involution_base {cfg : BkzConfig} {pos stop : Nat}
    (hpos : pos ≤ stop) (hstop : stop ≤ 1024) (hsD : stop - pos ≤ dualNuDim cfg)
    (cells : AnyCell → Int) (w3Cells : W3Cell → Int) :
    ∀ ac : AnyCell, ac ≠ .base ⟨.wide, 0⟩ →
      toggleBaseCells cfg pos stop
        (toggleBaseCells cfg pos stop cells w3Cells)
        (toggleW3Cells cfg pos stop cells w3Cells) ac = cells ac := by
  intro ac _
  cases ac with
  | bkz c => rfl
  | base c =>
    rcases c with ⟨kind, idx⟩
    cases kind with
    | determinant =>
      dsimp only [toggleBaseCells]
      by_cases h : pos ≤ idx ∧ idx ≤ stop
      · rw [ite_eq_left h, ite_eq_left (by omega : pos ≤ stop - (idx - pos) ∧ stop - (idx - pos) ≤ stop)]
        congr 1; congr 1; congr 1; omega
      · rw [ite_eq_right h, ite_eq_right h]
    | nu =>
      dsimp only [toggleBaseCells]
      by_cases h : pos ≤ idx % 1024 ∧ idx % 1024 < idx / 1024 ∧ idx / 1024 < stop
      · rw [ite_eq_left h]
        have ha : stop - 1 - idx % 1024 < stop - pos := by omega
        have hb : stop - 1 - idx / 1024 < stop - 1 - idx % 1024 := by omega
        rw [toggleW3Cells_dualNu hsD cells w3Cells hb ha]
        congr 1; congr 1; congr 1
        have h1 : stop - 1 - (stop - 1 - idx / 1024) = idx / 1024 := by omega
        have h2 : stop - 1 - (stop - 1 - idx % 1024) = idx % 1024 := by omega
        rw [h1, h2]
        exact Nat.div_add_mod idx 1024
      · rw [ite_eq_right h, ite_eq_right h]
    | _ => rfl

/-- Forward toggle corollary: `HasNativeBase` + `w3DualNu = dualNuInt` produces `HasBlockMem (dualModel)`. -/
theorem toggle_to_dualModel {cfg : BkzConfig} {k pos stop : Nat}
    {sState : Hex.Internal.LLLState k k}
    (hpos : pos ≤ stop) (hstop : stop ≤ k) (hk : k ≤ 1024)
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    (hnat : HasNativeBase cells sState)
    (hw3 : ∀ (a b : Nat) (hba : b < a) (has : a < stop - pos),
      w3Cells ⟨.w3DualNu, a * dualNuDim cfg + b⟩ =
        dualNuInt sState.b ⟨pos + a, by omega⟩ (a - b) (by dsimp; omega)) :
    HasBlockMem (toggleBaseCells cfg pos stop cells w3Cells) pos stop
      (dualModel sState pos stop hpos hstop) where
  det_eq := fun j => by
    rw [toggleBaseCells_det hpos cells w3Cells j.val (by omega)]
    exact hnat.det_eq (stop - j.val) (by omega)
  nu_eq := fun r u hlt => by
    rw [toggleBaseCells_nu (by omega) cells w3Cells hlt r.isLt]
    rw [hw3 (stop - pos - 1 - u.val) (stop - pos - 1 - r.val) (by omega) (by omega)]
    dsimp only [dualModel]
    rw [dite_eq_left hlt]
    have hi : (⟨pos + (stop - pos - 1 - u.val), by omega⟩ : Fin k) = ⟨stop - 1 - u.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hd : (stop - pos - 1 - u.val) - (stop - pos - 1 - r.val) = r.val - u.val := by omega
    have haux : ∀ (i₁ i₂ : Fin k) (d₁ d₂ : Nat) (h1 : d₁ ≤ i₁.val) (h2 : d₂ ≤ i₂.val),
        i₁ = i₂ → d₁ = d₂ → dualNuInt sState.b i₁ d₁ h1 = dualNuInt sState.b i₂ d₂ h2 := by
      rintro i _ d _ _ _ rfl rfl; rfl
    exact haux _ _ _ _ _ _ hi hd
  const_one := hnat.2

/-- Backward toggle corollary: toggling any `cells'` agreeing with `toggleBaseCells` on non-wide cells
(after `blk03..blk14` ran on `dualModel`!) restores `HasNativeBase` identically! -/
theorem toggle_restores_nativeBase {cfg : BkzConfig} {k pos stop : Nat}
    {sState : Hex.Internal.LLLState k k}
    (hpos : pos ≤ stop) (hstop : stop ≤ k) (hk : k ≤ 1024) (hsD : stop - pos ≤ dualNuDim cfg)
    {cells0 cells1 : AnyCell → Int} {w3Cells0 : W3Cell → Int}
    (hnat0 : HasNativeBase cells0 sState)
    (hbnw : BaseNonWideEq (toggleBaseCells cfg pos stop cells0 w3Cells0) cells1) :
    HasNativeBase (toggleBaseCells cfg pos stop cells1 (toggleW3Cells cfg pos stop cells0 w3Cells0)) sState := by
  have hEq : BaseNonWideEq cells0
      (toggleBaseCells cfg pos stop cells1 (toggleW3Cells cfg pos stop cells0 w3Cells0)) := by
    intro c hnw
    have hinv := toggle_involution_base (cfg := cfg) hpos (by omega) hsD cells0 w3Cells0 (.base c) (by
      intro h; cases h; exact hnw rfl)
    rw [← hinv]
    rcases c with ⟨kind, idx⟩
    cases kind with
    | determinant =>
      change (if pos ≤ idx ∧ idx ≤ stop then cells1 (.base ⟨.determinant, stop - (idx - pos)⟩)
              else cells1 (.base ⟨.determinant, idx⟩)) =
             (if pos ≤ idx ∧ idx ≤ stop then toggleBaseCells cfg pos stop cells0 w3Cells0 (.base ⟨.determinant, stop - (idx - pos)⟩)
              else toggleBaseCells cfg pos stop cells0 w3Cells0 (.base ⟨.determinant, idx⟩))
      split_ifs
      · exact hbnw ⟨.determinant, stop - (idx - pos)⟩ (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
      · exact hbnw ⟨.determinant, idx⟩ (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
    | nu =>
      change (if pos ≤ idx % 1024 ∧ idx % 1024 < idx / 1024 ∧ idx / 1024 < stop then
                toggleW3Cells cfg pos stop cells0 w3Cells0 ⟨.w3DualNu, (stop - 1 - idx % 1024) * dualNuDim cfg + (stop - 1 - idx / 1024)⟩
              else cells1 (.base ⟨.nu, idx⟩)) =
             (if pos ≤ idx % 1024 ∧ idx % 1024 < idx / 1024 ∧ idx / 1024 < stop then
                toggleW3Cells cfg pos stop cells0 w3Cells0 ⟨.w3DualNu, (stop - 1 - idx % 1024) * dualNuDim cfg + (stop - 1 - idx / 1024)⟩
              else toggleBaseCells cfg pos stop cells0 w3Cells0 (.base ⟨.nu, idx⟩))
      split_ifs
      · rfl
      · exact hbnw ⟨.nu, idx⟩ (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
    | wide => exact absurd rfl hnw
    | basis => exact hbnw ⟨.basis, idx⟩ (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
    | gram => exact hbnw ⟨.gram, idx⟩ (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
    | activeBasis => exact hbnw ⟨.activeBasis, idx⟩ (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
    | activeNu => exact hbnw ⟨.activeNu, idx⟩ (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
    | quotient => exact hbnw ⟨.quotient, idx⟩ (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
    | saved => exact hbnw ⟨.saved, idx⟩ (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
    | constant => exact hbnw ⟨.constant, idx⟩ (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
  exact hnat0.of_nonWideEq hEq

/-! ## Section 2: `blk37_leafDualToggle_at` (`LEAF_DUAL_TOGGLE = 6297..6523`) -/

def blk37CyclesBound (s L : Nat) : Nat :=
  s * s * (18 * L + 220) + s * (18 * L + 220) + 120

/-- Bundled instruction slices of `blk37_leafDualToggle` (peeled once in O(1) via `seq_cons_eq`). -/
private structure Blk37Slices (cfg : BkzConfig) : Prop where
  q0  : CodeSlice (bkzImage cfg) 6297 [.SD .x29 .x1 488, .ADDI .x21 .x0 1, .SD .x29 .x21 440,
          .LD .x21 .x29 440, .LD .x22 .x29 408, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6303 IDX_W3_TOG_R_EXIT),
          .SD .x29 .x0 432, .LD .x21 .x29 432, .LD .x22 .x29 440, .BLTU .x21 .x22 8,
          .JAL .x0 (jalOff 6308 IDX_W3_TOG_U_EXIT), .LD .x21 .x29 392, .LD .x22 .x29 440,
          .ADD .x22 .x21 .x22, .LD .x23 .x29 432, .ADD .x23 .x21 .x23]
  q1  : CodeSlice (bkzImage cfg) 6314 (matrixIdx .x24 .x22 .x23)
  q2  : CodeSlice (bkzImage cfg) 6316 [.SD .x29 .x24 464]
  q3  : CodeSlice (bkzImage cfg) 6317 (loadCellPtrReg .x18 .x24 Kind.nu.base Kind.nu.stride)
  q4  : CodeSlice (bkzImage cfg) 6332 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0)
  q5  : CodeSlice (bkzImage cfg) 6340 [.JAL .x1 (jalOff 6340 LEAF_COPY), .LD .x21 .x29 408,
          .ADDI .x21 .x21 (-1), .LD .x22 .x29 432, .SUB .x22 .x21 .x22, .LD .x23 .x29 440, .SUB .x23 .x21 .x23]
  q6  : CodeSlice (bkzImage cfg) 6347 (loadConst5 .x31 (dualNuDim cfg))
  q7  : CodeSlice (bkzImage cfg) 6352 [.MUL .x31 .x22 .x31, .ADD .x24 .x31 .x23, .SD .x29 .x24 472]
  q8  : CodeSlice (bkzImage cfg) 6355 (loadCellPtrReg .x18 .x24 (W3CellKind.w3DualNu.base cfg) (W3CellKind.w3DualNu.stride cfg))
  q9  : CodeSlice (bkzImage cfg) 6370 [.LD .x24 .x29 464]
  q10 : CodeSlice (bkzImage cfg) 6371 (loadCellPtrReg .x20 .x24 Kind.nu.base Kind.nu.stride)
  q11 : CodeSlice (bkzImage cfg) 6386 [.JAL .x1 (jalOff 6386 LEAF_COPY)]
  q12 : CodeSlice (bkzImage cfg) 6387 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0)
  q13 : CodeSlice (bkzImage cfg) 6395 [.LD .x24 .x29 472]
  q14 : CodeSlice (bkzImage cfg) 6396 (loadCellPtrReg .x20 .x24 (W3CellKind.w3DualNu.base cfg) (W3CellKind.w3DualNu.stride cfg))
  q15 : CodeSlice (bkzImage cfg) 6411 [.JAL .x1 (jalOff 6411 LEAF_COPY), .LD .x21 .x29 432,
          .ADDI .x21 .x21 1, .SD .x29 .x21 432, .JAL .x0 (jalOff 6415 IDX_W3_TOG_U_HEAD),
          .LD .x21 .x29 440, .ADDI .x21 .x21 1, .SD .x29 .x21 440, .JAL .x0 (jalOff 6419 IDX_W3_TOG_R_HEAD),
          .LD .x21 .x29 408, .ADDI .x21 .x21 1, .SRLI .x21 .x21 1#6, .SD .x29 .x21 456, .SD .x29 .x0 432,
          .LD .x21 .x29 432, .LD .x22 .x29 456, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6428 IDX_W3_TOG_D_EXIT),
          .LD .x21 .x29 392, .LD .x22 .x29 432, .ADD .x21 .x21 .x22, .SD .x29 .x21 464,
          .LD .x23 .x29 400, .SUB .x23 .x23 .x22, .SD .x29 .x23 472]
  q16 : CodeSlice (bkzImage cfg) 6436 (loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride)
  q17 : CodeSlice (bkzImage cfg) 6451 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0)
  q18 : CodeSlice (bkzImage cfg) 6459 [.JAL .x1 (jalOff 6459 LEAF_COPY), .LD .x23 .x29 472]
  q19 : CodeSlice (bkzImage cfg) 6461 (loadCellPtrReg .x18 .x23 Kind.determinant.base Kind.determinant.stride)
  q20 : CodeSlice (bkzImage cfg) 6476 [.LD .x21 .x29 464]
  q21 : CodeSlice (bkzImage cfg) 6477 (loadCellPtrReg .x20 .x21 Kind.determinant.base Kind.determinant.stride)
  q22 : CodeSlice (bkzImage cfg) 6492 [.JAL .x1 (jalOff 6492 LEAF_COPY)]
  q23 : CodeSlice (bkzImage cfg) 6493 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0)
  q24 : CodeSlice (bkzImage cfg) 6501 [.LD .x23 .x29 472]
  q25 : CodeSlice (bkzImage cfg) 6502 (loadCellPtrReg .x20 .x23 Kind.determinant.base Kind.determinant.stride)
  q26 : CodeSlice (bkzImage cfg) 6517 [.JAL .x1 (jalOff 6517 LEAF_COPY), .LD .x21 .x29 432,
          .ADDI .x21 .x21 1, .SD .x29 .x21 432, .JAL .x0 (jalOff 6521 IDX_W3_TOG_D_HEAD),
          .LD .x1 .x29 488, .JALR .x0 .x1 0]

private theorem blk37Slices (cfg : BkzConfig) (hw3 : cfg.w3Mode = true) : Blk37Slices cfg := by
  have hb := (w3BlockSlices cfg hw3).b37
  unfold blk37_leafDualToggle at hb
  have ⟨q0, hb⟩ := hb.seq_cons_eq (next := 6314) (by unfold LEAF_DUAL_TOGGLE; rfl)
  have ⟨q1, hb⟩ := hb.seq_cons_eq (next := 6316) (by simp [matrixIdx])
  have ⟨q2, hb⟩ := hb.seq_cons_eq (next := 6317) (by simp)
  have ⟨q3, hb⟩ := hb.seq_cons_eq (next := 6332) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨q4, hb⟩ := hb.seq_cons_eq (next := 6340) (by simp [loadCellPtrConst, loadConst7, seq])
  have ⟨q5, hb⟩ := hb.seq_cons_eq (next := 6347) (by simp)
  have ⟨q6, hb⟩ := hb.seq_cons_eq (next := 6352) (by simp [loadConst5])
  have ⟨q7, hb⟩ := hb.seq_cons_eq (next := 6355) (by simp)
  have ⟨q8, hb⟩ := hb.seq_cons_eq (next := 6370) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨q9, hb⟩ := hb.seq_cons_eq (next := 6371) (by simp)
  have ⟨q10, hb⟩ := hb.seq_cons_eq (next := 6386) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨q11, hb⟩ := hb.seq_cons_eq (next := 6387) (by simp)
  have ⟨q12, hb⟩ := hb.seq_cons_eq (next := 6395) (by simp [loadCellPtrConst, loadConst7, seq])
  have ⟨q13, hb⟩ := hb.seq_cons_eq (next := 6396) (by simp)
  have ⟨q14, hb⟩ := hb.seq_cons_eq (next := 6411) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨q15, hb⟩ := hb.seq_cons_eq (next := 6436) (by simp)
  have ⟨q16, hb⟩ := hb.seq_cons_eq (next := 6451) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨q17, hb⟩ := hb.seq_cons_eq (next := 6459) (by simp [loadCellPtrConst, loadConst7, seq])
  have ⟨q18, hb⟩ := hb.seq_cons_eq (next := 6461) (by simp)
  have ⟨q19, hb⟩ := hb.seq_cons_eq (next := 6476) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨q20, hb⟩ := hb.seq_cons_eq (next := 6477) (by simp)
  have ⟨q21, hb⟩ := hb.seq_cons_eq (next := 6492) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨q22, hb⟩ := hb.seq_cons_eq (next := 6493) (by simp)
  have ⟨q23, hb⟩ := hb.seq_cons_eq (next := 6501) (by simp [loadCellPtrConst, loadConst7, seq])
  have ⟨q24, hb⟩ := hb.seq_cons_eq (next := 6502) (by simp)
  have ⟨q25, hb⟩ := hb.seq_cons_eq (next := 6517) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨q26, _⟩ := hb.seq_cons_eq (next := 6524) (by simp)
  exact ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14,
         q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26⟩

/-- Single iteration (`u < r`) of the inner `nu ↔ w3DualNu` swap loop in `blk37_leafDualToggle`. -/
private theorem blk37_nu_swap_step {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap L pos stop r u : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hLpos : 0 < L) (hLLe : L ≤ detLimbBound cfg)
    (hstop : stop ≤ 1024) (hsD : stop - pos ≤ dualNuDim cfg)
    (hur : u < r) (hrs : r < stop - pos)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (hLiveDual : w3Live ⟨.w3DualNu, (stop - pos - 1 - u) * dualNuDim cfg + (stop - pos - 1 - r)⟩)
    (hNuBound : (cells (.base ⟨.nu, 1024 * (pos + r) + (pos + u)⟩)).natAbs < 2 ^ (32 * L))
    (hDualBound : (w3Cells ⟨.w3DualNu, (stop - pos - 1 - u) * dualNuDim cfg + (stop - pos - 1 - r)⟩).natAbs < 2 ^ (32 * L))
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_TOG_U_HEAD)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hR : s0.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r)
    (hU : s0.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    let nuC : Cell := ⟨.nu, 1024 * (pos + r) + (pos + u)⟩
    let dC : W3Cell := ⟨.w3DualNu, (stop - pos - 1 - u) * dualNuDim cfg + (stop - pos - 1 - r)⟩
    ∃ t bs bc cells',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ 18 * L + 180 ∧ bc ≤ 18 * L + 180 ∧
      t.pc = pcAt IDX_W3_TOG_U_HEAD ∧
      W3Realizes cfg t heap live w3Live cells' (updateMap w3Cells dC (cells (.base nuC))) words w3Words ∧
      cells' (.base nuC) = w3Cells dC ∧
      (∀ ac : AnyCell, ac ≠ .base nuC → ac ≠ .base ⟨.wide, 0⟩ → cells' ac = cells ac) ∧
      t.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 (u + 1) ∧
      (∀ slot < 64, slot ≠ SLOT_U → slot ≠ SLOT_TMP0 → slot ≠ SLOT_TMP1 →
        t.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s0.getReg .x30 := by
  intro nuC dC
  let sl := blk37Slices cfg hw3
  let s := stop - pos
  have hL_nu : L ≤ Kind.nu.capacity := hLLe.trans (detLimbBound_le_35137 hcfg.2.1)
  have hL_w3 : L ≤ W3CellKind.w3DualNu.capacity cfg := by
    have h1 := detLimbBound_le_35137 hcfg.2.1
    change L ≤ cfg.capC; unfold BkzConfig.capC BkzConfig.detLimbs; unfold detLimbBound at hLLe h1; omega
  have hL_wide : L ≤ Kind.wide.capacity := by
    have h1 := detLimbBound_le_35137 hcfg.2.1; change L ≤ 18022400; omega
  have hNuP : nuC.placed := nu_placed_of_lt (by omega) (by omega)
  have hdP : dC.placed cfg := w3DualNu_placed (by omega) (by omega)
  have hw0P : (Cell.mk .wide 0).placed := wide_placed_of_lt (by decide)
  -- `6305..6308`: loop head `u < r` falls through to `6309`
  obtain ⟨s1, hc1, hpc1, hm1, hr1_21, hr1⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x21 (by decide) (by unfold SLOT_U; decide)
    (codeSlice_at_eq sl.q0 8 (by decide) rfl) s0 hpc0 h29 acc.toBkz
  obtain ⟨s2, hc2, hpc2, hm2, hr2_22, hr2⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x22 (by decide) (by unfold SLOT_R; decide)
    (codeSlice_at_eq sl.q0 9 (by decide) rfl) s1 hpc1 ((hr1 .x29 (by decide)).trans h29) acc.toBkz
  obtain ⟨s3, bs3, hc3, hbs3, hpc3, hm3, hr3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_TOG_U_EXIT; omega)
    .x21 .x22 (codeSlice_at_eq sl.q0 10 (by decide) rfl) (codeSlice_at_eq sl.q0 11 (by decide) rfl) s2 hpc2
  have hlt_ur : (s2.getReg .x21).toNat < (s2.getReg .x22).toNat := by
    rw [hr2 .x21 (by decide), hr1_21, hU, hr2_22, getMem_of_mem_eq hm1 _, hR]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact hur
  rw [ite_eq_left hlt_ur] at hpc3
  have hm03 : s3.mem = s0.mem := hm3.trans (hm2.trans hm1)
  have h29_3 : s3.getReg .x29 = BitVec.ofNat 64 heap :=
    (hr3 .x29).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29))
  have h30_3 : s3.getReg .x30 = s0.getReg .x30 :=
    (hr3 .x30).trans ((hr2 .x30 (by decide)).trans (hr1 .x30 (by decide)))
  -- `6309..6316`: compute `nuIdx = 1024*(pos+r)+(pos+u)` and store in `SLOT_TMP0`
  obtain ⟨s4, hc4, hpc4, hm4, hr4_21, hr4⟩ := ex_load_slot (slot := SLOT_POS) (by omega) .x21 (by decide) (by unfold SLOT_POS; decide)
    (codeSlice_at_eq sl.q0 12 (by decide) rfl) s3 hpc3 h29_3 acc.toBkz
  obtain ⟨s5, hc5, hpc5, hm5, hr5_22, hr5⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x22 (by decide) (by unfold SLOT_R; decide)
    (codeSlice_at_eq sl.q0 13 (by decide) rfl) s4 hpc4 ((hr4 .x29 (by decide)).trans h29_3) acc.toBkz
  obtain ⟨s6, hc6, hpc6, hm6, hr6_22, hr6⟩ := ex_add (by omega) .x22 .x21 .x22 (by decide)
    (codeSlice_at_eq sl.q0 14 (by decide) rfl) s5 hpc5
  have h6_22 : s6.getReg .x22 = BitVec.ofNat 64 (pos + r) := by
    rw [hr6_22, hr5 .x21 (by decide), hr4_21, getMem_of_mem_eq hm03 _, hPos,
        hr5_22, getMem_of_mem_eq (hm4.trans hm03) _, hR, ← BitVec.ofNat_add]
  obtain ⟨s7, hc7, hpc7, hm7, hr7_23, hr7⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x23 (by decide) (by unfold SLOT_U; decide)
    (codeSlice_at_eq sl.q0 15 (by decide) rfl) s6 hpc6
    ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans h29_3))) acc.toBkz
  obtain ⟨s8, hc8, hpc8, hm8, hr8_23, hr8⟩ := ex_add (by omega) .x23 .x21 .x23 (by decide)
    (codeSlice_at_eq sl.q0 16 (by decide) rfl) s7 hpc7
  have h8_23 : s8.getReg .x23 = BitVec.ofNat 64 (pos + u) := by
    rw [hr8_23, hr7 .x21 (by decide), hr6 .x21 (by decide), hr5 .x21 (by decide), hr4_21, getMem_of_mem_eq hm03 _, hPos,
        hr7_23, getMem_of_mem_eq (hm6.trans (hm5.trans (hm4.trans hm03))) _, hU, ← BitVec.ofNat_add]
  have h8_22 : s8.getReg .x22 = BitVec.ofNat 64 (pos + r) :=
    (hr8 .x22 (by decide)).trans ((hr7 .x22 (by decide)).trans h6_22)
  obtain ⟨s9, hc9, hpc9, hm9, hr9_24, hr9⟩ := ex_matrixIdx (by omega) .x24 .x22 .x23 (by decide) (by decide)
    (by omega) sl.q1 s8 hpc8 h8_22 h8_23
  have hm09 : s9.mem = s0.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans hm03)))))
  have h29_9 : s9.getReg .x29 = BitVec.ofNat 64 heap :=
    (hr9 .x29 (by decide)).trans ((hr8 .x29 (by decide)).trans ((hr7 .x29 (by decide)).trans
      ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans h29_3)))))
  have h30_9 : s9.getReg .x30 = s0.getReg .x30 :=
    (hr9 .x30 (by decide)).trans ((hr8 .x30 (by decide)).trans ((hr7 .x30 (by decide)).trans
      ((hr6 .x30 (by decide)).trans ((hr5 .x30 (by decide)).trans ((hr4 .x30 (by decide)).trans h30_3)))))
  obtain ⟨s10, hc10, hpc10, hreal10, hTmp0_10, hsl10, hr10⟩ := ex_w3_store_slot (slot := SLOT_TMP0) (by omega) .x24
    (by unfold SLOT_TMP0; decide) (codeSlice_at_eq sl.q2 0 (by decide) rfl)
    s9 hpc9 h29_9 (hreal0.of_mem_eq hm09) acc
  -- `6317..6340`: copy `nuC → wide[0]`
  obtain ⟨s11, hc11, hpc11, hm11, hr11_18, hr11⟩ := ex_loadCellPtrReg (by omega) .x18 .x24
    (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.nu.base Kind.nu.stride (by decide) (by decide) sl.q3 s10 hpc10
    ((hr10 .x29).trans h29_9) ((hr10 .x24).trans hr9_24)
  obtain ⟨s12, hc12, hpc12, hm12, hr12_20, hr12⟩ := ex_loadCellPtrConst (by omega) .x20
    (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (by decide) sl.q4 s11 hpc11
    ((hr11 .x29 (by decide) (by decide)).trans ((hr10 .x29).trans h29_9))
  have hm10_12 : s12.mem = s10.mem := hm12.trans hm11
  have hreal12 := hreal10.of_mem_eq hm10_12
  have hlen_nu : Digit32Cell.usedLength s12 (nuC.pointer heap) ≤ L :=
    hreal12.usedLength_le_base nuC hNuP hLpos hNuBound
  obtain ⟨s13, hres13, _⟩ := w3_call_copy (by omega) (codeSlice_at_eq sl.q5 0 (by decide) rfl)
    s12 hpc12 hreal12 acc (.bkz (.base nuC)) (.bkz (.base ⟨.wide, 0⟩))
    hNuP trivial hw0P (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
    ((hr12 .x18 (by decide)).trans hr11_18) hr12_20 _ rfl (hlen_nu.trans hL_wide)
  have h29_13 : s13.getReg .x29 = BitVec.ofNat 64 heap :=
    (hres13.registers .x29 (Or.inl rfl)).trans
      ((hr12 .x29 (by decide)).trans ((hr11 .x29 (by decide) (by decide)).trans ((hr10 .x29).trans h29_9)))
  have h30_13 : s13.getReg .x30 = s0.getReg .x30 :=
    (hres13.registers .x30 (Or.inr rfl)).trans
      ((hr12 .x30 (by decide)).trans ((hr11 .x30 (by decide) (by decide)).trans ((hr10 .x30).trans h30_9)))
  have hsl_0_13 : ∀ slot < 64, slot ≠ SLOT_TMP0 → s13.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot) := by
    intro slot hs hne
    exact (hres13.controls slot hs).trans ((getMem_of_mem_eq hm10_12 _).trans ((hsl10 slot hs hne).trans (getMem_of_mem_eq hm09 _)))
  have hTmp0_13 : s13.getMem (slotAddress heap SLOT_TMP0) = BitVec.ofNat 64 (1024 * (pos + r) + (pos + u)) :=
    (hres13.controls SLOT_TMP0 (by unfold SLOT_TMP0; decide)).trans ((getMem_of_mem_eq hm10_12 _).trans (hTmp0_10.trans hr9_24))
  -- `6341..6354`: compute `dIdx = (s - 1 - u)*D + (s - 1 - r)`, store in `SLOT_TMP1`
  obtain ⟨s14, hc14, hpc14, hm14, hr14_21, hr14⟩ := ex_load_slot (slot := SLOT_S) (by omega) .x21 (by decide) (by unfold SLOT_S; decide)
    (codeSlice_at_eq sl.q5 1 (by decide) rfl) s13 hres13.pc h29_13 acc.toBkz
  obtain ⟨s15, hc15, hpc15, hm15, hr15_21, hr15⟩ := ex_addi (by omega) .x21 .x21 (by decide) (-1)
    (codeSlice_at_eq sl.q5 2 (by decide) rfl) s14 hpc14
  have h15_21 : s15.getReg .x21 = BitVec.ofNat 64 (s - 1) := by
    rw [hr15_21, hr14_21, hsl_0_13 SLOT_S (by unfold SLOT_S; decide) (by decide), hS]
    exact bv_sub_one (by omega) (by omega)
  obtain ⟨s16, hc16, hpc16, hm16, hr16_22, hr16⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x22 (by decide) (by unfold SLOT_U; decide)
    (codeSlice_at_eq sl.q5 3 (by decide) rfl) s15 hpc15
    ((hr15 .x29 (by decide)).trans ((hr14 .x29 (by decide)).trans h29_13)) acc.toBkz
  obtain ⟨s17, hc17, hpc17, hm17, hr17_22, hr17⟩ := ex_sub (by omega) .x22 .x21 .x22 (by decide)
    (codeSlice_at_eq sl.q5 4 (by decide) rfl) s16 hpc16
  have h17_22 : s17.getReg .x22 = BitVec.ofNat 64 (s - 1 - u) := by
    rw [hr17_22, hr16 .x21 (by decide), h15_21, hr16_22, getMem_of_mem_eq (hm15.trans hm14) _,
        hsl_0_13 SLOT_U (by unfold SLOT_U; decide) (by decide), hU]
    exact bv_sub_nat (by omega) (by omega)
  obtain ⟨s18, hc18, hpc18, hm18, hr18_23, hr18⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x23 (by decide) (by unfold SLOT_R; decide)
    (codeSlice_at_eq sl.q5 5 (by decide) rfl) s17 hpc17
    ((hr17 .x29 (by decide)).trans ((hr16 .x29 (by decide)).trans ((hr15 .x29 (by decide)).trans ((hr14 .x29 (by decide)).trans h29_13)))) acc.toBkz
  obtain ⟨s19, hc19, hpc19, hm19, hr19_23, hr19⟩ := ex_sub (by omega) .x23 .x21 .x23 (by decide)
    (codeSlice_at_eq sl.q5 6 (by decide) rfl) s18 hpc18
  have h19_23 : s19.getReg .x23 = BitVec.ofNat 64 (s - 1 - r) := by
    rw [hr19_23, hr18 .x21 (by decide), hr17 .x21 (by decide), hr16 .x21 (by decide), h15_21,
        hr18_23, getMem_of_mem_eq (hm17.trans (hm16.trans (hm15.trans hm14))) _,
        hsl_0_13 SLOT_R (by unfold SLOT_R; decide) (by decide), hR]
    exact bv_sub_nat (by omega) (by omega)
  have h19_22 : s19.getReg .x22 = BitVec.ofNat 64 (s - 1 - u) :=
    (hr19 .x22 (by decide)).trans ((hr18 .x22 (by decide)).trans h17_22)
  have hd96 : dualNuDim cfg ≤ 96 := Nat.min_le_right _ _
  obtain ⟨s20, hc20, hpc20, hm20, hr20_31, hr20⟩ := ex_loadConst5 (by omega) .x31 (by decide) (dualNuDim cfg) (by omega) sl.q6 s19 hpc19
  obtain ⟨s21, hc21, hpc21, hm21, hr21_31, hr21⟩ := ex_mul (by omega) .x31 .x22 .x31 (by decide)
    (codeSlice_at_eq sl.q7 0 (by decide) rfl) s20 hpc20
  obtain ⟨s22, hc22, hpc22, hm22, hr22_24, hr22⟩ := ex_add (by omega) .x24 .x31 .x23 (by decide)
    (codeSlice_at_eq sl.q7 1 (by decide) rfl) s21 hpc21
  have h22_24 : s22.getReg .x24 = BitVec.ofNat 64 ((s - 1 - u) * dualNuDim cfg + (s - 1 - r)) := by
    rw [hr22_24, hr21_31, hr20 .x22 (by decide), h19_22, hr20_31, ← BitVec.ofNat_mul,
        hr21 .x23 (by decide), hr20 .x23 (by decide), h19_23, ← BitVec.ofNat_add]
  have hm13_22 : s22.mem = s13.mem :=
    hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans hm14)))))))
  have h29_22 : s22.getReg .x29 = BitVec.ofNat 64 heap :=
    (hr22 .x29 (by decide)).trans ((hr21 .x29 (by decide)).trans ((hr20 .x29 (by decide)).trans
      ((hr19 .x29 (by decide)).trans ((hr18 .x29 (by decide)).trans ((hr17 .x29 (by decide)).trans
        ((hr16 .x29 (by decide)).trans ((hr15 .x29 (by decide)).trans ((hr14 .x29 (by decide)).trans h29_13))))))))
  have h30_22 : s22.getReg .x30 = s0.getReg .x30 :=
    (hr22 .x30 (by decide)).trans ((hr21 .x30 (by decide)).trans ((hr20 .x30 (by decide)).trans
      ((hr19 .x30 (by decide)).trans ((hr18 .x30 (by decide)).trans ((hr17 .x30 (by decide)).trans
        ((hr16 .x30 (by decide)).trans ((hr15 .x30 (by decide)).trans ((hr14 .x30 (by decide)).trans h30_13))))))))
  obtain ⟨s23, hc23, hpc23, hreal23, hTmp1_23, hsl23, hr23⟩ := ex_w3_store_slot (slot := SLOT_TMP1) (by omega) .x24
    (by unfold SLOT_TMP1; decide) (codeSlice_at_eq sl.q7 2 (by decide) rfl)
    s22 hpc22 h29_22 (hres13.realizes.of_mem_eq hm13_22) acc
  -- `6355..6386`: copy `dC → nuC`
  obtain ⟨s24, hc24, hpc24, hm24, hr24_18, hr24⟩ := ex_loadCellPtrReg (by omega) .x18 .x24
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (W3CellKind.w3DualNu.base cfg) (W3CellKind.w3DualNu.stride cfg)
    (w3Region_base_lt cfg hcfg .w3DualNu) (w3CellKind_stride_lt cfg hcfg .w3DualNu)
    sl.q8 s23 hpc23 ((hr23 .x29).trans h29_22) ((hr23 .x24).trans h22_24)
  obtain ⟨s25, hc25, hpc25, hm25, hr25_24, hr25⟩ := ex_load_slot (slot := SLOT_TMP0) (by omega) .x24 (by decide) (by unfold SLOT_TMP0; decide)
    (codeSlice_at_eq sl.q9 0 (by decide) rfl) s24 hpc24
    ((hr24 .x29 (by decide) (by decide)).trans ((hr23 .x29).trans h29_22)) acc.toBkz
  have h25_24 : s25.getReg .x24 = BitVec.ofNat 64 (1024 * (pos + r) + (pos + u)) := by
    rw [hr25_24, getMem_of_mem_eq hm24 _, hsl23 SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by decide),
        getMem_of_mem_eq hm13_22 _, hTmp0_13]
  obtain ⟨s26, hc26, hpc26, hm26, hr26_20, hr26⟩ := ex_loadCellPtrReg (by omega) .x20 .x24
    (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.nu.base Kind.nu.stride (by decide) (by decide) sl.q10 s25 hpc25
    ((hr25 .x29 (by decide)).trans ((hr24 .x29 (by decide) (by decide)).trans ((hr23 .x29).trans h29_22))) h25_24
  have hm23_26 : s26.mem = s23.mem := hm26.trans (hm25.trans hm24)
  have hreal26 := hreal23.of_mem_eq hm23_26
  have hlen_d : Digit32Cell.usedLength s26 (dC.pointer cfg heap) ≤ L :=
    hreal26.usedLength_le_w3 dC hdP hLiveDual hLpos hDualBound
  obtain ⟨s27, hres27, _⟩ := w3_call_copy (by omega) (codeSlice_at_eq sl.q11 0 (by decide) rfl)
    s26 hpc26 hreal26 acc (.w3 dC) (.bkz (.base nuC))
    hdP hLiveDual hNuP (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
    ((hr26 .x18 (by decide) (by decide)).trans ((hr25 .x18 (by decide)).trans hr24_18))
    hr26_20 _ rfl (hlen_d.trans hL_nu)
  have h29_27 : s27.getReg .x29 = BitVec.ofNat 64 heap :=
    (hres27.registers .x29 (Or.inl rfl)).trans
      ((hr26 .x29 (by decide) (by decide)).trans ((hr25 .x29 (by decide)).trans
        ((hr24 .x29 (by decide) (by decide)).trans ((hr23 .x29).trans h29_22))))
  have h30_27 : s27.getReg .x30 = s0.getReg .x30 :=
    (hres27.registers .x30 (Or.inr rfl)).trans
      ((hr26 .x30 (by decide) (by decide)).trans ((hr25 .x30 (by decide)).trans
        ((hr24 .x30 (by decide) (by decide)).trans ((hr23 .x30).trans h30_22))))
  have hTmp1_27 : s27.getMem (slotAddress heap SLOT_TMP1) =
      BitVec.ofNat 64 ((s - 1 - u) * dualNuDim cfg + (s - 1 - r)) :=
    (hres27.controls SLOT_TMP1 (by unfold SLOT_TMP1; decide)).trans ((getMem_of_mem_eq hm23_26 _).trans (hTmp1_23.trans h22_24))
  -- `6387..6411`: copy `wide[0] → dC`
  obtain ⟨s28, hc28, hpc28, hm28, hr28_18, hr28⟩ := ex_loadCellPtrConst (by omega) .x18
    (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (by decide) sl.q12 s27 hres27.pc h29_27
  obtain ⟨s29, hc29, hpc29, hm29, hr29_24, hr29⟩ := ex_load_slot (slot := SLOT_TMP1) (by omega) .x24 (by decide) (by unfold SLOT_TMP1; decide)
    (codeSlice_at_eq sl.q13 0 (by decide) rfl) s28 hpc28 ((hr28 .x29 (by decide)).trans h29_27) acc.toBkz
  have h29_24 : s29.getReg .x24 = BitVec.ofNat 64 ((s - 1 - u) * dualNuDim cfg + (s - 1 - r)) := by
    rw [hr29_24, getMem_of_mem_eq hm28 _, hTmp1_27]
  obtain ⟨s30, hc30, hpc30, hm30, hr30_20, hr30⟩ := ex_loadCellPtrReg (by omega) .x20 .x24
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (W3CellKind.w3DualNu.base cfg) (W3CellKind.w3DualNu.stride cfg)
    (w3Region_base_lt cfg hcfg .w3DualNu) (w3CellKind_stride_lt cfg hcfg .w3DualNu)
    sl.q14 s29 hpc29 ((hr29 .x29 (by decide)).trans ((hr28 .x29 (by decide)).trans h29_27)) h29_24
  have hm27_30 : s30.mem = s27.mem := hm30.trans (hm29.trans hm28)
  have hreal30 := hres27.realizes.of_mem_eq hm27_30
  have hval_w0 : updateBkzCells (updateBkzCells cells (.bkz (.base ⟨.wide, 0⟩)) (w3CellVal cells w3Cells (.bkz (.base nuC))))
      (.bkz (.base nuC)) (w3CellVal (updateBkzCells cells (.bkz (.base ⟨.wide, 0⟩)) (w3CellVal cells w3Cells (.bkz (.base nuC))))
        (updateW3Cells w3Cells (.bkz (.base ⟨.wide, 0⟩)) (w3CellVal cells w3Cells (.bkz (.base nuC)))) (.w3 dC))
      (.base ⟨.wide, 0⟩) = cells (.base nuC) := by
    have hne : AnyCell.base ⟨.wide, 0⟩ ≠ AnyCell.base nuC := by intro h; dsimp [nuC] at h; cases h
    simp [updateBkzCells, updateMap, w3CellVal, hne]
  have hlen_w0 : Digit32Cell.usedLength s30 ((Cell.mk .wide 0).pointer heap) ≤ L := by
    apply hreal30.usedLength_le_base ⟨.wide, 0⟩ hw0P hLpos
    rw [hval_w0]; exact hNuBound
  obtain ⟨s31, hres31, _⟩ := w3_call_copy (by omega) (codeSlice_at_eq sl.q15 0 (by decide) rfl)
    s30 hpc30 hreal30 acc (.bkz (.base ⟨.wide, 0⟩)) (.w3 dC)
    hw0P trivial hdP (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
    ((hr30 .x18 (by decide) (by decide)).trans ((hr29 .x18 (by decide)).trans hr28_18))
    hr30_20 _ rfl (hlen_w0.trans hL_w3)
  have h29_31 : s31.getReg .x29 = BitVec.ofNat 64 heap :=
    (hres31.registers .x29 (Or.inl rfl)).trans
      ((hr30 .x29 (by decide) (by decide)).trans ((hr29 .x29 (by decide)).trans ((hr28 .x29 (by decide)).trans h29_27)))
  have h30_31 : s31.getReg .x30 = s0.getReg .x30 :=
    (hres31.registers .x30 (Or.inr rfl)).trans
      ((hr30 .x30 (by decide) (by decide)).trans ((hr29 .x30 (by decide)).trans ((hr28 .x30 (by decide)).trans h30_27)))
  have hsl_0_31 : ∀ slot < 64, slot ≠ SLOT_TMP0 → slot ≠ SLOT_TMP1 →
      s31.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot) := by
    intro slot hs h1 h2
    exact (hres31.controls slot hs).trans ((getMem_of_mem_eq hm27_30 _).trans
      ((hres27.controls slot hs).trans ((getMem_of_mem_eq hm23_26 _).trans
        ((hsl23 slot hs h2).trans ((getMem_of_mem_eq hm13_22 _).trans (hsl_0_13 slot hs h1))))))
  -- `6412..6415`: `u := u + 1; JAL x0 TOG_U_HEAD`
  obtain ⟨s32, hc32, hpc32, hm32, hr32_21, hr32⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x21 (by decide) (by unfold SLOT_U; decide)
    (codeSlice_at_eq sl.q15 1 (by decide) rfl) s31 hres31.pc h29_31 acc.toBkz
  obtain ⟨s33, hc33, hpc33, hm33, hr33_21, hr33⟩ := ex_addi (by omega) .x21 .x21 (by decide) 1
    (codeSlice_at_eq sl.q15 2 (by decide) rfl) s32 hpc32
  have h33_21 : s33.getReg .x21 = BitVec.ofNat 64 (u + 1) := by
    rw [hr33_21, hr32_21, hsl_0_31 SLOT_U (by unfold SLOT_U; decide) (by decide) (by decide), hU,
        show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  obtain ⟨s34, hc34, hpc34, hreal34, hU34, hsl34, hr34⟩ := ex_w3_store_slot (slot := SLOT_U) (by omega) .x21
    (by unfold SLOT_U; decide) (codeSlice_at_eq sl.q15 3 (by decide) rfl)
    s33 hpc33 ((hr33 .x29 (by decide)).trans ((hr32 .x29 (by decide)).trans h29_31))
    (hres31.realizes.of_mem_eq (hm33.trans hm32)) acc
  obtain ⟨s35, hc35, hpc35, hm35, hr35⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_TOG_U_HEAD; omega)
    (codeSlice_at_eq sl.q15 4 (by decide) rfl) s34 hpc34
  -- Simplify `w3Live`, `cells'`, `w3Cells'`!
  have hw3Live_eq : addLiveW3 (addLiveW3 (addLiveW3 w3Live (.bkz (.base ⟨.wide, 0⟩))) (.bkz (.base nuC))) (.w3 dC) = w3Live := by
    funext c; simp only [addLiveW3]; exact propext ⟨fun h => h.elim id (fun heq => heq ▸ hLiveDual), Or.inl⟩
  have hlive_eq : addLiveBkz (addLiveBkz (addLiveBkz live (.bkz (.base ⟨.wide, 0⟩))) (.bkz (.base nuC))) (.w3 dC) = live := rfl
  have hw3Cells_eq : updateW3Cells (updateW3Cells (updateW3Cells w3Cells (.bkz (.base ⟨.wide, 0⟩)) (w3CellVal cells w3Cells (.bkz (.base nuC))))
      (.bkz (.base nuC)) (w3CellVal (updateBkzCells cells (.bkz (.base ⟨.wide, 0⟩)) (w3CellVal cells w3Cells (.bkz (.base nuC))))
        (updateW3Cells w3Cells (.bkz (.base ⟨.wide, 0⟩)) (w3CellVal cells w3Cells (.bkz (.base nuC)))) (.w3 dC)))
      (.w3 dC) (w3CellVal
        (updateBkzCells (updateBkzCells cells (.bkz (.base ⟨.wide, 0⟩)) (w3CellVal cells w3Cells (.bkz (.base nuC))))
          (.bkz (.base nuC)) (w3CellVal (updateBkzCells cells (.bkz (.base ⟨.wide, 0⟩)) (w3CellVal cells w3Cells (.bkz (.base nuC))))
            (updateW3Cells w3Cells (.bkz (.base ⟨.wide, 0⟩)) (w3CellVal cells w3Cells (.bkz (.base nuC)))) (.w3 dC)))
        (updateW3Cells (updateW3Cells w3Cells (.bkz (.base ⟨.wide, 0⟩)) (w3CellVal cells w3Cells (.bkz (.base nuC))))
          (.bkz (.base nuC)) (w3CellVal (updateBkzCells cells (.bkz (.base ⟨.wide, 0⟩)) (w3CellVal cells w3Cells (.bkz (.base nuC))))
            (updateW3Cells w3Cells (.bkz (.base ⟨.wide, 0⟩)) (w3CellVal cells w3Cells (.bkz (.base nuC)))) (.w3 dC)))
        (.bkz (.base ⟨.wide, 0⟩))) = updateMap w3Cells dC (cells (.base nuC)) := by
    funext c
    have hne : AnyCell.base ⟨.wide, 0⟩ ≠ AnyCell.base nuC := by intro h; dsimp [nuC] at h; cases h
    simp only [updateW3Cells, w3CellVal, updateBkzCells, updateMap, hne, ↓reduceIte]
  have hreal35 := hreal34.of_mem_eq hm35
  rw [hlive_eq, hw3Live_eq, hw3Cells_eq] at hreal35
  have hcps_all := hc1.trans hc2 |>.trans hc3 |>.trans hc4 |>.trans hc5 |>.trans hc6 |>.trans hc7 |>.trans hc8 |>.trans hc9 |>.trans hc10 |>.trans hc11 |>.trans hc12 |>.trans hres13.execution |>.trans hc14 |>.trans hc15 |>.trans hc16 |>.trans hc17 |>.trans hc18 |>.trans hc19 |>.trans hc20 |>.trans hc21 |>.trans hc22 |>.trans hc23 |>.trans hc24 |>.trans hc25 |>.trans hc26 |>.trans hres27.execution |>.trans hc28 |>.trans hc29 |>.trans hc30 |>.trans hres31.execution
  have hcps_tot := (((hcps_all.trans hc32).trans hc33).trans hc34).trans hc35
  dsimp only [W3AnyCell.pointer, AnyCell.pointer] at hcps_tot
  refine ⟨s35, _, _, _, hcps_tot, by omega, by omega, hpc35, hreal35,
    by simp [updateBkzCells, updateW3Cells, updateMap, w3CellVal],
    fun ac h1 h2 => by simp [updateBkzCells, updateMap, h1, h2],
    (getMem_of_mem_eq hm35 _).trans (hU34.trans h33_21),
    fun slot hs h1 h2 h3 => (getMem_of_mem_eq hm35 _).trans ((hsl34 slot hs h1).trans ((getMem_of_mem_eq (hm33.trans hm32) _).trans (hsl_0_31 slot hs h2 h3))),
    (hr35 .x29).trans ((hr34 .x29).trans ((hr33 .x29 (by decide)).trans ((hr32 .x29 (by decide)).trans h29_31))),
    (hr35 .x30).trans ((hr34 .x30).trans ((hr33 .x30 (by decide)).trans ((hr32 .x30 (by decide)).trans h30_31)))⟩

/-- Full `blk37_leafDualToggle` execution theorem (`LEAF_DUAL_TOGGLE = 6297..6523`).
Swaps `nu[pos+r, pos+u] ↔ w3DualNu[(s-1-u)*D + (s-1-r)]` (`0 ≤ u < r < s`) and reverses
`det[pos+j] ↔ det[stop-j]` (`0 ≤ j ≤ s`), preserving `x29, x30, live, w3Live, words, w3Words`
and all `SlotsBelowEq heap 54`, returning to `pcAt retIdx`! -/
theorem blk37_leafDualToggle_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap L pos stop retIdx : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hLpos : 0 < L) (hLLe : L ≤ detLimbBound cfg)
    (hpos : pos + 2 ≤ stop) (hstop : stop ≤ 1024) (hsD : stop - pos ≤ dualNuDim cfg)
    (hret : retIdx < 2 ^ 40)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (hLiveDual : ∀ a b, b < a → a < stop - pos → w3Live ⟨.w3DualNu, a * dualNuDim cfg + b⟩)
    (hNuBound : ∀ r u, u < r → r < stop - pos →
      (cells (.base ⟨.nu, 1024 * (pos + r) + (pos + u)⟩)).natAbs < 2 ^ (32 * L))
    (hDualBound : ∀ a b, b < a → a < stop - pos →
      (w3Cells ⟨.w3DualNu, a * dualNuDim cfg + b⟩).natAbs < 2 ^ (32 * L))
    (hDetBound : ∀ j, j ≤ stop - pos →
      (cells (.base ⟨.determinant, pos + j⟩)).natAbs < 2 ^ (32 * L))
    (s0 : State) (hpc0 : s0.pc = pcAt LEAF_DUAL_TOGGLE)
    (hx1 : s0.getReg .x1 = pcAt retIdx)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hStop : s0.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stop)
    (hS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs bc cells',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ blk37CyclesBound (stop - pos) L ∧ bc ≤ blk37CyclesBound (stop - pos) L ∧
      t.pc = pcAt retIdx ∧
      W3Realizes cfg t heap live w3Live cells' (toggleW3Cells cfg pos stop cells w3Cells) words w3Words ∧
      BaseNonWideEq (toggleBaseCells cfg pos stop cells w3Cells) cells' ∧
      (∀ c : BkzCell, cells' (.bkz c) = cells (.bkz c)) ∧
      SlotsBelowEq heap 54 s0 t ∧
      t.getMem (slotAddress heap SLOT_W3_TMP2) = s0.getMem (slotAddress heap SLOT_W3_TMP2) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk37Slices cfg hw3
  let s := stop - pos
  have hL_det : L ≤ Kind.determinant.capacity := hLLe.trans (detLimbBound_le_35137 hcfg.2.1)
  have hL_wide : L ≤ Kind.wide.capacity := by
    have h1 := detLimbBound_le_35137 hcfg.2.1; change L ≤ 18022400; omega
  -- Prologue `6297..6299`: save `x1` in `SLOT_W3_TMP3 (61)`, set `SLOT_R := 1`
  obtain ⟨sp1, hcp1, hpcp1, hrealp1, hRet1, hslp1, hrp1⟩ := ex_w3_store_slot (slot := SLOT_W3_TMP3) (by omega) .x1
    (by unfold SLOT_W3_TMP3; decide) (codeSlice_at_eq sl.q0 0 (by decide) rfl) s0 hpc0 h29 hreal0 acc
  obtain ⟨sp2, hcp2, hpcp2, hmp2, hrp2_21, hrp2⟩ := ex_addi (by omega) .x21 .x0 (by decide) 1
    (codeSlice_at_eq sl.q0 1 (by decide) rfl) sp1 hpcp1
  have hp2_21 : sp2.getReg .x21 = BitVec.ofNat 64 1 := by
    rw [hrp2_21, MachineState.getReg_x0]; rfl
  obtain ⟨sp3, hcp3, hpcp3, hrealp3, hR3, hslp3, hrp3⟩ := ex_w3_store_slot (slot := SLOT_R) (by omega) .x21
    (by unfold SLOT_R; decide) (codeSlice_at_eq sl.q0 2 (by decide) rfl)
    sp2 hpcp2 ((hrp2 .x29 (by decide)).trans ((hrp1 .x29).trans h29)) (hrealp1.of_mem_eq hmp2) acc
  have h29_p3 : sp3.getReg .x29 = BitVec.ofNat 64 heap :=
    (hrp3 .x29).trans ((hrp2 .x29 (by decide)).trans ((hrp1 .x29).trans h29))
  have h30_p3 : sp3.getReg .x30 = s0.getReg .x30 :=
    (hrp3 .x30).trans ((hrp2 .x30 (by decide)).trans ((hrp1 .x30).trans rfl))
  have hsl_0_p3 : ∀ slot < 64, slot ≠ SLOT_W3_TMP3 → slot ≠ SLOT_R →
      sp3.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot) := fun slot hs h1 h2 =>
    (hslp3 slot hs h2).trans ((getMem_of_mem_eq hmp2 _).trans (hslp1 slot hs h1))
  have hRet_p3 : sp3.getMem (slotAddress heap SLOT_W3_TMP3) = pcAt retIdx :=
    (hslp3 SLOT_W3_TMP3 (by unfold SLOT_W3_TMP3; decide) (by decide)).trans ((getMem_of_mem_eq hmp2 _).trans (hRet1.trans hx1))
  -- Inner `u` loop (`0 ≤ u ≤ r`, induction on `fuel = r - u`)
  have hInner : ∀ (r : Nat) (hr1 : 1 ≤ r) (hrs : r < s) (fuel u : Nat) (hfu : u + fuel = r)
      (curC : AnyCell → Int) (curW : W3Cell → Int) (st : State),
      st.pc = pcAt IDX_W3_TOG_U_HEAD →
      st.getReg .x29 = BitVec.ofNat 64 heap →
      st.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos →
      st.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s →
      st.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r →
      st.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u →
      W3Realizes cfg st heap live w3Live curC curW words w3Words →
      (∀ u', u ≤ u' → u' < r →
        curC (.base ⟨.nu, 1024 * (pos + r) + (pos + u')⟩) = cells (.base ⟨.nu, 1024 * (pos + r) + (pos + u')⟩) ∧
        curW ⟨.w3DualNu, (s - 1 - u') * dualNuDim cfg + (s - 1 - r)⟩ =
          w3Cells ⟨.w3DualNu, (s - 1 - u') * dualNuDim cfg + (s - 1 - r)⟩) →
      ∃ st' bs bc curC' curW',
        Cps (bkzImage cfg) regions st st' bs bc ∧
        bs ≤ fuel * (18 * L + 180) + 4 ∧ bc ≤ fuel * (18 * L + 180) + 4 ∧
        st'.pc = pcAt IDX_W3_TOG_U_EXIT ∧
        W3Realizes cfg st' heap live w3Live curC' curW' words w3Words ∧
        (∀ u', u ≤ u' → u' < r →
          curC' (.base ⟨.nu, 1024 * (pos + r) + (pos + u')⟩) =
            w3Cells ⟨.w3DualNu, (s - 1 - u') * dualNuDim cfg + (s - 1 - r)⟩ ∧
          curW' ⟨.w3DualNu, (s - 1 - u') * dualNuDim cfg + (s - 1 - r)⟩ =
            cells (.base ⟨.nu, 1024 * (pos + r) + (pos + u')⟩)) ∧
        (∀ ac : AnyCell, ac ≠ .base ⟨.wide, 0⟩ →
          (∀ u', u ≤ u' → u' < r → ac ≠ .base ⟨.nu, 1024 * (pos + r) + (pos + u')⟩) →
          curC' ac = curC ac) ∧
        (∀ wc : W3Cell,
          (∀ u', u ≤ u' → u' < r → wc ≠ ⟨.w3DualNu, (s - 1 - u') * dualNuDim cfg + (s - 1 - r)⟩) →
          curW' wc = curW wc) ∧
        (∀ slot < 64, slot ≠ SLOT_U → slot ≠ SLOT_TMP0 → slot ≠ SLOT_TMP1 →
          st'.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot)) ∧
        st'.getReg .x29 = BitVec.ofNat 64 heap ∧
        st'.getReg .x30 = st.getReg .x30 := by
    intro r hr1 hrs fuel
    induction fuel with
    | zero =>
      intro u hfu curC curW st hpc h29' hP' hS' hR' hU' hreal' _
      obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x21 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.q0 8 (by decide) rfl) st hpc h29' acc.toBkz
      obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x22 (by decide) (by unfold SLOT_R; decide)
        (codeSlice_at_eq sl.q0 9 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
      obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_TOG_U_EXIT; omega)
        .x21 .x22 (codeSlice_at_eq sl.q0 10 (by decide) rfl) (codeSlice_at_eq sl.q0 11 (by decide) rfl) t2 pc2
      have hnotlt : ¬ (t2.getReg .x21).toNat < (t2.getReg .x22).toNat := by
        rw [r2 .x21 (by decide), r1_21, hU', r2_22, getMem_of_mem_eq m1 _, hR']
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [ite_eq_right hnotlt] at pc3
      have hm : t3.mem = st.mem := m3.trans (m2.trans m1)
      refine ⟨t3, _, _, curC, curW, (c1.trans c2).trans c3, by omega, by omega, pc3, hreal'.of_mem_eq hm,
        fun u' h1 h2 => by omega, fun _ _ _ => rfl, fun _ _ => rfl,
        fun slot _ _ _ _ => getMem_of_mem_eq hm _,
        (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29')),
        (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))⟩
    | succ fuel ih =>
      intro u hfu curC curW st hpc h29' hP' hS' hR' hU' hreal' hOrig
      have ⟨hC_u, hW_u⟩ := hOrig u le_rfl (by omega)
      obtain ⟨st1, bs1, bc1, curC1, hc1, hbs1, hbc1, hpc1, hreal1, hNu1, hC1_oth, hU1, hsl1, h29_1, h30_1⟩ :=
        blk37_nu_swap_step hcfg hw3 hLpos hLLe hstop hsD (by omega) hrs acc
          (hLiveDual _ _ (by omega) (by omega))
          (hC_u.symm ▸ hNuBound r u (by omega) hrs)
          (hW_u.symm ▸ hDualBound _ _ (by omega) (by omega))
          st hpc h29' hP' hS' hR' hU' hreal'
      let curW1 := updateMap curW ⟨.w3DualNu, (s - 1 - u) * dualNuDim cfg + (s - 1 - r)⟩
        (curC (.base ⟨.nu, 1024 * (pos + r) + (pos + u)⟩))
      have hOrig1 : ∀ u', u + 1 ≤ u' → u' < r →
          curC1 (.base ⟨.nu, 1024 * (pos + r) + (pos + u')⟩) = cells (.base ⟨.nu, 1024 * (pos + r) + (pos + u')⟩) ∧
          curW1 ⟨.w3DualNu, (s - 1 - u') * dualNuDim cfg + (s - 1 - r)⟩ =
            w3Cells ⟨.w3DualNu, (s - 1 - u') * dualNuDim cfg + (s - 1 - r)⟩ := by
        intro u' hu1 hu2
        have ⟨hCo, hWo⟩ := hOrig u' (by omega) hu2
        have hne_nu : (AnyCell.base ⟨.nu, 1024 * (pos + r) + (pos + u')⟩) ≠
            .base ⟨.nu, 1024 * (pos + r) + (pos + u)⟩ := by
          intro h; injection h with h1; injection h1; omega
        have hne_d : (W3Cell.mk .w3DualNu ((s - 1 - u') * dualNuDim cfg + (s - 1 - r))) ≠
            ⟨.w3DualNu, (s - 1 - u) * dualNuDim cfg + (s - 1 - r)⟩ := by
          intro h; injection h with _ hidx
          have ⟨ha, _⟩ := w3DualNu_idx_inj (by omega) (by omega) hidx; omega
        exact ⟨(hC1_oth _ hne_nu (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))).trans hCo,
          by simp only [curW1, updateMap, hne_d, ↓reduceIte]; exact hWo⟩
      obtain ⟨st2, bs2, bc2, curC2, curW2, hc2, hbs2, hbc2, hpc2, hreal2, hSw2, hC2_oth, hW2_oth, hsl2, h29_2, h30_2⟩ :=
        ih (u + 1) (by omega) curC1 curW1 st1 hpc1 h29_1
          ((hsl1 SLOT_POS (by unfold SLOT_POS; decide) (by decide) (by decide) (by decide)).trans hP')
          ((hsl1 SLOT_S (by unfold SLOT_S; decide) (by decide) (by decide) (by decide)).trans hS')
          ((hsl1 SLOT_R (by unfold SLOT_R; decide) (by decide) (by decide) (by decide)).trans hR')
          hU1 hreal1 hOrig1
      have hfuel_eq : (fuel + 1) * (18 * L + 180) = fuel * (18 * L + 180) + (18 * L + 180) := by ring
      refine ⟨st2, _, _, curC2, curW2, hc1.trans hc2, by omega, by omega, hpc2, hreal2, ?_, ?_, ?_,
        fun slot hs h1 h2 h3 => (hsl2 slot hs h1 h2 h3).trans (hsl1 slot hs h1 h2 h3),
        h29_2, h30_2.trans h30_1⟩
      · intro u' hu1 hu2
        by_cases heq : u' = u
        · rcases heq with rfl
          have hc_eq := hC2_oth (.base ⟨.nu, 1024 * (pos + r) + (pos + u')⟩) (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)) (fun v hv _ h => by
            injection h with h1; injection h1; omega)
          have hw_eq := hW2_oth ⟨.w3DualNu, (s - 1 - u') * dualNuDim cfg + (s - 1 - r)⟩ (fun v hv _ h => by
            injection h with _ hidx; have ⟨ha, _⟩ := w3DualNu_idx_inj (by omega) (by omega) hidx; omega)
          exact ⟨hc_eq.trans (hNu1.trans hW_u), hw_eq.trans (by simp [curW1, updateMap, hC_u])⟩
        · exact hSw2 u' (by omega) hu2
      · intro ac hnw hne
        exact (hC2_oth ac hnw fun v hv1 hv2 => hne v (by omega) hv2).trans
          (hC1_oth ac (hne u le_rfl (by omega)) hnw)
      · intro wc hne
        have hne_u := hne u le_rfl (by omega)
        exact (hW2_oth wc fun v hv1 hv2 => hne v (by omega) hv2).trans (by simp [curW1, updateMap, hne_u])
  -- Outer `r` loop (`1 ≤ r ≤ s`, induction on `fuel = s - r`)
  have hOuter : ∀ (fuel r : Nat) (hr1 : 1 ≤ r) (hfr : r + fuel = s)
      (curC : AnyCell → Int) (curW : W3Cell → Int) (st : State),
      st.pc = pcAt IDX_W3_TOG_R_HEAD →
      st.getReg .x29 = BitVec.ofNat 64 heap →
      st.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos →
      st.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s →
      st.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r →
      W3Realizes cfg st heap live w3Live curC curW words w3Words →
      (∀ r' u', r ≤ r' → u' < r' → r' < s →
        curC (.base ⟨.nu, 1024 * (pos + r') + (pos + u')⟩) = cells (.base ⟨.nu, 1024 * (pos + r') + (pos + u')⟩) ∧
        curW ⟨.w3DualNu, (s - 1 - u') * dualNuDim cfg + (s - 1 - r')⟩ =
          w3Cells ⟨.w3DualNu, (s - 1 - u') * dualNuDim cfg + (s - 1 - r')⟩) →
      ∃ st' bs bc curC' curW',
        Cps (bkzImage cfg) regions st st' bs bc ∧
        bs ≤ fuel * (s * (18 * L + 180) + 20) + 4 ∧ bc ≤ fuel * (s * (18 * L + 180) + 20) + 4 ∧
        st'.pc = pcAt IDX_W3_TOG_R_EXIT ∧
        W3Realizes cfg st' heap live w3Live curC' curW' words w3Words ∧
        (∀ r' u', r ≤ r' → u' < r' → r' < s →
          curC' (.base ⟨.nu, 1024 * (pos + r') + (pos + u')⟩) =
            w3Cells ⟨.w3DualNu, (s - 1 - u') * dualNuDim cfg + (s - 1 - r')⟩ ∧
          curW' ⟨.w3DualNu, (s - 1 - u') * dualNuDim cfg + (s - 1 - r')⟩ =
            cells (.base ⟨.nu, 1024 * (pos + r') + (pos + u')⟩)) ∧
        (∀ ac : AnyCell, ac ≠ .base ⟨.wide, 0⟩ →
          (∀ r' u', r ≤ r' → u' < r' → r' < s → ac ≠ .base ⟨.nu, 1024 * (pos + r') + (pos + u')⟩) →
          curC' ac = curC ac) ∧
        (∀ wc : W3Cell,
          (∀ r' u', r ≤ r' → u' < r' → r' < s → wc ≠ ⟨.w3DualNu, (s - 1 - u') * dualNuDim cfg + (s - 1 - r')⟩) →
          curW' wc = curW wc) ∧
        (∀ slot < 64, slot ≠ SLOT_U → slot ≠ SLOT_R → slot ≠ SLOT_TMP0 → slot ≠ SLOT_TMP1 →
          st'.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot)) ∧
        st'.getReg .x29 = BitVec.ofNat 64 heap ∧
        st'.getReg .x30 = st.getReg .x30 := by
    intro fuel
    induction fuel with
    | zero =>
      intro r hr1 hfr curC curW st hpc h29' hP' hS' hR' hreal' _
      obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x21 (by decide) (by unfold SLOT_R; decide)
        (codeSlice_at_eq sl.q0 3 (by decide) rfl) st hpc h29' acc.toBkz
      obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_S) (by omega) .x22 (by decide) (by unfold SLOT_S; decide)
        (codeSlice_at_eq sl.q0 4 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
      obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_TOG_R_EXIT; omega)
        .x21 .x22 (codeSlice_at_eq sl.q0 5 (by decide) rfl) (codeSlice_at_eq sl.q0 6 (by decide) rfl) t2 pc2
      have hnotlt : ¬ (t2.getReg .x21).toNat < (t2.getReg .x22).toNat := by
        rw [r2 .x21 (by decide), r1_21, hR', r2_22, getMem_of_mem_eq m1 _, hS']
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [ite_eq_right hnotlt] at pc3
      have hm : t3.mem = st.mem := m3.trans (m2.trans m1)
      refine ⟨t3, _, _, curC, curW, (c1.trans c2).trans c3, by omega, by omega, pc3, hreal'.of_mem_eq hm,
        fun _ _ _ _ _ => by omega, fun _ _ _ => rfl, fun _ _ => rfl,
        fun _ _ _ _ _ _ => getMem_of_mem_eq hm _,
        (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29')),
        (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))⟩
    | succ fuel ih =>
      intro r hr1 hfr curC curW st hpc h29' hP' hS' hR' hreal' hOrig
      obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x21 (by decide) (by unfold SLOT_R; decide)
        (codeSlice_at_eq sl.q0 3 (by decide) rfl) st hpc h29' acc.toBkz
      obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_S) (by omega) .x22 (by decide) (by unfold SLOT_S; decide)
        (codeSlice_at_eq sl.q0 4 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
      obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_TOG_R_EXIT; omega)
        .x21 .x22 (codeSlice_at_eq sl.q0 5 (by decide) rfl) (codeSlice_at_eq sl.q0 6 (by decide) rfl) t2 pc2
      have hlt_rs : (t2.getReg .x21).toNat < (t2.getReg .x22).toNat := by
        rw [r2 .x21 (by decide), r1_21, hR', r2_22, getMem_of_mem_eq m1 _, hS']
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [ite_eq_left hlt_rs] at pc3
      have hm03 : t3.mem = st.mem := m3.trans (m2.trans m1)
      have h29_3 : t3.getReg .x29 = BitVec.ofNat 64 heap :=
        (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29'))
      have h30_3 : t3.getReg .x30 = st.getReg .x30 :=
        (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))
      obtain ⟨t4, c4, pc4, hreal4, hU4, hsl4, r4⟩ := ex_w3_store_slot (slot := SLOT_U) (by omega) .x0
        (by unfold SLOT_U; decide) (codeSlice_at_eq sl.q0 7 (by decide) rfl)
        t3 pc3 h29_3 (hreal'.of_mem_eq hm03) acc
      have hU4' : t4.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 0 := hU4.trans (MachineState.getReg_x0 t3)
      obtain ⟨t5, bs5, bc5, curC1, curW1, hc5, hbs5, hbc5, pc5, hreal5, hSw5, hC5_oth, hW5_oth, hsl5, h29_5, h30_5⟩ :=
        hInner r hr1 (by omega) r 0 (by omega) curC curW t4 pc4 ((r4 .x29).trans h29_3)
          ((hsl4 SLOT_POS (by unfold SLOT_POS; decide) (by decide)).trans ((getMem_of_mem_eq hm03 _).trans hP'))
          ((hsl4 SLOT_S (by unfold SLOT_S; decide) (by decide)).trans ((getMem_of_mem_eq hm03 _).trans hS'))
          ((hsl4 SLOT_R (by unfold SLOT_R; decide) (by decide)).trans ((getMem_of_mem_eq hm03 _).trans hR'))
          hU4' hreal4 (fun u' _ hu' => hOrig r u' le_rfl hu' (by omega))
      -- `6416..6419`: `r := r + 1; JAL x0 TOG_R_HEAD`
      obtain ⟨t6, c6, pc6, m6, r6_21, r6⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x21 (by decide) (by unfold SLOT_R; decide)
        (codeSlice_at_eq sl.q15 5 (by decide) rfl) t5 pc5 h29_5 acc.toBkz
      obtain ⟨t7, c7, pc7, m7, r7_21, r7⟩ := ex_addi (by omega) .x21 .x21 (by decide) 1
        (codeSlice_at_eq sl.q15 6 (by decide) rfl) t6 pc6
      have h7_21 : t7.getReg .x21 = BitVec.ofNat 64 (r + 1) := by
        rw [r7_21, r6_21, hsl5 SLOT_R (by unfold SLOT_R; decide) (by decide) (by decide) (by decide),
            hsl4 SLOT_R (by unfold SLOT_R; decide) (by decide), getMem_of_mem_eq hm03 _, hR',
            show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      obtain ⟨t8, c8, pc8, hreal8, hR8, hsl8, r8⟩ := ex_w3_store_slot (slot := SLOT_R) (by omega) .x21
        (by unfold SLOT_R; decide) (codeSlice_at_eq sl.q15 7 (by decide) rfl)
        t7 pc7 ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans h29_5)) (hreal5.of_mem_eq (m7.trans m6)) acc
      obtain ⟨t9, c9, pc9, m9, r9⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_TOG_R_HEAD; omega)
        (codeSlice_at_eq sl.q15 8 (by decide) rfl) t8 pc8
      have hsl_0_9 : ∀ slot < 64, slot ≠ SLOT_U → slot ≠ SLOT_R → slot ≠ SLOT_TMP0 → slot ≠ SLOT_TMP1 →
          t9.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) := fun slot hs h1 h2 h3 h4 =>
        (getMem_of_mem_eq m9 _).trans ((hsl8 slot hs h2).trans ((getMem_of_mem_eq (m7.trans m6) _).trans
          ((hsl5 slot hs h1 h3 h4).trans ((hsl4 slot hs h1).trans (getMem_of_mem_eq hm03 _)))))
      have hOrig1 : ∀ r' u', r + 1 ≤ r' → u' < r' → r' < s →
          curC1 (.base ⟨.nu, 1024 * (pos + r') + (pos + u')⟩) = cells (.base ⟨.nu, 1024 * (pos + r') + (pos + u')⟩) ∧
          curW1 ⟨.w3DualNu, (s - 1 - u') * dualNuDim cfg + (s - 1 - r')⟩ =
            w3Cells ⟨.w3DualNu, (s - 1 - u') * dualNuDim cfg + (s - 1 - r')⟩ := by
        intro r' u' hr' hu' hrs'
        have ⟨hCo, hWo⟩ := hOrig r' u' (by omega) hu' hrs'
        refine ⟨(hC5_oth _ (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)) (fun v _ _ h => by
            injection h with h1; injection h1 with _ hidx
            have ⟨hrEq, _⟩ := nu_idx_inj (by omega) (by omega) hidx; omega)).trans hCo,
          (hW5_oth _ (fun v _ _ h => by
            injection h with _ hidx
            have ⟨_, hbEq⟩ := w3DualNu_idx_inj (by omega) (by omega) hidx; omega)).trans hWo⟩
      obtain ⟨t10, bs10, bc10, curC2, curW2, hc10, hbs10, hbc10, pc10, hreal10, hSw10, hC10_oth, hW10_oth, hsl10, h29_10, h30_10⟩ :=
        ih (r + 1) (by omega) (by omega) curC1 curW1 t9 pc9
          ((r9 .x29).trans ((r8 .x29).trans ((r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans h29_5))))
          ((hsl_0_9 SLOT_POS (by unfold SLOT_POS; decide) (by decide) (by decide) (by decide) (by decide)).trans hP')
          ((hsl_0_9 SLOT_S (by unfold SLOT_S; decide) (by decide) (by decide) (by decide) (by decide)).trans hS')
          ((getMem_of_mem_eq m9 _).trans (hR8.trans h7_21)) (hreal8.of_mem_eq m9) hOrig1
      have hr_mul : r * (18 * L + 180) ≤ s * (18 * L + 180) := Nat.mul_le_mul_right _ (by omega)
      have hfuel_eq : (fuel + 1) * (s * (18 * L + 180) + 20) = fuel * (s * (18 * L + 180) + 20) + (s * (18 * L + 180) + 20) := by ring
      refine ⟨t10, _, _, curC2, curW2,
        (((((((c1.trans c2).trans c3).trans c4).trans hc5).trans c6).trans c7).trans c8).trans c9 |>.trans hc10,
        by omega, by omega, pc10, hreal10, ?_, ?_, ?_,
        fun slot hs h1 h2 h3 h4 => (hsl10 slot hs h1 h2 h3 h4).trans (hsl_0_9 slot hs h1 h2 h3 h4),
        h29_10, h30_10.trans ((r9 .x30).trans ((r8 .x30).trans ((r7 .x30 (by decide)).trans
          ((r6 .x30 (by decide)).trans (h30_5.trans ((r4 .x30).trans h30_3))))))⟩
      · intro r' u' hr' hu' hrs'
        by_cases heq : r' = r
        · subst heq
          have ⟨hC_r, hW_r⟩ := hSw5 u' (Nat.zero_le _) hu'
          refine ⟨(hC10_oth _ (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)) (fun r2 u2 hr2 hu2 hrs2 h => by
              injection h with h1; injection h1 with _ hidx
              have ⟨hrEq, _⟩ := nu_idx_inj (by omega) (by omega) hidx; omega)).trans hC_r,
            (hW10_oth _ (fun r2 u2 hr2 hu2 hrs2 h => by
              injection h with _ hidx
              have ⟨_, hbEq⟩ := w3DualNu_idx_inj (by omega) (by omega) hidx; omega)).trans hW_r⟩
        · exact hSw10 r' u' (by omega) hu' hrs'
      · intro ac hnw hne
        exact (hC10_oth ac hnw fun r2 u2 hr2 hu2 hrs2 => hne r2 u2 (by omega) hu2 hrs2).trans
          (hC5_oth ac hnw fun u2 _ hu2 => hne r u2 le_rfl hu2 (by omega))
      · intro wc hne
        exact (hW10_oth wc fun r2 u2 hr2 hu2 hrs2 => hne r2 u2 (by omega) hu2 hrs2).trans
          (hW5_oth wc fun u2 _ hu2 => hne r u2 le_rfl hu2 (by omega))
  -- Run Phase 1 (`nu ↔ w3DualNu`) from `sp3` (`r = 1`)
  obtain ⟨stA, bsA, bcA, cellsA, w3CellsA, hcA, hbsA, hbcA, hpcA, hrealA, hSwA, hCA_oth, hWA_oth, hslA, h29_A, h30_A⟩ :=
    hOuter (s - 1) 1 le_rfl (by omega) cells w3Cells sp3 hpcp3 h29_p3
      ((hsl_0_p3 SLOT_POS (by unfold SLOT_POS; decide) (by decide) (by decide)).trans hPos)
      ((hsl_0_p3 SLOT_S (by unfold SLOT_S; decide) (by decide) (by decide)).trans hS)
      (hR3.trans hp2_21) hrealp3 (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  -- `w3CellsA = toggleW3Cells cfg pos stop cells w3Cells`!
  have hw3A_eq : w3CellsA = toggleW3Cells cfg pos stop cells w3Cells := by
    funext wc
    cases wc with
    | mk kind idx =>
      cases kind with
      | w3DualNu =>
        dsimp only [toggleW3Cells]
        have hD : 0 < dualNuDim cfg := by omega
        rw [dite_eq_left hD]
        set a := idx / dualNuDim cfg
        set b := idx % dualNuDim cfg
        have hidx_eq : idx = a * dualNuDim cfg + b := by
          dsimp [a, b]; rw [Nat.mul_comm]; exact (Nat.div_add_mod idx (dualNuDim cfg)).symm
        by_cases hba : b < a ∧ a < s
        · rw [ite_eq_left hba]
          let r' := s - 1 - b
          let u' := s - 1 - a
          have hr1 : 1 ≤ r' := by dsimp [r', s]; omega
          have hur : u' < r' := by dsimp [r', u', s]; omega
          have hrs : r' < s := by dsimp [r', s]; omega
          have heq1 : a = s - 1 - u' := by dsimp [u', s]; omega
          have heq2 : b = s - 1 - r' := by dsimp [r', s]; omega
          have hW := (hSwA r' u' hr1 hur hrs).2
          rw [show idx = (s - 1 - u') * dualNuDim cfg + (s - 1 - r') by rw [hidx_eq, heq1, heq2]]
          rw [hW]
          congr 2; congr 1; dsimp [r', u', s]; omega
        · rw [ite_eq_right hba]
          exact hWA_oth ⟨.w3DualNu, idx⟩ (fun r' u' _ hur hrs heq => by
            injection heq with _ hidx
            rw [hidx_eq] at hidx
            have ⟨ha, hb⟩ := w3DualNu_idx_inj (Nat.mod_lt _ hD) (by omega) hidx
            omega)
      | w3SavedDet =>
        exact hWA_oth ⟨.w3SavedDet, idx⟩ (fun _ _ _ _ _ h => by cases h)
  -- Phase 2 setup `6420..6424`: `SLOT_LIMIT := (s + 1) / 2`, `SLOT_U := 0`
  let lim := (s + 1) / 2
  obtain ⟨sb1, hcb1, hpcb1, hmb1, hrb1_21, hrb1⟩ := ex_load_slot (slot := SLOT_S) (by omega) .x21 (by decide) (by unfold SLOT_S; decide)
    (codeSlice_at_eq sl.q15 9 (by decide) rfl) stA hpcA h29_A acc.toBkz
  obtain ⟨sb2, hcb2, hpcb2, hmb2, hrb2_21, hrb2⟩ := ex_addi (by omega) .x21 .x21 (by decide) 1
    (codeSlice_at_eq sl.q15 10 (by decide) rfl) sb1 hpcb1
  obtain ⟨sb3, hcb3, hpcb3, hmb3, hrb3_21, hrb3⟩ := ex_srli (by omega) .x21 .x21 (by decide) 1#6
    (codeSlice_at_eq sl.q15 11 (by decide) rfl) sb2 hpcb2
  have hb3_21 : sb3.getReg .x21 = BitVec.ofNat 64 lim := by
    rw [hrb3_21, hrb2_21, hrb1_21,
        hslA SLOT_S (by unfold SLOT_S; decide) (by decide) (by decide) (by decide) (by decide),
        hsl_0_p3 SLOT_S (by unfold SLOT_S; decide) (by decide) (by decide), hS,
        show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : lim < 2 ^ 64), show (1#6 : BitVec 6).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow]
    dsimp [lim]; omega
  obtain ⟨sb4, hcb4, hpcb4, hrealb4, hLim4, hslb4, hrb4⟩ := ex_w3_store_slot (slot := SLOT_LIMIT) (by omega) .x21
    (by unfold SLOT_LIMIT; decide) (codeSlice_at_eq sl.q15 12 (by decide) rfl)
    sb3 hpcb3 ((hrb3 .x29 (by decide)).trans ((hrb2 .x29 (by decide)).trans ((hrb1 .x29 (by decide)).trans h29_A)))
    (hrealA.of_mem_eq (hmb3.trans (hmb2.trans hmb1))) acc
  obtain ⟨sb5, hcb5, hpcb5, hrealb5, hU5, hslb5, hrb5⟩ := ex_w3_store_slot (slot := SLOT_U) (by omega) .x0
    (by unfold SLOT_U; decide) (codeSlice_at_eq sl.q15 13 (by decide) rfl)
    sb4 hpcb4 ((hrb4 .x29).trans ((hrb3 .x29 (by decide)).trans ((hrb2 .x29 (by decide)).trans ((hrb1 .x29 (by decide)).trans h29_A))))
    hrealb4 acc
  have h29_b5 : sb5.getReg .x29 = BitVec.ofNat 64 heap :=
    (hrb5 .x29).trans ((hrb4 .x29).trans ((hrb3 .x29 (by decide)).trans ((hrb2 .x29 (by decide)).trans ((hrb1 .x29 (by decide)).trans h29_A))))
  have h30_b5 : sb5.getReg .x30 = s0.getReg .x30 :=
    (hrb5 .x30).trans ((hrb4 .x30).trans ((hrb3 .x30 (by decide)).trans ((hrb2 .x30 (by decide)).trans ((hrb1 .x30 (by decide)).trans (h30_A.trans h30_p3)))))
  -- Determinant reversal loop (`j = 0 .. lim - 1`, induction on `fuel = lim - j`)
  have hDetLoop : ∀ (fuel j : Nat) (hfj : j + fuel = lim)
      (curC : AnyCell → Int) (st : State),
      st.pc = pcAt IDX_W3_TOG_D_HEAD →
      st.getReg .x29 = BitVec.ofNat 64 heap →
      st.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos →
      st.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stop →
      st.getMem (slotAddress heap SLOT_LIMIT) = BitVec.ofNat 64 lim →
      st.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 j →
      W3Realizes cfg st heap live w3Live curC w3CellsA words w3Words →
      (∀ j', j ≤ j' → j' < lim →
        curC (.base ⟨.determinant, pos + j'⟩) = cells (.base ⟨.determinant, pos + j'⟩) ∧
        curC (.base ⟨.determinant, stop - j'⟩) = cells (.base ⟨.determinant, stop - j'⟩)) →
      ∃ st' bs bc curC',
        Cps (bkzImage cfg) regions st st' bs bc ∧
        bs ≤ fuel * (18 * L + 160) + 4 ∧ bc ≤ fuel * (18 * L + 160) + 4 ∧
        st'.pc = pcAt IDX_W3_TOG_D_EXIT ∧
        W3Realizes cfg st' heap live w3Live curC' w3CellsA words w3Words ∧
        (∀ j', j ≤ j' → j' < lim →
          curC' (.base ⟨.determinant, pos + j'⟩) = cells (.base ⟨.determinant, stop - j'⟩) ∧
          curC' (.base ⟨.determinant, stop - j'⟩) = cells (.base ⟨.determinant, pos + j'⟩)) ∧
        (∀ ac : AnyCell, ac ≠ .base ⟨.wide, 0⟩ →
          (∀ j', j ≤ j' → j' < lim →
            ac ≠ .base ⟨.determinant, pos + j'⟩ ∧ ac ≠ .base ⟨.determinant, stop - j'⟩) →
          curC' ac = curC ac) ∧
        (∀ slot < 64, slot ≠ SLOT_U → slot ≠ SLOT_TMP0 → slot ≠ SLOT_TMP1 →
          st'.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot)) ∧
        st'.getReg .x29 = BitVec.ofNat 64 heap ∧
        st'.getReg .x30 = st.getReg .x30 := by
    intro fuel
    induction fuel with
    | zero =>
      intro j hfj curC st hpc h29' hP' hSt' hLm' hU' hreal' _
      obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x21 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.q15 14 (by decide) rfl) st hpc h29' acc.toBkz
      obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_LIMIT) (by omega) .x22 (by decide) (by unfold SLOT_LIMIT; decide)
        (codeSlice_at_eq sl.q15 15 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
      obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_TOG_D_EXIT; omega)
        .x21 .x22 (codeSlice_at_eq sl.q15 16 (by decide) rfl) (codeSlice_at_eq sl.q15 17 (by decide) rfl) t2 pc2
      have hnotlt : ¬ (t2.getReg .x21).toNat < (t2.getReg .x22).toNat := by
        rw [r2 .x21 (by decide), r1_21, hU', r2_22, getMem_of_mem_eq m1 _, hLm']
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [ite_eq_right hnotlt] at pc3
      have hm : t3.mem = st.mem := m3.trans (m2.trans m1)
      refine ⟨t3, _, _, curC, (c1.trans c2).trans c3, by omega, by omega, pc3, hreal'.of_mem_eq hm,
        fun _ h1 h2 => by omega, fun _ _ _ => rfl, fun _ _ _ _ _ => getMem_of_mem_eq hm _,
        (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29')),
        (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))⟩
    | succ fuel ih =>
      intro j hfj curC st hpc h29' hP' hSt' hLm' hU' hreal' hOrig
      have hjl : j < lim := by omega
      have hdist : pos + j < stop - j := by dsimp [lim, s] at hjl; omega
      have ⟨hC_lo, hC_hi⟩ := hOrig j le_rfl hjl
      let cLo : Cell := ⟨.determinant, pos + j⟩
      let cHi : Cell := ⟨.determinant, stop - j⟩
      have hcLoP : cLo.placed := det_placed_of_le (by omega)
      have hcHiP : cHi.placed := det_placed_of_le (by omega)
      have hw0P : (Cell.mk .wide 0).placed := wide_placed_of_lt (by decide)
      have hcNe : cLo ≠ cHi := fun h => by injection h; omega
      -- `6425..6435`: check `j < lim`, store `pos + j` in `SLOT_TMP0`, `stop - j` in `SLOT_TMP1`
      obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x21 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.q15 14 (by decide) rfl) st hpc h29' acc.toBkz
      obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_LIMIT) (by omega) .x22 (by decide) (by unfold SLOT_LIMIT; decide)
        (codeSlice_at_eq sl.q15 15 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
      obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_TOG_D_EXIT; omega)
        .x21 .x22 (codeSlice_at_eq sl.q15 16 (by decide) rfl) (codeSlice_at_eq sl.q15 17 (by decide) rfl) t2 pc2
      have hlt_jl : (t2.getReg .x21).toNat < (t2.getReg .x22).toNat := by
        rw [r2 .x21 (by decide), r1_21, hU', r2_22, getMem_of_mem_eq m1 _, hLm']
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hjl
      rw [ite_eq_left hlt_jl] at pc3
      have hm03 : t3.mem = st.mem := m3.trans (m2.trans m1)
      have h29_3 : t3.getReg .x29 = BitVec.ofNat 64 heap :=
        (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29'))
      have h30_3 : t3.getReg .x30 = st.getReg .x30 :=
        (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))
      obtain ⟨t4, c4, pc4, m4, r4_21, r4⟩ := ex_load_slot (slot := SLOT_POS) (by omega) .x21 (by decide) (by unfold SLOT_POS; decide)
        (codeSlice_at_eq sl.q15 18 (by decide) rfl) t3 pc3 h29_3 acc.toBkz
      obtain ⟨t5, c5, pc5, m5, r5_22, r5⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x22 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.q15 19 (by decide) rfl) t4 pc4 ((r4 .x29 (by decide)).trans h29_3) acc.toBkz
      obtain ⟨t6, c6, pc6, m6, r6_21, r6⟩ := ex_add (by omega) .x21 .x21 .x22 (by decide)
        (codeSlice_at_eq sl.q15 20 (by decide) rfl) t5 pc5
      have h6_21 : t6.getReg .x21 = BitVec.ofNat 64 (pos + j) := by
        rw [r6_21, r5 .x21 (by decide), r4_21, getMem_of_mem_eq hm03 _, hP',
            r5_22, getMem_of_mem_eq (m4.trans hm03) _, hU', ← BitVec.ofNat_add]
      have h29_6 : t6.getReg .x29 = BitVec.ofNat 64 heap :=
        (r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h29_3))
      obtain ⟨t7, c7, pc7, hreal7, hTmp0_7, hsl7, r7⟩ := ex_w3_store_slot (slot := SLOT_TMP0) (by omega) .x21
        (by unfold SLOT_TMP0; decide) (codeSlice_at_eq sl.q15 21 (by decide) rfl)
        t6 pc6 h29_6 (hreal'.of_mem_eq (m6.trans (m5.trans (m4.trans hm03)))) acc
      obtain ⟨t8, c8, pc8, m8, r8_23, r8⟩ := ex_load_slot (slot := SLOT_STOP) (by omega) .x23 (by decide) (by unfold SLOT_STOP; decide)
        (codeSlice_at_eq sl.q15 22 (by decide) rfl) t7 pc7 ((r7 .x29).trans h29_6) acc.toBkz
      obtain ⟨t9, c9, pc9, m9, r9_23, r9⟩ := ex_sub (by omega) .x23 .x23 .x22 (by decide)
        (codeSlice_at_eq sl.q15 23 (by decide) rfl) t8 pc8
      have h9_23 : t9.getReg .x23 = BitVec.ofNat 64 (stop - j) := by
        rw [r9_23, r8_23, hsl7 SLOT_STOP (by unfold SLOT_STOP; decide) (by decide),
            getMem_of_mem_eq (m6.trans (m5.trans (m4.trans hm03))) _, hSt',
            r8 .x22 (by decide), r7 .x22, r6 .x22 (by decide), r5_22,
            getMem_of_mem_eq (m4.trans hm03) _, hU']
        exact bv_sub_nat (by omega) (by omega)
      have h29_9 : t9.getReg .x29 = BitVec.ofNat 64 heap :=
        (r9 .x29 (by decide)).trans ((r8 .x29 (by decide)).trans ((r7 .x29).trans h29_6))
      have h30_9 : t9.getReg .x30 = st.getReg .x30 :=
        (r9 .x30 (by decide)).trans ((r8 .x30 (by decide)).trans ((r7 .x30).trans
          ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans h30_3)))))
      obtain ⟨t10, c10, pc10, hreal10, hTmp1_10, hsl10, r10⟩ := ex_w3_store_slot (slot := SLOT_TMP1) (by omega) .x23
        (by unfold SLOT_TMP1; decide) (codeSlice_at_eq sl.q15 24 (by decide) rfl)
        t9 pc9 h29_9 (hreal7.of_mem_eq (m9.trans m8)) acc
      have h10_21 : t10.getReg .x21 = BitVec.ofNat 64 (pos + j) :=
        (r10 .x21).trans ((r9 .x21 (by decide)).trans ((r8 .x21 (by decide)).trans ((r7 .x21).trans h6_21)))
      -- `6436..6459`: copy `cLo → wide[0]`
      obtain ⟨t11, c11, pc11, m11, r11_18, r11⟩ := ex_loadCellPtrReg (by omega) .x18 .x21
        (by decide) (by decide) (by decide) (by decide) (by decide)
        Kind.determinant.base Kind.determinant.stride (by decide) (by decide)
        sl.q16 t10 pc10 ((r10 .x29).trans h29_9) h10_21
      obtain ⟨t12, c12, pc12, m12, r12_20, r12⟩ := ex_loadCellPtrConst (by omega) .x20
        (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (by decide)
        sl.q17 t11 pc11 ((r11 .x29 (by decide) (by decide)).trans ((r10 .x29).trans h29_9))
      have hreal12 := hreal10.of_mem_eq (m12.trans m11)
      have hlen_lo : Digit32Cell.usedLength t12 (cLo.pointer heap) ≤ L :=
        hreal12.usedLength_le_base cLo hcLoP hLpos (hC_lo.symm ▸ hDetBound j (by omega))
      obtain ⟨t13, hres13, _⟩ := w3_call_copy (by omega) (codeSlice_at_eq sl.q18 0 (by decide) rfl)
        t12 pc12 hreal12 acc (.bkz (.base cLo)) (.bkz (.base ⟨.wide, 0⟩))
        hcLoP trivial hw0P (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
        ((r12 .x18 (by decide)).trans r11_18) r12_20 _ rfl (hlen_lo.trans hL_wide)
      have h29_13 : t13.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres13.registers .x29 (Or.inl rfl)).trans
          ((r12 .x29 (by decide)).trans ((r11 .x29 (by decide) (by decide)).trans ((r10 .x29).trans h29_9)))
      have h30_13 : t13.getReg .x30 = st.getReg .x30 :=
        (hres13.registers .x30 (Or.inr rfl)).trans
          ((r12 .x30 (by decide)).trans ((r11 .x30 (by decide) (by decide)).trans ((r10 .x30).trans h30_9)))
      have hTmp0_13 : t13.getMem (slotAddress heap SLOT_TMP0) = BitVec.ofNat 64 (pos + j) :=
        (hres13.controls SLOT_TMP0 (by unfold SLOT_TMP0; decide)).trans
          ((getMem_of_mem_eq (m12.trans m11) _).trans ((hsl10 SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by decide)).trans
            ((getMem_of_mem_eq (m9.trans m8) _).trans (hTmp0_7.trans h6_21))))
      have hTmp1_13 : t13.getMem (slotAddress heap SLOT_TMP1) = BitVec.ofNat 64 (stop - j) :=
        (hres13.controls SLOT_TMP1 (by unfold SLOT_TMP1; decide)).trans
          ((getMem_of_mem_eq (m12.trans m11) _).trans (hTmp1_10.trans h9_23))
      -- `6460..6492`: copy `cHi → cLo`
      obtain ⟨t14, c14, pc14, m14, r14_23, r14⟩ := ex_load_slot (slot := SLOT_TMP1) (by omega) .x23 (by decide) (by unfold SLOT_TMP1; decide)
        (codeSlice_at_eq sl.q18 1 (by decide) rfl) t13 hres13.pc h29_13 acc.toBkz
      obtain ⟨t15, c15, pc15, m15, r15_18, r15⟩ := ex_loadCellPtrReg (by omega) .x18 .x23
        (by decide) (by decide) (by decide) (by decide) (by decide)
        Kind.determinant.base Kind.determinant.stride (by decide) (by decide)
        sl.q19 t14 pc14 ((r14 .x29 (by decide)).trans h29_13) (r14_23.trans hTmp1_13)
      obtain ⟨t16, c16, pc16, m16, r16_21, r16⟩ := ex_load_slot (slot := SLOT_TMP0) (by omega) .x21 (by decide) (by unfold SLOT_TMP0; decide)
        (codeSlice_at_eq sl.q20 0 (by decide) rfl) t15 pc15
        ((r15 .x29 (by decide) (by decide)).trans ((r14 .x29 (by decide)).trans h29_13)) acc.toBkz
      obtain ⟨t17, c17, pc17, m17, r17_20, r17⟩ := ex_loadCellPtrReg (by omega) .x20 .x21
        (by decide) (by decide) (by decide) (by decide) (by decide)
        Kind.determinant.base Kind.determinant.stride (by decide) (by decide)
        sl.q21 t16 pc16 ((r16 .x29 (by decide)).trans ((r15 .x29 (by decide) (by decide)).trans ((r14 .x29 (by decide)).trans h29_13)))
        (r16_21.trans ((getMem_of_mem_eq (m15.trans m14) _).trans hTmp0_13))
      have hm13_17 : t17.mem = t13.mem := m17.trans (m16.trans (m15.trans m14))
      have hreal17 := hres13.realizes.of_mem_eq hm13_17
      have hlen_hi : Digit32Cell.usedLength t17 (cHi.pointer heap) ≤ L := by
        apply hreal17.usedLength_le_base cHi hcHiP hLpos
        have hne : AnyCell.base cHi ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; dsimp [cHi] at h; cases h
        simp only [updateBkzCells, updateMap, hne, ↓reduceIte]
        have hstj : pos + (s - j) = stop - j := by omega
        have hb := hDetBound (s - j) (by omega); rw [hstj] at hb
        exact hC_hi.symm ▸ hb
      obtain ⟨t18, hres18, _⟩ := w3_call_copy (by omega) (codeSlice_at_eq sl.q22 0 (by decide) rfl)
        t17 pc17 hreal17 acc (.bkz (.base cHi)) (.bkz (.base cLo))
        hcHiP trivial hcLoP (fun h => hcNe (AnyCell.base.inj (W3AnyCell.bkz.inj h)))
        ((r17 .x18 (by decide) (by decide)).trans ((r16 .x18 (by decide)).trans r15_18))
        r17_20 _ rfl (hlen_hi.trans hL_det)
      have h29_18 : t18.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres18.registers .x29 (Or.inl rfl)).trans
          ((r17 .x29 (by decide) (by decide)).trans ((r16 .x29 (by decide)).trans
            ((r15 .x29 (by decide) (by decide)).trans ((r14 .x29 (by decide)).trans h29_13))))
      have h30_18 : t18.getReg .x30 = st.getReg .x30 :=
        (hres18.registers .x30 (Or.inr rfl)).trans
          ((r17 .x30 (by decide) (by decide)).trans ((r16 .x30 (by decide)).trans
            ((r15 .x30 (by decide) (by decide)).trans ((r14 .x30 (by decide)).trans h30_13))))
      -- `6493..6517`: copy `wide[0] → cHi`
      obtain ⟨t19, c19, pc19, m19, r19_18, r19⟩ := ex_loadCellPtrConst (by omega) .x18
        (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (by decide) sl.q23 t18 hres18.pc h29_18
      obtain ⟨t20, c20, pc20, m20, r20_23, r20⟩ := ex_load_slot (slot := SLOT_TMP1) (by omega) .x23 (by decide) (by unfold SLOT_TMP1; decide)
        (codeSlice_at_eq sl.q24 0 (by decide) rfl) t19 pc19 ((r19 .x29 (by decide)).trans h29_18) acc.toBkz
      have hTmp1_18 : t18.getMem (slotAddress heap SLOT_TMP1) = BitVec.ofNat 64 (stop - j) :=
        (hres18.controls SLOT_TMP1 (by unfold SLOT_TMP1; decide)).trans ((getMem_of_mem_eq hm13_17 _).trans hTmp1_13)
      obtain ⟨t21, c21, pc21, m21, r21_20, r21⟩ := ex_loadCellPtrReg (by omega) .x20 .x23
        (by decide) (by decide) (by decide) (by decide) (by decide)
        Kind.determinant.base Kind.determinant.stride (by decide) (by decide)
        sl.q25 t20 pc20 ((r20 .x29 (by decide)).trans ((r19 .x29 (by decide)).trans h29_18))
        (r20_23.trans ((getMem_of_mem_eq m19 _).trans hTmp1_18))
      have hm18_21 : t21.mem = t18.mem := m21.trans (m20.trans m19)
      have hreal21 := hres18.realizes.of_mem_eq hm18_21
      have hlen_w0 : Digit32Cell.usedLength t21 ((Cell.mk .wide 0).pointer heap) ≤ L := by
        apply hreal21.usedLength_le_base ⟨.wide, 0⟩ hw0P hLpos
        simp only [updateBkzCells, updateMap, w3CellVal]
        have hne : AnyCell.base ⟨.wide, 0⟩ ≠ AnyCell.base cLo := by intro h; dsimp [cLo] at h; cases h
        simp only [hne, ↓reduceIte]
        exact hC_lo.symm ▸ hDetBound j (by omega)
      obtain ⟨t22, hres22, _⟩ := w3_call_copy (by omega) (codeSlice_at_eq sl.q26 0 (by decide) rfl)
        t21 pc21 hreal21 acc (.bkz (.base ⟨.wide, 0⟩)) (.bkz (.base cHi))
        hw0P trivial hcHiP (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
        ((r21 .x18 (by decide) (by decide)).trans ((r20 .x18 (by decide)).trans r19_18))
        r21_20 _ rfl (hlen_w0.trans hL_det)
      have h29_22 : t22.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres22.registers .x29 (Or.inl rfl)).trans
          ((r21 .x29 (by decide) (by decide)).trans ((r20 .x29 (by decide)).trans ((r19 .x29 (by decide)).trans h29_18)))
      have h30_22 : t22.getReg .x30 = st.getReg .x30 :=
        (hres22.registers .x30 (Or.inr rfl)).trans
          ((r21 .x30 (by decide) (by decide)).trans ((r20 .x30 (by decide)).trans ((r19 .x30 (by decide)).trans h30_18)))
      have hsl_0_22 : ∀ slot < 64, slot ≠ SLOT_TMP0 → slot ≠ SLOT_TMP1 →
          t22.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) := fun slot hs h1 h2 =>
        (hres22.controls slot hs).trans ((getMem_of_mem_eq hm18_21 _).trans ((hres18.controls slot hs).trans
          ((getMem_of_mem_eq hm13_17 _).trans ((hres13.controls slot hs).trans ((getMem_of_mem_eq (m12.trans m11) _).trans
            ((hsl10 slot hs h2).trans ((getMem_of_mem_eq (m9.trans m8) _).trans
              ((hsl7 slot hs h1).trans (getMem_of_mem_eq (m6.trans (m5.trans (m4.trans hm03))) _)))))))))
      -- `6518..6521`: `j := j + 1; JAL x0 TOG_D_HEAD`
      obtain ⟨t23, c23, pc23, m23, r23_21, r23⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x21 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.q26 1 (by decide) rfl) t22 hres22.pc h29_22 acc.toBkz
      obtain ⟨t24, c24, pc24, m24, r24_21, r24⟩ := ex_addi (by omega) .x21 .x21 (by decide) 1
        (codeSlice_at_eq sl.q26 2 (by decide) rfl) t23 pc23
      have h24_21 : t24.getReg .x21 = BitVec.ofNat 64 (j + 1) := by
        rw [r24_21, r23_21, hsl_0_22 SLOT_U (by unfold SLOT_U; decide) (by decide) (by decide), hU',
            show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      obtain ⟨t25, c25, pc25, hreal25, hU25, hsl25, r25⟩ := ex_w3_store_slot (slot := SLOT_U) (by omega) .x21
        (by unfold SLOT_U; decide) (codeSlice_at_eq sl.q26 3 (by decide) rfl)
        t24 pc24 ((r24 .x29 (by decide)).trans ((r23 .x29 (by decide)).trans h29_22))
        (hres22.realizes.of_mem_eq (m24.trans m23)) acc
      obtain ⟨t26, c26, pc26, m26, r26⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_TOG_D_HEAD; omega)
        (codeSlice_at_eq sl.q26 4 (by decide) rfl) t25 pc25
      let cm0 := updateBkzCells curC (.bkz (.base ⟨.wide, 0⟩)) (w3CellVal curC w3CellsA (.bkz (.base cLo)))
      let cm1 := updateBkzCells cm0 (.bkz (.base cLo)) (w3CellVal cm0 w3CellsA (.bkz (.base cHi)))
      let curC1 := updateBkzCells cm1 (.bkz (.base cHi)) (w3CellVal cm1 w3CellsA (.bkz (.base ⟨.wide, 0⟩)))
      have hC1_lo : curC1 (.base cLo) = cells (.base cHi) := by
        have hne1 : AnyCell.base cLo ≠ AnyCell.base cHi := fun h => hcNe (AnyCell.base.inj h)
        have hne2 : AnyCell.base cHi ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        simp [curC1, cm1, cm0, updateBkzCells, updateMap, w3CellVal, hne1, hne2]; exact hC_hi
      have hC1_hi : curC1 (.base cHi) = cells (.base cLo) := by
        have hne1 : AnyCell.base ⟨.wide, 0⟩ ≠ AnyCell.base cLo := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        simp [curC1, cm1, cm0, updateBkzCells, updateMap, w3CellVal, hne1]; exact hC_lo
      have hC1_oth : ∀ ac, ac ≠ .base cLo → ac ≠ .base cHi → ac ≠ .base ⟨.wide, 0⟩ → curC1 ac = curC ac := by
        intro ac h1 h2 h3; simp [curC1, cm1, cm0, updateBkzCells, updateMap, h1, h2, h3]
      have hsl_0_26 : ∀ slot < 64, slot ≠ SLOT_U → slot ≠ SLOT_TMP0 → slot ≠ SLOT_TMP1 →
          t26.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) := fun slot hs h1 h2 h3 =>
        (getMem_of_mem_eq m26 _).trans ((hsl25 slot hs h1).trans ((getMem_of_mem_eq (m24.trans m23) _).trans (hsl_0_22 slot hs h2 h3)))
      have hOrig1 : ∀ j', j + 1 ≤ j' → j' < lim →
          curC1 (.base ⟨.determinant, pos + j'⟩) = cells (.base ⟨.determinant, pos + j'⟩) ∧
          curC1 (.base ⟨.determinant, stop - j'⟩) = cells (.base ⟨.determinant, stop - j'⟩) := by
        intro j' hj1 hj2
        have ⟨h1, h2⟩ := hOrig j' (by omega) hj2
        have hne1 : AnyCell.base ⟨.determinant, pos + j'⟩ ≠ .base cLo := by intro h; injection h with h'; injection h'; omega
        have hne2 : AnyCell.base ⟨.determinant, pos + j'⟩ ≠ .base cHi := by
          intro h; injection h with h'; injection h'; dsimp [cHi, lim, s] at *; omega
        have hne3 : AnyCell.base ⟨.determinant, stop - j'⟩ ≠ .base cLo := by
          intro h; injection h with h'; injection h'; dsimp [cLo, lim, s] at *; omega
        have hne4 : AnyCell.base ⟨.determinant, stop - j'⟩ ≠ .base cHi := by intro h; injection h with h'; injection h'; omega
        exact ⟨(hC1_oth _ hne1 hne2 (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))).trans h1,
               (hC1_oth _ hne3 hne4 (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))).trans h2⟩
      obtain ⟨t27, bs27, bc27, curC2, hc27, hbs27, hbc27, pc27, hreal27, hSw27, hC2_oth, hsl27, h29_27, h30_27⟩ :=
        ih (j + 1) (by omega) curC1 t26 pc26
          ((r26 .x29).trans ((r25 .x29).trans ((r24 .x29 (by decide)).trans ((r23 .x29 (by decide)).trans h29_22))))
          ((hsl_0_26 SLOT_POS (by unfold SLOT_POS; decide) (by decide) (by decide) (by decide)).trans hP')
          ((hsl_0_26 SLOT_STOP (by unfold SLOT_STOP; decide) (by decide) (by decide) (by decide)).trans hSt')
          ((hsl_0_26 SLOT_LIMIT (by unfold SLOT_LIMIT; decide) (by decide) (by decide) (by decide)).trans hLm')
          ((getMem_of_mem_eq m26 _).trans (hU25.trans h24_21)) (hreal25.of_mem_eq m26) hOrig1
      have hcps_step := ((((((((((((((((((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans c10).trans c11).trans c12).trans hres13.execution).trans c14).trans c15).trans c16).trans c17).trans hres18.execution).trans c19).trans c20).trans c21).trans hres22.execution).trans c23).trans c24).trans c25).trans c26
      dsimp only [W3AnyCell.pointer, AnyCell.pointer] at hcps_step
      have hfuel_d : (fuel + 1) * (18 * L + 160) = fuel * (18 * L + 160) + (18 * L + 160) := by ring
      refine ⟨t27, _, _, curC2, hcps_step.trans hc27, by omega, by omega, pc27, hreal27, ?_, ?_,
        fun slot hs h1 h2 h3 => (hsl27 slot hs h1 h2 h3).trans (hsl_0_26 slot hs h1 h2 h3),
        h29_27, h30_27.trans ((r26 .x30).trans ((r25 .x30).trans ((r24 .x30 (by decide)).trans ((r23 .x30 (by decide)).trans h30_22))))⟩
      · intro j' hj1 hj2
        by_cases heq : j' = j
        · subst heq
          refine ⟨(hC2_oth (.base cLo) (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)) (fun j2 hj2a hj2b => ⟨by
              intro h; injection h with h'; injection h'; omega,
              by intro h; injection h with h'; injection h'; dsimp [cLo, lim, s] at *; omega⟩)).trans hC1_lo,
            (hC2_oth (.base cHi) (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)) (fun j2 hj2a hj2b => ⟨by
              intro h; injection h with h'; injection h'; dsimp [cHi, lim, s] at *; omega,
              by intro h; injection h with h'; injection h'; omega⟩)).trans hC1_hi⟩
        · exact hSw27 j' (by omega) hj2
      · intro ac hnw hne
        exact (hC2_oth ac hnw fun j2 hj2a hj2b => hne j2 (by omega) hj2b).trans
          (hC1_oth ac (hne j le_rfl hjl).1 (hne j le_rfl hjl).2 hnw)
  -- Run Phase 2 (`det` reversal) from `sb5` (`j = 0`)
  have hOrigDet : ∀ j', 0 ≤ j' → j' < lim →
      cellsA (.base ⟨.determinant, pos + j'⟩) = cells (.base ⟨.determinant, pos + j'⟩) ∧
      cellsA (.base ⟨.determinant, stop - j'⟩) = cells (.base ⟨.determinant, stop - j'⟩) := fun j' _ _ =>
    ⟨hCA_oth _ (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)) (fun _ _ _ _ _ h => by cases h),
     hCA_oth _ (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)) (fun _ _ _ _ _ h => by cases h)⟩
  have hsl_0_b5 : ∀ slot < 64, slot ≠ SLOT_U → slot ≠ SLOT_R → slot ≠ SLOT_LIMIT →
      slot ≠ SLOT_TMP0 → slot ≠ SLOT_TMP1 → slot ≠ SLOT_W3_TMP3 →
      sb5.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot) := fun slot hs h1 h2 h3 h4 h5 h6 =>
    (hslb5 slot hs h1).trans ((hslb4 slot hs h3).trans ((getMem_of_mem_eq (hmb3.trans (hmb2.trans hmb1)) _).trans
      ((hslA slot hs h1 h2 h4 h5).trans (hsl_0_p3 slot hs h6 h2))))
  have hRet_b5 : sb5.getMem (slotAddress heap SLOT_W3_TMP3) = pcAt retIdx :=
    (hslb5 SLOT_W3_TMP3 (by unfold SLOT_W3_TMP3; decide) (by decide)).trans
      ((hslb4 SLOT_W3_TMP3 (by unfold SLOT_W3_TMP3; decide) (by decide)).trans
        ((getMem_of_mem_eq (hmb3.trans (hmb2.trans hmb1)) _).trans
          ((hslA SLOT_W3_TMP3 (by unfold SLOT_W3_TMP3; decide) (by decide) (by decide) (by decide) (by decide)).trans hRet_p3)))
  obtain ⟨stB, bsB, bcB, cellsB, hcB, hbsB, hbcB, hpcB, hrealB, hSwB, hCB_oth, hslB, h29_B, h30_B⟩ :=
    hDetLoop lim 0 (by omega) cellsA sb5 hpcb5 h29_b5
      ((hsl_0_b5 SLOT_POS (by unfold SLOT_POS; decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPos)
      ((hsl_0_b5 SLOT_STOP (by unfold SLOT_STOP; decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hStop)
      ((hslb5 SLOT_LIMIT (by unfold SLOT_LIMIT; decide) (by decide)).trans (hLim4.trans hb3_21))
      (hU5.trans (MachineState.getReg_x0 sb4)) hrealb5 hOrigDet
  -- Epilogue `6522..6523`: `LD x1 x29 488; JALR x0 x1 0`
  obtain ⟨stR1, hcR1, hpcR1, hmR1, hrR1_1, hrR1⟩ := ex_load_slot (slot := SLOT_W3_TMP3) (by omega) .x1 (by decide) (by unfold SLOT_W3_TMP3; decide)
    (codeSlice_at_eq sl.q26 5 (by decide) rfl) stB hpcB h29_B acc.toBkz
  have hR1_x1 : stR1.getReg .x1 = pcAt retIdx :=
    hrR1_1.trans ((hslB SLOT_W3_TMP3 (by unfold SLOT_W3_TMP3; decide) (by decide) (by decide) (by decide)).trans hRet_b5)
  obtain ⟨stR2, hcR2, hpcR2, hmR2, hrR2⟩ := ex_jalr_x1 (by omega) hret
    (codeSlice_at_eq sl.q26 6 (by decide) rfl) stR1 hpcR1 hR1_x1
  have hbnw : BaseNonWideEq (toggleBaseCells cfg pos stop cells w3Cells) cellsB := by
    intro c hnw
    rcases c with ⟨kind, idx⟩
    cases kind with
    | wide => exact absurd rfl hnw
    | determinant =>
      dsimp only [toggleBaseCells]
      by_cases h : pos ≤ idx ∧ idx ≤ stop
      · rw [ite_eq_left h]
        let j := idx - pos
        by_cases hjl : j < lim
        · have h1 := (hSwB j (Nat.zero_le _) hjl).1
          rw [show pos + j = idx by dsimp [j]; omega, show stop - j = stop - (idx - pos) by rfl] at h1
          exact h1
        · by_cases hjh : s - j < lim
          · have h2 := (hSwB (s - j) (Nat.zero_le _) hjh).2
            rw [show stop - (s - j) = idx by dsimp [s, j]; omega,
                show pos + (s - j) = stop - (idx - pos) by dsimp [s, j]; omega] at h2
            exact h2
          · -- Even `s = 2*lim`, `j = lim`: midpoint untouched (`pos + lim = stop - lim`)!
            have hmid : stop - j = idx := by dsimp [lim, s, j] at *; omega
            rw [hmid]
            refine (hCB_oth _ (by intro h'; cases h') (fun j' _ hj' => ⟨(by
              intro h'; injection h' with h1; injection h1; dsimp [lim, s, j] at *; omega),
              (by intro h'; injection h' with h1; injection h1; dsimp [lim, s, j] at *; omega)⟩)).trans ?_
            exact hCA_oth _ (by intro h'; cases h') (fun _ _ _ _ _ h' => by cases h')
      · rw [ite_eq_right h]
        refine (hCB_oth _ (by intro h'; cases h') (fun j' _ hj' => ⟨(by
          intro h'; injection h' with h1; injection h1; omega),
          (by intro h'; injection h' with h1; injection h1; omega)⟩)).trans ?_
        exact hCA_oth _ (by intro h'; cases h') (fun _ _ _ _ _ h' => by cases h')
    | nu =>
      have hcb := hCB_oth (.base ⟨.nu, idx⟩) (by intro h; cases h) (fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩)
      rw [hcb]; dsimp only [toggleBaseCells]
      by_cases h : pos ≤ idx % 1024 ∧ idx % 1024 < idx / 1024 ∧ idx / 1024 < stop
      · rw [ite_eq_left h]
        let r' := idx / 1024 - pos
        let u' := idx % 1024 - pos
        have hidx : 1024 * (pos + r') + (pos + u') = idx := by
          have := Nat.div_add_mod idx 1024; dsimp [r', u']; omega
        have hsw := (hSwA r' u' (by dsimp [r']; omega) (by dsimp [r', u']; omega) (by dsimp [r', s]; omega)).1
        rw [hidx] at hsw
        rw [hsw]
        congr 1; congr 1
        have h1 : s - 1 - u' = stop - 1 - idx % 1024 := by dsimp [s, u']; omega
        have h2 : s - 1 - r' = stop - 1 - idx / 1024 := by dsimp [s, r']; omega
        rw [h1, h2]
      · rw [ite_eq_right h]
        exact hCA_oth _ (by intro h'; cases h') (fun r' u' _ hur hrs h' => by
          injection h' with h1; injection h1 with _ hidx
          have hpu : pos + u' < 1024 := by omega
          have hd : idx / 1024 = pos + r' := by
            rw [hidx, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hpu, Nat.add_zero]
          have hm : idx % 1024 = pos + u' := by
            rw [hidx, Nat.mul_add_mod, Nat.mod_eq_of_lt hpu]
          omega)
    | _ =>
      refine (hCB_oth _ (by intro h; cases h) (fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩)).trans ?_
      exact hCA_oth _ (by intro h; cases h) (fun _ _ _ _ _ h => by cases h)
  have hlim_le : lim ≤ s := by dsimp [lim]; omega
  have hmul_s : (s - 1) * (s * (18 * L + 180) + 20) ≤ s * s * (18 * L + 220) := by
    have h1 : (s - 1) * (s * (18 * L + 180) + 20) ≤ s * (s * (18 * L + 180) + 20) := Nat.mul_le_mul_right _ (by omega)
    have h2 : s * (s * (18 * L + 180) + 20) = s * s * (18 * L + 180) + 20 * s := by ring
    have hs2 : s ≤ s * s := Nat.le_mul_self s
    have h3 : 20 * s ≤ 40 * (s * s) := by omega
    have h4 : s * s * (18 * L + 180) + 40 * (s * s) = s * s * (18 * L + 220) := by ring
    omega
  have hmul_d : lim * (18 * L + 160) ≤ s * (18 * L + 220) :=
    Nat.mul_le_mul hlim_le (by omega)
  have hreal_fin := hrealB.of_mem_eq (hmR2.trans hmR1)
  rw [hw3A_eq] at hreal_fin
  have h30_sb5 : sb5.getReg .x30 = s0.getReg .x30 :=
    (hrb5 .x30).trans ((hrb4 .x30).trans ((hrb3 .x30 (by decide)).trans ((hrb2 .x30 (by decide)).trans
      ((hrb1 .x30 (by decide)).trans (h30_A.trans h30_p3)))))
  have hcps_all := (((((((((hcp1.trans hcp2).trans hcp3).trans hcA).trans hcb1).trans hcb2).trans hcb3).trans hcb4).trans hcb5).trans hcB).trans (hcR1.trans hcR2)
  refine ⟨stR2, _, _, cellsB, hcps_all,
    by unfold blk37CyclesBound; dsimp only [s] at hmul_s hmul_d hbsA hbsB ⊢; omega,
    by unfold blk37CyclesBound; dsimp only [s] at hmul_s hmul_d hbcA hbcB ⊢; omega,
    hpcR2, hreal_fin, hbnw,
    fun c => (hCB_oth (.bkz c) (by intro h; cases h) (fun _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩)).trans
      (hCA_oth (.bkz c) (by intro h; cases h) (fun _ _ _ _ _ h => by cases h)),
    ?_,
    (getMem_of_mem_eq (hmR2.trans hmR1) _).trans ((hslB SLOT_W3_TMP2 (by unfold SLOT_W3_TMP2; decide) (by decide) (by decide) (by decide)).trans
      (hsl_0_b5 SLOT_W3_TMP2 (by unfold SLOT_W3_TMP2; decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))),
    (hrR2 .x29).trans ((hrR1 .x29 (by decide)).trans h29_B),
    (hrR2 .x30).trans ((hrR1 .x30 (by decide)).trans (h30_B.trans h30_sb5))⟩
  intro slot hsl
  have hs64 : slot < 64 := by omega
  have hneU : slot ≠ SLOT_U := by unfold SLOT_U; omega
  have hneR : slot ≠ SLOT_R := by unfold SLOT_R; omega
  have hneLm : slot ≠ SLOT_LIMIT := by unfold SLOT_LIMIT; omega
  have hneT0 : slot ≠ SLOT_TMP0 := by unfold SLOT_TMP0; omega
  have hneT1 : slot ≠ SLOT_TMP1 := by unfold SLOT_TMP1; omega
  have hneT3 : slot ≠ SLOT_W3_TMP3 := by unfold SLOT_W3_TMP3; omega
  exact (getMem_of_mem_eq (hmR2.trans hmR1) _).trans ((hslB slot hs64 hneU hneT0 hneT1).trans
    (hsl_0_b5 slot hs64 hneU hneR hneLm hneT0 hneT1 hneT3))

/-! ## Section 3: `blk36_dualBackSub_at` (`IDX_W3_DUAL_PREP = 6004..6296`) -/

def blk36CyclesBound (s L : Nat) : Nat :=
  s * s * s * (14 * L * L + 160 * L + 400) +
  s * s * (Digit32Floor.budget (2 * L + 2) L + 120 * L + 500) +
  blk37CyclesBound s L + 200

/-- Exact `Int.fdiv` equivalence for the `dualNuInt` back-substitution step:
because `D[i - d] > 0` divides `-(∑ W * ν)` with zero remainder, `Int.fdiv = Int.ediv = dualNuInt`! -/
theorem dualNuInt_step_fdiv {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (i : Fin k) (d : Nat) (hd : d + 1 ≤ i.val) :
    (-(∑ t : Fin (d + 1),
      dualNuInt B i t.val (by omega) *
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs B)
          ⟨i.val - t.val, by omega⟩ ⟨i.val - (d + 1), by omega⟩)).fdiv
      (Hex.GramSchmidt.Int.gramDet B (i.val - d) (by omega) : Int) =
    dualNuInt B i (d + 1) hd := by
  let num : Int := -(∑ t : Fin (d + 1),
    dualNuInt B i t.val (by omega) *
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs B)
        ⟨i.val - t.val, by omega⟩ ⟨i.val - (d + 1), by omega⟩)
  let Dj1 : Int := (Hex.GramSchmidt.Int.gramDet B (i.val - d) (by omega) : Int)
  have hDj1_pos : 0 < Dj1 := by
    dsimp only [Dj1]; exact_mod_cast gramDet_pos_all B hind (i.val - d) (by omega)
  have hnum_eq : num = dualNuInt B i (d + 1) hd * Dj1 := by
    have hnumQ : (num : ℚ) = (dualNuInt B i (d + 1) hd : ℚ) * (Dj1 : ℚ) := by
      have hih : ∀ t : Fin (d + 1),
          (dualNuInt B i t.val (by omega) : ℚ) =
            (Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : ℚ) *
              gsoInv B i ⟨i.val - t.val, by omega⟩ :=
        fun t => dualNuInt_eq_gramDet_mul_gsoInv B hind i t.val (by omega)
      have hsc : ∀ t : Fin (d + 1),
          ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs B)
            ⟨i.val - t.val, by omega⟩ ⟨i.val - (d + 1), by omega⟩ : Int) : ℚ) =
            (Dj1 : ℚ) * gsoCoeffMat B ⟨i.val - t.val, by omega⟩ ⟨i.val - (d + 1), by omega⟩ := by
        intro t
        have h1 := Hex.GramSchmidt.Int.scaledCoeffs_eq B (i.val - t.val) (i.val - (d + 1)) (by omega) (by omega)
        have hdet_eq : Hex.GramSchmidt.Int.gramDet B (i.val - (d + 1) + 1) (by omega) =
            Hex.GramSchmidt.Int.gramDet B (i.val - d) (by omega) :=
          Hex.GramSchmidt.Int.gramDet_subst_val B _ _ _ _ (by omega)
        have hDj1_cast : (Dj1 : ℚ) = (Hex.GramSchmidt.Int.gramDet B (i.val - (d + 1) + 1) (by omega) : ℚ) := by
          simp only [Dj1, Int.cast_natCast, hdet_eq]
        rw [hDj1_cast]; exact h1
      have hinv_rec : gsoInv B i ⟨i.val - (d + 1), by omega⟩ =
          -(∑ t : Fin (d + 1), gsoInv B i ⟨i.val - t.val, by omega⟩ *
              gsoCoeffMat B ⟨i.val - t.val, by omega⟩ ⟨i.val - (d + 1), by omega⟩) := by
        have hrec_eq : ∀ (a b : Nat) (ha : a ≤ i.val) (hb : b ≤ i.val), a = b →
            gsoInvRec (gsoCoeffMat B) i a ha = gsoInvRec (gsoCoeffMat B) i b hb := by
          rintro a _ _ _ rfl; rfl
        unfold gsoInv
        rw [dite_eq_left (by dsimp; omega)]
        rw [hrec_eq (i.val - (i.val - (d + 1))) (d + 1) (by omega) (by omega) (by omega), gsoInvRec]
        congr 1; refine Finset.sum_congr rfl fun t _ => ?_
        rw [dite_eq_left (by dsimp; omega)]
        congr 1; exact (hrec_eq (i.val - (i.val - t.val)) t.val (by omega) (by omega) (by omega)).symm
      rw [dualNuInt_eq_gramDet_mul_gsoInv B hind i (d + 1) hd, hinv_rec]
      simp only [num, Int.cast_neg, Int.cast_sum, Int.cast_mul]
      calc -(∑ t : Fin (d + 1), (dualNuInt B i t.val (by omega) : ℚ) *
              ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs B)
                ⟨i.val - t.val, by omega⟩ ⟨i.val - (d + 1), by omega⟩ : Int) : ℚ))
          = -(∑ t : Fin (d + 1),
              ((Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : ℚ) *
                gsoInv B i ⟨i.val - t.val, by omega⟩) *
              ((Dj1 : ℚ) * gsoCoeffMat B ⟨i.val - t.val, by omega⟩ ⟨i.val - (d + 1), by omega⟩)) :=
            congrArg Neg.neg (Finset.sum_congr rfl fun t _ => by rw [hih t, hsc t])
        _ = ((Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : ℚ) *
              -(∑ t : Fin (d + 1), gsoInv B i ⟨i.val - t.val, by omega⟩ *
                gsoCoeffMat B ⟨i.val - t.val, by omega⟩ ⟨i.val - (d + 1), by omega⟩)) * (Dj1 : ℚ) := by
            rw [mul_neg, neg_mul, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun t _ => by ring
    exact_mod_cast hnumQ
  exact fdiv_eq_of_mul_eq hDj1_pos hnum_eq

private structure Blk36Slices (cfg : BkzConfig) : Prop where
  p0  : CodeSlice (bkzImage cfg) 6004 [.SD .x29 .x0 432, .LD .x21 .x29 432, .LD .x22 .x29 408,
          .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6008 IDX_W3_DBS_U_EXIT),
          .LD .x21 .x29 392, .LD .x22 .x29 432, .ADD .x21 .x21 .x22]
  p1  : CodeSlice (bkzImage cfg) 6012 (loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride)
  p2  : CodeSlice (bkzImage cfg) 6027 [.LD .x22 .x29 432]
  p3  : CodeSlice (bkzImage cfg) 6028 (loadConst5 .x31 (dualNuDim cfg))
  p4  : CodeSlice (bkzImage cfg) 6033 [.MUL .x31 .x22 .x31, .ADD .x24 .x31 .x22]
  p5  : CodeSlice (bkzImage cfg) 6035 (loadCellPtrReg .x20 .x24 (W3CellKind.w3DualNu.base cfg) (W3CellKind.w3DualNu.stride cfg))
  p6  : CodeSlice (bkzImage cfg) 6050 [.JAL .x1 (jalOff 6050 LEAF_COPY), .SD .x29 .x0 496,
          .LD .x21 .x29 496, .LD .x22 .x29 432, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6055 IDX_W3_DBS_I_EXIT),
          .LD .x21 .x29 432, .LD .x22 .x29 496, .ADDI .x21 .x21 (-1), .SUB .x21 .x21 .x22, .SD .x29 .x21 464]
  p7  : CodeSlice (bkzImage cfg) 6061 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0)
  p8  : CodeSlice (bkzImage cfg) 6069 [.ADDI .x10 .x0 0, .JAL .x1 (jalOff 6070 LEAF_SET_SMALL),
          .LD .x21 .x29 464, .ADDI .x21 .x21 1, .SD .x29 .x21 440,
          .LD .x22 .x29 432, .ADDI .x22 .x22 1, .SD .x29 .x22 456,
          .LD .x21 .x29 440, .LD .x22 .x29 456, .BLTU .x21 .x22 8, .JAL .x0 (jalOff 6080 IDX_W3_DBS_T_EXIT),
          .LD .x21 .x29 432, .LD .x22 .x29 440]
  p9  : CodeSlice (bkzImage cfg) 6083 (loadConst5 .x31 (dualNuDim cfg))
  p10 : CodeSlice (bkzImage cfg) 6088 [.MUL .x31 .x21 .x31, .ADD .x24 .x31 .x22]
  p11 : CodeSlice (bkzImage cfg) 6090 (loadCellPtrReg .x18 .x24 (W3CellKind.w3DualNu.base cfg) (W3CellKind.w3DualNu.stride cfg))
  p12 : CodeSlice (bkzImage cfg) 6105 [.LD .x21 .x29 392, .LD .x22 .x29 440, .ADD .x22 .x21 .x22,
          .LD .x23 .x29 464, .ADD .x23 .x21 .x23]
  p13 : CodeSlice (bkzImage cfg) 6110 (matrixIdx .x24 .x22 .x23)
  p14 : CodeSlice (bkzImage cfg) 6112 (loadCellPtrReg .x19 .x24 Kind.nu.base Kind.nu.stride)
  p15 : CodeSlice (bkzImage cfg) 6127 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1)
  p16 : CodeSlice (bkzImage cfg) 6135 [.JAL .x1 (jalOff 6135 LEAF_MUL)]
  p17 : CodeSlice (bkzImage cfg) 6136 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0)
  p18 : CodeSlice (bkzImage cfg) 6144 (loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 1)
  p19 : CodeSlice (bkzImage cfg) 6152 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2)
  p20 : CodeSlice (bkzImage cfg) 6160 [.JAL .x1 (jalOff 6160 LEAF_ADD)]
  p21 : CodeSlice (bkzImage cfg) 6161 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 2)
  p22 : CodeSlice (bkzImage cfg) 6169 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0)
  p23 : CodeSlice (bkzImage cfg) 6177 [.JAL .x1 (jalOff 6177 LEAF_COPY), .LD .x21 .x29 440,
          .ADDI .x21 .x21 1, .SD .x29 .x21 440, .JAL .x0 (jalOff 6181 IDX_W3_DBS_T_HEAD)]
  p24 : CodeSlice (bkzImage cfg) 6182 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1)
  p25 : CodeSlice (bkzImage cfg) 6190 [.ADDI .x10 .x0 0, .JAL .x1 (jalOff 6191 LEAF_SET_SMALL)]
  p26 : CodeSlice (bkzImage cfg) 6192 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1)
  p27 : CodeSlice (bkzImage cfg) 6200 (loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0)
  p28 : CodeSlice (bkzImage cfg) 6208 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2)
  p29 : CodeSlice (bkzImage cfg) 6216 [.JAL .x1 (jalOff 6216 LEAF_SUB)]
  p30 : CodeSlice (bkzImage cfg) 6217 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 2)
  p31 : CodeSlice (bkzImage cfg) 6225 [.LD .x21 .x29 392, .LD .x22 .x29 464, .ADD .x21 .x21 .x22, .ADDI .x21 .x21 1]
  p32 : CodeSlice (bkzImage cfg) 6229 (loadCellPtrReg .x19 .x21 Kind.determinant.base Kind.determinant.stride)
  p33 : CodeSlice (bkzImage cfg) 6244 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 3)
  p34 : CodeSlice (bkzImage cfg) 6252 [.ADDI .x17 .x29 512, .JAL .x1 (jalOff 6253 LEAF_FLOOR)]
  p35 : CodeSlice (bkzImage cfg) 6254 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 3)
  p36 : CodeSlice (bkzImage cfg) 6262 [.LD .x21 .x29 432, .LD .x22 .x29 464]
  p37 : CodeSlice (bkzImage cfg) 6264 (loadConst5 .x31 (dualNuDim cfg))
  p38 : CodeSlice (bkzImage cfg) 6269 [.MUL .x31 .x21 .x31, .ADD .x24 .x31 .x22]
  p39 : CodeSlice (bkzImage cfg) 6271 (loadCellPtrReg .x20 .x24 (W3CellKind.w3DualNu.base cfg) (W3CellKind.w3DualNu.stride cfg))
  p40 : CodeSlice (bkzImage cfg) 6286 [.JAL .x1 (jalOff 6286 LEAF_COPY),
          .LD .x21 .x29 496, .ADDI .x21 .x21 1, .SD .x29 .x21 496, .JAL .x0 (jalOff 6290 IDX_W3_DBS_I_HEAD),
          .LD .x21 .x29 432, .ADDI .x21 .x21 1, .SD .x29 .x21 432, .JAL .x0 (jalOff 6294 IDX_W3_DBS_U_HEAD),
          .JAL .x1 (jalOff 6295 LEAF_DUAL_TOGGLE), .JAL .x0 (jalOff 6296 IDX_COMPUTE_WEIGHTS)]

private theorem blk36Slices (cfg : BkzConfig) (hw3 : cfg.w3Mode = true) : Blk36Slices cfg := by
  have hb := (w3BlockSlices cfg hw3).b36
  unfold blk36_dualBackSub at hb
  have ⟨p0, hb⟩ := hb.seq_cons_eq (next := 6012) (by unfold IDX_W3_DUAL_PREP; rfl)
  have ⟨p1, hb⟩ := hb.seq_cons_eq (next := 6027) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨p2, hb⟩ := hb.seq_cons_eq (next := 6028) (by simp)
  have ⟨p3, hb⟩ := hb.seq_cons_eq (next := 6033) (by simp [loadConst5])
  have ⟨p4, hb⟩ := hb.seq_cons_eq (next := 6035) (by simp)
  have ⟨p5, hb⟩ := hb.seq_cons_eq (next := 6050) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨p6, hb⟩ := hb.seq_cons_eq (next := 6061) (by simp)
  have ⟨p7, hb⟩ := hb.seq_cons_eq (next := 6069) (by simp [loadCellPtrConst, loadConst7, seq])
  have ⟨p8, hb⟩ := hb.seq_cons_eq (next := 6083) (by simp)
  have ⟨p9, hb⟩ := hb.seq_cons_eq (next := 6088) (by simp [loadConst5])
  have ⟨p10, hb⟩ := hb.seq_cons_eq (next := 6090) (by simp)
  have ⟨p11, hb⟩ := hb.seq_cons_eq (next := 6105) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨p12, hb⟩ := hb.seq_cons_eq (next := 6110) (by simp)
  have ⟨p13, hb⟩ := hb.seq_cons_eq (next := 6112) (by simp [matrixIdx])
  have ⟨p14, hb⟩ := hb.seq_cons_eq (next := 6127) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨p15, hb⟩ := hb.seq_cons_eq (next := 6135) (by simp [loadCellPtrConst, loadConst7, seq])
  have ⟨p16, hb⟩ := hb.seq_cons_eq (next := 6136) (by simp)
  have ⟨p17, hb⟩ := hb.seq_cons_eq (next := 6144) (by simp [loadCellPtrConst, loadConst7, seq])
  have ⟨p18, hb⟩ := hb.seq_cons_eq (next := 6152) (by simp [loadCellPtrConst, loadConst7, seq])
  have ⟨p19, hb⟩ := hb.seq_cons_eq (next := 6160) (by simp [loadCellPtrConst, loadConst7, seq])
  have ⟨p20, hb⟩ := hb.seq_cons_eq (next := 6161) (by simp)
  have ⟨p21, hb⟩ := hb.seq_cons_eq (next := 6169) (by simp [loadCellPtrConst, loadConst7, seq])
  have ⟨p22, hb⟩ := hb.seq_cons_eq (next := 6177) (by simp [loadCellPtrConst, loadConst7, seq])
  have ⟨p23, hb⟩ := hb.seq_cons_eq (next := 6182) (by simp)
  have ⟨p24, hb⟩ := hb.seq_cons_eq (next := 6190) (by simp [loadCellPtrConst, loadConst7, seq])
  have ⟨p25, hb⟩ := hb.seq_cons_eq (next := 6192) (by simp)
  have ⟨p26, hb⟩ := hb.seq_cons_eq (next := 6200) (by simp [loadCellPtrConst, loadConst7, seq])
  have ⟨p27, hb⟩ := hb.seq_cons_eq (next := 6208) (by simp [loadCellPtrConst, loadConst7, seq])
  have ⟨p28, hb⟩ := hb.seq_cons_eq (next := 6216) (by simp [loadCellPtrConst, loadConst7, seq])
  have ⟨p29, hb⟩ := hb.seq_cons_eq (next := 6217) (by simp)
  have ⟨p30, hb⟩ := hb.seq_cons_eq (next := 6225) (by simp [loadCellPtrConst, loadConst7, seq])
  have ⟨p31, hb⟩ := hb.seq_cons_eq (next := 6229) (by simp)
  have ⟨p32, hb⟩ := hb.seq_cons_eq (next := 6244) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨p33, hb⟩ := hb.seq_cons_eq (next := 6252) (by simp [loadCellPtrConst, loadConst7, seq])
  have ⟨p34, hb⟩ := hb.seq_cons_eq (next := 6254) (by simp)
  have ⟨p35, hb⟩ := hb.seq_cons_eq (next := 6262) (by simp [loadCellPtrConst, loadConst7, seq])
  have ⟨p36, hb⟩ := hb.seq_cons_eq (next := 6264) (by simp)
  have ⟨p37, hb⟩ := hb.seq_cons_eq (next := 6269) (by simp [loadConst5])
  have ⟨p38, hb⟩ := hb.seq_cons_eq (next := 6271) (by simp)
  have ⟨p39, hb⟩ := hb.seq_cons_eq (next := 6286) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨p40, _⟩ := hb.seq_cons_eq (next := 6297) (by simp)
  exact ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19,
         p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40⟩

/-- Single iteration of the inner `t`-accumulation loop (`6077..6181`) in `blk36_dualBackSub`:
`wide[0] := wide[0] + w3DualNu[u * D + t] * nu[pos + t, pos + v]`. -/
private theorem blk36_t_step {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap L pos stop u v t : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hLpos : 0 < L) (hLLe : L ≤ detLimbBound cfg)
    (hstop : stop ≤ 1024) (hsD : stop - pos ≤ dualNuDim cfg)
    (hvt : v < t) (htu : t ≤ u) (hus : u < stop - pos)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (hLiveW : w3Live ⟨.w3DualNu, u * dualNuDim cfg + t⟩)
    (hAccBound : (cells (.base ⟨.wide, 0⟩)).natAbs < 2 ^ (32 * (2 * L + 1)))
    (hWBound : (w3Cells ⟨.w3DualNu, u * dualNuDim cfg + t⟩).natAbs < 2 ^ (32 * L))
    (hNuBound : (cells (.base ⟨.nu, 1024 * (pos + t) + (pos + v)⟩)).natAbs < 2 ^ (32 * L))
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_DBS_T_HEAD)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hU : s0.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u)
    (hTmp0 : s0.getMem (slotAddress heap SLOT_TMP0) = BitVec.ofNat 64 v)
    (hLim : s0.getMem (slotAddress heap SLOT_LIMIT) = BitVec.ofNat 64 (u + 1))
    (hR : s0.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 t)
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    let prodVal := w3Cells ⟨.w3DualNu, u * dualNuDim cfg + t⟩ * cells (.base ⟨.nu, 1024 * (pos + t) + (pos + v)⟩)
    ∃ st bs bc cells',
      Cps (bkzImage cfg) regions s0 st bs bc ∧
      bs ≤ 14 * L * L + 140 * L + 340 ∧ bc ≤ 14 * L * L + 140 * L + 340 ∧
      st.pc = pcAt IDX_W3_DBS_T_HEAD ∧
      W3Realizes cfg st heap live w3Live cells' w3Cells words w3Words ∧
      cells' (.base ⟨.wide, 0⟩) = cells (.base ⟨.wide, 0⟩) + prodVal ∧
      BaseNonWideEq cells cells' ∧
      (∀ c : BkzCell, cells' (.bkz c) = cells (.bkz c)) ∧
      st.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 (t + 1) ∧
      (∀ slot < 64, slot ≠ SLOT_R → st.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot)) ∧
      st.getReg .x29 = BitVec.ofNat 64 heap ∧
      st.getReg .x30 = s0.getReg .x30 := by
  intro prodVal
  let sl := blk36Slices cfg hw3
  have hL_wide : 2 * L + 2 ≤ Kind.wide.capacity := by
    have h1 := detLimbBound_le_35137 hcfg.2.1; change 2 * L + 2 ≤ 18022400; omega
  let dC : W3Cell := ⟨.w3DualNu, u * dualNuDim cfg + t⟩
  let nuC : Cell := ⟨.nu, 1024 * (pos + t) + (pos + v)⟩
  have hdP : dC.placed cfg := w3DualNu_placed (by omega) (by omega)
  have hNuP : nuC.placed := nu_placed_of_lt (by omega) (by omega)
  have hw0P : (Cell.mk .wide 0).placed := wide_placed_of_lt (by decide)
  have hw1P : (Cell.mk .wide 1).placed := wide_placed_of_lt (by decide)
  have hw2P : (Cell.mk .wide 2).placed := wide_placed_of_lt (by decide)
  -- `6077..6080`: `t < u + 1` falls through to `6081`
  obtain ⟨s1, hc1, hpc1, hm1, hr1_21, hr1⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x21 (by decide) (by unfold SLOT_R; decide)
    (codeSlice_at_eq sl.p8 8 (by decide) rfl) s0 hpc0 h29 acc.toBkz
  obtain ⟨s2, hc2, hpc2, hm2, hr2_22, hr2⟩ := ex_load_slot (slot := SLOT_LIMIT) (by omega) .x22 (by decide) (by unfold SLOT_LIMIT; decide)
    (codeSlice_at_eq sl.p8 9 (by decide) rfl) s1 hpc1 ((hr1 .x29 (by decide)).trans h29) acc.toBkz
  obtain ⟨s3, bs3, hc3, hbs3, hpc3, hm3, hr3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_DBS_T_EXIT; omega)
    .x21 .x22 (codeSlice_at_eq sl.p8 10 (by decide) rfl) (codeSlice_at_eq sl.p8 11 (by decide) rfl) s2 hpc2
  have hlt_tu : (s2.getReg .x21).toNat < (s2.getReg .x22).toNat := by
    rw [hr2 .x21 (by decide), hr1_21, hR, hr2_22, getMem_of_mem_eq hm1 _, hLim]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [ite_eq_left hlt_tu] at hpc3
  have hm03 : s3.mem = s0.mem := hm3.trans (hm2.trans hm1)
  have h29_3 : s3.getReg .x29 = BitVec.ofNat 64 heap :=
    (hr3 .x29).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans h29))
  have h30_3 : s3.getReg .x30 = s0.getReg .x30 :=
    (hr3 .x30).trans ((hr2 .x30 (by decide)).trans (hr1 .x30 (by decide)))
  -- `6081..6104`: load `x18 = dC.pointer`
  obtain ⟨s4, hc4, hpc4, hm4, hr4_21, hr4⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x21 (by decide) (by unfold SLOT_U; decide)
    (codeSlice_at_eq sl.p8 12 (by decide) rfl) s3 hpc3 h29_3 acc.toBkz
  obtain ⟨s5, hc5, hpc5, hm5, hr5_22, hr5⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x22 (by decide) (by unfold SLOT_R; decide)
    (codeSlice_at_eq sl.p8 13 (by decide) rfl) s4 hpc4 ((hr4 .x29 (by decide)).trans h29_3) acc.toBkz
  obtain ⟨s6, hc6, hpc6, hm6, hr6_18, hr6⟩ := ex_w3_dualNu_ptr hcfg (by omega) .x18 .x21 .x22
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    sl.p9 (codeSlice_at_eq sl.p10 0 (by decide) rfl) (codeSlice_at_eq sl.p10 1 (by decide) rfl) sl.p11
    s5 hpc5 ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans h29_3))
    ((hr5 .x21 (by decide)).trans (hr4_21.trans ((getMem_of_mem_eq hm03 _).trans hU)))
    (hr5_22.trans ((getMem_of_mem_eq (hm4.trans hm03) _).trans hR))
  have hm06 : s6.mem = s0.mem := hm6.trans (hm5.trans (hm4.trans hm03))
  have h29_6 : s6.getReg .x29 = BitVec.ofNat 64 heap :=
    (hr6 .x29 (by decide) (by decide) (by decide)).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans h29_3))
  have h30_6 : s6.getReg .x30 = s0.getReg .x30 :=
    (hr6 .x30 (by decide) (by decide) (by decide)).trans ((hr5 .x30 (by decide)).trans ((hr4 .x30 (by decide)).trans h30_3))
  -- `6105..6135`: load `x19 = nuC.pointer`, `x20 = wide[1]`, `LEAF_MUL`
  obtain ⟨s7, hc7, hpc7, hm7, hr7_21, hr7⟩ := ex_load_slot (slot := SLOT_POS) (by omega) .x21 (by decide) (by unfold SLOT_POS; decide)
    (codeSlice_at_eq sl.p12 0 (by decide) rfl) s6 hpc6 h29_6 acc.toBkz
  obtain ⟨s8, hc8, hpc8, hm8, hr8_22, hr8⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x22 (by decide) (by unfold SLOT_R; decide)
    (codeSlice_at_eq sl.p12 1 (by decide) rfl) s7 hpc7 ((hr7 .x29 (by decide)).trans h29_6) acc.toBkz
  obtain ⟨s9, hc9, hpc9, hm9, hr9_22, hr9⟩ := ex_add (by omega) .x22 .x21 .x22 (by decide)
    (codeSlice_at_eq sl.p12 2 (by decide) rfl) s8 hpc8
  have h9_22 : s9.getReg .x22 = BitVec.ofNat 64 (pos + t) := by
    rw [hr9_22, hr8 .x21 (by decide), hr7_21, getMem_of_mem_eq hm06 _, hPos,
        hr8_22, getMem_of_mem_eq (hm7.trans hm06) _, hR, ← BitVec.ofNat_add]
  obtain ⟨s10, hc10, hpc10, hm10, hr10_23, hr10⟩ := ex_load_slot (slot := SLOT_TMP0) (by omega) .x23 (by decide) (by unfold SLOT_TMP0; decide)
    (codeSlice_at_eq sl.p12 3 (by decide) rfl) s9 hpc9
    ((hr9 .x29 (by decide)).trans ((hr8 .x29 (by decide)).trans ((hr7 .x29 (by decide)).trans h29_6))) acc.toBkz
  obtain ⟨s11, hc11, hpc11, hm11, hr11_23, hr11⟩ := ex_add (by omega) .x23 .x21 .x23 (by decide)
    (codeSlice_at_eq sl.p12 4 (by decide) rfl) s10 hpc10
  have h11_23 : s11.getReg .x23 = BitVec.ofNat 64 (pos + v) := by
    rw [hr11_23, hr10 .x21 (by decide), hr9 .x21 (by decide), hr8 .x21 (by decide), hr7_21, getMem_of_mem_eq hm06 _, hPos,
        hr10_23, getMem_of_mem_eq (hm9.trans (hm8.trans (hm7.trans hm06))) _, hTmp0, ← BitVec.ofNat_add]
  obtain ⟨s12, hc12, hpc12, hm12, hr12_24, hr12⟩ := ex_matrixIdx (by omega) .x24 .x22 .x23 (by decide) (by decide)
    (by omega) sl.p13 s11 hpc11 ((hr11 .x22 (by decide)).trans ((hr10 .x22 (by decide)).trans h9_22)) h11_23
  have h29_12 : s12.getReg .x29 = BitVec.ofNat 64 heap :=
    (hr12 .x29 (by decide)).trans ((hr11 .x29 (by decide)).trans ((hr10 .x29 (by decide)).trans
      ((hr9 .x29 (by decide)).trans ((hr8 .x29 (by decide)).trans ((hr7 .x29 (by decide)).trans h29_6)))))
  have h18_12 : s12.getReg .x18 = dC.pointer cfg heap :=
    (hr12 .x18 (by decide)).trans ((hr11 .x18 (by decide)).trans ((hr10 .x18 (by decide)).trans
      ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans ((hr7 .x18 (by decide)).trans hr6_18)))))
  obtain ⟨s13, hc13, hpc13, hm13, hr13_19, hr13⟩ := ex_loadCellPtrReg (by omega) .x19 .x24
    (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.nu.base Kind.nu.stride (by decide) (by decide) sl.p14 s12 hpc12 h29_12 hr12_24
  obtain ⟨s14, hc14, hpc14, hm14, hr14_20, hr14⟩ := ex_loadCellPtrConst (by omega) .x20
    (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (by decide) sl.p15 s13 hpc13
    ((hr13 .x29 (by decide) (by decide)).trans h29_12)
  have hm0_14 : s14.mem = s0.mem :=
    hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans hm06)))))))
  have hreal14 := hreal0.of_mem_eq hm0_14
  have hlenW : Digit32Cell.usedLength s14 (dC.pointer cfg heap) ≤ L :=
    hreal14.usedLength_le_w3 dC hdP hLiveW hLpos hWBound
  have hlenNu : Digit32Cell.usedLength s14 (nuC.pointer heap) ≤ L :=
    hreal14.usedLength_le_base nuC hNuP hLpos hNuBound
  obtain ⟨s15, bs15, bc15, hres15, hsb15, hcb15⟩ := w3_call_mul (by omega) (codeSlice_at_eq sl.p16 0 (by decide) rfl)
    s14 hpc14 hreal14 acc (.w3 dC) (.bkz (.base nuC)) (.bkz (.base ⟨.wide, 1⟩))
    hdP hLiveW hNuP trivial hw1P (by intro h; cases h) (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
    ((hr14 .x18 (by decide)).trans ((hr13 .x18 (by decide) (by decide)).trans h18_12))
    ((hr14 .x19 (by decide)).trans hr13_19) hr14_20 _ _ rfl rfl (by dsimp only [W3AnyCell.pointer, W3AnyCell.capacity, AnyCell.pointer, AnyCell.capacity]; omega)
  have h29_15 : s15.getReg .x29 = BitVec.ofNat 64 heap :=
    (hres15.registers .x29 (Or.inl rfl)).trans
      ((hr14 .x29 (by decide)).trans ((hr13 .x29 (by decide) (by decide)).trans h29_12))
  have h30_15 : s15.getReg .x30 = s0.getReg .x30 :=
    (hres15.registers .x30 (Or.inr rfl)).trans
      ((hr14 .x30 (by decide)).trans ((hr13 .x30 (by decide) (by decide)).trans
        ((hr12 .x30 (by decide)).trans ((hr11 .x30 (by decide)).trans ((hr10 .x30 (by decide)).trans
          ((hr9 .x30 (by decide)).trans ((hr8 .x30 (by decide)).trans ((hr7 .x30 (by decide)).trans h30_6))))))))
  -- `6136..6160`: `wide[2] := wide[0] + wide[1]`
  obtain ⟨s16, hc16, hpc16, hm16, hr16_18, hr16⟩ := ex_loadCellPtrConst (by omega) .x18
    (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (by decide) sl.p17 s15 hres15.pc h29_15
  obtain ⟨s17, hc17, hpc17, hm17, hr17_19, hr17⟩ := ex_loadCellPtrConst (by omega) .x19
    (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (by decide) sl.p18 s16 hpc16
    ((hr16 .x29 (by decide)).trans h29_15)
  obtain ⟨s18, hc18, hpc18, hm18, hr18_20, hr18⟩ := ex_loadCellPtrConst (by omega) .x20
    (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (by decide) sl.p19 s17 hpc17
    ((hr17 .x29 (by decide)).trans ((hr16 .x29 (by decide)).trans h29_15))
  have hm15_18 : s18.mem = s15.mem := hm18.trans (hm17.trans hm16)
  have hreal18 := hres15.realizes.of_mem_eq hm15_18
  have hlenW0 : Digit32Cell.usedLength s18 ((Cell.mk .wide 0).pointer heap) ≤ 2 * L + 1 := by
    apply hreal18.usedLength_le_base ⟨.wide, 0⟩ hw0P (by omega)
    have hne : AnyCell.base ⟨.wide, 0⟩ ≠ AnyCell.base ⟨.wide, 1⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
    simpa only [updateBkzCells, updateMap, hne, ↓reduceIte] using hAccBound
  have hprod_lt : prodVal.natAbs < 2 ^ (32 * (2 * L)) := by
    rw [Int.natAbs_mul]
    have hmul := Nat.mul_lt_mul'' hWBound hNuBound
    rw [← Nat.pow_add, show 32 * L + 32 * L = 32 * (2 * L) by ring] at hmul; exact hmul
  have hlenW1 : Digit32Cell.usedLength s18 ((Cell.mk .wide 1).pointer heap) ≤ 2 * L := by
    apply hreal18.usedLength_le_base ⟨.wide, 1⟩ hw1P (by omega)
    simpa only [updateBkzCells, updateMap, ↓reduceIte, w3CellVal] using hprod_lt
  obtain ⟨s19, bc19, hres19, hcb19⟩ := w3_call_add_sub false (by omega) (codeSlice_at_eq sl.p20 0 (by decide) rfl)
    s18 hpc18 hreal18 acc (.bkz (.base ⟨.wide, 0⟩)) (.bkz (.base ⟨.wide, 1⟩)) (.bkz (.base ⟨.wide, 2⟩))
    hw0P trivial hw1P trivial hw2P (by intro h; simp only [W3AnyCell.bkz.injEq, AnyCell.base.injEq, Cell.mk.injEq] at h; omega) (by intro h; simp only [W3AnyCell.bkz.injEq, AnyCell.base.injEq, Cell.mk.injEq] at h; omega)
    ((hr18 .x18 (by decide)).trans ((hr17 .x18 (by decide)).trans hr16_18))
    ((hr18 .x19 (by decide)).trans hr17_19) hr18_20 _ _ rfl rfl (by dsimp only [W3AnyCell.pointer, W3AnyCell.capacity, AnyCell.pointer, AnyCell.capacity]; omega)
  have h29_19 : s19.getReg .x29 = BitVec.ofNat 64 heap :=
    (hres19.registers .x29 (Or.inl rfl)).trans
      ((hr18 .x29 (by decide)).trans ((hr17 .x29 (by decide)).trans ((hr16 .x29 (by decide)).trans h29_15)))
  have h30_19 : s19.getReg .x30 = s0.getReg .x30 :=
    (hres19.registers .x30 (Or.inr rfl)).trans
      ((hr18 .x30 (by decide)).trans ((hr17 .x30 (by decide)).trans ((hr16 .x30 (by decide)).trans h30_15)))
  -- `6161..6177`: `wide[0] := wide[2]`
  obtain ⟨s20, hc20, hpc20, hm20, hr20_18, hr20⟩ := ex_loadCellPtrConst (by omega) .x18
    (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (by decide) sl.p21 s19 hres19.pc h29_19
  obtain ⟨s21, hc21, hpc21, hm21, hr21_20, hr21⟩ := ex_loadCellPtrConst (by omega) .x20
    (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (by decide) sl.p22 s20 hpc20
    ((hr20 .x29 (by decide)).trans h29_19)
  have hm19_21 : s21.mem = s19.mem := hm21.trans hm20
  have hreal21 := hres19.realizes.of_mem_eq hm19_21
  have hsum_lt : (cells (.base ⟨.wide, 0⟩) + prodVal).natAbs < 2 ^ (32 * (2 * L + 2)) := by
    have h1 := Int.natAbs_add_le (cells (.base ⟨.wide, 0⟩)) prodVal
    have h2 : prodVal.natAbs < 2 ^ (32 * (2 * L + 1)) :=
      lt_of_lt_of_le hprod_lt (Nat.pow_le_pow_right (by decide) (by omega))
    have h3 : 2 ^ (32 * (2 * L + 1)) + 2 ^ (32 * (2 * L + 1)) ≤ 2 ^ (32 * (2 * L + 2)) := by
      have : 2 * 2 ^ (32 * (2 * L + 1)) ≤ 2 ^ (32 * (2 * L + 2)) := by
        rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  have hlenW2 : Digit32Cell.usedLength s21 ((Cell.mk .wide 2).pointer heap) ≤ 2 * L + 2 := by
    apply hreal21.usedLength_le_base ⟨.wide, 2⟩ hw2P (by omega)
    have hne : AnyCell.base ⟨.wide, 0⟩ ≠ AnyCell.base ⟨.wide, 1⟩ := by intro h; simp only [AnyCell.base.injEq, Cell.mk.injEq] at h; omega
    simpa only [updateBkzCells, updateMap, hne, Bool.false_eq_true, ↓reduceIte, w3CellVal] using hsum_lt
  obtain ⟨s22, hres22, _⟩ := w3_call_copy (by omega) (codeSlice_at_eq sl.p23 0 (by decide) rfl)
    s21 hpc21 hreal21 acc (.bkz (.base ⟨.wide, 2⟩)) (.bkz (.base ⟨.wide, 0⟩))
    hw2P trivial hw0P (by intro h; simp only [W3AnyCell.bkz.injEq, AnyCell.base.injEq, Cell.mk.injEq] at h; omega)
    ((hr21 .x18 (by decide)).trans hr20_18) hr21_20 _ rfl (hlenW2.trans hL_wide)
  have h29_22 : s22.getReg .x29 = BitVec.ofNat 64 heap :=
    (hres22.registers .x29 (Or.inl rfl)).trans ((hr21 .x29 (by decide)).trans ((hr20 .x29 (by decide)).trans h29_19))
  have h30_22 : s22.getReg .x30 = s0.getReg .x30 :=
    (hres22.registers .x30 (Or.inr rfl)).trans ((hr21 .x30 (by decide)).trans ((hr20 .x30 (by decide)).trans h30_19))
  have hsl_0_22 : ∀ slot < 64, s22.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot) := fun slot hs =>
    (hres22.controls slot hs).trans ((getMem_of_mem_eq hm19_21 _).trans ((hres19.controls slot hs).trans
      ((getMem_of_mem_eq hm15_18 _).trans ((hres15.controls slot hs).trans (getMem_of_mem_eq hm0_14 _)))))
  -- `6178..6181`: `t := t + 1; JAL x0 DBS_T_HEAD`
  obtain ⟨s23, hc23, hpc23, hm23, hr23_21, hr23⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x21 (by decide) (by unfold SLOT_R; decide)
    (codeSlice_at_eq sl.p23 1 (by decide) rfl) s22 hres22.pc h29_22 acc.toBkz
  obtain ⟨s24, hc24, hpc24, hm24, hr24_21, hr24⟩ := ex_addi (by omega) .x21 .x21 (by decide) 1
    (codeSlice_at_eq sl.p23 2 (by decide) rfl) s23 hpc23
  have h24_21 : s24.getReg .x21 = BitVec.ofNat 64 (t + 1) := by
    rw [hr24_21, hr23_21, hsl_0_22 SLOT_R (by unfold SLOT_R; decide), hR,
        show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  obtain ⟨s25, hc25, hpc25, hreal25, hR25, hsl25, hr25⟩ := ex_w3_store_slot (slot := SLOT_R) (by omega) .x21
    (by unfold SLOT_R; decide) (codeSlice_at_eq sl.p23 3 (by decide) rfl)
    s24 hpc24 ((hr24 .x29 (by decide)).trans ((hr23 .x29 (by decide)).trans h29_22))
    (hres22.realizes.of_mem_eq (hm24.trans hm23)) acc
  obtain ⟨s26, hc26, hpc26, hm26, hr26⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_DBS_T_HEAD; omega)
    (codeSlice_at_eq sl.p23 4 (by decide) rfl) s25 hpc25
  have hmul_b : 14 * Digit32Cell.usedLength s14 (dC.pointer cfg heap) *
      Digit32Cell.usedLength s14 (nuC.pointer heap) ≤ 14 * L * L := by
    have h1 := Nat.mul_le_mul hlenW hlenNu
    have h2 := Nat.mul_le_mul_left 14 h1
    linarith
  have hcps_all := hc1.trans hc2 |>.trans hc3 |>.trans hc4 |>.trans hc5 |>.trans hc6 |>.trans hc7 |>.trans hc8 |>.trans hc9 |>.trans hc10 |>.trans hc11 |>.trans hc12 |>.trans hc13 |>.trans hc14 |>.trans hres15.execution |>.trans hc16 |>.trans hc17 |>.trans hc18 |>.trans hres19.execution |>.trans hc20 |>.trans hc21 |>.trans hres22.execution |>.trans hc23 |>.trans hc24 |>.trans hc25 |>.trans hc26
  dsimp only [W3AnyCell.pointer, AnyCell.pointer] at hcps_all hsb15 hcb15 hcb19
  refine ⟨s26, _, _, _, hcps_all, by omega, by omega, hpc26, hreal25.of_mem_eq hm26,
    by have hne : AnyCell.base ⟨.wide, 0⟩ ≠ AnyCell.base ⟨.wide, 1⟩ := by intro h; simp only [AnyCell.base.injEq, Cell.mk.injEq] at h; omega
       simp [updateBkzCells, updateMap, w3CellVal, hne, prodVal, dC, nuC],
    fun c hnw => by
      have h0 : AnyCell.base c ≠ .base ⟨.wide, 0⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
      have h1 : AnyCell.base c ≠ .base ⟨.wide, 1⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
      have h2 : AnyCell.base c ≠ .base ⟨.wide, 2⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
      simp [updateBkzCells, updateMap, h0, h1, h2],
    fun c => by simp [updateBkzCells, updateMap],
    (getMem_of_mem_eq hm26 _).trans (hR25.trans h24_21),
    fun slot hs hne => (getMem_of_mem_eq hm26 _).trans ((hsl25 slot hs hne).trans ((getMem_of_mem_eq (hm24.trans hm23) _).trans (hsl_0_22 slot hs))),
    (hr26 .x29).trans ((hr25 .x29).trans ((hr24 .x29 (by decide)).trans ((hr23 .x29 (by decide)).trans h29_22))),
    (hr26 .x30).trans ((hr25 .x30).trans ((hr24 .x30 (by decide)).trans ((hr23 .x30 (by decide)).trans h30_22)))⟩

/-- Full `blk36_dualBackSub` execution theorem (`IDX_W3_DUAL_PREP = 6004..6296`):
computes `w3DualNu[u * D + v] = dualNuInt sState.b ⟨pos + u, _⟩ (u - v)` for all `0 ≤ v ≤ u < s`,
invokes `blk37_leafDualToggle_at`, and jumps to `IDX_COMPUTE_WEIGHTS` with
`HasBlockMem cells' pos stop (dualModel sState pos stop hpos hstop)`! -/
theorem blk36_dualBackSub_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap L k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hLpos : 0 < L) (hLLe : L ≤ detLimbBound cfg)
    (hpos : pos + 2 ≤ stop) (hstop : stop ≤ k) (hk : k ≤ 1024)
    (hsD : stop - pos ≤ dualNuDim cfg) (hs96 : stop - pos ≤ 96)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (hnat : HasNativeBase cells sState)
    (hDetBound : ∀ j, j ≤ stop - pos → (cells (.base ⟨.determinant, pos + j⟩)).natAbs < 2 ^ (32 * L))
    (hNuBound : ∀ r u, u < r → r < stop - pos →
      (cells (.base ⟨.nu, 1024 * (pos + r) + (pos + u)⟩)).natAbs < 2 ^ (32 * L))
    (hDualBound : ∀ u d (hd : d ≤ u) (hu : u < stop - pos),
      (dualNuInt sState.b ⟨pos + u, by omega⟩ d (by dsimp; omega)).natAbs < 2 ^ (32 * L))
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_DUAL_PREP)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hStop : s0.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stop)
    (hS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    ∃ t bs bc w3Live' cells' w3Cells',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ blk36CyclesBound (stop - pos) L ∧ bc ≤ blk36CyclesBound (stop - pos) L ∧
      t.pc = pcAt IDX_COMPUTE_WEIGHTS ∧
      W3Realizes cfg t heap live w3Live' cells' w3Cells' words w3Words ∧
      (∀ c : W3Cell, w3Live c → w3Live' c) ∧
      (∀ a b, b < a → a < stop - pos → w3Live' ⟨.w3DualNu, a * dualNuDim cfg + b⟩) ∧
      (∀ c : W3Cell, c.kind ≠ .w3DualNu → w3Cells' c = w3Cells c) ∧
      (∀ c : BkzCell, cells' (.bkz c) = cells (.bkz c)) ∧
      (∀ a b, b < a → a < stop - pos →
        w3Cells' ⟨.w3DualNu, a * dualNuDim cfg + b⟩ =
          cells (.base ⟨.nu, 1024 * (stop - 1 - b) + (stop - 1 - a)⟩)) ∧
      HasBlockMem cells' pos stop (dualModel sState pos stop (by omega) hstop) ∧
      (∃ w3Pre : W3Cell → Int,
        BaseNonWideEq (toggleBaseCells cfg pos stop cells w3Pre) cells' ∧
        w3Cells' = toggleW3Cells cfg pos stop cells w3Pre ∧
        (∀ a b, b < a → a < stop - pos →
          (w3Pre ⟨.w3DualNu, a * dualNuDim cfg + b⟩).natAbs < 2 ^ (32 * L))) ∧
      SlotsBelowEq heap 54 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s0.getReg .x30 := by
  let sl := blk36Slices cfg hw3
  let s := stop - pos
  have hL_w3 : L ≤ W3CellKind.w3DualNu.capacity cfg := by
    have h1 := detLimbBound_le_35137 hcfg.2.1
    change L ≤ cfg.capC; unfold BkzConfig.capC BkzConfig.detLimbs; unfold detLimbBound at hLLe h1; omega
  have hL_wide : 2 * L + 2 ≤ Kind.wide.capacity := by
    have h1 := detLimbBound_le_35137 hcfg.2.1; change 2 * L + 2 ≤ 18022400; omega
  have hw0P : (Cell.mk .wide 0).placed := wide_placed_of_lt (by decide)
  have hw1P : (Cell.mk .wide 1).placed := wide_placed_of_lt (by decide)
  have hw2P : (Cell.mk .wide 2).placed := wide_placed_of_lt (by decide)
  have hw3P : (Cell.mk .wide 3).placed := wide_placed_of_lt (by decide)
  -- `6004`: `SLOT_U := 0`
  obtain ⟨su0, hcu0, hpcu0, hrealu0, hU0, hslu0, hru0⟩ := ex_w3_store_slot (slot := SLOT_U) (by omega) .x0
    (by unfold SLOT_U; decide) (codeSlice_at_eq sl.p0 0 (by decide) rfl) s0 hpc0 h29 hreal0 acc
  -- Helper: `t`-loop accumulation (`v + 1 ≤ t ≤ u + 1`)
  have hTLoop : ∀ (u v : Nat) (hvu : v < u) (hus : u < s)
      (fuel t : Nat) (hft : t + fuel = u + 1) (htv : v + 1 ≤ t)
      (curL : W3Cell → Prop) (curC : AnyCell → Int) (curW : W3Cell → Int) (st : State),
      st.pc = pcAt IDX_W3_DBS_T_HEAD →
      st.getReg .x29 = BitVec.ofNat 64 heap →
      st.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos →
      st.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u →
      st.getMem (slotAddress heap SLOT_TMP0) = BitVec.ofNat 64 v →
      st.getMem (slotAddress heap SLOT_LIMIT) = BitVec.ofNat 64 (u + 1) →
      st.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 t →
      W3Realizes cfg st heap live curL curC curW words w3Words →
      BaseNonWideEq cells curC →
      (∀ t', t ≤ t' → t' ≤ u →
        curL ⟨.w3DualNu, u * dualNuDim cfg + t'⟩ ∧
        curW ⟨.w3DualNu, u * dualNuDim cfg + t'⟩ = dualNuInt sState.b ⟨pos + u, by omega⟩ (u - t') (by dsimp; omega)) →
      curC (.base ⟨.wide, 0⟩) =
        ∑ k ∈ Finset.Ico (v + 1) t,
          (if hk : k ≤ u then
            dualNuInt sState.b ⟨pos + u, by omega⟩ (u - k) (by dsimp; omega) *
              cells (.base ⟨.nu, 1024 * (pos + k) + (pos + v)⟩)
          else 0) →
      ∃ st' bs bc curC',
        Cps (bkzImage cfg) regions st st' bs bc ∧
        bs ≤ fuel * (14 * L * L + 140 * L + 340) + 4 ∧
        bc ≤ fuel * (14 * L * L + 140 * L + 340) + 4 ∧
        st'.pc = pcAt IDX_W3_DBS_T_EXIT ∧
        W3Realizes cfg st' heap live curL curC' curW words w3Words ∧
        BaseNonWideEq curC curC' ∧
        (∀ c : BkzCell, curC' (.bkz c) = curC (.bkz c)) ∧
        curC' (.base ⟨.wide, 0⟩) =
          ∑ k ∈ Finset.Ico (v + 1) (u + 1),
            (if hk : k ≤ u then
              dualNuInt sState.b ⟨pos + u, by omega⟩ (u - k) (by dsimp; omega) *
                cells (.base ⟨.nu, 1024 * (pos + k) + (pos + v)⟩)
            else 0) ∧
        (∀ slot < 64, slot ≠ SLOT_R → st'.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot)) ∧
        st'.getReg .x29 = BitVec.ofNat 64 heap ∧
        st'.getReg .x30 = st.getReg .x30 := by
    intro u v hvu hus fuel
    induction fuel with
    | zero =>
      intro t hft htv curL curC curW st hpc h29' hP' hU' hT0' hLm' hR' hreal' _ _ hAcc
      obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_R) (by omega) .x21 (by decide) (by unfold SLOT_R; decide)
        (codeSlice_at_eq sl.p8 8 (by decide) rfl) st hpc h29' acc.toBkz
      obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_LIMIT) (by omega) .x22 (by decide) (by unfold SLOT_LIMIT; decide)
        (codeSlice_at_eq sl.p8 9 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
      obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_DBS_T_EXIT; omega)
        .x21 .x22 (codeSlice_at_eq sl.p8 10 (by decide) rfl) (codeSlice_at_eq sl.p8 11 (by decide) rfl) t2 pc2
      have hnotlt : ¬ (t2.getReg .x21).toNat < (t2.getReg .x22).toNat := by
        rw [r2 .x21 (by decide), r1_21, hR', r2_22, getMem_of_mem_eq m1 _, hLm']
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [ite_eq_right hnotlt] at pc3
      have hm : t3.mem = st.mem := m3.trans (m2.trans m1)
      have hteq : t = u + 1 := by omega
      refine ⟨t3, _, _, curC, (c1.trans c2).trans c3, by omega, by omega, pc3, hreal'.of_mem_eq hm,
        BaseNonWideEq.refl curC, fun _ => rfl, hteq ▸ hAcc, fun _ _ _ => getMem_of_mem_eq hm _,
        (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29')),
        (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))⟩
    | succ fuel ih =>
      intro t hft htv curL curC curW st hpc h29' hP' hU' hT0' hLm' hR' hreal' hbnw hWtab hAcc
      have ⟨hLiveWt, hValWt⟩ := hWtab t le_rfl (by omega)
      have hAccB : (curC (.base ⟨.wide, 0⟩)).natAbs < 2 ^ (32 * (2 * L + 1)) := by
        rw [hAcc]
        have hsum_le : (∑ k ∈ Finset.Ico (v + 1) t,
            (if hk : k ≤ u then dualNuInt sState.b ⟨pos + u, by omega⟩ (u - k) (by dsimp; omega) *
              cells (.base ⟨.nu, 1024 * (pos + k) + (pos + v)⟩) else 0)).natAbs ≤
            ∑ k ∈ Finset.Ico (v + 1) t,
              (if hk : k ≤ u then (dualNuInt sState.b ⟨pos + u, by omega⟩ (u - k) (by dsimp; omega) *
                cells (.base ⟨.nu, 1024 * (pos + k) + (pos + v)⟩)).natAbs else 0) := by
          have htri : ∀ (S : Finset Nat) (f : Nat → Int), (∑ k ∈ S, f k).natAbs ≤ ∑ k ∈ S, (f k).natAbs := by
            intro S f; induction S using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
          refine (htri _ _).trans (Finset.sum_le_sum fun k _ => by split_ifs <;> simp)
        have hterm : ∀ k ∈ Finset.Ico (v + 1) t,
            (if hk : k ≤ u then (dualNuInt sState.b ⟨pos + u, by omega⟩ (u - k) (by dsimp; omega) *
              cells (.base ⟨.nu, 1024 * (pos + k) + (pos + v)⟩)).natAbs else 0) ≤ 2 ^ (32 * (2 * L)) := by
          intro k hk
          have ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
          rw [dite_eq_left (by omega), Int.natAbs_mul]
          have h1 := hDualBound u (u - k) (by omega) hus
          have h2 := hNuBound k v (by omega) (by omega)
          have hmul := Nat.mul_lt_mul'' h1 h2
          rw [← Nat.pow_add, show 32 * L + 32 * L = 32 * (2 * L) by ring] at hmul; omega
        have hcard : (Finset.Ico (v + 1) t).card * 2 ^ (32 * (2 * L)) < 2 ^ (32 * (2 * L + 1)) := by
          rw [Nat.card_Ico]
          have hlt96 : t - (v + 1) < 2 ^ 32 := by omega
          calc (t - (v + 1)) * 2 ^ (32 * (2 * L))
              < 2 ^ 32 * 2 ^ (32 * (2 * L)) := Nat.mul_lt_mul_of_pos_right hlt96 (by positivity)
            _ = 2 ^ (32 * (2 * L + 1)) := by rw [← Nat.pow_add]; congr 1; ring
        exact lt_of_le_of_lt (hsum_le.trans ((Finset.sum_le_sum hterm).trans (by simp))) hcard
      have hNu_cur : curC (.base ⟨.nu, 1024 * (pos + t) + (pos + v)⟩) = cells (.base ⟨.nu, 1024 * (pos + t) + (pos + v)⟩) :=
        hbnw ⟨.nu, 1024 * (pos + t) + (pos + v)⟩ (by simp)
      obtain ⟨st1, bs1, bc1, curC1, hc1, hbs1, hbc1, hpc1, hreal1, hW0_1, hbnw1, hbkz1, hR1, hsl1, h29_1, h30_1⟩ :=
        blk36_t_step hcfg hw3 hLpos hLLe (by omega) hsD (by omega) (by omega) hus acc
          hLiveWt hAccB (hValWt.symm ▸ hDualBound u (u - t) (by omega) hus)
          (hNu_cur.symm ▸ hNuBound t v (by omega) (by omega))
          st hpc h29' hP' hU' hT0' hLm' hR' hreal'
      have hAcc1 : curC1 (.base ⟨.wide, 0⟩) =
          ∑ k ∈ Finset.Ico (v + 1) (t + 1),
            (if hk : k ≤ u then dualNuInt sState.b ⟨pos + u, by omega⟩ (u - k) (by dsimp; omega) *
              cells (.base ⟨.nu, 1024 * (pos + k) + (pos + v)⟩) else 0) := by
        rw [Finset.sum_Ico_succ_top htv, dite_eq_left (by omega), hW0_1, hAcc, hValWt, hNu_cur]
      obtain ⟨st2, bs2, bc2, curC2, hc2, hbs2, hbc2, hpc2, hreal2, hbnw2, hbkz2, hAcc2, hsl2, h29_2, h30_2⟩ :=
        ih (t + 1) (by omega) (by omega) curL curC1 curW st1 hpc1 h29_1
          ((hsl1 SLOT_POS (by unfold SLOT_POS; decide) (by decide)).trans hP')
          ((hsl1 SLOT_U (by unfold SLOT_U; decide) (by decide)).trans hU')
          ((hsl1 SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by decide)).trans hT0')
          ((hsl1 SLOT_LIMIT (by unfold SLOT_LIMIT; decide) (by decide)).trans hLm')
          hR1 hreal1 (hbnw.trans hbnw1) (fun t' ht1 ht2 => hWtab t' (by omega) ht2) hAcc1
      have hfuel_t : (fuel + 1) * (14 * L * L + 140 * L + 340) = fuel * (14 * L * L + 140 * L + 340) + (14 * L * L + 140 * L + 340) := by ring
      refine ⟨st2, _, _, curC2, hc1.trans hc2, by omega, by omega, hpc2, hreal2,
        hbnw1.trans hbnw2, fun c => (hbkz2 c).trans (hbkz1 c), hAcc2,
        fun slot hs hne => (hsl2 slot hs hne).trans (hsl1 slot hs hne), h29_2, h30_2.trans h30_1⟩
  -- Helper: `i`-loop (`step = 0 .. u - 1`, fills `w3DualNu[u, u - 1 - step]`)
  have hILoop : ∀ (u : Nat) (hus : u < s) (fuel step : Nat) (hfs : step + fuel = u)
      (curL : W3Cell → Prop) (curC : AnyCell → Int) (curW : W3Cell → Int) (st : State),
      st.pc = pcAt IDX_W3_DBS_I_HEAD →
      st.getReg .x29 = BitVec.ofNat 64 heap →
      st.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos →
      st.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u →
      st.getMem (slotAddress heap SLOT_W3_I) = BitVec.ofNat 64 step →
      W3Realizes cfg st heap live curL curC curW words w3Words →
      BaseNonWideEq cells curC →
      (∀ t', u - step ≤ t' → t' ≤ u →
        curL ⟨.w3DualNu, u * dualNuDim cfg + t'⟩ ∧
        curW ⟨.w3DualNu, u * dualNuDim cfg + t'⟩ = dualNuInt sState.b ⟨pos + u, by omega⟩ (u - t') (by dsimp; omega)) →
      ∃ st' bs bc curL' curC' curW',
        Cps (bkzImage cfg) regions st st' bs bc ∧
        bs ≤ fuel * (s * (14 * L * L + 140 * L + 340) + Digit32Floor.budget (2 * L + 2) L + 110 * L + 400) + 4 ∧
        bc ≤ fuel * (s * (14 * L * L + 140 * L + 340) + Digit32Floor.budget (2 * L + 2) L + 110 * L + 400) + 4 ∧
        st'.pc = pcAt IDX_W3_DBS_I_EXIT ∧
        W3Realizes cfg st' heap live curL' curC' curW' words w3Words ∧
        (∀ wc, curL wc → curL' wc) ∧
        BaseNonWideEq curC curC' ∧
        (∀ c : BkzCell, curC' (.bkz c) = curC (.bkz c)) ∧
        (∀ v', v' ≤ u →
          curL' ⟨.w3DualNu, u * dualNuDim cfg + v'⟩ ∧
          curW' ⟨.w3DualNu, u * dualNuDim cfg + v'⟩ = dualNuInt sState.b ⟨pos + u, by omega⟩ (u - v') (by dsimp; omega)) ∧
        (∀ wc : W3Cell, (∀ v', v' < u - step → wc ≠ ⟨.w3DualNu, u * dualNuDim cfg + v'⟩) → curW' wc = curW wc) ∧
        (∀ slot < 64, slot ≠ SLOT_W3_I → slot ≠ SLOT_TMP0 → slot ≠ SLOT_R → slot ≠ SLOT_LIMIT →
          st'.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot)) ∧
        st'.getReg .x29 = BitVec.ofNat 64 heap ∧
        st'.getReg .x30 = st.getReg .x30 := by
    intro u hus fuel
    induction fuel with
    | zero =>
      intro step hfs curL curC curW st hpc h29' hP' hU' hI' hreal' _ hWtab
      obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_W3_I) (by omega) .x21 (by decide) (by unfold SLOT_W3_I; decide)
        (codeSlice_at_eq sl.p6 2 (by decide) rfl) st hpc h29' acc.toBkz
      obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x22 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.p6 3 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
      obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_DBS_I_EXIT; omega)
        .x21 .x22 (codeSlice_at_eq sl.p6 4 (by decide) rfl) (codeSlice_at_eq sl.p6 5 (by decide) rfl) t2 pc2
      have hnotlt : ¬ (t2.getReg .x21).toNat < (t2.getReg .x22).toNat := by
        rw [r2 .x21 (by decide), r1_21, hI', r2_22, getMem_of_mem_eq m1 _, hU']
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [ite_eq_right hnotlt] at pc3
      have hm : t3.mem = st.mem := m3.trans (m2.trans m1)
      refine ⟨t3, _, _, curL, curC, curW, (c1.trans c2).trans c3, by omega, by omega, pc3, hreal'.of_mem_eq hm,
        fun _ h => h, BaseNonWideEq.refl curC, fun _ => rfl,
        fun v' hv' => hWtab v' (by omega) hv', fun _ _ => rfl,
        fun _ _ _ _ _ _ => getMem_of_mem_eq hm _,
        (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29')),
        (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))⟩
    | succ fuel ih =>
      intro step hfs curL curC curW st hpc h29' hP' hU' hI' hreal' hbnw hWtab
      let v := u - 1 - step
      have hvu : v < u := by omega
      -- `6052..6060`: check `step < u`, compute `v := u - 1 - step` in `SLOT_TMP0`
      obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_W3_I) (by omega) .x21 (by decide) (by unfold SLOT_W3_I; decide)
        (codeSlice_at_eq sl.p6 2 (by decide) rfl) st hpc h29' acc.toBkz
      obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x22 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.p6 3 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
      obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_DBS_I_EXIT; omega)
        .x21 .x22 (codeSlice_at_eq sl.p6 4 (by decide) rfl) (codeSlice_at_eq sl.p6 5 (by decide) rfl) t2 pc2
      have hlt_su : (t2.getReg .x21).toNat < (t2.getReg .x22).toNat := by
        rw [r2 .x21 (by decide), r1_21, hI', r2_22, getMem_of_mem_eq m1 _, hU']
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [ite_eq_left hlt_su] at pc3
      have hm03 : t3.mem = st.mem := m3.trans (m2.trans m1)
      have h29_3 : t3.getReg .x29 = BitVec.ofNat 64 heap :=
        (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29'))
      have h30_3 : t3.getReg .x30 = st.getReg .x30 :=
        (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))
      obtain ⟨t4, c4, pc4, m4, r4_21, r4⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x21 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.p6 6 (by decide) rfl) t3 pc3 h29_3 acc.toBkz
      obtain ⟨t5, c5, pc5, m5, r5_22, r5⟩ := ex_load_slot (slot := SLOT_W3_I) (by omega) .x22 (by decide) (by unfold SLOT_W3_I; decide)
        (codeSlice_at_eq sl.p6 7 (by decide) rfl) t4 pc4 ((r4 .x29 (by decide)).trans h29_3) acc.toBkz
      obtain ⟨t6, c6, pc6, m6, r6_21, r6⟩ := ex_addi (by omega) .x21 .x21 (by decide) (-1)
        (codeSlice_at_eq sl.p6 8 (by decide) rfl) t5 pc5
      obtain ⟨t7, c7, pc7, m7, r7_21, r7⟩ := ex_sub (by omega) .x21 .x21 .x22 (by decide)
        (codeSlice_at_eq sl.p6 9 (by decide) rfl) t6 pc6
      have h7_21 : t7.getReg .x21 = BitVec.ofNat 64 v := by
        rw [r7_21, r6_21, r5 .x21 (by decide), r4_21, getMem_of_mem_eq hm03 _, hU',
            bv_sub_one (by omega) (by omega), r6 .x22 (by decide), r5_22, getMem_of_mem_eq (m4.trans hm03) _, hI']
        exact bv_sub_nat (by omega) (by omega)
      have hm07 : t7.mem = st.mem := m7.trans (m6.trans (m5.trans (m4.trans hm03)))
      have h29_7 : t7.getReg .x29 = BitVec.ofNat 64 heap :=
        (r7 .x29 (by decide)).trans ((r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h29_3)))
      have h30_7 : t7.getReg .x30 = st.getReg .x30 :=
        (r7 .x30 (by decide)).trans ((r6 .x30 (by decide)).trans ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans h30_3)))
      obtain ⟨t8, c8, pc8, hreal8, hT0_8, hsl8, r8⟩ := ex_w3_store_slot (slot := SLOT_TMP0) (by omega) .x21
        (by unfold SLOT_TMP0; decide) (codeSlice_at_eq sl.p6 10 (by decide) rfl)
        t7 pc7 h29_7 (hreal'.of_mem_eq hm07) acc
      -- `6061..6076`: `wide[0] := 0`, `SLOT_R := v + 1`, `SLOT_LIMIT := u + 1`
      obtain ⟨t9, c9, pc9, m9, r9_20, r9⟩ := ex_loadCellPtrConst (by omega) .x20
        (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (by decide) sl.p7 t8 pc8 ((r8 .x29).trans h29_7)
      obtain ⟨t10, c10, pc10, m10, r10_10, r10⟩ := ex_addi (by omega) .x10 .x0 (by decide) 0
        (codeSlice_at_eq sl.p8 0 (by decide) rfl) t9 pc9
      have h10_10 : t10.getReg .x10 = 0#64 := by rw [r10_10, MachineState.getReg_x0]; rfl
      obtain ⟨t11, hres11, _⟩ := w3_call_set_small (by omega) (codeSlice_at_eq sl.p8 1 (by decide) rfl)
        t10 pc10 (hreal8.of_mem_eq (m10.trans m9)) acc (.bkz (.base ⟨.wide, 0⟩)) hw0P
        ((r10 .x20 (by decide)).trans r9_20) (by rw [h10_10]; change (0 : Nat) < 2 ^ 32; decide)
      have h29_11 : t11.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres11.registers .x29 (Or.inl rfl)).trans
          ((r10 .x29 (by decide)).trans ((r9 .x29 (by decide)).trans ((r8 .x29).trans h29_7)))
      have h30_11 : t11.getReg .x30 = st.getReg .x30 :=
        (hres11.registers .x30 (Or.inr rfl)).trans
          ((r10 .x30 (by decide)).trans ((r9 .x30 (by decide)).trans ((r8 .x30).trans h30_7)))
      have hsl_0_11 : ∀ slot < 64, slot ≠ SLOT_TMP0 → t11.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) :=
        fun slot hs hne => (hres11.controls slot hs).trans ((getMem_of_mem_eq (m10.trans m9) _).trans ((hsl8 slot hs hne).trans (getMem_of_mem_eq hm07 _)))
      have hT0_11 : t11.getMem (slotAddress heap SLOT_TMP0) = BitVec.ofNat 64 v :=
        (hres11.controls SLOT_TMP0 (by unfold SLOT_TMP0; decide)).trans ((getMem_of_mem_eq (m10.trans m9) _).trans (hT0_8.trans h7_21))
      obtain ⟨t12, c12, pc12, m12, r12_21, r12⟩ := ex_load_slot (slot := SLOT_TMP0) (by omega) .x21 (by decide) (by unfold SLOT_TMP0; decide)
        (codeSlice_at_eq sl.p8 2 (by decide) rfl) t11 hres11.pc h29_11 acc.toBkz
      obtain ⟨t13, c13, pc13, m13, r13_21, r13⟩ := ex_addi (by omega) .x21 .x21 (by decide) 1
        (codeSlice_at_eq sl.p8 3 (by decide) rfl) t12 pc12
      have h13_21 : t13.getReg .x21 = BitVec.ofNat 64 (v + 1) := by
        rw [r13_21, r12_21, hT0_11, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      obtain ⟨t14, c14, pc14, hreal14, hR14, hsl14, r14⟩ := ex_w3_store_slot (slot := SLOT_R) (by omega) .x21
        (by unfold SLOT_R; decide) (codeSlice_at_eq sl.p8 4 (by decide) rfl)
        t13 pc13 ((r13 .x29 (by decide)).trans ((r12 .x29 (by decide)).trans h29_11))
        (hres11.realizes.of_mem_eq (m13.trans m12)) acc
      obtain ⟨t15, c15, pc15, m15, r15_22, r15⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x22 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.p8 5 (by decide) rfl) t14 pc14
        ((r14 .x29).trans ((r13 .x29 (by decide)).trans ((r12 .x29 (by decide)).trans h29_11))) acc.toBkz
      obtain ⟨t16, c16, pc16, m16, r16_22, r16⟩ := ex_addi (by omega) .x22 .x22 (by decide) 1
        (codeSlice_at_eq sl.p8 6 (by decide) rfl) t15 pc15
      have h16_22 : t16.getReg .x22 = BitVec.ofNat 64 (u + 1) := by
        rw [r16_22, r15_22, hsl14 SLOT_U (by unfold SLOT_U; decide) (by decide), getMem_of_mem_eq (m13.trans m12) _,
            hsl_0_11 SLOT_U (by unfold SLOT_U; decide) (by decide), hU',
            show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      obtain ⟨t17, c17, pc17, hreal17, hLm17, hsl17, r17⟩ := ex_w3_store_slot (slot := SLOT_LIMIT) (by omega) .x22
        (by unfold SLOT_LIMIT; decide) (codeSlice_at_eq sl.p8 7 (by decide) rfl)
        t16 pc16 ((r16 .x29 (by decide)).trans ((r15 .x29 (by decide)).trans ((r14 .x29).trans
          ((r13 .x29 (by decide)).trans ((r12 .x29 (by decide)).trans h29_11)))))
        (hreal14.of_mem_eq (m16.trans m15)) acc
      have h29_17 : t17.getReg .x29 = BitVec.ofNat 64 heap :=
        (r17 .x29).trans ((r16 .x29 (by decide)).trans ((r15 .x29 (by decide)).trans
          ((r14 .x29).trans ((r13 .x29 (by decide)).trans ((r12 .x29 (by decide)).trans h29_11)))))
      have h30_17 : t17.getReg .x30 = st.getReg .x30 :=
        (r17 .x30).trans ((r16 .x30 (by decide)).trans ((r15 .x30 (by decide)).trans
          ((r14 .x30).trans ((r13 .x30 (by decide)).trans ((r12 .x30 (by decide)).trans h30_11)))))
      have hsl_0_17 : ∀ slot < 64, slot ≠ SLOT_TMP0 → slot ≠ SLOT_R → slot ≠ SLOT_LIMIT →
          t17.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) := fun slot hs h1 h2 h3 =>
        (hsl17 slot hs h3).trans ((getMem_of_mem_eq (m16.trans m15) _).trans ((hsl14 slot hs h2).trans
          ((getMem_of_mem_eq (m13.trans m12) _).trans (hsl_0_11 slot hs h1))))
      have hT0_17 : t17.getMem (slotAddress heap SLOT_TMP0) = BitVec.ofNat 64 v :=
        (hsl17 SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by decide)).trans ((getMem_of_mem_eq (m16.trans m15) _).trans
          ((hsl14 SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by decide)).trans ((getMem_of_mem_eq (m13.trans m12) _).trans hT0_11)))
      have hR_17 : t17.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 (v + 1) :=
        (hsl17 SLOT_R (by unfold SLOT_R; decide) (by decide)).trans ((getMem_of_mem_eq (m16.trans m15) _).trans (hR14.trans h13_21))
      -- Run `hTLoop` (`t = v + 1 .. u`)
      have hbnw_17 : BaseNonWideEq cells (updateBkzCells curC (.bkz (.base ⟨.wide, 0⟩)) (t10.getReg .x10).toNat) :=
        hbnw.trans (fun c hnw => by
          have hne : AnyCell.base c ≠ .base ⟨.wide, 0⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
          simp [updateBkzCells, updateMap, hne])
      obtain ⟨t18, bs18, bc18, curC18, hc18, hbs18, hbc18, pc18, hreal18, hbnw18, hbkz18, hAcc18, hsl18, h29_18, h30_18⟩ :=
        hTLoop u v hvu hus (step + 1) (v + 1) (by omega) le_rfl curL _ curW t17 pc17 h29_17
          ((hsl_0_17 SLOT_POS (by unfold SLOT_POS; decide) (by decide) (by decide) (by decide)).trans hP')
          ((hsl_0_17 SLOT_U (by unfold SLOT_U; decide) (by decide) (by decide) (by decide)).trans hU')
          hT0_17 (hLm17.trans h16_22) hR_17 hreal17 hbnw_17
          (fun t' ht1 ht2 => hWtab t' (by omega) ht2)
          (by simp [updateBkzCells, updateMap, h10_10])
      -- Rewrite `hAcc18` into `∑ k : Fin (step + 1), dualNuInt * scaledCoeffs`!
      have hAccSum : curC18 (.base ⟨.wide, 0⟩) =
          ∑ m : Fin (step + 1),
            dualNuInt sState.b ⟨pos + u, by omega⟩ m.val (by dsimp; omega) *
              Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs sState.b)
                ⟨(pos + u) - m.val, by omega⟩ ⟨(pos + u) - (step + 1), by omega⟩ := by
        rw [hAcc18]
        refine Finset.sum_bij (fun idx hidx => (⟨u - idx, by have := Finset.mem_Ico.mp hidx; dsimp [v] at *; omega⟩ : Fin (step + 1))) ?_ ?_ ?_ ?_
        · intro idx _; exact Finset.mem_univ _
        · intro k1 hk1 k2 hk2 heq
          have h1 := Finset.mem_Ico.mp hk1; have h2 := Finset.mem_Ico.mp hk2
          have hv := congrArg Fin.val heq; dsimp at hv; omega
        · intro m _
          refine ⟨u - m.val, Finset.mem_Ico.mpr ⟨by dsimp [v]; omega, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · intro idx hidx
          have ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hidx
          rw [dite_eq_left (by omega)]
          congr 1
          rw [hnat.nu_eq (pos + idx) (pos + v) (by omega) (by omega),
              hvalid.ν_eq (pos + idx) (pos + v) (by omega) (by omega) (by omega)]
          have hi1 : (⟨pos + idx, by omega⟩ : Fin k) = ⟨pos + u - (u - idx), by omega⟩ := Fin.ext (by dsimp; omega)
          have hi2 : (⟨pos + v, by omega⟩ : Fin k) = ⟨pos + u - (step + 1), by omega⟩ := Fin.ext (by dsimp [v]; omega)
          change Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs sState.b) ⟨pos + idx, by omega⟩ ⟨pos + v, by omega⟩ = _
          rw [hi1, hi2]
      have hAcc18_lt : (curC18 (.base ⟨.wide, 0⟩)).natAbs < 2 ^ (32 * (2 * L + 1)) := by
        rw [hAcc18]
        have hsum_le : ∀ (S : Finset Nat) (f : Nat → Int), (∑ x ∈ S, f x).natAbs ≤ ∑ x ∈ S, (f x).natAbs := by
          intro S f; induction S using Finset.induction_on with
          | empty => simp
          | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
        have hsum := hsum_le (Finset.Ico (v + 1) (u + 1))
          (fun idx => if hk : idx ≤ u then dualNuInt sState.b ⟨pos + u, by omega⟩ (u - idx) (by dsimp; omega) *
            cells (.base ⟨.nu, 1024 * (pos + idx) + (pos + v)⟩) else 0)
        have hterm : ∀ idx ∈ Finset.Ico (v + 1) (u + 1),
            (if hk : idx ≤ u then dualNuInt sState.b ⟨pos + u, by omega⟩ (u - idx) (by dsimp; omega) *
              cells (.base ⟨.nu, 1024 * (pos + idx) + (pos + v)⟩) else 0).natAbs ≤ 2 ^ (32 * (2 * L)) := by
          intro idx hidx; have ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hidx
          rw [dite_eq_left (by omega), Int.natAbs_mul]
          have hmul := Nat.mul_lt_mul'' (hDualBound u (u - idx) (by omega) hus) (hNuBound idx v (by omega) (by omega))
          rw [← Nat.pow_add, show 32 * L + 32 * L = 32 * (2 * L) by ring] at hmul; omega
        have hcard : (Finset.Ico (v + 1) (u + 1)).card * 2 ^ (32 * (2 * L)) < 2 ^ (32 * (2 * L + 1)) := by
          rw [Nat.card_Ico]
          calc (u + 1 - (v + 1)) * 2 ^ (32 * (2 * L))
              < 2 ^ 32 * 2 ^ (32 * (2 * L)) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
            _ = 2 ^ (32 * (2 * L + 1)) := by rw [← Nat.pow_add]; congr 1; ring
        exact lt_of_le_of_lt (hsum.trans ((Finset.sum_le_sum hterm).trans (by simp))) hcard
      -- `6182..6216`: `wide[1] := 0; wide[2] := wide[1] - wide[0] = -acc`
      obtain ⟨t19, c19, pc19, m19, r19_20, r19⟩ := ex_loadCellPtrConst (by omega) .x20
        (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (by decide) sl.p24 t18 pc18 h29_18
      obtain ⟨t20, c20, pc20, m20, r20_10, r20⟩ := ex_addi (by omega) .x10 .x0 (by decide) 0
        (codeSlice_at_eq sl.p25 0 (by decide) rfl) t19 pc19
      have h20_10 : t20.getReg .x10 = 0#64 := by rw [r20_10, MachineState.getReg_x0]; rfl
      obtain ⟨t21, hres21, _⟩ := w3_call_set_small (by omega) (codeSlice_at_eq sl.p25 1 (by decide) rfl)
        t20 pc20 (hreal18.of_mem_eq (m20.trans m19)) acc (.bkz (.base ⟨.wide, 1⟩)) hw1P
        ((r20 .x20 (by decide)).trans r19_20) (by rw [h20_10]; change (0 : Nat) < 2 ^ 32; decide)
      have h29_21 : t21.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres21.registers .x29 (Or.inl rfl)).trans ((r20 .x29 (by decide)).trans ((r19 .x29 (by decide)).trans h29_18))
      have h30_21 : t21.getReg .x30 = st.getReg .x30 :=
        (hres21.registers .x30 (Or.inr rfl)).trans ((r20 .x30 (by decide)).trans ((r19 .x30 (by decide)).trans (h30_18.trans h30_17)))
      obtain ⟨t22, c22, pc22, m22, r22_18, r22⟩ := ex_loadCellPtrConst (by omega) .x18
        (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (by decide) sl.p26 t21 hres21.pc h29_21
      obtain ⟨t23, c23, pc23, m23, r23_19, r23⟩ := ex_loadCellPtrConst (by omega) .x19
        (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (by decide) sl.p27 t22 pc22
        ((r22 .x29 (by decide)).trans h29_21)
      obtain ⟨t24, c24, pc24, m24, r24_20, r24⟩ := ex_loadCellPtrConst (by omega) .x20
        (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (by decide) sl.p28 t23 pc23
        ((r23 .x29 (by decide)).trans ((r22 .x29 (by decide)).trans h29_21))
      have hm21_24 : t24.mem = t21.mem := m24.trans (m23.trans m22)
      have hreal24 := hres21.realizes.of_mem_eq hm21_24
      have hlen24_1 : Digit32Cell.usedLength t24 ((Cell.mk .wide 1).pointer heap) ≤ 1 := by
        apply hreal24.usedLength_le_base ⟨.wide, 1⟩ hw1P (by decide)
        simp [updateBkzCells, updateMap, h20_10]
      have hlen24_0 : Digit32Cell.usedLength t24 ((Cell.mk .wide 0).pointer heap) ≤ 2 * L + 1 := by
        apply hreal24.usedLength_le_base ⟨.wide, 0⟩ hw0P (by omega)
        have hne : AnyCell.base ⟨.wide, 0⟩ ≠ AnyCell.base ⟨.wide, 1⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        simpa only [updateBkzCells, updateMap, hne, ↓reduceIte] using hAcc18_lt
      obtain ⟨t25, bc25, hres25, hcb25⟩ := w3_call_add_sub true (by omega) (codeSlice_at_eq sl.p29 0 (by decide) rfl)
        t24 pc24 hreal24 acc (.bkz (.base ⟨.wide, 1⟩)) (.bkz (.base ⟨.wide, 0⟩)) (.bkz (.base ⟨.wide, 2⟩))
        hw1P trivial hw0P trivial hw2P (by intro h; cases h) (by intro h; cases h)
        ((r24 .x18 (by decide)).trans ((r23 .x18 (by decide)).trans r22_18))
        ((r24 .x19 (by decide)).trans r23_19) r24_20 _ _ rfl rfl
        (by change max (Digit32Cell.usedLength t24 ((Cell.mk .wide 1).pointer heap)) (Digit32Cell.usedLength t24 ((Cell.mk .wide 0).pointer heap)) + 1 ≤ Kind.wide.capacity; omega)
      have h29_25 : t25.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres25.registers .x29 (Or.inl rfl)).trans
          ((r24 .x29 (by decide)).trans ((r23 .x29 (by decide)).trans ((r22 .x29 (by decide)).trans h29_21)))
      have h30_25 : t25.getReg .x30 = st.getReg .x30 :=
        (hres25.registers .x30 (Or.inr rfl)).trans
          ((r24 .x30 (by decide)).trans ((r23 .x30 (by decide)).trans ((r22 .x30 (by decide)).trans h30_21)))
      -- `6217..6253`: `wide[3] := floor(wide[2] / det[pos + v + 1])` via `w3_call_floor_base`!
      obtain ⟨t26, c26, pc26, m26, r26_18, r26⟩ := ex_loadCellPtrConst (by omega) .x18
        (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (by decide) sl.p30 t25 hres25.pc h29_25
      have hsl_18_25 : ∀ slot < 64, t25.getMem (slotAddress heap slot) = t18.getMem (slotAddress heap slot) := fun slot hs =>
        (hres25.controls slot hs).trans ((getMem_of_mem_eq hm21_24 _).trans ((hres21.controls slot hs).trans (getMem_of_mem_eq (m20.trans m19) _)))
      obtain ⟨t27, c27, pc27, m27, r27_21, r27⟩ := ex_load_slot (slot := SLOT_POS) (by omega) .x21 (by decide) (by unfold SLOT_POS; decide)
        (codeSlice_at_eq sl.p31 0 (by decide) rfl) t26 pc26 ((r26 .x29 (by decide)).trans h29_25) acc.toBkz
      obtain ⟨t28, c28, pc28, m28, r28_22, r28⟩ := ex_load_slot (slot := SLOT_TMP0) (by omega) .x22 (by decide) (by unfold SLOT_TMP0; decide)
        (codeSlice_at_eq sl.p31 1 (by decide) rfl) t27 pc27
        ((r27 .x29 (by decide)).trans ((r26 .x29 (by decide)).trans h29_25)) acc.toBkz
      obtain ⟨t29, c29, pc29, m29, r29_21, r29⟩ := ex_add (by omega) .x21 .x21 .x22 (by decide)
        (codeSlice_at_eq sl.p31 2 (by decide) rfl) t28 pc28
      obtain ⟨t30, c30, pc30, m30, r30_21, r30⟩ := ex_addi (by omega) .x21 .x21 (by decide) 1
        (codeSlice_at_eq sl.p31 3 (by decide) rfl) t29 pc29
      have h30_21_eq : t30.getReg .x21 = BitVec.ofNat 64 (pos + v + 1) := by
        rw [r30_21, r29_21, r28 .x21 (by decide), r27_21, getMem_of_mem_eq m26 _,
            hsl_18_25 SLOT_POS (by unfold SLOT_POS; decide), hsl18 SLOT_POS (by unfold SLOT_POS; decide) (by decide),
            hsl_0_17 SLOT_POS (by unfold SLOT_POS; decide) (by decide) (by decide) (by decide), hP',
            r28_22, getMem_of_mem_eq (m27.trans m26) _, hsl_18_25 SLOT_TMP0 (by unfold SLOT_TMP0; decide),
            hsl18 SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by decide), hT0_17,
            ← BitVec.ofNat_add, show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      have h29_30 : t30.getReg .x29 = BitVec.ofNat 64 heap :=
        (r30 .x29 (by decide)).trans ((r29 .x29 (by decide)).trans ((r28 .x29 (by decide)).trans
          ((r27 .x29 (by decide)).trans ((r26 .x29 (by decide)).trans h29_25))))
      obtain ⟨t31, c31, pc31, m31, r31_19, r31⟩ := ex_loadCellPtrReg (by omega) .x19 .x21
        (by decide) (by decide) (by decide) (by decide) (by decide)
        Kind.determinant.base Kind.determinant.stride (by decide) (by decide) sl.p32 t30 pc30 h29_30 h30_21_eq
      obtain ⟨t32, c32, pc32, m32, r32_20, r32⟩ := ex_loadCellPtrConst (by omega) .x20
        (by decide) (by decide) Kind.wide.base Kind.wide.stride 3 (by decide) sl.p33 t31 pc31
        ((r31 .x29 (by decide) (by decide)).trans h29_30)
      obtain ⟨t33, c33, pc33, m33, r33_17, r33⟩ := ex_addi (by omega) .x17 .x29 (by decide) 512
        (codeSlice_at_eq sl.p34 0 (by decide) rfl) t32 pc32
      have h33_17 : t33.getReg .x17 = BitVec.ofNat 64 (heap + 512) := by
        rw [r33_17, (r32 .x29 (by decide)).trans ((r31 .x29 (by decide) (by decide)).trans h29_30),
            show signExtend12 (512 : BitVec 12) = BitVec.ofNat 64 512 from rfl, ← BitVec.ofNat_add]
      have hm25_33 : t33.mem = t25.mem :=
        m33.trans (m32.trans (m31.trans (m30.trans (m29.trans (m28.trans (m27.trans m26))))))
      let detC : Cell := ⟨.determinant, pos + v + 1⟩
      have hdetP : detC.placed := det_placed_of_le (by omega)
      let cm20 := updateBkzCells curC18 (.bkz (.base ⟨.wide, 1⟩)) (t20.getReg .x10).toNat
      let cm25 := updateBkzCells cm20 (.bkz (.base ⟨.wide, 2⟩))
        (w3CellVal cm20 curW (.bkz (.base ⟨.wide, 1⟩)) - w3CellVal cm20 curW (.bkz (.base ⟨.wide, 0⟩)))
      have hreal33 : W3Realizes cfg t33 heap live curL cm25 curW words w3Words := hres25.realizes.of_mem_eq hm25_33
      have hbnw_all25 : BaseNonWideEq cells cm25 :=
        (hbnw_17.trans hbnw18).trans (fun c hnw => by
          have h1 : AnyCell.base c ≠ .base ⟨.wide, 1⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
          have h2 : AnyCell.base c ≠ .base ⟨.wide, 2⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
          simp [cm25, cm20, updateBkzCells, updateMap, h1, h2])
      have hdetVal : cm25 (.base detC) = (Hex.GramSchmidt.Int.gramDet sState.b ((pos + u) - step) (by omega) : Int) := by
        rw [hbnw_all25 detC (by simp [detC]), hnat.det_eq (pos + v + 1) (by omega)]
        have hv1 : pos + v + 1 = pos + u - step := by dsimp [v]; omega
        have hd := hvalid.d_eq (pos + v + 1) (by omega)
        rw [hd]
        exact_mod_cast Hex.GramSchmidt.Int.gramDet_subst_val sState.b _ _ _ _ hv1
      have hdetPos : 0 < cm25 (.base detC) := by
        rw [hdetVal]; exact_mod_cast gramDet_pos_all sState.b hind (pos + u - step) (by omega)
      have hw2Val : cm25 (.base ⟨.wide, 2⟩) = -(curC18 (.base ⟨.wide, 0⟩)) := by
        have hne : AnyCell.base ⟨.wide, 0⟩ ≠ AnyCell.base ⟨.wide, 1⟩ := by intro h; cases h
        simp [cm25, cm20, updateBkzCells, updateMap, w3CellVal, hne, h20_10]
      have hlen33_2 : Digit32Cell.usedLength t33 ((Cell.mk .wide 2).pointer heap) ≤ 2 * L + 1 := by
        apply hreal33.usedLength_le_base ⟨.wide, 2⟩ hw2P (by omega)
        rw [hw2Val, Int.natAbs_neg]; exact hAcc18_lt
      have hlen33_d : Digit32Cell.usedLength t33 (detC.pointer heap) ≤ L := by
        apply hreal33.usedLength_le_base detC hdetP hLpos
        rw [hbnw_all25 detC (by simp [detC])]
        have := hDetBound (v + 1) (by omega)
        simpa only [show pos + (v + 1) = pos + v + 1 by omega] using this
      obtain ⟨t34, bs34, bc34, hres34, hsb34, hcb34⟩ := w3_call_floor_base (by omega)
        (codeSlice_at_eq sl.p34 1 (by decide) rfl) t33 pc33 hreal33 acc
        ⟨.wide, 2⟩ detC ⟨.wide, 3⟩ hw2P hdetP hw3P (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)) (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
        ((r33 .x18 (by decide)).trans ((r32 .x18 (by decide)).trans ((r31 .x18 (by decide) (by decide)).trans
          ((r30 .x18 (by decide)).trans ((r29 .x18 (by decide)).trans ((r28 .x18 (by decide)).trans
            ((r27 .x18 (by decide)).trans r26_18)))))))
        ((r33 .x19 (by decide)).trans ((r32 .x19 (by decide)).trans r31_19))
        ((r33 .x20 (by decide)).trans r32_20) h33_17 _ _ rfl rfl (by dsimp only; omega) hdetPos
      have h29_34 : t34.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres34.registers .x29 (Or.inl rfl)).trans
          ((r33 .x29 (by decide)).trans ((r32 .x29 (by decide)).trans ((r31 .x29 (by decide) (by decide)).trans h29_30)))
      have h30_34 : t34.getReg .x30 = st.getReg .x30 :=
        (hres34.registers .x30 (Or.inr rfl)).trans
          ((r33 .x30 (by decide)).trans ((r32 .x30 (by decide)).trans ((r31 .x30 (by decide) (by decide)).trans
            ((r30 .x30 (by decide)).trans ((r29 .x30 (by decide)).trans ((r28 .x30 (by decide)).trans
              ((r27 .x30 (by decide)).trans ((r26 .x30 (by decide)).trans h30_25))))))))
      -- Value in `wide[3]` equals `dualNuInt sState.b ⟨pos + u, _⟩ (step + 1)`!
      have hquot_eq : (-(curC18 (.base ⟨.wide, 0⟩))).fdiv
          (Hex.GramSchmidt.Int.gramDet sState.b (pos + u - step) (by omega) : Int) =
          dualNuInt sState.b ⟨pos + u, by omega⟩ (step + 1) (by dsimp; omega) := by
        rw [hAccSum]; exact dualNuInt_step_fdiv sState.b hind ⟨pos + u, by omega⟩ step (by dsimp; omega)
      -- `6254..6286`: copy `wide[3] → w3DualNu[u * D + v]`
      obtain ⟨t35, c35, pc35, m35, r35_18, r35⟩ := ex_loadCellPtrConst (by omega) .x18
        (by decide) (by decide) Kind.wide.base Kind.wide.stride 3 (by decide) sl.p35 t34 hres34.pc h29_34
      have hsl_18_34 : ∀ slot < 64, t34.getMem (slotAddress heap slot) = t18.getMem (slotAddress heap slot) := fun slot hs =>
        (hres34.controls slot hs).trans ((getMem_of_mem_eq hm25_33 _).trans (hsl_18_25 slot hs))
      obtain ⟨t36, c36, pc36, m36, r36_21, r36⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x21 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.p36 0 (by decide) rfl) t35 pc35 ((r35 .x29 (by decide)).trans h29_34) acc.toBkz
      obtain ⟨t37, c37, pc37, m37, r37_22, r37⟩ := ex_load_slot (slot := SLOT_TMP0) (by omega) .x22 (by decide) (by unfold SLOT_TMP0; decide)
        (codeSlice_at_eq sl.p36 1 (by decide) rfl) t36 pc36
        ((r36 .x29 (by decide)).trans ((r35 .x29 (by decide)).trans h29_34)) acc.toBkz
      obtain ⟨t38, c38, pc38, m38, r38_20, r38⟩ := ex_w3_dualNu_ptr hcfg (by omega) .x20 .x21 .x22
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
        sl.p37 (codeSlice_at_eq sl.p38 0 (by decide) rfl) (codeSlice_at_eq sl.p38 1 (by decide) rfl) sl.p39
        t37 pc37 ((r37 .x29 (by decide)).trans ((r36 .x29 (by decide)).trans ((r35 .x29 (by decide)).trans h29_34)))
        ((r37 .x21 (by decide)).trans (r36_21.trans ((getMem_of_mem_eq m35 _).trans ((hsl_18_34 SLOT_U (by unfold SLOT_U; decide)).trans
          ((hsl18 SLOT_U (by unfold SLOT_U; decide) (by decide)).trans
            ((hsl_0_17 SLOT_U (by unfold SLOT_U; decide) (by decide) (by decide) (by decide)).trans hU'))))))
        (r37_22.trans ((getMem_of_mem_eq (m36.trans m35) _).trans ((hsl_18_34 SLOT_TMP0 (by unfold SLOT_TMP0; decide)).trans
          ((hsl18 SLOT_TMP0 (by unfold SLOT_TMP0; decide) (by decide)).trans hT0_17))))
      have hm34_38 : t38.mem = t34.mem := m38.trans (m37.trans (m36.trans m35))
      have hreal38 := hres34.realizes.of_mem_eq hm34_38
      let dDst : W3Cell := ⟨.w3DualNu, u * dualNuDim cfg + v⟩
      have hdDstP : dDst.placed cfg := w3DualNu_placed (by omega) (by omega)
      have hlen38_3 : Digit32Cell.usedLength t38 ((Cell.mk .wide 3).pointer heap) ≤ L := by
        apply hreal38.usedLength_le_base ⟨.wide, 3⟩ hw3P hLpos
        simp only [updateMap, ↓reduceIte, hw2Val, hdetVal, hquot_eq]
        exact hDualBound u (step + 1) (by omega) hus
      obtain ⟨t39, hres39, _⟩ := w3_call_copy (by omega) (codeSlice_at_eq sl.p40 0 (by decide) rfl)
        t38 pc38 hreal38 acc (.bkz (.base ⟨.wide, 3⟩)) (.w3 dDst)
        hw3P trivial hdDstP (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
        ((r38 .x18 (by decide) (by decide) (by decide)).trans ((r37 .x18 (by decide)).trans ((r36 .x18 (by decide)).trans r35_18)))
        r38_20 _ rfl (hlen38_3.trans hL_w3)
      have h29_39 : t39.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres39.registers .x29 (Or.inl rfl)).trans
          ((r38 .x29 (by decide) (by decide) (by decide)).trans ((r37 .x29 (by decide)).trans
            ((r36 .x29 (by decide)).trans ((r35 .x29 (by decide)).trans h29_34))))
      have h30_39 : t39.getReg .x30 = st.getReg .x30 :=
        (hres39.registers .x30 (Or.inr rfl)).trans
          ((r38 .x30 (by decide) (by decide) (by decide)).trans ((r37 .x30 (by decide)).trans
            ((r36 .x30 (by decide)).trans ((r35 .x30 (by decide)).trans h30_34))))
      have hsl_0_39 : ∀ slot < 64, slot ≠ SLOT_TMP0 → slot ≠ SLOT_R → slot ≠ SLOT_LIMIT →
          t39.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) := fun slot hs h1 h2 h3 =>
        (hres39.controls slot hs).trans ((getMem_of_mem_eq hm34_38 _).trans ((hsl_18_34 slot hs).trans
          ((hsl18 slot hs h2).trans (hsl_0_17 slot hs h1 h2 h3))))
      -- `6287..6290`: `step := step + 1; JAL x0 DBS_I_HEAD`
      obtain ⟨t40, c40, pc40, m40, r40_21, r40⟩ := ex_load_slot (slot := SLOT_W3_I) (by omega) .x21 (by decide) (by unfold SLOT_W3_I; decide)
        (codeSlice_at_eq sl.p40 1 (by decide) rfl) t39 hres39.pc h29_39 acc.toBkz
      obtain ⟨t41, c41, pc41, m41, r41_21, r41⟩ := ex_addi (by omega) .x21 .x21 (by decide) 1
        (codeSlice_at_eq sl.p40 2 (by decide) rfl) t40 pc40
      have h41_21 : t41.getReg .x21 = BitVec.ofNat 64 (step + 1) := by
        rw [r41_21, r40_21, hsl_0_39 SLOT_W3_I (by unfold SLOT_W3_I; decide) (by decide) (by decide) (by decide), hI',
            show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      obtain ⟨t42, c42, pc42, hreal42, hI42, hsl42, r42⟩ := ex_w3_store_slot (slot := SLOT_W3_I) (by omega) .x21
        (by unfold SLOT_W3_I; decide) (codeSlice_at_eq sl.p40 3 (by decide) rfl)
        t41 pc41 ((r41 .x29 (by decide)).trans ((r40 .x29 (by decide)).trans h29_39))
        (hres39.realizes.of_mem_eq (m41.trans m40)) acc
      obtain ⟨t43, c43, pc43, m43, r43⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_DBS_I_HEAD; omega)
        (codeSlice_at_eq sl.p40 4 (by decide) rfl) t42 pc42
      have hsl_0_43 : ∀ slot < 64, slot ≠ SLOT_W3_I → slot ≠ SLOT_TMP0 → slot ≠ SLOT_R → slot ≠ SLOT_LIMIT →
          t43.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) := fun slot hs h0 h1 h2 h3 =>
        (getMem_of_mem_eq m43 _).trans ((hsl42 slot hs h0).trans ((getMem_of_mem_eq (m41.trans m40) _).trans (hsl_0_39 slot hs h1 h2 h3)))
      let cm34 := updateMap cm25 (.base ⟨.wide, 3⟩) ((cm25 (.base ⟨.wide, 2⟩)).fdiv (cm25 (.base detC)))
      let cm39 := updateBkzCells cm34 (.w3 dDst) (w3CellVal cm34 curW (.bkz (.base ⟨.wide, 3⟩)))
      let cw39 := updateW3Cells curW (.w3 dDst) (w3CellVal cm34 curW (.bkz (.base ⟨.wide, 3⟩)))
      have hbnw_39 : BaseNonWideEq curC cm39 := by
        intro c hnw
        have h0 : AnyCell.base c ≠ .base ⟨.wide, 0⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
        have h1 : AnyCell.base c ≠ .base ⟨.wide, 1⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
        have h2 : AnyCell.base c ≠ .base ⟨.wide, 2⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
        have h3 : AnyCell.base c ≠ .base ⟨.wide, 3⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
        have hb18 := hbnw18 c hnw
        simp only [cm39, cm34, cm25, cm20, updateBkzCells, updateMap, h0, h1, h2, h3, ↓reduceIte] at hb18 ⊢
        exact hb18
      have hWtab1 : ∀ t', u - (step + 1) ≤ t' → t' ≤ u →
          addLiveW3 curL (.w3 dDst) ⟨.w3DualNu, u * dualNuDim cfg + t'⟩ ∧
          cw39 ⟨.w3DualNu, u * dualNuDim cfg + t'⟩ = dualNuInt sState.b ⟨pos + u, by omega⟩ (u - t') (by dsimp; omega) := by
        intro t' ht1 ht2
        by_cases htv' : t' = v
        · subst htv'
          refine ⟨Or.inr rfl, ?_⟩
          simp only [cw39, dDst, cm34, updateW3Cells, updateMap, ↓reduceIte, w3CellVal, hw2Val, hdetVal, hquot_eq]
          have hd_eq : u - v = step + 1 := by dsimp [v]; omega
          have haux : ∀ (a b : Nat) (ha : a ≤ pos + u) (hb : b ≤ pos + u), a = b →
              dualNuInt sState.b ⟨pos + u, by omega⟩ a ha = dualNuInt sState.b ⟨pos + u, by omega⟩ b hb := by
            rintro a _ _ _ rfl; rfl
          exact haux _ _ _ _ hd_eq.symm
        · have ⟨hL', hW'⟩ := hWtab t' (by omega) ht2
          have hne : (W3Cell.mk .w3DualNu (u * dualNuDim cfg + t')) ≠ dDst := fun h => by
            injection h with _ hidx
            have ⟨_, hbEq⟩ := w3DualNu_idx_inj (by omega) (by omega) hidx; exact htv' hbEq
          exact ⟨Or.inl hL', by simp only [cw39, updateW3Cells, updateMap, hne, ↓reduceIte]; exact hW'⟩
      obtain ⟨t44, bs44, bc44, curL2, curC2, curW2, hc44, hbs44, hbc44, pc44, hreal44, hlm44, hbnw44, hbkz44, hAll44, hWO44, hsl44, h29_44, h30_44⟩ :=
        ih (step + 1) (by omega) (addLiveW3 curL (.w3 dDst)) cm39 cw39 t43 pc43
          ((r43 .x29).trans ((r42 .x29).trans ((r41 .x29 (by decide)).trans ((r40 .x29 (by decide)).trans h29_39))))
          ((hsl_0_43 SLOT_POS (by unfold SLOT_POS; decide) (by decide) (by decide) (by decide) (by decide)).trans hP')
          ((hsl_0_43 SLOT_U (by unfold SLOT_U; decide) (by decide) (by decide) (by decide) (by decide)).trans hU')
          ((getMem_of_mem_eq m43 _).trans (hI42.trans h41_21)) (hreal42.of_mem_eq m43) (hbnw.trans hbnw_39) hWtab1
      have hbud_mono : Digit32Floor.budget (Digit32Cell.usedLength t33 ((Cell.mk .wide 2).pointer heap))
          (Digit32Cell.usedLength t33 (detC.pointer heap)) ≤ Digit32Floor.budget (2 * L + 2) L := by
        unfold Digit32Floor.budget
        set n0 := Digit32Cell.usedLength t33 ((Cell.mk .wide 2).pointer heap)
        set m0 := Digit32Cell.usedLength t33 (detC.pointer heap)
        have hn0 : n0 ≤ 2 * L + 1 := hlen33_2
        have hm0 : m0 ≤ L := hlen33_d
        have hsub2 : 2 * L + 2 - L + 1 = L + 3 := by omega
        rw [hsub2]
        by_cases hmn : m0 ≤ n0
        · have hterm : (n0 - m0 + 1) * (30 * m0 + 87) ≤ (L + 3) * (30 * L + 87) := by
            have h1 : n0 - m0 + 1 ≤ 2 * L + 2 - m0 := by omega
            have h2 := Nat.mul_le_mul_right (30 * m0 + 87) h1
            have h3 : (2 * L + 2 - m0) * (30 * m0 + 87) ≤ (L + 3) * (30 * L + 87) := by
              set d := L - m0
              have hm_eq : m0 = L - d := by omega
              have hsub_eq : 2 * L + 2 - m0 = L + 2 + d := by omega
              rw [hsub_eq]
              have hcast : (((L + 2 + d) * (30 * m0 + 87) : Nat) : Int) ≤ (((L + 3) * (30 * L + 87) : Nat) : Int) := by
                have hmd : (m0 : Int) + (d : Int) = (L : Int) := by exact_mod_cast (show m0 + d = L by omega)
                have hd_nn : (0 : Int) ≤ (d : Int) := Int.natCast_nonneg d
                have hL_nn : (0 : Int) ≤ (L : Int) := Int.natCast_nonneg L
                have hd2 : (0 : Int) ≤ (d : Int) * ((d : Int) - 1) := by
                  rcases Nat.eq_zero_or_pos d with hd0 | hd1
                  · simp [hd0]
                  · have : (1 : Int) ≤ (d : Int) := by exact_mod_cast hd1
                    nlinarith only [hd_nn, this]
                push_cast
                nlinarith only [hmd, hd_nn, hL_nn, hd2]
              exact_mod_cast hcast
            exact h2.trans h3
          omega
        · have hsub0 : n0 - m0 = 0 := by omega
          rw [hsub0]
          have hterm : (0 + 1) * (30 * m0 + 87) ≤ (L + 3) * (30 * L + 87) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
      have hst_mul : (step + 1) * (14 * L * L + 140 * L + 340) ≤ s * (14 * L * L + 140 * L + 340) :=
        Nat.mul_le_mul_right _ (by omega)
      have hcps_p1 := c1.trans c2 |>.trans c3 |>.trans c4 |>.trans c5 |>.trans c6 |>.trans c7 |>.trans c8 |>.trans c9 |>.trans c10 |>.trans hres11.execution |>.trans c12 |>.trans c13 |>.trans c14 |>.trans c15 |>.trans c16 |>.trans c17 |>.trans hc18
      have hcps_p2 := c19.trans c20 |>.trans hres21.execution |>.trans c22 |>.trans c23 |>.trans c24 |>.trans hres25.execution |>.trans c26 |>.trans c27 |>.trans c28 |>.trans c29 |>.trans c30 |>.trans c31 |>.trans c32 |>.trans c33 |>.trans hres34.execution |>.trans c35 |>.trans c36 |>.trans c37 |>.trans c38 |>.trans hres39.execution
      have hcps_step := (hcps_p1.trans hcps_p2).trans (((c40.trans c41).trans c42).trans c43)
      dsimp only [W3AnyCell.pointer, AnyCell.pointer] at hcps_step hcb25
      have hfuel_i : (fuel + 1) * (s * (14 * L * L + 140 * L + 340) + Digit32Floor.budget (2 * L + 2) L + 110 * L + 400) =
          fuel * (s * (14 * L * L + 140 * L + 340) + Digit32Floor.budget (2 * L + 2) L + 110 * L + 400) +
          (s * (14 * L * L + 140 * L + 340) + Digit32Floor.budget (2 * L + 2) L + 110 * L + 400) := by ring
      refine ⟨t44, _, _, curL2, curC2, curW2, hcps_step.trans hc44, by omega, by omega, pc44, hreal44,
        fun wc hw => hlm44 wc (Or.inl hw), hbnw_39.trans hbnw44,
        fun c => (hbkz44 c).trans (by
          have hne0 : AnyCell.bkz c ≠ AnyCell.base ⟨.wide, 0⟩ := fun h => by cases h
          have hne1 : AnyCell.bkz c ≠ AnyCell.base ⟨.wide, 1⟩ := fun h => by cases h
          have hne2 : AnyCell.bkz c ≠ AnyCell.base ⟨.wide, 2⟩ := fun h => by cases h
          have hne3 : AnyCell.bkz c ≠ AnyCell.base ⟨.wide, 3⟩ := fun h => by cases h
          have hb18 := hbkz18 c
          simp only [cm39, cm34, cm25, cm20, updateBkzCells, updateMap, hne0, hne1, hne2, hne3, ↓reduceIte] at hb18 ⊢
          exact hb18),
        hAll44, fun wc hne => (hWO44 wc fun v' hv' => hne v' (by omega)).trans (by
          have hneV : wc ≠ dDst := hne v (by dsimp [v]; omega)
          simp only [cw39, updateW3Cells, updateMap, hneV, ↓reduceIte]),
        fun slot hs h0 h1 h2 h3 => (hsl44 slot hs h0 h1 h2 h3).trans (hsl_0_43 slot hs h0 h1 h2 h3),
        h29_44, h30_44.trans ((r43 .x30).trans ((r42 .x30).trans ((r41 .x30 (by decide)).trans ((r40 .x30 (by decide)).trans h30_39))))⟩
  -- Helper: outer `u`-loop (`0 ≤ u ≤ s`)
  have hULoop : ∀ (fuel u : Nat) (hfu : u + fuel = s)
      (curL : W3Cell → Prop) (curC : AnyCell → Int) (curW : W3Cell → Int) (st : State),
      st.pc = pcAt IDX_W3_DBS_U_HEAD →
      st.getReg .x29 = BitVec.ofNat 64 heap →
      st.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos →
      st.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s →
      st.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u →
      W3Realizes cfg st heap live curL curC curW words w3Words →
      BaseNonWideEq cells curC →
      (∀ a b, b ≤ a → (hau : a < u) →
        curL ⟨.w3DualNu, a * dualNuDim cfg + b⟩ ∧
        curW ⟨.w3DualNu, a * dualNuDim cfg + b⟩ = dualNuInt sState.b ⟨pos + a, by dsimp [s] at hfu; omega⟩ (a - b) (by dsimp; omega)) →
      ∃ st' bs bc curL' curC' curW',
        Cps (bkzImage cfg) regions st st' bs bc ∧
        bs ≤ fuel * (s * (s * (14 * L * L + 140 * L + 340) + Digit32Floor.budget (2 * L + 2) L + 110 * L + 400) + 6 * L + 80) + 4 ∧
        bc ≤ fuel * (s * (s * (14 * L * L + 140 * L + 340) + Digit32Floor.budget (2 * L + 2) L + 110 * L + 400) + 6 * L + 80) + 4 ∧
        st'.pc = pcAt IDX_W3_DBS_U_EXIT ∧
        W3Realizes cfg st' heap live curL' curC' curW' words w3Words ∧
        (∀ wc, curL wc → curL' wc) ∧
        BaseNonWideEq curC curC' ∧
        (∀ c : BkzCell, curC' (.bkz c) = curC (.bkz c)) ∧
        (∀ a b, b ≤ a → (has : a < s) →
          curL' ⟨.w3DualNu, a * dualNuDim cfg + b⟩ ∧
          curW' ⟨.w3DualNu, a * dualNuDim cfg + b⟩ = dualNuInt sState.b ⟨pos + a, by dsimp [s] at has; omega⟩ (a - b) (by dsimp; omega)) ∧
        (∀ wc : W3Cell, wc.kind ≠ .w3DualNu → curW' wc = curW wc) ∧
        SlotsBelowEq heap 54 st st' ∧
        st'.getReg .x29 = BitVec.ofNat 64 heap ∧
        st'.getReg .x30 = st.getReg .x30 := by
    intro fuel
    induction fuel with
    | zero =>
      intro u hfu curL curC curW st hpc h29' hP' hS' hU' hreal' _ hDone
      obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x21 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.p0 1 (by decide) rfl) st hpc h29' acc.toBkz
      obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_S) (by omega) .x22 (by decide) (by unfold SLOT_S; decide)
        (codeSlice_at_eq sl.p0 2 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
      obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_DBS_U_EXIT; omega)
        .x21 .x22 (codeSlice_at_eq sl.p0 3 (by decide) rfl) (codeSlice_at_eq sl.p0 4 (by decide) rfl) t2 pc2
      have hnotlt : ¬ (t2.getReg .x21).toNat < (t2.getReg .x22).toNat := by
        rw [r2 .x21 (by decide), r1_21, hU', r2_22, getMem_of_mem_eq m1 _, hS']
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [ite_eq_right hnotlt] at pc3
      have hm : t3.mem = st.mem := m3.trans (m2.trans m1)
      refine ⟨t3, _, _, curL, curC, curW, (c1.trans c2).trans c3, by omega, by omega, pc3, hreal'.of_mem_eq hm,
        fun _ h => h, BaseNonWideEq.refl curC, fun _ => rfl,
        fun a b hba has => hDone a b hba (by omega), fun _ _ => rfl, SlotsBelowEq.of_mem_eq hm,
        (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29')),
        (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))⟩
    | succ fuel ih =>
      intro u hfu curL curC curW st hpc h29' hP' hS' hU' hreal' hbnw hDone
      have hus : u < s := by omega
      -- `6005..6051`: check `u < s`, copy `det[pos+u] → w3DualNu[u*D + u]`, set `SLOT_W3_I := 0`
      obtain ⟨t1, c1, pc1, m1, r1_21, r1⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x21 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.p0 1 (by decide) rfl) st hpc h29' acc.toBkz
      obtain ⟨t2, c2, pc2, m2, r2_22, r2⟩ := ex_load_slot (slot := SLOT_S) (by omega) .x22 (by decide) (by unfold SLOT_S; decide)
        (codeSlice_at_eq sl.p0 2 (by decide) rfl) t1 pc1 ((r1 .x29 (by decide)).trans h29') acc.toBkz
      obtain ⟨t3, bs3, c3, hbs3, pc3, m3, r3⟩ := ex_bltu_jal (by omega) (by unfold IDX_W3_DBS_U_EXIT; omega)
        .x21 .x22 (codeSlice_at_eq sl.p0 3 (by decide) rfl) (codeSlice_at_eq sl.p0 4 (by decide) rfl) t2 pc2
      have hlt_us : (t2.getReg .x21).toNat < (t2.getReg .x22).toNat := by
        rw [r2 .x21 (by decide), r1_21, hU', r2_22, getMem_of_mem_eq m1 _, hS']
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hus
      rw [ite_eq_left hlt_us] at pc3
      have hm03 : t3.mem = st.mem := m3.trans (m2.trans m1)
      have h29_3 : t3.getReg .x29 = BitVec.ofNat 64 heap :=
        (r3 .x29).trans ((r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29'))
      have h30_3 : t3.getReg .x30 = st.getReg .x30 :=
        (r3 .x30).trans ((r2 .x30 (by decide)).trans (r1 .x30 (by decide)))
      obtain ⟨t4, c4, pc4, m4, r4_21, r4⟩ := ex_load_slot (slot := SLOT_POS) (by omega) .x21 (by decide) (by unfold SLOT_POS; decide)
        (codeSlice_at_eq sl.p0 5 (by decide) rfl) t3 pc3 h29_3 acc.toBkz
      obtain ⟨t5, c5, pc5, m5, r5_22, r5⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x22 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.p0 6 (by decide) rfl) t4 pc4 ((r4 .x29 (by decide)).trans h29_3) acc.toBkz
      obtain ⟨t6, c6, pc6, m6, r6_21, r6⟩ := ex_add (by omega) .x21 .x21 .x22 (by decide)
        (codeSlice_at_eq sl.p0 7 (by decide) rfl) t5 pc5
      have h6_21 : t6.getReg .x21 = BitVec.ofNat 64 (pos + u) := by
        rw [r6_21, r5 .x21 (by decide), r4_21, getMem_of_mem_eq hm03 _, hP',
            r5_22, getMem_of_mem_eq (m4.trans hm03) _, hU', ← BitVec.ofNat_add]
      have h29_6 : t6.getReg .x29 = BitVec.ofNat 64 heap :=
        (r6 .x29 (by decide)).trans ((r5 .x29 (by decide)).trans ((r4 .x29 (by decide)).trans h29_3))
      obtain ⟨t7, c7, pc7, m7, r7_18, r7⟩ := ex_loadCellPtrReg (by omega) .x18 .x21
        (by decide) (by decide) (by decide) (by decide) (by decide)
        Kind.determinant.base Kind.determinant.stride (by decide) (by decide) sl.p1 t6 pc6 h29_6 h6_21
      obtain ⟨t8, c8, pc8, m8, r8_22, r8⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x22 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.p2 0 (by decide) rfl) t7 pc7 ((r7 .x29 (by decide) (by decide)).trans h29_6) acc.toBkz
      have hm08 : t8.mem = st.mem := m8.trans (m7.trans (m6.trans (m5.trans (m4.trans hm03))))
      obtain ⟨t9, c9, pc9, m9, r9_20, r9⟩ := ex_w3_dualNu_ptr hcfg (by omega) .x20 .x22 .x22
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
        sl.p3 (codeSlice_at_eq sl.p4 0 (by decide) rfl) (codeSlice_at_eq sl.p4 1 (by decide) rfl) sl.p5
        t8 pc8 ((r8 .x29 (by decide)).trans ((r7 .x29 (by decide) (by decide)).trans h29_6))
        (r8_22.trans ((getMem_of_mem_eq (m7.trans (m6.trans (m5.trans (m4.trans hm03)))) _).trans hU'))
        (r8_22.trans ((getMem_of_mem_eq (m7.trans (m6.trans (m5.trans (m4.trans hm03)))) _).trans hU'))
      have hm09 : t9.mem = st.mem := m9.trans hm08
      have hreal9 := hreal'.of_mem_eq hm09
      let detU : Cell := ⟨.determinant, pos + u⟩
      let dDiag : W3Cell := ⟨.w3DualNu, u * dualNuDim cfg + u⟩
      have hdetUP : detU.placed := det_placed_of_le (by omega)
      have hdDiagP : dDiag.placed cfg := w3DualNu_placed (by omega) (by omega)
      have hlenDetU : Digit32Cell.usedLength t9 (detU.pointer heap) ≤ L :=
        hreal9.usedLength_le_base detU hdetUP hLpos ((hbnw detU (by simp [detU])).symm ▸ hDetBound u (by omega))
      obtain ⟨t10, hres10, _⟩ := w3_call_copy (by omega) (codeSlice_at_eq sl.p6 0 (by decide) rfl)
        t9 pc9 hreal9 acc (.bkz (.base detU)) (.w3 dDiag)
        hdetUP trivial hdDiagP (by intro h; cases h)
        ((r9 .x18 (by decide) (by decide) (by decide)).trans ((r8 .x18 (by decide)).trans r7_18))
        r9_20 _ rfl (hlenDetU.trans hL_w3)
      have h29_10 : t10.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres10.registers .x29 (Or.inl rfl)).trans
          ((r9 .x29 (by decide) (by decide) (by decide)).trans ((r8 .x29 (by decide)).trans
            ((r7 .x29 (by decide) (by decide)).trans h29_6)))
      have h30_10 : t10.getReg .x30 = st.getReg .x30 :=
        (hres10.registers .x30 (Or.inr rfl)).trans
          ((r9 .x30 (by decide) (by decide) (by decide)).trans ((r8 .x30 (by decide)).trans
            ((r7 .x30 (by decide) (by decide)).trans ((r6 .x30 (by decide)).trans
              ((r5 .x30 (by decide)).trans ((r4 .x30 (by decide)).trans h30_3))))))
      obtain ⟨t11, c11, pc11, hreal11, hI11, hsl11, r11⟩ := ex_w3_store_slot (slot := SLOT_W3_I) (by omega) .x0
        (by unfold SLOT_W3_I; decide) (codeSlice_at_eq sl.p6 1 (by decide) rfl)
        t10 hres10.pc h29_10 hres10.realizes acc
      have hsl_0_11 : ∀ slot < 64, slot ≠ SLOT_W3_I → t11.getMem (slotAddress heap slot) = st.getMem (slotAddress heap slot) :=
        fun slot hs hne => (hsl11 slot hs hne).trans ((hres10.controls slot hs).trans (getMem_of_mem_eq hm09 _))
      have hDiagVal : curC (.base detU) = dualNuInt sState.b ⟨pos + u, by omega⟩ 0 (by omega) := by
        rw [hbnw detU (by simp [detU]), hnat.det_eq (pos + u) (by omega), hvalid.d_eq (pos + u) (by omega)]
        simp [dualNuInt]
      -- Run `hILoop u` (`step = 0 .. u - 1`)
      obtain ⟨t12, bs12, bc12, curL1, curC1, curW1, hc12, hbs12, hbc12, pc12, hreal12, hlm12, hbnw12, hbkz12, hRow12, hWO12, hsl12, h29_12, h30_12⟩ :=
        hILoop u hus u 0 (by omega) (addLiveW3 curL (.w3 dDiag)) curC
          (updateW3Cells curW (.w3 dDiag) (w3CellVal curC curW (.bkz (.base detU))))
          t11 pc11 ((r11 .x29).trans h29_10)
          ((hsl_0_11 SLOT_POS (by unfold SLOT_POS; decide) (by decide)).trans hP')
          ((hsl_0_11 SLOT_U (by unfold SLOT_U; decide) (by decide)).trans hU')
          (hI11.trans (MachineState.getReg_x0 t10)) hreal11 hbnw
          (fun t' ht1 ht2 => by
            have htu' : t' = u := by omega
            subst htu'
            refine ⟨Or.inr rfl, ?_⟩
            simp only [updateW3Cells, updateMap, dDiag, ↓reduceIte, w3CellVal, Nat.sub_self, hDiagVal])
      -- `6291..6294`: `u := u + 1; JAL x0 DBS_U_HEAD`
      obtain ⟨t13, c13, pc13, m13, r13_21, r13⟩ := ex_load_slot (slot := SLOT_U) (by omega) .x21 (by decide) (by unfold SLOT_U; decide)
        (codeSlice_at_eq sl.p40 5 (by decide) rfl) t12 pc12 h29_12 acc.toBkz
      obtain ⟨t14, c14, pc14, m14, r14_21, r14⟩ := ex_addi (by omega) .x21 .x21 (by decide) 1
        (codeSlice_at_eq sl.p40 6 (by decide) rfl) t13 pc13
      have h14_21 : t14.getReg .x21 = BitVec.ofNat 64 (u + 1) := by
        rw [r14_21, r13_21,
            hsl12 SLOT_U (by unfold SLOT_U; decide) (by decide) (by decide) (by decide) (by decide),
            hsl_0_11 SLOT_U (by unfold SLOT_U; decide) (by decide), hU',
            show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      obtain ⟨t15, c15, pc15, hreal15, hU15, hsl15, r15⟩ := ex_w3_store_slot (slot := SLOT_U) (by omega) .x21
        (by unfold SLOT_U; decide) (codeSlice_at_eq sl.p40 7 (by decide) rfl)
        t14 pc14 ((r14 .x29 (by decide)).trans ((r13 .x29 (by decide)).trans h29_12))
        (hreal12.of_mem_eq (m14.trans m13)) acc
      obtain ⟨t16, c16, pc16, m16, r16⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_DBS_U_HEAD; omega)
        (codeSlice_at_eq sl.p40 8 (by decide) rfl) t15 pc15
      have hsl_0_16 : SlotsBelowEq heap 54 st t16 := fun slot hsl => by
        have hs64 : slot < 64 := by omega
        have hU'ne : slot ≠ SLOT_U := by unfold SLOT_U; omega
        have hIne : slot ≠ SLOT_W3_I := by unfold SLOT_W3_I; omega
        have hT0ne : slot ≠ SLOT_TMP0 := by unfold SLOT_TMP0; omega
        have hRne : slot ≠ SLOT_R := by unfold SLOT_R; omega
        have hLmne : slot ≠ SLOT_LIMIT := by unfold SLOT_LIMIT; omega
        exact (getMem_of_mem_eq m16 _).trans ((hsl15 slot hs64 hU'ne).trans ((getMem_of_mem_eq (m14.trans m13) _).trans
          ((hsl12 slot hs64 hIne hT0ne hRne hLmne).trans (hsl_0_11 slot hs64 hIne))))
      have hDone1 : ∀ a b, b ≤ a → (hau : a < u + 1) →
          curL1 ⟨.w3DualNu, a * dualNuDim cfg + b⟩ ∧
          curW1 ⟨.w3DualNu, a * dualNuDim cfg + b⟩ = dualNuInt sState.b ⟨pos + a, by dsimp [s] at hus; omega⟩ (a - b) (by dsimp; omega) := by
        intro a b hba hau
        by_cases ha : a = u
        · subst ha; exact hRow12 b hba
        · have ⟨hL0, hW0⟩ := hDone a b hba (by omega)
          have hne_row : ∀ v', v' < u → (W3Cell.mk .w3DualNu (a * dualNuDim cfg + b)) ≠ ⟨.w3DualNu, u * dualNuDim cfg + v'⟩ :=
            fun v' hv' h => by injection h with _ hidx; have ⟨haEq, _⟩ := w3DualNu_idx_inj (by omega) (by omega) hidx; omega
          have hne_d : (W3Cell.mk .w3DualNu (a * dualNuDim cfg + b)) ≠ dDiag := fun h => by
            injection h with _ hidx; have ⟨haEq, _⟩ := w3DualNu_idx_inj (by omega) (by omega) hidx; omega
          exact ⟨hlm12 _ (Or.inl hL0), (hWO12 _ hne_row).trans (by simp [updateW3Cells, updateMap, hne_d, hW0])⟩
      obtain ⟨t17, bs17, bc17, curL2, curC2, curW2, hc17, hbs17, hbc17, pc17, hreal17, hlm17, hbnw17, hbkz17, hAll17, hWO17, hsl17, h29_17, h30_17⟩ :=
        ih (u + 1) (by omega) curL1 curC1 curW1 t16 pc16
          ((r16 .x29).trans ((r15 .x29).trans ((r14 .x29 (by decide)).trans ((r13 .x29 (by decide)).trans h29_12))))
          ((hsl_0_16 SLOT_POS (by unfold SLOT_POS; decide)).trans hP')
          ((hsl_0_16 SLOT_S (by unfold SLOT_S; decide)).trans hS')
          ((getMem_of_mem_eq m16 _).trans (hU15.trans h14_21)) (hreal15.of_mem_eq m16) (hbnw.trans hbnw12) hDone1
      have hu_mul : u * (s * (14 * L * L + 140 * L + 340) + Digit32Floor.budget (2 * L + 2) L + 110 * L + 400) ≤
          s * (s * (14 * L * L + 140 * L + 340) + Digit32Floor.budget (2 * L + 2) L + 110 * L + 400) :=
        Nat.mul_le_mul_right _ (by omega)
      have hfuel_u : (fuel + 1) * (s * (s * (14 * L * L + 140 * L + 340) + Digit32Floor.budget (2 * L + 2) L + 110 * L + 400) + 6 * L + 80) =
          fuel * (s * (s * (14 * L * L + 140 * L + 340) + Digit32Floor.budget (2 * L + 2) L + 110 * L + 400) + 6 * L + 80) +
          (s * (s * (14 * L * L + 140 * L + 340) + Digit32Floor.budget (2 * L + 2) L + 110 * L + 400) + 6 * L + 80) := by ring
      have hcps_step := (((((((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9).trans hres10.execution).trans c11).trans hc12).trans (((c13.trans c14).trans c15).trans c16)
      dsimp only [W3AnyCell.pointer, AnyCell.pointer] at hcps_step
      refine ⟨t17, _, _, curL2, curC2, curW2, hcps_step.trans hc17, by omega, by omega, pc17, hreal17,
        fun wc hw => hlm17 wc (hlm12 wc (Or.inl hw)), hbnw12.trans hbnw17,
        fun c => (hbkz17 c).trans (hbkz12 c), hAll17,
        fun wc hne => (hWO17 wc hne).trans ((hWO12 wc (fun _ _ h => hne (congrArg W3Cell.kind h))).trans
          (by have hneD : wc ≠ dDiag := fun h => hne (congrArg W3Cell.kind h); simp [updateW3Cells, updateMap, hneD])),
        hsl_0_16.trans hsl17, h29_17,
        h30_17.trans ((r16 .x30).trans ((r15 .x30).trans ((r14 .x30 (by decide)).trans ((r13 .x30 (by decide)).trans (h30_12.trans ((r11 .x30).trans h30_10))))))⟩
  -- Execute full `u`-loop (`u = 0 .. s - 1`)
  obtain ⟨stU, bsU, bcU, w3LiveU, cellsU, w3CellsU, hcU, hbsU, hbcU, hpcU, hrealU, hlmU, hbnwU, hbkzU, hAllU, hWOU, hslU, h29_U, h30_U⟩ :=
    hULoop s 0 (by omega) w3Live cells w3Cells su0 hpcu0 ((hru0 .x29).trans h29)
      ((hslu0 SLOT_POS (by unfold SLOT_POS; decide) (by decide)).trans hPos)
      ((hslu0 SLOT_S (by unfold SLOT_S; decide) (by decide)).trans hS)
      (hU0.trans (MachineState.getReg_x0 s0)) hrealu0 (BaseNonWideEq.refl cells) (fun _ _ _ h => absurd h (Nat.not_lt_zero _))
  -- `6295`: `JAL x1 LEAF_DUAL_TOGGLE`, then `blk37_leafDualToggle_at`, then `6296`: `JAL x0 IDX_COMPUTE_WEIGHTS`
  obtain ⟨stJ, hcJ, hpcJ, hmJ, hrJ_1, hrJ⟩ := ex_jal_x1 (by omega) (by unfold LEAF_DUAL_TOGGLE; omega)
    (codeSlice_at_eq sl.p40 9 (by decide) rfl) stU hpcU
  have hsl_0_u0 : SlotsBelowEq heap 54 s0 su0 := fun slot hsl => hslu0 slot (by omega) (by unfold SLOT_U; omega)
  have hsl_0_U : SlotsBelowEq heap 54 s0 stU := hsl_0_u0.trans hslU
  obtain ⟨stT, bsT, bcT, cellsT, hcT, hbsT, hbcT, hpcT, hrealT, hbnwT, hbkzT, hslT, _, h29_T, h30_T⟩ :=
    blk37_leafDualToggle_at hcfg hw3 hLpos hLLe hpos (by omega) hsD (by omega) acc
      (fun a b hba has => (hAllU a b (by omega) has).1)
      (fun r u hur hrs => (hbnwU ⟨.nu, 1024 * (pos + r) + (pos + u)⟩ (by simp)).symm ▸ hNuBound r u hur hrs)
      (fun a b hba has => (hAllU a b (by omega) has).2.symm ▸ hDualBound a (a - b) (by omega) has)
      (fun j hj => (hbnwU ⟨.determinant, pos + j⟩ (by simp)).symm ▸ hDetBound j hj)
      stJ hpcJ hrJ_1 ((hrJ .x29 (by decide)).trans h29_U)
      ((getMem_of_mem_eq hmJ _).trans ((hsl_0_U SLOT_POS (by unfold SLOT_POS; decide)).trans hPos))
      ((getMem_of_mem_eq hmJ _).trans ((hsl_0_U SLOT_STOP (by unfold SLOT_STOP; decide)).trans hStop))
      ((getMem_of_mem_eq hmJ _).trans ((hsl_0_U SLOT_S (by unfold SLOT_S; decide)).trans hS))
      (hrealU.of_mem_eq hmJ)
  obtain ⟨stEnd, hcEnd, hpcEnd, hmEnd, hrEnd⟩ := ex_jal_x0 (by omega) (by unfold IDX_COMPUTE_WEIGHTS; omega)
    (codeSlice_at_eq sl.p40 10 (by decide) rfl) stT hpcT
  -- Relate `toggleBaseCells cfg pos stop cellsU w3CellsU` and `toggleBaseCells cfg pos stop cells w3CellsU`
  have hbnw_tog : BaseNonWideEq (toggleBaseCells cfg pos stop cells w3CellsU) cellsT := by
    intro c hnw
    rw [hbnwT c hnw]
    rcases c with ⟨kind, idx⟩
    cases kind with
    | wide => exact absurd rfl hnw
    | determinant => unfold toggleBaseCells; dsimp only; split_ifs <;> exact hbnwU _ (by simp)
    | nu => unfold toggleBaseCells; dsimp only; split_ifs; rfl; exact hbnwU _ (by simp)
    | _ => exact hbnwU _ (by simp)
  have hw3_tog_eq : toggleW3Cells cfg pos stop cellsU w3CellsU = toggleW3Cells cfg pos stop cells w3CellsU := by
    funext wc; cases wc with
    | mk kind idx =>
      cases kind with
      | w3SavedDet => rfl
      | w3DualNu =>
        unfold toggleW3Cells; dsimp only
        split_ifs with hD hba
        · exact hbnwU ⟨.nu, _⟩ (by simp)
        · rfl
        · rfl
  have hmemDual : HasBlockMem cellsT pos stop (dualModel sState pos stop (by omega) hstop) :=
    (toggle_to_dualModel (cfg := cfg) (by omega) hstop hk hnat
      (fun a b hba has => (hAllU a b (by omega) has).2)).of_nonWideEq hbnw_tog
  have hrealEnd := hrealT.of_mem_eq hmEnd
  rw [hw3_tog_eq] at hrealEnd
  have hcyc_s3 : s * (s * (s * (14 * L * L + 140 * L + 340) + Digit32Floor.budget (2 * L + 2) L + 110 * L + 400) + 6 * L + 80) ≤
      s * s * s * (14 * L * L + 160 * L + 400) + s * s * (Digit32Floor.budget (2 * L + 2) L + 120 * L + 500) := by
    have h1 : s * (s * (s * (14 * L * L + 140 * L + 340) + Digit32Floor.budget (2 * L + 2) L + 110 * L + 400) + 6 * L + 80) =
        s * s * s * (14 * L * L + 140 * L + 340) + s * s * (Digit32Floor.budget (2 * L + 2) L + 110 * L + 400) +
        s * (6 * L + 80) := by ring
    have hs2 : s ≤ s * s := Nat.le_mul_self s
    have h2 : s * (6 * L + 80) ≤ s * s * (10 * L + 100) := Nat.mul_le_mul hs2 (by omega)
    have h3 : s * s * s * (14 * L * L + 140 * L + 340) ≤ s * s * s * (14 * L * L + 160 * L + 400) :=
      Nat.mul_le_mul_left _ (by omega)
    have h4 : s * s * (Digit32Floor.budget (2 * L + 2) L + 110 * L + 400) + s * s * (10 * L + 100) =
        s * s * (Digit32Floor.budget (2 * L + 2) L + 120 * L + 500) := by ring
    omega
  refine ⟨stEnd, _, _, w3LiveU, cellsT, toggleW3Cells cfg pos stop cells w3CellsU,
    ((((hcu0.trans hcU).trans hcJ).trans hcT).trans hcEnd),
    by unfold blk36CyclesBound; dsimp only [s] at hcyc_s3 hbsU hbsT ⊢; omega,
    by unfold blk36CyclesBound; dsimp only [s] at hcyc_s3 hbcU hbcT ⊢; omega,
    hpcEnd, hrealEnd, hlmU,
    fun a b hba has => (hAllU a b (by omega) has).1,
    fun wc hne => by cases wc with | mk kind idx => cases kind with | w3DualNu => exact absurd rfl hne | w3SavedDet => exact hWOU ⟨.w3SavedDet, idx⟩ hne,
    fun c => (hbkzT c).trans (hbkzU c),
    fun a b hba has => toggleW3Cells_dualNu hsD cells w3CellsU hba has,
    hmemDual,
    ⟨w3CellsU, hbnw_tog, rfl, fun a b hba has => (hAllU a b (by omega) has).2.symm ▸ hDualBound a (a - b) (by omega) has⟩,
    (hsl_0_U.trans ((SlotsBelowEq.of_mem_eq hmJ).trans hslT)).trans (SlotsBelowEq.of_mem_eq hmEnd),
    (hrEnd .x29).trans h29_T,
    (hrEnd .x30).trans (h30_T.trans ((hrJ .x30 (by decide)).trans (h30_U.trans (hru0 .x30))))⟩

/-! ## Section 4: `blk39_w3EnumDone_at` (`IDX_W3_ENUM_DONE = 6957..7175`) -/

def blk39CyclesBound (cfg : BkzConfig) (s L : Nat) : Nat :=
  30 * cfg.capW * L + 16 * L * L + 150 * cfg.capP + blk37CyclesBound s L + 1000

private theorem detLimbBound_le_detLimbs {cfg : BkzConfig} (hcfg : cfg.valid) :
    detLimbBound cfg ≤ cfg.detLimbs := by
  have h1 := detLimbBound_le_35137 hcfg.2.1
  unfold BkzConfig.detLimbs; unfold detLimbBound at h1 ⊢
  omega

private theorem w3Persist_addr_lt {cfg : BkzConfig} (hcfg : cfg.valid) (idx : Nat) (hidx : idx < 32) :
    W3WordKind.w3Persist.base cfg + 8 * idx < 2 ^ 44 := by
  have he := (W3Word.extent cfg ⟨.w3Persist, idx⟩ (by change idx < 32; exact hidx)).2
  have hr := (W3Region.extent cfg .w3Persist).2
  have hlt := w3TotalScratchBytes_lt_44 hcfg
  change W3WordKind.w3Persist.base cfg + 8 * idx + 8 ≤ W3Region.limit cfg .w3Persist at he
  omega

private theorem bkzCell0_const_lt {cfg : BkzConfig} (hcfg : cfg.valid) (k : BkzCellKind)
    (hp : (BkzCell.mk k 0).placed cfg) :
    k.base cfg + 16 + k.stride cfg * 0 < 2 ^ 44 := by
  have he := (BkzCell.bounds cfg ⟨k, 0⟩ hp).2
  have hle := totalScratchBytes_le_w3Total cfg
  have hlt := w3TotalScratchBytes_lt_44 hcfg
  have hcap := k.capacity_pos cfg
  have hstr : k.stride cfg = 16 + 8 * k.capacity cfg := k.stride_eq cfg
  change k.base cfg + k.stride cfg * 0 + k.stride cfg ≤ totalScratchBytes cfg at he
  omega

private structure Blk39Slices (cfg : BkzConfig) : Prop where
  r0  : CodeSlice (bkzImage cfg) 6957 [.SD .x29 .x0 480, .LD .x21 .x29 424, .BNE .x21 .x0 8, .JAL .x0 (jalOff 6960 IDX_W3_ED_RESTORE)]
  r1  : CodeSlice (bkzImage cfg) 6961 (loadCellPtrConst .x18 (BkzCellKind.bkzBudget.base cfg) (BkzCellKind.bkzBudget.stride cfg) 0)
  r2  : CodeSlice (bkzImage cfg) 6969 (loadCellPtrConst .x19 Kind.constant.base Kind.constant.stride 1)
  r3  : CodeSlice (bkzImage cfg) 6977 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0)
  r4  : CodeSlice (bkzImage cfg) 6985 [.JAL .x1 (jalOff 6985 LEAF_ADD)]
  r5  : CodeSlice (bkzImage cfg) 6986 (loadCellPtrConst .x20 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0)
  r6  : CodeSlice (bkzImage cfg) 6994 [.ADDI .x10 .x0 100, .JAL .x1 (jalOff 6995 LEAF_SET_SMALL)]
  r7  : CodeSlice (bkzImage cfg) 6996 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 0)
  r8  : CodeSlice (bkzImage cfg) 7004 (loadCellPtrConst .x19 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0)
  r9  : CodeSlice (bkzImage cfg) 7012 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1)
  r10 : CodeSlice (bkzImage cfg) 7020 [.JAL .x1 (jalOff 7020 LEAF_MUL), .LD .x21 .x29 392, .ADDI .x21 .x21 1]
  r11 : CodeSlice (bkzImage cfg) 7023 (loadCellPtrReg .x18 .x21 Kind.determinant.base Kind.determinant.stride)
  r12 : CodeSlice (bkzImage cfg) 7038 [.ADDI .x19 .x18 0]
  r13 : CodeSlice (bkzImage cfg) 7039 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2)
  r14 : CodeSlice (bkzImage cfg) 7047 [.JAL .x1 (jalOff 7047 LEAF_MUL)]
  r15 : CodeSlice (bkzImage cfg) 7048 (loadCellPtrConst .x18 (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg) 0)
  r16 : CodeSlice (bkzImage cfg) 7056 (loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 2)
  r17 : CodeSlice (bkzImage cfg) 7064 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 3)
  r18 : CodeSlice (bkzImage cfg) 7072 [.JAL .x1 (jalOff 7072 LEAF_MUL)]
  r19 : CodeSlice (bkzImage cfg) 7073 (loadCellPtrConst .x20 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0)
  r20 : CodeSlice (bkzImage cfg) 7081 [.ADDI .x10 .x0 99, .JAL .x1 (jalOff 7082 LEAF_SET_SMALL)]
  r21 : CodeSlice (bkzImage cfg) 7083 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 3)
  r22 : CodeSlice (bkzImage cfg) 7091 (loadCellPtrConst .x19 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0)
  r23 : CodeSlice (bkzImage cfg) 7099 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0)
  r24 : CodeSlice (bkzImage cfg) 7107 [.JAL .x1 (jalOff 7107 LEAF_MUL)]
  r25 : CodeSlice (bkzImage cfg) 7108 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1)
  r26 : CodeSlice (bkzImage cfg) 7116 (loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0)
  r27 : CodeSlice (bkzImage cfg) 7124 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2)
  r28 : CodeSlice (bkzImage cfg) 7132 [.JAL .x1 (jalOff 7132 LEAF_SUB)]
  r29 : CodeSlice (bkzImage cfg) 7133 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 2)
  r30 : CodeSlice (bkzImage cfg) 7141 (isNegativeX20 ++ [.SD .x29 .x2 480])
  r31 : CodeSlice (bkzImage cfg) 7149 (loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 5)
  r32 : CodeSlice (bkzImage cfg) 7157 [.LD .x21 .x18 0, .BNE .x21 .x0 8, .JAL .x0 (jalOff 7159 IDX_W3_ED_DISPATCH), .JAL .x1 (jalOff 7160 LEAF_DUAL_TOGGLE), .LD .x21 .x29 480, .BNE .x21 .x0 8, .JAL .x0 (jalOff 7163 IDX_W3_AFTER_NOIMP)]
  r33 : CodeSlice (bkzImage cfg) 7164 (loadWordAddrConst .x18 (W3WordKind.w3Persist.base cfg) 5)
  r34 : CodeSlice (bkzImage cfg) 7172 [.LD .x21 .x18 0, .BNE .x21 .x0 8, .JAL .x0 (jalOff 7174 IDX_INSERT_COPY_NEG), .JAL .x0 (jalOff 7175 IDX_W3_DUAL_INSERT)]

private theorem blk39Slices (cfg : BkzConfig) (hw3 : cfg.w3Mode = true) : Blk39Slices cfg := by
  have hb := (w3BlockSlices cfg hw3).b39
  unfold blk39_w3EnumDone at hb
  have ⟨r0, hb⟩  := hb.seq_cons_eq (next := 6961) (by unfold IDX_W3_ENUM_DONE; rfl)
  have ⟨r1, hb⟩  := hb.seq_cons_eq (next := 6969) (by simp [loadCellPtrConst, loadConst7])
  have ⟨r2, hb⟩  := hb.seq_cons_eq (next := 6977) (by simp [loadCellPtrConst, loadConst7])
  have ⟨r3, hb⟩  := hb.seq_cons_eq (next := 6985) (by simp [loadCellPtrConst, loadConst7])
  have ⟨r4, hb⟩  := hb.seq_cons_eq (next := 6986) (by simp)
  have ⟨r5, hb⟩  := hb.seq_cons_eq (next := 6994) (by simp [loadCellPtrConst, loadConst7])
  have ⟨r6, hb⟩  := hb.seq_cons_eq (next := 6996) (by simp)
  have ⟨r7, hb⟩  := hb.seq_cons_eq (next := 7004) (by simp [loadCellPtrConst, loadConst7])
  have ⟨r8, hb⟩  := hb.seq_cons_eq (next := 7012) (by simp [loadCellPtrConst, loadConst7])
  have ⟨r9, hb⟩  := hb.seq_cons_eq (next := 7020) (by simp [loadCellPtrConst, loadConst7])
  have ⟨r10, hb⟩ := hb.seq_cons_eq (next := 7023) (by simp)
  have ⟨r11, hb⟩ := hb.seq_cons_eq (next := 7038) (by simp [loadCellPtrReg, loadConst5, loadConst7, seq])
  have ⟨r12, hb⟩ := hb.seq_cons_eq (next := 7039) (by simp)
  have ⟨r13, hb⟩ := hb.seq_cons_eq (next := 7047) (by simp [loadCellPtrConst, loadConst7])
  have ⟨r14, hb⟩ := hb.seq_cons_eq (next := 7048) (by simp)
  have ⟨r15, hb⟩ := hb.seq_cons_eq (next := 7056) (by simp [loadCellPtrConst, loadConst7])
  have ⟨r16, hb⟩ := hb.seq_cons_eq (next := 7064) (by simp [loadCellPtrConst, loadConst7])
  have ⟨r17, hb⟩ := hb.seq_cons_eq (next := 7072) (by simp [loadCellPtrConst, loadConst7])
  have ⟨r18, hb⟩ := hb.seq_cons_eq (next := 7073) (by simp)
  have ⟨r19, hb⟩ := hb.seq_cons_eq (next := 7081) (by simp [loadCellPtrConst, loadConst7])
  have ⟨r20, hb⟩ := hb.seq_cons_eq (next := 7083) (by simp)
  have ⟨r21, hb⟩ := hb.seq_cons_eq (next := 7091) (by simp [loadCellPtrConst, loadConst7])
  have ⟨r22, hb⟩ := hb.seq_cons_eq (next := 7099) (by simp [loadCellPtrConst, loadConst7])
  have ⟨r23, hb⟩ := hb.seq_cons_eq (next := 7107) (by simp [loadCellPtrConst, loadConst7])
  have ⟨r24, hb⟩ := hb.seq_cons_eq (next := 7108) (by simp)
  have ⟨r25, hb⟩ := hb.seq_cons_eq (next := 7116) (by simp [loadCellPtrConst, loadConst7])
  have ⟨r26, hb⟩ := hb.seq_cons_eq (next := 7124) (by simp [loadCellPtrConst, loadConst7])
  have ⟨r27, hb⟩ := hb.seq_cons_eq (next := 7132) (by simp [loadCellPtrConst, loadConst7])
  have ⟨r28, hb⟩ := hb.seq_cons_eq (next := 7133) (by simp)
  have ⟨r29, hb⟩ := hb.seq_cons_eq (next := 7141) (by simp [loadCellPtrConst, loadConst7])
  have ⟨r30, hb⟩ := hb.seq_cons_eq (next := 7149) (by simp)
  have ⟨r31, hb⟩ := hb.seq_cons_eq (next := 7157) (by simp [loadWordAddrConst, loadConst7])
  have ⟨r32, hb⟩ := hb.seq_cons_eq (next := 7164) (by simp)
  have ⟨r33, hb⟩ := hb.seq_cons_eq (next := 7172) (by simp [loadWordAddrConst, loadConst7])
  have ⟨r34, _⟩  := hb.seq_cons_eq (next := 7176) (by simp)
  exact ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17,
         r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34⟩

/-- Full `blk39_w3EnumDone` execution theorem (`IDX_W3_ENUM_DONE = 6957..7175`).
Checks the strict `99/100` improvement gate (`100 * (bkzBudget[0] + 1) < 99 * (bkzW[0] * det[pos+1]^2)`),
toggles dual ↔ native via `blk37_leafDualToggle_at` whenever `inDual = true`, and dispatches to
`IDX_W3_AFTER_NOIMP`, `IDX_INSERT_COPY_NEG`, or `IDX_W3_DUAL_INSERT`. -/
theorem blk39_w3EnumDone_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap L pos stop : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hcfg : cfg.valid) (hw3 : cfg.w3Mode = true)
    (hLpos : 0 < L) (hLLe : L ≤ detLimbBound cfg)
    (hpos : pos + 2 ≤ stop) (hstop : stop ≤ 1024) (hsD : stop - pos ≤ dualNuDim cfg)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (hConst1 : cells (.base ⟨.constant, 1⟩) = 1)
    (hLiveBud : live ⟨.bkzBudget, 0⟩)
    (hLiveW : live ⟨.bkzW, 0⟩)
    (hDetP1Bound : (cells (.base ⟨.determinant, pos + 1⟩)).natAbs < 2 ^ (32 * L))
    (inDual : Bool)
    (hInDual : w3Words ⟨.w3Persist, W3P_IN_DUAL⟩ = BitVec.ofNat 64 (if inDual then 1 else 0))
    (hDualPre : inDual = true →
      (∀ a b, b < a → a < stop - pos → w3Live ⟨.w3DualNu, a * dualNuDim cfg + b⟩) ∧
      (∀ r u, u < r → r < stop - pos →
        (cells (.base ⟨.nu, 1024 * (pos + r) + (pos + u)⟩)).natAbs < 2 ^ (32 * L)) ∧
      (∀ a b, b < a → a < stop - pos →
        (w3Cells ⟨.w3DualNu, a * dualNuDim cfg + b⟩).natAbs < 2 ^ (32 * L)) ∧
      (∀ j, j ≤ stop - pos →
        (cells (.base ⟨.determinant, pos + j⟩)).natAbs < 2 ^ (32 * L)))
    (found : Bool)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_W3_ENUM_DONE)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hStop : s0.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stop)
    (hS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hFound : s0.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 (if found then 1 else 0))
    (hreal0 : W3Realizes cfg s0 heap live w3Live cells w3Cells words w3Words) :
    let passed : Bool := found && decide (100 * (cells (.bkz ⟨.bkzBudget, 0⟩) + 1) <
      99 * (cells (.bkz ⟨.bkzW, 0⟩) * (cells (.base ⟨.determinant, pos + 1⟩) * cells (.base ⟨.determinant, pos + 1⟩))))
    ∃ t bs bc live' cells',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ blk39CyclesBound cfg (stop - pos) L ∧
      bc ≤ blk39CyclesBound cfg (stop - pos) L ∧
      t.pc = pcAt (if passed then (if inDual then IDX_W3_DUAL_INSERT else IDX_INSERT_COPY_NEG) else IDX_W3_AFTER_NOIMP) ∧
      W3Realizes cfg t heap live' w3Live cells'
        (if inDual then toggleW3Cells cfg pos stop cells w3Cells else w3Cells) words w3Words ∧
      (∀ c, live c → live' c) ∧
      BaseNonWideEq (if inDual then toggleBaseCells cfg pos stop cells w3Cells else cells) cells' ∧
      (∀ c : BkzCell, c ≠ ⟨.bkzSmall, 0⟩ → cells' (.bkz c) = cells (.bkz c)) ∧
      SlotsBelowEq heap 54 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s0.getReg .x30 := by
  intro passed
  let sl := blk39Slices cfg hw3
  let s := stop - pos
  have hCapW_pos : 0 < cfg.capW := cfg.capW_pos
  have hCapP_pos : 0 < cfg.capP := cfg.capP_pos
  have hCapW_le_P : cfg.capW ≤ cfg.capP := cfg.capW_le_capP
  have hL_detLimbs : L ≤ cfg.detLimbs := hLLe.trans (detLimbBound_le_detLimbs hcfg)
  have hCapP_wide : cfg.capP + 16 ≤ Kind.wide.capacity := hcfg.2.2.2.2
  have hWideCap_eq : Kind.wide.capacity = 18022400 := rfl
  have h2L_le_capP : cfg.capW + 2 * L ≤ cfg.capP := by unfold BkzConfig.capP; omega
  have hBudP : (BkzCell.mk .bkzBudget 0).placed cfg := by change 0 < 1; omega
  have hWP : (BkzCell.mk .bkzW 0).placed cfg := by change 0 < cfg.beta; have := hcfg.2.2.1; omega
  have hSmP : (BkzCell.mk .bkzSmall 0).placed cfg := by change 0 < 2; omega
  have hC1P : (Cell.mk .constant 1).placed := by change 1 < 4; omega
  have hDet1P : (Cell.mk .determinant (pos + 1)).placed := det_placed_of_le (by omega)
  have hw0P : (Cell.mk .wide 0).placed := wide_placed_of_lt (by decide)
  have hw1P : (Cell.mk .wide 1).placed := wide_placed_of_lt (by decide)
  have hw2P : (Cell.mk .wide 2).placed := wide_placed_of_lt (by decide)
  have hw3P : (Cell.mk .wide 3).placed := wide_placed_of_lt (by decide)
  have hInDualP : (W3Word.mk .w3Persist W3P_IN_DUAL).placed cfg := by change 5 < 32; decide
  have hBud_abs : (cells (.bkz ⟨.bkzBudget, 0⟩)).natAbs < 2 ^ (32 * cfg.capP) :=
    hreal0.natAbs_lt_cap_bkz ⟨.bkzBudget, 0⟩ hBudP hLiveBud
  have hW_abs : (cells (.bkz ⟨.bkzW, 0⟩)).natAbs < 2 ^ (32 * cfg.capW) :=
    hreal0.natAbs_lt_cap_bkz ⟨.bkzW, 0⟩ hWP hLiveW
  -- `6957..6960`: `SLOT_W3_TMP2 := 0`; if `found = 0`, jump to `IDX_W3_ED_RESTORE`
  obtain ⟨s1, hc1, hpc1, hreal1, hT2_1, hsl1, hr1⟩ := ex_w3_store_slot (slot := SLOT_W3_TMP2) (by omega) .x0
    (by unfold SLOT_W3_TMP2; decide) (codeSlice_at_eq sl.r0 0 (by decide) rfl) s0 hpc0 h29 hreal0 acc
  obtain ⟨s2, hc2, hpc2, hm2, hr2_21, hr2⟩ := ex_load_slot (slot := SLOT_FOUND) (by omega) .x21 (by decide) (by unfold SLOT_FOUND; decide)
    (codeSlice_at_eq sl.r0 1 (by decide) rfl) s1 hpc1 ((hr1 .x29).trans h29) acc.toBkz
  obtain ⟨s3, bs3, hc3, hbs3, hpc3, hm3, hr3⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_ED_RESTORE; omega)
    .x21 .x0 (codeSlice_at_eq sl.r0 2 (by decide) rfl) (codeSlice_at_eq sl.r0 3 (by decide) rfl) s2 hpc2
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 (if found then 1 else 0) :=
    hr2_21.trans ((hsl1 SLOT_FOUND (by unfold SLOT_FOUND; decide) (by decide)).trans hFound)
  have h29_3 : s3.getReg .x29 = BitVec.ofNat 64 heap :=
    (hr3 .x29).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29).trans h29))
  have h30_3 : s3.getReg .x30 = s0.getReg .x30 :=
    (hr3 .x30).trans ((hr2 .x30 (by decide)).trans (hr1 .x30))
  have hreal3 := hreal1.of_mem_eq (hm3.trans hm2)
  have hsl_0_3 : ∀ slot < 64, slot ≠ SLOT_W3_TMP2 → s3.getMem (slotAddress heap slot) = s0.getMem (slotAddress heap slot) :=
    fun slot hs hne => (getMem_of_mem_eq (hm3.trans hm2) _).trans (hsl1 slot hs hne)
  -- Phase 1: Reach `IDX_W3_ED_RESTORE` (`7149`) with `SLOT_W3_TMP2 = (if passed then 1 else 0)`
  have hPhase1 : ∃ sR bsR bcR liveR cellsR,
      Cps (bkzImage cfg) regions s0 sR bsR bcR ∧
      bsR ≤ 30 * cfg.capW * L + 16 * L * L + 150 * cfg.capP + 700 ∧
      bcR ≤ 30 * cfg.capW * L + 16 * L * L + 150 * cfg.capP + 700 ∧
      sR.pc = pcAt IDX_W3_ED_RESTORE ∧
      W3Realizes cfg sR heap liveR w3Live cellsR w3Cells words w3Words ∧
      (∀ c, live c → liveR c) ∧
      BaseNonWideEq cells cellsR ∧
      (∀ c : BkzCell, c ≠ ⟨.bkzSmall, 0⟩ → cellsR (.bkz c) = cells (.bkz c)) ∧
      SlotsBelowEq heap 54 s0 sR ∧
      sR.getMem (slotAddress heap SLOT_W3_TMP2) = BitVec.ofNat 64 (if passed then 1 else 0) ∧
      sR.getReg .x29 = BitVec.ofNat 64 heap ∧
      sR.getReg .x30 = s0.getReg .x30 := by
    cases hfd : found with
    | false =>
      have hne_f : ¬ (s2.getReg .x21 ≠ s2.getReg .x0) := by
        rw [h2_21, hfd, MachineState.getReg_x0]; decide
      rw [ite_eq_right hne_f] at hpc3
      have hpass_f : passed = false := by dsimp [passed]; rw [hfd]; rfl
      refine ⟨s3, _, _, live, cells, (hc1.trans hc2).trans hc3, by omega, by omega,
        hpc3, hreal3, fun _ h => h, BaseNonWideEq.refl cells, fun _ _ => rfl,
        fun slot hsl => hsl_0_3 slot (by omega) (by unfold SLOT_W3_TMP2; omega),
        (getMem_of_mem_eq (hm3.trans hm2) _).trans (hT2_1.trans (by rw [hpass_f, MachineState.getReg_x0]; rfl)),
        h29_3, h30_3⟩
    | true =>
      have hne_t : s2.getReg .x21 ≠ s2.getReg .x0 := by
        rw [h2_21, hfd, MachineState.getReg_x0]; decide
      rw [ite_eq_left hne_t] at hpc3
      -- `6961..6985`: `wide[0] := bkzBudget[0] + constant[1]`
      obtain ⟨a1, ca1, pca1, ma1, ra1_18, ra1⟩ := ex_loadCellPtrConst (by omega) .x18 (by decide) (by decide)
        (BkzCellKind.bkzBudget.base cfg) (BkzCellKind.bkzBudget.stride cfg) 0 (bkzCell0_const_lt hcfg .bkzBudget hBudP) sl.r1 s3 hpc3 h29_3
      obtain ⟨a2, ca2, pca2, ma2, ra2_19, ra2⟩ := ex_loadCellPtrConst (by omega) .x19 (by decide) (by decide)
        Kind.constant.base Kind.constant.stride 1 (by decide) sl.r2 a1 pca1 ((ra1 .x29 (by decide)).trans h29_3)
      obtain ⟨a3, ca3, pca3, ma3, ra3_20, ra3⟩ := ex_loadCellPtrConst (by omega) .x20 (by decide) (by decide)
        Kind.wide.base Kind.wide.stride 0 (by decide) sl.r3 a2 pca2 ((ra2 .x29 (by decide)).trans ((ra1 .x29 (by decide)).trans h29_3))
      have hreal_a3 := hreal3.of_mem_eq (ma3.trans (ma2.trans ma1))
      have hlen_bud : Digit32Cell.usedLength a3 ((BkzCell.mk .bkzBudget 0).pointer cfg heap) ≤ cfg.capP :=
        hreal_a3.usedLength_le_bkz ⟨.bkzBudget, 0⟩ hBudP hLiveBud hCapP_pos hBud_abs
      have hlen_c1 : Digit32Cell.usedLength a3 ((Cell.mk .constant 1).pointer heap) ≤ 1 :=
        hreal_a3.usedLength_le_base ⟨.constant, 1⟩ hC1P (by decide) (by rw [hConst1]; decide)
      obtain ⟨a4, cy4, hres4, hcb4⟩ := w3_call_add_sub false (by omega) (codeSlice_at_eq sl.r4 0 (by decide) rfl)
        a3 pca3 hreal_a3 acc (.bkz (.bkz ⟨.bkzBudget, 0⟩)) (.bkz (.base ⟨.constant, 1⟩)) (.bkz (.base ⟨.wide, 0⟩))
        hBudP hLiveBud hC1P trivial hw0P (by intro h; cases h) (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
        ((ra3 .x18 (by decide)).trans ((ra2 .x18 (by decide)).trans ra1_18))
        ((ra3 .x19 (by decide)).trans ra2_19) ra3_20 _ _ rfl rfl (by dsimp only [W3AnyCell.pointer, W3AnyCell.capacity, AnyCell.pointer, AnyCell.capacity]; omega)
      have h29_a4 : a4.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres4.registers .x29 (Or.inl rfl)).trans ((ra3 .x29 (by decide)).trans ((ra2 .x29 (by decide)).trans ((ra1 .x29 (by decide)).trans h29_3)))
      have h30_a4 : a4.getReg .x30 = s0.getReg .x30 :=
        (hres4.registers .x30 (Or.inr rfl)).trans ((ra3 .x30 (by decide)).trans ((ra2 .x30 (by decide)).trans ((ra1 .x30 (by decide)).trans h30_3)))
      -- `6986..6995`: `bkzSmall[0] := 100`
      obtain ⟨a5, ca5, pca5, ma5, ra5_20, ra5⟩ := ex_loadCellPtrConst (by omega) .x20 (by decide) (by decide)
        (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0 (bkzCell0_const_lt hcfg .bkzSmall hSmP) sl.r5 a4 hres4.pc h29_a4
      obtain ⟨a6, ca6, pca6, ma6, ra6_10, ra6⟩ := ex_addi (by omega) .x10 .x0 (by decide) 100
        (codeSlice_at_eq sl.r6 0 (by decide) rfl) a5 pca5
      have ha6_10 : a6.getReg .x10 = BitVec.ofNat 64 100 := by rw [ra6_10, MachineState.getReg_x0]; rfl
      obtain ⟨a7, hres7, _⟩ := w3_call_set_small (by omega) (codeSlice_at_eq sl.r6 1 (by decide) rfl)
        a6 pca6 (hres4.realizes.of_mem_eq (ma6.trans ma5)) acc (.bkz (.bkz ⟨.bkzSmall, 0⟩)) hSmP
        ((ra6 .x20 (by decide)).trans ra5_20) (by rw [ha6_10]; change (BitVec.ofNat 64 100).toNat < 2 ^ 32; decide)
      have h29_a7 : a7.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres7.registers .x29 (Or.inl rfl)).trans ((ra6 .x29 (by decide)).trans ((ra5 .x29 (by decide)).trans h29_a4))
      have h30_a7 : a7.getReg .x30 = s0.getReg .x30 :=
        (hres7.registers .x30 (Or.inr rfl)).trans ((ra6 .x30 (by decide)).trans ((ra5 .x30 (by decide)).trans h30_a4))
      -- `6996..7020`: `wide[1] := wide[0] * bkzSmall[0] = (bud + 1) * 100`
      obtain ⟨a8, ca8, pca8, ma8, ra8_18, ra8⟩ := ex_loadCellPtrConst (by omega) .x18 (by decide) (by decide)
        Kind.wide.base Kind.wide.stride 0 (by decide) sl.r7 a7 hres7.pc h29_a7
      obtain ⟨a9, ca9, pca9, ma9, ra9_19, ra9⟩ := ex_loadCellPtrConst (by omega) .x19 (by decide) (by decide)
        (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0 (bkzCell0_const_lt hcfg .bkzSmall hSmP)
        sl.r8 a8 pca8 ((ra8 .x29 (by decide)).trans h29_a7)
      obtain ⟨a10, ca10, pca10, ma10, ra10_20, ra10⟩ := ex_loadCellPtrConst (by omega) .x20 (by decide) (by decide)
        Kind.wide.base Kind.wide.stride 1 (by decide) sl.r9 a9 pca9 ((ra9 .x29 (by decide)).trans ((ra8 .x29 (by decide)).trans h29_a7))
      have hreal_a10 := hres7.realizes.of_mem_eq (ma10.trans (ma9.trans ma8))
      have hval_w0_1 : (cells (.bkz ⟨.bkzBudget, 0⟩) + 1).natAbs < 2 ^ (32 * (cfg.capP + 1)) := by
        have h1 : (cells (.bkz ⟨.bkzBudget, 0⟩) + 1).natAbs ≤ (cells (.bkz ⟨.bkzBudget, 0⟩)).natAbs + 1 := Int.natAbs_add_le _ _
        have h2 : 2 ^ (32 * cfg.capP) + 1 ≤ 2 ^ (32 * (cfg.capP + 1)) := by
          rw [show 32 * (cfg.capP + 1) = 32 * cfg.capP + 32 by omega, Nat.pow_add]
          have : 1 ≤ 2 ^ (32 * cfg.capP) := Nat.one_le_two_pow; omega
        omega
      have hlen_w0_1 : Digit32Cell.usedLength a10 ((Cell.mk .wide 0).pointer heap) ≤ cfg.capP + 1 := by
        apply hreal_a10.usedLength_le_base ⟨.wide, 0⟩ hw0P (by omega)
        have hne : AnyCell.base ⟨.wide, 0⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        simp only [updateBkzCells, updateMap, hne, Bool.false_eq_true, ↓reduceIte, w3CellVal, hConst1]
        exact hval_w0_1
      have hlen_sm1 : Digit32Cell.usedLength a10 ((BkzCell.mk .bkzSmall 0).pointer cfg heap) ≤ 1 := by
        apply hreal_a10.usedLength_le_bkz ⟨.bkzSmall, 0⟩ hSmP (Or.inr rfl) (by decide)
        simp only [updateBkzCells, updateMap, ↓reduceIte, ha6_10]; decide
      obtain ⟨a11, bs11, bc11, hres11, hsb11, hcb11⟩ := w3_call_mul (by omega) (codeSlice_at_eq sl.r10 0 (by decide) rfl)
        a10 pca10 hreal_a10 acc (.bkz (.base ⟨.wide, 0⟩)) (.bkz (.bkz ⟨.bkzSmall, 0⟩)) (.bkz (.base ⟨.wide, 1⟩))
        hw0P trivial hSmP (Or.inr rfl) hw1P (by intro h; simp only [W3AnyCell.bkz.injEq, AnyCell.base.injEq, Cell.mk.injEq] at h; omega) (by intro h; cases h)
        ((ra10 .x18 (by decide)).trans ((ra9 .x18 (by decide)).trans ra8_18))
        ((ra10 .x19 (by decide)).trans ra9_19) ra10_20 _ _ rfl rfl (by dsimp only [W3AnyCell.pointer, W3AnyCell.capacity, AnyCell.pointer, AnyCell.capacity]; omega)
      have h29_a11 : a11.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres11.registers .x29 (Or.inl rfl)).trans ((ra10 .x29 (by decide)).trans ((ra9 .x29 (by decide)).trans ((ra8 .x29 (by decide)).trans h29_a7)))
      have h30_a11 : a11.getReg .x30 = s0.getReg .x30 :=
        (hres11.registers .x30 (Or.inr rfl)).trans ((ra10 .x30 (by decide)).trans ((ra9 .x30 (by decide)).trans ((ra8 .x30 (by decide)).trans h30_a7)))
      have hsl_3_11 : ∀ slot < 64, a11.getMem (slotAddress heap slot) = s3.getMem (slotAddress heap slot) := fun slot hs =>
        (hres11.controls slot hs).trans ((getMem_of_mem_eq (ma10.trans (ma9.trans ma8)) _).trans
          ((hres7.controls slot hs).trans ((getMem_of_mem_eq (ma6.trans ma5) _).trans
            ((hres4.controls slot hs).trans (getMem_of_mem_eq (ma3.trans (ma2.trans ma1)) _)))))
      -- `7021..7047`: `wide[2] := det[pos+1] * det[pos+1]`
      obtain ⟨a12, ca12, pca12, ma12, ra12_21, ra12⟩ := ex_load_slot (slot := SLOT_POS) (by omega) .x21 (by decide) (by unfold SLOT_POS; decide)
        (codeSlice_at_eq sl.r10 1 (by decide) rfl) a11 hres11.pc h29_a11 acc.toBkz
      obtain ⟨a13, ca13, pca13, ma13, ra13_21, ra13⟩ := ex_addi (by omega) .x21 .x21 (by decide) 1
        (codeSlice_at_eq sl.r10 2 (by decide) rfl) a12 pca12
      have ha13_21 : a13.getReg .x21 = BitVec.ofNat 64 (pos + 1) := by
        rw [ra13_21, ra12_21, hsl_3_11 SLOT_POS (by unfold SLOT_POS; decide),
            hsl_0_3 SLOT_POS (by unfold SLOT_POS; decide) (by decide), hPos,
            show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      obtain ⟨a14, ca14, pca14, ma14, ra14_18, ra14⟩ := ex_loadCellPtrReg (by omega) .x18 .x21
        (by decide) (by decide) (by decide) (by decide) (by decide)
        Kind.determinant.base Kind.determinant.stride (by decide) (by decide)
        sl.r11 a13 pca13 ((ra13 .x29 (by decide)).trans ((ra12 .x29 (by decide)).trans h29_a11)) ha13_21
      obtain ⟨a15, ca15, pca15, ma15, ra15_19, ra15⟩ := ex_addi (by omega) .x19 .x18 (by decide) 0
        (codeSlice_at_eq sl.r12 0 (by decide) rfl) a14 pca14
      have ha15_19 : a15.getReg .x19 = (Cell.mk .determinant (pos + 1)).pointer heap := by
        rw [ra15_19, ra14_18, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]; rfl
      obtain ⟨a16, ca16, pca16, ma16, ra16_20, ra16⟩ := ex_loadCellPtrConst (by omega) .x20 (by decide) (by decide)
        Kind.wide.base Kind.wide.stride 2 (by decide) sl.r13 a15 pca15
        ((ra15 .x29 (by decide)).trans ((ra14 .x29 (by decide) (by decide)).trans ((ra13 .x29 (by decide)).trans ((ra12 .x29 (by decide)).trans h29_a11))))
      have hm11_16 : a16.mem = a11.mem := ma16.trans (ma15.trans (ma14.trans (ma13.trans ma12)))
      have hreal_a16 := hres11.realizes.of_mem_eq hm11_16
      have hlen_d1 : Digit32Cell.usedLength a16 ((Cell.mk .determinant (pos + 1)).pointer heap) ≤ L := by
        apply hreal_a16.usedLength_le_base ⟨.determinant, pos + 1⟩ hDet1P hLpos
        have h1 : AnyCell.base ⟨.determinant, pos + 1⟩ ≠ AnyCell.base ⟨.wide, 1⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h2 : AnyCell.base ⟨.determinant, pos + 1⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h3 : AnyCell.base ⟨.determinant, pos + 1⟩ ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        simp only [updateBkzCells, updateMap, h1, h2, h3, ↓reduceIte]; exact hDetP1Bound
      obtain ⟨a17, bs17, bc17, hres17, hsb17, hcb17⟩ := w3_call_mul (by omega) (codeSlice_at_eq sl.r14 0 (by decide) rfl)
        a16 pca16 hreal_a16 acc (.bkz (.base ⟨.determinant, pos + 1⟩)) (.bkz (.base ⟨.determinant, pos + 1⟩)) (.bkz (.base ⟨.wide, 2⟩))
        hDet1P trivial hDet1P trivial hw2P (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)) (by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega))
        ((ra16 .x18 (by decide)).trans ((ra15 .x18 (by decide)).trans ra14_18))
        ((ra16 .x19 (by decide)).trans ha15_19) ra16_20 _ _ rfl rfl (by dsimp only [W3AnyCell.pointer, W3AnyCell.capacity, AnyCell.pointer, AnyCell.capacity]; omega)
      have h29_a17 : a17.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres17.registers .x29 (Or.inl rfl)).trans
          ((ra16 .x29 (by decide)).trans ((ra15 .x29 (by decide)).trans ((ra14 .x29 (by decide) (by decide)).trans
            ((ra13 .x29 (by decide)).trans ((ra12 .x29 (by decide)).trans h29_a11)))))
      have h30_a17 : a17.getReg .x30 = s0.getReg .x30 :=
        (hres17.registers .x30 (Or.inr rfl)).trans
          ((ra16 .x30 (by decide)).trans ((ra15 .x30 (by decide)).trans ((ra14 .x30 (by decide) (by decide)).trans
            ((ra13 .x30 (by decide)).trans ((ra12 .x30 (by decide)).trans h30_a11)))))
      -- `7048..7072`: `wide[3] := bkzW[0] * wide[2] = w0 * d1^2`
      obtain ⟨a18, ca18, pca18, ma18, ra18_18, ra18⟩ := ex_loadCellPtrConst (by omega) .x18 (by decide) (by decide)
        (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg) 0 (bkzCell0_const_lt hcfg .bkzW hWP) sl.r15 a17 hres17.pc h29_a17
      obtain ⟨a19, ca19, pca19, ma19, ra19_19, ra19⟩ := ex_loadCellPtrConst (by omega) .x19 (by decide) (by decide)
        Kind.wide.base Kind.wide.stride 2 (by decide) sl.r16 a18 pca18 ((ra18 .x29 (by decide)).trans h29_a17)
      obtain ⟨a20, ca20, pca20, ma20, ra20_20, ra20⟩ := ex_loadCellPtrConst (by omega) .x20 (by decide) (by decide)
        Kind.wide.base Kind.wide.stride 3 (by decide) sl.r17 a19 pca19 ((ra19 .x29 (by decide)).trans ((ra18 .x29 (by decide)).trans h29_a17))
      have hreal_a20 := hres17.realizes.of_mem_eq (ma20.trans (ma19.trans ma18))
      have hlen_w0 : Digit32Cell.usedLength a20 ((BkzCell.mk .bkzW 0).pointer cfg heap) ≤ cfg.capW := by
        apply hreal_a20.usedLength_le_bkz ⟨.bkzW, 0⟩ hWP (Or.inl hLiveW) hCapW_pos
        have h1 : AnyCell.bkz ⟨.bkzW, 0⟩ ≠ AnyCell.base ⟨.wide, 2⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h2 : AnyCell.bkz ⟨.bkzW, 0⟩ ≠ AnyCell.base ⟨.wide, 1⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h3 : AnyCell.bkz ⟨.bkzW, 0⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h4 : AnyCell.bkz ⟨.bkzW, 0⟩ ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        simp only [updateBkzCells, updateMap, h1, h2, h3, h4, ↓reduceIte]; exact hW_abs
      have hd1sq_abs : (cells (.base ⟨.determinant, pos + 1⟩) * cells (.base ⟨.determinant, pos + 1⟩)).natAbs < 2 ^ (32 * (2 * L)) := by
        rw [Int.natAbs_mul, show 32 * (2 * L) = 32 * L + 32 * L by omega, Nat.pow_add]
        exact Nat.mul_lt_mul'' hDetP1Bound hDetP1Bound
      have hlen_d1sq : Digit32Cell.usedLength a20 ((Cell.mk .wide 2).pointer heap) ≤ 2 * L := by
        apply hreal_a20.usedLength_le_base ⟨.wide, 2⟩ hw2P (by omega)
        have h1 : AnyCell.base ⟨.determinant, pos + 1⟩ ≠ AnyCell.base ⟨.wide, 1⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h2 : AnyCell.base ⟨.determinant, pos + 1⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h3 : AnyCell.base ⟨.determinant, pos + 1⟩ ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        simp only [updateBkzCells, updateMap, w3CellVal, h1, h2, h3, ↓reduceIte]; exact hd1sq_abs
      obtain ⟨a21, bs21, bc21, hres21, hsb21, hcb21⟩ := w3_call_mul (by omega) (codeSlice_at_eq sl.r18 0 (by decide) rfl)
        a20 pca20 hreal_a20 acc (.bkz (.bkz ⟨.bkzW, 0⟩)) (.bkz (.base ⟨.wide, 2⟩)) (.bkz (.base ⟨.wide, 3⟩))
        hWP (Or.inl hLiveW) hw2P trivial hw3P (by intro h; cases h) (by intro h; simp only [W3AnyCell.bkz.injEq, AnyCell.base.injEq, Cell.mk.injEq] at h; omega)
        ((ra20 .x18 (by decide)).trans ((ra19 .x18 (by decide)).trans ra18_18))
        ((ra20 .x19 (by decide)).trans ra19_19) ra20_20 _ _ rfl rfl (by dsimp only [W3AnyCell.pointer, W3AnyCell.capacity, AnyCell.pointer, AnyCell.capacity]; omega)
      have h29_a21 : a21.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres21.registers .x29 (Or.inl rfl)).trans ((ra20 .x29 (by decide)).trans ((ra19 .x29 (by decide)).trans ((ra18 .x29 (by decide)).trans h29_a17)))
      have h30_a21 : a21.getReg .x30 = s0.getReg .x30 :=
        (hres21.registers .x30 (Or.inr rfl)).trans ((ra20 .x30 (by decide)).trans ((ra19 .x30 (by decide)).trans ((ra18 .x30 (by decide)).trans h30_a17)))
      -- `7073..7082`: `bkzSmall[0] := 99`
      obtain ⟨a22, ca22, pca22, ma22, ra22_20, ra22⟩ := ex_loadCellPtrConst (by omega) .x20 (by decide) (by decide)
        (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0 (bkzCell0_const_lt hcfg .bkzSmall hSmP) sl.r19 a21 hres21.pc h29_a21
      obtain ⟨a23, ca23, pca23, ma23, ra23_10, ra23⟩ := ex_addi (by omega) .x10 .x0 (by decide) 99
        (codeSlice_at_eq sl.r20 0 (by decide) rfl) a22 pca22
      have ha23_10 : a23.getReg .x10 = BitVec.ofNat 64 99 := by rw [ra23_10, MachineState.getReg_x0]; rfl
      obtain ⟨a24, hres24, _⟩ := w3_call_set_small (by omega) (codeSlice_at_eq sl.r20 1 (by decide) rfl)
        a23 pca23 (hres21.realizes.of_mem_eq (ma23.trans ma22)) acc (.bkz (.bkz ⟨.bkzSmall, 0⟩)) hSmP
        ((ra23 .x20 (by decide)).trans ra22_20) (by rw [ha23_10]; change (BitVec.ofNat 64 99).toNat < 2 ^ 32; decide)
      have h29_a24 : a24.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres24.registers .x29 (Or.inl rfl)).trans ((ra23 .x29 (by decide)).trans ((ra22 .x29 (by decide)).trans h29_a21))
      have h30_a24 : a24.getReg .x30 = s0.getReg .x30 :=
        (hres24.registers .x30 (Or.inr rfl)).trans ((ra23 .x30 (by decide)).trans ((ra22 .x30 (by decide)).trans h30_a21))
      -- `7083..7107`: `wide[0] := wide[3] * bkzSmall[0] = w0 * d1^2 * 99`
      obtain ⟨a25, ca25, pca25, ma25, ra25_18, ra25⟩ := ex_loadCellPtrConst (by omega) .x18 (by decide) (by decide)
        Kind.wide.base Kind.wide.stride 3 (by decide) sl.r21 a24 hres24.pc h29_a24
      obtain ⟨a26, ca26, pca26, ma26, ra26_19, ra26⟩ := ex_loadCellPtrConst (by omega) .x19 (by decide) (by decide)
        (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0 (bkzCell0_const_lt hcfg .bkzSmall hSmP)
        sl.r22 a25 pca25 ((ra25 .x29 (by decide)).trans h29_a24)
      obtain ⟨a27, ca27, pca27, ma27, ra27_20, ra27⟩ := ex_loadCellPtrConst (by omega) .x20 (by decide) (by decide)
        Kind.wide.base Kind.wide.stride 0 (by decide) sl.r23 a26 pca26 ((ra26 .x29 (by decide)).trans ((ra25 .x29 (by decide)).trans h29_a24))
      have hreal_a27 := hres24.realizes.of_mem_eq (ma27.trans (ma26.trans ma25))
      have hw3_abs : (cells (.bkz ⟨.bkzW, 0⟩) * (cells (.base ⟨.determinant, pos + 1⟩) * cells (.base ⟨.determinant, pos + 1⟩))).natAbs <
          2 ^ (32 * cfg.capP) := by
        rw [Int.natAbs_mul]
        have hlt := Nat.mul_lt_mul'' hW_abs hd1sq_abs
        rw [← Nat.pow_add, ← Nat.mul_add] at hlt
        exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
      have hlen_w3 : Digit32Cell.usedLength a27 ((Cell.mk .wide 3).pointer heap) ≤ cfg.capP := by
        apply hreal_a27.usedLength_le_base ⟨.wide, 3⟩ hw3P hCapP_pos
        have h1 : AnyCell.base ⟨.wide, 3⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h2 : AnyCell.bkz ⟨.bkzW, 0⟩ ≠ AnyCell.base ⟨.wide, 2⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h3 : AnyCell.bkz ⟨.bkzW, 0⟩ ≠ AnyCell.base ⟨.wide, 1⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h4 : AnyCell.bkz ⟨.bkzW, 0⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h5 : AnyCell.bkz ⟨.bkzW, 0⟩ ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h6 : AnyCell.base ⟨.determinant, pos + 1⟩ ≠ AnyCell.base ⟨.wide, 1⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h7 : AnyCell.base ⟨.determinant, pos + 1⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h8 : AnyCell.base ⟨.determinant, pos + 1⟩ ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        simp only [updateBkzCells, updateMap, w3CellVal, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]; exact hw3_abs
      have hlen_sm2 : Digit32Cell.usedLength a27 ((BkzCell.mk .bkzSmall 0).pointer cfg heap) ≤ 1 := by
        apply hreal_a27.usedLength_le_bkz ⟨.bkzSmall, 0⟩ hSmP (Or.inr rfl) (by decide)
        simp only [updateBkzCells, updateMap, ↓reduceIte, ha23_10]; decide
      obtain ⟨a28, bs28, bc28, hres28, hsb28, hcb28⟩ := w3_call_mul (by omega) (codeSlice_at_eq sl.r24 0 (by decide) rfl)
        a27 pca27 hreal_a27 acc (.bkz (.base ⟨.wide, 3⟩)) (.bkz (.bkz ⟨.bkzSmall, 0⟩)) (.bkz (.base ⟨.wide, 0⟩))
        hw3P trivial hSmP (Or.inr rfl) hw0P (by intro h; simp only [W3AnyCell.bkz.injEq, AnyCell.base.injEq, Cell.mk.injEq] at h; omega) (by intro h; cases h)
        ((ra27 .x18 (by decide)).trans ((ra26 .x18 (by decide)).trans ra25_18))
        ((ra27 .x19 (by decide)).trans ra26_19) ra27_20 _ _ rfl rfl (by dsimp only [W3AnyCell.pointer, W3AnyCell.capacity, AnyCell.pointer, AnyCell.capacity]; omega)
      have h29_a28 : a28.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres28.registers .x29 (Or.inl rfl)).trans ((ra27 .x29 (by decide)).trans ((ra26 .x29 (by decide)).trans ((ra25 .x29 (by decide)).trans h29_a24)))
      have h30_a28 : a28.getReg .x30 = s0.getReg .x30 :=
        (hres28.registers .x30 (Or.inr rfl)).trans ((ra27 .x30 (by decide)).trans ((ra26 .x30 (by decide)).trans ((ra25 .x30 (by decide)).trans h30_a24)))
      -- `7108..7132`: `wide[2] := wide[1] - wide[0]`
      obtain ⟨a29, ca29, pca29, ma29, ra29_18, ra29⟩ := ex_loadCellPtrConst (by omega) .x18 (by decide) (by decide)
        Kind.wide.base Kind.wide.stride 1 (by decide) sl.r25 a28 hres28.pc h29_a28
      obtain ⟨a30, ca30, pca30, ma30, ra30_19, ra30⟩ := ex_loadCellPtrConst (by omega) .x19 (by decide) (by decide)
        Kind.wide.base Kind.wide.stride 0 (by decide) sl.r26 a29 pca29 ((ra29 .x29 (by decide)).trans h29_a28)
      obtain ⟨a31, ca31, pca31, ma31, ra31_20, ra31⟩ := ex_loadCellPtrConst (by omega) .x20 (by decide) (by decide)
        Kind.wide.base Kind.wide.stride 2 (by decide) sl.r27 a30 pca30 ((ra30 .x29 (by decide)).trans ((ra29 .x29 (by decide)).trans h29_a28))
      have hreal_a31 := hres28.realizes.of_mem_eq (ma31.trans (ma30.trans ma29))
      have hlen_w1 : Digit32Cell.usedLength a31 ((Cell.mk .wide 1).pointer heap) ≤ cfg.capP + 2 := by
        apply hreal_a31.usedLength_le_base ⟨.wide, 1⟩ hw1P (by omega)
        have h1 : AnyCell.base ⟨.wide, 1⟩ ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h2 : AnyCell.base ⟨.wide, 1⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h3 : AnyCell.base ⟨.wide, 1⟩ ≠ AnyCell.base ⟨.wide, 3⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h4 : AnyCell.base ⟨.wide, 1⟩ ≠ AnyCell.base ⟨.wide, 2⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h5 : AnyCell.base ⟨.wide, 0⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        simp only [updateBkzCells, updateMap, w3CellVal, h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte, hConst1, ha6_10]
        rw [show ((BitVec.ofNat 64 100).toNat : Int) = 100 from rfl, Int.natAbs_mul, show (100 : Int).natAbs = 100 from rfl,
            show 32 * (cfg.capP + 2) = 32 * (cfg.capP + 1) + 32 by omega, Nat.pow_add]
        exact Nat.mul_lt_mul'' hval_w0_1 (by decide)
      have hlen_w0' : Digit32Cell.usedLength a31 ((Cell.mk .wide 0).pointer heap) ≤ cfg.capP + 1 := by
        apply hreal_a31.usedLength_le_base ⟨.wide, 0⟩ hw0P (by omega)
        have h1 : AnyCell.base ⟨.wide, 3⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h2 : AnyCell.bkz ⟨.bkzW, 0⟩ ≠ AnyCell.base ⟨.wide, 2⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h3 : AnyCell.bkz ⟨.bkzW, 0⟩ ≠ AnyCell.base ⟨.wide, 1⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h4 : AnyCell.bkz ⟨.bkzW, 0⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h5 : AnyCell.bkz ⟨.bkzW, 0⟩ ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h6 : AnyCell.base ⟨.determinant, pos + 1⟩ ≠ AnyCell.base ⟨.wide, 1⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h7 : AnyCell.base ⟨.determinant, pos + 1⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h8 : AnyCell.base ⟨.determinant, pos + 1⟩ ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        simp only [updateBkzCells, updateMap, w3CellVal, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte, ha23_10]
        rw [show ((BitVec.ofNat 64 99).toNat : Int) = 99 from rfl, Int.natAbs_mul, show (99 : Int).natAbs = 99 from rfl,
            show 32 * (cfg.capP + 1) = 32 * cfg.capP + 32 by omega, Nat.pow_add]
        exact Nat.mul_lt_mul'' hw3_abs (by decide)
      obtain ⟨a32, cy32, hres32, hcb32⟩ := w3_call_add_sub true (by omega) (codeSlice_at_eq sl.r28 0 (by decide) rfl)
        a31 pca31 hreal_a31 acc (.bkz (.base ⟨.wide, 1⟩)) (.bkz (.base ⟨.wide, 0⟩)) (.bkz (.base ⟨.wide, 2⟩))
        hw1P trivial hw0P trivial hw2P (by intro h; simp only [W3AnyCell.bkz.injEq, AnyCell.base.injEq, Cell.mk.injEq] at h; omega) (by intro h; simp only [W3AnyCell.bkz.injEq, AnyCell.base.injEq, Cell.mk.injEq] at h; omega)
        ((ra31 .x18 (by decide)).trans ((ra30 .x18 (by decide)).trans ra29_18))
        ((ra31 .x19 (by decide)).trans ra30_19) ra31_20 _ _ rfl rfl (by dsimp only [W3AnyCell.pointer, W3AnyCell.capacity, AnyCell.pointer, AnyCell.capacity]; omega)
      have h29_a32 : a32.getReg .x29 = BitVec.ofNat 64 heap :=
        (hres32.registers .x29 (Or.inl rfl)).trans ((ra31 .x29 (by decide)).trans ((ra30 .x29 (by decide)).trans ((ra29 .x29 (by decide)).trans h29_a28)))
      have h30_a32 : a32.getReg .x30 = s0.getReg .x30 :=
        (hres32.registers .x30 (Or.inr rfl)).trans ((ra31 .x30 (by decide)).trans ((ra30 .x30 (by decide)).trans ((ra29 .x30 (by decide)).trans h30_a28)))
      -- `7133..7148`: `isNegativeX20` on `wide[2]`, store to `SLOT_W3_TMP2 (60)`
      obtain ⟨a33, ca33, pca33, ma33, ra33_20, ra33⟩ := ex_loadCellPtrConst (by omega) .x20 (by decide) (by decide)
        Kind.wide.base Kind.wide.stride 2 (by decide) sl.r29 a32 hres32.pc h29_a32
      have hr30_neg : CodeSlice (bkzImage cfg) 7141 isNegativeX20 := sl.r30.left
      have hr30_sd : ((bkzImage cfg).code[7148]?).bind decodeInstruction = some (.base (.SD .x29 .x2 480)) :=
        codeSlice_at_eq sl.r30 7 (by decide) rfl
      obtain ⟨a34, ca34, pca34, ma34, ra34_2, ra34⟩ := ex_w3_isNeg_x20 (by omega) hr30_neg a33 pca33
        (hres32.realizes.of_mem_eq ma33) acc (.base ⟨.wide, 2⟩) hw2P trivial ra33_20
      obtain ⟨a35, ca35, pca35, hreal35, hT2_35, hsl35, ra35⟩ := ex_w3_store_slot (slot := SLOT_W3_TMP2) (by omega) .x2
        (by unfold SLOT_W3_TMP2; decide) hr30_sd a34 pca34
        ((ra34 .x29 (by decide)).trans ((ra33 .x29 (by decide)).trans h29_a32))
        (hres32.realizes.of_mem_eq (ma34.trans ma33)) acc
      have hdiff_eq : (if ((cells (.bkz ⟨.bkzBudget, 0⟩) + 1) * 100 -
            cells (.bkz ⟨.bkzW, 0⟩) * (cells (.base ⟨.determinant, pos + 1⟩) * cells (.base ⟨.determinant, pos + 1⟩)) * 99 < 0)
            then (1 : Word) else 0) = BitVec.ofNat 64 (if passed then 1 else 0) := by
        simp only [passed, hfd, Bool.true_and]
        by_cases hlt : 100 * (cells (.bkz ⟨.bkzBudget, 0⟩) + 1) <
            99 * (cells (.bkz ⟨.bkzW, 0⟩) * (cells (.base ⟨.determinant, pos + 1⟩) * cells (.base ⟨.determinant, pos + 1⟩)))
        · rw [if_pos (by omega), decide_eq_true hlt]; rfl
        · rw [if_neg (by omega), decide_eq_false hlt]; rfl
      have hT2_val : a35.getMem (slotAddress heap SLOT_W3_TMP2) = BitVec.ofNat 64 (if passed then 1 else 0) := by
        rw [hT2_35, ra34_2]
        have h1 : AnyCell.base ⟨.wide, 1⟩ ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h2 : AnyCell.base ⟨.wide, 1⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h3 : AnyCell.base ⟨.wide, 1⟩ ≠ AnyCell.base ⟨.wide, 3⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h4 : AnyCell.base ⟨.wide, 1⟩ ≠ AnyCell.base ⟨.wide, 2⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h5 : AnyCell.base ⟨.wide, 0⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h6 : AnyCell.base ⟨.wide, 3⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h7 : AnyCell.bkz ⟨.bkzW, 0⟩ ≠ AnyCell.base ⟨.wide, 2⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h8 : AnyCell.bkz ⟨.bkzW, 0⟩ ≠ AnyCell.base ⟨.wide, 1⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h9 : AnyCell.bkz ⟨.bkzW, 0⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h10 : AnyCell.bkz ⟨.bkzW, 0⟩ ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h11 : AnyCell.base ⟨.determinant, pos + 1⟩ ≠ AnyCell.base ⟨.wide, 1⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h12 : AnyCell.base ⟨.determinant, pos + 1⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h13 : AnyCell.base ⟨.determinant, pos + 1⟩ ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        simp only [updateBkzCells, updateMap, w3CellVal, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, Bool.false_eq_true, ↓reduceIte, hConst1, ha6_10, ha23_10]
        rw [show ((BitVec.ofNat 64 100).toNat : Int) = 100 from rfl, show ((BitVec.ofNat 64 99).toNat : Int) = 99 from rfl]
        exact hdiff_eq
      have hsl_0_35 : SlotsBelowEq heap 54 s0 a35 := fun slot hsl => by
        have hs64 : slot < 64 := by omega
        have hne : slot ≠ SLOT_W3_TMP2 := by unfold SLOT_W3_TMP2; omega
        exact (hsl35 slot hs64 hne).trans ((getMem_of_mem_eq (ma34.trans ma33) _).trans ((hres32.controls slot hs64).trans
          ((getMem_of_mem_eq (ma31.trans (ma30.trans ma29)) _).trans ((hres28.controls slot hs64).trans
            ((getMem_of_mem_eq (ma27.trans (ma26.trans ma25)) _).trans ((hres24.controls slot hs64).trans
              ((getMem_of_mem_eq (ma23.trans ma22) _).trans ((hres21.controls slot hs64).trans
                ((getMem_of_mem_eq (ma20.trans (ma19.trans ma18)) _).trans ((hres17.controls slot hs64).trans
                  ((getMem_of_mem_eq hm11_16 _).trans ((hsl_3_11 slot hs64).trans (hsl_0_3 slot hs64 hne)))))))))))))
      dsimp only [W3AnyCell.pointer, AnyCell.pointer] at hcb4 hsb11 hcb11 hsb17 hcb17 hsb21 hcb21 hsb28 hcb28 hcb32
      have hmul_11 : bs11 ≤ 35 * cfg.capP + 70 ∧ bc11 ≤ 35 * cfg.capP + 70 := by
        have h1 : Digit32Cell.usedLength a10 ((Cell.mk .wide 0).pointer heap) *
            Digit32Cell.usedLength a10 ((BkzCell.mk .bkzSmall 0).pointer cfg heap) ≤ (cfg.capP + 1) * 1 :=
          Nat.mul_le_mul hlen_w0_1 hlen_sm1
        have h2 : 14 * (Digit32Cell.usedLength a10 ((Cell.mk .wide 0).pointer heap)) *
            (Digit32Cell.usedLength a10 ((BkzCell.mk .bkzSmall 0).pointer cfg heap)) ≤ 14 * (cfg.capP + 1) := by
          rw [Nat.mul_assoc]; have := Nat.mul_le_mul_left 14 h1; omega
        omega
      have hmul_28 : bs28 ≤ 35 * cfg.capP + 60 ∧ bc28 ≤ 35 * cfg.capP + 60 := by
        have h1 : Digit32Cell.usedLength a27 ((Cell.mk .wide 3).pointer heap) *
            Digit32Cell.usedLength a27 ((BkzCell.mk .bkzSmall 0).pointer cfg heap) ≤ cfg.capP * 1 :=
          Nat.mul_le_mul hlen_w3 hlen_sm2
        have h2 : 14 * (Digit32Cell.usedLength a27 ((Cell.mk .wide 3).pointer heap)) *
            (Digit32Cell.usedLength a27 ((BkzCell.mk .bkzSmall 0).pointer cfg heap)) ≤ 14 * cfg.capP := by
          rw [Nat.mul_assoc]; have := Nat.mul_le_mul_left 14 h1; omega
        omega
      have hmul_c : bs21 ≤ 28 * cfg.capW * L + 21 * cfg.capW + 22 * L + 18 ∧
          bc21 ≤ 28 * cfg.capW * L + 21 * cfg.capW + 22 * L + 18 := by
        have h1 : 14 * (Digit32Cell.usedLength a20 ((BkzCell.mk .bkzW 0).pointer cfg heap)) *
            (Digit32Cell.usedLength a20 ((Cell.mk .wide 2).pointer heap)) ≤ 14 * cfg.capW * (2 * L) := by
          rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 14 (Nat.mul_le_mul hlen_w0 hlen_d1sq)
        have h2 : 14 * cfg.capW * (2 * L) = 28 * cfg.capW * L := by ring
        omega
      have hmul_d : bs17 ≤ 14 * L * L + 32 * L + 18 ∧ bc17 ≤ 14 * L * L + 32 * L + 18 := by
        have h1 : 14 * (Digit32Cell.usedLength a16 ((Cell.mk .determinant (pos + 1)).pointer heap)) *
            (Digit32Cell.usedLength a16 ((Cell.mk .determinant (pos + 1)).pointer heap)) ≤ 14 * L * L := by
          rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 14 (Nat.mul_le_mul hlen_d1 hlen_d1)
        omega
      have hcps_p1 := hc1.trans hc2 |>.trans hc3 |>.trans ca1 |>.trans ca2 |>.trans ca3 |>.trans hres4.execution |>.trans ca5 |>.trans ca6 |>.trans hres7.execution |>.trans ca8 |>.trans ca9 |>.trans ca10 |>.trans hres11.execution |>.trans ca12 |>.trans ca13 |>.trans ca14 |>.trans ca15 |>.trans ca16 |>.trans hres17.execution |>.trans ca18 |>.trans ca19 |>.trans ca20 |>.trans hres21.execution |>.trans ca22 |>.trans ca23 |>.trans hres24.execution |>.trans ca25 |>.trans ca26 |>.trans ca27 |>.trans hres28.execution |>.trans ca29 |>.trans ca30 |>.trans ca31 |>.trans hres32.execution |>.trans ca33 |>.trans ca34 |>.trans ca35
      have h28_30 : 28 * cfg.capW * L ≤ 30 * cfg.capW * L := Nat.mul_le_mul_right L (by omega)
      have h14_16 : 14 * L * L ≤ 16 * L * L := Nat.mul_le_mul_right L (by omega)
      refine ⟨a35, _, _, _, _, hcps_p1, by omega, by omega, pca35, hreal35,
        fun c hl => Or.inl (Or.inl hl), ?_, ?_, hsl_0_35, hT2_val,
        (ra35 .x29).trans ((ra34 .x29 (by decide)).trans ((ra33 .x29 (by decide)).trans h29_a32)),
        (ra35 .x30).trans ((ra34 .x30 (by decide)).trans ((ra33 .x30 (by decide)).trans h30_a32))⟩
      · intro c hnw
        have h0 : AnyCell.base c ≠ AnyCell.base ⟨.wide, 0⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
        have h1 : AnyCell.base c ≠ AnyCell.base ⟨.wide, 1⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
        have h2 : AnyCell.base c ≠ AnyCell.base ⟨.wide, 2⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
        have h3 : AnyCell.base c ≠ AnyCell.base ⟨.wide, 3⟩ := fun h => hnw (congrArg Cell.kind (AnyCell.base.inj h))
        have hs : AnyCell.base c ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        simp only [updateBkzCells, updateMap, h0, h1, h2, h3, hs, ↓reduceIte]
      · intro c hne
        have h0 : AnyCell.bkz c ≠ AnyCell.base ⟨.wide, 0⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h1 : AnyCell.bkz c ≠ AnyCell.base ⟨.wide, 1⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h2 : AnyCell.bkz c ≠ AnyCell.base ⟨.wide, 2⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have h3 : AnyCell.bkz c ≠ AnyCell.base ⟨.wide, 3⟩ := by intro h; (try dsimp +zetaDelta at h); first | (cases h <;> done) | (simp only [W3AnyCell.bkz.injEq, W3AnyCell.w3.injEq, AnyCell.base.injEq, AnyCell.bkz.injEq, Cell.mk.injEq, BkzCell.mk.injEq, W3Cell.mk.injEq] at h; omega)
        have hs : AnyCell.bkz c ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := fun h => hne (AnyCell.bkz.inj h)
        simp only [updateBkzCells, updateMap, h0, h1, h2, h3, hs, ↓reduceIte]
  obtain ⟨sR, bsR, bcR, liveR, cellsR, hcR, hbsR, hbcR, hpcR, hrealR, hlmR, hbnwR, hbkzR, hslR, hT2R, h29_R, h30_R⟩ := hPhase1
  -- Phase 2 (`7149..7160`): check `W3P_IN_DUAL`; if `inDual = true`, call `blk37_leafDualToggle_at`
  obtain ⟨d1, cd1, pcd1, md1, rd1_18, rd1⟩ := ex_loadWordAddrConst (by omega) .x18 (by decide) (by decide)
    (W3WordKind.w3Persist.base cfg) W3P_IN_DUAL (w3Persist_addr_lt hcfg W3P_IN_DUAL (by decide)) sl.r31 sR hpcR h29_R
  obtain ⟨d2, cd2, pcd2, md2, rd2_21, rd2⟩ := ex_w3_load_word (by omega) .x21 .x18 (by decide)
    (codeSlice_at_eq sl.r32 0 (by decide) rfl) d1 pcd1 (hrealR.of_mem_eq md1) acc ⟨.w3Persist, W3P_IN_DUAL⟩ hInDualP rd1_18
  obtain ⟨d3, bsd3, cd3, hbsd3, pcd3, md3, rd3⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_ED_DISPATCH; omega)
    .x21 .x0 (codeSlice_at_eq sl.r32 1 (by decide) rfl) (codeSlice_at_eq sl.r32 2 (by decide) rfl) d2 pcd2
  have hd2_21 : d2.getReg .x21 = BitVec.ofNat 64 (if inDual then 1 else 0) := rd2_21.trans hInDual
  have hmR_d3 : d3.mem = sR.mem := md3.trans (md2.trans md1)
  have h29_d3 : d3.getReg .x29 = BitVec.ofNat 64 heap := (rd3 .x29).trans ((rd2 .x29 (by decide)).trans ((rd1 .x29 (by decide)).trans h29_R))
  have h30_d3 : d3.getReg .x30 = s0.getReg .x30 := (rd3 .x30).trans ((rd2 .x30 (by decide)).trans ((rd1 .x30 (by decide)).trans h30_R))
  have hPhase2 : ∃ sD bsD bcD cellsD,
      Cps (bkzImage cfg) regions sR sD bsD bcD ∧
      bsD ≤ blk37CyclesBound s L + 20 ∧ bcD ≤ blk37CyclesBound s L + 20 ∧
      sD.pc = pcAt IDX_W3_ED_DISPATCH ∧
      W3Realizes cfg sD heap liveR w3Live cellsD
        (if inDual then toggleW3Cells cfg pos stop cells w3Cells else w3Cells) words w3Words ∧
      BaseNonWideEq (if inDual then toggleBaseCells cfg pos stop cells w3Cells else cells) cellsD ∧
      (∀ c : BkzCell, c ≠ ⟨.bkzSmall, 0⟩ → cellsD (.bkz c) = cells (.bkz c)) ∧
      SlotsBelowEq heap 54 sR sD ∧
      sD.getMem (slotAddress heap SLOT_W3_TMP2) = BitVec.ofNat 64 (if passed then 1 else 0) ∧
      sD.getReg .x29 = BitVec.ofNat 64 heap ∧
      sD.getReg .x30 = s0.getReg .x30 := by
    cases hin : inDual with
    | false =>
      have hne_f : ¬ (d2.getReg .x21 ≠ d2.getReg .x0) := by
        rw [hd2_21, hin, MachineState.getReg_x0]; decide
      rw [ite_eq_right hne_f] at pcd3
      refine ⟨d3, _, _, cellsR, (cd1.trans cd2).trans cd3, by omega, by omega,
        pcd3, hrealR.of_mem_eq hmR_d3, hbnwR, hbkzR, SlotsBelowEq.of_mem_eq hmR_d3,
        (getMem_of_mem_eq hmR_d3 _).trans hT2R, h29_d3, h30_d3⟩
    | true =>
      have hne_t : d2.getReg .x21 ≠ d2.getReg .x0 := by
        rw [hd2_21, hin, MachineState.getReg_x0]; decide
      rw [ite_eq_left hne_t] at pcd3
      have ⟨hLD, hNB, hDB, hDtB⟩ := hDualPre hin
      obtain ⟨d4, cd4, pcd4, md4, rd4_1, rd4⟩ := ex_jal_x1 (by omega) (by unfold LEAF_DUAL_TOGGLE; omega)
        (codeSlice_at_eq sl.r32 3 (by decide) rfl) d3 pcd3
      have hmR_d4 : d4.mem = sR.mem := md4.trans hmR_d3
      obtain ⟨d5, bsd5, bcd5, cellsD, cd5, hbsd5, hbcd5, pcd5, hrealD, hbnwD, hbkzD, hslD, hT2D, h29_d5, h30_d5⟩ :=
        blk37_leafDualToggle_at hcfg hw3 hLpos hLLe hpos hstop hsD (by decide) acc hLD
          (fun r u hur hrs => (hbnwR ⟨.nu, 1024 * (pos + r) + (pos + u)⟩ (by simp)).symm ▸ hNB r u hur hrs)
          hDB (fun j hj => (hbnwR ⟨.determinant, pos + j⟩ (by simp)).symm ▸ hDtB j hj)
          d4 pcd4 rd4_1 ((rd4 .x29 (by decide)).trans h29_d3)
          ((getMem_of_mem_eq hmR_d4 _).trans ((hslR SLOT_POS (by unfold SLOT_POS; decide)).trans hPos))
          ((getMem_of_mem_eq hmR_d4 _).trans ((hslR SLOT_STOP (by unfold SLOT_STOP; decide)).trans hStop))
          ((getMem_of_mem_eq hmR_d4 _).trans ((hslR SLOT_S (by unfold SLOT_S; decide)).trans hS))
          (hrealR.of_mem_eq hmR_d4)
      have hbnw_eq : BaseNonWideEq (toggleBaseCells cfg pos stop cells w3Cells) cellsD := by
        intro c hnw; rw [hbnwD c hnw]
        rcases c with ⟨kind, idx⟩
        cases kind with
        | wide => exact absurd rfl hnw
        | determinant => unfold toggleBaseCells; dsimp only; split_ifs <;> exact hbnwR _ (by simp)
        | nu => unfold toggleBaseCells; dsimp only; split_ifs; rfl; exact hbnwR _ (by simp)
        | _ => exact hbnwR _ (by simp)
      have hw3_eq : toggleW3Cells cfg pos stop cellsR w3Cells = toggleW3Cells cfg pos stop cells w3Cells := by
        funext wc; cases wc with
        | mk kind idx =>
          cases kind with
          | w3SavedDet => rfl
          | w3DualNu => unfold toggleW3Cells; dsimp only; split_ifs; exact hbnwR ⟨.nu, _⟩ (by simp); rfl; rfl
      rw [hw3_eq] at hrealD
      refine ⟨d5, _, _, cellsD, (((cd1.trans cd2).trans cd3).trans cd4).trans cd5,
        by dsimp only [s]; omega, by dsimp only [s]; omega, pcd5, hrealD, hbnw_eq, fun c hne => (hbkzD c).trans (hbkzR c hne),
        (SlotsBelowEq.of_mem_eq hmR_d4).trans hslD,
        hT2D.trans ((getMem_of_mem_eq hmR_d4 _).trans hT2R), h29_d5,
        h30_d5.trans ((rd4 .x30 (by decide)).trans h30_d3)⟩
  obtain ⟨sD, bsD, bcD, cellsD, hcD, hbsD, hbcD, hpcD, hrealD, hbnwD, hbkzD, hslD, hT2D, h29_D, h30_D⟩ := hPhase2
  -- Phase 3 (`7161..7175`): dispatch on `passed` (`SLOT_W3_TMP2`) and `inDual` (`W3P_IN_DUAL`)
  obtain ⟨e1, ce1, pce1, me1, re1_21, re1⟩ := ex_load_slot (slot := SLOT_W3_TMP2) (by omega) .x21 (by decide) (by unfold SLOT_W3_TMP2; decide)
    (codeSlice_at_eq sl.r32 4 (by decide) rfl) sD hpcD h29_D acc.toBkz
  obtain ⟨e2, bse2, ce2, hbse2, pce2, me2, re2⟩ := ex_bne_jal (by omega) (by unfold IDX_W3_AFTER_NOIMP; omega)
    .x21 .x0 (codeSlice_at_eq sl.r32 5 (by decide) rfl) (codeSlice_at_eq sl.r32 6 (by decide) rfl) e1 pce1
  have he1_21 : e1.getReg .x21 = BitVec.ofNat 64 (if passed then 1 else 0) := re1_21.trans hT2D
  have hmD_e2 : e2.mem = sD.mem := me2.trans me1
  have h29_e2 : e2.getReg .x29 = BitVec.ofNat 64 heap := (re2 .x29).trans ((re1 .x29 (by decide)).trans h29_D)
  have h30_e2 : e2.getReg .x30 = s0.getReg .x30 := (re2 .x30).trans ((re1 .x30 (by decide)).trans h30_D)
  cases hps : passed with
  | false =>
    have hne_f : ¬ (e1.getReg .x21 ≠ e1.getReg .x0) := by
      rw [he1_21, hps, MachineState.getReg_x0]; decide
    rw [ite_eq_right hne_f] at pce2
    refine ⟨e2, _, _, liveR, cellsD, ((hcR.trans hcD).trans ce1).trans ce2,
      by unfold blk39CyclesBound; dsimp only [s] at hbsD ⊢; omega, by unfold blk39CyclesBound; dsimp only [s] at hbcD ⊢; omega,
      by rw [pce2]; rfl, hrealD.of_mem_eq hmD_e2, hlmR, hbnwD, hbkzD,
      (hslR.trans hslD).trans (SlotsBelowEq.of_mem_eq hmD_e2), h29_e2, h30_e2⟩
  | true =>
    have hne_t : e1.getReg .x21 ≠ e1.getReg .x0 := by
      rw [he1_21, hps, MachineState.getReg_x0]; decide
    rw [ite_eq_left hne_t] at pce2
    obtain ⟨e3, ce3, pce3, me3, re3_18, re3⟩ := ex_loadWordAddrConst (by omega) .x18 (by decide) (by decide)
      (W3WordKind.w3Persist.base cfg) W3P_IN_DUAL (w3Persist_addr_lt hcfg W3P_IN_DUAL (by decide)) sl.r33 e2 pce2 h29_e2
    obtain ⟨e4, ce4, pce4, me4, re4_21, re4⟩ := ex_w3_load_word (by omega) .x21 .x18 (by decide)
      (codeSlice_at_eq sl.r34 0 (by decide) rfl) e3 pce3 (hrealD.of_mem_eq (me3.trans hmD_e2)) acc ⟨.w3Persist, W3P_IN_DUAL⟩ hInDualP re3_18
    obtain ⟨e5, bse5, ce5, hbse5, pce5, me5, re5⟩ := ex_bne_jal (by omega) (by unfold IDX_INSERT_COPY_NEG; omega)
      .x21 .x0 (codeSlice_at_eq sl.r34 1 (by decide) rfl) (codeSlice_at_eq sl.r34 2 (by decide) rfl) e4 pce4
    have he4_21 : e4.getReg .x21 = BitVec.ofNat 64 (if inDual then 1 else 0) := re4_21.trans hInDual
    have hmD_e5 : e5.mem = sD.mem := me5.trans (me4.trans (me3.trans hmD_e2))
    have h29_e5 : e5.getReg .x29 = BitVec.ofNat 64 heap :=
      (re5 .x29).trans ((re4 .x29 (by decide)).trans ((re3 .x29 (by decide)).trans h29_e2))
    have h30_e5 : e5.getReg .x30 = s0.getReg .x30 :=
      (re5 .x30).trans ((re4 .x30 (by decide)).trans ((re3 .x30 (by decide)).trans h30_e2))
    cases hin : inDual with
    | false =>
      rw [hin] at hrealD hbnwD
      have hne_f : ¬ (e4.getReg .x21 ≠ e4.getReg .x0) := by
        rw [he4_21, hin, MachineState.getReg_x0]; decide
      rw [ite_eq_right hne_f] at pce5
      refine ⟨e5, _, _, liveR, cellsD, (((((hcR.trans hcD).trans ce1).trans ce2).trans ce3).trans ce4).trans ce5,
        by unfold blk39CyclesBound; dsimp only [s] at hbsD ⊢; omega, by unfold blk39CyclesBound; dsimp only [s] at hbcD ⊢; omega,
        by rw [pce5]; rfl, hrealD.of_mem_eq hmD_e5, hlmR, hbnwD, hbkzD,
        (hslR.trans hslD).trans (SlotsBelowEq.of_mem_eq hmD_e5), h29_e5, h30_e5⟩
    | true =>
      rw [hin] at hrealD hbnwD
      have hne_t : e4.getReg .x21 ≠ e4.getReg .x0 := by
        rw [he4_21, hin, MachineState.getReg_x0]; decide
      rw [ite_eq_left hne_t] at pce5
      obtain ⟨e6, ce6, pce6, me6, re6⟩ := ex_jal_x0 (by omega) (by unfold IDX_W3_DUAL_INSERT; omega)
        (codeSlice_at_eq sl.r34 3 (by decide) rfl) e5 pce5
      have hmD_e6 : e6.mem = sD.mem := me6.trans hmD_e5
      refine ⟨e6, _, _, liveR, cellsD, ((((((hcR.trans hcD).trans ce1).trans ce2).trans ce3).trans ce4).trans ce5).trans ce6,
        by unfold blk39CyclesBound; dsimp only [s] at hbsD ⊢; omega, by unfold blk39CyclesBound; dsimp only [s] at hbcD ⊢; omega,
        by rw [pce6]; rfl, hrealD.of_mem_eq hmD_e6, hlmR, hbnwD, hbkzD,
        (hslR.trans hslD).trans (SlotsBelowEq.of_mem_eq hmD_e6),
        (re6 .x29).trans h29_e5, (re6 .x30).trans h30_e5⟩

end HermiteSVP.Bkz.W3DualPrep

#print axioms HermiteSVP.Bkz.W3DualPrep.toggle_to_dualModel
#print axioms HermiteSVP.Bkz.W3DualPrep.toggle_restores_nativeBase
#print axioms HermiteSVP.Bkz.W3DualPrep.blk37_leafDualToggle_at
#print axioms HermiteSVP.Bkz.W3DualPrep.blk36_dualBackSub_at
#print axioms HermiteSVP.Bkz.W3DualPrep.blk39_w3EnumDone_at
