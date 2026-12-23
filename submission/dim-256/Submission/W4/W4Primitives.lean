import Submission.W4.W4Transport

/-!
# Wave-4 Unified `W4AnyCell` Framing, Lifted Leaf Calls, & Word/Shift Primitives

Mirrors `BkzW3LiveState.lean` for ANY `W4PatchedImage w4.bkzCfg ext`:
- `W4AnyCell` (`w3` | `w4`), pairwise address disjointness against all base/Bkz/W3/W4 cells, words, and slots.
- `W4Realizes.of_outside_w4AnyCell`, `of_outside_w4Word`, `of_outside_w3Word`, `of_slot_store`.
- Lifted `LEAF_SET_SMALL`, `LEAF_COPY`, `LEAF_MUL`, `LEAF_ADD`/`LEAF_SUB`, `LEAF_FLOOR` (`w4_call_*`).
- `W4Word` / `W3Word` single-instruction load/store and Wave-4 shift step lemmas (`w4_ex_sll/srl/sra/srai`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace HermiteSVP.W4.Primitives

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll WordArithmetic StraightExecution CellLayout64 CellHeap64 CellControl64 CellClear64 Digit32MemorySplice
open ControlLoop64 (pc_add)
open HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState HermiteSVP.Bkz.W3LiveState
open HermiteSVP.W4.Layout HermiteSVP.W4.Encode HermiteSVP.W4.Transport

/-! ## Section 1: `W4AnyCell` Geometry & Pairwise Disjointness -/

inductive W4AnyCell where
  | w3 : W3AnyCell → W4AnyCell
  | w4 : W4Cell → W4AnyCell
  deriving DecidableEq, Repr

def W4AnyCell.ofBase (c : Cell) : W4AnyCell := .w3 (.bkz (.base c))
def W4AnyCell.ofBkz (c : BkzCell) : W4AnyCell := .w3 (.bkz (.bkz c))
def W4AnyCell.ofW3 (c : W3Cell) : W4AnyCell := .w3 (.w3 c)
def W4AnyCell.ofW4 (c : W4Cell) : W4AnyCell := .w4 c

def W4AnyCell.placed (w4 : W4Config) : W4AnyCell → Prop
  | .w3 c => c.placed w4.bkzCfg
  | .w4 c => c.placed w4

def W4AnyCell.capacity (w4 : W4Config) : W4AnyCell → Nat
  | .w3 c => c.capacity w4.bkzCfg
  | .w4 c => c.kind.capacity w4

def W4AnyCell.offset (w4 : W4Config) : W4AnyCell → Nat
  | .w3 c => c.offset w4.bkzCfg
  | .w4 c => c.offset w4

def W4AnyCell.pointer (w4 : W4Config) (heap : Nat) : W4AnyCell → Word
  | .w3 c => c.pointer w4.bkzCfg heap
  | .w4 c => c.pointer w4 heap

def W4AnyCell.wordAddress (w4 : W4Config) (heap : Nat) : W4AnyCell → Nat → Word
  | .w3 c, i => c.wordAddress w4.bkzCfg heap i
  | .w4 c, i => c.wordAddress w4 heap i

theorem _root_.HermiteSVP.W4.Layout.W4Cell.capacity_pos (w4 : W4Config) (hw : 0 < w4.w4WorkCap) (hc : 0 < w4.bkzCfg.capC) (c : W4Cell) :
    0 < c.kind.capacity w4 := by
  cases c.kind <;> simp [W4CellKind.capacity] <;> omega

theorem W4AnyCell.capacity_pos (w4 : W4Config) (hw : 0 < w4.w4WorkCap) (hc : 0 < w4.bkzCfg.capC) (c : W4AnyCell) :
    0 < c.capacity w4 := by
  cases c with
  | w3 c => exact c.capacity_pos w4.bkzCfg
  | w4 c => exact c.capacity_pos w4 hw hc

theorem _root_.HermiteSVP.W4.Layout.W4Cell.length_address (w4 : W4Config) (heap : Nat) (c : W4Cell) :
    c.wordAddress w4 heap 0 = c.pointer w4 heap - 16 := by
  unfold W4Cell.wordAddress W4Cell.pointer
  rw [Nat.mul_zero, Nat.add_zero]
  have hsub := BitVec.add_sub_cancel (BitVec.ofNat 64 (heap + c.offset w4)) (16#64)
  rw [← BitVec.ofNat_add] at hsub
  exact hsub.symm

theorem _root_.HermiteSVP.W4.Layout.W4Cell.sign_address (w4 : W4Config) (heap : Nat) (c : W4Cell) :
    c.wordAddress w4 heap 1 = c.pointer w4 heap - 8 := by
  unfold W4Cell.wordAddress W4Cell.pointer
  rw [Nat.mul_one, show heap + c.offset w4 + 16 = (heap + c.offset w4 + 8) + 8 by omega]
  have hsub := BitVec.add_sub_cancel (BitVec.ofNat 64 (heap + c.offset w4 + 8)) (8#64)
  rw [← BitVec.ofNat_add] at hsub
  exact hsub.symm

theorem _root_.HermiteSVP.W4.Layout.W4Cell.word_digit (w4 : W4Config) (heap : Nat) (c : W4Cell) (i : Nat) :
    atOffset (c.pointer w4 heap) i = c.wordAddress w4 heap (i + 2) := by
  unfold W4Cell.wordAddress W4Cell.pointer atOffset
  rw [← BitVec.ofNat_add, show (heap + c.offset w4 + 16) + 8 * i = heap + c.offset w4 + 8 * (i + 2) by omega]

theorem W4AnyCell.length_address (w4 : W4Config) (heap : Nat) (c : W4AnyCell) :
    c.wordAddress w4 heap 0 = c.pointer w4 heap - 16 := by
  cases c with
  | w3 c => exact c.length_address w4.bkzCfg heap
  | w4 c => exact c.length_address w4 heap

theorem W4AnyCell.sign_address (w4 : W4Config) (heap : Nat) (c : W4AnyCell) :
    c.wordAddress w4 heap 1 = c.pointer w4 heap - 8 := by
  cases c with
  | w3 c => exact c.sign_address w4.bkzCfg heap
  | w4 c => exact c.sign_address w4 heap

theorem W4AnyCell.word_digit (w4 : W4Config) (heap : Nat) (c : W4AnyCell) (i : Nat) :
    atOffset (c.pointer w4 heap) i = c.wordAddress w4 heap (i + 2) := by
  cases c with
  | w3 c => exact c.word_digit w4.bkzCfg heap i
  | w4 c => exact c.word_digit w4 heap i

theorem W4AnyCell.word_nat (w4 : W4Config) (heap : Nat) (c : W4AnyCell) (hp : c.placed w4)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64)
    (i : Nat) (hi : i < c.capacity w4 + 2) :
    (c.wordAddress w4 heap i).toNat = heap + c.offset w4 + 8 * i := by
  have hle := w3TotalScratchBytes_le_w4Total w4
  cases c with
  | w3 c => exact c.word_nat w4.bkzCfg heap hp (by omega) i hi
  | w4 c => exact c.word_nat w4 heap hp space i hi

theorem W4AnyCell.pointer_nat (w4 : W4Config) (heap : Nat) (c : W4AnyCell) (hp : c.placed w4)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64) :
    (c.pointer w4 heap).toNat = heap + c.offset w4 + 16 := by
  have hle := w3TotalScratchBytes_le_w4Total w4
  cases c with
  | w3 c => exact c.pointer_nat w4.bkzCfg heap hp (by omega)
  | w4 c =>
    have he := c.extent w4 hp
    have hs := c.kind.stride_eq w4
    have htab_le : c.kind.toRegion.limit w4 ≤ W4Region.w4Table.base w4 := by
      cases c.kind <;>
        simp [W4CellKind.toRegion, W4Region.limit, W4Region.base, w4PrefixBase, W4Region.ord, W4Region.ofOrd] <;>
        omega
    have htab_pos : 0 < W4Region.w4Table.size w4 := by
      unfold W4Region.size W4Region.stride W4Region.count W4_ENTRY_BYTES
      exact Nat.mul_pos (by dsimp [W4Region.stride, W4_ENTRY_BYTES]; omega) (Nat.two_pow_pos w4.mLog2)
    have htot : W4Region.w4Table.base w4 + W4Region.w4Table.size w4 = w4TotalScratchBytes w4 := rfl
    have hf : c.finish w4 = c.offset w4 + (16 + 8 * c.kind.capacity w4) := by
      unfold W4Cell.finish; rw [c.kind.stride_eq w4]
    dsimp only [W4AnyCell.pointer, W4AnyCell.offset, W4Cell.pointer]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem W4AnyCell.pointer_space (w4 : W4Config) (heap : Nat) (c : W4AnyCell) (hp : c.placed w4)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64) :
    16 ≤ (c.pointer w4 heap).toNat ∧ (c.pointer w4 heap).toNat + 8 * c.capacity w4 ≤ 2 ^ 64 := by
  have hle := w3TotalScratchBytes_le_w4Total w4
  cases c with
  | w3 c => exact c.pointer_space w4.bkzCfg heap hp (by omega)
  | w4 c =>
    have hb := c.bounds w4 hp
    have hs := c.kind.stride_eq w4
    have hpn := (W4AnyCell.w4 c).pointer_nat w4 heap hp space
    unfold W4Cell.finish at hb; rw [hs] at hb
    dsimp only [W4AnyCell.offset, W4AnyCell.capacity] at hpn ⊢
    omega

theorem W4AnyCell.room_space (w4 : W4Config) (heap : Nat) (c : W4AnyCell) (hp : c.placed w4)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64) (n : Nat) (hn : n ≤ c.capacity w4) :
    16 ≤ (c.pointer w4 heap).toNat ∧ (c.pointer w4 heap).toNat + 8 * n ≤ 2 ^ 64 := by
  have h := c.pointer_space w4 heap hp space
  omega

private theorem w3AnyCell_word_lt_w3Total (cfg : BkzConfig) (heap : Nat) (c : W3AnyCell) (hp : c.placed cfg)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64) (i : Nat) (hi : i < c.capacity cfg + 2) :
    (c.wordAddress cfg heap i).toNat < heap + w3TotalScratchBytes cfg := by
  rw [c.word_nat cfg heap hp space i hi]
  have htot := totalScratchBytes_le_w3Total cfg
  cases c with
  | bkz ac =>
    cases ac with
    | base bc =>
      have h := CellLayout64.block_extent bc.kind
      have hle_b := scratchBytes_le_total cfg
      have hp' : bc.index < bc.kind.count := hp
      dsimp only [W3AnyCell.offset, W3AnyCell.capacity, AnyCell.offset, AnyCell.capacity] at hi ⊢
      unfold Cell.offset Kind.limit Kind.stride at *
      have : (bc.index + 1) * (16 + 8 * bc.kind.capacity) ≤ bc.kind.count * (16 + 8 * bc.kind.capacity) :=
        Nat.mul_le_mul_right _ hp'
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm bc.index, Nat.mul_comm bc.kind.count] at this
      omega
    | bkz bc =>
      have hb := bc.bounds cfg hp
      have hs := bc.kind.stride_eq cfg
      unfold BkzCell.finish at hb
      dsimp only [W3AnyCell.offset, W3AnyCell.capacity, AnyCell.offset, AnyCell.capacity] at hi ⊢
      omega
  | w3 tc =>
    have hb := tc.bounds cfg hp
    have hs := tc.kind.stride_eq cfg
    unfold W3Cell.finish at hb
    dsimp only [W3AnyCell.offset, W3AnyCell.capacity] at hi ⊢
    omega

theorem W4AnyCell.words_apart (w4 : W4Config) (heap : Nat) (a b : W4AnyCell)
    (hap : a.placed w4) (hbp : b.placed w4) (hne : a ≠ b)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64)
    (i j : Nat) (hi : i < a.capacity w4 + 2) (hj : j < b.capacity w4 + 2) :
    a.wordAddress w4 heap i ≠ b.wordAddress w4 heap j := by
  have hle := w3TotalScratchBytes_le_w4Total w4
  cases a with
  | w3 a =>
    cases b with
    | w3 b =>
      exact a.words_apart w4.bkzCfg heap b hap hbp (fun h => hne (congrArg W4AnyCell.w3 h)) (by omega) i j hi hj
    | w4 b =>
      intro heq
      have hn := congrArg BitVec.toNat heq
      dsimp only [W4AnyCell.wordAddress] at hn
      have ha := w3AnyCell_word_lt_w3Total w4.bkzCfg heap a hap (by omega) i hi
      have hb := w4Cell_word_outside_w3Scratch w4 heap b hbp space j hj
      omega
  | w4 a =>
    cases b with
    | w3 b =>
      intro heq
      have hn := congrArg BitVec.toNat heq
      dsimp only [W4AnyCell.wordAddress] at hn
      have ha := w4Cell_word_outside_w3Scratch w4 heap a hap space i hi
      have hb := w3AnyCell_word_lt_w3Total w4.bkzCfg heap b hbp (by omega) j hj
      omega
    | w4 b =>
      exact a.words_apart w4 heap b hap hbp space i j hi hj (Or.inl (fun h => hne (congrArg W4AnyCell.w4 h)))

theorem W4AnyCell.digits_apart (w4 : W4Config) (heap : Nat) (a b : W4AnyCell)
    (hap : a.placed w4) (hbp : b.placed w4) (hne : a ≠ b)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64) (m n : Nat)
    (hm : m ≤ a.capacity w4) (hn : n ≤ b.capacity w4) :
    Digit32MultiplyRow.Apart (a.pointer w4 heap) m (b.pointer w4 heap) n := by
  intro i hi j hj
  change atOffset (a.pointer w4 heap) i ≠ atOffset (b.pointer w4 heap) j
  rw [a.word_digit, b.word_digit]
  exact a.words_apart w4 heap b hap hbp hne space (i + 2) (j + 2) (by omega) (by omega)

theorem W4AnyCell.add_apart (w4 : W4Config) (heap : Nat) (a b : W4AnyCell)
    (hap : a.placed w4) (hbp : b.placed w4) (hne : a ≠ b)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64) (m n : Nat)
    (hm : m ≤ a.capacity w4) (hn : n ≤ b.capacity w4) :
    ∀ i < m, ∀ j < n, atOffset (a.pointer w4 heap) i ≠ atOffset (b.pointer w4 heap) j := by
  intro i hi j hj
  rw [a.word_digit, b.word_digit]
  exact a.words_apart w4 heap b hap hbp hne space (i + 2) (j + 2) (by omega) (by omega)

theorem W4AnyCell.cellAlias_of_ne (w4 : W4Config) (heap : Nat) (dst src : W4AnyCell)
    (hdp : dst.placed w4) (hsp : src.placed w4) (hne : dst ≠ src)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64) (count : Nat)
    (hd : count ≤ dst.capacity w4) (hs : count ≤ src.capacity w4) :
    Digit32CellCopy.CellAlias (dst.pointer w4 heap) (src.pointer w4 heap) count := by
  right
  intro i hi j hj
  have mk : ∀ (c : W4AnyCell) (k : Nat), c.pointer w4 heap - 16 + BitVec.ofNat 64 (8 * k) = c.wordAddress w4 heap k := by
    intro c k
    rw [← c.length_address]
    cases c with
    | w3 wc =>
      cases wc with
      | bkz ac =>
        cases ac with
        | base bc =>
          change BitVec.ofNat 64 (heap + bc.offset + 0) + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (heap + bc.offset + 8 * k)
          rw [← BitVec.ofNat_add]; simp only [Nat.add_zero]
        | bkz bc =>
          change BitVec.ofNat 64 (heap + bc.offset w4.bkzCfg + 0) + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (heap + bc.offset w4.bkzCfg + 8 * k)
          rw [← BitVec.ofNat_add]; simp only [Nat.add_zero]
      | w3 tc =>
        change BitVec.ofNat 64 (heap + tc.offset w4.bkzCfg + 0) + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (heap + tc.offset w4.bkzCfg + 8 * k)
        rw [← BitVec.ofNat_add]; simp only [Nat.add_zero]
    | w4 wc =>
      change BitVec.ofNat 64 (heap + wc.offset w4 + 0) + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (heap + wc.offset w4 + 8 * k)
      rw [← BitVec.ofNat_add]; simp only [Nat.add_zero]
  rw [mk dst i, mk src j]
  exact dst.words_apart w4 heap src hdp hsp hne space i j (by omega) (by omega)

theorem W4AnyCell.word_ne_bkzWord (w4 : W4Config) (heap : Nat) (c : W4AnyCell) (w : BkzWord)
    (hcp : c.placed w4) (hwp : w.placed w4.bkzCfg)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64) (i : Nat) (hi : i < c.capacity w4 + 2) :
    c.wordAddress w4 heap i ≠ w.address w4.bkzCfg heap := by
  have hle := w3TotalScratchBytes_le_w4Total w4
  cases c with
  | w3 c => exact c.word_ne_bkzWord w4.bkzCfg heap w hcp hwp (by omega) i hi
  | w4 c =>
    intro heq
    have hn := congrArg BitVec.toNat heq
    dsimp only [W4AnyCell.wordAddress] at hn
    have hc := w4Cell_word_outside_w3Scratch w4 heap c hcp space i hi
    have htot := totalScratchBytes_le_w3Total w4.bkzCfg
    have hw := w.bounds w4.bkzCfg hwp
    have hwn := w.address_nat w4.bkzCfg heap hwp (by omega)
    omega

theorem W4AnyCell.word_ne_w3Word (w4 : W4Config) (heap : Nat) (c : W4AnyCell) (w : W3Word)
    (hcp : c.placed w4) (hwp : w.placed w4.bkzCfg)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64) (i : Nat) (hi : i < c.capacity w4 + 2) :
    c.wordAddress w4 heap i ≠ w.address w4.bkzCfg heap := by
  have hle := w3TotalScratchBytes_le_w4Total w4
  cases c with
  | w3 c => exact c.word_ne_w3Word w4.bkzCfg heap w hcp hwp (by omega) i hi
  | w4 c =>
    intro heq
    have hn := congrArg BitVec.toNat heq
    dsimp only [W4AnyCell.wordAddress] at hn
    have hc := w4Cell_word_outside_w3Scratch w4 heap c hcp space i hi
    have hw := w.bounds w4.bkzCfg hwp
    have hwn := w.address_nat w4.bkzCfg heap hwp (by omega)
    omega

theorem W4AnyCell.word_ne_w4Word (w4 : W4Config) (heap : Nat) (c : W4AnyCell) (w : W4Word)
    (hcp : c.placed w4) (hwp : w.placed w4)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64) (i : Nat) (hi : i < c.capacity w4 + 2) :
    c.wordAddress w4 heap i ≠ w.address w4 heap := by
  have hle := w3TotalScratchBytes_le_w4Total w4
  cases c with
  | w3 c =>
    intro heq
    have hn := congrArg BitVec.toNat heq
    dsimp only [W4AnyCell.wordAddress] at hn
    have hc := w3AnyCell_word_lt_w3Total w4.bkzCfg heap c hcp (by omega) i hi
    have hw := w4Word_outside_w3Scratch w4 heap w hwp space
    omega
  | w4 c => exact w4Cell_word_ne_w4Word w4 heap c w hcp hwp space i hi

theorem W4AnyCell.word_ne_slot (w4 : W4Config) (heap : Nat) (c : W4AnyCell) (slot : Nat)
    (hcp : c.placed w4) (hs : slot < 64)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64) (i : Nat) (hi : i < c.capacity w4 + 2) :
    c.wordAddress w4 heap i ≠ slotAddress heap slot := by
  have hle := w3TotalScratchBytes_le_w4Total w4
  cases c with
  | w3 c => exact c.word_ne_slot w4.bkzCfg heap slot hcp hs (by omega) i hi
  | w4 c =>
    intro heq
    have hn := congrArg BitVec.toNat heq
    dsimp only [W4AnyCell.wordAddress] at hn
    have hc := w4Cell_word_outside_w3Scratch w4 heap c hcp space i hi
    have htot := totalScratchBytes_le_w3Total w4.bkzCfg
    have hsb := scratchBytes_le_total w4.bkzCfg
    have hsl : (slotAddress heap slot).toNat = heap + 8 * slot := by
      unfold slotAddress; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold scratchBytes at *; omega)
    unfold scratchBytes at *; omega

theorem w4Word_ne_bkzWord (w4 : W4Config) (heap : Nat) (w : W4Word) (bw : BkzWord)
    (hwp : w.placed w4) (hbwp : bw.placed w4.bkzCfg)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64) :
    w.address w4 heap ≠ bw.address w4.bkzCfg heap := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  have hle := w3TotalScratchBytes_le_w4Total w4
  have htot := totalScratchBytes_le_w3Total w4.bkzCfg
  have h1 := w4Word_outside_w3Scratch w4 heap w hwp space
  have h2 := bw.bounds w4.bkzCfg hbwp
  have h3 := bw.address_nat w4.bkzCfg heap hbwp (by omega)
  omega

theorem w4Word_ne_w3Word (w4 : W4Config) (heap : Nat) (w : W4Word) (tw : W3Word)
    (hwp : w.placed w4) (htwp : tw.placed w4.bkzCfg)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64) :
    w.address w4 heap ≠ tw.address w4.bkzCfg heap := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  have hle := w3TotalScratchBytes_le_w4Total w4
  have h1 := w4Word_outside_w3Scratch w4 heap w hwp space
  have h2 := tw.bounds w4.bkzCfg htwp
  have h3 := tw.address_nat w4.bkzCfg heap htwp (by omega)
  omega

theorem w4Word_ne_slot (w4 : W4Config) (heap : Nat) (w : W4Word) (slot : Nat)
    (hwp : w.placed w4) (hs : slot < 64)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64) :
    w.address w4 heap ≠ slotAddress heap slot := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  have hle := w3TotalScratchBytes_le_w4Total w4
  have htot := totalScratchBytes_le_w3Total w4.bkzCfg
  have hsb := scratchBytes_le_total w4.bkzCfg
  have h1 := w4Word_outside_w3Scratch w4 heap w hwp space
  have hsl : (slotAddress heap slot).toNat = heap + 8 * slot := by
    unfold slotAddress; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold scratchBytes at *; omega)
  unfold scratchBytes at *; omega

/-! ## Section 2: `W4Access` Helpers for `W4AnyCell` -/

theorem _root_.HermiteSVP.W4.Transport.W4Access.w4AnyCell_word {w4 : W4Config} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W4Access w4 image regions heap) (c : W4AnyCell) (hp : c.placed w4)
    (i : Nat) (hi : i < c.capacity w4 + 2) :
    NormalizedQuotientSafety.ReadWrite image regions (c.wordAddress w4 heap i) := by
  cases c with
  | w3 c => exact acc.toW3.w3AnyCell_word c hp i hi
  | w4 c => exact acc.w4Cell_word c hp i hi

theorem _root_.HermiteSVP.W4.Transport.W4Access.w4AnyCell_length {w4 : W4Config} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W4Access w4 image regions heap) (c : W4AnyCell) (hp : c.placed w4) :
    NormalizedQuotientSafety.ReadWrite image regions (c.pointer w4 heap - 16) := by
  rw [← c.length_address]; exact acc.w4AnyCell_word c hp 0 (by omega)

theorem _root_.HermiteSVP.W4.Transport.W4Access.w4AnyCell_sign {w4 : W4Config} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W4Access w4 image regions heap) (c : W4AnyCell) (hp : c.placed w4) :
    NormalizedQuotientSafety.ReadWrite image regions (c.pointer w4 heap - 8) := by
  rw [← c.sign_address]; exact acc.w4AnyCell_word c hp 1 (by omega)

theorem _root_.HermiteSVP.W4.Transport.W4Access.w4AnyCell_digit {w4 : W4Config} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W4Access w4 image regions heap) (c : W4AnyCell) (hp : c.placed w4)
    (i : Nat) (hi : i < c.capacity w4) :
    NormalizedQuotientSafety.ReadWrite image regions (atOffset (c.pointer w4 heap) i) := by
  rw [c.word_digit]; exact acc.w4AnyCell_word c hp (i + 2) (by omega)

theorem _root_.HermiteSVP.W4.Transport.W4Access.w4AnyCell_read {w4 : W4Config} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W4Access w4 image regions heap) (c : W4AnyCell) (hp : c.placed w4)
    (n : Nat) (hn : n ≤ c.capacity w4) :
    ∀ i < n, NormalizedQuotientSafety.Read image regions (atOffset (c.pointer w4 heap) i) := by
  intro i hi
  have h := acc.w4AnyCell_digit c hp i (by omega)
  exact ⟨h.1, h.2.2⟩

theorem _root_.HermiteSVP.W4.Transport.W4Access.w4AnyCell_write {w4 : W4Config} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W4Access w4 image regions heap) (c : W4AnyCell) (hp : c.placed w4)
    (n : Nat) (hn : n ≤ c.capacity w4) :
    ∀ i < n, CellSetSmall64Safety.Write image regions (atOffset (c.pointer w4 heap) i) := by
  intro i hi
  exact (acc.w4AnyCell_digit c hp i (by omega)).2

theorem _root_.HermiteSVP.W4.Transport.W4Access.w4AnyCell_headers {w4 : W4Config} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W4Access w4 image regions heap) (c : W4AnyCell) (hp : c.placed w4) :
    ∀ offset ∈ [16, 8], NormalizedQuotientSafety.Read image regions (c.pointer w4 heap - BitVec.ofNat 64 offset) := by
  intro offset member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨(acc.w4AnyCell_length c hp).1, (acc.w4AnyCell_length c hp).2.2⟩
  · exact ⟨(acc.w4AnyCell_sign c hp).1, (acc.w4AnyCell_sign c hp).2.2⟩

/-! ## Section 3: `W4Realizes` Framing Combinators -/

def W4IsLive (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop) : W4AnyCell → Prop
  | .w3 c => W3IsLive live w3Live c
  | .w4 c => w4Live c

def addLiveW4Bkz (live : BkzCell → Prop) : W4AnyCell → BkzCell → Prop
  | .w3 c => addLiveBkz live c
  | .w4 _ => live

def addLiveW4W3 (w3Live : W3Cell → Prop) : W4AnyCell → W3Cell → Prop
  | .w3 c => addLiveW3 w3Live c
  | .w4 _ => w3Live

def addLiveW4 (w4Live : W4Cell → Prop) : W4AnyCell → W4Cell → Prop
  | .w3 _ => w4Live
  | .w4 c => fun x => x = c ∨ w4Live x

def updateW4BkzCells (cells : AnyCell → Int) (target : W4AnyCell) (v : Int) : AnyCell → Int :=
  match target with
  | .w3 c => updateBkzCells cells c v
  | .w4 _ => cells

def updateW4W3Cells (w3Cells : W3Cell → Int) (target : W4AnyCell) (v : Int) : W3Cell → Int :=
  match target with
  | .w3 c => updateW3Cells w3Cells c v
  | .w4 _ => w3Cells

def updateW4Cells (w4Cells : W4Cell → Int) (target : W4AnyCell) (v : Int) : W4Cell → Int :=
  match target with
  | .w3 _ => w4Cells
  | .w4 c => fun x => if x = c then v else w4Cells x

def w4CellVal (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int) : W4AnyCell → Int
  | .w3 c => w3CellVal cells w3Cells c
  | .w4 c => w4Cells c

private theorem w4Cell_frame_pres {w4 : W4Config} {s t : State} {heap : Nat} {c : W4Cell}
    (hprior : Digit32Cell.Valid s (c.pointer w4 heap) (c.kind.capacity w4))
    (hsame : ∀ i < c.kind.capacity w4 + 2, t.getMem (c.wordAddress w4 heap i) = s.getMem (c.wordAddress w4 heap i)) :
    Digit32Cell.Valid t (c.pointer w4 heap) (c.kind.capacity w4) ∧
    Digit32Cell.value t (c.pointer w4 heap) = Digit32Cell.value s (c.pointer w4 heap) := by
  have hlen : t.getMem (c.pointer w4 heap - 16) = s.getMem (c.pointer w4 heap - 16) := by
    rw [← c.length_address]; exact hsame 0 (by omega)
  have hsgn : t.getMem (c.pointer w4 heap - 8) = s.getMem (c.pointer w4 heap - 8) := by
    rw [← c.sign_address]; exact hsame 1 (by omega)
  have hdig : ∀ j < c.kind.capacity w4, t.getMem (atOffset (c.pointer w4 heap) j) = s.getMem (atOffset (c.pointer w4 heap) j) := by
    intro j hj; rw [c.word_digit]; exact hsame (j + 2) (by omega)
  have hlenEq : Digit32Cell.usedLength t (c.pointer w4 heap) = Digit32Cell.usedLength s (c.pointer w4 heap) := by
    unfold Digit32Cell.usedLength; rw [hlen]
  have hsgnEq : Digit32Cell.sign t (c.pointer w4 heap) = Digit32Cell.sign s (c.pointer w4 heap) := by
    unfold Digit32Cell.sign; rw [hsgn]
  have hreadW : ∀ (n : Nat) (q : Word),
      (∀ j < n, t.getMem (atOffset q j) = s.getMem (atOffset q j)) →
      MachineState.readWords t q n = MachineState.readWords s q n := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro q hq
      have h0 : t.getMem q = s.getMem q := by simpa [atOffset] using hq 0 (Nat.zero_lt_succ n)
      have hrest : ∀ j < n, t.getMem (atOffset (q + 8) j) = s.getMem (atOffset (q + 8) j) := by
        intro j hj
        have ha : atOffset (q + 8) j = atOffset q (j + 1) := by
          unfold atOffset; rw [show 8 * (j + 1) = 8 + 8 * j by omega, BitVec.ofNat_add, BitVec.add_assoc]; rfl
        rw [ha]; exact hq (j + 1) (Nat.succ_lt_succ hj)
      simp only [MachineState.readWords, h0, ih (q + 8) hrest]
  have hwords : Digit32Cell.words t (c.pointer w4 heap) = Digit32Cell.words s (c.pointer w4 heap) := by
    unfold Digit32Cell.words
    rw [hlenEq]; exact hreadW _ _ (fun j hj => hdig j (Nat.lt_of_lt_of_le hj hprior.fits))
  refine ⟨{ positive := by rw [hlenEq]; exact hprior.positive
            fits := by rw [hlenEq]; exact hprior.fits
            signBit := by rw [hsgn]; exact hprior.signBit
            digits := by rw [hwords]; exact hprior.digits
            canonical := by rw [hwords]; exact hprior.canonical }, ?_⟩
  unfold Digit32Cell.value Digit32Cell.signedValue; rw [hsgnEq, hwords]

theorem _root_.HermiteSVP.W4.Transport.W4Realizes.cellValid_any {w4 : W4Config} {s : State} {heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (r : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (c : W4AnyCell) (hp : c.placed w4) (hl : W4IsLive live w3Live w4Live c) :
    Digit32Cell.Valid s (c.pointer w4 heap) (c.capacity w4) ∧
    Digit32Cell.value s (c.pointer w4 heap) = w4CellVal cells w3Cells w4Cells c := by
  cases c with
  | w3 c => exact r.w3.cellValid_any c hp hl
  | w4 c => exact r.w4CellValid c hp hl

theorem _root_.HermiteSVP.W4.Transport.W4Realizes.of_outside_w4AnyCell {w4 : W4Config} {s t : State} {heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (r : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64)
    (target : W4AnyCell) (htp : target.placed w4) (newVal : Int)
    (hvalid : Digit32Cell.Valid t (target.pointer w4 heap) (target.capacity w4))
    (hval : Digit32Cell.value t (target.pointer w4 heap) = newVal)
    (hframe : ∀ addr,
      (∀ i < target.capacity w4, addr ≠ atOffset (target.pointer w4 heap) i) →
      addr ≠ target.pointer w4 heap - 16 → addr ≠ target.pointer w4 heap - 8 →
      t.getMem addr = s.getMem addr) :
    W4Realizes w4 t heap (addLiveW4Bkz live target) (addLiveW4W3 w3Live target) (addLiveW4 w4Live target)
      (updateW4BkzCells cells target newVal) (updateW4W3Cells w3Cells target newVal)
      (updateW4Cells w4Cells target newVal) words w3Words w4Words := by
  have hle := w3TotalScratchBytes_le_w4Total w4
  have hframeW4Word : ∀ w : W4Word, w.placed w4 → t.getMem (w.address w4 heap) = w4Words w := by
    intro w hwp
    have hf : t.getMem (w.address w4 heap) = s.getMem (w.address w4 heap) := by
      apply hframe
      · intro i hi; rw [target.word_digit]; exact (target.word_ne_w4Word w4 heap w htp hwp space (i + 2) (by omega)).symm
      · rw [← target.length_address]; exact (target.word_ne_w4Word w4 heap w htp hwp space 0 (by omega)).symm
      · rw [← target.sign_address]; exact (target.word_ne_w4Word w4 heap w htp hwp space 1 (by omega)).symm
    exact hf.trans (r.w4WordVal w hwp)
  cases target with
  | w3 tc =>
    refine ⟨r.w3.of_outside_w3AnyCell (by omega) tc htp newVal hvalid hval hframe, fun c hcp hl => ?_, hframeW4Word⟩
    have hprior := r.w4CellValid c hcp hl
    have hpres := w4Cell_frame_pres hprior.1 (fun i hi => by
      apply hframe
      · intro j hj; rw [W4AnyCell.word_digit w4 heap (.w3 tc) j]
        exact (W4AnyCell.w4 c).words_apart w4 heap (.w3 tc) hcp htp (by intro h; cases h) space i (j + 2) hi (by omega)
      · rw [← W4AnyCell.length_address w4 heap (.w3 tc)]
        exact (W4AnyCell.w4 c).words_apart w4 heap (.w3 tc) hcp htp (by intro h; cases h) space i 0 hi (by omega)
      · rw [← W4AnyCell.sign_address w4 heap (.w3 tc)]
        exact (W4AnyCell.w4 c).words_apart w4 heap (.w3 tc) hcp htp (by intro h; cases h) space i 1 hi (by omega))
    exact ⟨hpres.1, hpres.2.trans hprior.2⟩
  | w4 tc =>
    have hw3_frame : ∀ addr : Word, addr.toNat < heap + w3TotalScratchBytes w4.bkzCfg →
        t.getMem addr = s.getMem addr := by
      intro addr hlt
      apply hframe
      · intro j hj; dsimp only [W4AnyCell.capacity] at hj; intro heq
        have hn := congrArg BitVec.toNat heq
        dsimp only [W4AnyCell.pointer] at hn
        rw [tc.word_digit w4 heap j, tc.word_nat w4 heap htp space (j + 2) (by omega)] at hn
        have hb := tc.bounds w4 htp; omega
      · intro heq
        have hn := congrArg BitVec.toNat heq
        dsimp only [W4AnyCell.pointer] at hn
        rw [← tc.length_address w4 heap, tc.word_nat w4 heap htp space 0 (by omega)] at hn
        have hb := tc.bounds w4 htp; omega
      · intro heq
        have hn := congrArg BitVec.toNat heq
        dsimp only [W4AnyCell.pointer] at hn
        rw [← tc.sign_address w4 heap, tc.word_nat w4 heap htp space 1 (by omega)] at hn
        have hb := tc.bounds w4 htp; omega
    have hw3_real : W3Realizes w4.bkzCfg t heap live w3Live cells w3Cells words w3Words := by
      refine ⟨⟨fun ac hac hl => ?_, fun bw hbw => ?_⟩, fun c hcp hl => ?_, fun w hwp => ?_⟩
      · have hprior := r.w3.bkz.cellValid ac hac hl
        have hpres := cell_frame_preserves_live hprior.1 (fun i hi =>
          hw3_frame _ (w3AnyCell_word_lt_w3Total w4.bkzCfg heap (.bkz ac) hac (by omega) i hi))
        exact ⟨hpres.1, hpres.2.trans hprior.2⟩
      · have htot := totalScratchBytes_le_w3Total w4.bkzCfg
        exact (hw3_frame _ (by rw [bw.address_nat w4.bkzCfg heap hbw (by omega)]; have := bw.bounds w4.bkzCfg hbw; omega)).trans
          (r.w3.bkz.wordVal bw hbw)
      · have hprior := r.w3.w3CellValid c hcp hl
        have hpres := w3Cell_frame_preserves hprior.1 (fun i hi =>
          hw3_frame _ (w3AnyCell_word_lt_w3Total w4.bkzCfg heap (.w3 c) hcp (by omega) i hi))
        exact ⟨hpres.1, hpres.2.trans hprior.2⟩
      · exact (hw3_frame _ (by rw [w.address_nat w4.bkzCfg heap hwp (by omega)]; have := w.bounds w4.bkzCfg hwp; omega)).trans
          (r.w3.w3WordVal w hwp)
    refine ⟨hw3_real, fun c hcp hl => ?_, hframeW4Word⟩
    by_cases heq : c = tc
    · subst heq; simp only [updateW4Cells, ite_eq_left rfl]; exact ⟨hvalid, hval⟩
    · have hl' : w4Live c := by rcases hl with rfl | h; exact absurd rfl heq; exact h
      have hprior := r.w4CellValid c hcp hl'
      have hpres := w4Cell_frame_pres hprior.1 (fun i hi => by
        apply hframe
        · intro j hj; dsimp only [W4AnyCell.capacity] at hj; dsimp only [W4AnyCell.pointer]; rw [tc.word_digit]
          exact c.words_apart w4 heap tc hcp htp space i (j + 2) hi (by omega) (Or.inl heq)
        · dsimp only [W4AnyCell.pointer]; rw [← tc.length_address]
          exact c.words_apart w4 heap tc hcp htp space i 0 hi (by omega) (Or.inl heq)
        · dsimp only [W4AnyCell.pointer]; rw [← tc.sign_address]
          exact c.words_apart w4 heap tc hcp htp space i 1 hi (by omega) (Or.inl heq))
      simp only [updateW4Cells, ite_eq_right heq]; exact ⟨hpres.1, hpres.2.trans hprior.2⟩

theorem _root_.HermiteSVP.W4.Transport.W4Realizes.of_outside_w4Word {w4 : W4Config} {s t : State} {heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (r : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64)
    (target : W4Word) (htp : target.placed w4) (newVal : Word)
    (hval : t.getMem (target.address w4 heap) = newVal)
    (hframe : ∀ addr, addr ≠ target.address w4 heap → t.getMem addr = s.getMem addr) :
    W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words
      (fun w => if w = target then newVal else w4Words w) := by
  have hw3_real : W3Realizes w4.bkzCfg t heap live w3Live cells w3Cells words w3Words := by
    refine ⟨⟨fun ac hac hl => ?_, fun bw hbw => ?_⟩, fun c hcp hl => ?_, fun w hwp => ?_⟩
    · have hprior := r.w3.bkz.cellValid ac hac hl
      have hpres := cell_frame_preserves_live hprior.1 (fun i hi =>
        hframe _ ((W4AnyCell.w3 (.bkz ac)).word_ne_w4Word w4 heap target hac htp space i hi))
      exact ⟨hpres.1, hpres.2.trans hprior.2⟩
    · exact (hframe _ (w4Word_ne_bkzWord w4 heap target bw htp hbw space).symm).trans (r.w3.bkz.wordVal bw hbw)
    · have hprior := r.w3.w3CellValid c hcp hl
      have hpres := w3Cell_frame_preserves hprior.1 (fun i hi =>
        hframe _ ((W4AnyCell.w3 (.w3 c)).word_ne_w4Word w4 heap target hcp htp space i hi))
      exact ⟨hpres.1, hpres.2.trans hprior.2⟩
    · exact (hframe _ (w4Word_ne_w3Word w4 heap target w htp hwp space).symm).trans (r.w3.w3WordVal w hwp)
  refine ⟨hw3_real, fun c hcp hl => ?_, fun w hwp => ?_⟩
  · have hprior := r.w4CellValid c hcp hl
    have hpres := w4Cell_frame_pres hprior.1 (fun i hi =>
      hframe _ ((W4AnyCell.w4 c).word_ne_w4Word w4 heap target hcp htp space i hi))
    exact ⟨hpres.1, hpres.2.trans hprior.2⟩
  · by_cases heq : w = target
    · subst heq; rw [ite_eq_left rfl]; exact hval
    · rw [ite_eq_right heq]
      exact (hframe _ (w.apart w4 heap target hwp htp heq space)).trans (r.w4WordVal w hwp)

theorem _root_.HermiteSVP.W4.Transport.W4Realizes.of_outside_w3Word {w4 : W4Config} {s t : State} {heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (r : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64)
    (target : W3Word) (htp : target.placed w4.bkzCfg) (newVal : Word)
    (hval : t.getMem (target.address w4.bkzCfg heap) = newVal)
    (hframe : ∀ addr, addr ≠ target.address w4.bkzCfg heap → t.getMem addr = s.getMem addr) :
    W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words
      (fun w => if w = target then newVal else w3Words w) w4Words := by
  have hle := w3TotalScratchBytes_le_w4Total w4
  refine ⟨r.w3.of_outside_w3Word (by omega) target htp newVal hval hframe, fun c hcp hl => ?_, fun w hwp => ?_⟩
  · have hprior := r.w4CellValid c hcp hl
    have hpres := w4Cell_frame_pres hprior.1 (fun i hi =>
      hframe _ ((W4AnyCell.w4 c).word_ne_w3Word w4 heap target hcp htp space i hi))
    exact ⟨hpres.1, hpres.2.trans hprior.2⟩
  · exact (hframe _ (w4Word_ne_w3Word w4 heap w target hwp htp space)).trans (r.w4WordVal w hwp)

theorem controlFrame_of_outside_w4AnyCell {w4 : W4Config} {s t : State} {heap : Nat}
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64)
    (target : W4AnyCell) (htp : target.placed w4)
    (hframe : ∀ addr,
      (∀ i < target.capacity w4, addr ≠ atOffset (target.pointer w4 heap) i) →
      addr ≠ target.pointer w4 heap - 16 → addr ≠ target.pointer w4 heap - 8 →
      t.getMem addr = s.getMem addr) :
    ControlFrame s t heap := fun slot hs => by
  apply hframe
  · intro i hi; rw [target.word_digit]; exact (target.word_ne_slot w4 heap slot htp hs space (i + 2) (by omega)).symm
  · rw [← target.length_address]; exact (target.word_ne_slot w4 heap slot htp hs space 0 (by omega)).symm
  · rw [← target.sign_address]; exact (target.word_ne_slot w4 heap slot htp hs space 1 (by omega)).symm

theorem controlFrame_of_outside_w4Word {w4 : W4Config} {s t : State} {heap : Nat}
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64)
    (target : W4Word) (htp : target.placed w4)
    (hframe : ∀ addr, addr ≠ target.address w4 heap → t.getMem addr = s.getMem addr) :
    ControlFrame s t heap := fun slot hs =>
  hframe _ (w4Word_ne_slot w4 heap target slot htp hs space).symm

/-! ## Section 4: Lifted Base Leaf Calls on Any `W4PatchedImage w4.bkzCfg ext` -/

theorem w4_leaf_set_small_placed {cfg : BkzConfig} {ext : Image} (hp : W4PatchedImage cfg ext) :
    ∀ j < 4, ext.code[LEAF_SET_SMALL + j]? = CellSetSmall64.image.code[j]? := by
  intro j hj
  rw [hp.agree_w3 (LEAF_SET_SMALL + j) (by unfold LEAF_SET_SMALL W3_TOTAL_CODE_LEN; omega)
    (by unfold LEAF_SET_SMALL W4_PATCH_IDX IDX_EXIT; omega)]
  exact leaf_set_small_placed cfg j hj

theorem w4_leaf_set_small_return {cfg : BkzConfig} {ext : Image} (hp : W4PatchedImage cfg ext) :
    (ext.code[LEAF_SET_SMALL + 4]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 0)) := by
  rw [hp.agree_w3 (LEAF_SET_SMALL + 4) (by unfold LEAF_SET_SMALL W3_TOTAL_CODE_LEN; decide)
    (by unfold LEAF_SET_SMALL W4_PATCH_IDX IDX_EXIT; decide)]
  exact leaf_set_small_return cfg

structure W4CallResult (w4 : W4Config) (ext : Image) (regions : Option MemoryRegions) (caller heap : Nat)
    (s t : State) (live : BkzCell → Prop) (w3Live : W3Cell → Prop) (w4Live : W4Cell → Prop)
    (cells : AnyCell → Int) (w3Cells : W3Cell → Int) (w4Cells : W4Cell → Int)
    (words : BkzWord → Word) (w3Words : W3Word → Word) (w4Words : W4Word → Word)
    (steps cycles : Nat) : Prop where
  execution : Cps ext regions s t steps cycles
  pc : t.pc = pcAt (caller + 1)
  realizes : W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words
  controls : ControlFrame s t heap
  registers : ∀ r, r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r

/-- 1. `LEAF_SET_SMALL` (`3025`) on any `target : W4AnyCell` in `ext`. -/
theorem w4_call_set_small {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hp : W4PatchedImage w4.bkzCfg ext) (hwCap : 0 < w4.w4WorkCap) (hcCap : 0 < w4.bkzCfg.capC)
    (hb : caller < 2 ^ 18)
    (hcall : (ext.code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_SET_SMALL))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap)
    (target : W4AnyCell) (htp : target.placed w4)
    (hptr : s.getReg .x20 = target.pointer w4 heap)
    (hsmall : (s.getReg .x10).toNat < 2 ^ 32) :
    ∃ t, W4CallResult w4 ext regions caller heap s t
      (addLiveW4Bkz live target) (addLiveW4W3 w3Live target) (addLiveW4 w4Live target)
      (updateW4BkzCells cells target (s.getReg .x10).toNat)
      (updateW4W3Cells w3Cells target (s.getReg .x10).toNat)
      (updateW4Cells w4Cells target (s.getReg .x10).toNat)
      words w3Words w4Words 6 6 ∧
      t.getReg .x20 = target.pointer w4 heap := by
  let off := jalOff caller LEAF_SET_SMALL
  let entered := CallExecution.callState off s
  have henc_pc : entered.pc = pcAt LEAF_SET_SMALL :=
    CallExecution.call_pc off s caller LEAF_SET_SMALL hpc (pcAt_add_jalOff hb (by unfold LEAF_SET_SMALL; decide))
  have hcap := target.capacity_pos w4 hwCap hcCap
  have hsafe : StraightExecution.Safe ext regions CellSetSmall64.block entered := by
    have hl := acc.w4AnyCell_length target htp
    have hs := acc.w4AnyCell_sign target htp
    have hd := acc.w4AnyCell_digit target htp 0 hcap
    have hm16 : target.pointer w4 heap + signExtend12 (-16) = target.pointer w4 heap - 16 := by
      rw [show signExtend12 (-16 : BitVec 12) = BitVec.ofInt 64 (-16) by decide]; bv_decide
    have hm8 : target.pointer w4 heap + signExtend12 (-8) = target.pointer w4 heap - 8 := by
      rw [show signExtend12 (-8 : BitVec 12) = BitVec.ofInt 64 (-8) by decide]; bv_decide
    have hm0 : target.pointer w4 heap + signExtend12 0 = atOffset (target.pointer w4 heap) 0 := by
      simp [atOffset, signExtend12]
    have h0 : instructionMemoryAllowed regions ext entered (.base (.ADDI .x2 .x0 1)) = true ∧
        ordinaryStep entered (.base (.ADDI .x2 .x0 1)) = some (execInstrBr entered (.ADDI .x2 .x0 1)) :=
      ⟨by cases regions <;> rfl, rfl⟩
    let t1 := execInstrBr entered (.ADDI .x2 .x0 1)
    have h1 : instructionMemoryAllowed regions ext t1 (.base (.SD .x20 .x2 (-16))) = true ∧
        ordinaryStep t1 (.base (.SD .x20 .x2 (-16))) = some (execInstrBr t1 (.SD .x20 .x2 (-16))) := by
      have hp1 : t1.getReg .x20 = target.pointer w4 heap := hptr
      refine ⟨?_, ?_⟩
      · cases regions with
        | none => rfl
        | some r => change MemoryCopy.allows (some r) ext (t1.getReg .x20 + signExtend12 (-16)) true = true
                    rw [hp1, hm16]; exact hl.2.1
      · change (if accessValid (t1.getReg .x20 + signExtend12 (-16)) 8 then some _ else none) = _
        rw [hp1, hm16, hl.2.2]; rfl
    let t2 := execInstrBr t1 (.SD .x20 .x2 (-16))
    have h2 : instructionMemoryAllowed regions ext t2 (.base (.SD .x20 .x0 (-8))) = true ∧
        ordinaryStep t2 (.base (.SD .x20 .x0 (-8))) = some (execInstrBr t2 (.SD .x20 .x0 (-8))) := by
      have hp2 : t2.getReg .x20 = target.pointer w4 heap := hptr
      refine ⟨?_, ?_⟩
      · cases regions with
        | none => rfl
        | some r => change MemoryCopy.allows (some r) ext (t2.getReg .x20 + signExtend12 (-8)) true = true
                    rw [hp2, hm8]; exact hs.2.1
      · change (if accessValid (t2.getReg .x20 + signExtend12 (-8)) 8 then some _ else none) = _
        rw [hp2, hm8, hs.2.2]; rfl
    let t3 := execInstrBr t2 (.SD .x20 .x0 (-8))
    have h3 : instructionMemoryAllowed regions ext t3 (.base (.SD .x20 .x10 0)) = true ∧
        ordinaryStep t3 (.base (.SD .x20 .x10 0)) = some (execInstrBr t3 (.SD .x20 .x10 0)) := by
      have hp3 : t3.getReg .x20 = target.pointer w4 heap := hptr
      refine ⟨?_, ?_⟩
      · cases regions with
        | none => rfl
        | some r => change MemoryCopy.allows (some r) ext (t3.getReg .x20 + signExtend12 0) true = true
                    rw [hp3, hm0]; exact hd.2.1
      · change (if accessValid (t3.getReg .x20 + signExtend12 0) 8 then some _ else none) = _
        rw [hp3, hm0, hd.2.2]; rfl
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, trivial⟩
  let leaf := CellSetSmall64.state entered
  have hleaf_cps : ∀ fuel, execute ext (4 + fuel) entered regions =
      (execute ext fuel leaf regions).charge 4 :=
    fun fuel => CellSetSmall64.run_at ext LEAF_SET_SMALL (by unfold LEAF_SET_SMALL; decide)
      (w4_leaf_set_small_placed hp) entered henc_pc fuel regions hsafe
  have hleaf_pc : leaf.pc = pcAt (LEAF_SET_SMALL + 4) := by
    rw [CellSetSmall64.state_pc, henc_pc]; exact pc_add LEAF_SET_SMALL 4
  have hframe : ∀ addr,
      (∀ i < target.capacity w4, addr ≠ atOffset (target.pointer w4 heap) i) →
      addr ≠ target.pointer w4 heap - 16 → addr ≠ target.pointer w4 heap - 8 →
      leaf.getMem addr = entered.getMem addr := by
    intro addr hd hl hs
    have h0 := hd 0 hcap
    simp only [atOffset, Nat.mul_zero, BitVec.add_zero] at h0
    exact CellSetSmall64.state_frame entered addr
      (by rw [show entered.getReg .x20 = target.pointer w4 heap from hptr]; exact h0)
      (by rw [show entered.getReg .x20 = target.pointer w4 heap from hptr]; exact hs)
      (by rw [show entered.getReg .x20 = target.pointer w4 heap from hptr]; exact hl)
  have hreal_leaf := (realizes.of_mem_eq rfl).of_outside_w4AnyCell acc.space target htp
    (((s.getReg .x10).toNat : Int))
    (by have hv := CellSetSmall64.state_valid entered (target.capacity w4) hcap hsmall
        rwa [show entered.getReg .x20 = target.pointer w4 heap from hptr] at hv)
    (by have hv := CellSetSmall64.state_value entered
        rw [show entered.getReg .x20 = target.pointer w4 heap from hptr] at hv
        exact hv)
    hframe
  refine ⟨CallExecution.returnState leaf, ⟨?_, ?_, hreal_leaf.of_mem_eq rfl, ?_, ?_⟩, ?_⟩
  · exact CallExecution.call_at ext caller (LEAF_SET_SMALL + 4) (by omega)
      (by unfold LEAF_SET_SMALL; decide) off hcall (w4_leaf_set_small_return hp) s leaf hpc 4 4 regions
      hleaf_cps hleaf_pc
  · exact CallExecution.call_return_pc off s leaf caller hpc (CellSetSmall64.state_register entered .x1 (by decide))
  · exact CellControl64.call_frame off (controlFrame_of_outside_w4AnyCell acc.space target htp hframe)
  · intro r hr
    have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl <;> decide
    have hne2 : r ≠ .x2 := by rcases hr with rfl | rfl <;> decide
    exact CallExecution.call_preserved_register off s leaf r hne1 (CellSetSmall64.state_register entered r hne2)
  · exact (CallExecution.call_preserved_register off s leaf .x20 (by decide)
      (CellSetSmall64.state_register entered .x20 (by decide))).trans hptr

/-- 2. `LEAF_COPY` (`3052`) between ANY two distinct `W4AnyCell`s in `ext`. -/
theorem w4_call_copy {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hp : W4PatchedImage w4.bkzCfg ext)
    (hb : caller < 2 ^ 18)
    (hcall : (ext.code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_COPY))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap)
    (src dst : W4AnyCell) (hsp : src.placed w4) (hsl : W4IsLive live w3Live w4Live src)
    (hdp : dst.placed w4) (hne : dst ≠ src)
    (hsrc : s.getReg .x18 = src.pointer w4 heap) (hdst : s.getReg .x20 = dst.pointer w4 heap)
    (count : Nat) (hlen : Digit32Cell.usedLength s (src.pointer w4 heap) = count)
    (hfits : count ≤ dst.capacity w4) :
    ∃ t, W4CallResult w4 ext regions caller heap s t
      (addLiveW4Bkz live dst) (addLiveW4W3 w3Live dst) (addLiveW4 w4Live dst)
      (updateW4BkzCells cells dst (w4CellVal cells w3Cells w4Cells src))
      (updateW4W3Cells w3Cells dst (w4CellVal cells w3Cells w4Cells src))
      (updateW4Cells w4Cells dst (w4CellVal cells w3Cells w4Cells src))
      words w3Words w4Words (6 * count + 8) (6 * count + 8) ∧
      t.getReg .x20 = dst.pointer w4 heap := by
  let off := jalOff caller LEAF_COPY
  let entered := CallExecution.callState off s
  have hent : W4Realizes w4 entered heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words :=
    realizes.of_mem_eq rfl
  have henc_pc : entered.pc = Digit32SignedAdd.pcAt LEAF_COPY 0 := by
    simpa only [Digit32SignedAdd.pcAt, Nat.add_zero] using
      CallExecution.call_pc off s caller LEAF_COPY hpc (pcAt_add_jalOff hb (by unfold LEAF_COPY; decide))
  have hsv := (hent.cellValid_any src hsp hsl).1
  have hpos : 0 < count := by rw [← hlen]; exact hsv.positive
  have hsfits : count ≤ src.capacity w4 := by rw [← hlen]; exact hsv.fits
  have hcbound : count < 2 ^ 64 := by have := src.pointer_space w4 heap hsp acc.space; omega
  have hhead : Digit32CellCopy.HeaderAccess ext regions (src.pointer w4 heap) (dst.pointer w4 heap) := by
    intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact ⟨(acc.w4AnyCell_length src hsp).1, (acc.w4AnyCell_length dst hdp).2.1,
             (acc.w4AnyCell_length src hsp).2.2, (acc.w4AnyCell_length dst hdp).2.2⟩
    · exact ⟨(acc.w4AnyCell_sign src hsp).1, (acc.w4AnyCell_sign dst hdp).2.1,
             (acc.w4AnyCell_sign src hsp).2.2, (acc.w4AnyCell_sign dst hdp).2.2⟩
  have hacc : Digit32CellCopy.Access ext regions (src.pointer w4 heap) (dst.pointer w4 heap) count := by
    intro i hi
    have ar := acc.w4AnyCell_digit src hsp i (by omega)
    have dw := acc.w4AnyCell_digit dst hdp i (by omega)
    exact ⟨ar.1, dw.2.1, ar.2.2, dw.2.2⟩
  have hrun := Digit32CellCopy.run_cps ext regions LEAF_COPY (by unfold LEAF_COPY; decide)
    (w4_leaf_copy_placed hp) count hpos hcbound entered
    (by rw [show entered.getReg .x18 = src.pointer w4 heap from hsrc]; exact hlen) henc_pc
    (by rw [show entered.getReg .x18 = src.pointer w4 heap from hsrc,
            show entered.getReg .x20 = dst.pointer w4 heap from hdst]; exact hhead)
    (by rw [show entered.getReg .x18 = src.pointer w4 heap from hsrc,
            show entered.getReg .x20 = dst.pointer w4 heap from hdst]; exact hacc)
  let leaf := Digit32CellCopy.run count entered
  have hsep : Digit32CellCopy.CellAlias (entered.getReg .x20) (entered.getReg .x18) count := by
    rw [show entered.getReg .x20 = dst.pointer w4 heap from hdst,
        show entered.getReg .x18 = src.pointer w4 heap from hsrc]
    exact dst.cellAlias_of_ne w4 heap src hdp hsp hne acc.space count hfits hsfits
  have hroom := dst.room_space w4 heap hdp acc.space count hfits
  have hfr : ∀ addr, (∀ i < dst.capacity w4, addr ≠ atOffset (dst.pointer w4 heap) i) →
      addr ≠ dst.pointer w4 heap - 16 → addr ≠ dst.pointer w4 heap - 8 →
      leaf.getMem addr = entered.getMem addr := by
    intro addr hd hl hs
    apply Digit32CellCopy.run_frame count entered hsep addr
    · rw [show entered.getReg .x20 = dst.pointer w4 heap from hdst]; intro i hi; exact hd i (by omega)
    · rw [show entered.getReg .x20 = dst.pointer w4 heap from hdst]; exact hl
    · rw [show entered.getReg .x20 = dst.pointer w4 heap from hdst]; exact hs
  have hvalid : Digit32Cell.Valid leaf (dst.pointer w4 heap) (dst.capacity w4) := by
    have hv := Digit32CellCopy.run_valid count (src.capacity w4) (dst.capacity w4) entered
      (by rw [show entered.getReg .x18 = src.pointer w4 heap from hsrc]; exact hsv)
      (by rw [show entered.getReg .x18 = src.pointer w4 heap from hsrc]; exact hlen)
      hfits hsep (by rw [show entered.getReg .x20 = dst.pointer w4 heap from hdst]; exact hroom.1)
      (by rw [show entered.getReg .x20 = dst.pointer w4 heap from hdst]; exact hroom.2)
    rwa [show entered.getReg .x20 = dst.pointer w4 heap from hdst] at hv
  have hval : Digit32Cell.value leaf (dst.pointer w4 heap) = w4CellVal cells w3Cells w4Cells src := by
    have hv := Digit32CellCopy.run_value count entered
      (by rw [show entered.getReg .x18 = src.pointer w4 heap from hsrc]; exact hlen)
      hsep (by rw [show entered.getReg .x20 = dst.pointer w4 heap from hdst]; exact hroom.1)
      (by rw [show entered.getReg .x20 = dst.pointer w4 heap from hdst]; exact hroom.2)
    rw [show entered.getReg .x20 = dst.pointer w4 heap from hdst,
        show entered.getReg .x18 = src.pointer w4 heap from hsrc] at hv
    exact hv.trans (hent.cellValid_any src hsp hsl).2
  have hreal_leaf := hent.of_outside_w4AnyCell acc.space dst hdp _ hvalid hval hfr
  refine ⟨CallExecution.returnState leaf, ⟨?_, ?_, hreal_leaf.of_mem_eq rfl, ?_, ?_⟩, ?_⟩
  · intro fuel
    simpa [show 6 * count + 6 + 2 = 6 * count + 8 by omega] using
      CallExecution.call_at ext caller (LEAF_COPY + 12) (by omega)
        (by unfold LEAF_COPY; decide) off hcall (w4_leaf_copy_return hp) s leaf hpc
        (6 * count + 6) (6 * count + 6) regions hrun.1 hrun.2 fuel
  · exact CallExecution.call_return_pc off s leaf caller hpc (Digit32CellCopy.run_register count entered .x1 (by decide))
  · exact CellControl64.call_frame off (controlFrame_of_outside_w4AnyCell acc.space dst hdp hfr)
  · intro r hr
    have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl <;> decide
    exact CallExecution.call_preserved_register off s leaf r hne1
      (Digit32CellCopy.run_register count entered r (by rcases hr with rfl | rfl <;> decide))
  · exact (CallExecution.call_preserved_register off s leaf .x20 (by decide)
      (Digit32CellCopy.run_pointer count entered)).trans hdst

/-- 3. `LEAF_MUL` (`3065`) on ANY three `W4AnyCell`s (`dst ≠ a`, `dst ≠ b`) in `ext`. -/
theorem w4_call_mul {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hp : W4PatchedImage w4.bkzCfg ext)
    (hb : caller < 2 ^ 18)
    (hcall : (ext.code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_MUL))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap)
    (a b dst : W4AnyCell) (hap : a.placed w4) (hal : W4IsLive live w3Live w4Live a)
    (hbp : b.placed w4) (hbl : W4IsLive live w3Live w4Live b) (hdp : dst.placed w4)
    (hneA : dst ≠ a) (hneB : dst ≠ b)
    (ha : s.getReg .x18 = a.pointer w4 heap) (hb' : s.getReg .x19 = b.pointer w4 heap)
    (hd : s.getReg .x20 = dst.pointer w4 heap)
    (m n : Nat) (hm : Digit32Cell.usedLength s (a.pointer w4 heap) = m)
    (hn : Digit32Cell.usedLength s (b.pointer w4 heap) = n)
    (hfits : m + n ≤ dst.capacity w4) :
    ∃ t steps cycles, W4CallResult w4 ext regions caller heap s t
      (addLiveW4Bkz live dst) (addLiveW4W3 w3Live dst) (addLiveW4 w4Live dst)
      (updateW4BkzCells cells dst (w4CellVal cells w3Cells w4Cells a * w4CellVal cells w3Cells w4Cells b))
      (updateW4W3Cells w3Cells dst (w4CellVal cells w3Cells w4Cells a * w4CellVal cells w3Cells w4Cells b))
      (updateW4Cells w4Cells dst (w4CellVal cells w3Cells w4Cells a * w4CellVal cells w3Cells w4Cells b))
      words w3Words w4Words steps cycles ∧
      steps ≤ cycles ∧ cycles ≤ 14 * m * n + 21 * m + 11 * n + 18 := by
  let off := jalOff caller LEAF_MUL
  let entered := CallExecution.callState off s
  have hent : W4Realizes w4 entered heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words :=
    realizes.of_mem_eq rfl
  have henc_pc : entered.pc = pcAt LEAF_MUL :=
    CallExecution.call_pc off s caller LEAF_MUL hpc (pcAt_add_jalOff hb (by unfold LEAF_MUL; decide))
  have hav := (hent.cellValid_any a hap hal).1
  have hbv := (hent.cellValid_any b hbp hbl).1
  have hmp : 0 < m := by rw [← hm]; exact hav.positive
  have hnp : 0 < n := by rw [← hn]; exact hbv.positive
  have haf : m ≤ a.capacity w4 := by rw [← hm]; exact hav.fits
  have hbf : n ≤ b.capacity w4 := by rw [← hn]; exact hbv.fits
  have hmn : m + n < 2 ^ 64 := by have := dst.pointer_space w4 heap hdp acc.space; omega
  have ham : entered.getMem (entered.getReg .x18 - 16) = BitVec.ofNat 64 m := by
    rw [show entered.getReg .x18 = a.pointer w4 heap from ha]; exact CellArithmetic64.header_of_length entered _ m hm
  have hbn : entered.getMem (entered.getReg .x19 - 16) = BitVec.ofNat 64 n := by
    rw [show entered.getReg .x19 = b.pointer w4 heap from hb']; exact CellArithmetic64.header_of_length entered _ n hn
  have hrows : Digit32MultiplyRow.RowsAccess ext regions
      (a.pointer w4 heap) (b.pointer w4 heap) (dst.pointer w4 heap) m n := by
    intro i hi
    have ai := acc.w4AnyCell_digit a hap i (by omega)
    refine ⟨ai.1, ai.2.2, ?_, ?_⟩
    · intro j hj
      have bj := acc.w4AnyCell_digit b hbp j (by omega)
      have out := acc.w4AnyCell_digit dst hdp (i + j) (by omega)
      simpa only [atOffset, Digit32SignedAdd.Arithmetic.offset_add] using
        (show MemoryCopy.allows regions ext (atOffset (b.pointer w4 heap) j) false = true ∧
          MemoryCopy.allows regions ext (atOffset (dst.pointer w4 heap) (i + j)) false = true ∧
          MemoryCopy.allows regions ext (atOffset (dst.pointer w4 heap) (i + j)) true = true ∧
          accessValid (atOffset (b.pointer w4 heap) j) 8 = true ∧
          accessValid (atOffset (dst.pointer w4 heap) (i + j)) 8 = true from
          ⟨bj.1, out.1, out.2.1, bj.2.2, out.2.2⟩)
    · have out := acc.w4AnyCell_digit dst hdp (i + n) (by omega)
      simpa only [atOffset, Digit32SignedAdd.Arithmetic.offset_add] using out.2
  let leaf := Digit32FullMultiply.run m n entered
  have hleaf_cps : ∀ fuel, execute ext (Digit32FullMultiply.runSteps m n entered + fuel) entered regions =
      (execute ext fuel leaf regions).charge (Digit32FullMultiply.runCycles m n entered) :=
    fun fuel => Digit32FullMultiply.run_at ext LEAF_MUL (by unfold LEAF_MUL; decide)
      (w4_leaf_mul_placed hp) m n hmp hnp hmn entered ham hbn henc_pc fuel regions
      (by rw [show entered.getReg .x18 = a.pointer w4 heap from ha]
          exact ⟨(acc.w4AnyCell_length a hap).1, (acc.w4AnyCell_length a hap).2.2,
                 (acc.w4AnyCell_sign a hap).1, (acc.w4AnyCell_sign a hap).2.2⟩)
      (by rw [show entered.getReg .x19 = b.pointer w4 heap from hb']
          exact ⟨(acc.w4AnyCell_length b hbp).1, (acc.w4AnyCell_length b hbp).2.2,
                 (acc.w4AnyCell_sign b hbp).1, (acc.w4AnyCell_sign b hbp).2.2⟩)
      (by rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact acc.w4AnyCell_write dst hdp _ hfits)
      (by rw [show entered.getReg .x18 = a.pointer w4 heap from ha,
              show entered.getReg .x19 = b.pointer w4 heap from hb',
              show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact hrows)
      (by rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact acc.w4AnyCell_read dst hdp _ hfits)
      (by rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact (acc.w4AnyCell_length dst hdp).2.1)
      (by rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact (acc.w4AnyCell_sign dst hdp).2.1)
      (by rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact (acc.w4AnyCell_length dst hdp).2.2)
      (by rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact (acc.w4AnyCell_sign dst hdp).2.2)
  have hleaf_pc : leaf.pc = pcAt (LEAF_MUL + 53) :=
    Digit32FullMultiply.run_pc m n hmp hnp hmn entered ham hbn LEAF_MUL henc_pc
  have hroom : 16 ≤ (dst.pointer w4 heap).toNat ∧ (dst.pointer w4 heap).toNat + 8 * (m + n) ≤ 2 ^ 64 :=
    dst.room_space w4 heap hdp acc.space (m + n) hfits
  have hapA : Digit32MultiplyRow.Apart (entered.getReg .x20) (m + n) (entered.getReg .x18) m := by
    rw [show entered.getReg .x20 = dst.pointer w4 heap from hd,
        show entered.getReg .x18 = a.pointer w4 heap from ha]
    exact dst.digits_apart w4 heap a hdp hap hneA acc.space (m + n) m hfits haf
  have hapB : Digit32MultiplyRow.Apart (entered.getReg .x20) (m + n) (entered.getReg .x19) n := by
    rw [show entered.getReg .x20 = dst.pointer w4 heap from hd,
        show entered.getReg .x19 = b.pointer w4 heap from hb']
    exact dst.digits_apart w4 heap b hdp hbp hneB acc.space (m + n) n hfits hbf
  have hdigA : Digit32.Digits (entered.readWords (entered.getReg .x18) m) := by
    rw [show entered.getReg .x18 = a.pointer w4 heap from ha, ← hm]; exact hav.digits
  have hdigB : Digit32.Digits (entered.readWords (entered.getReg .x19) n) := by
    rw [show entered.getReg .x19 = b.pointer w4 heap from hb', ← hn]; exact hbv.digits
  have hvalid_leaf : Digit32Cell.Valid leaf (dst.pointer w4 heap) (dst.capacity w4) := by
    have hv := Digit32FullMultiply.run_valid m n (dst.capacity w4) hmp hnp hmn hfits entered ham hbn
      (by rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact hroom.1)
      (by rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact hroom.2)
      hapA hapB hdigA hdigB
    rwa [show entered.getReg .x20 = dst.pointer w4 heap from hd] at hv
  have hval_leaf : Digit32Cell.value leaf (dst.pointer w4 heap) =
      w4CellVal cells w3Cells w4Cells a * w4CellVal cells w3Cells w4Cells b := by
    have hv := Digit32FullMultiply.run_value m n hmp hnp hmn entered ham hbn
      (by rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact hroom.1)
      (by rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact hroom.2)
      hapA hapB hdigA hdigB
    rw [show entered.getReg .x20 = dst.pointer w4 heap from hd,
        show entered.getReg .x18 = a.pointer w4 heap from ha,
        show entered.getReg .x19 = b.pointer w4 heap from hb'] at hv
    rw [hv, (hent.cellValid_any a hap hal).2, (hent.cellValid_any b hbp hbl).2]
  have hframe : ∀ addr,
      (∀ i < dst.capacity w4, addr ≠ atOffset (dst.pointer w4 heap) i) →
      addr ≠ dst.pointer w4 heap - 16 → addr ≠ dst.pointer w4 heap - 8 →
      leaf.getMem addr = entered.getMem addr := by
    intro addr hout hl hs
    apply Digit32FullMultiply.run_frame m n (by omega) entered ham hbn
      (by rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact hroom.2) hapB addr
    · rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; intro i hi; exact hout i (by omega)
    · rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact hl
    · rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact hs
  have hreal_leaf := hent.of_outside_w4AnyCell acc.space dst hdp _ hvalid_leaf hval_leaf hframe
  refine ⟨CallExecution.returnState leaf,
    Digit32FullMultiply.runSteps m n entered + 2,
    Digit32FullMultiply.runCycles m n entered + 2,
    ⟨?_, ?_, hreal_leaf.of_mem_eq rfl, ?_, ?_⟩, ?_, ?_⟩
  · exact CallExecution.call_at ext caller (LEAF_MUL + 53) (by omega)
      (by unfold LEAF_MUL; decide) off hcall (w4_leaf_mul_return hp) s leaf hpc _ _ regions hleaf_cps hleaf_pc
  · exact CallExecution.call_return_pc off s leaf caller hpc
      (Digit32FullMultiply.run_register m n entered .x1 (Or.inl rfl))
  · exact CellControl64.call_frame off (controlFrame_of_outside_w4AnyCell acc.space dst hdp hframe)
  · intro r hr
    have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl <;> decide
    exact CallExecution.call_preserved_register off s leaf r hne1
      (Digit32FullMultiply.run_register m n entered r (Or.inr hr))
  · have := Digit32FullMultiply.steps_le_cycles m n entered; omega
  · have := Digit32FullMultiply.cycles_bound m n (by omega) entered; omega

/-- 4. `LEAF_ADD` (`3119`, `subtract = false` or `true` via `x21`) on ANY three `W4AnyCell`s in `ext`. -/
theorem w4_call_add_sub {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hp : W4PatchedImage w4.bkzCfg ext) (subtract : Bool)
    (hb : caller < 2 ^ 18)
    (hcall : (ext.code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller (if subtract then LEAF_SUB else LEAF_ADD)))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap)
    (a b dst : W4AnyCell) (hap : a.placed w4) (hal : W4IsLive live w3Live w4Live a)
    (hbp : b.placed w4) (hbl : W4IsLive live w3Live w4Live b) (hdp : dst.placed w4)
    (hneA : dst ≠ a) (hneB : dst ≠ b)
    (ha : s.getReg .x18 = a.pointer w4 heap) (hb' : s.getReg .x19 = b.pointer w4 heap)
    (hd : s.getReg .x20 = dst.pointer w4 heap)
    (m n : Nat) (hm : Digit32Cell.usedLength s (a.pointer w4 heap) = m)
    (hn : Digit32Cell.usedLength s (b.pointer w4 heap) = n)
    (hfits : max m n + 1 ≤ dst.capacity w4) :
    ∃ t cycles, W4CallResult w4 ext regions caller heap s t
      (addLiveW4Bkz live dst) (addLiveW4W3 w3Live dst) (addLiveW4 w4Live dst)
      (updateW4BkzCells cells dst
        (if subtract then w4CellVal cells w3Cells w4Cells a - w4CellVal cells w3Cells w4Cells b
         else w4CellVal cells w3Cells w4Cells a + w4CellVal cells w3Cells w4Cells b))
      (updateW4W3Cells w3Cells dst
        (if subtract then w4CellVal cells w3Cells w4Cells a - w4CellVal cells w3Cells w4Cells b
         else w4CellVal cells w3Cells w4Cells a + w4CellVal cells w3Cells w4Cells b))
      (updateW4Cells w4Cells dst
        (if subtract then w4CellVal cells w3Cells w4Cells a - w4CellVal cells w3Cells w4Cells b
         else w4CellVal cells w3Cells w4Cells a + w4CellVal cells w3Cells w4Cells b))
      words w3Words w4Words cycles cycles ∧
      cycles ≤ 34 * max m n + 96 := by
  let tgt := if subtract then LEAF_SUB else LEAF_ADD
  have htgt : tgt = LEAF_ADD + Digit32SignedAdd.Dispatch.entryIndex subtract := by
    cases subtract <;> rfl
  let off := jalOff caller tgt
  let entered := CallExecution.callState off s
  have hent : W4Realizes w4 entered heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words :=
    realizes.of_mem_eq rfl
  have henc_pc : entered.pc = Digit32SignedAdd.pcAt LEAF_ADD (Digit32SignedAdd.Dispatch.entryIndex subtract) := by
    have htgt_lt : tgt < 2 ^ 18 := by
      change (if subtract then LEAF_SUB else LEAF_ADD) < 2 ^ 18
      unfold LEAF_ADD LEAF_SUB; cases subtract <;> decide
    have hpc_tgt := CallExecution.call_pc off s caller tgt hpc (pcAt_add_jalOff hb htgt_lt)
    rw [htgt] at hpc_tgt; exact hpc_tgt
  have hav := (hent.cellValid_any a hap hal).1
  have hbv := (hent.cellValid_any b hbp hbl).1
  have hmp : 0 < m := by rw [← hm]; exact hav.positive
  have hnp : 0 < n := by rw [← hn]; exact hbv.positive
  have haf : m ≤ a.capacity w4 := by rw [← hm]; exact hav.fits
  have hbf : n ≤ b.capacity w4 := by rw [← hn]; exact hbv.fits
  have hga : 16 ≤ (a.pointer w4 heap).toNat ∧ (a.pointer w4 heap).toNat + 8 * m ≤ 2 ^ 64 :=
    a.room_space w4 heap hap acc.space m haf
  have hgb : 16 ≤ (b.pointer w4 heap).toNat ∧ (b.pointer w4 heap).toNat + 8 * n ≤ 2 ^ 64 :=
    b.room_space w4 heap hbp acc.space n hbf
  have hgd := dst.room_space w4 heap hdp acc.space (max m n + 1) hfits
  have hinput : Digit32SignedAdd.Dispatch.Input ext regions LEAF_ADD subtract entered m n
      (Digit32Cell.sign entered (a.pointer w4 heap)) (Digit32Cell.sign entered (b.pointer w4 heap)) := by
    refine ⟨henc_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hmp
    · exact hnp
    · rw [show entered.getReg .x18 = a.pointer w4 heap from ha]; exact CellArithmetic64.header_of_length entered _ m hm
    · rw [show entered.getReg .x19 = b.pointer w4 heap from hb']; exact CellArithmetic64.header_of_length entered _ n hn
    · rw [show entered.getReg .x18 = a.pointer w4 heap from ha]; exact CellInputs64.sign_word entered _ _ hav
    · rw [show entered.getReg .x19 = b.pointer w4 heap from hb']; exact CellInputs64.sign_word entered _ _ hbv
    · rw [show entered.getReg .x18 = a.pointer w4 heap from ha]; exact hga.1
    · rw [show entered.getReg .x19 = b.pointer w4 heap from hb']; exact hgb.1
    · rw [show entered.getReg .x18 = a.pointer w4 heap from ha]; exact hga.2
    · rw [show entered.getReg .x19 = b.pointer w4 heap from hb']; exact hgb.2
    · rw [show entered.getReg .x18 = a.pointer w4 heap from ha]; exact acc.w4AnyCell_read a hap m haf
    · rw [show entered.getReg .x19 = b.pointer w4 heap from hb']; exact acc.w4AnyCell_read b hbp n hbf
    · rw [show entered.getReg .x18 = a.pointer w4 heap from ha]; exact acc.w4AnyCell_headers a hap
    · rw [show entered.getReg .x19 = b.pointer w4 heap from hb']; exact acc.w4AnyCell_headers b hbp
    · rw [show entered.getReg .x18 = a.pointer w4 heap from ha, ← hm]; exact hav.digits
    · rw [show entered.getReg .x19 = b.pointer w4 heap from hb', ← hn]; exact hbv.digits
    · rw [show entered.getReg .x18 = a.pointer w4 heap from ha, ← hm]; exact hav.canonical
    · rw [show entered.getReg .x19 = b.pointer w4 heap from hb', ← hn]; exact hbv.canonical
  have houtput : Digit32SignedAdd.Dispatch.OutputInput ext regions entered m n (dst.capacity w4) := by
    refine ⟨hfits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := dst.pointer_space w4 heap hdp acc.space; omega
    · rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact hgd.1
    · rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact hgd.2
    · rw [show entered.getReg .x20 = dst.pointer w4 heap from hd, show entered.getReg .x18 = a.pointer w4 heap from ha]
      exact dst.add_apart w4 heap a hdp hap hneA acc.space _ _ hfits haf
    · rw [show entered.getReg .x20 = dst.pointer w4 heap from hd, show entered.getReg .x19 = b.pointer w4 heap from hb']
      exact dst.add_apart w4 heap b hdp hbp hneB acc.space _ _ hfits hbf
    · rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact acc.w4AnyCell_write dst hdp _ hfits
    · rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact acc.w4AnyCell_read dst hdp _ hfits
    · rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact (acc.w4AnyCell_length dst hdp).2.1
    · rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact (acc.w4AnyCell_sign dst hdp).2.1
    · rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact (acc.w4AnyCell_length dst hdp).2.2
    · rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact (acc.w4AnyCell_sign dst hdp).2.2
  obtain ⟨leaf, leafCycles, hcomp⟩ := Digit32SignedAdd.callable ext regions LEAF_ADD subtract
    (by unfold LEAF_ADD; decide) (w4_leaf_add_placed hp) entered m n (dst.capacity w4) _ _ hinput houtput
  have hval_leaf : Digit32Cell.value leaf (dst.pointer w4 heap) =
      if subtract then w4CellVal cells w3Cells w4Cells a - w4CellVal cells w3Cells w4Cells b
      else w4CellVal cells w3Cells w4Cells a + w4CellVal cells w3Cells w4Cells b := by
    have hv := hcomp.value
    rw [show entered.getReg .x20 = dst.pointer w4 heap from hd] at hv
    unfold Digit32SignedAdd.Dispatch.expected at hv
    rw [show entered.getReg .x18 = a.pointer w4 heap from ha,
        show entered.getReg .x19 = b.pointer w4 heap from hb',
        (hent.cellValid_any a hap hal).2, (hent.cellValid_any b hbp hbl).2] at hv
    exact hv
  have hvalid_leaf : Digit32Cell.Valid leaf (dst.pointer w4 heap) (dst.capacity w4) := by
    have hv := hcomp.valid
    rwa [show entered.getReg .x20 = dst.pointer w4 heap from hd] at hv
  have hframe : ∀ addr,
      (∀ i < dst.capacity w4, addr ≠ atOffset (dst.pointer w4 heap) i) →
      addr ≠ dst.pointer w4 heap - 16 → addr ≠ dst.pointer w4 heap - 8 →
      leaf.getMem addr = entered.getMem addr := by
    intro addr hout hl hs
    apply hcomp.frame addr
    · rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; intro i hi; exact hout i (by omega)
    · rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact hl
    · rw [show entered.getReg .x20 = dst.pointer w4 heap from hd]; exact hs
  have hreal_leaf := hent.of_outside_w4AnyCell acc.space dst hdp _ hvalid_leaf hval_leaf hframe
  refine ⟨CallExecution.returnState leaf, leafCycles + 2, ⟨?_, ?_, hreal_leaf.of_mem_eq rfl, ?_, ?_⟩, ?_⟩
  · exact CallExecution.call_at ext caller (LEAF_ADD + 121) (by omega)
      (by unfold LEAF_ADD; decide) off hcall (w4_leaf_add_return hp) s leaf hpc leafCycles leafCycles regions
      hcomp.execution hcomp.pc
  · exact CallExecution.call_return_pc off s leaf caller hpc (hcomp.reserved .x1 (Or.inl rfl))
  · exact CellControl64.call_frame off (controlFrame_of_outside_w4AnyCell acc.space dst hdp hframe)
  · intro r hr
    have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl <;> decide
    exact CallExecution.call_preserved_register off s leaf r hne1 (hcomp.reserved r (Or.inr hr))
  · have := hcomp.cycleBound; omega

/-- 5. `LEAF_FLOOR` (`3241`) on base cells `a b dst : Cell` in `ext`, preserving `W4Realizes`. -/
theorem w4_call_floor_base {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hp : W4PatchedImage w4.bkzCfg ext)
    (hb : caller < 2 ^ 18)
    (hcall : (ext.code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_FLOOR))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap)
    (a b dst : Cell) (hap : a.placed) (hbp : b.placed) (hdp : dst.placed)
    (hneA : dst ≠ a) (hneB : dst ≠ b)
    (ha : s.getReg .x18 = a.pointer heap) (hb' : s.getReg .x19 = b.pointer heap)
    (hd : s.getReg .x20 = dst.pointer heap) (hwk : s.getReg .x17 = BitVec.ofNat 64 (heap + 512))
    (n m : Nat) (hn : Digit32Cell.usedLength s (a.pointer heap) = n)
    (hm : Digit32Cell.usedLength s (b.pointer heap) = m)
    (hfits : n ≤ dst.kind.capacity) (hpos : 0 < cells (.base b)) :
    ∃ t steps cycles, W4CallResult w4 ext regions caller heap s t live w3Live w4Live
      (updateMap cells (.base dst) ((cells (.base a)).fdiv (cells (.base b)))) w3Cells w4Cells
      words w3Words w4Words steps cycles ∧
      steps ≤ Digit32Floor.budget n m + 2 ∧ cycles ≤ Digit32Floor.budget n m + 2 := by
  let off := jalOff caller LEAF_FLOOR
  let entered := CallExecution.callState off s
  have hent : W4Realizes w4 entered heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words :=
    realizes.of_mem_eq rfl
  have hle_w3 := w3TotalScratchBytes_le_w4Total w4
  have htot := totalScratchBytes_le_w3Total w4.bkzCfg
  have hsc := scratchBytes_le_total w4.bkzCfg
  have hbs : heap + scratchBytes ≤ 2 ^ 64 := by have := acc.space; omega
  have hsp_bkz : heap + totalScratchBytes w4.bkzCfg ≤ 2 ^ 64 := by have := acc.space; omega
  have hsp_w3 : heap + w3TotalScratchBytes w4.bkzCfg ≤ 2 ^ 64 := by have := acc.space; omega
  have henc_pc : entered.pc = Digit32FloorEntry.pcAt LEAF_FLOOR 0 := by
    simpa only [Digit32FloorEntry.pcAt, Nat.add_zero] using
      CallExecution.call_pc off s caller LEAF_FLOOR hpc (pcAt_add_jalOff hb (by unfold LEAF_FLOOR; decide))
  have hinput := CellInputs64.floor_input (CellControl64.call_realizes off realizes.w3.bkz.toBase) hbs acc.toW3.toBkz.toBase
    hap hbp hdp hneA hneB ha hb' hd hwk n m hn hm hfits hpos henc_pc
  obtain ⟨leaf, leafSteps, leafCycles, hcomp⟩ :=
    Digit32Floor.complete_at hinput (by unfold LEAF_FLOOR; decide) (w4_leaf_floor_placed hp)
  have hbase_res := CellCall64.floor ext regions caller LEAF_FLOOR heap (by omega)
    (by unfold LEAF_FLOOR; decide) off hcall (w4_leaf_floor_return hp) s leaf hpc
    (fun c => cells (.base c)) realizes.w3.bkz.toBase hbs a b dst hap hbp hdp ha hb' hd n m
    leafSteps leafCycles (Digit32Cell.sign entered (a.pointer heap)) hfits hpos hinput hcomp
  have hframe_out : ∀ addr,
      (addr.toNat < heap + 512 ∨ heap + 512 + Digit32FloorGeometry.bytes ≤ addr.toNat) →
      addr ≠ dst.pointer heap - 16 → addr ≠ dst.pointer heap - 8 →
      (∀ j < n, addr ≠ atOffset (dst.pointer heap) j) →
      leaf.getMem addr = entered.getMem addr := by
    intro addr hout hl hs hd'
    exact hcomp.frame addr hout
      (by rw [show entered.getReg .x20 = dst.pointer heap from hd]; exact hl)
      (by rw [show entered.getReg .x20 = dst.pointer heap from hd]; exact hs)
      (by rw [show entered.getReg .x20 = dst.pointer heap from hd]; exact hd')
  have hreal_ret : W4Realizes w4 (CallExecution.returnState leaf) heap live w3Live w4Live
      (updateMap cells (.base dst) ((cells (.base a)).fdiv (cells (.base b)))) w3Cells w4Cells
      words w3Words w4Words := by
    refine ⟨⟨⟨fun ac hac hl => ?_, fun bw hbw => ?_⟩, fun c hcp hl => ?_, fun w hwp => ?_⟩,
      fun c hcp hl => ?_, fun w hwp => ?_⟩
    · cases ac with
      | base c =>
        have hr := hbase_res.realizes c hac
        by_cases hc : c = dst
        · subst hc
          simpa only [updateMap, ↓reduceIte, CellHeap64.assign, AnyCell.pointer, AnyCell.capacity,
            CellHeap64.value] using hr
        · have hne : AnyCell.base c ≠ AnyCell.base dst := fun h => hc (AnyCell.base.inj h)
          simpa only [updateMap, hne, ↓reduceIte, CellHeap64.assign, hc, AnyCell.pointer, AnyCell.capacity,
            CellHeap64.value] using hr
      | bkz c =>
        have hprior := hent.w3.bkz.cellValid (.bkz c) hac hl
        have hpres := cell_frame_preserves_live (t := CallExecution.returnState leaf) hprior.1 (fun i hi => by
          apply hframe_out
          · right
            dsimp only [AnyCell.wordAddress]
            rw [c.word_nat w4.bkzCfg heap hac hsp_bkz i hi]
            have hcb := c.bounds w4.bkzCfg hac
            unfold Digit32FloorGeometry.bytes scratchBytes at *; omega
          · rw [← CellHeap64.length_address]
            exact (AnyCell.bkz c).words_apart w4.bkzCfg heap (.base dst) hac hdp (by intro h; cases h) hsp_bkz i 0 hi (by dsimp only [AnyCell.capacity]; omega)
          · rw [← CellHeap64.sign_address]
            exact (AnyCell.bkz c).words_apart w4.bkzCfg heap (.base dst) hac hdp (by intro h; cases h) hsp_bkz i 1 hi (by dsimp only [AnyCell.capacity]; omega)
          · intro j hj; rw [dst.word_digit]
            exact (AnyCell.bkz c).words_apart w4.bkzCfg heap (.base dst) hac hdp (by intro h; cases h) hsp_bkz i (j + 2) hi
              (by dsimp only [AnyCell.capacity]; omega))
        have hne : AnyCell.bkz c ≠ AnyCell.base dst := by intro h; cases h
        simp only [updateMap, hne, ↓reduceIte]
        exact ⟨hpres.1, hpres.2.trans hprior.2⟩
    · have hf : (CallExecution.returnState leaf).getMem (bw.address w4.bkzCfg heap) = entered.getMem (bw.address w4.bkzCfg heap) := by
        apply hframe_out
        · right
          rw [bw.address_nat w4.bkzCfg heap hbw hsp_bkz]
          have hwb := bw.bounds w4.bkzCfg hbw
          unfold Digit32FloorGeometry.bytes scratchBytes at *; omega
        · rw [← CellHeap64.length_address]
          exact ((AnyCell.base dst).word_ne_bkzWord w4.bkzCfg heap bw hdp hbw hsp_bkz 0 (by dsimp only [AnyCell.capacity]; omega)).symm
        · rw [← CellHeap64.sign_address]
          exact ((AnyCell.base dst).word_ne_bkzWord w4.bkzCfg heap bw hdp hbw hsp_bkz 1 (by dsimp only [AnyCell.capacity]; omega)).symm
        · intro j hj; rw [dst.word_digit]
          exact ((AnyCell.base dst).word_ne_bkzWord w4.bkzCfg heap bw hdp hbw hsp_bkz (j + 2) (by dsimp only [AnyCell.capacity]; omega)).symm
      exact hf.trans (hent.w3.bkz.wordVal bw hbw)
    · have hprior := hent.w3.w3CellValid c hcp hl
      have hpres := w3Cell_frame_preserves (t := CallExecution.returnState leaf) hprior.1 (fun i hi => by
        apply hframe_out
        · right
          rw [c.word_nat w4.bkzCfg heap hcp hsp_w3 i hi]
          have hcb := c.bounds w4.bkzCfg hcp
          unfold Digit32FloorGeometry.bytes scratchBytes at *; omega
        · rw [← CellHeap64.length_address]
          exact (W3AnyCell.w3 c).words_apart w4.bkzCfg heap (.bkz (.base dst)) hcp hdp (by intro h; cases h) hsp_w3 i 0 hi (by dsimp only [W3AnyCell.capacity, AnyCell.capacity]; omega)
        · rw [← CellHeap64.sign_address]
          exact (W3AnyCell.w3 c).words_apart w4.bkzCfg heap (.bkz (.base dst)) hcp hdp (by intro h; cases h) hsp_w3 i 1 hi (by dsimp only [W3AnyCell.capacity, AnyCell.capacity]; omega)
        · intro j hj; rw [dst.word_digit]
          exact (W3AnyCell.w3 c).words_apart w4.bkzCfg heap (.bkz (.base dst)) hcp hdp (by intro h; cases h) hsp_w3 i (j + 2) hi
            (by dsimp only [W3AnyCell.capacity, AnyCell.capacity]; omega))
      exact ⟨hpres.1, hpres.2.trans hprior.2⟩
    · have hf : (CallExecution.returnState leaf).getMem (w.address w4.bkzCfg heap) = entered.getMem (w.address w4.bkzCfg heap) := by
        apply hframe_out
        · right
          rw [w.address_nat w4.bkzCfg heap hwp hsp_w3]
          have hwb := w.bounds w4.bkzCfg hwp
          unfold Digit32FloorGeometry.bytes scratchBytes at *; omega
        · rw [← CellHeap64.length_address]
          exact w3Word_ne_anyCell w4.bkzCfg heap w (.base dst) hwp hdp hsp_w3 0 (by dsimp only [AnyCell.capacity]; omega)
        · rw [← CellHeap64.sign_address]
          exact w3Word_ne_anyCell w4.bkzCfg heap w (.base dst) hwp hdp hsp_w3 1 (by dsimp only [AnyCell.capacity]; omega)
        · intro j hj; rw [dst.word_digit]
          exact w3Word_ne_anyCell w4.bkzCfg heap w (.base dst) hwp hdp hsp_w3 (j + 2) (by dsimp only [AnyCell.capacity]; omega)
      exact hf.trans (hent.w3.w3WordVal w hwp)
    · have hprior := hent.w4CellValid c hcp hl
      have hpres := w4Cell_frame_pres (t := CallExecution.returnState leaf) hprior.1 (fun i hi => by
        apply hframe_out
        · right
          rw [c.word_nat w4 heap hcp acc.space i hi]
          have hcb := c.bounds w4 hcp
          unfold Digit32FloorGeometry.bytes scratchBytes at *; omega
        · rw [← CellHeap64.length_address]
          exact (W4AnyCell.w4 c).words_apart w4 heap (.w3 (.bkz (.base dst))) hcp hdp (by intro h; cases h) acc.space i 0 hi (by dsimp only [W4AnyCell.capacity, W3AnyCell.capacity, AnyCell.capacity]; omega)
        · rw [← CellHeap64.sign_address]
          exact (W4AnyCell.w4 c).words_apart w4 heap (.w3 (.bkz (.base dst))) hcp hdp (by intro h; cases h) acc.space i 1 hi (by dsimp only [W4AnyCell.capacity, W3AnyCell.capacity, AnyCell.capacity]; omega)
        · intro j hj; rw [dst.word_digit]
          exact (W4AnyCell.w4 c).words_apart w4 heap (.w3 (.bkz (.base dst))) hcp hdp (by intro h; cases h) acc.space i (j + 2) hi
            (by dsimp only [W4AnyCell.capacity, W3AnyCell.capacity, AnyCell.capacity]; omega))
      exact ⟨hpres.1, hpres.2.trans hprior.2⟩
    · have hf : (CallExecution.returnState leaf).getMem (w.address w4 heap) = entered.getMem (w.address w4 heap) := by
        apply hframe_out
        · right
          rw [w.address_nat w4 heap hwp acc.space]
          have hwb := w.bounds w4 hwp
          unfold Digit32FloorGeometry.bytes scratchBytes at *; omega
        · rw [← CellHeap64.length_address]
          exact ((W4AnyCell.ofBase dst).word_ne_w4Word w4 heap w hdp hwp acc.space 0 (by dsimp only [W4AnyCell.ofBase, W4AnyCell.capacity, W3AnyCell.capacity, AnyCell.capacity]; omega)).symm
        · rw [← CellHeap64.sign_address]
          exact ((W4AnyCell.ofBase dst).word_ne_w4Word w4 heap w hdp hwp acc.space 1 (by dsimp only [W4AnyCell.ofBase, W4AnyCell.capacity, W3AnyCell.capacity, AnyCell.capacity]; omega)).symm
        · intro j hj; rw [dst.word_digit]
          exact ((W4AnyCell.ofBase dst).word_ne_w4Word w4 heap w hdp hwp acc.space (j + 2) (by dsimp only [W4AnyCell.ofBase, W4AnyCell.capacity, W3AnyCell.capacity, AnyCell.capacity]; omega)).symm
      exact hf.trans (hent.w4WordVal w hwp)
  refine ⟨CallExecution.returnState leaf, leafSteps + 2, leafCycles + 2,
    ⟨hbase_res.execution, hbase_res.pc, hreal_ret, hbase_res.controls, ?_⟩,
    Nat.add_le_add_right hcomp.steps_bound 2, Nat.add_le_add_right hcomp.cycles_bound 2⟩
  intro r hr
  have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl <;> decide
  exact CallExecution.call_preserved_register off s leaf r hne1
    (hcomp.registers r (by rcases hr with rfl | rfl <;> simp))

/-! ## Section 5: `W4Word` & `W3Word` Single-Instruction Load / Store -/

theorem w4_load_word {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {idx heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hb : idx < 2 ^ 40) (rd baseReg : Reg) (hrd : rd ≠ .x0)
    (hcode : (ext.code[idx]?).bind decodeInstruction = some (.base (.LD rd baseReg 0)))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap)
    (w : W4Word) (hwp : w.placed w4) (hptr : s.getReg baseReg = w.address w4 heap) :
    let t := execInstrBr s (.LD rd baseReg 0)
    Cps ext regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    t.mem = s.mem ∧
    t.getReg rd = w4Words w ∧
    (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have haddr : s.getReg baseReg + signExtend12 (0 : BitVec 12) = w.address w4 heap := by
    rw [hptr]; simp [signExtend12]
  have hcps := load_step_at (whole := ext) (regions := regions) hb rd baseReg 0
    hcode s hpc (by rw [haddr]; exact acc.w4Word w hwp)
  refine ⟨hcps, ?_, by simp [execInstrBr], ?_, ?_⟩
  · change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1
  · have hget : (execInstrBr s (.LD rd baseReg 0)).getReg rd = s.getMem (s.getReg baseReg + signExtend12 0) := by
      cases rd with
      | x0 => exact absurd rfl hrd
      | _ => simp [execInstrBr, MachineState.getReg, MachineState.setPC, MachineState.setReg]
    rw [hget, haddr]; exact realizes.w4WordVal w hwp
  · intro r hne
    simp only [execInstrBr, MachineState.getReg, MachineState.setPC, MachineState.setReg]
    cases r with
    | x0 => rfl
    | _ => simp [hne]

theorem w4_store_word {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {idx heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hb : idx < 2 ^ 40) (baseReg rs : Reg)
    (hcode : (ext.code[idx]?).bind decodeInstruction = some (.base (.SD baseReg rs 0)))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap)
    (w : W4Word) (hwp : w.placed w4) (hptr : s.getReg baseReg = w.address w4 heap) :
    let t := execInstrBr s (.SD baseReg rs 0)
    Cps ext regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words w3Words
      (fun x => if x = w then s.getReg rs else w4Words x) ∧
    ControlFrame s t heap ∧
    (∀ r, t.getReg r = s.getReg r) := by
  have haddr : s.getReg baseReg + signExtend12 (0 : BitVec 12) = w.address w4 heap := by
    rw [hptr]; simp [signExtend12]
  have hcps := store_step_at (whole := ext) (regions := regions) hb baseReg rs 0
    hcode s hpc (by rw [haddr]; exact acc.w4Word w hwp)
  have hframe : ∀ addr, addr ≠ w.address w4 heap →
      (execInstrBr s (.SD baseReg rs 0)).getMem addr = s.getMem addr := by
    intro addr hne
    simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, haddr]
    simp [hne]
  have hval : (execInstrBr s (.SD baseReg rs 0)).getMem (w.address w4 heap) = s.getReg rs := by
    simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, haddr,
      beq_self_eq_true, ↓reduceIte]
  refine ⟨hcps, ?_, realizes.of_outside_w4Word acc.space w hwp (s.getReg rs) hval hframe,
    controlFrame_of_outside_w4Word acc.space w hwp hframe, fun _ => rfl⟩
  change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1

theorem w4_load_w3Word {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {idx heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hb : idx < 2 ^ 40) (rd baseReg : Reg) (hrd : rd ≠ .x0)
    (hcode : (ext.code[idx]?).bind decodeInstruction = some (.base (.LD rd baseReg 0)))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap)
    (w : W3Word) (hwp : w.placed w4.bkzCfg) (hptr : s.getReg baseReg = w.address w4.bkzCfg heap) :
    let t := execInstrBr s (.LD rd baseReg 0)
    Cps ext regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    t.mem = s.mem ∧
    t.getReg rd = w3Words w ∧
    (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have haddr : s.getReg baseReg + signExtend12 (0 : BitVec 12) = w.address w4.bkzCfg heap := by
    rw [hptr]; simp [signExtend12]
  have hcps := load_step_at (whole := ext) (regions := regions) hb rd baseReg 0
    hcode s hpc (by rw [haddr]; exact acc.toW3.w3Word w hwp)
  refine ⟨hcps, ?_, by simp [execInstrBr], ?_, ?_⟩
  · change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1
  · have hget : (execInstrBr s (.LD rd baseReg 0)).getReg rd = s.getMem (s.getReg baseReg + signExtend12 0) := by
      cases rd with
      | x0 => exact absurd rfl hrd
      | _ => simp [execInstrBr, MachineState.getReg, MachineState.setPC, MachineState.setReg]
    rw [hget, haddr]; exact realizes.w3.w3WordVal w hwp
  · intro r hne
    simp only [execInstrBr, MachineState.getReg, MachineState.setPC, MachineState.setReg]
    cases r with
    | x0 => rfl
    | _ => simp [hne]

theorem w4_store_w3Word {w4 : W4Config} {ext : Image} {regions : Option MemoryRegions} {idx heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (hb : idx < 2 ^ 40) (baseReg rs : Reg)
    (hcode : (ext.code[idx]?).bind decodeInstruction = some (.base (.SD baseReg rs 0)))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : W4Realizes w4 s heap live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (acc : W4Access w4 ext regions heap)
    (w : W3Word) (hwp : w.placed w4.bkzCfg) (hptr : s.getReg baseReg = w.address w4.bkzCfg heap) :
    let t := execInstrBr s (.SD baseReg rs 0)
    Cps ext regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    W4Realizes w4 t heap live w3Live w4Live cells w3Cells w4Cells words
      (fun x => if x = w then s.getReg rs else w3Words x) w4Words ∧
    ControlFrame s t heap ∧
    (∀ r, t.getReg r = s.getReg r) := by
  have haddr : s.getReg baseReg + signExtend12 (0 : BitVec 12) = w.address w4.bkzCfg heap := by
    rw [hptr]; simp [signExtend12]
  have hcps := store_step_at (whole := ext) (regions := regions) hb baseReg rs 0
    hcode s hpc (by rw [haddr]; exact acc.toW3.w3Word w hwp)
  have hframe : ∀ addr, addr ≠ w.address w4.bkzCfg heap →
      (execInstrBr s (.SD baseReg rs 0)).getMem addr = s.getMem addr := by
    intro addr hne
    simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, haddr]
    simp [hne]
  have hval : (execInstrBr s (.SD baseReg rs 0)).getMem (w.address w4.bkzCfg heap) = s.getReg rs := by
    simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, haddr,
      beq_self_eq_true, ↓reduceIte]
  have hle := w3TotalScratchBytes_le_w4Total w4
  have hsp := acc.space
  refine ⟨hcps, ?_, realizes.of_outside_w3Word acc.space w hwp (s.getReg rs) hval hframe,
    fun slot hs => hframe _ (w3Word_ne_slot w4.bkzCfg heap w slot hwp hs (by omega)).symm,
    fun _ => rfl⟩
  change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1

/-! ## Section 6: Single-Step Shift Helpers (`SLL`, `SRL`, `SRA`, `SRAI`) -/

theorem w4_sll_step_at {ext : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg)
    (hcode : (ext.code[idx]?).bind decodeInstruction = some (.base (.SLL rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) :
    Cps ext regions s (execInstrBr s (.SLL rd rs1 rs2)) 1 1 :=
  step_at hb (.SLL rd rs1 rs2) hcode s hpc (by cases regions <;> rfl) (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem w4_srl_step_at {ext : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg)
    (hcode : (ext.code[idx]?).bind decodeInstruction = some (.base (.SRL rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) :
    Cps ext regions s (execInstrBr s (.SRL rd rs1 rs2)) 1 1 :=
  step_at hb (.SRL rd rs1 rs2) hcode s hpc (by cases regions <;> rfl) (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem w4_sra_step_at {ext : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg)
    (hcode : (ext.code[idx]?).bind decodeInstruction = some (.base (.SRA rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) :
    Cps ext regions s (execInstrBr s (.SRA rd rs1 rs2)) 1 1 :=
  step_at hb (.SRA rd rs1 rs2) hcode s hpc (by cases regions <;> rfl) (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

theorem w4_srai_step_at {ext : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 : Reg) (sh : BitVec 6)
    (hcode : (ext.code[idx]?).bind decodeInstruction = some (.base (.SRAI rd rs1 sh)))
    (s : State) (hpc : s.pc = pcAt idx) :
    Cps ext regions s (execInstrBr s (.SRAI rd rs1 sh)) 1 1 :=
  step_at hb (.SRAI rd rs1 sh) hcode s hpc (by cases regions <;> rfl) (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr])

end HermiteSVP.W4.Primitives

#print axioms HermiteSVP.W4.Primitives.w4_call_set_small
#print axioms HermiteSVP.W4.Primitives.w4_call_copy
#print axioms HermiteSVP.W4.Primitives.w4_call_mul
#print axioms HermiteSVP.W4.Primitives.w4_call_add_sub
#print axioms HermiteSVP.W4.Primitives.w4_call_floor_base
#print axioms HermiteSVP.W4.Primitives.w4_load_word
#print axioms HermiteSVP.W4.Primitives.w4_store_word
#print axioms HermiteSVP.W4.Primitives.w4_load_w3Word
#print axioms HermiteSVP.W4.Primitives.w4_store_w3Word
