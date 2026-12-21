import Submission.Bkz.BkzLiveState
import Submission.Bkz.BkzW3Layout

/-!
# Wave-3 Live-Cell Realization (`W3Realizes`), Framing Lift, & Unified `W3AnyCell` Leaf Wrappers

Extends `BkzLiveState.RealizesLive` with Wave-3 extension scratch (`w3SavedDet`, `w3DualNu`,
`w3Persist`, `w3DualY` located strictly above `BkzLayout.totalScratchBytes cfg`):
1. `W3AnyCell`: unifies `AnyCell` (`base` + `bkz`) and `W3Cell` (`w3SavedDet`, `w3DualNu`),
   with full pairwise disjointness and `Digit32` memory geometry lemmas.
2. `W3Access`: read/write ports covering `[heap, heap + w3TotalScratchBytes cfg)` and automatic
   projection `toBkz : W3Access → BkzAccess`.
3. `W3Realizes`: bundles `RealizesLive` + `w3CellValid` + `w3WordVal`.
4. `w3_lift_bkz_cps`: lifts ANY `Cps (bkzImage cfg) (some (bkzTightRegs ...))` execution
   (including `blk03..blk14`, `blk16..blk18`) directly into `W3Realizes`, automatically framing
   every `W3Cell` and `W3Word` via `BkzTransport.region_monotone_frame`!
5. Offset-addressed `W3Word` loads/stores, in-place sign flip (`w3_negate_cell_in_place`),
   and unified `W3AnyCell` leaf wrappers (`w3_call_set_small`, `w3_call_copy`, `w3_call_mul`,
   `w3_call_add_sub`, `w3_call_floor_to_w3`, `w3_call_input_word`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace HermiteSVP.Bkz.W3LiveState

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic StraightExecution ControlLoop64 CellLayout64 CellHeap64
  CellControl64 Digit32MemorySplice SignedMemory
open HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout
open HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState

/-! ## Section 1: Basic `W3Cell` / `W3Word` Alignment & Pointer Helpers -/

theorem w3Cell_offset_mod8 (cfg : BkzConfig) (c : W3Cell) : c.offset cfg % 8 = 0 := by
  unfold W3Cell.offset W3CellKind.base W3CellKind.stride
  rw [Nat.add_mod, Nat.mul_mod, c.kind.toRegion.base_mod8 cfg, c.kind.toRegion.stride_mod8 cfg]
  simp

theorem w3Word_offset_mod8 (cfg : BkzConfig) (w : W3Word) : w.offset cfg % 8 = 0 := by
  unfold W3Word.offset W3WordKind.base
  rw [Nat.add_mod, w.kind.toRegion.base_mod8 cfg]
  omega

theorem w3TotalScratchBytes_mod8 (cfg : BkzConfig) : w3TotalScratchBytes cfg % 8 = 0 := by
  unfold w3TotalScratchBytes W3Region.limit
  rw [Nat.add_mod, W3Region.base_mod8, W3Region.size_mod8]

theorem w3Cell_pointer_nat (cfg : BkzConfig) (heap : Nat) (c : W3Cell) (hp : c.placed cfg)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64) :
    (c.pointer cfg heap).toNat = heap + c.offset cfg + 16 := by
  have hb := c.bounds cfg hp
  have hs := c.kind.stride_eq cfg
  have hpos := c.kind.capacity_pos cfg
  unfold W3Cell.finish at hb
  exact Nat.mod_eq_of_lt (by omega)

theorem w3Cell_pointer_space (cfg : BkzConfig) (heap : Nat) (c : W3Cell) (hp : c.placed cfg)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64) :
    16 ≤ (c.pointer cfg heap).toNat ∧ (c.pointer cfg heap).toNat + 8 * c.kind.capacity cfg ≤ 2 ^ 64 := by
  rw [w3Cell_pointer_nat cfg heap c hp space]
  have hb := c.bounds cfg hp
  have hs := c.kind.stride_eq cfg
  unfold W3Cell.finish at hb
  omega

theorem w3Cell_length_address (cfg : BkzConfig) (heap : Nat) (c : W3Cell) :
    c.wordAddress cfg heap 0 = c.pointer cfg heap - 16 := by
  rw [c.header_pointer]
  change BitVec.ofNat 64 (heap + c.offset cfg + 0) = BitVec.ofNat 64 (heap + c.offset cfg)
  simp only [Nat.add_zero]

theorem w3Cell_sign_address (cfg : BkzConfig) (heap : Nat) (c : W3Cell) :
    c.wordAddress cfg heap 1 = c.pointer cfg heap - 8 := by
  change BitVec.ofNat 64 (heap + c.offset cfg + 8) = BitVec.ofNat 64 (heap + c.offset cfg + 16) - 8
  conv_rhs => rw [show heap + c.offset cfg + 16 = (heap + c.offset cfg + 8) + 8 by omega, BitVec.ofNat_add]
  exact (BitVec.add_sub_cancel _ _).symm

theorem w3Region_base_lt (cfg : BkzConfig) (hcfg : cfg.valid) (r : W3Region) :
    r.base cfg + 16 < 2 ^ 44 := by
  have ht := w3TotalScratchBytes_lt_44 hcfg
  have he := r.extent cfg
  unfold W3Region.limit at he
  omega

theorem w3CellKind_stride_lt (cfg : BkzConfig) (hcfg : cfg.valid) (k : W3CellKind) :
    k.stride cfg < 2 ^ 33 :=
  k.toRegion.stride_lt_33 hcfg

theorem w3Cell_const_lt (cfg : BkzConfig) (hcfg : cfg.valid) (c : W3Cell) (hp : c.placed cfg) :
    c.kind.base cfg + 16 + c.kind.stride cfg * c.index < 2 ^ 44 := by
  have ht := w3TotalScratchBytes_lt_44 hcfg
  have hb := c.bounds cfg hp
  have hs := c.kind.stride_eq cfg
  unfold W3Cell.finish W3Cell.offset at hb
  omega

theorem w3Word_const_lt (cfg : BkzConfig) (hcfg : cfg.valid) (w : W3Word) (hp : w.placed cfg) :
    w.kind.base cfg + 8 * w.index < 2 ^ 44 := by
  have ht := w3TotalScratchBytes_lt_44 hcfg
  have hb := w.bounds cfg hp
  unfold W3Word.offset at hb
  omega

/-! ## Section 2: Cross-Region Disjointness (`W3Cell` / `W3Word` vs Base / `Bkz` / Slots) -/

theorem w3Cell_word_ne_bkzWord (cfg : BkzConfig) (heap : Nat) (c : W3Cell) (w : BkzWord)
    (hcp : c.placed cfg) (hwp : w.placed cfg)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (i : Nat) (hi : i < c.kind.capacity cfg + 2) :
    c.wordAddress cfg heap i ≠ w.address cfg heap := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  have htot := totalScratchBytes_le_w3Total cfg
  rw [c.word_nat cfg heap hcp space i hi, w.address_nat cfg heap hwp (by omega)] at hn
  have hcb := c.bounds cfg hcp
  have hwb := w.bounds cfg hwp
  omega

theorem w3Cell_word_ne_slot (cfg : BkzConfig) (heap : Nat) (c : W3Cell) (slot : Nat)
    (hcp : c.placed cfg) (hslot : slot < 64)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (i : Nat) (hi : i < c.kind.capacity cfg + 2) :
    c.wordAddress cfg heap i ≠ slotAddress heap slot := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  have htot := totalScratchBytes_le_w3Total cfg
  have hbs := scratchBytes_le_total cfg
  rw [c.word_nat cfg heap hcp space i hi] at hn
  have hs_nat : (slotAddress heap slot).toNat = heap + 8 * slot := by
    unfold slotAddress; exact Nat.mod_eq_of_lt (by unfold scratchBytes at *; omega)
  rw [hs_nat] at hn
  have hcb := c.bounds cfg hcp
  unfold scratchBytes at hbs; omega

theorem w3Word_ne_anyCell (cfg : BkzConfig) (heap : Nat) (w : W3Word) (ac : AnyCell)
    (hwp : w.placed cfg) (hac : ac.placed cfg)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (i : Nat) (hi : i < ac.capacity cfg + 2) :
    w.address cfg heap ≠ ac.wordAddress cfg heap i := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  have htot := totalScratchBytes_le_w3Total cfg
  rw [w.address_nat cfg heap hwp space, ac.word_nat cfg heap hac (by omega) i hi] at hn
  have hwb := w.bounds cfg hwp
  cases ac with
  | base c =>
    have hcb := c.bounds hac
    have hbs := scratchBytes_le_total cfg
    unfold Cell.finish Kind.stride at hcb
    dsimp only [AnyCell.offset, AnyCell.capacity] at hn hi
    omega
  | bkz c =>
    have hcb := c.bounds cfg hac
    have hstr := c.kind.stride_eq cfg
    unfold BkzCell.finish at hcb
    dsimp only [AnyCell.offset, AnyCell.capacity] at hn hi
    omega

theorem w3Word_ne_bkzWord (cfg : BkzConfig) (heap : Nat) (w : W3Word) (bw : BkzWord)
    (hwp : w.placed cfg) (hbwp : bw.placed cfg)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64) :
    w.address cfg heap ≠ bw.address cfg heap := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  have htot := totalScratchBytes_le_w3Total cfg
  rw [w.address_nat cfg heap hwp space, bw.address_nat cfg heap hbwp (by omega)] at hn
  have hwb := w.bounds cfg hwp
  have hbwb := bw.bounds cfg hbwp
  omega

theorem w3Word_ne_slot (cfg : BkzConfig) (heap : Nat) (w : W3Word) (slot : Nat)
    (hwp : w.placed cfg) (hslot : slot < 64)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64) :
    w.address cfg heap ≠ slotAddress heap slot := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  have htot := totalScratchBytes_le_w3Total cfg
  have hbs := scratchBytes_le_total cfg
  rw [w.address_nat cfg heap hwp space] at hn
  have hs_nat : (slotAddress heap slot).toNat = heap + 8 * slot := by
    unfold slotAddress; exact Nat.mod_eq_of_lt (by unfold scratchBytes at *; omega)
  rw [hs_nat] at hn
  have hwb := w.bounds cfg hwp
  unfold scratchBytes at hbs; omega

/-! ## Section 3: Unified `W3AnyCell` Type & Disjointness -/

inductive W3AnyCell where
  | bkz (ac : AnyCell)
  | w3 (c : W3Cell)
  deriving DecidableEq, Repr

namespace W3AnyCell

def base (c : Cell) : W3AnyCell := .bkz (.base c)
def bkzCell (c : BkzCell) : W3AnyCell := .bkz (.bkz c)

def placed (cfg : BkzConfig) : W3AnyCell → Prop
  | .bkz ac => ac.placed cfg
  | .w3 c   => c.placed cfg

def capacity (cfg : BkzConfig) : W3AnyCell → Nat
  | .bkz ac => ac.capacity cfg
  | .w3 c   => c.kind.capacity cfg

def offset (cfg : BkzConfig) : W3AnyCell → Nat
  | .bkz ac => ac.offset cfg
  | .w3 c   => c.offset cfg

def pointer (cfg : BkzConfig) (heap : Nat) : W3AnyCell → Word
  | .bkz ac => ac.pointer cfg heap
  | .w3 c   => c.pointer cfg heap

def wordAddress (cfg : BkzConfig) (heap : Nat) : W3AnyCell → Nat → Word
  | .bkz ac, i => ac.wordAddress cfg heap i
  | .w3 c,   i => c.wordAddress cfg heap i

theorem capacity_pos (cfg : BkzConfig) (wc : W3AnyCell) : 0 < wc.capacity cfg := by
  cases wc with
  | bkz ac => exact ac.capacity_pos cfg
  | w3 c   => exact c.kind.capacity_pos cfg

theorem capacity_le {cfg : BkzConfig} (hv : cfg.valid) (wc : W3AnyCell) :
    wc.capacity cfg ≤ 18022400 := by
  cases wc with
  | bkz ac => exact ac.capacity_le hv
  | w3 c   => exact c.kind.capacity_le hv

theorem pointer_nat (cfg : BkzConfig) (heap : Nat) (wc : W3AnyCell) (hp : wc.placed cfg)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64) :
    (wc.pointer cfg heap).toNat = heap + wc.offset cfg + 16 := by
  have htot := totalScratchBytes_le_w3Total cfg
  cases wc with
  | bkz ac => exact ac.pointer_nat cfg heap hp (by omega)
  | w3 c   => exact w3Cell_pointer_nat cfg heap c hp space

theorem pointer_space (cfg : BkzConfig) (heap : Nat) (wc : W3AnyCell) (hp : wc.placed cfg)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64) :
    16 ≤ (wc.pointer cfg heap).toNat ∧ (wc.pointer cfg heap).toNat + 8 * wc.capacity cfg ≤ 2 ^ 64 := by
  have htot := totalScratchBytes_le_w3Total cfg
  cases wc with
  | bkz ac => exact ac.pointer_space cfg heap hp (by omega)
  | w3 c   => exact w3Cell_pointer_space cfg heap c hp space

theorem room_space (cfg : BkzConfig) (heap : Nat) (wc : W3AnyCell) (hp : wc.placed cfg)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64) (n : Nat) (hn : n ≤ wc.capacity cfg) :
    16 ≤ (wc.pointer cfg heap).toNat ∧ (wc.pointer cfg heap).toNat + 8 * n ≤ 2 ^ 64 := by
  have h := wc.pointer_space cfg heap hp space
  omega

theorem word_nat (cfg : BkzConfig) (heap : Nat) (wc : W3AnyCell) (hp : wc.placed cfg)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64) (i : Nat) (hi : i < wc.capacity cfg + 2) :
    (wc.wordAddress cfg heap i).toNat = heap + wc.offset cfg + 8 * i := by
  have htot := totalScratchBytes_le_w3Total cfg
  cases wc with
  | bkz ac => exact ac.word_nat cfg heap hp (by omega) i hi
  | w3 c   => exact c.word_nat cfg heap hp space i hi

theorem length_address (cfg : BkzConfig) (heap : Nat) (wc : W3AnyCell) :
    wc.wordAddress cfg heap 0 = wc.pointer cfg heap - 16 := by
  cases wc with
  | bkz ac => exact ac.length_address cfg heap
  | w3 c   => exact w3Cell_length_address cfg heap c

theorem sign_address (cfg : BkzConfig) (heap : Nat) (wc : W3AnyCell) :
    wc.wordAddress cfg heap 1 = wc.pointer cfg heap - 8 := by
  cases wc with
  | bkz ac => exact ac.sign_address cfg heap
  | w3 c   => exact w3Cell_sign_address cfg heap c

theorem word_digit (cfg : BkzConfig) (heap : Nat) (wc : W3AnyCell) (i : Nat) :
    atOffset (wc.pointer cfg heap) i = wc.wordAddress cfg heap (i + 2) := by
  cases wc with
  | bkz ac => exact ac.word_digit cfg heap i
  | w3 c   => exact c.word_digit cfg heap i

theorem words_apart (cfg : BkzConfig) (heap : Nat) (a b : W3AnyCell)
    (ha : a.placed cfg) (hb : b.placed cfg) (hne : a ≠ b)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (i j : Nat) (hi : i < a.capacity cfg + 2) (hj : j < b.capacity cfg + 2) :
    a.wordAddress cfg heap i ≠ b.wordAddress cfg heap j := by
  have htot := totalScratchBytes_le_w3Total cfg
  cases a with
  | bkz ac1 =>
    cases b with
    | bkz ac2 => exact ac1.words_apart cfg heap ac2 ha hb (fun h => hne (congrArg W3AnyCell.bkz h)) (by omega) i j hi hj
    | w3 c2 =>
      cases ac1 with
      | base c1 => exact (c2.word_ne_baseCell cfg heap c1 hb ha space j i hj hi).symm
      | bkz c1  => exact (c2.word_ne_bkzCell cfg heap c1 hb ha space j i hj hi).symm
  | w3 c1 =>
    cases b with
    | bkz ac2 =>
      cases ac2 with
      | base c2 => exact c1.word_ne_baseCell cfg heap c2 ha hb space i j hi hj
      | bkz c2  => exact c1.word_ne_bkzCell cfg heap c2 ha hb space i j hi hj
    | w3 c2 => exact c1.words_apart cfg heap c2 ha hb (fun h => hne (congrArg W3AnyCell.w3 h)) space i j hi hj

theorem word_ne_bkzWord (cfg : BkzConfig) (heap : Nat) (wc : W3AnyCell) (w : BkzWord)
    (hwc : wc.placed cfg) (hw : w.placed cfg)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (i : Nat) (hi : i < wc.capacity cfg + 2) :
    wc.wordAddress cfg heap i ≠ w.address cfg heap := by
  have htot := totalScratchBytes_le_w3Total cfg
  cases wc with
  | bkz ac => exact ac.word_ne_bkzWord cfg heap w hwc hw (by omega) i hi
  | w3 c   => exact w3Cell_word_ne_bkzWord cfg heap c w hwc hw space i hi

theorem word_ne_w3Word (cfg : BkzConfig) (heap : Nat) (wc : W3AnyCell) (w : W3Word)
    (hwc : wc.placed cfg) (hw : w.placed cfg)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (i : Nat) (hi : i < wc.capacity cfg + 2) :
    wc.wordAddress cfg heap i ≠ w.address cfg heap := by
  cases wc with
  | bkz ac => exact (w3Word_ne_anyCell cfg heap w ac hw hwc space i hi).symm
  | w3 c   => exact w3Cell_word_ne_w3Word cfg heap c w hwc hw space i hi

theorem word_ne_slot (cfg : BkzConfig) (heap : Nat) (wc : W3AnyCell) (slot : Nat)
    (hwc : wc.placed cfg) (hslot : slot < 64)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (i : Nat) (hi : i < wc.capacity cfg + 2) :
    wc.wordAddress cfg heap i ≠ slotAddress heap slot := by
  have htot := totalScratchBytes_le_w3Total cfg
  cases wc with
  | bkz ac => exact ac.word_ne_slot cfg heap slot hwc hslot (by omega) i hi
  | w3 c   => exact w3Cell_word_ne_slot cfg heap c slot hwc hslot space i hi

theorem digits_apart (cfg : BkzConfig) (heap : Nat) (a b : W3AnyCell)
    (ha : a.placed cfg) (hb : b.placed cfg) (hne : a ≠ b)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64) (m n : Nat)
    (hm : m ≤ a.capacity cfg) (hn : n ≤ b.capacity cfg) :
    Digit32MultiplyRow.Apart (a.pointer cfg heap) m (b.pointer cfg heap) n := by
  intro i hi j hj
  change atOffset (a.pointer cfg heap) i ≠ atOffset (b.pointer cfg heap) j
  rw [a.word_digit, b.word_digit]
  exact a.words_apart cfg heap b ha hb hne space (i + 2) (j + 2) (by omega) (by omega)

theorem add_apart (cfg : BkzConfig) (heap : Nat) (a b : W3AnyCell)
    (ha : a.placed cfg) (hb : b.placed cfg) (hne : a ≠ b)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64) (m n : Nat)
    (hm : m ≤ a.capacity cfg) (hn : n ≤ b.capacity cfg) :
    ∀ i < m, ∀ j < n, atOffset (a.pointer cfg heap) i ≠ atOffset (b.pointer cfg heap) j := by
  intro i hi j hj
  rw [a.word_digit, b.word_digit]
  exact a.words_apart cfg heap b ha hb hne space (i + 2) (j + 2) (by omega) (by omega)

theorem cellAlias_of_ne (cfg : BkzConfig) (heap : Nat) (dst src : W3AnyCell)
    (hdst : dst.placed cfg) (hsrc : src.placed cfg) (hne : dst ≠ src)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64) (count : Nat)
    (hd : count ≤ dst.capacity cfg) (hs : count ≤ src.capacity cfg) :
    Digit32CellCopy.CellAlias (dst.pointer cfg heap) (src.pointer cfg heap) count := by
  right
  intro i hi j hj
  have h1 : dst.pointer cfg heap - 16 + BitVec.ofNat 64 (8 * i) = dst.wordAddress cfg heap i := by
    rw [← dst.length_address]
    cases dst with
    | bkz ac =>
      cases ac with
      | base c =>
        change BitVec.ofNat 64 (heap + c.offset + 0) + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (heap + c.offset + 8 * i)
        rw [← BitVec.ofNat_add]; simp only [Nat.add_zero]
      | bkz c =>
        change BitVec.ofNat 64 (heap + c.offset cfg + 0) + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (heap + c.offset cfg + 8 * i)
        rw [← BitVec.ofNat_add]; simp only [Nat.add_zero]
    | w3 c =>
      change BitVec.ofNat 64 (heap + c.offset cfg + 0) + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (heap + c.offset cfg + 8 * i)
      rw [← BitVec.ofNat_add]; simp only [Nat.add_zero]
  have h2 : src.pointer cfg heap - 16 + BitVec.ofNat 64 (8 * j) = src.wordAddress cfg heap j := by
    rw [← src.length_address]
    cases src with
    | bkz ac =>
      cases ac with
      | base c =>
        change BitVec.ofNat 64 (heap + c.offset + 0) + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (heap + c.offset + 8 * j)
        rw [← BitVec.ofNat_add]; simp only [Nat.add_zero]
      | bkz c =>
        change BitVec.ofNat 64 (heap + c.offset cfg + 0) + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (heap + c.offset cfg + 8 * j)
        rw [← BitVec.ofNat_add]; simp only [Nat.add_zero]
    | w3 c =>
      change BitVec.ofNat 64 (heap + c.offset cfg + 0) + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (heap + c.offset cfg + 8 * j)
      rw [← BitVec.ofNat_add]; simp only [Nat.add_zero]
  rw [h1, h2]
  exact dst.words_apart cfg heap src hdst hsrc hne space i j (by omega) (by omega)

end W3AnyCell

/-! ## Section 4: `W3Access` Covering `[heap, heap + w3TotalScratchBytes cfg)` -/

structure W3Access (cfg : BkzConfig) (image : Image) (regions : Option MemoryRegions) (heap : Nat) : Prop where
  aligned : heap % 8 = 0
  space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64
  word : ∀ offset < w3TotalScratchBytes cfg, offset % 8 = 0 →
    NormalizedQuotientSafety.ReadWrite image regions (BitVec.ofNat 64 (heap + offset))

theorem W3Access.toBkz {cfg : BkzConfig} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W3Access cfg image regions heap) :
    BkzAccess cfg image regions heap := by
  have hle := totalScratchBytes_le_w3Total cfg
  have hsp := acc.space
  exact ⟨acc.aligned, by omega, fun offset hlt hmod => acc.word offset (by omega) hmod⟩

theorem W3Access.w3Cell_word {cfg : BkzConfig} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W3Access cfg image regions heap) (c : W3Cell) (hp : c.placed cfg)
    (i : Nat) (hi : i < c.kind.capacity cfg + 2) :
    NormalizedQuotientSafety.ReadWrite image regions (c.wordAddress cfg heap i) := by
  have hcb := c.bounds cfg hp
  have hca := w3Cell_offset_mod8 cfg c
  have hstr := c.kind.stride_eq cfg
  unfold W3Cell.finish at hcb
  have h := acc.word (c.offset cfg + 8 * i) (by omega) (by omega)
  simpa only [W3Cell.wordAddress, Nat.add_assoc] using h

theorem W3Access.w3Word {cfg : BkzConfig} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W3Access cfg image regions heap) (w : W3Word) (hp : w.placed cfg) :
    NormalizedQuotientSafety.ReadWrite image regions (w.address cfg heap) := by
  have hwb := w.bounds cfg hp
  have hwa := w3Word_offset_mod8 cfg w
  exact acc.word (w.offset cfg) (by omega) hwa

theorem W3Access.w3AnyCell_word {cfg : BkzConfig} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W3Access cfg image regions heap) (wc : W3AnyCell) (hp : wc.placed cfg)
    (i : Nat) (hi : i < wc.capacity cfg + 2) :
    NormalizedQuotientSafety.ReadWrite image regions (wc.wordAddress cfg heap i) := by
  cases wc with
  | bkz ac => exact acc.toBkz.anyCell_word ac hp i hi
  | w3 c   => exact acc.w3Cell_word c hp i hi

theorem W3Access.w3AnyCell_length {cfg : BkzConfig} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W3Access cfg image regions heap) (wc : W3AnyCell) (hp : wc.placed cfg) :
    NormalizedQuotientSafety.ReadWrite image regions (wc.pointer cfg heap - 16) := by
  rw [← wc.length_address]
  exact acc.w3AnyCell_word wc hp 0 (by omega)

theorem W3Access.w3AnyCell_sign {cfg : BkzConfig} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W3Access cfg image regions heap) (wc : W3AnyCell) (hp : wc.placed cfg) :
    NormalizedQuotientSafety.ReadWrite image regions (wc.pointer cfg heap - 8) := by
  rw [← wc.sign_address]
  exact acc.w3AnyCell_word wc hp 1 (by omega)

theorem W3Access.w3AnyCell_digit {cfg : BkzConfig} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W3Access cfg image regions heap) (wc : W3AnyCell) (hp : wc.placed cfg)
    (i : Nat) (hi : i < wc.capacity cfg) :
    NormalizedQuotientSafety.ReadWrite image regions (atOffset (wc.pointer cfg heap) i) := by
  rw [wc.word_digit]
  exact acc.w3AnyCell_word wc hp (i + 2) (by omega)

theorem W3Access.w3AnyCell_read {cfg : BkzConfig} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W3Access cfg image regions heap) (wc : W3AnyCell) (hp : wc.placed cfg)
    (n : Nat) (hn : n ≤ wc.capacity cfg) :
    ∀ i < n, NormalizedQuotientSafety.Read image regions (atOffset (wc.pointer cfg heap) i) := by
  intro i hi
  have h := acc.w3AnyCell_digit wc hp i (by omega)
  exact ⟨h.1, h.2.2⟩

theorem W3Access.w3AnyCell_write {cfg : BkzConfig} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W3Access cfg image regions heap) (wc : W3AnyCell) (hp : wc.placed cfg)
    (n : Nat) (hn : n ≤ wc.capacity cfg) :
    ∀ i < n, CellSetSmall64Safety.Write image regions (atOffset (wc.pointer cfg heap) i) := by
  intro i hi
  exact (acc.w3AnyCell_digit wc hp i (by omega)).2

theorem W3Access.w3AnyCell_headers {cfg : BkzConfig} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : W3Access cfg image regions heap) (wc : W3AnyCell) (hp : wc.placed cfg) :
    ∀ offset ∈ [16, 8], NormalizedQuotientSafety.Read image regions (wc.pointer cfg heap - BitVec.ofNat 64 offset) := by
  intro offset member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨(acc.w3AnyCell_length wc hp).1, (acc.w3AnyCell_length wc hp).2.2⟩
  · exact ⟨(acc.w3AnyCell_sign wc hp).1, (acc.w3AnyCell_sign wc hp).2.2⟩

theorem w3Access_of_regions {cfg : BkzConfig} {image : Image} {regs : MemoryRegions} {heap : Nat}
    (halign : heap % 8 = 0)
    (hspace : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (hscratch : regs.scratch.1 ≤ heap ∧ heap + w3TotalScratchBytes cfg ≤ regs.scratch.1 + regs.scratch.2) :
    W3Access cfg image (some regs) heap := by
  refine ⟨halign, hspace, fun offset hlt hmod => ?_⟩
  have htmod := w3TotalScratchBytes_mod8 cfg
  have hlt8 : offset + 8 ≤ w3TotalScratchBytes cfg := by omega
  have hbound : heap + offset < 2 ^ 64 := by omega
  have hmod8 : (heap + offset) % 8 = 0 := by omega
  have hcont : regionContains regs.scratch (heap + offset) 8 = true :=
    decide_eq_true (by omega)
  have hvalid : accessValid (BitVec.ofNat 64 (heap + offset)) 8 = true := by
    unfold accessValid rangeValid MEMORY_BYTES
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, hmod8⟩
  refine ⟨?_, ?_, hvalid⟩
  · unfold MemoryCopy.allows MemoryRegions.permits
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound]
    simp [hcont]
  · unfold MemoryCopy.allows MemoryRegions.permits
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound]
    simp [hcont]

/-! ## Section 5: `W3Realizes` & Update / Framing Lemmas -/

def W3IsLive (live : BkzCell → Prop) (w3Live : W3Cell → Prop) : W3AnyCell → Prop
  | .bkz ac => IsLive live ac
  | .w3 c   => w3Live c

def addLiveBkz (live : BkzCell → Prop) : W3AnyCell → BkzCell → Prop
  | .bkz ac => addLive live ac
  | .w3 _   => live

def addLiveW3 (w3Live : W3Cell → Prop) : W3AnyCell → W3Cell → Prop
  | .bkz _ => w3Live
  | .w3 c  => fun x => w3Live x ∨ x = c

def updateBkzCells (cells : AnyCell → Int) (target : W3AnyCell) (v : Int) : AnyCell → Int :=
  match target with
  | .bkz ac => updateMap cells ac v
  | .w3 _   => cells

def updateW3Cells (w3Cells : W3Cell → Int) (target : W3AnyCell) (v : Int) : W3Cell → Int :=
  match target with
  | .bkz _ => w3Cells
  | .w3 c  => updateMap w3Cells c v

def w3CellVal (cells : AnyCell → Int) (w3Cells : W3Cell → Int) : W3AnyCell → Int
  | .bkz ac => cells ac
  | .w3 c   => w3Cells c

theorem w3Cell_frame_preserves {cfg : BkzConfig} {s t : State} {heap : Nat} {c : W3Cell}
    (hprior : Digit32Cell.Valid s (c.pointer cfg heap) (c.kind.capacity cfg))
    (hcellFrame : ∀ i < c.kind.capacity cfg + 2,
      t.getMem (c.wordAddress cfg heap i) = s.getMem (c.wordAddress cfg heap i)) :
    Digit32Cell.Valid t (c.pointer cfg heap) (c.kind.capacity cfg) ∧
    Digit32Cell.value t (c.pointer cfg heap) = Digit32Cell.value s (c.pointer cfg heap) := by
  have hlen : t.getMem (c.pointer cfg heap - 16) = s.getMem (c.pointer cfg heap - 16) := by
    rw [← w3Cell_length_address]; exact hcellFrame 0 (by omega)
  have hsignW : t.getMem (c.pointer cfg heap - 8) = s.getMem (c.pointer cfg heap - 8) := by
    rw [← w3Cell_sign_address]; exact hcellFrame 1 (by omega)
  have hused : Digit32Cell.usedLength t (c.pointer cfg heap) = Digit32Cell.usedLength s (c.pointer cfg heap) :=
    congrArg BitVec.toNat hlen
  have hwords : Digit32Cell.words t (c.pointer cfg heap) = Digit32Cell.words s (c.pointer cfg heap) := by
    unfold Digit32Cell.words; rw [hused]
    apply readWords_of_frame
    intro i hi
    change t.getMem (atOffset (c.pointer cfg heap) i) = s.getMem (atOffset (c.pointer cfg heap) i)
    rw [c.word_digit]
    exact hcellFrame (i + 2) (by have := hprior.fits; omega)
  refine ⟨⟨by rw [hused]; exact hprior.positive, by rw [hused]; exact hprior.fits,
           by rw [hwords]; exact hprior.digits, by rw [hwords]; exact hprior.canonical,
           by rw [hsignW]; exact hprior.signBit⟩, ?_⟩
  unfold Digit32Cell.value Digit32Cell.sign
  rw [hsignW, hwords]

structure W3Realizes (cfg : BkzConfig) (s : State) (heap : Nat)
    (live : BkzCell → Prop) (w3Live : W3Cell → Prop)
    (cells : AnyCell → Int) (w3Cells : W3Cell → Int)
    (words : BkzWord → Word) (w3Words : W3Word → Word) : Prop where
  bkz : RealizesLive cfg s heap live cells words
  w3CellValid : ∀ c, c.placed cfg → w3Live c →
    Digit32Cell.Valid s (c.pointer cfg heap) (c.kind.capacity cfg) ∧
    Digit32Cell.value s (c.pointer cfg heap) = w3Cells c
  w3WordVal : ∀ w, w.placed cfg → s.getMem (w.address cfg heap) = w3Words w

theorem W3Realizes.cellValid_any {cfg : BkzConfig} {s : State} {heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (r : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (wc : W3AnyCell) (hp : wc.placed cfg) (hl : W3IsLive live w3Live wc) :
    Digit32Cell.Valid s (wc.pointer cfg heap) (wc.capacity cfg) ∧
    Digit32Cell.value s (wc.pointer cfg heap) = w3CellVal cells w3Cells wc := by
  cases wc with
  | bkz ac => exact r.bkz.cellValid ac hp hl
  | w3 c   => exact r.w3CellValid c hp hl

theorem W3Realizes.usedLength_le_any {cfg : BkzConfig} {s : State} {heap L : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (r : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    {wc : W3AnyCell} (hp : wc.placed cfg) (hl : W3IsLive live w3Live wc) (hL : 0 < L)
    (hlt : (w3CellVal cells w3Cells wc).natAbs < 2 ^ (32 * L)) :
    Digit32Cell.usedLength s (wc.pointer cfg heap) ≤ L := by
  have hv := r.cellValid_any wc hp hl
  exact usedLength_le_of_natAbs_lt hv.1 hL (by rw [hv.2]; exact hlt)

theorem W3Realizes.of_base (cfg : BkzConfig) {s : State} {heap : Nat} {baseVals : Heap}
    (hb : CellHeap64.Realizes s heap baseVals) :
    W3Realizes cfg s heap (fun _ => False) (fun _ => False)
      (fun | .base c => baseVals c | .bkz _ => 0)
      (fun _ => 0)
      (fun w => s.getMem (w.address cfg heap))
      (fun w => s.getMem (w.address cfg heap)) :=
  ⟨RealizesLive.of_base cfg hb, fun _ _ h => False.elim h, fun _ _ => rfl⟩

theorem W3Realizes.of_mem_eq {cfg : BkzConfig} {s t : State} {heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (r : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words) (hmem : t.mem = s.mem) :
    W3Realizes cfg t heap live w3Live cells w3Cells words w3Words := by
  refine ⟨r.bkz.of_mem_eq hmem, fun c hp hl => ?_, fun w hw => (congrFun hmem _).trans (r.w3WordVal w hw)⟩
  have h := r.w3CellValid c hp hl
  have hp' := w3Cell_frame_preserves h.1 (fun _ _ => congrFun hmem _)
  exact ⟨hp'.1, hp'.2.trans h.2⟩

theorem W3Realizes.mono {cfg : BkzConfig} {s : State} {heap : Nat}
    {live₁ live₂ : BkzCell → Prop} {w3Live₁ w3Live₂ : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hsub : ∀ c, live₁ c → live₂ c) (hsubW3 : ∀ c, w3Live₁ c → w3Live₂ c)
    (r : W3Realizes cfg s heap live₂ w3Live₂ cells w3Cells words w3Words) :
    W3Realizes cfg s heap live₁ w3Live₁ cells w3Cells words w3Words :=
  ⟨r.bkz.mono hsub, fun c hp hl => r.w3CellValid c hp (hsubW3 c hl), r.w3WordVal⟩

theorem W3Realizes.congr {cfg : BkzConfig} {s : State} {heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells₁ cells₂ : AnyCell → Int} {w3Cells₁ w3Cells₂ : W3Cell → Int}
    {words₁ words₂ : BkzWord → Word} {w3Words₁ w3Words₂ : W3Word → Word}
    (r : W3Realizes cfg s heap live w3Live cells₁ w3Cells₁ words₁ w3Words₁)
    (hc : ∀ ac, ac.placed cfg → IsLive live ac → cells₁ ac = cells₂ ac)
    (hw3c : ∀ c, c.placed cfg → w3Live c → w3Cells₁ c = w3Cells₂ c)
    (hw : ∀ w, w.placed cfg → words₁ w = words₂ w)
    (hw3w : ∀ w, w.placed cfg → w3Words₁ w = w3Words₂ w) :
    W3Realizes cfg s heap live w3Live cells₂ w3Cells₂ words₂ w3Words₂ :=
  ⟨r.bkz.congr hc hw,
   fun c hp hl => ⟨(r.w3CellValid c hp hl).1, (r.w3CellValid c hp hl).2.trans (hw3c c hp hl)⟩,
   fun w hw' => (r.w3WordVal w hw').trans (hw3w w hw')⟩

theorem W3Realizes.of_outside_w3AnyCell {cfg : BkzConfig} {s t : State} {heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (r : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (target : W3AnyCell) (htp : target.placed cfg) (newVal : Int)
    (hvalid : Digit32Cell.Valid t (target.pointer cfg heap) (target.capacity cfg))
    (hval : Digit32Cell.value t (target.pointer cfg heap) = newVal)
    (hframe : ∀ addr,
      (∀ i < target.capacity cfg, addr ≠ atOffset (target.pointer cfg heap) i) →
      addr ≠ target.pointer cfg heap - 16 → addr ≠ target.pointer cfg heap - 8 →
      t.getMem addr = s.getMem addr) :
    W3Realizes cfg t heap (addLiveBkz live target) (addLiveW3 w3Live target)
      (updateBkzCells cells target newVal) (updateW3Cells w3Cells target newVal) words w3Words := by
  have htot := totalScratchBytes_le_w3Total cfg
  have hframeWord : ∀ w : W3Word, w.placed cfg → t.getMem (w.address cfg heap) = w3Words w := by
    intro w hwp
    have hf : t.getMem (w.address cfg heap) = s.getMem (w.address cfg heap) := by
      apply hframe
      · intro i hi; rw [target.word_digit]
        exact (target.word_ne_w3Word cfg heap w htp hwp space (i + 2) (by omega)).symm
      · rw [← target.length_address]
        exact (target.word_ne_w3Word cfg heap w htp hwp space 0 (by omega)).symm
      · rw [← target.sign_address]
        exact (target.word_ne_w3Word cfg heap w htp hwp space 1 (by omega)).symm
    exact hf.trans (r.w3WordVal w hwp)
  cases target with
  | bkz ac =>
    refine ⟨r.bkz.of_outside_cell (by omega) ac htp newVal hvalid hval hframe, fun c hcp hl => ?_, hframeWord⟩
    have hprior := r.w3CellValid c hcp hl
    have hpres := w3Cell_frame_preserves hprior.1 (fun i hi => by
      apply hframe
      · intro j hj; dsimp only [W3AnyCell.pointer]; rw [ac.word_digit]
        exact (W3AnyCell.w3 c).words_apart cfg heap (.bkz ac) hcp htp (by intro h; cases h) space i (j + 2) hi (by omega)
      · dsimp only [W3AnyCell.pointer]; rw [← ac.length_address]
        exact (W3AnyCell.w3 c).words_apart cfg heap (.bkz ac) hcp htp (by intro h; cases h) space i 0 hi (by omega)
      · dsimp only [W3AnyCell.pointer]; rw [← ac.sign_address]
        exact (W3AnyCell.w3 c).words_apart cfg heap (.bkz ac) hcp htp (by intro h; cases h) space i 1 hi (by omega))
    exact ⟨hpres.1, hpres.2.trans hprior.2⟩
  | w3 tc =>
    refine ⟨⟨fun ac hac hl => ?_, fun bw hbw => ?_⟩, fun c hcp hl => ?_, hframeWord⟩
    · have hprior := r.bkz.cellValid ac hac hl
      have hpres := cell_frame_preserves_live hprior.1 (fun i hi => by
        apply hframe
        · intro j hj; dsimp only [W3AnyCell.pointer]; rw [tc.word_digit]
          exact (W3AnyCell.bkz ac).words_apart cfg heap (.w3 tc) hac htp (by intro h; cases h) space i (j + 2) hi (by omega)
        · dsimp only [W3AnyCell.pointer]; rw [← w3Cell_length_address]
          exact (W3AnyCell.bkz ac).words_apart cfg heap (.w3 tc) hac htp (by intro h; cases h) space i 0 hi (by omega)
        · dsimp only [W3AnyCell.pointer]; rw [← w3Cell_sign_address]
          exact (W3AnyCell.bkz ac).words_apart cfg heap (.w3 tc) hac htp (by intro h; cases h) space i 1 hi (by omega))
      exact ⟨hpres.1, hpres.2.trans hprior.2⟩
    · have hf : t.getMem (bw.address cfg heap) = s.getMem (bw.address cfg heap) := by
        apply hframe
        · intro i hi; dsimp only [W3AnyCell.pointer]; dsimp only [W3AnyCell.capacity] at hi; rw [tc.word_digit]
          exact (w3Cell_word_ne_bkzWord cfg heap tc bw htp hbw space (i + 2) (by omega)).symm
        · dsimp only [W3AnyCell.pointer]; rw [← w3Cell_length_address]
          exact (w3Cell_word_ne_bkzWord cfg heap tc bw htp hbw space 0 (by omega)).symm
        · dsimp only [W3AnyCell.pointer]; rw [← w3Cell_sign_address]
          exact (w3Cell_word_ne_bkzWord cfg heap tc bw htp hbw space 1 (by omega)).symm
      exact hf.trans (r.bkz.wordVal bw hbw)
    · by_cases hEq : c = tc
      · subst hEq; simp only [updateW3Cells, updateMap, ↓reduceIte]; exact ⟨hvalid, hval⟩
      · have hlOld : w3Live c := by
          rcases hl with h1 | rfl
          · exact h1
          · exact absurd rfl hEq
        have hprior := r.w3CellValid c hcp hlOld
        have hpres := w3Cell_frame_preserves hprior.1 (fun i hi => by
          apply hframe
          · intro j hj; dsimp only [W3AnyCell.pointer]; dsimp only [W3AnyCell.capacity] at hj; rw [tc.word_digit]
            exact c.words_apart cfg heap tc hcp htp hEq space i (j + 2) hi (by omega)
          · dsimp only [W3AnyCell.pointer]; rw [← w3Cell_length_address]
            exact c.words_apart cfg heap tc hcp htp hEq space i 0 hi (by omega)
          · dsimp only [W3AnyCell.pointer]; rw [← w3Cell_sign_address]
            exact c.words_apart cfg heap tc hcp htp hEq space i 1 hi (by omega))
        simp only [updateW3Cells, updateMap, hEq, ↓reduceIte]
        exact ⟨hpres.1, hpres.2.trans hprior.2⟩

theorem W3Realizes.of_outside_w3Word {cfg : BkzConfig} {s t : State} {heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (r : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (target : W3Word) (htp : target.placed cfg) (newVal : Word)
    (hval : t.getMem (target.address cfg heap) = newVal)
    (hframe : ∀ addr, addr ≠ target.address cfg heap → t.getMem addr = s.getMem addr) :
    W3Realizes cfg t heap live w3Live cells w3Cells words (updateMap w3Words target newVal) := by
  refine ⟨⟨fun ac hac hl => ?_, fun bw hbw => ?_⟩, fun c hcp hl => ?_, fun w hwp => ?_⟩
  · have hprior := r.bkz.cellValid ac hac hl
    have hpres := cell_frame_preserves_live hprior.1 (fun i hi =>
      hframe _ (w3Word_ne_anyCell cfg heap target ac htp hac space i hi).symm)
    exact ⟨hpres.1, hpres.2.trans hprior.2⟩
  · exact (hframe _ (w3Word_ne_bkzWord cfg heap target bw htp hbw space).symm).trans (r.bkz.wordVal bw hbw)
  · have hprior := r.w3CellValid c hcp hl
    have hpres := w3Cell_frame_preserves hprior.1 (fun i hi =>
      hframe _ (w3Cell_word_ne_w3Word cfg heap c target hcp htp space i hi))
    exact ⟨hpres.1, hpres.2.trans hprior.2⟩
  · by_cases hEq : w = target
    · subst hEq; simp only [updateMap, ↓reduceIte]; exact hval
    · simp only [updateMap, hEq, ↓reduceIte]
      exact (hframe _ (w.apart cfg heap target hwp htp hEq space)).trans (r.w3WordVal w hwp)

theorem W3Realizes.of_outside_bkzWord {cfg : BkzConfig} {s t : State} {heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (r : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (target : BkzWord) (htp : target.placed cfg) (newVal : Word)
    (hval : t.getMem (target.address cfg heap) = newVal)
    (hframe : ∀ addr, addr ≠ target.address cfg heap → t.getMem addr = s.getMem addr) :
    W3Realizes cfg t heap live w3Live cells w3Cells (updateMap words target newVal) w3Words := by
  have htot := totalScratchBytes_le_w3Total cfg
  refine ⟨r.bkz.of_outside_word (by omega) target htp newVal hval hframe, fun c hcp hl => ?_, fun w hwp => ?_⟩
  · have hprior := r.w3CellValid c hcp hl
    have hpres := w3Cell_frame_preserves hprior.1 (fun i hi =>
      hframe _ (w3Cell_word_ne_bkzWord cfg heap c target hcp htp space i hi))
    exact ⟨hpres.1, hpres.2.trans hprior.2⟩
  · exact (hframe _ (w3Word_ne_bkzWord cfg heap w target hwp htp space)).trans (r.w3WordVal w hwp)

theorem W3Realizes.of_slot_store {cfg : BkzConfig} {s t : State} {heap slot : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (r : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64) (hslot : slot < 64)
    (hframe : ∀ addr, addr ≠ slotAddress heap slot → t.getMem addr = s.getMem addr) :
    W3Realizes cfg t heap live w3Live cells w3Cells words w3Words := by
  have htot := totalScratchBytes_le_w3Total cfg
  refine ⟨r.bkz.of_slot_store (by omega) hslot hframe, fun c hcp hl => ?_, fun w hwp => ?_⟩
  · have hprior := r.w3CellValid c hcp hl
    have hpres := w3Cell_frame_preserves hprior.1 (fun i hi =>
      hframe _ (w3Cell_word_ne_slot cfg heap c slot hcp hslot space i hi))
    exact ⟨hpres.1, hpres.2.trans hprior.2⟩
  · exact (hframe _ (w3Word_ne_slot cfg heap w slot hwp hslot space)).trans (r.w3WordVal w hwp)

theorem controlFrame_of_outside_w3AnyCell {cfg : BkzConfig} {s t : State} {heap : Nat}
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (target : W3AnyCell) (htp : target.placed cfg)
    (hframe : ∀ addr,
      (∀ i < target.capacity cfg, addr ≠ atOffset (target.pointer cfg heap) i) →
      addr ≠ target.pointer cfg heap - 16 → addr ≠ target.pointer cfg heap - 8 →
      t.getMem addr = s.getMem addr) :
    ControlFrame s t heap := by
  intro slot hslot
  apply hframe
  · intro i hi; rw [target.word_digit]
    exact (target.word_ne_slot cfg heap slot htp hslot space (i + 2) (by omega)).symm
  · rw [← target.length_address]
    exact (target.word_ne_slot cfg heap slot htp hslot space 0 (by omega)).symm
  · rw [← target.sign_address]
    exact (target.word_ne_slot cfg heap slot htp hslot space 1 (by omega)).symm

theorem controlFrame_of_outside_w3Word {cfg : BkzConfig} {s t : State} {heap : Nat}
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (target : W3Word) (htp : target.placed cfg)
    (hframe : ∀ addr, addr ≠ target.address cfg heap → t.getMem addr = s.getMem addr) :
    ControlFrame s t heap := by
  intro slot hslot
  exact hframe _ (w3Word_ne_slot cfg heap target slot htp hslot space).symm

/-! ## Section 6: Automatic Framing Lift Across All Base/Bkz Blocks (`w3_lift_bkz_cps`) -/

/-- Tight BKZ memory regions whose scratch ends strictly at `heap + totalScratchBytes cfg`. -/
def bkzTightRegs (cfg : BkzConfig) (p k a b : Nat) : MemoryRegions :=
  { input := (DIMENSION_INPUT_BASE, inputBytes p k)
    output := (riscvDimensionOutputBase p k, outputBytes p k a b)
    scratch := (riscvDimensionOutputBase p k + outputBytes p k a b, totalScratchBytes cfg) }

theorem bkzTightRegs_outside_above (cfg : BkzConfig) {p k a b : Nat} {target : Word}
    (habove : riscvDimensionOutputBase p k + outputBytes p k a b + totalScratchBytes cfg ≤ target.toNat) :
    OutsideRegions (bkzTightRegs cfg p k a b) target := by
  apply outsideRegions_of_above
    (bound := riscvDimensionOutputBase p k + outputBytes p k a b + totalScratchBytes cfg)
  · dsimp only [bkzTightRegs]; unfold riscvDimensionOutputBase; omega
  · dsimp only [bkzTightRegs]; omega
  · dsimp only [bkzTightRegs]; omega
  · exact habove

theorem w3Cell_outside_bkzTightRegs (cfg : BkzConfig) {p k a b : Nat} (c : W3Cell) (hp : c.placed cfg)
    (space : (riscvDimensionOutputBase p k + outputBytes p k a b) + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (i : Nat) (hi : i < c.kind.capacity cfg + 2) :
    OutsideRegions (bkzTightRegs cfg p k a b)
      (c.wordAddress cfg (riscvDimensionOutputBase p k + outputBytes p k a b) i) :=
  bkzTightRegs_outside_above cfg (w3Cell_word_outside_bkzScratch cfg _ c hp space i hi)

theorem w3Word_outside_bkzTightRegs (cfg : BkzConfig) {p k a b : Nat} (w : W3Word) (hp : w.placed cfg)
    (space : (riscvDimensionOutputBase p k + outputBytes p k a b) + w3TotalScratchBytes cfg ≤ 2 ^ 64) :
    OutsideRegions (bkzTightRegs cfg p k a b)
      (w.address cfg (riscvDimensionOutputBase p k + outputBytes p k a b)) :=
  bkzTightRegs_outside_above cfg (w3Word_outside_bkzScratch cfg _ w hp space)

theorem w3Cell_outside_tightRegions (cfg : BkzConfig) {p k a b : Nat} (c : W3Cell) (hp : c.placed cfg)
    (space : (riscvDimensionOutputBase p k + outputBytes p k a b) + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (i : Nat) (hi : i < c.kind.capacity cfg + 2) :
    OutsideRegions (tightRegions p k a b)
      (c.wordAddress cfg (riscvDimensionOutputBase p k + outputBytes p k a b) i) := by
  apply tightRegions_outside_above
  have h1 := w3Cell_word_outside_bkzScratch cfg (riscvDimensionOutputBase p k + outputBytes p k a b) c hp space i hi
  have h2 := scratchBytes_le_total cfg
  omega

theorem w3Word_outside_tightRegions (cfg : BkzConfig) {p k a b : Nat} (w : W3Word) (hp : w.placed cfg)
    (space : (riscvDimensionOutputBase p k + outputBytes p k a b) + w3TotalScratchBytes cfg ≤ 2 ^ 64) :
    OutsideRegions (tightRegions p k a b)
      (w.address cfg (riscvDimensionOutputBase p k + outputBytes p k a b)) := by
  apply tightRegions_outside_above
  have h1 := w3Word_outside_bkzScratch cfg (riscvDimensionOutputBase p k + outputBytes p k a b) w hp space
  have h2 := scratchBytes_le_total cfg
  omega

theorem w3_lift_bkz_cps {cfg : BkzConfig} {p k a b : Nat} {ext : MemoryRegions}
    {s t : State} {steps cycles : Nat}
    {live live' : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells cells' : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words words' : BkzWord → Word} {w3Words : W3Word → Word}
    (hsub : RegionsSub (bkzTightRegs cfg p k a b) ext)
    (space : (riscvDimensionOutputBase p k + outputBytes p k a b) + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (hr : W3Realizes cfg s (riscvDimensionOutputBase p k + outputBytes p k a b)
      live w3Live cells w3Cells words w3Words)
    (hcps : Cps (bkzImage cfg) (some (bkzTightRegs cfg p k a b)) s t steps cycles)
    (hbkz' : RealizesLive cfg t (riscvDimensionOutputBase p k + outputBytes p k a b)
      live' cells' words') :
    Cps (bkzImage cfg) (some ext) s t steps cycles ∧
    W3Realizes cfg t (riscvDimensionOutputBase p k + outputBytes p k a b)
      live' w3Live cells' w3Cells words' w3Words := by
  obtain ⟨hcps_ext, hframe⟩ := region_monotone_frame (bkzImage_patched cfg).data_empty hsub hcps
  refine ⟨hcps_ext, ⟨hbkz', fun c hcp hl => ?_, fun w hwp => ?_⟩⟩
  · have hprior := hr.w3CellValid c hcp hl
    have hpres := w3Cell_frame_preserves hprior.1 (fun i hi =>
      hframe _ (w3Cell_outside_bkzTightRegs cfg c hcp space i hi))
    exact ⟨hpres.1, hpres.2.trans hprior.2⟩
  · exact (hframe _ (w3Word_outside_bkzTightRegs cfg w hwp space)).trans (hr.w3WordVal w hwp)

theorem w3_preserve_of_tight_frame {cfg : BkzConfig} {p k a b : Nat} {s t : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    {baseVals' : Heap}
    (space : (riscvDimensionOutputBase p k + outputBytes p k a b) + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (hr : W3Realizes cfg s (riscvDimensionOutputBase p k + outputBytes p k a b)
      live w3Live cells w3Cells words w3Words)
    (hbase' : CellHeap64.Realizes t (riscvDimensionOutputBase p k + outputBytes p k a b) baseVals')
    (hframe : ∀ target, OutsideRegions (tightRegions p k a b) target → t.getMem target = s.getMem target) :
    W3Realizes cfg t (riscvDimensionOutputBase p k + outputBytes p k a b)
      live w3Live
      (fun | .base c => baseVals' c | .bkz c => cells (.bkz c))
      w3Cells words w3Words := by
  have htot := totalScratchBytes_le_w3Total cfg
  refine ⟨⟨fun ac hp hl => ?_, fun bw hbw => ?_⟩, fun c hcp hl => ?_, fun w hwp => ?_⟩
  · cases ac with
    | base c => exact hbase' c hp
    | bkz c =>
      have hprior := hr.bkz.cellValid (.bkz c) hp hl
      have hpres := cell_frame_preserves_live hprior.1 (fun i hi =>
        hframe _ (bkzCell_outside_tightRegions cfg c hp (by omega) i hi))
      exact ⟨hpres.1, hpres.2.trans hprior.2⟩
  · exact (hframe _ (bkzWord_outside_tightRegions cfg bw hbw (by omega))).trans (hr.bkz.wordVal bw hbw)
  · have hprior := hr.w3CellValid c hcp hl
    have hpres := w3Cell_frame_preserves hprior.1 (fun i hi =>
      hframe _ (w3Cell_outside_tightRegions cfg c hcp space i hi))
    exact ⟨hpres.1, hpres.2.trans hprior.2⟩
  · exact (hframe _ (w3Word_outside_tightRegions cfg w hwp space)).trans (hr.w3WordVal w hwp)

/-! ## Section 7: Slot, `BkzWord`, and Offset-Addressed `W3Word` Load/Store Helpers -/

private theorem signExtend12_ofNat_lt2048_w3 (v : Nat) (hv : v < 2048) :
    signExtend12 (BitVec.ofNat 12 v) = BitVec.ofNat 64 v := by
  unfold signExtend12
  have hmsb : (BitVec.ofNat 12 v).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem w3_store_slot {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap slot : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : idx < 2 ^ 40) (rs : Reg) (hslot : slot < 64)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction =
      some (.base (.SD .x29 rs (immediate slot))))
    (s : State) (hpc : s.pc = pcAt idx) (hbase : s.getReg .x29 = BitVec.ofNat 64 heap)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap) :
    let t := execInstrBr s (.SD .x29 rs (immediate slot))
    Cps (bkzImage cfg) regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    W3Realizes cfg t heap live w3Live cells w3Cells words w3Words ∧
    t.getMem (slotAddress heap slot) = s.getReg rs ∧
    (∀ j < 64, j ≠ slot → t.getMem (slotAddress heap j) = s.getMem (slotAddress heap j)) ∧
    (∀ r, t.getReg r = s.getReg r) := by
  have haddr := slot_address s heap slot hbase hslot
  have hcps := store_step_at (whole := bkzImage cfg) (regions := regions) hb .x29 rs (immediate slot)
    hcode s hpc (by rw [haddr]; exact acc.toBkz.slot slot hslot)
  have hframe : ∀ addr, addr ≠ slotAddress heap slot →
      (execInstrBr s (.SD .x29 rs (immediate slot))).getMem addr = s.getMem addr := by
    intro addr hne
    simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, haddr]
    simp [hne]
  have htot := totalScratchBytes_le_w3Total cfg
  have hbs : heap + scratchBytes ≤ 2 ^ 64 := by
    have := acc.space; have := scratchBytes_le_total cfg; omega
  refine ⟨hcps, ?_, realizes.of_slot_store acc.space hslot hframe, ?_, ?_, fun _ => rfl⟩
  · change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1
  · simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, haddr,
      beq_self_eq_true, ↓reduceIte]
  · intro j hj hne
    exact hframe _ (slots_apart heap j slot hbs hj hslot hne)

theorem w3_load_word_off {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap baseIdx k : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : idx < 2 ^ 40) (rd baseReg : Reg) (hrd : rd ≠ .x0) (hk : 8 * k < 2048)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction =
      some (.base (.LD rd baseReg (BitVec.ofNat 12 (8 * k)))))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (kind : W3WordKind) (hwp : (W3Word.mk kind (baseIdx + k)).placed cfg)
    (hptr : s.getReg baseReg = (W3Word.mk kind baseIdx).address cfg heap) :
    let t := execInstrBr s (.LD rd baseReg (BitVec.ofNat 12 (8 * k)))
    Cps (bkzImage cfg) regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    t.mem = s.mem ∧
    t.getReg rd = w3Words ⟨kind, baseIdx + k⟩ ∧
    (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have haddr : s.getReg baseReg + signExtend12 (BitVec.ofNat 12 (8 * k)) =
      (W3Word.mk kind (baseIdx + k)).address cfg heap := by
    rw [hptr, signExtend12_ofNat_lt2048_w3 (8 * k) hk]
    unfold W3Word.address W3Word.offset
    rw [← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by dsimp only; omega)
  have hcps := load_step_at (whole := bkzImage cfg) (regions := regions) hb rd baseReg
    (BitVec.ofNat 12 (8 * k)) hcode s hpc (by rw [haddr]; exact acc.w3Word ⟨kind, baseIdx + k⟩ hwp)
  refine ⟨hcps, ?_, (by simp only [execInstrBr, setPC_mem, setReg_mem]), ?_, ?_⟩
  · change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1
  · simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd,
      haddr, realizes.w3WordVal ⟨kind, baseIdx + k⟩ hwp]
  · intro r hne
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]

theorem w3_store_word_off {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap baseIdx k : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : idx < 2 ^ 40) (baseReg rs : Reg) (hk : 8 * k < 2048)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction =
      some (.base (.SD baseReg rs (BitVec.ofNat 12 (8 * k)))))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (kind : W3WordKind) (hwp : (W3Word.mk kind (baseIdx + k)).placed cfg)
    (hptr : s.getReg baseReg = (W3Word.mk kind baseIdx).address cfg heap) :
    let t := execInstrBr s (.SD baseReg rs (BitVec.ofNat 12 (8 * k)))
    Cps (bkzImage cfg) regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    W3Realizes cfg t heap live w3Live cells w3Cells words
      (updateMap w3Words ⟨kind, baseIdx + k⟩ (s.getReg rs)) ∧
    ControlFrame s t heap ∧
    (∀ r, t.getReg r = s.getReg r) := by
  have haddr : s.getReg baseReg + signExtend12 (BitVec.ofNat 12 (8 * k)) =
      (W3Word.mk kind (baseIdx + k)).address cfg heap := by
    rw [hptr, signExtend12_ofNat_lt2048_w3 (8 * k) hk]
    unfold W3Word.address W3Word.offset
    rw [← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by dsimp only; omega)
  have hcps := store_step_at (whole := bkzImage cfg) (regions := regions) hb baseReg rs
    (BitVec.ofNat 12 (8 * k)) hcode s hpc (by rw [haddr]; exact acc.w3Word ⟨kind, baseIdx + k⟩ hwp)
  have hframe : ∀ addr, addr ≠ (W3Word.mk kind (baseIdx + k)).address cfg heap →
      (execInstrBr s (.SD baseReg rs (BitVec.ofNat 12 (8 * k)))).getMem addr = s.getMem addr := by
    intro addr hne
    simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, haddr]
    simp [hne]
  have hval : (execInstrBr s (.SD baseReg rs (BitVec.ofNat 12 (8 * k)))).getMem
      ((W3Word.mk kind (baseIdx + k)).address cfg heap) = s.getReg rs := by
    simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, haddr,
      beq_self_eq_true, ↓reduceIte]
  refine ⟨hcps, ?_,
    realizes.of_outside_w3Word acc.space ⟨kind, baseIdx + k⟩ hwp (s.getReg rs) hval hframe,
    controlFrame_of_outside_w3Word acc.space ⟨kind, baseIdx + k⟩ hwp hframe, fun _ => rfl⟩
  change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1

theorem w3_load_word {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : idx < 2 ^ 40) (rd baseReg : Reg) (hrd : rd ≠ .x0)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction = some (.base (.LD rd baseReg 0)))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (w : W3Word) (hwp : w.placed cfg) (hptr : s.getReg baseReg = w.address cfg heap) :
    let t := execInstrBr s (.LD rd baseReg 0)
    Cps (bkzImage cfg) regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    t.mem = s.mem ∧
    t.getReg rd = w3Words w ∧
    (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  cases w with | mk kind idxW =>
  have h0 : BitVec.ofNat 12 (8 * 0) = (0 : BitVec 12) := rfl
  have h := w3_load_word_off (k := 0) (baseIdx := idxW) hb rd baseReg hrd (by decide)
    (by rwa [h0]) s hpc realizes acc kind (by simpa only [Nat.add_zero] using hwp) hptr
  simpa only [h0, Nat.add_zero] using h

theorem w3_store_word {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : idx < 2 ^ 40) (baseReg rs : Reg)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction = some (.base (.SD baseReg rs 0)))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (w : W3Word) (hwp : w.placed cfg) (hptr : s.getReg baseReg = w.address cfg heap) :
    let t := execInstrBr s (.SD baseReg rs 0)
    Cps (bkzImage cfg) regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    W3Realizes cfg t heap live w3Live cells w3Cells words (updateMap w3Words w (s.getReg rs)) ∧
    ControlFrame s t heap ∧
    (∀ r, t.getReg r = s.getReg r) := by
  cases w with | mk kind idxW =>
  have h0 : BitVec.ofNat 12 (8 * 0) = (0 : BitVec 12) := rfl
  have h := w3_store_word_off (k := 0) (baseIdx := idxW) hb baseReg rs (by decide)
    (by rwa [h0]) s hpc realizes acc kind (by simpa only [Nat.add_zero] using hwp) hptr
  simpa only [h0, Nat.add_zero] using h

theorem w3_store_bkzWord {cfg : BkzConfig} {regions : Option MemoryRegions} {idx heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : idx < 2 ^ 40) (baseReg rs : Reg)
    (hcode : ((bkzImage cfg).code[idx]?).bind decodeInstruction = some (.base (.SD baseReg rs 0)))
    (s : State) (hpc : s.pc = pcAt idx)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (w : BkzWord) (hwp : w.placed cfg) (hptr : s.getReg baseReg = w.address cfg heap) :
    let t := execInstrBr s (.SD baseReg rs 0)
    Cps (bkzImage cfg) regions s t 1 1 ∧
    t.pc = pcAt (idx + 1) ∧
    W3Realizes cfg t heap live w3Live cells w3Cells (updateMap words w (s.getReg rs)) w3Words ∧
    ControlFrame s t heap ∧
    (∀ r, t.getReg r = s.getReg r) := by
  have haddr : s.getReg baseReg + signExtend12 (0 : BitVec 12) = w.address cfg heap := by
    rw [hptr]; simp [signExtend12]
  have hcps := store_step_at (whole := bkzImage cfg) (regions := regions) hb baseReg rs 0
    hcode s hpc (by rw [haddr]; exact acc.toBkz.bkzWord w hwp)
  have hframe : ∀ addr, addr ≠ w.address cfg heap →
      (execInstrBr s (.SD baseReg rs 0)).getMem addr = s.getMem addr := by
    intro addr hne
    simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, haddr]
    simp [hne]
  have hval : (execInstrBr s (.SD baseReg rs 0)).getMem (w.address cfg heap) = s.getReg rs := by
    simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, haddr,
      beq_self_eq_true, ↓reduceIte]
  have htot := totalScratchBytes_le_w3Total cfg
  have hsp := acc.space
  refine ⟨hcps, ?_, realizes.of_outside_bkzWord acc.space w hwp (s.getReg rs) hval hframe,
    controlFrame_of_outside_word (by omega) w hwp hframe, fun _ => rfl⟩
  change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1

/-! ## Section 8: Unified `W3AnyCell` Leaf Call Wrappers -/

structure W3CallResult (cfg : BkzConfig) (regions : Option MemoryRegions) (caller heap : Nat)
    (s t : State) (live : BkzCell → Prop) (w3Live : W3Cell → Prop)
    (cells : AnyCell → Int) (w3Cells : W3Cell → Int)
    (words : BkzWord → Word) (w3Words : W3Word → Word)
    (steps cycles : Nat) : Prop where
  execution : Cps (bkzImage cfg) regions s t steps cycles
  pc : t.pc = pcAt (caller + 1)
  realizes : W3Realizes cfg t heap live w3Live cells w3Cells words w3Words
  controls : ControlFrame s t heap
  registers : ∀ r, r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r

/-- 1. `LEAF_SET_SMALL` (`3025`) on any `target : W3AnyCell`. -/
theorem w3_call_set_small {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_SET_SMALL))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (target : W3AnyCell) (htp : target.placed cfg)
    (hptr : s.getReg .x20 = target.pointer cfg heap)
    (hdig : Digit32.Digit (s.getReg .x10)) :
    ∃ t, W3CallResult cfg regions caller heap s t
      (addLiveBkz live target) (addLiveW3 w3Live target)
      (updateBkzCells cells target (s.getReg .x10).toNat)
      (updateW3Cells w3Cells target (s.getReg .x10).toNat) words w3Words 6 6 ∧
      t.getReg .x20 = target.pointer cfg heap := by
  let off := jalOff caller LEAF_SET_SMALL
  let entered := CallExecution.callState off s
  have henc_pc : entered.pc = pcAt LEAF_SET_SMALL :=
    CallExecution.call_pc off s caller LEAF_SET_SMALL hpc (pcAt_add_jalOff hb (by unfold LEAF_SET_SMALL; decide))
  have hsafe : Safe (bkzImage cfg) regions CellSetSmall64.block entered := by
    have h0 := FixedMemorySafety.pure_ok (bkzImage cfg) regions entered (.ADDI .x2 .x0 1) rfl
    let t1 := execInstrBr entered (.ADDI .x2 .x0 1)
    have hp1 : t1.getReg .x20 = target.pointer cfg heap := hptr
    have hm16 : target.pointer cfg heap + signExtend12 (-16 : BitVec 12) = target.pointer cfg heap - 16 := by
      rw [BitVec.sub_eq_add_neg]; rfl
    have hm8 : target.pointer cfg heap + signExtend12 (-8 : BitVec 12) = target.pointer cfg heap - 8 := by
      rw [BitVec.sub_eq_add_neg]; rfl
    have hm0 : target.pointer cfg heap + signExtend12 (0 : BitVec 12) = atOffset (target.pointer cfg heap) 0 := by
      simp [signExtend12, atOffset]
    have hl := acc.w3AnyCell_length target htp
    have hs := acc.w3AnyCell_sign target htp
    have hd := acc.w3AnyCell_digit target htp 0 (target.capacity_pos cfg)
    have h1 : instructionMemoryAllowed regions (bkzImage cfg) t1 (.base (.SD .x20 .x2 (-16))) = true ∧
        ordinaryStep t1 (.base (.SD .x20 .x2 (-16))) = some (execInstrBr t1 (.SD .x20 .x2 (-16))) := by
      refine ⟨?_, ?_⟩
      · cases regions with
        | none => rfl
        | some r => change MemoryCopy.allows (some r) (bkzImage cfg) (t1.getReg .x20 + signExtend12 (-16)) true = true
                    rw [hp1, hm16]; exact hl.2.1
      · change (if accessValid (t1.getReg .x20 + signExtend12 (-16)) 8 then some _ else none) = _
        rw [hp1, hm16, hl.2.2]; rfl
    let t2 := execInstrBr t1 (.SD .x20 .x2 (-16))
    have h2 : instructionMemoryAllowed regions (bkzImage cfg) t2 (.base (.SD .x20 .x0 (-8))) = true ∧
        ordinaryStep t2 (.base (.SD .x20 .x0 (-8))) = some (execInstrBr t2 (.SD .x20 .x0 (-8))) := by
      have hp2 : t2.getReg .x20 = target.pointer cfg heap := hptr
      refine ⟨?_, ?_⟩
      · cases regions with
        | none => rfl
        | some r => change MemoryCopy.allows (some r) (bkzImage cfg) (t2.getReg .x20 + signExtend12 (-8)) true = true
                    rw [hp2, hm8]; exact hs.2.1
      · change (if accessValid (t2.getReg .x20 + signExtend12 (-8)) 8 then some _ else none) = _
        rw [hp2, hm8, hs.2.2]; rfl
    let t3 := execInstrBr t2 (.SD .x20 .x0 (-8))
    have h3 : instructionMemoryAllowed regions (bkzImage cfg) t3 (.base (.SD .x20 .x10 0)) = true ∧
        ordinaryStep t3 (.base (.SD .x20 .x10 0)) = some (execInstrBr t3 (.SD .x20 .x10 0)) := by
      have hp3 : t3.getReg .x20 = target.pointer cfg heap := hptr
      refine ⟨?_, ?_⟩
      · cases regions with
        | none => rfl
        | some r => change MemoryCopy.allows (some r) (bkzImage cfg) (t3.getReg .x20 + signExtend12 0) true = true
                    rw [hp3, hm0]; exact hd.2.1
      · change (if accessValid (t3.getReg .x20 + signExtend12 0) 8 then some _ else none) = _
        rw [hp3, hm0, hd.2.2]; rfl
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, trivial⟩
  let leaf := CellSetSmall64.state entered
  have hleaf_cps : ∀ fuel, execute (bkzImage cfg) (4 + fuel) entered regions =
      (execute (bkzImage cfg) fuel leaf regions).charge 4 :=
    fun fuel => CellSetSmall64.run_at (bkzImage cfg) LEAF_SET_SMALL (by unfold LEAF_SET_SMALL; decide)
      (leaf_set_small_placed cfg) entered henc_pc fuel regions hsafe
  have hleaf_pc : leaf.pc = pcAt (LEAF_SET_SMALL + 4) := by
    rw [CellSetSmall64.state_pc, henc_pc]; exact pc_add LEAF_SET_SMALL 4
  have hframe : ∀ addr,
      (∀ i < target.capacity cfg, addr ≠ atOffset (target.pointer cfg heap) i) →
      addr ≠ target.pointer cfg heap - 16 → addr ≠ target.pointer cfg heap - 8 →
      leaf.getMem addr = entered.getMem addr := by
    intro addr hd hl hs
    have h0 := hd 0 (target.capacity_pos cfg)
    simp only [atOffset, Nat.mul_zero, BitVec.add_zero] at h0
    exact CellSetSmall64.state_frame entered addr
      (by rw [show entered.getReg .x20 = target.pointer cfg heap from hptr]; exact h0)
      (by rw [show entered.getReg .x20 = target.pointer cfg heap from hptr]; exact hs)
      (by rw [show entered.getReg .x20 = target.pointer cfg heap from hptr]; exact hl)
  have hreal_leaf := (realizes.of_mem_eq rfl).of_outside_w3AnyCell acc.space target htp
    (((s.getReg .x10).toNat : Int))
    (by have hv := CellSetSmall64.state_valid entered (target.capacity cfg) (target.capacity_pos cfg) hdig
        rwa [show entered.getReg .x20 = target.pointer cfg heap from hptr] at hv)
    (by have hv := CellSetSmall64.state_value entered
        rw [show entered.getReg .x20 = target.pointer cfg heap from hptr] at hv
        exact hv)
    hframe
  refine ⟨CallExecution.returnState leaf, ⟨?_, ?_, hreal_leaf.of_mem_eq rfl, ?_, ?_⟩, ?_⟩
  · exact CallExecution.call_at (bkzImage cfg) caller (LEAF_SET_SMALL + 4) (by omega)
      (by unfold LEAF_SET_SMALL; decide) off hcall (leaf_set_small_return cfg) s leaf hpc 4 4 regions
      hleaf_cps hleaf_pc
  · exact CallExecution.call_return_pc off s leaf caller hpc (CellSetSmall64.state_register entered .x1 (by decide))
  · exact CellControl64.call_frame off (controlFrame_of_outside_w3AnyCell acc.space target htp hframe)
  · intro r hr
    have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl <;> decide
    have hne2 : r ≠ .x2 := by rcases hr with rfl | rfl <;> decide
    exact CallExecution.call_preserved_register off s leaf r hne1 (CellSetSmall64.state_register entered r hne2)
  · exact (CallExecution.call_preserved_register off s leaf .x20 (by decide)
      (CellSetSmall64.state_register entered .x20 (by decide))).trans hptr

/-- 2. `LEAF_COPY` (`3052`) between ANY two distinct `W3AnyCell`s (`src` live, `dst` write-only). -/
theorem w3_call_copy {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_COPY))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (src dst : W3AnyCell) (hsp : src.placed cfg) (hsl : W3IsLive live w3Live src)
    (hdp : dst.placed cfg) (hne : dst ≠ src)
    (hsrc : s.getReg .x18 = src.pointer cfg heap) (hdst : s.getReg .x20 = dst.pointer cfg heap)
    (count : Nat) (hlen : Digit32Cell.usedLength s (src.pointer cfg heap) = count)
    (hfits : count ≤ dst.capacity cfg) :
    ∃ t, W3CallResult cfg regions caller heap s t
      (addLiveBkz live dst) (addLiveW3 w3Live dst)
      (updateBkzCells cells dst (w3CellVal cells w3Cells src))
      (updateW3Cells w3Cells dst (w3CellVal cells w3Cells src)) words w3Words
      (6 * count + 8) (6 * count + 8) ∧
      t.getReg .x20 = dst.pointer cfg heap := by
  let off := jalOff caller LEAF_COPY
  let entered := CallExecution.callState off s
  have hent : W3Realizes cfg entered heap live w3Live cells w3Cells words w3Words := realizes.of_mem_eq rfl
  have henc_pc : entered.pc = Digit32SignedAdd.pcAt LEAF_COPY 0 := by
    simpa only [Digit32SignedAdd.pcAt, Nat.add_zero] using
      CallExecution.call_pc off s caller LEAF_COPY hpc (pcAt_add_jalOff hb (by unfold LEAF_COPY; decide))
  have hsv := (hent.cellValid_any src hsp hsl).1
  have hpos : 0 < count := by rw [← hlen]; exact hsv.positive
  have hsfits : count ≤ src.capacity cfg := by rw [← hlen]; exact hsv.fits
  have hcbound : count < 2 ^ 64 := by have := src.pointer_space cfg heap hsp acc.space; omega
  have hhead : Digit32CellCopy.HeaderAccess (bkzImage cfg) regions (src.pointer cfg heap) (dst.pointer cfg heap) := by
    intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact ⟨(acc.w3AnyCell_length src hsp).1, (acc.w3AnyCell_length dst hdp).2.1,
             (acc.w3AnyCell_length src hsp).2.2, (acc.w3AnyCell_length dst hdp).2.2⟩
    · exact ⟨(acc.w3AnyCell_sign src hsp).1, (acc.w3AnyCell_sign dst hdp).2.1,
             (acc.w3AnyCell_sign src hsp).2.2, (acc.w3AnyCell_sign dst hdp).2.2⟩
  have hacc : Digit32CellCopy.Access (bkzImage cfg) regions (src.pointer cfg heap) (dst.pointer cfg heap) count := by
    intro i hi
    have ar := acc.w3AnyCell_digit src hsp i (by omega)
    have dw := acc.w3AnyCell_digit dst hdp i (by omega)
    exact ⟨ar.1, dw.2.1, ar.2.2, dw.2.2⟩
  have hrun := Digit32CellCopy.run_cps (bkzImage cfg) regions LEAF_COPY (by unfold LEAF_COPY; decide)
    (leaf_copy_placed cfg) count hpos hcbound entered
    (by rw [show entered.getReg .x18 = src.pointer cfg heap from hsrc]; exact hlen) henc_pc
    (by rw [show entered.getReg .x18 = src.pointer cfg heap from hsrc,
            show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hhead)
    (by rw [show entered.getReg .x18 = src.pointer cfg heap from hsrc,
            show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hacc)
  let leaf := Digit32CellCopy.run count entered
  have hsep : Digit32CellCopy.CellAlias (entered.getReg .x20) (entered.getReg .x18) count := by
    rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst,
        show entered.getReg .x18 = src.pointer cfg heap from hsrc]
    exact dst.cellAlias_of_ne cfg heap src hdp hsp hne acc.space count hfits hsfits
  have hroom := dst.room_space cfg heap hdp acc.space count hfits
  have hframe : ∀ addr,
      (∀ i < dst.capacity cfg, addr ≠ atOffset (dst.pointer cfg heap) i) →
      addr ≠ dst.pointer cfg heap - 16 → addr ≠ dst.pointer cfg heap - 8 →
      leaf.getMem addr = entered.getMem addr := by
    intro addr hd hl hs
    apply Digit32CellCopy.run_frame count entered hsep addr
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; intro i hi; exact hd i (by omega)
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hl
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hs
  have hvalid_leaf : Digit32Cell.Valid leaf (dst.pointer cfg heap) (dst.capacity cfg) := by
    have hv := Digit32CellCopy.run_valid count (src.capacity cfg) (dst.capacity cfg) entered
      (by rw [show entered.getReg .x18 = src.pointer cfg heap from hsrc]; exact hsv)
      (by rw [show entered.getReg .x18 = src.pointer cfg heap from hsrc]; exact hlen)
      hfits hsep (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hroom.1)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hroom.2)
    rwa [show entered.getReg .x20 = dst.pointer cfg heap from hdst] at hv
  have hval_leaf : Digit32Cell.value leaf (dst.pointer cfg heap) = w3CellVal cells w3Cells src := by
    have hv := Digit32CellCopy.run_value count entered
      (by rw [show entered.getReg .x18 = src.pointer cfg heap from hsrc]; exact hlen)
      hsep (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hroom.1)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hroom.2)
    rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst,
        show entered.getReg .x18 = src.pointer cfg heap from hsrc] at hv
    exact hv.trans (hent.cellValid_any src hsp hsl).2
  have hreal_leaf := hent.of_outside_w3AnyCell acc.space dst hdp _ hvalid_leaf hval_leaf hframe
  refine ⟨CallExecution.returnState leaf, ⟨?_, ?_, hreal_leaf.of_mem_eq rfl, ?_, ?_⟩, ?_⟩
  · rw [show 6 * count + 8 = 6 * count + 6 + 2 by omega]
    exact CallExecution.call_at (bkzImage cfg) caller (LEAF_COPY + 12) (by omega)
      (by unfold LEAF_COPY; decide) off hcall (leaf_copy_return cfg) s leaf hpc
      (6 * count + 6) (6 * count + 6) regions hrun.1 hrun.2
  · exact CallExecution.call_return_pc off s leaf caller hpc (Digit32CellCopy.run_register count entered .x1 (by decide))
  · exact CellControl64.call_frame off (controlFrame_of_outside_w3AnyCell acc.space dst hdp hframe)
  · intro r hr
    have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl <;> decide
    exact CallExecution.call_preserved_register off s leaf r hne1
      (Digit32CellCopy.run_register count entered r (by rcases hr with rfl | rfl <;> decide))
  · exact (CallExecution.call_preserved_register off s leaf .x20 (by decide)
      (Digit32CellCopy.run_pointer count entered)).trans hdst

/-- 3. `LEAF_MUL` (`3065`) on ANY `a b dst : W3AnyCell` (`dst ≠ a`, `dst ≠ b`). -/
theorem w3_call_mul {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_MUL))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (a b dst : W3AnyCell) (hap : a.placed cfg) (hal : W3IsLive live w3Live a)
    (hbp : b.placed cfg) (hbl : W3IsLive live w3Live b) (hdp : dst.placed cfg)
    (hneA : dst ≠ a) (hneB : dst ≠ b)
    (ha : s.getReg .x18 = a.pointer cfg heap) (hb' : s.getReg .x19 = b.pointer cfg heap)
    (hd : s.getReg .x20 = dst.pointer cfg heap)
    (m n : Nat) (hm : Digit32Cell.usedLength s (a.pointer cfg heap) = m)
    (hn : Digit32Cell.usedLength s (b.pointer cfg heap) = n)
    (hfits : m + n ≤ dst.capacity cfg) :
    ∃ t steps cycles, W3CallResult cfg regions caller heap s t
      (addLiveBkz live dst) (addLiveW3 w3Live dst)
      (updateBkzCells cells dst (w3CellVal cells w3Cells a * w3CellVal cells w3Cells b))
      (updateW3Cells w3Cells dst (w3CellVal cells w3Cells a * w3CellVal cells w3Cells b))
      words w3Words steps cycles ∧
      steps ≤ cycles ∧ cycles ≤ 14 * m * n + 21 * m + 11 * n + 18 := by
  let off := jalOff caller LEAF_MUL
  let entered := CallExecution.callState off s
  have hent : W3Realizes cfg entered heap live w3Live cells w3Cells words w3Words := realizes.of_mem_eq rfl
  have henc_pc : entered.pc = pcAt LEAF_MUL :=
    CallExecution.call_pc off s caller LEAF_MUL hpc (pcAt_add_jalOff hb (by unfold LEAF_MUL; decide))
  have hav := (hent.cellValid_any a hap hal).1
  have hbv := (hent.cellValid_any b hbp hbl).1
  have hmp : 0 < m := by rw [← hm]; exact hav.positive
  have hnp : 0 < n := by rw [← hn]; exact hbv.positive
  have haf : m ≤ a.capacity cfg := by rw [← hm]; exact hav.fits
  have hbf : n ≤ b.capacity cfg := by rw [← hn]; exact hbv.fits
  have hmn : m + n < 2 ^ 64 := by have := dst.pointer_space cfg heap hdp acc.space; omega
  have ham : entered.getMem (entered.getReg .x18 - 16) = BitVec.ofNat 64 m := by
    rw [show entered.getReg .x18 = a.pointer cfg heap from ha]; exact CellArithmetic64.header_of_length entered _ m hm
  have hbn : entered.getMem (entered.getReg .x19 - 16) = BitVec.ofNat 64 n := by
    rw [show entered.getReg .x19 = b.pointer cfg heap from hb']; exact CellArithmetic64.header_of_length entered _ n hn
  have hrows : Digit32MultiplyRow.RowsAccess (bkzImage cfg) regions
      (a.pointer cfg heap) (b.pointer cfg heap) (dst.pointer cfg heap) m n := by
    intro i hi
    have ai := acc.w3AnyCell_digit a hap i (by omega)
    refine ⟨ai.1, ai.2.2, ?_, ?_⟩
    · intro j hj
      have bj := acc.w3AnyCell_digit b hbp j (by omega)
      have out := acc.w3AnyCell_digit dst hdp (i + j) (by omega)
      simpa only [atOffset, Digit32SignedAdd.Arithmetic.offset_add] using
        (show MemoryCopy.allows regions (bkzImage cfg) (atOffset (b.pointer cfg heap) j) false = true ∧
          MemoryCopy.allows regions (bkzImage cfg) (atOffset (dst.pointer cfg heap) (i + j)) false = true ∧
          MemoryCopy.allows regions (bkzImage cfg) (atOffset (dst.pointer cfg heap) (i + j)) true = true ∧
          accessValid (atOffset (b.pointer cfg heap) j) 8 = true ∧
          accessValid (atOffset (dst.pointer cfg heap) (i + j)) 8 = true from
          ⟨bj.1, out.1, out.2.1, bj.2.2, out.2.2⟩)
    · have out := acc.w3AnyCell_digit dst hdp (i + n) (by omega)
      simpa only [atOffset, Digit32SignedAdd.Arithmetic.offset_add] using out.2
  let leaf := Digit32FullMultiply.run m n entered
  have hleaf_cps : ∀ fuel, execute (bkzImage cfg) (Digit32FullMultiply.runSteps m n entered + fuel) entered regions =
      (execute (bkzImage cfg) fuel leaf regions).charge (Digit32FullMultiply.runCycles m n entered) :=
    fun fuel => Digit32FullMultiply.run_at (bkzImage cfg) LEAF_MUL (by unfold LEAF_MUL; decide)
      (leaf_mul_placed cfg) m n hmp hnp hmn entered ham hbn henc_pc fuel regions
      (by rw [show entered.getReg .x18 = a.pointer cfg heap from ha]
          exact ⟨(acc.w3AnyCell_length a hap).1, (acc.w3AnyCell_length a hap).2.2,
                 (acc.w3AnyCell_sign a hap).1, (acc.w3AnyCell_sign a hap).2.2⟩)
      (by rw [show entered.getReg .x19 = b.pointer cfg heap from hb']
          exact ⟨(acc.w3AnyCell_length b hbp).1, (acc.w3AnyCell_length b hbp).2.2,
                 (acc.w3AnyCell_sign b hbp).1, (acc.w3AnyCell_sign b hbp).2.2⟩)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact acc.w3AnyCell_write dst hdp _ hfits)
      (by rw [show entered.getReg .x18 = a.pointer cfg heap from ha,
              show entered.getReg .x19 = b.pointer cfg heap from hb',
              show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hrows)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact acc.w3AnyCell_read dst hdp _ hfits)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact (acc.w3AnyCell_length dst hdp).2.1)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact (acc.w3AnyCell_sign dst hdp).2.1)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact (acc.w3AnyCell_length dst hdp).2.2)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact (acc.w3AnyCell_sign dst hdp).2.2)
  have hleaf_pc : leaf.pc = pcAt (LEAF_MUL + 53) :=
    Digit32FullMultiply.run_pc m n hmp hnp hmn entered ham hbn LEAF_MUL henc_pc
  have hroom := dst.room_space cfg heap hdp acc.space (m + n) hfits
  have hapA : Digit32MultiplyRow.Apart (entered.getReg .x20) (m + n) (entered.getReg .x18) m := by
    rw [show entered.getReg .x20 = dst.pointer cfg heap from hd,
        show entered.getReg .x18 = a.pointer cfg heap from ha]
    exact dst.digits_apart cfg heap a hdp hap hneA acc.space (m + n) m hfits haf
  have hapB : Digit32MultiplyRow.Apart (entered.getReg .x20) (m + n) (entered.getReg .x19) n := by
    rw [show entered.getReg .x20 = dst.pointer cfg heap from hd,
        show entered.getReg .x19 = b.pointer cfg heap from hb']
    exact dst.digits_apart cfg heap b hdp hbp hneB acc.space (m + n) n hfits hbf
  have hdigA : Digit32.Digits (entered.readWords (entered.getReg .x18) m) := by
    rw [show entered.getReg .x18 = a.pointer cfg heap from ha, ← hm]; exact hav.digits
  have hdigB : Digit32.Digits (entered.readWords (entered.getReg .x19) n) := by
    rw [show entered.getReg .x19 = b.pointer cfg heap from hb', ← hn]; exact hbv.digits
  have hvalid_leaf : Digit32Cell.Valid leaf (dst.pointer cfg heap) (dst.capacity cfg) := by
    have hv := Digit32FullMultiply.run_valid m n (dst.capacity cfg) hmp hnp hmn hfits entered ham hbn
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hroom.1)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hroom.2)
      hapA hapB hdigA hdigB
    rwa [show entered.getReg .x20 = dst.pointer cfg heap from hd] at hv
  have hval_leaf : Digit32Cell.value leaf (dst.pointer cfg heap) =
      w3CellVal cells w3Cells a * w3CellVal cells w3Cells b := by
    have hv := Digit32FullMultiply.run_value m n hmp hnp hmn entered ham hbn
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hroom.1)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hroom.2)
      hapA hapB hdigA hdigB
    rw [show entered.getReg .x20 = dst.pointer cfg heap from hd,
        show entered.getReg .x18 = a.pointer cfg heap from ha,
        show entered.getReg .x19 = b.pointer cfg heap from hb'] at hv
    rw [hv, (hent.cellValid_any a hap hal).2, (hent.cellValid_any b hbp hbl).2]
  have hframe : ∀ addr,
      (∀ i < dst.capacity cfg, addr ≠ atOffset (dst.pointer cfg heap) i) →
      addr ≠ dst.pointer cfg heap - 16 → addr ≠ dst.pointer cfg heap - 8 →
      leaf.getMem addr = entered.getMem addr := by
    intro addr hout hl hs
    apply Digit32FullMultiply.run_frame m n (by omega) entered ham hbn
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hroom.2) hapB addr
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; intro i hi; exact hout i (by omega)
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hl
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hs
  have hreal_leaf := hent.of_outside_w3AnyCell acc.space dst hdp _ hvalid_leaf hval_leaf hframe
  refine ⟨CallExecution.returnState leaf,
    Digit32FullMultiply.runSteps m n entered + 2,
    Digit32FullMultiply.runCycles m n entered + 2,
    ⟨?_, ?_, hreal_leaf.of_mem_eq rfl, ?_, ?_⟩, ?_, ?_⟩
  · exact CallExecution.call_at (bkzImage cfg) caller (LEAF_MUL + 53) (by omega)
      (by unfold LEAF_MUL; decide) off hcall (leaf_mul_return cfg) s leaf hpc _ _ regions hleaf_cps hleaf_pc
  · exact CallExecution.call_return_pc off s leaf caller hpc
      (Digit32FullMultiply.run_register m n entered .x1 (Or.inl rfl))
  · exact CellControl64.call_frame off (controlFrame_of_outside_w3AnyCell acc.space dst hdp hframe)
  · intro r hr
    have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl <;> decide
    exact CallExecution.call_preserved_register off s leaf r hne1
      (Digit32FullMultiply.run_register m n entered r (Or.inr hr))
  · have := Digit32FullMultiply.steps_le_cycles m n entered; omega
  · have := Digit32FullMultiply.cycles_bound m n (by omega) entered; omega

/-- 4. `LEAF_ADD` (`3119`) / `LEAF_SUB` (`3121`) on ANY `a b dst : W3AnyCell`. -/
theorem w3_call_add_sub {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (subtract : Bool) (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller (if subtract then LEAF_SUB else LEAF_ADD)))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (a b dst : W3AnyCell) (hap : a.placed cfg) (hal : W3IsLive live w3Live a)
    (hbp : b.placed cfg) (hbl : W3IsLive live w3Live b) (hdp : dst.placed cfg)
    (hneA : dst ≠ a) (hneB : dst ≠ b)
    (ha : s.getReg .x18 = a.pointer cfg heap) (hb' : s.getReg .x19 = b.pointer cfg heap)
    (hd : s.getReg .x20 = dst.pointer cfg heap)
    (m n : Nat) (hm : Digit32Cell.usedLength s (a.pointer cfg heap) = m)
    (hn : Digit32Cell.usedLength s (b.pointer cfg heap) = n)
    (hfits : max m n + 1 ≤ dst.capacity cfg) :
    ∃ t cycles, W3CallResult cfg regions caller heap s t
      (addLiveBkz live dst) (addLiveW3 w3Live dst)
      (updateBkzCells cells dst (if subtract then w3CellVal cells w3Cells a - w3CellVal cells w3Cells b
        else w3CellVal cells w3Cells a + w3CellVal cells w3Cells b))
      (updateW3Cells w3Cells dst (if subtract then w3CellVal cells w3Cells a - w3CellVal cells w3Cells b
        else w3CellVal cells w3Cells a + w3CellVal cells w3Cells b))
      words w3Words cycles cycles ∧
      cycles ≤ 26 * max m n + 82 := by
  let tgt := if subtract then LEAF_SUB else LEAF_ADD
  have htgt : tgt = LEAF_ADD + Digit32SignedAdd.Dispatch.entryIndex subtract := by
    cases subtract <;> rfl
  let off := jalOff caller tgt
  let entered := CallExecution.callState off s
  have hent : W3Realizes cfg entered heap live w3Live cells w3Cells words w3Words := realizes.of_mem_eq rfl
  have henc_pc : entered.pc = Digit32SignedAdd.pcAt LEAF_ADD (Digit32SignedAdd.Dispatch.entryIndex subtract) := by
    have htgt_lt : tgt < 2 ^ 18 := by
      change (if subtract then LEAF_SUB else LEAF_ADD) < 2 ^ 18
      unfold LEAF_ADD LEAF_SUB; cases subtract <;> decide
    have hpc_tgt := CallExecution.call_pc off s caller tgt hpc (pcAt_add_jalOff hb htgt_lt)
    rw [htgt] at hpc_tgt; exact hpc_tgt
  have hav := (hent.cellValid_any a hap hal).1
  have hbv := (hent.cellValid_any b hbp hbl).1
  have haf : m ≤ a.capacity cfg := by rw [← hm]; exact hav.fits
  have hbf : n ≤ b.capacity cfg := by rw [← hn]; exact hbv.fits
  have hga := a.room_space cfg heap hap acc.space m haf
  have hgb := b.room_space cfg heap hbp acc.space n hbf
  have hgd := dst.room_space cfg heap hdp acc.space (max m n + 1) hfits
  have hinput : Digit32SignedAdd.Dispatch.Input (bkzImage cfg) regions LEAF_ADD subtract entered m n
      (Digit32Cell.sign entered (a.pointer cfg heap)) (Digit32Cell.sign entered (b.pointer cfg heap)) := by
    refine ⟨henc_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hm]; exact hav.positive
    · rw [← hn]; exact hbv.positive
    · rw [show entered.getReg .x18 = a.pointer cfg heap from ha]; exact CellArithmetic64.header_of_length entered _ m hm
    · rw [show entered.getReg .x19 = b.pointer cfg heap from hb']; exact CellArithmetic64.header_of_length entered _ n hn
    · rw [show entered.getReg .x18 = a.pointer cfg heap from ha]; exact CellInputs64.sign_word entered _ _ hav
    · rw [show entered.getReg .x19 = b.pointer cfg heap from hb']; exact CellInputs64.sign_word entered _ _ hbv
    · rw [show entered.getReg .x18 = a.pointer cfg heap from ha]; exact hga.1
    · rw [show entered.getReg .x19 = b.pointer cfg heap from hb']; exact hgb.1
    · rw [show entered.getReg .x18 = a.pointer cfg heap from ha]; exact hga.2
    · rw [show entered.getReg .x19 = b.pointer cfg heap from hb']; exact hgb.2
    · rw [show entered.getReg .x18 = a.pointer cfg heap from ha]; exact acc.w3AnyCell_read a hap m haf
    · rw [show entered.getReg .x19 = b.pointer cfg heap from hb']; exact acc.w3AnyCell_read b hbp n hbf
    · rw [show entered.getReg .x18 = a.pointer cfg heap from ha]; exact acc.w3AnyCell_headers a hap
    · rw [show entered.getReg .x19 = b.pointer cfg heap from hb']; exact acc.w3AnyCell_headers b hbp
    · rw [show entered.getReg .x18 = a.pointer cfg heap from ha, ← hm]; exact hav.digits
    · rw [show entered.getReg .x19 = b.pointer cfg heap from hb', ← hn]; exact hbv.digits
    · rw [show entered.getReg .x18 = a.pointer cfg heap from ha, ← hm]; exact hav.canonical
    · rw [show entered.getReg .x19 = b.pointer cfg heap from hb', ← hn]; exact hbv.canonical
  have houtput : Digit32SignedAdd.Dispatch.OutputInput (bkzImage cfg) regions entered m n (dst.capacity cfg) := by
    refine ⟨hfits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := dst.pointer_space cfg heap hdp acc.space; omega
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hgd.1
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hgd.2
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd, show entered.getReg .x18 = a.pointer cfg heap from ha]
      exact dst.add_apart cfg heap a hdp hap hneA acc.space _ _ hfits haf
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd, show entered.getReg .x19 = b.pointer cfg heap from hb']
      exact dst.add_apart cfg heap b hdp hbp hneB acc.space _ _ hfits hbf
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact acc.w3AnyCell_write dst hdp _ hfits
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact acc.w3AnyCell_read dst hdp _ hfits
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact (acc.w3AnyCell_length dst hdp).2.1
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact (acc.w3AnyCell_sign dst hdp).2.1
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact (acc.w3AnyCell_length dst hdp).2.2
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact (acc.w3AnyCell_sign dst hdp).2.2
  obtain ⟨leaf, leafCycles, hcomp⟩ := Digit32SignedAdd.callable (bkzImage cfg) regions LEAF_ADD subtract
    (by unfold LEAF_ADD; decide) (leaf_add_placed cfg) entered m n (dst.capacity cfg) _ _ hinput houtput
  have hval_leaf : Digit32Cell.value leaf (dst.pointer cfg heap) =
      if subtract then w3CellVal cells w3Cells a - w3CellVal cells w3Cells b
      else w3CellVal cells w3Cells a + w3CellVal cells w3Cells b := by
    have hv := hcomp.value
    rw [show entered.getReg .x20 = dst.pointer cfg heap from hd] at hv
    unfold Digit32SignedAdd.Dispatch.expected at hv
    rw [show entered.getReg .x18 = a.pointer cfg heap from ha,
        show entered.getReg .x19 = b.pointer cfg heap from hb',
        (hent.cellValid_any a hap hal).2, (hent.cellValid_any b hbp hbl).2] at hv
    exact hv
  have hvalid_leaf : Digit32Cell.Valid leaf (dst.pointer cfg heap) (dst.capacity cfg) := by
    have hv := hcomp.valid
    rwa [show entered.getReg .x20 = dst.pointer cfg heap from hd] at hv
  have hframe : ∀ addr,
      (∀ i < dst.capacity cfg, addr ≠ atOffset (dst.pointer cfg heap) i) →
      addr ≠ dst.pointer cfg heap - 16 → addr ≠ dst.pointer cfg heap - 8 →
      leaf.getMem addr = entered.getMem addr := by
    intro addr hout hl hs
    apply hcomp.frame addr
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; intro i hi; exact hout i (by omega)
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hl
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hs
  have hreal_leaf := hent.of_outside_w3AnyCell acc.space dst hdp _ hvalid_leaf hval_leaf hframe
  refine ⟨CallExecution.returnState leaf, leafCycles + 2, ⟨?_, ?_, hreal_leaf.of_mem_eq rfl, ?_, ?_⟩, ?_⟩
  · exact CallExecution.call_at (bkzImage cfg) caller (LEAF_ADD + 121) (by omega)
      (by unfold LEAF_ADD; decide) off hcall (leaf_add_return cfg) s leaf hpc leafCycles leafCycles regions
      hcomp.execution hcomp.pc
  · exact CallExecution.call_return_pc off s leaf caller hpc (hcomp.reserved .x1 (Or.inl rfl))
  · exact CellControl64.call_frame off (controlFrame_of_outside_w3AnyCell acc.space dst hdp hframe)
  · intro r hr
    have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl <;> decide
    exact CallExecution.call_preserved_register off s leaf r hne1 (hcomp.reserved r (Or.inr hr))
  · have := hcomp.cycleBound; omega

/-- 5. `LEAF_FLOOR` (`3241`) from base `a b : Cell` into any `dst : W3Cell` (for `blk36`!). -/
theorem w3_call_floor_to_w3 {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_FLOOR))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (a b : Cell) (dst : W3Cell) (hap : a.placed) (hbp : b.placed) (hdp : dst.placed cfg)
    (ha : s.getReg .x18 = a.pointer heap) (hb' : s.getReg .x19 = b.pointer heap)
    (hd : s.getReg .x20 = dst.pointer cfg heap) (hwk : s.getReg .x17 = BitVec.ofNat 64 (heap + 512))
    (n m : Nat) (hn : Digit32Cell.usedLength s (a.pointer heap) = n)
    (hm : Digit32Cell.usedLength s (b.pointer heap) = m)
    (hfits : n ≤ dst.kind.capacity cfg) (hpos : 0 < cells (.base b)) :
    ∃ t steps cycles, W3CallResult cfg regions caller heap s t live (addLiveW3 w3Live (.w3 dst))
      cells (updateMap w3Cells dst ((cells (.base a)).fdiv (cells (.base b)))) words w3Words steps cycles ∧
      steps ≤ Digit32Floor.budget n m + 2 ∧ cycles ≤ Digit32Floor.budget n m + 2 := by
  let off := jalOff caller LEAF_FLOOR
  let entered := CallExecution.callState off s
  have hent : W3Realizes cfg entered heap live w3Live cells w3Cells words w3Words := realizes.of_mem_eq rfl
  have htot := totalScratchBytes_le_w3Total cfg
  have hbs : heap + scratchBytes ≤ 2 ^ 64 := by
    have := acc.space; have := scratchBytes_le_total cfg; omega
  have henc_pc : entered.pc = Digit32FloorEntry.pcAt LEAF_FLOOR 0 := by
    simpa only [Digit32FloorEntry.pcAt, Nat.add_zero] using
      CallExecution.call_pc off s caller LEAF_FLOOR hpc (pcAt_add_jalOff hb (by unfold LEAF_FLOOR; decide))
  have hav := (hent.bkz.cellValid (.base a) hap trivial).1
  have hbv := (hent.bkz.cellValid (.base b) hbp trivial).1
  have an : n ≤ a.kind.capacity := by rw [← hn]; exact hav.fits
  have bm : m ≤ b.kind.capacity := by rw [← hm]; exact hbv.fits
  have ag := CellPorts64.room_space a hap hbs n an
  have bg := CellPorts64.room_space b hbp hbs m bm
  have out := (W3AnyCell.w3 dst).room_space cfg heap hdp acc.space n hfits
  have ports := acc.toBkz.toBase
  have hout_dst : Digit32FloorGeometry.OutsideScratch (heap + 512) (dst.pointer cfg heap) n := by
    intro i hi
    rw [dst.word_digit, ← dst.word_header]
    exact dst.outside_floor cfg heap hdp acc.space (i + 2) (by omega)
  have hinput : Digit32FloorEntry.Input (bkzImage cfg) regions LEAF_FLOOR entered (heap + 512) n m
      (Digit32Cell.sign entered (a.pointer heap)) := by
    refine ⟨henc_pc, hwk, ports.floor_fits hbs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ports.floor, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hn]; exact hav.positive
    · rw [← hm]; exact hbv.positive
    · exact an.trans (CellPorts64.capacity_bound a.kind)
    · exact bm.trans (CellPorts64.capacity_bound b.kind)
    · rw [Digit32FloorEntry.inputN, show entered.getReg .x18 = a.pointer heap from ha]
      exact CellArithmetic64.header_of_length entered _ n hn
    · rw [Digit32FloorEntry.inputM, show entered.getReg .x19 = b.pointer heap from hb']
      exact CellArithmetic64.header_of_length entered _ m hm
    · rw [Digit32FloorEntry.inputSign, show entered.getReg .x18 = a.pointer heap from ha]; rfl
    · rw [show entered.getReg .x18 = a.pointer heap from ha]; exact ag.2
    · rw [show entered.getReg .x19 = b.pointer heap from hb']; exact bg.2
    · rw [show entered.getReg .x18 = a.pointer heap from ha]; exact ports.read a hap n an
    · rw [show entered.getReg .x19 = b.pointer heap from hb']; exact ports.read b hbp m bm
    · rw [show entered.getReg .x18 = a.pointer heap from ha]; exact ⟨(ports.length a hap).1, (ports.length a hap).2.2⟩
    · rw [show entered.getReg .x19 = b.pointer heap from hb']; exact ⟨(ports.length b hbp).1, (ports.length b hbp).2.2⟩
    · rw [show entered.getReg .x18 = a.pointer heap from ha]; exact ⟨(ports.sign a hap).1, (ports.sign a hap).2.2⟩
    · rw [show entered.getReg .x18 = a.pointer heap from ha]; exact CellPorts64.outside_floor a hap hbs n an
    · rw [show entered.getReg .x19 = b.pointer heap from hb']; exact CellPorts64.outside_floor b hbp hbs m bm
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd, show entered.getReg .x18 = a.pointer heap from ha]
      intro i hi
      have hne := (W3AnyCell.w3 dst).digits_apart cfg heap (.base a) hdp hap (by intro h; cases h) acc.space 1 n
        (dst.kind.capacity_pos cfg) an 0 (by decide) i hi
      simpa only [atOffset, W3AnyCell.pointer, W3AnyCell.base, AnyCell.pointer, Nat.mul_zero,
        show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hne
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd, show entered.getReg .x19 = b.pointer heap from hb']
      intro i hi
      have hne := (W3AnyCell.w3 dst).digits_apart cfg heap (.base b) hdp hbp (by intro h; cases h) acc.space 1 m
        (dst.kind.capacity_pos cfg) bm 0 (by decide) i hi
      simpa only [atOffset, W3AnyCell.pointer, W3AnyCell.base, AnyCell.pointer, Nat.mul_zero,
        show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hne
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact out.1
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact out.2
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hout_dst
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact acc.w3AnyCell_read (.w3 dst) hdp n hfits
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact acc.w3AnyCell_write (.w3 dst) hdp n hfits
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact (acc.w3AnyCell_length (.w3 dst) hdp).2
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact (acc.w3AnyCell_sign (.w3 dst) hdp).2
    · rw [show entered.getReg .x18 = a.pointer heap from ha, ← hn]; exact hav.digits
    · rw [show entered.getReg .x19 = b.pointer heap from hb', ← hm]; exact hbv.digits
    · rw [show entered.getReg .x18 = a.pointer heap from ha, ← hn]; exact hav.canonical
    · rw [show entered.getReg .x19 = b.pointer heap from hb', ← hm]; exact hbv.canonical
    · unfold Digit32FloorEntry.magnitudeD
      rw [show entered.getReg .x19 = b.pointer heap from hb']
      apply CellInputs64.magnitude_positive entered (b.pointer heap) m hm
      exact (hent.bkz.cellValid (.base b) hbp trivial).2.symm ▸ hpos
  obtain ⟨leaf, leafSteps, leafCycles, hcomp⟩ :=
    Digit32Floor.complete_at hinput (by unfold LEAF_FLOOR; decide) (leaf_floor_placed cfg)
  have hvalid_dst : Digit32Cell.Valid leaf (dst.pointer cfg heap) (dst.kind.capacity cfg) := by
    have hv := hcomp.valid
    rw [show entered.getReg .x20 = dst.pointer cfg heap from hd] at hv
    exact ⟨hv.positive, hv.fits.trans hfits, hv.digits, hv.canonical, hv.signBit⟩
  have hval_dst : Digit32Cell.value leaf (dst.pointer cfg heap) =
      (cells (.base a)).fdiv (cells (.base b)) := by
    have hdivPos : 0 < Digit32Cell.value entered (entered.getReg .x19) := by
      rw [show entered.getReg .x19 = b.pointer heap from hb']
      exact (hent.bkz.cellValid (.base b) hbp trivial).2.symm ▸ hpos
    have hv := hcomp.cell_value hinput hdivPos
    rw [show entered.getReg .x20 = dst.pointer cfg heap from hd,
        show entered.getReg .x18 = a.pointer heap from ha,
        show entered.getReg .x19 = b.pointer heap from hb'] at hv
    change Digit32Cell.value leaf (dst.pointer cfg heap) =
      (Digit32Cell.value entered ((AnyCell.base a).pointer cfg heap)).fdiv
        (Digit32Cell.value entered ((AnyCell.base b).pointer cfg heap)) at hv
    rw [(hent.bkz.cellValid (.base a) hap trivial).2,
        (hent.bkz.cellValid (.base b) hbp trivial).2] at hv
    exact hv
  have hframe_out : ∀ addr,
      (addr.toNat < heap + 512 ∨ heap + 512 + Digit32FloorGeometry.bytes ≤ addr.toNat) →
      addr ≠ dst.pointer cfg heap - 16 → addr ≠ dst.pointer cfg heap - 8 →
      (∀ j < n, addr ≠ atOffset (dst.pointer cfg heap) j) →
      leaf.getMem addr = entered.getMem addr := by
    intro addr hout hl hs hd'
    exact hcomp.frame addr hout
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hl)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hs)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hd]; exact hd')
  have hsp_bkz : heap + totalScratchBytes cfg ≤ 2 ^ 64 := by have := acc.space; omega
  have hreal_leaf : W3Realizes cfg leaf heap live (addLiveW3 w3Live (.w3 dst))
      cells (updateMap w3Cells dst ((cells (.base a)).fdiv (cells (.base b)))) words w3Words := by
    refine ⟨⟨fun ac hac hl => ?_, fun bw hbw => ?_⟩, fun c hcp hl => ?_, fun w hwp => ?_⟩
    · have hprior := hent.bkz.cellValid ac hac hl
      have hpres := cell_frame_preserves_live hprior.1 (fun i hi => by
        apply hframe_out
        · cases ac with
          | base c =>
            right
            dsimp only [AnyCell.wordAddress]
            rw [c.word_nat heap hac hbs i hi]
            have hcb := c.bounds hac
            unfold Digit32FloorGeometry.bytes at *; omega
          | bkz c =>
            right
            dsimp only [AnyCell.wordAddress]
            rw [c.word_nat cfg heap hac hsp_bkz i hi]
            have hcb := c.bounds cfg hac
            unfold Digit32FloorGeometry.bytes scratchBytes at *; omega
        · rw [← w3Cell_length_address]
          exact (W3AnyCell.bkz ac).words_apart cfg heap (.w3 dst) hac hdp (by intro h; cases h) acc.space i 0 hi (by omega)
        · rw [← w3Cell_sign_address]
          exact (W3AnyCell.bkz ac).words_apart cfg heap (.w3 dst) hac hdp (by intro h; cases h) acc.space i 1 hi (by omega)
        · intro j hj; rw [dst.word_digit]
          exact (W3AnyCell.bkz ac).words_apart cfg heap (.w3 dst) hac hdp (by intro h; cases h) acc.space i (j + 2) hi
            (by dsimp only [W3AnyCell.capacity]; omega))
      exact ⟨hpres.1, hpres.2.trans hprior.2⟩
    · have hf : leaf.getMem (bw.address cfg heap) = entered.getMem (bw.address cfg heap) := by
        apply hframe_out
        · right
          rw [bw.address_nat cfg heap hbw hsp_bkz]
          have hwb := bw.bounds cfg hbw
          unfold Digit32FloorGeometry.bytes scratchBytes at *; omega
        · rw [← w3Cell_length_address]
          exact (w3Cell_word_ne_bkzWord cfg heap dst bw hdp hbw acc.space 0 (by omega)).symm
        · rw [← w3Cell_sign_address]
          exact (w3Cell_word_ne_bkzWord cfg heap dst bw hdp hbw acc.space 1 (by omega)).symm
        · intro j hj; rw [dst.word_digit]
          exact (w3Cell_word_ne_bkzWord cfg heap dst bw hdp hbw acc.space (j + 2) (by omega)).symm
      exact hf.trans (hent.bkz.wordVal bw hbw)
    · by_cases hEq : c = dst
      · subst hEq; simp only [updateMap, ↓reduceIte]; exact ⟨hvalid_dst, hval_dst⟩
      · have hlOld : w3Live c := by
          rcases hl with h1 | rfl
          · exact h1
          · exact absurd rfl hEq
        have hprior := hent.w3CellValid c hcp hlOld
        have hpres := w3Cell_frame_preserves hprior.1 (fun i hi => by
          apply hframe_out
          · right
            rw [c.word_nat cfg heap hcp acc.space i hi]
            have hcb := c.bounds cfg hcp
            have hsc := scratchBytes_le_total cfg
            unfold Digit32FloorGeometry.bytes scratchBytes at *; omega
          · rw [← w3Cell_length_address]
            exact c.words_apart cfg heap dst hcp hdp hEq acc.space i 0 hi (by omega)
          · rw [← w3Cell_sign_address]
            exact c.words_apart cfg heap dst hcp hdp hEq acc.space i 1 hi (by omega)
          · intro j hj; rw [dst.word_digit]
            exact c.words_apart cfg heap dst hcp hdp hEq acc.space i (j + 2) hi (by omega))
        simp only [updateMap, hEq, ↓reduceIte]
        exact ⟨hpres.1, hpres.2.trans hprior.2⟩
    · have hf : leaf.getMem (w.address cfg heap) = entered.getMem (w.address cfg heap) := by
        apply hframe_out
        · right
          rw [w.address_nat cfg heap hwp acc.space]
          have hwb := w.bounds cfg hwp
          have hsc := scratchBytes_le_total cfg
          unfold Digit32FloorGeometry.bytes scratchBytes at *; omega
        · rw [← w3Cell_length_address]
          exact (w3Cell_word_ne_w3Word cfg heap dst w hdp hwp acc.space 0 (by omega)).symm
        · rw [← w3Cell_sign_address]
          exact (w3Cell_word_ne_w3Word cfg heap dst w hdp hwp acc.space 1 (by omega)).symm
        · intro j hj; rw [dst.word_digit]
          exact (w3Cell_word_ne_w3Word cfg heap dst w hdp hwp acc.space (j + 2) (by omega)).symm
      exact hf.trans (hent.w3WordVal w hwp)
  have hctrl : ControlFrame entered leaf heap := by
    intro slot hslot
    apply hframe_out
    · left
      have hs_nat : (slotAddress heap slot).toNat = heap + 8 * slot := by
        unfold slotAddress; exact Nat.mod_eq_of_lt (by unfold scratchBytes at *; omega)
      rw [hs_nat]; omega
    · rw [← w3Cell_length_address]
      exact (w3Cell_word_ne_slot cfg heap dst slot hdp hslot acc.space 0 (by omega)).symm
    · rw [← w3Cell_sign_address]
      exact (w3Cell_word_ne_slot cfg heap dst slot hdp hslot acc.space 1 (by omega)).symm
    · intro j hj; rw [dst.word_digit]
      exact (w3Cell_word_ne_slot cfg heap dst slot hdp hslot acc.space (j + 2) (by omega)).symm
  refine ⟨CallExecution.returnState leaf, leafSteps + 2, leafCycles + 2,
    ⟨?_, ?_, hreal_leaf.of_mem_eq rfl, CellControl64.call_frame off hctrl, ?_⟩,
    Nat.add_le_add_right hcomp.steps_bound 2, Nat.add_le_add_right hcomp.cycles_bound 2⟩
  · exact CallExecution.call_at (bkzImage cfg) caller (LEAF_FLOOR + 251) (by omega)
      (by unfold LEAF_FLOOR; decide) off hcall (leaf_floor_return cfg) s leaf hpc
      leafSteps leafCycles regions hcomp.execution hcomp.pc
  · exact CallExecution.call_return_pc off s leaf caller hpc (hcomp.registers .x1 (by simp))
  · intro r hr
    have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl <;> decide
    exact CallExecution.call_preserved_register off s leaf r hne1
      (hcomp.registers r (by rcases hr with rfl | rfl <;> simp))

/-- 5b. `LEAF_FLOOR` (`3021`) into a base `dst : Cell` (e.g. `wide[3]` in `blk36_dualBackSub`),
preserving `W3Realizes` across all `BkzCell`, `BkzWord`, `W3Cell`, and `W3Word` entries. -/
theorem w3_call_floor_base {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_FLOOR))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (a b dst : Cell) (hap : a.placed) (hbp : b.placed) (hdp : dst.placed)
    (hneA : dst ≠ a) (hneB : dst ≠ b)
    (ha : s.getReg .x18 = a.pointer heap) (hb' : s.getReg .x19 = b.pointer heap)
    (hd : s.getReg .x20 = dst.pointer heap) (hwk : s.getReg .x17 = BitVec.ofNat 64 (heap + 512))
    (n m : Nat) (hn : Digit32Cell.usedLength s (a.pointer heap) = n)
    (hm : Digit32Cell.usedLength s (b.pointer heap) = m)
    (hfits : n ≤ dst.kind.capacity) (hpos : 0 < cells (.base b)) :
    ∃ t steps cycles, W3CallResult cfg regions caller heap s t live w3Live
      (updateMap cells (.base dst) ((cells (.base a)).fdiv (cells (.base b)))) w3Cells words w3Words steps cycles ∧
      steps ≤ Digit32Floor.budget n m + 2 ∧ cycles ≤ Digit32Floor.budget n m + 2 := by
  let off := jalOff caller LEAF_FLOOR
  let entered := CallExecution.callState off s
  have hent : W3Realizes cfg entered heap live w3Live cells w3Cells words w3Words := realizes.of_mem_eq rfl
  have htot := totalScratchBytes_le_w3Total cfg
  have hbs : heap + scratchBytes ≤ 2 ^ 64 := by
    have := acc.space; have := scratchBytes_le_total cfg; omega
  have hsp_bkz : heap + totalScratchBytes cfg ≤ 2 ^ 64 := by have := acc.space; omega
  have henc_pc : entered.pc = Digit32FloorEntry.pcAt LEAF_FLOOR 0 := by
    simpa only [Digit32FloorEntry.pcAt, Nat.add_zero] using
      CallExecution.call_pc off s caller LEAF_FLOOR hpc (pcAt_add_jalOff hb (by unfold LEAF_FLOOR; decide))
  have hinput := CellInputs64.floor_input (CellControl64.call_realizes off realizes.bkz.toBase) hbs acc.toBkz.toBase
    hap hbp hdp hneA hneB ha hb' hd hwk n m hn hm hfits hpos henc_pc
  obtain ⟨leaf, leafSteps, leafCycles, hcomp⟩ :=
    Digit32Floor.complete_at hinput (by unfold LEAF_FLOOR; decide) (leaf_floor_placed cfg)
  have hbase_res := CellCall64.floor (bkzImage cfg) regions caller LEAF_FLOOR heap (by omega)
    (by unfold LEAF_FLOOR; decide) off hcall (leaf_floor_return cfg) s leaf hpc
    (fun c => cells (.base c)) realizes.bkz.toBase hbs a b dst hap hbp hdp ha hb' hd n m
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
  have hreal_ret : W3Realizes cfg (CallExecution.returnState leaf) heap live w3Live
      (updateMap cells (.base dst) ((cells (.base a)).fdiv (cells (.base b)))) w3Cells words w3Words := by
    refine ⟨⟨fun ac hac hl => ?_, fun bw hbw => ?_⟩, fun c hcp hl => ?_, fun w hwp => ?_⟩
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
        have hprior := hent.bkz.cellValid (.bkz c) hac hl
        have hpres := cell_frame_preserves_live (t := CallExecution.returnState leaf) hprior.1 (fun i hi => by
          apply hframe_out
          · right
            dsimp only [AnyCell.wordAddress]
            rw [c.word_nat cfg heap hac hsp_bkz i hi]
            have hcb := c.bounds cfg hac
            unfold Digit32FloorGeometry.bytes scratchBytes at *; omega
          · rw [← CellHeap64.length_address]
            exact (AnyCell.bkz c).words_apart cfg heap (.base dst) hac hdp (by intro h; cases h) hsp_bkz i 0 hi (by dsimp only [AnyCell.capacity]; omega)
          · rw [← CellHeap64.sign_address]
            exact (AnyCell.bkz c).words_apart cfg heap (.base dst) hac hdp (by intro h; cases h) hsp_bkz i 1 hi (by dsimp only [AnyCell.capacity]; omega)
          · intro j hj; rw [dst.word_digit]
            exact (AnyCell.bkz c).words_apart cfg heap (.base dst) hac hdp (by intro h; cases h) hsp_bkz i (j + 2) hi
              (by dsimp only [AnyCell.capacity]; omega))
        have hne : AnyCell.bkz c ≠ AnyCell.base dst := by intro h; cases h
        simp only [updateMap, hne, ↓reduceIte]
        exact ⟨hpres.1, hpres.2.trans hprior.2⟩
    · have hf : (CallExecution.returnState leaf).getMem (bw.address cfg heap) = entered.getMem (bw.address cfg heap) := by
        apply hframe_out
        · right
          rw [bw.address_nat cfg heap hbw hsp_bkz]
          have hwb := bw.bounds cfg hbw
          unfold Digit32FloorGeometry.bytes scratchBytes at *; omega
        · rw [← CellHeap64.length_address]
          exact ((AnyCell.base dst).word_ne_bkzWord cfg heap bw hdp hbw hsp_bkz 0 (by dsimp only [AnyCell.capacity]; omega)).symm
        · rw [← CellHeap64.sign_address]
          exact ((AnyCell.base dst).word_ne_bkzWord cfg heap bw hdp hbw hsp_bkz 1 (by dsimp only [AnyCell.capacity]; omega)).symm
        · intro j hj; rw [dst.word_digit]
          exact ((AnyCell.base dst).word_ne_bkzWord cfg heap bw hdp hbw hsp_bkz (j + 2) (by dsimp only [AnyCell.capacity]; omega)).symm
      exact hf.trans (hent.bkz.wordVal bw hbw)
    · have hprior := hent.w3CellValid c hcp hl
      have hpres := w3Cell_frame_preserves (t := CallExecution.returnState leaf) hprior.1 (fun i hi => by
        apply hframe_out
        · right
          rw [c.word_nat cfg heap hcp acc.space i hi]
          have hcb := c.bounds cfg hcp
          have hsc := scratchBytes_le_total cfg
          unfold Digit32FloorGeometry.bytes scratchBytes at *; omega
        · rw [← CellHeap64.length_address]
          exact (W3AnyCell.w3 c).words_apart cfg heap (.bkz (.base dst)) hcp hdp (by intro h; cases h) acc.space i 0 hi (by dsimp only [W3AnyCell.capacity, AnyCell.capacity]; omega)
        · rw [← CellHeap64.sign_address]
          exact (W3AnyCell.w3 c).words_apart cfg heap (.bkz (.base dst)) hcp hdp (by intro h; cases h) acc.space i 1 hi (by dsimp only [W3AnyCell.capacity, AnyCell.capacity]; omega)
        · intro j hj; rw [dst.word_digit]
          exact (W3AnyCell.w3 c).words_apart cfg heap (.bkz (.base dst)) hcp hdp (by intro h; cases h) acc.space i (j + 2) hi
            (by dsimp only [W3AnyCell.capacity, AnyCell.capacity]; omega))
      exact ⟨hpres.1, hpres.2.trans hprior.2⟩
    · have hf : (CallExecution.returnState leaf).getMem (w.address cfg heap) = entered.getMem (w.address cfg heap) := by
        apply hframe_out
        · right
          rw [w.address_nat cfg heap hwp acc.space]
          have hwb := w.bounds cfg hwp
          have hsc := scratchBytes_le_total cfg
          unfold Digit32FloorGeometry.bytes scratchBytes at *; omega
        · rw [← CellHeap64.length_address]
          exact w3Word_ne_anyCell cfg heap w (.base dst) hwp hdp acc.space 0 (by dsimp only [AnyCell.capacity]; omega)
        · rw [← CellHeap64.sign_address]
          exact w3Word_ne_anyCell cfg heap w (.base dst) hwp hdp acc.space 1 (by dsimp only [AnyCell.capacity]; omega)
        · intro j hj; rw [dst.word_digit]
          exact w3Word_ne_anyCell cfg heap w (.base dst) hwp hdp acc.space (j + 2) (by dsimp only [AnyCell.capacity]; omega)
      exact hf.trans (hent.w3WordVal w hwp)
  refine ⟨CallExecution.returnState leaf, leafSteps + 2, leafCycles + 2,
    ⟨hbase_res.execution, hbase_res.pc, hreal_ret, hbase_res.controls, ?_⟩,
    Nat.add_le_add_right hcomp.steps_bound 2, Nat.add_le_add_right hcomp.cycles_bound 2⟩
  intro r hr
  have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl <;> decide
  exact CallExecution.call_preserved_register off s leaf r hne1
    (hcomp.registers r (by rcases hr with rfl | rfl <;> simp))

/-- 6. `LEAF_INPUT_WORD` (`5383`) into any `dst : AnyCell`, preserving `W3Realizes`. -/
theorem w3_call_input_word {cfg : BkzConfig} {regions : Option MemoryRegions} {caller heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : caller < 2 ^ 18)
    (hcall : ((bkzImage cfg).code[caller]?).bind decodeInstruction =
      some (.base (.JAL .x1 (jalOff caller LEAF_INPUT_WORD))))
    (s : State) (hpc : s.pc = pcAt caller)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (src : BkzWord) (hsp : src.placed cfg)
    (dst : AnyCell) (hdp : dst.placed cfg) (hcap2 : 2 ≤ dst.capacity cfg)
    (hsrc : s.getReg .x18 = src.address cfg heap) (hdst : s.getReg .x20 = dst.pointer cfg heap) :
    ∃ t, W3CallResult cfg regions caller heap s t
      (addLive live dst) w3Live (updateMap cells dst (words src).toInt) w3Cells words w3Words 16 16 := by
  let off := jalOff caller LEAF_INPUT_WORD
  let entered := CallExecution.callState off s
  have henc_pc : entered.pc = pcAt LEAF_INPUT_WORD :=
    CallExecution.call_pc off s caller LEAF_INPUT_WORD hpc (pcAt_add_jalOff hb (by unfold LEAF_INPUT_WORD; decide))
  have hinAcc : InputWord64.Access (bkzImage cfg) regions entered := by
    have hsw := acc.toBkz.bkzWord src hsp
    have hdl := acc.toBkz.anyCell_length dst hdp
    have hds := acc.toBkz.anyCell_sign dst hdp
    have hd0 := acc.toBkz.anyCell_digit dst hdp 0 (by omega)
    have hd1 := acc.toBkz.anyCell_digit dst hdp 1 (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [show entered.getReg .x18 = src.address cfg heap from hsrc]; exact hsw.1
    · rw [show entered.getReg .x18 = src.address cfg heap from hsrc]; exact hsw.2.2
    · rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]
      simpa [atOffset] using ⟨hd1.2.1, hd1.2.2⟩
    · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]
      rcases ho with rfl | rfl | rfl
      · simpa [atOffset] using hd0.2.1
      · exact hds.2.1
      · exact hdl.2.1
    · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]
      rcases ho with rfl | rfl | rfl
      · simpa [atOffset] using hd0.2.2
      · exact hds.2.2
      · exact hdl.2.2
  have hcallable := InputWord64.callable (bkzImage cfg) LEAF_INPUT_WORD
    (by unfold LEAF_INPUT_WORD; decide) (leaf_input_slice cfg) entered henc_pc regions
    hinAcc (dst.capacity cfg) hcap2
  let leaf := InputWord64.state entered
  have hframe : ∀ addr,
      (∀ i < dst.capacity cfg, addr ≠ atOffset (dst.pointer cfg heap) i) →
      addr ≠ dst.pointer cfg heap - 16 → addr ≠ dst.pointer cfg heap - 8 →
      leaf.getMem addr = entered.getMem addr := by
    intro addr hout hl hs
    have h0 := hout 0 (by omega)
    have h1 := hout 1 (by omega)
    simp only [atOffset, Nat.mul_zero, Nat.mul_one, BitVec.add_zero] at h0 h1
    exact InputWord64.state_frame entered addr
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact h0)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact h1)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hs)
      (by rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst]; exact hl)
  have hval : Digit32Cell.value leaf (dst.pointer cfg heap) = (words src).toInt := by
    have hv := hcallable.2.1
    rw [show entered.getReg .x20 = dst.pointer cfg heap from hdst] at hv
    unfold InputWord64.word at hv
    rw [show entered.getReg .x18 = src.address cfg heap from hsrc] at hv
    exact hv.trans (congrArg BitVec.toInt (realizes.bkz.wordVal src hsp))
  have hvalid : Digit32Cell.Valid leaf (dst.pointer cfg heap) (dst.capacity cfg) := by
    have hv := hcallable.2.2.1
    rwa [show entered.getReg .x20 = dst.pointer cfg heap from hdst] at hv
  have hreal_leaf := (realizes.of_mem_eq rfl).of_outside_w3AnyCell acc.space (.bkz dst) hdp _ hvalid hval hframe
  refine ⟨CallExecution.returnState leaf, ⟨?_, ?_, hreal_leaf.of_mem_eq rfl, ?_, ?_⟩⟩
  · exact CallExecution.call_at (bkzImage cfg) caller (LEAF_INPUT_WORD + 14) (by omega)
      (by unfold LEAF_INPUT_WORD; decide) off hcall (leaf_input_return cfg) s leaf hpc 14 14 regions
      hcallable.1 hcallable.2.2.2.1
  · exact CallExecution.call_return_pc off s leaf caller hpc (hcallable.2.2.2.2 .x1 (by decide))
  · exact CellControl64.call_frame off (controlFrame_of_outside_w3AnyCell acc.space (.bkz dst) hdp hframe)
  · intro r hr
    have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl <;> decide
    exact CallExecution.call_preserved_register off s leaf r hne1
      (hcallable.2.2.2.2 r (by rcases hr with rfl | rfl <;> decide))

private theorem bne_exec_reg (s : State) (r1 r2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BNE r1 r2 off)).getReg r = s.getReg r := by
  simp only [execInstrBr]; split_ifs <;> rfl

private theorem bne_exec_mem (s : State) (r1 r2 : Reg) (off : BitVec 13) :
    (execInstrBr s (.BNE r1 r2 off)).mem = s.mem := by
  simp only [execInstrBr]; split_ifs <;> rfl

private theorem bne_exec_pc_eq (s : State) (r1 r2 : Reg) (off : BitVec 13)
    (heq : s.getReg r1 = s.getReg r2) :
    (execInstrBr s (.BNE r1 r2 off)).pc = s.pc + 4 := by
  have hb : (s.getReg r1 != s.getReg r2) = false := by rw [heq]; exact bne_self_eq_false _
  simp only [execInstrBr, hb, Bool.false_eq_true, ↓reduceIte, MachineState.setPC]

private theorem bne_exec_pc_ne (s : State) (r1 r2 : Reg) (off : BitVec 13)
    (hne : s.getReg r1 ≠ s.getReg r2) :
    (execInstrBr s (.BNE r1 r2 off)).pc = s.pc + signExtend13 off := by
  have hb : (s.getReg r1 != s.getReg r2) = true := bne_iff_ne.mpr hne
  simp only [execInstrBr, hb, ↓reduceIte, MachineState.setPC]

private theorem load_exec_reg_ne (s : State) (rd rs : Reg) (off : BitVec 12) (r : Reg) (hne : r ≠ rd) :
    (execInstrBr s (.LD rd rs off)).getReg r = s.getReg r := by
  simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]

private theorem load_exec_reg_eq (s : State) (rd rs : Reg) (off : BitVec 12) (hrd : rd ≠ .x0) :
    (execInstrBr s (.LD rd rs off)).getReg rd = s.getMem (s.getReg rs + signExtend12 off) := by
  simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd]

private theorem xori_exec_reg_eq (s : State) (rd rs : Reg) (imm : BitVec 12) (hrd : rd ≠ .x0) :
    (execInstrBr s (.XORI rd rs imm)).getReg rd = s.getReg rs ^^^ signExtend12 imm := by
  simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd]

private theorem xori_exec_reg_ne (s : State) (rd rs : Reg) (imm : BitVec 12) (r : Reg) (hne : r ≠ rd) :
    (execInstrBr s (.XORI rd rs imm)).getReg r = s.getReg r := by
  simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]

private theorem store_exec_mem_eq (s : State) (rs1 rs2 : Reg) (off : BitVec 12) :
    (execInstrBr s (.SD rs1 rs2 off)).getMem (s.getReg rs1 + signExtend12 off) = s.getReg rs2 := by
  simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem,
    beq_self_eq_true, ↓reduceIte]

private theorem store_exec_mem_ne (s : State) (rs1 rs2 : Reg) (off : BitVec 12) (addr : Word)
    (hne : addr ≠ s.getReg rs1 + signExtend12 off) :
    (execInstrBr s (.SD rs1 rs2 off)).getMem addr = s.getMem addr := by
  simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem]
  simp [hne]

private theorem ex_ld_w3 {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs : Reg) (hrd : rd ≠ .x0) (off : BitVec 12)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.LD rd rs off)))
    (s : State) (hpc : s.pc = pcAt idx)
    (hacc : NormalizedQuotientSafety.ReadWrite whole regions (s.getReg rs + signExtend12 off)) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = s.getMem (s.getReg rs + signExtend12 off) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have hc := load_step_at hb rd rs off hcode s hpc hacc
  exact ⟨_, hc, by change s.pc + 4 = _; rw [hpc]; exact pc_add idx 1,
    by simp only [execInstrBr, setPC_mem, setReg_mem],
    load_exec_reg_eq s rd rs off hrd, load_exec_reg_ne s rd rs off⟩

private theorem ex_addi_w3 {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs : Reg) (hrd : rd ≠ .x0) (imm : BitVec 12)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs imm)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = s.getReg rs + signExtend12 imm ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.ADDI rd rs imm) rfl hcode s hpc
  exact ⟨_, h.1, h.2.1, h.2.2,
    by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd],
    fun r hne => by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩

private theorem ex_or_w3 {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg) (hrd : rd ≠ .x0)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.OR rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = (s.getReg rs1 ||| s.getReg rs2) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.OR rd rs1 rs2) rfl hcode s hpc
  exact ⟨_, h.1, h.2.1, h.2.2,
    by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd],
    fun r hne => by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩

private theorem ex_xori_w3 {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs : Reg) (hrd : rd ≠ .x0) (imm : BitVec 12)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.XORI rd rs imm)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = (s.getReg rs ^^^ signExtend12 imm) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.XORI rd rs imm) rfl hcode s hpc
  exact ⟨_, h.1, h.2.1, h.2.2, xori_exec_reg_eq s rd rs imm hrd, xori_exec_reg_ne s rd rs imm⟩

private theorem ex_sd_w3 {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rs1 rs2 : Reg) (off : BitVec 12)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.SD rs1 rs2 off)))
    (s : State) (hpc : s.pc = pcAt idx)
    (hacc : NormalizedQuotientSafety.ReadWrite whole regions (s.getReg rs1 + signExtend12 off)) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧
      t.getMem (s.getReg rs1 + signExtend12 off) = s.getReg rs2 ∧
      (∀ addr, addr ≠ s.getReg rs1 + signExtend12 off → t.getMem addr = s.getMem addr) ∧
      (∀ r, t.getReg r = s.getReg r) := by
  have hc := store_step_at hb rs1 rs2 off hcode s hpc hacc
  exact ⟨_, hc, by change s.pc + 4 = _; rw [hpc]; exact pc_add idx 1,
    store_exec_mem_eq s rs1 rs2 off, store_exec_mem_ne s rs1 rs2 off, fun _ => rfl⟩

private theorem ex_bne_w3 {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (r1 r2 : Reg) (off : BitVec 13)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.BNE r1 r2 off)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.mem = s.mem ∧ (∀ r, t.getReg r = s.getReg r) ∧
      (s.getReg r1 = s.getReg r2 → t.pc = s.pc + 4) ∧
      (s.getReg r1 ≠ s.getReg r2 → t.pc = s.pc + signExtend13 off) :=
  ⟨execInstrBr s (.BNE r1 r2 off),
    step_at hb (.BNE r1 r2 off) hcode s hpc (by cases regions <;> rfl) rfl,
    bne_exec_mem s r1 r2 off, bne_exec_reg s r1 r2 off,
    bne_exec_pc_eq s r1 r2 off, bne_exec_pc_ne s r1 r2 off⟩

/-- 7. In-place sign flip of a base `Cell` at `x20` (`blk38_dualInsert` lines `6568..6576`):
    flips sign bit `0 ↔ 1` iff the cell is nonzero, mapping `cells (.base c) ↦ -(cells (.base c))`. -/
theorem w3_negate_base_cell_at {cfg : BkzConfig} {regions : Option MemoryRegions} {start heap : Nat}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word}
    (hb : start + 9 < 2 ^ 18)
    (hcode : CodeSlice (bkzImage cfg) start
      [.LD .x3 .x20 (-16), .ADDI .x3 .x3 (-1), .LD .x4 .x20 0, .OR .x3 .x3 .x4,
       .BNE .x3 .x0 8, .JAL .x0 (jalOff (start + 5) (start + 9)),
       .LD .x2 .x20 (-8), .XORI .x2 .x2 1, .SD .x20 .x2 (-8)])
    (s : State) (hpc : s.pc = pcAt start)
    (realizes : W3Realizes cfg s heap live w3Live cells w3Cells words w3Words)
    (acc : W3Access cfg (bkzImage cfg) regions heap)
    (c : Cell) (hcp : c.placed) (hptr : s.getReg .x20 = c.pointer heap) :
    ∃ t cyc,
      Cps (bkzImage cfg) regions s t cyc cyc ∧
      cyc ≤ 9 ∧
      t.pc = pcAt (start + 9) ∧
      W3Realizes cfg t heap live w3Live
        (updateMap cells (.base c) (-(cells (.base c)))) w3Cells words w3Words ∧
      ControlFrame s t heap ∧
      (∀ r, r ∉ [.x2, .x3, .x4] → t.getReg r = s.getReg r) := by
  have hm16 : c.pointer heap + signExtend12 (-16 : BitVec 12) = c.pointer heap - 16 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  have hm8 : c.pointer heap + signExtend12 (-8 : BitVec 12) = c.pointer heap - 8 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  have hm0 : c.pointer heap + signExtend12 (0 : BitVec 12) = atOffset (c.pointer heap) 0 := by
    simp [signExtend12, atOffset]
  have hvalid := (realizes.bkz.cellValid (.base c) hcp trivial).1
  have hcv := (realizes.bkz.cellValid (.base c) hcp trivial).2
  have hlen9 : ([.LD .x3 .x20 (-16), .ADDI .x3 .x3 (-1), .LD .x4 .x20 0, .OR .x3 .x3 .x4,
       .BNE .x3 .x0 8, .JAL .x0 (jalOff (start + 5) (start + 9)),
       .LD .x2 .x20 (-8), .XORI .x2 .x2 1, .SD .x20 .x2 (-8)] : List Instr).length = 9 := rfl
  obtain ⟨s1, h0, hs1_pc, hm1, hr1_3, hr1⟩ := ex_ld_w3 (by omega) .x3 .x20 (by decide) (-16)
    (hcode 0 (by rw [hlen9]; omega)) s hpc (by rw [hptr, hm16]; exact acc.toBkz.anyCell_length (.base c) hcp)
  obtain ⟨s2, h1, hs2_pc, hm2, hr2_3, hr2⟩ := ex_addi_w3 (by omega) .x3 .x3 (by decide) (-1)
    (hcode 1 (by rw [hlen9]; omega)) s1 hs1_pc
  have hs2_20 : s2.getReg .x20 = c.pointer heap :=
    (hr2 .x20 (by decide)).trans ((hr1 .x20 (by decide)).trans hptr)
  obtain ⟨s3, h2, hs3_pc, hm3, hr3_4, hr3⟩ := ex_ld_w3 (by omega) .x4 .x20 (by decide) 0
    (hcode 2 (by rw [hlen9]; omega)) s2 hs2_pc
    (by rw [hs2_20, hm0]; exact acc.toBkz.anyCell_digit (.base c) hcp 0 (CellPorts64.capacity_positive c.kind))
  obtain ⟨s4, h3, hs4_pc, hm4, hr4_3, hr4⟩ := ex_or_w3 (by omega) .x3 .x3 .x4 (by decide)
    (hcode 3 (by rw [hlen9]; omega)) s3 hs3_pc
  have hs4_mem : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hs4_reg : ∀ r, r ∉ [.x3, .x4] → s4.getReg r = s.getReg r := by
    intro r hr
    have hr3' : r ≠ .x3 := by intro h; apply hr; simp [h]
    have hr4' : r ≠ .x4 := by intro h; apply hr; simp [h]
    exact (hr4 r hr3').trans ((hr3 r hr4').trans ((hr2 r hr3').trans (hr1 r hr3')))
  have hs4_x3 : s4.getReg .x3 = CellNegative64.marker s (c.pointer heap) := by
    have hm1' : ∀ w : Word, w + signExtend12 (-1 : BitVec 12) = w - 1 := fun w => by
      rw [BitVec.sub_eq_add_neg]; rfl
    rw [hr4_3, hr3 .x3 (by decide), hr2_3, hr1_3, hptr, hm16, hm1', hr3_4, hs2_20,
        show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
    rw [show s2.getMem (c.pointer heap) = s.getMem (c.pointer heap) from congrFun (hm2.trans hm1) _]
    rfl
  have hzeroIff := CellNegative64.marker_zero s (c.pointer heap) c.kind.capacity hvalid
  have hpre : Cps (bkzImage cfg) regions s s4 4 4 := ((h0.trans h1).trans h2).trans h3
  obtain ⟨s5, h4, hs5_mem, hs5_reg, hs5_eq, hs5_ne⟩ := ex_bne_w3 (by omega) .x3 .x0 8
    (hcode 4 (by rw [hlen9]; omega)) s4 hs4_pc
  by_cases hmark : CellNegative64.marker s (c.pointer heap) = 0
  · have hval0 : cells (.base c) = 0 := by
      have hm := hzeroIff.mp hmark
      rw [← hcv]; dsimp only [AnyCell.pointer]; unfold Digit32Cell.value Digit32Cell.signedValue; rw [hm]; simp
    have hs5_pc : s5.pc = pcAt (start + 5) := by
      rw [hs5_eq (by rw [hs4_x3, hmark]; rfl), hs4_pc]; exact pc_add (start + 4) 1
    have h5 := jal_x0_at (whole := bkzImage cfg) (regions := regions)
      (cur := start + 5) (tgt := start + 9) (by omega) (by omega)
      (hcode 5 (by rw [hlen9]; omega)) s5 hs5_pc
    let s6 := execInstrBr s5 (.JAL .x0 (jalOff (start + 5) (start + 9)))
    have hs6_mem : s6.mem = s.mem := h5.2.2.1.trans (hs5_mem.trans hs4_mem)
    have hupd : updateMap cells (.base c) (-(cells (.base c))) = cells := by
      funext ac; unfold updateMap; split_ifs with hEq
      · subst hEq; omega
      · rfl
    refine ⟨s6, 6, (hpre.trans h4).trans h5.1, by omega, h5.2.1, ?_,
      CellControl64.of_memory hs6_mem, fun r hr => ?_⟩
    · rw [hupd]; exact realizes.of_mem_eq hs6_mem
    · have hne : r ∉ [.x3, .x4] := fun h => hr (List.mem_cons_of_mem _ h)
      exact (h5.2.2.2 r).trans ((hs5_reg r).trans (hs4_reg r hne))
  · have hs5_pc : s5.pc = pcAt (start + 6) := by
      rw [hs5_ne (by rw [hs4_x3]; exact hmark), hs4_pc,
          show signExtend13 (8 : BitVec 13) = BitVec.ofNat 64 (4 * 2) from rfl]
      exact pc_add (start + 4) 2
    have hs5_20 : s5.getReg .x20 = c.pointer heap := (hs5_reg .x20).trans ((hs4_reg .x20 (by decide)).trans hptr)
    obtain ⟨s6, h5, hs6_pc, hm6, hr6_2, hr6⟩ := ex_ld_w3 (by omega) .x2 .x20 (by decide) (-8)
      (hcode 6 (by rw [hlen9]; omega)) s5 hs5_pc (by rw [hs5_20, hm8]; exact acc.toBkz.anyCell_sign (.base c) hcp)
    have hs6_mem : s6.mem = s.mem := hm6.trans (hs5_mem.trans hs4_mem)
    have hs6_20 : s6.getReg .x20 = c.pointer heap := (hr6 .x20 (by decide)).trans hs5_20
    have hs6_x2 : s6.getReg .x2 = s.getMem (c.pointer heap - 8) := by
      rw [hr6_2, hs5_20, hm8]; exact congrFun (hs5_mem.trans hs4_mem) _
    obtain ⟨s7, h6, hs7_pc, hm7, hr7_2, hr7⟩ := ex_xori_w3 (by omega) .x2 .x2 (by decide) 1
      (hcode 7 (by rw [hlen9]; omega)) s6 hs6_pc
    have hs7_mem : s7.mem = s.mem := hm7.trans hs6_mem
    have hs7_20 : s7.getReg .x20 = c.pointer heap := (hr7 .x20 (by decide)).trans hs6_20
    have hs7_x2 : s7.getReg .x2 = s.getMem (c.pointer heap - 8) ^^^ 1#64 := by
      rw [hr7_2, hs6_x2]; rfl
    obtain ⟨s8, h7, hs8_pc, hm8_eq, hm8_ne, hr8⟩ := ex_sd_w3 (by omega) .x20 .x2 (-8)
      (hcode 8 (by rw [hlen9]; omega)) s7 hs7_pc (by rw [hs7_20, hm8]; exact acc.toBkz.anyCell_sign (.base c) hcp)
    have hsign_new : s8.getMem (c.pointer heap - 8) = s.getMem (c.pointer heap - 8) ^^^ 1#64 := by
      rw [hs7_20, hm8, hs7_x2] at hm8_eq; exact hm8_eq
    have hframe_addr : ∀ addr, addr ≠ c.pointer heap - 8 → s8.getMem addr = s.getMem addr := by
      intro addr hne
      exact (hm8_ne addr (by rw [hs7_20, hm8]; exact hne)).trans (congrFun hs7_mem addr)
    have hframe_cell : ∀ addr,
        (∀ i < c.kind.capacity, addr ≠ atOffset (c.pointer heap) i) →
        addr ≠ c.pointer heap - 16 → addr ≠ c.pointer heap - 8 →
        s8.getMem addr = s.getMem addr :=
      fun addr _ _ hs => hframe_addr addr hs
    have hused : Digit32Cell.usedLength s8 (c.pointer heap) = Digit32Cell.usedLength s (c.pointer heap) := by
      unfold Digit32Cell.usedLength
      rw [hframe_addr (c.pointer heap - 16) (by
        rw [← CellHeap64.length_address, ← CellHeap64.sign_address]
        have htot := totalScratchBytes_le_w3Total cfg
        have hbs : heap + scratchBytes ≤ 2 ^ 64 := by have := acc.space; have := scratchBytes_le_total cfg; omega
        intro heq; have hn := congrArg BitVec.toNat heq
        rw [c.word_nat heap hcp hbs 0 (by omega), c.word_nat heap hcp hbs 1 (by omega)] at hn; omega)]
    have hwords : Digit32Cell.words s8 (c.pointer heap) = Digit32Cell.words s (c.pointer heap) := by
      unfold Digit32Cell.words; rw [hused]
      apply readWords_of_frame; intro i hi
      apply hframe_addr
      change atOffset (c.pointer heap) i ≠ c.pointer heap - 8
      rw [c.word_digit, ← CellHeap64.sign_address]
      have htot := totalScratchBytes_le_w3Total cfg
      have hbs : heap + scratchBytes ≤ 2 ^ 64 := by have := acc.space; have := scratchBytes_le_total cfg; omega
      intro heq; have hn := congrArg BitVec.toNat heq
      have hfits : Digit32Cell.usedLength s (c.pointer heap) ≤ c.kind.capacity := hvalid.fits
      rw [c.word_nat heap hcp hbs (i + 2) (by omega), c.word_nat heap hcp hbs 1 (by omega)] at hn
      omega
    have hvalid' : Digit32Cell.Valid s8 (c.pointer heap) c.kind.capacity := by
      refine ⟨by rw [hused]; exact hvalid.positive, by rw [hused]; exact hvalid.fits,
              by rw [hwords]; exact hvalid.digits, by rw [hwords]; exact hvalid.canonical, ?_⟩
      change s8.getMem (c.pointer heap - 8) = 0#64 ∨ s8.getMem (c.pointer heap - 8) = 1#64
      rw [hsign_new]
      rcases hvalid.signBit with h0' | h1'
      · right; change s.getMem (c.pointer heap - 8) = 0#64 at h0'; rw [h0']; decide
      · left; change s.getMem (c.pointer heap - 8) = 1#64 at h1'; rw [h1']; decide
    have hval' : Digit32Cell.value s8 (c.pointer heap) = -(cells (.base c)) := by
      rw [← hcv]; dsimp only [AnyCell.pointer]
      unfold Digit32Cell.value Digit32Cell.sign Digit32Cell.signedValue
      rw [hwords, hsign_new]
      rcases hvalid.signBit with h0' | h1'
      · change s.getMem (c.pointer heap - 8) = 0#64 at h0'
        rw [h0', show (0#64 ^^^ 1#64 : Word) = 1#64 from rfl]
        simp
      · change s.getMem (c.pointer heap - 8) = 1#64 at h1'
        rw [h1', show (1#64 ^^^ 1#64 : Word) = 0#64 from rfl]
        simp
    have hreal' := realizes.of_outside_w3AnyCell acc.space (.base c) hcp (-(cells (.base c))) hvalid' hval' hframe_cell
    have hctrl := controlFrame_of_outside_w3AnyCell acc.space (.base c) hcp hframe_cell
    have hreg8 : ∀ r, r ∉ [.x2, .x3, .x4] → s8.getReg r = s.getReg r := by
      intro r hr
      have hr2' : r ≠ .x2 := fun h => hr (by simp [h])
      have hr34 : r ∉ [.x3, .x4] := fun h => hr (List.mem_cons_of_mem _ h)
      exact (hr8 r).trans ((hr7 r hr2').trans ((hr6 r hr2').trans ((hs5_reg r).trans (hs4_reg r hr34))))
    exact ⟨s8, 8, (((hpre.trans h4).trans h5).trans h6).trans h7, by omega, hs8_pc, hreal', hctrl, hreg8⟩

end HermiteSVP.Bkz.W3LiveState

#print axioms HermiteSVP.Bkz.W3LiveState.w3_lift_bkz_cps
#print axioms HermiteSVP.Bkz.W3LiveState.w3_preserve_of_tight_frame
#print axioms HermiteSVP.Bkz.W3LiveState.w3_call_set_small
#print axioms HermiteSVP.Bkz.W3LiveState.w3_call_copy
#print axioms HermiteSVP.Bkz.W3LiveState.w3_call_mul
#print axioms HermiteSVP.Bkz.W3LiveState.w3_call_add_sub
#print axioms HermiteSVP.Bkz.W3LiveState.w3_call_floor_to_w3
#print axioms HermiteSVP.Bkz.W3LiveState.w3_call_floor_base
#print axioms HermiteSVP.Bkz.W3LiveState.w3_call_input_word
#print axioms HermiteSVP.Bkz.W3LiveState.w3_negate_base_cell_at
