import Submission.Bkz.BkzLayout

/-!
# Wave-3 Extension Scratch Layout & Disjointness (`w3Persist`, `w3SavedDet`, `w3DualNu`, `w3DualY`)

Placed sequentially immediately after `BkzLayout.totalScratchBytes cfg`, so EVERY Wave-3 region is:
1. 8-byte aligned and pairwise disjoint;
2. Strictly outside `CellLayout64.scratchBytes` (framed automatically across `Initializer64` and `CellOuter64`);
3. Strictly outside `BkzLayout.totalScratchBytes cfg` (framed automatically across ALL existing Primal
   `blk03..blk18` execution theorems via `RegionsSub`!).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace HermiteSVP.Bkz.W3Layout

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll CellLayout64 CellHeap64 Digit32MemorySplice
open HermiteSVP.Bkz.Layout

/-! ## Wave-3 Persistent Control Words & Stack Frame Offsets -/

def W3P_ACTIVE : Nat := 0
def W3P_OUTER_TOUR : Nat := 1
def W3P_OUTER_POS : Nat := 2
def W3P_OUTER_CHANGED : Nat := 3
def W3P_SP : Nat := 4
def W3P_IN_DUAL : Nat := 5
def W3P_SUB_MODE : Nat := 6
def W3P_SUB_BASE : Nat := 7
def W3P_SUB_STOP : Nat := 8
def W3P_RET_FLAG : Nat := 9

/-- Frame `f ∈ {0, 1}` occupies `w3Persist[10 + 8*f .. 16 + 8*f]` (stride 8 words = 64 bytes). -/
def W3P_FRAME_BASE : Nat := 10
def W3P_FRAME_STRIDE : Nat := 8

def W3F_KIND : Nat := 0     -- `0 = SlideDual`, `1 = DualSlide`
def W3F_BASE : Nat := 1     -- `base`
def W3F_STOP : Nat := 2     -- `stop = base + s`
def W3F_BETA1 : Nat := 3    -- `β₁` (`40` or `64`)
def W3F_PHASE : Nat := 4    -- `0 = P0/D0`, `1 = Far-HKZ`, `2 = Bridge+Near-HKZ`, `3 = Other-Bridge`, `4 = Final-Enum`
def W3F_IDX : Nat := 5      -- current HKZ index `j` or `u`
def W3F_EFF : Nat := 6      -- post-trim effective endpoint (`stop_eff` or `a_eff`)
def W3F_CLEAN : Nat := 7    -- `1` = repeat until clean, `0` = single-shot

/-- Scratch control slots (`60..63`, strictly disjoint from `SLOT_K..SLOT_TMP1` = `2, 48..59`). -/
def SLOT_W3_TMP2 : Nat := 60
def SLOT_W3_TMP3 : Nat := 61
def SLOT_W3_I : Nat := 62
def SLOT_W3_J : Nat := 63

/-- Maximum dual-enumeration block dimension allocated in `w3DualNu` (`min cfg.beta 96`). -/
def dualNuDim (cfg : BkzConfig) : Nat := min cfg.beta 96

/-! ## Sequential Wave-3 Region Allocation Starting at `totalScratchBytes cfg` -/

inductive W3Region where
  | w3Persist
  | w3SavedDet
  | w3DualNu
  | w3DualY
  deriving DecidableEq, Repr

def W3Region.stride (cfg : BkzConfig) : W3Region → Nat
  | .w3Persist  => 8
  | .w3SavedDet => 16 + 8 * cfg.capC
  | .w3DualNu   => 16 + 8 * cfg.capC
  | .w3DualY    => 8

def W3Region.count (cfg : BkzConfig) : W3Region → Nat
  | .w3Persist  => 32
  | .w3SavedDet => 6
  | .w3DualNu   => dualNuDim cfg * dualNuDim cfg
  | .w3DualY    => cfg.beta

def W3Region.size (cfg : BkzConfig) (r : W3Region) : Nat :=
  r.stride cfg * r.count cfg

def W3Region.ord : W3Region → Nat
  | .w3Persist => 0 | .w3SavedDet => 1 | .w3DualNu => 2 | .w3DualY => 3

def W3Region.ofOrd : Nat → W3Region
  | 0 => .w3Persist | 1 => .w3SavedDet | 2 => .w3DualNu | _ => .w3DualY

def w3PrefixBase (cfg : BkzConfig) : Nat → Nat
  | 0 => totalScratchBytes cfg
  | k + 1 => w3PrefixBase cfg k + (W3Region.ofOrd k).size cfg

def W3Region.base (cfg : BkzConfig) (r : W3Region) : Nat :=
  w3PrefixBase cfg r.ord

def W3Region.limit (cfg : BkzConfig) (r : W3Region) : Nat :=
  r.base cfg + r.size cfg

def w3TotalScratchBytes (cfg : BkzConfig) : Nat :=
  W3Region.limit cfg .w3DualY

private theorem W3Region.ofOrd_ord (r : W3Region) : W3Region.ofOrd r.ord = r := by
  cases r <;> rfl

private theorem W3Region.ord_inj {r1 r2 : W3Region} (h : r1.ord = r2.ord) : r1 = r2 := by
  rw [← r1.ofOrd_ord, ← r2.ofOrd_ord, h]

private theorem W3Region.ord_le_3 (r : W3Region) : r.ord ≤ 3 := by
  cases r <;> decide

theorem W3Region.stride_pos (cfg : BkzConfig) (r : W3Region) : 0 < r.stride cfg := by
  cases r <;> simp [W3Region.stride]

theorem W3Region.stride_mod8 (cfg : BkzConfig) (r : W3Region) : r.stride cfg % 8 = 0 := by
  cases r <;> simp [W3Region.stride]

theorem W3Region.size_mod8 (cfg : BkzConfig) (r : W3Region) : r.size cfg % 8 = 0 := by
  unfold W3Region.size
  rw [Nat.mul_mod, r.stride_mod8 cfg]
  simp

private theorem totalScratchBytes_mod8 (cfg : BkzConfig) : totalScratchBytes cfg % 8 = 0 := by
  unfold totalScratchBytes BkzRegion.limit
  rw [Nat.add_mod, BkzRegion.base_mod8, BkzRegion.size_mod8]

private theorem w3PrefixBase_mod8 (cfg : BkzConfig) (k : Nat) : w3PrefixBase cfg k % 8 = 0 := by
  induction k with
  | zero => exact totalScratchBytes_mod8 cfg
  | succ k ih =>
    unfold w3PrefixBase
    rw [Nat.add_mod, ih, W3Region.size_mod8]

theorem W3Region.base_mod8 (cfg : BkzConfig) (r : W3Region) : r.base cfg % 8 = 0 :=
  w3PrefixBase_mod8 cfg r.ord

private theorem w3PrefixBase_mono (cfg : BkzConfig) {j k : Nat} (h : j ≤ k) :
    w3PrefixBase cfg j ≤ w3PrefixBase cfg k := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    rw [hj]
  | succ k ih =>
    by_cases hlt : j ≤ k
    · exact Nat.le_trans (ih hlt) (Nat.le_add_right _ _)
    · have hj : j = k + 1 := by omega
      rw [hj]

private theorem w3PrefixBase_step_le (cfg : BkzConfig) {j k : Nat} (h : j < k) :
    w3PrefixBase cfg j + (W3Region.ofOrd j).size cfg ≤ w3PrefixBase cfg k :=
  w3PrefixBase_mono cfg (show j + 1 ≤ k by omega)

theorem W3Region.extent (cfg : BkzConfig) (r : W3Region) :
    totalScratchBytes cfg ≤ r.base cfg ∧ r.limit cfg ≤ w3TotalScratchBytes cfg := by
  unfold W3Region.limit w3TotalScratchBytes W3Region.limit W3Region.base
  refine ⟨w3PrefixBase_mono cfg (Nat.zero_le _), ?_⟩
  have h4 : w3PrefixBase cfg r.ord + (W3Region.ofOrd r.ord).size cfg ≤ w3PrefixBase cfg 4 :=
    w3PrefixBase_step_le cfg (by have := r.ord_le_3; omega)
  rw [r.ofOrd_ord] at h4
  exact h4

theorem W3Region.apart (cfg : BkzConfig) (r1 r2 : W3Region) (hne : r1 ≠ r2) :
    r1.limit cfg ≤ r2.base cfg ∨ r2.limit cfg ≤ r1.base cfg := by
  have hord : r1.ord ≠ r2.ord := fun h => hne (W3Region.ord_inj h)
  unfold W3Region.limit W3Region.base
  rcases Nat.lt_or_gt_of_ne hord with hlt | hgt
  · left; simpa only [r1.ofOrd_ord] using w3PrefixBase_step_le cfg hlt
  · right; simpa only [r2.ofOrd_ord] using w3PrefixBase_step_le cfg hgt

theorem totalScratchBytes_le_w3Total (cfg : BkzConfig) :
    totalScratchBytes cfg ≤ w3TotalScratchBytes cfg := by
  have h := W3Region.extent cfg .w3Persist
  unfold W3Region.limit at h
  omega

theorem w3TotalScratchBytes_lt_44 {cfg : BkzConfig} (hv : cfg.valid) :
    w3TotalScratchBytes cfg + 16 < 2 ^ 44 := by
  have hbeta : cfg.beta ≤ 1024 := le_trans hv.2.2.2.1 hv.2.1
  have hcapP : cfg.capP ≤ 18022400 := cfg.capP_le_wide hv
  have hcapW : cfg.capW ≤ 18022400 := Nat.le_trans cfg.capW_le_capP hcapP
  have hcapC : cfg.capC ≤ 35153 := by unfold BkzConfig.capC; omega
  have hW : (16 + 8 * cfg.capW) * cfg.beta ≤ (16 + 8 * 18022400) * 1024 :=
    Nat.mul_le_mul (by omega) hbeta
  have hP : (16 + 8 * cfg.capP) * (cfg.beta + 1) ≤ (16 + 8 * 18022400) * 1025 :=
    Nat.mul_le_mul (by omega) (by omega)
  have hB : (16 + 8 * cfg.capP) * 1 ≤ 16 + 8 * 18022400 := by omega
  have hC : (16 + 8 * cfg.capC) * cfg.beta ≤ (16 + 8 * 35153) * 1024 :=
    Nat.mul_le_mul (by omega) hbeta
  have hBlk : (16 + 8 * BkzConfig.capRow) * (cfg.beta * 1024) ≤ 320 * (1024 * 1024) := by
    unfold BkzConfig.capRow; omega
  have hbase_le : totalScratchBytes cfg ≤ 4000000000000 := by
    unfold totalScratchBytes BkzRegion.limit BkzRegion.base BkzRegion.size
    simp only [BkzRegion.ord, prefixBase, BkzRegion.ofOrd, BkzRegion.size, BkzRegion.stride,
      BkzRegion.count, BkzConfig.capSmall, scratchBytes]
    omega
  have hdual : dualNuDim cfg ≤ 96 := Nat.min_le_right _ _
  have hdualSq : dualNuDim cfg * dualNuDim cfg ≤ 96 * 96 := Nat.mul_le_mul hdual hdual
  have hS : (16 + 8 * cfg.capC) * 6 ≤ (16 + 8 * 35153) * 6 := by omega
  have hD : (16 + 8 * cfg.capC) * (dualNuDim cfg * dualNuDim cfg) ≤ (16 + 8 * 35153) * (96 * 96) :=
    Nat.mul_le_mul (by omega) hdualSq
  have hY : 8 * cfg.beta ≤ 8 * 1024 := by omega
  unfold w3TotalScratchBytes W3Region.limit W3Region.base W3Region.size
  simp only [W3Region.ord, w3PrefixBase, W3Region.ofOrd, W3Region.size, W3Region.stride, W3Region.count]
  omega

theorem W3Region.stride_lt_33 {cfg : BkzConfig} (_hv : cfg.valid) (r : W3Region) :
    r.stride cfg < 2 ^ 33 := by
  have hcapC : cfg.capC ≤ 35153 := by unfold BkzConfig.capC; omega
  cases r <;> simp only [W3Region.stride] <;> omega

/-! ## Wave-3 Digit32 Cell Arrays (`w3SavedDet`, `w3DualNu`) -/

inductive W3CellKind where
  | w3SavedDet | w3DualNu
  deriving DecidableEq, Repr

def W3CellKind.toRegion : W3CellKind → W3Region
  | .w3SavedDet => .w3SavedDet
  | .w3DualNu   => .w3DualNu

theorem W3CellKind.toRegion_inj {k1 k2 : W3CellKind} (h : k1.toRegion = k2.toRegion) : k1 = k2 := by
  cases k1 <;> cases k2 <;> first | rfl | cases h

def W3CellKind.capacity (cfg : BkzConfig) : W3CellKind → Nat
  | .w3SavedDet => cfg.capC
  | .w3DualNu   => cfg.capC

def W3CellKind.count (cfg : BkzConfig) (k : W3CellKind) : Nat := k.toRegion.count cfg
def W3CellKind.base (cfg : BkzConfig) (k : W3CellKind) : Nat := k.toRegion.base cfg
def W3CellKind.stride (cfg : BkzConfig) (k : W3CellKind) : Nat := k.toRegion.stride cfg

theorem W3CellKind.stride_eq (cfg : BkzConfig) (k : W3CellKind) :
    k.stride cfg = 16 + 8 * k.capacity cfg := by cases k <;> rfl

theorem W3CellKind.capacity_pos (cfg : BkzConfig) (k : W3CellKind) : 0 < k.capacity cfg := by
  cases k <;> exact cfg.capC_pos

theorem W3CellKind.capacity_le {cfg : BkzConfig} (_hv : cfg.valid) (k : W3CellKind) :
    k.capacity cfg ≤ 18022400 := by
  cases k <;> exact (Nat.min_le_left 35153 _).trans (by decide : 35153 ≤ 18022400)

structure W3Cell where
  kind : W3CellKind
  index : Nat
  deriving DecidableEq, Repr

def W3Cell.placed (cfg : BkzConfig) (c : W3Cell) : Prop := c.index < c.kind.count cfg
def W3Cell.offset (cfg : BkzConfig) (c : W3Cell) : Nat := c.kind.base cfg + c.kind.stride cfg * c.index
def W3Cell.finish (cfg : BkzConfig) (c : W3Cell) : Nat := c.offset cfg + c.kind.stride cfg
def W3Cell.pointer (cfg : BkzConfig) (heap : Nat) (c : W3Cell) : Word := BitVec.ofNat 64 (heap + c.offset cfg + 16)
def W3Cell.wordAddress (cfg : BkzConfig) (heap : Nat) (c : W3Cell) (i : Nat) : Word :=
  BitVec.ofNat 64 (heap + c.offset cfg + 8 * i)

theorem W3Cell.extent (cfg : BkzConfig) (c : W3Cell) (hp : c.placed cfg) :
    c.kind.toRegion.base cfg ≤ c.offset cfg ∧ c.finish cfg ≤ c.kind.toRegion.limit cfg := by
  have hmul := Nat.mul_le_mul_left (c.kind.stride cfg) (show c.index + 1 ≤ c.kind.count cfg from hp)
  rw [Nat.mul_add, Nat.mul_one] at hmul
  unfold W3Cell.finish W3Cell.offset W3CellKind.base W3CellKind.stride W3CellKind.count
    W3Region.limit W3Region.size at *
  omega

theorem W3Cell.bounds (cfg : BkzConfig) (c : W3Cell) (hp : c.placed cfg) :
    totalScratchBytes cfg ≤ c.offset cfg ∧ c.finish cfg ≤ w3TotalScratchBytes cfg := by
  have hr := c.kind.toRegion.extent cfg
  have hc := c.extent cfg hp
  omega

theorem W3Cell.word_nat (cfg : BkzConfig) (heap : Nat) (c : W3Cell) (hp : c.placed cfg)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (i : Nat) (hi : i < c.kind.capacity cfg + 2) :
    (c.wordAddress cfg heap i).toNat = heap + c.offset cfg + 8 * i := by
  have hb := c.bounds cfg hp
  have hs := c.kind.stride_eq cfg
  unfold W3Cell.finish at hb
  exact Nat.mod_eq_of_lt (by omega)

theorem W3Cell.apart (cfg : BkzConfig) (c1 c2 : W3Cell)
    (hp1 : c1.placed cfg) (hp2 : c2.placed cfg) (hne : c1 ≠ c2) :
    c1.finish cfg ≤ c2.offset cfg ∨ c2.finish cfg ≤ c1.offset cfg := by
  by_cases hk : c1.kind = c2.kind
  · have hi : c1.index ≠ c2.index := fun h => hne (by cases c1; cases c2; simp_all)
    unfold W3Cell.finish W3Cell.offset
    rw [hk]
    rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
    · left
      have hmul := Nat.mul_le_mul_left (c2.kind.stride cfg) (show c1.index + 1 ≤ c2.index from hlt)
      rw [Nat.mul_add, Nat.mul_one] at hmul; omega
    · right
      have hmul := Nat.mul_le_mul_left (c2.kind.stride cfg) (show c2.index + 1 ≤ c1.index from hgt)
      rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  · have hreg := W3Region.apart cfg c1.kind.toRegion c2.kind.toRegion
      (fun h => hk (W3CellKind.toRegion_inj h))
    have he1 := c1.extent cfg hp1
    have he2 := c2.extent cfg hp2
    omega

theorem W3Cell.words_apart (cfg : BkzConfig) (heap : Nat) (c1 c2 : W3Cell)
    (hp1 : c1.placed cfg) (hp2 : c2.placed cfg) (hne : c1 ≠ c2)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (i j : Nat) (hi : i < c1.kind.capacity cfg + 2) (hj : j < c2.kind.capacity cfg + 2) :
    c1.wordAddress cfg heap i ≠ c2.wordAddress cfg heap j := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  rw [c1.word_nat cfg heap hp1 space i hi, c2.word_nat cfg heap hp2 space j hj] at hn
  have ha := c1.apart cfg c2 hp1 hp2 hne
  have hs1 := c1.kind.stride_eq cfg
  have hs2 := c2.kind.stride_eq cfg
  unfold W3Cell.finish at ha; omega

theorem W3Cell.header_pointer (cfg : BkzConfig) (heap : Nat) (c : W3Cell) :
    c.pointer cfg heap - 16 = BitVec.ofNat 64 (heap + c.offset cfg) := by
  rw [W3Cell.pointer, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem W3Cell.word_header (cfg : BkzConfig) (heap : Nat) (c : W3Cell) (i : Nat) :
    atOffset (c.pointer cfg heap - 16) i = c.wordAddress cfg heap i := by
  rw [c.header_pointer, atOffset, ← BitVec.ofNat_add]; rfl

theorem W3Cell.word_digit (cfg : BkzConfig) (heap : Nat) (c : W3Cell) (i : Nat) :
    atOffset (c.pointer cfg heap) i = c.wordAddress cfg heap (i + 2) := by
  rw [W3Cell.pointer, atOffset, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem W3Cell.outside_floor (cfg : BkzConfig) (heap : Nat) (c : W3Cell) (hp : c.placed cfg)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64) :
    Digit32FloorGeometry.OutsideScratch (heap + 512) (c.pointer cfg heap - 16) (c.kind.capacity cfg + 2) := by
  intro i hi
  rw [c.word_header, c.word_nat cfg heap hp space i hi]
  right
  have hb := c.bounds cfg hp
  have hs := scratchBytes_le_total cfg
  unfold Digit32FloorGeometry.bytes scratchBytes at *
  omega

theorem W3Cell.word_ne_baseCell (cfg : BkzConfig) (heap : Nat) (wc : W3Cell) (c : Cell)
    (hwp : wc.placed cfg) (hcp : c.placed)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (i j : Nat) (hi : i < wc.kind.capacity cfg + 2) (hj : j < c.kind.capacity + 2) :
    wc.wordAddress cfg heap i ≠ c.wordAddress heap j := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  have htot := totalScratchBytes_le_w3Total cfg
  have hbase := scratchBytes_le_total cfg
  rw [wc.word_nat cfg heap hwp space i hi, c.word_nat heap hcp (by omega) j hj] at hn
  have hwb := wc.bounds cfg hwp
  have hcb := c.bounds hcp
  unfold Cell.finish Kind.stride at hcb
  omega

theorem W3Cell.word_ne_bkzCell (cfg : BkzConfig) (heap : Nat) (wc : W3Cell) (bc : BkzCell)
    (hwp : wc.placed cfg) (hbp : bc.placed cfg)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (i j : Nat) (hi : i < wc.kind.capacity cfg + 2) (hj : j < bc.kind.capacity cfg + 2) :
    wc.wordAddress cfg heap i ≠ bc.wordAddress cfg heap j := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  have htot := totalScratchBytes_le_w3Total cfg
  rw [wc.word_nat cfg heap hwp space i hi, bc.word_nat cfg heap hbp (by omega) j hj] at hn
  have hwb := wc.bounds cfg hwp
  have hbb := bc.bounds cfg hbp
  have hs := bc.kind.stride_eq cfg
  unfold BkzCell.finish at hbb
  omega

/-! ## Wave-3 64-bit Scalar Word Arrays (`w3Persist`, `w3DualY`) -/

inductive W3WordKind where
  | w3Persist | w3DualY
  deriving DecidableEq, Repr

def W3WordKind.toRegion : W3WordKind → W3Region
  | .w3Persist => .w3Persist
  | .w3DualY   => .w3DualY

theorem W3WordKind.toRegion_inj {k1 k2 : W3WordKind} (h : k1.toRegion = k2.toRegion) : k1 = k2 := by
  cases k1 <;> cases k2 <;> first | rfl | cases h

theorem W3CellKind.toRegion_ne_word (ck : W3CellKind) (wk : W3WordKind) :
    ck.toRegion ≠ wk.toRegion := by cases ck <;> cases wk <;> decide

def W3WordKind.count (cfg : BkzConfig) (k : W3WordKind) : Nat := k.toRegion.count cfg
def W3WordKind.base (cfg : BkzConfig) (k : W3WordKind) : Nat := k.toRegion.base cfg

structure W3Word where
  kind : W3WordKind
  index : Nat
  deriving DecidableEq, Repr

def W3Word.placed (cfg : BkzConfig) (w : W3Word) : Prop := w.index < w.kind.count cfg
def W3Word.offset (cfg : BkzConfig) (w : W3Word) : Nat := w.kind.base cfg + 8 * w.index
def W3Word.address (cfg : BkzConfig) (heap : Nat) (w : W3Word) : Word := BitVec.ofNat 64 (heap + w.offset cfg)

theorem W3Word.extent (cfg : BkzConfig) (w : W3Word) (hp : w.placed cfg) :
    w.kind.toRegion.base cfg ≤ w.offset cfg ∧ w.offset cfg + 8 ≤ w.kind.toRegion.limit cfg := by
  have hstr : w.kind.toRegion.stride cfg = 8 := by cases w.kind <;> rfl
  unfold W3Word.placed W3WordKind.count at hp
  unfold W3Word.offset W3WordKind.base W3Region.limit W3Region.size
  rw [hstr]; omega

theorem W3Word.bounds (cfg : BkzConfig) (w : W3Word) (hp : w.placed cfg) :
    totalScratchBytes cfg ≤ w.offset cfg ∧ w.offset cfg + 8 ≤ w3TotalScratchBytes cfg := by
  have he := w.kind.toRegion.extent cfg
  have hw := w.extent cfg hp
  omega

theorem W3Word.address_nat (cfg : BkzConfig) (heap : Nat) (w : W3Word) (hp : w.placed cfg)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64) :
    (w.address cfg heap).toNat = heap + w.offset cfg := by
  have hb := w.bounds cfg hp
  exact Nat.mod_eq_of_lt (by omega)

theorem W3Word.apart (cfg : BkzConfig) (heap : Nat) (w1 w2 : W3Word)
    (hp1 : w1.placed cfg) (hp2 : w2.placed cfg) (hne : w1 ≠ w2)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64) :
    w1.address cfg heap ≠ w2.address cfg heap := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  rw [w1.address_nat cfg heap hp1 space, w2.address_nat cfg heap hp2 space] at hn
  by_cases hk : w1.kind = w2.kind
  · have hi : w1.index ≠ w2.index := fun h => hne (by cases w1; cases w2; simp_all)
    unfold W3Word.offset at hn; rw [hk] at hn; omega
  · have hreg := W3Region.apart cfg w1.kind.toRegion w2.kind.toRegion
      (fun h => hk (W3WordKind.toRegion_inj h))
    have he1 := w1.extent cfg hp1
    have he2 := w2.extent cfg hp2
    omega

theorem w3Cell_word_ne_w3Word (cfg : BkzConfig) (heap : Nat) (c : W3Cell) (w : W3Word)
    (hcp : c.placed cfg) (hwp : w.placed cfg)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (i : Nat) (hi : i < c.kind.capacity cfg + 2) :
    c.wordAddress cfg heap i ≠ w.address cfg heap := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  rw [c.word_nat cfg heap hcp space i hi, w.address_nat cfg heap hwp space] at hn
  have hreg := W3Region.apart cfg c.kind.toRegion w.kind.toRegion (c.kind.toRegion_ne_word w.kind)
  have hc := c.extent cfg hcp
  have hw := w.extent cfg hwp
  have hs := c.kind.stride_eq cfg
  unfold W3Cell.finish at hc; omega

/-! ## Strict Disjointness from Base `BkzExtRegs` (Automatic Framing Across `blk03..blk18`!) -/

theorem w3Cell_word_outside_bkzScratch (cfg : BkzConfig) (heap : Nat) (c : W3Cell) (hp : c.placed cfg)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64)
    (i : Nat) (hi : i < c.kind.capacity cfg + 2) :
    heap + totalScratchBytes cfg ≤ (c.wordAddress cfg heap i).toNat := by
  rw [c.word_nat cfg heap hp space i hi]
  have hb := c.bounds cfg hp
  omega

theorem w3Word_outside_bkzScratch (cfg : BkzConfig) (heap : Nat) (w : W3Word) (hp : w.placed cfg)
    (space : heap + w3TotalScratchBytes cfg ≤ 2 ^ 64) :
    heap + totalScratchBytes cfg ≤ (w.address cfg heap).toNat := by
  rw [w.address_nat cfg heap hp space]
  have hb := w.bounds cfg hp
  omega

end HermiteSVP.Bkz.W3Layout
