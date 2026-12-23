import Submission.Bkz.BkzTransport

/-!
# Parameterized BKZ Scratch Layout, Disjointness, and Memory Ports (`ref-dim-512-99`)

Mirrors `build_bkz_layout(..., base_name="ref-dim-512-99")` in `gen_bkz_rv64_w2.py`
bit-for-bit for any `cfg : BkzConfig`:
- `bkzPersist[0..3]` sits right at `heap + CellLayout64.scratchBytes` (`10143924304..10143924336`),
  strictly outside `tightRegions` so `BkzTransport.transport_core` frames it automatically
  across `Initializer64` and `CellOuter64` re-entry.
- `.bkzW`, `.bkzPartial`, `.bkzBudget`, `.bkzC`, `.bkzBlock` (`beta * 512` cells of capacity 12),
  `.bkzSmall` (Digit32 cells) and `.bkzZ`, `.bkzStep`, `.bkzMode`, `.bkzBestZ`, `.bkzScalarTmp`
  (64-bit scalar arrays) are laid out sequentially from `10143924336`, all 8-byte aligned and
  pairwise disjoint.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace HermiteSVP.Bkz.Layout

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll CellLayout64 CellHeap64 Digit32MemorySplice

/-! ## Configuration Parameters -/

structure BkzConfig where
  maxDim : Nat
  beta : Nat
  tours : Nat
  deriving DecidableEq, Repr

namespace BkzConfig

def detLimbs (cfg : BkzConfig) : Nat :=
  min 4753 (max 64 ((cfg.maxDim * 297 + 31) / 32 + 16))

def capW (cfg : BkzConfig) : Nat :=
  max 64 ((cfg.beta - 1) * cfg.detLimbs + 16)

def capP (cfg : BkzConfig) : Nat :=
  cfg.capW + 2 * cfg.detLimbs + 32

def capC (cfg : BkzConfig) : Nat :=
  min 4785 (cfg.detLimbs + 16)

def capRow : Nat := 12
def capSmall : Nat := 2

def valid (cfg : BkzConfig) : Prop :=
  2 ≤ cfg.maxDim ∧ cfg.maxDim ≤ 512 ∧ 1 ≤ cfg.beta ∧ cfg.beta ≤ cfg.maxDim ∧
  cfg.capP + 16 ≤ Kind.wide.capacity

theorem capW_pos (cfg : BkzConfig) : 0 < cfg.capW := by
  unfold capW; omega

theorem capP_pos (cfg : BkzConfig) : 0 < cfg.capP := by
  unfold capP capW; omega

theorem capC_pos (cfg : BkzConfig) : 0 < cfg.capC := by
  unfold capC detLimbs; omega

theorem capW_le_capP (cfg : BkzConfig) : cfg.capW ≤ cfg.capP := by
  unfold capP; omega

theorem capP_le_wide {cfg : BkzConfig} (hv : cfg.valid) : cfg.capP ≤ 1228800 := by
  have h := hv.2.2.2.2
  change cfg.capP + 16 ≤ 1228800 at h
  omega

def cfg_n128_b24_t1760 : BkzConfig := ⟨128, 24, 1760⟩
def cfg_n128_b20_t1485 : BkzConfig := ⟨128, 20, 1485⟩
def cfg_n128_b16_t2672 : BkzConfig := ⟨128, 16, 2672⟩
def cfg_n128_b8_t4023 : BkzConfig := ⟨128, 8, 4023⟩

end BkzConfig

/-! ## Control Slots & Persistent Indices -/

def SLOT_K : Nat := 2
def SLOT_TOUR : Nat := 48
def SLOT_POS : Nat := 49
def SLOT_STOP : Nat := 50
def SLOT_S : Nat := 51
def SLOT_CHANGED : Nat := 52
def SLOT_FOUND : Nat := 53
def SLOT_U : Nat := 54
def SLOT_R : Nat := 55
def SLOT_TOP_NZ : Nat := 56
def SLOT_LIMIT : Nat := 57
def SLOT_TMP0 : Nat := 58
def SLOT_TMP1 : Nat := 59

def PERSIST_ACTIVE : Nat := 0
def PERSIST_TOUR : Nat := 1
def PERSIST_POS : Nat := 2
def PERSIST_CHANGED : Nat := 3

/-! ## Sequential Region Allocation Starting at `CellLayout64.scratchBytes` -/

inductive BkzRegion where
  | persist
  | bkzW
  | bkzPartial
  | bkzBudget
  | bkzC
  | bkzBlock
  | bkzSmall
  | bkzZ
  | bkzStep
  | bkzMode
  | bkzBestZ
  | bkzScalarTmp
  deriving DecidableEq, Repr

def BkzRegion.stride (cfg : BkzConfig) : BkzRegion → Nat
  | .persist      => 8
  | .bkzW         => 16 + 8 * cfg.capW
  | .bkzPartial   => 16 + 8 * cfg.capP
  | .bkzBudget    => 16 + 8 * cfg.capP
  | .bkzC         => 16 + 8 * cfg.capC
  | .bkzBlock     => 16 + 8 * BkzConfig.capRow
  | .bkzSmall     => 16 + 8 * BkzConfig.capSmall
  | .bkzZ         => 8
  | .bkzStep      => 8
  | .bkzMode      => 8
  | .bkzBestZ     => 8
  | .bkzScalarTmp => 8

def BkzRegion.count (cfg : BkzConfig) : BkzRegion → Nat
  | .persist      => 4
  | .bkzW         => cfg.beta
  | .bkzPartial   => cfg.beta + 1
  | .bkzBudget    => 1
  | .bkzC         => cfg.beta
  | .bkzBlock     => cfg.beta * 512
  | .bkzSmall     => 2
  | .bkzZ         => cfg.beta
  | .bkzStep      => cfg.beta
  | .bkzMode      => cfg.beta
  | .bkzBestZ     => cfg.beta
  | .bkzScalarTmp => 2

def BkzRegion.size (cfg : BkzConfig) (r : BkzRegion) : Nat :=
  r.stride cfg * r.count cfg

def BkzRegion.ord : BkzRegion → Nat
  | .persist => 0 | .bkzW => 1 | .bkzPartial => 2 | .bkzBudget => 3
  | .bkzC => 4 | .bkzBlock => 5 | .bkzSmall => 6 | .bkzZ => 7
  | .bkzStep => 8 | .bkzMode => 9 | .bkzBestZ => 10 | .bkzScalarTmp => 11

def BkzRegion.ofOrd : Nat → BkzRegion
  | 0 => .persist | 1 => .bkzW | 2 => .bkzPartial | 3 => .bkzBudget
  | 4 => .bkzC | 5 => .bkzBlock | 6 => .bkzSmall | 7 => .bkzZ
  | 8 => .bkzStep | 9 => .bkzMode | 10 => .bkzBestZ | _ => .bkzScalarTmp

def prefixBase (cfg : BkzConfig) : Nat → Nat
  | 0 => scratchBytes
  | k + 1 => prefixBase cfg k + (BkzRegion.ofOrd k).size cfg

def BkzRegion.base (cfg : BkzConfig) (r : BkzRegion) : Nat :=
  prefixBase cfg r.ord

def BkzRegion.limit (cfg : BkzConfig) (r : BkzRegion) : Nat :=
  r.base cfg + r.size cfg

def totalScratchBytes (cfg : BkzConfig) : Nat :=
  BkzRegion.limit cfg .bkzScalarTmp

def bkzScratchBytes (cfg : BkzConfig) : Nat :=
  totalScratchBytes cfg - scratchBytes

private theorem BkzRegion.ofOrd_ord (r : BkzRegion) : BkzRegion.ofOrd r.ord = r := by
  cases r <;> rfl

private theorem BkzRegion.ord_inj {r1 r2 : BkzRegion} (h : r1.ord = r2.ord) : r1 = r2 := by
  rw [← r1.ofOrd_ord, ← r2.ofOrd_ord, h]

private theorem BkzRegion.ord_le_11 (r : BkzRegion) : r.ord ≤ 11 := by
  cases r <;> decide

theorem BkzRegion.stride_pos (cfg : BkzConfig) (r : BkzRegion) : 0 < r.stride cfg := by
  cases r <;> simp [BkzRegion.stride]

theorem BkzRegion.stride_mod8 (cfg : BkzConfig) (r : BkzRegion) : r.stride cfg % 8 = 0 := by
  cases r <;> simp [BkzRegion.stride]

theorem BkzRegion.size_mod8 (cfg : BkzConfig) (r : BkzRegion) : r.size cfg % 8 = 0 := by
  unfold BkzRegion.size
  rw [Nat.mul_mod, r.stride_mod8 cfg]
  simp

private theorem prefixBase_mod8 (cfg : BkzConfig) (k : Nat) : prefixBase cfg k % 8 = 0 := by
  induction k with
  | zero =>
    change scratchBytes % 8 = 0
    decide
  | succ k ih =>
    unfold prefixBase
    rw [Nat.add_mod, ih, BkzRegion.size_mod8]

theorem BkzRegion.base_mod8 (cfg : BkzConfig) (r : BkzRegion) : r.base cfg % 8 = 0 :=
  prefixBase_mod8 cfg r.ord

private theorem prefixBase_mono (cfg : BkzConfig) {j k : Nat} (h : j ≤ k) :
    prefixBase cfg j ≤ prefixBase cfg k := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    rw [hj]
  | succ k ih =>
    by_cases hlt : j ≤ k
    · exact Nat.le_trans (ih hlt) (Nat.le_add_right _ _)
    · have hj : j = k + 1 := by omega
      rw [hj]

private theorem prefixBase_step_le (cfg : BkzConfig) {j k : Nat} (h : j < k) :
    prefixBase cfg j + (BkzRegion.ofOrd j).size cfg ≤ prefixBase cfg k :=
  prefixBase_mono cfg (show j + 1 ≤ k by omega)

theorem BkzRegion.extent (cfg : BkzConfig) (r : BkzRegion) :
    scratchBytes ≤ r.base cfg ∧ r.limit cfg ≤ totalScratchBytes cfg := by
  unfold BkzRegion.limit totalScratchBytes BkzRegion.limit BkzRegion.base
  refine ⟨prefixBase_mono cfg (Nat.zero_le _), ?_⟩
  have h12 : prefixBase cfg r.ord + (BkzRegion.ofOrd r.ord).size cfg ≤ prefixBase cfg 12 :=
    prefixBase_step_le cfg (by have := r.ord_le_11; omega)
  rw [r.ofOrd_ord] at h12
  exact h12

theorem BkzRegion.apart (cfg : BkzConfig) (r1 r2 : BkzRegion) (hne : r1 ≠ r2) :
    r1.limit cfg ≤ r2.base cfg ∨ r2.limit cfg ≤ r1.base cfg := by
  have hord : r1.ord ≠ r2.ord := fun h => hne (BkzRegion.ord_inj h)
  unfold BkzRegion.limit BkzRegion.base
  rcases Nat.lt_or_gt_of_ne hord with hlt | hgt
  · left; simpa only [r1.ofOrd_ord] using prefixBase_step_le cfg hlt
  · right; simpa only [r2.ofOrd_ord] using prefixBase_step_le cfg hgt

theorem scratchBytes_le_total (cfg : BkzConfig) : scratchBytes ≤ totalScratchBytes cfg := by
  have h := BkzRegion.extent cfg .persist
  unfold BkzRegion.limit at h
  omega

/-- Every valid `ref-dim-512-99` BKZ config fits comfortably inside the 44-bit `loadConst7` range. -/
theorem totalScratchBytes_lt_44 {cfg : BkzConfig} (hv : cfg.valid) :
    totalScratchBytes cfg + 16 < 2 ^ 44 := by
  have hbeta : cfg.beta ≤ 512 := le_trans hv.2.2.2.1 hv.2.1
  have hcapP : cfg.capP ≤ 1228800 := cfg.capP_le_wide hv
  have hcapW : cfg.capW ≤ 1228800 := Nat.le_trans cfg.capW_le_capP hcapP
  have hcapC : cfg.capC ≤ 4785 := by unfold BkzConfig.capC; omega
  have hW : (16 + 8 * cfg.capW) * cfg.beta ≤ (16 + 8 * 1228800) * 512 :=
    Nat.mul_le_mul (by omega) hbeta
  have hP : (16 + 8 * cfg.capP) * (cfg.beta + 1) ≤ (16 + 8 * 1228800) * 513 :=
    Nat.mul_le_mul (by omega) (by omega)
  have hB : (16 + 8 * cfg.capP) * 1 ≤ 16 + 8 * 1228800 := by omega
  have hC : (16 + 8 * cfg.capC) * cfg.beta ≤ (16 + 8 * 4785) * 512 :=
    Nat.mul_le_mul (by omega) hbeta
  have hBlk : (16 + 8 * BkzConfig.capRow) * (cfg.beta * 512) ≤ 112 * (512 * 512) := by
    unfold BkzConfig.capRow; omega
  unfold totalScratchBytes BkzRegion.limit BkzRegion.base BkzRegion.size
  simp only [BkzRegion.ord, prefixBase, BkzRegion.ofOrd, BkzRegion.size, BkzRegion.stride,
    BkzRegion.count, BkzConfig.capSmall, scratchBytes]
  omega

/-- Every region stride fits comfortably inside the 33-bit `loadConst5` range (`≤ 16 + 8 * 1228800`). -/
theorem BkzRegion.stride_lt_33 {cfg : BkzConfig} (hv : cfg.valid) (r : BkzRegion) :
    r.stride cfg < 2 ^ 33 := by
  have hcapP : cfg.capP ≤ 1228800 := cfg.capP_le_wide hv
  have hcapW : cfg.capW ≤ 1228800 := Nat.le_trans cfg.capW_le_capP hcapP
  have hcapC : cfg.capC ≤ 4785 := by unfold BkzConfig.capC; omega
  cases r <;> simp only [BkzRegion.stride, BkzConfig.capRow, BkzConfig.capSmall] <;> omega

theorem totalScratchBytes_n128_b24_t1760 :
    bkzScratchBytes BkzConfig.cfg_n128_b24_t1760 = 13203280 ∧
    totalScratchBytes BkzConfig.cfg_n128_b24_t1760 = 10157127584 := by decide

theorem totalScratchBytes_n128_b8_t4023 :
    bkzScratchBytes BkzConfig.cfg_n128_b8_t4023 = 1948752 ∧
    totalScratchBytes BkzConfig.cfg_n128_b8_t4023 = 10145873056 := by decide

/-! ## Digit32 Cell Arrays & 64-bit Scalar Word Arrays -/

inductive BkzCellKind where
  | bkzW | bkzPartial | bkzBudget | bkzC | bkzBlock | bkzSmall
  deriving DecidableEq, Repr

def BkzCellKind.toRegion : BkzCellKind → BkzRegion
  | .bkzW       => .bkzW
  | .bkzPartial => .bkzPartial
  | .bkzBudget  => .bkzBudget
  | .bkzC       => .bkzC
  | .bkzBlock   => .bkzBlock
  | .bkzSmall   => .bkzSmall

theorem BkzCellKind.toRegion_inj {k1 k2 : BkzCellKind} (h : k1.toRegion = k2.toRegion) : k1 = k2 := by
  cases k1 <;> cases k2 <;> first | rfl | cases h

def BkzCellKind.capacity (cfg : BkzConfig) : BkzCellKind → Nat
  | .bkzW       => cfg.capW
  | .bkzPartial => cfg.capP
  | .bkzBudget  => cfg.capP
  | .bkzC       => cfg.capC
  | .bkzBlock   => BkzConfig.capRow
  | .bkzSmall   => BkzConfig.capSmall

def BkzCellKind.count (cfg : BkzConfig) (k : BkzCellKind) : Nat :=
  k.toRegion.count cfg

def BkzCellKind.base (cfg : BkzConfig) (k : BkzCellKind) : Nat :=
  k.toRegion.base cfg

def BkzCellKind.stride (cfg : BkzConfig) (k : BkzCellKind) : Nat :=
  k.toRegion.stride cfg

theorem BkzCellKind.stride_eq (cfg : BkzConfig) (k : BkzCellKind) :
    k.stride cfg = 16 + 8 * k.capacity cfg := by
  cases k <;> rfl

theorem BkzCellKind.capacity_pos (cfg : BkzConfig) (k : BkzCellKind) : 0 < k.capacity cfg := by
  cases k with
  | bkzW => exact cfg.capW_pos
  | bkzPartial => exact cfg.capP_pos
  | bkzBudget => exact cfg.capP_pos
  | bkzC => exact cfg.capC_pos
  | bkzBlock => simp [capacity, BkzConfig.capRow]
  | bkzSmall => simp [capacity, BkzConfig.capSmall]

theorem BkzCellKind.capacity_le {cfg : BkzConfig} (hv : cfg.valid) (k : BkzCellKind) :
    k.capacity cfg ≤ 1228800 := by
  have hP := cfg.capP_le_wide hv
  have hW := Nat.le_trans cfg.capW_le_capP hP
  cases k with
  | bkzW => exact hW
  | bkzPartial => exact hP
  | bkzBudget => exact hP
  | bkzC => exact (Nat.min_le_left 4785 _).trans (by decide : 4785 ≤ 1228800)
  | bkzBlock => change 12 ≤ 1228800; decide
  | bkzSmall => change 2 ≤ 1228800; decide

structure BkzCell where
  kind : BkzCellKind
  index : Nat
  deriving DecidableEq, Repr

def BkzCell.placed (cfg : BkzConfig) (c : BkzCell) : Prop :=
  c.index < c.kind.count cfg

def BkzCell.offset (cfg : BkzConfig) (c : BkzCell) : Nat :=
  c.kind.base cfg + c.kind.stride cfg * c.index

def BkzCell.finish (cfg : BkzConfig) (c : BkzCell) : Nat :=
  c.offset cfg + c.kind.stride cfg

def BkzCell.pointer (cfg : BkzConfig) (heap : Nat) (c : BkzCell) : Word :=
  BitVec.ofNat 64 (heap + c.offset cfg + 16)

def BkzCell.wordAddress (cfg : BkzConfig) (heap : Nat) (c : BkzCell) (i : Nat) : Word :=
  BitVec.ofNat 64 (heap + c.offset cfg + 8 * i)

theorem BkzCell.extent (cfg : BkzConfig) (c : BkzCell) (hp : c.placed cfg) :
    c.kind.toRegion.base cfg ≤ c.offset cfg ∧ c.finish cfg ≤ c.kind.toRegion.limit cfg := by
  have hmul := Nat.mul_le_mul_left (c.kind.stride cfg) (show c.index + 1 ≤ c.kind.count cfg from hp)
  rw [Nat.mul_add, Nat.mul_one] at hmul
  unfold BkzCell.finish BkzCell.offset BkzCellKind.base BkzCellKind.stride BkzCellKind.count
    BkzRegion.limit BkzRegion.size at *
  omega

theorem BkzCell.bounds (cfg : BkzConfig) (c : BkzCell) (hp : c.placed cfg) :
    scratchBytes ≤ c.offset cfg ∧ c.finish cfg ≤ totalScratchBytes cfg := by
  have he := c.kind.toRegion.extent cfg
  have hc := c.extent cfg hp
  omega

theorem BkzCell.offset_mod8 (cfg : BkzConfig) (c : BkzCell) : c.offset cfg % 8 = 0 := by
  unfold BkzCell.offset BkzCellKind.base BkzCellKind.stride
  rw [Nat.add_mod, Nat.mul_mod, c.kind.toRegion.base_mod8 cfg, c.kind.toRegion.stride_mod8 cfg]
  simp

theorem BkzCell.apart (cfg : BkzConfig) (c1 c2 : BkzCell) (hp1 : c1.placed cfg) (hp2 : c2.placed cfg)
    (hne : c1 ≠ c2) : c1.finish cfg ≤ c2.offset cfg ∨ c2.finish cfg ≤ c1.offset cfg := by
  by_cases hkind : c1.kind = c2.kind
  · have hidx : c1.index ≠ c2.index := by
      intro heq; apply hne; cases c1; cases c2; simp_all
    rcases Nat.lt_or_gt_of_ne hidx with hlt | hgt
    · left
      have hm := Nat.mul_le_mul_left (c1.kind.stride cfg) (show c1.index + 1 ≤ c2.index by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm
      unfold BkzCell.finish BkzCell.offset; rw [← hkind]; omega
    · right
      have hm := Nat.mul_le_mul_left (c2.kind.stride cfg) (show c2.index + 1 ≤ c1.index by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm
      unfold BkzCell.finish BkzCell.offset; rw [hkind]; omega
  · have hrne : c1.kind.toRegion ≠ c2.kind.toRegion := fun h => hkind (BkzCellKind.toRegion_inj h)
    have hreg := BkzRegion.apart cfg c1.kind.toRegion c2.kind.toRegion hrne
    have he1 := c1.extent cfg hp1
    have he2 := c2.extent cfg hp2
    omega

theorem BkzCell.pointer_nat (cfg : BkzConfig) (heap : Nat) (c : BkzCell) (hp : c.placed cfg)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64) :
    (c.pointer cfg heap).toNat = heap + c.offset cfg + 16 := by
  have hb := c.bounds cfg hp
  have hcap := c.kind.capacity_pos cfg
  have hstr := c.kind.stride_eq cfg
  unfold BkzCell.finish at hb
  exact Nat.mod_eq_of_lt (by omega)

theorem BkzCell.pointer_space (cfg : BkzConfig) (heap : Nat) (c : BkzCell) (hp : c.placed cfg)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64) :
    16 ≤ (c.pointer cfg heap).toNat ∧ (c.pointer cfg heap).toNat + 8 * c.kind.capacity cfg ≤ 2 ^ 64 := by
  rw [c.pointer_nat cfg heap hp space]
  have hb := c.bounds cfg hp
  have hstr := c.kind.stride_eq cfg
  unfold BkzCell.finish at hb
  omega

theorem BkzCell.word_nat (cfg : BkzConfig) (heap : Nat) (c : BkzCell) (hp : c.placed cfg)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64) (i : Nat) (hi : i < c.kind.capacity cfg + 2) :
    (c.wordAddress cfg heap i).toNat = heap + c.offset cfg + 8 * i := by
  have hb := c.bounds cfg hp
  have hstr := c.kind.stride_eq cfg
  unfold BkzCell.finish at hb
  exact Nat.mod_eq_of_lt (by omega)

theorem BkzCell.header_pointer (cfg : BkzConfig) (heap : Nat) (c : BkzCell) :
    c.pointer cfg heap - 16 = BitVec.ofNat 64 (heap + c.offset cfg) := by
  rw [BkzCell.pointer, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem BkzCell.word_header (cfg : BkzConfig) (heap : Nat) (c : BkzCell) (i : Nat) :
    atOffset (c.pointer cfg heap - 16) i = c.wordAddress cfg heap i := by
  rw [c.header_pointer, atOffset, ← BitVec.ofNat_add]; rfl

theorem BkzCell.word_digit (cfg : BkzConfig) (heap : Nat) (c : BkzCell) (i : Nat) :
    atOffset (c.pointer cfg heap) i = c.wordAddress cfg heap (i + 2) := by
  rw [BkzCell.pointer, atOffset, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem BkzCell.words_apart (cfg : BkzConfig) (heap : Nat) (c1 c2 : BkzCell)
    (hp1 : c1.placed cfg) (hp2 : c2.placed cfg) (hne : c1 ≠ c2)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64)
    (i j : Nat) (hi : i < c1.kind.capacity cfg + 2) (hj : j < c2.kind.capacity cfg + 2) :
    c1.wordAddress cfg heap i ≠ c2.wordAddress cfg heap j := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  rw [c1.word_nat cfg heap hp1 space i hi, c2.word_nat cfg heap hp2 space j hj] at hn
  have ha := c1.apart cfg c2 hp1 hp2 hne
  have hs1 := c1.kind.stride_eq cfg
  have hs2 := c2.kind.stride_eq cfg
  unfold BkzCell.finish at ha
  omega

theorem BkzCell.word_ne_baseCell (cfg : BkzConfig) (heap : Nat) (bc : BkzCell) (c : Cell)
    (hbp : bc.placed cfg) (hcp : c.placed)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64)
    (i j : Nat) (hi : i < bc.kind.capacity cfg + 2) (hj : j < c.kind.capacity + 2) :
    bc.wordAddress cfg heap i ≠ c.wordAddress heap j := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  have hbase_space : heap + scratchBytes ≤ 2 ^ 64 := by
    have := scratchBytes_le_total cfg; omega
  rw [bc.word_nat cfg heap hbp space i hi, c.word_nat heap hcp hbase_space j hj] at hn
  have hbb := bc.bounds cfg hbp
  have hcb := c.bounds hcp
  unfold Cell.finish Kind.stride at hcb
  omega

theorem BkzCell.outside_floor (cfg : BkzConfig) (heap : Nat) (c : BkzCell) (hp : c.placed cfg)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64) :
    Digit32FloorGeometry.OutsideScratch (heap + 512) (c.pointer cfg heap - 16) (c.kind.capacity cfg + 2) := by
  intro i hi
  rw [c.word_header, c.word_nat cfg heap hp space i hi]
  right
  have hb := c.bounds cfg hp
  unfold Digit32FloorGeometry.bytes scratchBytes at *
  omega

/-! ## 64-bit Scalar Word Arrays (`bkzPersist`, `bkzZ`, `bkzStep`, `bkzMode`, `bkzBestZ`, `bkzScalarTmp`) -/

inductive BkzWordKind where
  | persist | bkzZ | bkzStep | bkzMode | bkzBestZ | bkzScalarTmp
  deriving DecidableEq, Repr

def BkzWordKind.toRegion : BkzWordKind → BkzRegion
  | .persist      => .persist
  | .bkzZ         => .bkzZ
  | .bkzStep      => .bkzStep
  | .bkzMode      => .bkzMode
  | .bkzBestZ     => .bkzBestZ
  | .bkzScalarTmp => .bkzScalarTmp

theorem BkzWordKind.toRegion_inj {k1 k2 : BkzWordKind} (h : k1.toRegion = k2.toRegion) : k1 = k2 := by
  cases k1 <;> cases k2 <;> first | rfl | cases h

theorem BkzCellKind.toRegion_ne_word (ck : BkzCellKind) (wk : BkzWordKind) :
    ck.toRegion ≠ wk.toRegion := by
  cases ck <;> cases wk <;> decide

def BkzWordKind.count (cfg : BkzConfig) (k : BkzWordKind) : Nat :=
  k.toRegion.count cfg

def BkzWordKind.base (cfg : BkzConfig) (k : BkzWordKind) : Nat :=
  k.toRegion.base cfg

structure BkzWord where
  kind : BkzWordKind
  index : Nat
  deriving DecidableEq, Repr

def BkzWord.placed (cfg : BkzConfig) (w : BkzWord) : Prop :=
  w.index < w.kind.count cfg

def BkzWord.offset (cfg : BkzConfig) (w : BkzWord) : Nat :=
  w.kind.base cfg + 8 * w.index

def BkzWord.address (cfg : BkzConfig) (heap : Nat) (w : BkzWord) : Word :=
  BitVec.ofNat 64 (heap + w.offset cfg)

theorem BkzWord.extent (cfg : BkzConfig) (w : BkzWord) (hp : w.placed cfg) :
    w.kind.toRegion.base cfg ≤ w.offset cfg ∧ w.offset cfg + 8 ≤ w.kind.toRegion.limit cfg := by
  have hstr : w.kind.toRegion.stride cfg = 8 := by cases w.kind <;> rfl
  unfold BkzWord.placed BkzWordKind.count at hp
  unfold BkzWord.offset BkzWordKind.base BkzRegion.limit BkzRegion.size
  rw [hstr]; omega

theorem BkzWord.bounds (cfg : BkzConfig) (w : BkzWord) (hp : w.placed cfg) :
    scratchBytes ≤ w.offset cfg ∧ w.offset cfg + 8 ≤ totalScratchBytes cfg := by
  have he := w.kind.toRegion.extent cfg
  have hw := w.extent cfg hp
  omega

theorem BkzWord.offset_mod8 (cfg : BkzConfig) (w : BkzWord) : w.offset cfg % 8 = 0 := by
  unfold BkzWord.offset BkzWordKind.base
  rw [Nat.add_mod, w.kind.toRegion.base_mod8 cfg]
  omega

theorem BkzWord.address_nat (cfg : BkzConfig) (heap : Nat) (w : BkzWord) (hp : w.placed cfg)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64) :
    (w.address cfg heap).toNat = heap + w.offset cfg := by
  have hb := w.bounds cfg hp
  exact Nat.mod_eq_of_lt (by omega)

theorem BkzWord.apart (cfg : BkzConfig) (heap : Nat) (w1 w2 : BkzWord)
    (hp1 : w1.placed cfg) (hp2 : w2.placed cfg) (hne : w1 ≠ w2)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64) :
    w1.address cfg heap ≠ w2.address cfg heap := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  rw [w1.address_nat cfg heap hp1 space, w2.address_nat cfg heap hp2 space] at hn
  by_cases hk : w1.kind = w2.kind
  · have hi : w1.index ≠ w2.index := by intro h; apply hne; cases w1; cases w2; simp_all
    unfold BkzWord.offset at hn; rw [hk] at hn; omega
  · have hreg := BkzRegion.apart cfg w1.kind.toRegion w2.kind.toRegion
      (fun h => hk (BkzWordKind.toRegion_inj h))
    have he1 := w1.extent cfg hp1
    have he2 := w2.extent cfg hp2
    omega

theorem bkzCell_word_ne_bkzWord (cfg : BkzConfig) (heap : Nat) (c : BkzCell) (w : BkzWord)
    (hcp : c.placed cfg) (hwp : w.placed cfg)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64)
    (i : Nat) (hi : i < c.kind.capacity cfg + 2) :
    c.wordAddress cfg heap i ≠ w.address cfg heap := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  rw [c.word_nat cfg heap hcp space i hi, w.address_nat cfg heap hwp space] at hn
  have hreg := BkzRegion.apart cfg c.kind.toRegion w.kind.toRegion (c.kind.toRegion_ne_word w.kind)
  have hec := c.extent cfg hcp
  have hew := w.extent cfg hwp
  have hstr := c.kind.stride_eq cfg
  unfold BkzCell.finish at hec
  omega

theorem bkzWord_ne_baseCell (cfg : BkzConfig) (heap : Nat) (w : BkzWord) (c : Cell)
    (hwp : w.placed cfg) (hcp : c.placed)
    (space : heap + totalScratchBytes cfg ≤ 2 ^ 64)
    (j : Nat) (hj : j < c.kind.capacity + 2) :
    w.address cfg heap ≠ c.wordAddress heap j := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  have hbase_space : heap + scratchBytes ≤ 2 ^ 64 := by
    have := scratchBytes_le_total cfg; omega
  rw [w.address_nat cfg heap hwp space, c.word_nat heap hcp hbase_space j hj] at hn
  have hwb := w.bounds cfg hwp
  have hcb := c.bounds hcp
  unfold Cell.finish Kind.stride at hcb
  omega

theorem bkzWord_outside_tightRegions (cfg : BkzConfig) {p k a b : Nat} (w : BkzWord) (hp : w.placed cfg)
    (space : (riscvDimensionOutputBase p k + outputBytes p k a b) + totalScratchBytes cfg ≤ 2 ^ 64) :
    Transport.OutsideRegions (Transport.tightRegions p k a b)
      (w.address cfg (riscvDimensionOutputBase p k + outputBytes p k a b)) := by
  apply Transport.tightRegions_outside_above
  rw [w.address_nat cfg _ hp space]
  have hb := w.bounds cfg hp
  omega

theorem bkzCell_outside_tightRegions (cfg : BkzConfig) {p k a b : Nat} (c : BkzCell) (hp : c.placed cfg)
    (space : (riscvDimensionOutputBase p k + outputBytes p k a b) + totalScratchBytes cfg ≤ 2 ^ 64)
    (i : Nat) (hi : i < c.kind.capacity cfg + 2) :
    Transport.OutsideRegions (Transport.tightRegions p k a b)
      (c.wordAddress cfg (riscvDimensionOutputBase p k + outputBytes p k a b) i) := by
  apply Transport.tightRegions_outside_above
  rw [c.word_nat cfg _ hp space i hi]
  have hb := c.bounds cfg hp
  omega

/-! ## Extended Memory Access Ports Covering `[heap, heap + totalScratchBytes cfg)` -/

structure BkzAccess (cfg : BkzConfig) (image : Image) (regions : Option MemoryRegions) (heap : Nat) : Prop where
  aligned : heap % 8 = 0
  space : heap + totalScratchBytes cfg ≤ 2 ^ 64
  word : ∀ offset < totalScratchBytes cfg, offset % 8 = 0 →
    NormalizedQuotientSafety.ReadWrite image regions (BitVec.ofNat 64 (heap + offset))

theorem BkzAccess.toBase {cfg : BkzConfig} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : BkzAccess cfg image regions heap) :
    CellPorts64.Access image regions heap := by
  have hle := scratchBytes_le_total cfg
  exact ⟨acc.aligned, fun offset hlt hmod => acc.word offset (by omega) hmod⟩

theorem BkzAccess.bkzCell_word {cfg : BkzConfig} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : BkzAccess cfg image regions heap) (c : BkzCell) (hp : c.placed cfg)
    (i : Nat) (hi : i < c.kind.capacity cfg + 2) :
    NormalizedQuotientSafety.ReadWrite image regions (c.wordAddress cfg heap i) := by
  have hcb := c.bounds cfg hp
  have hca := c.offset_mod8 cfg
  have hstr := c.kind.stride_eq cfg
  unfold BkzCell.finish at hcb
  have h := acc.word (c.offset cfg + 8 * i) (by omega) (by omega)
  simpa only [BkzCell.wordAddress, Nat.add_assoc] using h

theorem BkzAccess.bkzWord {cfg : BkzConfig} {image : Image} {regions : Option MemoryRegions} {heap : Nat}
    (acc : BkzAccess cfg image regions heap) (w : BkzWord) (hp : w.placed cfg) :
    NormalizedQuotientSafety.ReadWrite image regions (w.address cfg heap) := by
  have hwb := w.bounds cfg hp
  have hwa := w.offset_mod8 cfg
  exact acc.word (w.offset cfg) (by omega) hwa

theorem bkzAccess_of_regions {cfg : BkzConfig} {image : Image} {regs : MemoryRegions} {heap : Nat}
    (halign : heap % 8 = 0)
    (hspace : heap + totalScratchBytes cfg ≤ 2 ^ 64)
    (hscratch : regs.scratch.1 ≤ heap ∧ heap + totalScratchBytes cfg ≤ regs.scratch.1 + regs.scratch.2) :
    BkzAccess cfg image (some regs) heap := by
  refine ⟨halign, hspace, fun offset hlt hmod => ?_⟩
  have htmod : totalScratchBytes cfg % 8 = 0 := by
    unfold totalScratchBytes BkzRegion.limit
    rw [Nat.add_mod, BkzRegion.base_mod8, BkzRegion.size_mod8]
  have hlt8 : offset + 8 ≤ totalScratchBytes cfg := by omega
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

end HermiteSVP.Bkz.Layout

#print axioms HermiteSVP.Bkz.Layout.BkzRegion.apart
#print axioms HermiteSVP.Bkz.Layout.BkzCell.words_apart
#print axioms HermiteSVP.Bkz.Layout.BkzAccess.toBase
#print axioms HermiteSVP.Bkz.Layout.bkzAccess_of_regions
#print axioms HermiteSVP.Bkz.Layout.totalScratchBytes_lt_44
