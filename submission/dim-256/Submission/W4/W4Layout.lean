import Submission.Bkz.BkzW3Layout

/-!
# Wave-4 Birthday-Collision Scratch Layout & Disjointness (`Submission/W4/W4Layout.lean`)

Placed sequentially immediately after `Bkz.W3Layout.w3TotalScratchBytes w4.bkzCfg`, so EVERY
Wave-4 region is:
1. 8-byte aligned and pairwise disjoint;
2. Strictly outside `CellLayout64.scratchBytes` (framed automatically across `Initializer64` & `CellOuter64`);
3. Strictly outside `BkzLayout.totalScratchBytes` (framed automatically across Primal `blk03..blk18`);
4. Strictly outside `W3Layout.w3TotalScratchBytes` (framed automatically across ALL Wave-3 `blk36..blk44`!).

Uses Wave-1's already-verified `Digit32` cell format for `w4MuTilde`, `w4U1`, `w4U2`, `w4Work`,
and `w4Block`, so all arbitrary-precision arithmetic (`μ̃`, Babai lifting, Euclidean floor,
vector reconstruction `v = ∑ (u₁ - u₂) b_j`) reuses `LEAF_FLOOR`, `LEAF_MUL`, `LEAF_ADD`,
and `LEAF_COPY` with zero new multi-limb carry proofs!

Supports BOTH memory tiers from one parameterized `W4Config`:
- Compact Terabit tier (`mLog2 = 30`/`31`, `128 B/entry` table → `~3.5–4.6 Tb` total)
- Max-`γ` Exabit tier (`mLog2 = 56`, `2^{63} B = 8.0 EiB = 73.79 Eb` table `< 2^{64} B` RV64IM RAM cap!)

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace HermiteSVP.W4.Layout

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll CellLayout64 CellHeap64 Digit32MemorySplice
open HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout

/-- Unified Wave-4 configuration wrapping the underlying Wave-3 `BkzConfig`. -/
structure W4Config where
  bkzCfg      : BkzConfig
  w4MinDim    : Nat   -- Below `w4MinDim`, Wave-3 already beats target `a/b`, so skip Wave-4
  w4SlideBeta : Nat   -- Slide cleanup block size `β_s` (`≤ bkzCfg.beta`)
  w4SlideB1   : Nat   -- Slide inner clean size `b1` (`bkzCfg.betaLvl1` or `bkzCfg.betaLvl2`)
  w4SlideFuel : Nat   -- Worst-case Slide outer sweep bound (provably never exhausted)
  w4Beta      : Nat   -- Outer Wave-4 Primal BKZ block size (`0` = 1-call mode!)
  w4Tours     : Nat   -- Outer Wave-4 Primal BKZ tour count (`0` = 1-call mode!)
  mLog2       : Nat   -- Table size `M = 2^mLog2` (`30`/`31` for ~Tb tier, `56` for 8 EiB tier)
  bBits       : Nat   -- Quantization budget `B = ∑ p_i` (`≤ 320`, packed into 5 × 64-bit words)
  eBits       : Nat   -- Sampling budget `E = ∑ e_i` (`≤ 384`, packed into 6 × 64-bit words)
  tQueries    : Nat   -- Query count `T` per birthday call (`< 2^256`, stored in 4 × 64-bit words)
  wMuDigits   : Nat   -- `Digit32` limb count for `2^{32 * wMuDigits}` fractional scale (`8..22`)
  w4WorkCap   : Nat   -- Limb capacity of `w4Work` / `w4Block` cells (`≥ 2 * wMuDigits + 4`, e.g. `64`)
  w4BlockRows : Nat   -- Rows allocated in `w4Block` (`max 1 w4Beta`)
  deriving DecidableEq, Repr

/-- Table entry stride: `128` bytes = `16` 64-bit words (`5` key + `6` z_seed + `5` pad). -/
def W4_ENTRY_WORDS : Nat := 16
def W4_ENTRY_BYTES : Nat := 128

/-- Number of 64-bit key words (`5 * 64 = 320 ≥ B`) and seed words (`6 * 64 = 384 ≥ E`). -/
def W4_KEY_WORDS  : Nat := 5
def W4_SEED_WORDS : Nat := 6

/-! ## Wave-4 Persistent Control Word Offsets (`w4Persist[0..31]`) -/

def W4P_STATE       : Nat := 0   -- `0` = first entry, `1` = Slide active, `2` = Birthday done
def W4P_SLIDE_PHASE : Nat := 1   -- `0` = Primal blocks, `1` = Dual bridges
def W4P_SLIDE_Q     : Nat := 2   -- Current Slide block index `q`
def W4P_SLIDE_ANY   : Nat := 3   -- Any block changed in current Slide sweep (`0`/`1`)
def W4P_SLIDE_FUEL  : Nat := 4   -- Remaining Slide outer sweeps
def W4P_MSTAR       : Nat := 5   -- Chosen argmin prefix dimension `m* ∈ [1, k]`
def W4P_HIT_FLAG    : Nat := 6   -- `1` if non-trivial collision found
def W4P_QCNT0       : Nat := 7   -- 256-bit query counter word 0 (LSB)
def W4P_QCNT1       : Nat := 8   -- 256-bit query counter word 1
def W4P_QCNT2       : Nat := 9   -- 256-bit query counter word 2
def W4P_QCNT3       : Nat := 10  -- 256-bit query counter word 3 (MSB)
def W4P_BITONIC_K   : Nat := 11  -- Bitonic sort outer power `k`
def W4P_BITONIC_J   : Nat := 12  -- Bitonic sort inner distance `j`
def W4P_Z1_BASE     : Nat := 16  -- `w4Persist[16..21]`: collision seed 1 (`6` words)
def W4P_Z2_BASE     : Nat := 22  -- `w4Persist[22..27]`: collision seed 2 (`6` words)
def W4P_RET_RA      : Nat := 28  -- Saved return address for Wave-4 internal leaves
def W4P_TMP0        : Nat := 29  -- Scratch scalar 0
def W4P_TMP1        : Nat := 30  -- Scratch scalar 1
def W4P_TMP2        : Nat := 31  -- Scratch scalar 2

/-! ## Sequential Wave-4 Region Allocation Starting at `w3TotalScratchBytes cfg` -/

inductive W4Region where
  | w4Persist   -- `32` 64-bit control words
  | w4LogW      -- `maxDim` 64-bit `bitLen8` log-GS-norm-sq words
  | w4P         -- `maxDim` 64-bit quantization bit counts `p_i`
  | w4E         -- `maxDim` 64-bit sampling bit counts `e_i`
  | w4QueryBuf  -- `16` 64-bit words (`128 B`) current sample `(key[0..4], seed[0..5], pad)`
  | w4ZRaw      -- `maxDim` 64-bit unpacked non-negative `z_i ∈ [0, 2^{e_i})`
  | w4MuTilde   -- `maxDim * maxDim` `Digit32` cells of capacity `wMuDigits + 2`
  | w4U1        -- `maxDim` `Digit32` cells of capacity `w4WorkCap`
  | w4U2        -- `maxDim` `Digit32` cells of capacity `w4WorkCap`
  | w4Work      -- `16` `Digit32` scratch cells of capacity `w4WorkCap`
  | w4Block     -- `w4BlockRows * maxDim` `Digit32` cells of capacity `w4WorkCap`
  | w4SavedDet  -- `32` `Digit32` cells of capacity `bkzCfg.capC` (Slide cut snapshots)
  | w4Table     -- `2^mLog2` entries of `128` bytes (`16` words) each
  deriving DecidableEq, Repr

def W4Region.stride (w4 : W4Config) : W4Region → Nat
  | .w4Persist  => 8
  | .w4LogW     => 8
  | .w4P        => 8
  | .w4E        => 8
  | .w4QueryBuf => 8
  | .w4ZRaw     => 8
  | .w4MuTilde  => 16 + 8 * (w4.wMuDigits + 2)
  | .w4U1       => 16 + 8 * w4.w4WorkCap
  | .w4U2       => 16 + 8 * w4.w4WorkCap
  | .w4Work     => 16 + 8 * w4.w4WorkCap
  | .w4Block    => 16 + 8 * w4.w4WorkCap
  | .w4SavedDet => 16 + 8 * w4.bkzCfg.capC
  | .w4Table    => W4_ENTRY_BYTES

def W4Region.count (w4 : W4Config) : W4Region → Nat
  | .w4Persist  => 32
  | .w4LogW     => w4.bkzCfg.maxDim + 1
  | .w4P        => w4.bkzCfg.maxDim
  | .w4E        => w4.bkzCfg.maxDim
  | .w4QueryBuf => W4_ENTRY_WORDS
  | .w4ZRaw     => w4.bkzCfg.maxDim
  | .w4MuTilde  => w4.bkzCfg.maxDim * w4.bkzCfg.maxDim
  | .w4U1       => w4.bkzCfg.maxDim
  | .w4U2       => w4.bkzCfg.maxDim
  | .w4Work     => 16
  | .w4Block    => w4.w4BlockRows * w4.bkzCfg.maxDim
  | .w4SavedDet => 32
  | .w4Table    => 2 ^ w4.mLog2

def W4Region.size (w4 : W4Config) (r : W4Region) : Nat :=
  r.stride w4 * r.count w4

def W4Region.ord : W4Region → Nat
  | .w4Persist  => 0
  | .w4LogW     => 1
  | .w4P        => 2
  | .w4E        => 3
  | .w4QueryBuf => 4
  | .w4ZRaw     => 5
  | .w4MuTilde  => 6
  | .w4U1       => 7
  | .w4U2       => 8
  | .w4Work     => 9
  | .w4Block    => 10
  | .w4SavedDet => 11
  | .w4Table    => 12

def W4Region.ofOrd : Nat → W4Region
  | 0 => .w4Persist | 1 => .w4LogW | 2 => .w4P | 3 => .w4E
  | 4 => .w4QueryBuf | 5 => .w4ZRaw | 6 => .w4MuTilde | 7 => .w4U1
  | 8 => .w4U2 | 9 => .w4Work | 10 => .w4Block | 11 => .w4SavedDet | _ => .w4Table

/-- 48 MiB safety guard between Wave-3 scratch (`w3TotalScratchBytes`) and Wave-4 regions:
strictly exceeds the maximum `fixedSpaceBits maxDim maxDim - fixedSpaceBits p k` byte delta
(`≤ 42.02 MiB` for `maxDim ≤ 1024, outputLimbs ≤ 9`), so EVERY Wave-4 word and cell is
strictly `OutsideRegions (bkzExtRegs ... w4SpaceBitsW3)` for ALL `k ≤ p ≤ maxDim`! -/
def W4_GAP_BYTES : Nat := 50331648

def w4PrefixBase (w4 : W4Config) : Nat → Nat
  | 0 => W4_GAP_BYTES + w3TotalScratchBytes w4.bkzCfg
  | k + 1 => w4PrefixBase w4 k + (W4Region.ofOrd k).size w4

def W4Region.base (w4 : W4Config) (r : W4Region) : Nat :=
  w4PrefixBase w4 r.ord

def W4Region.limit (w4 : W4Config) (r : W4Region) : Nat :=
  r.base w4 + r.size w4

def w4TotalScratchBytes (w4 : W4Config) : Nat :=
  W4Region.limit w4 .w4Table

private theorem W4Region.ofOrd_ord (r : W4Region) : W4Region.ofOrd r.ord = r := by
  cases r <;> rfl

private theorem W4Region.ord_inj {r1 r2 : W4Region} (h : r1.ord = r2.ord) : r1 = r2 := by
  rw [← r1.ofOrd_ord, ← r2.ofOrd_ord, h]

private theorem W4Region.ord_le_12 (r : W4Region) : r.ord ≤ 12 := by
  cases r <;> decide

theorem W4Region.stride_pos (w4 : W4Config) (r : W4Region) : 0 < r.stride w4 := by
  cases r <;> simp [W4Region.stride, W4_ENTRY_BYTES]

theorem W4Region.stride_mod8 (w4 : W4Config) (r : W4Region) : r.stride w4 % 8 = 0 := by
  cases r <;> simp [W4Region.stride, W4_ENTRY_BYTES]

theorem W4Region.size_mod8 (w4 : W4Config) (r : W4Region) : r.size w4 % 8 = 0 := by
  unfold W4Region.size
  rw [Nat.mul_mod, r.stride_mod8 w4, Nat.zero_mul, Nat.zero_mod]

private theorem w4PrefixBase_mono (w4 : W4Config) {a b : Nat} (h : a ≤ b) :
    w4PrefixBase w4 a ≤ w4PrefixBase w4 b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact le_trans (ih (Nat.le_add_right a d)) (Nat.le_add_right _ _)

private theorem w4PrefixBase_ge_w3_gap (w4 : W4Config) (k : Nat) :
    w3TotalScratchBytes w4.bkzCfg + W4_GAP_BYTES ≤ w4PrefixBase w4 k := by
  have h := w4PrefixBase_mono w4 (Nat.zero_le k)
  have h0 : w4PrefixBase w4 0 = W4_GAP_BYTES + w3TotalScratchBytes w4.bkzCfg := rfl
  rw [h0] at h
  omega

private theorem w4PrefixBase_ge_w3 (w4 : W4Config) (k : Nat) :
    w3TotalScratchBytes w4.bkzCfg ≤ w4PrefixBase w4 k :=
  le_trans (Nat.le_add_right _ _) (w4PrefixBase_ge_w3_gap w4 k)

theorem w4PrefixBase_mod8 (w4 : W4Config) (k : Nat) : w4PrefixBase w4 k % 8 = 0 := by
  induction k with
  | zero =>
    unfold w4PrefixBase w3TotalScratchBytes W3Region.limit W4_GAP_BYTES
    have h1 := W3Region.base_mod8 w4.bkzCfg .w3DualY
    have h2 := W3Region.size_mod8 w4.bkzCfg .w3DualY
    omega
  | succ k ih =>
    unfold w4PrefixBase
    rw [Nat.add_mod, ih, (W4Region.ofOrd k).size_mod8 w4]

theorem W4Region.base_mod8 (w4 : W4Config) (r : W4Region) : r.base w4 % 8 = 0 :=
  w4PrefixBase_mod8 w4 r.ord

theorem W4Region.base_ge_w3_gap (w4 : W4Config) (r : W4Region) :
    w3TotalScratchBytes w4.bkzCfg + W4_GAP_BYTES ≤ r.base w4 :=
  w4PrefixBase_ge_w3_gap w4 r.ord

theorem W4Region.extent (w4 : W4Config) (r : W4Region) :
    w3TotalScratchBytes w4.bkzCfg ≤ r.base w4 ∧ r.limit w4 ≤ w4TotalScratchBytes w4 := by
  constructor
  · exact w4PrefixBase_ge_w3 w4 r.ord
  · have hlim : r.limit w4 = w4PrefixBase w4 (r.ord + 1) := by
      show w4PrefixBase w4 r.ord + r.size w4 = w4PrefixBase w4 r.ord + (W4Region.ofOrd r.ord).size w4
      rw [r.ofOrd_ord]
    have htot : w4TotalScratchBytes w4 = w4PrefixBase w4 13 := by
      unfold w4TotalScratchBytes W4Region.limit W4Region.base
      change w4PrefixBase w4 12 + W4Region.size w4 .w4Table = w4PrefixBase w4 12 + (W4Region.ofOrd 12).size w4
      rfl
    rw [hlim, htot]
    exact w4PrefixBase_mono w4 (Nat.succ_le_succ (r.ord_le_12))

theorem w3TotalScratchBytes_le_w4Total (w4 : W4Config) :
    w3TotalScratchBytes w4.bkzCfg ≤ w4TotalScratchBytes w4 := by
  have h := W4Region.extent w4 .w4Persist
  unfold W4Region.limit at h
  omega

theorem W4Region.apart (w4 : W4Config) (r1 r2 : W4Region) (hne : r1 ≠ r2) :
    r1.limit w4 ≤ r2.base w4 ∨ r2.limit w4 ≤ r1.base w4 := by
  have hord : r1.ord ≠ r2.ord := fun h => hne (W4Region.ord_inj h)
  rcases Nat.lt_or_gt_of_ne hord with hlt | hgt
  · left
    have hlim : r1.limit w4 = w4PrefixBase w4 (r1.ord + 1) := by
      show w4PrefixBase w4 r1.ord + r1.size w4 = w4PrefixBase w4 r1.ord + (W4Region.ofOrd r1.ord).size w4
      rw [r1.ofOrd_ord]
    rw [hlim]; exact w4PrefixBase_mono w4 hlt
  · right
    have hlim : r2.limit w4 = w4PrefixBase w4 (r2.ord + 1) := by
      show w4PrefixBase w4 r2.ord + r2.size w4 = w4PrefixBase w4 r2.ord + (W4Region.ofOrd r2.ord).size w4
      rw [r2.ofOrd_ord]
    rw [hlim]; exact w4PrefixBase_mono w4 hgt

/-! ## Wave-4 Scalar 64-Bit Words (`w4Persist`, `w4LogW`, `w4P`, `w4E`, `w4QueryBuf`, `w4ZRaw`, `w4Table`) -/

inductive W4WordKind where
  | w4Persist | w4LogW | w4P | w4E | w4QueryBuf | w4ZRaw | w4Table
  deriving DecidableEq, Repr

def W4WordKind.toRegion : W4WordKind → W4Region
  | .w4Persist  => .w4Persist
  | .w4LogW     => .w4LogW
  | .w4P        => .w4P
  | .w4E        => .w4E
  | .w4QueryBuf => .w4QueryBuf
  | .w4ZRaw     => .w4ZRaw
  | .w4Table    => .w4Table

theorem W4WordKind.toRegion_inj {k1 k2 : W4WordKind} (h : k1.toRegion = k2.toRegion) : k1 = k2 := by
  cases k1 <;> cases k2 <;> first | rfl | cases h

def W4WordKind.wordCount (w4 : W4Config) : W4WordKind → Nat
  | .w4Table => W4_ENTRY_WORDS * (2 ^ w4.mLog2)
  | k        => k.toRegion.count w4

def W4WordKind.base (w4 : W4Config) (k : W4WordKind) : Nat := k.toRegion.base w4

theorem W4WordKind.region_size_eq (w4 : W4Config) (k : W4WordKind) :
    k.toRegion.size w4 = 8 * k.wordCount w4 := by
  cases k <;> simp [W4WordKind.toRegion, W4WordKind.wordCount, W4Region.size, W4Region.stride,
    W4Region.count, W4_ENTRY_BYTES, W4_ENTRY_WORDS]; try ring

structure W4Word where
  kind  : W4WordKind
  index : Nat
  deriving DecidableEq, Repr

def W4Word.placed (w4 : W4Config) (w : W4Word) : Prop := w.index < w.kind.wordCount w4
def W4Word.offset (w4 : W4Config) (w : W4Word) : Nat := w.kind.base w4 + 8 * w.index
def W4Word.address (w4 : W4Config) (heap : Nat) (w : W4Word) : Word :=
  BitVec.ofNat 64 (heap + w.offset w4)

theorem W4Word.extent (w4 : W4Config) (w : W4Word) (hp : w.placed w4) :
    w.kind.toRegion.base w4 ≤ w.offset w4 ∧ w.offset w4 + 8 ≤ w.kind.toRegion.limit w4 := by
  unfold W4Word.placed at hp
  unfold W4Word.offset W4WordKind.base W4Region.limit
  rw [w.kind.region_size_eq w4]
  omega

theorem W4Word.bounds (w4 : W4Config) (w : W4Word) (hp : w.placed w4) :
    w3TotalScratchBytes w4.bkzCfg ≤ w.offset w4 ∧ w.offset w4 + 8 ≤ w4TotalScratchBytes w4 := by
  have he := w.kind.toRegion.extent w4
  have hw := w.extent w4 hp
  omega

theorem W4Word.address_nat (w4 : W4Config) (heap : Nat) (w : W4Word) (hp : w.placed w4)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64) :
    (w.address w4 heap).toNat = heap + w.offset w4 := by
  have hb := w.bounds w4 hp
  exact Nat.mod_eq_of_lt (by omega)

theorem W4Word.apart (w4 : W4Config) (heap : Nat) (w1 w2 : W4Word)
    (hp1 : w1.placed w4) (hp2 : w2.placed w4) (hne : w1 ≠ w2)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64) :
    w1.address w4 heap ≠ w2.address w4 heap := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  rw [w1.address_nat w4 heap hp1 space, w2.address_nat w4 heap hp2 space] at hn
  by_cases hk : w1.kind = w2.kind
  · have hi : w1.index ≠ w2.index := fun h => hne (by cases w1; cases w2; simp_all)
    unfold W4Word.offset at hn; rw [hk] at hn; omega
  · have hreg := W4Region.apart w4 w1.kind.toRegion w2.kind.toRegion
      (fun h => hk (W4WordKind.toRegion_inj h))
    have he1 := w1.extent w4 hp1
    have he2 := w2.extent w4 hp2
    omega

/-- **Automatic Framing Across ALL Wave-3 Execution Theorems!** -/
theorem w4Word_outside_w3Scratch (w4 : W4Config) (heap : Nat) (w : W4Word) (hp : w.placed w4)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64) :
    heap + w3TotalScratchBytes w4.bkzCfg ≤ (w.address w4 heap).toNat := by
  rw [w.address_nat w4 heap hp space]
  exact Nat.add_le_add_left (w.bounds w4 hp).1 heap

theorem w4Word_outside_w3Scratch_gap (w4 : W4Config) (heap : Nat) (w : W4Word) (hp : w.placed w4)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64) :
    heap + w3TotalScratchBytes w4.bkzCfg + W4_GAP_BYTES ≤ (w.address w4 heap).toNat := by
  rw [w.address_nat w4 heap hp space]
  have h1 := w.kind.toRegion.base_ge_w3_gap w4
  have h2 := (w.extent w4 hp).1
  omega

/-! ## Wave-4 Wide `Digit32` Signed-Limb Cells (`w4MuTilde`, `w4U1`, `w4U2`, `w4Work`, `w4Block`) -/

inductive W4CellKind where
  | w4MuTilde | w4U1 | w4U2 | w4Work | w4Block | w4SavedDet
  deriving DecidableEq, Repr

def W4CellKind.toRegion : W4CellKind → W4Region
  | .w4MuTilde => .w4MuTilde
  | .w4U1      => .w4U1
  | .w4U2      => .w4U2
  | .w4Work    => .w4Work
  | .w4Block    => .w4Block
  | .w4SavedDet => .w4SavedDet

theorem W4CellKind.toRegion_inj {k1 k2 : W4CellKind} (h : k1.toRegion = k2.toRegion) : k1 = k2 := by
  cases k1 <;> cases k2 <;> first | rfl | cases h

theorem W4CellKind.toRegion_ne_word (ck : W4CellKind) (wk : W4WordKind) :
    ck.toRegion ≠ wk.toRegion := by
  cases ck <;> cases wk <;> decide

def W4CellKind.capacity (w4 : W4Config) : W4CellKind → Nat
  | .w4MuTilde  => w4.wMuDigits + 2
  | .w4SavedDet => w4.bkzCfg.capC
  | _           => w4.w4WorkCap

def W4CellKind.stride (w4 : W4Config) (k : W4CellKind) : Nat := k.toRegion.stride w4
def W4CellKind.count (w4 : W4Config) (k : W4CellKind) : Nat := k.toRegion.count w4
def W4CellKind.base (w4 : W4Config) (k : W4CellKind) : Nat := k.toRegion.base w4

theorem W4CellKind.stride_eq (w4 : W4Config) (k : W4CellKind) :
    k.stride w4 = 16 + 8 * k.capacity w4 := by
  cases k <;> rfl

structure W4Cell where
  kind  : W4CellKind
  index : Nat
  deriving DecidableEq, Repr

def W4Cell.placed (w4 : W4Config) (c : W4Cell) : Prop := c.index < c.kind.count w4
def W4Cell.offset (w4 : W4Config) (c : W4Cell) : Nat := c.kind.base w4 + c.index * c.kind.stride w4
def W4Cell.finish (w4 : W4Config) (c : W4Cell) : Nat := c.offset w4 + c.kind.stride w4
def W4Cell.pointer (w4 : W4Config) (heap : Nat) (c : W4Cell) : Word :=
  BitVec.ofNat 64 (heap + c.offset w4 + 16)
def W4Cell.wordAddress (w4 : W4Config) (heap : Nat) (c : W4Cell) (i : Nat) : Word :=
  BitVec.ofNat 64 (heap + c.offset w4 + 8 * i)

theorem W4Cell.extent (w4 : W4Config) (c : W4Cell) (hp : c.placed w4) :
    c.kind.toRegion.base w4 ≤ c.offset w4 ∧ c.finish w4 ≤ c.kind.toRegion.limit w4 := by
  unfold W4Cell.placed W4CellKind.count at hp
  unfold W4Cell.finish W4Cell.offset W4CellKind.base W4CellKind.stride W4Region.limit W4Region.size
  have h1 : (c.index + 1) * c.kind.toRegion.stride w4 ≤
      c.kind.toRegion.count w4 * c.kind.toRegion.stride w4 :=
    Nat.mul_le_mul_right _ hp
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (c.kind.toRegion.count w4)] at h1
  omega

theorem W4Cell.bounds (w4 : W4Config) (c : W4Cell) (hp : c.placed w4) :
    w3TotalScratchBytes w4.bkzCfg ≤ c.offset w4 ∧ c.finish w4 ≤ w4TotalScratchBytes w4 := by
  have he := c.kind.toRegion.extent w4
  have hc := c.extent w4 hp
  omega

theorem W4Cell.word_nat (w4 : W4Config) (heap : Nat) (c : W4Cell) (hp : c.placed w4)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64)
    (i : Nat) (hi : i < c.kind.capacity w4 + 2) :
    (c.wordAddress w4 heap i).toNat = heap + c.offset w4 + 8 * i := by
  have hb := c.bounds w4 hp
  have hs := c.kind.stride_eq w4
  unfold W4Cell.finish at hb
  exact Nat.mod_eq_of_lt (by omega)

theorem W4Cell.words_apart (w4 : W4Config) (heap : Nat) (c1 c2 : W4Cell)
    (hp1 : c1.placed w4) (hp2 : c2.placed w4)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64)
    (i1 i2 : Nat) (hi1 : i1 < c1.kind.capacity w4 + 2) (hi2 : i2 < c2.kind.capacity w4 + 2)
    (hne : c1 ≠ c2 ∨ i1 ≠ i2) :
    c1.wordAddress w4 heap i1 ≠ c2.wordAddress w4 heap i2 := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  rw [c1.word_nat w4 heap hp1 space i1 hi1, c2.word_nat w4 heap hp2 space i2 hi2] at hn
  by_cases hc : c1 = c2
  · subst hc
    rcases hne with h | h
    · exact h rfl
    · omega
  · by_cases hk : c1.kind = c2.kind
    · have hi : c1.index ≠ c2.index := fun h => hc (by cases c1; cases c2; simp_all)
      have hs1 := c1.kind.stride_eq w4
      unfold W4Cell.offset at hn
      rw [hk] at hn hs1 hi1
      rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
      · have : (c1.index + 1) * c2.kind.stride w4 ≤ c2.index * c2.kind.stride w4 :=
          Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, Nat.one_mul] at this
        have hs2 := c2.kind.stride_eq w4
        omega
      · have : (c2.index + 1) * c2.kind.stride w4 ≤ c1.index * c2.kind.stride w4 :=
          Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, Nat.one_mul] at this
        have hs2 := c2.kind.stride_eq w4
        omega
    · have hreg := W4Region.apart w4 c1.kind.toRegion c2.kind.toRegion
        (fun h => hk (W4CellKind.toRegion_inj h))
      have h1 := c1.extent w4 hp1
      have h2 := c2.extent w4 hp2
      have hs1 := c1.kind.stride_eq w4
      have hs2 := c2.kind.stride_eq w4
      unfold W4Cell.finish at h1 h2
      omega

theorem w4Cell_word_ne_w4Word (w4 : W4Config) (heap : Nat) (c : W4Cell) (w : W4Word)
    (hcp : c.placed w4) (hwp : w.placed w4)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64)
    (i : Nat) (hi : i < c.kind.capacity w4 + 2) :
    c.wordAddress w4 heap i ≠ w.address w4 heap := by
  intro heq
  have hn := congrArg BitVec.toNat heq
  rw [c.word_nat w4 heap hcp space i hi, w.address_nat w4 heap hwp space] at hn
  have hreg := W4Region.apart w4 c.kind.toRegion w.kind.toRegion (c.kind.toRegion_ne_word w.kind)
  have hc := c.extent w4 hcp
  have hw := w.extent w4 hwp
  have hs := c.kind.stride_eq w4
  unfold W4Cell.finish at hc; omega

theorem w4Cell_word_outside_w3Scratch (w4 : W4Config) (heap : Nat) (c : W4Cell) (hp : c.placed w4)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64)
    (i : Nat) (hi : i < c.kind.capacity w4 + 2) :
    heap + w3TotalScratchBytes w4.bkzCfg ≤ (c.wordAddress w4 heap i).toNat := by
  rw [c.word_nat w4 heap hp space i hi]
  have hb := c.bounds w4 hp
  omega

theorem w4Cell_word_outside_w3Scratch_gap (w4 : W4Config) (heap : Nat) (c : W4Cell) (hp : c.placed w4)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64)
    (i : Nat) (hi : i < c.kind.capacity w4 + 2) :
    heap + w3TotalScratchBytes w4.bkzCfg + W4_GAP_BYTES ≤ (c.wordAddress w4 heap i).toNat := by
  rw [c.word_nat w4 heap hp space i hi]
  have h1 := c.kind.toRegion.base_ge_w3_gap w4
  have h2 := (c.extent w4 hp).1
  omega

end HermiteSVP.W4.Layout

#print axioms HermiteSVP.W4.Layout.W4Word.apart
#print axioms HermiteSVP.W4.Layout.w4Word_outside_w3Scratch
#print axioms HermiteSVP.W4.Layout.W4Cell.words_apart
#print axioms HermiteSVP.W4.Layout.w4Cell_word_ne_w4Word
#print axioms HermiteSVP.W4.Layout.w4Cell_word_outside_w3Scratch
