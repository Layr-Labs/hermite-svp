import Submission.Common.StepLib
import Submission.Babai.Contract
import Submission.Tower.OneSlotCode

/-!
# Epoch-Tagged Two-Stream `C`-Slot FIFO Ring Buffer (`FifoCode`, `B5`)

100% relocatable RV64IM subroutines (zero hardcoded PCs, zero `DIVU`/`REMU`, zero subword
`LW`/`SW` ops — 100% 8-byte aligned `LD`/`SD`, zero `memset`, zero `by simp`, preserves
`IsBabaiSaved`):

1. **32-Bit Lane Primitives (`getLane32`, `setLane32`, `packFifoMeta`, `rdMeta32`):**
   - Packs `2` cosets per 64-bit word (`4` B/coset = `2^a * 4` B total, matching `dim65-spec.md §7`).
   - Each 32-bit lane holds `(epoch : 16 bits) | (head : 8 bits) | (count : 8 bits)`:
     - `epoch ∈ [1, 2^16)` (fresh per `(prime, trial)` run — stale epochs automatically read as
       empty `(head = 0, count = 0)` with ZERO `memset`!),
     - `head ∈ [0, C)`, `count ∈ [0, C]` (`C = 88` Light / `C = 80` Heavy, `< 128`).
2. **`fifoPushMetaCode` (38 instrs, `≤ 35` cycles — Supply stream):**
   - Checks `count < C`. If full (`count ≥ C`), drops incoming vector (`a0 = 0`, memory unchanged).
   - Otherwise computes `slotIdx = (head + count) % C` in `a1` (branch-subtract, zero `REMU`),
     increments `count`, updates ONLY `metaBase + 8 * (coset / 2)` preserving the sibling lane
     verbatim, and returns `a0 = 1`.
3. **`fifoPopMetaCode` (35 instrs, `≤ 35` cycles — Demand stream):**
   - If stale epoch or `count == 0`, returns `a0 = 0` with `sf.mem = s.mem` (**underflow → caller
     HALTs `.failure`**, enforcing `B5`!).
   - Otherwise returns `slotIdx = head` in `a1`, advances `head := (head + 1) % C`, decrements
     `count`, updates ONLY `metaBase + 8 * (coset / 2)`, and returns `a0 = 1`.
4. **`fifoSlotPtrCode` (6 instrs, `≤ 6` cycles):**
   - Computes exact 8-byte-aligned slot pointer `dataBase + 8 * ((coset * cap + slotIdx) * slotWords)`.
5. **Semantic Invariant (`FifoMemValid`) & `B5` Supply-Only Warmup (`fifoWarmupDraws`):**
   - Exact model `queues : Nat → List (Fin d → Int)` with `fifoMemValid_fresh_epoch` (zero `memset`)
     and `W_warm = 2 * (C + 10) * 2^a` verified `< 2^63` for all `C ≤ 88, a ≤ 55`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai

-- =====================================================================
-- Section 1: Pure 32-Bit Lane Algebra & FIFO Metadata Packing
-- =====================================================================

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

/-- Extract 32-bit lane `lane ∈ {0, 1}` from a 64-bit word. -/
def getLane32 (w : BitVec 64) (lane : Nat) : BitVec 64 :=
  (w >>> (32 * lane)) &&& BitVec.ofNat 64 0xFFFFFFFF

/-- Replace 32-bit lane `lane ∈ {0, 1}` of a 64-bit word with `val` (`val.toNat < 2^32`). -/
def setLane32 (w val : BitVec 64) (lane : Nat) : BitVec 64 :=
  (w &&& (BitVec.ofNat 64 0xFFFFFFFF <<< (32 * lane) ^^^ BitVec.ofInt 64 (-1))) ||| (val <<< (32 * lane))

private theorem mask32_getLsbD (b : Nat) (hb : b < 64) :
    (BitVec.ofNat 64 0xFFFFFFFF).getLsbD b = decide (b < 32) := by
  rw [BitVec.getLsbD_ofNat, decide_eq_true hb, Bool.true_and,
      show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 by decide, Nat.testBit_two_pow_sub_one]

theorem getLane32_lt {w : BitVec 64} {lane : Nat} :
    (getLane32 w lane).toNat < 2 ^ 32 := by
  unfold getLane32
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 0xFFFFFFFF).toNat = 2 ^ 32 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem getLane32_setLane32_eq {w val : BitVec 64} {lane : Nat}
    (hl : lane < 2) (hv : val.toNat < 2 ^ 32) :
    getLane32 (setLane32 w val lane) lane = val := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  unfold getLane32 setLane32
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, mask32_getLsbD b hb]
  by_cases hb32 : b < 32
  · have hlt64 : 32 * lane + b < 64 := by omega
    have hnl : ¬(32 * lane + b < 32 * lane) := by omega
    have hsub : 32 * lane + b - 32 * lane = b := by omega
    have hall : (BitVec.ofInt 64 (-1)).getLsbD (32 * lane + b) = true := by
      rw [show BitVec.ofInt 64 (-1) = BitVec.allOnes 64 by decide, BitVec.getLsbD_allOnes,
          decide_eq_true hlt64]
    simp only [hb32, decide_true, Bool.and_true, hlt64, hnl, decide_false, Bool.not_false,
        hsub, Bool.true_and, mask32_getLsbD b (by omega), hall, Bool.xor_true, Bool.not_true,
        Bool.and_false, Bool.false_or]
  · simp only [hb32, decide_false, Bool.and_false]
    symm
    rw [BitVec.getLsbD]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))

theorem getLane32_setLane32_ne {w val : BitVec 64} {l1 l2 : Nat}
    (hl1 : l1 < 2) (hl2 : l2 < 2) (hne : l1 ≠ l2) (hv : val.toNat < 2 ^ 32) :
    getLane32 (setLane32 w val l1) l2 = getLane32 w l2 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  unfold getLane32 setLane32
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_shiftLeft, mask32_getLsbD b hb]
  by_cases hb32 : b < 32
  · have hlt64 : 32 * l2 + b < 64 := by omega
    have hall : (BitVec.ofInt 64 (-1)).getLsbD (32 * l2 + b) = true := by
      rw [show BitVec.ofInt 64 (-1) = BitVec.allOnes 64 by decide, BitVec.getLsbD_allOnes,
          decide_eq_true hlt64]
    simp only [hb32, decide_true, Bool.and_true, hlt64, Bool.true_and, hall]
    by_cases hlt : 32 * l2 + b < 32 * l1
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.false_xor,
          Bool.and_true, Bool.or_false]
    · have hbig : 32 ≤ 32 * l2 + b - 32 * l1 := by omega
      have hm0 : (BitVec.ofNat 64 0xFFFFFFFF).getLsbD (32 * l2 + b - 32 * l1) = false := by
        rw [mask32_getLsbD _ (by omega)]; exact decide_eq_false (by omega)
      have hv0 : val.getLsbD (32 * l2 + b - 32 * l1) = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hbig))
      simp only [hlt, decide_false, Bool.not_false, Bool.true_and, hm0, hv0,
          Bool.false_xor, Bool.and_true, Bool.or_false]
  · simp only [hb32, decide_false, Bool.and_false]

/-- Read 32-bit FIFO metadata lane for coset `coset` from SoA metadata buffer at `metaBase`. -/
def rdMeta32 (s : State) (metaBase coset : Nat) : BitVec 64 :=
  getLane32 (rdW s (metaBase + 8 * (coset / 2))) (coset % 2)

/-- Pack `(epoch, head, count)` into a 32-bit FIFO metadata entry. -/
def packFifoMeta (epoch head count : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (epoch * 65536 + head * 256 + count)

/-- Extract the 16-bit epoch field (`bits [31:16]`) from a 32-bit FIFO metadata entry. -/
def fifoEpoch (entry : BitVec 64) : Nat := (entry.toNat / 65536) % 65536

/-- Extract the 8-bit ring head (`bits [15:8]`) from a 32-bit FIFO metadata entry. -/
def fifoHead (entry : BitVec 64) : Nat := (entry.toNat / 256) % 256

/-- Extract the 8-bit queue count (`bits [7:0]`) from a 32-bit FIFO metadata entry. -/
def fifoCount (entry : BitVec 64) : Nat := entry.toNat % 256

/-- Effective `(head, count)` for `curEpoch` (auto-zeroed if stored epoch is stale!). -/
def fifoState (entry : BitVec 64) (curEpoch : Nat) : Nat × Nat :=
  if fifoEpoch entry = curEpoch then (fifoHead entry, fifoCount entry) else (0, 0)

theorem packFifoMeta_lt {epoch head count : Nat}
    (he : epoch < 65536) (hh : head < 256) (hc : count < 256) :
    (packFifoMeta epoch head count).toNat < 2 ^ 32 := by
  unfold packFifoMeta; rw [bv64_toNat_eq (by omega)]; omega

theorem packFifoMeta_bitops {epoch head count : Nat}
    (he : epoch < 65536) (hh : head < 256) (hc : count < 256) :
    (((BitVec.ofNat 64 epoch <<< 16) ||| (BitVec.ofNat 64 head <<< 8)) |||
      BitVec.ofNat 64 count) = packFifoMeta epoch head count := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  unfold packFifoMeta
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
      decide_eq_true hb, Bool.true_and]
  have hlt : epoch * 65536 + head * 256 + count < 2 ^ 64 := by omega
  by_cases hb8 : b < 8
  · have hlt8 : b < 8 := hb8
    have hlt16 : b < 16 := by omega
    simp only [hlt8, hlt16, decide_true, Bool.not_true, Bool.false_and, Bool.false_or, Bool.true_and]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hd : 2 ^ b ∣ 256 := Nat.pow_dvd_pow 2 (by omega : b ≤ 8)
    obtain ⟨q, hq⟩ := hd
    have hq2 : 2 ∣ q := by
      have : 2 ^ (b + 1) ∣ 256 := Nat.pow_dvd_pow 2 (by omega : b + 1 ≤ 8)
      rw [Nat.pow_succ, hq] at this
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ b)).mp this
    obtain ⟨q', rfl⟩ := hq2
    rw [show epoch * 65536 + head * 256 + count =
            count + ((epoch * 256 + head) * (2 * q')) * 2 ^ b by
          calc epoch * 65536 + head * 256 + count
              = count + (epoch * 256 + head) * 256 := by ring
            _ = count + (epoch * 256 + head) * (2 ^ b * (2 * q')) := by rw [hq]
            _ = count + ((epoch * 256 + head) * (2 * q')) * 2 ^ b := by ring,
        Nat.add_mul_div_right _ _ (by positivity),
        show count / 2 ^ b + (epoch * 256 + head) * (2 * q') =
            count / 2 ^ b + 2 * ((epoch * 256 + head) * q') by ring,
        Nat.add_mul_mod_self_left]
  · by_cases hb16 : b < 16
    · have hnl8 : ¬(b < 8) := hb8
      have hc0 : count.testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (show count < 2 ^ 8 by omega)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [hb16, hnl8, decide_true, decide_false, Bool.not_true, Bool.not_false,
          Bool.false_and, Bool.false_or, Bool.true_and, hc0, Bool.or_false,
          show b - 8 < 64 by omega]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          show 2 ^ b = 256 * 2 ^ (b - 8) by
            rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add, show 8 + (b - 8) = b by omega],
          ← Nat.div_div_eq_div_mul,
          show (epoch * 65536 + head * 256 + count) / 256 = epoch * 256 + head by omega]
      have hd : 2 ^ (b - 8) ∣ 256 := Nat.pow_dvd_pow 2 (by omega : b - 8 ≤ 8)
      obtain ⟨q, hq⟩ := hd
      have hq2 : 2 ∣ q := by
        have : 2 ^ (b - 8 + 1) ∣ 256 := Nat.pow_dvd_pow 2 (by omega : b - 8 + 1 ≤ 8)
        rw [Nat.pow_succ, hq] at this
        exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ (b - 8))).mp this
      obtain ⟨q', rfl⟩ := hq2
      rw [show epoch * 256 + head = head + (epoch * (2 * q')) * 2 ^ (b - 8) by
            calc epoch * 256 + head = head + epoch * (2 ^ (b - 8) * (2 * q')) := by rw [← hq]; ring
              _ = head + (epoch * (2 * q')) * 2 ^ (b - 8) := by ring,
          Nat.add_mul_div_right _ _ (by positivity),
          show head / 2 ^ (b - 8) + epoch * (2 * q') =
            head / 2 ^ (b - 8) + 2 * (epoch * q') by ring,
          Nat.add_mul_mod_self_left]
    · have hnl8 : ¬(b < 8) := hb8
      have hnl16 : ¬(b < 16) := hb16
      have hc0 : count.testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (show count < 2 ^ 8 by omega)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      have hh0 : head.testBit (b - 8) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (show head < 2 ^ 8 by omega)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [hnl8, hnl16, decide_false, Bool.not_false, Bool.true_and, hc0, hh0,
          Bool.or_false, Bool.and_false, show b - 16 < 64 by omega, show b - 8 < 64 by omega,
          decide_true]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          show 2 ^ b = 65536 * 2 ^ (b - 16) by
            rw [show (65536 : Nat) = 2 ^ 16 by decide, ← Nat.pow_add, show 16 + (b - 16) = b by omega],
          ← Nat.div_div_eq_div_mul,
          show (epoch * 65536 + head * 256 + count) / 65536 = epoch by omega]

theorem fifoEpoch_pack {epoch head count : Nat}
    (he : epoch < 65536) (hh : head < 256) (hc : count < 256) :
    fifoEpoch (packFifoMeta epoch head count) = epoch := by
  unfold fifoEpoch packFifoMeta; rw [bv64_toNat_eq (by omega)]; omega

theorem fifoHead_pack {epoch head count : Nat}
    (he : epoch < 65536) (hh : head < 256) (hc : count < 256) :
    fifoHead (packFifoMeta epoch head count) = head := by
  unfold fifoHead packFifoMeta; rw [bv64_toNat_eq (by omega)]; omega

theorem fifoCount_pack {epoch head count : Nat}
    (he : epoch < 65536) (hh : head < 256) (hc : count < 256) :
    fifoCount (packFifoMeta epoch head count) = count := by
  unfold fifoCount packFifoMeta; rw [bv64_toNat_eq (by omega)]; omega

private theorem isBabaiSaved_ne_fifoTemps {r : Reg} (hr : IsBabaiSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧
    r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x28 ∧ r ≠ .x29 := by
  unfold IsBabaiSaved at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> decide

-- =====================================================================
-- Section 2: Shared FIFO Metadata Read Prefix & Write-Back Tail
-- =====================================================================

/-- Shared 12-instruction FIFO metadata unpack prefix (indices `0..11`).
Inputs: `x10 = metaBase`, `x11 = coset`.
Outputs: `x14 = metaBase + 8 * (coset / 2)`, `x15 = 32 * (coset % 2)`, `x16 = 0xFFFFFFFF`,
`x17 = word`, `x6 = entry = getLane32 word (coset % 2)`, `x7 = fifoEpoch entry`. -/
def fifoMetaReadPrefixCode : List Instruction :=
  [ .base (.SRLI .x5  .x11 (1 : BitVec 6))           -- 0:  wIdx = coset / 2
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 1:  byteOff = 8 * wIdx
  , .base (.ADD  .x14 .x10 .x5)                      -- 2:  wordAddr = metaBase + 8 * wIdx
  , .base (.ANDI .x15 .x11 (BitVec.ofNat 12 1))      -- 3:  lane = coset % 2
  , .base (.SLLI .x15 .x15 (5 : BitVec 6))           -- 4:  sh = 32 * lane
  , .base (.ADDI .x16 .x0  (BitVec.ofNat 12 1))      -- 5:  1
  , .base (.SLLI .x16 .x16 (32 : BitVec 6))          -- 6:  2^32
  , .base (.ADDI .x16 .x16 (BitVec.ofInt 12 (-1)))   -- 7:  mask32 = 0xFFFFFFFF
  , .base (.LD   .x17 .x14 (0 : BitVec 12))          -- 8:  word = *wordAddr
  , .base (.SRL  .x6  .x17 .x15)                     -- 9:  word >>> sh
  , .base (.AND  .x6  .x6  .x16)                     -- 10: entry = getLane32 word lane
  , .base (.SRLI .x7  .x6  (16 : BitVec 6))          -- 11: storedEpoch = entry >>> 16
  ]

/-- Shared 12-instruction FIFO metadata pack-and-store epilogue (indices `0..11`).
Inputs: `x12 = curEpoch`, `x28 = newHead`, `x29 = newCount`, `x14 = wordAddr`, `x15 = 32 * lane`,
`x16 = 0xFFFFFFFF`, `x17 = oldWord`, `x1 = pcAt ret`.
Writes `setLane32 oldWord (packFifoMeta curEpoch newHead newCount) lane` to `*wordAddr`,
sets `x10 = 1#64`, and returns to `pcAt ret`! -/
def fifoMetaWriteBackCode : List Instruction :=
  [ .base (.SLLI .x5  .x12 (16 : BitVec 6))          -- 0:  curEpoch << 16
  , .base (.SLLI .x6  .x28 (8 : BitVec 6))           -- 1:  newHead << 8
  , .base (.OR   .x5  .x5  .x6)                      -- 2:  (curEpoch << 16) | (newHead << 8)
  , .base (.OR   .x5  .x5  .x29)                     -- 3:  newEntry
  , .base (.SLL  .x7  .x16 .x15)                     -- 4:  mask32 << sh
  , .base (.XORI .x7  .x7  (BitVec.ofInt 12 (-1)))   -- 5:  ~(mask32 << sh)
  , .base (.AND  .x17 .x17 .x7)                      -- 6:  oldWord & ~(mask32 << sh)
  , .base (.SLL  .x5  .x5  .x15)                     -- 7:  newEntry << sh
  , .base (.OR   .x17 .x17 .x5)                      -- 8:  setLane32 oldWord newEntry lane
  , .base (.SD   .x14 .x17 (0 : BitVec 12))          -- 9:  *wordAddr = newWord
  , .base (.ADDI .x10 .x0  (BitVec.ofNat 12 1))      -- 10: a0 = 1 (ok)
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 11: ret
  ]

private theorem fifoMeta_readPrefix {regions : MemoryRegions} {image : Image}
    {base metaBase nWords coset : Nat} {s : State}
    (hslice : SliceAt image base fifoMetaReadPrefixCode)
    (hBuf : BufOk regions image metaBase nWords true)
    (hc : coset / 2 < nWords) (hc64 : coset < 2 ^ 63)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 metaBase)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 coset) :
    let w := rdW s (metaBase + 8 * (coset / 2))
    let entry := getLane32 w (coset % 2)
    ∃ s' : State, GuardedRuns regions image s s' 12 12 ∧
      s'.pc = pcAt (base + 12) ∧ s'.mem = s.mem ∧
      s'.getReg .x14 = BitVec.ofNat 64 (metaBase + 8 * (coset / 2)) ∧
      s'.getReg .x15 = BitVec.ofNat 64 (32 * (coset % 2)) ∧
      s'.getReg .x16 = BitVec.ofNat 64 0xFFFFFFFF ∧
      s'.getReg .x17 = w ∧
      s'.getReg .x6 = entry ∧
      s'.getReg .x7 = BitVec.ofNat 64 (fifoEpoch entry) ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 →
        s'.getReg r = s.getReg r) := by
  have hlt64 := hBuf.lt_pow64
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx14_3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx15_4, hr4⟩ :=
    step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx15_5, hr5⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx16_6, hr6⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx16_7, hr7⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx16_8, hr8⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc7) hpc7 (by decide)
  have r18 := ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8
  have hm8s : s8.mem = s.mem :=
    hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
  have hoth8 : ∀ r, r ≠ .x5 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 → s8.getReg r = s.getReg r := fun r hr =>
    (hr8 r hr.2.2.2).trans ((hr7 r hr.2.2.2).trans ((hr6 r hr.2.2.2).trans
      ((hr5 r hr.2.2.1).trans ((hr4 r hr.2.2.1).trans ((hr3 r hr.2.1).trans
        ((hr2 r hr.1).trans (hr1 r hr.1)))))))
  have hx5_1eq : s1.getReg .x5 = BitVec.ofNat 64 (coset / 2) := by
    rw [hx5_1, hx11]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        show (1 : BitVec 6).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow]
  have hx14_8 : s8.getReg .x14 = BitVec.ofNat 64 (metaBase + 8 * (coset / 2)) := by
    rw [hr8 .x14 (by decide), hr7 .x14 (by decide), hr6 .x14 (by decide), hr5 .x14 (by decide),
        hr4 .x14 (by decide), hx14_3, hr2 .x10 (by decide), hr1 .x10 (by decide), hx10,
        hx5_2, hx5_1eq, slli3_eq_mul8 (by omega), bv64_add]
  have hx15_8 : s8.getReg .x15 = BitVec.ofNat 64 (32 * (coset % 2)) := by
    have h4 : s4.getReg .x15 = BitVec.ofNat 64 (coset % 2) := by
      rw [hx15_4, hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11 (by decide), hx11,
          sext12_ofNat (by decide)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, bv64_toNat_eq (by omega), bv64_toNat_eq (by decide),
          bv64_toNat_eq (by omega), Nat.and_one_is_mod]
    rw [hr8 .x15 (by decide), hr7 .x15 (by decide), hr6 .x15 (by decide), hx15_5, h4]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        show (5 : BitVec 6).toNat = 5 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have hx16_8eq : s8.getReg .x16 = BitVec.ofNat 64 0xFFFFFFFF := by
    rw [hx16_8, hx16_7, hx16_6, sext12_ofNat (by decide)]; decide
  have haddr : s8.getReg .x14 + signExtend12 (0 : BitVec 12) =
      BitVec.ofNat 64 (metaBase + 8 * (coset / 2)) := by
    rw [sext12_zero, BitVec.add_zero, hx14_8]
  obtain ⟨s9, r9, hpc9, hm9, hx17_9, hr9⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc8)
      hpc8 hBuf.toRead hc haddr (by decide)
  have hx17_9eq : s9.getReg .x17 = rdW s (metaBase + 8 * (coset / 2)) := by
    rw [hx17_9]; unfold rdW MachineState.getMem; rw [hm8s]
  obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ :=
    step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ :=
    step_and_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx7_12, hr12⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc11) hpc11 (by decide)
  have hsh : (BitVec.ofNat 64 (32 * (coset % 2))).toNat % 64 = 32 * (coset % 2) := by
    rw [bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega)]
  have hx6_11eq : s11.getReg .x6 = getLane32 (rdW s (metaBase + 8 * (coset / 2))) (coset % 2) := by
    unfold getLane32
    rw [hx6_11, hx6_10, hx17_9eq, hr9 .x15 (by decide), hx15_8, hsh,
        hr10 .x16 (by decide), hr9 .x16 (by decide), hx16_8eq]
  have hoth912 : ∀ r, r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x17 → s12.getReg r = s8.getReg r := fun r hr =>
    (hr12 r hr.2.1).trans ((hr11 r hr.1).trans ((hr10 r hr.1).trans (hr9 r hr.2.2)))
  refine ⟨s12, r18.thenDo (((r9.thenDo r10).thenDo r11).thenDo r12), hpc12,
    hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8s))),
    (hoth912 .x14 (by decide)).trans hx14_8, (hoth912 .x15 (by decide)).trans hx15_8,
    (hoth912 .x16 (by decide)).trans hx16_8eq,
    (hr12 .x17 (by decide)).trans ((hr11 .x17 (by decide)).trans ((hr10 .x17 (by decide)).trans hx17_9eq)),
    (hr12 .x6 (by decide)).trans hx6_11eq, ?_,
    fun r hr => (hoth912 r ⟨hr.2.1, hr.2.2.1, hr.2.2.2.2.2.2⟩).trans
      (hoth8 r ⟨hr.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1⟩)⟩
  rw [hx7_12, hx6_11eq]
  set ent := getLane32 (rdW s (metaBase + 8 * (coset / 2))) (coset % 2)
  have hlt32 : ent.toNat < 2 ^ 32 := getLane32_lt
  apply BitVec.eq_of_toNat_eq
  unfold fifoEpoch
  have hmod : (ent.toNat / 65536) % 65536 = ent.toNat / 65536 := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_ushiftRight, show (16 : BitVec 6).toNat = 16 from rfl,
      Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 16 = 65536 by decide,
      hmod, bv64_toNat_eq (by omega)]

private theorem fifoMeta_writeBack {regions : MemoryRegions} {image : Image}
    {wbBase metaBase nWords coset curEpoch newHead newCount ret : Nat} {s : State}
    (hslice : SliceAt image wbBase fifoMetaWriteBackCode)
    (hBuf : BufOk regions image metaBase nWords true)
    (hc : coset / 2 < nWords)
    (hep : curEpoch < 65536) (hh : newHead < 256) (hcnt : newCount < 256)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt wbBase) (hra : s.getReg .x1 = pcAt ret)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 curEpoch)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (metaBase + 8 * (coset / 2)))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (32 * (coset % 2)))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 0xFFFFFFFF)
    (hx17 : s.getReg .x17 = rdW s (metaBase + 8 * (coset / 2)))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 newHead)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 newCount) :
    ∃ sf : State, GuardedRuns regions image s sf 12 12 ∧
      sf.pc = pcAt ret ∧ sf.getReg .x10 = 1#64 ∧
      MemOnlyIn s sf (metaBase + 8 * (coset / 2)) (metaBase + 8 * (coset / 2) + 8) ∧
      (∀ c', c' < 2 * nWords → c' ≠ coset → rdMeta32 sf metaBase c' = rdMeta32 s metaBase c') ∧
      rdMeta32 sf metaBase coset = packFifoMeta curEpoch newHead newCount ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x17 → sf.getReg r = s.getReg r) := by
  have hlt64 := hBuf.lt_pow64
  have hpc0 : s.pc = pcAt (wbBase + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ :=
    step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ :=
    step_xori_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx17_7, hr7⟩ :=
    step_and_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ :=
    step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx17_9, hr9⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc8) hpc8 (by decide)
  have r19 := (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9
  have hm9s : s9.mem = s.mem :=
    hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
  have hoth9 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x17 → s9.getReg r = s.getReg r := fun r hr =>
    (hr9 r hr.2.2.2).trans ((hr8 r hr.1).trans ((hr7 r hr.2.2.2).trans ((hr6 r hr.2.2.1).trans
      ((hr5 r hr.2.2.1).trans ((hr4 r hr.1).trans ((hr3 r hr.1).trans ((hr2 r hr.2.1).trans (hr1 r hr.1))))))))
  have hsh : (BitVec.ofNat 64 (32 * (coset % 2))).toNat % 64 = 32 * (coset % 2) := by
    rw [bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega)]
  have hx5_4eq : s4.getReg .x5 = packFifoMeta curEpoch newHead newCount := by
    rw [hx5_4, hx5_3, hr2 .x5 (by decide), hx5_1, hx12, hx6_2, hr1 .x28 (by decide), hx28,
        hr3 .x29 (by decide), hr2 .x29 (by decide), hr1 .x29 (by decide), hx29,
        show (16 : BitVec 6).toNat = 16 from rfl, show (8 : BitVec 6).toNat = 8 from rfl]
    exact packFifoMeta_bitops hep hh hcnt
  have hx17_9eq : s9.getReg .x17 =
      setLane32 (rdW s (metaBase + 8 * (coset / 2))) (packFifoMeta curEpoch newHead newCount) (coset % 2) := by
    unfold setLane32
    rw [hx17_9, hr8 .x17 (by decide), hx17_7, hr6 .x17 (by decide), hr5 .x17 (by decide),
        hr4 .x17 (by decide), hr3 .x17 (by decide), hr2 .x17 (by decide), hr1 .x17 (by decide), hx17,
        hx7_6, sext12_neg1, hx7_5,
        hr4 .x16 (by decide), hr3 .x16 (by decide), hr2 .x16 (by decide), hr1 .x16 (by decide), hx16,
        hr4 .x15 (by decide), hr3 .x15 (by decide), hr2 .x15 (by decide), hr1 .x15 (by decide), hx15,
        hx5_8, hr7 .x5 (by decide), hr6 .x5 (by decide), hr5 .x5 (by decide), hx5_4eq,
        hr7 .x15 (by decide), hr6 .x15 (by decide), hr5 .x15 (by decide),
        hr4 .x15 (by decide), hr3 .x15 (by decide), hr2 .x15 (by decide), hr1 .x15 (by decide), hx15, hsh]
  have haddr : s9.getReg .x14 + signExtend12 (0 : BitVec 12) =
      BitVec.ofNat 64 (metaBase + 8 * (coset / 2)) := by
    rw [sext12_zero, BitVec.add_zero, hoth9 .x14 (by decide), hx14]
  obtain ⟨s10, r10, hpc10, hrd10, hoth10, hr10⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc9)
      hpc9 hBuf hc haddr
  obtain ⟨s11, r11, hpc11, hm11, hx10_11, hr11⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc11) hpc11
      ((hr11 .x1 (by decide)).trans ((hr10 .x1).trans ((hoth9 .x1 (by decide)).trans hra))) hret
  have hwf : ∀ a, a < 2 ^ 64 → a ≠ metaBase + 8 * (coset / 2) → rdW sf a = rdW s a := fun a ha hne => by
    have h1 : rdW sf a = rdW s10 a := by unfold rdW MachineState.getMem; rw [hmf, hm11]
    rw [h1, hoth10 a ha hne]; unfold rdW MachineState.getMem; rw [hm9s]
  have hweq : rdW sf (metaBase + 8 * (coset / 2)) =
      setLane32 (rdW s (metaBase + 8 * (coset / 2))) (packFifoMeta curEpoch newHead newCount) (coset % 2) := by
    have h1 : rdW sf (metaBase + 8 * (coset / 2)) = rdW s10 (metaBase + 8 * (coset / 2)) := by
      unfold rdW MachineState.getMem; rw [hmf, hm11]
    rw [h1, hrd10, hx17_9eq]
  refine ⟨sf, r19.thenDo ((r10.thenDo r11).thenDo rf), hpcf,
    by rw [hrf .x10, hx10_11, sext12_ofNat (by decide)],
    fun a ha hdisj => hwf a ha (by omega), fun c' hc' hne => ?_, ?_,
    fun r hr => (hrf r).trans ((hr11 r hr.2.2.2.1).trans ((hr10 r).trans
      (hoth9 r ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.2⟩)))⟩
  · unfold rdMeta32
    by_cases hdiv : c' / 2 = coset / 2
    · rw [hdiv, hweq]
      exact getLane32_setLane32_ne (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (by omega) (packFifoMeta_lt hep hh hcnt)
    · rw [hwf (metaBase + 8 * (c' / 2)) (by omega) (by omega)]
  · unfold rdMeta32; rw [hweq]
    exact getLane32_setLane32_eq (Nat.mod_lt _ (by decide)) (packFifoMeta_lt hep hh hcnt)

-- =====================================================================
-- Section 3: Relocatable `fifoPushMetaCode` (38 Instrs, `≤ 35` Cycles)
-- =====================================================================

/-- Middle 14 instructions of `fifoPushMetaCode` (placed at `base + 12`, indices `0..13`). -/
def fifoPushBodyCode : List Instruction :=
  [ .base (.BEQ  .x7  .x12 (relBranchOff 0 4))       -- 0:  if storedEpoch == curEpoch goto 4
  , .base (.ADDI .x28 .x0  (0 : BitVec 12))          -- 1:  head = 0
  , .base (.ADDI .x29 .x0  (0 : BitVec 12))          -- 2:  count = 0
  , .base (.JAL  .x0  (relJalOff 3 7))               -- 3:  goto 7
  , .base (.SRLI .x28 .x6  (8 : BitVec 6))           -- 4:  entry >>> 8
  , .base (.ANDI .x28 .x28 (BitVec.ofNat 12 255))    -- 5:  head = fifoHead entry
  , .base (.ANDI .x29 .x6  (BitVec.ofNat 12 255))    -- 6:  count = fifoCount entry
  , .base (.BLTU .x29 .x13 (relBranchOff 7 10))      -- 7:  if count < cap goto 10
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))          -- 8:  full -> drop (a0 = 0)
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 9:  ret
  , .base (.ADD  .x11 .x28 .x29)                     -- 10: tail = head + count
  , .base (.BLTU .x11 .x13 (relBranchOff 11 13))     -- 11: if tail < cap goto 13
  , .base (.SUB  .x11 .x11 .x13)                     -- 12: tail = tail - cap
  , .base (.ADDI .x29 .x29 (BitVec.ofNat 12 1))      -- 13: count' = count + 1
  ]

/-- Relocatable 38-instruction Supply-stream FIFO metadata push routine (`≤ 35` cycles). -/
def fifoPushMetaCode : List Instruction :=
  (fifoMetaReadPrefixCode ++ fifoPushBodyCode) ++ fifoMetaWriteBackCode

theorem fifoPushMetaCode_length : fifoPushMetaCode.length = 38 := rfl

theorem fifoPushMetaCode_encodable : fifoPushMetaCode.all isEncodable = true := by
  simp only [fifoPushMetaCode, fifoMetaReadPrefixCode, fifoPushBodyCode, fifoMetaWriteBackCode,
    List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    Bool.and_true, isEncodable, encodeInstr?, relBranchOff_even, relJalOff_even]
  rfl

private theorem fifoPush_unpack {regions : MemoryRegions} {image : Image}
    {bodyBase curEpoch : Nat} {entry : BitVec 64} {s : State}
    (hslice : SliceAt image bodyBase fifoPushBodyCode)
    (hep : curEpoch < 65536)
    (hpc : s.pc = pcAt bodyBase)
    (hx6 : s.getReg .x6 = entry)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 (fifoEpoch entry))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 curEpoch) :
    let st := fifoState entry curEpoch
    ∃ s' : State, GuardedRunsLe regions image s s' 4 4 ∧
      s'.pc = pcAt (bodyBase + 7) ∧ s'.mem = s.mem ∧
      s'.getReg .x28 = BitVec.ofNat 64 st.1 ∧
      s'.getReg .x29 = BitVec.ofNat 64 st.2 ∧
      (∀ r, r ≠ .x28 ∧ r ≠ .x29 → s'.getReg r = s.getReg r) := by
  have hpc0 : s.pc = pcAt (bodyBase + 0) := hpc
  have helt : fifoEpoch entry < 65536 := Nat.mod_lt _ (by decide)
  by_cases heq : fifoEpoch entry = curEpoch
  · have hcond : s.getReg .x7 = s.getReg .x12 := by rw [hx7, hx12, heq]
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0)
        hpc0 hcond (pcAt_br bodyBase (by omega) (by decide) (by decide))
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ :=
      step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc1) hpc1 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ :=
      step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc2) hpc2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx29_4, hr4⟩ :=
      step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc3) hpc3 (by decide)
    refine ⟨s4, GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3).thenDo r4),
      hpc4, hm4.trans (hm3.trans (hm2.trans hm1)), ?_, ?_,
      fun r hr => (hr4 r hr.2).trans ((hr3 r hr.1).trans ((hr2 r hr.1).trans (hr1 r)))⟩
    · unfold fifoState; simp only [heq, ↓reduceIte]
      rw [hr4 .x28 (by decide), hx28_3, hx28_2, hr1 .x6, hx6, sext12_ofNat (by decide)]
      apply BitVec.eq_of_toNat_eq
      unfold fifoHead
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (8 : BitVec 6).toNat = 8 from rfl,
          Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 8 = 256 by decide,
          bv64_toNat_eq (by decide), show (255 : Nat) = 2 ^ 8 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod, bv64_toNat_eq (by omega)]
    · unfold fifoState; simp only [heq, ↓reduceIte]
      rw [hx29_4, hr3 .x6 (by decide), hr2 .x6 (by decide), hr1 .x6, hx6, sext12_ofNat (by decide)]
      apply BitVec.eq_of_toNat_eq
      unfold fifoCount
      rw [BitVec.toNat_and, bv64_toNat_eq (by decide), show (255 : Nat) = 2 ^ 8 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod, bv64_toNat_eq (by omega)]
  · have hcond : s.getReg .x7 ≠ s.getReg .x12 := by
      rw [hx7, hx12]; intro h; have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; exact heq this
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 hcond
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3
        (pcAt_jl bodyBase (by omega) (by decide) (by decide))
    refine ⟨s4, GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3).thenDo r4),
      hpc4, hm4.trans (hm3.trans (hm2.trans hm1)), ?_, ?_,
      fun r hr => (hr4 r).trans ((hr3 r hr.2).trans ((hr2 r hr.1).trans (hr1 r)))⟩
    · unfold fifoState; simp only [heq, ↓reduceIte]
      rw [hr4 .x28, hr3 .x28 (by decide), hx28_2, sext12_zero]
    · unfold fifoState; simp only [heq, ↓reduceIte]
      rw [hr4 .x29, hx29_3, sext12_zero]

/-- **Exact Specification of `fifoPushMetaCode`:**
Runs in `≤ 35` cycles, preserves `IsBabaiSaved`, preserves all sibling lanes `c' ≠ coset`,
and for `(hd, cnt) := fifoState (rdMeta32 s metaBase coset) curEpoch` (assuming `hd < cap`):
- if `cnt < cap`: returns `a0 = 1#64`, `a1 = (hd + cnt) % cap`, writes ONLY word
  `metaBase + 8 * (coset / 2)` setting lane to `packFifoMeta curEpoch hd (cnt + 1)`;
- else (`cnt ≥ cap`, full): returns `a0 = 0#64` with `sf.mem = s.mem`! -/
theorem fifoPushMeta_spec {regions : MemoryRegions} {image : Image}
    {base metaBase nWords coset curEpoch cap ret : Nat} {s : State}
    (hslice : SliceAt image base fifoPushMetaCode)
    (hBuf : BufOk regions image metaBase nWords true)
    (hc : coset / 2 < nWords) (hc64 : coset < 2 ^ 63)
    (hep : curEpoch < 65536) (hcap : 1 ≤ cap) (hcapLt : cap < 128)
    (hhd : (fifoState (rdMeta32 s metaBase coset) curEpoch).1 < cap)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 metaBase)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 coset)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 curEpoch)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 cap) :
    let st := fifoState (rdMeta32 s metaBase coset) curEpoch
    ∃ sf : State, GuardedRunsLe regions image s sf 35 35 ∧
      sf.pc = pcAt ret ∧
      MemOnlyIn s sf (metaBase + 8 * (coset / 2)) (metaBase + 8 * (coset / 2) + 8) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      (∀ c', c' < 2 * nWords → c' ≠ coset → rdMeta32 sf metaBase c' = rdMeta32 s metaBase c') ∧
      (if st.2 < cap then
          sf.getReg .x10 = 1#64 ∧
          sf.getReg .x11 = BitVec.ofNat 64 ((st.1 + st.2) % cap) ∧
          rdMeta32 sf metaBase coset = packFifoMeta curEpoch st.1 (st.2 + 1)
       else
          sf.getReg .x10 = 0#64 ∧ sf.mem = s.mem) := by
  have hpre : SliceAt image base fifoMetaReadPrefixCode := hslice.left.left
  have hbody : SliceAt image (base + 12) fifoPushBodyCode := hslice.left.right
  have hwb : SliceAt image (base + 12 + 14) fifoMetaWriteBackCode := hslice.right
  obtain ⟨s1, r1, hpc1, hm1, hx14_1, hx15_1, hx16_1, hx17_1, hx6_1, hx7_1, hoth1⟩ :=
    fifoMeta_readPrefix (regions := regions) hpre hBuf hc hc64 hpc hx10 hx11
  set entry := rdMeta32 s metaBase coset
  set st := fifoState entry curEpoch
  change s1.getReg .x6 = entry at hx6_1
  change s1.getReg .x7 = BitVec.ofNat 64 (fifoEpoch entry) at hx7_1
  have hx12_1 : s1.getReg .x12 = BitVec.ofNat 64 curEpoch := (hoth1 .x12 (by decide)).trans hx12
  have hx13_1 : s1.getReg .x13 = BitVec.ofNat 64 cap := (hoth1 .x13 (by decide)).trans hx13
  have hra_1 : s1.getReg .x1 = pcAt ret := (hoth1 .x1 (by decide)).trans hra
  obtain ⟨s2, r2, hpc2, hm2, hx28_2, hx29_2, hoth2⟩ :=
    fifoPush_unpack (regions := regions) hbody hep hpc1 hx6_1 hx7_1 hx12_1
  change s2.getReg .x28 = BitVec.ofNat 64 st.1 at hx28_2
  change s2.getReg .x29 = BitVec.ofNat 64 st.2 at hx29_2
  have hcnt256 : st.2 < 256 := by
    dsimp only [st, fifoState]; split_ifs
    · exact Nat.mod_lt _ (by decide)
    · decide
  have hx13_2 : s2.getReg .x13 = BitVec.ofNat 64 cap := (hoth2 .x13 (by decide)).trans hx13_1
  have hra_2 : s2.getReg .x1 = pcAt ret := (hoth2 .x1 (by decide)).trans hra_1
  have hms2 : s2.mem = s.mem := hm2.trans hm1
  have hsav2 : ∀ r, IsBabaiSaved r → s2.getReg r = s.getReg r := fun r hr => by
    have hne := isBabaiSaved_ne_fifoTemps hr
    exact (hoth2 r ⟨hne.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2⟩).trans
      (hoth1 r ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.1⟩)
  by_cases hlt : st.2 < cap
  · have hcond : (s2.getReg .x29).toNat < (s2.getReg .x13).toNat := by
      rw [hx29_2, hx13_2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hlt
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_bltu_taken_ex (regions := regions) (fetch_of_slice hbody (k := 7) (by decide) hpc2)
        hpc2 hcond (pcAt_br (base + 12) (by omega) (by decide) (by decide))
    obtain ⟨t2, rt2, hpct2, hmt2, hx11_2, hrt2⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hbody (k := 10) (by decide) hpct1) hpct1 (by decide)
    have hx11_2eq : t2.getReg .x11 = BitVec.ofNat 64 (st.1 + st.2) := by
      rw [hx11_2, hrt1 .x28, hx28_2, hrt1 .x29, hx29_2, bv64_add]
    have hx13_t2 : t2.getReg .x13 = BitVec.ofNat 64 cap := (hrt2 .x13 (by decide)).trans ((hrt1 .x13).trans hx13_2)
    have hwrap : ∃ t3 : State, GuardedRunsLe regions image t2 t3 2 2 ∧
        t3.pc = pcAt (base + 12 + 13) ∧ t3.mem = t2.mem ∧
        t3.getReg .x11 = BitVec.ofNat 64 ((st.1 + st.2) % cap) ∧
        (∀ r, r ≠ .x11 → t3.getReg r = t2.getReg r) := by
      by_cases hw : st.1 + st.2 < cap
      · obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ :=
          step_bltu_taken_ex (regions := regions) (fetch_of_slice hbody (k := 11) (by decide) hpct2) hpct2
            (by rw [hx11_2eq, hx13_t2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hw)
            (pcAt_br (base + 12) (by omega) (by decide) (by decide))
        exact ⟨u1, (GuardedRunsLe.of_exact ru1).mono (by decide) (by decide), hpcu1, hmu1,
          by rw [hru1 .x11, hx11_2eq, Nat.mod_eq_of_lt hw], fun r _ => hru1 r⟩
      · obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ :=
          step_bltu_nt_ex (regions := regions) (fetch_of_slice hbody (k := 11) (by decide) hpct2) hpct2
            (by rw [hx11_2eq, hx13_t2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
        obtain ⟨u2, ru2, hpcu2, hmu2, hx11_u2, hru2⟩ :=
          step_sub_ex (regions := regions) (fetch_of_slice hbody (k := 12) (by decide) hpcu1) hpcu1 (by decide)
        refine ⟨u2, GuardedRunsLe.of_exact (ru1.thenDo ru2), hpcu2, hmu2.trans hmu1, ?_,
          fun r hr => (hru2 r hr).trans (hru1 r)⟩
        rw [hx11_u2, hru1 .x11, hx11_2eq, hru1 .x13, hx13_t2]
        have hmod : (st.1 + st.2) % cap = st.1 + st.2 - cap := by
          have h1 : st.1 + st.2 = (st.1 + st.2 - cap) + cap := by omega
          conv_lhs => rw [h1]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
            bv64_toNat_eq (by omega)]
        omega
    obtain ⟨t3, rt3, hpct3, hmt3, hx11_t3, hrt3⟩ := hwrap
    obtain ⟨t4, rt4, hpct4, hmt4, hx29_t4, hrt4⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hbody (k := 13) (by decide) hpct3) hpct3 (by decide)
    have hmt4s : t4.mem = s.mem := hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hms2)))
    have hoth_t4 : ∀ r, r ≠ .x11 ∧ r ≠ .x29 → t4.getReg r = s2.getReg r := fun r hr =>
      (hrt4 r hr.2).trans ((hrt3 r hr.1).trans ((hrt2 r hr.1).trans (hrt1 r)))
    have hx29_t4eq : t4.getReg .x29 = BitVec.ofNat 64 (st.2 + 1) := by
      rw [hx29_t4, hrt3 .x29 (by decide), hrt2 .x29 (by decide), hrt1 .x29, hx29_2,
          sext12_ofNat (by decide), bv64_add]
    obtain ⟨sf, rwb, hpcf, hx10f, hmof, hothf, hmetaf, hrf⟩ :=
      fifoMeta_writeBack (regions := regions) hwb hBuf hc hep (by omega) (by omega) hret
        hpct4 ((hoth_t4 .x1 (by decide)).trans hra_2)
        ((hoth_t4 .x12 (by decide)).trans ((hoth2 .x12 (by decide)).trans hx12_1))
        ((hoth_t4 .x14 (by decide)).trans ((hoth2 .x14 (by decide)).trans hx14_1))
        ((hoth_t4 .x15 (by decide)).trans ((hoth2 .x15 (by decide)).trans hx15_1))
        ((hoth_t4 .x16 (by decide)).trans ((hoth2 .x16 (by decide)).trans hx16_1))
        (by rw [hoth_t4 .x17 (by decide), hoth2 .x17 (by decide), hx17_1]; unfold rdW MachineState.getMem; rw [hmt4s])
        ((hoth_t4 .x28 (by decide)).trans hx28_2) hx29_t4eq
    have rAll : GuardedRunsLe regions image s sf 35 35 :=
      (((GuardedRunsLe.of_exact r1).thenDo r2).thenDo
        (((GuardedRunsLe.of_exact (rt1.thenDo rt2)).thenDo rt3).thenDo
          (GuardedRunsLe.of_exact (rt4.thenDo rwb)))).mono (by decide) (by decide)
    refine ⟨sf, rAll, hpcf, (MemOnlyIn.of_mem_eq hmt4s _ _).trans hmof, fun r hr => ?_,
      fun c' hc' hne => ?_, ?_⟩
    · have hne := isBabaiSaved_ne_fifoTemps hr
      exact (hrf r ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.1⟩).trans
        ((hoth_t4 r ⟨hne.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2⟩).trans (hsav2 r hr))
    · rw [hothf c' hc' hne]; unfold rdMeta32 rdW MachineState.getMem; rw [hmt4s]
    · simp only [hlt, ↓reduceIte]
      exact ⟨hx10f, (hrf .x11 (by decide)).trans ((hrt4 .x11 (by decide)).trans hx11_t3), hmetaf⟩
  · have hcond : (s2.getReg .x13).toNat ≤ (s2.getReg .x29).toNat := by
      rw [hx29_2, hx13_2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_bltu_nt_ex (regions := regions) (fetch_of_slice hbody (k := 7) (by decide) hpc2) hpc2 hcond
    obtain ⟨t2, rt2, hpct2, hmt2, hx10_2, hrt2⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hbody (k := 8) (by decide) hpct1) hpct1 (by decide)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hbody (k := 9) (by decide) hpct2) hpct2
        ((hrt2 .x1 (by decide)).trans ((hrt1 .x1).trans hra_2)) hret
    have hmfs : sf.mem = s.mem := hmf.trans (hmt2.trans (hmt1.trans hms2))
    refine ⟨sf, (((GuardedRunsLe.of_exact r1).thenDo r2).thenDo
        (GuardedRunsLe.of_exact ((rt1.thenDo rt2).thenDo rf))).mono (by decide) (by decide),
      hpcf, MemOnlyIn.of_mem_eq hmfs _ _, fun r hr => ?_,
      fun c' _ _ => by unfold rdMeta32 rdW MachineState.getMem; rw [hmfs], ?_⟩
    · have hne := isBabaiSaved_ne_fifoTemps hr
      exact (hrf r).trans ((hrt2 r hne.2.2.2.1).trans ((hrt1 r).trans (hsav2 r hr)))
    · simp only [hlt, ↓reduceIte]
      exact ⟨by rw [hrf .x10, hx10_2, sext12_zero], hmfs⟩

-- =====================================================================
-- Section 4: Relocatable `fifoPopMetaCode` (35 Instrs, `≤ 35` Cycles, `B5`)
-- =====================================================================

/-- Middle 9 instructions of `fifoPopMetaCode` (placed at `base + 12`, indices `0..8`). -/
def fifoPopBodyCode : List Instruction :=
  [ .base (.BNE  .x7  .x12 (relBranchOff 0 21))      -- 0:  stale epoch -> underflow (21)
  , .base (.ANDI .x29 .x6  (BitVec.ofNat 12 255))    -- 1:  count = fifoCount entry
  , .base (.BEQ  .x29 .x0  (relBranchOff 2 21))      -- 2:  count == 0 -> underflow (21)
  , .base (.SRLI .x11 .x6  (8 : BitVec 6))           -- 3:  entry >>> 8
  , .base (.ANDI .x11 .x11 (BitVec.ofNat 12 255))    -- 4:  slotIdx = head
  , .base (.ADDI .x28 .x11 (BitVec.ofNat 12 1))      -- 5:  head' = head + 1
  , .base (.BLTU .x28 .x13 (relBranchOff 6 8))       -- 6:  if head' < cap goto 8
  , .base (.ADDI .x28 .x0  (0 : BitVec 12))          -- 7:  head' = 0
  , .base (.ADDI .x29 .x29 (BitVec.ofInt 12 (-1)))   -- 8:  count' = count - 1
  ]

/-- Underflow return epilogue (2 instrs, placed at `base + 33`). -/
def fifoUnderflowRetCode : List Instruction :=
  [ .base (.ADDI .x10 .x0 (0 : BitVec 12))           -- 0:  a0 = 0 (underflow!)
  , .base (.JALR .x0  .x1 (0 : BitVec 12))           -- 1:  ret
  ]

/-- Relocatable 35-instruction Demand-stream FIFO metadata pop routine (`≤ 35` cycles, `B5`). -/
def fifoPopMetaCode : List Instruction :=
  ((fifoMetaReadPrefixCode ++ fifoPopBodyCode) ++ fifoMetaWriteBackCode) ++ fifoUnderflowRetCode

theorem fifoPopMetaCode_length : fifoPopMetaCode.length = 35 := rfl

theorem fifoPopMetaCode_encodable : fifoPopMetaCode.all isEncodable = true := by
  simp only [fifoPopMetaCode, fifoMetaReadPrefixCode, fifoPopBodyCode, fifoMetaWriteBackCode,
    fifoUnderflowRetCode, List.cons_append, List.nil_append, List.all_cons,
    List.all_nil, Bool.and_true, isEncodable, encodeInstr?, relBranchOff_even]
  rfl

/-- **Exact Specification of `fifoPopMetaCode` (`B5`):**
Runs in `≤ 35` cycles, preserves `IsBabaiSaved`, preserves all sibling lanes `c' ≠ coset`,
and for `(hd, cnt) := fifoState (rdMeta32 s metaBase coset) curEpoch` (assuming `hd < cap`):
- if `cnt = 0` (empty or stale epoch → **UNDERFLOW**): returns `a0 = 0#64` with `sf.mem = s.mem`!
- else (`0 < cnt`): returns `a0 = 1#64`, `a1 = hd`, writes ONLY word `metaBase + 8 * (coset / 2)`
  setting lane to `packFifoMeta curEpoch ((hd + 1) % cap) (cnt - 1)`! -/
theorem fifoPopMeta_spec {regions : MemoryRegions} {image : Image}
    {base metaBase nWords coset curEpoch cap ret : Nat} {s : State}
    (hslice : SliceAt image base fifoPopMetaCode)
    (hBuf : BufOk regions image metaBase nWords true)
    (hc : coset / 2 < nWords) (hc64 : coset < 2 ^ 63)
    (hep : curEpoch < 65536) (hcap : 1 ≤ cap) (hcapLt : cap < 128)
    (hhd : (fifoState (rdMeta32 s metaBase coset) curEpoch).1 < cap)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 metaBase)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 coset)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 curEpoch)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 cap) :
    let st := fifoState (rdMeta32 s metaBase coset) curEpoch
    ∃ sf : State, GuardedRunsLe regions image s sf 35 35 ∧
      sf.pc = pcAt ret ∧
      MemOnlyIn s sf (metaBase + 8 * (coset / 2)) (metaBase + 8 * (coset / 2) + 8) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      (∀ c', c' < 2 * nWords → c' ≠ coset → rdMeta32 sf metaBase c' = rdMeta32 s metaBase c') ∧
      (if st.2 = 0 then
          sf.getReg .x10 = 0#64 ∧ sf.mem = s.mem
       else
          sf.getReg .x10 = 1#64 ∧
          sf.getReg .x11 = BitVec.ofNat 64 st.1 ∧
          rdMeta32 sf metaBase coset = packFifoMeta curEpoch ((st.1 + 1) % cap) (st.2 - 1)) := by
  have hpre : SliceAt image base fifoMetaReadPrefixCode := hslice.left.left.left
  have hbody : SliceAt image (base + 12) fifoPopBodyCode := hslice.left.left.right
  have hwb : SliceAt image (base + 12 + 9) fifoMetaWriteBackCode := hslice.left.right
  have huf : SliceAt image (base + 12 + 9 + 12) fifoUnderflowRetCode := hslice.right
  obtain ⟨s1, r1, hpc1, hm1, hx14_1, hx15_1, hx16_1, hx17_1, hx6_1, hx7_1, hoth1⟩ :=
    fifoMeta_readPrefix (regions := regions) hpre hBuf hc hc64 hpc hx10 hx11
  set entry := rdMeta32 s metaBase coset
  set st := fifoState entry curEpoch
  change s1.getReg .x6 = entry at hx6_1
  change s1.getReg .x7 = BitVec.ofNat 64 (fifoEpoch entry) at hx7_1
  have hx12_1 : s1.getReg .x12 = BitVec.ofNat 64 curEpoch := (hoth1 .x12 (by decide)).trans hx12
  have hx13_1 : s1.getReg .x13 = BitVec.ofNat 64 cap := (hoth1 .x13 (by decide)).trans hx13
  have hra_1 : s1.getReg .x1 = pcAt ret := (hoth1 .x1 (by decide)).trans hra
  have hsav1 : ∀ r, IsBabaiSaved r → s1.getReg r = s.getReg r := fun r hr => by
    have hne := isBabaiSaved_ne_fifoTemps hr
    exact hoth1 r ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1,
      hne.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.1⟩
  have huf_ret : ∀ (su : State), su.pc = pcAt (base + 12 + 21) → su.mem = s.mem →
      su.getReg .x1 = pcAt ret → (∀ r, IsBabaiSaved r → su.getReg r = s.getReg r) →
      ∃ sf : State, GuardedRuns regions image su sf 2 2 ∧
        sf.pc = pcAt ret ∧ sf.getReg .x10 = 0#64 ∧ sf.mem = s.mem ∧
        (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) := fun su hpcu hmu hrau hsavu => by
    have hpcu' : su.pc = pcAt (base + 12 + 9 + 12 + 0) := by
      rw [hpcu, show base + 12 + 21 = base + 12 + 9 + 12 + 0 by omega]
    obtain ⟨u1, ru1, hpcu1, hmu1, hx10u, hru1⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice huf (k := 0) (by decide) hpcu') hpcu' (by decide)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice huf (k := 1) (by decide) hpcu1) hpcu1
        ((hru1 .x1 (by decide)).trans hrau) hret
    exact ⟨sf, ru1.thenDo rf, hpcf, by rw [hrf .x10, hx10u, sext12_zero], hmf.trans (hmu1.trans hmu),
      fun r hr => (hrf r).trans ((hru1 r (isBabaiSaved_ne_fifoTemps hr).2.2.2.1).trans (hsavu r hr))⟩
  have helt : fifoEpoch entry < 65536 := Nat.mod_lt _ (by decide)
  by_cases hepEq : fifoEpoch entry = curEpoch
  · have hstEq : st = (fifoHead entry, fifoCount entry) := by dsimp only [st, fifoState]; simp only [hepEq, ↓reduceIte]
    have hcond0 : s1.getReg .x7 = s1.getReg .x12 := by rw [hx7_1, hx12_1, hepEq]
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hbody (k := 0) (by decide) hpc1) hpc1 hcond0
    obtain ⟨t2, rt2, hpct2, hmt2, hx29_2, hrt2⟩ :=
      step_andi_ex (regions := regions) (fetch_of_slice hbody (k := 1) (by decide) hpct1) hpct1 (by decide)
    have hx29_2eq : t2.getReg .x29 = BitVec.ofNat 64 (fifoCount entry) := by
      rw [hx29_2, hrt1 .x6, hx6_1, sext12_ofNat (by decide)]
      apply BitVec.eq_of_toNat_eq
      unfold fifoCount
      rw [BitVec.toNat_and, bv64_toNat_eq (by decide), show (255 : Nat) = 2 ^ 8 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod, bv64_toNat_eq (by omega)]
    have hcntLt : fifoCount entry < 256 := Nat.mod_lt _ (by decide)
    by_cases hzero : fifoCount entry = 0
    · have hst0 : st.2 = 0 := by rw [hstEq]; exact hzero
      have hcond2 : t2.getReg .x29 = t2.getReg .x0 := by
        rw [hx29_2eq, hzero, getReg_x0]
      obtain ⟨t3, rt3, hpct3, hmt3, hrt3⟩ :=
        step_beq_taken_ex (regions := regions) (fetch_of_slice hbody (k := 2) (by decide) hpct2)
          hpct2 hcond2 (pcAt_br (base + 12) (by omega) (by decide) (by decide))
      obtain ⟨sf, rf, hpcf, hx10f, hmfs, hsavf⟩ :=
        huf_ret t3 hpct3 (hmt3.trans (hmt2.trans (hmt1.trans hm1)))
          ((hrt3 .x1).trans ((hrt2 .x1 (by decide)).trans ((hrt1 .x1).trans hra_1)))
          (fun r hr => (hrt3 r).trans ((hrt2 r (isBabaiSaved_ne_fifoTemps hr).2.2.2.2.2.2.2.2.2.2.2.2).trans
            ((hrt1 r).trans (hsav1 r hr))))
      refine ⟨sf, (GuardedRunsLe.of_exact (r1.thenDo (((rt1.thenDo rt2).thenDo rt3).thenDo rf))).mono
          (by decide) (by decide),
        hpcf, MemOnlyIn.of_mem_eq hmfs _ _, hsavf,
        fun c' _ _ => by unfold rdMeta32 rdW MachineState.getMem; rw [hmfs], ?_⟩
      simp only [hst0, ↓reduceIte]; exact ⟨hx10f, hmfs⟩
    · have hstNe : st.2 ≠ 0 := by rw [hstEq]; exact hzero
      have hcond2 : t2.getReg .x29 ≠ t2.getReg .x0 := by
        rw [hx29_2eq, getReg_x0]; intro h; have := congrArg BitVec.toNat h
        rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; exact hzero this
      obtain ⟨t3, rt3, hpct3, hmt3, hrt3⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hbody (k := 2) (by decide) hpct2) hpct2 hcond2
      obtain ⟨t4, rt4, hpct4, hmt4, hx11_4, hrt4⟩ :=
        step_srli_ex (regions := regions) (fetch_of_slice hbody (k := 3) (by decide) hpct3) hpct3 (by decide)
      obtain ⟨t5, rt5, hpct5, hmt5, hx11_5, hrt5⟩ :=
        step_andi_ex (regions := regions) (fetch_of_slice hbody (k := 4) (by decide) hpct4) hpct4 (by decide)
      obtain ⟨t6, rt6, hpct6, hmt6, hx28_6, hrt6⟩ :=
        step_addi_ex (regions := regions) (fetch_of_slice hbody (k := 5) (by decide) hpct5) hpct5 (by decide)
      have r16 := ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6
      have hm6s : t6.mem = s.mem :=
        hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans (hmt1.trans hm1)))))
      have hoth6 : ∀ r, r ≠ .x11 ∧ r ≠ .x28 ∧ r ≠ .x29 → t6.getReg r = s1.getReg r := fun r hr =>
        (hrt6 r hr.2.1).trans ((hrt5 r hr.1).trans ((hrt4 r hr.1).trans
          ((hrt3 r).trans ((hrt2 r hr.2.2).trans (hrt1 r)))))
      have hhd_eq : fifoHead entry = st.1 := by rw [hstEq]
      have hx11_5eq : t5.getReg .x11 = BitVec.ofNat 64 st.1 := by
        rw [hx11_5, hx11_4, hrt3 .x6, hrt2 .x6 (by decide), hrt1 .x6, hx6_1, sext12_ofNat (by decide)]
        apply BitVec.eq_of_toNat_eq
        rw [← hhd_eq]; unfold fifoHead
        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (8 : BitVec 6).toNat = 8 from rfl,
            Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 8 = 256 by decide,
            bv64_toNat_eq (by decide), show (255 : Nat) = 2 ^ 8 - 1 by decide,
            Nat.and_two_pow_sub_one_eq_mod, bv64_toNat_eq (by omega)]
      have hx28_6eq : t6.getReg .x28 = BitVec.ofNat 64 (st.1 + 1) := by
        rw [hx28_6, hx11_5eq, sext12_ofNat (by decide), bv64_add]
      have hx13_6 : t6.getReg .x13 = BitVec.ofNat 64 cap := (hoth6 .x13 (by decide)).trans hx13_1
      have hwrap : ∃ t7 : State, GuardedRunsLe regions image t6 t7 2 2 ∧
          t7.pc = pcAt (base + 12 + 8) ∧ t7.mem = t6.mem ∧
          t7.getReg .x28 = BitVec.ofNat 64 ((st.1 + 1) % cap) ∧
          (∀ r, r ≠ .x28 → t7.getReg r = t6.getReg r) := by
        by_cases hw : st.1 + 1 < cap
        · obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ :=
            step_bltu_taken_ex (regions := regions) (fetch_of_slice hbody (k := 6) (by decide) hpct6) hpct6
              (by rw [hx28_6eq, hx13_6, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hw)
              (pcAt_br (base + 12) (by omega) (by decide) (by decide))
          exact ⟨u1, (GuardedRunsLe.of_exact ru1).mono (by decide) (by decide), hpcu1, hmu1,
            by rw [hru1 .x28, hx28_6eq, Nat.mod_eq_of_lt hw], fun r _ => hru1 r⟩
        · obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ :=
            step_bltu_nt_ex (regions := regions) (fetch_of_slice hbody (k := 6) (by decide) hpct6) hpct6
              (by rw [hx28_6eq, hx13_6, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          obtain ⟨u2, ru2, hpcu2, hmu2, hx28_u2, hru2⟩ :=
            step_li12_ex (regions := regions) (fetch_of_slice hbody (k := 7) (by decide) hpcu1) hpcu1 (by decide)
          have hmod0 : (st.1 + 1) % cap = 0 := by
            have : st.1 + 1 = cap := by omega
            rw [this, Nat.mod_self]
          exact ⟨u2, GuardedRunsLe.of_exact (ru1.thenDo ru2), hpcu2, hmu2.trans hmu1,
            by rw [hx28_u2, sext12_zero, hmod0], fun r hr => (hru2 r hr).trans (hru1 r)⟩
      obtain ⟨t7, rt7, hpct7, hmt7, hx28_7, hrt7⟩ := hwrap
      obtain ⟨t8, rt8, hpct8, hmt8, hx29_8, hrt8⟩ :=
        step_addi_ex (regions := regions) (fetch_of_slice hbody (k := 8) (by decide) hpct7) hpct7 (by decide)
      have hm8s : t8.mem = s.mem := hmt8.trans (hmt7.trans hm6s)
      have hoth8 : ∀ r, r ≠ .x11 ∧ r ≠ .x28 ∧ r ≠ .x29 → t8.getReg r = s1.getReg r := fun r hr =>
        (hrt8 r hr.2.2).trans ((hrt7 r hr.2.1).trans (hoth6 r hr))
      have hcnt_eq : fifoCount entry = st.2 := by rw [hstEq]
      have hx29_8eq : t8.getReg .x29 = BitVec.ofNat 64 (st.2 - 1) := by
        rw [hx29_8, hrt7 .x29 (by decide), hrt6 .x29 (by decide), hrt5 .x29 (by decide),
            hrt4 .x29 (by decide), hrt3 .x29, hx29_2eq, hcnt_eq]
        exact bv64_sub_one (by omega) (by omega)
      have hhd'_lt : (st.1 + 1) % cap < 256 := lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
      obtain ⟨sf, rwb, hpcf, hx10f, hmof, hothf, hmetaf, hrf⟩ :=
        fifoMeta_writeBack (regions := regions) hwb hBuf hc hep hhd'_lt (by omega) hret
          hpct8 ((hoth8 .x1 (by decide)).trans hra_1)
          ((hoth8 .x12 (by decide)).trans hx12_1)
          ((hoth8 .x14 (by decide)).trans hx14_1)
          ((hoth8 .x15 (by decide)).trans hx15_1)
          ((hoth8 .x16 (by decide)).trans hx16_1)
          (by rw [hoth8 .x17 (by decide), hx17_1]; unfold rdW MachineState.getMem; rw [hm8s])
          ((hrt8 .x28 (by decide)).trans hx28_7) hx29_8eq
      refine ⟨sf, (((GuardedRunsLe.of_exact (r1.thenDo r16)).thenDo rt7).thenDo
          (GuardedRunsLe.of_exact (rt8.thenDo rwb))).mono (by decide) (by decide),
        hpcf, (MemOnlyIn.of_mem_eq hm8s _ _).trans hmof, fun r hr => ?_,
        fun c' hc' hne => ?_, ?_⟩
      · have hne := isBabaiSaved_ne_fifoTemps hr
        exact (hrf r ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.1⟩).trans
          ((hoth8 r ⟨hne.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2⟩).trans (hsav1 r hr))
      · rw [hothf c' hc' hne]; unfold rdMeta32 rdW MachineState.getMem; rw [hm8s]
      · simp only [hstNe, ↓reduceIte]
        exact ⟨hx10f,
          (hrf .x11 (by decide)).trans ((hrt8 .x11 (by decide)).trans
            ((hrt7 .x11 (by decide)).trans ((hrt6 .x11 (by decide)).trans hx11_5eq))),
          hmetaf⟩
  · have hst0 : st.2 = 0 := by dsimp only [st, fifoState]; simp only [hepEq, ↓reduceIte]
    have hcond0 : s1.getReg .x7 ≠ s1.getReg .x12 := by
      rw [hx7_1, hx12_1]; intro h; have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; exact hepEq this
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hbody (k := 0) (by decide) hpc1)
        hpc1 hcond0 (pcAt_br (base + 12) (by omega) (by decide) (by decide))
    obtain ⟨sf, rf, hpcf, hx10f, hmfs, hsavf⟩ :=
      huf_ret t1 hpct1 (hmt1.trans hm1) ((hrt1 .x1).trans hra_1)
        (fun r hr => (hrt1 r).trans (hsav1 r hr))
    refine ⟨sf, (GuardedRunsLe.of_exact (r1.thenDo (rt1.thenDo rf))).mono (by decide) (by decide),
      hpcf, MemOnlyIn.of_mem_eq hmfs _ _, hsavf,
      fun c' _ _ => by unfold rdMeta32 rdW MachineState.getMem; rw [hmfs], ?_⟩
    simp only [hst0, ↓reduceIte]; exact ⟨hx10f, hmfs⟩

-- =====================================================================
-- Section 5: Relocatable `fifoSlotPtrCode` (6 Instrs) & `FifoMemValid` (`B5`)
-- =====================================================================

/-- Byte address of FIFO slot `(coset, slotIdx)` in SoA data arena `dataBase`. -/
abbrev fifoSlotAddr (dataBase cap slotWords coset slotIdx : Nat) : Nat :=
  dataBase + 8 * ((coset * cap + slotIdx) * slotWords)

/-- Relocatable 6-instruction slot pointer calculator (`6` cycles).
Inputs: `x10 = dataBase`, `x11 = coset`, `x12 = cap`, `x13 = slotIdx`, `x14 = slotWords`, `x1 = pcAt ret`.
Output: `x10 = fifoSlotAddr dataBase cap slotWords coset slotIdx`. Preserves `IsBabaiSaved`! -/
def fifoSlotPtrCode : List Instruction :=
  [ .base (.MUL  .x5  .x11 .x12)                     -- 0: coset * cap
  , .base (.ADD  .x5  .x5  .x13)                     -- 1: coset * cap + slotIdx
  , .base (.MUL  .x5  .x5  .x14)                     -- 2: (coset * cap + slotIdx) * slotWords
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 3: 8 * (...)
  , .base (.ADD  .x10 .x10 .x5)                      -- 4: dataBase + 8 * (...)
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 5: ret
  ]

theorem fifoSlotPtrCode_length : fifoSlotPtrCode.length = 6 := rfl

theorem fifoSlotPtrCode_encodable : fifoSlotPtrCode.all isEncodable = true := by
  simp only [fifoSlotPtrCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable, encodeInstr?]
  rfl

theorem fifoSlotPtr_spec {regions : MemoryRegions} {image : Image}
    {base dataBase coset cap slotIdx slotWords ret : Nat} {s : State}
    (hslice : SliceAt image base fifoSlotPtrCode)
    (hEnd : fifoSlotAddr dataBase cap slotWords coset slotIdx < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dataBase)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 coset)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 cap)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 slotIdx)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 slotWords) :
    ∃ sf : State, GuardedRuns regions image s sf 6 8 ∧
      sf.pc = pcAt ret ∧ sf.mem = s.mem ∧
      sf.getReg .x10 = BitVec.ofNat 64 (fifoSlotAddr dataBase cap slotWords coset slotIdx) ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x10 → sf.getReg r = s.getReg r) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5
      ((hr5 .x1 (by decide)).trans ((hr4 .x1 (by decide)).trans ((hr3 .x1 (by decide)).trans
        ((hr2 .x1 (by decide)).trans ((hr1 .x1 (by decide)).trans hra))))) hret
  have h1 : s1.getReg .x5 = BitVec.ofNat 64 (coset * cap) := by
    rw [hx5_1, hx11, hx12]; exact (BitVec.ofNat_mul _ _).symm
  have h2 : s2.getReg .x5 = BitVec.ofNat 64 (coset * cap + slotIdx) := by
    rw [hx5_2, h1, hr1 .x13 (by decide), hx13, bv64_add]
  have h3 : s3.getReg .x5 = BitVec.ofNat 64 ((coset * cap + slotIdx) * slotWords) := by
    rw [hx5_3, h2, hr2 .x14 (by decide), hr1 .x14 (by decide), hx14]
    exact (BitVec.ofNat_mul _ _).symm
  have h4 : s4.getReg .x5 = BitVec.ofNat 64 (8 * ((coset * cap + slotIdx) * slotWords)) := by
    rw [hx5_4, h3]; exact slli3_eq_mul8 (by unfold fifoSlotAddr at hEnd; omega)
  refine ⟨sf, ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo rf, hpcf,
    hmf.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), ?_,
    fun r hr => (hrf r).trans ((hr5 r hr.2).trans ((hr4 r hr.1).trans
      ((hr3 r hr.1).trans ((hr2 r hr.1).trans (hr1 r hr.1)))))⟩
  rw [hrf .x10, hx10_5, hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide),
      hr1 .x10 (by decide), hx10, h4, bv64_add]

/-- **`B5` Supply-Only Warmup Draw Count:** `W_warm(C, a) = 2 * (C + 10) * 2^a`. -/
def fifoWarmupDraws (cap a : Nat) : Nat := 2 * (cap + 10) * 2 ^ a

/-- `W_warm(C, a) < 2^63` for all Light/Heavy `C ≤ 88` and `a ≤ 55` (fits cleanly in `uint64`!). -/
theorem fifoWarmupDraws_lt_pow63 {cap a : Nat} (hcap : cap ≤ 88) (ha : a ≤ 55) :
    fifoWarmupDraws cap a < 2 ^ 63 := by
  unfold fifoWarmupDraws
  have hpow : 2 ^ a ≤ 2 ^ 55 := Nat.pow_le_pow_right (by decide) ha
  have h1 : 2 * (cap + 10) ≤ 196 := by omega
  have h2 : 2 * (cap + 10) * 2 ^ a ≤ 196 * 2 ^ 55 := Nat.mul_le_mul h1 hpow
  omega

/-- Semantic memory invariant for an epoch-tagged `C`-slot FIFO ring buffer at `(metaBase, dataBase)`:
for every coset `c < 2^a`, the ring `(hd, cnt) := fifoState (rdMeta32 s metaBase c) epoch` matches
`queues c : List (Fin d → Int)` (`cnt = (queues c).length ≤ cap`, `hd < cap`), and each logical
slot `i < cnt` at physical index `(hd + i) % cap` holds the valid Babai encoding of `(queues c)[i] >> shift`! -/
def FifoMemValid {d : Nat} (s : State) (metaBase dataBase a cap slotWords shift epoch : Nat)
    (st : Babai2MParams d) (queues : Nat → List (Fin d → Int)) : Prop :=
  wordsPerVec st.B ≤ slotWords ∧ 1 ≤ cap ∧ cap < 128 ∧
  ∀ c, c < 2 ^ a →
    let stC := fifoState (rdMeta32 s metaBase c) epoch
    stC.1 < cap ∧ stC.2 = (queues c).length ∧ (queues c).length ≤ cap ∧
    ∀ (i : Nat) (hi : i < (queues c).length),
      let w := (queues c)[i]'hi
      let slotIdx := (stC.1 + i) % cap
      (∀ j : Fin d, (2 ^ shift : Int) ∣ w j) ∧
      Tier1Safe st (fun j => w j / (2 ^ shift : Int)) ∧
      ∃ p : st.PackedVec,
        st.encode (fun j => w j / (2 ^ shift : Int)) = some p ∧
        PackedMemEq s (fifoSlotAddr dataBase cap slotWords c slotIdx) st.B p

/-- Automatic empty-FIFO initialization on ANY fresh epoch (`epoch ≥ 1` never seen in `metaBase`):
establishes `FifoMemValid` for `fun _ => []` with **ZERO `memset`**! -/
theorem fifoMemValid_fresh_epoch {d : Nat} {s : State}
    {metaBase dataBase a cap slotWords shift epoch : Nat} {st : Babai2MParams d}
    (hW : wordsPerVec st.B ≤ slotWords) (hcap : 1 ≤ cap) (hcapLt : cap < 128)
    (hfresh : ∀ c, c < 2 ^ a → fifoEpoch (rdMeta32 s metaBase c) ≠ epoch) :
    FifoMemValid s metaBase dataBase a cap slotWords shift epoch st (fun _ => []) := by
  refine ⟨hW, hcap, hcapLt, fun c hc => ?_⟩
  have hne := hfresh c hc
  have hst : fifoState (rdMeta32 s metaBase c) epoch = (0, 0) := by
    unfold fifoState; simp only [hne, ↓reduceIte]
  rw [hst]
  exact ⟨by omega, rfl, Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

end Submission.Tower
