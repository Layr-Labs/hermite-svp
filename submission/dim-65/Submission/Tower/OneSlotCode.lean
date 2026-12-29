import Submission.Common.StepLib
import Submission.Babai.Contract
import Submission.Tower.Tier1GuardCode

/-!
# Epoch-Tagged 1-Slot Struct-of-Arrays (SoA) Buffer & Overflow-Free Combiner (`OneSlotCode`)

100% relocatable RV64IM subroutines (zero hardcoded PCs, zero `LHU`/`SH` subword ops — 100%
8-byte aligned `LD`/`SD`, zero `memset`, zero `by simp`, preserves `IsBabaiSaved`):

1. **16-Bit Lane Primitives (`getLane16`, `setLane16`, `oneSlotMetaCheckSetCode`):**
   - Packs `4` cosets per 64-bit word (`2` B/coset = `2^a * 2` B total, matching `dim65-spec.md §7`).
   - Each 16-bit lane stores `occTag = (curEpoch <<< 1) ||| 1` (`1 ≤ curEpoch < 2^15`) when occupied
     in the current `(prime, trial)` run, or `0` (or stale previous epoch `≠ occTag`) when empty!
   - `oneSlotMetaCheckSetCode` (23 instrs, `≤ 20` cycles): atomically checks whether coset `c` is
     occupied in `curEpoch`, returning `a0 = 1` (HIT → cleared lane to `0`, ready to decode & combine)
     or `a0 = 0` (MISS → marked lane `occTag`, ready to encode & store), touching ONLY the single
     aligned word `metaBase + 8 * (c / 4)` while preserving all 3 sibling coset lanes verbatim!
2. **Overflow-Free Signed Vector Average (`vecAvgCode`, 15 instrs, `≤ 11 * d + 4` cycles):**
   - Computes `dst[j] := (a[j] & b[j]) + ((a[j] ^ b[j]) >>_a 1)` = exact `⌊(a[j] + b[j]) / 2⌋`
     for **ALL `2^128` pairs `(a[j], b[j]) : BitVec 64 × BitVec 64`** with ZERO signed overflow!
3. **1-Slot State Invariant (`OneSlotMemValid`) & Slot-Address Helpers:**
   - Bridges `oneSlotMetaCheckSetCode` + `vecRShiftCode` + `tier1GuardCode` + `babaiEncodeCode` +
     `babaiDecodeCode` + `vecLShiftCode` + `vecAvgCode` into the clean abstract 1-slot table semantics!
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai

-- =====================================================================
-- Section 1: Pure 16-Bit Lane Algebra & Overflow-Free Signed Average
-- =====================================================================

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

/-- Canonical 16-bit occupied tag for run epoch `epoch` (`1 ≤ epoch < 2^15`). -/
def occTag16 (epoch : Nat) : BitVec 64 := BitVec.ofNat 64 (2 * epoch + 1)

theorem occTag16_lt {epoch : Nat} (he : epoch < 2 ^ 15) :
    (occTag16 epoch).toNat < 2 ^ 16 := by
  unfold occTag16; rw [bv64_toNat_eq (by omega)]; omega

theorem occTag16_ne_zero {epoch : Nat} (he : epoch < 2 ^ 15) :
    occTag16 epoch ≠ 0#64 := by
  intro h; have := congrArg BitVec.toNat h
  unfold occTag16 at this
  rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega

/-- Extract 16-bit lane `lane ∈ {0, 1, 2, 3}` from a 64-bit word. -/
def getLane16 (w : BitVec 64) (lane : Nat) : BitVec 64 :=
  (w >>> (16 * lane)) &&& BitVec.ofNat 64 0xFFFF

/-- Replace 16-bit lane `lane ∈ {0, 1, 2, 3}` of a 64-bit word with `val` (`val.toNat < 2^16`). -/
def setLane16 (w val : BitVec 64) (lane : Nat) : BitVec 64 :=
  (w &&& (BitVec.ofNat 64 0xFFFF <<< (16 * lane) ^^^ BitVec.ofInt 64 (-1))) ||| (val <<< (16 * lane))

private theorem mask16_getLsbD (b : Nat) (hb : b < 64) :
    (BitVec.ofNat 64 0xFFFF).getLsbD b = decide (b < 16) := by
  rw [BitVec.getLsbD_ofNat, decide_eq_true hb, Bool.true_and,
      show (0xFFFF : Nat) = 2 ^ 16 - 1 by decide, Nat.testBit_two_pow_sub_one]

theorem getLane16_setLane16_eq {w val : BitVec 64} {lane : Nat}
    (hl : lane < 4) (hv : val.toNat < 2 ^ 16) :
    getLane16 (setLane16 w val lane) lane = val := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  unfold getLane16 setLane16
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, mask16_getLsbD b hb]
  by_cases hb16 : b < 16
  · have hlt64 : 16 * lane + b < 64 := by omega
    have hnl : ¬(16 * lane + b < 16 * lane) := by omega
    have hsub : 16 * lane + b - 16 * lane = b := by omega
    have hall : (BitVec.ofInt 64 (-1)).getLsbD (16 * lane + b) = true := by
      rw [show BitVec.ofInt 64 (-1) = BitVec.allOnes 64 by decide, BitVec.getLsbD_allOnes, decide_eq_true hlt64]
    simp only [hb16, decide_true, Bool.and_true, hlt64, hnl, decide_false, Bool.not_false,
        hsub, Bool.true_and, mask16_getLsbD b (by omega), hall, Bool.xor_true, Bool.not_true,
        Bool.and_false, Bool.false_or]
  · simp only [hb16, decide_false, Bool.and_false]
    symm
    rw [BitVec.getLsbD]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))

theorem getLane16_setLane16_ne {w val : BitVec 64} {l1 l2 : Nat}
    (hl1 : l1 < 4) (hl2 : l2 < 4) (hne : l1 ≠ l2) (hv : val.toNat < 2 ^ 16) :
    getLane16 (setLane16 w val l1) l2 = getLane16 w l2 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  unfold getLane16 setLane16
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_shiftLeft, mask16_getLsbD b hb]
  by_cases hb16 : b < 16
  · have hlt64 : 16 * l2 + b < 64 := by omega
    have hall : (BitVec.ofInt 64 (-1)).getLsbD (16 * l2 + b) = true := by
      rw [show BitVec.ofInt 64 (-1) = BitVec.allOnes 64 by decide, BitVec.getLsbD_allOnes, decide_eq_true hlt64]
    simp only [hb16, decide_true, Bool.and_true, hlt64, Bool.true_and, hall]
    by_cases hlt : 16 * l2 + b < 16 * l1
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.false_xor, Bool.and_true, Bool.or_false]
    · have hbig : 16 ≤ 16 * l2 + b - 16 * l1 := by omega
      have hm0 : (BitVec.ofNat 64 0xFFFF).getLsbD (16 * l2 + b - 16 * l1) = false := by
        rw [mask16_getLsbD _ (by omega)]; exact decide_eq_false (by omega)
      have hv0 : val.getLsbD (16 * l2 + b - 16 * l1) = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hbig))
      simp only [hlt, decide_false, Bool.not_false, Bool.true_and, hm0, hv0,
          Bool.false_xor, Bool.and_true, Bool.or_false]
  · simp only [hb16, decide_false, Bool.and_false]

/-- Read 16-bit coset metadata entry `coset` from SoA metadata buffer at `metaBase`. -/
def rdMeta16 (s : State) (metaBase coset : Nat) : BitVec 64 :=
  getLane16 (rdW s (metaBase + 8 * (coset / 4))) (coset % 4)

/-- **Exact Overflow-Free Signed Average (`(a & b) + ((a ^ b) >>_a 1) = ⌊(a + b) / 2⌋`):**
Holds unconditionally for ALL `2^128` pairs `(a, b) : BitVec 64 × BitVec 64`! -/
theorem bv64_avg_toInt (a b : BitVec 64) :
    ((a &&& b) + BitVec.sshiftRight (a ^^^ b) 1).toInt = (a.toInt + b.toInt) / 2 := by
  -- Fundamental unsigned identity: `2 * (a & b) + (a ^ b) = a + b`
  have hbit : ∀ (x y : Nat), 2 * (x &&& y) + (x ^^^ y) = x + y := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro y
      by_cases hx0 : x = 0
      · subst hx0; simp only [Nat.zero_and, Nat.mul_zero, Nat.zero_xor, Nat.zero_add]
      · have hdiv := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by decide)) (y / 2)
        have hand : x &&& y = 2 * (x / 2 &&& y / 2) + (x % 2 &&& y % 2) := by
          apply Nat.eq_of_testBit_eq; intro i
          cases i with
          | zero =>
            rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.mul_add_mod]
            rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
            rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
            rw [hx, hy] <;> decide
          | succ j =>
            rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ,
                show (2 * (x / 2 &&& y / 2) + (x % 2 &&& y % 2)).testBit (j + 1) =
                  ((2 * (x / 2 &&& y / 2) + (x % 2 &&& y % 2)) / 2).testBit j from Nat.testBit_succ _ _,
                show (2 * (x / 2 &&& y / 2) + (x % 2 &&& y % 2)) / 2 = x / 2 &&& y / 2 by
                  have : x % 2 &&& y % 2 ≤ 1 := by
                    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
                    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
                    rw [hx, hy] <;> decide
                  omega,
                Nat.testBit_and]
        have hxor : x ^^^ y = 2 * (x / 2 ^^^ y / 2) + (x % 2 ^^^ y % 2) := by
          apply Nat.eq_of_testBit_eq; intro i
          cases i with
          | zero =>
            rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.mul_add_mod]
            rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
            rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
            rw [hx, hy] <;> decide
          | succ j =>
            rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ,
                show (2 * (x / 2 ^^^ y / 2) + (x % 2 ^^^ y % 2)).testBit (j + 1) =
                  ((2 * (x / 2 ^^^ y / 2) + (x % 2 ^^^ y % 2)) / 2).testBit j from Nat.testBit_succ _ _,
                show (2 * (x / 2 ^^^ y / 2) + (x % 2 ^^^ y % 2)) / 2 = x / 2 ^^^ y / 2 by
                  have : x % 2 ^^^ y % 2 ≤ 1 := by
                    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
                    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
                    rw [hx, hy] <;> decide
                  omega,
                Nat.testBit_xor]
        have hrem : 2 * (x % 2 &&& y % 2) + (x % 2 ^^^ y % 2) = x % 2 + y % 2 := by
          rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
          rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
          rw [hx, hy] <;> decide
        have hx := Nat.div_add_mod x 2
        have hy := Nat.div_add_mod y 2
        omega
  have hu : 2 * (a &&& b).toNat + (a ^^^ b).toNat = a.toNat + b.toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_xor]; exact hbit a.toNat b.toNat
  -- Show signed sum `(a & b).toInt + ((a ^ b) >>_a 1).toInt = (a.toInt + b.toInt) / 2`
  have ha := a.isLt; have hb := b.isLt
  have h1 := (a &&& b).isLt; have h2 := (a ^^^ b).isLt
  have hmsb_and : (a &&& b).toNat < 2 ^ 63 ↔ (a.toNat < 2 ^ 63 ∨ b.toNat < 2 ^ 63) := by
    have h63 : ∀ x : BitVec 64, x.toNat < 2 ^ 63 ↔ x.getLsbD 63 = false := fun x => by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have hx := x.isLt
      constructor <;> intro h
      · have : x.toNat / 2 ^ 63 = 0 := by omega
        rw [this]; rfl
      · by_contra hge
        have : x.toNat / 2 ^ 63 = 1 := by omega
        rw [this] at h; cases h
    rw [h63, h63, h63, BitVec.getLsbD_and, Bool.and_eq_false_iff]
  have hmsb_xor : (a ^^^ b).toNat < 2 ^ 63 ↔ (a.toNat < 2 ^ 63 ↔ b.toNat < 2 ^ 63) := by
    have h63 : ∀ x : BitVec 64, x.toNat < 2 ^ 63 ↔ x.getLsbD 63 = false := fun x => by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have hx := x.isLt
      constructor <;> intro h
      · have : x.toNat / 2 ^ 63 = 0 := by omega
        rw [this]; rfl
      · by_contra hge
        have : x.toNat / 2 ^ 63 = 1 := by omega
        rw [this] at h; cases h
    rw [h63, h63, h63, BitVec.getLsbD_xor]
    cases a.getLsbD 63 <;> cases b.getLsbD 63 <;> decide
  have hsum_int : (a &&& b).toInt + (BitVec.sshiftRight (a ^^^ b) 1).toInt = (a.toInt + b.toInt) / 2 := by
    rw [bv64_sshiftRight_toInt, show (2 ^ 1 : Int) = 2 from rfl,
        bv64_toInt_eq (a &&& b), bv64_toInt_eq (a ^^^ b), bv64_toInt_eq a, bv64_toInt_eq b]
    by_cases ha63 : a.toNat < 2 ^ 63 <;> by_cases hb63 : b.toNat < 2 ^ 63
    · have hc1 : (a &&& b).toNat < 2 ^ 63 := hmsb_and.mpr (Or.inl ha63)
      have hc2 : (a ^^^ b).toNat < 2 ^ 63 := hmsb_xor.mpr ⟨fun _ => hb63, fun _ => ha63⟩
      simp only [ha63, hb63, hc1, hc2, ↓reduceIte]; omega
    · have hc1 : (a &&& b).toNat < 2 ^ 63 := hmsb_and.mpr (Or.inl ha63)
      have hc2 : ¬((a ^^^ b).toNat < 2 ^ 63) := fun h => hb63 ((hmsb_xor.mp h).mp ha63)
      simp only [ha63, hb63, hc1, hc2, ↓reduceIte]; push_cast; omega
    · have hc1 : (a &&& b).toNat < 2 ^ 63 := hmsb_and.mpr (Or.inr hb63)
      have hc2 : ¬((a ^^^ b).toNat < 2 ^ 63) := fun h => ha63 ((hmsb_xor.mp h).mpr hb63)
      simp only [ha63, hb63, hc1, hc2, ↓reduceIte]; push_cast; omega
    · have hc1 : ¬((a &&& b).toNat < 2 ^ 63) := fun h => by
        rcases hmsb_and.mp h with h' | h'
        · exact ha63 h'
        · exact hb63 h'
      have hc2 : (a ^^^ b).toNat < 2 ^ 63 := hmsb_xor.mpr ⟨fun h => absurd h ha63, fun h => absurd h hb63⟩
      simp only [ha63, hb63, hc1, hc2, ↓reduceIte]; push_cast; omega
  -- Since `a.toInt, b.toInt ∈ [-2^63, 2^63)`, `(a.toInt + b.toInt) / 2 ∈ [-2^63, 2^63)` so `ADD` never wraps!
  have halo := a.le_toInt; have hahi := a.toInt_lt
  have hblo := b.le_toInt; have hbhi := b.toInt_lt
  rw [BitVec.toInt_add, hsum_int]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem isBabaiSaved_ne_osTemps {r : Reg} (hr : IsBabaiSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧
    r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 := by
  unfold IsBabaiSaved at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> decide

-- =====================================================================
-- Section 2: Relocatable `oneSlotMetaCheckSetCode` (23 Instrs, `≤ 20` Cycles)
-- =====================================================================

/-- Relocatable 23-instruction 1-slot SoA epoch-tag check-and-toggle routine.
Calling convention:
- `a0 (x10) = metaBase` (writable `2^(a - 2)` aligned 64-bit words)
- `a1 (x11) = coset` (`< 2^a`)
- `a2 (x12) = occTag` (`(curEpoch << 1) | 1`, `< 2^16`)
- `ra (x1)  = pcAt ret`
Behavior:
- If `rdMeta16 s metaBase coset == occTag` (HIT): clears lane to `0#64`, returns `a0 = 1#64`.
- Else (MISS): sets lane to `occTag`, returns `a0 = 0#64`.
Touches ONLY the single aligned word `metaBase + 8 * (coset / 4)`, preserves all other cosets
and all `IsBabaiSaved` registers! -/
def oneSlotMetaCheckSetCode : List Instruction :=
  [ .base (.SRLI .x5  .x11 (2 : BitVec 6))           -- 0:  wIdx = coset >>> 2
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 1:  byteOff = 8 * wIdx
  , .base (.ADD  .x13 .x10 .x5)                      -- 2:  wordAddr = metaBase + 8 * wIdx
  , .base (.ANDI .x14 .x11 (3 : BitVec 12))          -- 3:  lane = coset & 3
  , .base (.SLLI .x14 .x14 (4 : BitVec 6))           -- 4:  bSh = 16 * lane
  , .base (.ADDI .x15 .x0  (1 : BitVec 12))          -- 5:  1
  , .base (.SLLI .x15 .x15 (16 : BitVec 6))          -- 6:  2^16
  , .base (.ADDI .x15 .x15 (BitVec.ofInt 12 (-1)))   -- 7:  mask16 = 0xFFFF
  , .base (.LD   .x16 .x13 (0 : BitVec 12))          -- 8:  word = *wordAddr
  , .base (.SRL  .x6  .x16 .x14)                     -- 9:  word >>> bSh
  , .base (.AND  .x6  .x6  .x15)                     -- 10: oldTag = (word >>> bSh) & 0xFFFF
  , .base (.SLL  .x7  .x15 .x14)                     -- 11: laneMask = 0xFFFF <<< bSh
  , .base (.XORI .x7  .x7  (BitVec.ofInt 12 (-1)))   -- 12: ~laneMask
  , .base (.AND  .x16 .x16 .x7)                      -- 13: clearedWord = word & ~laneMask
  , .base (.BEQ  .x6  .x12 (relBranchOff 14 20))     -- 14: if oldTag == occTag goto hit (20)
  -- Miss [15..19]: store occTag into lane, return 0
  , .base (.SLL  .x5  .x12 .x14)                     -- 15: occTag <<< bSh
  , .base (.OR   .x16 .x16 .x5)                      -- 16: newWord = clearedWord | (occTag <<< bSh)
  , .base (.SD   .x13 .x16 (0 : BitVec 12))          -- 17: *wordAddr = newWord
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))          -- 18: a0 = 0 (miss)
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 19: ret
  -- Hit [20..22]: store clearedWord (lane = 0), return 1
  , .base (.SD   .x13 .x16 (0 : BitVec 12))          -- 20: *wordAddr = clearedWord
  , .base (.ADDI .x10 .x0  (1 : BitVec 12))          -- 21: a0 = 1 (hit)
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 22: ret
  ]

theorem oneSlotMetaCheckSetCode_length : oneSlotMetaCheckSetCode.length = 23 := rfl

theorem oneSlotMetaCheckSetCode_encodable : oneSlotMetaCheckSetCode.all isEncodable = true := by
  simp only [oneSlotMetaCheckSetCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even]
  rfl

/-- Helper: prefix `[0..13]` of `oneSlotMetaCheckSetCode` (14 steps, zero memory writes). -/
private theorem oneSlotMeta_prefix {regions : MemoryRegions} {image : Image}
    {base metaBase nWords coset : Nat} {s : State}
    (hslice : SliceAt image base oneSlotMetaCheckSetCode)
    (hBuf : BufOk regions image metaBase nWords true)
    (hc : coset / 4 < nWords) (hc64 : coset < 2 ^ 63)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 metaBase)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 coset) :
    let w := rdW s (metaBase + 8 * (coset / 4))
    ∃ s' : State, GuardedRuns regions image s s' 14 14 ∧
      s'.pc = pcAt (base + 14) ∧ s'.mem = s.mem ∧
      s'.getReg .x13 = BitVec.ofNat 64 (metaBase + 8 * (coset / 4)) ∧
      s'.getReg .x14 = BitVec.ofNat 64 (16 * (coset % 4)) ∧
      s'.getReg .x6 = getLane16 w (coset % 4) ∧
      s'.getReg .x16 = w &&& (BitVec.ofNat 64 0xFFFF <<< (16 * (coset % 4)) ^^^ BitVec.ofInt 64 (-1)) ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 →
        s'.getReg r = s.getReg r) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx13_3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx14_4, hr4⟩ :=
    step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx14_5, hr5⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx15_6, hr6⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx15_7, hr7⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx15_8, hr8⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc7) hpc7 (by decide)
  have r18 := ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8
  have hm8s : s8.mem = s.mem :=
    hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
  have hoth8 : ∀ r, r ≠ .x5 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 → s8.getReg r = s.getReg r := fun r hr =>
    (hr8 r hr.2.2.2).trans ((hr7 r hr.2.2.2).trans ((hr6 r hr.2.2.2).trans
      ((hr5 r hr.2.2.1).trans ((hr4 r hr.2.2.1).trans ((hr3 r hr.2.1).trans
        ((hr2 r hr.1).trans (hr1 r hr.1)))))))
  have hx5_1eq : s1.getReg .x5 = BitVec.ofNat 64 (coset / 4) := by
    rw [hx5_1, hx11]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        show (2 : BitVec 6).toNat = 2 from rfl, Nat.shiftRight_eq_div_pow]
  have hx13_8 : s8.getReg .x13 = BitVec.ofNat 64 (metaBase + 8 * (coset / 4)) := by
    rw [hr8 .x13 (by decide), hr7 .x13 (by decide), hr6 .x13 (by decide), hr5 .x13 (by decide),
        hr4 .x13 (by decide), hx13_3, hr2 .x10 (by decide), hr1 .x10 (by decide), hx10,
        hx5_2, hx5_1eq, slli3_eq_mul8 (by omega), bv64_add]
  have hx14_8 : s8.getReg .x14 = BitVec.ofNat 64 (16 * (coset % 4)) := by
    have h4 : s4.getReg .x14 = BitVec.ofNat 64 (coset % 4) := by
      rw [hx14_4, hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11 (by decide), hx11,
          show signExtend12 (3 : BitVec 12) = BitVec.ofNat 64 3 by decide]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, bv64_toNat_eq (by omega), bv64_toNat_eq (by decide),
          bv64_toNat_eq (by omega), show (3 : Nat) = 2 ^ 2 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod]
    rw [hr8 .x14 (by decide), hr7 .x14 (by decide), hr6 .x14 (by decide), hx14_5, h4]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        show (4 : BitVec 6).toNat = 4 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have hx15_8eq : s8.getReg .x15 = BitVec.ofNat 64 0xFFFF := by
    rw [hx15_8, hx15_7, hx15_6, sext12_one]; decide
  have haddr : s8.getReg .x13 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (metaBase + 8 * (coset / 4)) := by
    rw [sext12_zero, BitVec.add_zero, hx13_8]
  obtain ⟨s9, r9, hpc9, hm9, hx16_9, hr9⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc8)
      hpc8 hBuf.toRead hc haddr (by decide)
  have hx16_9eq : s9.getReg .x16 = rdW s (metaBase + 8 * (coset / 4)) := by
    rw [hx16_9]; unfold rdW MachineState.getMem; rw [hm8s]
  obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ :=
    step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ :=
    step_and_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx7_12, hr12⟩ :=
    step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc11) hpc11 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx7_13, hr13⟩ :=
    step_xori_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc12) hpc12 (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx16_14, hr14⟩ :=
    step_and_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc13) hpc13 (by decide)
  have r914 := ((((r9.thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14
  have hoth914 : ∀ r, r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x16 → s14.getReg r = s8.getReg r := fun r hr =>
    (hr14 r hr.2.2).trans ((hr13 r hr.2.1).trans ((hr12 r hr.2.1).trans
      ((hr11 r hr.1).trans ((hr10 r hr.1).trans (hr9 r hr.2.2)))))
  have hbsh_mod : (BitVec.ofNat 64 (16 * (coset % 4))).toNat % 64 = 16 * (coset % 4) := by
    rw [bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨s14, r18.thenDo r914, hpc14,
    hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8s))))),
    (hoth914 .x13 (by decide)).trans hx13_8, (hoth914 .x14 (by decide)).trans hx14_8, ?_, ?_,
    fun r hr => (hoth914 r ⟨hr.2.1, hr.2.2.1, hr.2.2.2.2.2.2⟩).trans
      (hoth8 r ⟨hr.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1⟩)⟩
  · unfold getLane16
    rw [hr14 .x6 (by decide), hr13 .x6 (by decide), hr12 .x6 (by decide), hx6_11, hx6_10,
        hx16_9eq, hr9 .x14 (by decide), hx14_8, hbsh_mod,
        hr10 .x15 (by decide), hr9 .x15 (by decide), hx15_8eq]
  · rw [hx16_14, hr13 .x16 (by decide), hr12 .x16 (by decide), hr11 .x16 (by decide),
        hr10 .x16 (by decide), hx16_9eq, hx7_13, sext12_neg1, hx7_12,
        hr11 .x15 (by decide), hr10 .x15 (by decide), hr9 .x15 (by decide), hx15_8eq,
        hr11 .x14 (by decide), hr10 .x14 (by decide), hr9 .x14 (by decide), hx14_8, hbsh_mod]

/-- **Exact Specification of `oneSlotMetaCheckSetCode`:**
Runs in `≤ 20` cycles, writes ONLY the single aligned word `metaBase + 8 * (coset / 4)`,
preserves all sibling coset lanes (`c ≠ coset`) verbatim, preserves `IsBabaiSaved`, and:
- if `rdMeta16 s metaBase coset == occTag`: returns `a0 = 1#64` and clears `rdMeta16 sf metaBase coset = 0#64`;
- else: returns `a0 = 0#64` and sets `rdMeta16 sf metaBase coset = occTag`! -/
theorem oneSlotMetaCheckSet_spec {regions : MemoryRegions} {image : Image}
    {base metaBase nWords coset ret : Nat} {occTag : BitVec 64} {s : State}
    (hslice : SliceAt image base oneSlotMetaCheckSetCode)
    (hBuf : BufOk regions image metaBase nWords true)
    (hc : coset / 4 < nWords) (hc64 : coset < 2 ^ 63)
    (htag : occTag.toNat < 2 ^ 16) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 metaBase)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 coset)
    (hx12 : s.getReg .x12 = occTag) :
    ∃ sf : State, GuardedRunsLe regions image s sf 20 20 ∧
      sf.pc = pcAt ret ∧
      MemOnlyIn s sf (metaBase + 8 * (coset / 4)) (metaBase + 8 * (coset / 4) + 8) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      (∀ c', c' < 4 * nWords → c' ≠ coset → rdMeta16 sf metaBase c' = rdMeta16 s metaBase c') ∧
      (if rdMeta16 s metaBase coset = occTag then
          sf.getReg .x10 = 1#64 ∧ rdMeta16 sf metaBase coset = 0#64
       else
          sf.getReg .x10 = 0#64 ∧ rdMeta16 sf metaBase coset = occTag) := by
  have hlt64 := hBuf.lt_pow64
  obtain ⟨s14, r14, hpc14, hm14, hx13_14, hx14_14, hx6_14, hx16_14, hoth14⟩ :=
    oneSlotMeta_prefix hslice hBuf hc hc64 hpc hx10 hx11
  have hx12_14 : s14.getReg .x12 = occTag := (hoth14 .x12 (by decide)).trans hx12
  have hra_14 : s14.getReg .x1 = pcAt ret := (hoth14 .x1 (by decide)).trans hra
  have haddr : s14.getReg .x13 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (metaBase + 8 * (coset / 4)) := by
    rw [sext12_zero, BitVec.add_zero, hx13_14]
  by_cases hhit : rdMeta16 s metaBase coset = occTag
  · have hcond : s14.getReg .x6 = s14.getReg .x12 := by rw [hx6_14, hx12_14]; exact hhit
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc14)
        hpc14 hcond (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨t2, rt2, hpct2, hrd2, hoth2, hrt2⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpct1)
        hpct1 hBuf hc (by rw [hrt1 .x13]; exact haddr)
    obtain ⟨t3, rt3, hpct3, hmt3, hx10_3, hrt3⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpct2) hpct2 (by decide)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpct3) hpct3
        ((hrt3 .x1 (by decide)).trans ((hrt2 .x1).trans ((hrt1 .x1).trans hra_14))) hret
    have hwf : ∀ a, a < 2 ^ 64 → a ≠ metaBase + 8 * (coset / 4) → rdW sf a = rdW s a := fun a ha hne => by
      have h1 : rdW sf a = rdW t2 a := by unfold rdW MachineState.getMem; rw [hmf, hmt3]
      rw [h1, hoth2 a ha hne]; unfold rdW MachineState.getMem; rw [hmt1, hm14]
    have hweq : rdW sf (metaBase + 8 * (coset / 4)) =
        setLane16 (rdW s (metaBase + 8 * (coset / 4))) 0#64 (coset % 4) := by
      have h1 : rdW sf (metaBase + 8 * (coset / 4)) = rdW t2 (metaBase + 8 * (coset / 4)) := by
        unfold rdW MachineState.getMem; rw [hmf, hmt3]
      rw [h1, hrd2, hrt1 .x16, hx16_14]
      unfold setLane16
      rw [BitVec.zero_shiftLeft, BitVec.or_zero]
    refine ⟨sf, (GuardedRunsLe.of_exact (r14.thenDo (((rt1.thenDo rt2).thenDo rt3).thenDo rf))).mono
        (by decide) (by decide),
      hpcf, fun a ha hdisj => hwf a ha (by omega), fun r hr => ?_, fun c' hc' hne => ?_, ?_⟩
    · have hne := isBabaiSaved_ne_osTemps hr
      exact (hrf r).trans ((hrt3 r hne.2.2.2.1).trans ((hrt2 r).trans ((hrt1 r).trans
        (hoth14 r ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1,
          hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2⟩))))
    · unfold rdMeta16
      by_cases hdiv : c' / 4 = coset / 4
      · rw [hdiv, hweq]
        exact getLane16_setLane16_ne (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega) (by decide)
      · rw [hwf (metaBase + 8 * (c' / 4)) (by omega) (by omega)]
    · simp only [hhit, ↓reduceIte]
      refine ⟨by rw [hrf .x10, hx10_3, sext12_one], ?_⟩
      unfold rdMeta16; rw [hweq]
      exact getLane16_setLane16_eq (Nat.mod_lt _ (by decide)) (by decide)
  · have hcond : s14.getReg .x6 ≠ s14.getReg .x12 := by rw [hx6_14, hx12_14]; exact hhit
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc14) hpc14 hcond
    obtain ⟨t2, rt2, hpct2, hmt2, hx5_2, hrt2⟩ :=
      step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx16_3, hrt3⟩ :=
      step_or_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct2) hpct2 (by decide)
    obtain ⟨t4, rt4, hpct4, hrd4, hoth4, hrt4⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct3)
        hpct3 hBuf hc (by rw [hrt3 .x13 (by decide), hrt2 .x13 (by decide), hrt1 .x13]; exact haddr)
    obtain ⟨t5, rt5, hpct5, hmt5, hx10_5, hrt5⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpct4) hpct4 (by decide)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpct5) hpct5
        ((hrt5 .x1 (by decide)).trans ((hrt4 .x1).trans ((hrt3 .x1 (by decide)).trans
          ((hrt2 .x1 (by decide)).trans ((hrt1 .x1).trans hra_14))))) hret
    have hwf : ∀ a, a < 2 ^ 64 → a ≠ metaBase + 8 * (coset / 4) → rdW sf a = rdW s a := fun a ha hne => by
      have h1 : rdW sf a = rdW t4 a := by unfold rdW MachineState.getMem; rw [hmf, hmt5]
      rw [h1, hoth4 a ha hne]; unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1, hm14]
    have hweq : rdW sf (metaBase + 8 * (coset / 4)) =
        setLane16 (rdW s (metaBase + 8 * (coset / 4))) occTag (coset % 4) := by
      have h1 : rdW sf (metaBase + 8 * (coset / 4)) = rdW t4 (metaBase + 8 * (coset / 4)) := by
        unfold rdW MachineState.getMem; rw [hmf, hmt5]
      have hsh : (BitVec.ofNat 64 (16 * (coset % 4))).toNat % 64 = 16 * (coset % 4) := by
        rw [bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1, hrd4, hx16_3, hrt2 .x16 (by decide), hrt1 .x16, hx16_14,
          hx5_2, hrt1 .x12, hx12_14, hrt1 .x14, hx14_14, hsh]
      rfl
    refine ⟨sf, (GuardedRunsLe.of_exact (r14.thenDo (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rf))).mono
        (by decide) (by decide),
      hpcf, fun a ha hdisj => hwf a ha (by omega), fun r hr => ?_, fun c' hc' hne => ?_, ?_⟩
    · have hne := isBabaiSaved_ne_osTemps hr
      exact (hrf r).trans ((hrt5 r hne.2.2.2.1).trans ((hrt4 r).trans ((hrt3 r hne.2.2.2.2.2.2.2.2.2).trans
        ((hrt2 r hne.1).trans ((hrt1 r).trans (hoth14 r ⟨hne.1, hne.2.1, hne.2.2.1,
          hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2⟩))))))
    · unfold rdMeta16
      by_cases hdiv : c' / 4 = coset / 4
      · rw [hdiv, hweq]
        exact getLane16_setLane16_ne (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega) htag
      · rw [hwf (metaBase + 8 * (c' / 4)) (by omega) (by omega)]
    · simp only [hhit, ↓reduceIte]
      refine ⟨by rw [hrf .x10, hx10_5, sext12_zero], ?_⟩
      unfold rdMeta16; rw [hweq]
      exact getLane16_setLane16_eq (Nat.mod_lt _ (by decide)) htag

-- =====================================================================
-- Section 3: Relocatable Overflow-Free `vecAvgCode` (15 Instrs, `≤ 11 * d + 4` Cycles)
-- =====================================================================

/-- Relocatable 15-instruction overflow-free signed average `dst[j] := ⌊(a[j] + b[j]) / 2⌋`.
Works disjoint OR in-place (`dst = a` or `dst = b`)!
Calling convention: `a0 = aPtr`, `a1 = bPtr`, `a2 = dstPtr`, `a3 = d`, `ra = pcAt ret`. -/
def vecAvgCode : List Instruction :=
  [ .base (.SLLI .x14 .x13 (3 : BitVec 6))           -- 0:  8 * d
  , .base (.ADD  .x14 .x10 .x14)                     -- 1:  aEnd = aPtr + 8 * d
  , .base (.BEQ  .x10 .x14 (relBranchOff 2 14))      -- 2:  if a == aEnd goto ret (14)
  , .base (.LD   .x5  .x10 (0 : BitVec 12))          -- 3:  x = *a
  , .base (.LD   .x6  .x11 (0 : BitVec 12))          -- 4:  y = *b
  , .base (.AND  .x7  .x5  .x6)                      -- 5:  x & y
  , .base (.XOR  .x5  .x5  .x6)                      -- 6:  x ^ y
  , .base (.SRAI .x5  .x5  (1 : BitVec 6))           -- 7:  (x ^ y) >>_a 1
  , .base (.ADD  .x5  .x7  .x5)                      -- 8:  avg = (x & y) + ((x ^ y) >>_a 1)
  , .base (.SD   .x12 .x5  (0 : BitVec 12))          -- 9:  *dst = avg
  , .base (.ADDI .x10 .x10 (8 : BitVec 12))          -- 10: a += 8
  , .base (.ADDI .x11 .x11 (8 : BitVec 12))          -- 11: b += 8
  , .base (.ADDI .x12 .x12 (8 : BitVec 12))          -- 12: dst += 8
  , .base (.BNE  .x10 .x14 (relBranchOff 13 3))      -- 13: if a != aEnd goto 3
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 14: ret
  ]

theorem vecAvgCode_length : vecAvgCode.length = 15 := rfl

theorem vecAvgCode_encodable : vecAvgCode.all isEncodable = true := by
  simp only [vecAvgCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even]
  rfl

/-- **Exact Specification of `vecAvgCode`:**
Runs in `≤ 11 * d + 4` cycles, modifies ONLY `[dstPtr, dstPtr + 8 * d)`, preserves `IsBabaiSaved`,
and computes `readIntVec sf dstPtr d j = (readIntVec s aPtr d j + readIntVec s bPtr d j) / 2`
unconditionally for ALL `int64` inputs (ZERO overflow)! -/
theorem vecAvg_spec {regions : MemoryRegions} {image : Image}
    {base aPtr bPtr dstPtr d ret : Nat} {s : State}
    (hslice : SliceAt image base vecAvgCode)
    (hA : BufOk regions image aPtr d false)
    (hB : BufOk regions image bPtr d false)
    (hDst : BufOk regions image dstPtr d true)
    (haEnd : aPtr + 8 * d < 2 ^ 64)
    (hOvA : dstPtr = aPtr ∨ dstPtr + 8 * d ≤ aPtr ∨ aPtr + 8 * d ≤ dstPtr)
    (hOvB : dstPtr = bPtr ∨ dstPtr + 8 * d ≤ bPtr ∨ bPtr + 8 * d ≤ dstPtr)
    (hd : d < 2 ^ 61) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 aPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 bPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 dstPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 d) :
    ∃ sf : State, GuardedRunsLe regions image s sf (11 * d + 4) (11 * d + 4) ∧
      sf.pc = pcAt ret ∧
      MemOnlyIn s sf dstPtr (dstPtr + 8 * d) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      readIntVec sf dstPtr d = fun j => (readIntVec s aPtr d j + readIntVec s bPtr d j) / 2 := by
  have hA64 := hA.lt_pow64; have hB64 := hB.lt_pow64; have hDst64 := hDst.lt_pow64
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx14_1, hr1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx14_2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  have hx14_2eq : s2.getReg .x14 = BitVec.ofNat 64 (aPtr + 8 * d) := by
    rw [hx14_2, hr1 .x10 (by decide), hx10, hx14_1, hx13, slli3_eq_mul8 hd, bv64_add]
  have hx10_2 : s2.getReg .x10 = BitVec.ofNat 64 (aPtr + 8 * 0) := by
    rw [Nat.mul_zero, Nat.add_zero]
    exact (hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)
  have hx11_2 : s2.getReg .x11 = BitVec.ofNat 64 (bPtr + 8 * 0) := by
    rw [Nat.mul_zero, Nat.add_zero]
    exact (hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11)
  have hx12_2 : s2.getReg .x12 = BitVec.ofNat 64 (dstPtr + 8 * 0) := by
    rw [Nat.mul_zero, Nat.add_zero]
    exact (hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12)
  have hm2s : s2.mem = s.mem := hm2.trans hm1
  have hsav2 : ∀ r, IsBabaiSaved r → s2.getReg r = s.getReg r := fun r hr =>
    (hr2 r (isBabaiSaved_ne_osTemps hr).2.2.2.2.2.2.2.1).trans
      (hr1 r (isBabaiSaved_ne_osTemps hr).2.2.2.2.2.2.2.1)
  by_cases hd0 : d = 0
  · subst hd0
    have heq : s2.getReg .x10 = s2.getReg .x14 := by rw [hx10_2, hx14_2eq]
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2)
        hpc2 heq (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc3) hpc3
        ((hr3 .x1).trans ((hsav2 .x1 (by decide)).trans hra)) hret
    refine ⟨sf, (GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3).thenDo rf)).mono (by decide) (by decide),
      hpcf, MemOnlyIn.of_mem_eq (hmf.trans (hm3.trans hm2s)) _ _,
      fun r hr => (hrf r).trans ((hr3 r).trans (hsav2 r hr)),
      funext fun j => absurd j.isLt (Nat.not_lt_zero _)⟩
  · have hne : s2.getReg .x10 ≠ s2.getReg .x14 := by
      rw [hx10_2, hx14_2eq]; intro he; have := congrArg BitVec.toNat he
      rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; omega
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 hne
    let Inv : Nat → State → Prop := fun i st =>
      st.pc = (if i < d then pcAt (base + 3) else pcAt (base + 14)) ∧
      MemOnlyIn s st dstPtr (dstPtr + 8 * i) ∧
      (∀ j, j < i → (rdW st (dstPtr + 8 * j)).toInt =
        ((rdW s (aPtr + 8 * j)).toInt + (rdW s (bPtr + 8 * j)).toInt) / 2) ∧
      st.getReg .x10 = BitVec.ofNat 64 (aPtr + 8 * i) ∧
      st.getReg .x11 = BitVec.ofNat 64 (bPtr + 8 * i) ∧
      st.getReg .x12 = BitVec.ofNat 64 (dstPtr + 8 * i) ∧
      st.getReg .x14 = BitVec.ofNat 64 (aPtr + 8 * d) ∧
      (∀ r, IsBabaiSaved r → st.getReg r = s.getReg r)
    obtain ⟨sm, rm, _, hInvm⟩ :=
      GuardedRunsLe.loop_up (regions := regions) (image := image) (Inv := Inv)
        (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
        (stStep := 11) (cyStep := 11) d (fun i st hi hI => by
          rcases hI with ⟨hpci, hmoi, hdone, hx10i, hx11i, hx12i, hx14i, hsavi⟩
          have hpc3i : st.pc = pcAt (base + 3) := by simpa only [hi, ↓reduceIte] using hpci
          have haAddr : st.getReg .x10 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (aPtr + 8 * i) := by
            rw [sext12_zero, BitVec.add_zero, hx10i]
          obtain ⟨t1, rt1, hpct1, hmt1, hx5_1, hrt1⟩ :=
            step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3i)
              hpc3i hA hi haAddr (by decide)
          have hbAddr : t1.getReg .x11 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (bPtr + 8 * i) := by
            rw [sext12_zero, BitVec.add_zero, hrt1 .x11 (by decide), hx11i]
          obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ :=
            step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct1)
              hpct1 hB hi hbAddr (by decide)
          have ha_orig : rdW st (aPtr + 8 * i) = rdW s (aPtr + 8 * i) := by
            refine hmoi (aPtr + 8 * i) (by omega) ?_
            rcases hOvA with rfl | h | h <;> omega
          have hb_orig : rdW t1 (bPtr + 8 * i) = rdW s (bPtr + 8 * i) := by
            have : rdW t1 (bPtr + 8 * i) = rdW st (bPtr + 8 * i) := by unfold rdW MachineState.getMem; rw [hmt1]
            rw [this]; refine hmoi (bPtr + 8 * i) (by omega) ?_
            rcases hOvB with rfl | h | h <;> omega
          obtain ⟨t3, rt3, hpct3, hmt3, hx7_3, hrt3⟩ :=
            step_and_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct2) hpct2 (by decide)
          obtain ⟨t4, rt4, hpct4, hmt4, hx5_4, hrt4⟩ :=
            step_xor_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct3) hpct3 (by decide)
          obtain ⟨t5, rt5, hpct5, hmt5, hx5_5, hrt5⟩ :=
            step_srai_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct4) hpct4 (by decide)
          obtain ⟨t6, rt6, hpct6, hmt6, hx5_6, hrt6⟩ :=
            step_add_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct5) hpct5 (by decide)
          have hx5_avg : (t6.getReg .x5).toInt =
              ((rdW s (aPtr + 8 * i)).toInt + (rdW s (bPtr + 8 * i)).toInt) / 2 := by
            have h5_2 : t2.getReg .x5 = rdW s (aPtr + 8 * i) := by
              rw [hrt2 .x5 (by decide), hx5_1, ha_orig]
            have h6_2 : t2.getReg .x6 = rdW s (bPtr + 8 * i) := by rw [hx6_2, hb_orig]
            rw [hx5_6, hrt5 .x7 (by decide), hrt4 .x7 (by decide), hx7_3, h5_2, h6_2,
                hx5_5, hx5_4, hrt3 .x5 (by decide), h5_2, hrt3 .x6 (by decide), h6_2,
                show (1 : BitVec 6).toNat = 1 from rfl]
            exact bv64_avg_toInt _ _
          have hoth6 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 → t6.getReg r = st.getReg r := fun r hr =>
            (hrt6 r hr.1).trans ((hrt5 r hr.1).trans ((hrt4 r hr.1).trans
              ((hrt3 r hr.2.2).trans ((hrt2 r hr.2.1).trans (hrt1 r hr.1)))))
          have hdstAddr : t6.getReg .x12 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dstPtr + 8 * i) := by
            rw [sext12_zero, BitVec.add_zero, hoth6 .x12 (by decide), hx12i]
          obtain ⟨t7, rt7, hpct7, hrd7, hoth7, hrt7⟩ :=
            step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct6)
              hpct6 hDst hi hdstAddr
          obtain ⟨t8, rt8, hpct8, hmt8, hx10_8, hrt8⟩ :=
            step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct7) hpct7 (by decide)
              ((hrt7 .x10).trans ((hoth6 .x10 (by decide)).trans hx10i)) (by decide)
          obtain ⟨t9, rt9, hpct9, hmt9, hx11_9, hrt9⟩ :=
            step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct8) hpct8 (by decide)
              ((hrt8 .x11 (by decide)).trans ((hrt7 .x11).trans ((hoth6 .x11 (by decide)).trans hx11i))) (by decide)
          obtain ⟨t10, rt10, hpct10, hmt10, hx12_10, hrt10⟩ :=
            step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct9) hpct9 (by decide)
              ((hrt9 .x12 (by decide)).trans ((hrt8 .x12 (by decide)).trans
                ((hrt7 .x12).trans ((hoth6 .x12 (by decide)).trans hx12i)))) (by decide)
          have r110 := ((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10
          have hx10_10 : t10.getReg .x10 = BitVec.ofNat 64 (aPtr + 8 * (i + 1)) := by
            rw [hrt10 .x10 (by decide), hrt9 .x10 (by decide), hx10_8, show aPtr + 8 * i + 8 = aPtr + 8 * (i + 1) by omega]
          have hx11_10 : t10.getReg .x11 = BitVec.ofNat 64 (bPtr + 8 * (i + 1)) := by
            rw [hrt10 .x11 (by decide), hx11_9, show bPtr + 8 * i + 8 = bPtr + 8 * (i + 1) by omega]
          have hx12_10eq : t10.getReg .x12 = BitVec.ofNat 64 (dstPtr + 8 * (i + 1)) := by
            rw [hx12_10, show dstPtr + 8 * i + 8 = dstPtr + 8 * (i + 1) by omega]
          have hx14_10 : t10.getReg .x14 = BitVec.ofNat 64 (aPtr + 8 * d) :=
            (hrt10 .x14 (by decide)).trans ((hrt9 .x14 (by decide)).trans ((hrt8 .x14 (by decide)).trans
              ((hrt7 .x14).trans ((hoth6 .x14 (by decide)).trans hx14i))))
          have hm6st : t6.mem = st.mem :=
            hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))
          have hmo10 : MemOnlyIn s t10 dstPtr (dstPtr + 8 * (i + 1)) := by
            intro a ha hdisj
            have h1 : rdW t10 a = rdW t7 a := by unfold rdW MachineState.getMem; rw [hmt10, hmt9, hmt8]
            rw [h1, hoth7 a ha (by omega)]
            have h2 : rdW t6 a = rdW st a := by unfold rdW MachineState.getMem; rw [hm6st]
            rw [h2]; exact hmoi a ha (by omega)
          have hdone10 : ∀ j, j < i + 1 → (rdW t10 (dstPtr + 8 * j)).toInt =
              ((rdW s (aPtr + 8 * j)).toInt + (rdW s (bPtr + 8 * j)).toInt) / 2 := by
            intro j hj
            have h1 : rdW t10 (dstPtr + 8 * j) = rdW t7 (dstPtr + 8 * j) := by
              unfold rdW MachineState.getMem; rw [hmt10, hmt9, hmt8]
            rw [h1]
            by_cases hje : j = i
            · subst hje; rw [hrd7, hx5_avg]
            · rw [hoth7 (dstPtr + 8 * j) (by omega) (by omega)]
              have h2 : rdW t6 (dstPtr + 8 * j) = rdW st (dstPtr + 8 * j) := by
                unfold rdW MachineState.getMem; rw [hm6st]
              rw [h2]; exact hdone j (by omega)
          have hsav10 : ∀ r, IsBabaiSaved r → t10.getReg r = s.getReg r := fun r hr => by
            have hne := isBabaiSaved_ne_osTemps hr
            exact (hrt10 r hne.2.2.2.2.2.1).trans ((hrt9 r hne.2.2.2.2.1).trans ((hrt8 r hne.2.2.2.1).trans
              ((hrt7 r).trans ((hoth6 r ⟨hne.1, hne.2.1, hne.2.2.1⟩).trans (hsavi r hr)))))
          by_cases hnext : i + 1 < d
          · have hne' : t10.getReg .x10 ≠ t10.getReg .x14 := by
              rw [hx10_10, hx14_10]; intro he; have := congrArg BitVec.toNat he
              rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; omega
            obtain ⟨t11, rt11, hpct11, hmt11, hrt11⟩ :=
              step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct10)
                hpct10 hne' (pcAt_br base (by omega) (by decide) (by decide))
            refine ⟨t11, GuardedRunsLe.of_exact (r110.thenDo rt11), trivial,
              by simp only [hnext, ↓reduceIte]; exact hpct11,
              hmo10.trans (MemOnlyIn.of_mem_eq hmt11 _ _),
              fun j hj => by
                have : rdW t11 (dstPtr + 8 * j) = rdW t10 (dstPtr + 8 * j) := by
                  unfold rdW MachineState.getMem; rw [hmt11]
                rw [this]; exact hdone10 j hj,
              (hrt11 .x10).trans hx10_10, (hrt11 .x11).trans hx11_10,
              (hrt11 .x12).trans hx12_10eq, (hrt11 .x14).trans hx14_10,
              fun r hr => (hrt11 r).trans (hsav10 r hr)⟩
          · have heq' : t10.getReg .x10 = t10.getReg .x14 := by
              rw [hx10_10, hx14_10, show i + 1 = d by omega]
            obtain ⟨t11, rt11, hpct11, hmt11, hrt11⟩ :=
              step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct10) hpct10 heq'
            refine ⟨t11, GuardedRunsLe.of_exact (r110.thenDo rt11), trivial,
              by simp only [hnext, ↓reduceIte]; exact hpct11,
              hmo10.trans (MemOnlyIn.of_mem_eq hmt11 _ _),
              fun j hj => by
                have : rdW t11 (dstPtr + 8 * j) = rdW t10 (dstPtr + 8 * j) := by
                  unfold rdW MachineState.getMem; rw [hmt11]
                rw [this]; exact hdone10 j hj,
              (hrt11 .x10).trans hx10_10, (hrt11 .x11).trans hx11_10,
              (hrt11 .x12).trans hx12_10eq, (hrt11 .x14).trans hx14_10,
              fun r hr => (hrt11 r).trans (hsav10 r hr)⟩)
        ⟨by simp only [show 0 < d by omega, ↓reduceIte]; exact hpc3,
         MemOnlyIn.of_mem_eq (hm3.trans hm2s) _ _, fun _ hj => absurd hj (Nat.not_lt_zero _),
         (hr3 .x10).trans hx10_2, (hr3 .x11).trans hx11_2, (hr3 .x12).trans hx12_2,
         (hr3 .x14).trans hx14_2eq, fun r hr => (hr3 r).trans (hsav2 r hr)⟩
    rcases hInvm with ⟨hpcm, hmom, hdonem, _, _, _, _, hsavm⟩
    have hpc14 : sm.pc = pcAt (base + 14) := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpcm
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc14) hpc14
        ((hsavm .x1 (by decide)).trans hra) hret
    refine ⟨sf, (((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo rm).thenDo
        (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
      hpcf, hmom.trans (MemOnlyIn.of_mem_eq hmf _ _),
      fun r hr => (hrf r).trans (hsavm r hr), ?_⟩
    funext j; unfold readIntVec
    have : rdW sf (dstPtr + 8 * j.val) = rdW sm (dstPtr + 8 * j.val) := by
      unfold rdW MachineState.getMem; rw [hmf]
    rw [this]; exact hdonem j.val j.isLt

-- =====================================================================
-- Section 4: Abstract 1-Slot Table Memory Invariant (`OneSlotMemValid`)
-- =====================================================================

/-- Byte address of coset `c`'s `slotWords`-word Babai slot inside `dataBase`. -/
abbrev oneSlotDataAddr (dataBase slotWords c : Nat) : Nat :=
  dataBase + 8 * (c * slotWords)

/-- Memory invariant for an epoch-tagged 1-slot SoA buffer at `(metaBase, dataBase)`:
for every coset `c < 2^a`, `table c = some w` iff its 16-bit metadata lane equals `occTag16 epoch`
and its `dataBase` slot holds the valid Babai encoding of `w >> shift`! -/
def OneSlotMemValid {d : Nat} (s : State) (metaBase dataBase a slotWords shift epoch : Nat)
    (st : Babai2MParams d) (table : Nat → Option (Fin d → Int)) : Prop :=
  wordsPerVec st.B ≤ slotWords ∧
  ∀ c, c < 2 ^ a →
    match table c with
    | none => rdMeta16 s metaBase c ≠ occTag16 epoch
    | some w =>
      rdMeta16 s metaBase c = occTag16 epoch ∧
      (∀ j : Fin d, (2 ^ shift : Int) ∣ w j) ∧
      Tier1Safe st (fun j => w j / (2 ^ shift : Int)) ∧
      ∃ p : st.PackedVec,
        st.encode (fun j => w j / (2 ^ shift : Int)) = some p ∧
        PackedMemEq s (oneSlotDataAddr dataBase slotWords c) st.B p

/-- Automatic empty-table initialization on ANY fresh epoch (`epoch ≥ 1` never seen in `metaBase`):
if every stored 16-bit lane in `metaBase` has tag `< occTag16 epoch` (e.g., all zeros initially or
epochs `1..epoch-1`), then `OneSlotMemValid` holds immediately for `fun _ => none` with ZERO `memset`! -/
theorem oneSlotMemValid_fresh_epoch {d : Nat} {s : State}
    {metaBase dataBase a slotWords shift epoch : Nat} {st : Babai2MParams d}
    (hW : wordsPerVec st.B ≤ slotWords)
    (hfresh : ∀ c, c < 2 ^ a → rdMeta16 s metaBase c ≠ occTag16 epoch) :
    OneSlotMemValid s metaBase dataBase a slotWords shift epoch st (fun _ => none) :=
  ⟨hW, fun c hc => hfresh c hc⟩

end Submission.Tower
