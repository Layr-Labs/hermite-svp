import Submission.Tower.RodataLoadCode
import Submission.Tower.FlagTableCode
import Submission.Tower.Step3VecNormCode
import Submission.Babai.Init

/-!
# Relocatable Trial Initializers: Babai All-Levels & Multi-Cycle Flag Tables (`TrialInitCode`)

100% relocatable RV64IM trial-setup routines (ZERO hardcoded PCs, ZERO `sorry`, ZERO `by simp`,
preserves ALL `IsCalleeSaved` registers + `x1`), invoking compiled `babaiInitCode` (`Babai/Init.lean`)
and `flagSampleTableCode` (`FlagTableCode.lean`) verbatim:

1. **`initBabaiAllCode`** (`74` instrs): loops `l = 1..L_f` (`11` Light / `13` Heavy), computes
   exact `csSq_l = max 1 (361 * ((sTopSq * 2^(352 + 2*(topShift - shift_l))) / 2^(dShift + (L_f - l))) / 400)`
   (`1 ≤ csSq_l < 2^{41} < 2^{42}`), and calls `babaiInitCode` so `StateValid sf (babaiStateOff l) (initParams M D csSq_l)`
   holds for ALL `1 ≤ l ≤ L_f`!
2. **`flagSampleAllCyclesCode`** (`32` instrs): loops `cyc = 0..nCycles-1` (`2` Light / `3` Heavy),
   calls `flagSampleTableCode` on `flagBasePtr + cyc * 0x800`, and proves via `RandCps` over
   `(BitVec 64 × BitVec 64)^nCycles` that returning `a0 = 1` guarantees exact independent uniform
   nonzero `FlagTableMem` across all `nCycles` cycles!
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai Submission.Rand OracleComp

-- =====================================================================
-- Section 1: Pure `csSq` Model & BitVec Shift Helpers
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

private theorem pcAt_jl_small {a src tgt : Nat} (ha : a = src) (hsrc : src < 2 ^ 18) (htgt : tgt < 2 ^ 18) :
    pcAt a + signExtend21 (relJalOff src tgt) = pcAt tgt := by
  rw [ha]
  simpa only [Nat.zero_add] using
    pcAt_add_signExtend21_rel (base := 0) (fromIdx := src) (toIdx := tgt) (by omega) (by omega)

private theorem stateValid_of_mem_eq {s s' : State} {statePtr d : Nat} {st : Babai2MParams d}
    (h : StateValid s statePtr st) (hm : s'.mem = s.mem) : StateValid s' statePtr st :=
  h.of_mem_eq fun _ _ => by unfold rdW MachineState.getMem; rw [hm]

/-- Exact per-level scaled `(c_B · s_l)^2` model (`c_B = 19/20`, `361/400`):
`max 1 (361 * ((sTopSq * 2^(352 + 2*(topShift - shift_l))) / 2^(dShift + (L_f - l))) / 400)`. -/
def levelCsSqModel (sTopSq dShift Lf topShift l shift_l : Nat) : Nat :=
  let raw := (sTopSq * 2 ^ (352 + 2 * (topShift - shift_l))) / 2 ^ (dShift + (Lf - l))
  max 1 ((361 * raw) / 400)

/-- Whenever `2 * (sTopSq * 2^352) / 2^dShift < 2^41` and `2*(topShift - shift_l) ≤ (Lf - l) + 1`,
`levelCsSqModel` satisfies `0 < csSq < 2^41 < 2^42` (exact `babaiInit_spec` precondition!). -/
theorem levelCsSqModel_bounds {sTopSq dShift Lf topShift l shift_l : Nat}
    (hCap : (2 * (sTopSq * 2 ^ 352)) / 2 ^ dShift < 2 ^ 41)
    (hexp : 2 * (topShift - shift_l) ≤ (Lf - l) + 1) :
    0 < levelCsSqModel sTopSq dShift Lf topShift l shift_l ∧
    levelCsSqModel sTopSq dShift Lf topShift l shift_l < 2 ^ 41 := by
  unfold levelCsSqModel
  set raw := (sTopSq * 2 ^ (352 + 2 * (topShift - shift_l))) / 2 ^ (dShift + (Lf - l))
  have hraw_le : raw ≤ (2 * (sTopSq * 2 ^ 352)) / 2 ^ dShift := by
    dsimp only [raw]
    have h1 : sTopSq * 2 ^ (352 + 2 * (topShift - shift_l)) ≤
        (2 * (sTopSq * 2 ^ 352)) * 2 ^ (Lf - l) := by
      have hpow : 2 ^ (352 + 2 * (topShift - shift_l)) ≤ 2 ^ (352 + ((Lf - l) + 1)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hmul := Nat.mul_le_mul_left sTopSq hpow
      have hrew : sTopSq * 2 ^ (352 + ((Lf - l) + 1)) = (2 * (sTopSq * 2 ^ 352)) * 2 ^ (Lf - l) := by
        rw [Nat.pow_add, Nat.pow_add, pow_one]; ring
      rwa [hrew] at hmul
    have hdiv := Nat.div_le_div_right (c := 2 ^ (dShift + (Lf - l))) h1
    rw [Nat.pow_add 2 dShift (Lf - l)] at hdiv
    rw [Nat.mul_div_mul_right _ _ (by positivity : 0 < 2 ^ (Lf - l))] at hdiv
    rw [← Nat.pow_add 2 dShift (Lf - l)] at hdiv
    exact hdiv
  have hraw_lt : raw < 2 ^ 41 := lt_of_le_of_lt hraw_le hCap
  have hscaled : (361 * raw) / 400 ≤ raw := by
    rw [Nat.div_le_iff_le_mul_add_pred (by decide)]; omega
  exact ⟨Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _),
    max_lt (by decide) (lt_of_le_of_lt hscaled hraw_lt)⟩

/-- Bitwise `OR` of `(lo >>> rsh)` and `(hi <<< (64 - rsh))` for `1 ≤ rsh < 64` and
`(lo + hi * 2^64) / 2^rsh < 2^64` equals exact `(lo + hi * 2^64) / 2^rsh`! -/
private theorem u128_shr_lt64 {lo hi : BitVec 64} {rsh : Nat}
    (hr1 : 1 ≤ rsh) (hr64 : rsh < 64)
    (hfit : (lo.toNat + hi.toNat * 2 ^ 64) / 2 ^ rsh < 2 ^ 64) :
    ((lo >>> rsh) ||| (hi <<< (64 - rsh))).toNat = (lo.toNat + hi.toNat * 2 ^ 64) / 2 ^ rsh := by
  have hlo := lo.isLt; have hhi := hi.isLt
  have h64 : 2 ^ 64 = 2 ^ (64 - rsh) * 2 ^ rsh := by
    rw [← Nat.pow_add, show 64 - rsh + rsh = 64 by omega]
  have hdiv_eq : (lo.toNat + hi.toNat * 2 ^ 64) / 2 ^ rsh =
      lo.toNat / 2 ^ rsh + hi.toNat * 2 ^ (64 - rsh) := by
    rw [h64, show hi.toNat * (2 ^ (64 - rsh) * 2 ^ rsh) = (hi.toNat * 2 ^ (64 - rsh)) * 2 ^ rsh by ring,
        Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ rsh)]
  have hlo_div_lt : lo.toNat / 2 ^ rsh < 2 ^ (64 - rsh) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, show 64 - rsh + rsh = 64 by omega]; exact hlo
  have hhi_mul_lt : hi.toNat * 2 ^ (64 - rsh) < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.le_add_left _ _) (hdiv_eq ▸ hfit)
  have heq : ((lo >>> rsh) ||| (hi <<< (64 - rsh))) =
      BitVec.ofNat 64 (lo.toNat / 2 ^ rsh + hi.toNat * 2 ^ (64 - rsh)) := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ofNat, decide_eq_true hb, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hlt : b < 64 - rsh
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have hp : 2 ^ (rsh + b) = 2 ^ rsh * 2 ^ b := Nat.pow_add 2 rsh b
      have hd : 2 ^ b ∣ 2 ^ (64 - rsh) := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨q, hq⟩ := hd
      have hq2 : 2 ∣ q := by
        have h1 : 2 ^ (b + 1) ∣ 2 ^ (64 - rsh) := Nat.pow_dvd_pow 2 (by omega)
        rw [Nat.pow_succ, hq] at h1
        exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ b)).mp h1
      obtain ⟨r, rfl⟩ := hq2
      rw [hp, ← Nat.div_div_eq_div_mul, Bool.true_and,
          show lo.toNat / 2 ^ rsh + hi.toNat * 2 ^ (64 - rsh) =
            lo.toNat / 2 ^ rsh + (2 * (hi.toNat * r)) * 2 ^ b by rw [hq]; ring,
          Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ b), Nat.add_mul_mod_self_left]
    · have hlo0 : lo.getLsbD (rsh + b) = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [hlo0, hlt, decide_false, Bool.not_false, Bool.true_and, Bool.false_or]
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have hp : 2 ^ b = 2 ^ (64 - rsh) * 2 ^ (b - (64 - rsh)) := by
        rw [← Nat.pow_add, show 64 - rsh + (b - (64 - rsh)) = b by omega]
      rw [hp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ (64 - rsh)),
          Nat.div_eq_of_lt hlo_div_lt, Nat.zero_add]
  rw [heq, ← hdiv_eq, bv64_toNat_eq hfit]

-- =====================================================================
-- Section 2: Relocatable `initBabaiAllCode` (`74` Instrs)
-- =====================================================================

/-- Relocatable 74-instruction Babai all-level initializer (`l = 1..L_f`).
Inputs:
- `a0 (x10) = lvlDescPtr` (`sb + OFF_LEVEL_DESC`)
- `a1 (x11) = muPtr` (`sb + OFF_MU_BABAI`)
- `a2 (x12) = dPtr` (`sb + OFF_D_BABAI`)
- `a3 (x13) = m` (`40 ≤ m ≤ 65`)
- `a4 (x14) = sTopSqLo` (`sTopSq % 2^64`)
- `a5 (x15) = sTopSqHi` (`sTopSq / 2^64`)
- `a6 (x16) = dShift` (`rdW (sb + OFF_D_BABAI_SHIFT)`)
- `a7 (x17) = savePtr` (writable `12` words, e.g. `sb + OFF_TOWER_STACK`)
- `ra (x1)  = pcAt ret`
Preserves ALL `IsCalleeSaved` registers + `x1`! -/
def initBabaiAllCodeV2 (myBase babaiInitBase : Nat) : List Instruction :=
  [ .base (.SD   .x17 .x1  (0 : BitVec 12))          -- 0
  , .base (.SD   .x17 .x8  (BitVec.ofNat 12 8))      -- 1
  , .base (.SD   .x17 .x9  (BitVec.ofNat 12 16))     -- 2
  , .base (.SD   .x17 .x18 (BitVec.ofNat 12 24))     -- 3
  , .base (.SD   .x17 .x19 (BitVec.ofNat 12 32))     -- 4
  , .base (.SD   .x17 .x20 (BitVec.ofNat 12 40))     -- 5
  , .base (.SD   .x17 .x21 (BitVec.ofNat 12 48))     -- 6
  , .base (.SD   .x17 .x22 (BitVec.ofNat 12 56))     -- 7
  , .base (.SD   .x17 .x23 (BitVec.ofNat 12 64))     -- 8
  , .base (.SD   .x17 .x24 (BitVec.ofNat 12 72))     -- 9
  , .base (.SD   .x17 .x25 (BitVec.ofNat 12 80))     -- 10
  , .base (.SD   .x17 .x26 (BitVec.ofNat 12 88))     -- 11
  , .base (.ADDI .x8  .x10 (0 : BitVec 12))          -- 12: s0 = lvlDescPtr
  , .base (.ADDI .x9  .x11 (0 : BitVec 12))          -- 13: s1 = muPtr
  , .base (.ADDI .x18 .x12 (0 : BitVec 12))          -- 14: s2 = dPtr
  , .base (.ADDI .x19 .x13 (0 : BitVec 12))          -- 15: s3 = m
  , .base (.ADDI .x20 .x14 (0 : BitVec 12))          -- 16: s4 = sTopSqLo
  , .base (.ADDI .x21 .x15 (0 : BitVec 12))          -- 17: s5 = sTopSqHi
  , .base (.ADDI .x22 .x16 (0 : BitVec 12))          -- 18: s6 = dShift
  , .base (.ADDI .x26 .x17 (0 : BitVec 12))          -- 19: s10 = savePtr
  , .base (.LD   .x23 .x8  (0 : BitVec 12))          -- 20: s7 = L_f
  , .base (.LD   .x24 .x8  (BitVec.ofNat 12 24))     -- 21: s8 = topShift
  , .base (.ADDI .x25 .x0  (BitVec.ofNat 12 1))      -- 22: s9 = l = 1
  -- Loop [23..61]:
  , .base (.SLLI .x5  .x25 (6 : BitVec 6))           -- 23: 64 * l
  , .base (.ADD  .x5  .x8  .x5)                      -- 24: slotPtr = lvlDescPtr + 64 * l
  , .base (.LD   .x10 .x5  (BitVec.ofNat 12 24))     -- 25: a0 = babaiStPtr_l
  , .base (.LD   .x5  .x5  (BitVec.ofNat 12 32))     -- 26: x5 = shift_l
  , .base (.SUB  .x6  .x23 .x25)                     -- 27: L_f - l
  , .base (.ADD  .x6  .x22 .x6)                      -- 28: lhs = dShift + (L_f - l)
  , .base (.SUB  .x7  .x24 .x5)                      -- 29: topShift - shift_l
  , .base (.SLLI .x7  .x7  (1 : BitVec 6))           -- 30: 2 * (topShift - shift_l)
  , .base (.ADDI .x7  .x7  (BitVec.ofNat 12 352))    -- 31: rhs = 352 + 2 * (topShift - shift_l)
  , .base (.BLTU .x7  .x6  (relBranchOff 32 36))     -- 32: if rhs < lhs goto rshift (36)
  , .base (.SUB  .x5  .x7  .x6)                      -- 33: delta = rhs - lhs
  , .base (.SLL  .x14 .x20 .x5)                      -- 34: raw = sTopSqLo <<< delta
  , .base (.JAL  .x0  (relJalOff 35 50))             -- 35: goto scale_361 (50)
  , .base (.SUB  .x5  .x6  .x7)                      -- 36: rsh = lhs - rhs
  , .base (.ADDI .x6  .x0  (BitVec.ofNat 12 128))    -- 37: 128
  , .base (.BLTU .x5  .x6  (relBranchOff 38 41))     -- 38: if rsh < 128 goto chk64 (41)
  , .base (.ADDI .x14 .x0  (0 : BitVec 12))          -- 39: raw = 0
  , .base (.JAL  .x0  (relJalOff 40 50))             -- 40: goto scale_361 (50)
  , .base (.ADDI .x6  .x0  (BitVec.ofNat 12 64))     -- 41: 64
  , .base (.BLTU .x5  .x6  (relBranchOff 42 46))     -- 42: if rsh < 64 goto rsh_lo (46)
  , .base (.SUB  .x5  .x5  .x6)                      -- 43: rsh - 64
  , .base (.SRL  .x14 .x21 .x5)                      -- 44: raw = sTopSqHi >>> (rsh - 64)
  , .base (.JAL  .x0  (relJalOff 45 50))             -- 45: goto scale_361 (50)
  , .base (.SRL  .x7  .x20 .x5)                      -- 46: sTopSqLo >>> rsh
  , .base (.SUB  .x6  .x6  .x5)                      -- 47: 64 - rsh
  , .base (.SLL  .x6  .x21 .x6)                      -- 48: sTopSqHi <<< (64 - rsh)
  , .base (.OR   .x14 .x7  .x6)                      -- 49: raw = (sLo >>> rsh) | (sHi <<< (64 - rsh))
  , .base (.ADDI .x5  .x0  (BitVec.ofNat 12 361))    -- 50: 361
  , .base (.MUL  .x14 .x14 .x5)                      -- 51: 361 * raw
  , .base (.ADDI .x6  .x0  (BitVec.ofNat 12 400))    -- 52: 400
  , .base (.DIVU .x14 .x14 .x6)                      -- 53: (361 * raw) / 400
  , .base (.BNE  .x14 .x0  (relBranchOff 54 56))     -- 54: if != 0 goto call_init (56)
  , .base (.ADDI .x14 .x0  (BitVec.ofNat 12 1))      -- 55: csSq = 1
  , .base (.ADDI .x11 .x9  (0 : BitVec 12))          -- 56: a1 = muPtr
  , .base (.ADDI .x12 .x18 (0 : BitVec 12))          -- 57: a2 = dPtr
  , .base (.ADDI .x13 .x19 (0 : BitVec 12))          -- 58: a3 = m
  , .base (.JAL  .x1  (relJalOff (myBase + 59) babaiInitBase)) -- 59: call babaiInitCode
  , .base (.ADDI .x25 .x25 (BitVec.ofNat 12 1))      -- 60: l += 1
  , .base (.BGEU .x23 .x25 (relBranchOff 61 23))     -- 61: if L_f >= l goto 23
  -- Epilogue [62..74]:
  , .base (.LD   .x1  .x26 (0 : BitVec 12))          -- 62
  , .base (.LD   .x8  .x26 (BitVec.ofNat 12 8))      -- 63
  , .base (.LD   .x9  .x26 (BitVec.ofNat 12 16))     -- 64
  , .base (.LD   .x18 .x26 (BitVec.ofNat 12 24))     -- 65
  , .base (.LD   .x19 .x26 (BitVec.ofNat 12 32))     -- 66
  , .base (.LD   .x20 .x26 (BitVec.ofNat 12 40))     -- 67
  , .base (.LD   .x21 .x26 (BitVec.ofNat 12 48))     -- 68
  , .base (.LD   .x22 .x26 (BitVec.ofNat 12 56))     -- 69
  , .base (.LD   .x23 .x26 (BitVec.ofNat 12 64))     -- 70
  , .base (.LD   .x24 .x26 (BitVec.ofNat 12 72))     -- 71
  , .base (.LD   .x25 .x26 (BitVec.ofNat 12 80))     -- 72
  , .base (.LD   .x26 .x26 (BitVec.ofNat 12 88))     -- 73
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 74
  ]

theorem initBabaiAllCodeV2_length (myBase babaiInitBase : Nat) :
    (initBabaiAllCodeV2 myBase babaiInitBase).length = 75 := rfl

theorem initBabaiAllCodeV2_encodable (myBase babaiInitBase : Nat) :
    (initBabaiAllCodeV2 myBase babaiInitBase).all isEncodable = true := by
  simp only [initBabaiAllCodeV2, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even, relJalOff_even]
  rfl

/-- Helper 1: Prologue `[0..22] → 23` (`23` steps) saving `ra, s0..s10` into `savePtr[0..11]`. -/
private theorem initBabaiAll_prologue {regions : MemoryRegions} {image : Image}
    {myBase babaiInitBase sb k sTopSq dShift savePtr : Nat} {isHeavy : Bool} {s : State}
    (hslice : SliceAt image myBase (initBabaiAllCodeV2 myBase babaiInitBase))
    (hDesc : BufOk regions image (levelHeaderAddr sb) LEVEL_TABLE_WORDS false)
    (hSave : BufOk regions image savePtr 12 true)
    (hDisjSaveDesc : savePtr + 96 ≤ levelHeaderAddr sb ∨ levelHeaderAddr sb + LEVEL_TABLE_BYTES ≤ savePtr)
    (hHdr : LevelHeaderValid s sb k isHeavy)
    (hpc : s.pc = pcAt myBase)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (levelHeaderAddr sb))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (sb + OFF_MU_BABAI))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (sb + OFF_D_BABAI))
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 k)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (sTopSq % 2 ^ 64))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (sTopSq / 2 ^ 64))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 dShift)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 savePtr) :
    ∃ s1 : State, GuardedRuns regions image s s1 23 23 ∧
      s1.pc = pcAt (myBase + 23) ∧
      MemOnlyIn s s1 savePtr (savePtr + 96) ∧
      rdW s1 (savePtr + 0) = s.getReg .x1 ∧ rdW s1 (savePtr + 8) = s.getReg .x8 ∧
      rdW s1 (savePtr + 16) = s.getReg .x9 ∧ rdW s1 (savePtr + 24) = s.getReg .x18 ∧
      rdW s1 (savePtr + 32) = s.getReg .x19 ∧ rdW s1 (savePtr + 40) = s.getReg .x20 ∧
      rdW s1 (savePtr + 48) = s.getReg .x21 ∧ rdW s1 (savePtr + 56) = s.getReg .x22 ∧
      rdW s1 (savePtr + 64) = s.getReg .x23 ∧ rdW s1 (savePtr + 72) = s.getReg .x24 ∧
      rdW s1 (savePtr + 80) = s.getReg .x25 ∧ rdW s1 (savePtr + 88) = s.getReg .x26 ∧
      s1.getReg .x8 = BitVec.ofNat 64 (levelHeaderAddr sb) ∧
      s1.getReg .x9 = BitVec.ofNat 64 (sb + OFF_MU_BABAI) ∧
      s1.getReg .x18 = BitVec.ofNat 64 (sb + OFF_D_BABAI) ∧
      s1.getReg .x19 = BitVec.ofNat 64 k ∧
      s1.getReg .x20 = BitVec.ofNat 64 (sTopSq % 2 ^ 64) ∧
      s1.getReg .x21 = BitVec.ofNat 64 (sTopSq / 2 ^ 64) ∧
      s1.getReg .x22 = BitVec.ofNat 64 dShift ∧
      s1.getReg .x23 = BitVec.ofNat 64 (towerLevels isHeavy) ∧
      s1.getReg .x24 = BitVec.ofNat 64 (towerTopShift isHeavy) ∧
      s1.getReg .x25 = 1#64 ∧
      s1.getReg .x26 = BitVec.ofNat 64 savePtr ∧
      (∀ r, r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x27 → s1.getReg r = s.getReg r) := by
  have hSaveLt := hSave.lt_pow64
  have hDescLt := hDesc.lt_pow64
  have hpc0 : s.pc = pcAt (myBase + 0) := hpc
  obtain ⟨u1, r1, hpc1, hrd1, hoth1, hr1⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by rw [initBabaiAllCodeV2_length]; decide) hpc0) hpc0 hSave (i := 0) (by decide)
      (by rw [hx17, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
  obtain ⟨u2, r2, hpc2, hrd2, hoth2, hr2⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by rw [initBabaiAllCodeV2_length]; decide) hpc1) hpc1 hSave (i := 1) (by decide)
      (by rw [hr1 .x17, hx17, bv64_add_sext12_nat (by decide)])
  obtain ⟨u3, r3, hpc3, hrd3, hoth3, hr3⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by rw [initBabaiAllCodeV2_length]; decide) hpc2) hpc2 hSave (i := 2) (by decide)
      (by rw [hr2 .x17, hr1 .x17, hx17, bv64_add_sext12_nat (by decide)])
  obtain ⟨u4, r4, hpc4, hrd4, hoth4, hr4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by rw [initBabaiAllCodeV2_length]; decide) hpc3) hpc3 hSave (i := 3) (by decide)
      (by rw [hr3 .x17, hr2 .x17, hr1 .x17, hx17, bv64_add_sext12_nat (by decide)])
  obtain ⟨u5, r5, hpc5, hrd5, hoth5, hr5⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by rw [initBabaiAllCodeV2_length]; decide) hpc4) hpc4 hSave (i := 4) (by decide)
      (by rw [hr4 .x17, hr3 .x17, hr2 .x17, hr1 .x17, hx17, bv64_add_sext12_nat (by decide)])
  obtain ⟨u6, r6, hpc6, hrd6, hoth6, hr6⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by rw [initBabaiAllCodeV2_length]; decide) hpc5) hpc5 hSave (i := 5) (by decide)
      (by rw [hr5 .x17, hr4 .x17, hr3 .x17, hr2 .x17, hr1 .x17, hx17, bv64_add_sext12_nat (by decide)])
  have hr6s : ∀ r, u6.getReg r = s.getReg r := fun r =>
    (hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r)))))
  obtain ⟨u7, r7, hpc7, hrd7, hoth7, hr7⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by rw [initBabaiAllCodeV2_length]; decide) hpc6) hpc6 hSave (i := 6) (by decide)
      (by rw [hr6s .x17, hx17, bv64_add_sext12_nat (by decide)])
  obtain ⟨u8, r8, hpc8, hrd8, hoth8, hr8⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by rw [initBabaiAllCodeV2_length]; decide) hpc7) hpc7 hSave (i := 7) (by decide)
      (by rw [hr7 .x17, hr6s .x17, hx17, bv64_add_sext12_nat (by decide)])
  obtain ⟨u9, r9, hpc9, hrd9, hoth9, hr9⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by rw [initBabaiAllCodeV2_length]; decide) hpc8) hpc8 hSave (i := 8) (by decide)
      (by rw [hr8 .x17, hr7 .x17, hr6s .x17, hx17, bv64_add_sext12_nat (by decide)])
  obtain ⟨u10, r10, hpc10, hrd10, hoth10, hr10⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by rw [initBabaiAllCodeV2_length]; decide) hpc9) hpc9 hSave (i := 9) (by decide)
      (by rw [hr9 .x17, hr8 .x17, hr7 .x17, hr6s .x17, hx17, bv64_add_sext12_nat (by decide)])
  obtain ⟨u11, r11, hpc11, hrd11, hoth11, hr11⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by rw [initBabaiAllCodeV2_length]; decide) hpc10) hpc10 hSave (i := 10) (by decide)
      (by rw [hr10 .x17, hr9 .x17, hr8 .x17, hr7 .x17, hr6s .x17, hx17, bv64_add_sext12_nat (by decide)])
  obtain ⟨u12, r12, hpc12, hrd12, hoth12, hr12⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by rw [initBabaiAllCodeV2_length]; decide) hpc11) hpc11 hSave (i := 11) (by decide)
      (by rw [hr11 .x17, hr10 .x17, hr9 .x17, hr8 .x17, hr7 .x17, hr6s .x17, hx17, bv64_add_sext12_nat (by decide)])
  have hr12s : ∀ r, u12.getReg r = s.getReg r := fun r =>
    (hr12 r).trans ((hr11 r).trans ((hr10 r).trans ((hr9 r).trans ((hr8 r).trans ((hr7 r).trans (hr6s r))))))
  have hmo_step : ∀ {sA sB : State} {i : Nat}, i < 12 →
      (∀ a < 2 ^ 64, a ≠ savePtr + 8 * i → rdW sB a = rdW sA a) →
      MemOnlyIn sA sB savePtr (savePtr + 96) := fun hi h a ha hd => h a ha (by omega)
  have hmo12 : MemOnlyIn s u12 savePtr (savePtr + 96) :=
    (hmo_step (by decide) hoth1).trans ((hmo_step (by decide) hoth2).trans
      ((hmo_step (by decide) hoth3).trans ((hmo_step (by decide) hoth4).trans
        ((hmo_step (by decide) hoth5).trans ((hmo_step (by decide) hoth6).trans
          ((hmo_step (by decide) hoth7).trans ((hmo_step (by decide) hoth8).trans
            ((hmo_step (by decide) hoth9).trans ((hmo_step (by decide) hoth10).trans
              ((hmo_step (by decide) hoth11).trans (hmo_step (by decide) hoth12)))))))))))
  obtain ⟨v1, rv1, hpc13, hm13, hx8_1, hr13⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by rw [initBabaiAllCodeV2_length]; decide) hpc12) hpc12 (by decide)
  obtain ⟨v2, rv2, hpc14, hm14, hx9_2, hr14⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by rw [initBabaiAllCodeV2_length]; decide) hpc13) hpc13 (by decide)
  obtain ⟨v3, rv3, hpc15, hm15, hx18_3, hr15⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by rw [initBabaiAllCodeV2_length]; decide) hpc14) hpc14 (by decide)
  obtain ⟨v4, rv4, hpc16, hm16, hx19_4, hr16⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by rw [initBabaiAllCodeV2_length]; decide) hpc15) hpc15 (by decide)
  obtain ⟨v5, rv5, hpc17, hm17, hx20_5, hr17⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by rw [initBabaiAllCodeV2_length]; decide) hpc16) hpc16 (by decide)
  obtain ⟨v6, rv6, hpc18, hm18, hx21_6, hr18⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by rw [initBabaiAllCodeV2_length]; decide) hpc17) hpc17 (by decide)
  obtain ⟨v7, rv7, hpc19, hm19, hx22_7, hr19⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by rw [initBabaiAllCodeV2_length]; decide) hpc18) hpc18 (by decide)
  obtain ⟨v8, rv8, hpc20, hm20, hx26_8, hr20⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by rw [initBabaiAllCodeV2_length]; decide) hpc19) hpc19 (by decide)
  have hx8_v8 : v8.getReg .x8 = BitVec.ofNat 64 (levelHeaderAddr sb) :=
    (hr20 .x8 (by decide)).trans ((hr19 .x8 (by decide)).trans ((hr18 .x8 (by decide)).trans
      ((hr17 .x8 (by decide)).trans ((hr16 .x8 (by decide)).trans ((hr15 .x8 (by decide)).trans
        ((hr14 .x8 (by decide)).trans (hx8_1.trans ((hr12s .x10).trans hx10))))))))
  obtain ⟨v9, rv9, hpc21, hm21, hx23_9, hr21⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by rw [initBabaiAllCodeV2_length]; decide) hpc20) hpc20 hDesc (i := 0) (by decide)
      (by rw [hx8_v8, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨v10, rv10, hpc22, hm22, hx24_10, hr22⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by rw [initBabaiAllCodeV2_length]; decide) hpc21) hpc21 hDesc (i := 3) (by decide)
      (by rw [hr21 .x8 (by decide), hx8_v8, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨v11, rv11, hpc23, hm23, hx25_11, hr23⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by rw [initBabaiAllCodeV2_length]; decide) hpc22) hpc22 (by decide)
  have r1_12 := ((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12
  have r13_23 := (((((((((rv1.thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5).thenDo rv6).thenDo rv7).thenDo rv8).thenDo rv9).thenDo rv10).thenDo rv11
  have hm_v8_u12 : v8.mem = u12.mem :=
    hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13))))))
  have hm_v11_u12 : v11.mem = u12.mem := hm23.trans (hm22.trans (hm21.trans hm_v8_u12))
  have hrd_u12 : ∀ a, rdW v11 a = rdW u12 a := fun a => by unfold rdW MachineState.getMem; rw [hm_v11_u12]
  have hkeep_v : ∀ r, r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x27 → v11.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 ∧
        r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x25 ∧ r ≠ .x26 := by
      rcases hr with rfl | rfl | rfl | rfl <;> decide
    exact (hr23 r hne.2.2.2.2.2.2.2.2.2.1).trans ((hr22 r hne.2.2.2.2.2.2.2.2.1).trans
      ((hr21 r hne.2.2.2.2.2.2.2.1).trans ((hr20 r hne.2.2.2.2.2.2.2.2.2.2).trans
        ((hr19 r hne.2.2.2.2.2.2.1).trans ((hr18 r hne.2.2.2.2.2.1).trans
          ((hr17 r hne.2.2.2.2.1).trans ((hr16 r hne.2.2.2.1).trans ((hr15 r hne.2.2.1).trans
            ((hr14 r hne.2.1).trans ((hr13 r hne.1).trans (hr12s r)))))))))))
  refine ⟨v11, r1_12.thenDo r13_23, hpc23, hmo12.trans (MemOnlyIn.of_mem_eq hm_v11_u12 _ _),
    by rw [hrd_u12, hoth12 _ (by omega) (by omega), hoth11 _ (by omega) (by omega), hoth10 _ (by omega) (by omega),
           hoth9 _ (by omega) (by omega), hoth8 _ (by omega) (by omega), hoth7 _ (by omega) (by omega),
           hoth6 _ (by omega) (by omega), hoth5 _ (by omega) (by omega), hoth4 _ (by omega) (by omega),
           hoth3 _ (by omega) (by omega), hoth2 _ (by omega) (by omega), show savePtr + 0 = savePtr + 8 * 0 by omega, hrd1],
    by rw [hrd_u12, hoth12 _ (by omega) (by omega), hoth11 _ (by omega) (by omega), hoth10 _ (by omega) (by omega),
           hoth9 _ (by omega) (by omega), hoth8 _ (by omega) (by omega), hoth7 _ (by omega) (by omega),
           hoth6 _ (by omega) (by omega), hoth5 _ (by omega) (by omega), hoth4 _ (by omega) (by omega),
           hoth3 _ (by omega) (by omega), show savePtr + 8 = savePtr + 8 * 1 by omega, hrd2, hr1 .x8],
    by rw [hrd_u12, hoth12 _ (by omega) (by omega), hoth11 _ (by omega) (by omega), hoth10 _ (by omega) (by omega),
           hoth9 _ (by omega) (by omega), hoth8 _ (by omega) (by omega), hoth7 _ (by omega) (by omega),
           hoth6 _ (by omega) (by omega), hoth5 _ (by omega) (by omega), hoth4 _ (by omega) (by omega),
           show savePtr + 16 = savePtr + 8 * 2 by omega, hrd3, hr2 .x9, hr1 .x9],
    by rw [hrd_u12, hoth12 _ (by omega) (by omega), hoth11 _ (by omega) (by omega), hoth10 _ (by omega) (by omega),
           hoth9 _ (by omega) (by omega), hoth8 _ (by omega) (by omega), hoth7 _ (by omega) (by omega),
           hoth6 _ (by omega) (by omega), hoth5 _ (by omega) (by omega),
           show savePtr + 24 = savePtr + 8 * 3 by omega, hrd4, hr3 .x18, hr2 .x18, hr1 .x18],
    by rw [hrd_u12, hoth12 _ (by omega) (by omega), hoth11 _ (by omega) (by omega), hoth10 _ (by omega) (by omega),
           hoth9 _ (by omega) (by omega), hoth8 _ (by omega) (by omega), hoth7 _ (by omega) (by omega),
           hoth6 _ (by omega) (by omega), show savePtr + 32 = savePtr + 8 * 4 by omega, hrd5, hr4 .x19, hr3 .x19, hr2 .x19, hr1 .x19],
    by rw [hrd_u12, hoth12 _ (by omega) (by omega), hoth11 _ (by omega) (by omega), hoth10 _ (by omega) (by omega),
           hoth9 _ (by omega) (by omega), hoth8 _ (by omega) (by omega), hoth7 _ (by omega) (by omega),
           show savePtr + 40 = savePtr + 8 * 5 by omega, hrd6, hr5 .x20, hr4 .x20, hr3 .x20, hr2 .x20, hr1 .x20],
    by rw [hrd_u12, hoth12 _ (by omega) (by omega), hoth11 _ (by omega) (by omega), hoth10 _ (by omega) (by omega),
           hoth9 _ (by omega) (by omega), hoth8 _ (by omega) (by omega), show savePtr + 48 = savePtr + 8 * 6 by omega, hrd7, hr6s .x21],
    by rw [hrd_u12, hoth12 _ (by omega) (by omega), hoth11 _ (by omega) (by omega), hoth10 _ (by omega) (by omega),
           hoth9 _ (by omega) (by omega), show savePtr + 56 = savePtr + 8 * 7 by omega, hrd8, hr7 .x22, hr6s .x22],
    by rw [hrd_u12, hoth12 _ (by omega) (by omega), hoth11 _ (by omega) (by omega), hoth10 _ (by omega) (by omega),
           show savePtr + 64 = savePtr + 8 * 8 by omega, hrd9, hr8 .x23, hr7 .x23, hr6s .x23],
    by rw [hrd_u12, hoth12 _ (by omega) (by omega), hoth11 _ (by omega) (by omega),
           show savePtr + 72 = savePtr + 8 * 9 by omega, hrd10, hr9 .x24, hr8 .x24, hr7 .x24, hr6s .x24],
    by rw [hrd_u12, hoth12 _ (by omega) (by omega), show savePtr + 80 = savePtr + 8 * 10 by omega, hrd11, hr10 .x25, hr9 .x25, hr8 .x25, hr7 .x25, hr6s .x25],
    by rw [hrd_u12, show savePtr + 88 = savePtr + 8 * 11 by omega, hrd12, hr11 .x26, hr10 .x26, hr9 .x26, hr8 .x26, hr7 .x26, hr6s .x26],
    (hr23 .x8 (by decide)).trans ((hr22 .x8 (by decide)).trans ((hr21 .x8 (by decide)).trans hx8_v8)),
    (hr23 .x9 (by decide)).trans ((hr22 .x9 (by decide)).trans ((hr21 .x9 (by decide)).trans ((hr20 .x9 (by decide)).trans
      ((hr19 .x9 (by decide)).trans ((hr18 .x9 (by decide)).trans ((hr17 .x9 (by decide)).trans ((hr16 .x9 (by decide)).trans
        ((hr15 .x9 (by decide)).trans (hx9_2.trans ((hr13 .x11 (by decide)).trans ((hr12s .x11).trans hx11))))))))))),
    (hr23 .x18 (by decide)).trans ((hr22 .x18 (by decide)).trans ((hr21 .x18 (by decide)).trans ((hr20 .x18 (by decide)).trans
      ((hr19 .x18 (by decide)).trans ((hr18 .x18 (by decide)).trans ((hr17 .x18 (by decide)).trans ((hr16 .x18 (by decide)).trans
        (hx18_3.trans ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans ((hr12s .x12).trans hx12))))))))))),
    (hr23 .x19 (by decide)).trans ((hr22 .x19 (by decide)).trans ((hr21 .x19 (by decide)).trans ((hr20 .x19 (by decide)).trans
      ((hr19 .x19 (by decide)).trans ((hr18 .x19 (by decide)).trans ((hr17 .x19 (by decide)).trans
        (hx19_4.trans ((hr15 .x13 (by decide)).trans ((hr14 .x13 (by decide)).trans ((hr13 .x13 (by decide)).trans ((hr12s .x13).trans hx13))))))))))),
    (hr23 .x20 (by decide)).trans ((hr22 .x20 (by decide)).trans ((hr21 .x20 (by decide)).trans ((hr20 .x20 (by decide)).trans
      ((hr19 .x20 (by decide)).trans ((hr18 .x20 (by decide)).trans
        (hx20_5.trans ((hr16 .x14 (by decide)).trans ((hr15 .x14 (by decide)).trans ((hr14 .x14 (by decide)).trans
          ((hr13 .x14 (by decide)).trans ((hr12s .x14).trans hx14))))))))))),
    (hr23 .x21 (by decide)).trans ((hr22 .x21 (by decide)).trans ((hr21 .x21 (by decide)).trans ((hr20 .x21 (by decide)).trans
      ((hr19 .x21 (by decide)).trans (hx21_6.trans ((hr17 .x15 (by decide)).trans ((hr16 .x15 (by decide)).trans
        ((hr15 .x15 (by decide)).trans ((hr14 .x15 (by decide)).trans ((hr13 .x15 (by decide)).trans ((hr12s .x15).trans hx15))))))))))),
    (hr23 .x22 (by decide)).trans ((hr22 .x22 (by decide)).trans ((hr21 .x22 (by decide)).trans ((hr20 .x22 (by decide)).trans
      (hx22_7.trans ((hr18 .x16 (by decide)).trans ((hr17 .x16 (by decide)).trans ((hr16 .x16 (by decide)).trans
        ((hr15 .x16 (by decide)).trans ((hr14 .x16 (by decide)).trans ((hr13 .x16 (by decide)).trans ((hr12s .x16).trans hx16))))))))))),
    by rw [hr23 .x23 (by decide), hr22 .x23 (by decide), hx23_9]
       have : rdW v8 (levelHeaderAddr sb + 8 * 0) = rdW u12 (levelHeaderAddr sb + 0) := by unfold rdW MachineState.getMem; rw [hm_v8_u12, Nat.mul_zero]
       rw [this, hmo12 _ (by unfold LEVEL_TABLE_WORDS at hDescLt; omega) (by unfold LEVEL_TABLE_BYTES at *; omega), hHdr.1],
    by rw [hr23 .x24 (by decide), hx24_10]
       have : rdW v9 (levelHeaderAddr sb + 8 * 3) = rdW u12 (levelHeaderAddr sb + 24) := by unfold rdW MachineState.getMem; rw [hm21, hm_v8_u12]
       rw [this, hmo12 _ (by unfold LEVEL_TABLE_WORDS at hDescLt; omega) (by unfold LEVEL_TABLE_BYTES at *; omega), hHdr.2.2.2.1],
    hx25_11.trans (sext12_ofNat (by decide)),
    (hr23 .x26 (by decide)).trans ((hr22 .x26 (by decide)).trans ((hr21 .x26 (by decide)).trans
      (hx26_8.trans ((hr19 .x17 (by decide)).trans ((hr18 .x17 (by decide)).trans ((hr17 .x17 (by decide)).trans
        ((hr16 .x17 (by decide)).trans ((hr15 .x17 (by decide)).trans ((hr14 .x17 (by decide)).trans
          ((hr13 .x17 (by decide)).trans ((hr12s .x17).trans hx17))))))))))),
    hkeep_v⟩

/-- Helper 2: Compute `csSq_l` `[23..55] → 56` (`≤ 26` steps, `≤ 30` cycles) inside `initBabaiAllCodeV2`. -/
private theorem initBabaiAll_compCsSq {regions : MemoryRegions} {image : Image}
    {myBase babaiInitBase sb k sTopSq dShift l : Nat} {isHeavy : Bool} {st : State}
    (hslice : SliceAt image myBase (initBabaiAllCodeV2 myBase babaiInitBase))
    (hDesc : BufOk regions image (levelHeaderAddr sb) LEVEL_TABLE_WORDS false)
    (hk40 : 40 ≤ k) (hk65 : k ≤ 65)
    (hl1 : 1 ≤ l) (hlLe : l ≤ towerLevels isHeavy)
    (hSlot : LevelSlotValid st sb k isHeavy l)
    (hsTopLt : sTopSq < 2 ^ 124) (hdShiftLt : dShift < 2 ^ 20)
    (hCap : (2 * (sTopSq * 2 ^ 352)) / 2 ^ dShift < 2 ^ 41)
    (hpc : st.pc = pcAt (myBase + 23))
    (hx8 : st.getReg .x8 = BitVec.ofNat 64 (levelHeaderAddr sb))
    (hx20 : st.getReg .x20 = BitVec.ofNat 64 (sTopSq % 2 ^ 64))
    (hx21 : st.getReg .x21 = BitVec.ofNat 64 (sTopSq / 2 ^ 64))
    (hx22 : st.getReg .x22 = BitVec.ofNat 64 dShift)
    (hx23 : st.getReg .x23 = BitVec.ofNat 64 (towerLevels isHeavy))
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 (towerTopShift isHeavy))
    (hx25 : st.getReg .x25 = BitVec.ofNat 64 l) :
    let d := towerLevelDesc k isHeavy l
    let csSq := levelCsSqModel sTopSq dShift (towerLevels isHeavy) (towerTopShift isHeavy) l d.shift
    ∃ u : State, GuardedRunsLe regions image st u 26 30 ∧
      u.pc = pcAt (myBase + 56) ∧ u.mem = st.mem ∧
      u.getReg .x10 = BitVec.ofNat 64 (sb + babaiStateOff l) ∧
      u.getReg .x14 = BitVec.ofNat 64 csSq ∧
      0 < csSq ∧ csSq < 2 ^ 41 ∧
      (∀ r, IsBabaiSaved r → u.getReg r = st.getReg r) := by
  set Lf := towerLevels isHeavy
  set topShift := towerTopShift isHeavy
  set d := towerLevelDesc k isHeavy l
  have hdInfo : d.shift ≤ topShift ∧ 2 * (topShift - d.shift) ≤ (Lf - l) + 1 := by
    cases isHeavy with
    | false =>
      have hl11 : l ≤ 11 := by simp only [Lf, towerLevels, Bool.false_eq_true, ↓reduceIte] at hlLe; exact hlLe
      have hv := lightLevelDesc_all_valid ⟨k - 40, by omega⟩ ⟨l - 1, by omega⟩
      rw [show 40 + (k - 40) = k by omega, show l - 1 + 1 = l by omega] at hv
      have hsh : d.shift = lightLevelShift l := hv.2.2.2.2.2.1
      unfold topShift Lf towerTopShift towerLevels lightLevelShift at *
      have : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hsh] <;> decide
    | true =>
      have hl13 : l ≤ 13 := by simp only [Lf, towerLevels, ↓reduceIte] at hlLe; exact hlLe
      have hv := heavyLevelDesc_all_valid ⟨k - 40, by omega⟩ ⟨l - 1, by omega⟩
      rw [show 40 + (k - 40) = k by omega, show l - 1 + 1 = l by omega] at hv
      have hsh : d.shift = heavyLevelShift l := hv.2.2.2.2.2.1
      unfold topShift Lf towerTopShift towerLevels heavyLevelShift at *
      have : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hsh] <;> decide
  have hLfLe : Lf ≤ 13 := by cases isHeavy <;> decide
  have hTopLe : topShift ≤ 3 := by cases isHeavy <;> decide
  obtain ⟨u1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by rw [initBabaiAllCodeV2_length]; decide) hpc) hpc (by decide)
  obtain ⟨u2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by rw [initBabaiAllCodeV2_length]; decide) hpc1) hpc1 (by decide)
  have hx5_slot : u2.getReg .x5 = BitVec.ofNat 64 (levelHeaderAddr sb + 64 * l) := by
    rw [hx5_2, hr1 .x8 (by decide), hx8, hx5_1, hx25, show (6 : BitVec 6).toNat = 6 from rfl]
    have hsll : BitVec.ofNat 64 l <<< 6 = BitVec.ofNat 64 (64 * l) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega)]; ring
    rw [hsll, bv64_add]
  obtain ⟨u3, r3, hpc3, hm3, hx10_3, hr3⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by rw [initBabaiAllCodeV2_length]; decide) hpc2) hpc2 hDesc
      (i := 8 * l + 3) (by unfold LEVEL_TABLE_WORDS; omega)
      (by rw [hx5_slot, bv64_add_sext12_nat (by decide)]; congr 1; omega) (by decide)
  obtain ⟨u4, r4, hpc4, hm4, hx5_4, hr4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by rw [initBabaiAllCodeV2_length]; decide) hpc3) hpc3 hDesc
      (i := 8 * l + 4) (by unfold LEVEL_TABLE_WORDS; omega)
      (by rw [hr3 .x5 (by decide), hx5_slot, bv64_add_sext12_nat (by decide)]; congr 1; omega) (by decide)
  obtain ⟨u5, r5, hpc5, hm5, hx6_5, hr5⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by rw [initBabaiAllCodeV2_length]; decide) hpc4) hpc4 (by decide)
  obtain ⟨u6, r6, hpc6, hm6, hx6_6, hr6⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by rw [initBabaiAllCodeV2_length]; decide) hpc5) hpc5 (by decide)
  obtain ⟨u7, r7, hpc7, hm7, hx7_7, hr7⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by rw [initBabaiAllCodeV2_length]; decide) hpc6) hpc6 (by decide)
  obtain ⟨u8, r8, hpc8, hm8, hx7_8, hr8⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by rw [initBabaiAllCodeV2_length]; decide) hpc7) hpc7 (by decide)
  obtain ⟨u9, r9, hpc9, hm9, hx7_9, hr9⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by rw [initBabaiAllCodeV2_length]; decide) hpc8) hpc8 (by decide)
  have r1_9 := (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9
  have hm9s : u9.mem = st.mem :=
    hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
  have hsav9 : ∀ r, IsBabaiSaved r → u9.getReg r = st.getReg r := fun r hr => by
    have hne := isBabaiSaved_ne_s3Temps hr
    exact (hr9 r hne.2.2.1).trans ((hr8 r hne.2.2.1).trans ((hr7 r hne.2.2.1).trans
      ((hr6 r hne.2.1).trans ((hr5 r hne.2.1).trans ((hr4 r hne.1).trans
        ((hr3 r hne.2.2.2.1).trans ((hr2 r hne.1).trans (hr1 r hne.1))))))))
  have hx10_9 : u9.getReg .x10 = BitVec.ofNat 64 (sb + babaiStateOff l) := by
    have h1 : u3.getReg .x10 = BitVec.ofNat 64 (sb + babaiStateOff l) := by
      rw [hx10_3]; have : rdW u2 (levelHeaderAddr sb + 8 * (8 * l + 3)) = rdW st (levelSlotAddr sb l + 24) := by
        unfold rdW MachineState.getMem levelSlotAddr LEVEL_DESC_STRIDE levelHeaderAddr
        rw [hm2, hm1, show sb + OFF_LEVEL_DESC + 8 * (8 * l + 3) = sb + OFF_LEVEL_DESC + 64 * l + 24 by omega]
      rw [this]; exact hSlot.2.2.2.1
    exact (hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans
      ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans h1)))))
  set lhs := dShift + (Lf - l)
  set rhs := 352 + 2 * (topShift - d.shift)
  have hx6_9 : u9.getReg .x6 = BitVec.ofNat 64 lhs := by
    have hsub : u5.getReg .x6 = BitVec.ofNat 64 (Lf - l) := by
      rw [hx6_5, hr4 .x23 (by decide), hr3 .x23 (by decide), hr2 .x23 (by decide), hr1 .x23 (by decide), hx23,
          hr4 .x25 (by decide), hr3 .x25 (by decide), hr2 .x25 (by decide), hr1 .x25 (by decide), hx25]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    rw [hr9 .x6 (by decide), hr8 .x6 (by decide), hr7 .x6 (by decide), hx6_6,
        hr5 .x22 (by decide), hr4 .x22 (by decide), hr3 .x22 (by decide), hr2 .x22 (by decide), hr1 .x22 (by decide),
        hx22, hsub, bv64_add]
  have hx7_9eq : u9.getReg .x7 = BitVec.ofNat 64 rhs := by
    have hsh4 : u4.getReg .x5 = BitVec.ofNat 64 d.shift := by
      rw [hx5_4]; have : rdW u3 (levelHeaderAddr sb + 8 * (8 * l + 4)) = rdW st (levelSlotAddr sb l + 32) := by
        unfold rdW MachineState.getMem levelSlotAddr LEVEL_DESC_STRIDE levelHeaderAddr
        rw [hm3, hm2, hm1, show sb + OFF_LEVEL_DESC + 8 * (8 * l + 4) = sb + OFF_LEVEL_DESC + 64 * l + 32 by omega]
      rw [this]; exact hSlot.2.2.2.2.1
    have hsub7 : u7.getReg .x7 = BitVec.ofNat 64 (topShift - d.shift) := by
      rw [hx7_7, hr6 .x24 (by decide), hr5 .x24 (by decide), hr4 .x24 (by decide), hr3 .x24 (by decide),
          hr2 .x24 (by decide), hr1 .x24 (by decide), hx24, hr6 .x5 (by decide), hr5 .x5 (by decide), hsh4]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    have hsll8 : u8.getReg .x7 = BitVec.ofNat 64 (2 * (topShift - d.shift)) := by
      rw [hx7_8, hsub7, show (1 : BitVec 6).toNat = 1 from rfl]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), Nat.shiftLeft_eq, pow_one,
          Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega)]; ring
    rw [hx7_9, hsll8, bv64_add_sext12_nat (by decide)]; congr 1; omega
  set raw := (sTopSq * 2 ^ rhs) / 2 ^ lhs
  have hraw_lt : raw < 2 ^ 41 := by
    have h1 : sTopSq * 2 ^ rhs ≤ (2 * (sTopSq * 2 ^ 352)) * 2 ^ (Lf - l) := by
      have hpow : 2 ^ rhs ≤ 2 ^ (352 + ((Lf - l) + 1)) := Nat.pow_le_pow_right (by decide) (by dsimp only [rhs]; omega)
      have hm := Nat.mul_le_mul_left sTopSq hpow
      have hrew : sTopSq * 2 ^ (352 + ((Lf - l) + 1)) = (2 * (sTopSq * 2 ^ 352)) * 2 ^ (Lf - l) := by
        rw [Nat.pow_add, Nat.pow_add, pow_one]; ring
      rwa [hrew] at hm
    have hdiv := Nat.div_le_div_right (c := 2 ^ lhs) h1
    rw [show lhs = dShift + (Lf - l) from rfl, Nat.pow_add 2 dShift (Lf - l)] at hdiv
    rw [Nat.mul_div_mul_right _ _ (by positivity : 0 < 2 ^ (Lf - l))] at hdiv
    rw [← Nat.pow_add 2 dShift (Lf - l)] at hdiv
    exact lt_of_le_of_lt hdiv hCap
  -- Branch `[32..49] → 50` computing `x14 = BitVec.ofNat 64 raw`:
  have hmid : ∃ u50 : State, GuardedRunsLe regions image u9 u50 11 11 ∧
      u50.pc = pcAt (myBase + 50) ∧ u50.mem = st.mem ∧
      u50.getReg .x10 = BitVec.ofNat 64 (sb + babaiStateOff l) ∧
      u50.getReg .x14 = BitVec.ofNat 64 raw ∧
      (∀ r, IsBabaiSaved r → u50.getReg r = st.getReg r) := by
    by_cases hlt : rhs < lhs
    · -- rshift branch [36..49] → 50
      obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ :=
        step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by rw [initBabaiAllCodeV2_length]; decide) hpc9) hpc9
          (by rw [hx7_9eq, hx6_9, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hlt)
          (pcAt_br myBase (by omega) (by decide) (by decide))
      obtain ⟨b2, rb2, hpcb2, hmb2, hx5_b2, hrb2⟩ :=
        step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 36) (by rw [initBabaiAllCodeV2_length]; decide) hpcb1) hpcb1 (by decide)
      obtain ⟨b3, rb3, hpcb3, hmb3, hx6_b3, hrb3⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 37) (by rw [initBabaiAllCodeV2_length]; decide) hpcb2) hpcb2 (by decide)
      set rsh := lhs - rhs
      have hraw_rsh : raw = sTopSq / 2 ^ rsh := by
        have hl : lhs = rsh + rhs := by omega
        change (sTopSq * 2 ^ rhs) / 2 ^ lhs = sTopSq / 2 ^ rsh
        rw [hl, Nat.pow_add 2 rsh rhs, Nat.mul_div_mul_right _ _ (by positivity : 0 < 2 ^ rhs)]
      have hx5_rsh : b3.getReg .x5 = BitVec.ofNat 64 rsh := by
        rw [hrb3 .x5 (by decide), hx5_b2, hrb1 .x6, hx6_9, hrb1 .x7, hx7_9eq]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      have hx6_128 : b3.getReg .x6 = BitVec.ofNat 64 128 := hx6_b3.trans (sext12_ofNat (by decide))
      have hx10_b3 : b3.getReg .x10 = BitVec.ofNat 64 (sb + babaiStateOff l) :=
        (hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans ((hrb1 .x10).trans hx10_9))
      have hsav_b3 : ∀ r, IsBabaiSaved r → b3.getReg r = st.getReg r := fun r hr => by
        have hne := isBabaiSaved_ne_s3Temps hr
        exact (hrb3 r hne.2.1).trans ((hrb2 r hne.1).trans ((hrb1 r).trans (hsav9 r hr)))
      have hmb3s : b3.mem = st.mem := hmb3.trans (hmb2.trans (hmb1.trans hm9s))
      by_cases h128 : rsh < 128
      · obtain ⟨b4, rb4, hpcb4, hmb4, hrb4⟩ :=
          step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 38) (by rw [initBabaiAllCodeV2_length]; decide) hpcb3) hpcb3
            (by rw [hx5_rsh, hx6_128, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact h128)
            (pcAt_br myBase (by omega) (by decide) (by decide))
        obtain ⟨b5, rb5, hpcb5, hmb5, hx6_b5, hrb5⟩ :=
          step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by rw [initBabaiAllCodeV2_length]; decide) hpcb4) hpcb4 (by decide)
        have hx5_b5 : b5.getReg .x5 = BitVec.ofNat 64 rsh := (hrb5 .x5 (by decide)).trans ((hrb4 .x5).trans hx5_rsh)
        have hx6_64 : b5.getReg .x6 = BitVec.ofNat 64 64 := hx6_b5.trans (sext12_ofNat (by decide))
        have hmb5s : b5.mem = st.mem := hmb5.trans (hmb4.trans hmb3s)
        by_cases h64 : rsh < 64
        · obtain ⟨b6, rb6, hpcb6, hmb6, hrb6⟩ :=
            step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by rw [initBabaiAllCodeV2_length]; decide) hpcb5) hpcb5
              (by rw [hx5_b5, hx6_64, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact h64)
              (pcAt_br myBase (by omega) (by decide) (by decide))
          obtain ⟨b7, rb7, hpcb7, hmb7, hx7_b7, hrb7⟩ :=
            step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 46) (by rw [initBabaiAllCodeV2_length]; decide) hpcb6) hpcb6 (by decide)
          obtain ⟨b8, rb8, hpcb8, hmb8, hx6_b8, hrb8⟩ :=
            step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 47) (by rw [initBabaiAllCodeV2_length]; decide) hpcb7) hpcb7 (by decide)
          obtain ⟨b9, rb9, hpcb9, hmb9, hx6_b9, hrb9⟩ :=
            step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 48) (by rw [initBabaiAllCodeV2_length]; decide) hpcb8) hpcb8 (by decide)
          obtain ⟨b10, rb10, hpcb10, hmb10, hx14_b10, hrb10⟩ :=
            step_or_ex (regions := regions) (fetch_of_slice hslice (k := 49) (by rw [initBabaiAllCodeV2_length]; decide) hpcb9) hpcb9 (by decide)
          have hlo_hi : (BitVec.ofNat 64 (sTopSq % 2 ^ 64)).toNat +
              (BitVec.ofNat 64 (sTopSq / 2 ^ 64)).toNat * 2 ^ 64 = sTopSq := by
            rw [bv64_toNat_eq (Nat.mod_lt _ (by decide)),
                bv64_toNat_eq (by rw [Nat.div_lt_iff_lt_mul (by decide)]; exact lt_of_lt_of_le hsTopLt (by decide)),
                Nat.add_comm]
            exact Nat.div_add_mod' sTopSq (2 ^ 64)
          have hx14_eq : b10.getReg .x14 = BitVec.ofNat 64 raw := by
            have h20 : b6.getReg .x20 = BitVec.ofNat 64 (sTopSq % 2 ^ 64) :=
              (hrb6 .x20).trans ((hrb5 .x20 (by decide)).trans ((hrb4 .x20).trans ((hsav_b3 .x20 (by decide)).trans hx20)))
            have h21 : b8.getReg .x21 = BitVec.ofNat 64 (sTopSq / 2 ^ 64) :=
              (hrb8 .x21 (by decide)).trans ((hrb7 .x21 (by decide)).trans ((hrb6 .x21).trans
                ((hrb5 .x21 (by decide)).trans ((hrb4 .x21).trans ((hsav_b3 .x21 (by decide)).trans hx21)))))
            have hsub6 : b8.getReg .x6 = BitVec.ofNat 64 (64 - rsh) := by
              rw [hx6_b8, hrb7 .x6 (by decide), hrb6 .x6, hx6_64, hrb7 .x5 (by decide), hrb6 .x5, hx5_b5]
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
            have hrsh_mod : (BitVec.ofNat 64 rsh).toNat % 64 = rsh := by rw [bv64_toNat_eq (by omega)]; omega
            have h64_mod : (BitVec.ofNat 64 (64 - rsh)).toNat % 64 = 64 - rsh := by rw [bv64_toNat_eq (by omega)]; omega
            rw [hx14_b10, hrb9 .x7 (by decide), hrb8 .x7 (by decide), hx7_b7, h20, hrb6 .x5, hx5_b5,
                hx6_b9, h21, hsub6, hrsh_mod, h64_mod]
            apply BitVec.eq_of_toNat_eq
            rw [u128_shr_lt64 (by omega) h64 (by rw [hlo_hi, ← hraw_rsh]; omega),
                hlo_hi, ← hraw_rsh, bv64_toNat_eq (by omega)]
          exact ⟨b10, (GuardedRunsLe.of_exact (((((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8).thenDo rb9).thenDo rb10)).mono (by decide) (by decide),
            hpcb10, hmb10.trans (hmb9.trans (hmb8.trans (hmb7.trans (hmb6.trans hmb5s)))),
            (hrb10 .x10 (by decide)).trans ((hrb9 .x10 (by decide)).trans ((hrb8 .x10 (by decide)).trans
              ((hrb7 .x10 (by decide)).trans ((hrb6 .x10).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10).trans hx10_b3)))))),
            hx14_eq, fun r hr => by
              have hne := isBabaiSaved_ne_s3Temps hr
              exact (hrb10 r hne.2.2.2.2.2.2.2.1).trans ((hrb9 r hne.2.1).trans ((hrb8 r hne.2.1).trans
                ((hrb7 r hne.2.2.1).trans ((hrb6 r).trans ((hrb5 r hne.2.1).trans ((hrb4 r).trans (hsav_b3 r hr)))))))⟩
        · obtain ⟨b6, rb6, hpcb6, hmb6, hrb6⟩ :=
            step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by rw [initBabaiAllCodeV2_length]; decide) hpcb5) hpcb5
              (by rw [hx5_b5, hx6_64, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          obtain ⟨b7, rb7, hpcb7, hmb7, hx5_b7, hrb7⟩ :=
            step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 43) (by rw [initBabaiAllCodeV2_length]; decide) hpcb6) hpcb6 (by decide)
          obtain ⟨b8, rb8, hpcb8, hmb8, hx14_b8, hrb8⟩ :=
            step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 44) (by rw [initBabaiAllCodeV2_length]; decide) hpcb7) hpcb7 (by decide)
          obtain ⟨b9, rb9, hpcb9, hmb9, hrb9⟩ :=
            step_j_ex (regions := regions) (fetch_of_slice hslice (k := 45) (by rw [initBabaiAllCodeV2_length]; decide) hpcb8) hpcb8
              (pcAt_jl myBase (by omega) (by decide) (by decide))
          have hx14_eq : b9.getReg .x14 = BitVec.ofNat 64 raw := by
            have h21 : b7.getReg .x21 = BitVec.ofNat 64 (sTopSq / 2 ^ 64) :=
              (hrb7 .x21 (by decide)).trans ((hrb6 .x21).trans ((hrb5 .x21 (by decide)).trans
                ((hrb4 .x21).trans ((hsav_b3 .x21 (by decide)).trans hx21))))
            have hsub5 : b7.getReg .x5 = BitVec.ofNat 64 (rsh - 64) := by
              rw [hx5_b7, hrb6 .x5, hx5_b5, hrb6 .x6, hx6_64]
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
            rw [hrb9 .x14, hx14_b8, h21, hsub5]
            apply BitVec.eq_of_toNat_eq
            have hraw_hi : raw = (sTopSq / 2 ^ 64) / 2 ^ (rsh - 64) := by
              rw [hraw_rsh, Nat.div_div_eq_div_mul, ← Nat.pow_add, show 64 + (rsh - 64) = rsh by omega]
            rw [BitVec.toNat_ushiftRight,
                bv64_toNat_eq (by rw [Nat.div_lt_iff_lt_mul (by decide)]; exact lt_of_lt_of_le hsTopLt (by decide)),
                bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega : rsh - 64 < 64),
                Nat.shiftRight_eq_div_pow, ← hraw_hi, bv64_toNat_eq (by omega)]
          exact ⟨b9, (GuardedRunsLe.of_exact ((((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8).thenDo rb9)).mono (by decide) (by decide),
            hpcb9, hmb9.trans (hmb8.trans (hmb7.trans (hmb6.trans hmb5s))),
            (hrb9 .x10).trans ((hrb8 .x10 (by decide)).trans ((hrb7 .x10 (by decide)).trans
              ((hrb6 .x10).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10).trans hx10_b3))))),
            hx14_eq, fun r hr => by
              have hne := isBabaiSaved_ne_s3Temps hr
              exact (hrb9 r).trans ((hrb8 r hne.2.2.2.2.2.2.2.1).trans ((hrb7 r hne.1).trans
                ((hrb6 r).trans ((hrb5 r hne.2.1).trans ((hrb4 r).trans (hsav_b3 r hr))))))⟩
      · obtain ⟨b4, rb4, hpcb4, hmb4, hrb4⟩ :=
          step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 38) (by rw [initBabaiAllCodeV2_length]; decide) hpcb3) hpcb3
            (by rw [hx5_rsh, hx6_128, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
        obtain ⟨b5, rb5, hpcb5, hmb5, hx14_b5, hrb5⟩ :=
          step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 39) (by rw [initBabaiAllCodeV2_length]; decide) hpcb4) hpcb4 (by decide)
        obtain ⟨b6, rb6, hpcb6, hmb6, hrb6⟩ :=
          step_j_ex (regions := regions) (fetch_of_slice hslice (k := 40) (by rw [initBabaiAllCodeV2_length]; decide) hpcb5) hpcb5
            (pcAt_jl myBase (by omega) (by decide) (by decide))
        have hraw0 : raw = 0 := by
          rw [hraw_rsh]; exact Nat.div_eq_of_lt (lt_of_lt_of_le hsTopLt (Nat.pow_le_pow_right (by decide) (by omega)))
        exact ⟨b6, (GuardedRunsLe.of_exact (((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6)).mono (by decide) (by decide),
          hpcb6, hmb6.trans (hmb5.trans (hmb4.trans hmb3s)),
          (hrb6 .x10).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10).trans hx10_b3)),
          by rw [hrb6 .x14, hx14_b5, sext12_zero, hraw0],
          fun r hr => (hrb6 r).trans ((hrb5 r (isBabaiSaved_ne_s3Temps hr).2.2.2.2.2.2.2.1).trans ((hrb4 r).trans (hsav_b3 r hr)))⟩
    · -- lshift branch [33..35] → 50 (`lhs ≤ rhs`)
      obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ :=
        step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by rw [initBabaiAllCodeV2_length]; decide) hpc9) hpc9
          (by rw [hx7_9eq, hx6_9, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
      obtain ⟨b2, rb2, hpcb2, hmb2, hx5_b2, hrb2⟩ :=
        step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by rw [initBabaiAllCodeV2_length]; decide) hpcb1) hpcb1 (by decide)
      obtain ⟨b3, rb3, hpcb3, hmb3, hx14_b3, hrb3⟩ :=
        step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 34) (by rw [initBabaiAllCodeV2_length]; decide) hpcb2) hpcb2 (by decide)
      obtain ⟨b4, rb4, hpcb4, hmb4, hrb4⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by rw [initBabaiAllCodeV2_length]; decide) hpcb3) hpcb3
          (pcAt_jl myBase (by omega) (by decide) (by decide))
      set delta := rhs - lhs
      have hraw_lsh : raw = sTopSq * 2 ^ delta := by
        have hr : rhs = delta + lhs := by omega
        change (sTopSq * 2 ^ rhs) / 2 ^ lhs = sTopSq * 2 ^ delta
        rw [hr, Nat.pow_add 2 delta lhs, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]
      have hsTop_small : sTopSq < 2 ^ 41 := by
        have h1 : 1 ≤ 2 ^ delta := Nat.one_le_two_pow
        have : sTopSq ≤ sTopSq * 2 ^ delta := Nat.le_mul_of_pos_right _ h1
        omega
      have hx14_eq : b4.getReg .x14 = BitVec.ofNat 64 raw := by
        have hdel : b2.getReg .x5 = BitVec.ofNat 64 delta := by
          rw [hx5_b2, hrb1 .x7, hx7_9eq, hrb1 .x6, hx6_9]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
        have h20 : b2.getReg .x20 = BitVec.ofNat 64 sTopSq := by
          rw [hrb2 .x20 (by decide), hrb1 .x20, hsav9 .x20 (by decide), hx20, Nat.mod_eq_of_lt (by omega)]
        by_cases hs0 : sTopSq = 0
        · have hraw0 : raw = 0 := by rw [hraw_lsh, hs0, Nat.zero_mul]
          rw [hrb4 .x14, hx14_b3, h20, hs0, hraw0]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, show (0#64).toNat = 0 from rfl, Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_mod]
        · have hdel41 : delta < 41 := by
            have hpow : 2 ^ delta < 2 ^ 41 :=
              lt_of_le_of_lt (by rw [hraw_lsh]; exact Nat.le_mul_of_pos_left _ (by omega)) hraw_lt
            exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
          rw [hrb4 .x14, hx14_b3, h20, hdel]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
              Nat.mod_eq_of_lt (by omega : delta < 64), Nat.shiftLeft_eq, ← hraw_lsh,
              Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega)]
      exact ⟨b4, (GuardedRunsLe.of_exact (((rb1.thenDo rb2).thenDo rb3).thenDo rb4)).mono (by decide) (by decide),
        hpcb4, hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hm9s))),
        (hrb4 .x10).trans ((hrb3 .x10 (by decide)).trans ((hrb2 .x10 (by decide)).trans ((hrb1 .x10).trans hx10_9))),
        hx14_eq, fun r hr => by
          have hne := isBabaiSaved_ne_s3Temps hr
          exact (hrb4 r).trans ((hrb3 r hne.2.2.2.2.2.2.2.1).trans ((hrb2 r hne.1).trans ((hrb1 r).trans (hsav9 r hr))))⟩
  obtain ⟨u50, rmid, hpc50, hm50, hx10_50, hx14_50, hsav50⟩ := hmid
  -- scale_361 [50..55] → 56:
  obtain ⟨c1, rc1, hpcc1, hmc1, hx5_c1, hrc1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 50) (by rw [initBabaiAllCodeV2_length]; decide) hpc50) hpc50 (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx14_c2, hrc2⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 51) (by rw [initBabaiAllCodeV2_length]; decide) hpcc1) hpcc1 (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx6_c3, hrc3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 52) (by rw [initBabaiAllCodeV2_length]; decide) hpcc2) hpcc2 (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx14_c4, hrc4⟩ :=
    step_divu_ex (regions := regions) (fetch_of_slice hslice (k := 53) (by rw [initBabaiAllCodeV2_length]; decide) hpcc3) hpcc3 (by decide)
  have hx14_div : c4.getReg .x14 = BitVec.ofNat 64 ((361 * raw) / 400) := by
    have hmul : c2.getReg .x14 = BitVec.ofNat 64 (361 * raw) := by
      rw [hx14_c2, hrc1 .x14 (by decide), hx14_50, hx5_c1, sext12_ofNat (by decide)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
          Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega)]; ring
    rw [hx14_c4, hrc3 .x14 (by decide), hmul, hx6_c3, sext12_ofNat (by decide)]
    unfold rv64_divu
    have h400 : (BitVec.ofNat 64 400 == 0#64) = false := by decide
    simp only [h400, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, bv64_toNat_eq (by omega), show (400#64).toNat = 400 from rfl,
        bv64_toNat_eq (by omega)]
  have hmc4s : c4.mem = st.mem := hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hm50)))
  have hx10_c4 : c4.getReg .x10 = BitVec.ofNat 64 (sb + babaiStateOff l) :=
    (hrc4 .x10 (by decide)).trans ((hrc3 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans ((hrc1 .x10 (by decide)).trans hx10_50)))
  have hsav_c4 : ∀ r, IsBabaiSaved r → c4.getReg r = st.getReg r := fun r hr => by
    have hne := isBabaiSaved_ne_s3Temps hr
    exact (hrc4 r hne.2.2.2.2.2.2.2.1).trans ((hrc3 r hne.2.1).trans
      ((hrc2 r hne.2.2.2.2.2.2.2.1).trans ((hrc1 r hne.1).trans (hsav50 r hr))))
  have hbd := levelCsSqModel_bounds hCap hdInfo.2
  have rc14 := ((rc1.thenDo rc2).thenDo rc3).thenDo rc4
  by_cases hnz : (361 * raw) / 400 ≠ 0
  · obtain ⟨c5, rc5, hpcc5, hmc5, hrc5⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 54) (by rw [initBabaiAllCodeV2_length]; decide) hpcc4) hpcc4
        (by rw [hx14_div, getReg_x0]; intro h; have := congrArg BitVec.toNat h
            rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; exact hnz this)
        (pcAt_br myBase (by omega) (by decide) (by decide))
    refine ⟨c5, (((GuardedRunsLe.of_exact r1_9).thenDo rmid).thenDo (GuardedRunsLe.of_exact (rc14.thenDo rc5))).mono
        (by decide) (by decide),
      hpcc5, hmc5.trans hmc4s, (hrc5 .x10).trans hx10_c4, ?_, hbd.1, hbd.2, fun r hr => (hrc5 r).trans (hsav_c4 r hr)⟩
    rw [hrc5 .x14, hx14_div]
    change BitVec.ofNat 64 ((361 * raw) / 400) = BitVec.ofNat 64 (max 1 ((361 * raw) / 400))
    congr 1; omega
  · obtain ⟨c5, rc5, hpcc5, hmc5, hrc5⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 54) (by rw [initBabaiAllCodeV2_length]; decide) hpcc4) hpcc4
        (by rw [hx14_div, show (361 * raw) / 400 = 0 by omega, getReg_x0])
    obtain ⟨c6, rc6, hpcc6, hmc6, hx14_c6, hrc6⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 55) (by rw [initBabaiAllCodeV2_length]; decide) hpcc5) hpcc5 (by decide)
    refine ⟨c6, (((GuardedRunsLe.of_exact r1_9).thenDo rmid).thenDo (GuardedRunsLe.of_exact ((rc14.thenDo rc5).thenDo rc6))).mono
        (by decide) (by decide),
      hpcc6, hmc6.trans (hmc5.trans hmc4s), (hrc6 .x10 (by decide)).trans ((hrc5 .x10).trans hx10_c4), ?_,
      hbd.1, hbd.2, fun r hr => (hrc6 r (isBabaiSaved_ne_s3Temps hr).2.2.2.2.2.2.2.1).trans ((hrc5 r).trans (hsav_c4 r hr))⟩
    rw [hx14_c6, sext12_ofNat (by decide)]
    change BitVec.ofNat 64 1 = BitVec.ofNat 64 (max 1 ((361 * raw) / 400))
    congr 1; omega

/-- Helper 3: Epilogue `[62..74] → ret` (`13` steps) restoring `ra, s0..s10`. -/
private theorem initBabaiAll_epilogue {regions : MemoryRegions} {image : Image}
    {myBase babaiInitBase savePtr ret : Nat} {sOrig sEnd : State}
    (hslice : SliceAt image myBase (initBabaiAllCodeV2 myBase babaiInitBase))
    (hSave : BufOk regions image savePtr 12 false)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hraOrig : sOrig.getReg .x1 = pcAt ret)
    (hpc : sEnd.pc = pcAt (myBase + 62))
    (hx26 : sEnd.getReg .x26 = BitVec.ofNat 64 savePtr)
    (hSaved :
      rdW sEnd (savePtr + 0) = sOrig.getReg .x1 ∧ rdW sEnd (savePtr + 8) = sOrig.getReg .x8 ∧
      rdW sEnd (savePtr + 16) = sOrig.getReg .x9 ∧ rdW sEnd (savePtr + 24) = sOrig.getReg .x18 ∧
      rdW sEnd (savePtr + 32) = sOrig.getReg .x19 ∧ rdW sEnd (savePtr + 40) = sOrig.getReg .x20 ∧
      rdW sEnd (savePtr + 48) = sOrig.getReg .x21 ∧ rdW sEnd (savePtr + 56) = sOrig.getReg .x22 ∧
      rdW sEnd (savePtr + 64) = sOrig.getReg .x23 ∧ rdW sEnd (savePtr + 72) = sOrig.getReg .x24 ∧
      rdW sEnd (savePtr + 80) = sOrig.getReg .x25 ∧ rdW sEnd (savePtr + 88) = sOrig.getReg .x26)
    (hOther : ∀ r, r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x27 → sEnd.getReg r = sOrig.getReg r) :
    ∃ sf : State, GuardedRuns regions image sEnd sf 13 13 ∧
      sf.pc = pcAt ret ∧ sf.mem = sEnd.mem ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = sOrig.getReg r) := by
  obtain ⟨u1, r1, hpc1, hm1, hx1_1, hr1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 62) (by rw [initBabaiAllCodeV2_length]; decide) hpc) hpc hSave (i := 0) (by decide)
      (by rw [hx26, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨u2, r2, hpc2, hm2, hx8_2, hr2⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 63) (by rw [initBabaiAllCodeV2_length]; decide) hpc1) hpc1 hSave (i := 1) (by decide)
      (by rw [hr1 .x26 (by decide), hx26, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u3, r3, hpc3, hm3, hx9_3, hr3⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 64) (by rw [initBabaiAllCodeV2_length]; decide) hpc2) hpc2 hSave (i := 2) (by decide)
      (by rw [hr2 .x26 (by decide), hr1 .x26 (by decide), hx26, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u4, r4, hpc4, hm4, hx18_4, hr4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 65) (by rw [initBabaiAllCodeV2_length]; decide) hpc3) hpc3 hSave (i := 3) (by decide)
      (by rw [hr3 .x26 (by decide), hr2 .x26 (by decide), hr1 .x26 (by decide), hx26, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u5, r5, hpc5, hm5, hx19_5, hr5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 66) (by rw [initBabaiAllCodeV2_length]; decide) hpc4) hpc4 hSave (i := 4) (by decide)
      (by rw [hr4 .x26 (by decide), hr3 .x26 (by decide), hr2 .x26 (by decide), hr1 .x26 (by decide), hx26, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u6, r6, hpc6, hm6, hx20_6, hr6⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 67) (by rw [initBabaiAllCodeV2_length]; decide) hpc5) hpc5 hSave (i := 5) (by decide)
      (by rw [hr5 .x26 (by decide), hr4 .x26 (by decide), hr3 .x26 (by decide), hr2 .x26 (by decide), hr1 .x26 (by decide), hx26, bv64_add_sext12_nat (by decide)]) (by decide)
  have hx26_6 : u6.getReg .x26 = BitVec.ofNat 64 savePtr :=
    (hr6 .x26 (by decide)).trans ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans
      ((hr3 .x26 (by decide)).trans ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans hx26)))))
  obtain ⟨u7, r7, hpc7, hm7, hx21_7, hr7⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 68) (by rw [initBabaiAllCodeV2_length]; decide) hpc6) hpc6 hSave (i := 6) (by decide)
      (by rw [hx26_6, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u8, r8, hpc8, hm8, hx22_8, hr8⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 69) (by rw [initBabaiAllCodeV2_length]; decide) hpc7) hpc7 hSave (i := 7) (by decide)
      (by rw [hr7 .x26 (by decide), hx26_6, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u9, r9, hpc9, hm9, hx23_9, hr9⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 70) (by rw [initBabaiAllCodeV2_length]; decide) hpc8) hpc8 hSave (i := 8) (by decide)
      (by rw [hr8 .x26 (by decide), hr7 .x26 (by decide), hx26_6, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u10, r10, hpc10, hm10, hx24_10, hr10⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 71) (by rw [initBabaiAllCodeV2_length]; decide) hpc9) hpc9 hSave (i := 9) (by decide)
      (by rw [hr9 .x26 (by decide), hr8 .x26 (by decide), hr7 .x26 (by decide), hx26_6, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u11, r11, hpc11, hm11, hx25_11, hr11⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 72) (by rw [initBabaiAllCodeV2_length]; decide) hpc10) hpc10 hSave (i := 10) (by decide)
      (by rw [hr10 .x26 (by decide), hr9 .x26 (by decide), hr8 .x26 (by decide), hr7 .x26 (by decide), hx26_6, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u12, r12, hpc12, hm12, hx26_12, hr12⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 73) (by rw [initBabaiAllCodeV2_length]; decide) hpc11) hpc11 hSave (i := 11) (by decide)
      (by rw [hr11 .x26 (by decide), hr10 .x26 (by decide), hr9 .x26 (by decide), hr8 .x26 (by decide), hr7 .x26 (by decide), hx26_6, bv64_add_sext12_nat (by decide)]) (by decide)
  have hm12_eq : u12.mem = sEnd.mem :=
    hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))
  have hra12 : u12.getReg .x1 = pcAt ret := by
    rw [hr12 .x1 (by decide), hr11 .x1 (by decide), hr10 .x1 (by decide), hr9 .x1 (by decide),
        hr8 .x1 (by decide), hr7 .x1 (by decide), hr6 .x1 (by decide), hr5 .x1 (by decide),
        hr4 .x1 (by decide), hr3 .x1 (by decide), hr2 .x1 (by decide), hx1_1, Nat.mul_zero, hSaved.1, hraOrig]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 74) (by rw [initBabaiAllCodeV2_length]; decide) hpc12) hpc12 hra12 hret
  have r1_12 := ((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12
  refine ⟨sf, r1_12.thenDo rf, hpcf, hmf.trans hm12_eq, fun r hr => ?_⟩
  rw [hrf r]
  unfold IsBabaiSaved at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [getReg_x0, getReg_x0]
  · exact hra12.trans hraOrig.symm
  · exact (hr12 .x2 (by decide)).trans ((hr11 .x2 (by decide)).trans ((hr10 .x2 (by decide)).trans ((hr9 .x2 (by decide)).trans ((hr8 .x2 (by decide)).trans ((hr7 .x2 (by decide)).trans ((hr6 .x2 (by decide)).trans ((hr5 .x2 (by decide)).trans ((hr4 .x2 (by decide)).trans ((hr3 .x2 (by decide)).trans ((hr2 .x2 (by decide)).trans ((hr1 .x2 (by decide)).trans (hOther .x2 (Or.inl rfl)))))))))))))
  · exact (hr12 .x3 (by decide)).trans ((hr11 .x3 (by decide)).trans ((hr10 .x3 (by decide)).trans ((hr9 .x3 (by decide)).trans ((hr8 .x3 (by decide)).trans ((hr7 .x3 (by decide)).trans ((hr6 .x3 (by decide)).trans ((hr5 .x3 (by decide)).trans ((hr4 .x3 (by decide)).trans ((hr3 .x3 (by decide)).trans ((hr2 .x3 (by decide)).trans ((hr1 .x3 (by decide)).trans (hOther .x3 (Or.inr (Or.inl rfl))))))))))))))
  · exact (hr12 .x4 (by decide)).trans ((hr11 .x4 (by decide)).trans ((hr10 .x4 (by decide)).trans ((hr9 .x4 (by decide)).trans ((hr8 .x4 (by decide)).trans ((hr7 .x4 (by decide)).trans ((hr6 .x4 (by decide)).trans ((hr5 .x4 (by decide)).trans ((hr4 .x4 (by decide)).trans ((hr3 .x4 (by decide)).trans ((hr2 .x4 (by decide)).trans ((hr1 .x4 (by decide)).trans (hOther .x4 (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
  · rw [hr12 .x8 (by decide), hr11 .x8 (by decide), hr10 .x8 (by decide), hr9 .x8 (by decide), hr8 .x8 (by decide), hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hx8_2]; unfold rdW MachineState.getMem; rw [hm1]; exact hSaved.2.1
  · rw [hr12 .x9 (by decide), hr11 .x9 (by decide), hr10 .x9 (by decide), hr9 .x9 (by decide), hr8 .x9 (by decide), hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hx9_3]; unfold rdW MachineState.getMem; rw [hm2, hm1]; exact hSaved.2.2.1
  · rw [hr12 .x18 (by decide), hr11 .x18 (by decide), hr10 .x18 (by decide), hr9 .x18 (by decide), hr8 .x18 (by decide), hr7 .x18 (by decide), hr6 .x18 (by decide), hr5 .x18 (by decide), hx18_4]; unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]; exact hSaved.2.2.2.1
  · rw [hr12 .x19 (by decide), hr11 .x19 (by decide), hr10 .x19 (by decide), hr9 .x19 (by decide), hr8 .x19 (by decide), hr7 .x19 (by decide), hr6 .x19 (by decide), hx19_5]; unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1]; exact hSaved.2.2.2.2.1
  · rw [hr12 .x20 (by decide), hr11 .x20 (by decide), hr10 .x20 (by decide), hr9 .x20 (by decide), hr8 .x20 (by decide), hr7 .x20 (by decide), hx20_6]; unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1]; exact hSaved.2.2.2.2.2.1
  · rw [hr12 .x21 (by decide), hr11 .x21 (by decide), hr10 .x21 (by decide), hr9 .x21 (by decide), hr8 .x21 (by decide), hx21_7]; unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hSaved.2.2.2.2.2.2.1
  · rw [hr12 .x22 (by decide), hr11 .x22 (by decide), hr10 .x22 (by decide), hr9 .x22 (by decide), hx22_8]; unfold rdW MachineState.getMem; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hSaved.2.2.2.2.2.2.2.1
  · rw [hr12 .x23 (by decide), hr11 .x23 (by decide), hr10 .x23 (by decide), hx23_9]; unfold rdW MachineState.getMem; rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hSaved.2.2.2.2.2.2.2.2.1
  · rw [hr12 .x24 (by decide), hr11 .x24 (by decide), hx24_10]; unfold rdW MachineState.getMem; rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hSaved.2.2.2.2.2.2.2.2.2.1
  · rw [hr12 .x25 (by decide), hx25_11]; unfold rdW MachineState.getMem; rw [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hSaved.2.2.2.2.2.2.2.2.2.2.1
  · rw [hx26_12]; unfold rdW MachineState.getMem; rw [hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hSaved.2.2.2.2.2.2.2.2.2.2.2
  · exact (hr12 .x27 (by decide)).trans ((hr11 .x27 (by decide)).trans ((hr10 .x27 (by decide)).trans ((hr9 .x27 (by decide)).trans ((hr8 .x27 (by decide)).trans ((hr7 .x27 (by decide)).trans ((hr6 .x27 (by decide)).trans ((hr5 .x27 (by decide)).trans ((hr4 .x27 (by decide)).trans ((hr3 .x27 (by decide)).trans ((hr2 .x27 (by decide)).trans ((hr1 .x27 (by decide)).trans (hOther .x27 (Or.inr (Or.inr (Or.inr rfl)))))))))))))))

/-- **Exact Specification of `initBabaiAllCodeV2`:**
Initializes `BabaiState` for ALL `1 ≤ l ≤ L_f` (`11` Light / `13` Heavy) at `sb + babaiStateOff l`,
modifying ONLY `[sb + OFF_BABAI_STATES, sb + OFF_BABAI_STATES + 14 * BABAI_STATE_STRIDE) ∪ [savePtr, savePtr + 96)`,
preserving ALL `IsBabaiSaved` registers + `x1`! -/
theorem initBabaiAll_spec {regions : MemoryRegions} {image : Image}
    {myBase babaiInitBase sb k sTopSq dShift savePtr ret : Nat} {isHeavy : Bool}
    {M : Fin k → Fin k → Int} {D : Fin k → Nat} {s : State}
    (hslice : SliceAt image myBase (initBabaiAllCodeV2 myBase babaiInitBase))
    (hBabai : SliceAt image babaiInitBase babaiInitCode)
    (hBaseSmall : myBase < 2 ^ 17 ∧ babaiInitBase < 2 ^ 17)
    (hsbLt : sb + REGION_B_OFF + REGION_B_BYTES < 2 ^ 63)
    (hBabaiBuf : ∀ l, 1 ≤ l → l ≤ towerLevels isHeavy → BufOk regions image (sb + babaiStateOff l) (stateWords k) true)
    (hMuBuf : BufOk regions image (sb + OFF_MU_BABAI) (k * k) false)
    (hDBuf : BufOk regions image (sb + OFF_D_BABAI) k false)
    (hDesc : BufOk regions image (levelHeaderAddr sb) LEVEL_TABLE_WORDS false)
    (hSave : BufOk regions image savePtr 12 true)
    (hSaveAddr : sb + OFF_TRIAL_SCALARS ≤ savePtr ∧ savePtr + 96 ≤ sb + OFF_TOWER_STACK + 0x1000)
    (hk40 : 40 ≤ k) (hk65 : k ≤ 65)
    (hM_mem : ∀ r j : Fin k, r < j → (rdW s (sb + OFF_MU_BABAI + 8 * (j.val * k + r.val))).toInt = M j r)
    (hM_bounds : ∀ j r : Fin k, r < j → -(2 ^ 63 : Int) ≤ M j r ∧ M j r < 2 ^ 63)
    (hD_mem : ∀ j : Fin k, rdW s (sb + OFF_D_BABAI + 8 * j.val) = BitVec.ofNat 64 (D j))
    (hD_bounds : ∀ j : Fin k, 0 < D j ∧ D j < 2 ^ 42)
    (hHdr : LevelHeaderValid s sb k isHeavy)
    (hSlots : ∀ l, 1 ≤ l → l ≤ towerLevels isHeavy → LevelSlotValid s sb k isHeavy l)
    (hsTopLt : sTopSq < 2 ^ 124) (hdShiftLt : dShift < 2 ^ 20)
    (hCap : (2 * (sTopSq * 2 ^ 352)) / 2 ^ dShift < 2 ^ 41)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt myBase) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (levelHeaderAddr sb))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (sb + OFF_MU_BABAI))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (sb + OFF_D_BABAI))
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 k)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (sTopSq % 2 ^ 64))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (sTopSq / 2 ^ 64))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 dShift)
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 savePtr) :
    let Lf := towerLevels isHeavy
    ∃ sf : State,
      GuardedRunsLe regions image s sf
        (Lf * (initCycles k + 32) + 36) (Lf * (initCycles k + 36) + 36) ∧
      sf.pc = pcAt ret ∧
      MemExcept s sf (fun a =>
        (sb + OFF_BABAI_STATES ≤ a ∧ a < sb + OFF_BABAI_STATES + 14 * BABAI_STATE_STRIDE) ∨
        (savePtr ≤ a ∧ a < savePtr + 96)) ∧
      (∀ l, 1 ≤ l → l ≤ Lf →
        let d := towerLevelDesc k isHeavy l
        let csSq := levelCsSqModel sTopSq dShift Lf (towerTopShift isHeavy) l d.shift
        StateValid sf (sb + babaiStateOff l) (initParams M D csSq)) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) := by
  set Lf := towerLevels isHeavy
  have hLfLe : Lf ≤ 13 := by cases isHeavy <;> decide
  have hLfPos : 1 ≤ Lf := by cases isHeavy <;> decide
  have hStateBytes : stateBytes k ≤ BABAI_STATE_STRIDE := by
    unfold stateBytes stateWords triWords BABAI_STATE_STRIDE
    have hkk : k * (k - 1) ≤ 65 * 64 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hDisjSaveDesc : savePtr + 96 ≤ levelHeaderAddr sb ∨ levelHeaderAddr sb + LEVEL_TABLE_BYTES ≤ savePtr := by
    have := hSaveAddr.1; unfold OFF_TRIAL_SCALARS levelHeaderAddr OFF_LEVEL_DESC LEVEL_TABLE_BYTES at *; omega
  obtain ⟨s1, rPro, hpc23, hmoPro, hSav0, hSav1, hSav2, hSav3, hSav4, hSav5, hSav6, hSav7, hSav8,
      hSav9, hSav10, hSav11, hx8_1, hx9_1, hx18_1, hx19_1, hx20_1, hx21_1, hx22_1, hx23_1, hx24_1,
      hx25_1, hx26_1, hOth1⟩ :=
    initBabaiAll_prologue (regions := regions) hslice hDesc hSave hDisjSaveDesc hHdr hpc
      hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx17
  let W : Nat → Prop := fun a =>
    (sb + OFF_BABAI_STATES ≤ a ∧ a < sb + OFF_BABAI_STATES + 14 * BABAI_STATE_STRIDE) ∨
    (savePtr ≤ a ∧ a < savePtr + 96)
  have hDisjW_Mu : ∀ a, sb + OFF_MU_BABAI ≤ a → a < sb + OFF_MU_BABAI + 8 * (k * k) → ¬W a := by
    intro a ha1 ha2; dsimp only [W]; have := hSaveAddr.1
    unfold OFF_BABAI_STATES BABAI_STATE_STRIDE OFF_MU_BABAI OFF_TRIAL_SCALARS at *
    have hkk : k * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hDisjW_D : ∀ a, sb + OFF_D_BABAI ≤ a → a < sb + OFF_D_BABAI + 8 * k → ¬W a := by
    intro a ha1 ha2; dsimp only [W]; have := hSaveAddr.1
    unfold OFF_BABAI_STATES BABAI_STATE_STRIDE OFF_D_BABAI OFF_TRIAL_SCALARS at *; omega
  have hDisjW_Desc : ∀ a, levelHeaderAddr sb ≤ a → a < levelHeaderAddr sb + LEVEL_TABLE_BYTES → ¬W a := by
    intro a ha1 ha2; dsimp only [W]; have := hSaveAddr.1
    unfold OFF_BABAI_STATES BABAI_STATE_STRIDE levelHeaderAddr OFF_LEVEL_DESC LEVEL_TABLE_BYTES OFF_TRIAL_SCALARS at *; omega
  let Inv : Nat → State → Prop := fun idx st =>
    st.pc = (if idx < Lf then pcAt (myBase + 23) else pcAt (myBase + 62)) ∧
    MemExcept s st W ∧
    (∀ a, savePtr ≤ a → a < savePtr + 96 → rdW st a = rdW s1 a) ∧
    (∀ l, 1 ≤ l → l ≤ idx →
      StateValid st (sb + babaiStateOff l)
        (initParams M D (levelCsSqModel sTopSq dShift Lf (towerTopShift isHeavy) l (towerLevelDesc k isHeavy l).shift))) ∧
    st.getReg .x8 = BitVec.ofNat 64 (levelHeaderAddr sb) ∧
    st.getReg .x9 = BitVec.ofNat 64 (sb + OFF_MU_BABAI) ∧
    st.getReg .x18 = BitVec.ofNat 64 (sb + OFF_D_BABAI) ∧
    st.getReg .x19 = BitVec.ofNat 64 k ∧
    st.getReg .x20 = BitVec.ofNat 64 (sTopSq % 2 ^ 64) ∧
    st.getReg .x21 = BitVec.ofNat 64 (sTopSq / 2 ^ 64) ∧
    st.getReg .x22 = BitVec.ofNat 64 dShift ∧
    st.getReg .x23 = BitVec.ofNat 64 Lf ∧
    st.getReg .x24 = BitVec.ofNat 64 (towerTopShift isHeavy) ∧
    st.getReg .x25 = BitVec.ofNat 64 (idx + 1) ∧
    st.getReg .x26 = BitVec.ofNat 64 savePtr ∧
    (∀ r, r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x27 → st.getReg r = s.getReg r)
  obtain ⟨sEnd, rLoop, hInvEnd⟩ :=
    loop_iter_le (regions := regions) (image := image) (Inv := Inv)
      (cSt := initCycles k + 32) (cCy := initCycles k + 36) Lf
      (fun idx hidx st ⟨hpct, hmet, hsave_t, hvalid_t, hx8t, hx9t, hx18t, hx19t, hx20t, hx21t,
          hx22t, hx23t, hx24t, hx25t, hx26t, hotht⟩ => by
        set l := idx + 1
        have hl1 : 1 ≤ l := by omega
        have hlLe : l ≤ Lf := by omega
        have hpc23t : st.pc = pcAt (myBase + 23) := by simpa only [hidx, ↓reduceIte] using hpct
        have hSlot_t : LevelSlotValid st sb k isHeavy l := by
          have hs0 := hSlots l hl1 hlLe
          have hrd : ∀ off, off < 64 → rdW st (levelSlotAddr sb l + off) = rdW s (levelSlotAddr sb l + off) := fun off hoff =>
            hmet _ (by unfold levelSlotAddr OFF_LEVEL_DESC LEVEL_DESC_STRIDE REGION_B_OFF REGION_B_BYTES at *; omega)
              (hDisjW_Desc _ (by unfold levelHeaderAddr levelSlotAddr LEVEL_DESC_STRIDE; omega)
                (by unfold levelHeaderAddr levelSlotAddr LEVEL_DESC_STRIDE LEVEL_TABLE_BYTES; omega))
          refine ⟨(hrd 0 (by decide)).trans hs0.1, (hrd 8 (by decide)).trans hs0.2.1,
            (hrd 16 (by decide)).trans hs0.2.2.1, (hrd 24 (by decide)).trans hs0.2.2.2.1,
            (hrd 32 (by decide)).trans hs0.2.2.2.2.1, (hrd 40 (by decide)).trans hs0.2.2.2.2.2.1,
            (hrd 48 (by decide)).trans hs0.2.2.2.2.2.2.1, (hrd 56 (by decide)).trans hs0.2.2.2.2.2.2.2⟩
        obtain ⟨u, ru, hpc56, hmu, hx10u, hx14u, hcsPos, hcsLt, hsavu⟩ :=
          initBabaiAll_compCsSq (regions := regions) hslice hDesc hk40 hk65 hl1 hlLe hSlot_t
            hsTopLt hdShiftLt hCap hpc23t hx8t hx20t hx21t hx22t hx23t hx24t hx25t
        obtain ⟨v1, rv1, hpc57, hm57, hx11_1, hr57⟩ :=
          step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 56) (by rw [initBabaiAllCodeV2_length]; decide) hpc56) hpc56 (by decide)
        obtain ⟨v2, rv2, hpc58, hm58, hx12_2, hr58⟩ :=
          step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 57) (by rw [initBabaiAllCodeV2_length]; decide) hpc57) hpc57 (by decide)
        obtain ⟨v3, rv3, hpc59, hm59, hx13_3, hr59⟩ :=
          step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 58) (by rw [initBabaiAllCodeV2_length]; decide) hpc58) hpc58 (by decide)
        obtain ⟨v4, rv4, hpcJal, hm60, hx1_4, hr60⟩ :=
          step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 59) (by rw [initBabaiAllCodeV2_length]; decide) hpc59) hpc59
            (pcAt_jl_small (by omega) (by omega) (by omega)) (by decide)
        have hmv4 : v4.mem = st.mem := hm60.trans (hm59.trans (hm58.trans (hm57.trans hmu)))
        have hsav4 : ∀ r, IsBabaiSaved r → r ≠ .x1 → v4.getReg r = st.getReg r := fun r hr hne1 => by
          have hne := isBabaiSaved_ne_s3Temps hr
          exact (hr60 r hne1).trans ((hr59 r hne.2.2.2.2.2.2.1).trans
            ((hr58 r hne.2.2.2.2.2.1).trans ((hr57 r hne.2.2.2.2.1).trans (hsavu r hr))))
        set csSq := levelCsSqModel sTopSq dShift Lf (towerTopShift isHeavy) l (towerLevelDesc k isHeavy l).shift
        have hDisjMu : sb + OFF_MU_BABAI + 8 * (k * k) ≤ sb + babaiStateOff l ∨
            sb + babaiStateOff l + stateBytes k ≤ sb + OFF_MU_BABAI := by
          right; unfold babaiStateOff OFF_BABAI_STATES BABAI_STATE_STRIDE OFF_MU_BABAI at *; omega
        have hDisjD : sb + OFF_D_BABAI + 8 * k ≤ sb + babaiStateOff l ∨
            sb + babaiStateOff l + stateBytes k ≤ sb + OFF_D_BABAI := by
          right; unfold babaiStateOff OFF_BABAI_STATES BABAI_STATE_STRIDE OFF_D_BABAI at *; omega
        obtain ⟨w, rw_, hpc60, _, hmow, hsavw, hsvw⟩ :=
          babaiInit_spec (regions := regions) (image := image) (M := M) (D := D)
            (csSq := csSq) (ret := myBase + 60)
            hBabai (by omega) (hBabaiBuf l hl1 hlLe) hMuBuf hDBuf hDisjMu hDisjD
            (by omega) (by omega) hcsPos (by omega)
            (fun j => by
              have : rdW v4 (sb + OFF_D_BABAI + 8 * j.val) = rdW st (sb + OFF_D_BABAI + 8 * j.val) := by
                unfold rdW MachineState.getMem; rw [hmv4]
              rw [this, hmet _ (by unfold OFF_D_BABAI REGION_B_OFF REGION_B_BYTES at *; have := j.isLt; omega)
                (hDisjW_D _ (by omega) (by have := j.isLt; omega))]
              exact hD_mem j)
            hD_bounds
            hM_bounds
            (fun r j hrj => by
              have : rdW v4 (sb + OFF_MU_BABAI + 8 * (j.val * k + r.val)) =
                  rdW st (sb + OFF_MU_BABAI + 8 * (j.val * k + r.val)) := by unfold rdW MachineState.getMem; rw [hmv4]
              have hidx_lt : j.val * k + r.val < k * k := by
                have hj := j.isLt; have hr := r.isLt
                have h1 : j.val * k + r.val < (j.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]; omega
                exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right k (by omega))
              have hkk : k * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) (by omega)
              rw [this, hmet _ (by unfold OFF_MU_BABAI REGION_B_OFF REGION_B_BYTES at *; omega)
                (hDisjW_Mu _ (by omega) (by omega))]
              exact hM_mem r j hrj)
            hpcJal (hx1_4.trans (by congr 1))
            ((hr60 .x10 (by decide)).trans ((hr59 .x10 (by decide)).trans ((hr58 .x10 (by decide)).trans ((hr57 .x10 (by decide)).trans hx10u))))
            ((hr60 .x11 (by decide)).trans ((hr59 .x11 (by decide)).trans ((hr58 .x11 (by decide)).trans (hx11_1.trans ((hsavu .x9 (by decide)).trans hx9t)))))
            ((hr60 .x12 (by decide)).trans ((hr59 .x12 (by decide)).trans (hx12_2.trans ((hr57 .x18 (by decide)).trans ((hsavu .x18 (by decide)).trans hx18t)))))
            ((hr60 .x13 (by decide)).trans (hx13_3.trans ((hr58 .x19 (by decide)).trans ((hr57 .x19 (by decide)).trans ((hsavu .x19 (by decide)).trans hx19t)))))
            ((hr60 .x14 (by decide)).trans ((hr59 .x14 (by decide)).trans ((hr58 .x14 (by decide)).trans ((hr57 .x14 (by decide)).trans hx14u))))
        obtain ⟨w1, rw1, hpc61, hmw1, hx25_w1, hrw1⟩ :=
          step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 60) (by rw [initBabaiAllCodeV2_length]; decide) hpc60) hpc60 (by decide)
        have hx25_eq : w1.getReg .x25 = BitVec.ofNat 64 (idx + 2) := by
          rw [hx25_w1, hsavw .x25 (by decide), hsav4 .x25 (by decide) (by decide), hx25t, bv64_add_sext12_nat (by decide)]
        have hx23_w1 : w1.getReg .x23 = BitVec.ofNat 64 Lf :=
          (hrw1 .x23 (by decide)).trans ((hsavw .x23 (by decide)).trans ((hsav4 .x23 (by decide) (by decide)).trans hx23t))
        have hme_w : MemExcept s w W := by
          intro a ha hnW
          have hdisj_l : a < sb + babaiStateOff l ∨ sb + babaiStateOff l + stateBytes k ≤ a := by
            by_contra h; apply hnW; left
            unfold babaiStateOff OFF_BABAI_STATES BABAI_STATE_STRIDE at *; omega
          rw [hmow a ha hdisj_l]; have : rdW v4 a = rdW st a := by unfold rdW MachineState.getMem; rw [hmv4]
          rw [this]; exact hmet a ha hnW
        have hsave_w : ∀ a, savePtr ≤ a → a < savePtr + 96 → rdW w a = rdW s1 a := fun a ha1 ha2 => by
          have hdisj_l : a < sb + babaiStateOff l ∨ sb + babaiStateOff l + stateBytes k ≤ a := by
            right; have := hSaveAddr.1; unfold babaiStateOff OFF_BABAI_STATES BABAI_STATE_STRIDE OFF_TRIAL_SCALARS at *; omega
          rw [hmow a (by have := hSaveAddr.2; unfold OFF_TOWER_STACK REGION_B_OFF REGION_B_BYTES at *; omega) hdisj_l]
          have : rdW v4 a = rdW st a := by unfold rdW MachineState.getMem; rw [hmv4]
          rw [this]; exact hsave_t a ha1 ha2
        have hvalid_w : ∀ j, 1 ≤ j → j ≤ idx + 1 →
            StateValid w (sb + babaiStateOff j)
              (initParams M D (levelCsSqModel sTopSq dShift Lf (towerTopShift isHeavy) j (towerLevelDesc k isHeavy j).shift)) := by
          intro j hj1 hjle
          by_cases hjeq : j = idx + 1
          · subst hjeq; exact hsvw
          · have hjprev : j ≤ idx := by omega
            have hsv_prev := hvalid_t j hj1 hjprev
            have hdisj_jl : ∀ addr, sb + babaiStateOff j ≤ addr → addr < sb + babaiStateOff j + stateBytes k →
                rdW w addr = rdW st addr := fun addr ha1 ha2 => by
              have hd : addr < sb + babaiStateOff l ∨ sb + babaiStateOff l + stateBytes k ≤ addr := by
                left; unfold babaiStateOff BABAI_STATE_STRIDE at *; omega
              rw [hmow addr (by unfold babaiStateOff OFF_BABAI_STATES BABAI_STATE_STRIDE REGION_B_OFF REGION_B_BYTES at *; omega) hd]
              unfold rdW MachineState.getMem; rw [hmv4]
            exact hsv_prev.of_mem_eq fun i hi =>
              hdisj_jl _ (by omega) (by unfold stateBytes; omega)
        have hpre := (ru.thenDo (GuardedRunsLe.of_exact (((rv1.thenDo rv2).thenDo rv3).thenDo rv4))).thenDo
          (rw_.thenDo (GuardedRunsLe.of_exact rw1))
        have hkeep_w1 : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x25 → w1.getReg r = st.getReg r := fun r hr h1 h25 =>
          (hrw1 r h25).trans ((hsavw r hr).trans (hsav4 r hr h1))
        by_cases hnext : idx + 1 < Lf
        · obtain ⟨w2, rw2, hpc62, hmw2, hrw2⟩ :=
            step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 61) (by rw [initBabaiAllCodeV2_length]; decide) hpc61) hpc61
              (by rw [hx23_w1, hx25_eq, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
              (pcAt_br myBase (by omega) (by decide) (by decide))
          have hmw2_w : w2.mem = w.mem := hmw2.trans hmw1
          refine ⟨w2, (hpre.thenDo (GuardedRunsLe.of_exact rw2)).mono (by omega) (by omega),
            by split_ifs with h; exact hpc62; exact absurd hnext h,
            hme_w.trans (MemExcept.of_mem_eq hmw2_w _),
            fun a ha1 ha2 => by have : rdW w2 a = rdW w a := by unfold rdW MachineState.getMem; rw [hmw2_w]
                                rw [this]; exact hsave_w a ha1 ha2,
            fun j hj1 hjle => stateValid_of_mem_eq (hvalid_w j hj1 hjle) hmw2_w,
            (hrw2 .x8).trans ((hkeep_w1 .x8 (by decide) (by decide) (by decide)).trans hx8t),
            (hrw2 .x9).trans ((hkeep_w1 .x9 (by decide) (by decide) (by decide)).trans hx9t),
            (hrw2 .x18).trans ((hkeep_w1 .x18 (by decide) (by decide) (by decide)).trans hx18t),
            (hrw2 .x19).trans ((hkeep_w1 .x19 (by decide) (by decide) (by decide)).trans hx19t),
            (hrw2 .x20).trans ((hkeep_w1 .x20 (by decide) (by decide) (by decide)).trans hx20t),
            (hrw2 .x21).trans ((hkeep_w1 .x21 (by decide) (by decide) (by decide)).trans hx21t),
            (hrw2 .x22).trans ((hkeep_w1 .x22 (by decide) (by decide) (by decide)).trans hx22t),
            (hrw2 .x23).trans hx23_w1,
            (hrw2 .x24).trans ((hkeep_w1 .x24 (by decide) (by decide) (by decide)).trans hx24t),
            (hrw2 .x25).trans hx25_eq,
            (hrw2 .x26).trans ((hkeep_w1 .x26 (by decide) (by decide) (by decide)).trans hx26t),
            fun r hr => by
              have hsav_r : IsBabaiSaved r ∧ r ≠ .x1 ∧ r ≠ .x25 := by rcases hr with rfl | rfl | rfl | rfl <;> decide
              exact (hrw2 r).trans ((hkeep_w1 r hsav_r.1 hsav_r.2.1 hsav_r.2.2).trans (hotht r hr))⟩
        · obtain ⟨w2, rw2, hpc62, hmw2, hrw2⟩ :=
            step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 61) (by rw [initBabaiAllCodeV2_length]; decide) hpc61) hpc61
              (by rw [hx23_w1, hx25_eq, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          have hmw2_w : w2.mem = w.mem := hmw2.trans hmw1
          refine ⟨w2, (hpre.thenDo (GuardedRunsLe.of_exact rw2)).mono (by omega) (by omega),
            by split_ifs with h; exact absurd h hnext; exact hpc62,
            hme_w.trans (MemExcept.of_mem_eq hmw2_w _),
            fun a ha1 ha2 => by have : rdW w2 a = rdW w a := by unfold rdW MachineState.getMem; rw [hmw2_w]
                                rw [this]; exact hsave_w a ha1 ha2,
            fun j hj1 hjle => stateValid_of_mem_eq (hvalid_w j hj1 hjle) hmw2_w,
            (hrw2 .x8).trans ((hkeep_w1 .x8 (by decide) (by decide) (by decide)).trans hx8t),
            (hrw2 .x9).trans ((hkeep_w1 .x9 (by decide) (by decide) (by decide)).trans hx9t),
            (hrw2 .x18).trans ((hkeep_w1 .x18 (by decide) (by decide) (by decide)).trans hx18t),
            (hrw2 .x19).trans ((hkeep_w1 .x19 (by decide) (by decide) (by decide)).trans hx19t),
            (hrw2 .x20).trans ((hkeep_w1 .x20 (by decide) (by decide) (by decide)).trans hx20t),
            (hrw2 .x21).trans ((hkeep_w1 .x21 (by decide) (by decide) (by decide)).trans hx21t),
            (hrw2 .x22).trans ((hkeep_w1 .x22 (by decide) (by decide) (by decide)).trans hx22t),
            (hrw2 .x23).trans hx23_w1,
            (hrw2 .x24).trans ((hkeep_w1 .x24 (by decide) (by decide) (by decide)).trans hx24t),
            (hrw2 .x25).trans hx25_eq,
            (hrw2 .x26).trans ((hkeep_w1 .x26 (by decide) (by decide) (by decide)).trans hx26t),
            fun r hr => by
              have hsav_r : IsBabaiSaved r ∧ r ≠ .x1 ∧ r ≠ .x25 := by rcases hr with rfl | rfl | rfl | rfl <;> decide
              exact (hrw2 r).trans ((hkeep_w1 r hsav_r.1 hsav_r.2.1 hsav_r.2.2).trans (hotht r hr))⟩)
      ⟨by simp only [show 0 < Lf by omega, ↓reduceIte]; exact hpc23,
       fun a ha hnW => hmoPro a ha (by by_contra h; apply hnW; right; omega),
       fun _ _ _ => rfl, fun _ h1 h0 => absurd (le_trans h1 h0) (by decide),
       hx8_1, hx9_1, hx18_1, hx19_1, hx20_1, hx21_1, hx22_1, hx23_1, hx24_1, hx25_1, hx26_1, hOth1⟩
  rcases hInvEnd with ⟨hpcEnd, hmeEnd, hsaveEnd, hvalidEnd, _, _, _, _, _, _, _, _, _, _, hx26End, hothEnd⟩
  have hpc62 : sEnd.pc = pcAt (myBase + 62) := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpcEnd
  obtain ⟨sf, rEpi, hpcf, hmf, hsavf⟩ :=
    initBabaiAll_epilogue (regions := regions) hslice hSave.toRead hret hra hpc62 hx26End
      ⟨(hsaveEnd _ (by omega) (by omega)).trans hSav0, (hsaveEnd _ (by omega) (by omega)).trans hSav1,
       (hsaveEnd _ (by omega) (by omega)).trans hSav2, (hsaveEnd _ (by omega) (by omega)).trans hSav3,
       (hsaveEnd _ (by omega) (by omega)).trans hSav4, (hsaveEnd _ (by omega) (by omega)).trans hSav5,
       (hsaveEnd _ (by omega) (by omega)).trans hSav6, (hsaveEnd _ (by omega) (by omega)).trans hSav7,
       (hsaveEnd _ (by omega) (by omega)).trans hSav8, (hsaveEnd _ (by omega) (by omega)).trans hSav9,
       (hsaveEnd _ (by omega) (by omega)).trans hSav10, (hsaveEnd _ (by omega) (by omega)).trans hSav11⟩
      hothEnd
  exact ⟨sf, (((GuardedRunsLe.of_exact rPro).thenDo rLoop).thenDo (GuardedRunsLe.of_exact rEpi)).mono
      (by omega) (by omega),
    hpcf, hmeEnd.trans (MemExcept.of_mem_eq hmf _),
    fun l hl1 hlLe => stateValid_of_mem_eq (hvalidEnd l hl1 hlLe) hmf, hsavf⟩


end Submission.Tower
