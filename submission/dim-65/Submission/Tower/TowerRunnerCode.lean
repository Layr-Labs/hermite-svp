import Submission.Tower.Layout
import Submission.Tower.Tier1GuardCode
import Submission.Tower.FlagHashCode
import Submission.Tower.OneSlotCode
import Submission.Tower.FifoCode
import Submission.Tower.Step3CheckCode
import Submission.Klein.KleinSpec

/-!
# Parameterized Multi-Cycle DGS Tower Runner (`TowerRunnerCode`, `B3, B5`)

100% relocatable 280-instruction (`1,120`-byte) RV64IM runner supporting BOTH Light
(`L_f = 11`, `[5, 6]`, `C = 88`, `slotWords = 8`, `topShift = 2`) and Heavy
(`L_f = 13`, `[4, 4, 5]`, `C = 80`, `slotWords = 10`, `topShift = 3`) towers in ONE shared
codebase (zero hardcoded PCs, zero `DIVU`/`REMU`, zero `by simp`, preserves ALL `IsCalleeSaved`):

## Code Layout inside `towerRunnerCode (myBase : Nat) (B : TowerBases)` (`280` instrs):
- `TOWER_OFF_HASH = 0` (`7` instrs): `towerHashCurCode` — tail-calls `B.flagHash` using level desc.
- `TOWER_OFF_STORE = 7` (`16` instrs): `towerStoreVecCode` — `vecRShift` → `B3` `tier1Guard` → `babaiEncode`.
- `TOWER_OFF_COMBINE = 23` (`20` instrs): `towerCombineVecCode` — `babaiDecode` → `vecLShift` → `vecAvg`.
- `TOWER_OFF_SUPPLY_ONE = 43` (`35` instrs): `towerFifoSupplyOneCode` — single FIFO Supply draw + push + store.
- `TOWER_OFF_SAMPLE = 78` (`85` instrs): `towerSampleCode` — recursive `sample(lvl, dstPtr)` for `2 ≤ lvl ≤ L_f + 1`
  (tail-calls `B.klein` at `lvl > L_f`; 1-slot loop for `4 ≤ lvl ≤ L_f`; `r_fifo = 2` Two-Stream FIFO for `lvl ∈ {2, 3}`).
- `TOWER_OFF_RUN = 163` (`117` instrs): `towerRunCode` — runs `B5` Supply-only warmup on Level 3, then Level 2,
  then `n1Outer × n1Inner` Level-1 consumer draws feeding `B.step3Check`!

## Unpacked Level Descriptor ABI at `sb + OFF_LEVEL_DESC` (`0x462000`, `14 × 64 = 896` B):
- **Slot 0 (`+0..56`, run header):** `L_f, fifoCap, slotWords, topShift, warmupDraws_2, warmupDraws_3, n1Outer, n1Inner`.
- **Slot `l` (`1 ≤ l ≤ L_f`, at `+64 * l`):** `metaPtr, dataPtr, flagTblPtr, babaiStPtr, shift, cShift, loBits, hiStart`.

This module defines `TowerBases`, `towerRunnerCode`, encodability, and proves the exact deterministic
specs of the 3 leaf helpers (`towerHashCur_spec`, `towerStoreVec_spec`, `towerCombineVec_spec`).
The `RandCps` recursive tower & full run theorems live in `Submission.Tower.TowerRunnerSpec`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai Submission.Klein

-- =====================================================================
-- Section 1: Relocatable `TowerBases` & Offsets
-- =====================================================================

/-- Instruction-index base table (relative to `0x1000`) of all leaf routines called by `towerRunnerCode`. -/
structure TowerBases where
  klein       : Nat
  flagHash    : Nat
  oneSlotMeta : Nat
  vecAvg      : Nat
  fifoPush    : Nat
  fifoPop     : Nat
  fifoSlotPtr : Nat
  vecRShift   : Nat
  vecLShift   : Nat
  tier1Guard  : Nat
  babaiEncode : Nat
  babaiDecode : Nat
  step3Check  : Nat
  deriving DecidableEq, Repr

/-- Every external callee is properly placed in `image` and within `±2^{17}` instructions (`< 512 KiB`). -/
structure TowerBases.SlicesOk (image : Image) (B : TowerBases) : Prop where
  hKlein       : SliceAt image B.klein kleinNDCode
  hFlagHash    : SliceAt image B.flagHash flagHashCode
  hOneSlotMeta : SliceAt image B.oneSlotMeta oneSlotMetaCheckSetCode
  hVecAvg      : SliceAt image B.vecAvg vecAvgCode
  hFifoPush    : SliceAt image B.fifoPush fifoPushMetaCode
  hFifoPop     : SliceAt image B.fifoPop fifoPopMetaCode
  hFifoSlotPtr : SliceAt image B.fifoSlotPtr fifoSlotPtrCode
  hVecRShift   : SliceAt image B.vecRShift vecRShiftCode
  hVecLShift   : SliceAt image B.vecLShift vecLShiftCode
  hTier1Guard  : SliceAt image B.tier1Guard tier1GuardCode
  hBabaiEncode : SliceAt image B.babaiEncode babaiEncodeCode
  hBabaiDecode : SliceAt image B.babaiDecode babaiDecodeCode
  hStep3Check  : SliceAt image B.step3Check step3CheckCode
  hSmall       : B.klein < 2 ^ 17 ∧ B.flagHash < 2 ^ 17 ∧ B.oneSlotMeta < 2 ^ 17 ∧
                 B.vecAvg < 2 ^ 17 ∧ B.fifoPush < 2 ^ 17 ∧ B.fifoPop < 2 ^ 17 ∧
                 B.fifoSlotPtr < 2 ^ 17 ∧ B.vecRShift < 2 ^ 17 ∧ B.vecLShift < 2 ^ 17 ∧
                 B.tier1Guard < 2 ^ 17 ∧ B.babaiEncode < 2 ^ 17 ∧ B.babaiDecode < 2 ^ 17 ∧
                 B.step3Check < 2 ^ 17

def TOWER_OFF_HASH       : Nat := 0
def TOWER_OFF_STORE      : Nat := 7
def TOWER_OFF_COMBINE    : Nat := 23
def TOWER_OFF_SUPPLY_ONE : Nat := 43
def TOWER_OFF_SAMPLE     : Nat := 78
def TOWER_OFF_RUN        : Nat := 163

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

theorem pcAt_jl_abs {src tgt : Nat} (hsrc : src < 2 ^ 18) (htgt : tgt < 2 ^ 18) :
    pcAt src + signExtend21 (relJalOff src tgt) = pcAt tgt := by
  have h := pcAt_add_signExtend21_rel (base := 0) (fromIdx := src) (toIdx := tgt) (by omega) (by omega)
  simpa only [Nat.zero_add] using h

-- =====================================================================
-- Section 2: Relocatable RV64IM Code Blocks (`280` Instrs Total)
-- =====================================================================

/-- Block 0 (`TOWER_OFF_HASH = 0`, 7 instrs): tail-call `B.flagHash` using level descriptor at `s2 (x18)`. -/
def towerHashCurCode (myBase : Nat) (B : TowerBases) : List Instruction :=
  [ .base (.ADDI .x11 .x10 (0 : BitVec 12))                                    -- 0: a1 = wPtr
  , .base (.LD   .x10 .x18 (BitVec.ofNat 12 16))                               -- 1: a0 = flagTblPtr
  , .base (.ADDI .x12 .x25 (0 : BitVec 12))                                    -- 2: a2 = m
  , .base (.LD   .x13 .x18 (BitVec.ofNat 12 40))                               -- 3: a3 = cShift
  , .base (.LD   .x14 .x18 (BitVec.ofNat 12 48))                               -- 4: a4 = loBits
  , .base (.LD   .x15 .x18 (BitVec.ofNat 12 56))                               -- 5: a5 = hiStart
  , .base (.JAL  .x0  (relJalOff (myBase + TOWER_OFF_HASH + 6) B.flagHash))    -- 6: tail-call flagHash
  ]

/-- Block 1 (`TOWER_OFF_STORE = 7`, 16 instrs): `vecRShift` → `B3` `tier1Guard` → `babaiEncode`. -/
def towerStoreVecCode (myBase : Nat) (B : TowerBases) : List Instruction :=
  [ .base (.SD   .x20 .x1  (0 : BitVec 12))                                    -- 0:  save ra
  , .base (.SD   .x20 .x11 (BitVec.ofNat 12 8))                                -- 1:  save slotPtr
  , .base (.ADDI .x11 .x19 (BitVec.ofNat 12 1280))                             -- 2:  a1 = wShift
  , .base (.ADDI .x12 .x25 (0 : BitVec 12))                                    -- 3:  a2 = m
  , .base (.LD   .x13 .x18 (BitVec.ofNat 12 32))                               -- 4:  a3 = shift_m
  , .base (.JAL  .x1  (relJalOff (myBase + TOWER_OFF_STORE + 5) B.vecRShift))  -- 5:  vecRShift
  , .base (.ADDI .x10 .x19 (BitVec.ofNat 12 1280))                             -- 6:  a0 = wShift
  , .base (.ADDI .x11 .x25 (0 : BitVec 12))                                    -- 7:  a1 = m
  , .base (.JAL  .x1  (relJalOff (myBase + TOWER_OFF_STORE + 8) B.tier1Guard)) -- 8:  B3 tier1Guard
  , .base (.BEQ  .x10 .x0  (relBranchOff 9 14))                                -- 9:  if 0 goto done (a0=0)
  , .base (.LD   .x10 .x18 (BitVec.ofNat 12 24))                               -- 10: a0 = babaiStPtr
  , .base (.ADDI .x11 .x19 (BitVec.ofNat 12 1280))                             -- 11: a1 = wShift
  , .base (.LD   .x12 .x20 (BitVec.ofNat 12 8))                                -- 12: a2 = slotPtr
  , .base (.JAL  .x1  (relJalOff (myBase + TOWER_OFF_STORE + 13) B.babaiEncode)) -- 13: babaiEncode
  , .base (.LD   .x1  .x20 (0 : BitVec 12))                                    -- 14: done: restore ra
  , .base (.JALR .x0  .x1  (0 : BitVec 12))                                    -- 15: ret
  ]

/-- Block 2 (`TOWER_OFF_COMBINE = 23`, 20 instrs): `babaiDecode` → `vecLShift` → `vecAvg`. -/
def towerCombineVecCode (myBase : Nat) (B : TowerBases) : List Instruction :=
  [ .base (.SD   .x20 .x1  (0 : BitVec 12))                                    -- 0:  save ra
  , .base (.SD   .x20 .x10 (BitVec.ofNat 12 8))                                -- 1:  save wInPtr
  , .base (.SD   .x20 .x12 (BitVec.ofNat 12 16))                               -- 2:  save dstPtr
  , .base (.LD   .x10 .x18 (BitVec.ofNat 12 24))                               -- 3:  a0 = babaiStPtr (a1=slotPtr)
  , .base (.ADDI .x12 .x19 (BitVec.ofNat 12 1920))                             -- 4:  a2 = wDec
  , .base (.JAL  .x1  (relJalOff (myBase + TOWER_OFF_COMBINE + 5) B.babaiDecode)) -- 5: babaiDecode
  , .base (.BEQ  .x10 .x0  (relBranchOff 6 18))                                -- 6:  if 0 goto done (a0=0)
  , .base (.ADDI .x10 .x19 (BitVec.ofNat 12 1920))                             -- 7:  a0 = wDec
  , .base (.ADDI .x11 .x19 (BitVec.ofNat 12 1920))                             -- 8:  a1 = wDec (in-place)
  , .base (.ADDI .x12 .x25 (0 : BitVec 12))                                    -- 9:  a2 = m
  , .base (.LD   .x13 .x18 (BitVec.ofNat 12 32))                               -- 10: a3 = shift_m
  , .base (.JAL  .x1  (relJalOff (myBase + TOWER_OFF_COMBINE + 11) B.vecLShift)) -- 11: vecLShift
  , .base (.LD   .x10 .x20 (BitVec.ofNat 12 8))                                -- 12: a0 = wInPtr
  , .base (.ADDI .x11 .x19 (BitVec.ofNat 12 1920))                             -- 13: a1 = wDec
  , .base (.LD   .x12 .x20 (BitVec.ofNat 12 16))                               -- 14: a2 = dstPtr
  , .base (.ADDI .x13 .x25 (0 : BitVec 12))                                    -- 15: a3 = m
  , .base (.JAL  .x1  (relJalOff (myBase + TOWER_OFF_COMBINE + 16) B.vecAvg))  -- 16: vecAvg
  , .base (.ADDI .x10 .x0  (BitVec.ofNat 12 1))                                -- 17: a0 = 1
  , .base (.LD   .x1  .x20 (0 : BitVec 12))                                    -- 18: done: restore ra
  , .base (.JALR .x0  .x1  (0 : BitVec 12))                                    -- 19: ret
  ]

/-- Block 3 (`TOWER_OFF_SUPPLY_ONE = 43`, 35 instrs): single FIFO Supply draw from `s0 + 1` → push → encode. -/
def towerFifoSupplyOneCode (myBase : Nat) (B : TowerBases) : List Instruction :=
  [ .base (.SD   .x20 .x1  (0 : BitVec 12))                                    -- 0:  save ra
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x468))                                 -- 1:  0x468000
  , .base (.ADD  .x5  .x27 .x5)                                                -- 2:  sb + OFF_VEC_SCRATCH
  , .base (.SLLI .x6  .x8  (9 : BitVec 6))                                     -- 3:  512 * lvl
  , .base (.SLLI .x7  .x8  (7 : BitVec 6))                                     -- 4:  128 * lvl
  , .base (.ADD  .x6  .x6  .x7)                                                -- 5:  640 * lvl
  , .base (.ADD  .x11 .x5  .x6)                                                -- 6:  a1 = wCur[lvl]
  , .base (.SD   .x20 .x11 (BitVec.ofNat 12 8))                                -- 7:  save wCur[lvl]
  , .base (.ADDI .x20 .x20 (BitVec.ofNat 12 32))                               -- 8:  push 32B frame
  , .base (.ADDI .x10 .x8  (BitVec.ofNat 12 1))                                -- 9:  a0 = lvl + 1
  , .base (.JAL  .x1  (relJalOff (TOWER_OFF_SUPPLY_ONE + 10) TOWER_OFF_SAMPLE)) -- 10: sample(lvl+1, wCur[lvl])
  , .base (.BEQ  .x10 .x0  (relBranchOff 11 32))                               -- 11: if abort goto ret_pop (a0=0)
  , .base (.LD   .x10 .x20 (BitVec.ofInt 12 (-24)))                            -- 12: a0 = wCur[lvl]
  , .base (.JAL  .x1  (relJalOff (TOWER_OFF_SUPPLY_ONE + 13) TOWER_OFF_HASH))  -- 13: a0 = coset c
  , .base (.SD   .x20 .x10 (BitVec.ofInt 12 (-16)))                            -- 14: save c
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))                                    -- 15: a1 = c
  , .base (.LD   .x10 .x18 (0 : BitVec 12))                                    -- 16: a0 = metaPtr
  , .base (.ADDI .x12 .x24 (0 : BitVec 12))                                    -- 17: a2 = curEpoch
  , .base (.ADDI .x13 .x22 (0 : BitVec 12))                                    -- 18: a3 = fifoCap
  , .base (.JAL  .x1  (relJalOff (myBase + TOWER_OFF_SUPPLY_ONE + 19) B.fifoPush)) -- 19: fifoPushMeta
  , .base (.BEQ  .x10 .x0  (relBranchOff 20 31))                               -- 20: full → drop cleanly (ret_ok)
  , .base (.ADDI .x13 .x11 (0 : BitVec 12))                                    -- 21: a3 = slotIdx
  , .base (.LD   .x10 .x18 (BitVec.ofNat 12 8))                                -- 22: a0 = dataPtr
  , .base (.LD   .x11 .x20 (BitVec.ofInt 12 (-16)))                            -- 23: a1 = c
  , .base (.ADDI .x12 .x22 (0 : BitVec 12))                                    -- 24: a2 = fifoCap
  , .base (.ADDI .x14 .x21 (0 : BitVec 12))                                    -- 25: a4 = slotWords
  , .base (.JAL  .x1  (relJalOff (myBase + TOWER_OFF_SUPPLY_ONE + 26) B.fifoSlotPtr)) -- 26: a0 = slotPtr
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))                                    -- 27: a1 = slotPtr
  , .base (.LD   .x10 .x20 (BitVec.ofInt 12 (-24)))                            -- 28: a0 = wCur[lvl]
  , .base (.JAL  .x1  (relJalOff (TOWER_OFF_SUPPLY_ONE + 29) TOWER_OFF_STORE)) -- 29: towerStoreVec
  , .base (.JAL  .x0  (relJalOff 30 32))                                       -- 30: goto ret_pop (a0=0/1)
  , .base (.ADDI .x10 .x0  (BitVec.ofNat 12 1))                                -- 31: ret_ok: a0 = 1
  , .base (.ADDI .x20 .x20 (BitVec.ofInt 12 (-32)))                            -- 32: ret_pop: pop 32B frame
  , .base (.LD   .x1  .x20 (0 : BitVec 12))                                    -- 33: restore ra
  , .base (.JALR .x0  .x1  (0 : BitVec 12))                                    -- 34: ret
  ]

/-- Block 4 (`TOWER_OFF_SAMPLE = 78`, 85 instrs): recursive `sample(lvl, dstPtr)` for `2 ≤ lvl ≤ L_f + 1`. -/
def towerSampleCode (myBase : Nat) (B : TowerBases) : List Instruction :=
  [ .base (.BLTU .x23 .x10 (relBranchOff 0 80))                                -- 0:  if L_f < lvl goto klein (80)
  , .base (.SD   .x20 .x1  (0 : BitVec 12))                                    -- 1:  save ra
  , .base (.SD   .x20 .x8  (BitVec.ofNat 12 8))                                -- 2:  save s0
  , .base (.SD   .x20 .x9  (BitVec.ofNat 12 16))                               -- 3:  save s1
  , .base (.SD   .x20 .x18 (BitVec.ofNat 12 24))                               -- 4:  save s2
  , .base (.ADDI .x8  .x10 (0 : BitVec 12))                                    -- 5:  s0 = lvl
  , .base (.ADDI .x9  .x11 (0 : BitVec 12))                                    -- 6:  s1 = dstPtr
  , .base (.SLLI .x5  .x8  (6 : BitVec 6))                                     -- 7:  64 * lvl
  , .base (.ADD  .x18 .x26 .x5)                                                -- 8:  s2 = descBase + 64 * lvl
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x468))                                 -- 9:  0x468000
  , .base (.ADD  .x5  .x27 .x5)                                                -- 10: sb + OFF_VEC_SCRATCH
  , .base (.SLLI .x6  .x8  (9 : BitVec 6))                                     -- 11: 512 * lvl
  , .base (.SLLI .x7  .x8  (7 : BitVec 6))                                     -- 12: 128 * lvl
  , .base (.ADD  .x6  .x6  .x7)                                                -- 13: 640 * lvl
  , .base (.ADD  .x5  .x5  .x6)                                                -- 14: wCur[lvl]
  , .base (.SD   .x20 .x5  (BitVec.ofNat 12 32))                               -- 15: save wCur[lvl]
  , .base (.ADDI .x20 .x20 (BitVec.ofNat 12 48))                               -- 16: push 48B frame
  , .base (.ADDI .x5  .x0  (BitVec.ofNat 12 3))                                -- 17: 3
  , .base (.BLTU .x8  .x5  (relBranchOff 18 50))                               -- 18: if lvl < 3 goto fifo (50)
  -- 1-slot loop [19..49]:
  , .base (.ADDI .x10 .x8  (BitVec.ofNat 12 1))                                -- 19: a0 = lvl + 1
  , .base (.LD   .x11 .x20 (BitVec.ofInt 12 (-16)))                            -- 20: a1 = wCur[lvl]
  , .base (.JAL  .x1  (relJalOff (TOWER_OFF_SAMPLE + 21) TOWER_OFF_SAMPLE))    -- 21: sample(lvl+1, wCur[lvl])
  , .base (.BEQ  .x10 .x0  (relBranchOff 22 74))                               -- 22: if abort goto pop_ret (74)
  , .base (.LD   .x10 .x20 (BitVec.ofInt 12 (-16)))                            -- 23: a0 = wCur[lvl]
  , .base (.JAL  .x1  (relJalOff (TOWER_OFF_SAMPLE + 24) TOWER_OFF_HASH))      -- 24: a0 = coset c
  , .base (.SD   .x20 .x10 (BitVec.ofInt 12 (-8)))                             -- 25: save c at sp-8
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))                                    -- 26: a1 = c
  , .base (.LD   .x10 .x18 (0 : BitVec 12))                                    -- 27: a0 = metaPtr
  , .base (.SLLI .x12 .x24 (1 : BitVec 6))                                     -- 28: 2 * curEpoch
  , .base (.ORI  .x12 .x12 (BitVec.ofNat 12 1))                                -- 29: occTag16
  , .base (.JAL  .x1  (relJalOff (myBase + TOWER_OFF_SAMPLE + 30) B.oneSlotMeta)) -- 30: oneSlotMetaCheckSet
  , .base (.SD   .x20 .x10 (0 : BitVec 12))                                    -- 31: stash hit flag at sp+0
  , .base (.LD   .x10 .x18 (BitVec.ofNat 12 8))                                -- 32: a0 = dataPtr
  , .base (.LD   .x11 .x20 (BitVec.ofInt 12 (-8)))                             -- 33: a1 = c
  , .base (.ADDI .x12 .x0  (BitVec.ofNat 12 1))                                -- 34: cap = 1
  , .base (.ADDI .x13 .x0  (0 : BitVec 12))                                    -- 35: slotIdx = 0
  , .base (.ADDI .x14 .x21 (0 : BitVec 12))                                    -- 36: slotWords
  , .base (.JAL  .x1  (relJalOff (myBase + TOWER_OFF_SAMPLE + 37) B.fifoSlotPtr)) -- 37: a0 = slotPtr
  , .base (.LD   .x5  .x20 (0 : BitVec 12))                                    -- 38: reload hit flag
  , .base (.BNE  .x5  .x0  (relBranchOff 39 45))                               -- 39: if hit goto oneslot_hit (45)
  -- oneslot_miss [40..44]:
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))                                    -- 40: a1 = slotPtr
  , .base (.LD   .x10 .x20 (BitVec.ofInt 12 (-16)))                            -- 41: a0 = wCur[lvl]
  , .base (.JAL  .x1  (relJalOff (TOWER_OFF_SAMPLE + 42) TOWER_OFF_STORE))     -- 42: towerStoreVec
  , .base (.BNE  .x10 .x0  (relBranchOff 43 19))                               -- 43: if ok goto oneslot_loop (19)
  , .base (.JAL  .x0  (relJalOff 44 74))                                       -- 44: abort → pop_ret (74)
  -- oneslot_hit [45..49] (shared by fifo_case!):
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))                                    -- 45: a1 = slotPtr
  , .base (.LD   .x10 .x20 (BitVec.ofInt 12 (-16)))                            -- 46: a0 = wCur[lvl]
  , .base (.ADDI .x12 .x9  (0 : BitVec 12))                                    -- 47: a2 = dstPtr
  , .base (.JAL  .x1  (relJalOff (TOWER_OFF_SAMPLE + 48) TOWER_OFF_COMBINE))   -- 48: towerCombineVec
  , .base (.JAL  .x0  (relJalOff 49 74))                                       -- 49: goto pop_ret (74)
  -- fifo_case [50..73] (r_fifo = 2 Supply + 1 Demand):
  , .base (.JAL  .x1  (relJalOff (TOWER_OFF_SAMPLE + 50) TOWER_OFF_SUPPLY_ONE)) -- 50: Supply #1
  , .base (.BEQ  .x10 .x0  (relBranchOff 51 74))                               -- 51: if abort goto pop_ret (74)
  , .base (.JAL  .x1  (relJalOff (TOWER_OFF_SAMPLE + 52) TOWER_OFF_SUPPLY_ONE)) -- 52: Supply #2
  , .base (.BEQ  .x10 .x0  (relBranchOff 53 74))                               -- 53: if abort goto pop_ret (74)
  , .base (.ADDI .x10 .x8  (BitVec.ofNat 12 1))                                -- 54: a0 = lvl + 1
  , .base (.LD   .x11 .x20 (BitVec.ofInt 12 (-16)))                            -- 55: a1 = wCur[lvl]
  , .base (.JAL  .x1  (relJalOff (TOWER_OFF_SAMPLE + 56) TOWER_OFF_SAMPLE))    -- 56: Demand draw
  , .base (.BEQ  .x10 .x0  (relBranchOff 57 74))                               -- 57: if abort goto pop_ret (74)
  , .base (.LD   .x10 .x20 (BitVec.ofInt 12 (-16)))                            -- 58: a0 = wCur[lvl]
  , .base (.JAL  .x1  (relJalOff (TOWER_OFF_SAMPLE + 59) TOWER_OFF_HASH))      -- 59: a0 = coset c
  , .base (.SD   .x20 .x10 (BitVec.ofInt 12 (-8)))                             -- 60: save c at sp-8
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))                                    -- 61: a1 = c
  , .base (.LD   .x10 .x18 (0 : BitVec 12))                                    -- 62: a0 = metaPtr
  , .base (.ADDI .x12 .x24 (0 : BitVec 12))                                    -- 63: a2 = curEpoch
  , .base (.ADDI .x13 .x22 (0 : BitVec 12))                                    -- 64: a3 = fifoCap
  , .base (.JAL  .x1  (relJalOff (myBase + TOWER_OFF_SAMPLE + 65) B.fifoPop))  -- 65: fifoPopMeta
  , .base (.BEQ  .x10 .x0  (relBranchOff 66 74))                               -- 66: B5 underflow → pop_ret (a0=0)
  , .base (.ADDI .x13 .x11 (0 : BitVec 12))                                    -- 67: a3 = slotIdx
  , .base (.LD   .x10 .x18 (BitVec.ofNat 12 8))                                -- 68: a0 = dataPtr
  , .base (.LD   .x11 .x20 (BitVec.ofInt 12 (-8)))                             -- 69: a1 = c
  , .base (.ADDI .x12 .x22 (0 : BitVec 12))                                    -- 70: a2 = fifoCap
  , .base (.ADDI .x14 .x21 (0 : BitVec 12))                                    -- 71: a4 = slotWords
  , .base (.JAL  .x1  (relJalOff (myBase + TOWER_OFF_SAMPLE + 72) B.fifoSlotPtr)) -- 72: a0 = slotPtr
  , .base (.JAL  .x0  (relJalOff 73 45))                                       -- 73: share oneslot_hit (45)
  -- pop_ret [74..79]:
  , .base (.ADDI .x20 .x20 (BitVec.ofInt 12 (-48)))                            -- 74: pop 48B frame
  , .base (.LD   .x1  .x20 (0 : BitVec 12))                                    -- 75: restore ra
  , .base (.LD   .x8  .x20 (BitVec.ofNat 12 8))                                -- 76: restore s0
  , .base (.LD   .x9  .x20 (BitVec.ofNat 12 16))                               -- 77: restore s1
  , .base (.LD   .x18 .x20 (BitVec.ofNat 12 24))                               -- 78: restore s2
  , .base (.JALR .x0  .x1  (0 : BitVec 12))                                    -- 79: ret
  -- klein_case [80..84]:
  , .base (.ADDI .x12 .x11 (0 : BitVec 12))                                    -- 80: a2 = dstPtr
  , .base (.ADDI .x10 .x27 (0 : BitVec 12))                                    -- 81: a0 = sb
  , .base (.ADDI .x11 .x25 (0 : BitVec 12))                                    -- 82: a1 = m
  , .base (.LD   .x13 .x26 (BitVec.ofNat 12 24))                               -- 83: a3 = topShift
  , .base (.JAL  .x0  (relJalOff (myBase + TOWER_OFF_SAMPLE + 84) B.klein))    -- 84: tail-call KleinND
  ]

/-- Block 5 (`TOWER_OFF_RUN = 163`, 117 instrs): full trial tower runner (`B5` Lvl 3/2 warmup + Lvl 1 loop).
Calling convention: `a0 = m`, `a1 = k`, `a2 = outPtr`, `a3 = curEpoch`, `s11 (x27) = sb`, `ra = ret`.
Returns `a0 = 1` (short vector written to `outPtr`), `0` (clean exhaustion), or `2` (hard abort → HALT `.failure`). -/
def towerRunCode (myBase : Nat) (B : TowerBases) : List Instruction :=
  -- Prologue [0..26]:
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0x467))                                 -- 0:  0x467000
  , .base (.ADD  .x5  .x27 .x5)                                                -- 1:  frameBase = sb + OFF_TOWER_STACK
  , .base (.SD   .x5  .x1  (0 : BitVec 12))                                    -- 2:  save ra
  , .base (.SD   .x5  .x8  (BitVec.ofNat 12 8))                                -- 3:  save s0
  , .base (.SD   .x5  .x9  (BitVec.ofNat 12 16))                               -- 4:  save s1
  , .base (.SD   .x5  .x18 (BitVec.ofNat 12 24))                               -- 5:  save s2
  , .base (.SD   .x5  .x19 (BitVec.ofNat 12 32))                               -- 6:  save s3
  , .base (.SD   .x5  .x20 (BitVec.ofNat 12 40))                               -- 7:  save s4
  , .base (.SD   .x5  .x21 (BitVec.ofNat 12 48))                               -- 8:  save s5
  , .base (.SD   .x5  .x22 (BitVec.ofNat 12 56))                               -- 9:  save s6
  , .base (.SD   .x5  .x23 (BitVec.ofNat 12 64))                               -- 10: save s7
  , .base (.SD   .x5  .x24 (BitVec.ofNat 12 72))                               -- 11: save s8
  , .base (.SD   .x5  .x25 (BitVec.ofNat 12 80))                               -- 12: save s9
  , .base (.SD   .x5  .x26 (BitVec.ofNat 12 88))                               -- 13: save s10
  , .base (.SD   .x5  .x11 (BitVec.ofNat 12 96))                               -- 14: save k
  , .base (.SD   .x5  .x12 (BitVec.ofNat 12 104))                              -- 15: save outPtr
  , .base (.ADDI .x20 .x5  (BitVec.ofNat 12 128))                              -- 16: s4 (sp_tower) = frameBase + 128
  , .base (.ADDI .x25 .x10 (0 : BitVec 12))                                    -- 17: s9 = m
  , .base (.ADDI .x24 .x13 (0 : BitVec 12))                                    -- 18: s8 = curEpoch
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x462))                                 -- 19: 0x462000
  , .base (.ADD  .x26 .x27 .x5)                                                -- 20: s10 = descBase = sb + OFF_LEVEL_DESC
  , .base (.LD   .x23 .x26 (0 : BitVec 12))                                    -- 21: s7 = L_f
  , .base (.LD   .x22 .x26 (BitVec.ofNat 12 8))                                -- 22: s6 = fifoCap
  , .base (.LD   .x21 .x26 (BitVec.ofNat 12 16))                               -- 23: s5 = slotWords
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x46A))                                 -- 24: 0x46A000
  , .base (.ADD  .x5  .x27 .x5)                                                -- 25: sb + 0x46A000
  , .base (.ADDI .x19 .x5  (BitVec.ofNat 12 0x300))                            -- 26: s3 = sb + OFF_W_TMP1
  -- Phase 1: Level 3 Supply-Only Warmup [27..36]:
  , .base (.ADDI .x8  .x0  (BitVec.ofNat 12 3))                                -- 27: s0 = 3
  , .base (.ADDI .x18 .x26 (BitVec.ofNat 12 192))                              -- 28: s2 = descBase + 64*3
  , .base (.LD   .x5  .x26 (BitVec.ofNat 12 40))                               -- 29: cnt = warmupDraws_3
  , .base (.BEQ  .x5  .x0  (relBranchOff 30 37))                               -- 30: if cnt == 0 goto warm2
  , .base (.SD   .x20 .x5  (BitVec.ofInt 12 (-16)))                            -- 31: save cnt
  , .base (.JAL  .x1  (relJalOff (TOWER_OFF_RUN + 32) TOWER_OFF_SUPPLY_ONE))   -- 32: towerFifoSupplyOne
  , .base (.BEQ  .x10 .x0  (relBranchOff 33 102))                              -- 33: if abort goto ret_abort (102)
  , .base (.LD   .x5  .x20 (BitVec.ofInt 12 (-16)))                            -- 34: reload cnt
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))                             -- 35: cnt -= 1
  , .base (.BNE  .x5  .x0  (relBranchOff 36 31))                               -- 36: if cnt != 0 goto 31
  -- Phase 2: Level 2 Supply-Only Warmup [37..46]:
  , .base (.ADDI .x8  .x0  (BitVec.ofNat 12 2))                                -- 37: s0 = 2
  , .base (.ADDI .x18 .x26 (BitVec.ofNat 12 128))                              -- 38: s2 = descBase + 64*2
  , .base (.LD   .x5  .x26 (BitVec.ofNat 12 32))                               -- 39: cnt = warmupDraws_2
  , .base (.BEQ  .x5  .x0  (relBranchOff 40 47))                               -- 40: if cnt == 0 goto lvl1
  , .base (.SD   .x20 .x5  (BitVec.ofInt 12 (-16)))                            -- 41: save cnt
  , .base (.JAL  .x1  (relJalOff (TOWER_OFF_RUN + 42) TOWER_OFF_SUPPLY_ONE))   -- 42: towerFifoSupplyOne
  , .base (.BEQ  .x10 .x0  (relBranchOff 43 102))                              -- 43: if abort goto ret_abort (102)
  , .base (.LD   .x5  .x20 (BitVec.ofInt 12 (-16)))                            -- 44: reload cnt
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))                             -- 45: cnt -= 1
  , .base (.BNE  .x5  .x0  (relBranchOff 46 41))                               -- 46: if cnt != 0 goto 41
  -- Phase 3: Level 1 Consumer Loop [47..99]:
  , .base (.ADDI .x8  .x0  (BitVec.ofNat 12 1))                                -- 47: s0 = 1
  , .base (.ADDI .x18 .x26 (BitVec.ofNat 12 64))                               -- 48: s2 = descBase + 64*1
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x468))                                 -- 49: 0x468000
  , .base (.ADD  .x9  .x27 .x5)                                                -- 50: s1 = wCur[0]
  , .base (.LD   .x5  .x26 (BitVec.ofNat 12 48))                               -- 51: outer = n1Outer
  , .base (.BEQ  .x5  .x0  (relBranchOff 52 100))                              -- 52: if 0 goto ret_exhaust (100)
  , .base (.SD   .x20 .x5  (BitVec.ofInt 12 (-16)))                            -- 53: outer_loop: save outer
  , .base (.LD   .x5  .x26 (BitVec.ofNat 12 56))                               -- 54: inner = n1Inner
  , .base (.BEQ  .x5  .x0  (relBranchOff 55 97))                               -- 55: if 0 goto outer_next (97)
  , .base (.SD   .x20 .x5  (BitVec.ofInt 12 (-8)))                             -- 56: inner_loop: save inner
  , .base (.ADDI .x10 .x0  (BitVec.ofNat 12 2))                                -- 57: lvl = 2
  , .base (.ADDI .x11 .x9  (BitVec.ofNat 12 640))                              -- 58: dstPtr = wCur[1]
  , .base (.JAL  .x1  (relJalOff (TOWER_OFF_RUN + 59) TOWER_OFF_SAMPLE))       -- 59: sample(2, wCur[1])
  , .base (.BEQ  .x10 .x0  (relBranchOff 60 102))                              -- 60: if abort goto ret_abort (102)
  , .base (.ADDI .x10 .x9  (BitVec.ofNat 12 640))                              -- 61: a0 = wCur[1]
  , .base (.JAL  .x1  (relJalOff (TOWER_OFF_RUN + 62) TOWER_OFF_HASH))         -- 62: a0 = coset c
  , .base (.SD   .x20 .x10 (0 : BitVec 12))                                    -- 63: stash c at sp+0
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))                                    -- 64: a1 = c
  , .base (.LD   .x10 .x18 (0 : BitVec 12))                                    -- 65: a0 = metaPtr_1
  , .base (.SLLI .x12 .x24 (1 : BitVec 6))                                     -- 66: 2 * curEpoch
  , .base (.ORI  .x12 .x12 (BitVec.ofNat 12 1))                                -- 67: occTag16
  , .base (.JAL  .x1  (relJalOff (myBase + TOWER_OFF_RUN + 68) B.oneSlotMeta)) -- 68: oneSlotMetaCheckSet
  , .base (.SD   .x20 .x10 (BitVec.ofNat 12 8))                                -- 69: stash hit at sp+8
  , .base (.LD   .x10 .x18 (BitVec.ofNat 12 8))                                -- 70: a0 = dataPtr_1
  , .base (.LD   .x11 .x20 (0 : BitVec 12))                                    -- 71: a1 = c
  , .base (.ADDI .x12 .x0  (BitVec.ofNat 12 1))                                -- 72: cap = 1
  , .base (.ADDI .x13 .x0  (0 : BitVec 12))                                    -- 73: slotIdx = 0
  , .base (.ADDI .x14 .x21 (0 : BitVec 12))                                    -- 74: slotWords
  , .base (.JAL  .x1  (relJalOff (myBase + TOWER_OFF_RUN + 75) B.fifoSlotPtr)) -- 75: a0 = slotPtr
  , .base (.LD   .x5  .x20 (BitVec.ofNat 12 8))                                -- 76: reload hit
  , .base (.BNE  .x5  .x0  (relBranchOff 77 83))                               -- 77: if hit goto lvl1_hit (83)
  -- lvl1_miss [78..82]:
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))                                    -- 78: a1 = slotPtr
  , .base (.ADDI .x10 .x9  (BitVec.ofNat 12 640))                              -- 79: a0 = wCur[1]
  , .base (.JAL  .x1  (relJalOff (TOWER_OFF_RUN + 80) TOWER_OFF_STORE))        -- 80: towerStoreVec
  , .base (.BEQ  .x10 .x0  (relBranchOff 81 102))                              -- 81: if abort goto ret_abort (102)
  , .base (.JAL  .x0  (relJalOff 82 94))                                       -- 82: goto inner_next (94)
  -- lvl1_hit [83..93]:
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))                                    -- 83: a1 = slotPtr
  , .base (.ADDI .x10 .x9  (BitVec.ofNat 12 640))                              -- 84: a0 = wCur[1]
  , .base (.ADDI .x12 .x9  (0 : BitVec 12))                                    -- 85: a2 = wCur[0]
  , .base (.JAL  .x1  (relJalOff (TOWER_OFF_RUN + 86) TOWER_OFF_COMBINE))      -- 86: towerCombineVec
  , .base (.BEQ  .x10 .x0  (relBranchOff 87 102))                              -- 87: if abort goto ret_abort (102)
  , .base (.ADDI .x10 .x9  (0 : BitVec 12))                                    -- 88: a0 = wCur[0]
  , .base (.ADDI .x11 .x25 (0 : BitVec 12))                                    -- 89: a1 = m
  , .base (.LD   .x12 .x20 (BitVec.ofInt 12 (-32)))                            -- 90: a2 = k
  , .base (.LD   .x13 .x20 (BitVec.ofInt 12 (-24)))                            -- 91: a3 = outPtr
  , .base (.JAL  .x1  (relJalOff (myBase + TOWER_OFF_RUN + 92) B.step3Check))  -- 92: step3Check
  , .base (.BNE  .x10 .x0  (relBranchOff 93 103))                              -- 93: if found (a0=1) goto epilogue!
  -- inner_next [94..96]:
  , .base (.LD   .x5  .x20 (BitVec.ofInt 12 (-8)))                             -- 94: reload inner
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))                             -- 95: inner -= 1
  , .base (.BNE  .x5  .x0  (relBranchOff 96 56))                               -- 96: if inner != 0 goto 56
  -- outer_next [97..99]:
  , .base (.LD   .x5  .x20 (BitVec.ofInt 12 (-16)))                            -- 97: reload outer
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))                             -- 98: outer -= 1
  , .base (.BNE  .x5  .x0  (relBranchOff 99 53))                               -- 99: if outer != 0 goto 53
  -- ret_exhaust [100..101]:
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))                                    -- 100: a0 = 0
  , .base (.JAL  .x0  (relJalOff 101 103))                                     -- 101: goto epilogue
  -- ret_abort [102]: returns `a0 = 0` (no-hit) so outer `runPhaseCode` continues cleanly to `next_trial`!
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))                                    -- 102: a0 = 0 (abort → no-hit)
  -- epilogue [103..116]:
  , .base (.ADDI .x5  .x20 (BitVec.ofInt 12 (-128)))                           -- 103: frameBase
  , .base (.LD   .x1  .x5  (0 : BitVec 12))                                    -- 104: restore ra
  , .base (.LD   .x8  .x5  (BitVec.ofNat 12 8))                                -- 105: restore s0
  , .base (.LD   .x9  .x5  (BitVec.ofNat 12 16))                               -- 106: restore s1
  , .base (.LD   .x18 .x5  (BitVec.ofNat 12 24))                               -- 107: restore s2
  , .base (.LD   .x19 .x5  (BitVec.ofNat 12 32))                               -- 108: restore s3
  , .base (.LD   .x20 .x5  (BitVec.ofNat 12 40))                               -- 109: restore s4
  , .base (.LD   .x21 .x5  (BitVec.ofNat 12 48))                               -- 110: restore s5
  , .base (.LD   .x22 .x5  (BitVec.ofNat 12 56))                               -- 111: restore s6
  , .base (.LD   .x23 .x5  (BitVec.ofNat 12 64))                               -- 112: restore s7
  , .base (.LD   .x24 .x5  (BitVec.ofNat 12 72))                               -- 113: restore s8
  , .base (.LD   .x25 .x5  (BitVec.ofNat 12 80))                               -- 114: restore s9
  , .base (.LD   .x26 .x5  (BitVec.ofNat 12 88))                               -- 115: restore s10
  , .base (.JALR .x0  .x1  (0 : BitVec 12))                                    -- 116: ret
  ]

/-- Complete 280-instruction (`1,120`-byte) relocatable Light+Heavy Tower Runner. -/
def towerRunnerCode (myBase : Nat) (B : TowerBases) : List Instruction :=
  towerHashCurCode myBase B ++
  towerStoreVecCode myBase B ++
  towerCombineVecCode myBase B ++
  towerFifoSupplyOneCode myBase B ++
  towerSampleCode myBase B ++
  towerRunCode myBase B

theorem towerHashCurCode_length (myBase : Nat) (B : TowerBases) :
    (towerHashCurCode myBase B).length = 7 := rfl

theorem towerStoreVecCode_length (myBase : Nat) (B : TowerBases) :
    (towerStoreVecCode myBase B).length = 16 := rfl

theorem towerCombineVecCode_length (myBase : Nat) (B : TowerBases) :
    (towerCombineVecCode myBase B).length = 20 := rfl

theorem towerFifoSupplyOneCode_length (myBase : Nat) (B : TowerBases) :
    (towerFifoSupplyOneCode myBase B).length = 35 := rfl

theorem towerSampleCode_length (myBase : Nat) (B : TowerBases) :
    (towerSampleCode myBase B).length = 85 := rfl

theorem towerRunCode_length (myBase : Nat) (B : TowerBases) :
    (towerRunCode myBase B).length = 117 := rfl

theorem towerRunnerCode_length (myBase : Nat) (B : TowerBases) :
    (towerRunnerCode myBase B).length = 280 := by
  simp only [towerRunnerCode, List.length_append,
    towerHashCurCode_length, towerStoreVecCode_length, towerCombineVecCode_length,
    towerFifoSupplyOneCode_length, towerSampleCode_length, towerRunCode_length]

theorem towerHashCurCode_encodable (myBase : Nat) (B : TowerBases) :
    (towerHashCurCode myBase B).all isEncodable = true := by
  simp only [towerHashCurCode, List.all_cons, List.all_nil, Bool.and_true,
    isEncodable, encodeInstr?, relJalOff_even]
  rfl

theorem towerStoreVecCode_encodable (myBase : Nat) (B : TowerBases) :
    (towerStoreVecCode myBase B).all isEncodable = true := by
  simp only [towerStoreVecCode, List.all_cons, List.all_nil, Bool.and_true,
    isEncodable, encodeInstr?, relBranchOff_even, relJalOff_even]
  rfl

theorem towerCombineVecCode_encodable (myBase : Nat) (B : TowerBases) :
    (towerCombineVecCode myBase B).all isEncodable = true := by
  simp only [towerCombineVecCode, List.all_cons, List.all_nil, Bool.and_true,
    isEncodable, encodeInstr?, relBranchOff_even, relJalOff_even]
  rfl

theorem towerFifoSupplyOneCode_encodable (myBase : Nat) (B : TowerBases) :
    (towerFifoSupplyOneCode myBase B).all isEncodable = true := by
  simp only [towerFifoSupplyOneCode, List.all_cons, List.all_nil, Bool.and_true,
    isEncodable, encodeInstr?, relBranchOff_even, relJalOff_even]
  rfl

theorem towerSampleCode_encodable (myBase : Nat) (B : TowerBases) :
    (towerSampleCode myBase B).all isEncodable = true := by
  have h : towerSampleCode myBase B =
      (towerSampleCode myBase B).take 45 ++ (towerSampleCode myBase B).drop 45 :=
    (List.take_append_drop 45 _).symm
  rw [h, List.all_append, Bool.and_eq_true]
  constructor
  · simp only [towerSampleCode, List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil,
      Bool.and_true, isEncodable, encodeInstr?, relBranchOff_even, relJalOff_even]
    rfl
  · simp only [towerSampleCode, List.drop_succ_cons, List.drop_zero, List.all_cons, List.all_nil,
      Bool.and_true, isEncodable, encodeInstr?, relBranchOff_even, relJalOff_even]
    rfl

theorem towerRunCode_encodable (myBase : Nat) (B : TowerBases) :
    (towerRunCode myBase B).all isEncodable = true := by
  have h1 : towerRunCode myBase B =
      (towerRunCode myBase B).take 40 ++
      (((towerRunCode myBase B).drop 40).take 40 ++ ((towerRunCode myBase B).drop 40).drop 40) := by
    rw [List.take_append_drop, List.take_append_drop]
  rw [h1, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_⟩
  · simp only [towerRunCode, List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil,
      Bool.and_true, isEncodable, encodeInstr?, relBranchOff_even, relJalOff_even]
    rfl
  · simp only [towerRunCode, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.all_cons, List.all_nil, Bool.and_true, isEncodable, encodeInstr?, relBranchOff_even, relJalOff_even]
    rfl
  · simp only [towerRunCode, List.drop_succ_cons, List.drop_zero, List.all_cons, List.all_nil,
      Bool.and_true, isEncodable, encodeInstr?, relBranchOff_even, relJalOff_even]
    rfl

theorem towerRunnerCode_encodable (myBase : Nat) (B : TowerBases) :
    (towerRunnerCode myBase B).all isEncodable = true := by
  simp only [towerRunnerCode, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨towerHashCurCode_encodable myBase B, towerStoreVecCode_encodable myBase B⟩,
    towerCombineVecCode_encodable myBase B⟩, towerFifoSupplyOneCode_encodable myBase B⟩,
    towerSampleCode_encodable myBase B⟩, towerRunCode_encodable myBase B⟩

-- =====================================================================
-- Section 3: Sub-Slice Bundle & Unpacked Level Descriptor Invariant
-- =====================================================================

/-- Sub-slice decomposition of `SliceAt image myBase (towerRunnerCode myBase B)`. -/
structure TowerRunnerSlices (image : Image) (myBase : Nat) (B : TowerBases) : Prop where
  hash   : SliceAt image (myBase + TOWER_OFF_HASH) (towerHashCurCode myBase B)
  store  : SliceAt image (myBase + TOWER_OFF_STORE) (towerStoreVecCode myBase B)
  comb   : SliceAt image (myBase + TOWER_OFF_COMBINE) (towerCombineVecCode myBase B)
  supOne : SliceAt image (myBase + TOWER_OFF_SUPPLY_ONE) (towerFifoSupplyOneCode myBase B)
  sample : SliceAt image (myBase + TOWER_OFF_SAMPLE) (towerSampleCode myBase B)
  run    : SliceAt image (myBase + TOWER_OFF_RUN) (towerRunCode myBase B)

theorem towerRunnerSlices_of_slice {image : Image} {myBase : Nat} {B : TowerBases}
    (h : SliceAt image myBase (towerRunnerCode myBase B)) :
    TowerRunnerSlices image myBase B := by
  unfold towerRunnerCode at h
  have h5 := h.right;  have l4 := h.left
  have h4 := l4.right; have l3 := l4.left
  have h3 := l3.right; have l2 := l3.left
  have h2 := l2.right; have l1 := l2.left
  have h1 := l1.right; have h0 := l1.left
  simp only [List.length_append, towerHashCurCode_length, towerStoreVecCode_length,
    towerCombineVecCode_length, towerFifoSupplyOneCode_length, towerSampleCode_length,
    Nat.add_assoc] at h1 h2 h3 h4 h5
  exact ⟨h0, h1, h2, h3, h4, h5⟩

theorem stateValid_of_mem_eq {d : Nat} {st : Babai2MParams d} {s s' : State} {statePtr : Nat}
    (h : StateValid s statePtr st)
    (heq : ∀ i, i < stateWords d → rdW s' (statePtr + 8 * i) = rdW s (statePtr + 8 * i)) :
    StateValid s' statePtr st :=
  h.of_mem_eq heq

theorem packedMemEq_of_mem_eq {B : Nat} {p : BitVec B} {s s' : State} {ptr : Nat}
    (h : PackedMemEq s ptr B p)
    (heq : ∀ i, i < wordsPerVec B → rdW s' (ptr + 8 * i) = rdW s (ptr + 8 * i)) :
    PackedMemEq s' ptr B p := fun i hi b hb => by
  rw [heq i hi]; exact h i hi b hb

/-- Unpacked per-level descriptor record stored at `sb + OFF_LEVEL_DESC + 64 * l` (`1 ≤ l ≤ L_f`). -/
structure UnpackedLevelDesc where
  metaPtr    : Nat
  dataPtr    : Nat
  flagTblPtr : Nat
  babaiStPtr : Nat
  shift      : Nat
  cShift     : Nat
  loBits     : Nat
  hiStart    : Nat
  a          : Nat
  deriving DecidableEq, Repr

/-- Memory predicate asserting Slot `l` at `descPtr` holds `d : UnpackedLevelDesc`. -/
def LevelDescMem (s : State) (descPtr : Nat) (d : UnpackedLevelDesc) : Prop :=
  rdW s (descPtr + 0)  = BitVec.ofNat 64 d.metaPtr ∧
  rdW s (descPtr + 8)  = BitVec.ofNat 64 d.dataPtr ∧
  rdW s (descPtr + 16) = BitVec.ofNat 64 d.flagTblPtr ∧
  rdW s (descPtr + 24) = BitVec.ofNat 64 d.babaiStPtr ∧
  rdW s (descPtr + 32) = BitVec.ofNat 64 d.shift ∧
  rdW s (descPtr + 40) = BitVec.ofNat 64 d.cShift ∧
  rdW s (descPtr + 48) = BitVec.ofNat 64 d.loBits ∧
  rdW s (descPtr + 56) = BitVec.ofNat 64 d.hiStart

/-- Run-level header predicate asserting Slot 0 at `descBase` holds the run configuration. -/
def RunHeaderMem (s : State) (descBase L_f fifoCap slotWords topShift warm2 warm3 n1Outer n1Inner : Nat) : Prop :=
  rdW s (descBase + 0)  = BitVec.ofNat 64 L_f ∧
  rdW s (descBase + 8)  = BitVec.ofNat 64 fifoCap ∧
  rdW s (descBase + 16) = BitVec.ofNat 64 slotWords ∧
  rdW s (descBase + 24) = BitVec.ofNat 64 topShift ∧
  rdW s (descBase + 32) = BitVec.ofNat 64 warm2 ∧
  rdW s (descBase + 40) = BitVec.ofNat 64 warm3 ∧
  rdW s (descBase + 48) = BitVec.ofNat 64 n1Outer ∧
  rdW s (descBase + 56) = BitVec.ofNat 64 n1Inner

-- =====================================================================
-- Section 4: Deterministic Leaf Helper Specs (`Hash`, `Store`, `Combine`)
-- =====================================================================

private theorem isBabaiSaved_ne_trArgs {r : Reg} (hr : IsBabaiSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧
    r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 := by
  unfold IsBabaiSaved at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Exact Spec of `towerHashCurCode` (`7` overhead + `flagHashCode`):**
Zero memory writes, preserves ALL `IsBabaiSaved`, returns exact `flagPhiBits` coset hash in `a0`. -/
theorem towerHashCur_spec {regions : MemoryRegions} {image : Image}
    {myBase descPtr wPtr m ret : Nat} {B : TowerBases} {d : UnpackedLevelDesc} {T : Nat → Nat} {s : State}
    (hS : TowerRunnerSlices image myBase B) (hB : B.SlicesOk image) (hmy : myBase < 2 ^ 17)
    (hDescBuf : BufOk regions image descPtr 8 false)
    (hDescMem : LevelDescMem s descPtr d)
    (hT : BufOk regions image d.flagTblPtr (2 * m) false)
    (hW : BufOk regions image wPtr m false)
    (hwEnd : wPtr + 8 * m < 2 ^ 64)
    (hm1 : 1 ≤ m) (hm65 : m ≤ 65) (hc : d.cShift < 62)
    (hlo : d.loBits < 64) (hlo_le : d.loBits ≤ m)
    (hhi1 : 1 ≤ d.hiStart) (hhi_le : d.hiStart ≤ m) (ham : d.loBits + (m - d.hiStart) ≤ 64)
    (hT_lt : ∀ i, i < m → T i < 2 ^ m)
    (hT_mem : ∀ i, i < m → pairVal (rdW s (d.flagTblPtr + 16 * i)) (rdW s (d.flagTblPtr + 16 * i + 8)) = T i)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt (myBase + TOWER_OFF_HASH)) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 wPtr)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 descPtr)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 m) :
    ∃ sf : State, GuardedRunsLe regions image s sf (24 * m + 29) (24 * m + 29) ∧
      sf.pc = pcAt ret ∧ sf.mem = s.mem ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      sf.getReg .x10 = flagPhiBits m T (readIntVec s wPtr m) d.cShift d.loBits d.hiStart := by
  have hfl : ∀ k < 7, k < (towerHashCurCode myBase B).length := fun _ hk => by
    rw [towerHashCurCode_length]; exact hk
  have hpc0 : s.pc = pcAt (myBase + TOWER_OFF_HASH + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1s, hx11_1, hr1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hS.hash (k := 0) (hfl 0 (by decide)) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.hash (k := 1) (hfl 1 (by decide)) hpc1) hpc1 hDescBuf
      (i := 2) (by decide) (by rw [hr1 .x18 (by decide), hx18, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx12_3, hr3⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hS.hash (k := 2) (hfl 2 (by decide)) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx13_4, hr4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.hash (k := 3) (hfl 3 (by decide)) hpc3) hpc3 hDescBuf
      (i := 5) (by decide) (by rw [hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), hx18, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx14_5, hr5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.hash (k := 4) (hfl 4 (by decide)) hpc4) hpc4 hDescBuf
      (i := 6) (by decide) (by rw [hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), hx18, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx15_6, hr6⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.hash (k := 5) (hfl 5 (by decide)) hpc5) hpc5 hDescBuf
      (i := 7) (by decide) (by rw [hr5 .x18 (by decide), hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18 (by decide), hx18, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  have hpcJ : pcAt (myBase + TOWER_OFF_HASH + 6) + signExtend21 (relJalOff (myBase + TOWER_OFF_HASH + 6) B.flagHash) =
      pcAt B.flagHash := pcAt_jl_abs (by unfold TOWER_OFF_HASH; omega) (by have := hB.hSmall; omega)
  obtain ⟨s7, r7, hpc7, hm7, hr7⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hS.hash (k := 6) (hfl 6 (by decide)) hpc6) hpc6 hpcJ
  have r07 := (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7
  have hm7s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1s)))))
  have hsav7 : ∀ r, IsBabaiSaved r → s7.getReg r = s.getReg r := fun r hr => by
    have hne := isBabaiSaved_ne_trArgs hr
    exact (hr7 r).trans ((hr6 r hne.2.2.2.2.2.2.2.2).trans ((hr5 r hne.2.2.2.2.2.2.2.1).trans
      ((hr4 r hne.2.2.2.2.2.2.1).trans ((hr3 r hne.2.2.2.2.2.1).trans ((hr2 r hne.2.2.2.1).trans (hr1 r hne.2.2.2.2.1))))))
  obtain ⟨sf, rf, hpcf, hmf, hsavf, hx10f⟩ :=
    flagHash_spec (regions := regions) hB.hFlagHash hT hW hwEnd hm1 hm65 hc hlo hlo_le hhi1 hhi_le ham hT_lt
      (fun i hi => by have h1 : rdW s7 (d.flagTblPtr + 16 * i) = rdW s (d.flagTblPtr + 16 * i) := by unfold rdW MachineState.getMem; rw [hm7s]
                      have h2 : rdW s7 (d.flagTblPtr + 16 * i + 8) = rdW s (d.flagTblPtr + 16 * i + 8) := by unfold rdW MachineState.getMem; rw [hm7s]
                      rw [h1, h2]; exact hT_mem i hi)
      hret hpc7 ((hsav7 .x1 (by decide)).trans hra)
      (by rw [hr7 .x10, hr6 .x10 (by decide), hr5 .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide), hx10_2]
          unfold rdW MachineState.getMem; rw [hm1s]; exact hDescMem.2.2.1)
      (by rw [hr7 .x11, hr6 .x11 (by decide), hr5 .x11 (by decide), hr4 .x11 (by decide), hr3 .x11 (by decide),
              hr2 .x11 (by decide), hx11_1, hx10])
      (by rw [hr7 .x12, hr6 .x12 (by decide), hr5 .x12 (by decide), hr4 .x12 (by decide), hx12_3,
              hr2 .x25 (by decide), hr1 .x25 (by decide), hx25])
      (by rw [hr7 .x13, hr6 .x13 (by decide), hr5 .x13 (by decide), hx13_4]
          unfold rdW MachineState.getMem; rw [hm3, hm2, hm1s]; exact hDescMem.2.2.2.2.2.1)
      (by rw [hr7 .x14, hr6 .x14 (by decide), hx14_5]
          unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1s]; exact hDescMem.2.2.2.2.2.2.1)
      (by rw [hr7 .x15, hx15_6]
          unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1s]; exact hDescMem.2.2.2.2.2.2.2)
  have hrw : readIntVec s7 wPtr m = readIntVec s wPtr m :=
    funext fun j => by unfold readIntVec rdW MachineState.getMem; rw [hm7s]
  refine ⟨sf, ((GuardedRunsLe.of_exact r07).thenDo rf).mono (by omega) (by omega),
    hpcf, hmf.trans hm7s, fun r hr => (hsavf r hr).trans (hsav7 r hr), ?_⟩
  rw [hx10f, hrw]

/-- **Exact Spec of `towerStoreVecCode` (`B3` Guard + Shift + Verbatim `babaiEncodeCode`):**
For ANY vector `w` at `wInPtr` (100% of random tapes!):
1. Shifts `v = w >>_a d.shift` into `wShift = sb + OFF_W_SHIFT`,
2. Runs `B3` `tier1GuardCode` checking `∑ |v_j| ≤ 2^60` (returning `a0 = 0` cleanly if violated!),
3. When the guard passes (hence `Tier1Safe st v` holds automatically via `tier1Safe_of_l1_bound`!),
   invokes compiled `babaiEncodeCode` verbatim into `slotPtr`, returning `a0 = 1` with
   `PackedMemEq sf slotPtr st.B p` when `st.encode v = some p`, else `a0 = 0`! -/
theorem towerStoreVec_spec {regions : MemoryRegions} {image : Image}
    {myBase descPtr wInPtr slotPtr wScratch spTower m ret : Nat}
    {B : TowerBases} {d : UnpackedLevelDesc} {st : Babai2MParams m} {s : State}
    (hS : TowerRunnerSlices image myBase B) (hB : B.SlicesOk image) (hmy : myBase < 2 ^ 17)
    (hDescBuf : BufOk regions image descPtr 8 false) (hDescMem : LevelDescMem s descPtr d)
    (hSpBuf : BufOk regions image spTower 4 true)
    (hWInBuf : BufOk regions image wInPtr m false)
    (hWShiftBuf : BufOk regions image (wScratch + 1280) m true)
    (hWInLt : wInPtr + 8 * m < 2 ^ 64)
    (hWShLt : wScratch + 1280 + 8 * m < 2 ^ 64)
    (hStBuf : BufOk regions image d.babaiStPtr (stateWords m) false)
    (hSlotBuf : BufOk regions image slotPtr (wordsPerVec st.B) true)
    (hDisjSpDesc : spTower + 32 ≤ descPtr ∨ descPtr + 64 ≤ spTower)
    (hDisjSpWIn : spTower + 32 ≤ wInPtr ∨ wInPtr + 8 * m ≤ spTower)
    (hDisjSpWSh : spTower + 32 ≤ wScratch + 1280 ∨ wScratch + 1280 + 8 * m ≤ spTower)
    (hDisjSpSt : spTower + 32 ≤ d.babaiStPtr ∨ d.babaiStPtr + stateBytes m ≤ spTower)
    (hDisjSpSlot : spTower + 32 ≤ slotPtr ∨ slotPtr + 8 * wordsPerVec st.B ≤ spTower)
    (hDisjWShWIn : wScratch + 1280 + 8 * m ≤ wInPtr ∨ wInPtr + 8 * m ≤ wScratch + 1280)
    (hDisjWShSt : wScratch + 1280 + 8 * m ≤ d.babaiStPtr ∨ d.babaiStPtr + stateBytes m ≤ wScratch + 1280)
    (hDisjWShDesc : wScratch + 1280 + 8 * m ≤ descPtr ∨ descPtr + 64 ≤ wScratch + 1280)
    (hDisjSlotSt : slotPtr + 8 * wordsPerVec st.B ≤ d.babaiStPtr ∨ d.babaiStPtr + stateBytes m ≤ slotPtr)
    (hDisjSlotWSh : slotPtr + 8 * wordsPerVec st.B ≤ wScratch + 1280 ∨ wScratch + 1280 + 8 * m ≤ slotPtr)
    (hStValid : StateValid s d.babaiStPtr st)
    (hM_bd : ∀ j r : Fin m, r < j → -(2 ^ 63 : Int) ≤ st.M j r ∧ st.M j r < 2 ^ 63)
    (hm1 : 1 ≤ m) (hm65 : m ≤ 65) (hsh : d.shift < 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt (myBase + TOWER_OFF_STORE)) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 wInPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 slotPtr)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 descPtr)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 wScratch)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 spTower)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 m) :
    let v : Fin m → Int := fun j => (BitVec.sshiftRight (rdW s (wInPtr + 8 * j.val)) d.shift).toInt
    ∃ sf : State, GuardedRunsLe regions image s sf
        (15 * m + encodeCycles m st.B + 30) (15 * m + encodeCycles m st.B + 30) ∧
      sf.pc = pcAt ret ∧
      (∀ a, a < 2 ^ 64 →
        (a < spTower ∨ spTower + 32 ≤ a) →
        (a < wScratch + 1280 ∨ wScratch + 1280 + 8 * m ≤ a) →
        (a < slotPtr ∨ slotPtr + 8 * wordsPerVec st.B ≤ a) →
        rdW sf a = rdW s a) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      (if (∑ j : Fin m, (v j).natAbs) ≤ 2 ^ 60 then
        match st.encode v with
        | some p => sf.getReg .x10 = 1#64 ∧ PackedMemEq sf slotPtr st.B p
        | none   => sf.getReg .x10 = 0#64
      else
        sf.getReg .x10 = 0#64) := by
  dsimp only
  set v : Fin m → Int := fun j => (BitVec.sshiftRight (rdW s (wInPtr + 8 * j.val)) d.shift).toInt
  have hSpLt := hSpBuf.lt_pow64
  have hStLt := hStBuf.lt_pow64
  have hSlotLt := hSlotBuf.lt_pow64; have hDescLt := hDescBuf.lt_pow64
  have hfl : ∀ k < 16, k < (towerStoreVecCode myBase B).length := fun _ hk => by
    rw [towerStoreVecCode_length]; exact hk
  -- [0..5]: save ra, slotPtr; call vecRShift(wInPtr, wShift, m, shift)
  have hpc0 : s.pc = pcAt (myBase + TOWER_OFF_STORE + 0) := hpc
  obtain ⟨u1, ru1, hpc1, hrd1, hoth1, hru1⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.store (k := 0) (hfl 0 (by decide)) hpc0) hpc0 hSpBuf
      (i := 0) (by decide) (by rw [hx20, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
  obtain ⟨u2, ru2, hpc2, hrd2, hoth2, hru2⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.store (k := 1) (hfl 1 (by decide)) hpc1) hpc1 hSpBuf
      (i := 1) (by decide) (by rw [hru1 .x20, hx20, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨u3, ru3, hpc3, hmu3, hx11_3, hru3⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hS.store (k := 2) (hfl 2 (by decide)) hpc2) hpc2 (by decide)
  obtain ⟨u4, ru4, hpc4, hmu4, hx12_4, hru4⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hS.store (k := 3) (hfl 3 (by decide)) hpc3) hpc3 (by decide)
  obtain ⟨u5, ru5, hpc5, hmu5, hx13_5, hru5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.store (k := 4) (hfl 4 (by decide)) hpc4) hpc4 hDescBuf
      (i := 4) (by decide) (by rw [hru4 .x18 (by decide), hru3 .x18 (by decide), hru2 .x18, hru1 .x18, hx18, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  have hpcRS : pcAt (myBase + TOWER_OFF_STORE + 5) + signExtend21 (relJalOff (myBase + TOWER_OFF_STORE + 5) B.vecRShift) =
      pcAt B.vecRShift := pcAt_jl_abs (by unfold TOWER_OFF_STORE; omega) (by have := hB.hSmall; omega)
  obtain ⟨u6, ru6, hpc6, hmu6, hx1_6, hru6⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hS.store (k := 5) (hfl 5 (by decide)) hpc5) hpc5 hpcRS (by decide)
  have r06 := ((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6
  have hmo6 : MemOnlyIn s u6 spTower (spTower + 32) := fun a ha hd => by
    have : rdW u6 a = rdW u2 a := by unfold rdW MachineState.getMem; rw [hmu6, hmu5, hmu4, hmu3]
    rw [this, hoth2 a ha (by omega), hoth1 a ha (by omega)]
  have hsp6_0 : rdW u6 spTower = pcAt ret := by
    have : rdW u6 spTower = rdW u2 spTower := by unfold rdW MachineState.getMem; rw [hmu6, hmu5, hmu4, hmu3]
    rw [this, hoth2 spTower (by omega) (by omega), show spTower = spTower + 8 * 0 by omega, hrd1, hra]
  have hsp6_8 : rdW u6 (spTower + 8) = BitVec.ofNat 64 slotPtr := by
    have : rdW u6 (spTower + 8) = rdW u2 (spTower + 8) := by unfold rdW MachineState.getMem; rw [hmu6, hmu5, hmu4, hmu3]
    rw [this, show spTower + 8 = spTower + 8 * 1 by omega, hrd2, hru1 .x11, hx11]
  have hsav6 : ∀ r, IsBabaiSaved r → r ≠ .x1 → u6.getReg r = s.getReg r := fun r hr h1 => by
    have hne := isBabaiSaved_ne_trArgs hr
    exact (hru6 r h1).trans ((hru5 r hne.2.2.2.2.2.2.1).trans ((hru4 r hne.2.2.2.2.2.1).trans
      ((hru3 r hne.2.2.2.2.1).trans ((hru2 r).trans (hru1 r)))))
  obtain ⟨u7, ru7, hpc7, hmo7, hsav7, hvSh, _⟩ :=
    vecRShift_spec (regions := regions) hB.hVecRShift hWInBuf hWShiftBuf hWInLt (Or.inr hDisjWShWIn)
      (by omega) hsh (by unfold TOWER_OFF_STORE; omega) hpc6 hx1_6
      (by rw [hru6 .x10 (by decide), hru5 .x10 (by decide), hru4 .x10 (by decide), hru3 .x10 (by decide),
              hru2 .x10, hru1 .x10, hx10])
      (by rw [hru6 .x11 (by decide), hru5 .x11 (by decide), hru4 .x11 (by decide), hx11_3,
              hru2 .x19, hru1 .x19, hx19, Common.bv64_add_sext12_nat (by decide)])
      (by rw [hru6 .x12 (by decide), hru5 .x12 (by decide), hx12_4, hru3 .x25 (by decide), hru2 .x25, hru1 .x25, hx25])
      (by rw [hru6 .x13 (by decide), hx13_5]
          have : rdW u4 (descPtr + 32) = rdW s (descPtr + 32) := by
            have h1 : rdW u4 (descPtr + 32) = rdW u2 (descPtr + 32) := by unfold rdW MachineState.getMem; rw [hmu4, hmu3]
            rw [h1, hoth2 (descPtr + 32) (by omega) (by omega), hoth1 (descPtr + 32) (by omega) (by omega)]
          rw [show descPtr + 8 * 4 = descPtr + 32 by omega, this]; exact hDescMem.2.2.2.2.1)
  have hreadV7 : readIntVec u7 (wScratch + 1280) m = v := funext fun j => by
    unfold readIntVec; rw [hvSh j]
    have hwin : rdW u6 (wInPtr + 8 * j.val) = rdW s (wInPtr + 8 * j.val) :=
      hmo6 (wInPtr + 8 * j.val) (by omega) (by omega)
    rw [hwin]
  -- [6..8]: call tier1Guard(wShift, m)
  obtain ⟨g1, rg1, hpcg1, hmg1, hx10_g1, hrg1⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hS.store (k := 6) (hfl 6 (by decide)) hpc7) hpc7 (by decide)
  obtain ⟨g2, rg2, hpcg2, hmg2, hx11_g2, hrg2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hS.store (k := 7) (hfl 7 (by decide)) hpcg1) hpcg1 (by decide)
  have hpcG : pcAt (myBase + TOWER_OFF_STORE + 8) + signExtend21 (relJalOff (myBase + TOWER_OFF_STORE + 8) B.tier1Guard) =
      pcAt B.tier1Guard := pcAt_jl_abs (by unfold TOWER_OFF_STORE; omega) (by have := hB.hSmall; omega)
  obtain ⟨g3, rg3, hpcg3, hmg3, hx1_g3, hrg3⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hS.store (k := 8) (hfl 8 (by decide)) hpcg2) hpcg2 hpcG (by decide)
  have hmg3_u7 : g3.mem = u7.mem := hmg3.trans (hmg2.trans hmg1)
  obtain ⟨g4, rg4, hpcg4, hmg4, hsav_g4, hx10_g4⟩ :=
    tier1Guard_spec (regions := regions) hB.hTier1Guard hWShiftBuf.toRead hWShLt (by omega)
      (by unfold TOWER_OFF_STORE; omega) hpcg3 hx1_g3
      (by rw [hrg3 .x10 (by decide), hrg2 .x10 (by decide), hx10_g1, hsav7 .x19 (by decide),
              hsav6 .x19 (by decide) (by decide), hx19, Common.bv64_add_sext12_nat (by decide)])
      (by rw [hrg3 .x11 (by decide), hx11_g2, hrg1 .x25 (by decide), hsav7 .x25 (by decide),
              hsav6 .x25 (by decide) (by decide), hx25])
  have hmg4_u7 : g4.mem = u7.mem := hmg4.trans hmg3_u7
  have hreadVg3 : readIntVec g3 (wScratch + 1280) m = v := by
    rw [← hreadV7]; exact funext fun j => by unfold readIntVec rdW MachineState.getMem; rw [hmg3_u7]
  rw [hreadVg3] at hx10_g4
  have hsav_g4_s : ∀ r, IsBabaiSaved r → r ≠ .x1 → g4.getReg r = s.getReg r := fun r hr h1 => by
    have hne := isBabaiSaved_ne_trArgs hr
    exact (hsav_g4 r hr).trans ((hrg3 r h1).trans ((hrg2 r hne.2.2.2.2.1).trans
      ((hrg1 r hne.2.2.2.1).trans ((hsav7 r hr).trans (hsav6 r hr h1)))))
  have rTo9 : GuardedRunsLe regions image s g4 (15 * m + 21) (15 * m + 21) :=
    ((((GuardedRunsLe.of_exact r06).thenDo ru7).thenDo
      (GuardedRunsLe.of_exact ((rg1.thenDo rg2).thenDo rg3))).thenDo rg4).mono (by omega) (by omega)
  have hframe_g4 : ∀ a, a < 2 ^ 64 → (a < spTower ∨ spTower + 32 ≤ a) →
      (a < wScratch + 1280 ∨ wScratch + 1280 + 8 * m ≤ a) → rdW g4 a = rdW s a := fun a ha hsp hsh' => by
    have : rdW g4 a = rdW u7 a := by unfold rdW MachineState.getMem; rw [hmg4_u7]
    rw [this, hmo7 a ha hsh', hmo6 a ha hsp]
  have hsp_g4 : rdW g4 spTower = pcAt ret ∧ rdW g4 (spTower + 8) = BitVec.ofNat 64 slotPtr := by
    have h1 : rdW g4 spTower = rdW u7 spTower := by unfold rdW MachineState.getMem; rw [hmg4_u7]
    have h2 : rdW g4 (spTower + 8) = rdW u7 (spTower + 8) := by unfold rdW MachineState.getMem; rw [hmg4_u7]
    exact ⟨h1.trans ((hmo7 spTower (by omega) (by omega)).trans hsp6_0),
           h2.trans ((hmo7 (spTower + 8) (by omega) (by omega)).trans hsp6_8)⟩
  -- Helper epilogue [14..15]: restore ra from spTower and return
  have hepil : ∀ (st0 : State), st0.pc = pcAt (myBase + TOWER_OFF_STORE + 14) →
      rdW st0 spTower = pcAt ret →
      (∀ r, IsBabaiSaved r → r ≠ .x1 → st0.getReg r = s.getReg r) →
      ∃ sf : State, GuardedRuns regions image st0 sf 2 2 ∧
        sf.pc = pcAt ret ∧ sf.mem = st0.mem ∧ sf.getReg .x10 = st0.getReg .x10 ∧
        (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) := fun st0 hpcst hspst hsavst => by
    obtain ⟨e1, re1, hpce1, hme1, hx1_e1, hre1⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hS.store (k := 14) (hfl 14 (by decide)) hpcst) hpcst hSpBuf.toRead
        (i := 0) (by decide) (by rw [hsavst .x20 (by decide) (by decide), hx20, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
    have hx1_e1eq : e1.getReg .x1 = pcAt ret := by rw [hx1_e1, Nat.mul_zero, Nat.add_zero]; exact hspst
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hS.store (k := 15) (hfl 15 (by decide)) hpce1) hpce1 hx1_e1eq hret
    refine ⟨sf, re1.thenDo rf, hpcf, hmf.trans hme1, (hrf .x10).trans (hre1 .x10 (by decide)), fun r hr => ?_⟩
    by_cases h1 : r = .x1
    · subst h1; exact (hrf .x1).trans (hx1_e1eq.trans hra.symm)
    · exact (hrf r).trans ((hre1 r h1).trans (hsavst r hr h1))
  -- Branch on guard result [9]
  by_cases hl1 : (∑ j : Fin m, (v j).natAbs) ≤ 2 ^ 60
  · have hx10_1 : g4.getReg .x10 = 1#64 := by rw [hx10_g4]; simp only [hl1, ↓reduceIte]
    obtain ⟨e0, re0, hpce0, hme0, hre0⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hS.store (k := 9) (hfl 9 (by decide)) hpcg4) hpcg4
        (by rw [hx10_1, getReg_x0]; decide)
    obtain ⟨e1, re1, hpce1, hme1, hx10_e1, hre1⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hS.store (k := 10) (hfl 10 (by decide)) hpce0) hpce0 hDescBuf
        (i := 3) (by decide) (by rw [hre0 .x18, hsav_g4_s .x18 (by decide) (by decide), hx18, Common.bv64_add_sext12_nat (by decide)]) (by decide)
    obtain ⟨e2, re2, hpce2, hme2, hx11_e2, hre2⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hS.store (k := 11) (hfl 11 (by decide)) hpce1) hpce1 (by decide)
    obtain ⟨e3, re3, hpce3, hme3, hx12_e3, hre3⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hS.store (k := 12) (hfl 12 (by decide)) hpce2) hpce2 hSpBuf.toRead
        (i := 1) (by decide) (by rw [hre2 .x20 (by decide), hre1 .x20 (by decide), hre0 .x20,
            hsav_g4_s .x20 (by decide) (by decide), hx20, Common.bv64_add_sext12_nat (by decide)]) (by decide)
    have hpcEnc : pcAt (myBase + TOWER_OFF_STORE + 13) + signExtend21 (relJalOff (myBase + TOWER_OFF_STORE + 13) B.babaiEncode) =
        pcAt B.babaiEncode := pcAt_jl_abs (by unfold TOWER_OFF_STORE; omega) (by have := hB.hSmall; omega)
    obtain ⟨e4, re4, hpce4, hme4, hx1_e4, hre4⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hS.store (k := 13) (hfl 13 (by decide)) hpce3) hpce3 hpcEnc (by decide)
    have re04 := (((re0.thenDo re1).thenDo re2).thenDo re3).thenDo re4
    have hme4_g4 : e4.mem = g4.mem := hme4.trans (hme3.trans (hme2.trans (hme1.trans hme0)))
    have hsav_e4 : ∀ r, IsBabaiSaved r → r ≠ .x1 → e4.getReg r = s.getReg r := fun r hr h1 => by
      have hne := isBabaiSaved_ne_trArgs hr
      exact (hre4 r h1).trans ((hre3 r hne.2.2.2.2.2.1).trans ((hre2 r hne.2.2.2.2.1).trans
        ((hre1 r hne.2.2.2.1).trans ((hre0 r).trans (hsav_g4_s r hr h1)))))
    have hStValid_e4 : StateValid e4 d.babaiStPtr st := by
      have hsame : ∀ i, i < stateWords m → rdW e4 (d.babaiStPtr + 8 * i) = rdW s (d.babaiStPtr + 8 * i) := fun i hi => by
        have : rdW e4 (d.babaiStPtr + 8 * i) = rdW g4 (d.babaiStPtr + 8 * i) := by unfold rdW MachineState.getMem; rw [hme4_g4]
        rw [this]; exact hframe_g4 _ (by unfold stateBytes at *; omega) (by unfold stateBytes at *; omega) (by unfold stateBytes at *; omega)
      exact stateValid_of_mem_eq hStValid hsame
    have hreadV_e4 : readIntVec e4 (wScratch + 1280) m = v := by
      rw [← hreadV7]; exact funext fun j => by unfold readIntVec rdW MachineState.getMem; rw [hme4_g4, hmg4_u7]
    have hsafe : Tier1Safe st v := tier1Safe_of_l1_bound st v hM_bd hl1
    obtain ⟨e5, re5, hpce5, hmo5, hsav5, hencOut⟩ :=
      babaiEncode_spec (regions := regions) hB.hBabaiEncode (by unfold TOWER_OFF_STORE; omega)
        hStBuf hWShiftBuf.toRead hSlotBuf hWShLt hDisjSlotSt hDisjSlotWSh hStValid_e4 hreadV_e4 hsafe
        hpce4 hx1_e4
        (by rw [hre4 .x10 (by decide), hre3 .x10 (by decide), hre2 .x10 (by decide), hx10_e1]
            have : rdW e0 (descPtr + 24) = rdW s (descPtr + 24) := by
              have h1 : rdW e0 (descPtr + 24) = rdW g4 (descPtr + 24) := by unfold rdW MachineState.getMem; rw [hme0]
              rw [h1]; exact hframe_g4 _ (by omega) (by omega) (by omega)
            rw [show descPtr + 8 * 3 = descPtr + 24 by omega, this]; exact hDescMem.2.2.2.1)
        (by rw [hre4 .x11 (by decide), hre3 .x11 (by decide), hx11_e2, hre1 .x19 (by decide), hre0 .x19,
                hsav_g4_s .x19 (by decide) (by decide), hx19, Common.bv64_add_sext12_nat (by decide)])
        (by rw [hre4 .x12 (by decide), hx12_e3]
            have : rdW e2 (spTower + 8) = rdW g4 (spTower + 8) := by unfold rdW MachineState.getMem; rw [hme2, hme1, hme0]
            rw [show spTower + 8 * 1 = spTower + 8 by omega, this]; exact hsp_g4.2)
    have hsp_e5 : rdW e5 spTower = pcAt ret := by
      rw [hmo5 spTower (by omega) (by omega)]
      have : rdW e4 spTower = rdW g4 spTower := by unfold rdW MachineState.getMem; rw [hme4_g4]
      exact this.trans hsp_g4.1
    obtain ⟨sf, rsf, hpcf, hmf, hx10f, hsavf⟩ :=
      hepil e5 hpce5 hsp_e5 (fun r hr h1 => (hsav5 r hr).trans (hsav_e4 r hr h1))
    refine ⟨sf, (((rTo9.thenDo (GuardedRunsLe.of_exact re04)).thenDo re5).thenDo
        (GuardedRunsLe.of_exact rsf)).mono (by omega) (by omega),
      hpcf, fun a ha hsp hsh' hslot => ?_, hsavf, ?_⟩
    · have : rdW sf a = rdW e5 a := by unfold rdW MachineState.getMem; rw [hmf]
      rw [this, hmo5 a ha hslot]
      have : rdW e4 a = rdW g4 a := by unfold rdW MachineState.getMem; rw [hme4_g4]
      exact this.trans (hframe_g4 a ha hsp hsh')
    · rw [ite_eq_left_iff.mpr (fun h => absurd hl1 h)]
      cases hst : st.encode v with
      | none => rw [hst] at hencOut; exact hx10f.trans hencOut
      | some p =>
        rw [hst] at hencOut
        refine ⟨hx10f.trans hencOut.1, ?_⟩
        exact packedMemEq_of_mem_eq hencOut.2.1 fun i _ => by unfold rdW MachineState.getMem; rw [hmf]
  · have hx10_0 : g4.getReg .x10 = 0#64 := by rw [hx10_g4]; simp only [hl1, ↓reduceIte]
    obtain ⟨e0, re0, hpce0, hme0, hre0⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hS.store (k := 9) (hfl 9 (by decide)) hpcg4) hpcg4
        (by rw [hx10_0, getReg_x0]) (pcAt_br (myBase + TOWER_OFF_STORE) (by omega) (by decide) (by decide))
    have hsp_e0 : rdW e0 spTower = pcAt ret := by
      have : rdW e0 spTower = rdW g4 spTower := by unfold rdW MachineState.getMem; rw [hme0]
      exact this.trans hsp_g4.1
    obtain ⟨sf, rsf, hpcf, hmf, hx10f, hsavf⟩ :=
      hepil e0 hpce0 hsp_e0 (fun r hr h1 => (hre0 r).trans (hsav_g4_s r hr h1))
    refine ⟨sf, ((rTo9.thenDo (GuardedRunsLe.of_exact re0)).thenDo (GuardedRunsLe.of_exact rsf)).mono
        (by omega) (by omega),
      hpcf, fun a ha hsp hsh' _ => ?_, hsavf, ?_⟩
    · have : rdW sf a = rdW g4 a := by unfold rdW MachineState.getMem; rw [hmf, hme0]
      exact this.trans (hframe_g4 a ha hsp hsh')
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hl1)]; exact hx10f.trans ((hre0 .x10).trans hx10_0)

/-- **Exact Spec of `towerCombineVecCode` (Verbatim `babaiDecodeCode` + `vecLShift` + `vecAvg`):**
Given a canonically packed vector `p` (`st.encode v_stored = some p`, `Tier1Safe st v_stored`,
`PackedMemEq s slotPtr st.B p`) at `slotPtr` and incoming vector `w_in` at `wInPtr`:
- Decodes `v_stored` into `wDec`, left-shifts by `d.shift` (`w_stored = v_stored << d.shift`),
  and writes exact overflow-free average `⌊(w_in + w_stored) / 2⌋` to `dstPtr`, returning `a0 = 1#64`!
- Touches ONLY `[spTower, spTower + 32)`, `[wScratch + 1920, wScratch + 1920 + 8*m)`, and `[dstPtr, dstPtr + 8*m)`. -/
theorem towerCombineVec_spec {regions : MemoryRegions} {image : Image}
    {myBase descPtr wInPtr slotPtr dstPtr wScratch spTower m ret : Nat}
    {B : TowerBases} {d : UnpackedLevelDesc} {st : Babai2MParams m}
    {vStored : Fin m → Int} {p : st.PackedVec} {s : State}
    (hS : TowerRunnerSlices image myBase B) (hB : B.SlicesOk image) (hmy : myBase < 2 ^ 17)
    (hDescBuf : BufOk regions image descPtr 8 false) (hDescMem : LevelDescMem s descPtr d)
    (hSpBuf : BufOk regions image spTower 4 true)
    (hWInBuf : BufOk regions image wInPtr m false)
    (hSlotBuf : BufOk regions image slotPtr (wordsPerVec st.B) false)
    (hWDecBuf : BufOk regions image (wScratch + 1920) m true)
    (hDstBuf : BufOk regions image dstPtr m true)
    (hStBuf : BufOk regions image d.babaiStPtr (stateWords m) false)
    (hWInLt : wInPtr + 8 * m < 2 ^ 64)
    (hWDecLt : wScratch + 1920 + 8 * m < 2 ^ 64)
    (hDisjSpDesc : spTower + 32 ≤ descPtr ∨ descPtr + 64 ≤ spTower)
    (hDisjSpWIn : spTower + 32 ≤ wInPtr ∨ wInPtr + 8 * m ≤ spTower)
    (hDisjSpSlot : spTower + 32 ≤ slotPtr ∨ slotPtr + 8 * wordsPerVec st.B ≤ spTower)
    (hDisjSpWDec : spTower + 32 ≤ wScratch + 1920 ∨ wScratch + 1920 + 8 * m ≤ spTower)
    (hDisjSpDst : spTower + 32 ≤ dstPtr ∨ dstPtr + 8 * m ≤ spTower)
    (hDisjSpSt : spTower + 32 ≤ d.babaiStPtr ∨ d.babaiStPtr + stateBytes m ≤ spTower)
    (hDisjWDecSt : wScratch + 1920 + 8 * m ≤ d.babaiStPtr ∨ d.babaiStPtr + stateBytes m ≤ wScratch + 1920)
    (hDisjWDecSlot : wScratch + 1920 + 8 * m ≤ slotPtr ∨ slotPtr + 8 * wordsPerVec st.B ≤ wScratch + 1920)
    (hDisjWDecWIn : wScratch + 1920 + 8 * m ≤ wInPtr ∨ wInPtr + 8 * m ≤ wScratch + 1920)
    (hDisjWDecDesc : wScratch + 1920 + 8 * m ≤ descPtr ∨ descPtr + 64 ≤ wScratch + 1920)
    (hDisjDstWIn : dstPtr + 8 * m ≤ wInPtr ∨ wInPtr + 8 * m ≤ dstPtr)
    (hDisjDstWDec : dstPtr + 8 * m ≤ wScratch + 1920 ∨ wScratch + 1920 + 8 * m ≤ dstPtr)
    (hStValid : StateValid s d.babaiStPtr st)
    (hPack : PackedMemEq s slotPtr st.B p)
    (hEnc : st.encode vStored = some p)
    (hSafe : Tier1Safe st vStored)
    (hm1 : 1 ≤ m) (hm65 : m ≤ 65) (hsh : d.shift < 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt (myBase + TOWER_OFF_COMBINE)) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 wInPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 slotPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 dstPtr)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 descPtr)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 wScratch)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 spTower)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 m) :
    ∃ sf : State, GuardedRunsLe regions image s sf
        (17 * m + decodeCycles m st.B + 30) (17 * m + decodeCycles m st.B + 30) ∧
      sf.pc = pcAt ret ∧ sf.getReg .x10 = 1#64 ∧
      (∀ a, a < 2 ^ 64 →
        (a < spTower ∨ spTower + 32 ≤ a) →
        (a < wScratch + 1920 ∨ wScratch + 1920 + 8 * m ≤ a) →
        (a < dstPtr ∨ dstPtr + 8 * m ≤ a) →
        rdW sf a = rdW s a) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      readIntVec sf dstPtr m = fun j =>
        (readIntVec s wInPtr m j + ((BitVec.ofInt 64 (vStored j)) <<< d.shift).toInt) / 2 := by
  have hSpLt := hSpBuf.lt_pow64
  have hDstLt := hDstBuf.lt_pow64
  have hStLt := hStBuf.lt_pow64; have hSlotLt := hSlotBuf.lt_pow64; have hDescLt := hDescBuf.lt_pow64
  have hfl : ∀ k < 20, k < (towerCombineVecCode myBase B).length := fun _ hk => by
    rw [towerCombineVecCode_length]; exact hk
  -- [0..5]: save ra, wInPtr, dstPtr; call babaiDecode(babaiStPtr, slotPtr, wDec)
  have hpc0 : s.pc = pcAt (myBase + TOWER_OFF_COMBINE + 0) := hpc
  obtain ⟨u1, ru1, hpc1, hrd1, hoth1, hru1⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.comb (k := 0) (hfl 0 (by decide)) hpc0) hpc0 hSpBuf
      (i := 0) (by decide) (by rw [hx20, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
  obtain ⟨u2, ru2, hpc2, hrd2, hoth2, hru2⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.comb (k := 1) (hfl 1 (by decide)) hpc1) hpc1 hSpBuf
      (i := 1) (by decide) (by rw [hru1 .x20, hx20, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨u3, ru3, hpc3, hrd3, hoth3, hru3⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.comb (k := 2) (hfl 2 (by decide)) hpc2) hpc2 hSpBuf
      (i := 2) (by decide) (by rw [hru2 .x20, hru1 .x20, hx20, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨u4, ru4, hpc4, hmu4, hx10_4, hru4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.comb (k := 3) (hfl 3 (by decide)) hpc3) hpc3 hDescBuf
      (i := 3) (by decide) (by rw [hru3 .x18, hru2 .x18, hru1 .x18, hx18, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u5, ru5, hpc5, hmu5, hx12_5, hru5⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hS.comb (k := 4) (hfl 4 (by decide)) hpc4) hpc4 (by decide)
  have hpcDec : pcAt (myBase + TOWER_OFF_COMBINE + 5) + signExtend21 (relJalOff (myBase + TOWER_OFF_COMBINE + 5) B.babaiDecode) =
      pcAt B.babaiDecode := pcAt_jl_abs (by unfold TOWER_OFF_COMBINE; omega) (by have := hB.hSmall; omega)
  obtain ⟨u6, ru6, hpc6, hmu6, hx1_6, hru6⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hS.comb (k := 5) (hfl 5 (by decide)) hpc5) hpc5 hpcDec (by decide)
  have r06 := ((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6
  have hmo6 : MemOnlyIn s u6 spTower (spTower + 32) := fun a ha hd => by
    have : rdW u6 a = rdW u3 a := by unfold rdW MachineState.getMem; rw [hmu6, hmu5, hmu4]
    rw [this, hoth3 a ha (by omega), hoth2 a ha (by omega), hoth1 a ha (by omega)]
  have hsp6 : rdW u6 spTower = pcAt ret ∧ rdW u6 (spTower + 8) = BitVec.ofNat 64 wInPtr ∧
      rdW u6 (spTower + 16) = BitVec.ofNat 64 dstPtr := by
    have h1 : rdW u6 spTower = rdW u3 spTower := by unfold rdW MachineState.getMem; rw [hmu6, hmu5, hmu4]
    have h2 : rdW u6 (spTower + 8) = rdW u3 (spTower + 8) := by unfold rdW MachineState.getMem; rw [hmu6, hmu5, hmu4]
    have h3 : rdW u6 (spTower + 16) = rdW u3 (spTower + 16) := by unfold rdW MachineState.getMem; rw [hmu6, hmu5, hmu4]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, hoth3 spTower (by omega) (by omega), hoth2 spTower (by omega) (by omega),
          show spTower = spTower + 8 * 0 by omega, hrd1, hra]
    · rw [h2, hoth3 (spTower + 8) (by omega) (by omega), show spTower + 8 = spTower + 8 * 1 by omega, hrd2, hru1 .x10, hx10]
    · rw [h3, show spTower + 16 = spTower + 8 * 2 by omega, hrd3, hru2 .x12, hru1 .x12, hx12]
  have hsav6 : ∀ r, IsBabaiSaved r → r ≠ .x1 → u6.getReg r = s.getReg r := fun r hr h1 => by
    have hne := isBabaiSaved_ne_trArgs hr
    exact (hru6 r h1).trans ((hru5 r hne.2.2.2.2.2.1).trans ((hru4 r hne.2.2.2.1).trans
      ((hru3 r).trans ((hru2 r).trans (hru1 r)))))
  have hStValid_u6 : StateValid u6 d.babaiStPtr st :=
    stateValid_of_mem_eq hStValid fun i hi => hmo6 _ (by unfold stateBytes at *; omega) (by unfold stateBytes at *; omega)
  have hPack_u6 : PackedMemEq u6 slotPtr st.B p :=
    packedMemEq_of_mem_eq hPack fun i hi => hmo6 _ (by omega) (by omega)
  have hDecFast : st.decodeFast p = some vStored := st.decodeFast_encode hEnc
  have hSafeDec : ∀ w', st.decodeFast p = some w' → Tier1Safe st w' := by
    intro w' hw'; rw [hDecFast] at hw'; cases hw'; exact hSafe
  obtain ⟨u7, ru7, hpc7, hmo7, hsav7, hres7⟩ :=
    babaiDecode_spec (regions := regions) hB.hBabaiDecode (by unfold TOWER_OFF_COMBINE; omega)
      hStBuf hSlotBuf hWDecBuf hWDecLt hDisjWDecSt hDisjWDecSlot hStValid_u6 hPack_u6 hSafeDec
      hpc6 hx1_6
      (by rw [hru6 .x10 (by decide), hru5 .x10 (by decide), hx10_4]
          have : rdW u3 (descPtr + 24) = rdW s (descPtr + 24) :=
            (hoth3 _ (by omega) (by omega)).trans ((hoth2 _ (by omega) (by omega)).trans (hoth1 _ (by omega) (by omega)))
          rw [show descPtr + 8 * 3 = descPtr + 24 by omega, this]; exact hDescMem.2.2.2.1)
      (by rw [hru6 .x11 (by decide), hru5 .x11 (by decide), hru4 .x11 (by decide), hru3 .x11, hru2 .x11, hru1 .x11, hx11])
      (by rw [hru6 .x12 (by decide), hx12_5, hru4 .x19 (by decide), hru3 .x19, hru2 .x19, hru1 .x19, hx19, Common.bv64_add_sext12_nat (by decide)])
  rw [hDecFast] at hres7
  rcases hres7 with ⟨hx10_7, hread7, _⟩
  -- [6..11]: BEQ nt + call vecLShift(wDec, wDec, m, shift)
  obtain ⟨l0, rl0, hpcl0, hml0, hrl0⟩ :=
    step_beq_nt_ex (regions := regions) (fetch_of_slice hS.comb (k := 6) (hfl 6 (by decide)) hpc7) hpc7
      (by rw [hx10_7, getReg_x0]; decide)
  obtain ⟨l1, rl1, hpcl1, hml1, hx10_l1, hrl1⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hS.comb (k := 7) (hfl 7 (by decide)) hpcl0) hpcl0 (by decide)
  obtain ⟨l2, rl2, hpcl2, hml2, hx11_l2, hrl2⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hS.comb (k := 8) (hfl 8 (by decide)) hpcl1) hpcl1 (by decide)
  obtain ⟨l3, rl3, hpcl3, hml3, hx12_l3, hrl3⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hS.comb (k := 9) (hfl 9 (by decide)) hpcl2) hpcl2 (by decide)
  obtain ⟨l4, rl4, hpcl4, hml4, hx13_l4, hrl4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.comb (k := 10) (hfl 10 (by decide)) hpcl3) hpcl3 hDescBuf
      (i := 4) (by decide) (by rw [hrl3 .x18 (by decide), hrl2 .x18 (by decide), hrl1 .x18 (by decide), hrl0 .x18,
          hsav7 .x18 (by decide), hsav6 .x18 (by decide) (by decide), hx18, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  have hpcLS : pcAt (myBase + TOWER_OFF_COMBINE + 11) + signExtend21 (relJalOff (myBase + TOWER_OFF_COMBINE + 11) B.vecLShift) =
      pcAt B.vecLShift := pcAt_jl_abs (by unfold TOWER_OFF_COMBINE; omega) (by have := hB.hSmall; omega)
  obtain ⟨l5, rl5, hpcl5, hml5, hx1_l5, hrl5⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hS.comb (k := 11) (hfl 11 (by decide)) hpcl4) hpcl4 hpcLS (by decide)
  have rl05 := ((((rl0.thenDo rl1).thenDo rl2).thenDo rl3).thenDo rl4).thenDo rl5
  have hml5_u7 : l5.mem = u7.mem := hml5.trans (hml4.trans (hml3.trans (hml2.trans (hml1.trans hml0))))
  have hsav_l5 : ∀ r, IsBabaiSaved r → r ≠ .x1 → l5.getReg r = s.getReg r := fun r hr h1 => by
    have hne := isBabaiSaved_ne_trArgs hr
    exact (hrl5 r h1).trans ((hrl4 r hne.2.2.2.2.2.2.1).trans ((hrl3 r hne.2.2.2.2.2.1).trans
      ((hrl2 r hne.2.2.2.2.1).trans ((hrl1 r hne.2.2.2.1).trans ((hrl0 r).trans ((hsav7 r hr).trans (hsav6 r hr h1)))))))
  obtain ⟨l6, rl6, hpcl6, hmo_l6, hsav_l6, hlsh⟩ :=
    vecLShift_spec (regions := regions) hB.hVecLShift hWDecBuf.toRead hWDecBuf hWDecLt (Or.inl rfl)
      (by omega) hsh (by unfold TOWER_OFF_COMBINE; omega) hpcl5 hx1_l5
      (by rw [hrl5 .x10 (by decide), hrl4 .x10 (by decide), hrl3 .x10 (by decide), hrl2 .x10 (by decide),
              hx10_l1, hrl0 .x19, hsav7 .x19 (by decide), hsav6 .x19 (by decide) (by decide), hx19, Common.bv64_add_sext12_nat (by decide)])
      (by rw [hrl5 .x11 (by decide), hrl4 .x11 (by decide), hrl3 .x11 (by decide), hx11_l2, hrl1 .x19 (by decide),
              hrl0 .x19, hsav7 .x19 (by decide), hsav6 .x19 (by decide) (by decide), hx19, Common.bv64_add_sext12_nat (by decide)])
      (by rw [hrl5 .x12 (by decide), hrl4 .x12 (by decide), hx12_l3, hrl2 .x25 (by decide), hrl1 .x25 (by decide),
              hrl0 .x25, hsav7 .x25 (by decide), hsav6 .x25 (by decide) (by decide), hx25])
      (by rw [hrl5 .x13 (by decide), hx13_l4]
          have : rdW l3 (descPtr + 32) = rdW s (descPtr + 32) := by
            have h1 : rdW l3 (descPtr + 32) = rdW u7 (descPtr + 32) := by unfold rdW MachineState.getMem; rw [hml3, hml2, hml1, hml0]
            rw [h1, hmo7 _ (by omega) (by omega), hmo6 _ (by omega) (by omega)]
          rw [show descPtr + 8 * 4 = descPtr + 32 by omega, this]; exact hDescMem.2.2.2.2.1)
  have hdecEq : ∀ j : Fin m, rdW l6 (wScratch + 1920 + 8 * j.val) = (BitVec.ofInt 64 (vStored j)) <<< d.shift := fun j => by
    rw [hlsh j]
    have h1 : rdW l5 (wScratch + 1920 + 8 * j.val) = rdW u7 (wScratch + 1920 + 8 * j.val) := by
      unfold rdW MachineState.getMem; rw [hml5_u7]
    rw [h1]; congr 1
    apply BitVec.eq_of_toInt_eq
    have hj : (rdW u7 (wScratch + 1920 + 8 * j.val)).toInt = vStored j := congrFun hread7 j
    have hb := hSafe.1 j
    rw [hj, BitVec.toInt_ofInt]
    exact (Int.bmod_eq_of_le (by omega) (by omega)).symm
  -- [12..19]: call vecAvg(wInPtr, wDec, dstPtr, m), return a0 = 1
  obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.comb (k := 12) (hfl 12 (by decide)) hpcl6) hpcl6 hSpBuf.toRead
      (i := 1) (by decide) (by rw [hsav_l6 .x20 (by decide), hsav_l5 .x20 (by decide) (by decide), hx20, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx11_a2, hra2⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hS.comb (k := 13) (hfl 13 (by decide)) hpca1) hpca1 (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx12_a3, hra3⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.comb (k := 14) (hfl 14 (by decide)) hpca2) hpca2 hSpBuf.toRead
      (i := 2) (by decide) (by rw [hra2 .x20 (by decide), hra1 .x20 (by decide), hsav_l6 .x20 (by decide),
          hsav_l5 .x20 (by decide) (by decide), hx20, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx13_a4, hra4⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hS.comb (k := 15) (hfl 15 (by decide)) hpca3) hpca3 (by decide)
  have hpcAvg : pcAt (myBase + TOWER_OFF_COMBINE + 16) + signExtend21 (relJalOff (myBase + TOWER_OFF_COMBINE + 16) B.vecAvg) =
      pcAt B.vecAvg := pcAt_jl_abs (by unfold TOWER_OFF_COMBINE; omega) (by have := hB.hSmall; omega)
  obtain ⟨a5, ra5, hpca5, hma5, hx1_a5, hra5⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hS.comb (k := 16) (hfl 16 (by decide)) hpca4) hpca4 hpcAvg (by decide)
  have ra15 := (((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5
  have hma5_l6 : a5.mem = l6.mem := hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))
  have hsav_a5 : ∀ r, IsBabaiSaved r → r ≠ .x1 → a5.getReg r = s.getReg r := fun r hr h1 => by
    have hne := isBabaiSaved_ne_trArgs hr
    exact (hra5 r h1).trans ((hra4 r hne.2.2.2.2.2.2.1).trans ((hra3 r hne.2.2.2.2.2.1).trans
      ((hra2 r hne.2.2.2.2.1).trans ((hra1 r hne.2.2.2.1).trans ((hsav_l6 r hr).trans (hsav_l5 r hr h1))))))
  have hsp_l6 : rdW l6 spTower = pcAt ret ∧ rdW l6 (spTower + 8) = BitVec.ofNat 64 wInPtr ∧
      rdW l6 (spTower + 16) = BitVec.ofNat 64 dstPtr := by
    have hf : ∀ off, off < 32 → rdW l6 (spTower + off) = rdW u6 (spTower + off) := fun off ho => by
      rw [hmo_l6 _ (by omega) (by omega)]
      have : rdW l5 (spTower + off) = rdW u7 (spTower + off) := by unfold rdW MachineState.getMem; rw [hml5_u7]
      exact this.trans (hmo7 _ (by omega) (by omega))
    exact ⟨by simpa only [Nat.add_zero] using (hf 0 (by decide)).trans (by simpa only [Nat.add_zero] using hsp6.1),
           (hf 8 (by decide)).trans hsp6.2.1, (hf 16 (by decide)).trans hsp6.2.2⟩
  obtain ⟨a6, ra6, hpca6, hmo_a6, hsav_a6, havg⟩ :=
    vecAvg_spec (regions := regions) hB.hVecAvg hWInBuf hWDecBuf.toRead hDstBuf hWInLt
      (Or.inr hDisjDstWIn) (Or.inr hDisjDstWDec) (by omega) (by unfold TOWER_OFF_COMBINE; omega) hpca5 hx1_a5
      (by rw [hra5 .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide),
              hx10_a1, show spTower + 8 * 1 = spTower + 8 by omega]; exact hsp_l6.2.1)
      (by rw [hra5 .x11 (by decide), hra4 .x11 (by decide), hra3 .x11 (by decide), hx11_a2, hra1 .x19 (by decide),
              hsav_l6 .x19 (by decide), hsav_l5 .x19 (by decide) (by decide), hx19, Common.bv64_add_sext12_nat (by decide)])
      (by rw [hra5 .x12 (by decide), hra4 .x12 (by decide), hx12_a3]
          have : rdW a2 (spTower + 16) = rdW l6 (spTower + 16) := by unfold rdW MachineState.getMem; rw [hma2, hma1]
          rw [show spTower + 8 * 2 = spTower + 16 by omega, this]; exact hsp_l6.2.2)
      (by rw [hra5 .x13 (by decide), hx13_a4, hra3 .x25 (by decide), hra2 .x25 (by decide), hra1 .x25 (by decide),
              hsav_l6 .x25 (by decide), hsav_l5 .x25 (by decide) (by decide), hx25])
  obtain ⟨f1, rf1, hpcf1, hmf1, hx10_f1, hrf1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hS.comb (k := 17) (hfl 17 (by decide)) hpca6) hpca6 (by decide)
  obtain ⟨f2, rf2, hpcf2, hmf2, hx1_f2, hrf2⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.comb (k := 18) (hfl 18 (by decide)) hpcf1) hpcf1 hSpBuf.toRead
      (i := 0) (by decide) (by rw [hrf1 .x20 (by decide), hsav_a6 .x20 (by decide), hsav_a5 .x20 (by decide) (by decide),
          hx20, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  have hx1_f2eq : f2.getReg .x1 = pcAt ret := by
    rw [hx1_f2, Nat.mul_zero, Nat.add_zero]
    have : rdW f1 spTower = rdW a6 spTower := by unfold rdW MachineState.getMem; rw [hmf1]
    rw [this, hmo_a6 spTower (by omega) (by omega)]
    have : rdW a5 spTower = rdW l6 spTower := by unfold rdW MachineState.getMem; rw [hma5_l6]
    exact this.trans hsp_l6.1
  obtain ⟨sf, rf3, hpcf, hmf3, hrf3⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hS.comb (k := 19) (hfl 19 (by decide)) hpcf2) hpcf2 hx1_f2eq hret
  have rAll := ((((((GuardedRunsLe.of_exact r06).thenDo ru7).thenDo
      (GuardedRunsLe.of_exact rl05)).thenDo rl6).thenDo
      (GuardedRunsLe.of_exact ra15)).thenDo ra6).thenDo (GuardedRunsLe.of_exact ((rf1.thenDo rf2).thenDo rf3))
  have hmf_a6 : sf.mem = a6.mem := hmf3.trans (hmf2.trans hmf1)
  refine ⟨sf, rAll.mono (by omega) (by omega), hpcf,
    (hrf3 .x10).trans ((hrf2 .x10 (by decide)).trans (hx10_f1.trans (sext12_ofNat (by decide)))),
    fun a ha hsp hwd hdst => ?_, fun r hr => ?_, ?_⟩
  · have h1 : rdW sf a = rdW a6 a := by unfold rdW MachineState.getMem; rw [hmf_a6]
    rw [h1, hmo_a6 a ha hdst]
    have h2 : rdW a5 a = rdW l6 a := by unfold rdW MachineState.getMem; rw [hma5_l6]
    rw [h2, hmo_l6 a ha hwd]
    have h3 : rdW l5 a = rdW u7 a := by unfold rdW MachineState.getMem; rw [hml5_u7]
    exact h3.trans ((hmo7 a ha hwd).trans (hmo6 a ha hsp))
  · by_cases h1 : r = .x1
    · subst h1; exact (hrf3 .x1).trans (hx1_f2eq.trans hra.symm)
    · exact (hrf3 r).trans ((hrf2 r h1).trans ((hrf1 r (isBabaiSaved_ne_trArgs hr).2.2.2.1).trans
        ((hsav_a6 r hr).trans (hsav_a5 r hr h1))))
  · have hsf_eq : readIntVec sf dstPtr m = readIntVec a6 dstPtr m :=
      funext fun j => by unfold readIntVec rdW MachineState.getMem; rw [hmf_a6]
    rw [hsf_eq, havg]
    refine funext fun j => ?_
    have hA : readIntVec a5 wInPtr m j = readIntVec s wInPtr m j := by
      unfold readIntVec
      have h1 : rdW a5 (wInPtr + 8 * j.val) = rdW l6 (wInPtr + 8 * j.val) := by unfold rdW MachineState.getMem; rw [hma5_l6]
      rw [h1, hmo_l6 _ (by omega) (by omega)]
      have h2 : rdW l5 (wInPtr + 8 * j.val) = rdW u7 (wInPtr + 8 * j.val) := by unfold rdW MachineState.getMem; rw [hml5_u7]
      rw [h2, hmo7 _ (by omega) (by omega), hmo6 _ (by omega) (by omega)]
    have hB' : readIntVec a5 (wScratch + 1920) m j = ((BitVec.ofInt 64 (vStored j)) <<< d.shift).toInt := by
      unfold readIntVec
      have h1 : rdW a5 (wScratch + 1920 + 8 * j.val) = rdW l6 (wScratch + 1920 + 8 * j.val) := by
        unfold rdW MachineState.getMem; rw [hma5_l6]
      rw [h1, hdecEq j]
    rw [hA, hB']

end Submission.Tower
