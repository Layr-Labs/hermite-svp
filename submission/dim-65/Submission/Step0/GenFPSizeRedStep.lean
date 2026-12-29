import Submission.Step0.GenFPPsiMod

/-!
# Relocatable Fixed-Point Size-Reduction Code & Factored Sub-Lemmas (`GenFPSizeRedStep`)

100% relocatable RV64IM 1-pass backward size-reduction (`fpSizeRedCode`, 163 instrs) over
`SliceAt`, `Step0LeafBases`, and `Step0Mem`, supporting BOTH Step 0 (`trackPsi = 0`) and
Step 1 (`trackPsi = 1`, updating `ψ[i] := (ψ[i] - q · ψ[j]) mod p` via `fpPsiSubModCode`).

Every sub-phase (`sr_load_btmp_spec`, `sr_compute_q_spec`, `sr_inner_B_spec`, `sr_inner_MU_spec`,
`sr_store_btmp_spec`) is proved separately (`≤ 25` RV64IM steps each) and composed in
`GenFPSizeRed.lean` into `fpSizeRed_spec`!
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

-- =====================================================================
-- Section 1: Helpers & Relocatable `fpSizeRedCode` (163 instrs)
-- =====================================================================

theorem sr_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

theorem sr_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

theorem sr_cs_notTemp {r : Reg} (h : IsCalleeSaved r) : IsNotTemp r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem sr_cs_mulPres {r : Reg} (h : IsCalleeSaved r) : MulPreserved r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem sr_lui_001 : ((BitVec.ofNat 20 0x001).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_PB0 := by decide
theorem sr_lui_052 : ((BitVec.ofNat 20 0x052).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_BTMP := by decide
theorem sr_lui_057 : ((BitVec.ofNat 20 0x057).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_MU_ROW := by decide
theorem sr_lui_059 : ((BitVec.ofNat 20 0x059).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_MU := by decide
theorem sr_lui_0B0 : ((BitVec.ofNat 20 0x0B0).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_DIVTMP := by decide

theorem sr_slli5 {n : Nat} (hn : 32 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< (5 : BitVec 6).toNat = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, show (5 : BitVec 6).toNat = 5 by decide,
      bv64_toNat_eq (by omega), bv64_toNat_eq hn, Nat.shiftLeft_eq]
  have : 2 ^ 5 = 32 := by decide
  rw [this, Nat.mul_comm, Nat.mod_eq_of_lt hn]

/-- Address of `c`-th `7`-limb entry in `BTMP` (`sb + OFF_BTMP + 56 * c`). -/
abbrev btmpAddr (sb c : Nat) : Nat := sb + OFF_BTMP + 56 * c

theorem Step0Mem.btmp_ok {regions : MemoryRegions} {image : Image} {sb c : Nat}
    (mem : Step0Mem regions image sb) (hc : c < 65) :
    BufOk regions image (btmpAddr sb c) 7 true := by
  have h := mem.sub_bufOk (byteOff := OFF_BTMP + 56 * c) (words := 7)
    (by unfold OFF_BTMP; omega) (by unfold OFF_BTMP REGION_AB_BYTES; omega)
  rwa [show sb + (OFF_BTMP + 56 * c) = btmpAddr sb c by unfold btmpAddr; omega] at h

/-- Modified region of `fpSizeRedCode`: `DIVTMP[0..304)`, `FP_TB[0..12*112)`, `BTMP[0..65*56)`,
row `i` of `B`, `MU_row[0..i-1]`, and (when `trackPsi ≠ 0`) `psi[i]`. -/
def SizeRedMod (sb k i trackPsi a : Nat) : Prop :=
  (sb + OFF_DIVTMP ≤ a ∧ a < sb + OFF_DIVTMP + 304) ∨
  (fpSlotAddr sb 0 ≤ a ∧ a < fpSlotAddr sb 12) ∨
  (sb + OFF_BTMP ≤ a ∧ a < sb + OFF_BTMP + 56 * k) ∨
  (bEntryAddr sb k i 0 ≤ a ∧ a < bEntryAddr sb k i 0 + 32 * k) ∨
  (sb + OFF_MU_ROW ≤ a ∧ a < sb + OFF_MU_ROW + 112 * i) ∨
  (trackPsi ≠ 0 ∧ psiEntryAddr sb i ≤ a ∧ a < psiEntryAddr sb i + 32)

/-- Relocatable 1-pass backward size-reduction routine (`163` instrs):
size-reduces row `i` (`1 ≤ i < 65`) against `j = i - 1` down to `0` using `BTMP` (`7` limbs)
and `MU_row[0..i-1]` (`14` limbs), optionally updating `psi[i]` mod `p` when `trackPsi ≠ 0`.
Args: `x10 = sb`, `x11 = k`, `x12 = i`, `x13 = trackPsi`, `x1 = pcAt ret`.
Preserves ALL `IsCalleeSaved`! -/
def fpSizeRedCode (myBase : Nat) (B : Step0LeafBases) (bPsi : Nat) : List Instruction :=
  -- Prologue (0..12): save ra, x18..x27 at sb + OFF_DIVTMP + 0..80
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0x0B0))                 -- 0:  OFF_DIVTMP
  , .base (.ADD  .x5  .x10 .x5)                                -- 1:  sb + OFF_DIVTMP
  , .base (.SD   .x5  .x1  (0 : BitVec 12))                    -- 2:  ra
  , .base (.SD   .x5  .x18 (8 : BitVec 12))                    -- 3:  x18
  , .base (.SD   .x5  .x19 (16 : BitVec 12))                   -- 4:  x19
  , .base (.SD   .x5  .x20 (24 : BitVec 12))                   -- 5:  x20
  , .base (.SD   .x5  .x21 (32 : BitVec 12))                   -- 6:  x21
  , .base (.SD   .x5  .x22 (40 : BitVec 12))                   -- 7:  x22
  , .base (.SD   .x5  .x23 (48 : BitVec 12))                   -- 8:  x23
  , .base (.SD   .x5  .x24 (56 : BitVec 12))                   -- 9:  x24
  , .base (.SD   .x5  .x25 (64 : BitVec 12))                   -- 10: x25
  , .base (.SD   .x5  .x26 (72 : BitVec 12))                   -- 11: x26
  , .base (.SD   .x5  .x27 (80 : BitVec 12))                   -- 12: x27
  -- Setup (13..24): x18=sb, x19=k, x20=i, x21=trackPsi, x22=bEntryAddr sb k i 0, x25=slot 0, x27=BTMP
  , .base (.ADDI .x18 .x10 (0 : BitVec 12))                    -- 13: x18 = sb
  , .base (.ADDI .x19 .x11 (0 : BitVec 12))                    -- 14: x19 = k
  , .base (.ADDI .x20 .x12 (0 : BitVec 12))                    -- 15: x20 = i
  , .base (.ADDI .x21 .x13 (0 : BitVec 12))                    -- 16: x21 = trackPsi
  , .base (.MUL  .x5  .x20 .x19)                               -- 17: i * k
  , .base (.SLLI .x5  .x5  (5 : BitVec 6))                     -- 18: 32 * i * k
  , .base (.LUI  .x22 (BitVec.ofNat 20 0x001))                 -- 19: OFF_PB0
  , .base (.ADD  .x22 .x18 .x22)                               -- 20: sb + OFF_PB0
  , .base (.ADD  .x22 .x22 .x5)                                -- 21: x22 = bEntryAddr sb k i 0
  , .base (.ADDI .x25 .x18 (256 : BitVec 12))                  -- 22: x25 = fpSlotAddr sb 0
  , .base (.LUI  .x27 (BitVec.ofNat 20 0x052))                 -- 23: OFF_BTMP
  , .base (.ADD  .x27 .x18 .x27)                               -- 24: x27 = sb + OFF_BTMP
  -- Init slot 1 = 2^383 (25..30)
  , .base (.ADDI .x10 .x25 (112 : BitVec 12))                  -- 25: slot 1
  , .base (.ADDI .x11 .x0  (14 : BitVec 12))                   -- 26: 14
  , .base (.JAL  .x1  (relJalOff (myBase + 27) B.bZero))       -- 27: biZero(slot 1, 14)
  , .base (.ADDI .x5  .x0  (1 : BitVec 12))                    -- 28: 1
  , .base (.SLLI .x5  .x5  (63 : BitVec 6))                    -- 29: 2^63
  , .base (.SD   .x25 .x5  (152 : BitVec 12))                  -- 30: slot1[5] = 2^63 (slot1 = 2^383)
  -- Phase 1 (31..43): load B[i][0..k-1] (4 limbs) -> BTMP[0..k-1] (7 limbs)
  , .base (.ADDI .x24 .x0  (0 : BitVec 12))                    -- 31: c = 0
  , .base (.BGEU .x24 .x19 (relBranchOff 32 44))               -- 32: if c >= k goto 44
  , .base (.ADDI .x5  .x0  (56 : BitVec 12))                   -- 33: 56
  , .base (.MUL  .x5  .x24 .x5)                                -- 34: 56 * c
  , .base (.ADD  .x10 .x27 .x5)                                -- 35: dst = btmpAddr sb c
  , .base (.SLLI .x6  .x24 (5 : BitVec 6))                     -- 36: 32 * c
  , .base (.ADD  .x11 .x22 .x6)                                -- 37: src = bEntryAddr sb k i c
  , .base (.ADDI .x12 .x0  (4 : BitVec 12))                    -- 38: 4
  , .base (.ADDI .x13 .x0  (7 : BitVec 12))                    -- 39: 7
  , .base (.JAL  .x1  (relJalOff (myBase + 40) B.bSext))       -- 40: biSext
  , .base (.ADDI .x24 .x24 (1 : BitVec 12))                    -- 41: c += 1
  , .base (.JAL  .x0  (relJalOff 42 32))                       -- 42: goto 32
  , .base (.ADDI .x0  .x0  (0 : BitVec 12))                    -- 43: nop
  -- Phase 2 (44..136): backward loop j = i - 1 down to 0
  , .base (.ADDI .x23 .x20 (BitVec.ofInt 12 (-1)))             -- 44: j = i - 1
  , .base (.BLT  .x23 .x0  (relBranchOff 45 137))              -- 45: if j < 0 goto 137
  -- 2a: compute q = (MU_row[j] + 2^383) / 2^384 in slot 0 (46..59)
  , .base (.ADDI .x5  .x0  (112 : BitVec 12))                  -- 46: 112
  , .base (.MUL  .x5  .x23 .x5)                                -- 47: 112 * j
  , .base (.LUI  .x6  (BitVec.ofNat 20 0x057))                 -- 48: OFF_MU_ROW
  , .base (.ADD  .x6  .x18 .x6)                                -- 49: sb + OFF_MU_ROW
  , .base (.ADD  .x11 .x6  .x5)                                -- 50: muRowAddr sb j
  , .base (.ADDI .x10 .x25 (224 : BitVec 12))                  -- 51: slot 2
  , .base (.ADDI .x12 .x25 (112 : BitVec 12))                  -- 52: slot 1 (= 2^383)
  , .base (.ADDI .x13 .x0  (14 : BitVec 12))                   -- 53: 14
  , .base (.JAL  .x1  (relJalOff (myBase + 54) B.bAdd))        -- 54: slot 2 = MU_row[j] + 2^383
  , .base (.ADDI .x10 .x25 (0 : BitVec 12))                    -- 55: slot 0
  , .base (.ADDI .x11 .x25 (224 : BitVec 12))                  -- 56: slot 2
  , .base (.ADDI .x12 .x0  (14 : BitVec 12))                   -- 57: 14
  , .base (.ADDI .x13 .x0  (384 : BitVec 12))                  -- 58: 384
  , .base (.JAL  .x1  (relJalOff (myBase + 59) B.bSar))        -- 59: slot 0 = q
  -- 2b: check if q[0..6] all zero -> skip to 135 (60..73)
  , .base (.LD   .x5  .x25 (0 : BitVec 12))                    -- 60: q[0]
  , .base (.LD   .x6  .x25 (8 : BitVec 12))                    -- 61: q[1]
  , .base (.OR   .x5  .x5  .x6)                                -- 62:
  , .base (.LD   .x6  .x25 (16 : BitVec 12))                   -- 63: q[2]
  , .base (.OR   .x5  .x5  .x6)                                -- 64:
  , .base (.LD   .x6  .x25 (24 : BitVec 12))                   -- 65: q[3]
  , .base (.OR   .x5  .x5  .x6)                                -- 66:
  , .base (.LD   .x6  .x25 (32 : BitVec 12))                   -- 67: q[4]
  , .base (.OR   .x5  .x5  .x6)                                -- 68:
  , .base (.LD   .x6  .x25 (40 : BitVec 12))                   -- 69: q[5]
  , .base (.OR   .x5  .x5  .x6)                                -- 70:
  , .base (.LD   .x6  .x25 (48 : BitVec 12))                   -- 71: q[6]
  , .base (.OR   .x5  .x5  .x6)                                -- 72:
  , .base (.BEQ  .x5  .x0  (relBranchOff 73 135))              -- 73: if q == 0 goto 135
  -- 2c: inner loop A (c = 0..k-1): BTMP[c] -= q * B[j][c] (74..101)
  , .base (.MUL  .x26 .x23 .x19)                               -- 74: j * k
  , .base (.SLLI .x26 .x26 (5 : BitVec 6))                     -- 75: 32 * j * k
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x001))                 -- 76: OFF_PB0
  , .base (.ADD  .x5  .x18 .x5)                                -- 77: sb + OFF_PB0
  , .base (.ADD  .x26 .x5  .x26)                               -- 78: x26 = bEntryAddr sb k j 0
  , .base (.ADDI .x24 .x0  (0 : BitVec 12))                    -- 79: c = 0
  , .base (.BGEU .x24 .x19 (relBranchOff 80 102))              -- 80: if c >= k goto 102
  , .base (.SLLI .x5  .x24 (5 : BitVec 6))                     -- 81: 32 * c
  , .base (.ADD  .x11 .x26 .x5)                                -- 82: bEntryAddr sb k j c
  , .base (.ADDI .x10 .x25 (336 : BitVec 12))                  -- 83: slot 3
  , .base (.ADDI .x12 .x0  (4 : BitVec 12))                    -- 84: 4
  , .base (.ADDI .x13 .x0  (7 : BitVec 12))                    -- 85: 7
  , .base (.JAL  .x1  (relJalOff (myBase + 86) B.bSext))       -- 86: slot 3 = B[j][c]
  , .base (.ADDI .x10 .x25 (448 : BitVec 12))                  -- 87: slot 4
  , .base (.ADDI .x11 .x25 (0 : BitVec 12))                    -- 88: slot 0 (q)
  , .base (.ADDI .x12 .x25 (336 : BitVec 12))                  -- 89: slot 3
  , .base (.ADDI .x13 .x0  (7 : BitVec 12))                    -- 90: 7
  , .base (.JAL  .x1  (relJalOff (myBase + 91) B.bMulS))       -- 91: slot 4 = q * B[j][c]
  , .base (.ADDI .x5  .x0  (56 : BitVec 12))                   -- 92: 56
  , .base (.MUL  .x5  .x24 .x5)                                -- 93: 56 * c
  , .base (.ADD  .x10 .x27 .x5)                                -- 94: btmpAddr sb c
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))                    -- 95: btmpAddr sb c
  , .base (.ADDI .x12 .x25 (448 : BitVec 12))                  -- 96: slot 4
  , .base (.ADDI .x13 .x0  (7 : BitVec 12))                    -- 97: 7
  , .base (.JAL  .x1  (relJalOff (myBase + 98) B.bSub))        -- 98: BTMP[c] -= slot 4
  , .base (.ADDI .x24 .x24 (1 : BitVec 12))                    -- 99: c += 1
  , .base (.JAL  .x0  (relJalOff 100 80))                      -- 100: goto 80
  , .base (.ADDI .x0  .x0  (0 : BitVec 12))                    -- 101: nop
  -- 2d: inner loop B (l = 0..j-1): MU_row[l] -= q * MU[j, l] (102..129)
  , .base (.ADDI .x5  .x23 (BitVec.ofInt 12 (-1)))             -- 102: j - 1
  , .base (.MUL  .x5  .x23 .x5)                                -- 103: j * (j - 1)
  , .base (.SRLI .x5  .x5  (1 : BitVec 6))                     -- 104: j*(j-1)/2
  , .base (.ADDI .x6  .x0  (56 : BitVec 12))                   -- 105: 56
  , .base (.MUL  .x5  .x5  .x6)                                -- 106: 56*(j*(j-1)/2)
  , .base (.LUI  .x26 (BitVec.ofNat 20 0x059))                 -- 107: OFF_MU
  , .base (.ADD  .x26 .x18 .x26)                               -- 108: sb + OFF_MU
  , .base (.ADD  .x26 .x26 .x5)                                -- 109: x26 = muTriAddr sb j 0
  , .base (.ADDI .x24 .x0  (0 : BitVec 12))                    -- 110: l = 0
  , .base (.BGEU .x24 .x23 (relBranchOff 111 130))             -- 111: if l >= j goto 130
  , .base (.ADDI .x5  .x0  (56 : BitVec 12))                   -- 112: 56
  , .base (.MUL  .x5  .x24 .x5)                                -- 113: 56 * l
  , .base (.ADD  .x12 .x26 .x5)                                -- 114: muTriAddr sb j l
  , .base (.ADDI .x10 .x25 (448 : BitVec 12))                  -- 115: slot 4
  , .base (.ADDI .x11 .x25 (0 : BitVec 12))                    -- 116: slot 0 (q)
  , .base (.ADDI .x13 .x0  (7 : BitVec 12))                    -- 117: 7
  , .base (.JAL  .x1  (relJalOff (myBase + 118) B.bMulS))      -- 118: slot 4 = q * MU[j, l]
  , .base (.ADDI .x5  .x0  (112 : BitVec 12))                  -- 119: 112
  , .base (.MUL  .x5  .x24 .x5)                                -- 120: 112 * l
  , .base (.LUI  .x6  (BitVec.ofNat 20 0x057))                 -- 121: OFF_MU_ROW
  , .base (.ADD  .x6  .x18 .x6)                                -- 122: sb + OFF_MU_ROW
  , .base (.ADD  .x10 .x6  .x5)                                -- 123: muRowAddr sb l
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))                    -- 124: muRowAddr sb l
  , .base (.ADDI .x12 .x25 (448 : BitVec 12))                  -- 125: slot 4
  , .base (.ADDI .x13 .x0  (14 : BitVec 12))                   -- 126: 14
  , .base (.JAL  .x1  (relJalOff (myBase + 127) B.bSub))       -- 127: MU_row[l] -= slot 4
  , .base (.ADDI .x24 .x24 (1 : BitVec 12))                    -- 128: l += 1
  , .base (.JAL  .x0  (relJalOff 129 111))                     -- 129: goto 111
  -- 2e: optional psi[i] := (psi[i] - q * psi[j]) mod p (130..134)
  , .base (.BEQ  .x21 .x0  (relBranchOff 130 135))             -- 130: if trackPsi == 0 goto 135
  , .base (.ADDI .x10 .x18 (0 : BitVec 12))                    -- 131: sb
  , .base (.ADDI .x11 .x20 (0 : BitVec 12))                    -- 132: i
  , .base (.ADDI .x12 .x23 (0 : BitVec 12))                    -- 133: j
  , .base (.JAL  .x1  (relJalOff (myBase + 134) bPsi))         -- 134: fpPsiSubMod(sb, i, j)
  -- 2f: j -= 1 & loop back (135..136)
  , .base (.ADDI .x23 .x23 (BitVec.ofInt 12 (-1)))             -- 135: j -= 1
  , .base (.JAL  .x0  (relJalOff 136 45))                      -- 136: goto 45
  -- Phase 3 (137..148): store BTMP[0..k-1] low 4 limbs -> B[i][0..k-1]
  , .base (.ADDI .x24 .x0  (0 : BitVec 12))                    -- 137: c = 0
  , .base (.BGEU .x24 .x19 (relBranchOff 138 149))             -- 138: if c >= k goto 149
  , .base (.SLLI .x5  .x24 (5 : BitVec 6))                     -- 139: 32 * c
  , .base (.ADD  .x10 .x22 .x5)                                -- 140: bEntryAddr sb k i c
  , .base (.ADDI .x6  .x0  (56 : BitVec 12))                   -- 141: 56
  , .base (.MUL  .x6  .x24 .x6)                                -- 142: 56 * c
  , .base (.ADD  .x11 .x27 .x6)                                -- 143: btmpAddr sb c
  , .base (.ADDI .x12 .x0  (4 : BitVec 12))                    -- 144: 4
  , .base (.JAL  .x1  (relJalOff (myBase + 145) B.bCopy))      -- 145: biCopy
  , .base (.ADDI .x24 .x24 (1 : BitVec 12))                    -- 146: c += 1
  , .base (.JAL  .x0  (relJalOff 147 138))                     -- 147: goto 138
  , .base (.ADDI .x0  .x0  (0 : BitVec 12))                    -- 148: nop
  -- Epilogue (149..162): restore ra, x18..x27 & ret
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x0B0))                 -- 149: OFF_DIVTMP
  , .base (.ADD  .x5  .x18 .x5)                                -- 150: sb + OFF_DIVTMP
  , .base (.LD   .x1  .x5  (0 : BitVec 12))                    -- 151: ra
  , .base (.LD   .x27 .x5  (80 : BitVec 12))                   -- 152: x27
  , .base (.LD   .x26 .x5  (72 : BitVec 12))                   -- 153: x26
  , .base (.LD   .x25 .x5  (64 : BitVec 12))                   -- 154: x25
  , .base (.LD   .x24 .x5  (56 : BitVec 12))                   -- 155: x24
  , .base (.LD   .x23 .x5  (48 : BitVec 12))                   -- 156: x23
  , .base (.LD   .x22 .x5  (40 : BitVec 12))                   -- 157: x22
  , .base (.LD   .x21 .x5  (32 : BitVec 12))                   -- 158: x21
  , .base (.LD   .x20 .x5  (24 : BitVec 12))                   -- 159: x20
  , .base (.LD   .x19 .x5  (16 : BitVec 12))                   -- 160: x19
  , .base (.LD   .x18 .x5  (8 : BitVec 12))                    -- 161: x18
  , .base (.JALR .x0  .x1  (0 : BitVec 12))                    -- 162: ret
  ]

theorem fpSizeRedCode_len (myBase : Nat) (B : Step0LeafBases) (bPsi : Nat) :
    (fpSizeRedCode myBase B bPsi).length = 163 := rfl

-- =====================================================================
-- Section 2: Pure Functional Mirror of Backward Size-Reduction
-- =====================================================================

/-- Pure single-step state `(row, muRow, psiI)` updated by `j` from `i - 1` down to `0`. -/
structure SRState where
  row   : Nat → Int
  muRow : Nat → Int
  psiI  : Nat

/-- Exact single backward size-reduction step at index `j`:
`q = (muRow j + 2^383) / 2^384`, `row c -= q * B j c`, `muRow l -= q * MU j l`,
and when `trackPsi ≠ 0`, `psiI := ((psiI - q * psi j) % p).toNat`. -/
def srStepFn (Bmat : Nat → Nat → Int) (MU : Nat → Nat → Int) (psi : Nat → Nat)
    (p trackPsi j : Nat) (st : SRState) : SRState :=
  let q := (st.muRow j + (2 : Int) ^ 383) / (2 : Int) ^ 384
  if q = 0 then st else
  { row := fun c => st.row c - q * Bmat j c
  , muRow := fun l => if l < j then st.muRow l - q * MU j l else st.muRow l
  , psiI := if trackPsi = 0 then st.psiI
            else (((st.psiI : Int) - q * (psi j : Int)) % (p : Int)).toNat }

/-- Pure `rem`-step backward size-reduction (`j = rem - 1` down to `0`). -/
def srLoopFn (Bmat : Nat → Nat → Int) (MU : Nat → Nat → Int) (psi : Nat → Nat)
    (p trackPsi : Nat) : Nat → SRState → SRState
  | 0, st => st
  | rem + 1, st => srLoopFn Bmat MU psi p trackPsi rem (srStepFn Bmat MU psi p trackPsi rem st)

/-- Fit predicate ensuring all intermediate `7`-limb and `14`-limb arithmetic in step `j` stays in bounds. -/
def SRStepFit (Bmat : Nat → Nat → Int) (MU : Nat → Nat → Int) (k j : Nat) (st : SRState) : Prop :=
  let q := (st.muRow j + (2 : Int) ^ 383) / (2 : Int) ^ 384
  (-(2 ^ 895 : Int) ≤ st.muRow j + (2 : Int) ^ 383 ∧ st.muRow j + (2 : Int) ^ 383 < 2 ^ 895) ∧
  (-(2 ^ 255 : Int) ≤ q ∧ q < 2 ^ 255) ∧
  (∀ c < k, -(2 ^ 447 : Int) ≤ q * Bmat j c ∧ q * Bmat j c < 2 ^ 447 ∧
            -(2 ^ 447 : Int) ≤ st.row c - q * Bmat j c ∧ st.row c - q * Bmat j c < 2 ^ 447) ∧
  (∀ l < j, -(2 ^ 895 : Int) ≤ st.muRow l - q * MU j l ∧ st.muRow l - q * MU j l < 2 ^ 895)

-- =====================================================================
-- Section 3: Factored Sub-Lemmas (each ≤ 25 RV64IM steps)
-- =====================================================================

private theorem getS_slot1_pow383 {s : State} {p : Nat}
    (h5 : rdW s (p + 8 * 5) = (1#64 <<< 63))
    (hoth : ∀ w < 14, w ≠ 5 → rdW s (p + 8 * w) = 0#64) :
    getS s p 14 = (2 : Int) ^ 383 := by
  have hu : getU s p 14 = 2 ^ 383 := by
    unfold getU
    rw [Finset.sum_eq_single 5]
    · rw [h5, show ((1#64 <<< 63) : BitVec 64).toNat = 2 ^ 63 by decide,
          show 64 * 5 = 320 by decide, ← Nat.pow_add]
    · intro w hw hne
      rw [hoth w (Finset.mem_range.mp hw) hne, show (0#64).toNat = 0 from rfl, Nat.zero_mul]
    · intro h5'; exact absurd (Finset.mem_range.mpr (by decide)) h5'
  rw [getS_eq_getU_sub_sign s p 14 (by decide), show 14 - 1 = 13 by decide,
      hoth 13 (by decide) (by decide), show (0#64).toNat = 0 from rfl, if_pos (by decide), Int.sub_zero, hu]
  rfl

private theorem sr_bor_zero_iff (a b : BitVec 64) : (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h; constructor
    · apply BitVec.eq_of_getLsbD_eq; intro t ht
      have h1 := congrArg (fun v => v.getLsbD t) h
      rw [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h1
      rw [BitVec.getLsbD_zero]; exact h1.1
    · apply BitVec.eq_of_getLsbD_eq; intro t ht
      have h1 := congrArg (fun v => v.getLsbD t) h
      rw [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h1
      rw [BitVec.getLsbD_zero]; exact h1.2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem getS7_zero_iff {s : State} {p : Nat} :
    getS s p 7 = 0 ↔ ∀ w < 7, rdW s (p + 8 * w) = 0#64 := by
  constructor
  · intro h0
    have hlt := getU_lt s p 7
    have hu0 : getU s p 7 = 0 := by
      rw [getS_eq_getU_sub_sign s p 7 (by decide)] at h0
      split_ifs at h0 with htop
      · omega
      · have : (getU s p 7 : Int) < (2 : Int) ^ 448 := by exact_mod_cast hlt
        omega
    exact (getU_eq_zero_iff s p 7).mp hu0
  · intro hz
    exact getS_eq_zero_of_getU_zero (by decide) ((getU_eq_zero_iff s p 7).mpr hz)

/-- Sub-lemma 1 (offsets `31..44`): loads `B[i][0..k-1]` (`4` limbs) sign-extended into `BTMP[0..k-1]` (`7` limbs). -/
theorem sr_load_btmp_spec {regions : MemoryRegions} {image : Image}
    {myBase bPsi sb k i : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image myBase (fpSizeRedCode myBase B bPsi))
    (hB : B.SlicesOk image) (hmy : myBase + 163 < 2 ^ 17)
    (mem : Step0Mem regions image sb) (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hi : i < 65)
    (hpc : s0.pc = pcAt (myBase + 31))
    (hx19 : s0.getReg .x19 = BitVec.ofNat 64 k)
    (hx22 : s0.getReg .x22 = BitVec.ofNat 64 (bEntryAddr sb k i 0))
    (hx27 : s0.getReg .x27 = BitVec.ofNat 64 (sb + OFF_BTMP)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (80 * k + 5) (80 * k + 5) ∧
      sf.pc = pcAt (myBase + 44) ∧
      MemExcept s0 sf (fun a => sb + OFF_BTMP ≤ a ∧ a < sb + OFF_BTMP + 56 * k) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → sf.getReg r = s0.getReg r) ∧
      (∀ c < k, getS sf (btmpAddr sb c) 7 = getS s0 (bEntryAddr sb k i c) 4) := by
  have hfl : ∀ t < 163, t < (fpSizeRedCode myBase B bPsi).length := fun t ht => by rw [fpSizeRedCode_len]; exact ht
  have hsb_lt := mem.hsb_lt
  obtain ⟨s1, r1, hpc1, hm1, hx24_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpc) hpc (by decide)
  have hloop : ∀ c ≤ k, ∃ sc : State, GuardedRunsLe regions image s1 sc (80 * c) (80 * c) ∧
      sc.pc = pcAt (myBase + 32) ∧ sc.getReg .x24 = BitVec.ofNat 64 c ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → sc.getReg r = s0.getReg r) ∧
      MemExcept s0 sc (fun a => sb + OFF_BTMP ≤ a ∧ a < sb + OFF_BTMP + 56 * c) ∧
      (∀ t < c, getS sc (btmpAddr sb t) 7 = getS s0 (bEntryAddr sb k i t) 4) := by
    intro c
    induction c with
    | zero =>
      intro _
      refine ⟨s1, GuardedRunsLe.zero _ _ _, hpc1, by rw [hx24_1, sext12_zero],
        fun r _ _ h24 => hr1 r h24, MemExcept.of_mem_eq hm1 _, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
    | succ c ih =>
      intro hc
      obtain ⟨sc, rc, hpcc, hx24c, hregc, hmec, hbtmpc⟩ := ih (by omega)
      have hlt : (sc.getReg .x24).toNat < (sc.getReg .x19).toNat := by
        rw [hx24c, hregc .x19 (by decide) (by decide) (by decide), hx19, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl 32 (by decide)) hpcc) hpcc hlt
      obtain ⟨t2, rt2, hpct2, hmt2, hx5_2, hrt2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 33) (hfl 33 (by decide)) hpct1) hpct1 (by decide)
      obtain ⟨t3, rt3, hpct3, hmt3, hx5_3, hrt3⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 34) (hfl 34 (by decide)) hpct2) hpct2 (by decide)
      obtain ⟨t4, rt4, hpct4, hmt4, hx10_4, hrt4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 35) (hfl 35 (by decide)) hpct3) hpct3 (by decide)
      obtain ⟨t5, rt5, hpct5, hmt5, hx6_5, hrt5⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 36) (hfl 36 (by decide)) hpct4) hpct4 (by decide)
      obtain ⟨t6, rt6, hpct6, hmt6, hx11_6, hrt6⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 37) (hfl 37 (by decide)) hpct5) hpct5 (by decide)
      obtain ⟨t7, rt7, hpct7, hmt7, hx12_7, hrt7⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 38) (hfl 38 (by decide)) hpct6) hpct6 (by decide)
      obtain ⟨t8, rt8, hpct8, hmt8, hx13_8, hrt8⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 39) (hfl 39 (by decide)) hpct7) hpct7 (by decide)
      obtain ⟨tc, rjc, hpctc, hmtc, hx1tc, hrtc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 40) (hfl 40 (by decide)) hpct8) hpct8 (pcAt_jl_small (by omega) hB.hbSext) (by decide)
      have hmtc_c : tc.mem = sc.mem := hmtc.trans (hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))))))
      have hreg_tc : ∀ r, IsCalleeSaved r → r ≠ .x1 → tc.getReg r = sc.getReg r := fun r hcs h1 => by
        have hnt := sr_cs_notTemp hcs
        have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrtc r h1).trans ((hrt8 r h13).trans ((hrt7 r h12).trans ((hrt6 r h11).trans ((hrt5 r hnt.2.1).trans
          ((hrt4 r h10).trans ((hrt3 r hnt.1).trans ((hrt2 r hnt.1).trans (hrt1 r))))))))
      have hx10_tc : tc.getReg .x10 = BitVec.ofNat 64 (btmpAddr sb c) := by
        have h5_3 : t3.getReg .x5 = BitVec.ofNat 64 (56 * c) := by
          rw [hx5_3, hrt2 .x24 (by decide), hrt1 .x24, hx24c, hx5_2,
              show signExtend12 (56 : BitVec 12) = BitVec.ofNat 64 56 by decide, bv64_mul, Nat.mul_comm]
        rw [hrtc .x10 (by decide), hrt8 .x10 (by decide), hrt7 .x10 (by decide), hrt6 .x10 (by decide), hrt5 .x10 (by decide),
            hx10_4, hrt3 .x27 (by decide), hrt2 .x27 (by decide), hrt1 .x27, hregc .x27 (by decide) (by decide) (by decide), hx27, h5_3, bv64_add]
      have hx11_tc : tc.getReg .x11 = BitVec.ofNat 64 (bEntryAddr sb k i c) := by
        have h6_5 : t5.getReg .x6 = BitVec.ofNat 64 (32 * c) := by
          rw [hx6_5, hrt4 .x24 (by decide), hrt3 .x24 (by decide), hrt2 .x24 (by decide), hrt1 .x24, hx24c]; exact sr_slli5 (by omega)
        rw [hrtc .x11 (by decide), hrt8 .x11 (by decide), hrt7 .x11 (by decide), hx11_6,
            hrt5 .x22 (by decide), hrt4 .x22 (by decide), hrt3 .x22 (by decide), hrt2 .x22 (by decide), hrt1 .x22,
            hregc .x22 (by decide) (by decide) (by decide), hx22, h6_5, bv64_add]
        unfold bEntryAddr; congr 1; try omega
      have hB_ok : BufOk regions image (bEntryAddr sb k i c) 4 false := by
        have hmul : i * k + c < 65 * 65 := by nlinarith
        have h := mem.sub_bufOk (byteOff := OFF_PB0 + 32 * (i * k + c)) (words := 4)
          (by unfold OFF_PB0; omega) (by unfold OFF_PB0 REGION_AB_BYTES; omega)
        exact (show BufOk regions image (bEntryAddr sb k i c) 4 true by
          rwa [show sb + (OFF_PB0 + 32 * (i * k + c)) = bEntryAddr sb k i c by unfold bEntryAddr; omega] at h).toRead
      obtain ⟨u1, rsext, hpcu1, hmemu1, hregu1, hsext_val⟩ :=
        biSext_spec hB.hSext (mem.btmp_ok (c := c) (by omega)) hB_ok (by decide) (by decide) (by decide)
          (Or.inr (Or.inr (by unfold bEntryAddr btmpAddr OFF_PB0 OFF_BTMP; have : i * k + c < 65 * 65 := (by nlinarith); omega)))
          (by omega) hpctc hx1tc hx10_tc hx11_tc
          (by rw [hrtc .x12 (by decide), hrt8 .x12 (by decide), hx12_7]; decide)
          (by rw [hrtc .x13 (by decide), hx13_8]; decide)
      obtain ⟨u2, ru2, hpcu2, hmu2, hx24_2, hru2⟩ :=
        step_addi_nat_ex (regions := regions) (off := 1) (fetch_of_slice hslice (k := 41) (hfl 41 (by decide)) hpcu1) hpcu1
          (by decide) (by rw [hregu1 .x24 (by decide), hreg_tc .x24 (by decide) (by decide), hx24c]) (by decide)
      obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 42) (hfl 42 (by decide)) hpcu2) hpcu2
          (sr_pcAt_jl myBase (by omega) (by decide) (by decide))
      have hm_31 : u3.mem = u1.mem := hmu3.trans hmu2
      have hsrc_s0 : getS tc (bEntryAddr sb k i c) 4 = getS s0 (bEntryAddr sb k i c) 4 := getS_congr fun w hw => by
        have : rdW tc (bEntryAddr sb k i c + 8 * w) = rdW sc (bEntryAddr sb k i c + 8 * w) := by unfold rdW MachineState.getMem; rw [hmtc_c]
        rw [this]; exact hmec _ (by unfold bEntryAddr OFF_PB0; have : i * k + c < 65 * 65 := (by nlinarith); omega)
          (by unfold bEntryAddr OFF_PB0 OFF_BTMP; have : i * k + c < 65 * 65 := (by nlinarith); omega)
      have rpre := (((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rjc
      refine ⟨u3, ((rc.thenDo (GuardedRunsLe.of_exact rpre)).thenDo (GuardedRunsLe.of_exact rsext)).thenDo (GuardedRunsLe.of_exact (ru2.thenDo ru3)) |>.mono (by omega) (by omega),
        hpcu3, (hru3 .x24).trans hx24_2,
        fun r hcs h1 h24 => (hru3 r).trans ((hru2 r h24).trans ((hregu1 r hcs).trans ((hreg_tc r hcs h1).trans (hregc r hcs h1 h24)))),
        fun a ha hnot => by
          have : rdW u3 a = rdW u1 a := by unfold rdW MachineState.getMem; rw [hm_31]
          rw [this, hmemu1 a ha (by unfold btmpAddr; omega)]
          have : rdW tc a = rdW sc a := by unfold rdW MachineState.getMem; rw [hmtc_c]
          rw [this]; exact hmec a ha (by omega),
        fun t ht => if htc : t = c then by
          subst htc
          have : getS u3 (btmpAddr sb t) 7 = getS u1 (btmpAddr sb t) 7 := getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_31]
          rw [this, hsext_val, hsrc_s0]
        else by
          have : getS u3 (btmpAddr sb t) 7 = getS sc (btmpAddr sb t) 7 := getS_congr fun w hw => by
            have : rdW u3 (btmpAddr sb t + 8 * w) = rdW u1 (btmpAddr sb t + 8 * w) := by unfold rdW MachineState.getMem; rw [hm_31]
            rw [this, hmemu1 _ (by unfold btmpAddr OFF_BTMP; omega) (by unfold btmpAddr; omega)]
            unfold rdW MachineState.getMem; rw [hmtc_c]
          rw [this]; exact hbtmpc t (by omega)⟩
  obtain ⟨sk, rloop, hpck, hx24k, hregk, hmek, hbtmpk⟩ := hloop k le_rfl
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl 32 (by decide)) hpck) hpck
      (by rw [hx24k, hregk .x19 (by decide) (by decide) (by decide), hx19])
      (sr_pcAt_br myBase (by omega) (by decide) (by decide))
  refine ⟨sf, ((GuardedRunsLe.of_exact r1).thenDo rloop).thenDo (GuardedRunsLe.of_exact rf) |>.mono (by omega) (by omega),
    hpcf,
    fun a ha hnot => by
      have : rdW sf a = rdW sk a := by unfold rdW MachineState.getMem; rw [hmf]
      rw [this]; exact hmek a ha hnot,
    fun r hcs h1 h24 => (hrf r).trans (hregk r hcs h1 h24),
    fun c hc => by
      have : getS sf (btmpAddr sb c) 7 = getS sk (btmpAddr sb c) 7 := getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]
      rw [this]; exact hbtmpk c hc⟩

/-- Sub-lemma 2 (offsets `46..73`): computes `q = (MU_row[j] + 2^383) / 2^384` in `slot 0` and
branches to `135` if `q == 0`, else falls through to `74` with `getS slot0 7 = q ≠ 0`! -/
theorem sr_compute_q_spec {regions : MemoryRegions} {image : Image}
    {myBase bPsi sb j : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image myBase (fpSizeRedCode myBase B bPsi))
    (hB : B.SlicesOk image) (hmy : myBase + 163 < 2 ^ 17)
    (mem : Step0Mem regions image sb) (hj : j < 65)
    (hs1_val : getS s0 (fpSlotAddr sb 1) 14 = (2 : Int) ^ 383)
    (hadd_fit : -(2 ^ 895 : Int) ≤ getS s0 (muRowAddr sb j) 14 + (2 : Int) ^ 383 ∧
      getS s0 (muRowAddr sb j) 14 + (2 : Int) ^ 383 < 2 ^ 895)
    (hq_fit : let q := (getS s0 (muRowAddr sb j) 14 + (2 : Int) ^ 383) / (2 : Int) ^ 384;
      -(2 ^ 447 : Int) ≤ q ∧ q < 2 ^ 447)
    (hpc : s0.pc = pcAt (myBase + 46))
    (hx18 : s0.getReg .x18 = BitVec.ofNat 64 sb)
    (hx23 : s0.getReg .x23 = BitVec.ofNat 64 j)
    (hx25 : s0.getReg .x25 = BitVec.ofNat 64 (fpSlotAddr sb 0)) :
    let q := (getS s0 (muRowAddr sb j) 14 + (2 : Int) ^ 383) / (2 : Int) ^ 384
    ∃ sf : State, GuardedRunsLe regions image s0 sf 500 500 ∧
      sf.pc = pcAt (myBase + if q = 0 then 135 else 74) ∧
      MemExcept s0 sf (fun a => (fpSlotAddr sb 0 ≤ a ∧ a < fpSlotAddr sb 1) ∨
                                (fpSlotAddr sb 2 ≤ a ∧ a < fpSlotAddr sb 3)) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s0.getReg r) ∧
      getS sf (fpSlotAddr sb 0) 7 = q := by
  intro q
  have hfl : ∀ t < 163, t < (fpSizeRedCode myBase B bPsi).length := fun t ht => by rw [fpSizeRedCode_len]; exact ht
  have hsb_lt := mem.hsb_lt
  -- 46..54: biAdd(slot 2, muRowAddr sb j, slot 1, 14)
  obtain ⟨a1, ra1, hpca1, hma1, hx5_1, hra1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 46) (hfl 46 (by decide)) hpc) hpc (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx5_2, hra2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 47) (hfl 47 (by decide)) hpca1) hpca1 (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx6_3, hra3⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 48) (hfl 48 (by decide)) hpca2) hpca2 (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx6_4, hra4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 49) (hfl 49 (by decide)) hpca3) hpca3 (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx11_5, hra5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 50) (hfl 50 (by decide)) hpca4) hpca4 (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx10_6, hra6⟩ := step_addi_nat_ex (regions := regions) (off := 224) (fetch_of_slice hslice (k := 51) (hfl 51 (by decide)) hpca5) hpca5 (by decide) (by rw [hra5 .x25 (by decide), hra4 .x25 (by decide), hra3 .x25 (by decide), hra2 .x25 (by decide), hra1 .x25 (by decide), hx25]) (by decide)
  obtain ⟨a7, ra7, hpca7, hma7, hx12_7, hra7⟩ := step_addi_nat_ex (regions := regions) (off := 112) (fetch_of_slice hslice (k := 52) (hfl 52 (by decide)) hpca6) hpca6 (by decide) (by rw [hra6 .x25 (by decide), hra5 .x25 (by decide), hra4 .x25 (by decide), hra3 .x25 (by decide), hra2 .x25 (by decide), hra1 .x25 (by decide), hx25]) (by decide)
  obtain ⟨a8, ra8, hpca8, hma8, hx13_8, hra8⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 53) (hfl 53 (by decide)) hpca7) hpca7 (by decide)
  obtain ⟨ac, rjac, hpcac, hmac, hx1ac, hrac⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 54) (hfl 54 (by decide)) hpca8) hpca8 (pcAt_jl_small (by omega) hB.hbAdd) (by decide)
  have hmac_0 : ac.mem = s0.mem := hmac.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))))
  have hreg_ac : ∀ r, IsCalleeSaved r → r ≠ .x1 → ac.getReg r = s0.getReg r := fun r hcs h1 => by
    have hnt := sr_cs_notTemp hcs
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrac r h1).trans ((hra8 r h13).trans ((hra7 r h12).trans ((hra6 r h10).trans ((hra5 r h11).trans
      ((hra4 r hnt.2.1).trans ((hra3 r hnt.2.1).trans ((hra2 r hnt.1).trans (hra1 r hnt.1))))))))
  have hx11_ac : ac.getReg .x11 = BitVec.ofNat 64 (muRowAddr sb j) := by
    have h5_2 : a2.getReg .x5 = BitVec.ofNat 64 (112 * j) := by
      rw [hx5_2, hra1 .x23 (by decide), hx23, hx5_1, show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, bv64_mul, Nat.mul_comm]
    rw [hrac .x11 (by decide), hra8 .x11 (by decide), hra7 .x11 (by decide), hra6 .x11 (by decide), hx11_5,
        hx6_4, hra3 .x18 (by decide), hra2 .x18 (by decide), hra1 .x18 (by decide), hx18, hx6_3, sr_lui_057, bv64_add,
        hra4 .x5 (by decide), hra3 .x5 (by decide), h5_2, bv64_add]
  obtain ⟨m1, rm1, hpcm1, hregm1, hmemm1, _, hsum1⟩ :=
    biAdd_spec hB.hAdd (mem.fpSlot_ok (idx := 2) (by decide)) (mem.muRow_ok hj).toRead (mem.fpSlot_ok (idx := 1) (by decide)).toRead
      (by right; left; unfold fpSlotAddr muRowAddr OFF_FP_TB OFF_MU_ROW; omega)
      (by right; right; unfold fpSlotAddr; omega)
      (by decide) (by omega) hpcac hx1ac
      (by rw [hrac .x10 (by decide), hra8 .x10 (by decide), hra7 .x10 (by decide), hx10_6]; unfold fpSlotAddr; congr 1; try omega)
      hx11_ac
      (by rw [hrac .x12 (by decide), hra8 .x12 (by decide), hx12_7]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrac .x13 (by decide), hx13_8]; decide)
  have hs2_val : getS m1 (fpSlotAddr sb 2) 14 = getS s0 (muRowAddr sb j) 14 + (2 : Int) ^ 383 := by
    have hmu : getS ac (muRowAddr sb j) 14 = getS s0 (muRowAddr sb j) 14 := getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmac_0]
    have hs1 : getS ac (fpSlotAddr sb 1) 14 = (2 : Int) ^ 383 := (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmac_0]).trans hs1_val
    have h := getS_add_of_biAdd (by decide) hsum1 (by rw [hmu, hs1]; exact hadd_fit.1) (by rw [hmu, hs1]; exact hadd_fit.2)
    rw [h, hmu, hs1]
  have hreg_m1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m1.getReg r = s0.getReg r := fun r hcs h1 =>
    (hregm1 r hcs).trans (hreg_ac r hcs h1)
  -- 55..59: biSarBits(slot 0, slot 2, 14, 384)
  obtain ⟨b1, rb1, hpcb1, hmb1, hx10_b1, hrb1⟩ := step_addi_nat_ex (regions := regions) (off := 0) (fetch_of_slice hslice (k := 55) (hfl 55 (by decide)) hpcm1) hpcm1 (by decide) (by rw [hreg_m1 .x25 (by decide) (by decide), hx25]) (by decide)
  obtain ⟨b2, rb2, hpcb2, hmb2, hx11_b2, hrb2⟩ := step_addi_nat_ex (regions := regions) (off := 224) (fetch_of_slice hslice (k := 56) (hfl 56 (by decide)) hpcb1) hpcb1 (by decide) (by rw [hrb1 .x25 (by decide), hreg_m1 .x25 (by decide) (by decide), hx25]) (by decide)
  obtain ⟨b3, rb3, hpcb3, hmb3, hx12_b3, hrb3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 57) (hfl 57 (by decide)) hpcb2) hpcb2 (by decide)
  obtain ⟨b4, rb4, hpcb4, hmb4, hx13_b4, hrb4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 58) (hfl 58 (by decide)) hpcb3) hpcb3 (by decide)
  obtain ⟨bc, rjbc, hpcbc, hmbc, hx1bc, hrbc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 59) (hfl 59 (by decide)) hpcb4) hpcb4 (pcAt_jl_small (by omega) hB.hbSar) (by decide)
  have hmbc_1 : bc.mem = m1.mem := hmbc.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))
  have hreg_bc : ∀ r, IsCalleeSaved r → r ≠ .x1 → bc.getReg r = s0.getReg r := fun r hcs h1 => by
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrbc r h1).trans ((hrb4 r h13).trans ((hrb3 r h12).trans ((hrb2 r h11).trans ((hrb1 r h10).trans (hreg_m1 r hcs h1)))))
  obtain ⟨m2, rm2, hpcm2, hmemm2, hregm2, hsar_val⟩ :=
    biSarBits_spec (sh := 384) hB.hSar (mem.fpSlot_ok (idx := 0) (by decide)) (mem.fpSlot_ok (idx := 2) (by decide)).toRead
      (by decide) (by decide) (by decide) (Or.inr (Or.inl (by unfold fpSlotAddr; omega)))
      (by omega) hpcbc hx1bc
      (by rw [hrbc .x10 (by decide), hrb4 .x10 (by decide), hrb3 .x10 (by decide), hrb2 .x10 (by decide), hx10_b1, Nat.add_zero])
      (by rw [hrbc .x11 (by decide), hrb4 .x11 (by decide), hrb3 .x11 (by decide), hx11_b2]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrbc .x12 (by decide), hrb4 .x12 (by decide), hx12_b3]; decide)
      (by rw [hrbc .x13 (by decide), hx13_b4]; decide)
  have hq_m2_14 : getS m2 (fpSlotAddr sb 0) 14 = q := by
    have : getS bc (fpSlotAddr sb 2) 14 = getS s0 (muRowAddr sb j) 14 + (2 : Int) ^ 383 :=
      (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmbc_1]).trans hs2_val
    rw [hsar_val, this]
  have hq_m2_7 : getS m2 (fpSlotAddr sb 0) 7 = q := by
    have h447 : 64 * 7 - 1 = 447 := by decide
    exact (getS_trunc_eq (by decide) (by decide) (fun _ _ => rfl) (by rw [h447]; exact hq_m2_14.symm ▸ hq_fit.1) (by rw [h447]; exact hq_m2_14.symm ▸ hq_fit.2)).trans hq_m2_14
  have hreg_m2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m2.getReg r = s0.getReg r := fun r hcs h1 =>
    (hregm2 r hcs).trans (hreg_bc r hcs h1)
  have hx25_m2 : m2.getReg .x25 = BitVec.ofNat 64 (fpSlotAddr sb 0) := (hreg_m2 .x25 (by decide) (by decide)).trans hx25
  -- 60..72: OR-fold q[0..6] into x5
  have hq_buf : BufOk regions image (fpSlotAddr sb 0) 7 false := by
    have h := (mem.fpSlot_ok (idx := 0) (by decide)).toRead.sub (off := 0) (n := 7) (by decide)
    simpa only [Nat.mul_zero, Nat.add_zero] using h
  have ha_q : ∀ w < 7, BitVec.ofNat 64 (fpSlotAddr sb 0) + signExtend12 (BitVec.ofNat 12 (8 * w)) =
      BitVec.ofNat 64 (fpSlotAddr sb 0 + 8 * w) := fun w hw => by
    have hse : signExtend12 (BitVec.ofNat 12 (8 * w)) = BitVec.ofNat 64 (8 * w) := by
      have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hse, bv64_add]
  obtain ⟨z0, rz0, hpcz0, hmz0, hx5_z0, hrz0⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 60) (hfl 60 (by decide)) hpcm2) hpcm2 hq_buf (by decide) (by rw [hx25_m2]; exact ha_q 0 (by decide)) (by decide)
  obtain ⟨z1, rz1, hpcz1, hmz1, hx6_z1, hrz1⟩ := step_ld_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 61) (hfl 61 (by decide)) hpcz0) hpcz0 hq_buf (by decide) (by rw [hrz0 .x25 (by decide), hx25_m2]; exact ha_q 1 (by decide)) (by decide)
  obtain ⟨z2, rz2, hpcz2, hmz2, hx5_z2, hrz2⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 62) (hfl 62 (by decide)) hpcz1) hpcz1 (by decide)
  obtain ⟨z3, rz3, hpcz3, hmz3, hx6_z3, hrz3⟩ := step_ld_buf_ex (regions := regions) (i := 2) (fetch_of_slice hslice (k := 63) (hfl 63 (by decide)) hpcz2) hpcz2 hq_buf (by decide) (by rw [hrz2 .x25 (by decide), hrz1 .x25 (by decide), hrz0 .x25 (by decide), hx25_m2]; exact ha_q 2 (by decide)) (by decide)
  obtain ⟨z4, rz4, hpcz4, hmz4, hx5_z4, hrz4⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 64) (hfl 64 (by decide)) hpcz3) hpcz3 (by decide)
  obtain ⟨z5, rz5, hpcz5, hmz5, hx6_z5, hrz5⟩ := step_ld_buf_ex (regions := regions) (i := 3) (fetch_of_slice hslice (k := 65) (hfl 65 (by decide)) hpcz4) hpcz4 hq_buf (by decide) (by rw [hrz4 .x25 (by decide), hrz3 .x25 (by decide), hrz2 .x25 (by decide), hrz1 .x25 (by decide), hrz0 .x25 (by decide), hx25_m2]; exact ha_q 3 (by decide)) (by decide)
  obtain ⟨z6, rz6, hpcz6, hmz6, hx5_z6, hrz6⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 66) (hfl 66 (by decide)) hpcz5) hpcz5 (by decide)
  obtain ⟨z7, rz7, hpcz7, hmz7, hx6_z7, hrz7⟩ := step_ld_buf_ex (regions := regions) (i := 4) (fetch_of_slice hslice (k := 67) (hfl 67 (by decide)) hpcz6) hpcz6 hq_buf (by decide) (by rw [hrz6 .x25 (by decide), hrz5 .x25 (by decide), hrz4 .x25 (by decide), hrz3 .x25 (by decide), hrz2 .x25 (by decide), hrz1 .x25 (by decide), hrz0 .x25 (by decide), hx25_m2]; exact ha_q 4 (by decide)) (by decide)
  obtain ⟨z8, rz8, hpcz8, hmz8, hx5_z8, hrz8⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 68) (hfl 68 (by decide)) hpcz7) hpcz7 (by decide)
  obtain ⟨z9, rz9, hpcz9, hmz9, hx6_z9, hrz9⟩ := step_ld_buf_ex (regions := regions) (i := 5) (fetch_of_slice hslice (k := 69) (hfl 69 (by decide)) hpcz8) hpcz8 hq_buf (by decide) (by rw [hrz8 .x25 (by decide), hrz7 .x25 (by decide), hrz6 .x25 (by decide), hrz5 .x25 (by decide), hrz4 .x25 (by decide), hrz3 .x25 (by decide), hrz2 .x25 (by decide), hrz1 .x25 (by decide), hrz0 .x25 (by decide), hx25_m2]; exact ha_q 5 (by decide)) (by decide)
  obtain ⟨z10, rz10, hpcz10, hmz10, hx5_z10, hrz10⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 70) (hfl 70 (by decide)) hpcz9) hpcz9 (by decide)
  obtain ⟨z11, rz11, hpcz11, hmz11, hx6_z11, hrz11⟩ := step_ld_buf_ex (regions := regions) (i := 6) (fetch_of_slice hslice (k := 71) (hfl 71 (by decide)) hpcz10) hpcz10 hq_buf (by decide) (by rw [hrz10 .x25 (by decide), hrz9 .x25 (by decide), hrz8 .x25 (by decide), hrz7 .x25 (by decide), hrz6 .x25 (by decide), hrz5 .x25 (by decide), hrz4 .x25 (by decide), hrz3 .x25 (by decide), hrz2 .x25 (by decide), hrz1 .x25 (by decide), hrz0 .x25 (by decide), hx25_m2]; exact ha_q 6 (by decide)) (by decide)
  obtain ⟨z12, rz12, hpcz12, hmz12, hx5_z12, hrz12⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 72) (hfl 72 (by decide)) hpcz11) hpcz11 (by decide)
  have hm_z12 : z12.mem = m2.mem :=
    hmz12.trans (hmz11.trans (hmz10.trans (hmz9.trans (hmz8.trans (hmz7.trans (hmz6.trans (hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans (hmz1.trans hmz0)))))))))))
  have hreg_z12 : ∀ r, IsCalleeSaved r → r ≠ .x1 → z12.getReg r = s0.getReg r := fun r hcs h1 => by
    have hnt := sr_cs_notTemp hcs
    exact (hrz12 r hnt.1).trans ((hrz11 r hnt.2.1).trans ((hrz10 r hnt.1).trans ((hrz9 r hnt.2.1).trans
      ((hrz8 r hnt.1).trans ((hrz7 r hnt.2.1).trans ((hrz6 r hnt.1).trans ((hrz5 r hnt.2.1).trans
        ((hrz4 r hnt.1).trans ((hrz3 r hnt.2.1).trans ((hrz2 r hnt.1).trans ((hrz1 r hnt.2.1).trans
          ((hrz0 r hnt.1).trans (hreg_m2 r hcs h1)))))))))))))
  have hx5_or : z12.getReg .x5 = 0#64 ↔ q = 0 := by
    have hr : ∀ st : State, st.mem = m2.mem → ∀ a, rdW st a = rdW m2 a := fun _ hm a => by unfold rdW MachineState.getMem; rw [hm]
    have hval : z12.getReg .x5 =
        ((((((rdW m2 (fpSlotAddr sb 0 + 8 * 0) ||| rdW m2 (fpSlotAddr sb 0 + 8 * 1)) |||
              rdW m2 (fpSlotAddr sb 0 + 8 * 2)) ||| rdW m2 (fpSlotAddr sb 0 + 8 * 3)) |||
            rdW m2 (fpSlotAddr sb 0 + 8 * 4)) ||| rdW m2 (fpSlotAddr sb 0 + 8 * 5)) |||
          rdW m2 (fpSlotAddr sb 0 + 8 * 6)) := by
      rw [hx5_z12, hrz11 .x5 (by decide), hx5_z10, hrz9 .x5 (by decide), hx5_z8, hrz7 .x5 (by decide),
          hx5_z6, hrz5 .x5 (by decide), hx5_z4, hrz3 .x5 (by decide), hx5_z2, hrz1 .x5 (by decide),
          hx5_z0, hx6_z1, hx6_z3, hx6_z5, hx6_z7, hx6_z9, hx6_z11,
          hr z0 hmz0, hr z2 (hmz2.trans (hmz1.trans hmz0)), hr z4 (hmz4.trans (hmz3.trans (hmz2.trans (hmz1.trans hmz0)))),
          hr z6 (hmz6.trans (hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans (hmz1.trans hmz0)))))),
          hr z8 (hmz8.trans (hmz7.trans (hmz6.trans (hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans (hmz1.trans hmz0)))))))),
          hr z10 (hmz10.trans (hmz9.trans (hmz8.trans (hmz7.trans (hmz6.trans (hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans (hmz1.trans hmz0))))))))))]
    rw [hval, sr_bor_zero_iff, sr_bor_zero_iff, sr_bor_zero_iff, sr_bor_zero_iff, sr_bor_zero_iff, sr_bor_zero_iff, ← hq_m2_7, getS7_zero_iff]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ w hw
      have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · intro h; exact ⟨⟨⟨⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 2 (by decide)⟩, h 3 (by decide)⟩, h 4 (by decide)⟩, h 5 (by decide)⟩, h 6 (by decide)⟩
  have rA := (((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo rjac
  have rB := (((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rjbc
  have rZ := ((((((((((((rz0.thenDo rz1).thenDo rz2).thenDo rz3).thenDo rz4).thenDo rz5).thenDo rz6).thenDo rz7).thenDo rz8).thenDo rz9).thenDo rz10).thenDo rz11).thenDo rz12)
  have rpre := ((((GuardedRunsLe.of_exact rA).thenDo rm1).thenDo (GuardedRunsLe.of_exact rB)).thenDo rm2).thenDo (GuardedRunsLe.of_exact rZ)
  have hme_z12 : MemExcept s0 z12 (fun a => (fpSlotAddr sb 0 ≤ a ∧ a < fpSlotAddr sb 1) ∨
      (fpSlotAddr sb 2 ≤ a ∧ a < fpSlotAddr sb 3)) := fun a ha hnot => by
    have : rdW z12 a = rdW m2 a := by unfold rdW MachineState.getMem; rw [hm_z12]
    rw [this, hmemm2 a ha (by unfold fpSlotAddr at *; omega)]
    have : rdW bc a = rdW m1 a := by unfold rdW MachineState.getMem; rw [hmbc_1]
    rw [this, hmemm1 a ha (by unfold fpSlotAddr at *; omega)]; unfold rdW MachineState.getMem; rw [hmac_0]
  by_cases hq0 : q = 0
  · obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 73) (hfl 73 (by decide)) hpcz12) hpcz12
        (by rw [getReg_x0]; exact hx5_or.mpr hq0) (sr_pcAt_br myBase (by omega) (by decide) (by decide))
    refine ⟨sf, (rpre.thenDo (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
      by simp only [hq0, ↓reduceIte]; exact hpcf,
      fun a ha hnot => by
        have : rdW sf a = rdW z12 a := by unfold rdW MachineState.getMem; rw [hmf]
        rw [this]; exact hme_z12 a ha hnot,
      fun r hcs h1 => (hrf r).trans (hreg_z12 r hcs h1),
      by rw [← hq_m2_7]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hm_z12]⟩
  · obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 73) (hfl 73 (by decide)) hpcz12) hpcz12
        (by rw [getReg_x0]; intro h; exact hq0 (hx5_or.mp h))
    refine ⟨sf, (rpre.thenDo (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
      by simp only [hq0, ↓reduceIte]; exact hpcf,
      fun a ha hnot => by
        have : rdW sf a = rdW z12 a := by unfold rdW MachineState.getMem; rw [hmf]
        rw [this]; exact hme_z12 a ha hnot,
      fun r hcs h1 => (hrf r).trans (hreg_z12 r hcs h1),
      by rw [← hq_m2_7]; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hm_z12]⟩

/-- Sub-lemma 3 (offsets `74..101`): inner loop `c = 0..k-1`, `BTMP[c] -= q * B[j][c]`. -/
theorem sr_inner_B_spec {regions : MemoryRegions} {image : Image}
    {myBase bPsi sb k j : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image myBase (fpSizeRedCode myBase B bPsi))
    (hB : B.SlicesOk image) (hmy : myBase + 163 < 2 ^ 17)
    (mem : Step0Mem regions image sb) (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hj : j < 65)
    (hfit : let q := getS s0 (fpSlotAddr sb 0) 7;
      ∀ c < k, -(2 ^ 447 : Int) ≤ q * getS s0 (bEntryAddr sb k j c) 4 ∧
               q * getS s0 (bEntryAddr sb k j c) 4 < 2 ^ 447 ∧
               -(2 ^ 447 : Int) ≤ getS s0 (btmpAddr sb c) 7 - q * getS s0 (bEntryAddr sb k j c) 4 ∧
               getS s0 (btmpAddr sb c) 7 - q * getS s0 (bEntryAddr sb k j c) 4 < 2 ^ 447)
    (hpc : s0.pc = pcAt (myBase + 74))
    (hx18 : s0.getReg .x18 = BitVec.ofNat 64 sb)
    (hx19 : s0.getReg .x19 = BitVec.ofNat 64 k)
    (hx23 : s0.getReg .x23 = BitVec.ofNat 64 j)
    (hx25 : s0.getReg .x25 = BitVec.ofNat 64 (fpSlotAddr sb 0))
    (hx27 : s0.getReg .x27 = BitVec.ofNat 64 (sb + OFF_BTMP)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (2000 * k + 15) (2000 * k + 15) ∧
      sf.pc = pcAt (myBase + 102) ∧
      MemExcept s0 sf (fun a => (fpSlotAddr sb 3 ≤ a ∧ a < fpSlotAddr sb 6) ∨
                                (sb + OFF_BTMP ≤ a ∧ a < sb + OFF_BTMP + 56 * k)) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → r ≠ .x26 → sf.getReg r = s0.getReg r) ∧
      (∀ c < k, getS sf (btmpAddr sb c) 7 =
        getS s0 (btmpAddr sb c) 7 - getS s0 (fpSlotAddr sb 0) 7 * getS s0 (bEntryAddr sb k j c) 4) := by
  have hfl : ∀ t < 163, t < (fpSizeRedCode myBase B bPsi).length := fun t ht => by rw [fpSizeRedCode_len]; exact ht
  have hsb_lt := mem.hsb_lt
  have hsl7 : ∀ idx, idx < 21 → BufOk regions image (fpSlotAddr sb idx) 7 true := fun idx hidx => by
    have h := (mem.fpSlot_ok hidx).sub (off := 0) (n := 7) (by decide)
    simpa only [Nat.mul_zero, Nat.add_zero] using h
  -- Setup 74..79: x26 = bEntryAddr sb k j 0, x24 = 0
  obtain ⟨p1, rp1, hpcp1, hmp1, hx26_1, hrp1⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 74) (hfl 74 (by decide)) hpc) hpc (by decide)
  obtain ⟨p2, rp2, hpcp2, hmp2, hx26_2, hrp2⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 75) (hfl 75 (by decide)) hpcp1) hpcp1 (by decide)
  obtain ⟨p3, rp3, hpcp3, hmp3, hx5_3, hrp3⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 76) (hfl 76 (by decide)) hpcp2) hpcp2 (by decide)
  obtain ⟨p4, rp4, hpcp4, hmp4, hx5_4, hrp4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 77) (hfl 77 (by decide)) hpcp3) hpcp3 (by decide)
  obtain ⟨p5, rp5, hpcp5, hmp5, hx26_5, hrp5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 78) (hfl 78 (by decide)) hpcp4) hpcp4 (by decide)
  obtain ⟨p6, rp6, hpcp6, hmp6, hx24_6, hrp6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 79) (hfl 79 (by decide)) hpcp5) hpcp5 (by decide)
  have hmp6_0 : p6.mem = s0.mem := hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1))))
  have hx26_p6 : p6.getReg .x26 = BitVec.ofNat 64 (bEntryAddr sb k j 0) := by
    have h1 : p2.getReg .x26 = BitVec.ofNat 64 (32 * (j * k)) := by
      rw [hx26_2, hx26_1, hx23, hx19, bv64_mul]; exact sr_slli5 (by nlinarith)
    have h2 : p4.getReg .x5 = BitVec.ofNat 64 (sb + OFF_PB0) := by
      rw [hx5_4, hrp3 .x18 (by decide), hrp2 .x18 (by decide), hrp1 .x18 (by decide), hx18, hx5_3, sr_lui_001, bv64_add]
    rw [hrp6 .x26 (by decide), hx26_5, h2, hrp4 .x26 (by decide), hrp3 .x26 (by decide), h1, bv64_add]
    unfold bEntryAddr; congr 1
  have hreg_p6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → r ≠ .x26 → p6.getReg r = s0.getReg r := fun r hcs _ h24 h26 => by
    have hnt := sr_cs_notTemp hcs
    exact (hrp6 r h24).trans ((hrp5 r h26).trans ((hrp4 r hnt.1).trans ((hrp3 r hnt.1).trans ((hrp2 r h26).trans (hrp1 r h26)))))
  have hloop : ∀ c ≤ k, ∃ sc : State, GuardedRunsLe regions image p6 sc (2000 * c) (2000 * c) ∧
      sc.pc = pcAt (myBase + 80) ∧ sc.getReg .x24 = BitVec.ofNat 64 c ∧
      sc.getReg .x26 = BitVec.ofNat 64 (bEntryAddr sb k j 0) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → r ≠ .x26 → sc.getReg r = s0.getReg r) ∧
      MemExcept s0 sc (fun a => (fpSlotAddr sb 3 ≤ a ∧ a < fpSlotAddr sb 6) ∨
                                (sb + OFF_BTMP ≤ a ∧ a < sb + OFF_BTMP + 56 * c)) ∧
      (∀ t < c, getS sc (btmpAddr sb t) 7 =
        getS s0 (btmpAddr sb t) 7 - getS s0 (fpSlotAddr sb 0) 7 * getS s0 (bEntryAddr sb k j t) 4) := by
    intro c
    induction c with
    | zero =>
      intro _
      refine ⟨p6, GuardedRunsLe.zero _ _ _, hpcp6, by rw [hx24_6, sext12_zero], hx26_p6, hreg_p6,
        MemExcept.of_mem_eq hmp6_0 _, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
    | succ c ih =>
      intro hc
      obtain ⟨sc, rc, hpcc, hx24c, hx26c, hregc, hmec, hbtmpc⟩ := ih (by omega)
      have hlt : (sc.getReg .x24).toNat < (sc.getReg .x19).toNat := by
        rw [hx24c, hregc .x19 (by decide) (by decide) (by decide) (by decide), hx19, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      -- 80..86: biSext(slot 3, B[j][c], 4, 7)
      obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 80) (hfl 80 (by decide)) hpcc) hpcc hlt
      obtain ⟨a2, ra2, hpca2, hma2, hx5_a2, hra2⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 81) (hfl 81 (by decide)) hpca1) hpca1 (by decide)
      obtain ⟨a3, ra3, hpca3, hma3, hx11_a3, hra3⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 82) (hfl 82 (by decide)) hpca2) hpca2 (by decide)
      obtain ⟨a4, ra4, hpca4, hma4, hx10_a4, hra4⟩ := step_addi_nat_ex (regions := regions) (off := 336) (fetch_of_slice hslice (k := 83) (hfl 83 (by decide)) hpca3) hpca3 (by decide) (by rw [hra3 .x25 (by decide), hra2 .x25 (by decide), hra1 .x25, hregc .x25 (by decide) (by decide) (by decide) (by decide), hx25]) (by decide)
      obtain ⟨a5, ra5, hpca5, hma5, hx12_a5, hra5⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 84) (hfl 84 (by decide)) hpca4) hpca4 (by decide)
      obtain ⟨a6, ra6, hpca6, hma6, hx13_a6, hra6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 85) (hfl 85 (by decide)) hpca5) hpca5 (by decide)
      obtain ⟨ac, rjac, hpcac, hmac, hx1ac, hrac⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 86) (hfl 86 (by decide)) hpca6) hpca6 (pcAt_jl_small (by omega) hB.hbSext) (by decide)
      have hmac_c : ac.mem = sc.mem := hmac.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))
      have hreg_ac : ∀ r, IsCalleeSaved r → r ≠ .x1 → ac.getReg r = sc.getReg r := fun r hcs h1 => by
        have hnt := sr_cs_notTemp hcs
        have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrac r h1).trans ((hra6 r h13).trans ((hra5 r h12).trans ((hra4 r h10).trans ((hra3 r h11).trans ((hra2 r hnt.1).trans (hra1 r))))))
      have hBj_ok : BufOk regions image (bEntryAddr sb k j c) 4 false := by
        have hmul : j * k + c < 65 * 65 := by nlinarith
        have h := mem.sub_bufOk (byteOff := OFF_PB0 + 32 * (j * k + c)) (words := 4)
          (by unfold OFF_PB0; omega) (by unfold OFF_PB0 REGION_AB_BYTES; omega)
        exact (show BufOk regions image (bEntryAddr sb k j c) 4 true by
          rwa [show sb + (OFF_PB0 + 32 * (j * k + c)) = bEntryAddr sb k j c by unfold bEntryAddr; omega] at h).toRead
      obtain ⟨m1, rm1, hpcm1, hmemm1, hregm1, hsext1⟩ :=
        biSext_spec hB.hSext (hsl7 3 (by decide)) hBj_ok (by decide) (by decide) (by decide)
          (Or.inr (Or.inl (by unfold fpSlotAddr bEntryAddr OFF_FP_TB OFF_PB0; omega)))
          (by omega) hpcac hx1ac
          (by rw [hrac .x10 (by decide), hra6 .x10 (by decide), hra5 .x10 (by decide), hx10_a4]; unfold fpSlotAddr; congr 1; try omega)
          (by have h5_2 : a2.getReg .x5 = BitVec.ofNat 64 (32 * c) := by rw [hx5_a2, hra1 .x24, hx24c]; exact sr_slli5 (by omega)
              rw [hrac .x11 (by decide), hra6 .x11 (by decide), hra5 .x11 (by decide), hra4 .x11 (by decide), hx11_a3,
                  hra2 .x26 (by decide), hra1 .x26, hx26c, h5_2, bv64_add]; unfold bEntryAddr; congr 1; try omega)
          (by rw [hrac .x12 (by decide), hra6 .x12 (by decide), hx12_a5]; decide)
          (by rw [hrac .x13 (by decide), hx13_a6]; decide)
      have hreg_m1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m1.getReg r = sc.getReg r := fun r hcs h1 => (hregm1 r hcs).trans (hreg_ac r hcs h1)
      -- 87..91: biMulS(slot 4, slot 0, slot 3, 7)
      obtain ⟨b1, rb1, hpcb1, hmb1, hx10_b1, hrb1⟩ := step_addi_nat_ex (regions := regions) (off := 448) (fetch_of_slice hslice (k := 87) (hfl 87 (by decide)) hpcm1) hpcm1 (by decide) (by rw [hreg_m1 .x25 (by decide) (by decide), hregc .x25 (by decide) (by decide) (by decide) (by decide), hx25]) (by decide)
      obtain ⟨b2, rb2, hpcb2, hmb2, hx11_b2, hrb2⟩ := step_addi_nat_ex (regions := regions) (off := 0) (fetch_of_slice hslice (k := 88) (hfl 88 (by decide)) hpcb1) hpcb1 (by decide) (by rw [hrb1 .x25 (by decide), hreg_m1 .x25 (by decide) (by decide), hregc .x25 (by decide) (by decide) (by decide) (by decide), hx25]) (by decide)
      obtain ⟨b3, rb3, hpcb3, hmb3, hx12_b3, hrb3⟩ := step_addi_nat_ex (regions := regions) (off := 336) (fetch_of_slice hslice (k := 89) (hfl 89 (by decide)) hpcb2) hpcb2 (by decide) (by rw [hrb2 .x25 (by decide), hrb1 .x25 (by decide), hreg_m1 .x25 (by decide) (by decide), hregc .x25 (by decide) (by decide) (by decide) (by decide), hx25]) (by decide)
      obtain ⟨b4, rb4, hpcb4, hmb4, hx13_b4, hrb4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 90) (hfl 90 (by decide)) hpcb3) hpcb3 (by decide)
      obtain ⟨bc, rjbc, hpcbc, hmbc, hx1bc, hrbc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 91) (hfl 91 (by decide)) hpcb4) hpcb4 (pcAt_jl_small (by omega) hB.hbMulS) (by decide)
      have hmbc_1 : bc.mem = m1.mem := hmbc.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))
      have hreg_bc : ∀ r, IsCalleeSaved r → r ≠ .x1 → bc.getReg r = sc.getReg r := fun r hcs h1 => by
        have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrbc r h1).trans ((hrb4 r h13).trans ((hrb3 r h12).trans ((hrb2 r h11).trans ((hrb1 r h10).trans (hreg_m1 r hcs h1)))))
      obtain ⟨m2, rm2, hpcm2, hregm2, hmemm2, hmul2⟩ :=
        biMulS_spec hB.hMulS (mem.fpSlot_ok (idx := 4) (by decide)) (hsl7 0 (by decide)).toRead (hsl7 3 (by decide)).toRead
          (by right; unfold fpSlotAddr; omega) (by right; unfold fpSlotAddr; omega)
          (by decide) (by decide) (by omega) hpcbc hx1bc
          (by rw [hrbc .x10 (by decide), hrb4 .x10 (by decide), hrb3 .x10 (by decide), hrb2 .x10 (by decide), hx10_b1]; unfold fpSlotAddr; congr 1; try omega)
          (by rw [hrbc .x11 (by decide), hrb4 .x11 (by decide), hrb3 .x11 (by decide), hx11_b2, Nat.add_zero])
          (by rw [hrbc .x12 (by decide), hrb4 .x12 (by decide), hx12_b3]; unfold fpSlotAddr; congr 1; try omega)
          (by rw [hrbc .x13 (by decide), hx13_b4]; decide)
      have hreg_m2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m2.getReg r = sc.getReg r := fun r hcs h1 => (hregm2 r (sr_cs_mulPres hcs)).trans (hreg_bc r hcs h1)
      -- 92..100: biSub(btmpAddr sb c, btmpAddr sb c, slot 4, 7) + c++ + JAL 80
      obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 92) (hfl 92 (by decide)) hpcm2) hpcm2 (by decide)
      obtain ⟨d2, rd2, hpcd2, hmd2, hx5_d2, hrd2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 93) (hfl 93 (by decide)) hpcd1) hpcd1 (by decide)
      obtain ⟨d3, rd3, hpcd3, hmd3, hx10_d3, hrd3⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 94) (hfl 94 (by decide)) hpcd2) hpcd2 (by decide)
      obtain ⟨d4, rd4, hpcd4, hmd4, hx11_d4, hrd4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 95) (hfl 95 (by decide)) hpcd3) hpcd3 (by decide)
      obtain ⟨d5, rd5, hpcd5, hmd5, hx12_d5, hrd5⟩ := step_addi_nat_ex (regions := regions) (off := 448) (fetch_of_slice hslice (k := 96) (hfl 96 (by decide)) hpcd4) hpcd4 (by decide) (by rw [hrd4 .x25 (by decide), hrd3 .x25 (by decide), hrd2 .x25 (by decide), hrd1 .x25 (by decide), hreg_m2 .x25 (by decide) (by decide), hregc .x25 (by decide) (by decide) (by decide) (by decide), hx25]) (by decide)
      obtain ⟨d6, rd6, hpcd6, hmd6, hx13_d6, hrd6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 97) (hfl 97 (by decide)) hpcd5) hpcd5 (by decide)
      obtain ⟨dc, rjdc, hpcdc, hmdc, hx1dc, hrdc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 98) (hfl 98 (by decide)) hpcd6) hpcd6 (pcAt_jl_small (by omega) hB.hbSub) (by decide)
      have hmdc_2 : dc.mem = m2.mem := hmdc.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1)))))
      have hreg_dc : ∀ r, IsCalleeSaved r → r ≠ .x1 → dc.getReg r = sc.getReg r := fun r hcs h1 => by
        have hnt := sr_cs_notTemp hcs
        have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrdc r h1).trans ((hrd6 r h13).trans ((hrd5 r h12).trans ((hrd4 r h11).trans ((hrd3 r h10).trans ((hrd2 r hnt.1).trans ((hrd1 r hnt.1).trans (hreg_m2 r hcs h1)))))))
      have hx10_d3' : d3.getReg .x10 = BitVec.ofNat 64 (btmpAddr sb c) := by
        have h5_2 : d2.getReg .x5 = BitVec.ofNat 64 (56 * c) := by
          rw [hx5_d2, hrd1 .x24 (by decide), hreg_m2 .x24 (by decide) (by decide), hx24c, hx5_d1,
              show signExtend12 (56 : BitVec 12) = BitVec.ofNat 64 56 by decide, bv64_mul, Nat.mul_comm]
        rw [hx10_d3, hrd2 .x27 (by decide), hrd1 .x27 (by decide), hreg_m2 .x27 (by decide) (by decide),
            hregc .x27 (by decide) (by decide) (by decide) (by decide), hx27, h5_2, bv64_add]
      obtain ⟨m3, rm3, hpcm3, hregm3, hmemm3, _, hsub3⟩ :=
        biSub_spec hB.hSub (mem.btmp_ok (c := c) (by omega)) (mem.btmp_ok (c := c) (by omega)).toRead (hsl7 4 (by decide)).toRead
          (Or.inl rfl) (by right; right; unfold fpSlotAddr btmpAddr OFF_FP_TB OFF_BTMP; omega)
          (by decide) (by omega) hpcdc hx1dc
          (by rw [hrdc .x10 (by decide), hrd6 .x10 (by decide), hrd5 .x10 (by decide), hrd4 .x10 (by decide), hx10_d3'])
          (by rw [hrdc .x11 (by decide), hrd6 .x11 (by decide), hrd5 .x11 (by decide), hx11_d4, hx10_d3'])
          (by rw [hrdc .x12 (by decide), hrd6 .x12 (by decide), hx12_d5]; unfold fpSlotAddr; congr 1; try omega)
          (by rw [hrdc .x13 (by decide), hx13_d6]; decide)
      obtain ⟨e1, re1, hpce1, hme1, hx24_e1, hre1⟩ := step_addi_nat_ex (regions := regions) (off := 1) (fetch_of_slice hslice (k := 99) (hfl 99 (by decide)) hpcm3) hpcm3 (by decide) (by rw [hregm3 .x24 (by decide), hreg_dc .x24 (by decide) (by decide), hx24c]) (by decide)
      obtain ⟨e2, re2, hpce2, hme2, hre2⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 100) (hfl 100 (by decide)) hpce1) hpce1 (sr_pcAt_jl myBase (by omega) (by decide) (by decide))
      have hm_e2 : e2.mem = m3.mem := hme2.trans hme1
      -- Exact value proof for BTMP[c]
      have hq_bc : getS bc (fpSlotAddr sb 0) 7 = getS s0 (fpSlotAddr sb 0) 7 := getS_congr fun w hw => by
        have : rdW bc (fpSlotAddr sb 0 + 8 * w) = rdW m1 (fpSlotAddr sb 0 + 8 * w) := by unfold rdW MachineState.getMem; rw [hmbc_1]
        rw [this, hmemm1 _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by unfold fpSlotAddr; omega)]
        have : rdW ac (fpSlotAddr sb 0 + 8 * w) = rdW sc (fpSlotAddr sb 0 + 8 * w) := by unfold rdW MachineState.getMem; rw [hmac_c]
        rw [this]; exact hmec _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by unfold fpSlotAddr OFF_FP_TB OFF_BTMP; omega)
      have hBj_ac : getS ac (bEntryAddr sb k j c) 4 = getS s0 (bEntryAddr sb k j c) 4 := getS_congr fun w hw => by
        have : rdW ac (bEntryAddr sb k j c + 8 * w) = rdW sc (bEntryAddr sb k j c + 8 * w) := by unfold rdW MachineState.getMem; rw [hmac_c]
        rw [this]; exact hmec _ (by unfold bEntryAddr OFF_PB0; have : j * k + c < 65 * 65 := (by nlinarith); omega)
          (by unfold bEntryAddr fpSlotAddr OFF_PB0 OFF_FP_TB OFF_BTMP; have : j * k + c < 65 * 65 := (by nlinarith); omega)
      have hs3_bc : getS bc (fpSlotAddr sb 3) 7 = getS s0 (bEntryAddr sb k j c) 4 := by
        have : getS bc (fpSlotAddr sb 3) 7 = getS m1 (fpSlotAddr sb 3) 7 := getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmbc_1]
        rw [this, hsext1, hBj_ac]
      rw [hq_bc, hs3_bc] at hmul2
      have hprod_dc : getS dc (fpSlotAddr sb 4) 7 = getS s0 (fpSlotAddr sb 0) 7 * getS s0 (bEntryAddr sb k j c) 4 := by
        have : getS dc (fpSlotAddr sb 4) 7 = getS m2 (fpSlotAddr sb 4) 7 := getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmdc_2]
        rw [this]
        have h447 : 64 * 7 - 1 = 447 := by decide
        exact (getS_trunc_eq (by decide) (by decide) (fun _ _ => rfl) (by rw [h447]; exact hmul2.symm ▸ (hfit c (by omega)).1) (by rw [h447]; exact hmul2.symm ▸ (hfit c (by omega)).2.1)).trans hmul2
      have hbtmp_dc : getS dc (btmpAddr sb c) 7 = getS s0 (btmpAddr sb c) 7 := getS_congr fun w hw => by
        have : rdW dc (btmpAddr sb c + 8 * w) = rdW m2 (btmpAddr sb c + 8 * w) := by unfold rdW MachineState.getMem; rw [hmdc_2]
        rw [this, hmemm2 _ (by unfold btmpAddr OFF_BTMP; omega) (by unfold fpSlotAddr btmpAddr OFF_FP_TB OFF_BTMP; omega)]
        have : rdW bc (btmpAddr sb c + 8 * w) = rdW m1 (btmpAddr sb c + 8 * w) := by unfold rdW MachineState.getMem; rw [hmbc_1]
        rw [this, hmemm1 _ (by unfold btmpAddr OFF_BTMP; omega) (by unfold fpSlotAddr btmpAddr OFF_FP_TB OFF_BTMP; omega)]
        have : rdW ac (btmpAddr sb c + 8 * w) = rdW sc (btmpAddr sb c + 8 * w) := by unfold rdW MachineState.getMem; rw [hmac_c]
        rw [this]; exact hmec _ (by unfold btmpAddr OFF_BTMP; omega) (by unfold fpSlotAddr btmpAddr OFF_FP_TB OFF_BTMP; omega)
      have hbtmp_e2 : getS e2 (btmpAddr sb c) 7 = getS s0 (btmpAddr sb c) 7 - getS s0 (fpSlotAddr sb 0) 7 * getS s0 (bEntryAddr sb k j c) 4 := by
        have : getS e2 (btmpAddr sb c) 7 = getS m3 (btmpAddr sb c) 7 := getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_e2]
        rw [this]
        have h := getS_sub_of_biSub (by decide) hsub3 (by rw [hbtmp_dc, hprod_dc]; exact (hfit c (by omega)).2.2.1) (by rw [hbtmp_dc, hprod_dc]; exact (hfit c (by omega)).2.2.2)
        rw [h, hbtmp_dc, hprod_dc]
      have rA := (((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo rjac
      have rB := (((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rjbc
      have rD := (((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rjdc
      have rstep := (((((GuardedRunsLe.of_exact rA).thenDo (GuardedRunsLe.of_exact rm1)).thenDo (GuardedRunsLe.of_exact rB)).thenDo rm2).thenDo (GuardedRunsLe.of_exact rD)).thenDo rm3 |>.thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))
      refine ⟨e2, (rc.thenDo rstep).mono (by omega) (by omega), hpce2, (hre2 .x24).trans hx24_e1,
        (hre2 .x26).trans ((hre1 .x26 (by decide)).trans ((hregm3 .x26 (by decide)).trans ((hreg_dc .x26 (by decide) (by decide)).trans hx26c))),
        fun r hcs h1 h24 h26 => (hre2 r).trans ((hre1 r h24).trans ((hregm3 r hcs).trans ((hreg_dc r hcs h1).trans (hregc r hcs h1 h24 h26)))),
        fun a ha hnot => by
          have : rdW e2 a = rdW m3 a := by unfold rdW MachineState.getMem; rw [hm_e2]
          rw [this, hmemm3 a ha (by unfold btmpAddr; omega)]
          have : rdW dc a = rdW m2 a := by unfold rdW MachineState.getMem; rw [hmdc_2]
          rw [this, hmemm2 a ha (by unfold fpSlotAddr at *; omega)]
          have : rdW bc a = rdW m1 a := by unfold rdW MachineState.getMem; rw [hmbc_1]
          rw [this, hmemm1 a ha (by unfold fpSlotAddr at *; omega)]
          have : rdW ac a = rdW sc a := by unfold rdW MachineState.getMem; rw [hmac_c]
          rw [this]; exact hmec a ha (by omega),
        fun t ht => if htc : t = c then htc ▸ hbtmp_e2 else by
          have : getS e2 (btmpAddr sb t) 7 = getS sc (btmpAddr sb t) 7 := getS_congr fun w hw => by
            have : rdW e2 (btmpAddr sb t + 8 * w) = rdW m3 (btmpAddr sb t + 8 * w) := by unfold rdW MachineState.getMem; rw [hm_e2]
            rw [this, hmemm3 _ (by unfold btmpAddr OFF_BTMP; omega) (by unfold btmpAddr; omega)]
            have : rdW dc (btmpAddr sb t + 8 * w) = rdW m2 (btmpAddr sb t + 8 * w) := by unfold rdW MachineState.getMem; rw [hmdc_2]
            rw [this, hmemm2 _ (by unfold btmpAddr OFF_BTMP; omega) (by unfold fpSlotAddr btmpAddr OFF_FP_TB OFF_BTMP; omega)]
            have : rdW bc (btmpAddr sb t + 8 * w) = rdW m1 (btmpAddr sb t + 8 * w) := by unfold rdW MachineState.getMem; rw [hmbc_1]
            rw [this, hmemm1 _ (by unfold btmpAddr OFF_BTMP; omega) (by unfold fpSlotAddr btmpAddr OFF_FP_TB OFF_BTMP; omega)]
            unfold rdW MachineState.getMem; rw [hmac_c]
          rw [this]; exact hbtmpc t (by omega)⟩
  obtain ⟨sk, rloop, hpck, hx24k, _, hregk, hmek, hbtmpk⟩ := hloop k le_rfl
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 80) (hfl 80 (by decide)) hpck) hpck
      (by rw [hx24k, hregk .x19 (by decide) (by decide) (by decide) (by decide), hx19])
      (sr_pcAt_br myBase (by omega) (by decide) (by decide))
  have rpre := ((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6
  refine ⟨sf, ((GuardedRunsLe.of_exact rpre).thenDo rloop).thenDo (GuardedRunsLe.of_exact rf) |>.mono (by omega) (by omega),
    hpcf,
    fun a ha hnot => by
      have : rdW sf a = rdW sk a := by unfold rdW MachineState.getMem; rw [hmf]
      rw [this]; exact hmek a ha hnot,
    fun r hcs h1 h24 h26 => (hrf r).trans (hregk r hcs h1 h24 h26),
    fun c hc => by
      have : getS sf (btmpAddr sb c) 7 = getS sk (btmpAddr sb c) 7 := getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]
      rw [this]; exact hbtmpk c hc⟩

/-- Sub-lemma 4 (offsets `102..129`): inner loop `l = 0..j-1`, `MU_row[l] -= q * MU[j, l]`. -/
theorem sr_inner_MU_spec {regions : MemoryRegions} {image : Image}
    {myBase bPsi sb j : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image myBase (fpSizeRedCode myBase B bPsi))
    (hB : B.SlicesOk image) (hmy : myBase + 163 < 2 ^ 17)
    (mem : Step0Mem regions image sb) (hj : j < 65)
    (hfit : let q := getS s0 (fpSlotAddr sb 0) 7;
      ∀ l < j, -(2 ^ 895 : Int) ≤ getS s0 (muRowAddr sb l) 14 - q * getS s0 (muTriAddr sb j l) 7 ∧
               getS s0 (muRowAddr sb l) 14 - q * getS s0 (muTriAddr sb j l) 7 < 2 ^ 895)
    (hpc : s0.pc = pcAt (myBase + 102))
    (hx18 : s0.getReg .x18 = BitVec.ofNat 64 sb)
    (hx23 : s0.getReg .x23 = BitVec.ofNat 64 j)
    (hx25 : s0.getReg .x25 = BitVec.ofNat 64 (fpSlotAddr sb 0)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (2000 * j + 15) (2000 * j + 15) ∧
      sf.pc = pcAt (myBase + 130) ∧
      MemExcept s0 sf (fun a => (fpSlotAddr sb 4 ≤ a ∧ a < fpSlotAddr sb 6) ∨
                                (sb + OFF_MU_ROW ≤ a ∧ a < sb + OFF_MU_ROW + 112 * j)) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → r ≠ .x26 → sf.getReg r = s0.getReg r) ∧
      (∀ l < j, getS sf (muRowAddr sb l) 14 =
        getS s0 (muRowAddr sb l) 14 - getS s0 (fpSlotAddr sb 0) 7 * getS s0 (muTriAddr sb j l) 7) := by
  have hfl : ∀ t < 163, t < (fpSizeRedCode myBase B bPsi).length := fun t ht => by rw [fpSizeRedCode_len]; exact ht
  have hsb_lt := mem.hsb_lt
  have hsl7 : ∀ idx, idx < 21 → BufOk regions image (fpSlotAddr sb idx) 7 true := fun idx hidx => by
    have h := (mem.fpSlot_ok hidx).sub (off := 0) (n := 7) (by decide)
    simpa only [Nat.mul_zero, Nat.add_zero] using h
  -- Setup 102..110: x26 = muTriAddr sb j 0, x24 = 0
  obtain ⟨p1, rp1, hpcp1, hmp1, hx5_1, hrp1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 102) (hfl 102 (by decide)) hpc) hpc (by decide)
  obtain ⟨p2, rp2, hpcp2, hmp2, hx5_2, hrp2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 103) (hfl 103 (by decide)) hpcp1) hpcp1 (by decide)
  obtain ⟨p3, rp3, hpcp3, hmp3, hx5_3, hrp3⟩ := step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 104) (hfl 104 (by decide)) hpcp2) hpcp2 (by decide)
  obtain ⟨p4, rp4, hpcp4, hmp4, hx6_4, hrp4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 105) (hfl 105 (by decide)) hpcp3) hpcp3 (by decide)
  obtain ⟨p5, rp5, hpcp5, hmp5, hx5_5, hrp5⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 106) (hfl 106 (by decide)) hpcp4) hpcp4 (by decide)
  obtain ⟨p6, rp6, hpcp6, hmp6, hx26_6, hrp6⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 107) (hfl 107 (by decide)) hpcp5) hpcp5 (by decide)
  obtain ⟨p7, rp7, hpcp7, hmp7, hx26_7, hrp7⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 108) (hfl 108 (by decide)) hpcp6) hpcp6 (by decide)
  obtain ⟨p8, rp8, hpcp8, hmp8, hx26_8, hrp8⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 109) (hfl 109 (by decide)) hpcp7) hpcp7 (by decide)
  obtain ⟨p9, rp9, hpcp9, hmp9, hx24_9, hrp9⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 110) (hfl 110 (by decide)) hpcp8) hpcp8 (by decide)
  have hmp9_0 : p9.mem = s0.mem := hmp9.trans (hmp8.trans (hmp7.trans (hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1)))))))
  have hx26_p9 : p9.getReg .x26 = BitVec.ofNat 64 (muTriAddr sb j 0) := by
    have htri : p3.getReg .x5 = BitVec.ofNat 64 (j * (j - 1) / 2) := by
      rw [hx5_3, hx5_2, hrp1 .x23 (by decide), hx23, hx5_1, hx23]
      cases j with
      | zero => decide
      | succ m =>
        have hsub : BitVec.ofNat 64 (m + 1) + signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 m := by
          simpa only [Nat.add_sub_cancel] using bv64_sub_one (a := m + 1) (by omega) (by omega)
        rw [hsub, bv64_mul]; apply BitVec.eq_of_toNat_eq
        have hprod : (m + 1) * m < 2 ^ 64 := by nlinarith
        have hdiv_lt : (m + 1) * (m + 1 - 1) / 2 < 2 ^ 64 := by
          have : (m + 1) * (m + 1 - 1) = (m + 1) * m := by simp only [Nat.add_sub_cancel]
          omega
        rw [BitVec.toNat_ushiftRight, show (1 : BitVec 6).toNat = 1 by decide,
            bv64_toNat_eq hprod, bv64_toNat_eq hdiv_lt, Nat.shiftRight_eq_div_pow, Nat.pow_one]
        simp only [Nat.add_sub_cancel]
    have h5_5 : p5.getReg .x5 = BitVec.ofNat 64 (56 * (j * (j - 1) / 2)) := by
      rw [hx5_5, hrp4 .x5 (by decide), htri, hx6_4, show signExtend12 (56 : BitVec 12) = BitVec.ofNat 64 56 by decide, bv64_mul, Nat.mul_comm]
    rw [hrp9 .x26 (by decide), hx26_8, hx26_7, hrp6 .x18 (by decide), hrp5 .x18 (by decide), hrp4 .x18 (by decide),
        hrp3 .x18 (by decide), hrp2 .x18 (by decide), hrp1 .x18 (by decide), hx18, hx26_6, sr_lui_059, bv64_add,
        hrp7 .x5 (by decide), hrp6 .x5 (by decide), h5_5, bv64_add]; unfold muTriAddr; congr 1; try omega
  have hreg_p9 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → r ≠ .x26 → p9.getReg r = s0.getReg r := fun r hcs _ h24 h26 => by
    have hnt := sr_cs_notTemp hcs
    exact (hrp9 r h24).trans ((hrp8 r h26).trans ((hrp7 r h26).trans ((hrp6 r h26).trans ((hrp5 r hnt.1).trans
      ((hrp4 r hnt.2.1).trans ((hrp3 r hnt.1).trans ((hrp2 r hnt.1).trans (hrp1 r hnt.1))))))))
  have hloop : ∀ l ≤ j, ∃ sl : State, GuardedRunsLe regions image p9 sl (2000 * l) (2000 * l) ∧
      sl.pc = pcAt (myBase + 111) ∧ sl.getReg .x24 = BitVec.ofNat 64 l ∧
      sl.getReg .x26 = BitVec.ofNat 64 (muTriAddr sb j 0) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → r ≠ .x26 → sl.getReg r = s0.getReg r) ∧
      MemExcept s0 sl (fun a => (fpSlotAddr sb 4 ≤ a ∧ a < fpSlotAddr sb 6) ∨
                                (sb + OFF_MU_ROW ≤ a ∧ a < sb + OFF_MU_ROW + 112 * l)) ∧
      (∀ t < l, getS sl (muRowAddr sb t) 14 =
        getS s0 (muRowAddr sb t) 14 - getS s0 (fpSlotAddr sb 0) 7 * getS s0 (muTriAddr sb j t) 7) := by
    intro l
    induction l with
    | zero =>
      intro _
      refine ⟨p9, GuardedRunsLe.zero _ _ _, hpcp9, by rw [hx24_9, sext12_zero], hx26_p9, hreg_p9,
        MemExcept.of_mem_eq hmp9_0 _, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
    | succ l ih =>
      intro hl
      obtain ⟨sl, rl, hpcl, hx24l, hx26l, hregl, hmel, hmul_prev⟩ := ih (by omega)
      have hlt : (sl.getReg .x24).toNat < (sl.getReg .x23).toNat := by
        rw [hx24l, hregl .x23 (by decide) (by decide) (by decide) (by decide), hx23, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      -- 111..118: biMulS(slot 4, slot 0, muTriAddr sb j l, 7)
      obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 111) (hfl 111 (by decide)) hpcl) hpcl hlt
      obtain ⟨a2, ra2, hpca2, hma2, hx5_a2, hra2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 112) (hfl 112 (by decide)) hpca1) hpca1 (by decide)
      obtain ⟨a3, ra3, hpca3, hma3, hx5_a3, hra3⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 113) (hfl 113 (by decide)) hpca2) hpca2 (by decide)
      obtain ⟨a4, ra4, hpca4, hma4, hx12_a4, hra4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 114) (hfl 114 (by decide)) hpca3) hpca3 (by decide)
      obtain ⟨a5, ra5, hpca5, hma5, hx10_a5, hra5⟩ := step_addi_nat_ex (regions := regions) (off := 448) (fetch_of_slice hslice (k := 115) (hfl 115 (by decide)) hpca4) hpca4 (by decide) (by rw [hra4 .x25 (by decide), hra3 .x25 (by decide), hra2 .x25 (by decide), hra1 .x25, hregl .x25 (by decide) (by decide) (by decide) (by decide), hx25]) (by decide)
      obtain ⟨a6, ra6, hpca6, hma6, hx11_a6, hra6⟩ := step_addi_nat_ex (regions := regions) (off := 0) (fetch_of_slice hslice (k := 116) (hfl 116 (by decide)) hpca5) hpca5 (by decide) (by rw [hra5 .x25 (by decide), hra4 .x25 (by decide), hra3 .x25 (by decide), hra2 .x25 (by decide), hra1 .x25, hregl .x25 (by decide) (by decide) (by decide) (by decide), hx25]) (by decide)
      obtain ⟨a7, ra7, hpca7, hma7, hx13_a7, hra7⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 117) (hfl 117 (by decide)) hpca6) hpca6 (by decide)
      obtain ⟨ac, rjac, hpcac, hmac, hx1ac, hrac⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 118) (hfl 118 (by decide)) hpca7) hpca7 (pcAt_jl_small (by omega) hB.hbMulS) (by decide)
      have hmac_l : ac.mem = sl.mem := hmac.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1))))))
      have hreg_ac : ∀ r, IsCalleeSaved r → r ≠ .x1 → ac.getReg r = sl.getReg r := fun r hcs h1 => by
        have hnt := sr_cs_notTemp hcs
        have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrac r h1).trans ((hra7 r h13).trans ((hra6 r h11).trans ((hra5 r h10).trans ((hra4 r h12).trans ((hra3 r hnt.1).trans ((hra2 r hnt.1).trans (hra1 r)))))))
      obtain ⟨m1, rm1, hpcm1, hregm1, hmemm1, hmul1⟩ :=
        biMulS_spec hB.hMulS (mem.fpSlot_ok (idx := 4) (by decide)) (hsl7 0 (by decide)).toRead (mem.muTri_ok (i := j) (j := l) hj (by omega)).toRead
          (by right; unfold fpSlotAddr; omega) (by left; unfold fpSlotAddr muTriAddr OFF_FP_TB OFF_MU; omega)
          (by decide) (by decide) (by omega) hpcac hx1ac
          (by rw [hrac .x10 (by decide), hra7 .x10 (by decide), hra6 .x10 (by decide), hx10_a5]; unfold fpSlotAddr; congr 1; try omega)
          (by rw [hrac .x11 (by decide), hra7 .x11 (by decide), hx11_a6, Nat.add_zero])
          (by have h5_3 : a3.getReg .x5 = BitVec.ofNat 64 (56 * l) := by
                rw [hx5_a3, hra2 .x24 (by decide), hra1 .x24, hx24l, hx5_a2, show signExtend12 (56 : BitVec 12) = BitVec.ofNat 64 56 by decide, bv64_mul, Nat.mul_comm]
              rw [hrac .x12 (by decide), hra7 .x12 (by decide), hra6 .x12 (by decide), hra5 .x12 (by decide), hx12_a4,
                  hra3 .x26 (by decide), hra2 .x26 (by decide), hra1 .x26, hx26l, h5_3, bv64_add]; unfold muTriAddr; congr 1; try omega)
          (by rw [hrac .x13 (by decide), hx13_a7]; decide)
      have hreg_m1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → m1.getReg r = sl.getReg r := fun r hcs h1 => (hregm1 r (sr_cs_mulPres hcs)).trans (hreg_ac r hcs h1)
      -- 119..129: biSub(muRowAddr sb l, muRowAddr sb l, slot 4, 14) + l++ + JAL 111
      obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 119) (hfl 119 (by decide)) hpcm1) hpcm1 (by decide)
      obtain ⟨d2, rd2, hpcd2, hmd2, hx5_d2, hrd2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 120) (hfl 120 (by decide)) hpcd1) hpcd1 (by decide)
      obtain ⟨d3, rd3, hpcd3, hmd3, hx6_d3, hrd3⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 121) (hfl 121 (by decide)) hpcd2) hpcd2 (by decide)
      obtain ⟨d4, rd4, hpcd4, hmd4, hx6_d4, hrd4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 122) (hfl 122 (by decide)) hpcd3) hpcd3 (by decide)
      obtain ⟨d5, rd5, hpcd5, hmd5, hx10_d5, hrd5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 123) (hfl 123 (by decide)) hpcd4) hpcd4 (by decide)
      obtain ⟨d6, rd6, hpcd6, hmd6, hx11_d6, hrd6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 124) (hfl 124 (by decide)) hpcd5) hpcd5 (by decide)
      obtain ⟨d7, rd7, hpcd7, hmd7, hx12_d7, hrd7⟩ := step_addi_nat_ex (regions := regions) (off := 448) (fetch_of_slice hslice (k := 125) (hfl 125 (by decide)) hpcd6) hpcd6 (by decide) (by rw [hrd6 .x25 (by decide), hrd5 .x25 (by decide), hrd4 .x25 (by decide), hrd3 .x25 (by decide), hrd2 .x25 (by decide), hrd1 .x25 (by decide), hreg_m1 .x25 (by decide) (by decide), hregl .x25 (by decide) (by decide) (by decide) (by decide), hx25]) (by decide)
      obtain ⟨d8, rd8, hpcd8, hmd8, hx13_d8, hrd8⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 126) (hfl 126 (by decide)) hpcd7) hpcd7 (by decide)
      obtain ⟨dc, rjdc, hpcdc, hmdc, hx1dc, hrdc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 127) (hfl 127 (by decide)) hpcd8) hpcd8 (pcAt_jl_small (by omega) hB.hbSub) (by decide)
      have hmdc_1 : dc.mem = m1.mem := hmdc.trans (hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1)))))))
      have hreg_dc : ∀ r, IsCalleeSaved r → r ≠ .x1 → dc.getReg r = sl.getReg r := fun r hcs h1 => by
        have hnt := sr_cs_notTemp hcs
        have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrdc r h1).trans ((hrd8 r h13).trans ((hrd7 r h12).trans ((hrd6 r h11).trans ((hrd5 r h10).trans
          ((hrd4 r hnt.2.1).trans ((hrd3 r hnt.2.1).trans ((hrd2 r hnt.1).trans ((hrd1 r hnt.1).trans (hreg_m1 r hcs h1)))))))))
      have hx10_d5' : d5.getReg .x10 = BitVec.ofNat 64 (muRowAddr sb l) := by
        have h5_2 : d2.getReg .x5 = BitVec.ofNat 64 (112 * l) := by
          rw [hx5_d2, hrd1 .x24 (by decide), hreg_m1 .x24 (by decide) (by decide), hx24l, hx5_d1,
              show signExtend12 (112 : BitVec 12) = BitVec.ofNat 64 112 by decide, bv64_mul, Nat.mul_comm]
        rw [hx10_d5, hx6_d4, hrd3 .x18 (by decide), hrd2 .x18 (by decide), hrd1 .x18 (by decide),
            hreg_m1 .x18 (by decide) (by decide), hregl .x18 (by decide) (by decide) (by decide) (by decide), hx18,
            hx6_d3, sr_lui_057, bv64_add, hrd4 .x5 (by decide), hrd3 .x5 (by decide), h5_2, bv64_add]
      obtain ⟨m2, rm2, hpcm2, hregm2, hmemm2, _, hsub2⟩ :=
        biSub_spec hB.hSub (mem.muRow_ok (j := l) (by omega)) (mem.muRow_ok (j := l) (by omega)).toRead (mem.fpSlot_ok (idx := 4) (by decide)).toRead
          (Or.inl rfl) (by right; right; unfold fpSlotAddr muRowAddr OFF_FP_TB OFF_MU_ROW; omega)
          (by decide) (by omega) hpcdc hx1dc
          (by rw [hrdc .x10 (by decide), hrd8 .x10 (by decide), hrd7 .x10 (by decide), hrd6 .x10 (by decide), hx10_d5'])
          (by rw [hrdc .x11 (by decide), hrd8 .x11 (by decide), hrd7 .x11 (by decide), hx11_d6, hx10_d5'])
          (by rw [hrdc .x12 (by decide), hrd8 .x12 (by decide), hx12_d7]; unfold fpSlotAddr; congr 1; try omega)
          (by rw [hrdc .x13 (by decide), hx13_d8]; decide)
      obtain ⟨e1, re1, hpce1, hme1, hx24_e1, hre1⟩ := step_addi_nat_ex (regions := regions) (off := 1) (fetch_of_slice hslice (k := 128) (hfl 128 (by decide)) hpcm2) hpcm2 (by decide) (by rw [hregm2 .x24 (by decide), hreg_dc .x24 (by decide) (by decide), hx24l]) (by decide)
      obtain ⟨e2, re2, hpce2, hme2, hre2⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 129) (hfl 129 (by decide)) hpce1) hpce1 (sr_pcAt_jl myBase (by omega) (by decide) (by decide))
      have hm_e2 : e2.mem = m2.mem := hme2.trans hme1
      have hq_ac : getS ac (fpSlotAddr sb 0) 7 = getS s0 (fpSlotAddr sb 0) 7 := getS_congr fun w hw => by
        have : rdW ac (fpSlotAddr sb 0 + 8 * w) = rdW sl (fpSlotAddr sb 0 + 8 * w) := by unfold rdW MachineState.getMem; rw [hmac_l]
        rw [this]; exact hmel _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by unfold fpSlotAddr OFF_FP_TB OFF_MU_ROW; omega)
      have hmu_ac : getS ac (muTriAddr sb j l) 7 = getS s0 (muTriAddr sb j l) 7 := getS_congr fun w hw => by
        have : rdW ac (muTriAddr sb j l + 8 * w) = rdW sl (muTriAddr sb j l + 8 * w) := by unfold rdW MachineState.getMem; rw [hmac_l]
        rw [this]; exact hmel _ (by unfold muTriAddr OFF_MU; have : j * (j - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega)
          (by unfold muTriAddr fpSlotAddr OFF_MU OFF_FP_TB OFF_MU_ROW; omega)
      rw [hq_ac, hmu_ac] at hmul1
      have hprod_dc : getS dc (fpSlotAddr sb 4) 14 = getS s0 (fpSlotAddr sb 0) 7 * getS s0 (muTriAddr sb j l) 7 :=
        (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmdc_1]).trans hmul1
      have hmur_dc : getS dc (muRowAddr sb l) 14 = getS s0 (muRowAddr sb l) 14 := getS_congr fun w hw => by
        have : rdW dc (muRowAddr sb l + 8 * w) = rdW m1 (muRowAddr sb l + 8 * w) := by unfold rdW MachineState.getMem; rw [hmdc_1]
        rw [this, hmemm1 _ (by unfold muRowAddr OFF_MU_ROW; omega) (by unfold fpSlotAddr muRowAddr OFF_FP_TB OFF_MU_ROW; omega)]
        have : rdW ac (muRowAddr sb l + 8 * w) = rdW sl (muRowAddr sb l + 8 * w) := by unfold rdW MachineState.getMem; rw [hmac_l]
        rw [this]; exact hmel _ (by unfold muRowAddr OFF_MU_ROW; omega) (by unfold fpSlotAddr muRowAddr OFF_FP_TB OFF_MU_ROW; omega)
      have hmur_e2 : getS e2 (muRowAddr sb l) 14 = getS s0 (muRowAddr sb l) 14 - getS s0 (fpSlotAddr sb 0) 7 * getS s0 (muTriAddr sb j l) 7 := by
        have : getS e2 (muRowAddr sb l) 14 = getS m2 (muRowAddr sb l) 14 := getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_e2]
        rw [this]
        have h := getS_sub_of_biSub (by decide) hsub2 (by rw [hmur_dc, hprod_dc]; exact (hfit l (by omega)).1) (by rw [hmur_dc, hprod_dc]; exact (hfit l (by omega)).2)
        rw [h, hmur_dc, hprod_dc]
      have rA := ((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo rjac
      have rD := (((((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8).thenDo rjdc
      have rstep := (((GuardedRunsLe.of_exact rA).thenDo rm1).thenDo (GuardedRunsLe.of_exact rD)).thenDo rm2 |>.thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))
      refine ⟨e2, (rl.thenDo rstep).mono (by omega) (by omega), hpce2, (hre2 .x24).trans hx24_e1,
        (hre2 .x26).trans ((hre1 .x26 (by decide)).trans ((hregm2 .x26 (by decide)).trans ((hreg_dc .x26 (by decide) (by decide)).trans hx26l))),
        fun r hcs h1 h24 h26 => (hre2 r).trans ((hre1 r h24).trans ((hregm2 r hcs).trans ((hreg_dc r hcs h1).trans (hregl r hcs h1 h24 h26)))),
        fun a ha hnot => by
          have : rdW e2 a = rdW m2 a := by unfold rdW MachineState.getMem; rw [hm_e2]
          rw [this, hmemm2 a ha (by unfold muRowAddr; omega)]
          have : rdW dc a = rdW m1 a := by unfold rdW MachineState.getMem; rw [hmdc_1]
          rw [this, hmemm1 a ha (by unfold fpSlotAddr at *; omega)]
          have : rdW ac a = rdW sl a := by unfold rdW MachineState.getMem; rw [hmac_l]
          rw [this]; exact hmel a ha (by omega),
        fun t ht => if htl : t = l then htl ▸ hmur_e2 else by
          have : getS e2 (muRowAddr sb t) 14 = getS sl (muRowAddr sb t) 14 := getS_congr fun w hw => by
            have : rdW e2 (muRowAddr sb t + 8 * w) = rdW m2 (muRowAddr sb t + 8 * w) := by unfold rdW MachineState.getMem; rw [hm_e2]
            rw [this, hmemm2 _ (by unfold muRowAddr OFF_MU_ROW; omega) (by unfold muRowAddr; omega)]
            have : rdW dc (muRowAddr sb t + 8 * w) = rdW m1 (muRowAddr sb t + 8 * w) := by unfold rdW MachineState.getMem; rw [hmdc_1]
            rw [this, hmemm1 _ (by unfold muRowAddr OFF_MU_ROW; omega) (by unfold fpSlotAddr muRowAddr OFF_FP_TB OFF_MU_ROW; omega)]
            unfold rdW MachineState.getMem; rw [hmac_l]
          rw [this]; exact hmul_prev t (by omega)⟩
  obtain ⟨sj, rloop, hpcj, hx24j, _, hregj, hmej, hmuj⟩ := hloop j le_rfl
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 111) (hfl 111 (by decide)) hpcj) hpcj
      (by rw [hx24j, hregj .x23 (by decide) (by decide) (by decide) (by decide), hx23])
      (sr_pcAt_br myBase (by omega) (by decide) (by decide))
  have rpre := (((((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6).thenDo rp7).thenDo rp8).thenDo rp9
  refine ⟨sf, ((GuardedRunsLe.of_exact rpre).thenDo rloop).thenDo (GuardedRunsLe.of_exact rf) |>.mono (by omega) (by omega),
    hpcf,
    fun a ha hnot => by
      have : rdW sf a = rdW sj a := by unfold rdW MachineState.getMem; rw [hmf]
      rw [this]; exact hmej a ha hnot,
    fun r hcs h1 h24 h26 => (hrf r).trans (hregj r hcs h1 h24 h26),
    fun l hl => by
      have : getS sf (muRowAddr sb l) 14 = getS sj (muRowAddr sb l) 14 := getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]
      rw [this]; exact hmuj l hl⟩

/-- Sub-lemma 5 (offsets `137..149`): stores `BTMP[0..k-1]` low `4` limbs back into `B[i][0..k-1]`. -/
theorem sr_store_btmp_spec {regions : MemoryRegions} {image : Image}
    {myBase bPsi sb k i : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image myBase (fpSizeRedCode myBase B bPsi))
    (hB : B.SlicesOk image) (hmy : myBase + 163 < 2 ^ 17)
    (mem : Step0Mem regions image sb) (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hi : i < 65)
    (hfit : ∀ c < k, -(2 ^ 255 : Int) ≤ getS s0 (btmpAddr sb c) 7 ∧ getS s0 (btmpAddr sb c) 7 < 2 ^ 255)
    (hpc : s0.pc = pcAt (myBase + 137))
    (hx19 : s0.getReg .x19 = BitVec.ofNat 64 k)
    (hx22 : s0.getReg .x22 = BitVec.ofNat 64 (bEntryAddr sb k i 0))
    (hx27 : s0.getReg .x27 = BitVec.ofNat 64 (sb + OFF_BTMP)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (65 * k + 5) (65 * k + 5) ∧
      sf.pc = pcAt (myBase + 149) ∧
      MemExcept s0 sf (fun a => bEntryAddr sb k i 0 ≤ a ∧ a < bEntryAddr sb k i 0 + 32 * k) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → sf.getReg r = s0.getReg r) ∧
      (∀ c < k, getS sf (bEntryAddr sb k i c) 4 = getS s0 (btmpAddr sb c) 7) := by
  have hfl : ∀ t < 163, t < (fpSizeRedCode myBase B bPsi).length := fun t ht => by rw [fpSizeRedCode_len]; exact ht
  have hsb_lt := mem.hsb_lt
  obtain ⟨s1, r1, hpc1, hm1, hx24_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 137) (hfl 137 (by decide)) hpc) hpc (by decide)
  have hloop : ∀ c ≤ k, ∃ sc : State, GuardedRunsLe regions image s1 sc (65 * c) (65 * c) ∧
      sc.pc = pcAt (myBase + 138) ∧ sc.getReg .x24 = BitVec.ofNat 64 c ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → sc.getReg r = s0.getReg r) ∧
      MemExcept s0 sc (fun a => bEntryAddr sb k i 0 ≤ a ∧ a < bEntryAddr sb k i 0 + 32 * c) ∧
      (∀ t < c, getS sc (bEntryAddr sb k i t) 4 = getS s0 (btmpAddr sb t) 7) := by
    intro c
    induction c with
    | zero =>
      intro _
      refine ⟨s1, GuardedRunsLe.zero _ _ _, hpc1, by rw [hx24_1, sext12_zero],
        fun r _ _ h24 => hr1 r h24, MemExcept.of_mem_eq hm1 _, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
    | succ c ih =>
      intro hc
      obtain ⟨sc, rc, hpcc, hx24c, hregc, hmec, hbc⟩ := ih (by omega)
      have hlt : (sc.getReg .x24).toNat < (sc.getReg .x19).toNat := by
        rw [hx24c, hregc .x19 (by decide) (by decide) (by decide), hx19, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
      obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 138) (hfl 138 (by decide)) hpcc) hpcc hlt
      obtain ⟨t2, rt2, hpct2, hmt2, hx5_2, hrt2⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 139) (hfl 139 (by decide)) hpct1) hpct1 (by decide)
      obtain ⟨t3, rt3, hpct3, hmt3, hx10_3, hrt3⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 140) (hfl 140 (by decide)) hpct2) hpct2 (by decide)
      obtain ⟨t4, rt4, hpct4, hmt4, hx6_4, hrt4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 141) (hfl 141 (by decide)) hpct3) hpct3 (by decide)
      obtain ⟨t5, rt5, hpct5, hmt5, hx6_5, hrt5⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 142) (hfl 142 (by decide)) hpct4) hpct4 (by decide)
      obtain ⟨t6, rt6, hpct6, hmt6, hx11_6, hrt6⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 143) (hfl 143 (by decide)) hpct5) hpct5 (by decide)
      obtain ⟨t7, rt7, hpct7, hmt7, hx12_7, hrt7⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 144) (hfl 144 (by decide)) hpct6) hpct6 (by decide)
      obtain ⟨tc, rjc, hpctc, hmtc, hx1tc, hrtc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 145) (hfl 145 (by decide)) hpct7) hpct7 (pcAt_jl_small (by omega) hB.hbCopy) (by decide)
      have hmtc_c : tc.mem = sc.mem := hmtc.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))))
      have hreg_tc : ∀ r, IsCalleeSaved r → r ≠ .x1 → tc.getReg r = sc.getReg r := fun r hcs h1 => by
        have hnt := sr_cs_notTemp hcs
        have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrtc r h1).trans ((hrt7 r h12).trans ((hrt6 r h11).trans ((hrt5 r hnt.2.1).trans ((hrt4 r hnt.2.1).trans ((hrt3 r h10).trans ((hrt2 r hnt.1).trans (hrt1 r)))))))
      have hBi_ok : BufOk regions image (bEntryAddr sb k i c) 4 true := by
        have hmul : i * k + c < 65 * 65 := by nlinarith
        have h := mem.sub_bufOk (byteOff := OFF_PB0 + 32 * (i * k + c)) (words := 4)
          (by unfold OFF_PB0; omega) (by unfold OFF_PB0 REGION_AB_BYTES; omega)
        rwa [show sb + (OFF_PB0 + 32 * (i * k + c)) = bEntryAddr sb k i c by unfold bEntryAddr; omega] at h
      have hbtmp4 : BufOk regions image (btmpAddr sb c) 4 false := by
        have h := (mem.btmp_ok (c := c) (by omega)).toRead.sub (off := 0) (n := 4) (by decide)
        simpa only [Nat.mul_zero, Nat.add_zero] using h
      obtain ⟨u1, rcp, hpcu1, hregu1, hmemu1, hcp1⟩ :=
        biCopy_spec hB.hCopy hBi_ok hbtmp4
          (by right; left; unfold bEntryAddr btmpAddr OFF_PB0 OFF_BTMP; have : i * k + c < 65 * 65 := (by nlinarith); omega)
          (by decide) (by omega) hpctc hx1tc
          (by have h5_2 : t2.getReg .x5 = BitVec.ofNat 64 (32 * c) := by rw [hx5_2, hrt1 .x24, hx24c]; exact sr_slli5 (by omega)
              rw [hrtc .x10 (by decide), hrt7 .x10 (by decide), hrt6 .x10 (by decide), hrt5 .x10 (by decide), hrt4 .x10 (by decide),
                  hx10_3, hrt2 .x22 (by decide), hrt1 .x22, hregc .x22 (by decide) (by decide) (by decide), hx22, h5_2, bv64_add]; unfold bEntryAddr; congr 1; try omega)
          (by have h6_5 : t5.getReg .x6 = BitVec.ofNat 64 (56 * c) := by
                rw [hx6_5, hrt4 .x24 (by decide), hrt3 .x24 (by decide), hrt2 .x24 (by decide), hrt1 .x24, hx24c, hx6_4,
                    show signExtend12 (56 : BitVec 12) = BitVec.ofNat 64 56 by decide, bv64_mul, Nat.mul_comm]
              rw [hrtc .x11 (by decide), hrt7 .x11 (by decide), hx11_6, hrt5 .x27 (by decide), hrt4 .x27 (by decide),
                  hrt3 .x27 (by decide), hrt2 .x27 (by decide), hrt1 .x27, hregc .x27 (by decide) (by decide) (by decide), hx27, h6_5, bv64_add])
          (by rw [hrtc .x12 (by decide), hx12_7]; decide)
      obtain ⟨u2, ru2, hpcu2, hmu2, hx24_2, hru2⟩ :=
        step_addi_nat_ex (regions := regions) (off := 1) (fetch_of_slice hslice (k := 146) (hfl 146 (by decide)) hpcu1) hpcu1
          (by decide) (by rw [hregu1 .x24 (by decide), hreg_tc .x24 (by decide) (by decide), hx24c]) (by decide)
      obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 147) (hfl 147 (by decide)) hpcu2) hpcu2
          (sr_pcAt_jl myBase (by omega) (by decide) (by decide))
      have hm_31 : u3.mem = u1.mem := hmu3.trans hmu2
      have hsrc_s0 : ∀ w < 7, rdW tc (btmpAddr sb c + 8 * w) = rdW s0 (btmpAddr sb c + 8 * w) := fun w hw => by
        have : rdW tc (btmpAddr sb c + 8 * w) = rdW sc (btmpAddr sb c + 8 * w) := by unfold rdW MachineState.getMem; rw [hmtc_c]
        rw [this]; exact hmec _ (by unfold btmpAddr OFF_BTMP; omega)
          (by unfold bEntryAddr btmpAddr OFF_PB0 OFF_BTMP; have : i * k + c ≤ 65 * 65 := (by nlinarith); omega)
      have hb_u3 : getS u3 (bEntryAddr sb k i c) 4 = getS s0 (btmpAddr sb c) 7 := by
        have h4 : getS u3 (bEntryAddr sb k i c) 4 = getS tc (btmpAddr sb c) 4 := getS_congr_ptr fun w hw => by
          have : rdW u3 (bEntryAddr sb k i c + 8 * w) = rdW u1 (bEntryAddr sb k i c + 8 * w) := by unfold rdW MachineState.getMem; rw [hm_31]
          rw [this, hcp1 w hw]
        have h7 : getS tc (btmpAddr sb c) 7 = getS s0 (btmpAddr sb c) 7 := getS_congr hsrc_s0
        have h255 : 64 * 4 - 1 = 255 := by decide
        rw [h4, getS_trunc_eq (L1 := 4) (L2 := 7) (by decide) (by decide) (fun _ _ => rfl) (by rw [h255]; exact h7.symm ▸ (hfit c (by omega)).1) (by rw [h255]; exact h7.symm ▸ (hfit c (by omega)).2), h7]
      have rpre := ((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rjc
      refine ⟨u3, ((rc.thenDo (GuardedRunsLe.of_exact rpre)).thenDo rcp).thenDo (GuardedRunsLe.of_exact (ru2.thenDo ru3)) |>.mono (by omega) (by omega),
        hpcu3, (hru3 .x24).trans hx24_2,
        fun r hcs h1 h24 => (hru3 r).trans ((hru2 r h24).trans ((hregu1 r (sr_cs_notTemp hcs)).trans ((hreg_tc r hcs h1).trans (hregc r hcs h1 h24)))),
        fun a ha hnot => by
          have : rdW u3 a = rdW u1 a := by unfold rdW MachineState.getMem; rw [hm_31]
          rw [this, hmemu1 a ha (by unfold bEntryAddr at *; omega)]
          have : rdW tc a = rdW sc a := by unfold rdW MachineState.getMem; rw [hmtc_c]
          rw [this]; exact hmec a ha (by unfold bEntryAddr at *; omega),
        fun t ht => if htc : t = c then htc ▸ hb_u3 else by
          have : getS u3 (bEntryAddr sb k i t) 4 = getS sc (bEntryAddr sb k i t) 4 := getS_congr fun w hw => by
            have : rdW u3 (bEntryAddr sb k i t + 8 * w) = rdW u1 (bEntryAddr sb k i t + 8 * w) := by unfold rdW MachineState.getMem; rw [hm_31]
            rw [this, hmemu1 _ (by unfold bEntryAddr OFF_PB0; have : i * k + t < 65 * 65 := (by nlinarith); omega) (by unfold bEntryAddr; omega)]
            unfold rdW MachineState.getMem; rw [hmtc_c]
          rw [this]; exact hbc t (by omega)⟩
  obtain ⟨sk, rloop, hpck, hx24k, hregk, hmek, hbk⟩ := hloop k le_rfl
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 138) (hfl 138 (by decide)) hpck) hpck
      (by rw [hx24k, hregk .x19 (by decide) (by decide) (by decide), hx19])
      (sr_pcAt_br myBase (by omega) (by decide) (by decide))
  refine ⟨sf, ((GuardedRunsLe.of_exact r1).thenDo rloop).thenDo (GuardedRunsLe.of_exact rf) |>.mono (by omega) (by omega),
    hpcf,
    fun a ha hnot => by
      have : rdW sf a = rdW sk a := by unfold rdW MachineState.getMem; rw [hmf]
      rw [this]; exact hmek a ha hnot,
    fun r hcs h1 h24 => (hrf r).trans (hregk r hcs h1 h24),
    fun c hc => by
      have : getS sf (bEntryAddr sb k i c) 4 = getS sk (bEntryAddr sb k i c) 4 := getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf]
      rw [this]; exact hbk c hc⟩

end Submission.Step0
