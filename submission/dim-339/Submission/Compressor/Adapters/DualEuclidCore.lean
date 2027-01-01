import Submission.Compressor.Adapters.EuclidAddmul

/-!
# Sorting-GCD Dual Euclid Core: Code, Invariant, Sign Normalization & Top-2 Finder

First half of the verified relocatable RV64IM Sorting-GCD Dual Euclid subroutine
(`dualEuclidCode`, 579 instrs = 48 prologue + 132 body + 15 epilogue + 384 `euclidLibCode`):
- `dualEuclidBodyCode` (132 instrs, matching `test_euclid.py`'s `_build_sorting_gcd_dual_132`
  word-for-word), `dualEuclidCode` (579 instrs), O(1) `dual_slices`, cycle bounds.
- `DualAlgInv`: zero-blowup Sorting-GCD conservation invariant (`M r * u t + M t * u r ≤ C`,
  `∑_t |W r t| ≤ M r ≤ C`) with `C = max (2 * uMax y0) 1`.
- `dual_sign_norm_loop` (instrs 4..26): negates negative `u[r]` and corresponding basis rows.
- `dual_top2_find` (instrs 30..74): locates `(i, j)` with `i ≠ j`, `u j ≤ u i`, and
  `∀ t ∉ {i, j}, u t ≤ u j` via unsigned multi-limb `biCmpU`.
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal Compressor.Dual
open Matrix
open scoped Matrix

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

theorem dualMemExcept_range {s s' : State} {lo hi : Nat} (h : MemOnlyIn s s' lo hi) :
    MemExcept s s' (fun a => InRange a lo hi) :=
  MemExcept.of_memOnlyIn h (fun _ h1 h2 => ⟨h1, h2⟩)

-- =====================================================================
-- Section 1: `dualEuclidBodyCode` (132 instrs) & `dualEuclidCode` (579 instrs)
-- =====================================================================

/-- Offset of `euclidLibCode` relative to start of `dualEuclidBodyCode` (`132 + 15 = 147`). -/
def DUAL_LIB_OFF : Nat := 147

/-- Instrs 0..29 of `dualEuclidBodyCode`: `biCopy`, sign-normalization pre-pass, `k < 2` check (30 instrs). -/
def dualBodyInitCode : List Instruction :=
  [ -- Step 0 (0..3): Copy z_ptr -> u_ptr (k * L_z limbs)
    .base (.ADDI .x10 .x9  (0 : BitVec 12))                                    -- 0:  a0 = u_ptr
  , .base (.ADDI .x11 .x23 (0 : BitVec 12))                                    -- 1:  a1 = z_ptr
  , .base (.MUL  .x12 .x18 .x21)                                               -- 2:  a2 = k * L_z
  , .base (.JAL  .x1  (relJalOff 3 (DUAL_LIB_OFF + OFF_BICOPY)))               -- 3:  biCopy(u, z, k*L_z)
    -- Step 1 (4..26): Sign-normalization pre-pass (all u[r] >= 0)
  , .base (.ADDI .x23 .x0  (0 : BitVec 12))                                    -- 4:  r = 0
  , .base (.ADDI .x24 .x9  (0 : BitVec 12))                                    -- 5:  u_r = u_ptr
  , .base (.LD   .x25 .x8  (BitVec.ofNat 12 112))                              -- 6:  b_r = bBlockPtr
  , .base (.BGEU .x23 .x18 (relBranchOff 7 27))                                -- 7:  if r >= k goto 27
  , .base (.ADDI .x5  .x21 (BitVec.ofInt 12 (-1)))                             -- 8:  L_z - 1
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))                                     -- 9:  8*(L_z - 1)
  , .base (.ADD  .x5  .x24 .x5)                                                -- 10: &u_r[L_z - 1]
  , .base (.LD   .x5  .x5  (0 : BitVec 12))                                    -- 11: top limb
  , .base (.BGE  .x5  .x0  (relBranchOff 12 21))                               -- 12: if u[r]>=0 goto 21
  , .base (.ADDI .x10 .x24 (0 : BitVec 12))                                    -- 13: a0 = u_r
  , .base (.ADDI .x11 .x24 (0 : BitVec 12))                                    -- 14: a1 = u_r
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                                    -- 15: a2 = L_z
  , .base (.JAL  .x1  (relJalOff 16 (DUAL_LIB_OFF + OFF_BINEG)))               -- 16: biNeg(u_r)
  , .base (.ADDI .x10 .x25 (0 : BitVec 12))                                    -- 17: a0 = b_r
  , .base (.ADDI .x11 .x19 (0 : BitVec 12))                                    -- 18: a1 = n
  , .base (.ADDI .x12 .x20 (0 : BitVec 12))                                    -- 19: a2 = L_B
  , .base (.JAL  .x1  (relJalOff 20 (DUAL_LIB_OFF + OFF_ROWNEG)))              -- 20: euclidRowNeg(b_r)
  , .base (.SLLI .x5  .x21 (3 : BitVec 6))                                     -- 21: 8 * L_z
  , .base (.ADD  .x24 .x24 .x5)                                                -- 22: u_r += 8 * L_z
  , .base (.LD   .x5  .x8  (BitVec.ofNat 12 120))                              -- 23: rowBytes
  , .base (.ADD  .x25 .x25 .x5)                                                -- 24: b_r += rowBytes
  , .base (.ADDI .x23 .x23 (1 : BitVec 12))                                    -- 25: r++
  , .base (.JAL  .x0  (relJalOff 26 7))                                        -- 26: goto 7
    -- Step 2 (27..29): if k < 2 goto finalize_dual (103) with x24 = 0
  , .base (.ADDI .x24 .x0  (0 : BitVec 12))                                    -- 27: i = 0
  , .base (.ADDI .x5  .x0  (2 : BitVec 12))                                    -- 28: 2
  , .base (.BLTU .x18 .x5  (relBranchOff 29 103))                              -- 29: if k < 2 goto 103
  ]

/-- Instrs 30..74 of `dualEuclidBodyCode`: top-2 finder (45 instrs). -/
def dualBodyTop2Code : List Instruction :=
  [ -- Step 3a (30..45): compare u[0] vs u[1]
    .base (.ADDI .x10 .x9  (0 : BitVec 12))                                    -- 30: a0 = u[0]
  , .base (.SLLI .x5  .x21 (3 : BitVec 6))                                     -- 31: 8 * L_z
  , .base (.ADD  .x11 .x9  .x5)                                                -- 32: a1 = u[1]
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                                    -- 33: a2 = L_z
  , .base (.JAL  .x1  (relJalOff 34 (DUAL_LIB_OFF + OFF_BICMPU)))              -- 34: biCmpU(u[0], u[1])
  , .base (.SLLI .x5  .x21 (3 : BitVec 6))                                     -- 35: 8 * L_z
  , .base (.BLT  .x10 .x0  (relBranchOff 36 42))                               -- 36: if u[0]<u[1] goto 42
  , .base (.ADDI .x24 .x0  (0 : BitVec 12))                                    -- 37: i = 0
  , .base (.ADDI .x25 .x0  (1 : BitVec 12))                                    -- 38: j = 1
  , .base (.ADDI .x26 .x9  (0 : BitVec 12))                                    -- 39: u_i = u[0]
  , .base (.ADD  .x27 .x9  .x5)                                                -- 40: u_j = u[1]
  , .base (.JAL  .x0  (relJalOff 41 46))                                       -- 41: goto 46
  , .base (.ADDI .x24 .x0  (1 : BitVec 12))                                    -- 42: i = 1
  , .base (.ADDI .x25 .x0  (0 : BitVec 12))                                    -- 43: j = 0
  , .base (.ADD  .x26 .x9  .x5)                                                -- 44: u_i = u[1]
  , .base (.ADDI .x27 .x9  (0 : BitVec 12))                                    -- 45: u_j = u[0]
    -- Top-2 scan t = 2..k-1 (46..74)
  , .base (.ADDI .x23 .x0  (2 : BitVec 12))                                    -- 46: t = 2
  , .base (.BGEU .x23 .x18 (relBranchOff 47 75))                               -- 47: if t >= k goto 75
  , .base (.MUL  .x5  .x23 .x21)                                               -- 48: t * L_z
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))                                     -- 49: 8 * t * L_z
  , .base (.ADD  .x11 .x9  .x5)                                                -- 50: a1 = u[t]
  , .base (.ADDI .x10 .x26 (0 : BitVec 12))                                    -- 51: a0 = u[i]
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                                    -- 52: a2 = L_z
  , .base (.JAL  .x1  (relJalOff 53 (DUAL_LIB_OFF + OFF_BICMPU)))              -- 53: biCmpU(u[i], u[t])
  , .base (.BGE  .x10 .x0  (relBranchOff 54 62))                               -- 54: if u[i]>=u[t] goto 62
  , .base (.ADDI .x25 .x24 (0 : BitVec 12))                                    -- 55: j = i
  , .base (.ADDI .x27 .x26 (0 : BitVec 12))                                    -- 56: u_j = u_i
  , .base (.ADDI .x24 .x23 (0 : BitVec 12))                                    -- 57: i = t
  , .base (.MUL  .x5  .x23 .x21)                                               -- 58: t * L_z
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))                                     -- 59: 8 * t * L_z
  , .base (.ADD  .x26 .x9  .x5)                                                -- 60: u_i = u[t]
  , .base (.JAL  .x0  (relJalOff 61 73))                                       -- 61: goto 73
  , .base (.MUL  .x5  .x23 .x21)                                               -- 62: t * L_z
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))                                     -- 63: 8 * t * L_z
  , .base (.ADD  .x11 .x9  .x5)                                                -- 64: a1 = u[t]
  , .base (.ADDI .x10 .x27 (0 : BitVec 12))                                    -- 65: a0 = u[j]
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                                    -- 66: a2 = L_z
  , .base (.JAL  .x1  (relJalOff 67 (DUAL_LIB_OFF + OFF_BICMPU)))              -- 67: biCmpU(u[j], u[t])
  , .base (.BGE  .x10 .x0  (relBranchOff 68 73))                               -- 68: if u[j]>=u[t] goto 73
  , .base (.ADDI .x25 .x23 (0 : BitVec 12))                                    -- 69: j = t
  , .base (.MUL  .x5  .x23 .x21)                                               -- 70: t * L_z
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))                                     -- 71: 8 * t * L_z
  , .base (.ADD  .x27 .x9  .x5)                                                -- 72: u_j = u[t]
  , .base (.ADDI .x23 .x23 (1 : BitVec 12))                                    -- 73: t++
  , .base (.JAL  .x0  (relJalOff 74 47))                                       -- 74: goto 47
  ]

/-- Instrs 75..131 of `dualEuclidBodyCode`: GCD div/addmul step & finalize (57 instrs). -/
def dualBodyStepFinCode : List Instruction :=
  [ -- top2_done (75..102): if u[j] == 0 goto finalize_dual (103), else divide & update
    .base (.ADDI .x10 .x27 (0 : BitVec 12))                                    -- 75: a0 = u_j
  , .base (.ADDI .x11 .x21 (0 : BitVec 12))                                    -- 76: a1 = L_z
  , .base (.JAL  .x1  (relJalOff 77 (DUAL_LIB_OFF + OFF_ISZERO)))              -- 77: euclidIsZero(u_j)
  , .base (.BNE  .x10 .x0  (relBranchOff 78 103))                              -- 78: if u[j]==0 goto 103
  , .base (.LD   .x10 .x8  (BitVec.ofNat 12 144))                              -- 79: a0 = quot
  , .base (.LD   .x11 .x8  (BitVec.ofNat 12 152))                              -- 80: a1 = rem
  , .base (.ADDI .x12 .x26 (0 : BitVec 12))                                    -- 81: a2 = u_i
  , .base (.ADDI .x13 .x27 (0 : BitVec 12))                                    -- 82: a3 = u_j
  , .base (.ADDI .x14 .x21 (0 : BitVec 12))                                    -- 83: a4 = L_z
  , .base (.ADDI .x15 .x21 (0 : BitVec 12))                                    -- 84: a5 = L_z
  , .base (.JAL  .x1  (relJalOff 85 (DUAL_LIB_OFF + OFF_BIDIVREMU)))           -- 85: biDivRemU
  , .base (.ADDI .x10 .x26 (0 : BitVec 12))                                    -- 86: a0 = u_i
  , .base (.LD   .x11 .x8  (BitVec.ofNat 12 152))                              -- 87: a1 = rem
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                                    -- 88: a2 = L_z
  , .base (.JAL  .x1  (relJalOff 89 (DUAL_LIB_OFF + OFF_BICOPY)))              -- 89: biCopy(u_i, rem)
  , .base (.LD   .x10 .x8  (BitVec.ofNat 12 144))                              -- 90: a0 = quot
  , .base (.LD   .x11 .x8  (BitVec.ofNat 12 144))                              -- 91: a1 = quot
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                                    -- 92: a2 = L_z
  , .base (.JAL  .x1  (relJalOff 93 (DUAL_LIB_OFF + OFF_BINEG)))               -- 93: biNeg(quot, quot)
  , .base (.LD   .x7  .x8  (BitVec.ofNat 12 120))                              -- 94: rowBytes
  , .base (.LD   .x6  .x8  (BitVec.ofNat 12 112))                              -- 95: bBlockPtr
  , .base (.MUL  .x5  .x24 .x7)                                                -- 96: i * rowBytes
  , .base (.ADD  .x10 .x6  .x5)                                                -- 97: a0 = b_i
  , .base (.MUL  .x5  .x25 .x7)                                                -- 98: j * rowBytes
  , .base (.ADD  .x11 .x6  .x5)                                                -- 99: a1 = b_j
  , .base (.LD   .x12 .x8  (BitVec.ofNat 12 144))                              -- 100: a2 = quot (-q)
  , .base (.JAL  .x1  (relJalOff 101 (DUAL_LIB_OFF + OFF_ROWADDMUL)))          -- 101: euclidRowAddmul
  , .base (.JAL  .x0  (relJalOff 102 30))                                      -- 102: goto 30
    -- Step 4 (103..131): finalize_dual (unique candidate at x24 = i)
  , .base (.MUL  .x5  .x24 .x21)                                               -- 103: i * L_z
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))                                     -- 104: 8 * i * L_z
  , .base (.ADD  .x26 .x9  .x5)                                                -- 105: u_i
  , .base (.ADDI .x10 .x26 (0 : BitVec 12))                                    -- 106: a0 = u_i
  , .base (.ADDI .x11 .x21 (0 : BitVec 12))                                    -- 107: a1 = L_z
  , .base (.JAL  .x1  (relJalOff 108 (DUAL_LIB_OFF + OFF_ISZERO)))             -- 108: euclidIsZero(u_i)
  , .base (.BEQ  .x10 .x0  (relBranchOff 109 112))                             -- 109: if u[i]!=0 goto 112
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))                                    -- 110: return 0
  , .base (.JAL  .x0  (relJalOff 111 132))                                     -- 111: goto epilogue (132)
  , .base (.ADDI .x23 .x18 (BitVec.ofInt 12 (-1)))                             -- 112: last = k - 1
  , .base (.MUL  .x5  .x23 .x21)                                               -- 113: last * L_z
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))                                     -- 114: 8 * last * L_z
  , .base (.ADD  .x27 .x9  .x5)                                                -- 115: u_last
  , .base (.BEQ  .x24 .x23 (relBranchOff 116 129))                             -- 116: if i==last goto 129
  , .base (.ADDI .x10 .x26 (0 : BitVec 12))                                    -- 117: a0 = u_i
  , .base (.ADDI .x11 .x27 (0 : BitVec 12))                                    -- 118: a1 = u_last
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                                    -- 119: a2 = L_z
  , .base (.JAL  .x1  (relJalOff 120 (DUAL_LIB_OFF + OFF_ROWSWAP)))            -- 120: euclidRowSwap(u)
  , .base (.LD   .x7  .x8  (BitVec.ofNat 12 120))                              -- 121: rowBytes
  , .base (.LD   .x6  .x8  (BitVec.ofNat 12 112))                              -- 122: bBlockPtr
  , .base (.MUL  .x5  .x24 .x7)                                                -- 123: i * rowBytes
  , .base (.ADD  .x10 .x6  .x5)                                                -- 124: a0 = b_i
  , .base (.MUL  .x5  .x23 .x7)                                                -- 125: last * rowBytes
  , .base (.ADD  .x11 .x6  .x5)                                                -- 126: a1 = b_last
  , .base (.MUL  .x12 .x19 .x20)                                               -- 127: a2 = n * L_B
  , .base (.JAL  .x1  (relJalOff 128 (DUAL_LIB_OFF + OFF_ROWSWAP)))            -- 128: euclidRowSwap(B)
  , .base (.ADDI .x10 .x27 (0 : BitVec 12))                                    -- 129: a0 = u_last
  , .base (.ADDI .x11 .x21 (0 : BitVec 12))                                    -- 130: a1 = L_z
  , .base (.JAL  .x1  (relJalOff 131 (DUAL_LIB_OFF + OFF_RETGCD)))             -- 131: euclidRetGcd(u_last)
  ]

/-- 132-instruction relocatable body for Sorting-GCD Dual Euclid (matches `test_euclid.py`). -/
def dualEuclidBodyCode : List Instruction :=
  dualBodyInitCode ++ (dualBodyTop2Code ++ dualBodyStepFinCode)

/-- Full relocatable `JALR x0, ra, 0` RV64IM Sorting-GCD Dual Euclid subroutine (579 instrs). -/
def dualEuclidCode : List Instruction :=
  euclidPrologueCode ++ (dualEuclidBodyCode ++ (euclidEpilogueCode ++ euclidLibCode))

theorem dualBodyInitCode_length : dualBodyInitCode.length = 30 := rfl
theorem dualBodyTop2Code_length : dualBodyTop2Code.length = 45 := rfl
theorem dualBodyStepFinCode_length : dualBodyStepFinCode.length = 57 := rfl

theorem dualEuclidBodyCode_length : dualEuclidBodyCode.length = 132 := by
  unfold dualEuclidBodyCode
  simp only [List.length_append, dualBodyInitCode_length, dualBodyTop2Code_length, dualBodyStepFinCode_length]

theorem dualEuclidCode_length : dualEuclidCode.length = 579 := by
  unfold dualEuclidCode
  simp only [List.length_append, euclidPrologueCode_length, dualEuclidBodyCode_length,
    euclidEpilogueCode_length, euclidLibCode_length]

theorem dualBodyInitCode_encodable : dualBodyInitCode.all isEncodable = true := by decide
theorem dualBodyTop2Code_encodable : dualBodyTop2Code.all isEncodable = true := by decide
theorem dualBodyStepFinCode_encodable : dualBodyStepFinCode.all isEncodable = true := by decide

theorem dualEuclidBodyCode_encodable : dualEuclidBodyCode.all isEncodable = true := by
  unfold dualEuclidBodyCode
  simp only [List.all_append, dualBodyInitCode_encodable, dualBodyTop2Code_encodable,
    dualBodyStepFinCode_encodable, Bool.and_self]

theorem dualBody_parts {image : Image} {bodyBase : Nat}
    (h : SliceAt image bodyBase dualEuclidBodyCode) :
    SliceAt image bodyBase dualBodyInitCode ∧
    SliceAt image (bodyBase + 30) dualBodyTop2Code ∧
    SliceAt image (bodyBase + 75) dualBodyStepFinCode := by
  have h1 : SliceAt image (bodyBase + 30) (dualBodyTop2Code ++ dualBodyStepFinCode) := by
    have hr := h.right; rwa [dualBodyInitCode_length] at hr
  have h2 : SliceAt image (bodyBase + 75) dualBodyStepFinCode := by
    have hr := h1.right; rwa [dualBodyTop2Code_length, Nat.add_assoc] at hr
  exact ⟨h.left, h1.left, h2⟩

theorem fetch_dual_top2 {image : Image} {bodyBase a k : Nat} {s : State}
    (htop2 : SliceAt image (bodyBase + 30) dualBodyTop2Code)
    (hk : k < 45) (hpc : s.pc = pcAt a) (ha : a = bodyBase + 30 + k) :
    fetch image s = some (dualBodyTop2Code[k]'hk) :=
  fetch_of_slice htop2 hk (by rw [hpc, ha])

theorem fetch_dual_stepFin {image : Image} {bodyBase a k : Nat} {s : State}
    (hstep : SliceAt image (bodyBase + 75) dualBodyStepFinCode)
    (hk : k < 57) (hpc : s.pc = pcAt a) (ha : a = bodyBase + 75 + k) :
    fetch image s = some (dualBodyStepFinCode[k]'hk) :=
  fetch_of_slice hstep hk (by rw [hpc, ha])

theorem dualEuclidCode_encodable : dualEuclidCode.all isEncodable = true := by
  unfold dualEuclidCode
  simp only [List.all_append, euclidPrologueCode_encodable, dualEuclidBodyCode_encodable,
    euclidEpilogueCode_encodable, euclidLibCode_encodable, Bool.and_self]

theorem dual_slices {image : Image} {base : Nat}
    (h : SliceAt image base dualEuclidCode) :
    SliceAt image base euclidPrologueCode ∧
    SliceAt image (base + 48) dualEuclidBodyCode ∧
    SliceAt image (base + 180) euclidEpilogueCode ∧
    SliceAt image (base + 48 + DUAL_LIB_OFF) euclidLibCode := by
  have h1 : SliceAt image (base + 48) (dualEuclidBodyCode ++ (euclidEpilogueCode ++ euclidLibCode)) := by
    have hr := h.right; rwa [euclidPrologueCode_length] at hr
  have h2 : SliceAt image (base + 180) (euclidEpilogueCode ++ euclidLibCode) := by
    have hr := h1.right; rwa [dualEuclidBodyCode_length, Nat.add_assoc] at hr
  have h3 : SliceAt image (base + 48 + DUAL_LIB_OFF) euclidLibCode := by
    have hr := h2.right
    rwa [euclidEpilogueCode_length, show base + 180 + 15 = base + 48 + DUAL_LIB_OFF by unfold DUAL_LIB_OFF; omega] at hr
  exact ⟨h.left, h1.left, h2.left, h3⟩

theorem dbody_ret_lt {bodyBase off : Nat}
    (hlt : 0x1000 + 4 * (bodyBase + DUAL_LIB_OFF + 384) < 2 ^ 64)
    (hoff : off ≤ DUAL_LIB_OFF + 384) :
    0x1000 + 4 * (bodyBase + off) < 2 ^ 64 := by
  unfold DUAL_LIB_OFF at *; omega

theorem dbody_lt_of_code {base : Nat} (h : 0x1000 + 4 * (base + 579) < 2 ^ 64) :
    0x1000 + 4 * (base + 48 + DUAL_LIB_OFF + 384) < 2 ^ 64 := by
  unfold DUAL_LIB_OFF; omega

/-- Per-element top-2 scan cycle budget. -/
def dualTop2ScanCyc (c : EuclidCfg) : Nat :=
  32 + 2 * (4 + 11 * c.L_z)

/-- Per-iteration Sorting-GCD cycle budget (top-2 scan + `euclidIsZero` + div + copy + neg + addmul). -/
def dualGcdStepCyc (c : EuclidCfg) : Nat :=
  60 + (4 + 11 * c.L_z) + (c.k - 2) * dualTop2ScanCyc c + (4 + 7 * c.L_z) +
  (14 + 12 * c.L_z + 64 * c.L_z * (51 + 36 * c.L_z)) + (3 + 8 * c.L_z) +
  (4 + 11 * c.L_z) + euclidRowAddmulCyc c

/-- Sign-normalization per-row cycle budget. -/
def dualNormRowCyc (c : EuclidCfg) : Nat :=
  24 + (4 + 11 * c.L_z) + (7 + c.n * (11 + 11 * c.L_B))

/-- Total cycle upper bound for Sorting-GCD `dualEuclidCode` when `∀ t, |y t| < 2^Bu`. -/
def dualEuclidCyc (c : EuclidCfg) (Bu : Nat) : Nat :=
  140 + (3 + 8 * c.k * c.L_z) + c.k * dualNormRowCyc c +
  (c.k * Bu + 1) * dualGcdStepCyc c +
  (2 * (4 + 7 * c.L_z) + (3 + 10 * c.L_z) + (3 + 10 * c.rowWords))

-- =====================================================================
-- Section 2: Zero-Blowup Sorting-GCD Invariant (`DualAlgInv`) & Sign Normalization
-- =====================================================================

/-- Zero-blowup Sorting-GCD invariant state matching `EuclidMath.sortingGcd_pair_inv`. -/
structure DualAlgState {c : EuclidCfg} (hc : c.Valid) (B0 : IntMat c.n) (y0 : Fin c.k → ℤ)
    (C : ℕ) (st : State) (m : EuclidMem)
    (W : IntMat c.k) (u M : Fin c.k → ℕ) : Prop where
  hW    : |W.det| = 1
  hB    : readBasisMat st c m = embedBlock c.a c.k hc.hak W * B0
  hWy   : W *ᵥ y0 = fun r : Fin c.k => (u r : ℤ)
  hU    : readUBlock st c m = fun r : Fin c.k => (u r : ℤ)
  hu_le : ∀ r : Fin c.k, u r ≤ uMax y0
  hl1   : ∀ r : Fin c.k, ∑ t : Fin c.k, (W r t).natAbs ≤ M r
  hMC   : ∀ r : Fin c.k, M r ≤ C
  hpair : ∀ r t : Fin c.k, r ≠ t → M r * u t + M t * u r ≤ C

theorem DualAlgState.of_mem_eq {c : EuclidCfg} {hc : c.Valid} {B0 : IntMat c.n} {y0 : Fin c.k → ℤ}
    {C : ℕ} {s1 s2 : State} {m : EuclidMem} {W : IntMat c.k} {u M : Fin c.k → ℕ}
    (h : DualAlgState hc B0 y0 C s1 m W u M) (hm : s2.mem = s1.mem) :
    DualAlgState hc B0 y0 C s2 m W u M :=
  { hW := h.hW
    hB := (by ext i col; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm] : readBasisMat s2 c m = readBasisMat s1 c m).trans h.hB
    hWy := h.hWy
    hU := (by ext r; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm] : readUBlock s2 c m = readUBlock s1 c m).trans h.hU
    hu_le := h.hu_le, hl1 := h.hl1, hMC := h.hMC, hpair := h.hpair }

/-- Existential wrapper for `DualAlgState`. -/
def DualAlgInv {c : EuclidCfg} (hc : c.Valid) (B0 : IntMat c.n) (y0 : Fin c.k → ℤ)
    (C : ℕ) (st : State) (m : EuclidMem) : Prop :=
  ∃ (W : IntMat c.k) (u M : Fin c.k → ℕ), DualAlgState hc B0 y0 C st m W u M

/-- Invariant state during the sign-normalization pre-pass (`r = 0..k-1`, instrs 7..26). -/
private structure DualNormState {c : EuclidCfg} (hc : c.Valid) (B0 : IntMat c.n) (y0 : Fin c.k → ℤ)
    (s0 st : State) (m : EuclidMem) (bodyBase rem : Nat) (W : IntMat c.k) : Prop where
  hle   : rem ≤ c.k
  hpc   : st.pc = pcAt (bodyBase + 7)
  hf    : EuclidFrameOk s0 st c m
  rx23  : st.getReg .x23 = BitVec.ofNat 64 (c.k - rem)
  rx24  : st.getReg .x24 = BitVec.ofNat 64 (m.uElemPtr c (c.k - rem))
  rx25  : st.getReg .x25 = BitVec.ofNat 64 (m.bRowPtr c (c.k - rem))
  hW    : |W.det| = 1
  hB    : readBasisMat st c m = embedBlock c.a c.k hc.hak W * B0
  hWy   : W *ᵥ y0 = readUBlock st c m
  hdone : ∀ t : Fin c.k, t.val < c.k - rem → readUBlock st c m t = ((y0 t).natAbs : ℤ)
  hrest : ∀ t : Fin c.k, c.k - rem ≤ t.val → readUBlock st c m t = y0 t
  hl1   : ∀ r : Fin c.k, ∑ t : Fin c.k, (W r t).natAbs = 1

private def DualNormInv {c : EuclidCfg} (hc : c.Valid) (B0 : IntMat c.n) (y0 : Fin c.k → ℤ)
    (s0 st : State) (m : EuclidMem) (bodyBase rem : Nat) : Prop :=
  ∃ W : IntMat c.k, DualNormState hc B0 y0 s0 st m bodyBase rem W

private theorem dual_norm_step {regions : MemoryRegions} {image : Image}
    {bodyBase rem : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 st : State}
    {B0 : IntMat c.n} {y0 : Fin c.k → ℤ}
    (hbody : SliceAt image bodyBase dualEuclidBodyCode)
    (hlib : SliceAt image (bodyBase + DUAL_LIB_OFF) euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hlib_lt : 0x1000 + 4 * (bodyBase + DUAL_LIB_OFF + 384) < 2 ^ 64)
    (huy_fit : uMax y0 < 2 ^ (64 * c.L_z - 1))
    (hbm_fit : blockMax B0 c.a c.k hc.hak < 2 ^ (64 * c.L_B - 1))
    (hinv : DualNormInv hc B0 y0 s0 st m bodyBase (rem + 1)) :
    ∃ st' : State, GuardedRunsLe regions image st st' (dualNormRowCyc c) (dualNormRowCyc c) ∧
      MemExcept st st' (m.ModBody c) ∧ DualNormInv hc B0 y0 s0 st' m bodyBase rem := by
  obtain ⟨W0, hinv⟩ := hinv
  have hinit := (dualBody_parts hbody).1
  set r := c.k - (rem + 1)
  have hrk : r < c.k := by have := hinv.hle; omega
  set rf : Fin c.k := ⟨r, hrk⟩
  have hLz_pos := hc.hLz; have hLz_lt := hc.hLz_lt; have hLB_pos := hc.hLB; have hLB_lt := hc.hLB_lt; have hk_lt := hc.hk_lt
  have hlt_r : (st.getReg .x23).toNat < (st.getReg .x18).toNat := by
    rw [hinv.rx23, hinv.hf.rx18, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hrk
  obtain ⟨a1, ra1, ha1, hma1, hra1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hinit (k := 7) (by decide) hinv.hpc) hinv.hpc hlt_r
  obtain ⟨a2, ra2, ha2, hma2, hx5_2, hra2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hinit (k := 8) (by decide) ha1) ha1 (by decide)
  obtain ⟨a3, ra3, ha3, hma3, hx5_3, hra3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hinit (k := 9) (by decide) ha2) ha2 (by decide)
  obtain ⟨a4, ra4, ha4, hma4, hx5_4, hra4⟩ := step_add_ex (regions := regions) (fetch_of_slice hinit (k := 10) (by decide) ha3) ha3 (by decide)
  have haddr5 : a4.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (m.uElemPtr c r + 8 * (c.L_z - 1)) := by
    rw [sext12_zero, BitVec.add_zero, hx5_4, hra3 .x24 (by decide), hra2 .x24 (by decide), hra1 .x24, hinv.rx24,
        hx5_3, hx5_2, hra1 .x21, hinv.hf.rx21, bv64_sub_one hLz_pos (by omega), slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨a5, ra5, ha5, hma5, hx5_5, hra5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hinit (k := 11) (by decide) ha4) ha4 (hm.uElemBufOk hrk).toRead (by omega) haddr5 (by decide)
  have hma5_eq : a5.mem = st.mem := by rw [hma5, hma4, hma3, hma2, hma1]
  have hkeep5 : ∀ reg, reg ≠ .x5 → a5.getReg reg = st.getReg reg := fun reg h5 => by
    rw [hra5 reg h5, hra4 reg h5, hra3 reg h5, hra2 reg h5, hra1 reg]
  have hf5 : EuclidFrameOk s0 a5 c m := hinv.hf.preserve hc hm (fun reg hr => hkeep5 reg (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (MemExcept.of_mem_eq hma5_eq _)
  have htop5 : a5.getReg .x5 = rdW st (m.uElemPtr c r + 8 * (c.L_z - 1)) := by
    rw [hx5_5]; unfold rdW MachineState.getMem; rw [hma4, hma3, hma2, hma1]
  have hur_eq : readUBlock st c m rf = y0 rf := hinv.hrest rf le_rfl
  have hbranch : ∃ (u1 : State) (W1 : IntMat c.k),
      GuardedRunsLe regions image a5 u1 (10 + (4 + 11 * c.L_z) + (7 + c.n * (11 + 11 * c.L_B))) (10 + (4 + 11 * c.L_z) + (7 + c.n * (11 + 11 * c.L_B))) ∧
      u1.pc = pcAt (bodyBase + 21) ∧ EuclidFrameOk s0 u1 c m ∧
      (∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u1.getReg reg = st.getReg reg) ∧
      MemExcept st u1 (m.ModBody c) ∧ |W1.det| = 1 ∧
      readBasisMat u1 c m = embedBlock c.a c.k hc.hak W1 * B0 ∧ W1 *ᵥ y0 = readUBlock u1 c m ∧
      (∀ t : Fin c.k, t.val ≤ r → readUBlock u1 c m t = ((y0 t).natAbs : ℤ)) ∧
      (∀ t : Fin c.k, r < t.val → readUBlock u1 c m t = y0 t) ∧
      (∀ r' : Fin c.k, ∑ t : Fin c.k, (W1 r' t).natAbs = 1) := by
    by_cases hneg : y0 rf < 0
    · have hlt0 : (a5.getReg .x5).toInt < (a5.getReg .x0).toInt := by
        rw [htop5, getReg_x0, show (0#64).toInt = 0 from rfl]; exact (getS_lt_zero_iff_top_toInt hLz_pos).mp (by change readUBlock st c m rf < 0; rw [hur_eq]; exact hneg)
      obtain ⟨b1, rb1, hb1, hmb1, hrb1⟩ := step_bge_nt_ex (regions := regions) (fetch_of_slice hinit (k := 12) (by decide) ha5) ha5 hlt0
      obtain ⟨b2, rb2, hb2, hmb2, hx10_b2, hrb2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hinit (k := 13) (by decide) hb1) hb1 (by decide)
      obtain ⟨b3, rb3, hb3, hmb3, hx11_b3, hrb3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hinit (k := 14) (by decide) hb2) hb2 (by decide)
      obtain ⟨b4, rb4, hb4, hmb4, hx12_b4, hrb4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hinit (k := 15) (by decide) hb3) hb3 (by decide)
      obtain ⟨b5, rb5, hb5, hmb5, hx1_b5, hrb5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hinit (k := 16) (by decide) hb4) hb4 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
      have hmb5_eq : b5.mem = st.mem := by rw [hmb5, hmb4, hmb3, hmb2, hmb1, hma5_eq]
      obtain ⟨b6, rb6, hb6, hnt_b6, hm_b6, hneg_b6⟩ :=
        biNeg_spec (ret := bodyBase + 17) (euclidLib_biNeg hlib) (hm.uElemBufOk hrk) (hm.uElemBufOk hrk).toRead (Or.inl rfl) (by omega) (dbody_ret_lt hlib_lt (by decide))
          (by rw [hb5, ← Nat.add_assoc]) (by rw [hx1_b5, show bodyBase + 7 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = bodyBase + 17 by omega])
          (by rw [hrb5 .x10 (by decide), hrb4 .x10 (by decide), hrb3 .x10 (by decide), hx10_b2, hrb1 .x24, hkeep5 .x24 (by decide), hinv.rx24])
          (by rw [hrb5 .x11 (by decide), hrb4 .x11 (by decide), hx11_b3, hrb2 .x24 (by decide), hrb1 .x24, hkeep5 .x24 (by decide), hinv.rx24])
          (by rw [hrb5 .x12 (by decide), hx12_b4, hrb3 .x21 (by decide), hrb2 .x21 (by decide), hrb1 .x21, hf5.rx21])
      have hcs_b6 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → b6.getReg reg = st.getReg reg := fun reg hcs h1 => by
        have hne : IsNotTemp reg ∧ reg ≠ .x5 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hnt_b6 reg hne.1, hrb5 reg h1, hrb4 reg hne.2.2.2.2, hrb3 reg hne.2.2.2.1, hrb2 reg hne.2.2.1, hrb1 reg, hkeep5 reg hne.2.1]
      have hm_st_b6 : MemExcept st b6 (m.ModBody c) := (MemExcept.of_mem_eq hmb5_eq _).trans (MemExcept.of_memOnlyIn hm_b6 fun _ h1 h2 => by
        right; left; unfold EuclidMem.uElemPtr at h1 h2
        have : (r + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega)
        have : 8 * r * c.L_z + 8 * c.L_z = 8 * ((r + 1) * c.L_z) := by ring
        have : 8 * c.k * c.L_z = 8 * (c.k * c.L_z) := by ring
        exact ⟨by omega, by omega⟩)
      have hf_b6 : EuclidFrameOk s0 b6 c m := hinv.hf.preserve hc hm (fun reg hr => hcs_b6 reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hm_st_b6
      obtain ⟨c1, rc1, hc1, hmc1, hx10_c1, hrc1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hinit (k := 17) (by decide) hb6) hb6 (by decide)
      obtain ⟨c2, rc2, hc2, hmc2, hx11_c2, hrc2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hinit (k := 18) (by decide) hc1) hc1 (by decide)
      obtain ⟨c3, rc3, hc3, hmc3, hx12_c3, hrc3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hinit (k := 19) (by decide) hc2) hc2 (by decide)
      obtain ⟨c4, rc4, hc4, hmc4, hx1_c4, hrc4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hinit (k := 20) (by decide) hc3) hc3 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
      have hmc4_eq : c4.mem = b6.mem := by rw [hmc4, hmc3, hmc2, hmc1]
      have hB_c4 : readBasisMat c4 c m = readBasisMat st c m := by
        have h1 : readBasisMat c4 c m = readBasisMat b6 c m := by ext i col; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmc4_eq]
        rw [h1]; refine readBasisMat_eq_of_not_B hm ((MemExcept.of_mem_eq hmb5_eq _).trans (dualMemExcept_range hm_b6)) fun a ⟨ha1, ha2⟩ ⟨u1, u2⟩ => ?_
        have h1' : (r + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega)
        have h2' : 8 * r * c.L_z + 8 * c.L_z = 8 * ((r + 1) * c.L_z) := by ring
        have hdisj := hm.hdisj_bu; unfold EuclidMem.uElemPtr at u1 u2; rcases hdisj with h | h <;> omega
      obtain ⟨u1, ru1, hu1, hcs_u1, hm_u1, hneg_u1⟩ :=
        euclidRowNeg_spec (ret := bodyBase + 21) hlib (hm.bRowBufOk hc hrk) hLB_pos (by omega) (by have := hc.hrow_lt; omega)
          (fun col hcol => by
            rw [bRowPtr_eq_entry]; change (readBasisMat c4 c m ⟨c.a + r, by have := hc.hak; omega⟩ ⟨col, hcol⟩).natAbs < _
            rw [hB_c4, hinv.hB]
            have hrw := rowMax_le_of_l1_bound hc.hak B0 W0 rf (le_of_eq (hinv.hl1 rf))
            rw [one_mul] at hrw; exact lt_of_le_of_lt ((natAbs_le_rowMax _ _ _).trans hrw) hbm_fit)
          hlib_lt (dbody_ret_lt hlib_lt (by decide)) (by rw [hc4, ← Nat.add_assoc]) (by rw [hx1_c4, show bodyBase + 17 + 1 + 1 + 1 + 1 = bodyBase + 21 by omega])
          (by rw [hrc4 .x10 (by decide), hrc3 .x10 (by decide), hrc2 .x10 (by decide), hx10_c1, hcs_b6 .x25 (by decide) (by decide), hinv.rx25])
          (by rw [hrc4 .x11 (by decide), hrc3 .x11 (by decide), hx11_c2, hrc1 .x19 (by decide), hf_b6.rx19])
          (by rw [hrc4 .x12 (by decide), hx12_c3, hrc2 .x20 (by decide), hrc1 .x20 (by decide), hf_b6.rx20])
      have hm_b6_u1 : MemExcept b6 u1 (m.ModBody c) := (MemExcept.of_mem_eq hmc4_eq _).trans (MemExcept.of_memOnlyIn hm_u1 fun _ h1 h2 => by
        left; have hb := bRowPtr_bounds hc (m := m) hrk; have hrb : 8 * (c.n * c.L_B) = c.rowBytes := by unfold EuclidCfg.rowBytes; ring
        exact ⟨by unfold EuclidMem.bRowPtr at h1; omega, by omega⟩)
      have hcs_u1_st : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u1.getReg reg = st.getReg reg := fun reg hcs h1 => by
        have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hcs_u1 reg hcs, hrc4 reg h1, hrc3 reg hne.2.2, hrc2 reg hne.2.1, hrc1 reg hne.1, hcs_b6 reg hcs h1]
      have hU_b6 : readUBlock b6 c m = elemNegRow rf *ᵥ readUBlock st c m := by
        have hgs5 : getS b5 (m.uElemPtr c r) c.L_z = y0 rf := (getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmb5_eq]).trans hur_eq
        have hval : getS b6 (m.uElemPtr c r) c.L_z = -(y0 rf) := by
          rw [← hgs5]; exact getS_neg_of_biNeg hLz_pos hneg_b6 (by rw [hgs5]; exact lt_of_le_of_lt (natAbs_le_uMax y0 rf) huy_fit)
        have hupd := readUBlock_update hm rf (-(y0 rf)) hm_b6 hval
        have hb5_u : readUBlock b5 c m = readUBlock st c m := by ext t; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmb5_eq]
        rw [hupd, hb5_u]; ext t; rw [elemNegRow_mulVec]
        by_cases ht : t = rf
        · subst ht; rw [Function.update_self, ite_eq_left rfl, hur_eq]
        · rw [Function.update_of_ne ht, ite_eq_right ht]
      have hU_u1 : readUBlock u1 c m = elemNegRow rf *ᵥ readUBlock st c m := by
        rw [← hU_b6]; refine readUBlock_eq_of_not_U hm ((MemExcept.of_mem_eq hmc4_eq _).trans (dualMemExcept_range hm_u1)) fun a ⟨ha1, ha2⟩ ⟨b1, b2⟩ => ?_
        have hb := bRowPtr_bounds hc (m := m) hrk; have hrb : 8 * (c.n * c.L_B) = c.rowBytes := by unfold EuclidCfg.rowBytes; ring
        have hdisj := hm.hdisj_bu; rcases hdisj with h | h <;> omega
      have hB_u1 : readBasisMat u1 c m = embedBlock c.a c.k hc.hak (elemNegRow rf * W0) * B0 := by
        rw [embedBlock_mul, Matrix.mul_assoc, ← hinv.hB, ← hB_c4]; exact readBasisMat_elemNegRow hc hm rf hm_u1 hneg_u1
      have hrun := (((GuardedRunsLe.of_exact ((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5)).thenDo rb6).thenDo
        (GuardedRunsLe.of_exact (((rc1.thenDo rc2).thenDo rc3).thenDo rc4))).thenDo ru1
      refine ⟨u1, elemNegRow rf * W0, hrun.mono (by omega) (by omega), hu1,
        hinv.hf.preserve hc hm (fun reg hr => hcs_u1_st reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (hm_st_b6.trans hm_b6_u1),
        hcs_u1_st, hm_st_b6.trans hm_b6_u1, by rw [Matrix.det_mul, abs_mul, elemNegRow_abs_det, hinv.hW, one_mul],
        hB_u1, by rw [← Matrix.mulVec_mulVec, hinv.hWy, hU_u1], fun t ht => ?_, fun t ht => ?_, fun r' => ?_⟩
      · rw [hU_u1, elemNegRow_mulVec]
        by_cases htr : t = rf
        · subst htr; rw [ite_eq_left rfl, hur_eq]; omega
        · rw [ite_eq_right htr]; exact hinv.hdone t (by have : t.val ≠ r := fun h => htr (Fin.ext h); omega)
      · have htr : t ≠ rf := fun h => by subst h; dsimp only [rf] at ht; omega
        rw [hU_u1, elemNegRow_mulVec, ite_eq_right htr]; exact hinv.hrest t (by omega)
      · have hrow : ∀ t : Fin c.k, (elemNegRow rf * W0) r' t = if r' = rf then -(W0 rf t) else W0 r' t := fun t =>
          elemNegRow_mulVec rf (fun s => W0 s t) r'
        calc ∑ t : Fin c.k, ((elemNegRow rf * W0) r' t).natAbs
            = ∑ t : Fin c.k, (W0 r' t).natAbs := Finset.sum_congr rfl fun t _ => by
                rw [hrow t]
                by_cases hr' : r' = rf
                · subst hr'; rw [ite_eq_left rfl, Int.natAbs_neg]
                · rw [ite_eq_right hr']
          _ = 1 := hinv.hl1 r'
    · have hge0 : (a5.getReg .x0).toInt ≤ (a5.getReg .x5).toInt := by
        rw [htop5, getReg_x0, show (0#64).toInt = 0 from rfl]
        have htop_ge : ¬ (rdW st (m.uElemPtr c r + 8 * (c.L_z - 1))).toInt < 0 :=
          (getS_lt_zero_iff_top_toInt hLz_pos).not.mp (by change ¬ readUBlock st c m rf < 0; rw [hur_eq]; exact hneg)
        omega
      obtain ⟨u1, rb1, hu1, hmb1, hrb1⟩ := step_bge_taken_ex (regions := regions) (fetch_of_slice hinit (k := 12) (by decide) ha5) ha5 hge0 (pcAt_br bodyBase (by omega) (by decide) (by decide))
      have hmu1 : u1.mem = st.mem := hmb1.trans hma5_eq
      have hBu1 : readBasisMat u1 c m = readBasisMat st c m := by ext i col; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmu1]
      have hUu1 : readUBlock u1 c m = readUBlock st c m := by ext t; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmu1]
      refine ⟨u1, W0, (GuardedRunsLe.of_exact rb1).mono (by omega) (by omega), hu1,
        hf5.preserve hc hm (fun reg _ => hrb1 reg) (MemExcept.of_mem_eq hmb1 _),
        fun reg hcs _ => (hrb1 reg).trans (hkeep5 reg (by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)),
        MemExcept.of_mem_eq hmu1 _, hinv.hW, hBu1.trans hinv.hB, by rw [hUu1]; exact hinv.hWy, fun t ht => ?_, fun t ht => ?_, hinv.hl1⟩
      · rw [hUu1]; by_cases htr : t = rf
        · subst htr; rw [hur_eq]; omega
        · exact hinv.hdone t (by have : t.val ≠ r := fun h => htr (Fin.ext h); omega)
      · rw [hUu1]; exact hinv.hrest t (by omega)
  obtain ⟨u1, W1, ru1, hu1, hf_u1, hcs_u1, hm_u1, hW1, hB1, hWy1, hdone1, hrest1, hl1_1⟩ := hbranch
  -- Advance pointers (instrs 21..26)
  obtain ⟨e1, re1, he1, hme1, hx5_e1, hre1⟩ := step_slli_ex (regions := regions) (fetch_of_slice hinit (k := 21) (by decide) hu1) hu1 (by decide)
  obtain ⟨e2, re2, he2, hme2, hx24_e2, hre2⟩ := step_add_ex (regions := regions) (fetch_of_slice hinit (k := 22) (by decide) he1) he1 (by decide)
  obtain ⟨e3, re3, he3, hme3, hx5_e3, hre3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hinit (k := 23) (by decide) he2) he2 hm.hscratch.toRead (i := 15) (by unfold EuclidCfg.scratchWords; omega) (by rw [hre2 .x8 (by decide), hre1 .x8 (by decide), hf_u1.rx8]; exact bv64_slot_addr m.scratch_ptr 15 (by decide)) (by decide)
  obtain ⟨e4, re4, he4, hme4, hx25_e4, hre4⟩ := step_add_ex (regions := regions) (fetch_of_slice hinit (k := 24) (by decide) he3) he3 (by decide)
  obtain ⟨e5, re5, he5, hme5, hx23_e5, hre5⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hinit (k := 25) (by decide) he4) he4 (by decide)
    (by rw [hre4 .x23 (by decide), hre3 .x23 (by decide), hre2 .x23 (by decide), hre1 .x23 (by decide), hcs_u1 .x23 (by decide) (by decide), hinv.rx23]) (by decide)
  obtain ⟨sf, re6, hpf, hmf, hrf⟩ := step_j_ex (regions := regions) (fetch_of_slice hinit (k := 26) (by decide) he5) he5 (pcAt_jl bodyBase (by omega) (by decide) (by decide))
  have hmf_u1 : sf.mem = u1.mem := by rw [hmf, hme5, hme4, hme3, hme2, hme1]
  have hr_next : c.k - rem = r + 1 := by have := hinv.hle; omega
  have hrun := ((GuardedRunsLe.of_exact ((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5)).thenDo ru1).thenDo
    (GuardedRunsLe.of_exact (((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6))
  refine ⟨sf, hrun.mono (by unfold dualNormRowCyc; omega) (by unfold dualNormRowCyc; omega), hm_u1.trans (MemExcept.of_mem_eq hmf_u1 _),
    W1, by have := hinv.hle; omega, hpf,
    hf_u1.preserve hc hm (fun reg hr => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x23 ∧ reg ≠ .x24 ∧ reg ≠ .x25 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hrf reg, hre5 reg hne.2.1, hre4 reg hne.2.2.2, hre3 reg hne.1, hre2 reg hne.2.2.1, hre1 reg hne.1]) (MemExcept.of_mem_eq hmf_u1 _),
    by rw [hrf .x23, hx23_e5, hr_next],
    by rw [hrf .x24, hre5 .x24 (by decide), hre4 .x24 (by decide), hre3 .x24 (by decide), hx24_e2,
           hre1 .x24 (by decide), hcs_u1 .x24 (by decide) (by decide), hinv.rx24, hx5_e1, hf_u1.rx21, slli3_eq_mul8 (by omega), bv64_add]
       unfold EuclidMem.uElemPtr; congr 1; rw [hr_next]; ring,
    by rw [hrf .x25, hre5 .x25 (by decide), hx25_e4, hre3 .x25 (by decide), hre2 .x25 (by decide), hre1 .x25 (by decide),
           hcs_u1 .x25 (by decide) (by decide), hinv.rx25, hx5_e3, show rdW e2 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hme2, hme1],
           hf_u1.h_rowB, bv64_add]
       unfold EuclidMem.bRowPtr; congr 1; rw [hr_next]; ring,
    hW1, (by ext i col; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf_u1] : readBasisMat sf c m = readBasisMat u1 c m).trans hB1,
    hWy1.trans (by ext t; exact (getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf_u1]).symm),
    fun t ht => (getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf_u1]).trans (hdone1 t (by omega)),
    fun t ht => (getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf_u1]).trans (hrest1 t (by omega)), hl1_1⟩

/-- Full sign-normalization pre-pass (instrs 4..26 -> 27): establishes `DualAlgInv` with `C = max (2 * uMax y0) 1`. -/
theorem dual_sign_norm_loop {regions : MemoryRegions} {image : Image}
    {bodyBase : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 st : State}
    {B0 : IntMat c.n} {y0 : Fin c.k → ℤ}
    (hbody : SliceAt image bodyBase dualEuclidBodyCode)
    (hlib : SliceAt image (bodyBase + DUAL_LIB_OFF) euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hlib_lt : 0x1000 + 4 * (bodyBase + DUAL_LIB_OFF + 384) < 2 ^ 64)
    (huy_fit : uMax y0 < 2 ^ (64 * c.L_z - 1))
    (hbm_fit : blockMax B0 c.a c.k hc.hak < 2 ^ (64 * c.L_B - 1))
    (hpc : st.pc = pcAt (bodyBase + 4)) (hf : EuclidFrameOk s0 st c m)
    (hB0 : readBasisMat st c m = B0) (hU0 : readUBlock st c m = y0) :
    ∃ sf : State, GuardedRunsLe regions image st sf (5 + c.k * dualNormRowCyc c) (5 + c.k * dualNormRowCyc c) ∧
      sf.pc = pcAt (bodyBase + 27) ∧ EuclidFrameOk s0 sf c m ∧ MemExcept st sf (m.ModBody c) ∧
      DualAlgInv hc B0 y0 (max (2 * uMax y0) 1) sf m := by
  have hinit := (dualBody_parts hbody).1
  obtain ⟨a1, ra1, ha1, hma1, hx23_1, hra1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hinit (k := 4) (by decide) hpc) hpc (by decide)
  obtain ⟨a2, ra2, ha2, hma2, hx24_2, hra2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hinit (k := 5) (by decide) ha1) ha1 (by decide)
  obtain ⟨a3, ra3, ha3, hma3, hx25_3, hra3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hinit (k := 6) (by decide) ha2) ha2 hm.hscratch.toRead (i := 14) (by unfold EuclidCfg.scratchWords; omega) (by rw [hra2 .x8 (by decide), hra1 .x8 (by decide), hf.rx8]; exact bv64_slot_addr m.scratch_ptr 14 (by decide)) (by decide)
  have hma3_eq : a3.mem = st.mem := by rw [hma3, hma2, hma1]
  have hf3 : EuclidFrameOk s0 a3 c m := hf.preserve hc hm (fun reg hr => by
    have hne : reg ≠ .x23 ∧ reg ≠ .x24 ∧ reg ≠ .x25 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hra3 reg hne.2.2, hra2 reg hne.2.1, hra1 reg hne.1]) (MemExcept.of_mem_eq hma3_eq _)
  have h0 : DualNormInv hc B0 y0 s0 a3 m bodyBase c.k :=
    ⟨1, le_rfl, ha3, hf3,
     by rw [hra3 .x23 (by decide), hra2 .x23 (by decide), hx23_1, sext12_zero, Nat.sub_self],
     by rw [hra3 .x24 (by decide), hx24_2, hra1 .x9 (by decide), hf.rx9, Nat.sub_self]; unfold EuclidMem.uElemPtr; simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero],
     by rw [hx25_3, show rdW a2 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hma2, hma1], hf.h_bBlock, Nat.sub_self]; unfold EuclidMem.bRowPtr; rw [Nat.zero_mul, Nat.add_zero],
     by rw [Matrix.det_one]; norm_num,
     (by ext i col; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hma3_eq] : readBasisMat a3 c m = readBasisMat st c m).trans (by rw [hB0, embedBlock_one, Matrix.one_mul]),
     by rw [Matrix.one_mulVec]; ext t; exact ((getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hma3_eq]).trans (congrFun hU0 t)).symm,
     fun _ h => by omega, fun t _ => (getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hma3_eq]).trans (congrFun hU0 t),
     fun r => by
       rw [Finset.sum_eq_single r]
       · simp only [Matrix.one_apply_eq]; decide
       · intro t _ ht; simp only [Matrix.one_apply_ne (Ne.symm ht), Int.natAbs_zero]
       · intro h; exact absurd (Finset.mem_univ r) h⟩
  obtain ⟨u1, rloop, hm_loop, W1, hinv1⟩ :=
    GuardedRunsLe.loop_down (Inv := fun rem st' => DualNormInv hc B0 y0 s0 st' m bodyBase rem)
      (R := fun a b => MemExcept a b (m.ModBody c)) (fun s => MemExcept.refl s _) (fun _ _ _ => MemExcept.trans)
      (fun rem _ hi => dual_norm_step (rem := rem) hbody hlib hc hm hlib_lt huy_fit hbm_fit hi) c.k a3 h0
  have hge : (u1.getReg .x18).toNat ≤ (u1.getReg .x23).toNat := by
    rw [hinv1.rx23, hinv1.hf.rx18, Nat.sub_zero]
  obtain ⟨sf, rf, hpf, hmf, hrf⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hinit (k := 7) (by decide) hinv1.hpc) hinv1.hpc hge (pcAt_br bodyBase (by omega) (by decide) (by decide))
  have hrun := ((GuardedRunsLe.of_exact ((ra1.thenDo ra2).thenDo ra3)).thenDo rloop).thenDo (GuardedRunsLe.of_exact rf)
  refine ⟨sf, hrun.mono (by omega) (by omega), hpf, hinv1.hf.preserve hc hm (fun reg _ => hrf reg) (MemExcept.of_mem_eq hmf _),
    ((MemExcept.of_mem_eq hma3_eq _).trans hm_loop).trans (MemExcept.of_mem_eq hmf _), ?_⟩
  have hBf : readBasisMat sf c m = readBasisMat u1 c m := by ext i col; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf]
  have hUf : readUBlock sf c m = fun r : Fin c.k => ((y0 r).natAbs : ℤ) := by
    ext r; exact (getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf]).trans (hinv1.hdone r (by omega))
  exact ⟨W1, fun r => (y0 r).natAbs, fun _ => 1, hinv1.hW, hBf.trans hinv1.hB,
    hinv1.hWy.trans (by ext r; exact hinv1.hdone r (by omega)), hUf,
    fun r => natAbs_le_uMax y0 r, fun r => le_of_eq (hinv1.hl1 r), fun _ => le_max_right _ _,
    fun r t _ => by have h1 := natAbs_le_uMax y0 r; have h2 := natAbs_le_uMax y0 t; omega⟩

-- =====================================================================
-- Section 3: Top-2 Finder (`dual_top2_init`, `dual_top2_scan_step`, `dual_top2_find`, instrs 30..74)
-- =====================================================================

/-- Top-2 register state: `x24 = i`, `x25 = j`, `x26 = u[i]`, `x27 = u[j]` with `i ≠ j`, `u j ≤ u i`. -/
structure DualTop2Regs (st : State) (c : EuclidCfg) (m : EuclidMem) (u : Fin c.k → ℕ)
    (i j : Fin c.k) (lim : Nat) : Prop where
  rx24  : st.getReg .x24 = BitVec.ofNat 64 i.val
  rx25  : st.getReg .x25 = BitVec.ofNat 64 j.val
  rx26  : st.getReg .x26 = BitVec.ofNat 64 (m.uElemPtr c i.val)
  rx27  : st.getReg .x27 = BitVec.ofNat 64 (m.uElemPtr c j.val)
  hne   : i ≠ j
  hle   : u j ≤ u i
  hi_lt : i.val < lim
  htop2 : ∀ t : Fin c.k, t.val < lim → t ≠ i → t ≠ j → u t ≤ u j

private theorem dual_top2_init {regions : MemoryRegions} {image : Image}
    {bodyBase : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 st : State} {u : Fin c.k → ℕ}
    (hbody : SliceAt image bodyBase dualEuclidBodyCode)
    (hlib : SliceAt image (bodyBase + DUAL_LIB_OFF) euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hk2 : 2 ≤ c.k)
    (hlib_lt : 0x1000 + 4 * (bodyBase + DUAL_LIB_OFF + 384) < 2 ^ 64)
    (hpc : st.pc = pcAt (bodyBase + 30)) (hf : EuclidFrameOk s0 st c m)
    (hU : ∀ r : Fin c.k, getU st (m.uElemPtr c r.val) c.L_z = u r) :
    ∃ (sf : State) (i j : Fin c.k),
      GuardedRunsLe regions image st sf (13 + (4 + 11 * c.L_z)) (13 + (4 + 11 * c.L_z)) ∧
      sf.pc = pcAt (bodyBase + 46) ∧ sf.mem = st.mem ∧ EuclidFrameOk s0 sf c m ∧
      DualTop2Regs sf c m u i j 2 := by
  have htop2 := (dualBody_parts hbody).2.1
  have hLz_lt := hc.hLz_lt
  have hu0 : m.u_ptr = m.uElemPtr c 0 := by unfold EuclidMem.uElemPtr; simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
  have hu1 : m.u_ptr + 8 * c.L_z = m.uElemPtr c 1 := by unfold EuclidMem.uElemPtr; ring
  obtain ⟨a1, ra1, ha1, hma1, hx10_1, hra1⟩ := step_mv_ex (regions := regions) (fetch_dual_top2 htop2 (k := 0) (by decide) hpc (by ring)) hpc (by decide)
  obtain ⟨a2, ra2, ha2, hma2, hx5_2, hra2⟩ := step_slli_ex (regions := regions) (fetch_dual_top2 htop2 (k := 1) (by decide) ha1 (by ring)) ha1 (by decide)
  obtain ⟨a3, ra3, ha3, hma3, hx11_3, hra3⟩ := step_add_ex (regions := regions) (fetch_dual_top2 htop2 (k := 2) (by decide) ha2 (by ring)) ha2 (by decide)
  obtain ⟨a4, ra4, ha4, hma4, hx12_4, hra4⟩ := step_mv_ex (regions := regions) (fetch_dual_top2 htop2 (k := 3) (by decide) ha3 (by ring)) ha3 (by decide)
  obtain ⟨a5, ra5, ha5, hma5, hx1_5, hra5⟩ := step_jal_ex (regions := regions) (fetch_dual_top2 htop2 (k := 4) (by decide) ha4 (by ring)) ha4 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
  have hma5_eq : a5.mem = st.mem := by rw [hma5, hma4, hma3, hma2, hma1]
  obtain ⟨a6, ra6, ha6, hma6, hcs6, hx10_6⟩ :=
    biCmpU_spec (ret := bodyBase + 35) (euclidLib_biCmpU hlib) (hm.uElemBufOk (r := 0) (by omega)).toRead (hm.uElemBufOk (r := 1) (by omega)).toRead (by omega) (dbody_ret_lt hlib_lt (by decide))
      (by rw [ha5, ← Nat.add_assoc]) (by rw [hx1_5, show bodyBase + 30 + 1 + 1 + 1 + 1 + 1 = bodyBase + 35 by omega])
      (by rw [hra5 .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_1, hf.rx9, hu0])
      (by rw [hra5 .x11 (by decide), hra4 .x11 (by decide), hx11_3, hra2 .x9 (by decide), hra1 .x9 (by decide), hf.rx9, hx5_2, hra1 .x21 (by decide), hf.rx21, slli3_eq_mul8 (by omega), bv64_add, hu1])
      (by rw [hra5 .x12 (by decide), hx12_4, hra3 .x21 (by decide), hra2 .x21 (by decide), hra1 .x21 (by decide), hf.rx21])
  have hma6_eq : a6.mem = st.mem := hma6.trans hma5_eq
  have hf6 : EuclidFrameOk s0 a6 c m := hf.preserve hc hm (fun reg hr => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x5 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hcs6 reg (isCalleeSaved_of_persist hr), hra5 reg hne.1, hra4 reg hne.2.2.2.2, hra3 reg hne.2.2.2.1, hra2 reg hne.2.1, hra1 reg hne.2.2.1]) (MemExcept.of_mem_eq hma6_eq _)
  obtain ⟨a7, ra7, ha7, hma7, hx5_7, hra7⟩ := step_slli_ex (regions := regions) (fetch_dual_top2 htop2 (k := 5) (by decide) ha6 (by ring)) ha6 (by decide)
  have h5_val : a7.getReg .x5 = BitVec.ofNat 64 (8 * c.L_z) := by rw [hx5_7, hf6.rx21, slli3_eq_mul8 (by omega)]
  have hcmp7 : a7.getReg .x10 = cmpValU (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) := by
    rw [hra7 .x10 (by decide), hx10_6, (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hma5_eq]).trans (hU ⟨0, by omega⟩),
        (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hma5_eq]).trans (hU ⟨1, by omega⟩)]
  have hpre := ((GuardedRunsLe.of_exact ((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5)).thenDo ra6).thenDo (GuardedRunsLe.of_exact ra7)
  by_cases hlt : u ⟨0, by omega⟩ < u ⟨1, by omega⟩
  · obtain ⟨b1, rb1, hb1, hmb1, hrb1⟩ := step_blt_taken_ex (regions := regions) (fetch_dual_top2 htop2 (k := 6) (by decide) ha7 (by ring)) ha7 (by rw [hcmp7, cmpValU, ite_eq_left hlt, getReg_x0]; decide) (pcAt_br bodyBase (by omega) (by decide) (by decide))
    obtain ⟨b2, rb2, hb2, hmb2, hx24_2, hrb2⟩ := step_li12_ex (regions := regions) (fetch_dual_top2 htop2 (k := 12) (by decide) hb1 (by ring)) hb1 (by decide)
    obtain ⟨b3, rb3, hb3, hmb3, hx25_3, hrb3⟩ := step_li12_ex (regions := regions) (fetch_dual_top2 htop2 (k := 13) (by decide) hb2 (by ring)) hb2 (by decide)
    obtain ⟨b4, rb4, hb4, hmb4, hx26_4, hrb4⟩ := step_add_ex (regions := regions) (fetch_dual_top2 htop2 (k := 14) (by decide) hb3 (by ring)) hb3 (by decide)
    obtain ⟨sf, rb5, hpf, hmf, hx27_5, hrf⟩ := step_mv_ex (regions := regions) (fetch_dual_top2 htop2 (k := 15) (by decide) hb4 (by ring)) hb4 (by decide)
    have hmf_st : sf.mem = st.mem := by rw [hmf, hmb4, hmb3, hmb2, hmb1, hma7, hma6_eq]
    refine ⟨sf, ⟨1, by omega⟩, ⟨0, by omega⟩, (hpre.thenDo (GuardedRunsLe.of_exact ((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5))).mono (by omega) (by omega),
      hpf, hmf_st,
      hf6.preserve hc hm (fun reg hr => by
        have hne : reg ≠ .x5 ∧ reg ≠ .x24 ∧ reg ≠ .x25 ∧ reg ≠ .x26 ∧ reg ≠ .x27 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hrf reg hne.2.2.2.2, hrb4 reg hne.2.2.2.1, hrb3 reg hne.2.2.1, hrb2 reg hne.2.1, hrb1 reg, hra7 reg hne.1]) (MemExcept.of_mem_eq (by rw [hmf, hmb4, hmb3, hmb2, hmb1, hma7]) _),
      ⟨by rw [hrf .x24 (by decide), hrb4 .x24 (by decide), hrb3 .x24 (by decide), hx24_2, sext12_one],
       by rw [hrf .x25 (by decide), hrb4 .x25 (by decide), hx25_3, sext12_zero],
       by rw [hrf .x26 (by decide), hx26_4, hrb3 .x9 (by decide), hrb2 .x9 (by decide), hrb1 .x9, hra7 .x9 (by decide), hf6.rx9,
              hrb3 .x5 (by decide), hrb2 .x5 (by decide), hrb1 .x5, h5_val, bv64_add, hu1],
       by rw [hx27_5, hrb4 .x9 (by decide), hrb3 .x9 (by decide), hrb2 .x9 (by decide), hrb1 .x9, hra7 .x9 (by decide), hf6.rx9, hu0],
       by intro h; have := congrArg Fin.val h; dsimp only at this; omega, le_of_lt hlt, by dsimp only; omega,
       fun t ht h1 h2 => by
         exfalso; by_cases ht0 : t.val = 0
         · exact h2 (Fin.ext ht0)
         · exact h1 (Fin.ext (by dsimp only; omega))⟩⟩
  · obtain ⟨b1, rb1, hb1, hmb1, hrb1⟩ := step_blt_nt_ex (regions := regions) (fetch_dual_top2 htop2 (k := 6) (by decide) ha7 (by ring)) ha7
      (by rw [hcmp7, cmpValU, ite_eq_right hlt, getReg_x0]; by_cases heq : u ⟨0, by omega⟩ = u ⟨1, by omega⟩ <;> simp only [heq, ↓reduceIte] <;> decide)
    obtain ⟨b2, rb2, hb2, hmb2, hx24_2, hrb2⟩ := step_li12_ex (regions := regions) (fetch_dual_top2 htop2 (k := 7) (by decide) hb1 (by ring)) hb1 (by decide)
    obtain ⟨b3, rb3, hb3, hmb3, hx25_3, hrb3⟩ := step_li12_ex (regions := regions) (fetch_dual_top2 htop2 (k := 8) (by decide) hb2 (by ring)) hb2 (by decide)
    obtain ⟨b4, rb4, hb4, hmb4, hx26_4, hrb4⟩ := step_mv_ex (regions := regions) (fetch_dual_top2 htop2 (k := 9) (by decide) hb3 (by ring)) hb3 (by decide)
    obtain ⟨b5, rb5, hb5, hmb5, hx27_5, hrb5⟩ := step_add_ex (regions := regions) (fetch_dual_top2 htop2 (k := 10) (by decide) hb4 (by ring)) hb4 (by decide)
    obtain ⟨sf, rb6, hpf, hmf, hrf⟩ := step_j_ex (regions := regions) (fetch_dual_top2 htop2 (k := 11) (by decide) hb5 (by ring)) hb5 (pcAt_jl bodyBase (by omega) (by decide) (by decide))
    have hmf_st : sf.mem = st.mem := by rw [hmf, hmb5, hmb4, hmb3, hmb2, hmb1, hma7, hma6_eq]
    refine ⟨sf, ⟨0, by omega⟩, ⟨1, by omega⟩, (hpre.thenDo (GuardedRunsLe.of_exact (((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6))).mono (by omega) (by omega),
      hpf, hmf_st,
      hf6.preserve hc hm (fun reg hr => by
        have hne : reg ≠ .x5 ∧ reg ≠ .x24 ∧ reg ≠ .x25 ∧ reg ≠ .x26 ∧ reg ≠ .x27 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hrf reg, hrb5 reg hne.2.2.2.2, hrb4 reg hne.2.2.2.1, hrb3 reg hne.2.2.1, hrb2 reg hne.2.1, hrb1 reg, hra7 reg hne.1]) (MemExcept.of_mem_eq (by rw [hmf, hmb5, hmb4, hmb3, hmb2, hmb1, hma7]) _),
      ⟨by rw [hrf .x24, hrb5 .x24 (by decide), hrb4 .x24 (by decide), hrb3 .x24 (by decide), hx24_2, sext12_zero],
       by rw [hrf .x25, hrb5 .x25 (by decide), hrb4 .x25 (by decide), hx25_3, sext12_one],
       by rw [hrf .x26, hrb5 .x26 (by decide), hx26_4, hrb3 .x9 (by decide), hrb2 .x9 (by decide), hrb1 .x9, hra7 .x9 (by decide), hf6.rx9, hu0],
       by rw [hrf .x27, hx27_5, hrb4 .x9 (by decide), hrb3 .x9 (by decide), hrb2 .x9 (by decide), hrb1 .x9, hra7 .x9 (by decide), hf6.rx9,
              hrb4 .x5 (by decide), hrb3 .x5 (by decide), hrb2 .x5 (by decide), hrb1 .x5, h5_val, bv64_add, hu1],
       by intro h; have := congrArg Fin.val h; dsimp only at this; omega, Nat.le_of_not_lt hlt, by dsimp only; omega,
       fun t ht h1 h2 => by
         exfalso; by_cases ht0 : t.val = 0
         · exact h1 (Fin.ext ht0)
         · exact h2 (Fin.ext (by dsimp only; omega))⟩⟩

/-- One step of the top-2 scan loop (instrs 47..74) inspecting `u[t]` (`t = k - (rem + 1)`). -/
private theorem dual_top2_scan_step {regions : MemoryRegions} {image : Image}
    {bodyBase rem : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 st : State} {u : Fin c.k → ℕ}
    {i j : Fin c.k}
    (hbody : SliceAt image bodyBase dualEuclidBodyCode)
    (hlib : SliceAt image (bodyBase + DUAL_LIB_OFF) euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hlib_lt : 0x1000 + 4 * (bodyBase + DUAL_LIB_OFF + 384) < 2 ^ 64)
    (hle : rem + 1 ≤ c.k - 2) (hk2 : 2 ≤ c.k)
    (hpc : st.pc = pcAt (bodyBase + 47)) (hf : EuclidFrameOk s0 st c m)
    (hx23 : st.getReg .x23 = BitVec.ofNat 64 (c.k - (rem + 1)))
    (ht2 : DualTop2Regs st c m u i j (c.k - (rem + 1)))
    (hU : ∀ r : Fin c.k, getU st (m.uElemPtr c r.val) c.L_z = u r) :
    ∃ (st' : State) (i' j' : Fin c.k),
      GuardedRunsLe regions image st st' (dualTop2ScanCyc c) (dualTop2ScanCyc c) ∧
      st'.pc = pcAt (bodyBase + 47) ∧ st'.mem = st.mem ∧ EuclidFrameOk s0 st' c m ∧
      st'.getReg .x23 = BitVec.ofNat 64 (c.k - rem) ∧ DualTop2Regs st' c m u i' j' (c.k - rem) := by
  have htop2 := (dualBody_parts hbody).2.1
  set t := c.k - (rem + 1)
  have htk : t < c.k := by omega
  set tf : Fin c.k := ⟨t, htk⟩
  have hk_lt := hc.hk_lt; have hLz_lt := hc.hLz_lt; have hkLz := hc.hz_lt
  have htLz : t * c.L_z < 2 ^ 61 := by have : t * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega); omega
  have hlt_t : (st.getReg .x23).toNat < (st.getReg .x18).toNat := by
    rw [hx23, hf.rx18, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact htk
  -- Instrs 47..53: cmp = biCmpU(u[i], u[t], L_z)
  obtain ⟨a1, ra1, ha1, hma1, hra1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_dual_top2 htop2 (k := 17) (by decide) hpc (by ring)) hpc hlt_t
  obtain ⟨a2, ra2, ha2, hma2, hx5_2, hra2⟩ := step_mul_ex (regions := regions) (fetch_dual_top2 htop2 (k := 18) (by decide) ha1 (by ring)) ha1 (by decide)
  obtain ⟨a3, ra3, ha3, hma3, hx5_3, hra3⟩ := step_slli_ex (regions := regions) (fetch_dual_top2 htop2 (k := 19) (by decide) ha2 (by ring)) ha2 (by decide)
  obtain ⟨a4, ra4, ha4, hma4, hx11_4, hra4⟩ := step_add_ex (regions := regions) (fetch_dual_top2 htop2 (k := 20) (by decide) ha3 (by ring)) ha3 (by decide)
  obtain ⟨a5, ra5, ha5, hma5, hx10_5, hra5⟩ := step_mv_ex (regions := regions) (fetch_dual_top2 htop2 (k := 21) (by decide) ha4 (by ring)) ha4 (by decide)
  obtain ⟨a6, ra6, ha6, hma6, hx12_6, hra6⟩ := step_mv_ex (regions := regions) (fetch_dual_top2 htop2 (k := 22) (by decide) ha5 (by ring)) ha5 (by decide)
  obtain ⟨a7, ra7, ha7, hma7, hx1_7, hra7⟩ := step_jal_ex (regions := regions) (fetch_dual_top2 htop2 (k := 23) (by decide) ha6 (by ring)) ha6 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
  have hma7_eq : a7.mem = st.mem := by rw [hma7, hma6, hma5, hma4, hma3, hma2, hma1]
  have hut_ptr : a4.getReg .x11 = BitVec.ofNat 64 (m.uElemPtr c t) := by
    rw [hx11_4, hra3 .x9 (by decide), hra2 .x9 (by decide), hra1 .x9, hf.rx9,
        hx5_3, hx5_2, hra1 .x23, hx23, hra1 .x21, hf.rx21, bv64_mul_nat, slli3_eq_mul8 htLz, bv64_add]
    unfold EuclidMem.uElemPtr; congr 1; ring
  obtain ⟨a8, ra8, ha8, hma8, hcs8, hx10_8⟩ :=
    biCmpU_spec (ret := bodyBase + 54) (euclidLib_biCmpU hlib) (hm.uElemBufOk i.isLt).toRead (hm.uElemBufOk htk).toRead (by omega) (dbody_ret_lt hlib_lt (by decide))
      (by rw [ha7, ← Nat.add_assoc]) (by rw [hx1_7, show bodyBase + 47 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = bodyBase + 54 by omega])
      (by rw [hra7 .x10 (by decide), hra6 .x10 (by decide), hx10_5, hra4 .x26 (by decide), hra3 .x26 (by decide), hra2 .x26 (by decide), hra1 .x26, ht2.rx26])
      (by rw [hra7 .x11 (by decide), hra6 .x11 (by decide), hra5 .x11 (by decide), hut_ptr])
      (by rw [hra7 .x12 (by decide), hx12_6, hra5 .x21 (by decide), hra4 .x21 (by decide), hra3 .x21 (by decide), hra2 .x21 (by decide), hra1 .x21, hf.rx21])
  have hma8_eq : a8.mem = st.mem := hma8.trans hma7_eq
  have hcs8_st : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → a8.getReg reg = st.getReg reg := fun reg hcs h1 => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hcs8 reg hcs, hra7 reg h1, hra6 reg hne.2.2.2, hra5 reg hne.2.1, hra4 reg hne.2.2.1, hra3 reg hne.1, hra2 reg hne.1, hra1 reg]
  have hf8 : EuclidFrameOk s0 a8 c m := hf.preserve hc hm (fun reg hr => hcs8_st reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (MemExcept.of_mem_eq hma8_eq _)
  have hcmp_i : a8.getReg .x10 = cmpValU (u i) (u tf) := by
    rw [hx10_8, (getU_congr fun k _ => by unfold rdW MachineState.getMem; rw [hma7_eq]).trans (hU i),
        (getU_congr fun k _ => by unfold rdW MachineState.getMem; rw [hma7_eq]).trans (hU tf)]
  have hpre8 := (GuardedRunsLe.of_exact ((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7)).thenDo ra8
  have hmid : ∃ (u1 : State) (i' j' : Fin c.k),
      GuardedRunsLe regions image a8 u1 (20 + (4 + 11 * c.L_z)) (20 + (4 + 11 * c.L_z)) ∧
      u1.pc = pcAt (bodyBase + 73) ∧ u1.mem = st.mem ∧ EuclidFrameOk s0 u1 c m ∧
      u1.getReg .x23 = BitVec.ofNat 64 t ∧ DualTop2Regs u1 c m u i' j' (t + 1) := by
    by_cases hlti : u i < u tf
    · obtain ⟨b1, rb1, hb1, hmb1, hrb1⟩ := step_bge_nt_ex (regions := regions) (fetch_dual_top2 htop2 (k := 24) (by decide) ha8 (by ring)) ha8 (by rw [hcmp_i, cmpValU, ite_eq_left hlti, getReg_x0]; decide)
      obtain ⟨b2, rb2, hb2, hmb2, hx25_2, hrb2⟩ := step_mv_ex (regions := regions) (fetch_dual_top2 htop2 (k := 25) (by decide) hb1 (by ring)) hb1 (by decide)
      obtain ⟨b3, rb3, hb3, hmb3, hx27_3, hrb3⟩ := step_mv_ex (regions := regions) (fetch_dual_top2 htop2 (k := 26) (by decide) hb2 (by ring)) hb2 (by decide)
      obtain ⟨b4, rb4, hb4, hmb4, hx24_4, hrb4⟩ := step_mv_ex (regions := regions) (fetch_dual_top2 htop2 (k := 27) (by decide) hb3 (by ring)) hb3 (by decide)
      obtain ⟨b5, rb5, hb5, hmb5, hx5_5, hrb5⟩ := step_mul_ex (regions := regions) (fetch_dual_top2 htop2 (k := 28) (by decide) hb4 (by ring)) hb4 (by decide)
      obtain ⟨b6, rb6, hb6, hmb6, hx5_6, hrb6⟩ := step_slli_ex (regions := regions) (fetch_dual_top2 htop2 (k := 29) (by decide) hb5 (by ring)) hb5 (by decide)
      obtain ⟨b7, rb7, hb7, hmb7, hx26_7, hrb7⟩ := step_add_ex (regions := regions) (fetch_dual_top2 htop2 (k := 30) (by decide) hb6 (by ring)) hb6 (by decide)
      obtain ⟨u1, rb8, hu1, hmb8, hrb8⟩ := step_j_ex (regions := regions) (fetch_dual_top2 htop2 (k := 31) (by decide) hb7 (by ring)) hb7 (pcAt_jl bodyBase (by omega) (by decide) (by decide))
      have hmu1 : u1.mem = st.mem := by rw [hmb8, hmb7, hmb6, hmb5, hmb4, hmb3, hmb2, hmb1, hma8_eq]
      have hkeep_b : ∀ reg, reg ≠ .x5 → reg ≠ .x24 → reg ≠ .x25 → reg ≠ .x26 → reg ≠ .x27 → u1.getReg reg = a8.getReg reg := fun reg h5 h24 h25 h26 h27 => by
        rw [hrb8 reg, hrb7 reg h26, hrb6 reg h5, hrb5 reg h5, hrb4 reg h24, hrb3 reg h27, hrb2 reg h25, hrb1 reg]
      have hrb_all := ((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8
      refine ⟨u1, tf, i, (GuardedRunsLe.of_exact hrb_all).mono (by omega) (by omega),
        hu1, hmu1,
        hf8.preserve hc hm (fun reg hr => hkeep_b reg (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (MemExcept.of_mem_eq (by rw [hmb8, hmb7, hmb6, hmb5, hmb4, hmb3, hmb2, hmb1]) _),
        (hkeep_b .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hcs8_st .x23 (by decide) (by decide)).trans hx23),
        ⟨by rw [hrb8 .x24, hrb7 .x24 (by decide), hrb6 .x24 (by decide), hrb5 .x24 (by decide), hx24_4, hrb3 .x23 (by decide), hrb2 .x23 (by decide), hrb1 .x23, hcs8_st .x23 (by decide) (by decide), hx23],
         by rw [hrb8 .x25, hrb7 .x25 (by decide), hrb6 .x25 (by decide), hrb5 .x25 (by decide), hrb4 .x25 (by decide), hrb3 .x25 (by decide), hx25_2, hrb1 .x24, hcs8_st .x24 (by decide) (by decide), ht2.rx24],
         by rw [hrb8 .x26, hx26_7, hrb6 .x9 (by decide), hrb5 .x9 (by decide), hrb4 .x9 (by decide), hrb3 .x9 (by decide), hrb2 .x9 (by decide), hrb1 .x9, hf8.rx9,
                hx5_6, hx5_5, hrb4 .x23 (by decide), hrb3 .x23 (by decide), hrb2 .x23 (by decide), hrb1 .x23, hcs8_st .x23 (by decide) (by decide), hx23,
                hrb4 .x21 (by decide), hrb3 .x21 (by decide), hrb2 .x21 (by decide), hrb1 .x21, hf8.rx21, bv64_mul_nat, slli3_eq_mul8 htLz, bv64_add]; unfold EuclidMem.uElemPtr; congr 1; ring,
         by rw [hrb8 .x27, hrb7 .x27 (by decide), hrb6 .x27 (by decide), hrb5 .x27 (by decide), hrb4 .x27 (by decide), hx27_3, hrb2 .x26 (by decide), hrb1 .x26, hcs8_st .x26 (by decide) (by decide), ht2.rx26],
         fun h => by rw [h] at hlti; exact Nat.lt_irrefl _ hlti, le_of_lt hlti, by dsimp only [tf]; omega,
         fun s hs hst hsi => by
           have hslt : s.val < t := by have : s.val ≠ t := fun h => hst (Fin.ext h); omega
           by_cases hsj : s = j
           · subst hsj; exact ht2.hle
           · exact (ht2.htop2 s hslt hsi hsj).trans ht2.hle⟩⟩
    · obtain ⟨b1, rb1, hb1, hmb1, hrb1⟩ := step_bge_taken_ex (regions := regions) (fetch_dual_top2 htop2 (k := 24) (by decide) ha8 (by ring)) ha8
        (by rw [hcmp_i, cmpValU, ite_eq_right hlti, getReg_x0]; by_cases heq : u i = u tf <;> simp only [heq, ↓reduceIte] <;> decide) (pcAt_br bodyBase (by omega) (by decide) (by decide))
      obtain ⟨b2, rb2, hb2, hmb2, hx5_2, hrb2⟩ := step_mul_ex (regions := regions) (fetch_dual_top2 htop2 (k := 32) (by decide) hb1 (by ring)) hb1 (by decide)
      obtain ⟨b3, rb3, hb3, hmb3, hx5_3, hrb3⟩ := step_slli_ex (regions := regions) (fetch_dual_top2 htop2 (k := 33) (by decide) hb2 (by ring)) hb2 (by decide)
      obtain ⟨b4, rb4, hb4, hmb4, hx11_4, hrb4⟩ := step_add_ex (regions := regions) (fetch_dual_top2 htop2 (k := 34) (by decide) hb3 (by ring)) hb3 (by decide)
      obtain ⟨b5, rb5, hb5, hmb5, hx10_5, hrb5⟩ := step_mv_ex (regions := regions) (fetch_dual_top2 htop2 (k := 35) (by decide) hb4 (by ring)) hb4 (by decide)
      obtain ⟨b6, rb6, hb6, hmb6, hx12_6, hrb6⟩ := step_mv_ex (regions := regions) (fetch_dual_top2 htop2 (k := 36) (by decide) hb5 (by ring)) hb5 (by decide)
      obtain ⟨b7, rb7, hb7, hmb7, hx1_7, hrb7⟩ := step_jal_ex (regions := regions) (fetch_dual_top2 htop2 (k := 37) (by decide) hb6 (by ring)) hb6 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
      have hmb7_eq : b7.mem = st.mem := by rw [hmb7, hmb6, hmb5, hmb4, hmb3, hmb2, hmb1, hma8_eq]
      have hut_b4 : b4.getReg .x11 = BitVec.ofNat 64 (m.uElemPtr c t) := by
        rw [hx11_4, hrb3 .x9 (by decide), hrb2 .x9 (by decide), hrb1 .x9, hf8.rx9,
            hx5_3, hx5_2, hrb1 .x23, hcs8_st .x23 (by decide) (by decide), hx23, hrb1 .x21, hf8.rx21, bv64_mul_nat, slli3_eq_mul8 htLz, bv64_add]
        unfold EuclidMem.uElemPtr; congr 1; ring
      obtain ⟨b8, rb8, hb8, hmb8, hcs_b8, hx10_b8⟩ :=
        biCmpU_spec (ret := bodyBase + 68) (euclidLib_biCmpU hlib) (hm.uElemBufOk j.isLt).toRead (hm.uElemBufOk htk).toRead (by omega) (dbody_ret_lt hlib_lt (by decide))
          (by rw [hb7, ← Nat.add_assoc]) (by rw [hx1_7, show bodyBase + 62 + 1 + 1 + 1 + 1 + 1 + 1 = bodyBase + 68 by omega])
          (by rw [hrb7 .x10 (by decide), hrb6 .x10 (by decide), hx10_5, hrb4 .x27 (by decide), hrb3 .x27 (by decide), hrb2 .x27 (by decide), hrb1 .x27, hcs8_st .x27 (by decide) (by decide), ht2.rx27])
          (by rw [hrb7 .x11 (by decide), hrb6 .x11 (by decide), hrb5 .x11 (by decide), hut_b4])
          (by rw [hrb7 .x12 (by decide), hx12_6, hrb5 .x21 (by decide), hrb4 .x21 (by decide), hrb3 .x21 (by decide), hrb2 .x21 (by decide), hrb1 .x21, hf8.rx21])
      have hmb8_eq : b8.mem = st.mem := hmb8.trans hmb7_eq
      have hcs_b8_st : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → b8.getReg reg = st.getReg reg := fun reg hcs h1 => by
        have hne : reg ≠ .x5 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hcs_b8 reg hcs, hrb7 reg h1, hrb6 reg hne.2.2.2, hrb5 reg hne.2.1, hrb4 reg hne.2.2.1, hrb3 reg hne.1, hrb2 reg hne.1, hrb1 reg, hcs8_st reg hcs h1]
      have hf_b8 : EuclidFrameOk s0 b8 c m := hf.preserve hc hm (fun reg hr => hcs_b8_st reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (MemExcept.of_mem_eq hmb8_eq _)
      have hcmp_j : b8.getReg .x10 = cmpValU (u j) (u tf) := by
        rw [hx10_b8, (getU_congr fun k _ => by unfold rdW MachineState.getMem; rw [hmb7_eq]).trans (hU j),
            (getU_congr fun k _ => by unfold rdW MachineState.getMem; rw [hmb7_eq]).trans (hU tf)]
      have hpre_b8 := (GuardedRunsLe.of_exact ((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7)).thenDo rb8
      by_cases hltj : u j < u tf
      · obtain ⟨c1, rc1, hc1, hmc1, hrc1⟩ := step_bge_nt_ex (regions := regions) (fetch_dual_top2 htop2 (k := 38) (by decide) hb8 (by ring)) hb8 (by rw [hcmp_j, cmpValU, ite_eq_left hltj, getReg_x0]; decide)
        obtain ⟨c2, rc2, hc2, hmc2, hx25_c2, hrc2⟩ := step_mv_ex (regions := regions) (fetch_dual_top2 htop2 (k := 39) (by decide) hc1 (by ring)) hc1 (by decide)
        obtain ⟨c3, rc3, hc3, hmc3, hx5_c3, hrc3⟩ := step_mul_ex (regions := regions) (fetch_dual_top2 htop2 (k := 40) (by decide) hc2 (by ring)) hc2 (by decide)
        obtain ⟨c4, rc4, hc4, hmc4, hx5_c4, hrc4⟩ := step_slli_ex (regions := regions) (fetch_dual_top2 htop2 (k := 41) (by decide) hc3 (by ring)) hc3 (by decide)
        obtain ⟨u1, rc5, hu1, hmc5, hx27_c5, hrc5⟩ := step_add_ex (regions := regions) (fetch_dual_top2 htop2 (k := 42) (by decide) hc4 (by ring)) hc4 (by decide)
        have hmu1 : u1.mem = st.mem := by rw [hmc5, hmc4, hmc3, hmc2, hmc1, hmb8_eq]
        have hkeep_c : ∀ reg, reg ≠ .x5 → reg ≠ .x25 → reg ≠ .x27 → u1.getReg reg = b8.getReg reg := fun reg h5 h25 h27 => by
          rw [hrc5 reg h27, hrc4 reg h5, hrc3 reg h5, hrc2 reg h25, hrc1 reg]
        refine ⟨u1, i, tf, (hpre_b8.thenDo (GuardedRunsLe.of_exact ((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5))).mono (by omega) (by omega),
          hu1, hmu1,
          hf_b8.preserve hc hm (fun reg hr => hkeep_c reg (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (MemExcept.of_mem_eq (by rw [hmc5, hmc4, hmc3, hmc2, hmc1]) _),
          (hkeep_c .x23 (by decide) (by decide) (by decide)).trans ((hcs_b8_st .x23 (by decide) (by decide)).trans hx23),
          ⟨(hkeep_c .x24 (by decide) (by decide) (by decide)).trans ((hcs_b8_st .x24 (by decide) (by decide)).trans ht2.rx24),
           by rw [hrc5 .x25 (by decide), hrc4 .x25 (by decide), hrc3 .x25 (by decide), hx25_c2, hrc1 .x23, hcs_b8_st .x23 (by decide) (by decide), hx23],
           (hkeep_c .x26 (by decide) (by decide) (by decide)).trans ((hcs_b8_st .x26 (by decide) (by decide)).trans ht2.rx26),
           by rw [hx27_c5, hrc4 .x9 (by decide), hrc3 .x9 (by decide), hrc2 .x9 (by decide), hrc1 .x9, hf_b8.rx9,
                  hx5_c4, hx5_c3, hrc2 .x23 (by decide), hrc1 .x23, hcs_b8_st .x23 (by decide) (by decide), hx23,
                  hrc2 .x21 (by decide), hrc1 .x21, hf_b8.rx21, bv64_mul_nat, slli3_eq_mul8 htLz, bv64_add]; unfold EuclidMem.uElemPtr; congr 1; ring,
           fun h => by have hval := congrArg Fin.val h; have hilt := ht2.hi_lt; dsimp only [tf] at hval; omega,
           Nat.le_of_not_lt hlti, by have := ht2.hi_lt; omega,
           fun s hs hsi hst => by
             have hslt : s.val < t := by have : s.val ≠ t := fun h => hst (Fin.ext h); omega
             by_cases hsj : s = j
             · subst hsj; exact le_of_lt hltj
             · exact (ht2.htop2 s hslt hsi hsj).trans (le_of_lt hltj)⟩⟩
      · obtain ⟨u1, rc1, hu1, hmc1, hrc1⟩ := step_bge_taken_ex (regions := regions) (fetch_dual_top2 htop2 (k := 38) (by decide) hb8 (by ring)) hb8
          (by rw [hcmp_j, cmpValU, ite_eq_right hltj, getReg_x0]; by_cases heq : u j = u tf <;> simp only [heq, ↓reduceIte] <;> decide) (pcAt_br bodyBase (by omega) (by decide) (by decide))
        have hmu1 : u1.mem = st.mem := hmc1.trans hmb8_eq
        refine ⟨u1, i, j, (hpre_b8.thenDo (GuardedRunsLe.of_exact rc1)).mono (by omega) (by omega), hu1, hmu1,
          hf_b8.preserve hc hm (fun reg _ => hrc1 reg) (MemExcept.of_mem_eq hmc1 _),
          (hrc1 .x23).trans ((hcs_b8_st .x23 (by decide) (by decide)).trans hx23),
          ⟨(hrc1 .x24).trans ((hcs_b8_st .x24 (by decide) (by decide)).trans ht2.rx24),
           (hrc1 .x25).trans ((hcs_b8_st .x25 (by decide) (by decide)).trans ht2.rx25),
           (hrc1 .x26).trans ((hcs_b8_st .x26 (by decide) (by decide)).trans ht2.rx26),
           (hrc1 .x27).trans ((hcs_b8_st .x27 (by decide) (by decide)).trans ht2.rx27),
           ht2.hne, ht2.hle, by have := ht2.hi_lt; omega, fun s hs hsi hsj => by
             by_cases hst : s = tf
             · subst hst; exact Nat.le_of_not_lt hltj
             · exact ht2.htop2 s (by have : s.val ≠ t := fun h => hst (Fin.ext h); omega) hsi hsj⟩⟩
  obtain ⟨u1, i', j', ru1, hu1, hmu1, hf_u1, hx23_u1, ht2_u1⟩ := hmid
  obtain ⟨e1, re1, he1, hme1, hx23_e1, hre1⟩ := step_addi_nat_ex (regions := regions) (fetch_dual_top2 htop2 (k := 43) (by decide) hu1 (by ring)) hu1 (by decide) hx23_u1 (by decide)
  obtain ⟨sf, re2, hpf, hmf, hrf⟩ := step_j_ex (regions := regions) (fetch_dual_top2 htop2 (k := 44) (by decide) he1 (by ring)) he1 (pcAt_jl bodyBase (by omega) (by decide) (by decide))
  have hmf_st : sf.mem = st.mem := by rw [hmf, hme1, hmu1]
  have hr_next : c.k - rem = t + 1 := by omega
  refine ⟨sf, i', j', ((hpre8.thenDo ru1).thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))).mono (by unfold dualTop2ScanCyc; omega) (by unfold dualTop2ScanCyc; omega),
    hpf, hmf_st, hf_u1.preserve hc hm (fun reg hr => (hrf reg).trans (hre1 reg (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))) (MemExcept.of_mem_eq (hmf.trans hme1) _),
    by rw [hrf .x23, hx23_e1, hr_next],
    ⟨(hrf .x24).trans ((hre1 .x24 (by decide)).trans ht2_u1.rx24), (hrf .x25).trans ((hre1 .x25 (by decide)).trans ht2_u1.rx25),
     (hrf .x26).trans ((hre1 .x26 (by decide)).trans ht2_u1.rx26), (hrf .x27).trans ((hre1 .x27 (by decide)).trans ht2_u1.rx27),
     ht2_u1.hne, ht2_u1.hle, by have := ht2_u1.hi_lt; omega, fun s hs => ht2_u1.htop2 s (by omega)⟩⟩

/-- Full top-2 finder (instrs 30..74 -> 75): finds `(i, j)` with `i ≠ j`, `u j ≤ u i`, `∀ t ∉ {i, j}, u t ≤ u j`. -/
theorem dual_top2_find {regions : MemoryRegions} {image : Image}
    {bodyBase : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 st : State} {u : Fin c.k → ℕ}
    (hbody : SliceAt image bodyBase dualEuclidBodyCode)
    (hlib : SliceAt image (bodyBase + DUAL_LIB_OFF) euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hk2 : 2 ≤ c.k)
    (hlib_lt : 0x1000 + 4 * (bodyBase + DUAL_LIB_OFF + 384) < 2 ^ 64)
    (hpc : st.pc = pcAt (bodyBase + 30)) (hf : EuclidFrameOk s0 st c m)
    (hU : ∀ r : Fin c.k, getU st (m.uElemPtr c r.val) c.L_z = u r) :
    let cyc := 16 + (4 + 11 * c.L_z) + (c.k - 2) * dualTop2ScanCyc c
    ∃ (sf : State) (i j : Fin c.k),
      GuardedRunsLe regions image st sf cyc cyc ∧
      sf.pc = pcAt (bodyBase + 75) ∧ sf.mem = st.mem ∧ EuclidFrameOk s0 sf c m ∧
      DualTop2Regs sf c m u i j c.k := by
  dsimp only
  have htop2 := (dualBody_parts hbody).2.1
  obtain ⟨t1, i0, j0, r1, hp1, hm1, hf1, ht2_0⟩ := dual_top2_init hbody hlib hc hm hk2 hlib_lt hpc hf hU
  obtain ⟨t2, r2, hp2, hm2, hx23_2, hr2⟩ := step_li12_ex (regions := regions) (fetch_dual_top2 htop2 (k := 16) (by decide) hp1 (by ring)) hp1 (by decide)
  have hm2_st : t2.mem = st.mem := hm2.trans hm1
  let ScanInv : Nat → State → Prop := fun rem s' =>
    rem ≤ c.k - 2 ∧ s'.pc = pcAt (bodyBase + 47) ∧ s'.mem = st.mem ∧ EuclidFrameOk s0 s' c m ∧
    s'.getReg .x23 = BitVec.ofNat 64 (c.k - rem) ∧ ∃ i j : Fin c.k, DualTop2Regs s' c m u i j (c.k - rem)
  have h0 : ScanInv (c.k - 2) t2 :=
    ⟨le_rfl, hp2, hm2_st, hf1.preserve hc hm (fun reg hr => hr2 reg (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (MemExcept.of_mem_eq hm2 _),
     by rw [hx23_2, show c.k - (c.k - 2) = 2 by omega]; rfl,
     ⟨i0, j0, ⟨(hr2 .x24 (by decide)).trans ht2_0.rx24, (hr2 .x25 (by decide)).trans ht2_0.rx25,
               (hr2 .x26 (by decide)).trans ht2_0.rx26, (hr2 .x27 (by decide)).trans ht2_0.rx27,
               ht2_0.hne, ht2_0.hle, by have := ht2_0.hi_lt; omega, fun t ht => ht2_0.htop2 t (by omega)⟩⟩⟩
  obtain ⟨t3, rloop, _, _, hp3, hm3, hf3, hx23_3, ⟨i, j, ht2_3⟩⟩ :=
    GuardedRunsLe.loop_down (Inv := ScanInv) (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
      (fun rem s' ⟨hle, hpk, hmk, hfk, hx23k, ⟨ik, jk, ht2k⟩⟩ => by
        obtain ⟨s'', i', j', rt', hp', hm', hf', hx23', ht2'⟩ :=
          dual_top2_scan_step hbody hlib hc hm hlib_lt hle hk2 hpk hfk hx23k ht2k
            (fun r => (getU_congr fun k _ => by unfold rdW MachineState.getMem; rw [hmk]).trans (hU r))
        exact ⟨s'', rt', trivial, by omega, hp', hm'.trans hmk, hf', hx23', ⟨i', j', ht2'⟩⟩)
      (c.k - 2) t2 h0
  have hge : (t3.getReg .x18).toNat ≤ (t3.getReg .x23).toNat := by rw [hx23_3, hf3.rx18, Nat.sub_zero]
  obtain ⟨sf, rf, hpf, hmf, hrf⟩ := step_bgeu_taken_ex (regions := regions) (fetch_dual_top2 htop2 (k := 17) (by decide) hp3 (by ring)) hp3 hge (pcAt_br bodyBase (by omega) (by decide) (by decide))
  have hrun := ((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo rloop).thenDo (GuardedRunsLe.of_exact rf)
  exact ⟨sf, i, j, hrun.mono (by omega) (by omega), hpf, hmf.trans hm3,
    hf3.preserve hc hm (fun reg _ => hrf reg) (MemExcept.of_mem_eq hmf _),
    ⟨(hrf .x24).trans ht2_3.rx24, (hrf .x25).trans ht2_3.rx25, (hrf .x26).trans ht2_3.rx26, (hrf .x27).trans ht2_3.rx27,
     ht2_3.hne, ht2_3.hle, by have := ht2_3.hi_lt; omega, fun t ht => ht2_3.htop2 t (by omega)⟩⟩

end Compressor.Adapters
