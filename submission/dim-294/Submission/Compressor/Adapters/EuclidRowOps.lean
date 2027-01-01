import Submission.Compressor.Common.BigIntLeaf
import Submission.Compressor.Common.BigIntCmp
import Submission.Compressor.Common.BigIntMul
import Submission.Compressor.Primal.BigIntDiv
import Submission.Compressor.Primal.CompRoundHelpers
import Submission.Compressor.Adapters.EuclidFrame

/-!
# Shared Relocatable RV64IM Row-Basis Helpers & Library Bundle (`euclidLibCode`, 384 instrs)

Zero stack usage, 0 hardware `DIV`/`REM` ops, 100% relocatable via `SliceAt`:
- Bundles the 9 audited `Compressor` multi-limb leaves (`biZero`, `biCopy`, `biAdd`, `biSub`,
  `biNeg`, `biCmpU`, `biSignExt`, `biMulS`, `biDivRemU`, 284 instrs) together with 6 custom
  row/scalar helpers (100 instrs, total 384 instrs):
  1. `euclidRowSwapCode`   (12 instrs): swap `W` words between `p1` and `p2`.
  2. `euclidIsZeroCode`    (12 instrs): test `getU pa L = 0` returning `1` or `0` in `x10`.
  3. `euclidRetGcdCode`    (12 instrs): return `g` if `g < 2^64` else `1` in `x10`.
  4. `euclidAbsCode`       (13 instrs): `dst := |src|`, return sign bit `∈ {0, 1}` in `x10`.
  5. `euclidRowNegCode`    (13 instrs): negate all `n` `L_B`-limb entries of a basis row in-place.
  6. `euclidRowAddmulCode` (38 instrs): `row_dst += q * row_src` (`L_z`-limb `q`, `L_B`-limb basis).
- Proves exact `SliceAt` relocatable specs (`GuardedRunsLe`, `IsCalleeSaved`, `MemOnlyIn`/`MemExcept`,
  and signed arithmetic semantics) ONCE for shared reuse by both `PrimalEuclid.lean` and `DualEuclid.lean`.
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal Compressor.Dual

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

-- =====================================================================
-- Section 1: Fixed Offsets, Custom Subroutines & `euclidLibCode` (384 instrs)
-- =====================================================================

def OFF_BIZERO    : Nat := 0
def OFF_BICOPY    : Nat := 8
def OFF_BIADD     : Nat := 18
def OFF_BISUB     : Nat := 37
def OFF_BINEG     : Nat := 56
def OFF_BICMPU    : Nat := 70
def OFF_BISIGNEXT : Nat := 87
def OFF_BIMULS    : Nat := 104
def OFF_BIDIVREMU : Nat := 195
def OFF_ROWSWAP   : Nat := 284
def OFF_ISZERO    : Nat := 296
def OFF_RETGCD    : Nat := 308
def OFF_ABS       : Nat := 320
def OFF_ROWNEG    : Nat := 333
def OFF_ROWADDMUL : Nat := 346

/-- Swap `W` 64-bit words between `p1` (`x10`) and `p2` (`x11`), `W = x12` (12 instrs). -/
def euclidRowSwapCode : List Instruction :=
  [ .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 0:  i = 0
  , .base (.BGEU .x5  .x12 (relBranchOff 1 11))      -- 1:  if i >= W goto 11
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))           -- 2:  8 * i
  , .base (.ADD  .x7  .x10 .x6)                      -- 3:  p1 + 8*i
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 4:  v1 = p1[i]
  , .base (.ADD  .x29 .x11 .x6)                      -- 5:  p2 + 8*i
  , .base (.LD   .x30 .x29 (0 : BitVec 12))          -- 6:  v2 = p2[i]
  , .base (.SD   .x7  .x30 (0 : BitVec 12))          -- 7:  p1[i] = v2
  , .base (.SD   .x29 .x28 (0 : BitVec 12))          -- 8:  p2[i] = v1
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 9:  i++
  , .base (.JAL  .x0  (relJalOff 10 1))              -- 10: goto 1
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 11: ret
  ]

/-- Test whether `pa[0..L-1] == 0`: `x10 = pa`, `x11 = L`, returns `1` if zero else `0` (12 instrs). -/
def euclidIsZeroCode : List Instruction :=
  [ .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 0:  i = 0
  , .base (.BGEU .x5  .x11 (relBranchOff 1 10))      -- 1:  if i >= L goto 10 (zero)
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))           -- 2:  8 * i
  , .base (.ADD  .x7  .x10 .x6)                      -- 3:  pa + 8*i
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 4:  w = pa[i]
  , .base (.BNE  .x28 .x0  (relBranchOff 5 8))       -- 5:  if w != 0 goto 8 (nonzero)
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 6:  i++
  , .base (.JAL  .x0  (relJalOff 7 1))               -- 7:  goto 1
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))          -- 8:  x10 = 0
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 9:  ret
  , .base (.ADDI .x10 .x0  (1 : BitVec 12))          -- 10: x10 = 1
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 11: ret
  ]

/-- Return `pa[0]` in `x10` if `pa[1..L-1] == 0` else `1`: `x10 = pa`, `x11 = L` (12 instrs). -/
def euclidRetGcdCode : List Instruction :=
  [ .base (.ADDI .x5  .x0  (1 : BitVec 12))          -- 0:  i = 1
  , .base (.BGEU .x5  .x11 (relBranchOff 1 10))      -- 1:  if i >= L goto 10
  , .base (.SLLI .x6  .x5  (3 : BitVec 6))           -- 2:  8 * i
  , .base (.ADD  .x7  .x10 .x6)                      -- 3:  pa + 8*i
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 4:  w = pa[i]
  , .base (.BNE  .x28 .x0  (relBranchOff 5 8))       -- 5:  if w != 0 goto 8
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 6:  i++
  , .base (.JAL  .x0  (relJalOff 7 1))               -- 7:  goto 1
  , .base (.ADDI .x10 .x0  (1 : BitVec 12))          -- 8:  x10 = 1
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 9:  ret
  , .base (.LD   .x10 .x10 (0 : BitVec 12))          -- 10: x10 = pa[0]
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 11: ret
  ]

/-- Compute `dst := |src|` (`L` limbs) and return sign bit `∈ {0, 1}` in `x10` (13 instrs, at `OFF_ABS`). -/
def euclidAbsCode : List Instruction :=
  [ .base (.ADDI .x5  .x12 (BitVec.ofInt 12 (-1)))   -- 0:  L - 1
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))           -- 1:  8 * (L - 1)
  , .base (.ADD  .x5  .x11 .x5)                      -- 2:  src + 8*(L-1)
  , .base (.LD   .x28 .x5  (0 : BitVec 12))          -- 3:  top = src[L-1]
  , .base (.SRLI .x13 .x28 (63 : BitVec 6))          -- 4:  sign = top >>> 63
  , .base (.ADDI .x14 .x1  (0 : BitVec 12))          -- 5:  save ra in x14 (IsNotTemp)
  , .base (.BNE  .x13 .x0  (relBranchOff 6 9))       -- 6:  if sign != 0 goto 9
  , .base (.JAL  .x1  (relJalOff (OFF_ABS + 7) OFF_BICOPY)) -- 7: biCopy(dst, src, L)
  , .base (.JAL  .x0  (relJalOff 8 10))              -- 8:  goto 10
  , .base (.JAL  .x1  (relJalOff (OFF_ABS + 9) OFF_BINEG))  -- 9: biNeg(dst, src, L)
  , .base (.ADDI .x1  .x14 (0 : BitVec 12))          -- 10: restore ra
  , .base (.ADDI .x10 .x13 (0 : BitVec 12))          -- 11: x10 = sign
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 12: ret
  ]

/-- Negate all `n` `L_B`-limb entries of `row_ptr` in-place: `x10=row`, `x11=n`, `x12=L_B` (13 instrs). -/
def euclidRowNegCode : List Instruction :=
  [ .base (.ADDI .x14 .x1  (0 : BitVec 12))          -- 0:  save ra
  , .base (.ADDI .x15 .x10 (0 : BitVec 12))          -- 1:  ptr = row_ptr
  , .base (.ADDI .x16 .x11 (0 : BitVec 12))          -- 2:  rem_cols = n
  , .base (.SLLI .x17 .x12 (3 : BitVec 6))           -- 3:  step = 8 * L_B
  , .base (.BEQ  .x16 .x0  (relBranchOff 4 11))      -- 4:  if rem_cols == 0 goto 11
  , .base (.ADDI .x10 .x15 (0 : BitVec 12))          -- 5:  a0 = ptr
  , .base (.ADDI .x11 .x15 (0 : BitVec 12))          -- 6:  a1 = ptr
  , .base (.JAL  .x1  (relJalOff (OFF_ROWNEG + 7) OFF_BINEG)) -- 7: biNeg(ptr, ptr, L_B)
  , .base (.ADD  .x15 .x15 .x17)                     -- 8:  ptr += 8 * L_B
  , .base (.ADDI .x16 .x16 (BitVec.ofInt 12 (-1)))   -- 9:  rem_cols--
  , .base (.JAL  .x0  (relJalOff 10 4))              -- 10: goto 4
  , .base (.ADDI .x1  .x14 (0 : BitVec 12))          -- 11: restore ra
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 12: ret
  ]

/-- `row_dst += q * row_src`: `x10=dst_row`, `x11=src_row`, `x12=q_ptr` (38 instrs, at `OFF_ROWADDMUL`).
Uses persistent `EuclidFrameOk` regs (`x8, x19, x20, x21, x22`) and saves/restores `x1, x24, x25, x26`
in `scratch[24..27]` (`+192..+216`). -/
def euclidRowAddmulCode : List Instruction :=
  [ .base (.SD   .x8  .x1  (BitVec.ofNat 12 192))    -- 0:  save ra
  , .base (.SD   .x8  .x24 (BitVec.ofNat 12 200))    -- 1:  save s8
  , .base (.SD   .x8  .x25 (BitVec.ofNat 12 208))    -- 2:  save s9
  , .base (.SD   .x8  .x26 (BitVec.ofNat 12 216))    -- 3:  save s10
  , .base (.ADDI .x24 .x10 (0 : BitVec 12))          -- 4:  dst_col = dst_row
  , .base (.ADDI .x25 .x11 (0 : BitVec 12))          -- 5:  src_col = src_row
  , .base (.ADDI .x26 .x19 (0 : BitVec 12))          -- 6:  rem_cols = n
  , .base (.LD   .x10 .x8  (BitVec.ofNat 12 160))    -- 7:  a0 = tmpA
  , .base (.ADDI .x11 .x12 (0 : BitVec 12))          -- 8:  a1 = q_ptr
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))          -- 9:  a2 = L_z
  , .base (.ADDI .x13 .x22 (0 : BitVec 12))          -- 10: a3 = L_m
  , .base (.JAL  .x1  (relJalOff (OFF_ROWADDMUL + 11) OFF_BISIGNEXT)) -- 11: biSignExt(tmpA, q, L_z, L_m)
  , .base (.BEQ  .x26 .x0  (relBranchOff 12 33))     -- 12: if rem_cols == 0 goto 33
  , .base (.LD   .x10 .x8  (BitVec.ofNat 12 168))    -- 13: a0 = tmpB
  , .base (.ADDI .x11 .x25 (0 : BitVec 12))          -- 14: a1 = src_col
  , .base (.ADDI .x12 .x20 (0 : BitVec 12))          -- 15: a2 = L_B
  , .base (.ADDI .x13 .x22 (0 : BitVec 12))          -- 16: a3 = L_m
  , .base (.JAL  .x1  (relJalOff (OFF_ROWADDMUL + 17) OFF_BISIGNEXT)) -- 17: biSignExt(tmpB, src_col, L_B, L_m)
  , .base (.LD   .x10 .x8  (BitVec.ofNat 12 176))    -- 18: a0 = prod
  , .base (.LD   .x11 .x8  (BitVec.ofNat 12 160))    -- 19: a1 = tmpA
  , .base (.LD   .x12 .x8  (BitVec.ofNat 12 168))    -- 20: a2 = tmpB
  , .base (.ADDI .x13 .x22 (0 : BitVec 12))          -- 21: a3 = L_m
  , .base (.JAL  .x1  (relJalOff (OFF_ROWADDMUL + 22) OFF_BIMULS))    -- 22: biMulS(prod, tmpA, tmpB, L_m)
  , .base (.ADDI .x10 .x24 (0 : BitVec 12))          -- 23: a0 = dst_col
  , .base (.ADDI .x11 .x24 (0 : BitVec 12))          -- 24: a1 = dst_col
  , .base (.LD   .x12 .x8  (BitVec.ofNat 12 176))    -- 25: a2 = prod
  , .base (.ADDI .x13 .x20 (0 : BitVec 12))          -- 26: a3 = L_B
  , .base (.JAL  .x1  (relJalOff (OFF_ROWADDMUL + 27) OFF_BIADD))     -- 27: biAdd(dst_col, dst_col, prod, L_B)
  , .base (.SLLI .x5  .x20 (3 : BitVec 6))           -- 28: 8 * L_B
  , .base (.ADD  .x24 .x24 .x5)                      -- 29: dst_col += 8 * L_B
  , .base (.ADD  .x25 .x25 .x5)                      -- 30: src_col += 8 * L_B
  , .base (.ADDI .x26 .x26 (BitVec.ofInt 12 (-1)))   -- 31: rem_cols--
  , .base (.JAL  .x0  (relJalOff 32 12))             -- 32: goto 12
  , .base (.LD   .x1  .x8  (BitVec.ofNat 12 192))    -- 33: restore ra
  , .base (.LD   .x24 .x8  (BitVec.ofNat 12 200))    -- 34: restore s8
  , .base (.LD   .x25 .x8  (BitVec.ofNat 12 208))    -- 35: restore s9
  , .base (.LD   .x26 .x8  (BitVec.ofNat 12 216))    -- 36: restore s10
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 37: ret
  ]

private theorem len_biZero : biZeroCode.length = 8 := rfl
private theorem len_biCopy : biCopyCode.length = 10 := rfl
private theorem len_biAdd : biAddCode.length = 19 := rfl
private theorem len_biSub : biSubCode.length = 19 := rfl
private theorem len_biNeg : biNegCode.length = 14 := rfl
private theorem len_biCmpU : biCmpUCode.length = 17 := rfl
private theorem len_biSignExt : biSignExtCode.length = 17 := rfl
private theorem len_biMulS : biMulSCode.length = 91 := rfl
private theorem len_biDivRemU : biDivRemUCode.length = 89 := rfl
private theorem len_rowSwap : euclidRowSwapCode.length = 12 := rfl
private theorem len_isZero : euclidIsZeroCode.length = 12 := rfl
private theorem len_retGcd : euclidRetGcdCode.length = 12 := rfl
private theorem len_abs : euclidAbsCode.length = 13 := rfl
private theorem len_rowNeg : euclidRowNegCode.length = 13 := rfl
private theorem len_rowAddmul : euclidRowAddmulCode.length = 38 := rfl

/-- Full shared tail library (384 instrs) appended identically to `primalEuclidCode` and `dualEuclidCode`. -/
def euclidLibCode : List Instruction :=
  biZeroCode ++ (biCopyCode ++ (biAddCode ++ (biSubCode ++ (biNegCode ++
  (biCmpUCode ++ (biSignExtCode ++ (biMulSCode ++ (biDivRemUCode ++
  (euclidRowSwapCode ++ (euclidIsZeroCode ++ (euclidRetGcdCode ++
  (euclidAbsCode ++ (euclidRowNegCode ++ euclidRowAddmulCode)))))))))))))

theorem euclidLibCode_length : euclidLibCode.length = 384 := by
  unfold euclidLibCode
  simp only [List.length_append, len_biZero, len_biCopy, len_biAdd, len_biSub, len_biNeg,
    len_biCmpU, len_biSignExt, len_biMulS, len_biDivRemU, len_rowSwap, len_isZero,
    len_retGcd, len_abs, len_rowNeg, len_rowAddmul]

theorem euclidRowSwapCode_encodable : euclidRowSwapCode.all isEncodable = true := by decide
theorem euclidIsZeroCode_encodable : euclidIsZeroCode.all isEncodable = true := by decide
theorem euclidRetGcdCode_encodable : euclidRetGcdCode.all isEncodable = true := by decide
theorem euclidAbsCode_encodable : euclidAbsCode.all isEncodable = true := by decide
theorem euclidRowNegCode_encodable : euclidRowNegCode.all isEncodable = true := by decide
theorem euclidRowAddmulCode_encodable : euclidRowAddmulCode.all isEncodable = true := by decide

theorem euclidLibCode_encodable : euclidLibCode.all isEncodable = true := by
  unfold euclidLibCode
  simp only [List.all_append, biZeroCode_encodable, biCopyCode_encodable, biAddCode_encodable,
    biSubCode_encodable, biNegCode_encodable, biCmpUCode_encodable, biSignExtCode_encodable,
    biMulSCode_encodable, biDivRemUCode_encodable, euclidRowSwapCode_encodable,
    euclidIsZeroCode_encodable, euclidRetGcdCode_encodable, euclidAbsCode_encodable,
    euclidRowNegCode_encodable, euclidRowAddmulCode_encodable, Bool.and_self]

-- =====================================================================
-- Section 2: `SliceAt` Extractors for All 15 Subroutines in `euclidLibCode`
-- =====================================================================

private theorem sliceAt_tail_eq {image : Image} {b k n : Nat} {xs ys : List Instruction}
    (h : SliceAt image (b + k) (xs ++ ys)) (hl : k + xs.length = n) :
    SliceAt image (b + n) ys := by
  rw [← hl, ← Nat.add_assoc]; exact h.right

private theorem euclidLib_parts {image : Image} {b : Nat} (h : SliceAt image b euclidLibCode) :
    SliceAt image (b + OFF_BIZERO) biZeroCode ∧
    SliceAt image (b + OFF_BICOPY) biCopyCode ∧
    SliceAt image (b + OFF_BIADD) biAddCode ∧
    SliceAt image (b + OFF_BISUB) biSubCode ∧
    SliceAt image (b + OFF_BINEG) biNegCode ∧
    SliceAt image (b + OFF_BICMPU) biCmpUCode ∧
    SliceAt image (b + OFF_BISIGNEXT) biSignExtCode ∧
    SliceAt image (b + OFF_BIMULS) biMulSCode ∧
    SliceAt image (b + OFF_BIDIVREMU) biDivRemUCode ∧
    SliceAt image (b + OFF_ROWSWAP) euclidRowSwapCode ∧
    SliceAt image (b + OFF_ISZERO) euclidIsZeroCode ∧
    SliceAt image (b + OFF_RETGCD) euclidRetGcdCode ∧
    SliceAt image (b + OFF_ABS) euclidAbsCode ∧
    SliceAt image (b + OFF_ROWNEG) euclidRowNegCode ∧
    SliceAt image (b + OFF_ROWADDMUL) euclidRowAddmulCode := by
  have h0 : SliceAt image (b + 0) euclidLibCode := by rw [Nat.add_zero]; exact h
  have h1 := sliceAt_tail_eq h0 (by rw [len_biZero])
  have h2 := sliceAt_tail_eq h1 (by rw [len_biCopy])
  have h3 := sliceAt_tail_eq h2 (by rw [len_biAdd])
  have h4 := sliceAt_tail_eq h3 (by rw [len_biSub])
  have h5 := sliceAt_tail_eq h4 (by rw [len_biNeg])
  have h6 := sliceAt_tail_eq h5 (by rw [len_biCmpU])
  have h7 := sliceAt_tail_eq h6 (by rw [len_biSignExt])
  have h8 := sliceAt_tail_eq h7 (by rw [len_biMulS])
  have h9 := sliceAt_tail_eq h8 (by rw [len_biDivRemU])
  have h10 := sliceAt_tail_eq h9 (by rw [len_rowSwap])
  have h11 := sliceAt_tail_eq h10 (by rw [len_isZero])
  have h12 := sliceAt_tail_eq h11 (by rw [len_retGcd])
  have h13 := sliceAt_tail_eq h12 (by rw [len_abs])
  have h14 := sliceAt_tail_eq h13 (by rw [len_rowNeg])
  exact ⟨h0.left, h1.left, h2.left, h3.left, h4.left, h5.left, h6.left,
    h7.left, h8.left, h9.left, h10.left, h11.left, h12.left, h13.left, h14⟩

theorem euclidLib_biZero {image : Image} {b : Nat} (h : SliceAt image b euclidLibCode) :
    SliceAt image (b + OFF_BIZERO) biZeroCode := (euclidLib_parts h).1

theorem euclidLib_biCopy {image : Image} {b : Nat} (h : SliceAt image b euclidLibCode) :
    SliceAt image (b + OFF_BICOPY) biCopyCode := (euclidLib_parts h).2.1

theorem euclidLib_biAdd {image : Image} {b : Nat} (h : SliceAt image b euclidLibCode) :
    SliceAt image (b + OFF_BIADD) biAddCode := (euclidLib_parts h).2.2.1

theorem euclidLib_biSub {image : Image} {b : Nat} (h : SliceAt image b euclidLibCode) :
    SliceAt image (b + OFF_BISUB) biSubCode := (euclidLib_parts h).2.2.2.1

theorem euclidLib_biNeg {image : Image} {b : Nat} (h : SliceAt image b euclidLibCode) :
    SliceAt image (b + OFF_BINEG) biNegCode := (euclidLib_parts h).2.2.2.2.1

theorem euclidLib_biCmpU {image : Image} {b : Nat} (h : SliceAt image b euclidLibCode) :
    SliceAt image (b + OFF_BICMPU) biCmpUCode := (euclidLib_parts h).2.2.2.2.2.1

theorem euclidLib_biSignExt {image : Image} {b : Nat} (h : SliceAt image b euclidLibCode) :
    SliceAt image (b + OFF_BISIGNEXT) biSignExtCode := (euclidLib_parts h).2.2.2.2.2.2.1

theorem euclidLib_biMulS {image : Image} {b : Nat} (h : SliceAt image b euclidLibCode) :
    SliceAt image (b + OFF_BIMULS) biMulSCode := (euclidLib_parts h).2.2.2.2.2.2.2.1

theorem euclidLib_biDivRemU {image : Image} {b : Nat} (h : SliceAt image b euclidLibCode) :
    SliceAt image (b + OFF_BIDIVREMU) biDivRemUCode := (euclidLib_parts h).2.2.2.2.2.2.2.2.1

theorem euclidLib_rowSwap {image : Image} {b : Nat} (h : SliceAt image b euclidLibCode) :
    SliceAt image (b + OFF_ROWSWAP) euclidRowSwapCode := (euclidLib_parts h).2.2.2.2.2.2.2.2.2.1

theorem euclidLib_isZero {image : Image} {b : Nat} (h : SliceAt image b euclidLibCode) :
    SliceAt image (b + OFF_ISZERO) euclidIsZeroCode := (euclidLib_parts h).2.2.2.2.2.2.2.2.2.2.1

theorem euclidLib_retGcd {image : Image} {b : Nat} (h : SliceAt image b euclidLibCode) :
    SliceAt image (b + OFF_RETGCD) euclidRetGcdCode := (euclidLib_parts h).2.2.2.2.2.2.2.2.2.2.2.1

theorem euclidLib_abs {image : Image} {b : Nat} (h : SliceAt image b euclidLibCode) :
    SliceAt image (b + OFF_ABS) euclidAbsCode := (euclidLib_parts h).2.2.2.2.2.2.2.2.2.2.2.2.1

theorem euclidLib_rowNeg {image : Image} {b : Nat} (h : SliceAt image b euclidLibCode) :
    SliceAt image (b + OFF_ROWNEG) euclidRowNegCode := (euclidLib_parts h).2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem euclidLib_rowAddmul {image : Image} {b : Nat} (h : SliceAt image b euclidLibCode) :
    SliceAt image (b + OFF_ROWADDMUL) euclidRowAddmulCode := (euclidLib_parts h).2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem lib_ret_lt {libBase off : Nat} (hlib_lt : 0x1000 + 4 * (libBase + 384) < 2 ^ 64)
    (hoff : off ≤ 384) : 0x1000 + 4 * (libBase + off) < 2 ^ 64 := by omega

-- =====================================================================
-- Section 3: Signed Multi-Limb Arithmetic Bridges
-- =====================================================================

theorem int_bounds_of_natAbs_lt_pow {x : Int} {e : Nat} (h : x.natAbs < 2 ^ e) :
    -(2 ^ e : Int) ≤ x ∧ x < (2 ^ e : Int) := by
  have h' : (x.natAbs : Int) < (2 ^ e : Int) := by exact_mod_cast h
  rcases Int.natAbs_eq x with h1 | h1 <;> omega

theorem getS_of_getU_nonneg {s : State} {ptr L : Nat} (_hL : 0 < L)
    (hlt : getU s ptr L < 2 ^ (64 * L - 1)) :
    getS s ptr L = (getU s ptr L : Int) := by
  unfold getS; dsimp only; rw [ite_eq_left hlt]

theorem getS_eq_zero_iff_getU_zero {s : State} {ptr L : Nat} (_hL : 0 < L) :
    getS s ptr L = 0 ↔ getU s ptr L = 0 := by
  unfold getS; dsimp only
  have hlt := getU_lt s ptr L
  have hpos : 0 < 2 ^ (64 * L - 1) := by positivity
  by_cases h : getU s ptr L < 2 ^ (64 * L - 1)
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]; omega

theorem getS_lt_zero_iff_top_toInt {s : State} {ptr L : Nat} (hL : 0 < L) :
    getS s ptr L < 0 ↔ (rdW s (ptr + 8 * (L - 1))).toInt < 0 := by
  rw [getS_eq_getU_sub_sign s ptr L hL, bv64_toInt_eq]
  have hu' : (getU s ptr L : Int) < (2 ^ (64 * L) : Int) := by exact_mod_cast getU_lt s ptr L
  have hw := (rdW s (ptr + 8 * (L - 1))).isLt
  by_cases h : (rdW s (ptr + 8 * (L - 1))).toNat < 2 ^ 63
  · rw [ite_eq_left h, ite_eq_left h]; omega
  · rw [ite_eq_right h, ite_eq_right h]; omega

theorem bv64_srli63_eq {w : BitVec 64} :
    w >>> (63 : BitVec 6).toNat = if w.toNat < 2 ^ 63 then 0#64 else 1#64 := by
  have hw := w.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, show (63 : BitVec 6).toNat = 63 from rfl, Nat.shiftRight_eq_div_pow]
  by_cases h : w.toNat < 2 ^ 63
  · rw [ite_eq_left h, show (0#64).toNat = 0 from rfl]; exact Nat.div_eq_of_lt h
  · rw [ite_eq_right h, show (1#64).toNat = 1 from rfl]
    have h1 : 1 ≤ w.toNat / 2 ^ 63 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    have h2 : w.toNat / 2 ^ 63 < 2 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
    omega

theorem getS_neg_of_biNeg {s s' : State} {dst src L : Nat} (hL : 0 < L)
    (hmod : ((getU s' dst L : Int) + (getU s src L : Int)) % (2 ^ (64 * L) : Int) = 0)
    (habs : (getS s src L).natAbs < 2 ^ (64 * L - 1)) :
    getS s' dst L = -(getS s src L) := by
  have habs_neg : (-(getS s src L)).natAbs < 2 ^ (64 * L - 1) := by rw [Int.natAbs_neg]; exact habs
  have ⟨hlo, hhi⟩ := int_bounds_of_natAbs_lt_pow habs_neg
  apply getS_eq_val_of_getU hL hlo hhi
  rw [getS_eq_getU_sub_sign s src L hL]
  have hrew : (getU s' dst L : Int) - -((getU s src L : Int) -
      if (rdW s (src + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else (2 ^ (64 * L) : Int)) =
      ((getU s' dst L : Int) + (getU s src L : Int)) -
      (if (rdW s (src + 8 * (L - 1))).toNat < 2 ^ 63 then 0 else (2 ^ (64 * L) : Int)) := by ring
  rw [hrew]
  by_cases h : (rdW s (src + 8 * (L - 1))).toNat < 2 ^ 63
  · rw [ite_eq_left h, sub_zero]; exact hmod
  · rw [ite_eq_right h, Int.sub_emod_right]; exact hmod

theorem getS_trunc_of_mulS {s : State} {prod L_B L_m : Nat} {P : Int}
    (hLB : 0 < L_B) (hle : L_B ≤ L_m)
    (hP : getS s prod (2 * L_m) = P)
    (hlo : -(2 ^ (64 * L_B - 1) : Int) ≤ P) (hhi : P < (2 ^ (64 * L_B - 1) : Int)) :
    getS s prod L_B = P := by
  apply getS_eq_val_of_getU hLB hlo hhi
  have hsp := getU_split_at s prod (2 * L_m) L_B (by omega)
  have hpow_dvd : (2 ^ (64 * L_B) : Int) ∣ (2 ^ (64 * (2 * L_m)) : Int) := by
    refine ⟨(2 ^ (64 * (2 * L_m - L_B)) : Int), ?_⟩
    rw [← pow_add]; congr 1; omega
  have hmod_big : ((getU s prod (2 * L_m) : Int) - P) % (2 ^ (64 * (2 * L_m)) : Int) = 0 := by
    rw [← hP, getS_eq_getU_sub_sign s prod (2 * L_m) (by omega)]
    by_cases h : (rdW s (prod + 8 * (2 * L_m - 1))).toNat < 2 ^ 63
    · rw [ite_eq_left h]; simp only [sub_zero, sub_self, Int.zero_emod]
    · rw [ite_eq_right h]; ring_nf; exact Int.emod_self
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod_big
  obtain ⟨r, hr⟩ := hpow_dvd
  have hdiff : (getU s prod L_B : Int) - P =
      (2 ^ (64 * L_B) : Int) * (r * q - (getU s (prod + 8 * L_B) (2 * L_m - L_B) : Int)) := by
    have hsp_i : (getU s prod (2 * L_m) : Int) = (getU s prod L_B : Int) +
        (getU s (prod + 8 * L_B) (2 * L_m - L_B) : Int) * (2 ^ (64 * L_B) : Int) := by
      exact_mod_cast hsp
    rw [hr] at hq
    linarith
  rw [hdiff, Int.mul_emod_right]

theorem getS_add_of_biAdd {s s' : State} {dst pa pb L carry : Nat} (hL : 0 < L)
    (hsum : getU s' dst L + carry * 2 ^ (64 * L) = getU s pa L + getU s pb L)
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L + getS s pb L)
    (hhi : getS s pa L + getS s pb L < (2 ^ (64 * L - 1) : Int)) :
    getS s' dst L = getS s pa L + getS s pb L :=
  biAdd_signed_of_unsigned hL hsum hlo hhi

-- =====================================================================
-- Section 4: Verified Relocatable Specs for the 6 Custom Subroutines
-- =====================================================================

/-- Spec for `euclidRowSwapCode` (12 instrs): swaps `W` words between `p1` and `p2`. -/
theorem euclidRowSwap_spec {regions : MemoryRegions} {image : Image}
    {base p1 p2 W ret : Nat} {s : State}
    (hslice : SliceAt image base euclidRowSwapCode)
    (hp1 : BufOk regions image p1 W true) (hp2 : BufOk regions image p2 W true)
    (hdisj : p1 = p2 ∨ p1 + 8 * W ≤ p2 ∨ p2 + 8 * W ≤ p1)
    (hW : W < 2 ^ 61) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 p1)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 p2)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 W) :
    ∃ s' : State, GuardedRunsLe regions image s s' (3 + 10 * W) (3 + 10 * W) ∧
      s'.pc = pcAt ret ∧
      (∀ r, IsNotTemp r → s'.getReg r = s.getReg r) ∧
      MemExcept s s' (fun a => InRange a p1 (p1 + 8 * W) ∨ InRange a p2 (p2 + 8 * W)) ∧
      (∀ j, j < W → rdW s' (p1 + 8 * j) = rdW s (p2 + 8 * j)) ∧
      (∀ j, j < W → rdW s' (p2 + 8 * j) = rdW s (p1 + 8 * j)) := by
  let ModP : Nat → Prop := fun a => InRange a p1 (p1 + 8 * W) ∨ InRange a p2 (p2 + 8 * W)
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  rw [sext12_zero] at hx5_1
  let Inv : Nat → State → Prop := fun k st =>
    st.pc = pcAt (base + 1) ∧ st.getReg .x5 = BitVec.ofNat 64 k ∧
    (∀ r, IsNotTemp r → st.getReg r = s.getReg r) ∧
    (∀ j, j < k → rdW st (p1 + 8 * j) = rdW s (p2 + 8 * j)) ∧
    (∀ j, j < k → rdW st (p2 + 8 * j) = rdW s (p1 + 8 * j)) ∧
    (∀ j, k ≤ j → j < W → rdW st (p1 + 8 * j) = rdW s (p1 + 8 * j)) ∧
    (∀ j, k ≤ j → j < W → rdW st (p2 + 8 * j) = rdW s (p2 + 8 * j))
  have h0 : Inv 0 s1 := ⟨hpc1, hx5_1, fun r hr => hr1 r hr.1,
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ _ _ => by unfold rdW MachineState.getMem; rw [hm1],
    fun _ _ _ => by unfold rdW MachineState.getMem; rw [hm1]⟩
  have hstep : ∀ k st, k < W → Inv k st →
      ∃ st', GuardedRunsLe regions image st st' 10 10 ∧ MemExcept st st' ModP ∧ Inv (k + 1) st' := by
    intro k st hk ⟨hpc_k, hx5_k, hreg_k, hd1, hd2, hr1_k, hr2_k⟩
    have hx10_k := (hreg_k .x10 (by decide)).trans hx10
    have hx11_k := (hreg_k .x11 (by decide)).trans hx11
    have hx12_k := (hreg_k .x12 (by decide)).trans hx12
    have hlt_k : (st.getReg .x5).toNat < (st.getReg .x12).toNat := by
      rw [hx5_k, hx12_k, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hk
    obtain ⟨t1, rt1, hp1_t, hm1_t, hr1_t⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc_k) hpc_k hlt_k
    obtain ⟨t2, rt2, hp2_t, hm2_t, hx6_2, hr2_t⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hp1_t) hp1_t (by decide)
    have h6_off : t2.getReg .x6 = BitVec.ofNat 64 (8 * k) := by
      rw [hx6_2, hr1_t .x5, hx5_k, slli3_eq_mul8 (by omega)]
    obtain ⟨t3, rt3, hp3_t, hm3_t, hx7_3, hr3_t⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hp2_t) hp2_t (by decide)
    have h7_addr : t3.getReg .x7 = BitVec.ofNat 64 (p1 + 8 * k) := by
      rw [hx7_3, hr2_t .x10 (by decide), hr1_t .x10, hx10_k, h6_off, bv64_add]
    obtain ⟨t4, rt4, hp4_t, hm4_t, hx28_4, hr4_t⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hp3_t) hp3_t
        hp1.toRead hk (by rw [h7_addr, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨t5, rt5, hp5_t, hm5_t, hx29_5, hr5_t⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hp4_t) hp4_t (by decide)
    have h29_addr : t5.getReg .x29 = BitVec.ofNat 64 (p2 + 8 * k) := by
      rw [hx29_5, hr4_t .x11 (by decide), hr3_t .x11 (by decide), hr2_t .x11 (by decide),
          hr1_t .x11, hx11_k, hr4_t .x6 (by decide), hr3_t .x6 (by decide), h6_off, bv64_add]
    obtain ⟨t6, rt6, hp6_t, hm6_t, hx30_6, hr6_t⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hp5_t) hp5_t
        hp2.toRead hk (by rw [h29_addr, sext12_zero, BitVec.add_zero]) (by decide)
    have hm6_eq : t6.mem = st.mem := by rw [hm6_t, hm5_t, hm4_t, hm3_t, hm2_t, hm1_t]
    have hv1 : t6.getReg .x28 = rdW s (p1 + 8 * k) := by
      rw [hr6_t .x28 (by decide), hr5_t .x28 (by decide), hx28_4]
      rw [show rdW t3 (p1 + 8 * k) = rdW st (p1 + 8 * k) by unfold rdW MachineState.getMem; rw [hm3_t, hm2_t, hm1_t]]
      exact hr1_k k le_rfl hk
    have hv2 : t6.getReg .x30 = rdW s (p2 + 8 * k) := by
      rw [hx30_6]
      rw [show rdW t5 (p2 + 8 * k) = rdW st (p2 + 8 * k) by
        unfold rdW MachineState.getMem; rw [hm5_t, hm4_t, hm3_t, hm2_t, hm1_t]]
      exact hr2_k k le_rfl hk
    obtain ⟨t7, rt7, hp7_t, hw7, hn7, hr7_t⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hp6_t) hp6_t hp1 hk
        (by rw [hr6_t .x7 (by decide), hr5_t .x7 (by decide), hr4_t .x7 (by decide), h7_addr, sext12_zero, BitVec.add_zero])
    obtain ⟨t8, rt8, hp8_t, hw8, hn8, hr8_t⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hp7_t) hp7_t hp2 hk
        (by rw [hr7_t .x29, hr6_t .x29 (by decide), h29_addr, sext12_zero, BitVec.add_zero])
    obtain ⟨t9, rt9, hp9_t, hm9_t, hx5_9, hr9_t⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hp8_t) hp8_t (by decide)
        (by rw [hr8_t .x5, hr7_t .x5, hr6_t .x5 (by decide), hr5_t .x5 (by decide), hr4_t .x5 (by decide),
                hr3_t .x5 (by decide), hr2_t .x5 (by decide), hr1_t .x5, hx5_k]) (by decide)
    obtain ⟨t10, rt10, hp10_t, hm10_t, hr10_t⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hp9_t) hp9_t
        (pcAt_jl base (by omega) (by decide) (by decide))
    have hmem_step : MemExcept st t10 ModP := fun a ha hnot => by
      rw [show rdW t10 a = rdW t8 a by unfold rdW MachineState.getMem; rw [hm10_t, hm9_t]]
      have hne2 : a ≠ p2 + 8 * k := fun h => hnot (Or.inr ⟨by omega, by omega⟩)
      have hne1 : a ≠ p1 + 8 * k := fun h => hnot (Or.inl ⟨by omega, by omega⟩)
      rw [hn8 a ha hne2, hn7 a ha hne1]; unfold rdW MachineState.getMem; rw [hm6_eq]
    have hlt1 := hp1.lt_pow64; have hlt2 := hp2.lt_pow64
    have hrun : GuardedRuns regions image st t10 10 10 :=
      (((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10)
    refine ⟨t10, GuardedRunsLe.of_exact hrun, hmem_step, hp10_t, (hr10_t .x5).trans hx5_9,
      fun r hr => (hr10_t r).trans ((hr9_t r hr.1).trans ((hr8_t r).trans ((hr7_t r).trans
        ((hr6_t r hr.2.2.2.2.2.1).trans ((hr5_t r hr.2.2.2.2.1).trans ((hr4_t r hr.2.2.2.1).trans
          ((hr3_t r hr.2.2.1).trans ((hr2_t r hr.2.1).trans ((hr1_t r).trans (hreg_k r hr)))))))))),
      ?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [show rdW t10 (p1 + 8 * j) = rdW t8 (p1 + 8 * j) by unfold rdW MachineState.getMem; rw [hm10_t, hm9_t]]
      by_cases hjk : j = k
      · subst hjk
        rcases hdisj with rfl | h | h
        · rw [hw8, hr7_t .x28, hv1]
        · rw [hn8 _ (by omega) (by omega), hw7, hv2]
        · rw [hn8 _ (by omega) (by omega), hw7, hv2]
      · rw [hn8 _ (by omega) (by rcases hdisj with rfl | h | h <;> omega),
            hn7 _ (by omega) (by omega),
            show rdW t6 (p1 + 8 * j) = rdW st (p1 + 8 * j) by unfold rdW MachineState.getMem; rw [hm6_eq]]
        exact hd1 j (by omega)
    · intro j hj
      rw [show rdW t10 (p2 + 8 * j) = rdW t8 (p2 + 8 * j) by unfold rdW MachineState.getMem; rw [hm10_t, hm9_t]]
      by_cases hjk : j = k
      · subst hjk; rw [hw8, hr7_t .x28, hv1]
      · rw [hn8 _ (by omega) (by omega),
            hn7 _ (by omega) (by rcases hdisj with rfl | h | h <;> omega),
            show rdW t6 (p2 + 8 * j) = rdW st (p2 + 8 * j) by unfold rdW MachineState.getMem; rw [hm6_eq]]
        exact hd2 j (by omega)
    · intro j hj1 hj2
      rw [show rdW t10 (p1 + 8 * j) = rdW t8 (p1 + 8 * j) by unfold rdW MachineState.getMem; rw [hm10_t, hm9_t],
          hn8 _ (by omega) (by rcases hdisj with rfl | h | h <;> omega),
          hn7 _ (by omega) (by omega),
          show rdW t6 (p1 + 8 * j) = rdW st (p1 + 8 * j) by unfold rdW MachineState.getMem; rw [hm6_eq]]
      exact hr1_k j (by omega) hj2
    · intro j hj1 hj2
      rw [show rdW t10 (p2 + 8 * j) = rdW t8 (p2 + 8 * j) by unfold rdW MachineState.getMem; rw [hm10_t, hm9_t],
          hn8 _ (by omega) (by omega),
          hn7 _ (by omega) (by rcases hdisj with rfl | h | h <;> omega),
          show rdW t6 (p2 + 8 * j) = rdW st (p2 + 8 * j) by unfold rdW MachineState.getMem; rw [hm6_eq]]
      exact hr2_k j (by omega) hj2
  obtain ⟨s2, rloop, hm_loop, hpc2, hx5_2, hreg2, hd1_2, hd2_2, _, _⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemExcept a b ModP) (fun st => MemExcept.refl st ModP)
      (fun _ _ _ => MemExcept.trans) W hstep h0
  have hge : (s2.getReg .x12).toNat ≤ (s2.getReg .x5).toNat := by
    rw [hx5_2, (hreg2 .x12 (by decide)).trans hx12, bv64_toNat_eq (by omega)]
  obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc2) hpc2 hge
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨s4, r4, hpc4, hm4, hr4⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc3) hpc3
      ((hr3 .x1).trans ((hreg2 .x1 (by decide)).trans hra)) hret
  have hrun := ((GuardedRunsLe.of_exact r1).thenDo rloop).thenDo (GuardedRunsLe.of_exact (r3.thenDo r4))
  refine ⟨s4, hrun.mono (by omega) (by omega), hpc4,
    fun r hr => (hr4 r).trans ((hr3 r).trans (hreg2 r hr)),
    ((MemExcept.of_mem_eq hm1 ModP).trans hm_loop).trans (MemExcept.of_mem_eq (hm4.trans hm3) ModP),
    fun j hj => by rw [show rdW s4 (p1 + 8 * j) = rdW s2 (p1 + 8 * j) by unfold rdW MachineState.getMem; rw [hm4, hm3]]; exact hd1_2 j hj,
    fun j hj => by rw [show rdW s4 (p2 + 8 * j) = rdW s2 (p2 + 8 * j) by unfold rdW MachineState.getMem; rw [hm4, hm3]]; exact hd2_2 j hj⟩

/-- Spec for `euclidIsZeroCode` (12 instrs): zero memory writes, returns `1` iff `getU s pa L = 0`. -/
theorem euclidIsZero_spec {regions : MemoryRegions} {image : Image}
    {base pa L ret : Nat} {s : State}
    (hslice : SliceAt image base euclidIsZeroCode)
    (hpa : BufOk regions image pa L false) (hL : L < 2 ^ 61)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pa)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions image s s' (4 + 7 * L) (4 + 7 * L) ∧
      s'.pc = pcAt ret ∧ s'.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x10 = (if getU s pa L = 0 then 1#64 else 0#64) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  rw [sext12_zero] at hx5_1
  have hloop : ∀ rem st, rem ≤ L →
      st.pc = pcAt (base + 1) → st.mem = s.mem →
      st.getReg .x5 = BitVec.ofNat 64 (L - rem) →
      (∀ r, IsNotTemp r → st.getReg r = s.getReg r) →
      (∀ j, j < L - rem → rdW s (pa + 8 * j) = 0#64) →
      ∃ sf : State, GuardedRunsLe regions image st sf (3 + 7 * rem) (3 + 7 * rem) ∧
        sf.pc = pcAt ret ∧ sf.mem = s.mem ∧
        (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
        sf.getReg .x10 = (if getU s pa L = 0 then 1#64 else 0#64) := by
    intro rem
    induction rem with
    | zero =>
      intro st _ hpc_k hm_k hx5_k hreg_k hprev
      have hge : (st.getReg .x11).toNat ≤ (st.getReg .x5).toNat := by
        rw [hx5_k, (hreg_k .x11 (by decide)).trans hx11, Nat.sub_zero, bv64_toNat_eq (by omega)]
      obtain ⟨t1, rt1, hp1, hm1_t, hr1_t⟩ :=
        step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc_k) hpc_k hge
          (pcAt_br base (by omega) (by decide) (by decide))
      obtain ⟨t2, rt2, hp2, hm2_t, hx10_2, hr2_t⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hp1) hp1 (by decide)
      obtain ⟨t3, rt3, hp3, hm3_t, hr3_t⟩ :=
        step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hp2) hp2
          ((hr2_t .x1 (by decide)).trans ((hr1_t .x1).trans ((hreg_k .x1 (by decide)).trans hra))) hret
      have hzero : getU s pa L = 0 := (getU_eq_zero_iff s pa L).mpr fun j hj => hprev j (by omega)
      refine ⟨t3, (GuardedRunsLe.of_exact ((rt1.thenDo rt2).thenDo rt3)).mono (by omega) (by omega),
        hp3, hm3_t.trans (hm2_t.trans (hm1_t.trans hm_k)), fun r hcs => ?_, ?_⟩
      · have hnt : IsNotTemp r ∧ r ≠ .x10 := by
          rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (hr3_t r).trans ((hr2_t r hnt.2).trans ((hr1_t r).trans (hreg_k r hnt.1)))
      · rw [hr3_t .x10, hx10_2, sext12_one, ite_eq_left hzero]
    | succ rem' ih =>
      intro st hle hpc_k hm_k hx5_k hreg_k hprev
      set k := L - (rem' + 1)
      have hk : k < L := by omega
      have hlt_k : (st.getReg .x5).toNat < (st.getReg .x11).toNat := by
        rw [hx5_k, (hreg_k .x11 (by decide)).trans hx11, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hk
      obtain ⟨t1, rt1, hp1, hm1_t, hr1_t⟩ :=
        step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc_k) hpc_k hlt_k
      obtain ⟨t2, rt2, hp2, hm2_t, hx6_2, hr2_t⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hp1) hp1 (by decide)
      obtain ⟨t3, rt3, hp3, hm3_t, hx7_3, hr3_t⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hp2) hp2 (by decide)
      have haddr : t3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pa + 8 * k) := by
        rw [sext12_zero, BitVec.add_zero, hx7_3, hr2_t .x10 (by decide), hr1_t .x10,
            (hreg_k .x10 (by decide)).trans hx10, hx6_2, hr1_t .x5, hx5_k, slli3_eq_mul8 (by omega), bv64_add]
      obtain ⟨t4, rt4, hp4, hm4_t, hx28_4, hr4_t⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hp3) hp3 hpa hk haddr (by decide)
      have hm4_eq : t4.mem = s.mem := by rw [hm4_t, hm3_t, hm2_t, hm1_t, hm_k]
      have hw_eq : t4.getReg .x28 = rdW s (pa + 8 * k) := by
        rw [hx28_4]; unfold rdW MachineState.getMem; rw [hm3_t, hm2_t, hm1_t, hm_k]
      have hreg4 : ∀ r, IsNotTemp r → t4.getReg r = s.getReg r := fun r hr =>
        (hr4_t r hr.2.2.2.1).trans ((hr3_t r hr.2.2.1).trans ((hr2_t r hr.2.1).trans ((hr1_t r).trans (hreg_k r hr))))
      by_cases hw0 : rdW s (pa + 8 * k) = 0#64
      · obtain ⟨t5, rt5, hp5, hm5_t, hr5_t⟩ :=
          step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hp4) hp4
            (by rw [hw_eq, hw0, getReg_x0])
        obtain ⟨t6, rt6, hp6, hm6_t, hx5_6, hr6_t⟩ :=
          step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hp5) hp5 (by decide)
            (by rw [hr5_t .x5, hr4_t .x5 (by decide), hr3_t .x5 (by decide), hr2_t .x5 (by decide), hr1_t .x5, hx5_k])
            (by decide)
        obtain ⟨t7, rt7, hp7, hm7_t, hr7_t⟩ :=
          step_j_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hp6) hp6
            (pcAt_jl base (by omega) (by decide) (by decide))
        obtain ⟨sf, rsf, hpcf, hmf, hcsf, hx10f⟩ := ih t7 (by omega) hp7
          (by rw [hm7_t, hm6_t, hm5_t, hm4_eq])
          (by rw [hr7_t .x5, hx5_6, show k + 1 = L - rem' by omega])
          (fun r hr => (hr7_t r).trans ((hr6_t r hr.1).trans ((hr5_t r).trans (hreg4 r hr))))
          (fun j hj => if hjk : j = k then hjk ▸ hw0 else hprev j (by omega))
        have rpre : GuardedRuns regions image st t7 7 7 :=
          (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7
        exact ⟨sf, ((GuardedRunsLe.of_exact rpre).thenDo rsf).mono (by omega) (by omega), hpcf, hmf, hcsf, hx10f⟩
      · obtain ⟨t5, rt5, hp5, hm5_t, hr5_t⟩ :=
          step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hp4) hp4
            (by rw [hw_eq, getReg_x0]; exact hw0) (pcAt_br base (by omega) (by decide) (by decide))
        obtain ⟨t6, rt6, hp6, hm6_t, hx10_6, hr6_t⟩ :=
          step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hp5) hp5 (by decide)
        obtain ⟨t7, rt7, hp7, hm7_t, hr7_t⟩ :=
          step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hp6) hp6
            ((hr6_t .x1 (by decide)).trans ((hr5_t .x1).trans ((hreg4 .x1 (by decide)).trans hra))) hret
        have hnz : getU s pa L ≠ 0 := fun hz => hw0 ((getU_eq_zero_iff s pa L).mp hz k hk)
        have rpre : GuardedRuns regions image st t7 7 7 :=
          (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7
        refine ⟨t7, (GuardedRunsLe.of_exact rpre).mono (by omega) (by omega), hp7,
          by rw [hm7_t, hm6_t, hm5_t, hm4_eq], fun r hcs => ?_, ?_⟩
        · have hnt : IsNotTemp r ∧ r ≠ .x10 := by
            rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact (hr7_t r).trans ((hr6_t r hnt.2).trans ((hr5_t r).trans (hreg4 r hnt.1)))
        · rw [hr7_t .x10, hx10_6, sext12_zero, ite_eq_right hnz]
  obtain ⟨sf, rloop, hpcf, hmf, hcsf, hx10f⟩ :=
    hloop L s1 le_rfl hpc1 hm1 (by rw [Nat.sub_self]; exact hx5_1) (fun r hr => hr1 r hr.1)
      (fun _ h => absurd h (by omega))
  exact ⟨sf, ((GuardedRunsLe.of_exact r1).thenDo rloop).mono (by omega) (by omega), hpcf, hmf, hcsf, hx10f⟩

/-- Spec for `euclidRetGcdCode` (12 instrs): zero memory writes, returns `g` if `g < 2^64` else `1`. -/
theorem euclidRetGcd_spec {regions : MemoryRegions} {image : Image}
    {base pa L ret : Nat} {s : State}
    (hslice : SliceAt image base euclidRetGcdCode)
    (hpa : BufOk regions image pa L false) (hLpos : 0 < L) (hL : L < 2 ^ 61)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pa)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions image s s' (4 + 7 * L) (4 + 7 * L) ∧
      s'.pc = pcAt ret ∧ s'.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      s'.getReg .x10 = (if getU s pa L < 2 ^ 64 then BitVec.ofNat 64 (getU s pa L) else 1#64) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  rw [sext12_one] at hx5_1
  have hsplit1 : getU s pa L = (rdW s (pa + 8 * 0)).toNat + getU s (pa + 8 * 1) (L - 1) * 2 ^ 64 := by
    have hsp := getU_split_at s pa L 1 hLpos
    rw [show getU s pa 1 = (rdW s (pa + 8 * 0)).toNat by
      rw [show (1 : Nat) = 0 + 1 from rfl, getU_succ, getU_zero]; simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]] at hsp
    exact hsp
  have hlt64_iff : getU s pa L < 2 ^ 64 ↔ ∀ j, 1 ≤ j → j < L → rdW s (pa + 8 * j) = 0#64 := by
    have h0lt := (rdW s (pa + 8 * 0)).isLt
    constructor
    · intro hlt j hj1 hjL
      have htail0 : getU s (pa + 8 * 1) (L - 1) = 0 := by
        by_contra hnz
        have : 1 * 2 ^ 64 ≤ getU s (pa + 8 * 1) (L - 1) * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
        omega
      have hall := (getU_eq_zero_iff s (pa + 8 * 1) (L - 1)).mp htail0 (j - 1) (by omega)
      rwa [show pa + 8 * 1 + 8 * (j - 1) = pa + 8 * j by omega] at hall
    · intro hall
      have htail0 : getU s (pa + 8 * 1) (L - 1) = 0 :=
        (getU_eq_zero_iff s (pa + 8 * 1) (L - 1)).mpr fun i hi => by
          rw [show pa + 8 * 1 + 8 * i = pa + 8 * (i + 1) by omega]; exact hall (i + 1) (by omega) (by omega)
      rw [hsplit1, htail0]; omega
  have hloop : ∀ rem st, rem ≤ L - 1 →
      st.pc = pcAt (base + 1) → st.mem = s.mem →
      st.getReg .x5 = BitVec.ofNat 64 (L - rem) →
      (∀ r, IsNotTemp r → st.getReg r = s.getReg r) →
      (∀ j, 1 ≤ j → j < L - rem → rdW s (pa + 8 * j) = 0#64) →
      ∃ sf : State, GuardedRunsLe regions image st sf (3 + 7 * rem) (3 + 7 * rem) ∧
        sf.pc = pcAt ret ∧ sf.mem = s.mem ∧
        (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
        sf.getReg .x10 = (if getU s pa L < 2 ^ 64 then BitVec.ofNat 64 (getU s pa L) else 1#64) := by
    intro rem
    induction rem with
    | zero =>
      intro st _ hpc_k hm_k hx5_k hreg_k hprev
      have hge : (st.getReg .x11).toNat ≤ (st.getReg .x5).toNat := by
        rw [hx5_k, (hreg_k .x11 (by decide)).trans hx11, Nat.sub_zero, bv64_toNat_eq (by omega)]
      obtain ⟨t1, rt1, hp1, hm1_t, hr1_t⟩ :=
        step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc_k) hpc_k hge
          (pcAt_br base (by omega) (by decide) (by decide))
      obtain ⟨t2, rt2, hp2, hm2_t, hx10_2, hr2_t⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hp1) hp1 hpa hLpos
          (by rw [hr1_t .x10, (hreg_k .x10 (by decide)).trans hx10, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
          (by decide)
      obtain ⟨t3, rt3, hp3, hm3_t, hr3_t⟩ :=
        step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hp2) hp2
          ((hr2_t .x1 (by decide)).trans ((hr1_t .x1).trans ((hreg_k .x1 (by decide)).trans hra))) hret
      have hlt64 : getU s pa L < 2 ^ 64 := hlt64_iff.mpr fun j hj1 hjL => hprev j hj1 (by omega)
      have htail0 : getU s (pa + 8 * 1) (L - 1) = 0 := by
        by_contra hnz
        have : 1 * 2 ^ 64 ≤ getU s (pa + 8 * 1) (L - 1) * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
        omega
      refine ⟨t3, (GuardedRunsLe.of_exact ((rt1.thenDo rt2).thenDo rt3)).mono (by omega) (by omega),
        hp3, hm3_t.trans (hm2_t.trans (hm1_t.trans hm_k)), fun r hcs => ?_, ?_⟩
      · have hnt : IsNotTemp r ∧ r ≠ .x10 := by
          rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (hr3_t r).trans ((hr2_t r hnt.2).trans ((hr1_t r).trans (hreg_k r hnt.1)))
      · have h0eq : getU s pa L = (rdW s (pa + 8 * 0)).toNat := by omega
        rw [hr3_t .x10, hx10_2,
            show rdW t1 (pa + 8 * 0) = rdW s (pa + 8 * 0) by unfold rdW MachineState.getMem; rw [hm1_t, hm_k],
            ite_eq_left hlt64, h0eq]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rdW s (pa + 8 * 0)).isLt]
    | succ rem' ih =>
      intro st hle hpc_k hm_k hx5_k hreg_k hprev
      set k := L - (rem' + 1)
      have hk : k < L := by omega
      have hlt_k : (st.getReg .x5).toNat < (st.getReg .x11).toNat := by
        rw [hx5_k, (hreg_k .x11 (by decide)).trans hx11, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hk
      obtain ⟨t1, rt1, hp1, hm1_t, hr1_t⟩ :=
        step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc_k) hpc_k hlt_k
      obtain ⟨t2, rt2, hp2, hm2_t, hx6_2, hr2_t⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hp1) hp1 (by decide)
      obtain ⟨t3, rt3, hp3, hm3_t, hx7_3, hr3_t⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hp2) hp2 (by decide)
      have haddr : t3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pa + 8 * k) := by
        rw [sext12_zero, BitVec.add_zero, hx7_3, hr2_t .x10 (by decide), hr1_t .x10,
            (hreg_k .x10 (by decide)).trans hx10, hx6_2, hr1_t .x5, hx5_k, slli3_eq_mul8 (by omega), bv64_add]
      obtain ⟨t4, rt4, hp4, hm4_t, hx28_4, hr4_t⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hp3) hp3 hpa hk haddr (by decide)
      have hm4_eq : t4.mem = s.mem := by rw [hm4_t, hm3_t, hm2_t, hm1_t, hm_k]
      have hw_eq : t4.getReg .x28 = rdW s (pa + 8 * k) := by
        rw [hx28_4]; unfold rdW MachineState.getMem; rw [hm3_t, hm2_t, hm1_t, hm_k]
      have hreg4 : ∀ r, IsNotTemp r → t4.getReg r = s.getReg r := fun r hr =>
        (hr4_t r hr.2.2.2.1).trans ((hr3_t r hr.2.2.1).trans ((hr2_t r hr.2.1).trans ((hr1_t r).trans (hreg_k r hr))))
      by_cases hw0 : rdW s (pa + 8 * k) = 0#64
      · obtain ⟨t5, rt5, hp5, hm5_t, hr5_t⟩ :=
          step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hp4) hp4
            (by rw [hw_eq, hw0, getReg_x0])
        obtain ⟨t6, rt6, hp6, hm6_t, hx5_6, hr6_t⟩ :=
          step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hp5) hp5 (by decide)
            (by rw [hr5_t .x5, hr4_t .x5 (by decide), hr3_t .x5 (by decide), hr2_t .x5 (by decide), hr1_t .x5, hx5_k])
            (by decide)
        obtain ⟨t7, rt7, hp7, hm7_t, hr7_t⟩ :=
          step_j_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hp6) hp6
            (pcAt_jl base (by omega) (by decide) (by decide))
        obtain ⟨sf, rsf, hpcf, hmf, hcsf, hx10f⟩ := ih t7 (by omega) hp7
          (by rw [hm7_t, hm6_t, hm5_t, hm4_eq])
          (by rw [hr7_t .x5, hx5_6, show k + 1 = L - rem' by omega])
          (fun r hr => (hr7_t r).trans ((hr6_t r hr.1).trans ((hr5_t r).trans (hreg4 r hr))))
          (fun j hj1 hj2 => if hjk : j = k then hjk ▸ hw0 else hprev j hj1 (by omega))
        have rpre : GuardedRuns regions image st t7 7 7 :=
          (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7
        exact ⟨sf, ((GuardedRunsLe.of_exact rpre).thenDo rsf).mono (by omega) (by omega), hpcf, hmf, hcsf, hx10f⟩
      · obtain ⟨t5, rt5, hp5, hm5_t, hr5_t⟩ :=
          step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hp4) hp4
            (by rw [hw_eq, getReg_x0]; exact hw0) (pcAt_br base (by omega) (by decide) (by decide))
        obtain ⟨t6, rt6, hp6, hm6_t, hx10_6, hr6_t⟩ :=
          step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hp5) hp5 (by decide)
        obtain ⟨t7, rt7, hp7, hm7_t, hr7_t⟩ :=
          step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hp6) hp6
            ((hr6_t .x1 (by decide)).trans ((hr5_t .x1).trans ((hreg4 .x1 (by decide)).trans hra))) hret
        have hnotlt : ¬ getU s pa L < 2 ^ 64 := fun hlt => hw0 (hlt64_iff.mp hlt k (by omega) hk)
        have rpre : GuardedRuns regions image st t7 7 7 :=
          (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7
        refine ⟨t7, (GuardedRunsLe.of_exact rpre).mono (by omega) (by omega), hp7,
          by rw [hm7_t, hm6_t, hm5_t, hm4_eq], fun r hcs => ?_, ?_⟩
        · have hnt : IsNotTemp r ∧ r ≠ .x10 := by
            rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact (hr7_t r).trans ((hr6_t r hnt.2).trans ((hr5_t r).trans (hreg4 r hnt.1)))
        · rw [hr7_t .x10, hx10_6, sext12_one, ite_eq_right hnotlt]
  obtain ⟨sf, rloop, hpcf, hmf, hcsf, hx10f⟩ :=
    hloop (L - 1) s1 le_rfl hpc1 hm1 (by rw [show L - (L - 1) = 1 by omega]; exact hx5_1)
      (fun r hr => hr1 r hr.1) (fun _ h1 h2 => by omega)
  exact ⟨sf, ((GuardedRunsLe.of_exact r1).thenDo rloop).mono (by omega) (by omega), hpcf, hmf, hcsf, hx10f⟩

/-- Spec for `euclidAbsCode` (13 instrs at `libBase + OFF_ABS`): `dst := |src|`, returns sign `∈ {0, 1}`. -/
theorem euclidAbs_spec {regions : MemoryRegions} {image : Image}
    {libBase dst src L ret : Nat} {s : State}
    (hlib : SliceAt image libBase euclidLibCode)
    (hdst : BufOk regions image dst L true) (hsrc : BufOk regions image src L false)
    (hdisj : dst = src ∨ dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst)
    (hLpos : 0 < L) (hL : L < 2 ^ 61)
    (habs : (getS s src L).natAbs < 2 ^ (64 * L - 1))
    (hlib_lt : 0x1000 + 4 * (libBase + 384) < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt (libBase + OFF_ABS)) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L) :
    ∃ s' : State, GuardedRunsLe regions image s s' (16 + 11 * L) (16 + 11 * L) ∧
      s'.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L) ∧
      getU s' dst L = (getS s src L).natAbs ∧
      s'.getReg .x10 = (if getS s src L < 0 then 1#64 else 0#64) := by
  have hslice := euclidLib_abs hlib
  have hpc0 : s.pc = pcAt (libBase + OFF_ABS + 0) := hpc
  obtain ⟨t1, r1, hp1, hm1, hx5_1, hr1⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨t2, r2, hp2, hm2, hx5_2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hp1) hp1 (by decide)
  obtain ⟨t3, r3, hp3, hm3, hx5_3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hp2) hp2 (by decide)
  have haddr : t3.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (src + 8 * (L - 1)) := by
    rw [sext12_zero, BitVec.add_zero, hx5_3, hr2 .x11 (by decide), hr1 .x11 (by decide), hx11,
        hx5_2, hx5_1, hx12, bv64_sub_one hLpos (by omega), slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨t4, r4, hp4, hm4, hx28_4, hr4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hp3) hp3 hsrc (by omega) haddr (by decide)
  obtain ⟨t5, r5, hp5, hm5, hx13_5, hr5⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hp4) hp4 (by decide)
  obtain ⟨t6, r6, hp6, hm6, hx14_6, hr6⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hp5) hp5 (by decide)
  have hm6_eq : t6.mem = s.mem := by rw [hm6, hm5, hm4, hm3, hm2, hm1]
  have hkeep6 : ∀ r, r ≠ .x5 → r ≠ .x28 → r ≠ .x13 → r ≠ .x14 → t6.getReg r = s.getReg r := fun r h5 h28 h13 h14 => by
    rw [hr6 r h14, hr5 r h13, hr4 r h28, hr3 r h5, hr2 r h5, hr1 r h5]
  have hx14_val : t6.getReg .x14 = pcAt ret := by rw [hx14_6, hr5 .x1 (by decide), hr4 .x1 (by decide), hr3 .x1 (by decide), hr2 .x1 (by decide), hr1 .x1 (by decide), hra]
  have hx13_val : t6.getReg .x13 = if (rdW s (src + 8 * (L - 1))).toNat < 2 ^ 63 then 0#64 else 1#64 := by
    rw [hr6 .x13 (by decide), hx13_5, hx28_4,
        show rdW t3 (src + 8 * (L - 1)) = rdW s (src + 8 * (L - 1)) by unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]]
    exact bv64_srli63_eq
  have rpre : GuardedRuns regions image s t6 6 6 := ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
  have hneg_iff : getS s src L < 0 ↔ ¬((rdW s (src + 8 * (L - 1))).toNat < 2 ^ 63) := by
    rw [getS_lt_zero_iff_top_toInt hLpos, bv64_toInt_eq]
    have hw := (rdW s (src + 8 * (L - 1))).isLt
    by_cases h : (rdW s (src + 8 * (L - 1))).toNat < 2 ^ 63
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_right h]; omega
  by_cases hpos : (rdW s (src + 8 * (L - 1))).toNat < 2 ^ 63
  · have hnn : ¬(getS s src L < 0) := fun h => hneg_iff.mp h hpos
    obtain ⟨t7, r7, hp7, hm7, hr7⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hp6) hp6
        (by rw [hx13_val, ite_eq_left hpos, getReg_x0])
    obtain ⟨t8, r8, hp8, hm8, hx1_8, hr8⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hp7) hp7
        (pcAt_jl libBase (by unfold OFF_ABS; omega) (by decide) (by decide)) (by decide)
    obtain ⟨t9, r9, hp9, hnt9, hmem9, hcopy9⟩ :=
      biCopy_spec (ret := libBase + (OFF_ABS + 8)) (euclidLib_biCopy hlib) hdst hsrc hdisj hL (lib_ret_lt hlib_lt (by decide)) hp8
        (by rw [hx1_8, show libBase + OFF_ABS + 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = libBase + (OFF_ABS + 8) by omega])
        (by rw [hr8 .x10 (by decide), hr7 .x10, hkeep6 .x10 (by decide) (by decide) (by decide) (by decide), hx10])
        (by rw [hr8 .x11 (by decide), hr7 .x11, hkeep6 .x11 (by decide) (by decide) (by decide) (by decide), hx11])
        (by rw [hr8 .x12 (by decide), hr7 .x12, hkeep6 .x12 (by decide) (by decide) (by decide) (by decide), hx12])
    obtain ⟨t10, r10, hp10, hm10, hr10⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) (by rw [hp9, ← Nat.add_assoc]))
        (by rw [hp9, ← Nat.add_assoc]) (pcAt_jl (libBase + OFF_ABS) (by omega) (by decide) (by decide))
    obtain ⟨t11, r11, hp11, hm11, hx1_11, hr11⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hp10) hp10 (by decide)
    obtain ⟨t12, r12, hp12, hm12, hx10_12, hr12⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hp11) hp11 (by decide)
    obtain ⟨sf, r13, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hp12) hp12
        (by rw [hr12 .x1 (by decide), hx1_11, hr10 .x14, hnt9 .x14 (by decide), hr8 .x14 (by decide), hr7 .x14, hx14_val]) hret
    have hrun := (((GuardedRunsLe.of_exact ((rpre.thenDo r7).thenDo r8)).thenDo r9).thenDo
      (GuardedRunsLe.of_exact (((r10.thenDo r11).thenDo r12).thenDo r13)))
    refine ⟨sf, hrun.mono (by omega) (by omega), hpcf, fun r hcs => ?_, ?_, ?_, ?_⟩
    · rcases eq_or_ne r .x1 with rfl | hne1
      · rw [hrf .x1, hr12 .x1 (by decide), hx1_11, hr10 .x14, hnt9 .x14 (by decide), hr8 .x14 (by decide), hr7 .x14, hx14_val, hra]
      · have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
          rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hrf r, hr12 r hnt.2.1, hr11 r hne1, hr10 r, hnt9 r hnt.1, hr8 r hne1, hr7 r,
            hkeep6 r hnt.1.1 hnt.1.2.2.2.1 hnt.2.2.1 hnt.2.2.2]
    · exact ((MemOnlyIn.of_mem_eq (by rw [hm8, hm7, hm6_eq]) dst (dst + 8 * L)).trans hmem9).trans
        (MemOnlyIn.of_mem_eq (by rw [hmf, hm12, hm11, hm10]) dst (dst + 8 * L))
    · have hu_eq : getU sf dst L = getU s src L := by
        refine getU_congr_ptr fun j hj => ?_
        rw [show rdW sf (dst + 8 * j) = rdW t9 (dst + 8 * j) by unfold rdW MachineState.getMem; rw [hmf, hm12, hm11, hm10],
            hcopy9 j hj]
        unfold rdW MachineState.getMem; rw [hm8, hm7, hm6_eq]
      rw [hu_eq, getS_eq_getU_sub_sign s src L hLpos, ite_eq_left hpos, sub_zero, Int.natAbs_natCast]
    · rw [hrf .x10, hx10_12, hr11 .x13 (by decide), hr10 .x13, hnt9 .x13 (by decide), hr8 .x13 (by decide),
          hr7 .x13, hx13_val, ite_eq_left hpos, ite_eq_right hnn]
  · have hneg : getS s src L < 0 := hneg_iff.mpr hpos
    obtain ⟨t7, r7, hp7, hm7, hr7⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hp6) hp6
        (by rw [hx13_val, ite_eq_right hpos, getReg_x0]; decide)
        (pcAt_br (libBase + OFF_ABS) (by omega) (by decide) (by decide))
    obtain ⟨t8, r8, hp8, hm8, hx1_8, hr8⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hp7) hp7
        (pcAt_jl libBase (by unfold OFF_ABS; omega) (by decide) (by decide)) (by decide)
    obtain ⟨t9, r9, hp9, hnt9, hmem9, hneg9⟩ :=
      biNeg_spec (ret := libBase + (OFF_ABS + 10)) (euclidLib_biNeg hlib) hdst hsrc hdisj hL (lib_ret_lt hlib_lt (by decide)) hp8
        (by rw [hx1_8, show libBase + OFF_ABS + 9 + 1 = libBase + (OFF_ABS + 10) by omega])
        (by rw [hr8 .x10 (by decide), hr7 .x10, hkeep6 .x10 (by decide) (by decide) (by decide) (by decide), hx10])
        (by rw [hr8 .x11 (by decide), hr7 .x11, hkeep6 .x11 (by decide) (by decide) (by decide) (by decide), hx11])
        (by rw [hr8 .x12 (by decide), hr7 .x12, hkeep6 .x12 (by decide) (by decide) (by decide) (by decide), hx12])
    obtain ⟨t11, r11, hp11, hm11, hx1_11, hr11⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) (by rw [hp9, ← Nat.add_assoc]))
        (by rw [hp9, ← Nat.add_assoc]) (by decide)
    obtain ⟨t12, r12, hp12, hm12, hx10_12, hr12⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hp11) hp11 (by decide)
    obtain ⟨sf, r13, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hp12) hp12
        (by rw [hr12 .x1 (by decide), hx1_11, hnt9 .x14 (by decide), hr8 .x14 (by decide), hr7 .x14, hx14_val]) hret
    have hrun := (((GuardedRunsLe.of_exact ((rpre.thenDo r7).thenDo r8)).thenDo r9).thenDo
      (GuardedRunsLe.of_exact ((r11.thenDo r12).thenDo r13)))
    refine ⟨sf, hrun.mono (by omega) (by omega), hpcf, fun r hcs => ?_, ?_, ?_, ?_⟩
    · rcases eq_or_ne r .x1 with rfl | hne1
      · rw [hrf .x1, hr12 .x1 (by decide), hx1_11, hnt9 .x14 (by decide), hr8 .x14 (by decide), hr7 .x14, hx14_val, hra]
      · have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
          rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hrf r, hr12 r hnt.2.1, hr11 r hne1, hnt9 r hnt.1, hr8 r hne1, hr7 r,
            hkeep6 r hnt.1.1 hnt.1.2.2.2.1 hnt.2.2.1 hnt.2.2.2]
    · exact ((MemOnlyIn.of_mem_eq (by rw [hm8, hm7, hm6_eq]) dst (dst + 8 * L)).trans hmem9).trans
        (MemOnlyIn.of_mem_eq (by rw [hmf, hm12, hm11]) dst (dst + 8 * L))
    · have hmod' : ((getU sf dst L : Int) + (getU s src L : Int)) % (2 ^ (64 * L) : Int) = 0 := by
        have h1 : getU sf dst L = getU t9 dst L :=
          getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf, hm12, hm11]
        have h2 : getU t8 src L = getU s src L :=
          getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm8, hm7, hm6_eq]
        rw [h1, ← h2]; exact hneg9
      have hs_neg := getS_neg_of_biNeg hLpos hmod' habs
      have hnonneg : 0 < getS sf dst L := by omega
      have hlt_half : getU sf dst L < 2 ^ (64 * L - 1) := by
        unfold getS at hnonneg; dsimp only at hnonneg
        have := getU_lt sf dst L
        by_contra hge; rw [ite_eq_right hge] at hnonneg; omega
      have hu_eq : (getU sf dst L : Int) = -(getS s src L) := by
        rw [← getS_of_getU_nonneg hLpos hlt_half]; exact hs_neg
      omega
    · rw [hrf .x10, hx10_12, hr11 .x13 (by decide), hnt9 .x13 (by decide), hr8 .x13 (by decide),
          hr7 .x13, hx13_val, ite_eq_right hpos, ite_eq_left hneg]

/-- Spec for `euclidRowNegCode` (13 instrs at `libBase + OFF_ROWNEG`): negates `n` `L_B`-limb entries in-place. -/
theorem euclidRowNeg_spec {regions : MemoryRegions} {image : Image}
    {libBase rowPtr n L_B ret : Nat} {s : State}
    (hlib : SliceAt image libBase euclidLibCode)
    (hrow : BufOk regions image rowPtr (n * L_B) true)
    (hLBpos : 0 < L_B) (hLB_lt : L_B < 2 ^ 58) (hrow_lt : n * L_B < 2 ^ 58)
    (habs : ∀ col, col < n → (getS s (rowPtr + 8 * col * L_B) L_B).natAbs < 2 ^ (64 * L_B - 1))
    (hlib_lt : 0x1000 + 4 * (libBase + 384) < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt (libBase + OFF_ROWNEG)) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 rowPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 n)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L_B) :
    ∃ s' : State, GuardedRunsLe regions image s s' (7 + n * (11 + 11 * L_B)) (7 + n * (11 + 11 * L_B)) ∧
      s'.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' rowPtr (rowPtr + 8 * (n * L_B)) ∧
      (∀ col, col < n → getS s' (rowPtr + 8 * col * L_B) L_B = -(getS s (rowPtr + 8 * col * L_B) L_B)) := by
  have hslice := euclidLib_rowNeg hlib
  have hn_lt : n < 2 ^ 58 := by
    have : n * 1 ≤ n * L_B := Nat.mul_le_mul_left n hLBpos; omega
  have hpc0 : s.pc = pcAt (libBase + OFF_ROWNEG + 0) := hpc
  obtain ⟨t1, r1, hp1, hm1, hx14_1, hr1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨t2, r2, hp2, hm2, hx15_2, hr2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hp1) hp1 (by decide)
  obtain ⟨t3, r3, hp3, hm3, hx16_3, hr3⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hp2) hp2 (by decide)
  obtain ⟨t4, r4, hp4, hm4, hx17_4, hr4⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hp3) hp3 (by decide)
  have hm4_eq : t4.mem = s.mem := by rw [hm4, hm3, hm2, hm1]
  have hpre : GuardedRuns regions image s t4 4 4 := ((r1.thenDo r2).thenDo r3).thenDo r4
  let Inv : Nat → State → Prop := fun rem st =>
    rem ≤ n ∧ st.pc = pcAt (libBase + OFF_ROWNEG + 4) ∧
    st.getReg .x12 = BitVec.ofNat 64 L_B ∧
    st.getReg .x14 = pcAt ret ∧
    st.getReg .x15 = BitVec.ofNat 64 (rowPtr + 8 * (n - rem) * L_B) ∧
    st.getReg .x16 = BitVec.ofNat 64 rem ∧
    st.getReg .x17 = BitVec.ofNat 64 (8 * L_B) ∧
    (∀ r, IsCalleeSaved r → r ≠ .x1 → st.getReg r = s.getReg r) ∧
    (∀ col, col < n - rem → getS st (rowPtr + 8 * col * L_B) L_B = -(getS s (rowPtr + 8 * col * L_B) L_B)) ∧
    (∀ col, n - rem ≤ col → col < n → getS st (rowPtr + 8 * col * L_B) L_B = getS s (rowPtr + 8 * col * L_B) L_B)
  have h0 : Inv n t4 := by
    refine ⟨le_rfl, hp4, ?_, ?_, ?_, ?_, ?_, fun r hcs _ => ?_, fun _ h => by omega, fun col _ _ => ?_⟩
    · rw [hr4 .x12 (by decide), hr3 .x12 (by decide), hr2 .x12 (by decide), hr1 .x12 (by decide), hx12]
    · rw [hr4 .x14 (by decide), hr3 .x14 (by decide), hr2 .x14 (by decide), hx14_1, hra]
    · rw [hr4 .x15 (by decide), hr3 .x15 (by decide), hx15_2, hr1 .x10 (by decide), hx10, Nat.sub_self, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    · rw [hr4 .x16 (by decide), hx16_3, hr2 .x11 (by decide), hr1 .x11 (by decide), hx11]
    · rw [hx17_4, hr3 .x12 (by decide), hr2 .x12 (by decide), hr1 .x12 (by decide), hx12, slli3_eq_mul8 (by omega)]
    · have hne : r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 := by
        rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hr4 r hne.2.2.2, hr3 r hne.2.2.1, hr2 r hne.2.1, hr1 r hne.1]
    · exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm4_eq]
  have hstep : ∀ rem st, Inv (rem + 1) st →
      ∃ st', GuardedRunsLe regions image st st' (11 + 11 * L_B) (11 + 11 * L_B) ∧
        MemOnlyIn st st' rowPtr (rowPtr + 8 * (n * L_B)) ∧ Inv rem st' := by
    intro rem st ⟨hle, hpc_k, hx12_k, hx14_k, hx15_k, hx16_k, hx17_k, hcs_k, hdone_k, hrem_k⟩
    set c_idx := n - (rem + 1)
    have hc_lt : c_idx < n := by omega
    have hne0 : st.getReg .x16 ≠ st.getReg .x0 := by
      rw [hx16_k, getReg_x0]; intro h; have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
    obtain ⟨u1, ru1, hu1, hm1_u, hr1_u⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc_k) hpc_k hne0
    obtain ⟨u2, ru2, hu2, hm2_u, hx10_2, hr2_u⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hu1) hu1 (by decide)
    obtain ⟨u3, ru3, hu3, hm3_u, hx11_3, hr3_u⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hu2) hu2 (by decide)
    obtain ⟨u4, ru4, hu4, hm4_u, hx1_4, hr4_u⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hu3) hu3
        (pcAt_jl libBase (by unfold OFF_ROWNEG; omega) (by decide) (by decide)) (by decide)
    have hcol_buf : BufOk regions image (rowPtr + 8 * c_idx * L_B) L_B true := by
      rw [show rowPtr + 8 * c_idx * L_B = rowPtr + 8 * (c_idx * L_B) by ring]
      refine hrow.sub ?_
      have h1 : (c_idx + 1) * L_B ≤ n * L_B := Nat.mul_le_mul_right _ (by omega)
      have h2 : c_idx * L_B + L_B = (c_idx + 1) * L_B := by ring
      omega
    obtain ⟨u5, ru5, hu5, hnt5, hmem5, hneg5⟩ :=
      biNeg_spec (ret := libBase + (OFF_ROWNEG + 8)) (euclidLib_biNeg hlib) hcol_buf hcol_buf.toRead (Or.inl rfl) (by omega) (lib_ret_lt hlib_lt (by decide)) hu4
        (by rw [hx1_4, show libBase + OFF_ROWNEG + 4 + 1 + 1 + 1 + 1 = libBase + (OFF_ROWNEG + 8) by omega])
        (by rw [hr4_u .x10 (by decide), hr3_u .x10 (by decide), hx10_2, hr1_u .x15, hx15_k])
        (by rw [hr4_u .x11 (by decide), hx11_3, hr2_u .x15 (by decide), hr1_u .x15, hx15_k])
        (by rw [hr4_u .x12 (by decide), hr3_u .x12 (by decide), hr2_u .x12 (by decide), hr1_u .x12, hx12_k])
    obtain ⟨u6, ru6, hu6, hm6_u, hx15_6, hr6_u⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) (by rw [hu5, ← Nat.add_assoc]))
        (by rw [hu5, ← Nat.add_assoc]) (by decide)
    obtain ⟨u7, ru7, hu7, hm7_u, hx16_7, hr7_u⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hu6) hu6 (by decide)
    obtain ⟨u8, ru8, hu8, hm8_u, hr8_u⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hu7) hu7
        (pcAt_jl (libBase + OFF_ROWNEG) (by omega) (by decide) (by decide))
    have hmem_tot : MemOnlyIn st u8 rowPtr (rowPtr + 8 * (n * L_B)) := by
      have hm_eq_pre : u4.mem = st.mem := by rw [hm4_u, hm3_u, hm2_u, hm1_u]
      have hm_eq_post : u8.mem = u5.mem := by rw [hm8_u, hm7_u, hm6_u]
      have hmono : MemOnlyIn u4 u5 rowPtr (rowPtr + 8 * (n * L_B)) := hmem5.mono (by omega) (by
        have h1 : (c_idx + 1) * L_B ≤ n * L_B := Nat.mul_le_mul_right _ (by omega)
        have h2 : 8 * c_idx * L_B + 8 * L_B = 8 * ((c_idx + 1) * L_B) := by ring
        omega)
      exact ((MemOnlyIn.of_mem_eq hm_eq_pre _ _).trans hmono).trans (MemOnlyIn.of_mem_eq hm_eq_post _ _)
    have hrun := ((GuardedRunsLe.of_exact (((ru1.thenDo ru2).thenDo ru3).thenDo ru4)).thenDo ru5).thenDo
      (GuardedRunsLe.of_exact ((ru6.thenDo ru7).thenDo ru8))
    have hkeep4 : ∀ r, r ≠ .x1 → r ≠ .x10 → r ≠ .x11 → u4.getReg r = st.getReg r := fun r h1 h10 h11 => by
      rw [hr4_u r h1, hr3_u r h11, hr2_u r h10, hr1_u r]
    refine ⟨u8, hrun.mono (by omega) (by omega), hmem_tot, by omega, hu8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr8_u .x12, hr7_u .x12 (by decide), hr6_u .x12 (by decide), hnt5 .x12 (by decide), hkeep4 .x12 (by decide) (by decide) (by decide), hx12_k]
    · rw [hr8_u .x14, hr7_u .x14 (by decide), hr6_u .x14 (by decide), hnt5 .x14 (by decide), hkeep4 .x14 (by decide) (by decide) (by decide), hx14_k]
    · rw [hr8_u .x15, hr7_u .x15 (by decide), hx15_6, hnt5 .x15 (by decide), hkeep4 .x15 (by decide) (by decide) (by decide), hx15_k,
          hnt5 .x17 (by decide), hkeep4 .x17 (by decide) (by decide) (by decide), hx17_k, bv64_add]
      congr 1
      have h1 : n - rem = c_idx + 1 := by omega
      rw [h1]; ring
    · rw [hr8_u .x16, hx16_7, hr6_u .x16 (by decide), hnt5 .x16 (by decide), hkeep4 .x16 (by decide) (by decide) (by decide), hx16_k]
      exact bv64_sub_one (by omega) (by omega)
    · rw [hr8_u .x17, hr7_u .x17 (by decide), hr6_u .x17 (by decide), hnt5 .x17 (by decide), hkeep4 .x17 (by decide) (by decide) (by decide), hx17_k]
    · intro r hcs hne1
      have hne : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x15 ∧ r ≠ .x16 := by
        rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hr8_u r, hr7_u r hne.2.2.2.2, hr6_u r hne.2.2.2.1, hnt5 r hne.1, hkeep4 r hne1 hne.2.1 hne.2.2.1, hcs_k r hcs hne1]
    · intro col hcol
      have hlt_col : rowPtr + 8 * col * L_B + 8 * L_B ≤ 2 ^ 64 := by
        have := hrow.lt_pow64
        have h1 : (col + 1) * L_B ≤ n * L_B := Nat.mul_le_mul_right _ (by omega)
        have h2 : 8 * col * L_B + 8 * L_B = 8 * ((col + 1) * L_B) := by ring
        omega
      by_cases hceq : col = c_idx
      · subst hceq
        have hu8_eq : getU u8 (rowPtr + 8 * c_idx * L_B) L_B = getU u5 (rowPtr + 8 * c_idx * L_B) L_B :=
          getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm8_u, hm7_u, hm6_u]
        have hu4_eq : getS u4 (rowPtr + 8 * c_idx * L_B) L_B = getS s (rowPtr + 8 * c_idx * L_B) L_B :=
          (getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm4_u, hm3_u, hm2_u, hm1_u]).trans
            (hrem_k c_idx le_rfl hc_lt)
        have hmod' : ((getU u8 (rowPtr + 8 * c_idx * L_B) L_B : Int) +
            (getU u4 (rowPtr + 8 * c_idx * L_B) L_B : Int)) % (2 ^ (64 * L_B) : Int) = 0 := by
          rw [hu8_eq]; exact hneg5
        rw [← hu4_eq]
        exact getS_neg_of_biNeg hLBpos hmod' (by rw [hu4_eq]; exact habs c_idx hc_lt)
      · have hdisj_c : rowPtr + 8 * col * L_B + 8 * L_B ≤ rowPtr + 8 * c_idx * L_B := by
          have h1 : (col + 1) * L_B ≤ c_idx * L_B := Nat.mul_le_mul_right _ (by omega)
          have h2 : 8 * col * L_B + 8 * L_B = 8 * ((col + 1) * L_B) := by ring
          have h3 : 8 * c_idx * L_B = 8 * (c_idx * L_B) := by ring
          omega
        have hgs : getS u8 (rowPtr + 8 * col * L_B) L_B = getS st (rowPtr + 8 * col * L_B) L_B := by
          calc getS u8 _ L_B = getS u5 _ L_B := getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm8_u, hm7_u, hm6_u]
            _ = getS u4 _ L_B := hmem5.getS_eq hlt_col (Or.inl hdisj_c)
            _ = getS st _ L_B := getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm4_u, hm3_u, hm2_u, hm1_u]
        rw [hgs]; exact hdone_k col (by omega)
    · intro col hcol1 hcol2
      have hlt_col : rowPtr + 8 * col * L_B + 8 * L_B ≤ 2 ^ 64 := by
        have := hrow.lt_pow64
        have h1 : (col + 1) * L_B ≤ n * L_B := Nat.mul_le_mul_right _ (by omega)
        have h2 : 8 * col * L_B + 8 * L_B = 8 * ((col + 1) * L_B) := by ring
        omega
      have hdisj_c : rowPtr + 8 * c_idx * L_B + 8 * L_B ≤ rowPtr + 8 * col * L_B := by
        have h1 : (c_idx + 1) * L_B ≤ col * L_B := Nat.mul_le_mul_right _ (by omega)
        have h2 : 8 * c_idx * L_B + 8 * L_B = 8 * ((c_idx + 1) * L_B) := by ring
        have h3 : 8 * col * L_B = 8 * (col * L_B) := by ring
        omega
      have hgs : getS u8 (rowPtr + 8 * col * L_B) L_B = getS st (rowPtr + 8 * col * L_B) L_B := by
        calc getS u8 _ L_B = getS u5 _ L_B := getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm8_u, hm7_u, hm6_u]
          _ = getS u4 _ L_B := hmem5.getS_eq hlt_col (Or.inr hdisj_c)
          _ = getS st _ L_B := getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm4_u, hm3_u, hm2_u, hm1_u]
      rw [hgs]; exact hrem_k col (by omega) hcol2
  obtain ⟨s2, rloop, hmem_loop, _, hpc2, _, hx14_2, _, hx16_2, _, hcs2, hdone2, _⟩ :=
    GuardedRunsLe.loop_down (R := fun a b => MemOnlyIn a b rowPtr (rowPtr + 8 * (n * L_B)))
      (fun st => MemOnlyIn.refl st _ _) (fun _ _ _ => MemOnlyIn.trans) hstep n t4 h0
  obtain ⟨s3, r3, hp3_f, hm3_f, hr3_f⟩ :=
    step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc2) hpc2
      (by rw [hx16_2, getReg_x0]) (pcAt_br (libBase + OFF_ROWNEG) (by omega) (by decide) (by decide))
  obtain ⟨s4, r4, hp4_f, hm4_f, hx1_4, hr4_f⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hp3_f) hp3_f (by decide)
  obtain ⟨sf, r5, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hp4_f) hp4_f
      (by rw [hx1_4, hr3_f .x14, hx14_2]) hret
  have hrun := ((GuardedRunsLe.of_exact hpre).thenDo rloop).thenDo
    (GuardedRunsLe.of_exact ((r3.thenDo r4).thenDo r5))
  refine ⟨sf, hrun.mono (by omega) (by omega), hpcf, fun r hcs => ?_,
    ((MemOnlyIn.of_mem_eq hm4_eq _ _).trans hmem_loop).trans (MemOnlyIn.of_mem_eq (by rw [hmf, hm4_f, hm3_f]) _ _),
    fun col hcol => ?_⟩
  · rcases eq_or_ne r .x1 with rfl | hne1
    · rw [hrf .x1, hx1_4, hr3_f .x14, hx14_2, hra]
    · rw [hrf r, hr4_f r hne1, hr3_f r, hcs2 r hcs hne1]
  · rw [show getS sf (rowPtr + 8 * col * L_B) L_B = getS s2 (rowPtr + 8 * col * L_B) L_B from
      getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf, hm4_f, hm3_f]]
    exact hdone2 col (by omega)


end Compressor.Adapters
