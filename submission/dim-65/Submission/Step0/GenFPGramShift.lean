import Submission.Common.BigIntLeaf
import Submission.Common.BigIntCmp
import Submission.Common.BigIntMul
import Submission.Common.BigIntIsqrt
import Submission.Step0.Step0Sar
import Submission.Step0.Step0DivS
import Submission.Step0.Step0Layout

/-!
# Shared Relocatable Leaf-Base Bundle & Shifted `FP_L_B = 4` Gram Dot Product (`GenFPGramShift`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(myBase : Nat)`,
preserving `IsCalleeSaved`, zero hardcoded PCs, zero bare `by simp`:
1. `Step0LeafBases` & `Step0LeafBases.SlicesOk`: unified relocatable code-base bundle for all 15
   verified BigInt leaves (`Common/*`, `Step0Shift`, `Step0Sar`, `Step0DivU`, `Step0DivS`),
   eliminating per-call `SliceAt`/`JAL`-reach boilerplate across `GenFPChol`, `GenFPLLL`,
   `GenFPEnum`, `GenFPDualEuclid`, `S8Svp28`, and `Step0Run`.
2. Signed `getS` algebra helpers for `biAdd`, `biSub`, and safe low-limb truncation.
3. `fpGramShiftCode` (60 instrs): computes exact shifted Gram dot product of two `FP_L_B = 4`-limb
   rows `rowA[0..k-1]`, `rowB[0..k-1]` (`1 ≤ k ≤ 65`):
   `getS sf outPtr 14 = (∑ c < k, getS s0 (rowA + 32*c) 4 * getS s0 (rowB + 32*c) 4) * 2^(384 - sh2)`
   for ANY `0 ≤ sh2 ≤ 384` (exact, ZERO Gram truncation error for BOTH Step 0 `sh2 = 0` AND
   Step 1 `p · B_0` `sh2 = 2 * s_p ≤ 238`, `S11 + B4`!).
-/

set_option autoImplicit false

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

-- =====================================================================
-- Section 1: Unified Relocatable Leaf-Base Bundle (`Step0LeafBases`)
-- =====================================================================

/-- Instruction-index base addresses for all 15 verified BigInt leaf/division routines. -/
structure Step0LeafBases where
  bZero  : Nat
  bCopy  : Nat
  bAdd   : Nat
  bSub   : Nat
  bNeg   : Nat
  bCmpU  : Nat
  bCmpS  : Nat
  bMulU  : Nat
  bMulS  : Nat
  bIsqrt : Nat
  bSext  : Nat
  bShlW  : Nat
  bSar   : Nat
  bDivU  : Nat
  bDivS  : Nat

/-- All 15 leaf routines are present in `image` at their respective bases and lie inside `[0, 2^17)`
so every `JAL` between any two routines in `[0, 2^17)` is unconditionally in signed 21-bit reach! -/
structure Step0LeafBases.SlicesOk (B : Step0LeafBases) (image : Image) : Prop where
  hZero  : SliceAt image B.bZero  biZeroCode
  hCopy  : SliceAt image B.bCopy  biCopyCode
  hAdd   : SliceAt image B.bAdd   biAddCode
  hSub   : SliceAt image B.bSub   biSubCode
  hNeg   : SliceAt image B.bNeg   biNegCode
  hCmpU  : SliceAt image B.bCmpU  biCmpUCode
  hCmpS  : SliceAt image B.bCmpS  biCmpSCode
  hMulU  : SliceAt image B.bMulU  biMulUCode
  hMulS  : SliceAt image B.bMulS  biMulSCode
  hIsqrt : SliceAt image B.bIsqrt biIsqrtCode
  hSext  : SliceAt image B.bSext  biSextCode
  hShlW  : SliceAt image B.bShlW  biShlWordsCode
  hSar   : SliceAt image B.bSar   biSarBitsCode
  hDivU  : SliceAt image B.bDivU  biDivUCode
  hDivS  : SliceAt image B.bDivS  (biDivFloorSCode B.bDivS B.bDivU B.bNeg)
  hbZero : B.bZero < 2 ^ 17
  hbCopy : B.bCopy < 2 ^ 17
  hbAdd  : B.bAdd  < 2 ^ 17
  hbSub  : B.bSub  < 2 ^ 17
  hbNeg  : B.bNeg  < 2 ^ 17
  hbCmpU : B.bCmpU < 2 ^ 17
  hbCmpS : B.bCmpS < 2 ^ 17
  hbMulU : B.bMulU < 2 ^ 17
  hbMulS : B.bMulS < 2 ^ 17
  hbIsq  : B.bIsqrt < 2 ^ 17
  hbSext : B.bSext < 2 ^ 17
  hbShlW : B.bShlW < 2 ^ 17
  hbSar  : B.bSar  < 2 ^ 17
  hbDivU : B.bDivU < 2 ^ 17
  hbDivS : B.bDivS + 56 < 2 ^ 17

/-- Universal `JAL` target helper for any two indices `< 2^17`. -/
theorem pcAt_jl_small {fromIdx toIdx : Nat} (hf : fromIdx < 2 ^ 17) (ht : toIdx < 2 ^ 17) :
    pcAt fromIdx + signExtend21 (relJalOff fromIdx toIdx) = pcAt toIdx := by
  have h := pcAt_add_signExtend21_rel (base := 0) (fromIdx := fromIdx) (toIdx := toIdx) (by omega) (by omega)
  simpa only [Nat.zero_add] using h

theorem ret_lt_pow64_of_small {ret : Nat} (h : ret < 2 ^ 17) : 0x1000 + 4 * ret < 2 ^ 64 := by
  omega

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

private theorem isCalleeSaved_isNotTemp {r : Reg} (h : IsCalleeSaved r) : IsNotTemp r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- =====================================================================
-- Section 2: Signed Multi-Limb Add, Sub, and Safe Truncation Helpers
-- =====================================================================

/-- Exact signed addition from `biAdd_spec` whenever the sum lies in `[-2^(64*L-1), 2^(64*L-1))`. -/
theorem getS_add_of_biAdd {s s' : State} {dst pa pb L cout : Nat} (hL : 0 < L)
    (hsum : getU s' dst L + cout * 2 ^ (64 * L) = getU s pa L + getU s pb L)
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L + getS s pb L)
    (hhi : getS s pa L + getS s pb L < (2 ^ (64 * L - 1) : Int)) :
    getS s' dst L = getS s pa L + getS s pb L := by
  refine getS_of_getU_mod hL hlo hhi ?_
  have ha := getS_eq_getU_sub_sign s pa L hL
  have hb := getS_eq_getU_sub_sign s pb L hL
  have hsumZ : (getU s' dst L : Int) + (cout : Int) * (2 ^ (64 * L) : Int) =
      (getU s pa L : Int) + (getU s pb L : Int) := by exact_mod_cast hsum
  have hmod_a : ((getU s pa L : Int) - getS s pa L) % (2 ^ (64 * L) : Int) = 0 := by
    rw [ha]; split_ifs <;> simp only [sub_sub_cancel, Int.zero_emod, Int.emod_self]
  have hmod_b : ((getU s pb L : Int) - getS s pb L) % (2 ^ (64 * L) : Int) = 0 := by
    rw [hb]; split_ifs <;> simp only [sub_sub_cancel, Int.zero_emod, Int.emod_self]
  obtain ⟨qa, hqa⟩ := Int.dvd_of_emod_eq_zero hmod_a
  obtain ⟨qb, hqb⟩ := Int.dvd_of_emod_eq_zero hmod_b
  have hdiff : (getU s' dst L : Int) - (getS s pa L + getS s pb L) =
      (2 ^ (64 * L) : Int) * (qa + qb - (cout : Int)) := by linarith
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by rw [hdiff, Int.mul_emod_right])

/-- Exact signed subtraction from `biSub_spec` whenever the difference lies in `[-2^(64*L-1), 2^(64*L-1))`. -/
theorem getS_sub_of_biSub {s s' : State} {dst pa pb L bout : Nat} (hL : 0 < L)
    (hdiff_u : getU s' dst L + getU s pb L = getU s pa L + bout * 2 ^ (64 * L))
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L - getS s pb L)
    (hhi : getS s pa L - getS s pb L < (2 ^ (64 * L - 1) : Int)) :
    getS s' dst L = getS s pa L - getS s pb L := by
  refine getS_of_getU_mod hL hlo hhi ?_
  have ha := getS_eq_getU_sub_sign s pa L hL
  have hb := getS_eq_getU_sub_sign s pb L hL
  have hdZ : (getU s' dst L : Int) + (getU s pb L : Int) =
      (getU s pa L : Int) + (bout : Int) * (2 ^ (64 * L) : Int) := by exact_mod_cast hdiff_u
  have hmod_a : ((getU s pa L : Int) - getS s pa L) % (2 ^ (64 * L) : Int) = 0 := by
    rw [ha]; split_ifs <;> simp only [sub_sub_cancel, Int.zero_emod, Int.emod_self]
  have hmod_b : ((getU s pb L : Int) - getS s pb L) % (2 ^ (64 * L) : Int) = 0 := by
    rw [hb]; split_ifs <;> simp only [sub_sub_cancel, Int.zero_emod, Int.emod_self]
  obtain ⟨qa, hqa⟩ := Int.dvd_of_emod_eq_zero hmod_a
  obtain ⟨qb, hqb⟩ := Int.dvd_of_emod_eq_zero hmod_b
  have hdiff : (getU s' dst L : Int) - (getS s pa L - getS s pb L) =
      (2 ^ (64 * L) : Int) * (qa - qb + (bout : Int)) := by linarith
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by rw [hdiff, Int.mul_emod_right])

/-- Truncating an `L2`-limb signed value down to `L1` limbs (`0 < L1 ≤ L2`) preserves `getS`
whenever the value fits in `[-2^(64*L1-1), 2^(64*L1-1))`. -/
theorem getS_trunc_eq {s s' : State} {dst src L1 L2 : Nat}
    (h1 : 0 < L1) (h12 : L1 ≤ L2)
    (hcopy : ∀ i < L1, rdW s' (dst + 8 * i) = rdW s (src + 8 * i))
    (hlo : -(2 ^ (64 * L1 - 1) : Int) ≤ getS s src L2)
    (hhi : getS s src L2 < (2 ^ (64 * L1 - 1) : Int)) :
    getS s' dst L1 = getS s src L2 := by
  refine getS_of_getU_mod h1 hlo hhi ?_
  have hlow : getU s' dst L1 = getU s src L1 := by
    unfold getU; exact Finset.sum_congr rfl fun i hi => by rw [hcopy i (Finset.mem_range.mp hi)]
  have hsp := getU_split_at s src L2 L1 h12
  have hs := getS_eq_getU_sub_sign s src L2 (by omega)
  have h2pow : (2 ^ (64 * L2) : Int) = (2 ^ (64 * L1) : Int) * (2 ^ (64 * (L2 - L1)) : Int) := by
    rw [← pow_add, show 64 * L1 + 64 * (L2 - L1) = 64 * L2 by omega]
  have hspZ : (getU s src L2 : Int) = (getU s src L1 : Int) +
      (getU s (src + 8 * L1) (L2 - L1) : Int) * (2 ^ (64 * L1) : Int) := by exact_mod_cast hsp
  rw [hlow, hs]
  split_ifs
  · have : (getU s src L1 : Int) - ((getU s src L2 : Int) - 0) =
        (2 ^ (64 * L1) : Int) * (-(getU s (src + 8 * L1) (L2 - L1) : Int)) := by linarith
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by rw [this, Int.mul_emod_right])
  · have : (getU s src L1 : Int) - ((getU s src L2 : Int) - (2 ^ (64 * L2) : Int)) =
        (2 ^ (64 * L1) : Int) * ((2 ^ (64 * (L2 - L1)) : Int) - (getU s (src + 8 * L1) (L2 - L1) : Int)) := by
      rw [h2pow]; linarith
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by rw [this, Int.mul_emod_right])

/-- `getS` of a zeroed buffer is `0`. -/
theorem getS_eq_zero_of_getU_zero {s : State} {ptr L : Nat} (hL : 0 < L) (hz : getU s ptr L = 0) :
    getS s ptr L = 0 := by
  have h0 : rdW s (ptr + 8 * (L - 1)) = 0#64 := (getU_eq_zero_iff s ptr L).mp hz (L - 1) (by omega)
  rw [getS_eq_getU_sub_sign s ptr L hL, h0, show (0#64).toNat = 0 from rfl,
      show (if 0 < 2 ^ 63 then (0 : Int) else (2 ^ (64 * L) : Int)) = 0 from rfl, hz]; rfl

-- =====================================================================
-- Section 3: Relocatable `fpGramShiftCode` (60 instrs)
-- =====================================================================

/-- Exact `FP_L_B = 4` Gram inner product of two `k`-coordinate rows `rowA, rowB`. -/
def rowGram4 (s : State) (rowA rowB k : Nat) : Int :=
  ∑ c ∈ Finset.range k, getS s (rowA + 32 * c) 4 * getS s (rowB + 32 * c) 4

/-- Relocatable `fpGramShiftCode` (60 instrs): computes exact shifted Gram dot product
`getS sf outPtr 14 = rowGram4 s0 rowA rowB k * 2^(384 - sh2)` (`0 ≤ sh2 ≤ 384`).
Args: `x10 = outPtr[14]`, `x11 = rowA[4*k]`, `x12 = rowB[4*k]`, `x13 = k` (`1 ≤ k ≤ 65`),
`x14 = sh2` (`= 2 * s_p`, `0 ≤ sh2 ≤ 384`), `x15 = work[41]` (scratch: `work[0..7]` save area,
`work[8..16]` 9-limb `acc`, `work[17..25]` 9-limb `prod`, `work[26..40]` 15-limb `shifted`),
`ra = pcAt ret`. Preserves ALL `IsCalleeSaved`! -/
def fpGramShiftCode (myBase : Nat) (B : Step0LeafBases) : List Instruction :=
  -- Save x1, x18..x24 at work[0..7] (0..13)
  [ .base (.SD   .x15 .x1  (0 : BitVec 12))          -- 0:  work[0] = ra
  , .base (.SD   .x15 .x18 (8 : BitVec 12))          -- 1:  work[1] = x18
  , .base (.SD   .x15 .x19 (16 : BitVec 12))         -- 2:  work[2] = x19
  , .base (.SD   .x15 .x20 (24 : BitVec 12))         -- 3:  work[3] = x20
  , .base (.SD   .x15 .x21 (32 : BitVec 12))         -- 4:  work[4] = x21
  , .base (.SD   .x15 .x22 (40 : BitVec 12))         -- 5:  work[5] = x22
  , .base (.SD   .x15 .x23 (48 : BitVec 12))         -- 6:  work[6] = x23
  , .base (.SD   .x15 .x24 (56 : BitVec 12))         -- 7:  work[7] = x24
  , .base (.ADDI .x18 .x15 (0 : BitVec 12))          -- 8:  x18 = work
  , .base (.ADDI .x19 .x10 (0 : BitVec 12))          -- 9:  x19 = outPtr
  , .base (.ADDI .x20 .x11 (0 : BitVec 12))          -- 10: x20 = rowA
  , .base (.ADDI .x21 .x12 (0 : BitVec 12))          -- 11: x21 = rowB
  , .base (.ADDI .x22 .x13 (0 : BitVec 12))          -- 12: x22 = k
  , .base (.ADDI .x23 .x14 (0 : BitVec 12))          -- 13: x23 = sh2
  -- Zero acc = work + 64 (9 limbs) (14..16)
  , .base (.ADDI .x10 .x18 (64 : BitVec 12))         -- 14: acc
  , .base (.ADDI .x11 .x0  (9 : BitVec 12))          -- 15: L = 9
  , .base (.JAL  .x1  (relJalOff (myBase + 16) B.bZero)) -- 16: biZero(acc, 9)
  -- Loop c = 0 .. k - 1 (17..36)
  , .base (.ADDI .x24 .x0  (0 : BitVec 12))          -- 17: c = 0
  , .base (.BGEU .x24 .x22 (relBranchOff 18 37))     -- 18: if c >= k goto 37
  -- prod[0..7] = biMulS(rowA + 32*c, rowB + 32*c, 4) (19..24)
  , .base (.SLLI .x5  .x24 (5 : BitVec 6))           -- 19: 32 * c
  , .base (.ADDI .x10 .x18 (136 : BitVec 12))        -- 20: prod = work + 136
  , .base (.ADD  .x11 .x20 .x5)                      -- 21: rowA + 32*c
  , .base (.ADD  .x12 .x21 .x5)                      -- 22: rowB + 32*c
  , .base (.ADDI .x13 .x0  (4 : BitVec 12))          -- 23: L = 4
  , .base (.JAL  .x1  (relJalOff (myBase + 24) B.bMulS)) -- 24: biMulS
  -- Sign-extend prod 8 → 9 limbs in-place (25..29)
  , .base (.ADDI .x10 .x18 (136 : BitVec 12))        -- 25: prod
  , .base (.ADDI .x11 .x18 (136 : BitVec 12))        -- 26: prod
  , .base (.ADDI .x12 .x0  (8 : BitVec 12))          -- 27: L1 = 8
  , .base (.ADDI .x13 .x0  (9 : BitVec 12))          -- 28: L2 = 9
  , .base (.JAL  .x1  (relJalOff (myBase + 29) B.bSext)) -- 29: biSext
  -- acc += prod (9 limbs in-place) (30..36)
  , .base (.ADDI .x10 .x18 (64 : BitVec 12))         -- 30: acc
  , .base (.ADDI .x11 .x18 (64 : BitVec 12))         -- 31: acc
  , .base (.ADDI .x12 .x18 (136 : BitVec 12))        -- 32: prod
  , .base (.ADDI .x13 .x0  (9 : BitVec 12))          -- 33: L = 9
  , .base (.JAL  .x1  (relJalOff (myBase + 34) B.bAdd))  -- 34: biAdd
  , .base (.ADDI .x24 .x24 (1 : BitVec 12))          -- 35: c++
  , .base (.JAL  .x0  (relJalOff 36 18))             -- 36: goto 18
  -- shifted[0..14] = acc << 384 (6 words) (37..41)
  , .base (.ADDI .x10 .x18 (208 : BitVec 12))        -- 37: shifted = work + 208
  , .base (.ADDI .x11 .x18 (64 : BitVec 12))         -- 38: acc
  , .base (.ADDI .x12 .x0  (9 : BitVec 12))          -- 39: L = 9
  , .base (.ADDI .x13 .x0  (6 : BitVec 12))          -- 40: W = 6
  , .base (.JAL  .x1  (relJalOff (myBase + 41) B.bShlW)) -- 41: biShlWords
  -- shifted >>= sh2 (in-place, 15 limbs) (42..46)
  , .base (.ADDI .x10 .x18 (208 : BitVec 12))        -- 42: shifted
  , .base (.ADDI .x11 .x18 (208 : BitVec 12))        -- 43: shifted
  , .base (.ADDI .x12 .x0  (15 : BitVec 12))         -- 44: L = 15
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))          -- 45: sh2
  , .base (.JAL  .x1  (relJalOff (myBase + 46) B.bSar))  -- 46: biSarBits
  -- Copy low 14 limbs from shifted to outPtr (47..50)
  , .base (.ADDI .x10 .x19 (0 : BitVec 12))          -- 47: outPtr
  , .base (.ADDI .x11 .x18 (208 : BitVec 12))        -- 48: shifted
  , .base (.ADDI .x12 .x0  (14 : BitVec 12))         -- 49: L = 14
  , .base (.JAL  .x1  (relJalOff (myBase + 50) B.bCopy)) -- 50: biCopy
  -- Epilogue: restore x1, x18..x24 & ret (51..59)
  , .base (.LD   .x1  .x18 (0 : BitVec 12))          -- 51: ra = work[0]
  , .base (.LD   .x24 .x18 (56 : BitVec 12))         -- 52: x24 = work[7]
  , .base (.LD   .x23 .x18 (48 : BitVec 12))         -- 53: x23 = work[6]
  , .base (.LD   .x22 .x18 (40 : BitVec 12))         -- 54: x22 = work[5]
  , .base (.LD   .x21 .x18 (32 : BitVec 12))         -- 55: x21 = work[4]
  , .base (.LD   .x20 .x18 (24 : BitVec 12))         -- 56: x20 = work[3]
  , .base (.LD   .x19 .x18 (16 : BitVec 12))         -- 57: x19 = work[2]
  , .base (.LD   .x18 .x18 (8 : BitVec 12))          -- 58: x18 = work[1]
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 59: ret
  ]

theorem fpGramShiftCode_len (myBase : Nat) (B : Step0LeafBases) :
    (fpGramShiftCode myBase B).length = 60 := rfl

private theorem slli5_eq_mul32 {n : Nat} (hn : n < 2 ^ 59) :
    BitVec.ofNat 64 n <<< (5 : BitVec 6).toNat = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
      show (5 : BitVec 6).toNat = 5 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Helper: one coordinate MAC iteration `c → c + 1` of `fpGramShiftCode` (offsets 18..36). -/
private theorem fpGramShift_iter_step {regions : MemoryRegions} {image : Image}
    {myBase outPtr rowA rowB k sh2 work c : Nat} {B : Step0LeafBases} {s0 st : State}
    (hslice : SliceAt image myBase (fpGramShiftCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 60 < 2 ^ 17)
    (hrowA : BufOk regions image rowA (4 * k) false)
    (hrowB : BufOk regions image rowB (4 * k) false)
    (hwork : BufOk regions image work 41 true)
    (hdisj_wa : work + 328 ≤ rowA ∨ rowA + 32 * k ≤ work)
    (hdisj_wb : work + 328 ≤ rowB ∨ rowB + 32 * k ≤ work)
    (hk65 : k ≤ 65) (hc : c < k)
    (hpc : st.pc = pcAt (myBase + 18))
    (hx18 : st.getReg .x18 = BitVec.ofNat 64 work)
    (hx19 : st.getReg .x19 = BitVec.ofNat 64 outPtr)
    (hx20 : st.getReg .x20 = BitVec.ofNat 64 rowA)
    (hx21 : st.getReg .x21 = BitVec.ofNat 64 rowB)
    (hx22 : st.getReg .x22 = BitVec.ofNat 64 k)
    (hx23 : st.getReg .x23 = BitVec.ofNat 64 sh2)
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 c)
    (hmem : MemOnlyIn s0 st (work + 64) (work + 208))
    (hacc : getS st (work + 64) 9 = rowGram4 s0 rowA rowB c) :
    ∃ st' : State, GuardedRunsLe regions image st st' 850 850 ∧
      st'.pc = pcAt (myBase + 18) ∧
      st'.getReg .x18 = BitVec.ofNat 64 work ∧
      st'.getReg .x19 = BitVec.ofNat 64 outPtr ∧
      st'.getReg .x20 = BitVec.ofNat 64 rowA ∧
      st'.getReg .x21 = BitVec.ofNat 64 rowB ∧
      st'.getReg .x22 = BitVec.ofNat 64 k ∧
      st'.getReg .x23 = BitVec.ofNat 64 sh2 ∧
      st'.getReg .x24 = BitVec.ofNat 64 (c + 1) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → st'.getReg r = st.getReg r) ∧
      MemOnlyIn s0 st' (work + 64) (work + 208) ∧
      getS st' (work + 64) 9 = rowGram4 s0 rowA rowB (c + 1) := by
  have hwork_lt := hwork.lt_pow64
  have hrowA_lt := hrowA.lt_pow64
  have hrowB_lt := hrowB.lt_pow64
  have hlt : (st.getReg .x24).toNat < (st.getReg .x22).toNat := by
    rw [hx24, hx22, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hc
  -- 18..24: setup + JAL biMulS
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by rw [fpGramShiftCode_len]; decide) hpc) hpc hlt
  obtain ⟨t2, rt2, hpct2, hmt2, hx5_2, hrt2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by rw [fpGramShiftCode_len]; decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx10_3, hrt3⟩ :=
    step_addi_nat_ex (regions := regions) (off := 136) (fetch_of_slice hslice (k := 20) (by rw [fpGramShiftCode_len]; decide) hpct2) hpct2
      (by decide) ((hrt2 .x18 (by decide)).trans ((hrt1 .x18).trans hx18)) (by decide)
  obtain ⟨t4, rt4, hpct4, hmt4, hx11_4, hrt4⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by rw [fpGramShiftCode_len]; decide) hpct3) hpct3 (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx12_5, hrt5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by rw [fpGramShiftCode_len]; decide) hpct4) hpct4 (by decide)
  obtain ⟨t6, rt6, hpct6, hmt6, hx13_6, hrt6⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by rw [fpGramShiftCode_len]; decide) hpct5) hpct5 (by decide)
  obtain ⟨tm0, rjm, hpc_m0, hm_m0, hx1_m0, hr_m0⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by rw [fpGramShiftCode_len]; decide) hpct6) hpct6
      (pcAt_jl_small (by omega) hB.hbMulS) (by decide)
  have h5_2 : t2.getReg .x5 = BitVec.ofNat 64 (32 * c) := by
    rw [hx5_2, hrt1 .x24, hx24]; exact slli5_eq_mul32 (by omega)
  have h11_4 : t4.getReg .x11 = BitVec.ofNat 64 (rowA + 32 * c) := by
    rw [hx11_4, hrt3 .x20 (by decide), hrt2 .x20 (by decide), hrt1 .x20, hx20,
        hrt3 .x5 (by decide), h5_2, bv64_add]
  have h12_5 : t5.getReg .x12 = BitVec.ofNat 64 (rowB + 32 * c) := by
    rw [hx12_5, hrt4 .x21 (by decide), hrt3 .x21 (by decide), hrt2 .x21 (by decide), hrt1 .x21, hx21,
        hrt4 .x5 (by decide), hrt3 .x5 (by decide), h5_2, bv64_add]
  have hprod8 : BufOk regions image (work + 136) 8 true := by
    have h := hwork.sub (off := 17) (n := 8) (by omega)
    simpa only [show work + 8 * 17 = work + 136 by omega] using h
  have hprod9 : BufOk regions image (work + 136) 9 true := by
    have h := hwork.sub (off := 17) (n := 9) (by omega)
    simpa only [show work + 8 * 17 = work + 136 by omega] using h
  have hacc9 : BufOk regions image (work + 64) 9 true := by
    have h := hwork.sub (off := 8) (n := 9) (by omega)
    simpa only [show work + 8 * 8 = work + 64 by omega] using h
  have hA4 : BufOk regions image (rowA + 32 * c) 4 false := by
    have h := hrowA.sub (off := 4 * c) (n := 4) (by omega)
    simpa only [show rowA + 8 * (4 * c) = rowA + 32 * c by omega] using h
  have hB4 : BufOk regions image (rowB + 32 * c) 4 false := by
    have h := hrowB.sub (off := 4 * c) (n := 4) (by omega)
    simpa only [show rowB + 8 * (4 * c) = rowB + 32 * c by omega] using h
  have hmm0 : tm0.mem = st.mem :=
    hm_m0.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))))
  have hcs_m0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → tm0.getReg r = st.getReg r := fun r hcs h1 =>
    (hr_m0 r h1).trans ((hrt6 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
      ((hrt5 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        ((hrt4 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
          ((hrt3 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
            ((hrt2 r (isCalleeSaved_isNotTemp hcs).1).trans (hrt1 r))))))
  obtain ⟨u1, rmul, hpcu1, hreg_u1, hmem_u1, hmul_val⟩ :=
    biMulS_spec hB.hMulS hprod8 hA4 hB4
      (by rcases hdisj_wa with h | h <;> omega) (by rcases hdisj_wb with h | h <;> omega)
      (by decide) (by decide) (ret_lt_pow64_of_small (by omega)) hpc_m0 hx1_m0
      ((hr_m0 .x10 (by decide)).trans ((hrt6 .x10 (by decide)).trans ((hrt5 .x10 (by decide)).trans
        ((hrt4 .x10 (by decide)).trans hx10_3))))
      ((hr_m0 .x11 (by decide)).trans ((hrt6 .x11 (by decide)).trans ((hrt5 .x11 (by decide)).trans h11_4)))
      ((hr_m0 .x12 (by decide)).trans ((hrt6 .x12 (by decide)).trans h12_5))
      ((hr_m0 .x13 (by decide)).trans (hx13_6.trans (by decide)))
  have hcs_u1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → u1.getReg r = st.getReg r := fun r hcs h1 =>
    (hreg_u1 r (Or.inl hcs)).trans (hcs_m0 r hcs h1)
  -- 25..29: biSext(prod, prod, 8, 9)
  obtain ⟨p1, rp1, hpcp1, hmp1, hx10_p1, hrp1⟩ :=
    step_addi_nat_ex (regions := regions) (off := 136) (fetch_of_slice hslice (k := 25) (by rw [fpGramShiftCode_len]; decide) hpcu1) hpcu1
      (by decide) ((hcs_u1 .x18 (by decide) (by decide)).trans hx18) (by decide)
  obtain ⟨p2, rp2, hpcp2, hmp2, hx11_p2, hrp2⟩ :=
    step_addi_nat_ex (regions := regions) (off := 136) (fetch_of_slice hslice (k := 26) (by rw [fpGramShiftCode_len]; decide) hpcp1) hpcp1
      (by decide) ((hrp1 .x18 (by decide)).trans ((hcs_u1 .x18 (by decide) (by decide)).trans hx18)) (by decide)
  obtain ⟨p3, rp3, hpcp3, hmp3, hx12_p3, hrp3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by rw [fpGramShiftCode_len]; decide) hpcp2) hpcp2 (by decide)
  obtain ⟨p4, rp4, hpcp4, hmp4, hx13_p4, hrp4⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by rw [fpGramShiftCode_len]; decide) hpcp3) hpcp3 (by decide)
  obtain ⟨ps0, rjs, hpc_s0, hm_s0, hx1_s0, hr_s0⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by rw [fpGramShiftCode_len]; decide) hpcp4) hpcp4
      (pcAt_jl_small (by omega) hB.hbSext) (by decide)
  have hms0 : ps0.mem = u1.mem := hm_s0.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1)))
  have hcs_s0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → ps0.getReg r = st.getReg r := fun r hcs h1 =>
    (hr_s0 r h1).trans ((hrp4 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
      ((hrp3 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        ((hrp2 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
          ((hrp1 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
            (hcs_u1 r hcs h1)))))
  obtain ⟨u2, rsext, hpcu2, hmem_u2, hreg_u2, hsext_val⟩ :=
    biSext_spec hB.hSext hprod9 hprod8.toRead (by decide) (by decide) (by decide) (Or.inl rfl)
      (ret_lt_pow64_of_small (by omega)) hpc_s0 hx1_s0
      ((hr_s0 .x10 (by decide)).trans ((hrp4 .x10 (by decide)).trans ((hrp3 .x10 (by decide)).trans
        ((hrp2 .x10 (by decide)).trans hx10_p1))))
      ((hr_s0 .x11 (by decide)).trans ((hrp4 .x11 (by decide)).trans ((hrp3 .x11 (by decide)).trans hx11_p2)))
      ((hr_s0 .x12 (by decide)).trans ((hrp4 .x12 (by decide)).trans (hx12_p3.trans (by decide))))
      ((hr_s0 .x13 (by decide)).trans (hx13_p4.trans (by decide)))
  have hcs_u2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → u2.getReg r = st.getReg r := fun r hcs h1 =>
    (hreg_u2 r hcs).trans (hcs_s0 r hcs h1)
  -- 30..36: biAdd(acc, acc, prod, 9) + c++ + JAL 18
  obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ :=
    step_addi_nat_ex (regions := regions) (off := 64) (fetch_of_slice hslice (k := 30) (by rw [fpGramShiftCode_len]; decide) hpcu2) hpcu2
      (by decide) ((hcs_u2 .x18 (by decide) (by decide)).trans hx18) (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx11_a2, hra2⟩ :=
    step_addi_nat_ex (regions := regions) (off := 64) (fetch_of_slice hslice (k := 31) (by rw [fpGramShiftCode_len]; decide) hpca1) hpca1
      (by decide) ((hra1 .x18 (by decide)).trans ((hcs_u2 .x18 (by decide) (by decide)).trans hx18)) (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx12_a3, hra3⟩ :=
    step_addi_nat_ex (regions := regions) (off := 136) (fetch_of_slice hslice (k := 32) (by rw [fpGramShiftCode_len]; decide) hpca2) hpca2
      (by decide) ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans
        ((hcs_u2 .x18 (by decide) (by decide)).trans hx18))) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx13_a4, hra4⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by rw [fpGramShiftCode_len]; decide) hpca3) hpca3 (by decide)
  obtain ⟨as0, rja, hpc_a0, hm_a0, hx1_a0, hr_a0⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 34) (by rw [fpGramShiftCode_len]; decide) hpca4) hpca4
      (pcAt_jl_small (by omega) hB.hbAdd) (by decide)
  have hma0 : as0.mem = u2.mem := hm_a0.trans (hma4.trans (hma3.trans (hma2.trans hma1)))
  have hcs_a0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → as0.getReg r = st.getReg r := fun r hcs h1 =>
    (hr_a0 r h1).trans ((hra4 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
      ((hra3 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        ((hra2 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
          ((hra1 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
            (hcs_u2 r hcs h1)))))
  obtain ⟨u3, radd, hpcu3, hreg_u3, hmem_u3, _, hsum_u3⟩ :=
    biAdd_spec hB.hAdd hacc9 hacc9.toRead hprod9.toRead (Or.inl rfl) (Or.inr (Or.inl (by omega)))
      (by decide) (ret_lt_pow64_of_small (by omega)) hpc_a0 hx1_a0
      ((hr_a0 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans
        ((hra2 .x10 (by decide)).trans hx10_a1))))
      ((hr_a0 .x11 (by decide)).trans ((hra4 .x11 (by decide)).trans ((hra3 .x11 (by decide)).trans hx11_a2)))
      ((hr_a0 .x12 (by decide)).trans ((hra4 .x12 (by decide)).trans hx12_a3))
      ((hr_a0 .x13 (by decide)).trans (hx13_a4.trans (by decide)))
  obtain ⟨u4, r35, hpcu4, hmu4, hx24_4, hru4⟩ :=
    step_addi_nat_ex (regions := regions) (off := 1) (fetch_of_slice hslice (k := 35) (by rw [fpGramShiftCode_len]; decide) hpcu3) hpcu3
      (by decide) ((hreg_u3 .x24 (by decide)).trans ((hcs_a0 .x24 (by decide) (by decide)).trans hx24)) (by decide)
  obtain ⟨sf, r36, hpcf, hmf, hrf⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 36) (by rw [fpGramShiftCode_len]; decide) hpcu4) hpcu4
      (pcAt_jl myBase (by omega) (by decide) (by decide))
  -- Exact signed sum proof (zero overflow because `65 * 2^510 < 2^575`)
  have hprod_as0 : getS as0 (work + 136) 9 = getS s0 (rowA + 32 * c) 4 * getS s0 (rowB + 32 * c) 4 := by
    have h1 : getS as0 (work + 136) 9 = getS u2 (work + 136) 9 :=
      getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma0]
    have h2 : getS ps0 (work + 136) 8 = getS u1 (work + 136) 8 :=
      getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hms0]
    have h3 : getS tm0 (rowA + 32 * c) 4 = getS s0 (rowA + 32 * c) 4 :=
      getS_congr fun j hj => by
        have : rdW tm0 (rowA + 32 * c + 8 * j) = rdW st (rowA + 32 * c + 8 * j) := by
          unfold rdW MachineState.getMem; rw [hmm0]
        rw [this]; exact hmem _ (by omega) (by rcases hdisj_wa with h | h <;> omega)
    have h4 : getS tm0 (rowB + 32 * c) 4 = getS s0 (rowB + 32 * c) 4 :=
      getS_congr fun j hj => by
        have : rdW tm0 (rowB + 32 * c + 8 * j) = rdW st (rowB + 32 * c + 8 * j) := by
          unfold rdW MachineState.getMem; rw [hmm0]
        rw [this]; exact hmem _ (by omega) (by rcases hdisj_wb with h | h <;> omega)
    rw [h1, hsext_val, h2, hmul_val, h3, h4]
  have hacc_as0 : getS as0 (work + 64) 9 = rowGram4 s0 rowA rowB c := by
    rw [← hacc]
    refine getS_congr fun j hj => ?_
    have : rdW as0 (work + 64 + 8 * j) = rdW u2 (work + 64 + 8 * j) := by unfold rdW MachineState.getMem; rw [hma0]
    rw [this, hmem_u2 _ (by omega) (by omega)]
    have : rdW ps0 (work + 64 + 8 * j) = rdW u1 (work + 64 + 8 * j) := by unfold rdW MachineState.getMem; rw [hms0]
    rw [this, hmem_u1 _ (by omega) (by omega)]
    unfold rdW MachineState.getMem; rw [hmm0]
  have hterm_abs : ∀ t, |getS s0 (rowA + 32 * t) 4 * getS s0 (rowB + 32 * t) 4| ≤ (2 : Int) ^ 510 := fun t => by
    have hba := getS_bounds s0 (rowA + 32 * t) 4 (by decide)
    have hbb := getS_bounds s0 (rowB + 32 * t) 4 (by decide)
    have ha' : |getS s0 (rowA + 32 * t) 4| ≤ (2 : Int) ^ 255 := abs_le.mpr ⟨hba.1, hba.2.le⟩
    have hb' : |getS s0 (rowB + 32 * t) 4| ≤ (2 : Int) ^ 255 := abs_le.mpr ⟨hbb.1, hbb.2.le⟩
    rw [abs_mul, show (510 : Nat) = 255 + 255 by decide, pow_add]
    exact mul_le_mul ha' hb' (abs_nonneg _) (pow_nonneg (by decide) _)
  have hsum_abs : |rowGram4 s0 rowA rowB (c + 1)| < (2 : Int) ^ 575 := by
    unfold rowGram4
    have h1 : |∑ t ∈ Finset.range (c + 1), getS s0 (rowA + 32 * t) 4 * getS s0 (rowB + 32 * t) 4| ≤
        ∑ _t ∈ Finset.range (c + 1), (2 : Int) ^ 510 :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => hterm_abs t)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hc65 : ((c + 1 : Nat) : Int) < (2 : Int) ^ 65 := by
      have : c + 1 < 2 ^ 65 := by omega
      exact_mod_cast this
    have hmul : ((c + 1 : Nat) : Int) * (2 : Int) ^ 510 < (2 : Int) ^ 65 * (2 : Int) ^ 510 :=
      mul_lt_mul_of_pos_right hc65 (pow_pos (by decide) _)
    rw [← pow_add, show 65 + 510 = 575 by decide] at hmul
    exact lt_of_le_of_lt h1 hmul
  have hrow_succ : rowGram4 s0 rowA rowB (c + 1) =
      rowGram4 s0 rowA rowB c + getS s0 (rowA + 32 * c) 4 * getS s0 (rowB + 32 * c) 4 := by
    unfold rowGram4; exact Finset.sum_range_succ _ c
  have hacc_sf : getS sf (work + 64) 9 = rowGram4 s0 rowA rowB (c + 1) := by
    have hsf3 : getS sf (work + 64) 9 = getS u3 (work + 64) 9 :=
      getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hmu4]
    rw [hsf3]
    have hadd_eq := getS_add_of_biAdd (hL := by decide) hsum_u3
      (by rw [hacc_as0, hprod_as0, ← hrow_succ]; exact (abs_lt.mp hsum_abs).1.le)
      (by rw [hacc_as0, hprod_as0, ← hrow_succ]; exact (abs_lt.mp hsum_abs).2)
    rw [hadd_eq, hacc_as0, hprod_as0, ← hrow_succ]
  have r1 := (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rjm
  have r2 := (((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rjs
  have r3 := (((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo rja
  have rtot := (((((GuardedRunsLe.of_exact r1).thenDo rmul).thenDo
    (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact rsext)).thenDo
    ((GuardedRunsLe.of_exact r3).thenDo radd)).thenDo (GuardedRunsLe.of_exact (r35.thenDo r36))
  have hcs_sf : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → sf.getReg r = st.getReg r := fun r hcs h1 h24 =>
    (hrf r).trans ((hru4 r h24).trans ((hreg_u3 r hcs).trans (hcs_a0 r hcs h1)))
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf,
    (hcs_sf .x18 (by decide) (by decide) (by decide)).trans hx18,
    (hcs_sf .x19 (by decide) (by decide) (by decide)).trans hx19,
    (hcs_sf .x20 (by decide) (by decide) (by decide)).trans hx20,
    (hcs_sf .x21 (by decide) (by decide) (by decide)).trans hx21,
    (hcs_sf .x22 (by decide) (by decide) (by decide)).trans hx22,
    (hcs_sf .x23 (by decide) (by decide) (by decide)).trans hx23,
    (hrf .x24).trans hx24_4, hcs_sf,
    fun addr ha hd => by
      have : rdW sf addr = rdW u3 addr := by unfold rdW MachineState.getMem; rw [hmf, hmu4]
      rw [this, hmem_u3 addr ha (by omega)]
      have : rdW as0 addr = rdW u2 addr := by unfold rdW MachineState.getMem; rw [hma0]
      rw [this, hmem_u2 addr ha (by omega)]
      have : rdW ps0 addr = rdW u1 addr := by unfold rdW MachineState.getMem; rw [hms0]
      rw [this, hmem_u1 addr ha (by omega)]
      have : rdW tm0 addr = rdW st addr := by unfold rdW MachineState.getMem; rw [hmm0]
      rw [this]; exact hmem addr ha hd,
    hacc_sf⟩

/-- Complete relocatable specification of `fpGramShiftCode` (60 instrs, `≤ 850 * k + 600` cycles):
computes exact `getS sf outPtr 14 = rowGram4 s0 rowA rowB k * 2^(384 - sh2)` (ZERO Gram truncation
error for BOTH Step 0 `sh2 = 0` AND Step 1 `p · B_0` `sh2 = 2 * s_p ≤ 238`!), preserving ALL
`IsCalleeSaved` registers! -/
theorem fpGramShift_spec {regions : MemoryRegions} {image : Image}
    {myBase outPtr rowA rowB k sh2 work ret : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image myBase (fpGramShiftCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 60 < 2 ^ 17)
    (hout : BufOk regions image outPtr 14 true)
    (hrowA : BufOk regions image rowA (4 * k) false)
    (hrowB : BufOk regions image rowB (4 * k) false)
    (hwork : BufOk regions image work 41 true)
    (hdisj_ow : outPtr + 112 ≤ work ∨ work + 328 ≤ outPtr)
    (hdisj_wa : work + 328 ≤ rowA ∨ rowA + 32 * k ≤ work)
    (hdisj_wb : work + 328 ≤ rowB ∨ rowB + 32 * k ≤ work)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hsh2 : sh2 ≤ 384)
    (hfit : -(2 ^ 895 : Int) ≤ rowGram4 s0 rowA rowB k * (2 : Int) ^ (384 - sh2) ∧
      rowGram4 s0 rowA rowB k * (2 : Int) ^ (384 - sh2) < (2 ^ 895 : Int))
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 outPtr)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 rowA)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 rowB)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 k)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 sh2)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 work) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (850 * k + 600) (850 * k + 600) ∧
      sf.pc = pcAt ret ∧
      (∀ a, a < 2 ^ 64 → (a + 8 ≤ outPtr ∨ outPtr + 112 ≤ a) →
        (a + 8 ≤ work ∨ work + 328 ≤ a) → rdW sf a = rdW s0 a) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      getS sf outPtr 14 = rowGram4 s0 rowA rowB k * (2 : Int) ^ (384 - sh2) := by
  have hwork_lt := hwork.lt_pow64
  -- Prologue (0..16): save x1, x18..x24 at work[0..7], move args into x18..x23, zero acc
  have hs0 : s0.getReg .x15 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 0) := by
    rw [hx15, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by rw [fpGramShiftCode_len]; decide) hpc) hpc hwork (by omega) hs0
  have hs1 : s1.getReg .x15 + signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 1) := by
    rw [hr1 .x15, hx15, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by rw [fpGramShiftCode_len]; decide) hpc1) hpc1 hwork (by omega) hs1
  have hs2 : s2.getReg .x15 + signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 2) := by
    rw [hr2 .x15, hr1 .x15, hx15, show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide, bv64_add]
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by rw [fpGramShiftCode_len]; decide) hpc2) hpc2 hwork (by omega) hs2
  have hs3 : s3.getReg .x15 + signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 3) := by
    rw [hr3 .x15, hr2 .x15, hr1 .x15, hx15, show signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 24 by decide, bv64_add]
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by rw [fpGramShiftCode_len]; decide) hpc3) hpc3 hwork (by omega) hs3
  have hs4 : s4.getReg .x15 + signExtend12 (32 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 4) := by
    rw [hr4 .x15, hr3 .x15, hr2 .x15, hr1 .x15, hx15, show signExtend12 (32 : BitVec 12) = BitVec.ofNat 64 32 by decide, bv64_add]
  obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by rw [fpGramShiftCode_len]; decide) hpc4) hpc4 hwork (by omega) hs4
  have hs5 : s5.getReg .x15 + signExtend12 (40 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 5) := by
    rw [hr5 .x15, hr4 .x15, hr3 .x15, hr2 .x15, hr1 .x15, hx15, show signExtend12 (40 : BitVec 12) = BitVec.ofNat 64 40 by decide, bv64_add]
  obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by rw [fpGramShiftCode_len]; decide) hpc5) hpc5 hwork (by omega) hs5
  have hs6 : s6.getReg .x15 + signExtend12 (48 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 6) := by
    rw [hr6 .x15, hr5 .x15, hr4 .x15, hr3 .x15, hr2 .x15, hr1 .x15, hx15, show signExtend12 (48 : BitVec 12) = BitVec.ofNat 64 48 by decide, bv64_add]
  obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by rw [fpGramShiftCode_len]; decide) hpc6) hpc6 hwork (by omega) hs6
  have hs7 : s7.getReg .x15 + signExtend12 (56 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 7) := by
    rw [hr7 .x15, hr6 .x15, hr5 .x15, hr4 .x15, hr3 .x15, hr2 .x15, hr1 .x15, hx15, show signExtend12 (56 : BitVec 12) = BitVec.ofNat 64 56 by decide, bv64_add]
  obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by rw [fpGramShiftCode_len]; decide) hpc7) hpc7 hwork (by omega) hs7
  have hreg8 : ∀ r, s8.getReg r = s0.getReg r := fun r =>
    (hr8 r).trans ((hr7 r).trans ((hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r)))))))
  have hmem8_oth : MemOnlyIn s0 s8 work (work + 64) := fun a ha hd => by
    rw [hfr8 a ha (by omega), hfr7 a ha (by omega), hfr6 a ha (by omega), hfr5 a ha (by omega),
        hfr4 a ha (by omega), hfr3 a ha (by omega), hfr2 a ha (by omega), hfr1 a ha (by omega)]
  have hmem8_save :
      rdW s8 (work + 0) = s0.getReg .x1 ∧ rdW s8 (work + 8) = s0.getReg .x18 ∧
      rdW s8 (work + 16) = s0.getReg .x19 ∧ rdW s8 (work + 24) = s0.getReg .x20 ∧
      rdW s8 (work + 32) = s0.getReg .x21 ∧ rdW s8 (work + 40) = s0.getReg .x22 ∧
      rdW s8 (work + 48) = s0.getReg .x23 ∧ rdW s8 (work + 56) = s0.getReg .x24 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfr8 _ (by omega) (by omega), hfr7 _ (by omega) (by omega), hfr6 _ (by omega) (by omega),
          hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega), hfr3 _ (by omega) (by omega),
          hfr2 _ (by omega) (by omega), show work + 0 = work + 8 * 0 by omega, hwr1]
    · rw [hfr8 _ (by omega) (by omega), hfr7 _ (by omega) (by omega), hfr6 _ (by omega) (by omega),
          hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega), hfr3 _ (by omega) (by omega),
          show work + 8 = work + 8 * 1 by omega, hwr2, hr1 .x18]
    · rw [hfr8 _ (by omega) (by omega), hfr7 _ (by omega) (by omega), hfr6 _ (by omega) (by omega),
          hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega),
          show work + 16 = work + 8 * 2 by omega, hwr3, hr2 .x19, hr1 .x19]
    · rw [hfr8 _ (by omega) (by omega), hfr7 _ (by omega) (by omega), hfr6 _ (by omega) (by omega),
          hfr5 _ (by omega) (by omega), show work + 24 = work + 8 * 3 by omega, hwr4, hr3 .x20, hr2 .x20, hr1 .x20]
    · rw [hfr8 _ (by omega) (by omega), hfr7 _ (by omega) (by omega), hfr6 _ (by omega) (by omega),
          show work + 32 = work + 8 * 4 by omega, hwr5, hr4 .x21, hr3 .x21, hr2 .x21, hr1 .x21]
    · rw [hfr8 _ (by omega) (by omega), hfr7 _ (by omega) (by omega),
          show work + 40 = work + 8 * 5 by omega, hwr6, hr5 .x22, hr4 .x22, hr3 .x22, hr2 .x22, hr1 .x22]
    · rw [hfr8 _ (by omega) (by omega), show work + 48 = work + 8 * 6 by omega, hwr7,
          hr6 .x23, hr5 .x23, hr4 .x23, hr3 .x23, hr2 .x23, hr1 .x23]
    · rw [show work + 56 = work + 8 * 7 by omega, hwr8,
          hr7 .x24, hr6 .x24, hr5 .x24, hr4 .x24, hr3 .x24, hr2 .x24, hr1 .x24]
  -- 8..16: move args + JAL biZero(acc, 9)
  obtain ⟨s9, r9, hpc9, hm9, hx18_9, hr9⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by rw [fpGramShiftCode_len]; decide) hpc8) hpc8 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx19_10, hr10⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by rw [fpGramShiftCode_len]; decide) hpc9) hpc9 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx20_11, hr11⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by rw [fpGramShiftCode_len]; decide) hpc10) hpc10 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx21_12, hr12⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by rw [fpGramShiftCode_len]; decide) hpc11) hpc11 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx22_13, hr13⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by rw [fpGramShiftCode_len]; decide) hpc12) hpc12 (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx23_14, hr14⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by rw [fpGramShiftCode_len]; decide) hpc13) hpc13 (by decide)
  have hx18_14 : s14.getReg .x18 = BitVec.ofNat 64 work := by
    rw [hr14 .x18 (by decide), hr13 .x18 (by decide), hr12 .x18 (by decide),
        hr11 .x18 (by decide), hr10 .x18 (by decide), hx18_9, hreg8 .x15, hx15]
  obtain ⟨s15, r15, hpc15, hm15, hx10_15, hr15⟩ :=
    step_addi_nat_ex (regions := regions) (off := 64) (fetch_of_slice hslice (k := 14) (by rw [fpGramShiftCode_len]; decide) hpc14) hpc14
      (by decide) hx18_14 (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx11_16, hr16⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by rw [fpGramShiftCode_len]; decide) hpc15) hpc15 (by decide)
  obtain ⟨sz0, rjz, hpc_z0, hm_z0, hx1_z0, hr_z0⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by rw [fpGramShiftCode_len]; decide) hpc16) hpc16
      (pcAt_jl_small (by omega) hB.hbZero) (by decide)
  have hacc9 : BufOk regions image (work + 64) 9 true := by
    have h := hwork.sub (off := 8) (n := 9) (by omega)
    simpa only [show work + 8 * 8 = work + 64 by omega] using h
  have hsh15 : BufOk regions image (work + 208) 15 true := by
    have h := hwork.sub (off := 26) (n := 15) (by omega)
    simpa only [show work + 8 * 26 = work + 208 by omega] using h
  obtain ⟨s17, rzero, hpc17, hreg17, hmem17, hacc0_u⟩ :=
    biZero_spec hB.hZero hacc9 (by decide) (ret_lt_pow64_of_small (by omega)) hpc_z0 hx1_z0
      ((hr_z0 .x10 (by decide)).trans ((hr16 .x10 (by decide)).trans hx10_15))
      ((hr_z0 .x11 (by decide)).trans (hx11_16.trans (by decide)))
  obtain ⟨s18, r18, hpc18, hm18, hx24_18, hr18⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by rw [fpGramShiftCode_len]; decide) hpc17) hpc17 (by decide)
  rw [sext12_zero] at hx24_18
  have hmz0 : sz0.mem = s8.mem :=
    hm_z0.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans hm9)))))))
  have hcs_18 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
      r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → s18.getReg r = s0.getReg r := fun r hcs h1 h18 h19 h20 h21 h22 h23 h24 =>
    (hr18 r h24).trans ((hreg17 r (isCalleeSaved_isNotTemp hcs)).trans ((hr_z0 r h1).trans
      ((hr16 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        ((hr15 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
          ((hr14 r h23).trans ((hr13 r h22).trans ((hr12 r h21).trans ((hr11 r h20).trans
            ((hr10 r h19).trans ((hr9 r h18).trans (hreg8 r)))))))))))
  -- Loop induction `c = 0 .. k`
  have hloop : ∀ c ≤ k, ∃ sc : State, GuardedRunsLe regions image s18 sc (850 * c) (850 * c) ∧
      sc.pc = pcAt (myBase + 18) ∧
      sc.getReg .x18 = BitVec.ofNat 64 work ∧
      sc.getReg .x19 = BitVec.ofNat 64 outPtr ∧
      sc.getReg .x20 = BitVec.ofNat 64 rowA ∧
      sc.getReg .x21 = BitVec.ofNat 64 rowB ∧
      sc.getReg .x22 = BitVec.ofNat 64 k ∧
      sc.getReg .x23 = BitVec.ofNat 64 sh2 ∧
      sc.getReg .x24 = BitVec.ofNat 64 c ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
        r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → sc.getReg r = s0.getReg r) ∧
      MemOnlyIn s8 sc (work + 64) (work + 208) ∧
      getS sc (work + 64) 9 = rowGram4 s0 rowA rowB c := by
    intro c
    induction c with
    | zero =>
      intro _
      refine ⟨s18, GuardedRunsLe.zero _ _ _, hpc18,
        (hr18 .x18 (by decide)).trans ((hreg17 .x18 (by decide)).trans ((hr_z0 .x18 (by decide)).trans
          ((hr16 .x18 (by decide)).trans ((hr15 .x18 (by decide)).trans hx18_14)))),
        (hr18 .x19 (by decide)).trans ((hreg17 .x19 (by decide)).trans ((hr_z0 .x19 (by decide)).trans
          ((hr16 .x19 (by decide)).trans ((hr15 .x19 (by decide)).trans ((hr14 .x19 (by decide)).trans
            ((hr13 .x19 (by decide)).trans ((hr12 .x19 (by decide)).trans ((hr11 .x19 (by decide)).trans
              (hx19_10.trans ((hr9 .x10 (by decide)).trans ((hreg8 .x10).trans hx10))))))))))),
        (hr18 .x20 (by decide)).trans ((hreg17 .x20 (by decide)).trans ((hr_z0 .x20 (by decide)).trans
          ((hr16 .x20 (by decide)).trans ((hr15 .x20 (by decide)).trans ((hr14 .x20 (by decide)).trans
            ((hr13 .x20 (by decide)).trans ((hr12 .x20 (by decide)).trans
              (hx20_11.trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans ((hreg8 .x11).trans hx11))))))))))),
        (hr18 .x21 (by decide)).trans ((hreg17 .x21 (by decide)).trans ((hr_z0 .x21 (by decide)).trans
          ((hr16 .x21 (by decide)).trans ((hr15 .x21 (by decide)).trans ((hr14 .x21 (by decide)).trans
            ((hr13 .x21 (by decide)).trans (hx21_12.trans ((hr11 .x12 (by decide)).trans
              ((hr10 .x12 (by decide)).trans ((hr9 .x12 (by decide)).trans ((hreg8 .x12).trans hx12))))))))))),
        (hr18 .x22 (by decide)).trans ((hreg17 .x22 (by decide)).trans ((hr_z0 .x22 (by decide)).trans
          ((hr16 .x22 (by decide)).trans ((hr15 .x22 (by decide)).trans ((hr14 .x22 (by decide)).trans
            (hx22_13.trans ((hr12 .x13 (by decide)).trans ((hr11 .x13 (by decide)).trans
              ((hr10 .x13 (by decide)).trans ((hr9 .x13 (by decide)).trans ((hreg8 .x13).trans hx13))))))))))),
        (hr18 .x23 (by decide)).trans ((hreg17 .x23 (by decide)).trans ((hr_z0 .x23 (by decide)).trans
          ((hr16 .x23 (by decide)).trans ((hr15 .x23 (by decide)).trans (hx23_14.trans
            ((hr13 .x14 (by decide)).trans ((hr12 .x14 (by decide)).trans ((hr11 .x14 (by decide)).trans
              ((hr10 .x14 (by decide)).trans ((hr9 .x14 (by decide)).trans ((hreg8 .x14).trans hx14))))))))))),
        hx24_18, hcs_18,
        fun a ha hd => by
          have : rdW s18 a = rdW s17 a := by unfold rdW MachineState.getMem; rw [hm18]
          rw [this, hmem17 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hmz0],
        by
          have : getS s18 (work + 64) 9 = getS s17 (work + 64) 9 :=
            getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm18]
          rw [this, getS_eq_zero_of_getU_zero (by decide) hacc0_u]; rfl⟩
    | succ c ih =>
      intro hc
      obtain ⟨sc, rc, hpcc, h18c, h19c, h20c, h21c, h22c, h23c, h24c, hregc, hmemc, haccc⟩ := ih (by omega)
      have hrg8 : rowGram4 s8 rowA rowB c = rowGram4 s0 rowA rowB c := by
        unfold rowGram4; refine Finset.sum_congr rfl fun t ht => ?_
        have ht' : t < c := Finset.mem_range.mp ht
        have hA := getS_congr (s := s8) (s' := s0) (ptr := rowA + 32 * t) (L := 4) fun j hj =>
          (hmem8_oth _ (by have := hrowA.lt_pow64; omega) (by rcases hdisj_wa with h | h <;> omega)).symm
        have hB' := getS_congr (s := s8) (s' := s0) (ptr := rowB + 32 * t) (L := 4) fun j hj =>
          (hmem8_oth _ (by have := hrowB.lt_pow64; omega) (by rcases hdisj_wb with h | h <;> omega)).symm
        rw [hA, hB']
      have hrg8' : rowGram4 s8 rowA rowB (c + 1) = rowGram4 s0 rowA rowB (c + 1) := by
        unfold rowGram4; refine Finset.sum_congr rfl fun t ht => ?_
        have ht' : t < c + 1 := Finset.mem_range.mp ht
        have hA := getS_congr (s := s8) (s' := s0) (ptr := rowA + 32 * t) (L := 4) fun j hj =>
          (hmem8_oth _ (by have := hrowA.lt_pow64; omega) (by rcases hdisj_wa with h | h <;> omega)).symm
        have hB' := getS_congr (s := s8) (s' := s0) (ptr := rowB + 32 * t) (L := 4) fun j hj =>
          (hmem8_oth _ (by have := hrowB.lt_pow64; omega) (by rcases hdisj_wb with h | h <;> omega)).symm
        rw [hA, hB']
      obtain ⟨sc1, rstep, hpcc1, h18c1, h19c1, h20c1, h21c1, h22c1, h23c1, h24c1, hregc1, hmemc1, haccc1⟩ :=
        fpGramShift_iter_step hslice hB hmy hrowA hrowB hwork hdisj_wa hdisj_wb hk65 (by omega)
          hpcc h18c h19c h20c h21c h22c h23c h24c hmemc (haccc.trans hrg8.symm)
      refine ⟨sc1, (rc.thenDo rstep).mono (by omega) (by omega), hpcc1,
        h18c1, h19c1, h20c1, h21c1, h22c1, h23c1, h24c1,
        fun r hcs h1 h18 h19 h20 h21 h22 h23 h24 =>
          (hregc1 r hcs h1 h24).trans (hregc r hcs h1 h18 h19 h20 h21 h22 h23 h24),
        hmemc1, haccc1.trans hrg8'⟩
  obtain ⟨sk, rloop, hpck, h18k, h19k, _, _, h22k, h23k, h24k, hregk, hmemk, hacck⟩ := hloop k le_rfl
  -- Exit loop (18 → 37), biShlWords(shifted, acc, 9, 6), biSarBits(shifted, shifted, 15, sh2), biCopy(outPtr, shifted, 14)
  obtain ⟨s37, r37, hpc37, hm37, hr37⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by rw [fpGramShiftCode_len]; decide) hpck) hpck
      (by rw [h24k, h22k]) (pcAt_br myBase (by omega) (by decide) (by decide))
  obtain ⟨w1, rw1, hpcw1, hmw1, hx10_w1, hrw1⟩ :=
    step_addi_nat_ex (regions := regions) (off := 208) (fetch_of_slice hslice (k := 37) (by rw [fpGramShiftCode_len]; decide) hpc37) hpc37
      (by decide) ((hr37 .x18).trans h18k) (by decide)
  obtain ⟨w2, rw2, hpcw2, hmw2, hx11_w2, hrw2⟩ :=
    step_addi_nat_ex (regions := regions) (off := 64) (fetch_of_slice hslice (k := 38) (by rw [fpGramShiftCode_len]; decide) hpcw1) hpcw1
      (by decide) ((hrw1 .x18 (by decide)).trans ((hr37 .x18).trans h18k)) (by decide)
  obtain ⟨w3, rw3, hpcw3, hmw3, hx12_w3, hrw3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 39) (by rw [fpGramShiftCode_len]; decide) hpcw2) hpcw2 (by decide)
  obtain ⟨w4, rw4, hpcw4, hmw4, hx13_w4, hrw4⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 40) (by rw [fpGramShiftCode_len]; decide) hpcw3) hpcw3 (by decide)
  obtain ⟨ws0, rjw, hpc_w0, hm_w0, hx1_w0, hr_w0⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by rw [fpGramShiftCode_len]; decide) hpcw4) hpcw4
      (pcAt_jl_small (by omega) hB.hbShlW) (by decide)
  obtain ⟨s42, rshl, hpc42, hmem42, hreg42, _, hshl_s⟩ :=
    biShlWords_spec (L := 9) (W := 6) hB.hShlW hsh15 hacc9.toRead (by decide) (by decide) (Or.inr (by omega))
      (ret_lt_pow64_of_small (by omega)) hpc_w0 hx1_w0
      ((hr_w0 .x10 (by decide)).trans ((hrw4 .x10 (by decide)).trans ((hrw3 .x10 (by decide)).trans
        ((hrw2 .x10 (by decide)).trans hx10_w1))))
      ((hr_w0 .x11 (by decide)).trans ((hrw4 .x11 (by decide)).trans ((hrw3 .x11 (by decide)).trans hx11_w2)))
      ((hr_w0 .x12 (by decide)).trans ((hrw4 .x12 (by decide)).trans (hx12_w3.trans (by decide))))
      ((hr_w0 .x13 (by decide)).trans (hx13_w4.trans (by decide)))
  have hmw0 : ws0.mem = sk.mem := hm_w0.trans (hmw4.trans (hmw3.trans (hmw2.trans (hmw1.trans hm37))))
  have hcs_42 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s42.getReg r = sk.getReg r := fun r hcs h1 =>
    (hreg42 r hcs).trans ((hr_w0 r h1).trans
      ((hrw4 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        ((hrw3 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
          ((hrw2 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
            ((hrw1 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
              (hr37 r))))))
  -- 42..46: biSarBits(shifted, shifted, 15, sh2)
  obtain ⟨q1, rq1, hpcq1, hmq1, hx10_q1, hrq1⟩ :=
    step_addi_nat_ex (regions := regions) (off := 208) (fetch_of_slice hslice (k := 42) (by rw [fpGramShiftCode_len]; decide) hpc42) hpc42
      (by decide) ((hcs_42 .x18 (by decide) (by decide)).trans h18k) (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx11_q2, hrq2⟩ :=
    step_addi_nat_ex (regions := regions) (off := 208) (fetch_of_slice hslice (k := 43) (by rw [fpGramShiftCode_len]; decide) hpcq1) hpcq1
      (by decide) ((hrq1 .x18 (by decide)).trans ((hcs_42 .x18 (by decide) (by decide)).trans h18k)) (by decide)
  obtain ⟨q3, rq3, hpcq3, hmq3, hx12_q3, hrq3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 44) (by rw [fpGramShiftCode_len]; decide) hpcq2) hpcq2 (by decide)
  obtain ⟨q4, rq4, hpcq4, hmq4, hx13_q4, hrq4⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 45) (by rw [fpGramShiftCode_len]; decide) hpcq3) hpcq3 (by decide)
  obtain ⟨qs0, rjq, hpc_q0, hm_q0, hx1_q0, hr_q0⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 46) (by rw [fpGramShiftCode_len]; decide) hpcq4) hpcq4
      (pcAt_jl_small (by omega) hB.hbSar) (by decide)
  obtain ⟨s47, rsar, hpc47, hmem47, hreg47, hsar_s⟩ :=
    biSarBits_spec hB.hSar hsh15 hsh15.toRead (by decide) (by decide) (by omega) (Or.inl rfl)
      (ret_lt_pow64_of_small (by omega)) hpc_q0 hx1_q0
      ((hr_q0 .x10 (by decide)).trans ((hrq4 .x10 (by decide)).trans ((hrq3 .x10 (by decide)).trans
        ((hrq2 .x10 (by decide)).trans hx10_q1))))
      ((hr_q0 .x11 (by decide)).trans ((hrq4 .x11 (by decide)).trans ((hrq3 .x11 (by decide)).trans hx11_q2)))
      ((hr_q0 .x12 (by decide)).trans ((hrq4 .x12 (by decide)).trans (hx12_q3.trans (by decide))))
      ((hr_q0 .x13 (by decide)).trans (hx13_q4.trans ((hrq3 .x23 (by decide)).trans
        ((hrq2 .x23 (by decide)).trans ((hrq1 .x23 (by decide)).trans ((hcs_42 .x23 (by decide) (by decide)).trans h23k))))))
  have hmq0 : qs0.mem = s42.mem := hm_q0.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1)))
  have hcs_47 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s47.getReg r = sk.getReg r := fun r hcs h1 =>
    (hreg47 r hcs).trans ((hr_q0 r h1).trans
      ((hrq4 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        ((hrq3 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
          ((hrq2 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
            ((hrq1 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
              (hcs_42 r hcs h1))))))
  -- 47..50: biCopy(outPtr, shifted, 14)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 47) (by rw [fpGramShiftCode_len]; decide) hpc47) hpc47 (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx11_c2, hrc2⟩ :=
    step_addi_nat_ex (regions := regions) (off := 208) (fetch_of_slice hslice (k := 48) (by rw [fpGramShiftCode_len]; decide) hpcc1) hpcc1
      (by decide) ((hrc1 .x18 (by decide)).trans ((hcs_47 .x18 (by decide) (by decide)).trans h18k)) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx12_c3, hrc3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 49) (by rw [fpGramShiftCode_len]; decide) hpcc2) hpcc2 (by decide)
  obtain ⟨cs0, rjc, hpc_c0, hm_c0, hx1_c0, hr_c0⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 50) (by rw [fpGramShiftCode_len]; decide) hpcc3) hpcc3
      (pcAt_jl_small (by omega) hB.hbCopy) (by decide)
  have hsh14 : BufOk regions image (work + 208) 14 false := (hsh15.sub (off := 0) (n := 14) (by omega)).toRead
  obtain ⟨s51, rcopy, hpc51, hreg51, hmem51, hcopy_wr⟩ :=
    biCopy_spec hB.hCopy hout hsh14 (Or.inr (by rcases hdisj_ow with h | h <;> omega))
      (by decide) (ret_lt_pow64_of_small (by omega)) hpc_c0 hx1_c0
      ((hr_c0 .x10 (by decide)).trans ((hrc3 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans
        (hx10_c1.trans ((hcs_47 .x19 (by decide) (by decide)).trans h19k)))))
      ((hr_c0 .x11 (by decide)).trans ((hrc3 .x11 (by decide)).trans hx11_c2))
      ((hr_c0 .x12 (by decide)).trans (hx12_c3.trans (by decide)))
  have hmc0 : cs0.mem = s47.mem := hm_c0.trans (hmc3.trans (hmc2.trans hmc1))
  have hcs_51 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s51.getReg r = sk.getReg r := fun r hcs h1 =>
    (hreg51 r (isCalleeSaved_isNotTemp hcs)).trans ((hr_c0 r h1).trans
      ((hrc3 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
        ((hrc2 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
          ((hrc1 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
            (hcs_47 r hcs h1)))))
  -- Exact arithmetic: `getS s51 outPtr 14 = rowGram4 s0 rowA rowB k * 2^(384 - sh2)`
  have hshl_exact : getS qs0 (work + 208) 15 = rowGram4 s0 rowA rowB k * (2 : Int) ^ 384 := by
    have h1 : getS qs0 (work + 208) 15 = getS s42 (work + 208) 15 :=
      getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmq0]
    have h2 : getS ws0 (work + 64) 9 = getS sk (work + 64) 9 :=
      getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmw0]
    rw [h1, hshl_s, h2, hacck]
  have hsar_exact : getS cs0 (work + 208) 15 = rowGram4 s0 rowA rowB k * (2 : Int) ^ (384 - sh2) := by
    have h1 : getS cs0 (work + 208) 15 = getS s47 (work + 208) 15 :=
      getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmc0]
    rw [h1, hsar_s, hshl_exact]
    have hpow : (2 : Int) ^ 384 = (2 : Int) ^ (384 - sh2) * (2 : Int) ^ sh2 := by
      rw [← pow_add, show 384 - sh2 + sh2 = 384 by omega]
    rw [hpow, ← mul_assoc, Int.mul_ediv_cancel _ (pow_pos (by decide : (0 : Int) < 2) sh2).ne']
  have hout_s51 : getS s51 outPtr 14 = rowGram4 s0 rowA rowB k * (2 : Int) ^ (384 - sh2) := by
    rw [← hsar_exact]
    exact getS_trunc_eq (by decide) (by decide) hcopy_wr (hsar_exact.symm ▸ hfit.1) (hsar_exact.symm ▸ hfit.2)
  -- Epilogue (51..59): restore x1, x18..x24 from work[0..7] & ret
  have hx18_51 : s51.getReg .x18 = BitVec.ofNat 64 work := (hcs_51 .x18 (by decide) (by decide)).trans h18k
  have hsave_51 : ∀ j < 8, rdW s51 (work + 8 * j) = rdW s8 (work + 8 * j) := fun j hj => by
    rw [hmem51 (work + 8 * j) (by omega) (by rcases hdisj_ow with h | h <;> omega)]
    have : rdW cs0 (work + 8 * j) = rdW s47 (work + 8 * j) := by unfold rdW MachineState.getMem; rw [hmc0]
    rw [this, hmem47 (work + 8 * j) (by omega) (by omega)]
    have : rdW qs0 (work + 8 * j) = rdW s42 (work + 8 * j) := by unfold rdW MachineState.getMem; rw [hmq0]
    rw [this, hmem42 (work + 8 * j) (by omega) (by omega)]
    have : rdW ws0 (work + 8 * j) = rdW sk (work + 8 * j) := by unfold rdW MachineState.getMem; rw [hmw0]
    rw [this, hmemk (work + 8 * j) (by omega) (by omega)]
  have he0 : s51.getReg .x18 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 0) := by
    rw [hx18_51, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]
  obtain ⟨e1, re1, hpce1, hme1, hx1_e1, hre1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 51) (by rw [fpGramShiftCode_len]; decide) hpc51) hpc51 hwork.toRead (by omega) he0 (by decide)
  have he7 : e1.getReg .x18 + signExtend12 (56 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 7) := by
    rw [hre1 .x18 (by decide), hx18_51, show signExtend12 (56 : BitVec 12) = BitVec.ofNat 64 56 by decide, bv64_add]
  obtain ⟨e2, re2, hpce2, hme2, hx24_e2, hre2⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 52) (by rw [fpGramShiftCode_len]; decide) hpce1) hpce1 hwork.toRead (by omega) he7 (by decide)
  have he6 : e2.getReg .x18 + signExtend12 (48 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 6) := by
    rw [hre2 .x18 (by decide), hre1 .x18 (by decide), hx18_51, show signExtend12 (48 : BitVec 12) = BitVec.ofNat 64 48 by decide, bv64_add]
  obtain ⟨e3, re3, hpce3, hme3, hx23_e3, hre3⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 53) (by rw [fpGramShiftCode_len]; decide) hpce2) hpce2 hwork.toRead (by omega) he6 (by decide)
  have he5 : e3.getReg .x18 + signExtend12 (40 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 5) := by
    rw [hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), hx18_51,
        show signExtend12 (40 : BitVec 12) = BitVec.ofNat 64 40 by decide, bv64_add]
  obtain ⟨e4, re4, hpce4, hme4, hx22_e4, hre4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 54) (by rw [fpGramShiftCode_len]; decide) hpce3) hpce3 hwork.toRead (by omega) he5 (by decide)
  have he4 : e4.getReg .x18 + signExtend12 (32 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 4) := by
    rw [hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), hx18_51,
        show signExtend12 (32 : BitVec 12) = BitVec.ofNat 64 32 by decide, bv64_add]
  obtain ⟨e5, re5, hpce5, hme5, hx21_e5, hre5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 55) (by rw [fpGramShiftCode_len]; decide) hpce4) hpce4 hwork.toRead (by omega) he4 (by decide)
  have he3 : e5.getReg .x18 + signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 3) := by
    rw [hre5 .x18 (by decide), hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide),
        hre1 .x18 (by decide), hx18_51, show signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 24 by decide, bv64_add]
  obtain ⟨e6, re6, hpce6, hme6, hx20_e6, hre6⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 56) (by rw [fpGramShiftCode_len]; decide) hpce5) hpce5 hwork.toRead (by omega) he3 (by decide)
  have he2 : e6.getReg .x18 + signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 2) := by
    rw [hre6 .x18 (by decide), hre5 .x18 (by decide), hre4 .x18 (by decide), hre3 .x18 (by decide),
        hre2 .x18 (by decide), hre1 .x18 (by decide), hx18_51, show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide, bv64_add]
  obtain ⟨e7, re7, hpce7, hme7, hx19_e7, hre7⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 57) (by rw [fpGramShiftCode_len]; decide) hpce6) hpce6 hwork.toRead (by omega) he2 (by decide)
  have he1 : e7.getReg .x18 + signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 1) := by
    rw [hre7 .x18 (by decide), hre6 .x18 (by decide), hre5 .x18 (by decide), hre4 .x18 (by decide),
        hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), hx18_51,
        show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]
  obtain ⟨e8, re8, hpce8, hme8, hx18_e8, hre8⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 58) (by rw [fpGramShiftCode_len]; decide) hpce7) hpce7 hwork.toRead (by omega) he1 (by decide)
  have hx1_e8 : e8.getReg .x1 = pcAt ret := by
    rw [hre8 .x1 (by decide), hre7 .x1 (by decide), hre6 .x1 (by decide), hre5 .x1 (by decide),
        hre4 .x1 (by decide), hre3 .x1 (by decide), hre2 .x1 (by decide), hx1_e1,
        hsave_51 0 (by decide), Nat.mul_zero, hmem8_save.1, hra]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 59) (by rw [fpGramShiftCode_len]; decide) hpce8) hpce8 hx1_e8 hret
  have hmem_sf : sf.mem = s51.mem :=
    hmf.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))
  have rd_e : ∀ (st : State), st.mem = s51.mem → ∀ a, rdW st a = rdW s51 a :=
    fun _ hm a => by unfold rdW MachineState.getMem; rw [hm]
  have rpre := (((((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo
    r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15).thenDo r16).thenDo rjz
  have rsh := ((((r37.thenDo rw1).thenDo rw2).thenDo rw3).thenDo rw4).thenDo rjw
  have rsa := (((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rjq
  have rcp := ((rc1.thenDo rc2).thenDo rc3).thenDo rjc
  have repi := (((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo rf
  have rtot := ((((((((GuardedRunsLe.of_exact rpre).thenDo rzero).thenDo (GuardedRunsLe.of_exact r18)).thenDo
    rloop).thenDo (GuardedRunsLe.of_exact rsh)).thenDo (GuardedRunsLe.of_exact rshl)).thenDo
    ((GuardedRunsLe.of_exact rsa).thenDo rsar)).thenDo
    ((GuardedRunsLe.of_exact rcp).thenDo rcopy)).thenDo (GuardedRunsLe.of_exact repi)
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf,
    fun a ha ho hw => by
      rw [rd_e sf hmem_sf a, hmem51 a ha (by omega)]
      have : rdW cs0 a = rdW s47 a := by unfold rdW MachineState.getMem; rw [hmc0]
      rw [this, hmem47 a ha (by omega)]
      have : rdW qs0 a = rdW s42 a := by unfold rdW MachineState.getMem; rw [hmq0]
      rw [this, hmem42 a ha (by omega)]
      have : rdW ws0 a = rdW sk a := by unfold rdW MachineState.getMem; rw [hmw0]
      rw [this, hmemk a ha (by omega), hmem8_oth a ha (by omega)],
    (fun r hcs => by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hrf .x1, hx1_e8, hra]
      · exact (hrf .x8).trans ((hre8 .x8 (by decide)).trans ((hre7 .x8 (by decide)).trans ((hre6 .x8 (by decide)).trans
          ((hre5 .x8 (by decide)).trans ((hre4 .x8 (by decide)).trans ((hre3 .x8 (by decide)).trans
            ((hre2 .x8 (by decide)).trans ((hre1 .x8 (by decide)).trans ((hcs_51 .x8 (by decide) (by decide)).trans
              (hregk .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))))
      · exact (hrf .x9).trans ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans
          ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans
            ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hcs_51 .x9 (by decide) (by decide)).trans
              (hregk .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))))
      · rw [hrf .x18, hx18_e8, rd_e e7 (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))),
            hsave_51 1 (by decide), Nat.mul_one, hmem8_save.2.1]
      · rw [hrf .x19, hre8 .x19 (by decide), hx19_e7, rd_e e6 (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))),
            hsave_51 2 (by decide), hmem8_save.2.2.1]
      · rw [hrf .x20, hre8 .x20 (by decide), hre7 .x20 (by decide), hx20_e6, rd_e e5 (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))),
            hsave_51 3 (by decide), hmem8_save.2.2.2.1]
      · rw [hrf .x21, hre8 .x21 (by decide), hre7 .x21 (by decide), hre6 .x21 (by decide), hx21_e5,
            rd_e e4 (hme4.trans (hme3.trans (hme2.trans hme1))), hsave_51 4 (by decide), hmem8_save.2.2.2.2.1]
      · rw [hrf .x22, hre8 .x22 (by decide), hre7 .x22 (by decide), hre6 .x22 (by decide), hre5 .x22 (by decide), hx22_e4,
            rd_e e3 (hme3.trans (hme2.trans hme1)), hsave_51 5 (by decide), hmem8_save.2.2.2.2.2.1]
      · rw [hrf .x23, hre8 .x23 (by decide), hre7 .x23 (by decide), hre6 .x23 (by decide), hre5 .x23 (by decide),
            hre4 .x23 (by decide), hx23_e3, rd_e e2 (hme2.trans hme1), hsave_51 6 (by decide), hmem8_save.2.2.2.2.2.2.1]
      · rw [hrf .x24, hre8 .x24 (by decide), hre7 .x24 (by decide), hre6 .x24 (by decide), hre5 .x24 (by decide),
            hre4 .x24 (by decide), hre3 .x24 (by decide), hx24_e2, rd_e e1 hme1, hsave_51 7 (by decide), hmem8_save.2.2.2.2.2.2.2]
      · exact (hrf .x25).trans ((hre8 .x25 (by decide)).trans ((hre7 .x25 (by decide)).trans ((hre6 .x25 (by decide)).trans
          ((hre5 .x25 (by decide)).trans ((hre4 .x25 (by decide)).trans ((hre3 .x25 (by decide)).trans
            ((hre2 .x25 (by decide)).trans ((hre1 .x25 (by decide)).trans ((hcs_51 .x25 (by decide) (by decide)).trans
              (hregk .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))))
      · exact (hrf .x26).trans ((hre8 .x26 (by decide)).trans ((hre7 .x26 (by decide)).trans ((hre6 .x26 (by decide)).trans
          ((hre5 .x26 (by decide)).trans ((hre4 .x26 (by decide)).trans ((hre3 .x26 (by decide)).trans
            ((hre2 .x26 (by decide)).trans ((hre1 .x26 (by decide)).trans ((hcs_51 .x26 (by decide) (by decide)).trans
              (hregk .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))))
      · exact (hrf .x27).trans ((hre8 .x27 (by decide)).trans ((hre7 .x27 (by decide)).trans ((hre6 .x27 (by decide)).trans
          ((hre5 .x27 (by decide)).trans ((hre4 .x27 (by decide)).trans ((hre3 .x27 (by decide)).trans
            ((hre2 .x27 (by decide)).trans ((hre1 .x27 (by decide)).trans ((hcs_51 .x27 (by decide) (by decide)).trans
              (hregk .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))))))))))
    ),
    by rw [← hout_s51]; exact getS_congr fun _ _ => rd_e sf hmem_sf _⟩

end Submission.Step0
