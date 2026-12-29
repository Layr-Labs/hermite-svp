import Submission.Step0.GenFPSizeRed

/-!
# Unified Relocatable Fixed-Point `0.99-LLL` Range Engine (`GenFPLLL`)

100% relocatable RV64IM `FP_L_B = 4, FP_P = 384, δ = 99/100` Cholesky LLL on ANY sub-range
`[lo, hi) ⊆ [0, k)` (`1 ≤ k ≤ 65`), unified for BOTH:
- **Step 0 (`sh2 = 0, trackPsi = 0`):** full `[0, m)` AND `S8` Core-10 suffix/prefix-freezing `[lo, hi)`,
- **Step 1 (`sh2 = 2 * s_p ≤ 240, trackPsi = 1`):** `p · B_0` superlattice LLL with exact `ψ mod p`
  tracking and immediate `D[0] < 2^384` (`‖b_0(B_0)‖ < 2^{-23} < r_min = 1/8`) early-exit gate!

Architecture:
1. `Step0LLLBases` + `Step0LLLBases.SlicesOk`: unified relocatable code-base bundle.
2. `fpLLLRangeCode` (`89` instrs): composes `fpCholRow`, `fpSizeRed`, `fpLovaszTest`,
   `fpSwapRows`, and `fpStoreRow` via `OFF_S0_STK` (`0x0C0000`) save frame.
3. `fpLLL_iter_spec`: single-iteration (`18 → 18` or early exit `18 → 77`) specification.
4. `fpLLLRange_spec_gen`: parametric potential-induction specification (`φ = 2 * swaps + (hi - i)`)
   yielding both termination and exact worst-case cycle bound
   `≤ (2 * maxSwaps + (hi - lo)) * LLL_ITER_CYC + 100`!
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

-- =====================================================================
-- Section 1: Unified LLL Code-Base Bundle & `fpLLLRangeCode` (89 instrs)
-- =====================================================================

/-- Instruction-index base addresses for the unified `GenFPLLL` subroutine cluster. -/
structure Step0LLLBases where
  B        : Step0LeafBases
  bGram    : Nat
  bChol    : Nat
  bSwap    : Nat
  bStore   : Nat
  bLov     : Nat
  bPsi     : Nat
  bSizeRed : Nat

/-- All subroutines in `Step0LLLBases` reside in `image` inside `[0, 2^17)`. -/
structure Step0LLLBases.SlicesOk (L : Step0LLLBases) (image : Image) : Prop where
  hB       : L.B.SlicesOk image
  hGram    : SliceAt image L.bGram (fpGramShiftCode L.bGram L.B)
  hChol    : SliceAt image L.bChol (fpCholRowCode L.bChol L.B L.bGram)
  hSwap    : SliceAt image L.bSwap fpSwapRowsCode
  hStore   : SliceAt image L.bStore (fpStoreRowCode L.bStore L.B)
  hLov     : SliceAt image L.bLov (fpLovaszTestCode L.bLov L.B)
  hPsi     : SliceAt image L.bPsi (fpPsiSubModCode L.bPsi L.B)
  hSizeRed : SliceAt image L.bSizeRed (fpSizeRedCode L.bSizeRed L.B L.bPsi)
  hbGram   : L.bGram + 60 < 2 ^ 17
  hbChol   : L.bChol + 127 < 2 ^ 17
  hbSwap   : L.bSwap + 31 < 2 ^ 17
  hbStore  : L.bStore + 49 < 2 ^ 17
  hbLov    : L.bLov + 69 < 2 ^ 17
  hbPsi    : L.bPsi + 75 < 2 ^ 17
  hbSR     : L.bSizeRed + 163 < 2 ^ 17

private theorem lllr_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem lllr_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem lllr_lui_053 : ((BitVec.ofNat 20 0x053).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_D := by decide
private theorem lllr_lui_0C0 : ((BitVec.ofNat 20 0x0C0).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_S0_STK := by decide

/-- Conservative worst-case cycle bound for ONE iteration of `fpLLLRangeCode` (`k ≤ 65`). -/
def LLL_ITER_CYC : Nat := 600000000

/-- Loop-body modified region of `fpLLLRangeCode` (strictly disjoint from `OFF_S0_STK`!). -/
def LLLBodyMod (sb k lo hi trackPsi a : Nat) : Prop :=
  CholMod sb a ∨
  LovTestMod sb a ∨
  (∃ i, lo ≤ i ∧ i < hi ∧
    (SizeRedMod sb k i trackPsi a ∨ StoreRowMod sb i a ∨
      (lo < i ∧ SwapRowsMod sb k i trackPsi a)))

/-- Full modified region of `fpLLLRangeCode` (includes `S0_STK[0..72)` save frame). -/
def LLLRangeMod (sb k lo hi trackPsi a : Nat) : Prop :=
  (sb + OFF_S0_STK ≤ a ∧ a < sb + OFF_S0_STK + 72) ∨ LLLBodyMod sb k lo hi trackPsi a

/-- Unified relocatable `0.99-LLL` range routine (`89` instrs):
reduces rows `[lo, hi) ⊆ [0, k)` (`1 ≤ k ≤ 65`) with Gram shift `sh2` (`0` or `2*s_p`) and
optional `psi mod p` tracking (`trackPsi ∈ {0, 1}`).
Args: `x10 = sb`, `x11 = k`, `x12 = lo`, `x13 = hi`, `x14 = sh2`, `x15 = trackPsi`, `x1 = pcAt ret`.
Returns: `x10 = 0#64` (finished `[lo, hi)`) or `1#64` (`trackPsi ≠ 0 ∧ lo = 0 ∧ D[0] < 2^384` early exit).
Preserves ALL `IsCalleeSaved`! -/
def fpLLLRangeCode (myBase : Nat) (L : Step0LLLBases) : List Instruction :=
  -- Prologue (0..10): save ra, x18..x25 at sb + OFF_S0_STK + 0..64
  [ .base (.LUI  .x5  (BitVec.ofNat 20 0x0C0))                 -- 0:  OFF_S0_STK
  , .base (.ADD  .x5  .x10 .x5)                                -- 1:  sb + OFF_S0_STK
  , .base (.SD   .x5  .x1  (0 : BitVec 12))                    -- 2:  ra
  , .base (.SD   .x5  .x18 (8 : BitVec 12))                    -- 3:  x18
  , .base (.SD   .x5  .x19 (16 : BitVec 12))                   -- 4:  x19
  , .base (.SD   .x5  .x20 (24 : BitVec 12))                   -- 5:  x20
  , .base (.SD   .x5  .x21 (32 : BitVec 12))                   -- 6:  x21
  , .base (.SD   .x5  .x22 (40 : BitVec 12))                   -- 7:  x22
  , .base (.SD   .x5  .x23 (48 : BitVec 12))                   -- 8:  x23
  , .base (.SD   .x5  .x24 (56 : BitVec 12))                   -- 9:  x24
  , .base (.SD   .x5  .x25 (64 : BitVec 12))                   -- 10: x25
  -- Setup (11..17): x18=sb, x19=k, x20=lo, x21=hi, x22=sh2, x23=trackPsi, x24=i=lo
  , .base (.ADDI .x18 .x10 (0 : BitVec 12))                    -- 11: x18 = sb
  , .base (.ADDI .x19 .x11 (0 : BitVec 12))                    -- 12: x19 = k
  , .base (.ADDI .x20 .x12 (0 : BitVec 12))                    -- 13: x20 = lo
  , .base (.ADDI .x21 .x13 (0 : BitVec 12))                    -- 14: x21 = hi
  , .base (.ADDI .x22 .x14 (0 : BitVec 12))                    -- 15: x22 = sh2
  , .base (.ADDI .x23 .x15 (0 : BitVec 12))                    -- 16: x23 = trackPsi
  , .base (.ADDI .x24 .x12 (0 : BitVec 12))                    -- 17: x24 = i = lo
  -- Loop head (18): while i < hi
  , .base (.BGEU .x24 .x21 (relBranchOff 18 76))               -- 18: if i >= hi goto 76 (done_ok)
  , .base (.BEQ  .x24 .x0  (relBranchOff 19 31))               -- 19: if i == 0 skip sizeRed -> 31
  -- Unreduced Cholesky row (mode = 0) (20..25)
  , .base (.ADDI .x10 .x18 (0 : BitVec 12))                    -- 20: sb
  , .base (.ADDI .x11 .x19 (0 : BitVec 12))                    -- 21: k
  , .base (.ADDI .x12 .x24 (0 : BitVec 12))                    -- 22: i
  , .base (.ADDI .x13 .x0  (0 : BitVec 12))                    -- 23: mode = 0
  , .base (.ADDI .x14 .x22 (0 : BitVec 12))                    -- 24: sh2
  , .base (.JAL  .x1  (relJalOff (myBase + 25) L.bChol))       -- 25: fpCholRow
  -- Backward size-reduction of row i (26..30)
  , .base (.ADDI .x10 .x18 (0 : BitVec 12))                    -- 26: sb
  , .base (.ADDI .x11 .x19 (0 : BitVec 12))                    -- 27: k
  , .base (.ADDI .x12 .x24 (0 : BitVec 12))                    -- 28: i
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                    -- 29: trackPsi
  , .base (.JAL  .x1  (relJalOff (myBase + 30) L.bSizeRed))    -- 30: fpSizeRed
  -- Post-reduction Cholesky row (mode = 1) (31..36)
  , .base (.ADDI .x10 .x18 (0 : BitVec 12))                    -- 31: sb
  , .base (.ADDI .x11 .x19 (0 : BitVec 12))                    -- 32: k
  , .base (.ADDI .x12 .x24 (0 : BitVec 12))                    -- 33: i
  , .base (.ADDI .x13 .x0  (1 : BitVec 12))                    -- 34: mode = 1
  , .base (.ADDI .x14 .x22 (0 : BitVec 12))                    -- 35: sh2
  , .base (.JAL  .x1  (relJalOff (myBase + 36) L.bChol))       -- 36: fpCholRow
  -- Lovász test when i > lo (37..41)
  , .base (.BEQ  .x24 .x20 (relBranchOff 37 49))               -- 37: if i == lo goto 49 (pass)
  , .base (.ADDI .x10 .x18 (0 : BitVec 12))                    -- 38: sb
  , .base (.ADDI .x11 .x24 (0 : BitVec 12))                    -- 39: i
  , .base (.JAL  .x1  (relJalOff (myBase + 40) L.bLov))        -- 40: fpLovaszTest
  , .base (.BEQ  .x10 .x0  (relBranchOff 41 49))               -- 41: if pass (0) goto 49
  -- Swap branch (42..48): swap rows i-1 <-> i, decrement i, loop
  , .base (.ADDI .x10 .x18 (0 : BitVec 12))                    -- 42: sb
  , .base (.ADDI .x11 .x19 (0 : BitVec 12))                    -- 43: k
  , .base (.ADDI .x12 .x24 (0 : BitVec 12))                    -- 44: i
  , .base (.ADDI .x13 .x23 (0 : BitVec 12))                    -- 45: trackPsi
  , .base (.JAL  .x1  (relJalOff (myBase + 46) L.bSwap))       -- 46: fpSwapRows
  , .base (.ADDI .x24 .x24 (BitVec.ofInt 12 (-1)))             -- 47: i -= 1
  , .base (.JAL  .x0  (relJalOff 48 18))                       -- 48: goto 18
  -- Pass branch (49..75): store MU[i] and D[i], check Step-1 D[0] < 2^384 early exit, i += 1
  , .base (.ADDI .x10 .x18 (0 : BitVec 12))                    -- 49: sb
  , .base (.ADDI .x11 .x24 (0 : BitVec 12))                    -- 50: i
  , .base (.JAL  .x1  (relJalOff (myBase + 51) L.bStore))      -- 51: fpStoreRow
  , .base (.BNE  .x24 .x0  (relBranchOff 52 74))               -- 52: if i != 0 goto 74
  , .base (.BEQ  .x23 .x0  (relBranchOff 53 74))               -- 53: if trackPsi == 0 goto 74
  -- Check D[0][6..13] == 0 (i.e. D[0] < 2^384 for positive D[0]) (54..73)
  , .base (.LUI  .x6  (BitVec.ofNat 20 0x053))                 -- 54: OFF_D
  , .base (.ADD  .x6  .x18 .x6)                                -- 55: dEntryAddr sb 0
  , .base (.LD   .x5  .x6  (48 : BitVec 12))                   -- 56: D[0][6]
  , .base (.LD   .x7  .x6  (56 : BitVec 12))                   -- 57: D[0][7]
  , .base (.OR   .x5  .x5  .x7)                                -- 58:
  , .base (.LD   .x7  .x6  (64 : BitVec 12))                   -- 59: D[0][8]
  , .base (.OR   .x5  .x5  .x7)                                -- 60:
  , .base (.LD   .x7  .x6  (72 : BitVec 12))                   -- 61: D[0][9]
  , .base (.OR   .x5  .x5  .x7)                                -- 62:
  , .base (.LD   .x7  .x6  (80 : BitVec 12))                   -- 63: D[0][10]
  , .base (.OR   .x5  .x5  .x7)                                -- 64:
  , .base (.LD   .x7  .x6  (88 : BitVec 12))                   -- 65: D[0][11]
  , .base (.OR   .x5  .x5  .x7)                                -- 66:
  , .base (.LD   .x7  .x6  (96 : BitVec 12))                   -- 67: D[0][12]
  , .base (.OR   .x5  .x5  .x7)                                -- 68:
  , .base (.LD   .x7  .x6  (104 : BitVec 12))                  -- 69: D[0][13]
  , .base (.OR   .x5  .x5  .x7)                                -- 70:
  , .base (.BNE  .x5  .x0  (relBranchOff 71 74))               -- 71: if D[0] >= 2^384 goto 74
  , .base (.ADDI .x10 .x0  (1 : BitVec 12))                    -- 72: a0 = 1 (early exit)
  , .base (.JAL  .x0  (relJalOff 73 77))                       -- 73: goto 77 (epilogue)
  , .base (.ADDI .x24 .x24 (1 : BitVec 12))                    -- 74: i += 1
  , .base (.JAL  .x0  (relJalOff 75 18))                       -- 75: goto 18
  -- Normal completion (76)
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))                    -- 76: a0 = 0 (done_ok)
  -- Epilogue (77..88): restore ra, x18..x25 & ret
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x0C0))                 -- 77: OFF_S0_STK
  , .base (.ADD  .x5  .x18 .x5)                                -- 78: sb + OFF_S0_STK
  , .base (.LD   .x1  .x5  (0 : BitVec 12))                    -- 79: ra
  , .base (.LD   .x25 .x5  (64 : BitVec 12))                   -- 80: x25
  , .base (.LD   .x24 .x5  (56 : BitVec 12))                   -- 81: x24
  , .base (.LD   .x23 .x5  (48 : BitVec 12))                   -- 82: x23
  , .base (.LD   .x22 .x5  (40 : BitVec 12))                   -- 83: x22
  , .base (.LD   .x21 .x5  (32 : BitVec 12))                   -- 84: x21
  , .base (.LD   .x20 .x5  (24 : BitVec 12))                   -- 85: x20
  , .base (.LD   .x19 .x5  (16 : BitVec 12))                   -- 86: x19
  , .base (.LD   .x18 .x5  (8 : BitVec 12))                    -- 87: x18
  , .base (.JALR .x0  .x1  (0 : BitVec 12))                    -- 88: ret
  ]

theorem fpLLLRangeCode_len (myBase : Nat) (L : Step0LLLBases) :
    (fpLLLRangeCode myBase L).length = 89 := rfl

-- =====================================================================
-- Section 2: `D[0] < 2^384` Helper & Step-Abstraction Contract
-- =====================================================================

private theorem lllr_bor_zero_iff (a b : BitVec 64) : (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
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

/-- For any nonnegative `14`-limb signed integer `0 ≤ getS s p 14`,
`getS s p 14 < 2^384 ↔ ∀ w ∈ [6, 14), rdW s (p + 8*w) = 0#64`. -/
theorem getS14_lt_pow384_iff {s : State} {p : Nat} (hnn : 0 ≤ getS s p 14) :
    getS s p 14 < (2 : Int) ^ 384 ↔ ∀ w, 6 ≤ w → w < 14 → rdW s (p + 8 * w) = 0#64 := by
  have htop : (rdW s (p + 8 * 13)).toNat < 2 ^ 63 := by
    by_contra hge
    have h1 := getS_eq_getU_sub_sign s p 14 (by decide)
    rw [show 14 - 1 = 13 by decide, if_neg hge] at h1
    have hlt : (getU s p 14 : Int) < (2 : Int) ^ 896 := by exact_mod_cast getU_lt s p 14
    omega
  have hs_eq : getS s p 14 = (getU s p 14 : Int) := by
    rw [getS_eq_getU_sub_sign s p 14 (by decide), show 14 - 1 = 13 by decide, if_pos htop, Int.sub_zero]
  have hsp : getU s p 14 = getU s p 6 + getU s (p + 8 * 6) 8 * 2 ^ 384 := by
    unfold getU
    rw [show (14 : Nat) = 6 + 8 by decide, Finset.sum_range_add, Finset.sum_mul]
    apply congrArg (_ + ·); apply Finset.sum_congr rfl; intro t _
    rw [show p + 8 * (6 + t) = p + 8 * 6 + 8 * t by omega,
        show 64 * (6 + t) = 64 * t + 384 by omega, Nat.pow_add, Nat.mul_assoc]
  have hlo := getU_lt s p 6
  rw [hs_eq]
  constructor
  · intro hlt w hw6 hw14
    have hu_lt : getU s p 14 < 2 ^ 384 := by exact_mod_cast hlt
    have hhi0 : getU s (p + 8 * 6) 8 = 0 := by
      by_contra hne
      have : 2 ^ 384 ≤ getU s (p + 8 * 6) 8 * 2 ^ 384 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have h0 := (getU_eq_zero_iff s (p + 8 * 6) 8).mp hhi0 (w - 6) (by omega)
    simpa only [show p + 8 * 6 + 8 * (w - 6) = p + 8 * w by omega] using h0
  · intro hhi
    have hhi0 : getU s (p + 8 * 6) 8 = 0 := (getU_eq_zero_iff s (p + 8 * 6) 8).mpr fun t ht => by
      simpa only [show p + 8 * 6 + 8 * t = p + 8 * (6 + t) by omega] using hhi (6 + t) (by omega) (by omega)
    rw [hsp, hhi0, Nat.zero_mul, Nat.add_zero]
    exact_mod_cast hlo

/-- Abstract state-transition contract for `fpLLLRange_spec_gen`, separating the RV64IM
execution proof from the Step-0 vs Step-1 mathematical invariants (`FPCholeskyInv`, `lllPhi`). -/
structure LLLLoopContract (sb k lo hi sh2 trackPsi : Nat) where
  Inv   : Nat → State → Prop
  pot   : State → Nat
  Early : State → Prop
  /-- Every state at `i ∈ [lo, hi)` admits a valid Cholesky + SizeRed + Lovász + Swap/Store step. -/
  step_valid : ∀ (i : Nat) (s : State), lo ≤ i → i < hi → Inv i s →
    -- Preconditions for unreduced chol + sizeRed (when i > 0)
    (∃ G0 MU0 D0,
      (∀ j < i, G0 i j = rowGram4 s (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ (384 - sh2)) ∧
      (∀ a < i, ∀ b < a, getS s (muTriAddr sb a b) 7 = MU0 a b) ∧
      (∀ j < i, getS s (dEntryAddr sb j) 14 = D0 j) ∧
      (∀ j < i, 0 < D0 j) ∧
      (∀ j < i, -(2 ^ 895 : Int) ≤ G0 i j ∧ G0 i j < 2 ^ 895) ∧
      (∀ j < i, ∀ l < j,
        let trm := (MU0 j l * fpCholRShift G0 MU0 D0 i l) / (2 : Int) ^ FP_P;
        -(2 ^ 895 : Int) ≤ trm ∧ trm < 2 ^ 895) ∧
      (∀ j < i, ∀ l ≤ j, -(2 ^ 895 : Int) ≤ fpCholPart G0 MU0 D0 i j l ∧ fpCholPart G0 MU0 D0 i j l < 2 ^ 895) ∧
      (∀ j < i, -(2 ^ 895 : Int) ≤ fpCholMUShift G0 MU0 D0 i j ∧ fpCholMUShift G0 MU0 D0 i j < 2 ^ 895) ∧
      -- After unreduced chol (when i > 0), size-reduction fits
      ∀ (s_c0 : State),
        MemExcept s s_c0 (CholMod sb) →
        (∀ j < i, getS s_c0 (muRowAddr sb j) 14 = fpCholMUShift G0 MU0 D0 i j) →
        ∃ Bmat psi p sr0,
          (∀ r ≤ i, ∀ c < k, getS s_c0 (bEntryAddr sb k r c) 4 = Bmat r c) ∧
          (trackPsi ≠ 0 → 0 < p ∧ p < 2 ^ 144 ∧ getU s_c0 (sb + OFF_P_LIMBS) 4 = p ∧
            ∀ r ≤ i, psi r < 2 ^ 144 ∧ getU s_c0 (psiEntryAddr sb r) 4 = psi r) ∧
          (∀ c < k, sr0.row c = Bmat i c) ∧
          (∀ l < i, sr0.muRow l = getS s_c0 (muRowAddr sb l) 14) ∧
          (trackPsi ≠ 0 → sr0.psiI = psi i) ∧
          (1 ≤ i → SRLoopFit Bmat MU0 psi p trackPsi k i sr0 ∧
            ∀ c < k, -(2 ^ 255 : Int) ≤ (srLoopFn Bmat MU0 psi p trackPsi i sr0).row c ∧
                     (srLoopFn Bmat MU0 psi p trackPsi i sr0).row c < 2 ^ 255) ∧
          -- After sizeRed (or directly from s when i = 0), post-reduction chol (mode = 1) fits
          ∀ (s_sr : State),
            (i = 0 → s_sr = s) →
            (1 ≤ i → MemExcept s_c0 s_sr (SizeRedMod sb k i trackPsi) ∧
              (∀ c < k, getS s_sr (bEntryAddr sb k i c) 4 = (srLoopFn Bmat MU0 psi p trackPsi i sr0).row c) ∧
              (trackPsi ≠ 0 → getU s_sr (psiEntryAddr sb i) 4 = (srLoopFn Bmat MU0 psi p trackPsi i sr0).psiI)) →
            ∃ G1,
              (∀ j < i + 1, G1 i j = rowGram4 s_sr (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ (384 - sh2)) ∧
              (∀ j < i + 1, -(2 ^ 895 : Int) ≤ G1 i j ∧ G1 i j < 2 ^ 895) ∧
              (∀ j < i + 1, ∀ l < j,
                let fac := if j < i then MU0 j l else fpCholMUShift G1 MU0 D0 i l;
                let trm := (fac * fpCholRShift G1 MU0 D0 i l) / (2 : Int) ^ FP_P;
                -(2 ^ 895 : Int) ≤ trm ∧ trm < 2 ^ 895) ∧
              (∀ j < i + 1, ∀ l ≤ j, -(2 ^ 895 : Int) ≤ fpCholPart G1 MU0 D0 i j l ∧ fpCholPart G1 MU0 D0 i j l < 2 ^ 895) ∧
              (∀ j < i, -(2 ^ 895 : Int) ≤ fpCholMUShift G1 MU0 D0 i j ∧ fpCholMUShift G1 MU0 D0 i j < 2 ^ 895) ∧
              -- After post-reduction chol, Lovász test & StoreRow fit, and transition preserves Inv
              ∀ (s_c1 : State),
                MemExcept s_sr s_c1 (CholMod sb) →
                (∀ j < i + 1, getS s_c1 (rRowAddr sb j) 14 = fpCholRShift G1 MU0 D0 i j) →
                (∀ j < i, getS s_c1 (muRowAddr sb j) 14 = fpCholMUShift G1 MU0 D0 i j) →
                let m := fpCholMUShift G1 MU0 D0 i (i - 1)
                let d := D0 (i - 1)
                let r := fpCholRShift G1 MU0 D0 i i
                let swapCond := 100 * (r + (((m * m) / (2 : Int) ^ 384) * d) / (2 : Int) ^ 384) < 99 * d
                (lo < i →
                  (-(2 ^ 895 : Int) ≤ (m * m) / (2 : Int) ^ 384 ∧ (m * m) / (2 : Int) ^ 384 < 2 ^ 895) ∧
                  (-(2 ^ 895 : Int) ≤ (((m * m) / (2 : Int) ^ 384) * d) / (2 : Int) ^ 384 ∧ (((m * m) / (2 : Int) ^ 384) * d) / (2 : Int) ^ 384 < 2 ^ 895) ∧
                  (-(2 ^ 895 : Int) ≤ r + (((m * m) / (2 : Int) ^ 384) * d) / (2 : Int) ^ 384 ∧ r + (((m * m) / (2 : Int) ^ 384) * d) / (2 : Int) ^ 384 < 2 ^ 895) ∧
                  (-(2 ^ 895 : Int) ≤ 100 * (r + (((m * m) / (2 : Int) ^ 384) * d) / (2 : Int) ^ 384) ∧ 100 * (r + (((m * m) / (2 : Int) ^ 384) * d) / (2 : Int) ^ 384) < 2 ^ 895) ∧
                  (-(2 ^ 895 : Int) ≤ 99 * d ∧ 99 * d < 2 ^ 895)) ∧
                (∀ j < i, -(2 ^ 447 : Int) ≤ fpCholMUShift G1 MU0 D0 i j ∧ fpCholMUShift G1 MU0 D0 i j < 2 ^ 447) ∧
                (i = 0 → trackPsi ≠ 0 → 0 ≤ fpCholRShift G1 MU0 D0 0 0) ∧
                -- Swap postcondition (when lo < i and swapCond)
                (∀ (s_sw : State), lo < i → swapCond →
                  (∀ a, a < 2 ^ 64 → ¬(LovTestMod sb a ∨ SwapRowsMod sb k i trackPsi a) → rdW s_sw a = rdW s_c1 a) →
                  (∀ c < k, getS s_sw (bEntryAddr sb k (i - 1) c) 4 = getS s_c1 (bEntryAddr sb k i c) 4 ∧
                            getS s_sw (bEntryAddr sb k i c) 4 = getS s_c1 (bEntryAddr sb k (i - 1) c) 4) →
                  (trackPsi ≠ 0 →
                    getU s_sw (psiEntryAddr sb (i - 1)) 4 = getU s_c1 (psiEntryAddr sb i) 4 ∧
                    getU s_sw (psiEntryAddr sb i) 4 = getU s_c1 (psiEntryAddr sb (i - 1)) 4) →
                  Inv (i - 1) s_sw ∧ pot s_sw < pot s) ∧
                -- Pass postcondition (when i = lo or ¬swapCond)
                (∀ (s_st : State), (i = lo ∨ ¬swapCond) →
                  (∀ a, a < 2 ^ 64 → ¬(LovTestMod sb a ∨ StoreRowMod sb i a) → rdW s_st a = rdW s_c1 a) →
                  (∀ j < i, getS s_st (muTriAddr sb i j) 7 = fpCholMUShift G1 MU0 D0 i j) →
                  getS s_st (dEntryAddr sb i) 14 = fpCholRShift G1 MU0 D0 i i →
                  ((i = 0 ∧ trackPsi ≠ 0 ∧ getS s_st (dEntryAddr sb 0) 14 < (2 : Int) ^ 384) → Early s_st) ∧
                  (¬(i = 0 ∧ trackPsi ≠ 0 ∧ getS s_st (dEntryAddr sb 0) 14 < (2 : Int) ^ 384) →
                    Inv (i + 1) s_st ∧ pot s_st ≤ pot s)))

-- =====================================================================
-- Section 3: Single-Iteration & Full-Loop Relocatable Specifications
-- =====================================================================

/-- Helper: Step-1 `D[0] < 2^384` check at offsets `54..73` (when `i = 0 ∧ trackPsi ≠ 0`). -/
private theorem lll_check_d0_spec {regions : MemoryRegions} {image : Image}
    {myBase sb : Nat} {L : Step0LLLBases} {s0 : State}
    (hslice : SliceAt image myBase (fpLLLRangeCode myBase L))
    (mem : Step0Mem regions image sb)
    (hnn : 0 ≤ getS s0 (dEntryAddr sb 0) 14)
    (hpc : s0.pc = pcAt (myBase + 54))
    (hx18 : s0.getReg .x18 = BitVec.ofNat 64 sb) :
    let lt384 := getS s0 (dEntryAddr sb 0) 14 < (2 : Int) ^ 384
    ∃ sf : State, GuardedRunsLe regions image s0 sf 20 20 ∧
      sf.pc = pcAt (myBase + if lt384 then 77 else 74) ∧
      sf.mem = s0.mem ∧
      (lt384 → sf.getReg .x10 = 1#64) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) := by
  intro lt384
  have hfl : ∀ t < 89, t < (fpLLLRangeCode myBase L).length := fun t ht => by rw [fpLLLRangeCode_len]; exact ht
  have hsb_lt := mem.hsb_lt
  have hD0 := mem.dEntry_ok (j := 0) (by decide)
  obtain ⟨t0, rt0, hpct0, hmt0, hx6_0, hrt0⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 54) (hfl 54 (by decide)) hpc) hpc (by decide)
  obtain ⟨t1, rt1, hpct1, hmt1, hx6_1, hrt1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 55) (hfl 55 (by decide)) hpct0) hpct0 (by decide)
  have h6_1 : t1.getReg .x6 = BitVec.ofNat 64 (dEntryAddr sb 0) := by
    rw [hx6_1, hrt0 .x18 (by decide), hx18, hx6_0, lllr_lui_053, bv64_add]; unfold dEntryAddr; congr 1
  have ha_d : ∀ w, 6 ≤ w → w < 14 → BitVec.ofNat 64 (dEntryAddr sb 0) + signExtend12 (BitVec.ofNat 12 (8 * w)) =
      BitVec.ofNat 64 (dEntryAddr sb 0 + 8 * w) := fun w hw6 hw14 => by
    have hse : signExtend12 (BitVec.ofNat 12 (8 * w)) = BitVec.ofNat 64 (8 * w) := by
      have : w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hse, bv64_add]
  obtain ⟨d0, rd0, hpcd0, hmd0, hx5_d0, hrd0⟩ := step_ld_buf_ex (regions := regions) (i := 6) (fetch_of_slice hslice (k := 56) (hfl 56 (by decide)) hpct1) hpct1 hD0.toRead (by decide) (by rw [h6_1]; exact ha_d 6 (by decide) (by decide)) (by decide)
  obtain ⟨d1, rd1, hpcd1, hmd1, hx7_d1, hrd1⟩ := step_ld_buf_ex (regions := regions) (i := 7) (fetch_of_slice hslice (k := 57) (hfl 57 (by decide)) hpcd0) hpcd0 hD0.toRead (by decide) (by rw [hrd0 .x6 (by decide), h6_1]; exact ha_d 7 (by decide) (by decide)) (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx5_d2, hrd2⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 58) (hfl 58 (by decide)) hpcd1) hpcd1 (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx7_d3, hrd3⟩ := step_ld_buf_ex (regions := regions) (i := 8) (fetch_of_slice hslice (k := 59) (hfl 59 (by decide)) hpcd2) hpcd2 hD0.toRead (by decide) (by rw [hrd2 .x6 (by decide), hrd1 .x6 (by decide), hrd0 .x6 (by decide), h6_1]; exact ha_d 8 (by decide) (by decide)) (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx5_d4, hrd4⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 60) (hfl 60 (by decide)) hpcd3) hpcd3 (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hx7_d5, hrd5⟩ := step_ld_buf_ex (regions := regions) (i := 9) (fetch_of_slice hslice (k := 61) (hfl 61 (by decide)) hpcd4) hpcd4 hD0.toRead (by decide) (by rw [hrd4 .x6 (by decide), hrd3 .x6 (by decide), hrd2 .x6 (by decide), hrd1 .x6 (by decide), hrd0 .x6 (by decide), h6_1]; exact ha_d 9 (by decide) (by decide)) (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx5_d6, hrd6⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 62) (hfl 62 (by decide)) hpcd5) hpcd5 (by decide)
  obtain ⟨d7, rd7, hpcd7, hmd7, hx7_d7, hrd7⟩ := step_ld_buf_ex (regions := regions) (i := 10) (fetch_of_slice hslice (k := 63) (hfl 63 (by decide)) hpcd6) hpcd6 hD0.toRead (by decide) (by rw [hrd6 .x6 (by decide), hrd5 .x6 (by decide), hrd4 .x6 (by decide), hrd3 .x6 (by decide), hrd2 .x6 (by decide), hrd1 .x6 (by decide), hrd0 .x6 (by decide), h6_1]; exact ha_d 10 (by decide) (by decide)) (by decide)
  obtain ⟨d8, rd8, hpcd8, hmd8, hx5_d8, hrd8⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 64) (hfl 64 (by decide)) hpcd7) hpcd7 (by decide)
  obtain ⟨d9, rd9, hpcd9, hmd9, hx7_d9, hrd9⟩ := step_ld_buf_ex (regions := regions) (i := 11) (fetch_of_slice hslice (k := 65) (hfl 65 (by decide)) hpcd8) hpcd8 hD0.toRead (by decide) (by rw [hrd8 .x6 (by decide), hrd7 .x6 (by decide), hrd6 .x6 (by decide), hrd5 .x6 (by decide), hrd4 .x6 (by decide), hrd3 .x6 (by decide), hrd2 .x6 (by decide), hrd1 .x6 (by decide), hrd0 .x6 (by decide), h6_1]; exact ha_d 11 (by decide) (by decide)) (by decide)
  obtain ⟨d10, rd10, hpcd10, hmd10, hx5_d10, hrd10⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 66) (hfl 66 (by decide)) hpcd9) hpcd9 (by decide)
  obtain ⟨d11, rd11, hpcd11, hmd11, hx7_d11, hrd11⟩ := step_ld_buf_ex (regions := regions) (i := 12) (fetch_of_slice hslice (k := 67) (hfl 67 (by decide)) hpcd10) hpcd10 hD0.toRead (by decide) (by rw [hrd10 .x6 (by decide), hrd9 .x6 (by decide), hrd8 .x6 (by decide), hrd7 .x6 (by decide), hrd6 .x6 (by decide), hrd5 .x6 (by decide), hrd4 .x6 (by decide), hrd3 .x6 (by decide), hrd2 .x6 (by decide), hrd1 .x6 (by decide), hrd0 .x6 (by decide), h6_1]; exact ha_d 12 (by decide) (by decide)) (by decide)
  obtain ⟨d12, rd12, hpcd12, hmd12, hx5_d12, hrd12⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 68) (hfl 68 (by decide)) hpcd11) hpcd11 (by decide)
  obtain ⟨d13, rd13, hpcd13, hmd13, hx7_d13, hrd13⟩ := step_ld_buf_ex (regions := regions) (i := 13) (fetch_of_slice hslice (k := 69) (hfl 69 (by decide)) hpcd12) hpcd12 hD0.toRead (by decide) (by rw [hrd12 .x6 (by decide), hrd11 .x6 (by decide), hrd10 .x6 (by decide), hrd9 .x6 (by decide), hrd8 .x6 (by decide), hrd7 .x6 (by decide), hrd6 .x6 (by decide), hrd5 .x6 (by decide), hrd4 .x6 (by decide), hrd3 .x6 (by decide), hrd2 .x6 (by decide), hrd1 .x6 (by decide), hrd0 .x6 (by decide), h6_1]; exact ha_d 13 (by decide) (by decide)) (by decide)
  obtain ⟨d14, rd14, hpcd14, hmd14, hx5_d14, hrd14⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 70) (hfl 70 (by decide)) hpcd13) hpcd13 (by decide)
  have hm_d14 : d14.mem = s0.mem :=
    hmd14.trans (hmd13.trans (hmd12.trans (hmd11.trans (hmd10.trans (hmd9.trans (hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans (hmd0.trans (hmt1.trans hmt0)))))))))))))))
  have hreg_d14 : ∀ r, IsCalleeSaved r → d14.getReg r = s0.getReg r := fun r hcs => by
    have hnt := sr_cs_notTemp hcs
    exact (hrd14 r hnt.1).trans ((hrd13 r hnt.2.2.1).trans ((hrd12 r hnt.1).trans ((hrd11 r hnt.2.2.1).trans
      ((hrd10 r hnt.1).trans ((hrd9 r hnt.2.2.1).trans ((hrd8 r hnt.1).trans ((hrd7 r hnt.2.2.1).trans
        ((hrd6 r hnt.1).trans ((hrd5 r hnt.2.2.1).trans ((hrd4 r hnt.1).trans ((hrd3 r hnt.2.2.1).trans
          ((hrd2 r hnt.1).trans ((hrd1 r hnt.2.2.1).trans ((hrd0 r hnt.1).trans ((hrt1 r hnt.2.1).trans (hrt0 r hnt.2.1))))))))))))))))
  have hx5_iff : d14.getReg .x5 = 0#64 ↔ lt384 := by
    have hr : ∀ st : State, st.mem = s0.mem → ∀ a, rdW st a = rdW s0 a := fun _ hm a => by unfold rdW MachineState.getMem; rw [hm]
    have hm1 : t1.mem = s0.mem := hmt1.trans hmt0
    have hval : d14.getReg .x5 =
        (((((((rdW s0 (dEntryAddr sb 0 + 8 * 6) ||| rdW s0 (dEntryAddr sb 0 + 8 * 7)) |||
               rdW s0 (dEntryAddr sb 0 + 8 * 8)) ||| rdW s0 (dEntryAddr sb 0 + 8 * 9)) |||
             rdW s0 (dEntryAddr sb 0 + 8 * 10)) ||| rdW s0 (dEntryAddr sb 0 + 8 * 11)) |||
           rdW s0 (dEntryAddr sb 0 + 8 * 12)) ||| rdW s0 (dEntryAddr sb 0 + 8 * 13)) := by
      rw [hx5_d14, hrd13 .x5 (by decide), hx5_d12, hrd11 .x5 (by decide), hx5_d10, hrd9 .x5 (by decide),
          hx5_d8, hrd7 .x5 (by decide), hx5_d6, hrd5 .x5 (by decide), hx5_d4, hrd3 .x5 (by decide),
          hx5_d2, hrd1 .x5 (by decide), hx5_d0, hx7_d1, hx7_d3, hx7_d5, hx7_d7, hx7_d9, hx7_d11, hx7_d13,
          hr t1 hm1, hr d0 (hmd0.trans hm1), hr d2 (hmd2.trans (hmd1.trans (hmd0.trans hm1))),
          hr d4 (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans (hmd0.trans hm1))))),
          hr d6 (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans (hmd0.trans hm1))))))),
          hr d8 (hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans (hmd0.trans hm1))))))))),
          hr d10 (hmd10.trans (hmd9.trans (hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans (hmd0.trans hm1))))))))))),
          hr d12 (hmd12.trans (hmd11.trans (hmd10.trans (hmd9.trans (hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans (hmd0.trans hm1)))))))))))))]
    dsimp only [lt384]
    rw [hval, lllr_bor_zero_iff, lllr_bor_zero_iff, lllr_bor_zero_iff, lllr_bor_zero_iff, lllr_bor_zero_iff, lllr_bor_zero_iff, lllr_bor_zero_iff, getS14_lt_pow384_iff hnn]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨h6, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ w hw6 hw14
      have : w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h6
      · exact h7
      · exact h8
      · exact h9
      · exact h10
      · exact h11
      · exact h12
      · exact h13
    · intro h; exact ⟨⟨⟨⟨⟨⟨⟨h 6 (by decide) (by decide), h 7 (by decide) (by decide)⟩, h 8 (by decide) (by decide)⟩, h 9 (by decide) (by decide)⟩, h 10 (by decide) (by decide)⟩, h 11 (by decide) (by decide)⟩, h 12 (by decide) (by decide)⟩, h 13 (by decide) (by decide)⟩
  have rpre := (((((((((((((((rt0.thenDo rt1).thenDo rd0).thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8).thenDo rd9).thenDo rd10).thenDo rd11).thenDo rd12).thenDo rd13).thenDo rd14
  by_cases hlt : lt384
  · obtain ⟨e1, re1, hpce1, hme1, hre1⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 71) (hfl 71 (by decide)) hpcd14) hpcd14
        (by rw [getReg_x0]; exact hx5_iff.mpr hlt)
    obtain ⟨e2, re2, hpce2, hme2, hx10_e2, hre2⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 72) (hfl 72 (by decide)) hpce1) hpce1 (by decide)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 73) (hfl 73 (by decide)) hpce2) hpce2
        (lllr_pcAt_jl myBase (by omega) (by decide) (by decide))
    refine ⟨sf, (GuardedRunsLe.of_exact (((rpre.thenDo re1).thenDo re2).thenDo rf)).mono (by omega) (by omega),
      by simp only [hlt, ↓reduceIte]; exact hpcf,
      hmf.trans (hme2.trans (hme1.trans hm_d14)),
      fun _ => by rw [hrf .x10, hx10_e2, sext12_one],
      fun r hcs => (hrf r).trans ((hre2 r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans ((hre1 r).trans (hreg_d14 r hcs)))⟩
  · obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 71) (hfl 71 (by decide)) hpcd14) hpcd14
        (by rw [getReg_x0]; intro h; exact hlt (hx5_iff.mp h))
        (lllr_pcAt_br myBase (by omega) (by decide) (by decide))
    refine ⟨sf, (GuardedRunsLe.of_exact (rpre.thenDo rf)).mono (by omega) (by omega),
      by simp only [hlt, ↓reduceIte]; exact hpcf,
      hmf.trans hm_d14, fun h => absurd h hlt,
      fun r hcs => (hrf r).trans (hreg_d14 r hcs)⟩

/-- Single iteration of `fpLLLRangeCode` (`pc = myBase + 18`, `lo ≤ i < hi`):
transitions either back to `myBase + 18` (`i' = i + 1, pot' ≤ pot` OR `i' = i - 1, pot' < pot`),
or exits early to `myBase + 77` with `a0 = 1#64` and `C.Early sf`. -/
private theorem fpLLL_iter_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k lo hi sh2 trackPsi i : Nat} {L : Step0LLLBases} {s0 : State}
    (hslice : SliceAt image myBase (fpLLLRangeCode myBase L))
    (hL : L.SlicesOk image) (hmy : myBase + 89 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hlo_i : lo ≤ i) (hi_lt : i < hi) (hhi : hi ≤ k)
    (hsh2 : sh2 ≤ 384) (htp : trackPsi ≤ 1)
    (C : LLLLoopContract sb k lo hi sh2 trackPsi)
    (hinv : C.Inv i s0)
    (hpc : s0.pc = pcAt (myBase + 18))
    (hx18 : s0.getReg .x18 = BitVec.ofNat 64 sb)
    (hx19 : s0.getReg .x19 = BitVec.ofNat 64 k)
    (hx20 : s0.getReg .x20 = BitVec.ofNat 64 lo)
    (hx21 : s0.getReg .x21 = BitVec.ofNat 64 hi)
    (hx22 : s0.getReg .x22 = BitVec.ofNat 64 sh2)
    (hx23 : s0.getReg .x23 = BitVec.ofNat 64 trackPsi)
    (hx24 : s0.getReg .x24 = BitVec.ofNat 64 i) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf LLL_ITER_CYC LLL_ITER_CYC ∧
      MemExcept s0 sf (LLLBodyMod sb k lo hi trackPsi) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → sf.getReg r = s0.getReg r) ∧
      ((sf.pc = pcAt (myBase + 18) ∧
        ((sf.getReg .x24 = BitVec.ofNat 64 (i + 1) ∧ C.Inv (i + 1) sf ∧ C.pot sf ≤ C.pot s0) ∨
         (lo < i ∧ sf.getReg .x24 = BitVec.ofNat 64 (i - 1) ∧ C.Inv (i - 1) sf ∧ C.pot sf < C.pot s0))) ∨
       (sf.pc = pcAt (myBase + 77) ∧ sf.getReg .x10 = 1#64 ∧ i = 0 ∧ trackPsi ≠ 0 ∧ C.Early sf)) := by
  have hfl : ∀ t < 89, t < (fpLLLRangeCode myBase L).length := fun t ht => by rw [fpLLLRangeCode_len]; exact ht
  have hsb_lt := mem.hsb_lt
  obtain ⟨G0, MU0, D0, hG0, hMU0, hD0, hD0_pos, hG0_fit, hT0_fit, hP0_fit, hM0_fit, hcont0⟩ :=
    C.step_valid i s0 hlo_i hi_lt hinv
  have hlt_hi : (s0.getReg .x24).toNat < (s0.getReg .x21).toNat := by
    rw [hx24, hx21, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpc) hpc hlt_hi
  -- Phase A (19..30 -> 31): if i > 0 run fpCholRow(mode=0) + fpSizeRed; if i == 0 skip to 31
  have hphaseA : ∃ s_sr : State, GuardedRunsLe regions image s1 s_sr 300000000 300000000 ∧
      s_sr.pc = pcAt (myBase + 31) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → s_sr.getReg r = s0.getReg r) ∧
      MemExcept s0 s_sr (LLLBodyMod sb k lo hi trackPsi) ∧
      ∃ G1,
        (∀ j < i + 1, G1 i j = rowGram4 s_sr (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ (384 - sh2)) ∧
        (∀ a < i, ∀ b < a, getS s_sr (muTriAddr sb a b) 7 = MU0 a b) ∧
        (∀ j < i, getS s_sr (dEntryAddr sb j) 14 = D0 j) ∧
        (∀ j < i + 1, -(2 ^ 895 : Int) ≤ G1 i j ∧ G1 i j < 2 ^ 895) ∧
        (∀ j < i + 1, ∀ l < j,
          let fac := if j < i then MU0 j l else fpCholMUShift G1 MU0 D0 i l;
          let trm := (fac * fpCholRShift G1 MU0 D0 i l) / (2 : Int) ^ FP_P;
          -(2 ^ 895 : Int) ≤ trm ∧ trm < 2 ^ 895) ∧
        (∀ j < i + 1, ∀ l ≤ j, -(2 ^ 895 : Int) ≤ fpCholPart G1 MU0 D0 i j l ∧ fpCholPart G1 MU0 D0 i j l < 2 ^ 895) ∧
        (∀ j < i, -(2 ^ 895 : Int) ≤ fpCholMUShift G1 MU0 D0 i j ∧ fpCholMUShift G1 MU0 D0 i j < 2 ^ 895) ∧
        ∀ (s_c1 : State),
          MemExcept s_sr s_c1 (CholMod sb) →
          (∀ j < i + 1, getS s_c1 (rRowAddr sb j) 14 = fpCholRShift G1 MU0 D0 i j) →
          (∀ j < i, getS s_c1 (muRowAddr sb j) 14 = fpCholMUShift G1 MU0 D0 i j) →
          let m := fpCholMUShift G1 MU0 D0 i (i - 1);
          let d := D0 (i - 1);
          let r := fpCholRShift G1 MU0 D0 i i;
          let swapCond := 100 * (r + (((m * m) / (2 : Int) ^ 384) * d) / (2 : Int) ^ 384) < 99 * d;
          (lo < i →
            (-(2 ^ 895 : Int) ≤ (m * m) / (2 : Int) ^ 384 ∧ (m * m) / (2 : Int) ^ 384 < 2 ^ 895) ∧
            (-(2 ^ 895 : Int) ≤ (((m * m) / (2 : Int) ^ 384) * d) / (2 : Int) ^ 384 ∧ (((m * m) / (2 : Int) ^ 384) * d) / (2 : Int) ^ 384 < 2 ^ 895) ∧
            (-(2 ^ 895 : Int) ≤ r + (((m * m) / (2 : Int) ^ 384) * d) / (2 : Int) ^ 384 ∧ r + (((m * m) / (2 : Int) ^ 384) * d) / (2 : Int) ^ 384 < 2 ^ 895) ∧
            (-(2 ^ 895 : Int) ≤ 100 * (r + (((m * m) / (2 : Int) ^ 384) * d) / (2 : Int) ^ 384) ∧ 100 * (r + (((m * m) / (2 : Int) ^ 384) * d) / (2 : Int) ^ 384) < 2 ^ 895) ∧
            (-(2 ^ 895 : Int) ≤ 99 * d ∧ 99 * d < 2 ^ 895)) ∧
          (∀ j < i, -(2 ^ 447 : Int) ≤ fpCholMUShift G1 MU0 D0 i j ∧ fpCholMUShift G1 MU0 D0 i j < 2 ^ 447) ∧
          (i = 0 → trackPsi ≠ 0 → 0 ≤ fpCholRShift G1 MU0 D0 0 0) ∧
          (∀ (s_sw : State), lo < i → swapCond →
            (∀ a, a < 2 ^ 64 → ¬(LovTestMod sb a ∨ SwapRowsMod sb k i trackPsi a) → rdW s_sw a = rdW s_c1 a) →
            (∀ c < k, getS s_sw (bEntryAddr sb k (i - 1) c) 4 = getS s_c1 (bEntryAddr sb k i c) 4 ∧
                      getS s_sw (bEntryAddr sb k i c) 4 = getS s_c1 (bEntryAddr sb k (i - 1) c) 4) →
            (trackPsi ≠ 0 →
              getU s_sw (psiEntryAddr sb (i - 1)) 4 = getU s_c1 (psiEntryAddr sb i) 4 ∧
              getU s_sw (psiEntryAddr sb i) 4 = getU s_c1 (psiEntryAddr sb (i - 1)) 4) →
            C.Inv (i - 1) s_sw ∧ C.pot s_sw < C.pot s0) ∧
          (∀ (s_st : State), (i = lo ∨ ¬swapCond) →
            (∀ a, a < 2 ^ 64 → ¬(LovTestMod sb a ∨ StoreRowMod sb i a) → rdW s_st a = rdW s_c1 a) →
            (∀ j < i, getS s_st (muTriAddr sb i j) 7 = fpCholMUShift G1 MU0 D0 i j) →
            getS s_st (dEntryAddr sb i) 14 = fpCholRShift G1 MU0 D0 i i →
            ((i = 0 ∧ trackPsi ≠ 0 ∧ getS s_st (dEntryAddr sb 0) 14 < (2 : Int) ^ 384) → C.Early s_st) ∧
            (¬(i = 0 ∧ trackPsi ≠ 0 ∧ getS s_st (dEntryAddr sb 0) 14 < (2 : Int) ^ 384) →
              C.Inv (i + 1) s_st ∧ C.pot s_st ≤ C.pot s0)) := by
    by_cases hi0 : i = 0
    · obtain ⟨s2, r2, hpc2, hm2, hr2⟩ :=
        step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpc1) hpc1
          (by rw [hr1 .x24, hx24, hi0, getReg_x0]) (lllr_pcAt_br myBase (by omega) (by decide) (by decide))
      obtain ⟨Bmat, psi, p, sr0, _, _, _, _, _, _, hcont_sr⟩ := hcont0 s0 (MemExcept.refl _ _) (fun _ hj => absurd hj (by omega))
      obtain ⟨G1, hG1, hG1_fit, hT1_fit, hP1_fit, hM1_fit, hcont_c1⟩ := hcont_sr s0 (fun _ => rfl) (fun h1 => by omega)
      have hm2_0 : s2.mem = s0.mem := hm2.trans hm1
      refine ⟨s2, (GuardedRunsLe.of_exact r2).mono (by omega) (by omega), hpc2,
        fun r _ _ => (hr2 r).trans (hr1 r), MemExcept.of_mem_eq hm2_0 _,
        G1,
        fun j hj => by
          rw [hG1 j hj]; unfold rowGram4; congr 1
          exact Finset.sum_congr rfl (fun c _ => by
            rw [getS_congr (s := s2) (s' := s0) fun _ _ => by unfold rdW MachineState.getMem; rw [hm2_0],
                getS_congr (s := s2) (s' := s0) fun _ _ => by unfold rdW MachineState.getMem; rw [hm2_0]]),
        fun a ha => absurd ha (by omega), fun j hj => absurd hj (by omega),
        hG1_fit, hT1_fit, hP1_fit, hM1_fit,
        fun s_c1 hme_c1 => hcont_c1 s_c1 (fun a ha hnot => (hme_c1 a ha hnot).trans (by unfold rdW MachineState.getMem; rw [hm2_0]))⟩
    · have hne0 : s1.getReg .x24 ≠ s1.getReg .x0 := by
        rw [hr1 .x24, hx24, getReg_x0]; intro h
        have h1 := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at h1; omega
      obtain ⟨a0, ra0, hpca0, hma0, hra0⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpc1) hpc1 hne0
      obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpca0) hpca0 (by decide)
      obtain ⟨a2, ra2, hpca2, hma2, hx11_a2, hra2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpca1) hpca1 (by decide)
      obtain ⟨a3, ra3, hpca3, hma3, hx12_a3, hra3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpca2) hpca2 (by decide)
      obtain ⟨a4, ra4, hpca4, hma4, hx13_a4, hra4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 23) (hfl 23 (by decide)) hpca3) hpca3 (by decide)
      obtain ⟨a5, ra5, hpca5, hma5, hx14_a5, hra5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpca4) hpca4 (by decide)
      obtain ⟨ac, rjac, hpcac, hmac, hx1ac, hrac⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpca5) hpca5 (pcAt_jl_small (by omega) (by have := hL.hbChol; omega)) (by decide)
      have hmac_0 : ac.mem = s0.mem := hmac.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans (hma0.trans hm1))))))
      have hreg_ac : ∀ r, IsCalleeSaved r → r ≠ .x1 → ac.getReg r = s0.getReg r := fun r hcs h1 => by
        have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h14 : r ≠ .x14 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrac r h1).trans ((hra5 r h14).trans ((hra4 r h13).trans ((hra3 r h12).trans ((hra2 r h11).trans ((hra1 r h10).trans ((hra0 r).trans (hr1 r)))))))
      obtain ⟨s_c0, rchol0, hpcc0, hme_c0, hreg_c0, _, hmu_c0⟩ :=
        fpCholRow_spec (mode := 0) hL.hChol hL.hGram hL.hB hL.hbChol hL.hbGram mem hk1 hk65 (by omega) (by decide) (by omega) hsh2 (by omega)
          G0 MU0 D0
          (fun j hj => by
            rw [hG0 j (by omega)]; unfold rowGram4; congr 1
            exact Finset.sum_congr rfl (fun c _ => by
              rw [getS_congr (s := ac) (s' := s0) fun _ _ => by unfold rdW MachineState.getMem; rw [hmac_0],
                  getS_congr (s := ac) (s' := s0) fun _ _ => by unfold rdW MachineState.getMem; rw [hmac_0]]))
          (fun a ha b hb => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmac_0]).trans (hMU0 a ha b hb))
          (fun j hj => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmac_0]).trans (hD0 j hj))
          hD0_pos (fun j hj => hG0_fit j (by omega))
          (fun j hj l hl => by have hj' : j < i := (by omega); simp only [hj', ↓reduceIte]; exact hT0_fit j hj' l hl)
          (fun j hj l hl => hP0_fit j (by omega) l hl) hM0_fit hpcac hx1ac
          (by rw [hrac .x10 (by decide), hra5 .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_a1, hra0 .x18, hr1 .x18, hx18])
          (by rw [hrac .x11 (by decide), hra5 .x11 (by decide), hra4 .x11 (by decide), hra3 .x11 (by decide), hx11_a2, hra1 .x19 (by decide), hra0 .x19, hr1 .x19, hx19])
          (by rw [hrac .x12 (by decide), hra5 .x12 (by decide), hra4 .x12 (by decide), hx12_a3, hra2 .x24 (by decide), hra1 .x24 (by decide), hra0 .x24, hr1 .x24, hx24])
          (by rw [hrac .x13 (by decide), hra5 .x13 (by decide), hx13_a4, sext12_zero])
          (by rw [hrac .x14 (by decide), hx14_a5, hra4 .x22 (by decide), hra3 .x22 (by decide), hra2 .x22 (by decide), hra1 .x22 (by decide), hra0 .x22, hr1 .x22, hx22])
      have hme_c0_s0 : MemExcept s0 s_c0 (CholMod sb) := fun a ha hnot =>
        (hme_c0 a ha hnot).trans (by unfold rdW MachineState.getMem; rw [hmac_0])
      obtain ⟨Bmat, psi, p, sr0, hB_c0, hp_c0, hsr0_row, hsr0_mu, hsr0_psi, hfit_sr, hcont_sr⟩ := hcont0 s_c0 hme_c0_s0 hmu_c0
      have hreg_sc0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s_c0.getReg r = s0.getReg r := fun r hcs h1 => (hreg_c0 r hcs).trans (hreg_ac r hcs h1)
      -- 26..30: call fpSizeRed(sb, k, i, trackPsi)
      obtain ⟨b1, rb1, hpcb1, hmb1, hx10_b1, hrb1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 26) (hfl 26 (by decide)) hpcc0) hpcc0 (by decide)
      obtain ⟨b2, rb2, hpcb2, hmb2, hx11_b2, hrb2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpcb1) hpcb1 (by decide)
      obtain ⟨b3, rb3, hpcb3, hmb3, hx12_b3, hrb3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpcb2) hpcb2 (by decide)
      obtain ⟨b4, rb4, hpcb4, hmb4, hx13_b4, hrb4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpcb3) hpcb3 (by decide)
      obtain ⟨bc, rjbc, hpcbc, hmbc, hx1bc, hrbc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpcb4) hpcb4 (pcAt_jl_small (by omega) (by have := hL.hbSR; omega)) (by decide)
      have hmbc_c0 : bc.mem = s_c0.mem := hmbc.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))
      have hreg_bc : ∀ r, IsCalleeSaved r → r ≠ .x1 → bc.getReg r = s0.getReg r := fun r hcs h1 => by
        have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrbc r h1).trans ((hrb4 r h13).trans ((hrb3 r h12).trans ((hrb2 r h11).trans ((hrb1 r h10).trans (hreg_sc0 r hcs h1)))))
      have hMU_c0 : ∀ a < i, ∀ b < a, getS s_c0 (muTriAddr sb a b) 7 = MU0 a b := fun a ha b hb => by
        rw [← hMU0 a ha b hb]; exact getS_congr fun w hw => hme_c0_s0 _ (by unfold muTriAddr OFF_MU; have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega) (by unfold CholMod muTriAddr OFF_MU OFF_DIVTMP OFF_R_ROW; have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega)
      have hD_c0 : ∀ j < i, getS s_c0 (dEntryAddr sb j) 14 = D0 j := fun j hj => by
        rw [← hD0 j hj]; exact getS_congr fun w hw => hme_c0_s0 _ (by unfold dEntryAddr OFF_D; omega) (by unfold CholMod dEntryAddr OFF_D OFF_DIVTMP OFF_R_ROW OFF_MU; omega)
      obtain ⟨s_sr, rsr, hpcsr, hme_sr, hreg_sr, hB_sr, hpsi_sr⟩ :=
        fpSizeRed_spec hL.hSizeRed hL.hPsi hL.hB hL.hbSR hL.hbPsi mem hk1 hk65 (by omega) (by omega) htp (by omega)
          Bmat MU0 psi p
          (fun r hr c hc => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmbc_c0]).trans (hB_c0 r hr c hc))
          (fun a ha b hb => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmbc_c0]).trans (hMU_c0 a ha b hb))
          (fun htp1 => let h := hp_c0 htp1; ⟨h.1, h.2.1, (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmbc_c0]).trans h.2.2.1,
            fun r hr => ⟨(h.2.2.2 r hr).1, (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmbc_c0]).trans (h.2.2.2 r hr).2⟩⟩)
          sr0 hsr0_row (fun l hl => (hsr0_mu l hl).trans (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmbc_c0]).symm) hsr0_psi
          (hfit_sr (by omega)).1 (hfit_sr (by omega)).2 hpcbc hx1bc
          (by rw [hrbc .x10 (by decide), hrb4 .x10 (by decide), hrb3 .x10 (by decide), hrb2 .x10 (by decide), hx10_b1, hreg_sc0 .x18 (by decide) (by decide), hx18])
          (by rw [hrbc .x11 (by decide), hrb4 .x11 (by decide), hrb3 .x11 (by decide), hx11_b2, hrb1 .x19 (by decide), hreg_sc0 .x19 (by decide) (by decide), hx19])
          (by rw [hrbc .x12 (by decide), hrb4 .x12 (by decide), hx12_b3, hrb2 .x24 (by decide), hrb1 .x24 (by decide), hreg_sc0 .x24 (by decide) (by decide), hx24])
          (by rw [hrbc .x13 (by decide), hx13_b4, hrb3 .x23 (by decide), hrb2 .x23 (by decide), hrb1 .x23 (by decide), hreg_sc0 .x23 (by decide) (by decide), hx23])
      have hme_sr_c0 : MemExcept s_c0 s_sr (SizeRedMod sb k i trackPsi) := fun a ha hnot =>
        (hme_sr a ha hnot).trans (by unfold rdW MachineState.getMem; rw [hmbc_c0])
      obtain ⟨G1, hG1, hG1_fit, hT1_fit, hP1_fit, hM1_fit, hcont_c1⟩ :=
        hcont_sr s_sr (fun h => absurd h hi0) (fun _ => ⟨hme_sr_c0, hB_sr, hpsi_sr⟩)
      have rA := (((((ra0.thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo rjac
      have rB := (((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rjbc
      have rtotA := (((GuardedRunsLe.of_exact rA).thenDo rchol0).thenDo (GuardedRunsLe.of_exact rB)).thenDo rsr
      refine ⟨s_sr, rtotA.mono (by nlinarith) (by nlinarith), hpcsr,
        fun r hcs h1 => (hreg_sr r hcs).trans (hreg_bc r hcs h1),
        fun a ha hnot => by
          rw [hme_sr_c0 a ha (fun h => hnot (Or.inr (Or.inr ⟨i, hlo_i, hi_lt, Or.inl h⟩))),
              hme_c0_s0 a ha (fun h => hnot (Or.inl h))],
        G1, hG1,
        fun a ha b hb => (getS_congr fun w hw => hme_sr_c0 _ (by unfold muTriAddr OFF_MU; have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega) (by unfold SizeRedMod muTriAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_MU OFF_DIVTMP OFF_FP_TB OFF_BTMP OFF_PB0 OFF_MU_ROW OFF_PSI_ARR; have : i * k + k ≤ 65 * 65 := (by nlinarith); have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega)).trans (hMU_c0 a ha b hb),
        fun j hj => (getS_congr fun w hw => hme_sr_c0 _ (by unfold dEntryAddr OFF_D; omega) (by unfold SizeRedMod dEntryAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_D OFF_DIVTMP OFF_FP_TB OFF_BTMP OFF_PB0 OFF_MU_ROW OFF_PSI_ARR; have : i * k + k ≤ 65 * 65 := (by nlinarith); omega)).trans (hD_c0 j hj),
        hG1_fit, hT1_fit, hP1_fit, hM1_fit, hcont_c1⟩
  obtain ⟨s_sr, rA, hpcsr, hreg_sr, hme_sr, G1, hG1, hMU_sr, hD_sr, hG1_fit, hT1_fit, hP1_fit, hM1_fit, hcont_c1⟩ := hphaseA
  -- Phase B (31..36): post-reduction fpCholRow(sb, k, i, mode=1, sh2)
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpcsr) hpcsr (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx11_c2, hrc2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl 32 (by decide)) hpcc1) hpcc1 (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx12_c3, hrc3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 33) (hfl 33 (by decide)) hpcc2) hpcc2 (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx13_c4, hrc4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 34) (hfl 34 (by decide)) hpcc3) hpcc3 (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx14_c5, hrc5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 35) (hfl 35 (by decide)) hpcc4) hpcc4 (by decide)
  obtain ⟨cc, rjcc, hpccc, hmcc, hx1cc, hrcc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 36) (hfl 36 (by decide)) hpcc5) hpcc5 (pcAt_jl_small (by omega) (by have := hL.hbChol; omega)) (by decide)
  have hmcc_sr : cc.mem = s_sr.mem := hmcc.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))
  have hreg_cc : ∀ r, IsCalleeSaved r → r ≠ .x1 → cc.getReg r = s0.getReg r := fun r hcs h1 => by
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h14 : r ≠ .x14 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrcc r h1).trans ((hrc5 r h14).trans ((hrc4 r h13).trans ((hrc3 r h12).trans ((hrc2 r h11).trans ((hrc1 r h10).trans (hreg_sr r hcs h1))))))
  obtain ⟨s_c1, rchol1, hpcc1', hme_c1, hreg_c1, hR_c1, hMU_c1⟩ :=
    fpCholRow_spec (mode := 1) hL.hChol hL.hGram hL.hB hL.hbChol hL.hbGram mem hk1 hk65 (by omega) (by decide) (by omega) hsh2 (by omega)
      G1 MU0 D0
      (fun j hj => by
        rw [hG1 j hj]; unfold rowGram4; congr 1
        exact Finset.sum_congr rfl (fun c _ => by
          rw [getS_congr (s := cc) (s' := s_sr) fun _ _ => by unfold rdW MachineState.getMem; rw [hmcc_sr],
              getS_congr (s := cc) (s' := s_sr) fun _ _ => by unfold rdW MachineState.getMem; rw [hmcc_sr]]))
      (fun a ha b hb => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmcc_sr]).trans (hMU_sr a ha b hb))
      (fun j hj => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmcc_sr]).trans (hD_sr j hj))
      hD0_pos hG1_fit hT1_fit hP1_fit hM1_fit hpccc hx1cc
      (by rw [hrcc .x10 (by decide), hrc5 .x10 (by decide), hrc4 .x10 (by decide), hrc3 .x10 (by decide), hrc2 .x10 (by decide), hx10_c1, hreg_sr .x18 (by decide) (by decide), hx18])
      (by rw [hrcc .x11 (by decide), hrc5 .x11 (by decide), hrc4 .x11 (by decide), hrc3 .x11 (by decide), hx11_c2, hrc1 .x19 (by decide), hreg_sr .x19 (by decide) (by decide), hx19])
      (by rw [hrcc .x12 (by decide), hrc5 .x12 (by decide), hrc4 .x12 (by decide), hx12_c3, hrc2 .x24 (by decide), hrc1 .x24 (by decide), hreg_sr .x24 (by decide) (by decide), hx24])
      (by rw [hrcc .x13 (by decide), hrc5 .x13 (by decide), hx13_c4, sext12_one])
      (by rw [hrcc .x14 (by decide), hx14_c5, hrc4 .x22 (by decide), hrc3 .x22 (by decide), hrc2 .x22 (by decide), hrc1 .x22 (by decide), hreg_sr .x22 (by decide) (by decide), hx22])
  have hme_c1_sr : MemExcept s_sr s_c1 (CholMod sb) := fun a ha hnot =>
    (hme_c1 a ha hnot).trans (by unfold rdW MachineState.getMem; rw [hmcc_sr])
  have hreg_sc1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s_c1.getReg r = s0.getReg r := fun r hcs h1 => (hreg_c1 r hcs).trans (hreg_cc r hcs h1)
  obtain ⟨hlov_fit, hstore_fit, hd0_nn, hswap_post, hpass_post⟩ := hcont_c1 s_c1 hme_c1_sr hR_c1 hMU_c1
  have rC_pre := ((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rjcc
  have rAB := (((GuardedRunsLe.of_exact r1).thenDo rA).thenDo (GuardedRunsLe.of_exact rC_pre)).thenDo rchol1
  have hme_sc1_s0 : MemExcept s0 s_c1 (LLLBodyMod sb k lo hi trackPsi) := fun a ha hnot => by
    rw [hme_c1_sr a ha (fun h => hnot (Or.inl h))]; exact hme_sr a ha hnot
  -- Shared Pass helper (from pc = myBase + 49)
  have hdoPass : ∀ (s_p : State) (st_p : Nat),
      GuardedRunsLe regions image s0 s_p st_p st_p → st_p ≤ LLL_ITER_CYC - 10000 →
      s_p.pc = pcAt (myBase + 49) →
      (i = lo ∨ ¬(100 * (fpCholRShift G1 MU0 D0 i i + (((fpCholMUShift G1 MU0 D0 i (i - 1) * fpCholMUShift G1 MU0 D0 i (i - 1)) / (2 : Int) ^ 384) * D0 (i - 1)) / (2 : Int) ^ 384) < 99 * D0 (i - 1))) →
      (∀ r, IsCalleeSaved r → r ≠ .x1 → s_p.getReg r = s0.getReg r) →
      MemExcept s_c1 s_p (LovTestMod sb) →
      ∃ sf : State, GuardedRunsLe regions image s0 sf LLL_ITER_CYC LLL_ITER_CYC ∧
        MemExcept s0 sf (LLLBodyMod sb k lo hi trackPsi) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → sf.getReg r = s0.getReg r) ∧
        ((sf.pc = pcAt (myBase + 18) ∧
          ((sf.getReg .x24 = BitVec.ofNat 64 (i + 1) ∧ C.Inv (i + 1) sf ∧ C.pot sf ≤ C.pot s0) ∨
           (lo < i ∧ sf.getReg .x24 = BitVec.ofNat 64 (i - 1) ∧ C.Inv (i - 1) sf ∧ C.pot sf < C.pot s0))) ∨
         (sf.pc = pcAt (myBase + 77) ∧ sf.getReg .x10 = 1#64 ∧ i = 0 ∧ trackPsi ≠ 0 ∧ C.Early sf)) := by
    intro s_p st_p rp hstp hpcp hpass_ok hreg_p hme_p
    obtain ⟨p1, rp1, hpcp1, hmp1, hx10_p1, hrp1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 49) (hfl 49 (by decide)) hpcp) hpcp (by decide)
    obtain ⟨p2, rp2, hpcp2, hmp2, hx11_p2, hrp2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 50) (hfl 50 (by decide)) hpcp1) hpcp1 (by decide)
    obtain ⟨pc_, rjpc, hpcpc, hmpc, hx1pc, hrpc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 51) (hfl 51 (by decide)) hpcp2) hpcp2 (pcAt_jl_small (by omega) (by have := hL.hbStore; omega)) (by decide)
    have hmpc_p : pc_.mem = s_p.mem := hmpc.trans (hmp2.trans hmp1)
    have hreg_pc : ∀ r, IsCalleeSaved r → r ≠ .x1 → pc_.getReg r = s0.getReg r := fun r hcs h1 => by
      have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrpc r h1).trans ((hrp2 r h11).trans ((hrp1 r h10).trans (hreg_p r hcs h1)))
    have hMU_pc : ∀ j < i, getS pc_ (muRowAddr sb j) 14 = fpCholMUShift G1 MU0 D0 i j := fun j hj => by
      rw [← hMU_c1 j hj]; exact getS_congr fun w hw => by
        have : rdW pc_ (muRowAddr sb j + 8 * w) = rdW s_p (muRowAddr sb j + 8 * w) := by unfold rdW MachineState.getMem; rw [hmpc_p]
        rw [this]; exact hme_p _ (by unfold muRowAddr OFF_MU_ROW; omega) (by unfold LovTestMod muRowAddr fpSlotAddr OFF_MU_ROW OFF_DIVTMP OFF_FP_TB; omega)
    have hR_pc : getS pc_ (rRowAddr sb i) 14 = fpCholRShift G1 MU0 D0 i i := by
      rw [← hR_c1 i (by omega)]; exact getS_congr fun w hw => by
        have : rdW pc_ (rRowAddr sb i + 8 * w) = rdW s_p (rRowAddr sb i + 8 * w) := by unfold rdW MachineState.getMem; rw [hmpc_p]
        rw [this]; exact hme_p _ (by unfold rRowAddr OFF_R_ROW; omega) (by unfold LovTestMod rRowAddr fpSlotAddr OFF_R_ROW OFF_DIVTMP OFF_FP_TB; omega)
    obtain ⟨s_st, rstore, hpcst, hme_st, hreg_st, hMU_st, hD_st⟩ :=
      fpStoreRow_spec (i := i) hL.hStore hL.hB hL.hbStore mem (by omega) (by omega)
        (fun j hj => by rw [hMU_pc j hj]; exact hstore_fit j hj) hpcpc hx1pc
        (by rw [hrpc .x10 (by decide), hrp2 .x10 (by decide), hx10_p1, hreg_p .x18 (by decide) (by decide), hx18])
        (by rw [hrpc .x11 (by decide), hx11_p2, hrp1 .x24 (by decide), hreg_p .x24 (by decide) (by decide), hx24])
    have hMU_st' : ∀ j < i, getS s_st (muTriAddr sb i j) 7 = fpCholMUShift G1 MU0 D0 i j := fun j hj => (hMU_st j hj).trans (hMU_pc j hj)
    have hD_st' : getS s_st (dEntryAddr sb i) 14 = fpCholRShift G1 MU0 D0 i i := hD_st.trans hR_pc
    have hme_st_c1 : ∀ a, a < 2 ^ 64 → ¬(LovTestMod sb a ∨ StoreRowMod sb i a) → rdW s_st a = rdW s_c1 a := fun a ha hnot => by
      rw [hme_st a ha (fun h => hnot (Or.inr h))]; have : rdW pc_ a = rdW s_p a := by unfold rdW MachineState.getMem; rw [hmpc_p]
      rw [this]; exact hme_p a ha (fun h => hnot (Or.inl h))
    have hme_st_s0 : MemExcept s0 s_st (LLLBodyMod sb k lo hi trackPsi) := fun a ha hnot => by
      rw [hme_st_c1 a ha (by rintro (h | h); exact hnot (Or.inr (Or.inl h)); exact hnot (Or.inr (Or.inr ⟨i, hlo_i, hi_lt, Or.inr (Or.inl h)⟩)))]
      exact hme_sc1_s0 a ha hnot
    have hreg_sst : ∀ r, IsCalleeSaved r → r ≠ .x1 → s_st.getReg r = s0.getReg r := fun r hcs h1 => (hreg_st r hcs).trans (hreg_pc r hcs h1)
    have rP_pre := (rp1.thenDo rp2).thenDo rjpc
    have rP_mid := (rp.thenDo (GuardedRunsLe.of_exact rP_pre)).thenDo rstore
    -- Shared inc_i helper (74..75 -> 18) passing `sf` directly to `hpass_post`!
    have hinc : ∀ (s74 : State) (st74 : Nat),
        GuardedRunsLe regions image s0 s74 st74 st74 → st74 + 2 ≤ LLL_ITER_CYC →
        s74.pc = pcAt (myBase + 74) → s74.mem = s_st.mem →
        (∀ r, IsCalleeSaved r → r ≠ .x1 → s74.getReg r = s0.getReg r) →
        ¬(i = 0 ∧ trackPsi ≠ 0 ∧ getS s_st (dEntryAddr sb 0) 14 < (2 : Int) ^ 384) →
        ∃ sf : State, GuardedRunsLe regions image s0 sf LLL_ITER_CYC LLL_ITER_CYC ∧
          MemExcept s0 sf (LLLBodyMod sb k lo hi trackPsi) ∧
          (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → sf.getReg r = s0.getReg r) ∧
          ((sf.pc = pcAt (myBase + 18) ∧
            ((sf.getReg .x24 = BitVec.ofNat 64 (i + 1) ∧ C.Inv (i + 1) sf ∧ C.pot sf ≤ C.pot s0) ∨
             (lo < i ∧ sf.getReg .x24 = BitVec.ofNat 64 (i - 1) ∧ C.Inv (i - 1) sf ∧ C.pot sf < C.pot s0))) ∨
           (sf.pc = pcAt (myBase + 77) ∧ sf.getReg .x10 = 1#64 ∧ i = 0 ∧ trackPsi ≠ 0 ∧ C.Early sf)) := fun s74 st74 r74 hst74 hpc74 hm74 hreg74 hnoE => by
      obtain ⟨q1, rq1, hpcq1, hmq1, hx24_q1, hrq1⟩ :=
        step_addi_nat_ex (regions := regions) (off := 1) (fetch_of_slice hslice (k := 74) (hfl 74 (by decide)) hpc74) hpc74
          (by decide) ((hreg74 .x24 (by decide) (by decide)).trans hx24) (by decide)
      obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 75) (hfl 75 (by decide)) hpcq1) hpcq1
          (lllr_pcAt_jl myBase (by omega) (by decide) (by decide))
      have hm_f : sf.mem = s_st.mem := hmf.trans (hmq1.trans hm74)
      have rd_f : ∀ a, rdW sf a = rdW s_st a := fun a => by unfold rdW MachineState.getMem; rw [hm_f]
      have hpost := hpass_post sf hpass_ok
        (fun a ha hnot => (rd_f a).trans (hme_st_c1 a ha hnot))
        (fun j hj => (getS_congr fun _ _ => rd_f _).trans (hMU_st' j hj))
        ((getS_congr fun _ _ => rd_f _).trans hD_st')
      have hnoE' : ¬(i = 0 ∧ trackPsi ≠ 0 ∧ getS sf (dEntryAddr sb 0) 14 < (2 : Int) ^ 384) := by
        have heq : getS sf (dEntryAddr sb 0) 14 = getS s_st (dEntryAddr sb 0) 14 := getS_congr fun _ _ => rd_f _
        rw [heq]; exact hnoE
      obtain ⟨hinv', hpot'⟩ := hpost.2 hnoE'
      exact ⟨sf, (r74.thenDo (GuardedRunsLe.of_exact (rq1.thenDo rf))).mono (by omega) (by omega),
        fun a ha hnot => (rd_f a).trans (hme_st_s0 a ha hnot),
        fun r hcs h1 h24 => (hrf r).trans ((hrq1 r h24).trans (hreg74 r hcs h1)),
        Or.inl ⟨hpcf, Or.inl ⟨(hrf .x24).trans hx24_q1, hinv', hpot'⟩⟩⟩
    -- 52..73: branch on i == 0 and trackPsi != 0
    by_cases hi0 : i = 0
    · obtain ⟨q52, rq52, hpc52, hmq52, hrq52⟩ :=
        step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 52) (hfl 52 (by decide)) hpcst) hpcst
          (by rw [hreg_sst .x24 (by decide) (by decide), hx24, hi0, getReg_x0])
      by_cases htp0 : trackPsi = 0
      · obtain ⟨q53, rq53, hpc53, hmq53, hrq53⟩ :=
          step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 53) (hfl 53 (by decide)) hpc52) hpc52
            (by rw [hrq52 .x23, hreg_sst .x23 (by decide) (by decide), hx23, htp0, getReg_x0])
            (lllr_pcAt_br myBase (by omega) (by decide) (by decide))
        exact hinc q53 _ (rP_mid.thenDo (GuardedRunsLe.of_exact (rq52.thenDo rq53))) (by unfold LLL_ITER_CYC at *; omega)
          hpc53 (hmq53.trans hmq52) (fun r hcs h1 => (hrq53 r).trans ((hrq52 r).trans (hreg_sst r hcs h1))) (fun h => h.2.1 htp0)
      · have hne_tp : q52.getReg .x23 ≠ q52.getReg .x0 := by
          rw [hrq52 .x23, hreg_sst .x23 (by decide) (by decide), hx23, getReg_x0]; intro h
          have h1 := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at h1; omega
        obtain ⟨q53, rq53, hpc53, hmq53, hrq53⟩ :=
          step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 53) (hfl 53 (by decide)) hpc52) hpc52 hne_tp
        have hm53 : q53.mem = s_st.mem := hmq53.trans hmq52
        have hd0_53 : getS q53 (dEntryAddr sb 0) 14 = getS s_st (dEntryAddr sb 0) 14 := getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm53]
        have hnn_53 : 0 ≤ getS q53 (dEntryAddr sb 0) 14 := by
          rw [hd0_53]; subst hi0; rw [hD_st']; exact hd0_nn rfl htp0
        obtain ⟨q54, rq54, hpc54, hmq54, hx10_54, hrq54⟩ :=
          lll_check_d0_spec hslice mem hnn_53 hpc53 ((hrq53 .x18).trans ((hrq52 .x18).trans ((hreg_sst .x18 (by decide) (by decide)).trans hx18)))
        rw [hd0_53] at hpc54 hx10_54
        have hm54 : q54.mem = s_st.mem := hmq54.trans hm53
        have hreg54 : ∀ r, IsCalleeSaved r → r ≠ .x1 → q54.getReg r = s0.getReg r :=
          fun r hcs h1 => (hrq54 r hcs).trans ((hrq53 r).trans ((hrq52 r).trans (hreg_sst r hcs h1)))
        by_cases hlt384 : getS s_st (dEntryAddr sb 0) 14 < (2 : Int) ^ 384
        · simp only [hlt384, ↓reduceIte] at hpc54
          have rd_54 : ∀ a, rdW q54 a = rdW s_st a := fun a => by unfold rdW MachineState.getMem; rw [hm54]
          have hpost := hpass_post q54 hpass_ok
            (fun a ha hnot => (rd_54 a).trans (hme_st_c1 a ha hnot))
            (fun j hj => (getS_congr fun _ _ => rd_54 _).trans (hMU_st' j hj))
            ((getS_congr fun _ _ => rd_54 _).trans hD_st')
          have hlt54 : getS q54 (dEntryAddr sb 0) 14 < (2 : Int) ^ 384 := by
            have heq : getS q54 (dEntryAddr sb 0) 14 = getS s_st (dEntryAddr sb 0) 14 := getS_congr fun _ _ => rd_54 _
            rw [heq]; exact hlt384
          exact ⟨q54, ((rP_mid.thenDo (GuardedRunsLe.of_exact (rq52.thenDo rq53))).thenDo rq54).mono (by unfold LLL_ITER_CYC at *; omega) (by unfold LLL_ITER_CYC at *; omega),
            fun a ha hnot => (rd_54 a).trans (hme_st_s0 a ha hnot),
            fun r hcs h1 _ => hreg54 r hcs h1,
            Or.inr ⟨hpc54, hx10_54 hlt384, hi0, htp0, hpost.1 ⟨hi0, htp0, hlt54⟩⟩⟩
        · simp only [hlt384, ↓reduceIte] at hpc54
          exact hinc q54 _ ((rP_mid.thenDo (GuardedRunsLe.of_exact (rq52.thenDo rq53))).thenDo rq54) (by unfold LLL_ITER_CYC at *; omega)
            hpc54 hm54 hreg54 (fun h => hlt384 h.2.2)
    · have hne0 : s_st.getReg .x24 ≠ s_st.getReg .x0 := by
        rw [hreg_sst .x24 (by decide) (by decide), hx24, getReg_x0]; intro h
        have h1 := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at h1; omega
      obtain ⟨q52, rq52, hpc52, hmq52, hrq52⟩ :=
        step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 52) (hfl 52 (by decide)) hpcst) hpcst hne0
          (lllr_pcAt_br myBase (by omega) (by decide) (by decide))
      exact hinc q52 _ (rP_mid.thenDo (GuardedRunsLe.of_exact rq52)) (by unfold LLL_ITER_CYC at *; omega)
        hpc52 hmq52 (fun r hcs h1 => (hrq52 r).trans (hreg_sst r hcs h1)) (fun h => hi0 h.1)
  -- Phase C (37..48): branch on i == lo vs Lovász test
  by_cases hilo : i = lo
  · obtain ⟨s37, r37, hpc37, hm37, hr37⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 37) (hfl 37 (by decide)) hpcc1') hpcc1'
        (by rw [hreg_sc1 .x24 (by decide) (by decide), hx24, hreg_sc1 .x20 (by decide) (by decide), hx20, hilo])
        (lllr_pcAt_br myBase (by omega) (by decide) (by decide))
    exact hdoPass s37 _ (rAB.thenDo (GuardedRunsLe.of_exact r37)) (by unfold LLL_ITER_CYC; omega)
      hpc37 (Or.inl hilo) (fun r hcs h1 => (hr37 r).trans (hreg_sc1 r hcs h1)) (MemExcept.of_mem_eq hm37 _)
  · have hlo_lt : lo < i := by omega
    have hne_lo : s_c1.getReg .x24 ≠ s_c1.getReg .x20 := by
      rw [hreg_sc1 .x24 (by decide) (by decide), hx24, hreg_sc1 .x20 (by decide) (by decide), hx20]; intro h
      have h1 := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at h1; omega
    obtain ⟨v0, rv0, hpcv0, hmv0, hrv0⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 37) (hfl 37 (by decide)) hpcc1') hpcc1' hne_lo
    obtain ⟨v1, rv1, hpcv1, hmv1, hx10_v1, hrv1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 38) (hfl 38 (by decide)) hpcv0) hpcv0 (by decide)
    obtain ⟨v2, rv2, hpcv2, hmv2, hx11_v2, hrv2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 39) (hfl 39 (by decide)) hpcv1) hpcv1 (by decide)
    obtain ⟨vc, rjvc, hpcvc, hmvc, hx1vc, hrvc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 40) (hfl 40 (by decide)) hpcv2) hpcv2 (pcAt_jl_small (by omega) (by have := hL.hbLov; omega)) (by decide)
    have hmvc_c1 : vc.mem = s_c1.mem := hmvc.trans (hmv2.trans (hmv1.trans hmv0))
    have hreg_vc : ∀ r, IsCalleeSaved r → r ≠ .x1 → vc.getReg r = s0.getReg r := fun r hcs h1 => by
      have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrvc r h1).trans ((hrv2 r h11).trans ((hrv1 r h10).trans ((hrv0 r).trans (hreg_sc1 r hcs h1))))
    have hM_vc : getS vc (muRowAddr sb (i - 1)) 14 = fpCholMUShift G1 MU0 D0 i (i - 1) :=
      (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmvc_c1]).trans (hMU_c1 (i - 1) (by omega))
    have hD_vc : getS vc (dEntryAddr sb (i - 1)) 14 = D0 (i - 1) := by
      rw [← hD_sr (i - 1) (by omega)]; exact getS_congr fun w hw => by
        have : rdW vc (dEntryAddr sb (i - 1) + 8 * w) = rdW s_c1 (dEntryAddr sb (i - 1) + 8 * w) := by unfold rdW MachineState.getMem; rw [hmvc_c1]
        rw [this]; exact hme_c1_sr _ (by unfold dEntryAddr OFF_D; omega) (by unfold CholMod dEntryAddr OFF_D OFF_DIVTMP OFF_R_ROW OFF_MU; omega)
    have hR_vc : getS vc (rRowAddr sb i) 14 = fpCholRShift G1 MU0 D0 i i :=
      (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmvc_c1]).trans (hR_c1 i (by omega))
    have hlf := hlov_fit hlo_lt
    obtain ⟨s_lov, rlov, hpclov, hme_lov, hreg_lov, hx10_lov⟩ :=
      fpLovaszTest_spec (i := i) hL.hLov hL.hB hL.hbLov mem (by omega) (by omega) (by omega)
        (by rw [hM_vc]; exact hlf.1) (by rw [hM_vc, hD_vc]; exact hlf.2.1)
        (by rw [hM_vc, hD_vc, hR_vc]; exact ⟨hlf.2.2.1.1, hlf.2.2.1.2, hlf.2.2.2.1.1, hlf.2.2.2.1.2, hlf.2.2.2.2.1, hlf.2.2.2.2.2⟩)
        hpcvc hx1vc
        (by rw [hrvc .x10 (by decide), hrv2 .x10 (by decide), hx10_v1, hrv0 .x18, hreg_sc1 .x18 (by decide) (by decide), hx18])
        (by rw [hrvc .x11 (by decide), hx11_v2, hrv1 .x24 (by decide), hrv0 .x24, hreg_sc1 .x24 (by decide) (by decide), hx24])
    rw [hM_vc, hD_vc, hR_vc] at hx10_lov
    have hme_lov_c1 : MemExcept s_c1 s_lov (LovTestMod sb) := fun a ha hnot =>
      (hme_lov a ha hnot).trans (by unfold rdW MachineState.getMem; rw [hmvc_c1])
    have hreg_slov : ∀ r, IsCalleeSaved r → r ≠ .x1 → s_lov.getReg r = s0.getReg r := fun r hcs h1 => (hreg_lov r hcs).trans (hreg_vc r hcs h1)
    have rV_pre := ((rv0.thenDo rv1).thenDo rv2).thenDo rjvc
    have rABV := (rAB.thenDo (GuardedRunsLe.of_exact rV_pre)).thenDo rlov
    set swapCond := 100 * (fpCholRShift G1 MU0 D0 i i + (((fpCholMUShift G1 MU0 D0 i (i - 1) * fpCholMUShift G1 MU0 D0 i (i - 1)) / (2 : Int) ^ 384) * D0 (i - 1)) / (2 : Int) ^ 384) < 99 * D0 (i - 1)
    change s_lov.getReg .x10 = (if swapCond then 1#64 else 0#64) at hx10_lov
    by_cases hsw : swapCond
    · rw [if_pos hsw] at hx10_lov
      obtain ⟨w0, rw0, hpcw0, hmw0, hrw0⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 41) (hfl 41 (by decide)) hpclov) hpclov
          (by rw [hx10_lov, getReg_x0]; decide)
      obtain ⟨w1, rw1, hpcw1, hmw1, hx10_w1, hrw1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 42) (hfl 42 (by decide)) hpcw0) hpcw0 (by decide)
      obtain ⟨w2, rw2, hpcw2, hmw2, hx11_w2, hrw2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 43) (hfl 43 (by decide)) hpcw1) hpcw1 (by decide)
      obtain ⟨w3, rw3, hpcw3, hmw3, hx12_w3, hrw3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 44) (hfl 44 (by decide)) hpcw2) hpcw2 (by decide)
      obtain ⟨w4, rw4, hpcw4, hmw4, hx13_w4, hrw4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 45) (hfl 45 (by decide)) hpcw3) hpcw3 (by decide)
      obtain ⟨wc, rjwc, hpcwc, hmwc, hx1wc, hrwc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 46) (hfl 46 (by decide)) hpcw4) hpcw4 (pcAt_jl_small (by omega) (by have := hL.hbSwap; omega)) (by decide)
      have hmwc_lov : wc.mem = s_lov.mem := hmwc.trans (hmw4.trans (hmw3.trans (hmw2.trans (hmw1.trans hmw0))))
      have hreg_wc : ∀ r, IsCalleeSaved r → r ≠ .x1 → wc.getReg r = s0.getReg r := fun r hcs h1 => by
        have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        have h13 : r ≠ .x13 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrwc r h1).trans ((hrw4 r h13).trans ((hrw3 r h12).trans ((hrw2 r h11).trans ((hrw1 r h10).trans ((hrw0 r).trans (hreg_slov r hcs h1))))))
      obtain ⟨s_sw, rswap, hpcsw, hme_sw, hreg_sw, hB_sw, hpsi_sw⟩ :=
        fpSwapRows_spec (i := i) hL.hSwap mem hk1 hk65 (by omega) (by omega) (by omega) hpcwc hx1wc
          (by rw [hrwc .x10 (by decide), hrw4 .x10 (by decide), hrw3 .x10 (by decide), hrw2 .x10 (by decide), hx10_w1, hrw0 .x18, hreg_slov .x18 (by decide) (by decide), hx18])
          (by rw [hrwc .x11 (by decide), hrw4 .x11 (by decide), hrw3 .x11 (by decide), hx11_w2, hrw1 .x19 (by decide), hrw0 .x19, hreg_slov .x19 (by decide) (by decide), hx19])
          (by rw [hrwc .x12 (by decide), hrw4 .x12 (by decide), hx12_w3, hrw2 .x24 (by decide), hrw1 .x24 (by decide), hrw0 .x24, hreg_slov .x24 (by decide) (by decide), hx24])
          (by rw [hrwc .x13 (by decide), hx13_w4, hrw3 .x23 (by decide), hrw2 .x23 (by decide), hrw1 .x23 (by decide), hrw0 .x23, hreg_slov .x23 (by decide) (by decide), hx23]) htp
      obtain ⟨q1, rq1, hpcq1, hmq1, hx24_q1, hrq1⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 47) (hfl 47 (by decide)) hpcsw) hpcsw (by decide)
      obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 48) (hfl 48 (by decide)) hpcq1) hpcq1 (lllr_pcAt_jl myBase (by omega) (by decide) (by decide))
      have hm_f : sf.mem = s_sw.mem := hmf.trans hmq1
      have rd_f : ∀ a, rdW sf a = rdW s_sw a := fun a => by unfold rdW MachineState.getMem; rw [hm_f]
      have hme_sf_c1 : ∀ a, a < 2 ^ 64 → ¬(LovTestMod sb a ∨ SwapRowsMod sb k i trackPsi a) → rdW sf a = rdW s_c1 a := fun a ha hnot => by
        rw [rd_f a, hme_sw a ha (fun h => hnot (Or.inr h))]
        have : rdW wc a = rdW s_lov a := by unfold rdW MachineState.getMem; rw [hmwc_lov]
        rw [this]; exact hme_lov_c1 a ha (fun h => hnot (Or.inl h))
      have hB_wc_c1 : ∀ r c, r < 65 → c < k → getS wc (bEntryAddr sb k r c) 4 = getS s_c1 (bEntryAddr sb k r c) 4 := fun r c hr hc =>
        getS_congr fun w hw => by
          have : rdW wc (bEntryAddr sb k r c + 8 * w) = rdW s_lov (bEntryAddr sb k r c + 8 * w) := by unfold rdW MachineState.getMem; rw [hmwc_lov]
          rw [this]; exact hme_lov_c1 _ (by unfold bEntryAddr OFF_PB0; have : r * k + c < 65 * 65 := (by nlinarith); omega)
            (by unfold LovTestMod bEntryAddr fpSlotAddr OFF_PB0 OFF_DIVTMP OFF_FP_TB; have : r * k + c < 65 * 65 := (by nlinarith); omega)
      have hpsi_wc_c1 : ∀ r, r < 65 → getU wc (psiEntryAddr sb r) 4 = getU s_c1 (psiEntryAddr sb r) 4 := fun r hr =>
        getU_congr fun w hw => by
          have : rdW wc (psiEntryAddr sb r + 8 * w) = rdW s_lov (psiEntryAddr sb r + 8 * w) := by unfold rdW MachineState.getMem; rw [hmwc_lov]
          rw [this]; exact hme_lov_c1 _ (by unfold psiEntryAddr OFF_PSI_ARR; omega)
            (by unfold LovTestMod psiEntryAddr fpSlotAddr OFF_PSI_ARR OFF_DIVTMP OFF_FP_TB; omega)
      obtain ⟨hinv', hpot'⟩ := hswap_post sf hlo_lt hsw hme_sf_c1
        (fun c hc => ⟨(getS_congr fun _ _ => rd_f _).trans ((hB_sw c hc).1.trans (hB_wc_c1 i c (by omega) hc)),
                      (getS_congr fun _ _ => rd_f _).trans ((hB_sw c hc).2.trans (hB_wc_c1 (i - 1) c (by omega) hc))⟩)
        (fun htp1 => ⟨(getU_congr fun _ _ => rd_f _).trans ((hpsi_sw htp1).1.trans (hpsi_wc_c1 i (by omega))),
                      (getU_congr fun _ _ => rd_f _).trans ((hpsi_sw htp1).2.trans (hpsi_wc_c1 (i - 1) (by omega)))⟩)
      have rW_pre := ((((rw0.thenDo rw1).thenDo rw2).thenDo rw3).thenDo rw4).thenDo rjwc
      have rtot := ((rABV.thenDo (GuardedRunsLe.of_exact rW_pre)).thenDo rswap).thenDo (GuardedRunsLe.of_exact (rq1.thenDo rf))
      refine ⟨sf, rtot.mono (by unfold LLL_ITER_CYC; omega) (by unfold LLL_ITER_CYC; omega),
        fun a ha hnot => by
          rw [hme_sf_c1 a ha (by rintro (h | h); exact hnot (Or.inr (Or.inl h)); exact hnot (Or.inr (Or.inr ⟨i, hlo_i, hi_lt, Or.inr (Or.inr ⟨hlo_lt, h⟩)⟩)))]
          exact hme_sc1_s0 a ha hnot,
        fun r hcs h1 h24 => (hrf r).trans ((hrq1 r h24).trans ((hreg_sw r hcs).trans (hreg_wc r hcs h1))),
        Or.inl ⟨hpcf, Or.inr ⟨hlo_lt, by
          rw [hrf .x24, hx24_q1, hreg_sw .x24 (by decide), hreg_wc .x24 (by decide) (by decide), hx24]
          exact bv64_sub_one (by omega) (by omega), hinv', hpot'⟩⟩⟩
    · rw [if_neg hsw] at hx10_lov
      obtain ⟨s41, r41, hpc41, hm41, hr41⟩ :=
        step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 41) (hfl 41 (by decide)) hpclov) hpclov
          (by rw [hx10_lov, getReg_x0]) (lllr_pcAt_br myBase (by omega) (by decide) (by decide))
      exact hdoPass s41 _ (rABV.thenDo (GuardedRunsLe.of_exact r41)) (by unfold LLL_ITER_CYC; omega)
        hpc41 (Or.inr hsw) (fun r hcs h1 => (hr41 r).trans (hreg_slov r hcs h1))
        (fun a ha hnot => (by unfold rdW MachineState.getMem; rw [hm41] : rdW s41 a = rdW s_lov a).trans (hme_lov_c1 a ha hnot))

/-- **Headline Unified Relocatable `0.99-LLL` Range Specification (`fpLLLRange_spec_gen`):**
Via potential induction on `φ(i, swaps) = 2 * swaps + (hi - i)`, proves termination and exact
worst-case cycle bound `(2 * maxSwaps + (hi - lo)) * LLL_ITER_CYC + 100` for `fpLLLRangeCode`
on ANY `[lo, hi) ⊆ [0, k)` (`1 ≤ k ≤ 65`) for BOTH Step 0 and Step 1! -/
theorem fpLLLRange_spec_gen {regions : MemoryRegions} {image : Image}
    {myBase sb k lo hi sh2 trackPsi maxSwaps ret : Nat} {L : Step0LLLBases} {s0 : State}
    (hslice : SliceAt image myBase (fpLLLRangeCode myBase L))
    (hL : L.SlicesOk image) (hmy : myBase + 89 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hlo_hi : lo ≤ hi) (hhi : hi ≤ k)
    (hsh2 : sh2 ≤ 384) (htp : trackPsi ≤ 1)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (C : LLLLoopContract sb k lo hi sh2 trackPsi)
    (hinv0 : ∀ st : State, (∀ a, a < 2 ^ 64 → ¬(sb + OFF_S0_STK ≤ a ∧ a < sb + OFF_S0_STK + 72) → rdW st a = rdW s0 a) →
      C.Inv lo st ∧ C.pot st ≤ maxSwaps)
    (hEarly_mem : ∀ st1 st2 : State, st1.mem = st2.mem → C.Early st1 → C.Early st2)
    (hInv_mem : ∀ st1 st2 : State, st1.mem = st2.mem → C.Inv hi st1 → C.Inv hi st2)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 lo)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 hi)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 sh2)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 trackPsi) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf
        ((2 * maxSwaps + (hi - lo)) * LLL_ITER_CYC + 100)
        ((2 * maxSwaps + (hi - lo)) * LLL_ITER_CYC + 100) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (LLLRangeMod sb k lo hi trackPsi) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      ((sf.getReg .x10 = 0#64 ∧ C.Inv hi sf) ∨
       (sf.getReg .x10 = 1#64 ∧ trackPsi ≠ 0 ∧ C.Early sf)) := by
  have hfl : ∀ t < 89, t < (fpLLLRangeCode myBase L).length := fun t ht => by rw [fpLLLRangeCode_len]; exact ht
  have hsb_lt := mem.hsb_lt
  have hpc0 : s0.pc = pcAt (myBase + 0) := hpc
  have hstk_buf : BufOk regions image (sb + OFF_S0_STK) 9 true :=
    mem.sub_bufOk (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK REGION_AB_BYTES; omega)
  -- Prologue 0..10: save ra, x18..x25 at sb + OFF_S0_STK + 0..64
  obtain ⟨p0, rp0, hpcp0, hmp0, hx5_p0, hrp0⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (hfl 0 (by decide)) hpc0) hpc0 (by decide)
  obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (hfl 1 (by decide)) hpcp0) hpcp0 (by decide)
  have h5_p1 : p1.getReg .x5 = BitVec.ofNat 64 (sb + OFF_S0_STK) := by
    rw [hx5_p1, hrp0 .x10 (by decide), hx10, hx5_p0, lllr_lui_0C0, bv64_add]
  have ha_stk : ∀ off : Nat, off ≤ 64 → off % 8 = 0 →
      BitVec.ofNat 64 (sb + OFF_S0_STK) + signExtend12 (BitVec.ofNat 12 off) =
        BitVec.ofNat 64 (sb + OFF_S0_STK + 8 * (off / 8)) := fun off ho ha => by
    have hse : signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 off := by
      have : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 48 ∨ off = 56 ∨ off = 64 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hse, bv64_add, show 8 * (off / 8) = off by omega]
  obtain ⟨s1, r1, hpc1, hw1, hf1, hr1⟩ := step_sd_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 2) (hfl 2 (by decide)) hpcp1) hpcp1 hstk_buf (by decide) (by rw [h5_p1]; exact ha_stk 0 (by decide) (by decide))
  obtain ⟨s2, r2, hpc2, hw2, hf2, hr2⟩ := step_sd_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 3) (hfl 3 (by decide)) hpc1) hpc1 hstk_buf (by decide) (by rw [hr1 .x5, h5_p1]; exact ha_stk 8 (by decide) (by decide))
  obtain ⟨s3, r3, hpc3, hw3, hf3, hr3⟩ := step_sd_buf_ex (regions := regions) (i := 2) (fetch_of_slice hslice (k := 4) (hfl 4 (by decide)) hpc2) hpc2 hstk_buf (by decide) (by rw [hr2 .x5, hr1 .x5, h5_p1]; exact ha_stk 16 (by decide) (by decide))
  obtain ⟨s4, r4, hpc4, hw4, hf4, hr4⟩ := step_sd_buf_ex (regions := regions) (i := 3) (fetch_of_slice hslice (k := 5) (hfl 5 (by decide)) hpc3) hpc3 hstk_buf (by decide) (by rw [hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_stk 24 (by decide) (by decide))
  obtain ⟨s5, r5, hpc5, hw5, hf5, hr5⟩ := step_sd_buf_ex (regions := regions) (i := 4) (fetch_of_slice hslice (k := 6) (hfl 6 (by decide)) hpc4) hpc4 hstk_buf (by decide) (by rw [hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_stk 32 (by decide) (by decide))
  obtain ⟨s6, r6, hpc6, hw6, hf6, hr6⟩ := step_sd_buf_ex (regions := regions) (i := 5) (fetch_of_slice hslice (k := 7) (hfl 7 (by decide)) hpc5) hpc5 hstk_buf (by decide) (by rw [hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_stk 40 (by decide) (by decide))
  obtain ⟨s7, r7, hpc7, hw7, hf7, hr7⟩ := step_sd_buf_ex (regions := regions) (i := 6) (fetch_of_slice hslice (k := 8) (hfl 8 (by decide)) hpc6) hpc6 hstk_buf (by decide) (by rw [hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_stk 48 (by decide) (by decide))
  obtain ⟨s8, r8, hpc8, hw8, hf8, hr8⟩ := step_sd_buf_ex (regions := regions) (i := 7) (fetch_of_slice hslice (k := 9) (hfl 9 (by decide)) hpc7) hpc7 hstk_buf (by decide) (by rw [hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_stk 56 (by decide) (by decide))
  obtain ⟨s9, r9, hpc9, hw9, hf9, hr9⟩ := step_sd_buf_ex (regions := regions) (i := 8) (fetch_of_slice hslice (k := 10) (hfl 10 (by decide)) hpc8) hpc8 hstk_buf (by decide) (by rw [hr8 .x5, hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_stk 64 (by decide) (by decide))
  have hr_s9 : ∀ r, r ≠ .x5 → s9.getReg r = s0.getReg r := fun r hr =>
    (hr9 r).trans ((hr8 r).trans ((hr7 r).trans ((hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans ((hr1 r).trans ((hrp1 r hr).trans (hrp0 r hr))))))))))
  have hme_s9 : MemExcept s0 s9 (fun a => sb + OFF_S0_STK ≤ a ∧ a < sb + OFF_S0_STK + 72) := fun a ha hnot => by
    rw [hf9 a ha (by omega), hf8 a ha (by omega), hf7 a ha (by omega), hf6 a ha (by omega), hf5 a ha (by omega),
        hf4 a ha (by omega), hf3 a ha (by omega), hf2 a ha (by omega), hf1 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hmp1, hmp0]
  have hsave_s9 : ∀ (t : Nat) (ht : t < 9), rdW s9 (sb + OFF_S0_STK + 8 * t) =
      s0.getReg ([.x1, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25][t]) := fun t ht => by
    have hr_pre : ∀ r, r ≠ .x5 → p1.getReg r = s0.getReg r := fun r hr => (hrp1 r hr).trans (hrp0 r hr)
    interval_cases t
    · rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hf5 _ (by unfold OFF_S0_STK; omega) (by omega), hf4 _ (by unfold OFF_S0_STK; omega) (by omega), hf3 _ (by unfold OFF_S0_STK; omega) (by omega), hf2 _ (by unfold OFF_S0_STK; omega) (by omega), hw1, hr_pre .x1 (by decide)]; rfl
    · rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hf5 _ (by unfold OFF_S0_STK; omega) (by omega), hf4 _ (by unfold OFF_S0_STK; omega) (by omega), hf3 _ (by unfold OFF_S0_STK; omega) (by omega), hw2, hr1 .x18, hr_pre .x18 (by decide)]; rfl
    · rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hf5 _ (by unfold OFF_S0_STK; omega) (by omega), hf4 _ (by unfold OFF_S0_STK; omega) (by omega), hw3, hr2 .x19, hr1 .x19, hr_pre .x19 (by decide)]; rfl
    · rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hf5 _ (by unfold OFF_S0_STK; omega) (by omega), hw4, hr3 .x20, hr2 .x20, hr1 .x20, hr_pre .x20 (by decide)]; rfl
    · rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hf6 _ (by unfold OFF_S0_STK; omega) (by omega), hw5, hr4 .x21, hr3 .x21, hr2 .x21, hr1 .x21, hr_pre .x21 (by decide)]; rfl
    · rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hf7 _ (by unfold OFF_S0_STK; omega) (by omega), hw6, hr5 .x22, hr4 .x22, hr3 .x22, hr2 .x22, hr1 .x22, hr_pre .x22 (by decide)]; rfl
    · rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hf8 _ (by unfold OFF_S0_STK; omega) (by omega), hw7, hr6 .x23, hr5 .x23, hr4 .x23, hr3 .x23, hr2 .x23, hr1 .x23, hr_pre .x23 (by decide)]; rfl
    · rw [hf9 _ (by unfold OFF_S0_STK; omega) (by omega), hw8, hr7 .x24, hr6 .x24, hr5 .x24, hr4 .x24, hr3 .x24, hr2 .x24, hr1 .x24, hr_pre .x24 (by decide)]; rfl
    · rw [hw9, hr8 .x25, hr7 .x25, hr6 .x25, hr5 .x25, hr4 .x25, hr3 .x25, hr2 .x25, hr1 .x25, hr_pre .x25 (by decide)]; rfl
  -- Setup 11..17
  obtain ⟨u1, ru1, hpcu1, hmu1, hx18_1, hru1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 11) (hfl 11 (by decide)) hpc9) hpc9 (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx19_2, hru2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 12) (hfl 12 (by decide)) hpcu1) hpcu1 (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx20_3, hru3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 13) (hfl 13 (by decide)) hpcu2) hpcu2 (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx21_4, hru4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hpcu3) hpcu3 (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx22_5, hru5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpcu4) hpcu4 (by decide)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx23_6, hru6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpcu5) hpcu5 (by decide)
  obtain ⟨u7, ru7, hpcu7, hmu7, hx24_7, hru7⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpcu6) hpcu6 (by decide)
  have hmu7_9 : u7.mem = s9.mem := hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1)))))
  have hx18_7 : u7.getReg .x18 = BitVec.ofNat 64 sb := by rw [hru7 .x18 (by decide), hru6 .x18 (by decide), hru5 .x18 (by decide), hru4 .x18 (by decide), hru3 .x18 (by decide), hru2 .x18 (by decide), hx18_1, hr_s9 .x10 (by decide), hx10]
  have hx19_7 : u7.getReg .x19 = BitVec.ofNat 64 k := by rw [hru7 .x19 (by decide), hru6 .x19 (by decide), hru5 .x19 (by decide), hru4 .x19 (by decide), hru3 .x19 (by decide), hx19_2, hru1 .x11 (by decide), hr_s9 .x11 (by decide), hx11]
  have hx20_7 : u7.getReg .x20 = BitVec.ofNat 64 lo := by rw [hru7 .x20 (by decide), hru6 .x20 (by decide), hru5 .x20 (by decide), hru4 .x20 (by decide), hx20_3, hru2 .x12 (by decide), hru1 .x12 (by decide), hr_s9 .x12 (by decide), hx12]
  have hx21_7 : u7.getReg .x21 = BitVec.ofNat 64 hi := by rw [hru7 .x21 (by decide), hru6 .x21 (by decide), hru5 .x21 (by decide), hx21_4, hru3 .x13 (by decide), hru2 .x13 (by decide), hru1 .x13 (by decide), hr_s9 .x13 (by decide), hx13]
  have hx22_7 : u7.getReg .x22 = BitVec.ofNat 64 sh2 := by rw [hru7 .x22 (by decide), hru6 .x22 (by decide), hx22_5, hru4 .x14 (by decide), hru3 .x14 (by decide), hru2 .x14 (by decide), hru1 .x14 (by decide), hr_s9 .x14 (by decide), hx14]
  have hx23_7 : u7.getReg .x23 = BitVec.ofNat 64 trackPsi := by rw [hru7 .x23 (by decide), hx23_6, hru5 .x15 (by decide), hru4 .x15 (by decide), hru3 .x15 (by decide), hru2 .x15 (by decide), hru1 .x15 (by decide), hr_s9 .x15 (by decide), hx15]
  have hx24_7' : u7.getReg .x24 = BitVec.ofNat 64 lo := by rw [hx24_7, hru6 .x12 (by decide), hru5 .x12 (by decide), hru4 .x12 (by decide), hru3 .x12 (by decide), hru2 .x12 (by decide), hru1 .x12 (by decide), hr_s9 .x12 (by decide), hx12]
  have hreg_u7_oth : ∀ r, r = .x8 ∨ r = .x9 ∨ r = .x26 ∨ r = .x27 → u7.getReg r = s0.getReg r := fun r hr => by
    rcases hr with rfl|rfl|rfl|rfl <;>
      exact (hru7 _ (by decide)).trans ((hru6 _ (by decide)).trans ((hru5 _ (by decide)).trans ((hru4 _ (by decide)).trans ((hru3 _ (by decide)).trans ((hru2 _ (by decide)).trans ((hru1 _ (by decide)).trans (hr_s9 _ (by decide))))))))
  -- Potential induction on N = 2 * C.pot st + (hi - i) reaching pc = myBase + 77!
  have hloop : ∀ (N : Nat) (i : Nat) (st : State),
      lo ≤ i → i ≤ hi → 2 * C.pot st + (hi - i) ≤ N → C.Inv i st →
      st.pc = pcAt (myBase + 18) →
      st.getReg .x18 = BitVec.ofNat 64 sb → st.getReg .x19 = BitVec.ofNat 64 k →
      st.getReg .x20 = BitVec.ofNat 64 lo → st.getReg .x21 = BitVec.ofNat 64 hi →
      st.getReg .x22 = BitVec.ofNat 64 sh2 → st.getReg .x23 = BitVec.ofNat 64 trackPsi →
      st.getReg .x24 = BitVec.ofNat 64 i →
      ∃ se : State, GuardedRunsLe regions image st se (N * LLL_ITER_CYC + 2) (N * LLL_ITER_CYC + 2) ∧
        se.pc = pcAt (myBase + 77) ∧
        MemExcept st se (LLLBodyMod sb k lo hi trackPsi) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → se.getReg r = st.getReg r) ∧
        ((se.getReg .x10 = 0#64 ∧ C.Inv hi se) ∨
         (se.getReg .x10 = 1#64 ∧ trackPsi ≠ 0 ∧ C.Early se)) := by
    intro N
    induction N with
    | zero =>
      intro i st hlo_i hi_le hN hinv hpc_s h18 h19 h20 h21 h22 h23 h24
      have hi_eq : i = hi := by omega
      obtain ⟨s76, r76, hpc76, hm76, hr76⟩ :=
        step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpc_s) hpc_s
          (by rw [h24, h21, hi_eq]) (lllr_pcAt_br myBase (by omega) (by decide) (by decide))
      obtain ⟨se, r77, hpce, hme, hx10_e, hre⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 76) (hfl 76 (by decide)) hpc76) hpc76 (by decide)
      refine ⟨se, (GuardedRunsLe.of_exact (r76.thenDo r77)).mono (by omega) (by omega), hpce,
        MemExcept.of_mem_eq (hme.trans hm76) _,
        fun r hcs _ _ => (hre r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr76 r),
        Or.inl ⟨by rw [hx10_e, sext12_zero], hInv_mem st se (hme.trans hm76).symm (hi_eq ▸ hinv)⟩⟩
    | succ N ih =>
      intro i st hlo_i hi_le hN hinv hpc_s h18 h19 h20 h21 h22 h23 h24
      by_cases hi_eq : i = hi
      · obtain ⟨s76, r76, hpc76, hm76, hr76⟩ :=
          step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpc_s) hpc_s
            (by rw [h24, h21, hi_eq]) (lllr_pcAt_br myBase (by omega) (by decide) (by decide))
        obtain ⟨se, r77, hpce, hme, hx10_e, hre⟩ :=
          step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 76) (hfl 76 (by decide)) hpc76) hpc76 (by decide)
        refine ⟨se, (GuardedRunsLe.of_exact (r76.thenDo r77)).mono (by omega) (by omega), hpce,
          MemExcept.of_mem_eq (hme.trans hm76) _,
          fun r hcs _ _ => (hre r (by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr76 r),
          Or.inl ⟨by rw [hx10_e, sext12_zero], hInv_mem st se (hme.trans hm76).symm (hi_eq ▸ hinv)⟩⟩
      · obtain ⟨st1, rstep, hme1, hreg1, hcase⟩ :=
          fpLLL_iter_spec hslice hL hmy mem hk1 hk65 hlo_i (by omega) hhi hsh2 htp C hinv hpc_s h18 h19 h20 h21 h22 h23 h24
        rcases hcase with ⟨hpc1', (⟨h24', hinv', hpot'⟩ | ⟨hlo_lt, h24', hinv', hpot'⟩)⟩ | ⟨hpc77, hx10_1, _, htp1, hE⟩
        · obtain ⟨se, rrest, hpce, hme2, hreg2, hres⟩ :=
            ih (i + 1) st1 (by omega) (by omega) (by omega) hinv' hpc1'
              ((hreg1 .x18 (by decide) (by decide) (by decide)).trans h18)
              ((hreg1 .x19 (by decide) (by decide) (by decide)).trans h19)
              ((hreg1 .x20 (by decide) (by decide) (by decide)).trans h20)
              ((hreg1 .x21 (by decide) (by decide) (by decide)).trans h21)
              ((hreg1 .x22 (by decide) (by decide) (by decide)).trans h22)
              ((hreg1 .x23 (by decide) (by decide) (by decide)).trans h23) h24'
          have hcyc : LLL_ITER_CYC + (N * LLL_ITER_CYC + 2) ≤ (N + 1) * LLL_ITER_CYC + 2 := by rw [Nat.add_mul, Nat.one_mul]; omega
          exact ⟨se, (rstep.thenDo rrest).mono hcyc hcyc, hpce,
            fun a ha hnot => (hme2 a ha hnot).trans (hme1 a ha hnot),
            fun r hcs h1 h24 => (hreg2 r hcs h1 h24).trans (hreg1 r hcs h1 h24), hres⟩
        · obtain ⟨se, rrest, hpce, hme2, hreg2, hres⟩ :=
            ih (i - 1) st1 (by omega) (by omega) (by omega) hinv' hpc1'
              ((hreg1 .x18 (by decide) (by decide) (by decide)).trans h18)
              ((hreg1 .x19 (by decide) (by decide) (by decide)).trans h19)
              ((hreg1 .x20 (by decide) (by decide) (by decide)).trans h20)
              ((hreg1 .x21 (by decide) (by decide) (by decide)).trans h21)
              ((hreg1 .x22 (by decide) (by decide) (by decide)).trans h22)
              ((hreg1 .x23 (by decide) (by decide) (by decide)).trans h23) h24'
          have hcyc : LLL_ITER_CYC + (N * LLL_ITER_CYC + 2) ≤ (N + 1) * LLL_ITER_CYC + 2 := by rw [Nat.add_mul, Nat.one_mul]; omega
          exact ⟨se, (rstep.thenDo rrest).mono hcyc hcyc, hpce,
            fun a ha hnot => (hme2 a ha hnot).trans (hme1 a ha hnot),
            fun r hcs h1 h24 => (hreg2 r hcs h1 h24).trans (hreg1 r hcs h1 h24), hres⟩
        · have hcyc : LLL_ITER_CYC ≤ (N + 1) * LLL_ITER_CYC + 2 := by rw [Nat.add_mul, Nat.one_mul]; omega
          exact ⟨st1, rstep.mono hcyc hcyc, hpc77, hme1, hreg1, Or.inr ⟨hx10_1, htp1, hE⟩⟩
  have ⟨hinv_u7, hpot_u7⟩ := hinv0 u7 (fun a ha hnot => by
    have : rdW u7 a = rdW s9 a := by unfold rdW MachineState.getMem; rw [hmu7_9]
    rw [this]; exact hme_s9 a ha hnot)
  obtain ⟨se, rloop, hpce, hme_se, hreg_se, hres_se⟩ :=
    hloop (2 * maxSwaps + (hi - lo)) lo u7 le_rfl hlo_hi (by omega) hinv_u7 hpcu7
      hx18_7 hx19_7 hx20_7 hx21_7 hx22_7 hx23_7 hx24_7'
  -- Epilogue (77..88): restore ra, x18..x25 & ret
  obtain ⟨e1, re1, hpce1, hme1, hx5_e1, hre1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 77) (hfl 77 (by decide)) hpce) hpce (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx5_e2, hre2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 78) (hfl 78 (by decide)) hpce1) hpce1 (by decide)
  have h5_e2 : e2.getReg .x5 = BitVec.ofNat 64 (sb + OFF_S0_STK) := by
    rw [hx5_e2, hre1 .x18 (by decide), hreg_se .x18 (by decide) (by decide) (by decide), hx18_7, hx5_e1, lllr_lui_0C0, bv64_add]
  obtain ⟨e3, re3, hpce3, hme3, hx1_e3, hre3⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 79) (hfl 79 (by decide)) hpce2) hpce2 hstk_buf.toRead (by decide) (by rw [h5_e2]; exact ha_stk 0 (by decide) (by decide)) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx25_e4, hre4⟩ := step_ld_buf_ex (regions := regions) (i := 8) (fetch_of_slice hslice (k := 80) (hfl 80 (by decide)) hpce3) hpce3 hstk_buf.toRead (by decide) (by rw [hre3 .x5 (by decide), h5_e2]; exact ha_stk 64 (by decide) (by decide)) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx24_e5, hre5⟩ := step_ld_buf_ex (regions := regions) (i := 7) (fetch_of_slice hslice (k := 81) (hfl 81 (by decide)) hpce4) hpce4 hstk_buf.toRead (by decide) (by rw [hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_stk 56 (by decide) (by decide)) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx23_e6, hre6⟩ := step_ld_buf_ex (regions := regions) (i := 6) (fetch_of_slice hslice (k := 82) (hfl 82 (by decide)) hpce5) hpce5 hstk_buf.toRead (by decide) (by rw [hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_stk 48 (by decide) (by decide)) (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx22_e7, hre7⟩ := step_ld_buf_ex (regions := regions) (i := 5) (fetch_of_slice hslice (k := 83) (hfl 83 (by decide)) hpce6) hpce6 hstk_buf.toRead (by decide) (by rw [hre6 .x5 (by decide), hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_stk 40 (by decide) (by decide)) (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx21_e8, hre8⟩ := step_ld_buf_ex (regions := regions) (i := 4) (fetch_of_slice hslice (k := 84) (hfl 84 (by decide)) hpce7) hpce7 hstk_buf.toRead (by decide) (by rw [hre7 .x5 (by decide), hre6 .x5 (by decide), hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_stk 32 (by decide) (by decide)) (by decide)
  obtain ⟨e9, re9, hpce9, hme9, hx20_e9, hre9⟩ := step_ld_buf_ex (regions := regions) (i := 3) (fetch_of_slice hslice (k := 85) (hfl 85 (by decide)) hpce8) hpce8 hstk_buf.toRead (by decide) (by rw [hre8 .x5 (by decide), hre7 .x5 (by decide), hre6 .x5 (by decide), hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_stk 24 (by decide) (by decide)) (by decide)
  obtain ⟨e10, re10, hpce10, hme10, hx19_e10, hre10⟩ := step_ld_buf_ex (regions := regions) (i := 2) (fetch_of_slice hslice (k := 86) (hfl 86 (by decide)) hpce9) hpce9 hstk_buf.toRead (by decide) (by rw [hre9 .x5 (by decide), hre8 .x5 (by decide), hre7 .x5 (by decide), hre6 .x5 (by decide), hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_stk 16 (by decide) (by decide)) (by decide)
  obtain ⟨e11, re11, hpce11, hme11, hx18_e11, hre11⟩ := step_ld_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 87) (hfl 87 (by decide)) hpce10) hpce10 hstk_buf.toRead (by decide) (by rw [hre10 .x5 (by decide), hre9 .x5 (by decide), hre8 .x5 (by decide), hre7 .x5 (by decide), hre6 .x5 (by decide), hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_stk 8 (by decide) (by decide)) (by decide)
  have hstk_pres : ∀ (t : Nat) (ht : t < 9), rdW se (sb + OFF_S0_STK + 8 * t) = rdW s9 (sb + OFF_S0_STK + 8 * t) := fun t ht => by
    rw [hme_se _ (by unfold OFF_S0_STK; omega) (by
      rintro (h | h | ⟨j, hloj, hjhi, h | h | ⟨_, h⟩⟩)
      · unfold CholMod OFF_S0_STK OFF_DIVTMP OFF_R_ROW OFF_MU at h; omega
      · unfold LovTestMod fpSlotAddr OFF_S0_STK OFF_DIVTMP OFF_FP_TB at h; omega
      · unfold SizeRedMod fpSlotAddr bEntryAddr psiEntryAddr OFF_S0_STK OFF_DIVTMP OFF_FP_TB OFF_BTMP OFF_PB0 OFF_MU_ROW OFF_PSI_ARR at h
        have : j * k + k ≤ 65 * 65 := by nlinarith
        omega
      · rcases h with h | ⟨q, hq, h⟩ | h
        · unfold OFF_S0_STK OFF_DIVTMP at h; omega
        · unfold muTriAddr OFF_S0_STK OFF_MU at h
          have : j * (j - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
        · unfold dEntryAddr OFF_S0_STK OFF_D at h; omega
      · unfold SwapRowsMod bEntryAddr psiEntryAddr OFF_S0_STK OFF_PB0 OFF_PSI_ARR at h
        have : (j - 1) * k ≤ 64 * 65 := Nat.mul_le_mul (by omega) hk65
        have : j * k ≤ 64 * 65 := Nat.mul_le_mul (by omega) hk65
        omega)]
    unfold rdW MachineState.getMem; rw [hmu7_9]
  have hx1_e11 : e11.getReg .x1 = pcAt ret := by
    rw [hre11 .x1 (by decide), hre10 .x1 (by decide), hre9 .x1 (by decide), hre8 .x1 (by decide),
        hre7 .x1 (by decide), hre6 .x1 (by decide), hre5 .x1 (by decide), hre4 .x1 (by decide), hx1_e3]
    have : rdW e2 (sb + OFF_S0_STK + 8 * 0) = rdW se (sb + OFF_S0_STK + 8 * 0) := by unfold rdW MachineState.getMem; rw [hme2, hme1]
    rw [this, hstk_pres 0 (by decide), hsave_s9 0 (by decide)]; exact hra
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 88) (hfl 88 (by decide)) hpce11) hpce11 hx1_e11 hret
  have hmf_se : sf.mem = se.mem :=
    hmf.trans (hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))))))))
  have rd_se : ∀ st : State, st.mem = se.mem → ∀ a, rdW st a = rdW se a := fun _ hm a => by unfold rdW MachineState.getMem; rw [hm]
  have rpro := ((((((((((rp0.thenDo rp1).thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9)
  have rset := (((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7
  have repi := ((((((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo re10).thenDo re11).thenDo rf
  have rtot := ((GuardedRunsLe.of_exact (rpro.thenDo rset)).thenDo rloop).thenDo (GuardedRunsLe.of_exact repi)
  have hx10_sf : sf.getReg .x10 = se.getReg .x10 := by
    rw [hrf .x10, hre11 .x10 (by decide), hre10 .x10 (by decide), hre9 .x10 (by decide), hre8 .x10 (by decide),
        hre7 .x10 (by decide), hre6 .x10 (by decide), hre5 .x10 (by decide), hre4 .x10 (by decide), hre3 .x10 (by decide),
        hre2 .x10 (by decide), hre1 .x10 (by decide)]
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf,
    fun a ha hnot => by
      rw [rd_se sf hmf_se a, hme_se a ha (fun h => hnot (Or.inr h))]
      have : rdW u7 a = rdW s9 a := by unfold rdW MachineState.getMem; rw [hmu7_9]
      rw [this]; exact hme_s9 a ha (fun h => hnot (Or.inl h)),
    (fun r hcs => by
      rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rw [hrf .x1, hx1_e11, hra]
      · exact (hrf .x8).trans ((hre11 .x8 (by decide)).trans ((hre10 .x8 (by decide)).trans ((hre9 .x8 (by decide)).trans ((hre8 .x8 (by decide)).trans ((hre7 .x8 (by decide)).trans ((hre6 .x8 (by decide)).trans ((hre5 .x8 (by decide)).trans ((hre4 .x8 (by decide)).trans ((hre3 .x8 (by decide)).trans ((hre2 .x8 (by decide)).trans ((hre1 .x8 (by decide)).trans ((hreg_se .x8 (by decide) (by decide) (by decide)).trans (hreg_u7_oth .x8 (Or.inl rfl))))))))))))))
      · exact (hrf .x9).trans ((hre11 .x9 (by decide)).trans ((hre10 .x9 (by decide)).trans ((hre9 .x9 (by decide)).trans ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hreg_se .x9 (by decide) (by decide) (by decide)).trans (hreg_u7_oth .x9 (Or.inr (Or.inl rfl)))))))))))))))
      · rw [hrf .x18, hx18_e11, rd_se e10 (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))))))), hstk_pres 1 (by decide), hsave_s9 1 (by decide)]; rfl
      · rw [hrf .x19, hre11 .x19 (by decide), hx19_e10, rd_se e9 (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))), hstk_pres 2 (by decide), hsave_s9 2 (by decide)]; rfl
      · rw [hrf .x20, hre11 .x20 (by decide), hre10 .x20 (by decide), hx20_e9, rd_se e8 (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))))), hstk_pres 3 (by decide), hsave_s9 3 (by decide)]; rfl
      · rw [hrf .x21, hre11 .x21 (by decide), hre10 .x21 (by decide), hre9 .x21 (by decide), hx21_e8, rd_se e7 (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))), hstk_pres 4 (by decide), hsave_s9 4 (by decide)]; rfl
      · rw [hrf .x22, hre11 .x22 (by decide), hre10 .x22 (by decide), hre9 .x22 (by decide), hre8 .x22 (by decide), hx22_e7, rd_se e6 (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))), hstk_pres 5 (by decide), hsave_s9 5 (by decide)]; rfl
      · rw [hrf .x23, hre11 .x23 (by decide), hre10 .x23 (by decide), hre9 .x23 (by decide), hre8 .x23 (by decide), hre7 .x23 (by decide), hx23_e6, rd_se e5 (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))), hstk_pres 6 (by decide), hsave_s9 6 (by decide)]; rfl
      · rw [hrf .x24, hre11 .x24 (by decide), hre10 .x24 (by decide), hre9 .x24 (by decide), hre8 .x24 (by decide), hre7 .x24 (by decide), hre6 .x24 (by decide), hx24_e5, rd_se e4 (hme4.trans (hme3.trans (hme2.trans hme1))), hstk_pres 7 (by decide), hsave_s9 7 (by decide)]; rfl
      · rw [hrf .x25, hre11 .x25 (by decide), hre10 .x25 (by decide), hre9 .x25 (by decide), hre8 .x25 (by decide), hre7 .x25 (by decide), hre6 .x25 (by decide), hre5 .x25 (by decide), hx25_e4, rd_se e3 (hme3.trans (hme2.trans hme1)), hstk_pres 8 (by decide), hsave_s9 8 (by decide)]; rfl
      · exact (hrf .x26).trans ((hre11 .x26 (by decide)).trans ((hre10 .x26 (by decide)).trans ((hre9 .x26 (by decide)).trans ((hre8 .x26 (by decide)).trans ((hre7 .x26 (by decide)).trans ((hre6 .x26 (by decide)).trans ((hre5 .x26 (by decide)).trans ((hre4 .x26 (by decide)).trans ((hre3 .x26 (by decide)).trans ((hre2 .x26 (by decide)).trans ((hre1 .x26 (by decide)).trans ((hreg_se .x26 (by decide) (by decide) (by decide)).trans (hreg_u7_oth .x26 (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
      · exact (hrf .x27).trans ((hre11 .x27 (by decide)).trans ((hre10 .x27 (by decide)).trans ((hre9 .x27 (by decide)).trans ((hre8 .x27 (by decide)).trans ((hre7 .x27 (by decide)).trans ((hre6 .x27 (by decide)).trans ((hre5 .x27 (by decide)).trans ((hre4 .x27 (by decide)).trans ((hre3 .x27 (by decide)).trans ((hre2 .x27 (by decide)).trans ((hre1 .x27 (by decide)).trans ((hreg_se .x27 (by decide) (by decide) (by decide)).trans (hreg_u7_oth .x27 (Or.inr (Or.inr (Or.inr rfl))))))))))))))))
    ),
    by
      rcases hres_se with ⟨hx10, hinv⟩ | ⟨hx10, htp1, hE⟩
      · exact Or.inl ⟨hx10_sf.trans hx10, hInv_mem se sf hmf_se.symm hinv⟩
      · exact Or.inr ⟨hx10_sf.trans hx10, htp1, hEarly_mem se sf hmf_se.symm hE⟩⟩

end Submission.Step0
