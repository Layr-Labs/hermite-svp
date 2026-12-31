import Submission.Compressor.Adapters.EuclidAddmul

/-!
# Relocatable RV64IM Row-Basis Primal Euclid Core (`primalEuclidCode`, 551 instrs)

First half of the verified relocatable RV64IM Primal Euclid subroutine:
- `primalEuclidBodyCode` (104 instrs) & `primalEuclidCode` (551 instrs, right-associated),
  O(1) `primal_slices`, cycle budgets `primalStepCyc` & `primalEuclidCyc`.
- Signed truncating-division bridges (`truncQ_rem_val`, `truncQ_sign_val`, `bv64_flags_unpack`),
  `PrimalAlgState` / `PrimalAlgInv`, `PrimalInnerRegs`.
- `primal_do_swap_step` (instrs 71..79): swaps `(u[r-1], u[r])` and `(B[a+r-1], B[a+r])`.
- `primal_div_rem_update` (instrs 43..58), `primal_div_quot_sign` (instrs 59..65), and
  `primal_do_div_step` (instrs 43..70): exact signed truncating division & row update.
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

-- =====================================================================
-- Section 1: `primalEuclidBodyCode` (104 instrs) & `primalEuclidCode` (551 instrs)
-- =====================================================================

/-- Offset of `euclidLibCode` relative to start of `primalEuclidBodyCode` (`104 + 15 = 119`). -/
def PRIMAL_LIB_OFF : Nat := 119

/-- 104-instruction relocatable body for Primal Euclid (matches `test_euclid.py` word-for-word). -/
def primalEuclidBodyCode : List Instruction :=
  [ -- Copy z_ptr -> u_ptr & init r = k - 1 (0..4)
    .base (.ADDI .x10 .x9  (0 : BitVec 12))                                    -- 0:  a0 = u_ptr
  , .base (.ADDI .x11 .x23 (0 : BitVec 12))                                    -- 1:  a1 = z_ptr
  , .base (.MUL  .x12 .x18 .x21)                                               -- 2:  a2 = k * L_z
  , .base (.JAL  .x1  (relJalOff 3 (PRIMAL_LIB_OFF + OFF_BICOPY)))             -- 3:  biCopy(u, z, k*L_z)
  , .base (.ADDI .x23 .x18 (BitVec.ofInt 12 (-1)))                             -- 4:  r = k - 1
    -- outer_loop (5..15)
  , .base (.BEQ  .x23 .x0  (relBranchOff 5 82))                                -- 5:  if r == 0 goto finalize
  , .base (.MUL  .x5  .x23 .x21)                                               -- 6:  r * L_z
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))                                     -- 7:  8 * r * L_z
  , .base (.ADD  .x24 .x9  .x5)                                                -- 8:  u_r
  , .base (.SLLI .x6  .x21 (3 : BitVec 6))                                     -- 9:  8 * L_z
  , .base (.SUB  .x25 .x24 .x6)                                                -- 10: u_rm
  , .base (.LD   .x7  .x8  (BitVec.ofNat 12 120))                              -- 11: rowBytes
  , .base (.MUL  .x5  .x23 .x7)                                                -- 12: r * rowBytes
  , .base (.LD   .x6  .x8  (BitVec.ofNat 12 112))                              -- 13: bBlockPtr
  , .base (.ADD  .x26 .x6  .x5)                                                -- 14: b_r
  , .base (.SUB  .x27 .x26 .x7)                                                -- 15: b_rm
    -- inner_loop (16..70)
  , .base (.ADDI .x10 .x24 (0 : BitVec 12))                                    -- 16: a0 = u_r
  , .base (.ADDI .x11 .x21 (0 : BitVec 12))                                    -- 17: a1 = L_z
  , .base (.JAL  .x1  (relJalOff 18 (PRIMAL_LIB_OFF + OFF_ISZERO)))            -- 18: euclidIsZero(u_r)
  , .base (.BNE  .x10 .x0  (relBranchOff 19 80))                               -- 19: if u[r]==0 goto next_r
  , .base (.ADDI .x10 .x25 (0 : BitVec 12))                                    -- 20: a0 = u_rm
  , .base (.ADDI .x11 .x21 (0 : BitVec 12))                                    -- 21: a1 = L_z
  , .base (.JAL  .x1  (relJalOff 22 (PRIMAL_LIB_OFF + OFF_ISZERO)))            -- 22: euclidIsZero(u_rm)
  , .base (.BNE  .x10 .x0  (relBranchOff 23 71))                               -- 23: if u[r-1]==0 goto do_swap
  , .base (.LD   .x10 .x8  (BitVec.ofNat 12 128))                              -- 24: a0 = absA
  , .base (.ADDI .x11 .x24 (0 : BitVec 12))                                    -- 25: a1 = u_r
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                                    -- 26: a2 = L_z
  , .base (.JAL  .x1  (relJalOff 27 (PRIMAL_LIB_OFF + OFF_ABS)))               -- 27: s_r = euclidAbs(absA, u_r)
  , .base (.SD   .x8  .x10 (BitVec.ofNat 12 184))                              -- 28: spill0 = s_r
  , .base (.LD   .x10 .x8  (BitVec.ofNat 12 136))                              -- 29: a0 = absB
  , .base (.ADDI .x11 .x25 (0 : BitVec 12))                                    -- 30: a1 = u_rm
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                                    -- 31: a2 = L_z
  , .base (.JAL  .x1  (relJalOff 32 (PRIMAL_LIB_OFF + OFF_ABS)))               -- 32: s_m = euclidAbs(absB, u_rm)
  , .base (.LD   .x5  .x8  (BitVec.ofNat 12 184))                              -- 33: s_r
  , .base (.XOR  .x6  .x5  .x10)                                               -- 34: s_q = s_r ^ s_m
  , .base (.SLLI .x5  .x5  (1 : BitVec 6))                                     -- 35: s_r << 1
  , .base (.OR   .x5  .x5  .x6)                                                -- 36: flags = (s_r<<1) | s_q
  , .base (.SD   .x8  .x5  (BitVec.ofNat 12 184))                              -- 37: spill0 = flags
  , .base (.LD   .x10 .x8  (BitVec.ofNat 12 128))                              -- 38: a0 = absA
  , .base (.LD   .x11 .x8  (BitVec.ofNat 12 136))                              -- 39: a1 = absB
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                                    -- 40: a2 = L_z
  , .base (.JAL  .x1  (relJalOff 41 (PRIMAL_LIB_OFF + OFF_BICMPU)))            -- 41: cmp = biCmpU(absA, absB)
  , .base (.BLT  .x10 .x0  (relBranchOff 42 71))                               -- 42: if |u[r]|<|u[r-1]| goto do_swap
    -- Truncating division step (43..70)
  , .base (.LD   .x10 .x8  (BitVec.ofNat 12 144))                              -- 43: a0 = quot
  , .base (.LD   .x11 .x8  (BitVec.ofNat 12 152))                              -- 44: a1 = rem
  , .base (.LD   .x12 .x8  (BitVec.ofNat 12 128))                              -- 45: a2 = absA
  , .base (.LD   .x13 .x8  (BitVec.ofNat 12 136))                              -- 46: a3 = absB
  , .base (.ADDI .x14 .x21 (0 : BitVec 12))                                    -- 47: a4 = L_z
  , .base (.ADDI .x15 .x21 (0 : BitVec 12))                                    -- 48: a5 = L_z
  , .base (.JAL  .x1  (relJalOff 49 (PRIMAL_LIB_OFF + OFF_BIDIVREMU)))         -- 49: biDivRemU
  , .base (.LD   .x5  .x8  (BitVec.ofNat 12 184))                              -- 50: flags
  , .base (.SRLI .x5  .x5  (1 : BitVec 6))                                     -- 51: s_r
  , .base (.ADDI .x10 .x24 (0 : BitVec 12))                                    -- 52: a0 = u_r
  , .base (.LD   .x11 .x8  (BitVec.ofNat 12 152))                              -- 53: a1 = rem
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                                    -- 54: a2 = L_z
  , .base (.BNE  .x5  .x0  (relBranchOff 55 58))                               -- 55: if s_r!=0 goto neg_rem
  , .base (.JAL  .x1  (relJalOff 56 (PRIMAL_LIB_OFF + OFF_BICOPY)))            -- 56: biCopy(u_r, rem, L_z)
  , .base (.JAL  .x0  (relJalOff 57 59))                                       -- 57: goto sign_q
  , .base (.JAL  .x1  (relJalOff 58 (PRIMAL_LIB_OFF + OFF_BINEG)))             -- 58: biNeg(u_r, rem, L_z)
  , .base (.LD   .x5  .x8  (BitVec.ofNat 12 184))                              -- 59: flags
  , .base (.ANDI .x5  .x5  (1 : BitVec 12))                                    -- 60: s_q
  , .base (.BEQ  .x5  .x0  (relBranchOff 61 66))                               -- 61: if s_q==0 goto row_upd
  , .base (.LD   .x10 .x8  (BitVec.ofNat 12 144))                              -- 62: a0 = quot
  , .base (.LD   .x11 .x8  (BitVec.ofNat 12 144))                              -- 63: a1 = quot
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                                    -- 64: a2 = L_z
  , .base (.JAL  .x1  (relJalOff 65 (PRIMAL_LIB_OFF + OFF_BINEG)))             -- 65: biNeg(quot, quot, L_z)
  , .base (.ADDI .x10 .x27 (0 : BitVec 12))                                    -- 66: a0 = b_rm
  , .base (.ADDI .x11 .x26 (0 : BitVec 12))                                    -- 67: a1 = b_r
  , .base (.LD   .x12 .x8  (BitVec.ofNat 12 144))                              -- 68: a2 = quot
  , .base (.JAL  .x1  (relJalOff 69 (PRIMAL_LIB_OFF + OFF_ROWADDMUL)))         -- 69: euclidRowAddmul
  , .base (.JAL  .x0  (relJalOff 70 16))                                       -- 70: goto inner_loop
    -- do_swap (71..79)
  , .base (.ADDI .x10 .x25 (0 : BitVec 12))                                    -- 71: a0 = u_rm
  , .base (.ADDI .x11 .x24 (0 : BitVec 12))                                    -- 72: a1 = u_r
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                                    -- 73: a2 = L_z
  , .base (.JAL  .x1  (relJalOff 74 (PRIMAL_LIB_OFF + OFF_ROWSWAP)))           -- 74: euclidRowSwap(u)
  , .base (.ADDI .x10 .x27 (0 : BitVec 12))                                    -- 75: a0 = b_rm
  , .base (.ADDI .x11 .x26 (0 : BitVec 12))                                    -- 76: a1 = b_r
  , .base (.MUL  .x12 .x19 .x20)                                               -- 77: a2 = n * L_B
  , .base (.JAL  .x1  (relJalOff 78 (PRIMAL_LIB_OFF + OFF_ROWSWAP)))           -- 78: euclidRowSwap(B)
  , .base (.JAL  .x0  (relJalOff 79 16))                                       -- 79: goto inner_loop
    -- next_r (80..81)
  , .base (.ADDI .x23 .x23 (BitVec.ofInt 12 (-1)))                             -- 80: r--
  , .base (.JAL  .x0  (relJalOff 81 5))                                        -- 81: goto outer_loop
    -- finalize (82..103)
  , .base (.ADDI .x10 .x9  (0 : BitVec 12))                                    -- 82: a0 = u[0]
  , .base (.ADDI .x11 .x21 (0 : BitVec 12))                                    -- 83: a1 = L_z
  , .base (.JAL  .x1  (relJalOff 84 (PRIMAL_LIB_OFF + OFF_ISZERO)))            -- 84: euclidIsZero(u[0])
  , .base (.BEQ  .x10 .x0  (relBranchOff 85 88))                               -- 85: if u[0]!=0 goto check_sign
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))                                    -- 86: return 0
  , .base (.JAL  .x0  (relJalOff 87 104))                                      -- 87: goto epilogue
  , .base (.ADDI .x5  .x21 (BitVec.ofInt 12 (-1)))                             -- 88: L_z - 1
  , .base (.SLLI .x5  .x5  (3 : BitVec 6))                                     -- 89: 8*(L_z - 1)
  , .base (.ADD  .x5  .x9  .x5)                                                -- 90: &u[0][L_z-1]
  , .base (.LD   .x5  .x5  (0 : BitVec 12))                                    -- 91: top limb
  , .base (.BGE  .x5  .x0  (relBranchOff 92 101))                              -- 92: if u[0]>=0 goto ret_gcd
  , .base (.ADDI .x10 .x9  (0 : BitVec 12))                                    -- 93: a0 = u[0]
  , .base (.ADDI .x11 .x9  (0 : BitVec 12))                                    -- 94: a1 = u[0]
  , .base (.ADDI .x12 .x21 (0 : BitVec 12))                                    -- 95: a2 = L_z
  , .base (.JAL  .x1  (relJalOff 96 (PRIMAL_LIB_OFF + OFF_BINEG)))             -- 96: biNeg(u[0])
  , .base (.LD   .x10 .x8  (BitVec.ofNat 12 112))                              -- 97: a0 = bBlockPtr
  , .base (.ADDI .x11 .x19 (0 : BitVec 12))                                    -- 98: a1 = n
  , .base (.ADDI .x12 .x20 (0 : BitVec 12))                                    -- 99: a2 = L_B
  , .base (.JAL  .x1  (relJalOff 100 (PRIMAL_LIB_OFF + OFF_ROWNEG)))           -- 100: euclidRowNeg(B[a])
  , .base (.ADDI .x10 .x9  (0 : BitVec 12))                                    -- 101: a0 = u[0]
  , .base (.ADDI .x11 .x21 (0 : BitVec 12))                                    -- 102: a1 = L_z
  , .base (.JAL  .x1  (relJalOff 103 (PRIMAL_LIB_OFF + OFF_RETGCD)))           -- 103: euclidRetGcd(u[0])
  ]

/-- Full relocatable `JALR x0, ra, 0` RV64IM Primal Euclid subroutine (551 instrs). -/
def primalEuclidCode : List Instruction :=
  euclidPrologueCode ++ (primalEuclidBodyCode ++ (euclidEpilogueCode ++ euclidLibCode))

theorem primalEuclidBodyCode_length : primalEuclidBodyCode.length = 104 := rfl

theorem primalEuclidCode_length : primalEuclidCode.length = 551 := by
  unfold primalEuclidCode
  simp only [List.length_append, euclidPrologueCode_length, primalEuclidBodyCode_length,
    euclidEpilogueCode_length, euclidLibCode_length]

theorem primalEuclidBodyCode_encodable : primalEuclidBodyCode.all isEncodable = true := by decide

theorem primalEuclidCode_encodable : primalEuclidCode.all isEncodable = true := by
  unfold primalEuclidCode
  simp only [List.all_append, euclidPrologueCode_encodable, primalEuclidBodyCode_encodable,
    euclidEpilogueCode_encodable, euclidLibCode_encodable, Bool.and_self]

theorem primal_slices {image : Image} {base : Nat}
    (h : SliceAt image base primalEuclidCode) :
    SliceAt image base euclidPrologueCode ∧
    SliceAt image (base + 48) primalEuclidBodyCode ∧
    SliceAt image (base + 152) euclidEpilogueCode ∧
    SliceAt image (base + 48 + PRIMAL_LIB_OFF) euclidLibCode := by
  have h1 : SliceAt image (base + 48) (primalEuclidBodyCode ++ (euclidEpilogueCode ++ euclidLibCode)) := by
    have hr := h.right; rwa [euclidPrologueCode_length] at hr
  have h2 : SliceAt image (base + 152) (euclidEpilogueCode ++ euclidLibCode) := by
    have hr := h1.right; rwa [primalEuclidBodyCode_length, Nat.add_assoc] at hr
  have h3 : SliceAt image (base + 48 + PRIMAL_LIB_OFF) euclidLibCode := by
    have hr := h2.right
    rwa [euclidEpilogueCode_length, show base + 152 + 15 = base + 48 + PRIMAL_LIB_OFF by unfold PRIMAL_LIB_OFF; omega] at hr
  exact ⟨h.left, h1.left, h2.left, h3⟩

theorem pbody_ret_lt {bodyBase off : Nat}
    (hlt : 0x1000 + 4 * (bodyBase + PRIMAL_LIB_OFF + 384) < 2 ^ 64)
    (hoff : off ≤ PRIMAL_LIB_OFF + 384) :
    0x1000 + 4 * (bodyBase + off) < 2 ^ 64 := by
  unfold PRIMAL_LIB_OFF at *; omega

theorem pbody_lt_of_code {base : Nat} (h : 0x1000 + 4 * (base + 551) < 2 ^ 64) :
    0x1000 + 4 * (base + 48 + PRIMAL_LIB_OFF + 384) < 2 ^ 64 := by
  unfold PRIMAL_LIB_OFF; omega

/-- Per-inner-step cycle upper bound for Primal Euclid. -/
def primalStepCyc (c : EuclidCfg) : Nat :=
  80 + 2 * (4 + 7 * c.L_z) + 2 * (16 + 11 * c.L_z) + (4 + 11 * c.L_z) +
  (14 + 12 * c.L_z + 64 * c.L_z * (51 + 36 * c.L_z)) + 2 * (4 + 11 * c.L_z) +
  (3 + 10 * c.L_z) + (3 + 10 * c.rowWords) + euclidRowAddmulCyc c

/-- Total cycle upper bound for `primalEuclidCode` when `∀ t, |z t| < 2^Bu`. -/
def primalEuclidCyc (c : EuclidCfg) (Bu : Nat) : Nat :=
  140 + (3 + 8 * c.k * c.L_z) +
  (c.k - 1) * (30 + (4 * Bu + 6) * primalStepCyc c) +
  (2 * (4 + 7 * c.L_z) + (4 + 11 * c.L_z) + (7 + c.n * (11 + 11 * c.L_B)))

-- =====================================================================
-- Section 2: Pure Signed-Division Bridges & Loop Invariants
-- =====================================================================

theorem memExcept_range_of_onlyIn {s s' : State} {lo hi : Nat} (h : MemOnlyIn s s' lo hi) :
    MemExcept s s' (fun a => InRange a lo hi) :=
  MemExcept.of_memOnlyIn h fun _ h1 h2 => ⟨h1, h2⟩

theorem truncQ_rem_val (ur um : ℤ) :
    ur - truncQ ur um * um =
      if ur < 0 then -((ur.natAbs % um.natAbs : ℕ) : ℤ) else ((ur.natAbs % um.natAbs : ℕ) : ℤ) := by
  have hdm : (um.natAbs : ℤ) * ((ur.natAbs / um.natAbs : ℕ) : ℤ) + ((ur.natAbs % um.natAbs : ℕ) : ℤ) =
      (ur.natAbs : ℤ) := by exact_mod_cast Nat.div_add_mod ur.natAbs um.natAbs
  unfold truncQ; dsimp only
  by_cases hu : 0 ≤ ur <;> by_cases hv : 0 ≤ um
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have h1 : (ur.natAbs : ℤ) = ur := Int.natAbs_of_nonneg hu
    have h2 : (um.natAbs : ℤ) = um := Int.natAbs_of_nonneg hv
    rw [h1, h2] at hdm; linarith
  · rw [ite_eq_left (Or.inr ⟨hu, by omega⟩), ite_eq_right (by omega)]
    have h1 : (ur.natAbs : ℤ) = ur := Int.natAbs_of_nonneg hu
    have h2 : (um.natAbs : ℤ) = -um := by omega
    rw [h1, h2] at hdm; linarith
  · rw [ite_eq_left (Or.inl ⟨by omega, hv⟩), ite_eq_left (by omega)]
    have h1 : (ur.natAbs : ℤ) = -ur := by omega
    have h2 : (um.natAbs : ℤ) = um := Int.natAbs_of_nonneg hv
    rw [h1, h2] at hdm; linarith
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have h1 : (ur.natAbs : ℤ) = -ur := by omega
    have h2 : (um.natAbs : ℤ) = -um := by omega
    rw [h1, h2] at hdm; linarith

theorem truncQ_sign_val (ur um : ℤ) :
    truncQ ur um =
      if decide (ur < 0) ≠ decide (um < 0) then -((ur.natAbs / um.natAbs : ℕ) : ℤ)
      else ((ur.natAbs / um.natAbs : ℕ) : ℤ) := by
  unfold truncQ; dsimp only
  by_cases hu : ur < 0 <;> by_cases hv : um < 0
  · rw [ite_eq_right (by omega), ite_eq_right (by rw [decide_eq_true hu, decide_eq_true hv]; decide)]
  · rw [ite_eq_left (Or.inl ⟨hu, by omega⟩), ite_eq_left (by rw [decide_eq_true hu, decide_eq_false hv]; decide)]
  · rw [ite_eq_left (Or.inr ⟨by omega, hv⟩), ite_eq_left (by rw [decide_eq_false hu, decide_eq_true hv]; decide)]
  · rw [ite_eq_right (by omega), ite_eq_right (by rw [decide_eq_false hu, decide_eq_false hv]; decide)]

theorem bv64_flags_unpack (b_r b_m : Bool) :
    let sr : BitVec 64 := if b_r then 1#64 else 0#64
    let sm : BitVec 64 := if b_m then 1#64 else 0#64
    let fl : BitVec 64 := (sr <<< (1 : BitVec 6).toNat) ||| (sr ^^^ sm)
    fl >>> (1 : BitVec 6).toNat = sr ∧
    fl &&& signExtend12 (1 : BitVec 12) = (if b_r ≠ b_m then 1#64 else 0#64) := by
  cases b_r <;> cases b_m <;> decide

/-- Algebraic state invariant for Primal Euclid parameterized by witness `W ∈ GL_k(ℤ)`. -/
structure PrimalAlgState {c : EuclidCfg} (hc : c.Valid) (B0 : IntMat c.n) (z0 : Fin c.k → ℤ)
    (Phi0 : ℕ) (st : State) (m : EuclidMem) (rLim : Nat) (W : IntMat c.k) : Prop where
  hW    : |W.det| = 1
  hB    : readBasisMat st c m = embedBlock c.a c.k hc.hak W * B0
  hWt   : Wᵀ *ᵥ readUBlock st c m = z0
  hzero : ∀ t : Fin c.k, rLim < t.val → readUBlock st c m t = 0
  hphi  : primalPhi (readBasisMat st c m) c.a c.k hc.hak (readUBlock st c m) ≤ Phi0
  hbm   : blockMax (readBasisMat st c m) c.a c.k hc.hak ≤ Phi0
  hu_le : ∀ t : Fin c.k, (readUBlock st c m t).natAbs ≤ uMax z0

/-- Existentially packaged Primal Euclid invariant (`Prop`). -/
def PrimalAlgInv {c : EuclidCfg} (hc : c.Valid) (B0 : IntMat c.n) (z0 : Fin c.k → ℤ)
    (Phi0 : ℕ) (st : State) (m : EuclidMem) (rLim : Nat) : Prop :=
  ∃ W : IntMat c.k, PrimalAlgState hc B0 z0 Phi0 st m rLim W

theorem PrimalAlgInv.of_mem_eq {c : EuclidCfg} {hc : c.Valid} {B0 : IntMat c.n} {z0 : Fin c.k → ℤ}
    {Phi0 rLim : ℕ} {s1 s2 : State} {m : EuclidMem}
    (h : PrimalAlgInv hc B0 z0 Phi0 s1 m rLim) (hm : s2.mem = s1.mem) :
    PrimalAlgInv hc B0 z0 Phi0 s2 m rLim := by
  obtain ⟨W, ha⟩ := h
  have hB : readBasisMat s2 c m = readBasisMat s1 c m := by ext i col; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm]
  have hU : readUBlock s2 c m = readUBlock s1 c m := by ext t; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm]
  exact ⟨W, ha.hW, hB.trans ha.hB, by rw [hU]; exact ha.hWt, fun t ht => by rw [hU]; exact ha.hzero t ht,
    by rw [hB, hU]; exact ha.hphi, by rw [hB]; exact ha.hbm, fun t => by rw [hU]; exact ha.hu_le t⟩

/-- Register pointers held by the inner loop for pair `(r - 1, r)`. -/
structure PrimalInnerRegs (st : State) (c : EuclidCfg) (m : EuclidMem) (r : Nat) : Prop where
  rx23 : st.getReg .x23 = BitVec.ofNat 64 r
  rx24 : st.getReg .x24 = BitVec.ofNat 64 (m.uElemPtr c r)
  rx25 : st.getReg .x25 = BitVec.ofNat 64 (m.uElemPtr c (r - 1))
  rx26 : st.getReg .x26 = BitVec.ofNat 64 (m.bRowPtr c r)
  rx27 : st.getReg .x27 = BitVec.ofNat 64 (m.bRowPtr c (r - 1))

theorem uElem_in_modBody {c : EuclidCfg} {m : EuclidMem} {r : Nat} (hr : r < c.k)
    {a : Nat} (h1 : m.uElemPtr c r ≤ a) (h2 : a < m.uElemPtr c r + 8 * c.L_z) :
    m.ModBody c a := by
  right; left
  unfold EuclidMem.uElemPtr at h1 h2
  have hle : (r + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega)
  have heq : 8 * r * c.L_z + 8 * c.L_z = 8 * ((r + 1) * c.L_z) := by ring
  have hk : 8 * c.k * c.L_z = 8 * (c.k * c.L_z) := by ring
  exact ⟨by omega, by omega⟩

theorem bRow_in_modBody {c : EuclidCfg} {m : EuclidMem} (hc : c.Valid) {r : Nat} (hr : r < c.k)
    {a : Nat} (h1 : m.bRowPtr c r ≤ a) (h2 : a < m.bRowPtr c r + 8 * c.rowWords) :
    m.ModBody c a := by
  left
  have hb := bRowPtr_bounds hc (m := m) hr
  have hrb : 8 * c.rowWords = c.rowBytes := by unfold EuclidCfg.rowWords EuclidCfg.rowBytes; ring
  exact ⟨by unfold EuclidMem.bRowPtr at h1; omega, by omega⟩

theorem scratch_tail_in_modBody {c : EuclidCfg} {m : EuclidMem} {lo hi a : Nat}
    (hlo : m.scratch_ptr + 184 ≤ lo) (hhi : hi ≤ m.scratch_ptr + 8 * c.scratchWords)
    (h1 : lo ≤ a) (h2 : a < hi) : m.ModBody c a :=
  Or.inr (Or.inr ⟨by omega, by omega⟩)

-- =====================================================================
-- Section 3: Swap Branch (`do_swap`, instrs 71..79)
-- =====================================================================

theorem primal_do_swap_step {regions : MemoryRegions} {image : Image}
    {bodyBase r : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 st : State}
    {B0 : IntMat c.n} {z0 : Fin c.k → ℤ} {Phi0 : ℕ}
    (hbody : SliceAt image bodyBase primalEuclidBodyCode)
    (hlib : SliceAt image (bodyBase + PRIMAL_LIB_OFF) euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hr1 : 1 ≤ r) (hrk : r < c.k)
    (hlib_lt : 0x1000 + 4 * (bodyBase + PRIMAL_LIB_OFF + 384) < 2 ^ 64)
    (hpc : st.pc = pcAt (bodyBase + 71))
    (hf : EuclidFrameOk s0 st c m) (hir : PrimalInnerRegs st c m r)
    (halg : PrimalAlgInv hc B0 z0 Phi0 st m r) :
    let rf : Fin c.k := ⟨r, hrk⟩
    let rmf : Fin c.k := ⟨r - 1, by omega⟩
    ∃ st' : State,
      GuardedRunsLe regions image st st' (18 + (3 + 10 * c.L_z) + (3 + 10 * c.rowWords))
        (18 + (3 + 10 * c.L_z) + (3 + 10 * c.rowWords)) ∧
      st'.pc = pcAt (bodyBase + 16) ∧
      EuclidFrameOk s0 st' c m ∧ PrimalInnerRegs st' c m r ∧
      MemExcept st st' (m.ModBody c) ∧
      PrimalAlgInv hc B0 z0 Phi0 st' m r ∧
      readUBlock st' c m = elemSwap rmf rf *ᵥ readUBlock st c m := by
  dsimp only
  obtain ⟨W, ha⟩ := halg
  set rf : Fin c.k := ⟨r, hrk⟩
  set rmf : Fin c.k := ⟨r - 1, by omega⟩
  have hrm_lt : r - 1 < c.k := by omega
  have hLz_lt := hc.hLz_lt; have hrw_lt : c.rowWords < 2 ^ 50 := hc.hrow_lt
  obtain ⟨t1, r1, hp1, hm1, hx10_1, hr1_t⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 71) (by decide) hpc) hpc (by decide)
  obtain ⟨t2, r2, hp2, hm2, hx11_2, hr2_t⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 72) (by decide) hp1) hp1 (by decide)
  obtain ⟨t3, r3, hp3, hm3, hx12_3, hr3_t⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 73) (by decide) hp2) hp2 (by decide)
  obtain ⟨t4, r4, hp4, hm4, hx1_4, hr4_t⟩ := step_jal_ex (regions := regions) (fetch_of_slice hbody (k := 74) (by decide) hp3) hp3
    (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
  have hm4_eq : t4.mem = st.mem := by rw [hm4, hm3, hm2, hm1]
  have hu_disj : m.uElemPtr c (r - 1) + 8 * c.L_z ≤ m.uElemPtr c r := by
    unfold EuclidMem.uElemPtr
    have h1 : (r - 1 + 1) * c.L_z = r * c.L_z := by congr 1; omega
    have h2 : 8 * (r - 1) * c.L_z + 8 * c.L_z = 8 * ((r - 1 + 1) * c.L_z) := by ring
    have h3 : 8 * r * c.L_z = 8 * (r * c.L_z) := by ring
    omega
  obtain ⟨t5, r5, hp5, hnt5, hmem5, hsw1_5, hsw2_5⟩ :=
    euclidRowSwap_spec (ret := bodyBase + 75) (euclidLib_rowSwap hlib) (hm.uElemBufOk hrm_lt) (hm.uElemBufOk hrk)
      (Or.inr (Or.inl hu_disj)) (by omega) (pbody_ret_lt hlib_lt (by decide))
      (by rw [hp4, ← Nat.add_assoc]) (by rw [hx1_4, show bodyBase + 71 + 1 + 1 + 1 + 1 = bodyBase + 75 by omega])
      (by rw [hr4_t .x10 (by decide), hr3_t .x10 (by decide), hr2_t .x10 (by decide), hx10_1, hir.rx25])
      (by rw [hr4_t .x11 (by decide), hr3_t .x11 (by decide), hx11_2, hr1_t .x24 (by decide), hir.rx24])
      (by rw [hr4_t .x12 (by decide), hx12_3, hr2_t .x21 (by decide), hr1_t .x21 (by decide), hf.rx21])
  have hcs5 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → t5.getReg reg = st.getReg reg := fun reg hcs h1 => by
    have hne : IsNotTemp reg ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hnt5 reg hne.1, hr4_t reg h1, hr3_t reg hne.2.2.2, hr2_t reg hne.2.2.1, hr1_t reg hne.2.1]
  have hmem_st5 : MemExcept st t5 (m.ModBody c) :=
    (MemExcept.of_mem_eq hm4_eq _).trans (hmem5.mono fun _ h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact uElem_in_modBody hrm_lt h1 h2
      · exact uElem_in_modBody hrk h1 h2)
  have hf5 : EuclidFrameOk s0 t5 c m := hf.preserve hc hm
    (fun reg hr => hcs5 reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hmem_st5
  have hir5 : PrimalInnerRegs t5 c m r :=
    ⟨(hcs5 .x23 (by decide) (by decide)).trans hir.rx23, (hcs5 .x24 (by decide) (by decide)).trans hir.rx24,
     (hcs5 .x25 (by decide) (by decide)).trans hir.rx25, (hcs5 .x26 (by decide) (by decide)).trans hir.rx26,
     (hcs5 .x27 (by decide) (by decide)).trans hir.rx27⟩
  obtain ⟨t6, r6, hp6, hm6, hx10_6, hr6_t⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 75) (by decide) hp5) hp5 (by decide)
  obtain ⟨t7, r7, hp7, hm7, hx11_7, hr7_t⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 76) (by decide) hp6) hp6 (by decide)
  obtain ⟨t8, r8, hp8, hm8, hx12_8, hr8_t⟩ := step_mul_ex (regions := regions) (fetch_of_slice hbody (k := 77) (by decide) hp7) hp7 (by decide)
  obtain ⟨t9, r9, hp9, hm9, hx1_9, hr9_t⟩ := step_jal_ex (regions := regions) (fetch_of_slice hbody (k := 78) (by decide) hp8) hp8
    (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
  have hm9_eq : t9.mem = t5.mem := by rw [hm9, hm8, hm7, hm6]
  have hb_disj : m.bRowPtr c (r - 1) + 8 * c.rowWords ≤ m.bRowPtr c r := by
    unfold EuclidMem.bRowPtr
    have hrb : 8 * c.rowWords = c.rowBytes := by unfold EuclidCfg.rowWords EuclidCfg.rowBytes; ring
    have h1 : (r - 1) * c.rowBytes + c.rowBytes = r * c.rowBytes := by
      have : (r - 1 + 1) * c.rowBytes = r * c.rowBytes := by congr 1; omega
      linarith
    omega
  obtain ⟨t10, r10, hp10, hnt10, hmem10, hsw1_10, hsw2_10⟩ :=
    euclidRowSwap_spec (ret := bodyBase + 79) (euclidLib_rowSwap hlib) (hm.bRowBufOk hc hrm_lt) (hm.bRowBufOk hc hrk)
      (Or.inr (Or.inl hb_disj)) (by omega) (pbody_ret_lt hlib_lt (by decide))
      (by rw [hp9, ← Nat.add_assoc]) (by rw [hx1_9, show bodyBase + 75 + 1 + 1 + 1 + 1 = bodyBase + 79 by omega])
      (by rw [hr9_t .x10 (by decide), hr8_t .x10 (by decide), hr7_t .x10 (by decide), hx10_6, hir5.rx27])
      (by rw [hr9_t .x11 (by decide), hr8_t .x11 (by decide), hx11_7, hr6_t .x26 (by decide), hir5.rx26])
      (by rw [hr9_t .x12 (by decide), hx12_8, hr7_t .x19 (by decide), hr6_t .x19 (by decide), hf5.rx19,
              hr7_t .x20 (by decide), hr6_t .x20 (by decide), hf5.rx20, bv64_mul_nat]; rfl)
  obtain ⟨sf, r11, hpf, hmf, hrf⟩ := step_j_ex (regions := regions)
    (fetch_of_slice hbody (k := 79) (by decide) hp10) hp10 (pcAt_jl bodyBase (by omega) (by decide) (by decide))
  have hcsf : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → sf.getReg reg = st.getReg reg := fun reg hcs h1 => by
    have hne : IsNotTemp reg ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hrf reg, hnt10 reg hne.1, hr9_t reg h1, hr8_t reg hne.2.2.2, hr7_t reg hne.2.2.1, hr6_t reg hne.2.1, hcs5 reg hcs h1]
  have hmem_5f : MemExcept t5 sf (m.ModBody c) :=
    ((MemExcept.of_mem_eq hm9_eq _).trans (hmem10.mono fun _ h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact bRow_in_modBody hc hrm_lt h1 h2
      · exact bRow_in_modBody hc hrk h1 h2)).trans (MemExcept.of_mem_eq hmf _)
  have hmem_tot : MemExcept st sf (m.ModBody c) := hmem_st5.trans hmem_5f
  have hU_5 : readUBlock t5 c m = elemSwap rmf rf *ᵥ readUBlock st c m := by
    have hst4 : readUBlock t4 c m = readUBlock st c m := by
      ext t; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm4_eq]
    rw [← hst4]; exact readUBlock_elemSwap hm rmf rf hmem5 hsw1_5 hsw2_5
  have hU_f : readUBlock sf c m = elemSwap rmf rf *ᵥ readUBlock st c m := by
    have hsf10 : readUBlock sf c m = readUBlock t10 c m := by
      ext t; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf]
    rw [hsf10, ← hU_5]
    refine readUBlock_eq_of_not_U hm ((MemExcept.of_mem_eq hm9_eq _).trans hmem10) fun a ⟨ha1, ha2⟩ => ?_
    have hrb : 8 * c.rowWords = c.rowBytes := by unfold EuclidCfg.rowWords EuclidCfg.rowBytes; ring
    have hdisj := hm.hdisj_bu
    rintro (⟨b1, b2⟩ | ⟨b1, b2⟩)
    · have hb := bRowPtr_bounds hc (m := m) hrm_lt; rcases hdisj with h | h <;> omega
    · have hb := bRowPtr_bounds hc (m := m) hrk; rcases hdisj with h | h <;> omega
  have hB_5 : readBasisMat t5 c m = readBasisMat st c m := by
    refine readBasisMat_eq_of_not_B hm ((MemExcept.of_mem_eq hm4_eq _).trans hmem5) fun a ⟨ha1, ha2⟩ => ?_
    have hdisj := hm.hdisj_bu; unfold EuclidMem.uElemPtr
    rintro (⟨u1, u2⟩ | ⟨u1, u2⟩)
    · have h1 : (r - 1 + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega)
      have h2 : 8 * (r - 1) * c.L_z + 8 * c.L_z = 8 * ((r - 1 + 1) * c.L_z) := by ring
      rcases hdisj with h | h <;> omega
    · have h1 : (r + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega)
      have h2 : 8 * r * c.L_z + 8 * c.L_z = 8 * ((r + 1) * c.L_z) := by ring
      rcases hdisj with h | h <;> omega
  have hB_f : readBasisMat sf c m = embedBlock c.a c.k hc.hak (elemSwap rmf rf) * readBasisMat st c m := by
    have hsf10 : readBasisMat sf c m = readBasisMat t10 c m := by
      ext i col; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf]
    have ht95 : readBasisMat t9 c m = readBasisMat st c m := by
      rw [← hB_5]; ext i col; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm9_eq]
    rw [hsf10, ← ht95]; exact readBasisMat_elemSwap hc hm rmf rf hmem10 hsw1_10 hsw2_10
  have hrun := ((((GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3).thenDo r4)).thenDo r5).thenDo
    (GuardedRunsLe.of_exact (((r6.thenDo r7).thenDo r8).thenDo r9))).thenDo r10).thenDo (GuardedRunsLe.of_exact r11)
  refine ⟨sf, hrun.mono (by omega) (by omega), hpf,
    hf.preserve hc hm (fun reg hr => hcsf reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hmem_tot,
    ⟨(hcsf .x23 (by decide) (by decide)).trans hir.rx23, (hcsf .x24 (by decide) (by decide)).trans hir.rx24,
     (hcsf .x25 (by decide) (by decide)).trans hir.rx25, (hcsf .x26 (by decide) (by decide)).trans hir.rx26,
     (hcsf .x27 (by decide) (by decide)).trans hir.rx27⟩,
    hmem_tot, ⟨elemSwap rmf rf * W,
      by rw [Matrix.det_mul, abs_mul, elemSwap_abs_det, ha.hW, one_mul],
      by rw [hB_f, ha.hB, embedBlock_mul, Matrix.mul_assoc],
      by rw [hU_f, Matrix.transpose_mul, elemSwap_transpose, Matrix.mulVec_mulVec,
             Matrix.mul_assoc Wᵀ, elemSwap_mul_self, Matrix.mul_one, ha.hWt],
      fun t ht => by
        rw [hU_f, elemSwap_mulVec, Equiv.swap_apply_of_ne_of_ne (fun h => by subst h; dsimp only [rmf] at ht; omega)
            (fun h => by subst h; dsimp only [rf] at ht; omega)]
        exact ha.hzero t ht,
      by rw [hB_f, hU_f, primalPhi_elemSwap]; exact ha.hphi,
      by rw [hB_f]; refine Finset.sup_le fun t _ => ?_; rw [rowMax_elemSwap_mul]
         exact (rowMax_le_blockMax _ hc.hak _).trans ha.hbm,
      fun t => by rw [hU_f, elemSwap_mulVec]; exact ha.hu_le _⟩, hU_f⟩

-- =====================================================================
-- Section 4: Truncating Division Step (`div_step`, instrs 43..70)
-- =====================================================================

/-- Instrs 43..58: `biDivRemU(quot, rem, absA, absB)` and signed remainder store into `u[r]`. -/
private theorem primal_div_rem_update {regions : MemoryRegions} {image : Image}
    {bodyBase r : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 st : State}
    (hbody : SliceAt image bodyBase primalEuclidBodyCode)
    (hlib : SliceAt image (bodyBase + PRIMAL_LIB_OFF) euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hr1 : 1 ≤ r) (hrk : r < c.k)
    (hlib_lt : 0x1000 + 4 * (bodyBase + PRIMAL_LIB_OFF + 384) < 2 ^ 64)
    (hpc : st.pc = pcAt (bodyBase + 43))
    (hf : EuclidFrameOk s0 st c m) (hir : PrimalInnerRegs st c m r)
    (hur_fit : (readUBlock st c m ⟨r, hrk⟩).natAbs < 2 ^ (64 * c.L_z - 1))
    (hum_nz : readUBlock st c m ⟨r - 1, by omega⟩ ≠ 0)
    (hle : (readUBlock st c m ⟨r - 1, by omega⟩).natAbs ≤ (readUBlock st c m ⟨r, hrk⟩).natAbs)
    (habsA : getU st m.absAPtr c.L_z = (readUBlock st c m ⟨r, hrk⟩).natAbs)
    (habsB : getU st (m.absBPtr c) c.L_z = (readUBlock st c m ⟨r - 1, by omega⟩).natAbs)
    (hflags : rdW st (m.scratch_ptr + 184) =
      let sr : BitVec 64 := if decide (readUBlock st c m ⟨r, hrk⟩ < 0) then 1#64 else 0#64
      let sm : BitVec 64 := if decide (readUBlock st c m ⟨r - 1, by omega⟩ < 0) then 1#64 else 0#64
      (sr <<< (1 : BitVec 6).toNat) ||| (sr ^^^ sm)) :
    let ur := readUBlock st c m ⟨r, hrk⟩
    let um := readUBlock st c m ⟨r - 1, by omega⟩
    let q := truncQ ur um
    let cyc := 19 + (14 + 12 * c.L_z + 64 * c.L_z * (51 + 36 * c.L_z)) + (4 + 11 * c.L_z)
    ∃ u1 : State, GuardedRunsLe regions image st u1 cyc cyc ∧
      u1.pc = pcAt (bodyBase + 59) ∧
      EuclidFrameOk s0 u1 c m ∧ PrimalInnerRegs u1 c m r ∧
      MemExcept st u1 (m.ModBody c) ∧
      readBasisMat u1 c m = readBasisMat st c m ∧
      readUBlock u1 c m = elemAddMul ⟨r, hrk⟩ ⟨r - 1, by omega⟩ (-q) *ᵥ readUBlock st c m ∧
      getU u1 (m.quotPtr c) c.L_z = ur.natAbs / um.natAbs ∧
      rdW u1 (m.scratch_ptr + 184) = rdW st (m.scratch_ptr + 184) := by
  dsimp only
  set rf : Fin c.k := ⟨r, hrk⟩
  set rmf : Fin c.k := ⟨r - 1, by omega⟩
  set ur := readUBlock st c m rf
  set um := readUBlock st c m rmf
  set q := truncQ ur um
  have hne : rf ≠ rmf := fun h => by have := congrArg Fin.val h; dsimp only [rf, rmf] at this; omega
  have hsr := hm.hscratch.toRead; have hLz_lt := hc.hLz_lt; have hLz_pos := hc.hLz
  have hsr_lt : m.scratch_ptr + 8 * c.scratchWords ≤ 2 ^ 64 := hm.hscratch.lt_pow64
  have hsw : 28 ≤ c.scratchWords := by unfold EuclidCfg.scratchWords; omega
  obtain ⟨a1, ra1, ha1, hma1, hx10_1, hra1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hbody (k := 43) (by decide) hpc) hpc hsr (i := 18) (by omega) (by rw [hf.rx8]; exact bv64_slot_addr m.scratch_ptr 18 (by decide)) (by decide)
  obtain ⟨a2, ra2, ha2, hma2, hx11_2, hra2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hbody (k := 44) (by decide) ha1) ha1 hsr (i := 19) (by omega) (by rw [hra1 .x8 (by decide), hf.rx8]; exact bv64_slot_addr m.scratch_ptr 19 (by decide)) (by decide)
  obtain ⟨a3, ra3, ha3, hma3, hx12_3, hra3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hbody (k := 45) (by decide) ha2) ha2 hsr (i := 16) (by omega) (by rw [hra2 .x8 (by decide), hra1 .x8 (by decide), hf.rx8]; exact bv64_slot_addr m.scratch_ptr 16 (by decide)) (by decide)
  obtain ⟨a4, ra4, ha4, hma4, hx13_4, hra4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hbody (k := 46) (by decide) ha3) ha3 hsr (i := 17) (by omega) (by rw [hra3 .x8 (by decide), hra2 .x8 (by decide), hra1 .x8 (by decide), hf.rx8]; exact bv64_slot_addr m.scratch_ptr 17 (by decide)) (by decide)
  obtain ⟨a5, ra5, ha5, hma5, hx14_5, hra5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 47) (by decide) ha4) ha4 (by decide)
  obtain ⟨a6, ra6, ha6, hma6, hx15_6, hra6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 48) (by decide) ha5) ha5 (by decide)
  obtain ⟨a7, ra7, ha7, hma7, hx1_7, hra7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hbody (k := 49) (by decide) ha6) ha6 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
  have hma7_eq : a7.mem = st.mem := by rw [hma7, hma6, hma5, hma4, hma3, hma2, hma1]
  have habsA_7 : getU a7 m.absAPtr c.L_z = ur.natAbs := (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hma7_eq]).trans habsA
  have habsB_7 : getU a7 (m.absBPtr c) c.L_z = um.natAbs := (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hma7_eq]).trans habsB
  obtain ⟨d0, rd0, hd0, hcs_d0, hm_d0, hq_d0, _, hrem_d0⟩ :=
    biDivRemU_spec (ret := bodyBase + 50) (euclidLib_biDivRemU hlib) hm.quotBufOk hm.remBufOk
      hm.absABufOk.toRead hm.absBBufOk.toRead
      (Or.inl (by unfold EuclidMem.quotPtr EuclidMem.remPtr; omega))
      (Or.inr (by unfold EuclidMem.absAPtr EuclidMem.quotPtr; omega))
      (Or.inr (by unfold EuclidMem.absBPtr EuclidMem.quotPtr; omega))
      (Or.inr (by unfold EuclidMem.absAPtr EuclidMem.remPtr; omega))
      (Or.inr (by unfold EuclidMem.absBPtr EuclidMem.remPtr; omega))
      hLz_pos hLz_lt hLz_pos hLz_lt (by rw [habsB_7]; exact Int.natAbs_pos.mpr hum_nz) (pbody_ret_lt hlib_lt (by decide))
      (by rw [ha7, ← Nat.add_assoc]) (by rw [hx1_7, show bodyBase + 43 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = bodyBase + 50 by omega])
      (by rw [hra7 .x10 (by decide), hra6 .x10 (by decide), hra5 .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_1, hf.h_quot])
      (by rw [hra7 .x11 (by decide), hra6 .x11 (by decide), hra5 .x11 (by decide), hra4 .x11 (by decide), hra3 .x11 (by decide), hx11_2, show rdW a1 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hma1], hf.h_rem])
      (by rw [hra7 .x12 (by decide), hra6 .x12 (by decide), hra5 .x12 (by decide), hra4 .x12 (by decide), hx12_3, show rdW a2 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hma2, hma1], hf.h_absA])
      (by rw [hra7 .x13 (by decide), hra6 .x13 (by decide), hra5 .x13 (by decide), hx13_4, show rdW a3 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hma3, hma2, hma1], hf.h_absB])
      (by rw [hra7 .x14 (by decide), hra6 .x14 (by decide), hx14_5, hra4 .x21 (by decide), hra3 .x21 (by decide), hra2 .x21 (by decide), hra1 .x21 (by decide), hf.rx21])
      (by rw [hra7 .x15 (by decide), hx15_6, hra5 .x21 (by decide), hra4 .x21 (by decide), hra3 .x21 (by decide), hra2 .x21 (by decide), hra1 .x21 (by decide), hf.rx21])
  rw [habsA_7, habsB_7] at hq_d0 hrem_d0
  have hcs_d0_st : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → d0.getReg reg = st.getReg reg := fun reg hcs h1 => by
    have hne' : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hcs_d0 reg hcs, hra7 reg h1, hra6 reg hne'.2.2.2.2.2, hra5 reg hne'.2.2.2.2.1, hra4 reg hne'.2.2.2.1, hra3 reg hne'.2.2.1, hra2 reg hne'.2.1, hra1 reg hne'.1]
  have hm_st_d0 : MemExcept st d0 (m.ModBody c) := (MemExcept.of_mem_eq hma7_eq _).trans (hm_d0.mono fun _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact scratch_tail_in_modBody (by unfold EuclidMem.quotPtr; omega) (by unfold EuclidMem.quotPtr EuclidCfg.scratchWords; omega) h1 h2
    · exact scratch_tail_in_modBody (by unfold EuclidMem.remPtr; omega) (by unfold EuclidMem.remPtr EuclidCfg.scratchWords; omega) h1 h2)
  have hf_d0 : EuclidFrameOk s0 d0 c m := hf.preserve hc hm (fun reg hr => hcs_d0_st reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hm_st_d0
  have hfl_d0 : rdW d0 (m.scratch_ptr + 184) = rdW st (m.scratch_ptr + 184) := by
    rw [hm_d0.rdW_eq (by omega) (by unfold EuclidMem.quotPtr EuclidMem.remPtr; rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega)]
    unfold rdW MachineState.getMem; rw [hma7_eq]
  have hU_d0 : readUBlock d0 c m = readUBlock st c m :=
    readUBlock_eq_of_not_U hm ((MemExcept.of_mem_eq hma7_eq _).trans hm_d0) fun a ⟨ha1, ha2⟩ => by
      have hdisj := hm.hdisj_us; unfold EuclidMem.quotPtr EuclidMem.remPtr EuclidCfg.scratchWords at *
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases hdisj with h | h <;> omega
  have hB_d0 : readBasisMat d0 c m = readBasisMat st c m :=
    readBasisMat_eq_of_not_B hm ((MemExcept.of_mem_eq hma7_eq _).trans hm_d0) fun a ⟨ha1, ha2⟩ => by
      have hdisj := hm.hdisj_bs; unfold EuclidMem.quotPtr EuclidMem.remPtr EuclidCfg.scratchWords at *
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases hdisj with h | h <;> omega
  -- Instrs 50..58: u[r] := (s_r ? -rem : rem)
  obtain ⟨b1, rb1, hb1, hmb1, hx5_b1, hrb1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hbody (k := 50) (by decide) hd0) hd0 hsr (i := 23) (by omega) (by rw [hf_d0.rx8]; exact bv64_slot_addr m.scratch_ptr 23 (by decide)) (by decide)
  obtain ⟨b2, rb2, hb2, hmb2, hx5_b2, hrb2⟩ := step_srli_ex (regions := regions) (fetch_of_slice hbody (k := 51) (by decide) hb1) hb1 (by decide)
  obtain ⟨b3, rb3, hb3, hmb3, hx10_b3, hrb3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 52) (by decide) hb2) hb2 (by decide)
  obtain ⟨b4, rb4, hb4, hmb4, hx11_b4, hrb4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hbody (k := 53) (by decide) hb3) hb3 hsr (i := 19) (by omega) (by rw [hrb3 .x8 (by decide), hrb2 .x8 (by decide), hrb1 .x8 (by decide), hf_d0.rx8]; exact bv64_slot_addr m.scratch_ptr 19 (by decide)) (by decide)
  obtain ⟨b5, rb5, hb5, hmb5, hx12_b5, hrb5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 54) (by decide) hb4) hb4 (by decide)
  have hmb5_eq : b5.mem = d0.mem := by rw [hmb5, hmb4, hmb3, hmb2, hmb1]
  have hx5_val : b5.getReg .x5 = if decide (ur < 0) then 1#64 else 0#64 := by
    rw [hrb5 .x5 (by decide), hrb4 .x5 (by decide), hrb3 .x5 (by decide), hx5_b2, hx5_b1, hfl_d0, hflags]
    exact (bv64_flags_unpack (decide (ur < 0)) (decide (um < 0))).1
  have hrem_buf_Lz : BufOk regions image (m.remPtr c) c.L_z false := by
    have hsub := hm.remBufOk.toRead.sub (off := 0) (n := c.L_z) (by omega); simpa only [Nat.mul_zero, Nat.add_zero] using hsub
  have hdisj_ur_s : m.uElemPtr c r + 8 * c.L_z ≤ m.scratch_ptr ∨ m.scratch_ptr + 8 * c.scratchWords ≤ m.uElemPtr c r := by
    have h1 : (r + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega)
    have h2 : 8 * r * c.L_z + 8 * c.L_z = 8 * ((r + 1) * c.L_z) := by ring
    have hdisj := hm.hdisj_us; unfold EuclidMem.uElemPtr at *; rcases hdisj with h | h <;> omega
  have hrem_lt_pow : ur.natAbs % um.natAbs < 2 ^ (64 * c.L_z - 1) :=
    lt_of_lt_of_le (Nat.mod_lt _ (Int.natAbs_pos.mpr hum_nz)) (hle.trans (Nat.le_of_lt hur_fit))
  have hb5_x10 : b5.getReg .x10 = BitVec.ofNat 64 (m.uElemPtr c r) := by rw [hrb5 .x10 (by decide), hrb4 .x10 (by decide), hx10_b3, hrb2 .x24 (by decide), hrb1 .x24 (by decide), hcs_d0_st .x24 (by decide) (by decide), hir.rx24]
  have hb5_x11 : b5.getReg .x11 = BitVec.ofNat 64 (m.remPtr c) := by rw [hrb5 .x11 (by decide), hx11_b4, show rdW b3 _ = rdW d0 _ by unfold rdW MachineState.getMem; rw [hmb3, hmb2, hmb1], hf_d0.h_rem]
  have hb5_x12 : b5.getReg .x12 = BitVec.ofNat 64 c.L_z := by rw [hx12_b5, hrb4 .x21 (by decide), hrb3 .x21 (by decide), hrb2 .x21 (by decide), hrb1 .x21 (by decide), hf_d0.rx21]
  have hcs_b5 : ∀ reg, IsCalleeSaved reg → b5.getReg reg = d0.getReg reg := fun reg hcs => by
    have hne' : reg ≠ .x5 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hrb5 reg hne'.2.2.2, hrb4 reg hne'.2.2.1, hrb3 reg hne'.2.1, hrb2 reg hne'.1, hrb1 reg hne'.1]
  have hu_upd : ∃ u1 : State, GuardedRunsLe regions image b5 u1 (7 + 11 * c.L_z) (7 + 11 * c.L_z) ∧
      u1.pc = pcAt (bodyBase + 59) ∧ (∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u1.getReg reg = d0.getReg reg) ∧
      MemOnlyIn d0 u1 (m.uElemPtr c r) (m.uElemPtr c r + 8 * c.L_z) ∧ getS u1 (m.uElemPtr c r) c.L_z = ur - q * um := by
    have hdisj_ur_rem : m.uElemPtr c r + 8 * c.L_z ≤ m.remPtr c ∨ m.remPtr c + 8 * c.L_z ≤ m.uElemPtr c r := by
      unfold EuclidMem.remPtr EuclidCfg.scratchWords at *; rcases hdisj_ur_s with h | h <;> omega
    by_cases hneg : ur < 0
    · obtain ⟨c1, rc1, hc1, hmc1, hrc1⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hbody (k := 55) (by decide) hb5) hb5 (by rw [hx5_val, decide_eq_true hneg, getReg_x0]; decide) (pcAt_br bodyBase (by omega) (by decide) (by decide))
      obtain ⟨c2, rc2, hc2, hmc2, hx1_c2, hrc2⟩ := step_jal_ex (regions := regions) (fetch_of_slice hbody (k := 58) (by decide) hc1) hc1 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
      obtain ⟨u1, ru1, hu1, hnt_u1, hm_u1, hneg_u1⟩ :=
        biNeg_spec (ret := bodyBase + 59) (euclidLib_biNeg hlib) (hm.uElemBufOk hrk) hrem_buf_Lz (Or.inr hdisj_ur_rem) (by omega) (pbody_ret_lt hlib_lt (by decide))
          (by rw [hc2, ← Nat.add_assoc]) (by rw [hx1_c2, show bodyBase + 58 + 1 = bodyBase + 59 by omega])
          (by rw [hrc2 .x10 (by decide), hrc1 .x10, hb5_x10]) (by rw [hrc2 .x11 (by decide), hrc1 .x11, hb5_x11]) (by rw [hrc2 .x12 (by decide), hrc1 .x12, hb5_x12])
      have hm_c2 : c2.mem = d0.mem := by rw [hmc2, hmc1, hmb5_eq]
      have hgs_c2 : getS c2 (m.remPtr c) c.L_z = ((ur.natAbs % um.natAbs : ℕ) : ℤ) := by
        have hrem_c2 : getU c2 (m.remPtr c) c.L_z = ur.natAbs % um.natAbs := (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm_c2]).trans hrem_d0
        rw [getS_of_getU_nonneg hLz_pos (by rw [hrem_c2]; exact hrem_lt_pow), hrem_c2]
      refine ⟨u1, ((GuardedRunsLe.of_exact (rc1.thenDo rc2)).thenDo ru1).mono (by omega) (by omega), hu1,
        fun reg hcs h1 => by
          have hnt : IsNotTemp reg := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hnt_u1 reg hnt, hrc2 reg h1, hrc1 reg, hcs_b5 reg hcs],
        (MemOnlyIn.of_mem_eq hm_c2 _ _).trans hm_u1, ?_⟩
      rw [truncQ_rem_val, ite_eq_left hneg, ← hgs_c2]
      exact getS_neg_of_biNeg hLz_pos hneg_u1 (by rw [hgs_c2, Int.natAbs_natCast]; exact hrem_lt_pow)
    · obtain ⟨c1, rc1, hc1, hmc1, hrc1⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hbody (k := 55) (by decide) hb5) hb5 (by rw [hx5_val, decide_eq_false hneg, getReg_x0]; rfl)
      obtain ⟨c2, rc2, hc2, hmc2, hx1_c2, hrc2⟩ := step_jal_ex (regions := regions) (fetch_of_slice hbody (k := 56) (by decide) hc1) hc1 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
      obtain ⟨c3, rc3, hc3, hnt_c3, hm_c3, hcp_c3⟩ :=
        biCopy_spec (ret := bodyBase + 57) (euclidLib_biCopy hlib) (hm.uElemBufOk hrk) hrem_buf_Lz (Or.inr hdisj_ur_rem) (by omega) (pbody_ret_lt hlib_lt (by decide))
          (by rw [hc2, ← Nat.add_assoc]) (by rw [hx1_c2, show bodyBase + 50 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = bodyBase + 57 by omega])
          (by rw [hrc2 .x10 (by decide), hrc1 .x10, hb5_x10]) (by rw [hrc2 .x11 (by decide), hrc1 .x11, hb5_x11]) (by rw [hrc2 .x12 (by decide), hrc1 .x12, hb5_x12])
      obtain ⟨u1, ru1, hu1, hmu1, hru1⟩ := step_j_ex (regions := regions) (fetch_of_slice hbody (k := 57) (by decide) hc3) hc3 (pcAt_jl bodyBase (by omega) (by decide) (by decide))
      have hm_c2 : c2.mem = d0.mem := by rw [hmc2, hmc1, hmb5_eq]
      have hu_eq : getU u1 (m.uElemPtr c r) c.L_z = ur.natAbs % um.natAbs := by
        rw [← hrem_d0]; refine getU_congr_ptr fun j hj => ?_
        rw [show rdW u1 _ = rdW c3 _ by unfold rdW MachineState.getMem; rw [hmu1], hcp_c3 j hj]
        unfold rdW MachineState.getMem; rw [hm_c2]
      refine ⟨u1, (((GuardedRunsLe.of_exact (rc1.thenDo rc2)).thenDo rc3).thenDo (GuardedRunsLe.of_exact ru1)).mono (by omega) (by omega), hu1,
        fun reg hcs h1 => by
          have hnt : IsNotTemp reg := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hru1 reg, hnt_c3 reg hnt, hrc2 reg h1, hrc1 reg, hcs_b5 reg hcs],
        ((MemOnlyIn.of_mem_eq hm_c2 _ _).trans hm_c3).trans (MemOnlyIn.of_mem_eq hmu1 _ _), ?_⟩
      rw [truncQ_rem_val, ite_eq_right hneg, getS_of_getU_nonneg hLz_pos (by rw [hu_eq]; exact hrem_lt_pow), hu_eq]
  obtain ⟨u1, ru1, hu1, hcs_u1, hm_u1, hrem_u1⟩ := hu_upd
  have hm_d0_u1 : MemExcept d0 u1 (m.ModBody c) := MemExcept.of_memOnlyIn hm_u1 fun _ h1 h2 => uElem_in_modBody hrk h1 h2
  have hm_tot : MemExcept st u1 (m.ModBody c) := hm_st_d0.trans hm_d0_u1
  have hcs_tot : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u1.getReg reg = st.getReg reg := fun reg hcs h1 => (hcs_u1 reg hcs h1).trans (hcs_d0_st reg hcs h1)
  have hB_u1 : readBasisMat u1 c m = readBasisMat st c m := by
    rw [← hB_d0]
    exact readBasisMat_eq_of_not_B hm (memExcept_range_of_onlyIn hm_u1) fun a ⟨ha1, ha2⟩ ⟨u1', u2'⟩ => by
      have h1 : (r + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega)
      have h2 : 8 * r * c.L_z + 8 * c.L_z = 8 * ((r + 1) * c.L_z) := by ring
      have hdisj := hm.hdisj_bu; unfold EuclidMem.uElemPtr at u1' u2'; rcases hdisj with h | h <;> omega
  have hU_u1 : readUBlock u1 c m = elemAddMul rf rmf (-q) *ᵥ readUBlock st c m := by
    have hupd : readUBlock u1 c m = Function.update (readUBlock st c m) rf (ur - q * um) := by
      rw [← hU_d0]; exact readUBlock_update hm rf (ur - q * um) hm_u1 hrem_u1
    rw [hupd]; ext t; rw [elemAddMul_mulVec hne]
    by_cases ht : t = rf
    · subst ht; rw [Function.update_self, ite_eq_left rfl]; dsimp only [ur, um]; ring
    · rw [Function.update_of_ne ht, ite_eq_right ht]
  have hrun := (((GuardedRunsLe.of_exact ((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7)).thenDo rd0).thenDo
    (GuardedRunsLe.of_exact ((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5))).thenDo ru1
  exact ⟨u1, hrun.mono (by omega) (by omega), hu1,
    hf.preserve hc hm (fun reg hr => hcs_tot reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hm_tot,
    ⟨(hcs_tot .x23 (by decide) (by decide)).trans hir.rx23, (hcs_tot .x24 (by decide) (by decide)).trans hir.rx24,
     (hcs_tot .x25 (by decide) (by decide)).trans hir.rx25, (hcs_tot .x26 (by decide) (by decide)).trans hir.rx26,
     (hcs_tot .x27 (by decide) (by decide)).trans hir.rx27⟩,
    hm_tot, hB_u1, hU_u1,
    (hm_u1.getU_eq hm.quotBufOk.lt_pow64 (by unfold EuclidMem.quotPtr EuclidCfg.scratchWords at *; rcases hdisj_ur_s with h | h <;> omega)).trans hq_d0,
    (hm_u1.rdW_eq (by omega) (by rcases hdisj_ur_s with h | h <;> omega)).trans hfl_d0⟩

/-- Instrs 59..65: conditionally negates `quot` in-place when `s_q = flags & 1 != 0`. -/
private theorem primal_div_quot_sign {regions : MemoryRegions} {image : Image}
    {bodyBase r : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 u1 : State} {ur um : ℤ}
    (hbody : SliceAt image bodyBase primalEuclidBodyCode)
    (hlib : SliceAt image (bodyBase + PRIMAL_LIB_OFF) euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hlib_lt : 0x1000 + 4 * (bodyBase + PRIMAL_LIB_OFF + 384) < 2 ^ 64)
    (hur_fit : ur.natAbs < 2 ^ (64 * c.L_z - 1))
    (hpc : u1.pc = pcAt (bodyBase + 59))
    (hf : EuclidFrameOk s0 u1 c m) (hir : PrimalInnerRegs u1 c m r)
    (hq_u1 : getU u1 (m.quotPtr c) c.L_z = ur.natAbs / um.natAbs)
    (hfl_u1 : rdW u1 (m.scratch_ptr + 184) =
      let sr : BitVec 64 := if decide (ur < 0) then 1#64 else 0#64
      let sm : BitVec 64 := if decide (um < 0) then 1#64 else 0#64
      (sr <<< (1 : BitVec 6).toNat) ||| (sr ^^^ sm)) :
    ∃ u2 : State, GuardedRunsLe regions image u1 u2 (11 + 11 * c.L_z) (11 + 11 * c.L_z) ∧
      u2.pc = pcAt (bodyBase + 66) ∧
      EuclidFrameOk s0 u2 c m ∧ PrimalInnerRegs u2 c m r ∧
      MemExcept u1 u2 (m.ModBody c) ∧
      readBasisMat u2 c m = readBasisMat u1 c m ∧
      readUBlock u2 c m = readUBlock u1 c m ∧
      getS u2 (m.quotPtr c) c.L_z = truncQ ur um := by
  have hsr := hm.hscratch.toRead; have hLz_lt := hc.hLz_lt; have hLz_pos := hc.hLz
  have hsw : 28 ≤ c.scratchWords := by unfold EuclidCfg.scratchWords; omega
  have hq_lt_pow : ur.natAbs / um.natAbs < 2 ^ (64 * c.L_z - 1) := lt_of_le_of_lt (Nat.div_le_self _ _) hur_fit
  obtain ⟨e1, re1, he1, hme1, hx5_e1, hre1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hbody (k := 59) (by decide) hpc) hpc hsr (i := 23) (by omega) (by rw [hf.rx8]; exact bv64_slot_addr m.scratch_ptr 23 (by decide)) (by decide)
  obtain ⟨e2, re2, he2, hme2, hx5_e2, hre2⟩ := step_andi_ex (regions := regions) (fetch_of_slice hbody (k := 60) (by decide) he1) he1 (by decide)
  have hx5_sq : e2.getReg .x5 = if decide (ur < 0) ≠ decide (um < 0) then 1#64 else 0#64 := by
    rw [hx5_e2, hx5_e1, hfl_u1]; exact (bv64_flags_unpack (decide (ur < 0)) (decide (um < 0))).2
  have hcore : ∃ u2 : State, GuardedRunsLe regions image u1 u2 (11 + 11 * c.L_z) (11 + 11 * c.L_z) ∧
      u2.pc = pcAt (bodyBase + 66) ∧ (∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u2.getReg reg = u1.getReg reg) ∧
      MemOnlyIn u1 u2 (m.quotPtr c) (m.quotPtr c + 8 * c.L_z) ∧ getS u2 (m.quotPtr c) c.L_z = truncQ ur um := by
    by_cases hdiff : decide (ur < 0) ≠ decide (um < 0)
    · obtain ⟨e3, re3, he3, hme3, hre3⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hbody (k := 61) (by decide) he2) he2 (by rw [hx5_sq, ite_eq_left hdiff, getReg_x0]; decide)
      obtain ⟨e4, re4, he4, hme4, hx10_e4, hre4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hbody (k := 62) (by decide) he3) he3 hsr (i := 18) (by omega) (by rw [hre3 .x8, hre2 .x8 (by decide), hre1 .x8 (by decide), hf.rx8]; exact bv64_slot_addr m.scratch_ptr 18 (by decide)) (by decide)
      obtain ⟨e5, re5, he5, hme5, hx11_e5, hre5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hbody (k := 63) (by decide) he4) he4 hsr (i := 18) (by omega) (by rw [hre4 .x8 (by decide), hre3 .x8, hre2 .x8 (by decide), hre1 .x8 (by decide), hf.rx8]; exact bv64_slot_addr m.scratch_ptr 18 (by decide)) (by decide)
      obtain ⟨e6, re6, he6, hme6, hx12_e6, hre6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 64) (by decide) he5) he5 (by decide)
      obtain ⟨e7, re7, he7, hme7, hx1_e7, hre7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hbody (k := 65) (by decide) he6) he6 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
      have hme7_eq : e7.mem = u1.mem := by rw [hme7, hme6, hme5, hme4, hme3, hme2, hme1]
      obtain ⟨u2, ru2, hu2, hnt_u2, hm_u2, hneg_u2⟩ :=
        biNeg_spec (ret := bodyBase + 66) (euclidLib_biNeg hlib) hm.quotBufOk hm.quotBufOk.toRead (Or.inl rfl) (by omega) (pbody_ret_lt hlib_lt (by decide))
          (by rw [he7, ← Nat.add_assoc]) (by rw [hx1_e7, show bodyBase + 59 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = bodyBase + 66 by omega])
          (by rw [hre7 .x10 (by decide), hre6 .x10 (by decide), hre5 .x10 (by decide), hx10_e4, show rdW e3 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hme3, hme2, hme1], hf.h_quot])
          (by rw [hre7 .x11 (by decide), hre6 .x11 (by decide), hx11_e5, show rdW e4 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hme4, hme3, hme2, hme1], hf.h_quot])
          (by rw [hre7 .x12 (by decide), hx12_e6, hre5 .x21 (by decide), hre4 .x21 (by decide), hre3 .x21, hre2 .x21 (by decide), hre1 .x21 (by decide), hf.rx21])
      have hq_e7 : getS e7 (m.quotPtr c) c.L_z = ((ur.natAbs / um.natAbs : ℕ) : ℤ) := by
        have hu7 : getU e7 (m.quotPtr c) c.L_z = ur.natAbs / um.natAbs := (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hme7_eq]).trans hq_u1
        rw [getS_of_getU_nonneg hLz_pos (by rw [hu7]; exact hq_lt_pow), hu7]
      refine ⟨u2, ((GuardedRunsLe.of_exact ((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7)).thenDo ru2).mono (by omega) (by omega), hu2,
        fun reg hcs h1 => by
          have hne' : IsNotTemp reg ∧ reg ≠ .x5 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hnt_u2 reg hne'.1, hre7 reg h1, hre6 reg hne'.2.2.2.2, hre5 reg hne'.2.2.2.1, hre4 reg hne'.2.2.1, hre3 reg, hre2 reg hne'.2.1, hre1 reg hne'.2.1],
        (MemOnlyIn.of_mem_eq hme7_eq _ _).trans hm_u2, ?_⟩
      rw [truncQ_sign_val, ite_eq_left hdiff, ← hq_e7]
      exact getS_neg_of_biNeg hLz_pos hneg_u2 (by rw [hq_e7, Int.natAbs_natCast]; exact hq_lt_pow)
    · obtain ⟨u2, re3, hu2, hme3, hre3⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hbody (k := 61) (by decide) he2) he2 (by rw [hx5_sq, ite_eq_right hdiff, getReg_x0]) (pcAt_br bodyBase (by omega) (by decide) (by decide))
      have hmu2 : u2.mem = u1.mem := by rw [hme3, hme2, hme1]
      refine ⟨u2, (GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo re3)).mono (by omega) (by omega), hu2,
        fun reg hcs _ => by
          have h5 : reg ≠ .x5 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hre3 reg, hre2 reg h5, hre1 reg h5],
        MemOnlyIn.of_mem_eq hmu2 _ _, ?_⟩
      have hu2_q : getU u2 (m.quotPtr c) c.L_z = ur.natAbs / um.natAbs := (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmu2]).trans hq_u1
      rw [truncQ_sign_val, ite_eq_right hdiff, getS_of_getU_nonneg hLz_pos (by rw [hu2_q]; exact hq_lt_pow), hu2_q]
  obtain ⟨u2, ru2, hu2, hcs_u2, hm_u2, hq_u2⟩ := hcore
  have hm_body : MemExcept u1 u2 (m.ModBody c) :=
    MemExcept.of_memOnlyIn hm_u2 fun _ h1 h2 => scratch_tail_in_modBody (by unfold EuclidMem.quotPtr; omega) (by unfold EuclidMem.quotPtr EuclidCfg.scratchWords; omega) h1 h2
  exact ⟨u2, ru2, hu2,
    hf.preserve hc hm (fun reg hr => hcs_u2 reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hm_body,
    ⟨(hcs_u2 .x23 (by decide) (by decide)).trans hir.rx23, (hcs_u2 .x24 (by decide) (by decide)).trans hir.rx24,
     (hcs_u2 .x25 (by decide) (by decide)).trans hir.rx25, (hcs_u2 .x26 (by decide) (by decide)).trans hir.rx26,
     (hcs_u2 .x27 (by decide) (by decide)).trans hir.rx27⟩,
    hm_body,
    readBasisMat_eq_of_not_B hm (memExcept_range_of_onlyIn hm_u2) (fun a ⟨ha1, ha2⟩ ⟨q1, q2⟩ => by
      have hdisj := hm.hdisj_bs; unfold EuclidMem.quotPtr EuclidCfg.scratchWords at *; rcases hdisj with h | h <;> omega),
    readUBlock_eq_of_not_U hm (memExcept_range_of_onlyIn hm_u2) (fun a ⟨ha1, ha2⟩ ⟨q1, q2⟩ => by
      have hdisj := hm.hdisj_us; unfold EuclidMem.quotPtr EuclidCfg.scratchWords at *; rcases hdisj with h | h <;> omega),
    hq_u2⟩

/-- Full truncating division step (instrs 43..70): `u[r] %= u[r-1]`, `B[a+r-1] += q * B[a+r]`, goto 16. -/
theorem primal_do_div_step {regions : MemoryRegions} {image : Image}
    {bodyBase r : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 st : State}
    {B0 : IntMat c.n} {z0 : Fin c.k → ℤ} {Phi0 : ℕ}
    (hbody : SliceAt image bodyBase primalEuclidBodyCode)
    (hlib : SliceAt image (bodyBase + PRIMAL_LIB_OFF) euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hr1 : 1 ≤ r) (hrk : r < c.k)
    (hlib_lt : 0x1000 + 4 * (bodyBase + PRIMAL_LIB_OFF + 384) < 2 ^ 64)
    (huz_fit : uMax z0 < 2 ^ (64 * c.L_z - 1))
    (hphi_fit : Phi0 < 2 ^ (64 * c.L_B - 1))
    (hpc : st.pc = pcAt (bodyBase + 43))
    (hf : EuclidFrameOk s0 st c m) (hir : PrimalInnerRegs st c m r)
    (halg : PrimalAlgInv hc B0 z0 Phi0 st m r)
    (hum_nz : readUBlock st c m ⟨r - 1, by omega⟩ ≠ 0)
    (hle : (readUBlock st c m ⟨r - 1, by omega⟩).natAbs ≤ (readUBlock st c m ⟨r, hrk⟩).natAbs)
    (habsA : getU st m.absAPtr c.L_z = (readUBlock st c m ⟨r, hrk⟩).natAbs)
    (habsB : getU st (m.absBPtr c) c.L_z = (readUBlock st c m ⟨r - 1, by omega⟩).natAbs)
    (hflags : rdW st (m.scratch_ptr + 184) =
      let sr : BitVec 64 := if decide (readUBlock st c m ⟨r, hrk⟩ < 0) then 1#64 else 0#64
      let sm : BitVec 64 := if decide (readUBlock st c m ⟨r - 1, by omega⟩ < 0) then 1#64 else 0#64
      (sr <<< (1 : BitVec 6).toNat) ||| (sr ^^^ sm)) :
    let rf : Fin c.k := ⟨r, hrk⟩
    let rmf : Fin c.k := ⟨r - 1, by omega⟩
    let q := truncQ (readUBlock st c m rf) (readUBlock st c m rmf)
    let cyc := 36 + (14 + 12 * c.L_z + 64 * c.L_z * (51 + 36 * c.L_z)) + 2 * (4 + 11 * c.L_z) + euclidRowAddmulCyc c
    ∃ st' : State, GuardedRunsLe regions image st st' cyc cyc ∧
      st'.pc = pcAt (bodyBase + 16) ∧
      EuclidFrameOk s0 st' c m ∧ PrimalInnerRegs st' c m r ∧
      MemExcept st st' (m.ModBody c) ∧
      PrimalAlgInv hc B0 z0 Phi0 st' m r ∧
      readUBlock st' c m = elemAddMul rf rmf (-q) *ᵥ readUBlock st c m := by
  dsimp only
  obtain ⟨W, ha⟩ := halg
  set rf : Fin c.k := ⟨r, hrk⟩
  set rmf : Fin c.k := ⟨r - 1, by omega⟩
  set q := truncQ (readUBlock st c m rf) (readUBlock st c m rmf)
  have hne : rmf ≠ rf := fun h => by have := congrArg Fin.val h; dsimp only [rmf, rf] at this; omega
  have hrm_lt : r - 1 < c.k := by omega
  have hsr := hm.hscratch.toRead
  obtain ⟨u1, ru1, hu1, hf_u1, hir_u1, hm_u1, hB_u1, hU_u1, hq_u1, hfl_u1⟩ :=
    primal_div_rem_update hbody hlib hc hm hr1 hrk hlib_lt hpc hf hir
      (lt_of_le_of_lt (ha.hu_le rf) huz_fit) hum_nz hle habsA habsB hflags
  obtain ⟨u2, ru2, hu2, hf_u2, hir_u2, hm_u2, hB_u2, hU_u2, hq_u2⟩ :=
    primal_div_quot_sign hbody hlib hc hm hlib_lt (lt_of_le_of_lt (ha.hu_le rf) huz_fit) hu1 hf_u1 hir_u1 hq_u1 (hfl_u1.trans hflags)
  have hB_u2_st : readBasisMat u2 c m = readBasisMat st c m := hB_u2.trans hB_u1
  have hU_u2_st : readUBlock u2 c m = elemAddMul rf rmf (-q) *ᵥ readUBlock st c m := hU_u2.trans hU_u1
  obtain ⟨c1, rc1, hc1, hmc1, hx10_1, hrc1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 66) (by decide) hu2) hu2 (by decide)
  obtain ⟨c2, rc2, hc2, hmc2, hx11_2, hrc2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 67) (by decide) hc1) hc1 (by decide)
  obtain ⟨c3, rc3, hc3, hmc3, hx12_3, hrc3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hbody (k := 68) (by decide) hc2) hc2 hsr (i := 18) (by unfold EuclidCfg.scratchWords; omega) (by rw [hrc2 .x8 (by decide), hrc1 .x8 (by decide), hf_u2.rx8]; exact bv64_slot_addr m.scratch_ptr 18 (by decide)) (by decide)
  obtain ⟨c4, rc4, hc4, hmc4, hx1_4, hrc4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hbody (k := 69) (by decide) hc3) hc3 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
  have hmc4_eq : c4.mem = u2.mem := by rw [hmc4, hmc3, hmc2, hmc1]
  have hf_c4 : EuclidFrameOk s0 c4 c m := hf_u2.preserve hc hm (fun reg hr => by
    have hne' : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hrc4 reg hne'.1, hrc3 reg hne'.2.2.2, hrc2 reg hne'.2.2.1, hrc1 reg hne'.2.1]) (MemExcept.of_mem_eq hmc4_eq _)
  have hphi_step := primalPhi_elemAddMul_le hc.hak (readBasisMat st c m) (readUBlock st c m) hne hum_nz hle
  have hq_c4 : getS c4 (m.quotPtr c) c.L_z = q := (getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmc4_eq]).trans hq_u2
  have hB_c4 : readBasisMat c4 c m = readBasisMat st c m :=
    (by ext i col; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmc4_eq] : readBasisMat c4 c m = readBasisMat u2 c m).trans hB_u2_st
  have hcol_entry : ∀ (rr : Fin c.k) (col : Nat) (hcol : col < c.n),
      getS c4 (m.bRowPtr c rr.val + 8 * col * c.L_B) c.L_B = readBasisMat st c m ⟨c.a + rr.val, by have := hc.hak; omega⟩ ⟨col, hcol⟩ := by
    intro rr col hcol; rw [← hB_c4]; unfold readBasisMat; dsimp only; rw [bRowPtr_eq_entry]
  have hprod_ok : ∀ col, col < c.n → (getS c4 (m.quotPtr c) c.L_z * getS c4 (m.bRowPtr c r + 8 * col * c.L_B) c.L_B).natAbs < 2 ^ (64 * c.L_B - 1) := by
    intro col hcol; rw [hq_c4, hcol_entry rf col hcol, Int.natAbs_mul]
    exact lt_of_le_of_lt ((Nat.mul_le_mul_left _ (natAbs_le_rowMax _ _ _)).trans (hphi_step.2.1.trans ha.hphi)) hphi_fit
  have hsum_ok : ∀ col, col < c.n → (getS c4 (m.bRowPtr c (r - 1) + 8 * col * c.L_B) c.L_B +
      getS c4 (m.quotPtr c) c.L_z * getS c4 (m.bRowPtr c r + 8 * col * c.L_B) c.L_B).natAbs < 2 ^ (64 * c.L_B - 1) := by
    intro col hcol; rw [hq_c4, hcol_entry rmf col hcol, hcol_entry rf col hcol]
    have h1 := Int.natAbs_add_le (readBasisMat st c m ⟨c.a + rmf.val, by have := hc.hak; omega⟩ ⟨col, hcol⟩)
      (q * readBasisMat st c m ⟨c.a + rf.val, by have := hc.hak; omega⟩ ⟨col, hcol⟩)
    rw [Int.natAbs_mul] at h1
    have h2 := natAbs_le_rowMax (readBasisMat st c m) ⟨c.a + rmf.val, by have := hc.hak; omega⟩ ⟨col, hcol⟩
    have h3 := Nat.mul_le_mul_left q.natAbs (natAbs_le_rowMax (readBasisMat st c m) ⟨c.a + rf.val, by have := hc.hak; omega⟩ ⟨col, hcol⟩)
    have h4 : rowMax (readBasisMat st c m) ⟨c.a + rmf.val, by have := hc.hak; omega⟩ +
        q.natAbs * rowMax (readBasisMat st c m) ⟨c.a + rf.val, by have := hc.hak; omega⟩ ≤ Phi0 := hphi_step.2.2.trans ha.hphi
    omega
  obtain ⟨c5, rc5, hc5, hcs_c5, hm_c5, hadd_c5⟩ :=
    euclidRowAddmul_spec (ret := bodyBase + 70) (r_dst := r - 1) (r_src := r) hlib hc hm hrm_lt hrk (by omega) hf_c4 hlib_lt
      (pbody_ret_lt hlib_lt (by decide)) (by rw [hc4, ← Nat.add_assoc])
      (by rw [hx1_4, show bodyBase + 66 + 1 + 1 + 1 + 1 = bodyBase + 70 by omega])
      (by rw [hrc4 .x10 (by decide), hrc3 .x10 (by decide), hrc2 .x10 (by decide), hx10_1, hir_u2.rx27])
      (by rw [hrc4 .x11 (by decide), hrc3 .x11 (by decide), hx11_2, hrc1 .x26 (by decide), hir_u2.rx26])
      (by rw [hrc4 .x12 (by decide), hx12_3, show rdW c2 _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [hmc2, hmc1], hf_u2.h_quot])
      hprod_ok hsum_ok
  obtain ⟨sf, r6, hpf, hmf, hrf⟩ := step_j_ex (regions := regions) (fetch_of_slice hbody (k := 70) (by decide) hc5) hc5
    (pcAt_jl bodyBase (by omega) (by decide) (by decide))
  have hm_u2_sf : MemExcept u2 sf (m.ModBody c) :=
    ((MemExcept.of_mem_eq hmc4_eq _).trans (hm_c5.mono fun _ h => m.modAddmul_imp_modBody hc hrm_lt h)).trans (MemExcept.of_mem_eq hmf _)
  have hm_tot : MemExcept st sf (m.ModBody c) := (hm_u1.trans hm_u2).trans hm_u2_sf
  have hcs_sf : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → sf.getReg reg = u2.getReg reg := fun reg hcs h1 => by
    have hne' : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hrf reg, hcs_c5 reg hcs, hrc4 reg h1, hrc3 reg hne'.2.2, hrc2 reg hne'.2.1, hrc1 reg hne'.1]
  have hB_f : readBasisMat sf c m = embedBlock c.a c.k hc.hak (elemAddMul rmf rf q) * readBasisMat st c m := by
    have hsf5 : readBasisMat sf c m = readBasisMat c5 c m := by ext i col; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf]
    rw [hsf5, ← hB_c4]
    exact readBasisMat_elemAddMul hc hm rmf rf hne q hm_c5 (fun col hcol => by rw [← hq_c4]; exact hadd_c5 col hcol)
  have hU_f : readUBlock sf c m = elemAddMul rf rmf (-q) *ᵥ readUBlock st c m := by
    have hsf5 : readUBlock sf c m = readUBlock c5 c m := by ext t; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf]
    rw [hsf5, ← hU_u2_st]
    exact readUBlock_eq_of_not_U hm ((MemExcept.of_mem_eq hmc4_eq _).trans hm_c5) fun a ⟨ha1, ha2⟩ => by
      have hb := bRowPtr_bounds hc (m := m) hrm_lt; have hdbu := hm.hdisj_bu; have hdus := hm.hdisj_us
      unfold EuclidMem.ModAddmul EuclidMem.tmpAPtr EuclidMem.prodPtr EuclidCfg.scratchWords at *
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases hdbu with h | h <;> omega
      · rcases hdus with h | h <;> omega
      · rcases hdus with h | h <;> omega
  have hrun := (((ru1.thenDo ru2).thenDo (GuardedRunsLe.of_exact (((rc1.thenDo rc2).thenDo rc3).thenDo rc4))).thenDo rc5).thenDo (GuardedRunsLe.of_exact r6)
  refine ⟨sf, hrun.mono (by omega) (by omega), hpf,
    hf_u2.preserve hc hm (fun reg hr => hcs_sf reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hm_u2_sf,
    ⟨(hcs_sf .x23 (by decide) (by decide)).trans hir_u2.rx23, (hcs_sf .x24 (by decide) (by decide)).trans hir_u2.rx24,
     (hcs_sf .x25 (by decide) (by decide)).trans hir_u2.rx25, (hcs_sf .x26 (by decide) (by decide)).trans hir_u2.rx26,
     (hcs_sf .x27 (by decide) (by decide)).trans hir_u2.rx27⟩,
    hm_tot, ⟨elemAddMul rmf rf q * W,
      by rw [Matrix.det_mul, abs_mul, elemAddMul_abs_det hne, ha.hW, one_mul],
      by rw [hB_f, ha.hB, embedBlock_mul, Matrix.mul_assoc],
      by rw [hU_f, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc Wᵀ, elemAddMul_transpose_mul_inv hne q, Matrix.mul_one, ha.hWt],
      fun t ht => by
        have hnt : t ≠ rf := fun h => by subst h; dsimp only [rf] at ht; omega
        rw [hU_f, elemAddMul_mulVec hne.symm, ite_eq_right hnt]; exact ha.hzero t ht,
      by rw [hB_f, hU_f]; exact hphi_step.1.trans ha.hphi,
      by rw [hB_f]; refine Finset.sup_le fun t _ => ?_
         by_cases htd : t = rmf
         · subst htd; exact (rowMax_elemAddMul_mul_eq hc.hak _ hne q).trans (hphi_step.2.2.trans ha.hphi)
         · rw [rowMax_elemAddMul_mul_ne hc.hak _ hne htd q]; exact (rowMax_le_blockMax _ hc.hak t).trans ha.hbm,
      fun t => by
        rw [hU_f, elemAddMul_mulVec hne.symm]
        by_cases htf : t = rf
        · subst htf; rw [ite_eq_left rfl]
          have hts := truncQ_spec hum_nz hle
          have hrew : readUBlock st c m rf + -q * readUBlock st c m rmf = readUBlock st c m rf - q * readUBlock st c m rmf := by ring
          rw [hrew, hts.2.1]; exact (Nat.le_of_lt (Nat.mod_lt _ (Int.natAbs_pos.mpr hum_nz))).trans (ha.hu_le rmf)
        · rw [ite_eq_right htf]; exact ha.hu_le t⟩, hU_f⟩

end Compressor.Adapters
