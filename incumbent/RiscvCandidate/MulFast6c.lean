import RiscvCandidate.MulFastBits

/-!
Sixth `mul64` fast path (three words by four words), columns 3..6 at 2975..3054, each stored
as two 32-bit limbs, then the branch-free length 11..14 and the return.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400

theorem ext64c : signExtend12 (64 : BitVec 12) = 64#64 := by decide
theorem ext72c : signExtend12 (72 : BitVec 12) = 72#64 := by decide
theorem ext80c : signExtend12 (80 : BitVec 12) = 80#64 := by decide
theorem ext88c : signExtend12 (88 : BitVec 12) = 88#64 := by decide
theorem ext96c : signExtend12 (96 : BitVec 12) = 96#64 := by decide
theorem ext104c : signExtend12 (104 : BitVec 12) = 104#64 := by decide
theorem ext112c : signExtend12 (112 : BitVec 12) = 112#64 := by decide
theorem ext120c : signExtend12 (120 : BitVec 12) = 120#64 := by decide

def tfT3 (a0 a1 a2 b0 b1 b2 b3 : BitVec 64) : List (BitVec 64) :=
  [rv64_mulhu a1 b1, rv64_mulhu a2 b0, a0 * b3, a1 * b2, a2 * b1]
def tfW3 (a0 a1 a2 b0 b1 b2 b3 c : BitVec 64) : BitVec 64 := colW (rv64_mulhu a0 b2) c (tfT3 a0 a1 a2 b0 b1 b2 b3)
def tfC3 (a0 a1 a2 b0 b1 b2 b3 c : BitVec 64) : BitVec 64 := colC (rv64_mulhu a0 b2) c (tfT3 a0 a1 a2 b0 b1 b2 b3)
def tfT4 (a1 a2 b1 b2 b3 : BitVec 64) : List (BitVec 64) :=
  [rv64_mulhu a1 b2, rv64_mulhu a2 b1, a1 * b3, a2 * b2]
def tfW4 (a0 a1 a2 b0 b1 b2 b3 c : BitVec 64) : BitVec 64 :=
  colW (rv64_mulhu a0 b3) (tfC3 a0 a1 a2 b0 b1 b2 b3 c) (tfT4 a1 a2 b1 b2 b3)
def tfC4 (a0 a1 a2 b0 b1 b2 b3 c : BitVec 64) : BitVec 64 :=
  colC (rv64_mulhu a0 b3) (tfC3 a0 a1 a2 b0 b1 b2 b3 c) (tfT4 a1 a2 b1 b2 b3)
def tfW5 (a0 a1 a2 b0 b1 b2 b3 c : BitVec 64) : BitVec 64 :=
  colW (rv64_mulhu a1 b3) (tfC4 a0 a1 a2 b0 b1 b2 b3 c) [rv64_mulhu a2 b2, a2 * b3]
def tfC5 (a0 a1 a2 b0 b1 b2 b3 c : BitVec 64) : BitVec 64 :=
  colC (rv64_mulhu a1 b3) (tfC4 a0 a1 a2 b0 b1 b2 b3 c) [rv64_mulhu a2 b2, a2 * b3]
def tfW6 (a0 a1 a2 b0 b1 b2 b3 c : BitVec 64) : BitVec 64 :=
  rv64_mulhu a2 b3 + tfC5 a0 a1 a2 b0 b1 b2 b3 c

/-- The length the tail computes from the top two words. -/
def tfLenE (w5 w6 : BitVec 64) : BitVec 64 :=
  (((if (0#64).ult (BitVec.ofNat 64 (w5.toNat / 2 ^ 32) ||| w6) = true then (1 : BitVec 64) else 0) + (if (0#64).ult (w6) = true then (1 : BitVec 64) else 0)) + (if (0#64).ult (BitVec.ofNat 64 (w6.toNat / 2 ^ 32)) = true then (1 : BitVec 64) else 0)) + signExtend12 11

def tfRInstructions : List Instr :=
  [.MULHU .x12 .x3 .x8, .ADD .x12 .x12 .x11, .SLTU .x11 .x12 .x11, .MULHU .x13 .x4 .x7,
   .ADD .x12 .x12 .x13, .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .MULHU .x13 .x5 .x6,
   .ADD .x12 .x12 .x13, .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .MUL .x13 .x3 .x9,
   .ADD .x12 .x12 .x13, .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .MUL .x13 .x4 .x8,
   .ADD .x12 .x12 .x13, .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .MUL .x13 .x5 .x7,
   .ADD .x12 .x12 .x13, .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .AND .x13 .x12 .x15,
   .SD .x10 .x13 64, .SRLI .x13 .x12 32, .SD .x10 .x13 72, .MULHU .x12 .x3 .x9,
   .ADD .x12 .x12 .x11, .SLTU .x11 .x12 .x11, .MULHU .x13 .x4 .x8, .ADD .x12 .x12 .x13,
   .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .MULHU .x13 .x5 .x7, .ADD .x12 .x12 .x13,
   .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .MUL .x13 .x4 .x9, .ADD .x12 .x12 .x13,
   .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .MUL .x13 .x5 .x8, .ADD .x12 .x12 .x13,
   .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .AND .x13 .x12 .x15, .SD .x10 .x13 80,
   .SRLI .x13 .x12 32, .SD .x10 .x13 88, .MULHU .x12 .x4 .x9, .ADD .x12 .x12 .x11,
   .SLTU .x11 .x12 .x11, .MULHU .x13 .x5 .x8, .ADD .x12 .x12 .x13, .SLTU .x14 .x12 .x13,
   .ADD .x11 .x11 .x14, .MUL .x13 .x5 .x9, .ADD .x12 .x12 .x13, .SLTU .x14 .x12 .x13,
   .ADD .x11 .x11 .x14, .AND .x13 .x12 .x15, .SD .x10 .x13 96, .SRLI .x3 .x12 32,
   .SD .x10 .x3 104, .MULHU .x12 .x5 .x9, .ADD .x12 .x12 .x11, .AND .x13 .x12 .x15,
   .SD .x10 .x13 112, .SRLI .x4 .x12 32, .SD .x10 .x4 120, .OR .x3 .x3 .x12,
   .SLTU .x3 .x0 .x3, .SLTU .x13 .x0 .x12, .SLTU .x4 .x0 .x4, .ADD .x3 .x3 .x13,
   .ADD .x3 .x3 .x4, .ADDI .x3 .x3 11, .SD .x10 .x3 8, .JALR .x0 .x1 0]
def tfREnd (state : State) : State := tfRInstructions.foldl execInstrBr state

theorem tfRCycles : pathCycles tfRInstructions = 125 := by decide

set_option maxRecDepth 100000 in
theorem tfREnd_fields (state : State) (D a0 a1 a2 b0 b1 b2 b3 c : BitVec 64) (r10 : state.getReg .x10 = D)
    (r11 : state.getReg .x11 = c) (r15 : state.getReg .x15 = BitVec.ofNat 64 (2 ^ 32 - 1))
    (r3 : state.getReg .x3 = a0) (r4 : state.getReg .x4 = a1) (r5 : state.getReg .x5 = a2)
    (r6 : state.getReg .x6 = b0) (r7 : state.getReg .x7 = b1) (r8 : state.getReg .x8 = b2)
    (r9 : state.getReg .x9 = b3) :
    (tfREnd state).pc = state.getReg .x1 &&& ~~~(1#64) ∧
    (∀ address, (tfREnd state).getMem address =
      if address = D + 8#64 then tfLenE (tfW5 a0 a1 a2 b0 b1 b2 b3 c) (tfW6 a0 a1 a2 b0 b1 b2 b3 c)
      else if address = D + 120#64 then BitVec.ofNat 64 ((tfW6 a0 a1 a2 b0 b1 b2 b3 c).toNat / 2 ^ 32)
      else if address = D + 112#64 then BitVec.ofNat 64 ((tfW6 a0 a1 a2 b0 b1 b2 b3 c).toNat % 2 ^ 32)
      else if address = D + 104#64 then BitVec.ofNat 64 ((tfW5 a0 a1 a2 b0 b1 b2 b3 c).toNat / 2 ^ 32)
      else if address = D + 96#64 then BitVec.ofNat 64 ((tfW5 a0 a1 a2 b0 b1 b2 b3 c).toNat % 2 ^ 32)
      else if address = D + 88#64 then BitVec.ofNat 64 ((tfW4 a0 a1 a2 b0 b1 b2 b3 c).toNat / 2 ^ 32)
      else if address = D + 80#64 then BitVec.ofNat 64 ((tfW4 a0 a1 a2 b0 b1 b2 b3 c).toNat % 2 ^ 32)
      else if address = D + 72#64 then BitVec.ofNat 64 ((tfW3 a0 a1 a2 b0 b1 b2 b3 c).toNat / 2 ^ 32)
      else if address = D + 64#64 then BitVec.ofNat 64 ((tfW3 a0 a1 a2 b0 b1 b2 b3 c).toNat % 2 ^ 32)
      else state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
      (tfREnd state).getReg reg = state.getReg reg) := by
  simp only [tfREnd, tfRInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, ext0, ext16, ext24f, ext32f, ext40f, ext64c, ext72c, ext80c, ext88c, ext96c, ext104c, ext112c, ext120c, ext8, BitVec.add_zero, reg_zero, r10, r11, r15, r3, r4, r5, r6, r7, r8, r9, fshr32, fand_mask]
  refine ⟨by first | trivial | rfl, fun address => ?_, ?_⟩
  · unfold tfLenE tfW6 tfC5 tfW5 tfC4 tfW4 tfT4 tfC3 tfW3 tfT3 colW colC; simp only [accW, accC]; unfold bit; rfl
  · intro reg h3 h4 h11 h12 h13 h14
    by_cases h0 : reg = .x0
    · rw [if_pos h0, h0, reg_zero]; rfl
    · simp only [h0, h3, h4, h11, h12, h13, h14, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem run_tfR (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2975)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (tfREnd state) 80 125 := by
  have h := run_pathPriced tfRInstructions
    [2975,2976,2977,2978,2979,2980,2981,2982,2983,2984,2985,2986,2987,2988,2989,2990,2991,2992,2993,2994,2995,2996,2997,2998,2999,3000,3001,3002,3003,3004,3005,3006,3007,3008,3009,3010,3011,3012,3013,3014,3015,3016,3017,3018,3019,3020,3021,3022,3023,3024,3025,3026,3027,3028,3029,3030,3031,3032,3033,3034,3035,3036,3037,3038,3039,3040,3041,3042,3043,3044,3045,3046,3047,3048,3049,3050,3051,3052,3053,3054] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp only [tfRInstructions, List.take, List.foldl, xpc_ADD, xpc_AND, xpc_OR, xpc_XOR, xpc_SLTU, xpc_MUL, xpc_MULHU, xpc_ADDI, xpc_SLTIU, xpc_SLLI, xpc_SRLI, xpc_LD, xpc_SD, pc,
        List.getElem_cons_succ, List.getElem_cons_zero] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact store_ok _ _ _ _ D 64 sD (by decide) (by decide) (by
          simp only [tfRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 72 sD (by decide) (by decide) (by
          simp only [tfRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact store_ok _ _ _ _ D 80 sD (by decide) (by decide) (by
          simp only [tfRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 88 sD (by decide) (by decide) (by
          simp only [tfRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact store_ok _ _ _ _ D 96 sD (by decide) (by decide) (by
          simp only [tfRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 104 sD (by decide) (by decide) (by
          simp only [tfRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · rfl
      · exact store_ok _ _ _ _ D 112 sD (by decide) (by decide) (by
          simp only [tfRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 120 sD (by decide) (by decide) (by
          simp only [tfRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact store_ok _ _ _ _ D 8 sD (by decide) (by decide) (by
          simp only [tfRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl)
  rwa [tfRCycles] at h

end HermiteSVP.RiscvCandidate.MulWide
