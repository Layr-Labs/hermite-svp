import RiscvCandidate.MulFast7e

/-!
Eighth `mul64` fast path (four words by four words), columns 4..7 at 3445..3528, each stored
as two 32-bit limbs, then the branch-free length 13..16 and the return.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400
def ffRInstructions : List Instr :=
  [.MULHU .x12 .x3 .x14, .ADD .x12 .x12 .x11, .SLTU .x11 .x12 .x11, .MULHU .x13 .x4 .x9,
   .ADD .x12 .x12 .x13, .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .MULHU .x13 .x5 .x8,
   .ADD .x12 .x12 .x13, .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .MULHU .x13 .x6 .x7,
   .ADD .x12 .x12 .x13, .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .MUL .x13 .x4 .x14,
   .ADD .x12 .x12 .x13, .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .MUL .x13 .x5 .x9,
   .ADD .x12 .x12 .x13, .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .MUL .x13 .x6 .x8,
   .ADD .x12 .x12 .x13, .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .AND .x13 .x12 .x15,
   .SD .x10 .x13 80, .SRLI .x13 .x12 32, .SD .x10 .x13 88, .MULHU .x12 .x4 .x14,
   .ADD .x12 .x12 .x11, .SLTU .x11 .x12 .x11, .MULHU .x13 .x5 .x9, .ADD .x12 .x12 .x13,
   .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .MULHU .x13 .x6 .x8, .ADD .x12 .x12 .x13,
   .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .MUL .x13 .x5 .x14, .ADD .x12 .x12 .x13,
   .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .MUL .x13 .x6 .x9, .ADD .x12 .x12 .x13,
   .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .AND .x13 .x12 .x15, .SD .x10 .x13 96,
   .SRLI .x13 .x12 32, .SD .x10 .x13 104, .MULHU .x12 .x5 .x14, .ADD .x12 .x12 .x11,
   .SLTU .x11 .x12 .x11, .MULHU .x13 .x6 .x9, .ADD .x12 .x12 .x13, .SLTU .x13 .x12 .x13,
   .ADD .x11 .x11 .x13, .MUL .x13 .x6 .x14, .ADD .x12 .x12 .x13, .SLTU .x13 .x12 .x13,
   .ADD .x11 .x11 .x13, .AND .x13 .x12 .x15, .SD .x10 .x13 112, .SRLI .x3 .x12 32,
   .SD .x10 .x3 120, .MULHU .x12 .x6 .x14, .ADD .x12 .x12 .x11, .AND .x13 .x12 .x15,
   .SD .x10 .x13 128, .SRLI .x4 .x12 32, .SD .x10 .x4 136, .OR .x3 .x3 .x12,
   .SLTU .x3 .x0 .x3, .SLTU .x13 .x0 .x12, .SLTU .x4 .x0 .x4, .ADD .x3 .x3 .x13,
   .ADD .x3 .x3 .x4, .ADDI .x3 .x3 13, .SD .x10 .x3 8, .JALR .x0 .x1 0]
def ffREnd (state : State) : State := ffRInstructions.foldl execInstrBr state

theorem ffRCycles : pathCycles ffRInstructions = 132 := by decide

set_option maxRecDepth 100000 in
theorem ffREnd_fields (state : State) (D a0 a1 a2 a3 b0 b1 b2 b3 c : BitVec 64) (r10 : state.getReg .x10 = D)
    (r11 : state.getReg .x11 = c) (r15 : state.getReg .x15 = BitVec.ofNat 64 (2 ^ 32 - 1))
    (r3 : state.getReg .x3 = a0) (r4 : state.getReg .x4 = a1) (r5 : state.getReg .x5 = a2)
    (r6 : state.getReg .x6 = a3) (r7 : state.getReg .x7 = b0) (r8 : state.getReg .x8 = b1)
    (r9 : state.getReg .x9 = b2) (r14 : state.getReg .x14 = b3) :
    (ffREnd state).pc = state.getReg .x1 &&& ~~~(1#64) ∧
    (∀ address, (ffREnd state).getMem address =
      if address = D + 8#64 then ffLenE (fW6 a0 a1 a2 a3 b0 b1 b2 b3 c) (fW7 a0 a1 a2 a3 b0 b1 b2 b3 c)
      else if address = D + 136#64 then BitVec.ofNat 64 ((fW7 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat / 2 ^ 32)
      else if address = D + 128#64 then BitVec.ofNat 64 ((fW7 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat % 2 ^ 32)
      else if address = D + 120#64 then BitVec.ofNat 64 ((fW6 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat / 2 ^ 32)
      else if address = D + 112#64 then BitVec.ofNat 64 ((fW6 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat % 2 ^ 32)
      else if address = D + 104#64 then BitVec.ofNat 64 ((fW5 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat / 2 ^ 32)
      else if address = D + 96#64 then BitVec.ofNat 64 ((fW5 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat % 2 ^ 32)
      else if address = D + 88#64 then BitVec.ofNat 64 ((fW4 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat / 2 ^ 32)
      else if address = D + 80#64 then BitVec.ofNat 64 ((fW4 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat % 2 ^ 32)
      else state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
      (ffREnd state).getReg reg = state.getReg reg) := by
  simp only [ffREnd, ffRInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, ext0k, ext8k, ext80k, ext88k, ext96k, ext104k, ext112k, ext120k, ext128k, ext136k, BitVec.add_zero, reg_zero, r10, r11, r15, r3, r4, r5, r6, r7, r8, r9, r14, fshr32, fand_mask]
  refine ⟨by first | trivial | rfl, fun address => ?_, ?_⟩
  · unfold ffLenE fW7 fC6 fW6 fC5 fW5 fT5 fC4 fW4 fT4 colW colC; simp only [accW, accC]; unfold bit; rfl
  · intro reg h3 h4 h11 h12 h13
    by_cases h0 : reg = .x0
    · rw [if_pos h0, h0, reg_zero]; rfl
    · simp only [h0, h3, h4, h11, h12, h13, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem run_ffR (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3445)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (ffREnd state) 84 132 := by
  have h := run_pathPriced ffRInstructions
    [3445,3446,3447,3448,3449,3450,3451,3452,3453,3454,3455,3456,3457,3458,3459,3460,3461,3462,3463,3464,3465,3466,3467,3468,3469,3470,3471,3472,3473,3474,3475,3476,3477,3478,3479,3480,3481,3482,3483,3484,3485,3486,3487,3488,3489,3490,3491,3492,3493,3494,3495,3496,3497,3498,3499,3500,3501,3502,3503,3504,3505,3506,3507,3508,3509,3510,3511,3512,3513,3514,3515,3516,3517,3518,3519,3520,3521,3522,3523,3524,3525,3526,3527,3528] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp only [ffRInstructions, List.take, List.foldl, xpc_ADD, xpc_AND, xpc_OR, xpc_XOR, xpc_SLTU, xpc_MUL, xpc_MULHU, xpc_ADDI, xpc_SLTIU, xpc_SLLI, xpc_SRLI, xpc_LD, xpc_SD, pc,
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
      · rfl
      · rfl
      · rfl
      · rfl
      · exact store_ok _ _ _ _ D 80 sD (by decide) (by decide) (by
          simp only [ffRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 88 sD (by decide) (by decide) (by
          simp only [ffRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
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
      · exact store_ok _ _ _ _ D 96 sD (by decide) (by decide) (by
          simp only [ffRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 104 sD (by decide) (by decide) (by
          simp only [ffRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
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
      · exact store_ok _ _ _ _ D 112 sD (by decide) (by decide) (by
          simp only [ffRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 120 sD (by decide) (by decide) (by
          simp only [ffRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · rfl
      · exact store_ok _ _ _ _ D 128 sD (by decide) (by decide) (by
          simp only [ffRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 136 sD (by decide) (by decide) (by
          simp only [ffRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact store_ok _ _ _ _ D 8 sD (by decide) (by decide) (by
          simp only [ffRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl)
  rwa [ffRCycles] at h

end HermiteSVP.RiscvCandidate.MulWide
