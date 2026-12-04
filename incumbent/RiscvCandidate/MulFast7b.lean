import RiscvCandidate.MulFast7e

/-!
Eighth `mul64` fast path (four words by four words), columns 0..3 at 3371..3444: the sign
word, the 32-bit mask, and the lowest four product columns, each stored as two 32-bit limbs.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400
def ffQInstructions : List Instr :=
  [.SD .x10 .x15 0, .ADDI .x15 .x0 (BitVec.ofInt 12 (-1)), .SRLI .x15 .x15 32, .MUL .x12 .x3 .x7,
   .AND .x13 .x12 .x15, .SD .x10 .x13 16, .SRLI .x13 .x12 32, .SD .x10 .x13 24,
   .MULHU .x12 .x3 .x7, .MUL .x13 .x3 .x8, .ADD .x12 .x12 .x13, .SLTU .x11 .x12 .x13,
   .MUL .x13 .x4 .x7, .ADD .x12 .x12 .x13, .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13,
   .AND .x13 .x12 .x15, .SD .x10 .x13 32, .SRLI .x13 .x12 32, .SD .x10 .x13 40,
   .MULHU .x12 .x3 .x8, .ADD .x12 .x12 .x11, .SLTU .x11 .x12 .x11, .MULHU .x13 .x4 .x7,
   .ADD .x12 .x12 .x13, .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .MUL .x13 .x3 .x9,
   .ADD .x12 .x12 .x13, .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .MUL .x13 .x4 .x8,
   .ADD .x12 .x12 .x13, .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .MUL .x13 .x5 .x7,
   .ADD .x12 .x12 .x13, .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .AND .x13 .x12 .x15,
   .SD .x10 .x13 48, .SRLI .x13 .x12 32, .SD .x10 .x13 56, .MULHU .x12 .x3 .x9,
   .ADD .x12 .x12 .x11, .SLTU .x11 .x12 .x11, .MULHU .x13 .x4 .x8, .ADD .x12 .x12 .x13,
   .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .MULHU .x13 .x5 .x7, .ADD .x12 .x12 .x13,
   .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .MUL .x13 .x3 .x14, .ADD .x12 .x12 .x13,
   .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .MUL .x13 .x4 .x9, .ADD .x12 .x12 .x13,
   .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .MUL .x13 .x5 .x8, .ADD .x12 .x12 .x13,
   .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .MUL .x13 .x6 .x7, .ADD .x12 .x12 .x13,
   .SLTU .x13 .x12 .x13, .ADD .x11 .x11 .x13, .AND .x13 .x12 .x15, .SD .x10 .x13 64,
   .SRLI .x13 .x12 32, .SD .x10 .x13 72]
def ffQEnd (state : State) : State := ffQInstructions.foldl execInstrBr state

theorem ffQCycles : pathCycles ffQInstructions = 122 := by decide

set_option maxRecDepth 100000 in
theorem ffQEnd_fields (state : State) (D S a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (r10 : state.getReg .x10 = D)
    (r15 : state.getReg .x15 = S)
    (r3 : state.getReg .x3 = a0) (r4 : state.getReg .x4 = a1) (r5 : state.getReg .x5 = a2)
    (r6 : state.getReg .x6 = a3) (r7 : state.getReg .x7 = b0) (r8 : state.getReg .x8 = b1)
    (r9 : state.getReg .x9 = b2) (r14 : state.getReg .x14 = b3) :
    (ffQEnd state).getReg .x11 = fC3 a0 a1 a2 a3 b0 b1 b2 b3 ∧
    (ffQEnd state).getReg .x15 = BitVec.ofNat 64 (2 ^ 32 - 1) ∧
    (ffQEnd state).pc = state.pc + 296#64 ∧
    (∀ address, (ffQEnd state).getMem address =
      if address = D + 72#64 then BitVec.ofNat 64 ((fW3 a0 a1 a2 a3 b0 b1 b2 b3).toNat / 2 ^ 32)
      else if address = D + 64#64 then BitVec.ofNat 64 ((fW3 a0 a1 a2 a3 b0 b1 b2 b3).toNat % 2 ^ 32)
      else if address = D + 56#64 then BitVec.ofNat 64 ((fW2 a0 a1 a2 b0 b1 b2).toNat / 2 ^ 32)
      else if address = D + 48#64 then BitVec.ofNat 64 ((fW2 a0 a1 a2 b0 b1 b2).toNat % 2 ^ 32)
      else if address = D + 40#64 then BitVec.ofNat 64 ((fW1 a0 a1 b0 b1).toNat / 2 ^ 32)
      else if address = D + 32#64 then BitVec.ofNat 64 ((fW1 a0 a1 b0 b1).toNat % 2 ^ 32)
      else if address = D + 24#64 then BitVec.ofNat 64 ((a0 * b0).toNat / 2 ^ 32)
      else if address = D + 16#64 then BitVec.ofNat 64 ((a0 * b0).toNat % 2 ^ 32)
      else if address = D then S else state.getMem address) ∧
    (∀ reg, reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x15 →
      (ffQEnd state).getReg reg = state.getReg reg) := by
  simp only [ffQEnd, ffQInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, ext0k, ext16k, ext24k, ext32k, ext40k, ext48k, ext56k, ext64k, ext72k, BitVec.add_zero, reg_zero, r10, r15, r3, r4, r5, r6, r7, r8, r9, r14, fmask_const, fmask_const', fshr32, fand_mask]
  refine ⟨?_, by first | trivial | rfl, by bv_omega, fun address => ?_, ?_⟩
  · unfold fC3 fT3 fC2 fT2 fC1 colC; simp only [accW, accC]; unfold bit; rfl
  · unfold fW3 fT3 fW2 fC2 fT2 fW1 fC1 colW colC; simp only [accW, accC]; unfold bit; rfl
  · intro reg h11 h12 h13 h15
    by_cases h0 : reg = .x0
    · rw [if_pos h0, h0, reg_zero]; rfl
    · simp only [h0, h11, h12, h13, h15, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem run_ffQ (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3371)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (ffQEnd state) 74 122 := by
  have h := run_pathPriced ffQInstructions
    [3371,3372,3373,3374,3375,3376,3377,3378,3379,3380,3381,3382,3383,3384,3385,3386,3387,3388,3389,3390,3391,3392,3393,3394,3395,3396,3397,3398,3399,3400,3401,3402,3403,3404,3405,3406,3407,3408,3409,3410,3411,3412,3413,3414,3415,3416,3417,3418,3419,3420,3421,3422,3423,3424,3425,3426,3427,3428,3429,3430,3431,3432,3433,3434,3435,3436,3437,3438,3439,3440,3441,3442,3443,3444] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp only [ffQInstructions, List.take, List.foldl, xpc_ADD, xpc_AND, xpc_OR, xpc_XOR, xpc_SLTU, xpc_MUL, xpc_MULHU, xpc_ADDI, xpc_SLTIU, xpc_SLLI, xpc_SRLI, xpc_LD, xpc_SD, pc,
        List.getElem_cons_succ, List.getElem_cons_zero] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · exact store_ok _ _ _ _ D 0 sD (by decide) (by decide) (by
          simp only [ffQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · rfl
      · rfl
      · exact store_ok _ _ _ _ D 16 sD (by decide) (by decide) (by
          simp only [ffQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 24 sD (by decide) (by decide) (by
          simp only [ffQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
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
      · exact store_ok _ _ _ _ D 32 sD (by decide) (by decide) (by
          simp only [ffQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 40 sD (by decide) (by decide) (by
          simp only [ffQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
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
      · exact store_ok _ _ _ _ D 48 sD (by decide) (by decide) (by
          simp only [ffQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 56 sD (by decide) (by decide) (by
          simp only [ffQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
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
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact store_ok _ _ _ _ D 64 sD (by decide) (by decide) (by
          simp only [ffQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 72 sD (by decide) (by decide) (by
          simp only [ffQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide))
  rwa [ffQCycles] at h

end HermiteSVP.RiscvCandidate.MulWide
