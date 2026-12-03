import RiscvCandidate.MulFastBits

/-!
Fifth `mul64` fast path, second product block 2832..2884: columns 3..5 of the 384-bit product,
each stored as two 32-bit limbs, then the branch-free length 9..12 and the return.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def ttT3 (a0 a1 a2 b0 b1 b2 : BitVec 64) : List (BitVec 64) :=
  [rv64_mulhu a1 b1, rv64_mulhu a2 b0, a1 * b2, a2 * b1]
def ttW3 (a0 a1 a2 b0 b1 b2 c : BitVec 64) : BitVec 64 :=
  colW (rv64_mulhu a0 b2) c (ttT3 a0 a1 a2 b0 b1 b2)
def ttC3 (a0 a1 a2 b0 b1 b2 c : BitVec 64) : BitVec 64 :=
  colC (rv64_mulhu a0 b2) c (ttT3 a0 a1 a2 b0 b1 b2)
def ttW4 (a0 a1 a2 b0 b1 b2 c : BitVec 64) : BitVec 64 :=
  colW (rv64_mulhu a1 b2) (ttC3 a0 a1 a2 b0 b1 b2 c) [rv64_mulhu a2 b1, a2 * b2]
def ttC4 (a0 a1 a2 b0 b1 b2 c : BitVec 64) : BitVec 64 :=
  colC (rv64_mulhu a1 b2) (ttC3 a0 a1 a2 b0 b1 b2 c) [rv64_mulhu a2 b1, a2 * b2]
def ttW5 (a0 a1 a2 b0 b1 b2 c : BitVec 64) : BitVec 64 :=
  rv64_mulhu a2 b2 + ttC4 a0 a1 a2 b0 b1 b2 c

def ttRInstructions : List Instr :=
  [.MULHU .x9 .x3 .x8, .ADD .x9 .x9 .x11, .SLTU .x11 .x9 .x11,
   .MULHU .x12 .x4 .x7, .ADD .x9 .x9 .x12, .SLTU .x13 .x9 .x12, .ADD .x11 .x11 .x13,
   .MULHU .x12 .x5 .x6, .ADD .x9 .x9 .x12, .SLTU .x13 .x9 .x12, .ADD .x11 .x11 .x13,
   .MUL .x12 .x4 .x8, .ADD .x9 .x9 .x12, .SLTU .x13 .x9 .x12, .ADD .x11 .x11 .x13,
   .MUL .x12 .x5 .x7, .ADD .x9 .x9 .x12, .SLTU .x13 .x9 .x12, .ADD .x11 .x11 .x13,
   .AND .x12 .x9 .x15, .SD .x10 .x12 64, .SRLI .x12 .x9 32, .SD .x10 .x12 72,
   .MULHU .x9 .x4 .x8, .ADD .x9 .x9 .x11, .SLTU .x11 .x9 .x11,
   .MULHU .x12 .x5 .x7, .ADD .x9 .x9 .x12, .SLTU .x13 .x9 .x12, .ADD .x11 .x11 .x13,
   .MUL .x12 .x5 .x8, .ADD .x9 .x9 .x12, .SLTU .x13 .x9 .x12, .ADD .x11 .x11 .x13,
   .AND .x12 .x9 .x15, .SD .x10 .x12 80, .SRLI .x14 .x9 32, .SD .x10 .x14 88,
   .MULHU .x9 .x5 .x8, .ADD .x9 .x9 .x11,
   .AND .x12 .x9 .x15, .SD .x10 .x12 96, .SRLI .x13 .x9 32, .SD .x10 .x13 104,
   .OR .x14 .x14 .x9, .SLTU .x14 .x0 .x14, .SLTU .x12 .x0 .x9, .SLTU .x13 .x0 .x13,
   .ADD .x14 .x14 .x12, .ADD .x14 .x14 .x13, .ADDI .x14 .x14 9, .SD .x10 .x14 8,
   .JALR .x0 .x1 0]
def ttREnd (state : State) : State := ttRInstructions.foldl execInstrBr state

theorem ttRCycles : pathCycles ttRInstructions = 80 := by decide

theorem ext64h : signExtend12 (64 : BitVec 12) = 64#64 := by decide
theorem ext72h : signExtend12 (72 : BitVec 12) = 72#64 := by decide
theorem ext80h : signExtend12 (80 : BitVec 12) = 80#64 := by decide
theorem ext88h : signExtend12 (88 : BitVec 12) = 88#64 := by decide
theorem ext96h : signExtend12 (96 : BitVec 12) = 96#64 := by decide
theorem ext104h : signExtend12 (104 : BitVec 12) = 104#64 := by decide

set_option maxRecDepth 100000 in
theorem ttREnd_fields (state : State) (D a0 a1 a2 b0 b1 b2 c : BitVec 64) (r10 : state.getReg .x10 = D)
    (r11 : state.getReg .x11 = c) (r15 : state.getReg .x15 = BitVec.ofNat 64 (2 ^ 32 - 1))
    (r3 : state.getReg .x3 = a0) (r4 : state.getReg .x4 = a1) (r5 : state.getReg .x5 = a2)
    (r6 : state.getReg .x6 = b0) (r7 : state.getReg .x7 = b1) (r8 : state.getReg .x8 = b2) :
    (ttREnd state).pc = state.getReg .x1 &&& ~~~(1#64) ∧
    (∀ address, (ttREnd state).getMem address =
      if address = D + 8#64 then
        ((((if (0#64).ult (BitVec.ofNat 64 ((ttW4 a0 a1 a2 b0 b1 b2 c).toNat / 2 ^ 32) |||
            ttW5 a0 a1 a2 b0 b1 b2 c) = true then (1 : BitVec 64) else 0) +
          if (0#64).ult (ttW5 a0 a1 a2 b0 b1 b2 c) = true then (1 : BitVec 64) else 0) +
          if (0#64).ult (BitVec.ofNat 64 ((ttW5 a0 a1 a2 b0 b1 b2 c).toNat / 2 ^ 32)) = true
            then (1 : BitVec 64) else 0) + signExtend12 9)
      else if address = D + 104#64 then BitVec.ofNat 64 ((ttW5 a0 a1 a2 b0 b1 b2 c).toNat / 2 ^ 32)
      else if address = D + 96#64 then BitVec.ofNat 64 ((ttW5 a0 a1 a2 b0 b1 b2 c).toNat % 2 ^ 32)
      else if address = D + 88#64 then BitVec.ofNat 64 ((ttW4 a0 a1 a2 b0 b1 b2 c).toNat / 2 ^ 32)
      else if address = D + 80#64 then BitVec.ofNat 64 ((ttW4 a0 a1 a2 b0 b1 b2 c).toNat % 2 ^ 32)
      else if address = D + 72#64 then BitVec.ofNat 64 ((ttW3 a0 a1 a2 b0 b1 b2 c).toNat / 2 ^ 32)
      else if address = D + 64#64 then BitVec.ofNat 64 ((ttW3 a0 a1 a2 b0 b1 b2 c).toNat % 2 ^ 32)
      else state.getMem address) ∧
    (∀ reg, reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
      (ttREnd state).getReg reg = state.getReg reg) := by
  simp only [ttREnd, ttRInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, ext0, ext8, ext64h, ext72h, ext80h, ext88h, ext96h, ext104h, BitVec.add_zero,
    reg_zero, r10, r11, r15, r3, r4, r5, r6, r7, r8, fand_mask, fshr32]
  refine ⟨by first | trivial | rfl, fun address => ?_, ?_⟩
  · unfold ttW5 ttW4 ttC4 ttW3 ttC3 ttT3 colW colC; simp only [accW, accC]; unfold bit; rfl
  · intro reg h9 h11 h12 h13 h14
    by_cases h0 : reg = .x0
    · rw [if_pos h0, h0, reg_zero]; rfl
    · simp only [h0, h9, h11, h12, h13, h14, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem run_ttR (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2832)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (ttREnd state) 53 80 := by
  have h := run_pathPriced ttRInstructions
    [2832,2833,2834,2835,2836,2837,2838,2839,2840,2841,2842,2843,2844,2845,2846,2847,2848,2849,2850,2851,2852,2853,2854,2855,2856,2857,2858,2859,2860,2861,2862,2863,2864,2865,2866,2867,2868,2869,2870,2871,2872,2873,2874,2875,2876,2877,2878,2879,2880,2881,2882,2883,2884] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp only [ttRInstructions, List.take, List.foldl, xpc_ADD, xpc_AND, xpc_OR, xpc_XOR, xpc_SLTU, xpc_MUL, xpc_MULHU, xpc_ADDI, xpc_SLTIU, xpc_SLLI, xpc_SRLI, xpc_LD, xpc_SD, pc,
        List.getElem_cons_succ, List.getElem_cons_zero] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      all_goals try rfl
      · exact store_ok _ _ _ _ D 64 sD (by decide) (by decide) (by
          simp only [ttRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact store_ok _ _ _ _ D 72 sD (by decide) (by decide) (by
          simp only [ttRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact store_ok _ _ _ _ D 80 sD (by decide) (by decide) (by
          simp only [ttRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact store_ok _ _ _ _ D 88 sD (by decide) (by decide) (by
          simp only [ttRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact store_ok _ _ _ _ D 96 sD (by decide) (by decide) (by
          simp only [ttRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact store_ok _ _ _ _ D 104 sD (by decide) (by decide) (by
          simp only [ttRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact store_ok _ _ _ _ D 8 sD (by decide) (by decide) (by
          simp only [ttRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide))
  rwa [ttRCycles] at h

end HermiteSVP.RiscvCandidate.MulWide
