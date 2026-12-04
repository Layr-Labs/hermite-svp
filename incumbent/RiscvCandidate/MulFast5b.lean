import RiscvCandidate.MulFastBits

/-!
Fifth `mul64` fast path, first product block 2789..2831: the sign word, the 32-bit mask, and
columns 0..2 of the 384-bit product of two three-word operands, each column stored as two
32-bit limbs as soon as it is complete. `accW`/`accC` describe a column as the machine forms
it (running sum and `sltu` carry count, `MulFastBits`) and `col_spec` gives its value.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ### Machine forms of the column words -/

def ttW1 (a0 a1 b0 b1 : BitVec 64) : BitVec 64 := colW (rv64_mulhu a0 b0) (a0 * b1) [a1 * b0]
def ttC1 (a0 a1 b0 b1 : BitVec 64) : BitVec 64 := colC (rv64_mulhu a0 b0) (a0 * b1) [a1 * b0]
def ttT2 (a0 a1 a2 b0 b1 b2 : BitVec 64) : List (BitVec 64) :=
  [rv64_mulhu a1 b0, a0 * b2, a1 * b1, a2 * b0]
def ttW2 (a0 a1 a2 b0 b1 b2 : BitVec 64) : BitVec 64 :=
  colW (rv64_mulhu a0 b1) (ttC1 a0 a1 b0 b1) (ttT2 a0 a1 a2 b0 b1 b2)
def ttC2 (a0 a1 a2 b0 b1 b2 : BitVec 64) : BitVec 64 :=
  colC (rv64_mulhu a0 b1) (ttC1 a0 a1 b0 b1) (ttT2 a0 a1 a2 b0 b1 b2)

def ttQInstructions : List Instr :=
  [.SD .x10 .x15 0, .ADDI .x15 .x0 (BitVec.ofInt 12 (-1)), .SRLI .x15 .x15 32,
   .MUL .x9 .x3 .x6, .AND .x12 .x9 .x15, .SD .x10 .x12 16, .SRLI .x12 .x9 32, .SD .x10 .x12 24,
   .MULHU .x9 .x3 .x6, .MUL .x12 .x3 .x7, .ADD .x9 .x9 .x12, .SLTU .x11 .x9 .x12,
   .MUL .x12 .x4 .x6, .ADD .x9 .x9 .x12, .SLTU .x13 .x9 .x12, .ADD .x11 .x11 .x13,
   .AND .x12 .x9 .x15, .SD .x10 .x12 32, .SRLI .x12 .x9 32, .SD .x10 .x12 40,
   .MULHU .x9 .x3 .x7, .ADD .x9 .x9 .x11, .SLTU .x11 .x9 .x11,
   .MULHU .x12 .x4 .x6, .ADD .x9 .x9 .x12, .SLTU .x13 .x9 .x12, .ADD .x11 .x11 .x13,
   .MUL .x12 .x3 .x8, .ADD .x9 .x9 .x12, .SLTU .x13 .x9 .x12, .ADD .x11 .x11 .x13,
   .MUL .x12 .x4 .x7, .ADD .x9 .x9 .x12, .SLTU .x13 .x9 .x12, .ADD .x11 .x11 .x13,
   .MUL .x12 .x5 .x6, .ADD .x9 .x9 .x12, .SLTU .x13 .x9 .x12, .ADD .x11 .x11 .x13,
   .AND .x12 .x9 .x15, .SD .x10 .x12 48, .SRLI .x12 .x9 32, .SD .x10 .x12 56]
def ttQEnd (state : State) : State := ttQInstructions.foldl execInstrBr state

theorem ttQCycles : pathCycles ttQInstructions = 70 := by decide

theorem ext48h : signExtend12 (48 : BitVec 12) = 48#64 := by decide
theorem ext56h : signExtend12 (56 : BitVec 12) = 56#64 := by decide

set_option maxRecDepth 100000 in
theorem ttQEnd_fields (state : State) (D S a0 a1 a2 b0 b1 b2 : BitVec 64) (r10 : state.getReg .x10 = D)
    (r15 : state.getReg .x15 = S)
    (r3 : state.getReg .x3 = a0) (r4 : state.getReg .x4 = a1) (r5 : state.getReg .x5 = a2)
    (r6 : state.getReg .x6 = b0) (r7 : state.getReg .x7 = b1) (r8 : state.getReg .x8 = b2) :
    (ttQEnd state).getReg .x9 = ttW2 a0 a1 a2 b0 b1 b2 ∧
    (ttQEnd state).getReg .x11 = ttC2 a0 a1 a2 b0 b1 b2 ∧
    (ttQEnd state).getReg .x15 = BitVec.ofNat 64 (2 ^ 32 - 1) ∧
    (ttQEnd state).pc = state.pc + 172#64 ∧
    (∀ address, (ttQEnd state).getMem address =
      if address = D + 56#64 then BitVec.ofNat 64 ((ttW2 a0 a1 a2 b0 b1 b2).toNat / 2 ^ 32)
      else if address = D + 48#64 then BitVec.ofNat 64 ((ttW2 a0 a1 a2 b0 b1 b2).toNat % 2 ^ 32)
      else if address = D + 40#64 then BitVec.ofNat 64 ((ttW1 a0 a1 b0 b1).toNat / 2 ^ 32)
      else if address = D + 32#64 then BitVec.ofNat 64 ((ttW1 a0 a1 b0 b1).toNat % 2 ^ 32)
      else if address = D + 24#64 then BitVec.ofNat 64 ((a0 * b0).toNat / 2 ^ 32)
      else if address = D + 16#64 then BitVec.ofNat 64 ((a0 * b0).toNat % 2 ^ 32)
      else if address = D then S else state.getMem address) ∧
    (∀ reg, reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x15 →
      (ttQEnd state).getReg reg = state.getReg reg) := by
  simp only [ttQEnd, ttQInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, ext0, ext16, ext24f, ext32f, ext40f, ext48h, ext56h, BitVec.add_zero, reg_zero,
    r10, r15, r3, r4, r5, r6, r7, r8, fmask_const, fshr32, fmask_const', fand_mask]
  refine ⟨?_, ?_, by first | trivial | rfl, by bv_omega, fun address => ?_, ?_⟩
  · unfold ttW2 ttT2 ttC1 colW colC; simp only [accW, accC]; unfold bit; with_reducible rfl
  · unfold ttC2 ttT2 ttC1 colC; simp only [accW, accC]; unfold bit; with_reducible rfl
  · unfold ttW2 ttT2 ttW1 ttC1 colW colC; simp only [accW, accC]; unfold bit
    with_reducible rfl
  · intro reg h9 h11 h12 h13 h15
    by_cases h0 : reg = .x0
    · rw [if_pos h0, h0, reg_zero]; rfl
    · simp only [h0, h9, h11, h12, h13, h15, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem run_ttQ (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2789)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (ttQEnd state) 43 70 := by
  have h := run_pathPriced ttQInstructions
    [2789,2790,2791,2792,2793,2794,2795,2796,2797,2798,2799,2800,2801,2802,2803,2804,2805,2806,2807,2808,2809,2810,2811,2812,2813,2814,2815,2816,2817,2818,2819,2820,2821,2822,2823,2824,2825,2826,2827,2828,2829,2830,2831] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp only [ttQInstructions, List.take, List.foldl, xpc_ADD, xpc_AND, xpc_OR, xpc_XOR, xpc_SLTU, xpc_MUL, xpc_MULHU, xpc_ADDI, xpc_SLTIU, xpc_SLLI, xpc_SRLI, xpc_LD, xpc_SD, pc,
        List.getElem_cons_succ, List.getElem_cons_zero] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      all_goals try rfl
      · exact store_ok _ _ _ _ D 0 sD (by decide) (by decide) (by
          simp only [ttQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact store_ok _ _ _ _ D 16 sD (by decide) (by decide) (by
          simp only [ttQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact store_ok _ _ _ _ D 24 sD (by decide) (by decide) (by
          simp only [ttQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact store_ok _ _ _ _ D 32 sD (by decide) (by decide) (by
          simp only [ttQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact store_ok _ _ _ _ D 40 sD (by decide) (by decide) (by
          simp only [ttQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact store_ok _ _ _ _ D 48 sD (by decide) (by decide) (by
          simp only [ttQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact store_ok _ _ _ _ D 56 sD (by decide) (by decide) (by
          simp only [ttQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide))
  rwa [ttQCycles] at h

end HermiteSVP.RiscvCandidate.MulWide
