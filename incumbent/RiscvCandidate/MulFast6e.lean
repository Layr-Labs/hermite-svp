import RiscvCandidate.MulFastBits

/-!
Seventh `mul64` fast path (two words by four words), columns 4..5 at 3164..3201, each stored
as two 32-bit limbs, then the branch-free length 7..12 and the return.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400

theorem ext80e : signExtend12 (80 : BitVec 12) = 80#64 := by decide
theorem ext88e : signExtend12 (88 : BitVec 12) = 88#64 := by decide
theorem ext96e : signExtend12 (96 : BitVec 12) = 96#64 := by decide
theorem ext104e : signExtend12 (104 : BitVec 12) = 104#64 := by decide

def dfW4 (a0 a1 b2 b3 c : BitVec 64) : BitVec 64 := colW (rv64_mulhu a0 b3) c [rv64_mulhu a1 b2, a1 * b3]
def dfC4 (a0 a1 b2 b3 c : BitVec 64) : BitVec 64 := colC (rv64_mulhu a0 b3) c [rv64_mulhu a1 b2, a1 * b3]
def dfW5 (a0 a1 b2 b3 c : BitVec 64) : BitVec 64 := rv64_mulhu a1 b3 + dfC4 a0 a1 b2 b3 c

/-- The length the tail computes from the high half of word 3 and words 4 and 5. -/
def dfLenE (h w4 w5 : BitVec 64) : BitVec 64 :=
  (((((if (0#64).ult ((h ||| w4) ||| w5) = true then (1 : BitVec 64) else 0) + (if (0#64).ult (w4 ||| w5) = true then (1 : BitVec 64) else 0)) + (if (0#64).ult (BitVec.ofNat 64 (w4.toNat / 2 ^ 32) ||| w5) = true then (1 : BitVec 64) else 0)) + (if (0#64).ult (w5) = true then (1 : BitVec 64) else 0)) + (if (0#64).ult (BitVec.ofNat 64 (w5.toNat / 2 ^ 32)) = true then (1 : BitVec 64) else 0)) + signExtend12 7

def dfRInstructions : List Instr :=
  [.MULHU .x12 .x3 .x8, .ADD .x12 .x12 .x11, .SLTU .x11 .x12 .x11, .MULHU .x13 .x4 .x7,
   .ADD .x12 .x12 .x13, .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .MUL .x13 .x4 .x8,
   .ADD .x12 .x12 .x13, .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .AND .x13 .x12 .x15,
   .SD .x10 .x13 80, .SRLI .x5 .x12 32, .SD .x10 .x5 88, .OR .x6 .x9 .x12,
   .ADD .x7 .x12 .x0, .MULHU .x12 .x4 .x8, .ADD .x12 .x12 .x11, .AND .x13 .x12 .x15,
   .SD .x10 .x13 96, .SRLI .x3 .x12 32, .SD .x10 .x3 104, .OR .x6 .x6 .x12,
   .SLTU .x6 .x0 .x6, .OR .x7 .x7 .x12, .SLTU .x7 .x0 .x7, .OR .x5 .x5 .x12,
   .SLTU .x5 .x0 .x5, .SLTU .x13 .x0 .x12, .SLTU .x3 .x0 .x3, .ADD .x6 .x6 .x7,
   .ADD .x6 .x6 .x5, .ADD .x6 .x6 .x13, .ADD .x6 .x6 .x3, .ADDI .x6 .x6 7,
   .SD .x10 .x6 8, .JALR .x0 .x1 0]
def dfREnd (state : State) : State := dfRInstructions.foldl execInstrBr state

theorem dfRCycles : pathCycles dfRInstructions = 50 := by decide

set_option maxRecDepth 100000 in
theorem dfREnd_fields (state : State) (D a0 a1 b2 b3 c h : BitVec 64) (r10 : state.getReg .x10 = D)
    (r11 : state.getReg .x11 = c) (r15 : state.getReg .x15 = BitVec.ofNat 64 (2 ^ 32 - 1))
    (r3 : state.getReg .x3 = a0) (r4 : state.getReg .x4 = a1) (r7 : state.getReg .x7 = b2)
    (r8 : state.getReg .x8 = b3) (r9 : state.getReg .x9 = h) :
    (dfREnd state).pc = state.getReg .x1 &&& ~~~(1#64) ∧
    (∀ address, (dfREnd state).getMem address =
      if address = D + 8#64 then dfLenE h (dfW4 a0 a1 b2 b3 c) (dfW5 a0 a1 b2 b3 c)
      else if address = D + 104#64 then BitVec.ofNat 64 ((dfW5 a0 a1 b2 b3 c).toNat / 2 ^ 32)
      else if address = D + 96#64 then BitVec.ofNat 64 ((dfW5 a0 a1 b2 b3 c).toNat % 2 ^ 32)
      else if address = D + 88#64 then BitVec.ofNat 64 ((dfW4 a0 a1 b2 b3 c).toNat / 2 ^ 32)
      else if address = D + 80#64 then BitVec.ofNat 64 ((dfW4 a0 a1 b2 b3 c).toNat % 2 ^ 32)
      else state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
      reg ≠ .x14 → (dfREnd state).getReg reg = state.getReg reg) := by
  simp only [dfREnd, dfRInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, ext0, ext16, ext24f, ext32f, ext40f, ext80e, ext88e, ext96e, ext104e, ext8, BitVec.add_zero, reg_zero, r10, r11, r15, r3, r4, r7, r8, r9, fshr32, fand_mask]
  refine ⟨by first | trivial | rfl, fun address => ?_, ?_⟩
  · unfold dfLenE dfW5 dfC4 dfW4 colW colC; simp only [accW, accC]; unfold bit; rfl
  · intro reg h3 h5 h6 h7 h11 h12 h13 h14
    by_cases h0 : reg = .x0
    · rw [if_pos h0, h0, reg_zero]; rfl
    · simp only [h0, h3, h5, h6, h7, h11, h12, h13, h14, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem run_dfR (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3164)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (dfREnd state) 38 50 := by
  have h := run_pathPriced dfRInstructions
    [3164,3165,3166,3167,3168,3169,3170,3171,3172,3173,3174,3175,3176,3177,3178,3179,3180,3181,3182,3183,3184,3185,3186,3187,3188,3189,3190,3191,3192,3193,3194,3195,3196,3197,3198,3199,3200,3201] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp only [dfRInstructions, List.take, List.foldl, xpc_ADD, xpc_AND, xpc_OR, xpc_XOR, xpc_SLTU, xpc_MUL, xpc_MULHU, xpc_ADDI, xpc_SLTIU, xpc_SLLI, xpc_SRLI, xpc_LD, xpc_SD, pc,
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
      · exact store_ok _ _ _ _ D 80 sD (by decide) (by decide) (by
          simp only [dfRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 88 sD (by decide) (by decide) (by
          simp only [dfRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact store_ok _ _ _ _ D 96 sD (by decide) (by decide) (by
          simp only [dfRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 104 sD (by decide) (by decide) (by
          simp only [dfRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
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
      · exact store_ok _ _ _ _ D 8 sD (by decide) (by decide) (by
          simp only [dfRInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl)
  rwa [dfRCycles] at h

end HermiteSVP.RiscvCandidate.MulWide
