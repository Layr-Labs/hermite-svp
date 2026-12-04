import RiscvCandidate.MulFastBits

/-!
First column blocks of the sixth and seventh `mul64` fast paths: the sign word, the 32-bit
mask, and the lowest product columns (three words by four words: columns 0..2 at 2932..2974;
two words by four words: columns 0..3 at 3106..3163), each stored as two 32-bit limbs.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400

theorem ext48h' : signExtend12 (48 : BitVec 12) = 48#64 := by decide
theorem ext56h' : signExtend12 (56 : BitVec 12) = 56#64 := by decide
theorem ext80g' : signExtend12 (80 : BitVec 12) = 80#64 := by decide
theorem ext88g' : signExtend12 (88 : BitVec 12) = 88#64 := by decide
theorem ext96g' : signExtend12 (96 : BitVec 12) = 96#64 := by decide
theorem ext104g' : signExtend12 (104 : BitVec 12) = 104#64 := by decide
theorem ext112g' : signExtend12 (112 : BitVec 12) = 112#64 := by decide
theorem ext120g' : signExtend12 (120 : BitVec 12) = 120#64 := by decide

/-- Column words shared by the column blocks (two-word low operand). -/
def cW1 (a0 a1 b0 b1 : BitVec 64) : BitVec 64 := colW (rv64_mulhu a0 b0) (a0 * b1) [a1 * b0]
def cC1 (a0 a1 b0 b1 : BitVec 64) : BitVec 64 := colC (rv64_mulhu a0 b0) (a0 * b1) [a1 * b0]
/-- Three-word × four-word column 2. -/
def tfT2 (a0 a1 a2 b0 b1 b2 : BitVec 64) : List (BitVec 64) := [rv64_mulhu a1 b0, a0 * b2, a1 * b1, a2 * b0]
def tfW2 (a0 a1 a2 b0 b1 b2 : BitVec 64) : BitVec 64 := colW (rv64_mulhu a0 b1) (cC1 a0 a1 b0 b1) (tfT2 a0 a1 a2 b0 b1 b2)
def tfC2 (a0 a1 a2 b0 b1 b2 : BitVec 64) : BitVec 64 := colC (rv64_mulhu a0 b1) (cC1 a0 a1 b0 b1) (tfT2 a0 a1 a2 b0 b1 b2)
/-- Two-word × four-word columns 2 and 3. -/
def dfT2 (a0 a1 b0 b1 b2 : BitVec 64) : List (BitVec 64) := [rv64_mulhu a1 b0, a0 * b2, a1 * b1]
def dfW2 (a0 a1 b0 b1 b2 : BitVec 64) : BitVec 64 := colW (rv64_mulhu a0 b1) (cC1 a0 a1 b0 b1) (dfT2 a0 a1 b0 b1 b2)
def dfC2 (a0 a1 b0 b1 b2 : BitVec 64) : BitVec 64 := colC (rv64_mulhu a0 b1) (cC1 a0 a1 b0 b1) (dfT2 a0 a1 b0 b1 b2)
def dfT3 (a0 a1 b1 b2 b3 : BitVec 64) : List (BitVec 64) := [rv64_mulhu a1 b1, a0 * b3, a1 * b2]
def dfW3 (a0 a1 b0 b1 b2 b3 : BitVec 64) : BitVec 64 :=
  colW (rv64_mulhu a0 b2) (dfC2 a0 a1 b0 b1 b2) (dfT3 a0 a1 b1 b2 b3)
def dfC3 (a0 a1 b0 b1 b2 b3 : BitVec 64) : BitVec 64 :=
  colC (rv64_mulhu a0 b2) (dfC2 a0 a1 b0 b1 b2) (dfT3 a0 a1 b1 b2 b3)

def tfQInstructions : List Instr :=
  [.SD .x10 .x15 0, .ADDI .x15 .x0 (BitVec.ofInt 12 (-1)), .SRLI .x15 .x15 32, .MUL .x12 .x3 .x6,
   .AND .x13 .x12 .x15, .SD .x10 .x13 16, .SRLI .x13 .x12 32, .SD .x10 .x13 24,
   .MULHU .x12 .x3 .x6, .MUL .x13 .x3 .x7, .ADD .x12 .x12 .x13, .SLTU .x11 .x12 .x13,
   .MUL .x13 .x4 .x6, .ADD .x12 .x12 .x13, .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14,
   .AND .x13 .x12 .x15, .SD .x10 .x13 32, .SRLI .x13 .x12 32, .SD .x10 .x13 40,
   .MULHU .x12 .x3 .x7, .ADD .x12 .x12 .x11, .SLTU .x11 .x12 .x11, .MULHU .x13 .x4 .x6,
   .ADD .x12 .x12 .x13, .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .MUL .x13 .x3 .x8,
   .ADD .x12 .x12 .x13, .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .MUL .x13 .x4 .x7,
   .ADD .x12 .x12 .x13, .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .MUL .x13 .x5 .x6,
   .ADD .x12 .x12 .x13, .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .AND .x13 .x12 .x15,
   .SD .x10 .x13 48, .SRLI .x13 .x12 32, .SD .x10 .x13 56]
def tfQEnd (state : State) : State := tfQInstructions.foldl execInstrBr state

theorem tfQCycles : pathCycles tfQInstructions = 70 := by decide

set_option maxRecDepth 100000 in
theorem tfQEnd_fields (state : State) (D S a0 a1 a2 b0 b1 b2 : BitVec 64) (r10 : state.getReg .x10 = D)
    (r15 : state.getReg .x15 = S)
    (r3 : state.getReg .x3 = a0) (r4 : state.getReg .x4 = a1) (r5 : state.getReg .x5 = a2)
    (r6 : state.getReg .x6 = b0) (r7 : state.getReg .x7 = b1) (r8 : state.getReg .x8 = b2) :
    (tfQEnd state).getReg .x12 = tfW2 a0 a1 a2 b0 b1 b2 ∧
    (tfQEnd state).getReg .x11 = tfC2 a0 a1 a2 b0 b1 b2 ∧
    (tfQEnd state).getReg .x15 = BitVec.ofNat 64 (2 ^ 32 - 1) ∧
    (tfQEnd state).pc = state.pc + 172#64 ∧
    (∀ address, (tfQEnd state).getMem address =
      if address = D + 56#64 then BitVec.ofNat 64 ((tfW2 a0 a1 a2 b0 b1 b2).toNat / 2 ^ 32)
      else if address = D + 48#64 then BitVec.ofNat 64 ((tfW2 a0 a1 a2 b0 b1 b2).toNat % 2 ^ 32)
      else if address = D + 40#64 then BitVec.ofNat 64 ((cW1 a0 a1 b0 b1).toNat / 2 ^ 32)
      else if address = D + 32#64 then BitVec.ofNat 64 ((cW1 a0 a1 b0 b1).toNat % 2 ^ 32)
      else if address = D + 24#64 then BitVec.ofNat 64 ((a0 * b0).toNat / 2 ^ 32)
      else if address = D + 16#64 then BitVec.ofNat 64 ((a0 * b0).toNat % 2 ^ 32)
      else if address = D then S else state.getMem address) ∧
    (∀ reg, reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
      (tfQEnd state).getReg reg = state.getReg reg) := by
  simp only [tfQEnd, tfQInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, ext0, ext16, ext24f, ext32f, ext40f, ext48h', ext56h', ext64g, ext72g, ext80g',
    ext88g', ext96g', ext104g', ext112g', ext120g', BitVec.add_zero, reg_zero, r10, r15, r3, r4, r5, r6, r7, r8, fmask_const, fshr32,
    fmask_const', fand_mask]
  refine ⟨?_, ?_, by first | trivial | rfl, by bv_omega, fun address => ?_, ?_⟩
  · unfold tfW2 tfT2 cC1 colW colC; simp only [accW, accC]; unfold bit; rfl
  · unfold tfC2 tfT2 cC1 colC; simp only [accW, accC]; unfold bit; rfl
  · unfold tfW2 tfT2 cW1 cC1 colW colC; simp only [accW, accC]; unfold bit; rfl
  · intro reg h11 h12 h13 h14 h15
    by_cases h0 : reg = .x0
    · rw [if_pos h0, h0, reg_zero]; rfl
    · simp only [h0, h11, h12, h13, h14, h15, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem run_tfQ (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2932)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (tfQEnd state) 43 70 := by
  have h := run_pathPriced tfQInstructions
    [2932,2933,2934,2935,2936,2937,2938,2939,2940,2941,2942,2943,2944,2945,2946,2947,2948,2949,2950,2951,2952,2953,2954,2955,2956,2957,2958,2959,2960,2961,2962,2963,2964,2965,2966,2967,2968,2969,2970,2971,2972,2973,2974] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp only [tfQInstructions, List.take, List.foldl, xpc_ADD, xpc_AND, xpc_OR, xpc_XOR, xpc_SLTU, xpc_MUL, xpc_MULHU, xpc_ADDI, xpc_SLTIU, xpc_SLLI, xpc_SRLI, xpc_LD, xpc_SD, pc,
        List.getElem_cons_succ, List.getElem_cons_zero] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · exact store_ok _ _ _ _ D 0 sD (by decide) (by decide) (by
          simp only [tfQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · rfl
      · rfl
      · exact store_ok _ _ _ _ D 16 sD (by decide) (by decide) (by
          simp only [tfQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 24 sD (by decide) (by decide) (by
          simp only [tfQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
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
          simp only [tfQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 40 sD (by decide) (by decide) (by
          simp only [tfQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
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
          simp only [tfQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 56 sD (by decide) (by decide) (by
          simp only [tfQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide))
  rwa [tfQCycles] at h

def dfQInstructions : List Instr :=
  [.SD .x10 .x15 0, .ADDI .x15 .x0 (BitVec.ofInt 12 (-1)), .SRLI .x15 .x15 32, .MUL .x12 .x3 .x5,
   .AND .x13 .x12 .x15, .SD .x10 .x13 16, .SRLI .x13 .x12 32, .SD .x10 .x13 24,
   .MULHU .x12 .x3 .x5, .MUL .x13 .x3 .x6, .ADD .x12 .x12 .x13, .SLTU .x11 .x12 .x13,
   .MUL .x13 .x4 .x5, .ADD .x12 .x12 .x13, .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14,
   .AND .x13 .x12 .x15, .SD .x10 .x13 32, .SRLI .x13 .x12 32, .SD .x10 .x13 40,
   .MULHU .x12 .x3 .x6, .ADD .x12 .x12 .x11, .SLTU .x11 .x12 .x11, .MULHU .x13 .x4 .x5,
   .ADD .x12 .x12 .x13, .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .MUL .x13 .x3 .x7,
   .ADD .x12 .x12 .x13, .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .MUL .x13 .x4 .x6,
   .ADD .x12 .x12 .x13, .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .AND .x13 .x12 .x15,
   .SD .x10 .x13 48, .SRLI .x13 .x12 32, .SD .x10 .x13 56, .MULHU .x12 .x3 .x7,
   .ADD .x12 .x12 .x11, .SLTU .x11 .x12 .x11, .MULHU .x13 .x4 .x6, .ADD .x12 .x12 .x13,
   .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .MUL .x13 .x3 .x8, .ADD .x12 .x12 .x13,
   .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .MUL .x13 .x4 .x7, .ADD .x12 .x12 .x13,
   .SLTU .x14 .x12 .x13, .ADD .x11 .x11 .x14, .AND .x13 .x12 .x15, .SD .x10 .x13 64,
   .SRLI .x9 .x12 32, .SD .x10 .x9 72]
def dfQEnd (state : State) : State := dfQInstructions.foldl execInstrBr state

theorem dfQCycles : pathCycles dfQInstructions = 94 := by decide

set_option maxRecDepth 100000 in
theorem dfQEnd_fields (state : State) (D S a0 a1 b0 b1 b2 b3 : BitVec 64) (r10 : state.getReg .x10 = D)
    (r15 : state.getReg .x15 = S)
    (r3 : state.getReg .x3 = a0) (r4 : state.getReg .x4 = a1) (r5 : state.getReg .x5 = b0)
    (r6 : state.getReg .x6 = b1) (r7 : state.getReg .x7 = b2) (r8 : state.getReg .x8 = b3) :
    (dfQEnd state).getReg .x12 = dfW3 a0 a1 b0 b1 b2 b3 ∧
    (dfQEnd state).getReg .x11 = dfC3 a0 a1 b0 b1 b2 b3 ∧
    (dfQEnd state).getReg .x9 = BitVec.ofNat 64 ((dfW3 a0 a1 b0 b1 b2 b3).toNat / 2 ^ 32) ∧
    (dfQEnd state).getReg .x15 = BitVec.ofNat 64 (2 ^ 32 - 1) ∧
    (dfQEnd state).pc = state.pc + 232#64 ∧
    (∀ address, (dfQEnd state).getMem address =
      if address = D + 72#64 then BitVec.ofNat 64 ((dfW3 a0 a1 b0 b1 b2 b3).toNat / 2 ^ 32)
      else if address = D + 64#64 then BitVec.ofNat 64 ((dfW3 a0 a1 b0 b1 b2 b3).toNat % 2 ^ 32)
      else if address = D + 56#64 then BitVec.ofNat 64 ((dfW2 a0 a1 b0 b1 b2).toNat / 2 ^ 32)
      else if address = D + 48#64 then BitVec.ofNat 64 ((dfW2 a0 a1 b0 b1 b2).toNat % 2 ^ 32)
      else if address = D + 40#64 then BitVec.ofNat 64 ((cW1 a0 a1 b0 b1).toNat / 2 ^ 32)
      else if address = D + 32#64 then BitVec.ofNat 64 ((cW1 a0 a1 b0 b1).toNat % 2 ^ 32)
      else if address = D + 24#64 then BitVec.ofNat 64 ((a0 * b0).toNat / 2 ^ 32)
      else if address = D + 16#64 then BitVec.ofNat 64 ((a0 * b0).toNat % 2 ^ 32)
      else if address = D then S else state.getMem address) ∧
    (∀ reg, reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
      (dfQEnd state).getReg reg = state.getReg reg) := by
  simp only [dfQEnd, dfQInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, ext0, ext16, ext24f, ext32f, ext40f, ext48h', ext56h', ext64g, ext72g, ext80g',
    ext88g', ext96g', ext104g', ext112g', ext120g', BitVec.add_zero, reg_zero, r10, r15, r3, r4, r5, r6, r7, r8, fmask_const, fshr32,
    fmask_const', fand_mask]
  refine ⟨?_, ?_, ?_, by first | trivial | rfl, by bv_omega, fun address => ?_, ?_⟩
  · unfold dfW3 dfT3 dfC2 dfT2 cC1 colW colC; simp only [accW, accC]; unfold bit; rfl
  · unfold dfC3 dfT3 dfC2 dfT2 cC1 colC; simp only [accW, accC]; unfold bit; rfl
  · unfold dfW3 dfT3 dfC2 dfT2 cC1 colW colC; simp only [accW, accC]; unfold bit; rfl
  · unfold dfW3 dfT3 dfW2 dfC2 dfT2 cW1 cC1 colW colC; simp only [accW, accC]; unfold bit; rfl
  · intro reg h9 h11 h12 h13 h14 h15
    by_cases h0 : reg = .x0
    · rw [if_pos h0, h0, reg_zero]; rfl
    · simp only [h0, h9, h11, h12, h13, h14, h15, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem run_dfQ (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3106)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (dfQEnd state) 58 94 := by
  have h := run_pathPriced dfQInstructions
    [3106,3107,3108,3109,3110,3111,3112,3113,3114,3115,3116,3117,3118,3119,3120,3121,3122,3123,3124,3125,3126,3127,3128,3129,3130,3131,3132,3133,3134,3135,3136,3137,3138,3139,3140,3141,3142,3143,3144,3145,3146,3147,3148,3149,3150,3151,3152,3153,3154,3155,3156,3157,3158,3159,3160,3161,3162,3163] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp only [dfQInstructions, List.take, List.foldl, xpc_ADD, xpc_AND, xpc_OR, xpc_XOR, xpc_SLTU, xpc_MUL, xpc_MULHU, xpc_ADDI, xpc_SLTIU, xpc_SLLI, xpc_SRLI, xpc_LD, xpc_SD, pc,
        List.getElem_cons_succ, List.getElem_cons_zero] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · exact store_ok _ _ _ _ D 0 sD (by decide) (by decide) (by
          simp only [dfQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · rfl
      · rfl
      · exact store_ok _ _ _ _ D 16 sD (by decide) (by decide) (by
          simp only [dfQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 24 sD (by decide) (by decide) (by
          simp only [dfQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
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
          simp only [dfQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 40 sD (by decide) (by decide) (by
          simp only [dfQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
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
      · exact store_ok _ _ _ _ D 48 sD (by decide) (by decide) (by
          simp only [dfQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 56 sD (by decide) (by decide) (by
          simp only [dfQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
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
      · exact store_ok _ _ _ _ D 64 sD (by decide) (by decide) (by
          simp only [dfQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact store_ok _ _ _ _ D 72 sD (by decide) (by decide) (by
          simp only [dfQInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r10, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide))
  rwa [dfQCycles] at h

end HermiteSVP.RiscvCandidate.MulWide
