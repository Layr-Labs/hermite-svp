import RiscvCandidate.MulFastBits

/-!
Load of the eighth `mul64` fast path (image indices 3330..3370): both operands have seven or
eight limbs and are packed into four 64-bit words each, the eighth limb masked by the length;
the sign word is the XOR of the operand signs.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400

def ffLoadInstructions : List Instr :=
  [.LD .x3 .x11 16, .LD .x4 .x11 24, .SLLI .x4 .x4 32, .ADD .x3 .x4 .x3,
   .LD .x4 .x11 32, .LD .x5 .x11 40, .SLLI .x5 .x5 32, .ADD .x4 .x5 .x4,
   .LD .x5 .x11 48, .LD .x6 .x11 56, .SLLI .x6 .x6 32, .ADD .x5 .x6 .x5,
   .LD .x6 .x11 64, .LD .x15 .x11 72, .SLTIU .x13 .x13 8, .ADDI .x13 .x13 (BitVec.ofInt 12 (-1)),
   .AND .x15 .x15 .x13, .SLLI .x15 .x15 32, .ADD .x6 .x15 .x6, .LD .x7 .x12 16,
   .LD .x8 .x12 24, .SLLI .x8 .x8 32, .ADD .x7 .x8 .x7, .LD .x8 .x12 32,
   .LD .x9 .x12 40, .SLLI .x9 .x9 32, .ADD .x8 .x9 .x8, .LD .x9 .x12 48,
   .LD .x13 .x12 56, .SLLI .x13 .x13 32, .ADD .x9 .x13 .x9, .LD .x13 .x12 72,
   .SLTIU .x14 .x14 8, .ADDI .x14 .x14 (BitVec.ofInt 12 (-1)), .AND .x13 .x13 .x14, .SLLI .x13 .x13 32,
   .LD .x14 .x12 64, .ADD .x14 .x13 .x14, .LD .x15 .x11 0, .LD .x13 .x12 0,
   .XOR .x15 .x15 .x13]
def ffLoadEnd (state : State) : State := ffLoadInstructions.foldl execInstrBr state

theorem ffLoadCycles : pathCycles ffLoadInstructions = 41 := by decide

set_option maxRecDepth 100000 in
theorem ffLoadEnd_fields (state : State) (X Y : BitVec 64) (l r a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (hl : l < 2 ^ 64) (hr : r < 2 ^ 64)
    (ha0 : a0 < 2 ^ 32) (ha1 : a1 < 2 ^ 32) (ha2 : a2 < 2 ^ 32) (ha3 : a3 < 2 ^ 32) (ha4 : a4 < 2 ^ 32)
    (ha5 : a5 < 2 ^ 32) (ha6 : a6 < 2 ^ 32) (ha7 : a7 < 2 ^ 32)
    (hb0 : b0 < 2 ^ 32) (hb1 : b1 < 2 ^ 32) (hb2 : b2 < 2 ^ 32) (hb3 : b3 < 2 ^ 32) (hb4 : b4 < 2 ^ 32)
    (hb5 : b5 < 2 ^ 32) (hb6 : b6 < 2 ^ 32) (hb7 : b7 < 2 ^ 32)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3330))
    (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (r13 : state.getReg .x13 = BitVec.ofNat 64 l) (r14 : state.getReg .x14 = BitVec.ofNat 64 r)
    (ma0 : state.getMem (X + 16#64) = BitVec.ofNat 64 a0)
    (ma1 : state.getMem (X + 24#64) = BitVec.ofNat 64 a1)
    (ma2 : state.getMem (X + 32#64) = BitVec.ofNat 64 a2)
    (ma3 : state.getMem (X + 40#64) = BitVec.ofNat 64 a3)
    (ma4 : state.getMem (X + 48#64) = BitVec.ofNat 64 a4)
    (ma5 : state.getMem (X + 56#64) = BitVec.ofNat 64 a5)
    (ma6 : state.getMem (X + 64#64) = BitVec.ofNat 64 a6)
    (ma7 : 8 ≤ l → state.getMem (X + 72#64) = BitVec.ofNat 64 a7)
    (mb0 : state.getMem (Y + 16#64) = BitVec.ofNat 64 b0)
    (mb1 : state.getMem (Y + 24#64) = BitVec.ofNat 64 b1)
    (mb2 : state.getMem (Y + 32#64) = BitVec.ofNat 64 b2)
    (mb3 : state.getMem (Y + 40#64) = BitVec.ofNat 64 b3)
    (mb4 : state.getMem (Y + 48#64) = BitVec.ofNat 64 b4)
    (mb5 : state.getMem (Y + 56#64) = BitVec.ofNat 64 b5)
    (mb6 : state.getMem (Y + 64#64) = BitVec.ofNat 64 b6)
    (mb7 : 8 ≤ r → state.getMem (Y + 72#64) = BitVec.ofNat 64 b7) :
    (ffLoadEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 3371) ∧
    (ffLoadEnd state).getReg .x15 = state.getMem X ^^^ state.getMem Y ∧
    (ffLoadEnd state).getReg .x3 = BitVec.ofNat 64 (a1 * 2 ^ 32 + a0) ∧
    (ffLoadEnd state).getReg .x4 = BitVec.ofNat 64 (a3 * 2 ^ 32 + a2) ∧
    (ffLoadEnd state).getReg .x5 = BitVec.ofNat 64 (a5 * 2 ^ 32 + a4) ∧
    (ffLoadEnd state).getReg .x6 = BitVec.ofNat 64 ((if 8 ≤ l then a7 else 0) * 2 ^ 32 + a6) ∧
    (ffLoadEnd state).getReg .x7 = BitVec.ofNat 64 (b1 * 2 ^ 32 + b0) ∧
    (ffLoadEnd state).getReg .x8 = BitVec.ofNat 64 (b3 * 2 ^ 32 + b2) ∧
    (ffLoadEnd state).getReg .x9 = BitVec.ofNat 64 (b5 * 2 ^ 32 + b4) ∧
    (ffLoadEnd state).getReg .x14 = BitVec.ofNat 64 ((if 8 ≤ r then b7 else 0) * 2 ^ 32 + b6) ∧
    (∀ address, (ffLoadEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
      reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → (ffLoadEnd state).getReg reg = state.getReg reg) := by
  have m8l := fmask8_eq l hl
  have m8r := fmask8_eq r hr
  simp only [ffLoadEnd, ffLoadInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext16, ext24f, ext32g,
    ext40g, ext48g, ext56g, ext64g, ext72g, BitVec.add_zero, r11, r12, r13, r14, m8l, m8r, fand_ite, ma0, ma1, ma2,
    ma3, ma4, ma5, ma6, mb0, mb1, mb2, mb3, mb4, mb5, mb6]
  refine ⟨by first | trivial | bv_omega, by first | trivial | rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ => by first | trivial | rfl, ?_⟩
  · exact fhi_lo a1 a0 ha1 ha0
  · exact fhi_lo a3 a2 ha3 ha2
  · exact fhi_lo a5 a4 ha5 ha4
  · exact word_ofNat_value8 l a6 a7 ha6 ha7 _ ma7
  · exact fhi_lo b1 b0 hb1 hb0
  · exact fhi_lo b3 b2 hb3 hb2
  · exact fhi_lo b5 b4 hb5 hb4
  · exact word_ofNat_value8 r b6 b7 hb6 hb7 _ mb7
  · intro reg h3 h4 h5 h6 h7 h8 h9 h13 h14 h15; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_ffLoad (state : State) (X : BitVec 64) (sX : SlotSafe X) (Y : BitVec 64) (sY : SlotSafe Y)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3330)) (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y) :
    Runs Program.image state (ffLoadEnd state) 41 41 := by
  have h := run_pathPriced ffLoadInstructions
    [3330,3331,3332,3333,3334,3335,3336,3337,3338,3339,3340,3341,3342,3343,3344,3345,3346,3347,3348,3349,3350,3351,3352,3353,3354,3355,3356,3357,3358,3359,3360,3361,3362,3363,3364,3365,3366,3367,3368,3369,3370] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp only [ffLoadInstructions, List.take, List.foldl, xpc_ADD, xpc_AND, xpc_OR, xpc_XOR, xpc_SLTU, xpc_MUL, xpc_MULHU, xpc_ADDI, xpc_SLTIU, xpc_SLLI, xpc_SRLI, xpc_LD, xpc_SD, pc,
        List.getElem_cons_succ, List.getElem_cons_zero] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · exact load_ok _ _ _ _ X 16 sX (by decide) (by decide) (by
          simp only [ffLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ X 24 sX (by decide) (by decide) (by
          simp only [ffLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · exact load_ok _ _ _ _ X 32 sX (by decide) (by decide) (by
          simp only [ffLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ X 40 sX (by decide) (by decide) (by
          simp only [ffLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · exact load_ok _ _ _ _ X 48 sX (by decide) (by decide) (by
          simp only [ffLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ X 56 sX (by decide) (by decide) (by
          simp only [ffLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · exact load_ok _ _ _ _ X 64 sX (by decide) (by decide) (by
          simp only [ffLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ X 72 sX (by decide) (by decide) (by
          simp only [ffLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact load_ok _ _ _ _ Y 16 sY (by decide) (by decide) (by
          simp only [ffLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ Y 24 sY (by decide) (by decide) (by
          simp only [ffLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · exact load_ok _ _ _ _ Y 32 sY (by decide) (by decide) (by
          simp only [ffLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ Y 40 sY (by decide) (by decide) (by
          simp only [ffLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · exact load_ok _ _ _ _ Y 48 sY (by decide) (by decide) (by
          simp only [ffLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ Y 56 sY (by decide) (by decide) (by
          simp only [ffLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · exact load_ok _ _ _ _ Y 72 sY (by decide) (by decide) (by
          simp only [ffLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · rfl
      · rfl
      · exact load_ok _ _ _ _ Y 64 sY (by decide) (by decide) (by
          simp only [ffLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact load_ok _ _ _ _ X 0 sX (by decide) (by decide) (by
          simp only [ffLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ Y 0 sY (by decide) (by decide) (by
          simp only [ffLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl)
  rwa [ffLoadCycles] at h

end HermiteSVP.RiscvCandidate.MulWide
