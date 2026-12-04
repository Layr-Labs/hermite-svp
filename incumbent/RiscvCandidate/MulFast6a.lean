import RiscvCandidate.MulFastBits

/-!
Loads of the sixth and seventh `mul64` fast paths: an operand of five or six limbs (three words,
2895..2931) or of one to four limbs (two words, 3067..3105) and an operand of seven or eight limbs
(four words, the eighth limb masked by the length).
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400

def tfLoadInstructions : List Instr :=
  [.LD .x5 .x11 0, .LD .x6 .x12 0, .XOR .x15 .x5 .x6, .LD .x3 .x11 16,
   .LD .x4 .x11 24, .SLLI .x4 .x4 32, .ADD .x3 .x4 .x3, .LD .x4 .x11 32,
   .LD .x5 .x11 40, .SLLI .x5 .x5 32, .ADD .x4 .x5 .x4, .LD .x5 .x11 48,
   .LD .x6 .x11 56, .SLTIU .x7 .x13 6, .ADDI .x7 .x7 (BitVec.ofInt 12 (-1)), .AND .x6 .x6 .x7,
   .SLLI .x6 .x6 32, .ADD .x5 .x6 .x5, .LD .x6 .x12 16, .LD .x7 .x12 24,
   .SLLI .x7 .x7 32, .ADD .x6 .x7 .x6, .LD .x7 .x12 32, .LD .x8 .x12 40,
   .SLLI .x8 .x8 32, .ADD .x7 .x8 .x7, .LD .x8 .x12 48, .LD .x9 .x12 56,
   .SLLI .x9 .x9 32, .ADD .x8 .x9 .x8, .LD .x9 .x12 64, .LD .x11 .x12 72,
   .SLTIU .x13 .x14 8, .ADDI .x13 .x13 (BitVec.ofInt 12 (-1)), .AND .x11 .x11 .x13, .SLLI .x11 .x11 32,
   .ADD .x9 .x11 .x9]
def tfLoadEnd (state : State) : State := tfLoadInstructions.foldl execInstrBr state

theorem tfLoadCycles : pathCycles tfLoadInstructions = 37 := by decide

set_option maxRecDepth 100000 in
theorem tfLoadEnd_fields (state : State) (X Y : BitVec 64) (l r a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (hl : l < 2 ^ 64) (hr : r < 2 ^ 64)
    (ha0 : a0 < 2 ^ 32) (ha1 : a1 < 2 ^ 32) (ha2 : a2 < 2 ^ 32) (ha3 : a3 < 2 ^ 32) (ha4 : a4 < 2 ^ 32)
    (ha5 : a5 < 2 ^ 32)
    (hb0 : b0 < 2 ^ 32) (hb1 : b1 < 2 ^ 32) (hb2 : b2 < 2 ^ 32) (hb3 : b3 < 2 ^ 32) (hb4 : b4 < 2 ^ 32)
    (hb5 : b5 < 2 ^ 32) (hb6 : b6 < 2 ^ 32) (hb7 : b7 < 2 ^ 32)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2895))
    (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (r13 : state.getReg .x13 = BitVec.ofNat 64 l) (r14 : state.getReg .x14 = BitVec.ofNat 64 r)
    (ma0 : state.getMem (X + 16#64) = BitVec.ofNat 64 a0)
    (ma1 : state.getMem (X + 24#64) = BitVec.ofNat 64 a1)
    (ma2 : state.getMem (X + 32#64) = BitVec.ofNat 64 a2)
    (ma3 : state.getMem (X + 40#64) = BitVec.ofNat 64 a3)
    (ma4 : state.getMem (X + 48#64) = BitVec.ofNat 64 a4)
    (ma5 : 6 ≤ l → state.getMem (X + 56#64) = BitVec.ofNat 64 a5)
    (mb0 : state.getMem (Y + 16#64) = BitVec.ofNat 64 b0)
    (mb1 : state.getMem (Y + 24#64) = BitVec.ofNat 64 b1)
    (mb2 : state.getMem (Y + 32#64) = BitVec.ofNat 64 b2)
    (mb3 : state.getMem (Y + 40#64) = BitVec.ofNat 64 b3)
    (mb4 : state.getMem (Y + 48#64) = BitVec.ofNat 64 b4)
    (mb5 : state.getMem (Y + 56#64) = BitVec.ofNat 64 b5)
    (mb6 : state.getMem (Y + 64#64) = BitVec.ofNat 64 b6)
    (mb7 : 8 ≤ r → state.getMem (Y + 72#64) = BitVec.ofNat 64 b7) :
    (tfLoadEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 2932) ∧
    (tfLoadEnd state).getReg .x15 = state.getMem X ^^^ state.getMem Y ∧
    (tfLoadEnd state).getReg .x3 = BitVec.ofNat 64 (a1 * 2 ^ 32 + a0) ∧
    (tfLoadEnd state).getReg .x4 = BitVec.ofNat 64 (a3 * 2 ^ 32 + a2) ∧
    (tfLoadEnd state).getReg .x5 = BitVec.ofNat 64 ((if 6 ≤ l then a5 else 0) * 2 ^ 32 + a4) ∧
    (tfLoadEnd state).getReg .x6 = BitVec.ofNat 64 (b1 * 2 ^ 32 + b0) ∧
    (tfLoadEnd state).getReg .x7 = BitVec.ofNat 64 (b3 * 2 ^ 32 + b2) ∧
    (tfLoadEnd state).getReg .x8 = BitVec.ofNat 64 (b5 * 2 ^ 32 + b4) ∧
    (tfLoadEnd state).getReg .x9 = BitVec.ofNat 64 ((if 8 ≤ r then b7 else 0) * 2 ^ 32 + b6) ∧
    (∀ address, (tfLoadEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
      reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x15 → (tfLoadEnd state).getReg reg = state.getReg reg) := by
  have m6l := fmask6_eq l hl
  have m8r := fmask8_eq r hr
  simp only [tfLoadEnd, tfLoadInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext16, ext24f, ext32g,
    ext40g, ext48g, ext56g, ext64g, ext72g, BitVec.add_zero, r11, r12, r13, r14, m6l, m8r, fand_ite, ma0, ma1, ma2,
    ma3, ma4, mb0, mb1, mb2, mb3, mb4, mb5, mb6]
  refine ⟨by first | trivial | bv_omega, by first | trivial | rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ => by first | trivial | rfl, ?_⟩
  · exact fhi_lo a1 a0 ha1 ha0
  · exact fhi_lo a3 a2 ha3 ha2
  · exact word_ofNat_value6 l a4 a5 ha4 ha5 _ ma5
  · exact fhi_lo b1 b0 hb1 hb0
  · exact fhi_lo b3 b2 hb3 hb2
  · exact fhi_lo b5 b4 hb5 hb4
  · exact word_ofNat_value8 r b6 b7 hb6 hb7 _ mb7
  · intro reg h3 h4 h5 h6 h7 h8 h9 h11 h13 h15; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_tfLoad (state : State) (X : BitVec 64) (sX : SlotSafe X) (Y : BitVec 64) (sY : SlotSafe Y)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2895)) (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y) :
    Runs Program.image state (tfLoadEnd state) 37 37 := by
  have h := run_pathPriced tfLoadInstructions
    [2895,2896,2897,2898,2899,2900,2901,2902,2903,2904,2905,2906,2907,2908,2909,2910,2911,2912,2913,2914,2915,2916,2917,2918,2919,2920,2921,2922,2923,2924,2925,2926,2927,2928,2929,2930,2931] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp only [tfLoadInstructions, List.take, List.foldl, xpc_ADD, xpc_AND, xpc_OR, xpc_XOR, xpc_SLTU, xpc_MUL, xpc_MULHU, xpc_ADDI, xpc_SLTIU, xpc_SLLI, xpc_SRLI, xpc_LD, xpc_SD, pc,
        List.getElem_cons_succ, List.getElem_cons_zero] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · exact load_ok _ _ _ _ X 0 sX (by decide) (by decide) (by
          simp only [tfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ Y 0 sY (by decide) (by decide) (by
          simp only [tfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact load_ok _ _ _ _ X 16 sX (by decide) (by decide) (by
          simp only [tfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ X 24 sX (by decide) (by decide) (by
          simp only [tfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · exact load_ok _ _ _ _ X 32 sX (by decide) (by decide) (by
          simp only [tfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ X 40 sX (by decide) (by decide) (by
          simp only [tfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · exact load_ok _ _ _ _ X 48 sX (by decide) (by decide) (by
          simp only [tfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ X 56 sX (by decide) (by decide) (by
          simp only [tfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact load_ok _ _ _ _ Y 16 sY (by decide) (by decide) (by
          simp only [tfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ Y 24 sY (by decide) (by decide) (by
          simp only [tfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · exact load_ok _ _ _ _ Y 32 sY (by decide) (by decide) (by
          simp only [tfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ Y 40 sY (by decide) (by decide) (by
          simp only [tfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · exact load_ok _ _ _ _ Y 48 sY (by decide) (by decide) (by
          simp only [tfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ Y 56 sY (by decide) (by decide) (by
          simp only [tfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · exact load_ok _ _ _ _ Y 64 sY (by decide) (by decide) (by
          simp only [tfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ Y 72 sY (by decide) (by decide) (by
          simp only [tfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl)
  rwa [tfLoadCycles] at h

def dfLoadInstructions : List Instr :=
  [.LD .x5 .x11 0, .LD .x6 .x12 0, .XOR .x15 .x5 .x6, .LD .x3 .x11 16,
   .LD .x4 .x11 24, .SLTIU .x5 .x13 2, .ADDI .x5 .x5 (BitVec.ofInt 12 (-1)), .AND .x4 .x4 .x5,
   .SLLI .x4 .x4 32, .ADD .x3 .x4 .x3, .LD .x4 .x11 32, .SLTIU .x5 .x13 3,
   .ADDI .x5 .x5 (BitVec.ofInt 12 (-1)), .AND .x4 .x4 .x5, .LD .x5 .x11 40, .SLTIU .x6 .x13 4,
   .ADDI .x6 .x6 (BitVec.ofInt 12 (-1)), .AND .x5 .x5 .x6, .SLLI .x5 .x5 32, .ADD .x4 .x5 .x4,
   .LD .x5 .x12 16, .LD .x6 .x12 24, .SLLI .x6 .x6 32, .ADD .x5 .x6 .x5,
   .LD .x6 .x12 32, .LD .x7 .x12 40, .SLLI .x7 .x7 32, .ADD .x6 .x7 .x6,
   .LD .x7 .x12 48, .LD .x8 .x12 56, .SLLI .x8 .x8 32, .ADD .x7 .x8 .x7,
   .LD .x8 .x12 64, .LD .x9 .x12 72, .SLTIU .x11 .x14 8, .ADDI .x11 .x11 (BitVec.ofInt 12 (-1)),
   .AND .x9 .x9 .x11, .SLLI .x9 .x9 32, .ADD .x8 .x9 .x8]
def dfLoadEnd (state : State) : State := dfLoadInstructions.foldl execInstrBr state

theorem dfLoadCycles : pathCycles dfLoadInstructions = 39 := by decide

set_option maxRecDepth 100000 in
theorem dfLoadEnd_fields (state : State) (X Y : BitVec 64) (l r a0 a1 a2 a3 b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (hl : l < 2 ^ 64) (hr : r < 2 ^ 64)
    (ha0 : a0 < 2 ^ 32) (ha1 : a1 < 2 ^ 32) (ha2 : a2 < 2 ^ 32) (ha3 : a3 < 2 ^ 32)
    (hb0 : b0 < 2 ^ 32) (hb1 : b1 < 2 ^ 32) (hb2 : b2 < 2 ^ 32) (hb3 : b3 < 2 ^ 32) (hb4 : b4 < 2 ^ 32)
    (hb5 : b5 < 2 ^ 32) (hb6 : b6 < 2 ^ 32) (hb7 : b7 < 2 ^ 32)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3067))
    (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (r13 : state.getReg .x13 = BitVec.ofNat 64 l) (r14 : state.getReg .x14 = BitVec.ofNat 64 r)
    (ma0 : state.getMem (X + 16#64) = BitVec.ofNat 64 a0)
    (ma1 : 2 ≤ l → state.getMem (X + 24#64) = BitVec.ofNat 64 a1)
    (ma2 : 3 ≤ l → state.getMem (X + 32#64) = BitVec.ofNat 64 a2)
    (ma3 : 4 ≤ l → state.getMem (X + 40#64) = BitVec.ofNat 64 a3)
    (mb0 : state.getMem (Y + 16#64) = BitVec.ofNat 64 b0)
    (mb1 : state.getMem (Y + 24#64) = BitVec.ofNat 64 b1)
    (mb2 : state.getMem (Y + 32#64) = BitVec.ofNat 64 b2)
    (mb3 : state.getMem (Y + 40#64) = BitVec.ofNat 64 b3)
    (mb4 : state.getMem (Y + 48#64) = BitVec.ofNat 64 b4)
    (mb5 : state.getMem (Y + 56#64) = BitVec.ofNat 64 b5)
    (mb6 : state.getMem (Y + 64#64) = BitVec.ofNat 64 b6)
    (mb7 : 8 ≤ r → state.getMem (Y + 72#64) = BitVec.ofNat 64 b7) :
    (dfLoadEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 3106) ∧
    (dfLoadEnd state).getReg .x15 = state.getMem X ^^^ state.getMem Y ∧
    (dfLoadEnd state).getReg .x3 = BitVec.ofNat 64 ((if 2 ≤ l then a1 else 0) * 2 ^ 32 + a0) ∧
    (dfLoadEnd state).getReg .x4 =
      BitVec.ofNat 64 ((if 4 ≤ l then a3 else 0) * 2 ^ 32 + (if 3 ≤ l then a2 else 0)) ∧
    (dfLoadEnd state).getReg .x5 = BitVec.ofNat 64 (b1 * 2 ^ 32 + b0) ∧
    (dfLoadEnd state).getReg .x6 = BitVec.ofNat 64 (b3 * 2 ^ 32 + b2) ∧
    (dfLoadEnd state).getReg .x7 = BitVec.ofNat 64 (b5 * 2 ^ 32 + b4) ∧
    (dfLoadEnd state).getReg .x8 = BitVec.ofNat 64 ((if 8 ≤ r then b7 else 0) * 2 ^ 32 + b6) ∧
    (∀ address, (dfLoadEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
      reg ≠ .x11 → reg ≠ .x15 → (dfLoadEnd state).getReg reg = state.getReg reg) := by
  have m2 := fmask_eq l hl
  have m3 := fmask3_eq l hl
  have m4 := fmask4_eq l hl
  have m8r := fmask8_eq r hr
  simp only [dfLoadEnd, dfLoadInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext16, ext24f, ext32g,
    ext40g, ext48g, ext56g, ext64g, ext72g, BitVec.add_zero, r11, r12, r13, r14, m2, m3, m4, m8r, fand_ite, ma0,
    mb0, mb1, mb2, mb3, mb4, mb5, mb6]
  refine ⟨by first | trivial | bv_omega, by first | trivial | rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ => by first | trivial | rfl, ?_⟩
  · exact word_ofNat_value l a0 a1 ha0 ha1 _ ma1
  · exact word_ofNat_value34 l a2 a3 ha2 ha3 _ _ ma2 ma3
  · exact fhi_lo b1 b0 hb1 hb0
  · exact fhi_lo b3 b2 hb3 hb2
  · exact fhi_lo b5 b4 hb5 hb4
  · exact word_ofNat_value8 r b6 b7 hb6 hb7 _ mb7
  · intro reg h3 h4 h5 h6 h7 h8 h9 h11 h15; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_dfLoad (state : State) (X : BitVec 64) (sX : SlotSafe X) (Y : BitVec 64) (sY : SlotSafe Y)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3067)) (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y) :
    Runs Program.image state (dfLoadEnd state) 39 39 := by
  have h := run_pathPriced dfLoadInstructions
    [3067,3068,3069,3070,3071,3072,3073,3074,3075,3076,3077,3078,3079,3080,3081,3082,3083,3084,3085,3086,3087,3088,3089,3090,3091,3092,3093,3094,3095,3096,3097,3098,3099,3100,3101,3102,3103,3104,3105] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp only [dfLoadInstructions, List.take, List.foldl, xpc_ADD, xpc_AND, xpc_OR, xpc_XOR, xpc_SLTU, xpc_MUL, xpc_MULHU, xpc_ADDI, xpc_SLTIU, xpc_SLLI, xpc_SRLI, xpc_LD, xpc_SD, pc,
        List.getElem_cons_succ, List.getElem_cons_zero] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · exact load_ok _ _ _ _ X 0 sX (by decide) (by decide) (by
          simp only [dfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ Y 0 sY (by decide) (by decide) (by
          simp only [dfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · exact load_ok _ _ _ _ X 16 sX (by decide) (by decide) (by
          simp only [dfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ X 24 sX (by decide) (by decide) (by
          simp only [dfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact load_ok _ _ _ _ X 32 sX (by decide) (by decide) (by
          simp only [dfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · rfl
      · exact load_ok _ _ _ _ X 40 sX (by decide) (by decide) (by
          simp only [dfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r11, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact load_ok _ _ _ _ Y 16 sY (by decide) (by decide) (by
          simp only [dfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ Y 24 sY (by decide) (by decide) (by
          simp only [dfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · exact load_ok _ _ _ _ Y 32 sY (by decide) (by decide) (by
          simp only [dfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ Y 40 sY (by decide) (by decide) (by
          simp only [dfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · exact load_ok _ _ _ _ Y 48 sY (by decide) (by decide) (by
          simp only [dfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ Y 56 sY (by decide) (by decide) (by
          simp only [dfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · exact load_ok _ _ _ _ Y 64 sY (by decide) (by decide) (by
          simp only [dfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · exact load_ok _ _ _ _ Y 72 sY (by decide) (by decide) (by
          simp only [dfLoadInstructions, List.take, List.foldl, xrg_ADD, xrg_AND, xrg_OR, xrg_XOR, xrg_SLTU, xrg_MUL, xrg_MULHU, xrg_ADDI, xrg_SLTIU, xrg_SLLI, xrg_SRLI, xrg_LD, xrg_SD,
            r12, ne_eq, reduceCtorEq, not_false_eq_true]; simp [wordAddress] <;> decide)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl)
  rwa [dfLoadCycles] at h

end HermiteSVP.RiscvCandidate.MulWide
