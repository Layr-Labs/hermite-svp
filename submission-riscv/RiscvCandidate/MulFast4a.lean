import RiscvCandidate.MulFastBits

/-!
Fourth `mul64` fast path, operand side: packing one to four limbs into two 64-bit words
and five or six limbs into three, the loads at 2644..2678, and the product range facts.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400

/-! ### Operands of one to four limbs and of five or six limbs -/



/-! ### Loads (2644..2678) -/





def loadTInstructions : List Instr :=
  [.LD .x5 .x11 0, .LD .x6 .x12 0, .XOR .x15 .x5 .x6,
   .LD .x5 .x11 16, .LD .x6 .x11 24, .SLTIU .x3 .x13 2, .ADDI .x3 .x3 (BitVec.ofInt 12 (-1)),
   .AND .x6 .x6 .x3, .SLLI .x6 .x6 32, .ADD .x5 .x6 .x5,
   .LD .x6 .x11 32, .SLTIU .x3 .x13 3, .ADDI .x3 .x3 (BitVec.ofInt 12 (-1)), .AND .x6 .x6 .x3,
   .LD .x7 .x11 40, .SLTIU .x3 .x13 4, .ADDI .x3 .x3 (BitVec.ofInt 12 (-1)), .AND .x7 .x7 .x3,
   .SLLI .x7 .x7 32, .ADD .x6 .x7 .x6,
   .LD .x7 .x12 16, .LD .x8 .x12 24, .SLLI .x8 .x8 32, .ADD .x7 .x8 .x7,
   .LD .x8 .x12 32, .LD .x9 .x12 40, .SLLI .x9 .x9 32, .ADD .x8 .x9 .x8,
   .LD .x9 .x12 48, .LD .x3 .x12 56, .SLTIU .x4 .x14 6, .ADDI .x4 .x4 (BitVec.ofInt 12 (-1)),
   .AND .x3 .x3 .x4, .SLLI .x3 .x3 32, .ADD .x9 .x3 .x9]
def loadTEnd (state : State) : State := loadTInstructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem loadTEnd_fields (state : State) (X Y : BitVec 64) (l r a0 a1 a2 a3 b0 b1 b2 b3 b4 b5 : Nat)
    (hl : l < 2 ^ 64) (hr : r < 2 ^ 64)
    (ha0 : a0 < 2 ^ 32) (ha1 : a1 < 2 ^ 32) (ha2 : a2 < 2 ^ 32) (ha3 : a3 < 2 ^ 32)
    (hb0 : b0 < 2 ^ 32) (hb1 : b1 < 2 ^ 32) (hb2 : b2 < 2 ^ 32) (hb3 : b3 < 2 ^ 32) (hb4 : b4 < 2 ^ 32)
    (hb5 : b5 < 2 ^ 32)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2644))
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
    (mb5 : 6 ≤ r → state.getMem (Y + 56#64) = BitVec.ofNat 64 b5) :
    (loadTEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 2679) ∧
    (loadTEnd state).getReg .x15 = state.getMem X ^^^ state.getMem Y ∧
    (loadTEnd state).getReg .x5 = BitVec.ofNat 64 ((if 2 ≤ l then a1 else 0) * 2 ^ 32 + a0) ∧
    (loadTEnd state).getReg .x6 =
      BitVec.ofNat 64 ((if 4 ≤ l then a3 else 0) * 2 ^ 32 + (if 3 ≤ l then a2 else 0)) ∧
    (loadTEnd state).getReg .x7 = BitVec.ofNat 64 (b1 * 2 ^ 32 + b0) ∧
    (loadTEnd state).getReg .x8 = BitVec.ofNat 64 (b3 * 2 ^ 32 + b2) ∧
    (loadTEnd state).getReg .x9 = BitVec.ofNat 64 ((if 6 ≤ r then b5 else 0) * 2 ^ 32 + b4) ∧
    (∀ address, (loadTEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
      reg ≠ .x15 → (loadTEnd state).getReg reg = state.getReg reg) := by
  have m2 := fmask_eq l hl
  have m3 := fmask3_eq l hl
  have m4 := fmask4_eq l hl
  have m6 := fmask6_eq r hr
  simp only [loadTEnd, loadTInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext16, ext24f, ext32g,
    ext40g, ext48g, ext56g, BitVec.add_zero, r11, r12, r13, r14, m2, m3, m4, m6, fand_ite, ma0, mb0, mb1, mb2,
    mb3, mb4]
  refine ⟨by first | trivial | bv_omega, by first | trivial | rfl, ?_, ?_, ?_, ?_, ?_,
    fun _ => by first | trivial | rfl, ?_⟩
  · exact word_ofNat_value l a0 a1 ha0 ha1 _ ma1
  · exact word_ofNat_value34 l a2 a3 ha2 ha3 _ _ ma2 ma3
  · exact fhi_lo b1 b0 hb1 hb0
  · exact fhi_lo b3 b2 hb3 hb2
  · exact word_ofNat_value6 r b4 b5 hb4 hb5 _ mb5
  · intro reg h3 h4 h5 h6 h7 h8 h9 h15; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_loadT (state : State) (X Y : BitVec 64) (sX : SlotSafe X) (sY : SlotSafe Y)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2644))
    (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y) :
    Runs Program.image state (loadTEnd state) 35 35 := by
  apply run_path loadTInstructions
    [2644,2645,2646,2647,2648,2649,2650,2651,2652,2653,2654,2655,2656,2657,2658,2659,2660,2661,2662,2663,
     2664,2665,2666,2667,2668,2669,2670,2671,2672,2673,2674,2675,2676,2677,2678] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [loadTInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact load_ok _ _ _ _ X 0 sX (by decide) (by decide) (by simp [loadTInstructions, r11, ext0', wordAddress])
    · exact load_ok _ _ _ _ Y 0 sY (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r12, ext0', wordAddress])
    · rfl
    · exact load_ok _ _ _ _ X 16 sX (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r11, ext16', wordAddress])
    · exact load_ok _ _ _ _ X 24 sX (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r11, ext24f', wordAddress])
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact load_ok _ _ _ _ X 32 sX (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r11, ext32f', wordAddress])
    · rfl
    · rfl
    · rfl
    · exact load_ok _ _ _ _ X 40 sX (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r11, ext40f', wordAddress])
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact load_ok _ _ _ _ Y 16 sY (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r12, ext16', wordAddress])
    · exact load_ok _ _ _ _ Y 24 sY (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r12, ext24f', wordAddress])
    · rfl
    · rfl
    · exact load_ok _ _ _ _ Y 32 sY (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r12, ext32f', wordAddress])
    · exact load_ok _ _ _ _ Y 40 sY (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r12, ext40f', wordAddress])
    · rfl
    · rfl
    · exact load_ok _ _ _ _ Y 48 sY (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r12, show signExtend12 48#12 = 48#64 by decide,
          wordAddress])
    · exact load_ok _ _ _ _ Y 56 sY (by decide) (by decide) (by
        simp [loadTInstructions, execInstrBr, reg_pc, reg_set, r12, show signExtend12 56#12 = 56#64 by decide,
          wordAddress])
    all_goals rfl
  · intro i; fin_cases i <;> rfl


set_option maxRecDepth 100000 in
theorem cword_lt2 (c d : Prop) [Decidable c] [Decidable d] (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (if c then x else 0) * 2 ^ 32 + (if d then y else 0) < 2 ^ 64 := by
  have h1 : (if c then x else 0) < 2 ^ 32 := by split_ifs <;> omega
  have h2 : (if d then y else 0) < 2 ^ 32 := by split_ifs <;> omega
  generalize (if c then x else 0) = u at *
  generalize (if d then y else 0) = v at *
  omega



theorem prod320 (A0 A1 B0 B1 B2 : Nat) (h0 : A0 < 2 ^ 64) (h1 : A1 < 2 ^ 64) (g0 : B0 < 2 ^ 64) (g1 : B1 < 2 ^ 64)
    (g2 : B2 < 2 ^ 64) :
    (A0 + 2 ^ 64 * A1) * (B0 + 2 ^ 64 * B1 + 2 ^ 128 * B2) < 2 ^ 320 := by
  have : (A0 + 2 ^ 64 * A1) * (B0 + 2 ^ 64 * B1 + 2 ^ 128 * B2) < 2 ^ 128 * 2 ^ 192 :=
    Nat.mul_lt_mul'' (by omega) (by omega)
  omega

theorem prod_expand3 (A0 A1 B0 B1 B2 : Nat) :
    (A0 + 2 ^ 64 * A1) * (B0 + 2 ^ 64 * B1 + 2 ^ 128 * B2) =
      A0 * B0 + 2 ^ 64 * (A0 * B1 + A1 * B0) + 2 ^ 128 * (A0 * B2 + A1 * B1) + 2 ^ 192 * (A1 * B2) := by
  ring

theorem big128' (A B : Nat) (pa : 0 < A) (pb : 2 ^ 128 ≤ B) : 2 ^ 128 ≤ A * B := by
  have : 1 * 2 ^ 128 ≤ A * B := Nat.mul_le_mul pa pb
  omega

end HermiteSVP.RiscvCandidate.MulWide
