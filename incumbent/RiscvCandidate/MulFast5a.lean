import RiscvCandidate.MulFastBits

/-!
Fifth `mul64` fast path, loads 2756..2788: two operands of five or six limbs, each packed into
three 64-bit words (the sixth limb masked by the length), and the sign word.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def loadQInstructions : List Instr :=
  [.LD .x5 .x11 0, .LD .x6 .x12 0, .XOR .x15 .x5 .x6,
   .LD .x3 .x11 16, .LD .x4 .x11 24, .SLLI .x4 .x4 32, .ADD .x3 .x4 .x3,
   .LD .x4 .x11 32, .LD .x5 .x11 40, .SLLI .x5 .x5 32, .ADD .x4 .x5 .x4,
   .LD .x5 .x11 48, .LD .x6 .x11 56, .SLTIU .x7 .x13 6, .ADDI .x7 .x7 (BitVec.ofInt 12 (-1)),
   .AND .x6 .x6 .x7, .SLLI .x6 .x6 32, .ADD .x5 .x6 .x5,
   .LD .x6 .x12 16, .LD .x7 .x12 24, .SLLI .x7 .x7 32, .ADD .x6 .x7 .x6,
   .LD .x7 .x12 32, .LD .x8 .x12 40, .SLLI .x8 .x8 32, .ADD .x7 .x8 .x7,
   .LD .x8 .x12 48, .LD .x9 .x12 56, .SLTIU .x11 .x14 6, .ADDI .x11 .x11 (BitVec.ofInt 12 (-1)),
   .AND .x9 .x9 .x11, .SLLI .x9 .x9 32, .ADD .x8 .x9 .x8]
def loadQEnd (state : State) : State := loadQInstructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem loadQEnd_fields (state : State) (X Y : BitVec 64) (l r a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Nat)
    (hl : l < 2 ^ 64) (hr : r < 2 ^ 64)
    (ha0 : a0 < 2 ^ 32) (ha1 : a1 < 2 ^ 32) (ha2 : a2 < 2 ^ 32) (ha3 : a3 < 2 ^ 32) (ha4 : a4 < 2 ^ 32)
    (ha5 : a5 < 2 ^ 32)
    (hb0 : b0 < 2 ^ 32) (hb1 : b1 < 2 ^ 32) (hb2 : b2 < 2 ^ 32) (hb3 : b3 < 2 ^ 32) (hb4 : b4 < 2 ^ 32)
    (hb5 : b5 < 2 ^ 32)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2756))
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
    (mb5 : 6 ≤ r → state.getMem (Y + 56#64) = BitVec.ofNat 64 b5) :
    (loadQEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 2789) ∧
    (loadQEnd state).getReg .x15 = state.getMem X ^^^ state.getMem Y ∧
    (loadQEnd state).getReg .x3 = BitVec.ofNat 64 (a1 * 2 ^ 32 + a0) ∧
    (loadQEnd state).getReg .x4 = BitVec.ofNat 64 (a3 * 2 ^ 32 + a2) ∧
    (loadQEnd state).getReg .x5 = BitVec.ofNat 64 ((if 6 ≤ l then a5 else 0) * 2 ^ 32 + a4) ∧
    (loadQEnd state).getReg .x6 = BitVec.ofNat 64 (b1 * 2 ^ 32 + b0) ∧
    (loadQEnd state).getReg .x7 = BitVec.ofNat 64 (b3 * 2 ^ 32 + b2) ∧
    (loadQEnd state).getReg .x8 = BitVec.ofNat 64 ((if 6 ≤ r then b5 else 0) * 2 ^ 32 + b4) ∧
    (∀ address, (loadQEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
      reg ≠ .x11 → reg ≠ .x15 → (loadQEnd state).getReg reg = state.getReg reg) := by
  have m6l := fmask6_eq l hl
  have m6r := fmask6_eq r hr
  simp only [loadQEnd, loadQInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext16, ext24f, ext32g,
    ext40g, ext48g, ext56g, BitVec.add_zero, r11, r12, r13, r14, m6l, m6r, fand_ite, ma0, ma1, ma2, ma3, ma4,
    mb0, mb1, mb2, mb3, mb4]
  refine ⟨by first | trivial | bv_omega, by first | trivial | rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ => by first | trivial | rfl, ?_⟩
  · exact fhi_lo a1 a0 ha1 ha0
  · exact fhi_lo a3 a2 ha3 ha2
  · exact word_ofNat_value6 l a4 a5 ha4 ha5 _ ma5
  · exact fhi_lo b1 b0 hb1 hb0
  · exact fhi_lo b3 b2 hb3 hb2
  · exact word_ofNat_value6 r b4 b5 hb4 hb5 _ mb5
  · intro reg h3 h4 h5 h6 h7 h8 h9 h11 h15; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_loadQ (state : State) (X Y : BitVec 64) (sX : SlotSafe X) (sY : SlotSafe Y)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2756))
    (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y) :
    Runs Program.image state (loadQEnd state) 33 33 := by
  apply run_path loadQInstructions
    [2756,2757,2758,2759,2760,2761,2762,2763,2764,2765,2766,2767,2768,2769,2770,2771,2772,2773,2774,2775,
     2776,2777,2778,2779,2780,2781,2782,2783,2784,2785,2786,2787,2788] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [loadQInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact load_ok _ _ _ _ X 0 sX (by decide) (by decide) (by simp [loadQInstructions, r11, ext0', wordAddress])
    · exact load_ok _ _ _ _ Y 0 sY (by decide) (by decide) (by
        simp [loadQInstructions, execInstrBr, reg_pc, reg_set, r12, ext0', wordAddress])
    · rfl
    · exact load_ok _ _ _ _ X 16 sX (by decide) (by decide) (by
        simp [loadQInstructions, execInstrBr, reg_pc, reg_set, r11, ext16', wordAddress])
    · exact load_ok _ _ _ _ X 24 sX (by decide) (by decide) (by
        simp [loadQInstructions, execInstrBr, reg_pc, reg_set, r11, ext24f', wordAddress])
    · rfl
    · rfl
    · exact load_ok _ _ _ _ X 32 sX (by decide) (by decide) (by
        simp [loadQInstructions, execInstrBr, reg_pc, reg_set, r11, ext32f', wordAddress])
    · exact load_ok _ _ _ _ X 40 sX (by decide) (by decide) (by
        simp [loadQInstructions, execInstrBr, reg_pc, reg_set, r11, ext40f', wordAddress])
    · rfl
    · rfl
    · exact load_ok _ _ _ _ X 48 sX (by decide) (by decide) (by
        simp [loadQInstructions, execInstrBr, reg_pc, reg_set, r11, show signExtend12 48#12 = 48#64 by decide,
          wordAddress])
    · exact load_ok _ _ _ _ X 56 sX (by decide) (by decide) (by
        simp [loadQInstructions, execInstrBr, reg_pc, reg_set, r11, show signExtend12 56#12 = 56#64 by decide,
          wordAddress])
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact load_ok _ _ _ _ Y 16 sY (by decide) (by decide) (by
        simp [loadQInstructions, execInstrBr, reg_pc, reg_set, r12, ext16', wordAddress])
    · exact load_ok _ _ _ _ Y 24 sY (by decide) (by decide) (by
        simp [loadQInstructions, execInstrBr, reg_pc, reg_set, r12, ext24f', wordAddress])
    · rfl
    · rfl
    · exact load_ok _ _ _ _ Y 32 sY (by decide) (by decide) (by
        simp [loadQInstructions, execInstrBr, reg_pc, reg_set, r12, ext32f', wordAddress])
    · exact load_ok _ _ _ _ Y 40 sY (by decide) (by decide) (by
        simp [loadQInstructions, execInstrBr, reg_pc, reg_set, r12, ext40f', wordAddress])
    · rfl
    · rfl
    · exact load_ok _ _ _ _ Y 48 sY (by decide) (by decide) (by
        simp [loadQInstructions, execInstrBr, reg_pc, reg_set, r12, show signExtend12 48#12 = 48#64 by decide,
          wordAddress])
    · exact load_ok _ _ _ _ Y 56 sY (by decide) (by decide) (by
        simp [loadQInstructions, execInstrBr, reg_pc, reg_set, r12, show signExtend12 56#12 = 56#64 by decide,
          wordAddress])
    all_goals rfl
  · intro i; fin_cases i <;> rfl

end HermiteSVP.RiscvCandidate.MulWide
