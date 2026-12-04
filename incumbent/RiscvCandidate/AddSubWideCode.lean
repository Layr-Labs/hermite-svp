import RiscvCandidate.MulWideCode
import RiscvCandidate.AddSubWideMath
import RiscvCandidate.ProgramFast

/-!
Machine segments of the frame-free signed addition/subtraction block `addsub`
at image indices 1712..1831.
-/
namespace HermiteSVP.RiscvCandidate.AddSubWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ### Word lemmas -/

theorem add_word (a b c : ℕ) (ha : a < B) (hb : b < B) (hc : c ≤ 1) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b + BitVec.ofNat 64 c = BitVec.ofNat 64 (a + b + c) := by
  rw [BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]

theorem add_hi (a b c : ℕ) (ha : a < B) (hb : b < B) (hc : c ≤ 1) :
    BitVec.ofNat 64 (a + b + c) >>> 32 = BitVec.ofNat 64 ((a + b + c) / B) :=
  unpack_hi _ (by have hB : B = 4294967296 := rfl; show a + b + c < 2 ^ 64; omega)

theorem add_lo (a b c : ℕ) (ha : a < B) (hb : b < B) (hc : c ≤ 1) :
    BitVec.ofNat 64 (a + b + c) &&& (BitVec.allOnes 64 >>> 32) = BitVec.ofNat 64 ((a + b + c) % B) :=
  unpack_lo _ (by have hB : B = 4294967296 := rfl; show a + b + c < 2 ^ 64; omega)

theorem sub_toNat (a b c : ℕ) (ha : a < B) (hb : b < B) (hc : c ≤ 1) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b - BitVec.ofNat 64 c).toNat =
      if a < b + c then 2 ^ 64 - (b + c - a) else a - b - c := by
  have hB : B = 4294967296 := rfl
  rw [hB] at ha hb
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  split <;> omega

theorem sub_hi (a b c : ℕ) (ha : a < B) (hb : b < B) (hc : c ≤ 1) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b - BitVec.ofNat 64 c) >>> 63 =
      BitVec.ofNat 64 (if a < b + c then 1 else 0) := by
  have hB : B = 4294967296 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, sub_toNat a b c ha hb hc, Nat.shiftRight_eq_div_pow]
  rw [hB] at ha hb
  split <;> simp <;> omega

theorem sub_lo (a b c : ℕ) (ha : a < B) (hb : b < B) (hc : c ≤ 1) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b - BitVec.ofNat 64 c) &&& (BitVec.allOnes 64 >>> 32) =
      BitVec.ofNat 64 ((a + B - b - c) % B) := by
  have hB : B = 4294967296 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_allOnes, sub_toNat a b c ha hb hc,
    Nat.shiftRight_eq_div_pow, show (2 ^ 64 - 1) / 2 ^ 32 = 2 ^ 32 - 1 by norm_num,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  rw [hB] at ha hb ⊢
  split <;> omega

/-! ### Jumps -/

theorem run_jal (state : State) (index : Nat) (offset : BitVec 21)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index)) (bounded : index < 2 ^ 40)
    (decoded : (fastCode (index)).bind decodeInstruction = some (.base (.JAL .x0 offset))) :
    Runs Program.image state (execInstrBr state (.JAL .x0 offset)) 1 1 :=
  Runs.ordinary (fetch_fast Program.image state index _ bounded pc decoded) (by rfl)

theorem jal_regs (state : State) (offset : BitVec 21) (reg : Reg) :
    (execInstrBr state (.JAL .x0 offset)).getReg reg = state.getReg reg := by
  cases reg <;> simp [execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg]

theorem jal_mem (state : State) (offset : BitVec 21) (a : BitVec 64) :
    (execInstrBr state (.JAL .x0 offset)).getMem a = state.getMem a := rfl

theorem jal_pc (state : State) (offset : BitVec 21) :
    (execInstrBr state (.JAL .x0 offset)).pc = state.pc + signExtend21 offset := by
  simp [execInstrBr, MachineState.setPC, MachineState.setReg]

/-! ### Header -/

def headInstructions : List Instr :=
  [.LD .x5 .x11 0, .LD .x6 .x12 0, .XOR .x6 .x6 .x13, .LD .x7 .x11 8, .LD .x8 .x12 8]
def headEnd (state : State) : State := headInstructions.foldl execInstrBr state

theorem headEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1712)) :
    (headEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1717) ∧
    (headEnd state).getReg .x5 = state.getMem (state.getReg .x11) ∧
    (headEnd state).getReg .x6 = state.getMem (state.getReg .x12) ^^^ state.getReg .x13 ∧
    (headEnd state).getReg .x7 = state.getMem (state.getReg .x11 + 8#64) ∧
    (headEnd state).getReg .x8 = state.getMem (state.getReg .x12 + 8#64) ∧
    (∀ address, (headEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → (headEnd state).getReg reg = state.getReg reg) := by
  simp only [headEnd, headInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero]
  refine ⟨by bv_omega, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg a b c d; cases reg <;> simp_all [reg_zero]

theorem run_head (state : State) (X Y : BitVec 64) (sX : SlotSafe X) (sY : SlotSafe Y)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1712))
    (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y) :
    Runs Program.image state (headEnd state) 5 5 := by
  apply run_path headInstructions [1712, 1713, 1714, 1715, 1716] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [headInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact load_ok _ _ _ _ X 0 sX (by decide) (by decide) (by simp [headInstructions, r11, ext0', wordAddress])
    · exact load_ok _ _ _ _ Y 0 sY (by decide) (by decide) (by
        simp [headInstructions, execInstrBr, reg_pc, reg_set, r12, ext0', wordAddress])
    · rfl
    · exact load_ok _ _ _ _ X 8 sX (by decide) (by decide) (by
        simp [headInstructions, execInstrBr, reg_pc, reg_set, r11, ext8', wordAddress])
    · exact load_ok _ _ _ _ Y 8 sY (by decide) (by decide) (by
        simp [headInstructions, execInstrBr, reg_pc, reg_set, r12, ext8', wordAddress])
  · intro i; fin_cases i <;> rfl

/-! ### Operand swap (both paths) -/

def swapInstructions (sub : Bool) : List Instr :=
  [.ADDI .x9 .x11 0, .ADDI .x11 .x12 0, .ADDI .x12 .x9 0, .ADDI .x9 .x7 0, .ADDI .x7 .x8 0,
    .ADDI .x8 .x9 0] ++ (if sub then [.ADDI .x5 .x6 0] else [])
def swapEnd (sub : Bool) (state : State) : State := (swapInstructions sub).foldl execInstrBr state
def swapBase (sub : Bool) : Nat := if sub then 1821 else 1757
def swapLen (sub : Bool) : Nat := if sub then 7 else 6

theorem swapEnd_fields (sub : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * swapBase sub)) :
    (swapEnd sub state).pc = BitVec.ofNat 64 (4096 + 4 * (swapBase sub + swapLen sub)) ∧
    (swapEnd sub state).getReg .x11 = state.getReg .x12 ∧
    (swapEnd sub state).getReg .x12 = state.getReg .x11 ∧
    (swapEnd sub state).getReg .x7 = state.getReg .x8 ∧
    (swapEnd sub state).getReg .x8 = state.getReg .x7 ∧
    (swapEnd sub state).getReg .x5 = (if sub then state.getReg .x6 else state.getReg .x5) ∧
    (∀ address, (swapEnd sub state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x12 →
      (swapEnd sub state).getReg reg = state.getReg reg) := by
  cases sub <;>
  simp only [swapEnd, swapInstructions, swapBase, swapLen, List.foldl_cons, List.foldl_nil,
    List.cons_append, List.nil_append, List.append_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, BitVec.add_zero, reg_zero, Bool.false_eq_true] <;>
  refine ⟨by bv_omega, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩ <;>
  (try first | rfl | trivial) <;>
  (intro reg a b c d e f; cases reg <;> simp_all [reg_zero])

theorem run_swap (sub : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * swapBase sub)) :
    Runs Program.image state (swapEnd sub state) (swapLen sub) (swapLen sub) := by
  cases sub
  · apply run_path (swapInstructions false) [1757, 1758, 1759, 1760, 1761, 1762] state rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;>
        simp [swapInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc, swapBase] <;> bv_omega
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
  · apply run_path (swapInstructions true) [1821, 1822, 1823, 1824, 1825, 1826, 1827] state rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;>
        simp [swapInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc, swapBase] <;> bv_omega
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl

/-! ### Shared setup of the digit loops -/

def setupInstructions : List Instr :=
  [.SD .x10 .x5 0, .ADDI .x3 .x0 (BitVec.ofInt 12 (-1)), .SRLI .x3 .x3 32,
   .SLLI .x9 .x8 3, .ADD .x9 .x9 .x12, .ADDI .x9 .x9 16,
   .SLLI .x15 .x7 3, .ADD .x15 .x15 .x11, .ADDI .x15 .x15 16,
   .ADDI .x11 .x11 16, .ADDI .x12 .x12 16, .ADDI .x14 .x10 16, .ADDI .x4 .x0 0]
def setupEnd (state : State) : State := setupInstructions.foldl execInstrBr state
def goBase (sub : Bool) : Nat := if sub then 1780 else 1719

theorem setupEnd_fields (sub : Bool) (state : State) (D X Y : BitVec 64) (la lb : Nat)
    (ha : la < 2 ^ 20) (hb : lb < 2 ^ 20)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * goBase sub))
    (r10 : state.getReg .x10 = D) (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (r7 : state.getReg .x7 = BitVec.ofNat 64 la) (r8 : state.getReg .x8 = BitVec.ofNat 64 lb) :
    (setupEnd state).pc = BitVec.ofNat 64 (4096 + 4 * (goBase sub + 13)) ∧
    (setupEnd state).getReg .x3 = BitVec.allOnes 64 >>> 32 ∧
    (setupEnd state).getReg .x9 = limbA Y lb ∧
    (setupEnd state).getReg .x15 = limbA X la ∧
    (setupEnd state).getReg .x11 = limbA X 0 ∧
    (setupEnd state).getReg .x12 = limbA Y 0 ∧
    (setupEnd state).getReg .x14 = limbA D 0 ∧
    (setupEnd state).getReg .x4 = BitVec.ofNat 64 0 ∧
    (∀ address, (setupEnd state).getMem address =
      if address = D then state.getReg .x5 else state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x14 → reg ≠ .x15 →
      (setupEnd state).getReg reg = state.getReg reg) := by
  simp only [setupEnd, setupInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext16, extm1, BitVec.add_zero, reg_zero, r10, r11, r12, r7, r8]
  refine ⟨by cases sub <;> simp [goBase] <;> bv_omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | (unfold limbA wordAddress; rfl))
  · exact len_addr Y lb hb
  · exact len_addr X la ha
  · intro reg a b c d e f g; cases reg <;> simp_all [reg_zero]

theorem run_setup (sub : Bool) (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * goBase sub)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (setupEnd state) 13 13 := by
  cases sub
  · apply run_path setupInstructions (List.range' 1719 13) state rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;>
        simp [setupInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc, goBase] <;> bv_omega
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · exact store_ok _ _ _ _ D 0 sD (by decide) (by decide) (by simp [setupInstructions, r10, ext0', wordAddress])
      all_goals rfl
    · intro i; fin_cases i <;> rfl
  · apply run_path setupInstructions (List.range' 1780 13) state rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;>
        simp [setupInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc, goBase] <;> bv_omega
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · exact store_ok _ _ _ _ D 0 sD (by decide) (by decide) (by simp [setupInstructions, r10, ext0', wordAddress])
      all_goals rfl
    · intro i; fin_cases i <;> rfl

/-! ### Digit semantics shared by both paths -/

def digitOut (sub : Bool) (a b c : ℕ) : ℕ := if sub then (a + B - b - c) % B else (a + b + c) % B
def carryOut (sub : Bool) (a b c : ℕ) : ℕ := if sub then (if a < b + c then 1 else 0) else (a + b + c) / B
def opStep (sub : Bool) (a b : ℕ → ℕ) : ℕ → (ℕ → ℕ) × ℕ := if sub then subStep a b else addStep a b

theorem opStep_zero (sub : Bool) (a b : ℕ → ℕ) : opStep sub a b 0 = (fun _ => 0, 0) := by
  cases sub <;> rfl

theorem opStep_succ (sub : Bool) (a b : ℕ → ℕ) (k : ℕ) :
    opStep sub a b (k + 1) =
      (Function.update (opStep sub a b k).1 k (digitOut sub (a k) (b k) (opStep sub a b k).2),
        carryOut sub (a k) (b k) (opStep sub a b k).2) := by
  cases sub <;> simp only [opStep, digitOut, carryOut, addStep, subStep, Bool.false_eq_true, ↓reduceIte]

theorem opStep_carry (sub : Bool) (a b : ℕ → ℕ) (ha : ∀ x, a x < B) (hb : ∀ x, b x < B) (k : ℕ) :
    (opStep sub a b k).2 ≤ 1 := by
  cases sub
  · exact (addStep_spec a b ha hb k).1
  · exact (subStep_spec a b ha hb k).1

def opW (sub : Bool) (x y : BitVec 64) : BitVec 64 := if sub then x - y else x + y
def shiftOf (sub : Bool) : Nat := if sub then 63 else 32

theorem com_word (sub : Bool) (a b c : ℕ) (ha : a < B) (hb : b < B) (hc : c ≤ 1) :
    opW sub (opW sub (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) (BitVec.ofNat 64 c) >>> shiftOf sub =
      BitVec.ofNat 64 (carryOut sub a b c) ∧
    opW sub (opW sub (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) (BitVec.ofNat 64 c) &&&
      (BitVec.allOnes 64 >>> 32) = BitVec.ofNat 64 (digitOut sub a b c) := by
  cases sub
  · simp only [opW, shiftOf, carryOut, digitOut, Bool.false_eq_true, ↓reduceIte]
    rw [add_word a b c ha hb hc]; exact ⟨add_hi a b c ha hb hc, add_lo a b c ha hb hc⟩
  · simp only [opW, shiftOf, carryOut, digitOut, ↓reduceIte]
    exact ⟨sub_hi a b c ha hb hc, sub_lo a b c ha hb hc⟩

/-! ### Common digit loop -/

def comInstructions (sub : Bool) : List Instr :=
  [.LD .x5 .x11 0, .LD .x6 .x12 0, if sub then .SUB .x5 .x5 .x6 else .ADD .x5 .x5 .x6,
   if sub then .SUB .x5 .x5 .x4 else .ADD .x5 .x5 .x4, .SRLI .x4 .x5 (if sub then 63 else 32),
   .AND .x5 .x5 .x3, .SD .x14 .x5 0, .ADDI .x11 .x11 8, .ADDI .x12 .x12 8, .ADDI .x14 .x14 8]
def comBody (sub : Bool) (state : State) : State := (comInstructions sub).foldl execInstrBr state
def comBase (sub : Bool) : Nat := if sub then 1794 else 1733

def comVal (sub : Bool) (state : State) : BitVec 64 :=
  opW sub (opW sub (state.getMem (state.getReg .x11)) (state.getMem (state.getReg .x12))) (state.getReg .x4)

theorem comBody_fields (sub : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * comBase sub)) :
    (comBody sub state).pc = BitVec.ofNat 64 (4096 + 4 * (comBase sub + 10)) ∧
    (comBody sub state).getReg .x11 = state.getReg .x11 + 8#64 ∧
    (comBody sub state).getReg .x12 = state.getReg .x12 + 8#64 ∧
    (comBody sub state).getReg .x14 = state.getReg .x14 + 8#64 ∧
    (comBody sub state).getReg .x4 = comVal sub state >>> shiftOf sub ∧
    (∀ address, (comBody sub state).getMem address =
      if address = state.getReg .x14 then comVal sub state &&& state.getReg .x3 else state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x14 →
      (comBody sub state).getReg reg = state.getReg reg) := by
  cases sub <;>
  simp only [comBody, comInstructions, comBase, comVal, opW, shiftOf, List.foldl_cons, List.foldl_nil,
    execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem,
    mem_set, reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, Bool.false_eq_true] <;>
  refine ⟨by bv_omega, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩ <;>
  (try first | rfl | trivial) <;>
  (intro reg a b c d e f; cases reg <;> simp_all [reg_zero])

theorem run_comBody (sub : Bool) (state : State) (D X Y : BitVec 64) (sD : SlotSafe D) (sX : SlotSafe X)
    (sY : SlotSafe Y) (k : Nat) (hk : k < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * comBase sub)) (r11 : state.getReg .x11 = limbA X k)
    (r12 : state.getReg .x12 = limbA Y k) (r14 : state.getReg .x14 = limbA D k) :
    Runs Program.image state (comBody sub state) 10 10 := by
  cases sub
  · apply run_path (comInstructions false) (List.range' 1733 10) state rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;>
        simp [comInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc, comBase] <;> bv_omega
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · exact load_ok _ _ _ _ X (16 + 8 * k) sX (by omega) (by omega) (by simp [comInstructions, r11, ext0', limbA])
      · exact load_ok _ _ _ _ Y (16 + 8 * k) sY (by omega) (by omega) (by
          simp [comInstructions, execInstrBr, reg_pc, reg_set, r12, ext0', limbA])
      · rfl
      · rfl
      · rfl
      · rfl
      · exact store_ok _ _ _ _ D (16 + 8 * k) sD (by omega) (by omega) (by
          simp [comInstructions, execInstrBr, reg_pc, reg_set, r14, ext0', limbA])
      all_goals rfl
    · intro i; fin_cases i <;> rfl
  · apply run_path (comInstructions true) (List.range' 1794 10) state rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;>
        simp [comInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc, comBase] <;> bv_omega
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · exact load_ok _ _ _ _ X (16 + 8 * k) sX (by omega) (by omega) (by simp [comInstructions, r11, ext0', limbA])
      · exact load_ok _ _ _ _ Y (16 + 8 * k) sY (by omega) (by omega) (by
          simp [comInstructions, execInstrBr, reg_pc, reg_set, r12, ext0', limbA])
      · rfl
      · rfl
      · rfl
      · rfl
      · exact store_ok _ _ _ _ D (16 + 8 * k) sD (by omega) (by omega) (by
          simp [comInstructions, execInstrBr, reg_pc, reg_set, r14, ext0', limbA])
      all_goals rfl
    · intro i; fin_cases i <;> rfl

theorem limbA_succ (D : BitVec 64) (k : Nat) : limbA D k + 8#64 = limbA D (k + 1) := by
  rw [limbA, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, wa_add, limbA]; ring_nf

theorem limbA_ne' {D : BitVec 64} (sD : SlotSafe D) (x y : Nat) (hx : x < 500) (hy : y < 500) (h : x ≠ y) :
    limbA D x ≠ limbA D y := wa_ne sD _ _ (by omega) (by omega) (by omega)

theorem limbA_sep {X D : BitVec 64} (sX : SlotSafe X) (sD : SlotSafe D) (sep : SlotsDisjoint X D)
    (x y : Nat) (hx : x < 500) (hy : y < 500) : limbA X x ≠ limbA D y := by
  unfold limbA; exact wa_sep sX sD sep _ _ (by omega) (by omega)

/-- Shared memory invariant of the digit loops. -/
theorem step_mem (sub : Bool) (a b : ℕ → ℕ) (k x : ℕ) (hx : x < k) :
    (opStep sub a b (k + 1)).1 x = (opStep sub a b k).1 x := by
  rw [opStep_succ]; exact Function.update_of_ne (by omega) _ _

theorem step_top (sub : Bool) (a b : ℕ → ℕ) (k : ℕ) :
    (opStep sub a b (k + 1)).1 k = digitOut sub (a k) (b k) (opStep sub a b k).2 := by
  rw [opStep_succ]; exact Function.update_self _ _ _

theorem run_com (sub : Bool) (D X Y : BitVec 64) (sD : SlotSafe D) (sX : SlotSafe X) (sY : SlotSafe Y)
    (sepX : SlotsDisjoint X D) (sepY : SlotsDisjoint Y D) (a b : ℕ → ℕ) (ha : ∀ x, a x < B)
    (hb : ∀ x, b x < B) (lb : Nat) (hlb : lb < 256) :
    ∀ (count k : Nat) (state : State), k + count = lb → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * comBase sub) →
      state.getReg .x11 = limbA X k → state.getReg .x12 = limbA Y k → state.getReg .x14 = limbA D k →
      state.getReg .x9 = limbA Y lb → state.getReg .x3 = BitVec.allOnes 64 >>> 32 →
      state.getReg .x4 = BitVec.ofNat 64 (opStep sub a b k).2 →
      (∀ x < lb, state.getMem (limbA X x) = BitVec.ofNat 64 (a x)) →
      (∀ x < lb, state.getMem (limbA Y x) = BitVec.ofNat 64 (b x)) →
      (∀ x < k, state.getMem (limbA D x) = BitVec.ofNat 64 ((opStep sub a b k).1 x)) →
      ∃ finish, Runs Program.image state finish (11 * count) (11 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * (comBase sub + 11)) ∧
        finish.getReg .x11 = limbA X lb ∧ finish.getReg .x12 = limbA Y lb ∧
        finish.getReg .x14 = limbA D lb ∧
        finish.getReg .x4 = BitVec.ofNat 64 (opStep sub a b lb).2 ∧
        (∀ x < lb, finish.getMem (limbA D x) = BitVec.ofNat 64 ((opStep sub a b lb).1 x)) ∧
        (∀ address, (∀ x, k ≤ x → x < lb → address ≠ limbA D x) →
          finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x14 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro k state h0 h; omega
  | succ count ih =>
    intro k state total _ pc r11 r12 r14 r9 r3 r4 xmem ymem dmem
    have f1 := comBody_fields sub state pc
    have run1 := run_comBody sub state D X Y sD sX sY k (by omega) pc r11 r12 r14
    let s1 := comBody sub state
    have cw := com_word sub (a k) (b k) (opStep sub a b k).2 (ha k) (hb k) (opStep_carry sub a b ha hb k)
    have cv : comVal sub state = opW sub (opW sub (BitVec.ofNat 64 (a k)) (BitVec.ofNat 64 (b k)))
        (BitVec.ofNat 64 (opStep sub a b k).2) := by
      unfold comVal; rw [r11, r12, r4, xmem k (by omega), ymem k (by omega)]
    have x11 : s1.getReg .x11 = limbA X (k + 1) := by rw [f1.2.1, r11, limbA_succ]
    have x12 : s1.getReg .x12 = limbA Y (k + 1) := by rw [f1.2.2.1, r12, limbA_succ]
    have x14 : s1.getReg .x14 = limbA D (k + 1) := by rw [f1.2.2.2.1, r14, limbA_succ]
    have x4 : s1.getReg .x4 = BitVec.ofNat 64 (opStep sub a b (k + 1)).2 := by
      rw [f1.2.2.2.2.1, cv, cw.1, opStep_succ]
    have frame1 : ∀ address, address ≠ limbA D k → s1.getMem address = state.getMem address := by
      intro address h; rw [f1.2.2.2.2.2.1, r14, if_neg h]
    have dmem1 : ∀ x < k + 1, s1.getMem (limbA D x) = BitVec.ofNat 64 ((opStep sub a b (k + 1)).1 x) := by
      intro x hx
      by_cases h : x = k
      · subst h; rw [f1.2.2.2.2.2.1, r14, if_pos rfl, cv, r3, cw.2, step_top]
      · rw [frame1 _ (limbA_ne' sD _ _ (by omega) (by omega) h), dmem x (by omega), step_mem _ _ _ _ _ (by omega)]
    have regs1 := f1.2.2.2.2.2.2
    have cmp : (s1.getReg .x12 = s1.getReg .x9) ↔ k + 1 = lb := by
      rw [x12, regs1 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r9]
      constructor
      · intro e; by_contra h; exact limbA_ne' sY _ _ (by omega) (by omega) h e
      · intro e; rw [e]
    have bne_dec : ∀ off : BitVec 13, off = BitVec.ofInt 13 (-40) →
        (fastCode (comBase sub + 10)).bind decodeInstruction = some (.base (.BNE .x12 .x9 off)) := by
      intro off e; subst e; cases sub <;> rfl
    by_cases last : count = 0
    · subst last
      have run2 := run_bne_fall s1 (comBase sub + 10) .x12 .x9 _ f1.1 (by cases sub <;> decide)
        (bne_dec _ rfl) (cmp.mpr (by omega))
      refine ⟨_, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, x11, show k + 1 = lb by omega]
      · rw [reg_pc, x12, show k + 1 = lb by omega]
      · rw [reg_pc, x14, show k + 1 = lb by omega]
      · rw [reg_pc, x4, show k + 1 = lb by omega]
      · intro x hx; rw [mem_pc, ← show k + 1 = lb by omega]; exact dmem1 x (by omega)
      · intro address outside; rw [mem_pc, frame1 address (outside k le_rfl (by omega))]
      · intro reg a b c d e f; rw [reg_pc, regs1 reg a b c d e f]
    · have run2 := run_bne_taken s1 (comBase sub + 10) .x12 .x9 _ f1.1 (by cases sub <;> decide)
        (bne_dec _ rfl) (fun e => absurd (cmp.mp e) (by omega))
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-40)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * comBase sub) := by
        show (comBody sub state).pc + _ = _; rw [f1.1]; cases sub <;> decide
      obtain ⟨finish, run3, p3, y11, y12, y14, y4, mem3, frame3, regs3⟩ :=
        ih (k + 1) s2 (by omega) (by omega) pc2 (by rw [reg_pc, x11]) (by rw [reg_pc, x12])
          (by rw [reg_pc, x14])
          (by rw [reg_pc, regs1 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r9])
          (by rw [reg_pc, regs1 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r3])
          (by rw [reg_pc, x4])
          (by intro x hx; rw [mem_pc, frame1 _ (limbA_sep sX sD sepX _ _ (by omega) (by omega)), xmem x hx])
          (by intro x hx; rw [mem_pc, frame1 _ (limbA_sep sY sD sepY _ _ (by omega) (by omega)), ymem x hx])
          (by intro x hx; rw [mem_pc]; exact dmem1 x hx)
      have run := (run1.thenDo run2).thenDo run3
      rw [show 10 + 1 + 11 * count = 11 * (count + 1) by ring] at run
      refine ⟨finish, run, p3, y11, y12, y14, y4, mem3, ?_, ?_⟩
      · intro address outside
        rw [frame3 address (fun y h1 h2 => outside y (by omega) h2), mem_pc,
          frame1 address (outside k le_rfl (by omega))]
      · intro reg a b c d e f; rw [regs3 reg a b c d e f, reg_pc, regs1 reg a b c d e f]

/-! ### Tail digit loop: the longer operand plus the running carry or borrow -/

def tailInstructions (sub : Bool) : List Instr :=
  [.LD .x5 .x11 0, if sub then .SUB .x5 .x5 .x4 else .ADD .x5 .x5 .x4,
   .SRLI .x4 .x5 (if sub then 63 else 32), .AND .x5 .x5 .x3, .SD .x14 .x5 0,
   .ADDI .x11 .x11 8, .ADDI .x14 .x14 8]
def tailBody (sub : Bool) (state : State) : State := (tailInstructions sub).foldl execInstrBr state
def tailBase (sub : Bool) : Nat := if sub then 1806 else 1745

def tailVal (sub : Bool) (state : State) : BitVec 64 :=
  opW sub (state.getMem (state.getReg .x11)) (state.getReg .x4)

theorem opW_zero (sub : Bool) (x y : BitVec 64) : opW sub (opW sub x (BitVec.ofNat 64 0)) y = opW sub x y := by
  cases sub <;> simp [opW]

theorem tailBody_fields (sub : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * tailBase sub)) :
    (tailBody sub state).pc = BitVec.ofNat 64 (4096 + 4 * (tailBase sub + 7)) ∧
    (tailBody sub state).getReg .x11 = state.getReg .x11 + 8#64 ∧
    (tailBody sub state).getReg .x14 = state.getReg .x14 + 8#64 ∧
    (tailBody sub state).getReg .x4 = tailVal sub state >>> shiftOf sub ∧
    (∀ address, (tailBody sub state).getMem address =
      if address = state.getReg .x14 then tailVal sub state &&& state.getReg .x3 else state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x11 → reg ≠ .x14 →
      (tailBody sub state).getReg reg = state.getReg reg) := by
  cases sub <;>
  simp only [tailBody, tailInstructions, tailBase, tailVal, opW, shiftOf, List.foldl_cons, List.foldl_nil,
    execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem,
    mem_set, reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, Bool.false_eq_true] <;>
  refine ⟨by bv_omega, ?_, ?_, ?_, fun _ => ?_, ?_⟩ <;>
  (try first | rfl | trivial) <;>
  (intro reg a b c d; cases reg <;> simp_all [reg_zero])

theorem run_tailBody (sub : Bool) (state : State) (D X : BitVec 64) (sD : SlotSafe D) (sX : SlotSafe X)
    (k : Nat) (hk : k < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * tailBase sub)) (r11 : state.getReg .x11 = limbA X k)
    (r14 : state.getReg .x14 = limbA D k) :
    Runs Program.image state (tailBody sub state) 7 7 := by
  cases sub
  · apply run_path (tailInstructions false) (List.range' 1745 7) state rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;>
        simp [tailInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc, tailBase] <;> bv_omega
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · exact load_ok _ _ _ _ X (16 + 8 * k) sX (by omega) (by omega) (by simp [tailInstructions, r11, ext0', limbA])
      · rfl
      · rfl
      · rfl
      · exact store_ok _ _ _ _ D (16 + 8 * k) sD (by omega) (by omega) (by
          simp [tailInstructions, execInstrBr, reg_pc, reg_set, r14, ext0', limbA])
      all_goals rfl
    · intro i; fin_cases i <;> rfl
  · apply run_path (tailInstructions true) (List.range' 1806 7) state rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;>
        simp [tailInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc, tailBase] <;> bv_omega
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · exact load_ok _ _ _ _ X (16 + 8 * k) sX (by omega) (by omega) (by simp [tailInstructions, r11, ext0', limbA])
      · rfl
      · rfl
      · rfl
      · exact store_ok _ _ _ _ D (16 + 8 * k) sD (by omega) (by omega) (by
          simp [tailInstructions, execInstrBr, reg_pc, reg_set, r14, ext0', limbA])
      all_goals rfl
    · intro i; fin_cases i <;> rfl

theorem run_tail (sub : Bool) (D X : BitVec 64) (sD : SlotSafe D) (sX : SlotSafe X)
    (sepX : SlotsDisjoint X D) (a b : ℕ → ℕ) (ha : ∀ x, a x < B)
    (hb : ∀ x, b x < B) (lb la : Nat) (hla : la < 256) (hb0 : ∀ x, lb ≤ x → b x = 0) :
    ∀ (count k : Nat) (state : State), k + count = la → 0 < count → lb ≤ k →
      state.pc = BitVec.ofNat 64 (4096 + 4 * tailBase sub) →
      state.getReg .x11 = limbA X k → state.getReg .x14 = limbA D k →
      state.getReg .x15 = limbA X la → state.getReg .x3 = BitVec.allOnes 64 >>> 32 →
      state.getReg .x4 = BitVec.ofNat 64 (opStep sub a b k).2 →
      (∀ x < la, state.getMem (limbA X x) = BitVec.ofNat 64 (a x)) →
      (∀ x < k, state.getMem (limbA D x) = BitVec.ofNat 64 ((opStep sub a b k).1 x)) →
      ∃ finish, Runs Program.image state finish (8 * count) (8 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * (tailBase sub + 8)) ∧
        finish.getReg .x14 = limbA D la ∧
        finish.getReg .x4 = BitVec.ofNat 64 (opStep sub a b la).2 ∧
        (∀ x < la, finish.getMem (limbA D x) = BitVec.ofNat 64 ((opStep sub a b la).1 x)) ∧
        (∀ address, (∀ x, k ≤ x → x < la → address ≠ limbA D x) →
          finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x11 → reg ≠ .x14 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro k state h0 h; omega
  | succ count ih =>
    intro k state total _ hk pc r11 r14 r15 r3 r4 xmem dmem
    have f1 := tailBody_fields sub state pc
    have run1 := run_tailBody sub state D X sD sX k (by omega) pc r11 r14
    let s1 := tailBody sub state
    have cw := com_word sub (a k) (b k) (opStep sub a b k).2 (ha k) (hb k) (opStep_carry sub a b ha hb k)
    have cv : tailVal sub state = opW sub (opW sub (BitVec.ofNat 64 (a k)) (BitVec.ofNat 64 (b k)))
        (BitVec.ofNat 64 (opStep sub a b k).2) := by
      unfold tailVal; rw [r11, r4, xmem k (by omega), hb0 k hk, opW_zero]
    have x11 : s1.getReg .x11 = limbA X (k + 1) := by rw [f1.2.1, r11, limbA_succ]
    have x14 : s1.getReg .x14 = limbA D (k + 1) := by rw [f1.2.2.1, r14, limbA_succ]
    have x4 : s1.getReg .x4 = BitVec.ofNat 64 (opStep sub a b (k + 1)).2 := by
      rw [f1.2.2.2.1, cv, cw.1, opStep_succ]
    have frame1 : ∀ address, address ≠ limbA D k → s1.getMem address = state.getMem address := by
      intro address h; rw [f1.2.2.2.2.1, r14, if_neg h]
    have dmem1 : ∀ x < k + 1, s1.getMem (limbA D x) = BitVec.ofNat 64 ((opStep sub a b (k + 1)).1 x) := by
      intro x hx
      by_cases h : x = k
      · subst h; rw [f1.2.2.2.2.1, r14, if_pos rfl, cv, r3, cw.2, step_top]
      · rw [frame1 _ (limbA_ne' sD _ _ (by omega) (by omega) h), dmem x (by omega), step_mem _ _ _ _ _ (by omega)]
    have regs1 := f1.2.2.2.2.2
    have cmp : (s1.getReg .x11 = s1.getReg .x15) ↔ k + 1 = la := by
      rw [x11, regs1 .x15 (by decide) (by decide) (by decide) (by decide), r15]
      constructor
      · intro e; by_contra h; exact limbA_ne' sX _ _ (by omega) (by omega) h e
      · intro e; rw [e]
    have bne_dec : ∀ off : BitVec 13, off = BitVec.ofInt 13 (-28) →
        (fastCode (tailBase sub + 7)).bind decodeInstruction = some (.base (.BNE .x11 .x15 off)) := by
      intro off e; subst e; cases sub <;> rfl
    by_cases last : count = 0
    · subst last
      have run2 := run_bne_fall s1 (tailBase sub + 7) .x11 .x15 _ f1.1 (by cases sub <;> decide)
        (bne_dec _ rfl) (cmp.mpr (by omega))
      refine ⟨_, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, x14, show k + 1 = la by omega]
      · rw [reg_pc, x4, show k + 1 = la by omega]
      · intro x hx; rw [mem_pc, ← show k + 1 = la by omega]; exact dmem1 x (by omega)
      · intro address outside; rw [mem_pc, frame1 address (outside k le_rfl (by omega))]
      · intro reg a b c d; rw [reg_pc, regs1 reg a b c d]
    · have run2 := run_bne_taken s1 (tailBase sub + 7) .x11 .x15 _ f1.1 (by cases sub <;> decide)
        (bne_dec _ rfl) (fun e => absurd (cmp.mp e) (by omega))
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-28)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * tailBase sub) := by
        show (tailBody sub state).pc + _ = _; rw [f1.1]; cases sub <;> decide
      obtain ⟨finish, run3, p3, y14, y4, mem3, frame3, regs3⟩ :=
        ih (k + 1) s2 (by omega) (by omega) (by omega) pc2 (by rw [reg_pc, x11]) (by rw [reg_pc, x14])
          (by rw [reg_pc, regs1 .x15 (by decide) (by decide) (by decide) (by decide), r15])
          (by rw [reg_pc, regs1 .x3 (by decide) (by decide) (by decide) (by decide), r3])
          (by rw [reg_pc, x4])
          (by intro x hx; rw [mem_pc, frame1 _ (limbA_sep sX sD sepX _ _ (by omega) (by omega)), xmem x hx])
          (by intro x hx; rw [mem_pc]; exact dmem1 x hx)
      have run := (run1.thenDo run2).thenDo run3
      rw [show 7 + 1 + 8 * count = 8 * (count + 1) by ring] at run
      refine ⟨finish, run, p3, y14, y4, mem3, ?_, ?_⟩
      · intro address outside
        rw [frame3 address (fun y h1 h2 => outside y (by omega) h2), mem_pc,
          frame1 address (outside k le_rfl (by omega))]
      · intro reg a b c d; rw [regs3 reg a b c d, reg_pc, regs1 reg a b c d]

/-! ### Setup plus both digit loops, for ordered operands -/

theorem run_go (sub : Bool) (state : State) (D X Y : BitVec 64) (sD : SlotSafe D) (sX : SlotSafe X)
    (sY : SlotSafe Y) (sepX : SlotsDisjoint X D) (sepY : SlotsDisjoint Y D)
    (a b : ℕ → ℕ) (ha : ∀ x, a x < B) (hb : ∀ x, b x < B) (la lb : Nat) (hla : la < 256) (hle : lb ≤ la)
    (hb0 : ∀ x, lb ≤ x → b x = 0)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * goBase sub))
    (r10 : state.getReg .x10 = D) (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (r7 : state.getReg .x7 = BitVec.ofNat 64 la) (r8 : state.getReg .x8 = BitVec.ofNat 64 lb)
    (xmem : ∀ x < la, state.getMem (limbA X x) = BitVec.ofNat 64 (a x))
    (ymem : ∀ x < lb, state.getMem (limbA Y x) = BitVec.ofNat 64 (b x)) :
    ∃ finish, Runs Program.image state finish (15 + 11 * lb + 8 * (la - lb)) (15 + 11 * lb + 8 * (la - lb)) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * (goBase sub + 34)) ∧
      finish.getReg .x14 = limbA D la ∧
      finish.getReg .x4 = BitVec.ofNat 64 (opStep sub a b la).2 ∧
      finish.getMem D = state.getReg .x5 ∧
      (∀ x < la, finish.getMem (limbA D x) = BitVec.ofNat 64 ((opStep sub a b la).1 x)) ∧
      (∀ address, address ≠ D → (∀ x < la, address ≠ limbA D x) →
        finish.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x12 →
        reg ≠ .x14 → reg ≠ .x15 → finish.getReg reg = state.getReg reg) := by
  have fS := setupEnd_fields sub state D X Y la lb (by omega) (by omega) pc r10 r11 r12 r7 r8
  have runS := run_setup sub state D sD pc r10
  let s1 := setupEnd state
  have memS : ∀ address, address ≠ D → s1.getMem address = state.getMem address := by
    intro address h; rw [fS.2.2.2.2.2.2.2.2.1, if_neg h]
  have regS := fS.2.2.2.2.2.2.2.2.2
  have nD : ∀ x, x < 500 → limbA D x ≠ D := fun x hx e =>
    wa_ne sD (16 + 8 * x) 0 (by omega) (by omega) (by omega) (by rw [D_wa]; exact e)
  have xD : ∀ x, x < 256 → limbA X x ≠ D := fun x hx e =>
    limbX_ne_D sX sD sepX x 0 (by omega) (by omega) (by rw [D_wa]; exact e)
  have yD : ∀ x, x < 256 → limbA Y x ≠ D := fun x hx e =>
    limbX_ne_D sY sD sepY x 0 (by omega) (by omega) (by rw [D_wa]; exact e)
  have x7S : s1.getReg .x7 = BitVec.ofNat 64 la := by
    rw [regS .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r7]
  have dS : s1.getMem D = state.getReg .x5 := by rw [fS.2.2.2.2.2.2.2.2.1, if_pos rfl]
  -- phase 1: the common loop, giving a state at goBase + 25
  obtain ⟨s2, run2, pc2, x11b, x14b, x4b, mem2, frame2, reg2⟩ : ∃ s2, Runs Program.image s1 s2 (1 + 11 * lb) (1 + 11 * lb) ∧
      s2.pc = BitVec.ofNat 64 (4096 + 4 * (goBase sub + 25)) ∧
      s2.getReg .x11 = limbA X lb ∧ s2.getReg .x14 = limbA D lb ∧
      s2.getReg .x4 = BitVec.ofNat 64 (opStep sub a b lb).2 ∧
      (∀ x < lb, s2.getMem (limbA D x) = BitVec.ofNat 64 ((opStep sub a b lb).1 x)) ∧
      (∀ address, (∀ x < lb, address ≠ limbA D x) → s2.getMem address = s1.getMem address) ∧
      (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x14 →
        s2.getReg reg = s1.getReg reg) := by
    have dec : (fastCode (goBase sub + 13)).bind decodeInstruction = some (.base (.BEQ .x12 .x9 48)) := by
      cases sub <;> rfl
    by_cases z : lb = 0
    · subst z
      have run := run_beq_taken s1 (goBase sub + 13) .x12 .x9 48 fS.1 (by cases sub <;> decide) dec
        (by rw [fS.2.2.2.2.2.1, fS.2.2.1])
      refine ⟨_, run, ?_, ?_, ?_, ?_, fun x hx => absurd hx (by omega), fun _ _ => mem_pc _ _ _, ?_⟩
      · show s1.pc + _ = _; rw [fS.1]; cases sub <;> decide
      · rw [reg_pc, fS.2.2.2.2.1]
      · rw [reg_pc, fS.2.2.2.2.2.2.1]
      · rw [reg_pc, fS.2.2.2.2.2.2.2.1, opStep_zero]
      · intro reg _ _ _ _ _ _; rw [reg_pc]
    · have run1 := run_beq_fall s1 (goBase sub + 13) .x12 .x9 48 fS.1 (by cases sub <;> decide) dec
        (by rw [fS.2.2.2.2.2.1, fS.2.2.1]; exact limbA_ne' sY 0 lb (by omega) (by omega) (by omega))
      obtain ⟨f, run3, p3, y11, _, y14, y4, mem3, frame3, regs3⟩ :=
        run_com sub D X Y sD sX sY sepX sepY a b ha hb lb (by omega) lb 0
          (s1.setPC (BitVec.ofNat 64 (4096 + 4 * (goBase sub + 13 + 1)))) (by omega) (by omega)
          (by rw [pc_set]; cases sub <;> rfl)
          (by rw [reg_pc, fS.2.2.2.2.1]) (by rw [reg_pc, fS.2.2.2.2.2.1]) (by rw [reg_pc, fS.2.2.2.2.2.2.1])
          (by rw [reg_pc, fS.2.2.1]) (by rw [reg_pc, fS.2.1]) (by rw [reg_pc, fS.2.2.2.2.2.2.2.1, opStep_zero])
          (by intro x hx; rw [mem_pc, memS _ (xD x (by omega)), xmem x (by omega)])
          (by intro x hx; rw [mem_pc, memS _ (yD x (by omega)), ymem x hx])
          (by intro x hx; omega)
      refine ⟨f, run1.thenDo run3, by rw [p3]; cases sub <;> rfl, y11, y14, y4, mem3, ?_, ?_⟩
      · intro address outside; rw [frame3 address (fun x _ hx => outside x hx), mem_pc]
      · intro reg a b c d e g; rw [regs3 reg a b c d e g, reg_pc]
  -- phase 2: the tail loop
  have x15b : s2.getReg .x15 = limbA X la := by
    rw [reg2 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), fS.2.2.2.1]
  have dec2 : (fastCode (goBase sub + 25)).bind decodeInstruction = some (.base (.BEQ .x11 .x15 36)) := by
    cases sub <;> rfl
  have mem2D : s2.getMem D = state.getReg .x5 := by
    rw [frame2 D (fun x _ e => nD x (by omega) e.symm), dS]
  by_cases e : lb = la
  · subst e
    have run := run_beq_taken s2 (goBase sub + 25) .x11 .x15 36 pc2 (by cases sub <;> decide) dec2
      (by rw [x11b, x15b])
    have total := (runS.thenDo run2).thenDo run
    rw [show 13 + (1 + 11 * lb) + 1 = 15 + 11 * lb + 8 * (lb - lb) by omega] at total
    refine ⟨_, total, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show s2.pc + _ = _; rw [pc2]; cases sub <;> decide
    · rw [reg_pc, x14b]
    · rw [reg_pc, x4b]
    · rw [mem_pc, mem2D]
    · intro x hx; rw [mem_pc]; exact mem2 x hx
    · intro address h1 h2; rw [mem_pc, frame2 address h2, memS address h1]
    · intro reg a b c d e f g h i
      rw [reg_pc, reg2 reg b c d f g h, regS reg a b e f g h i]
  · have run1 := run_beq_fall s2 (goBase sub + 25) .x11 .x15 36 pc2 (by cases sub <;> decide) dec2
      (by rw [x11b, x15b]; exact limbA_ne' sX _ _ (by omega) (by omega) e)
    obtain ⟨f, run3, p3, y14, y4, mem3, frame3, regs3⟩ :=
      run_tail sub D X sD sX sepX a b ha hb lb la hla hb0 (la - lb) lb
        (s2.setPC (BitVec.ofNat 64 (4096 + 4 * (goBase sub + 25 + 1)))) (by omega) (by omega) le_rfl
        (by rw [pc_set]; cases sub <;> rfl) (by rw [reg_pc, x11b]) (by rw [reg_pc, x14b])
        (by rw [reg_pc, x15b])
        (by rw [reg_pc, reg2 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), fS.2.1])
        (by rw [reg_pc, x4b])
        (by intro x hx; rw [mem_pc, frame2 _ (fun y _ => limbA_sep sX sD sepX _ _ (by omega) (by omega)),
          memS _ (xD x (by omega)), xmem x hx])
        (by intro x hx; rw [mem_pc]; exact mem2 x hx)
    have total := ((runS.thenDo run2).thenDo run1).thenDo run3
    rw [show 13 + (1 + 11 * lb) + 1 + 8 * (la - lb) = 15 + 11 * lb + 8 * (la - lb) by omega] at total
    refine ⟨f, total, by rw [p3]; cases sub <;> rfl, y14, y4, ?_, mem3, ?_, ?_⟩
    · rw [frame3 D (fun x _ _ e => nD x (by omega) e.symm), mem_pc, mem2D]
    · intro address h1 h2
      rw [frame3 address (fun x _ hx => h2 x hx), mem_pc, frame2 address (fun x hx => h2 x (by omega)),
        memS address h1]
    · intro reg a b c d e f g h i
      rw [regs3 reg b c f h, reg_pc, reg2 reg b c d f g h, regS reg a b e f g h i]

/-! ### Magnitude comparison for equal lengths -/

def cA (X : BitVec 64) (j : Nat) : BitVec 64 := wordAddress X (8 * j)

theorem cA_start (X : BitVec 64) (L : Nat) (hL : L < 2 ^ 20) :
    (BitVec.ofNat 64 L <<< (3 : BitVec 6).toNat) + X = cA X L := by
  rw [shl3w]; unfold cA wordAddress
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

def cmpPreInstructions : List Instr := [.SLLI .x9 .x7 3, .ADD .x14 .x9 .x11, .ADD .x15 .x9 .x12]
def cmpPre (state : State) : State := cmpPreInstructions.foldl execInstrBr state

theorem cmpPre_fields (state : State) (X Y : BitVec 64) (L : Nat) (hL : L < 2 ^ 20)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1766)) (r11 : state.getReg .x11 = X)
    (r12 : state.getReg .x12 = Y) (r7 : state.getReg .x7 = BitVec.ofNat 64 L) :
    (cmpPre state).pc = BitVec.ofNat 64 (4096 + 4 * 1769) ∧
    (cmpPre state).getReg .x14 = cA X L ∧ (cmpPre state).getReg .x15 = cA Y L ∧
    (∀ address, (cmpPre state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x9 → reg ≠ .x14 → reg ≠ .x15 → (cmpPre state).getReg reg = state.getReg reg) := by
  simp only [cmpPre, cmpPreInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, reg_zero, r11, r12, r7]
  refine ⟨by bv_omega, cA_start X L hL, cA_start Y L hL, fun _ => trivial, ?_⟩
  intro reg a b c; cases reg <;> simp_all [reg_zero]

theorem run_cmpPre (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1766)) :
    Runs Program.image state (cmpPre state) 3 3 := by
  apply run_path cmpPreInstructions [1766, 1767, 1768] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [cmpPreInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

def cmpInstructions : List Instr :=
  [.LD .x4 .x14 8, .LD .x9 .x15 8, .ADDI .x14 .x14 (BitVec.ofInt 12 (-8)), .ADDI .x15 .x15 (BitVec.ofInt 12 (-8))]
def cmpBody (state : State) : State := cmpInstructions.foldl execInstrBr state

theorem extm8 : signExtend12 (BitVec.ofInt 12 (-8)) = BitVec.ofInt 64 (-8) := by decide

theorem cA_prev (X : BitVec 64) (j : Nat) : cA X (j + 1) + BitVec.ofInt 64 (-8) = cA X j := by
  have m8 : BitVec.ofInt 64 (-8) = BitVec.ofNat 64 (2 ^ 64 - 8) := by decide
  unfold cA wordAddress; rw [m8, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  apply congrArg (fun t => X + t)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

theorem cA_limb (X : BitVec 64) (j : Nat) : cA X (j + 1) + 8#64 = limbA X j := by
  unfold cA limbA wordAddress; rw [BitVec.add_assoc]; congr 1
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat]; congr 1; ring

theorem cmpBody_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1770)) :
    (cmpBody state).pc = BitVec.ofNat 64 (4096 + 4 * 1774) ∧
    (cmpBody state).getReg .x4 = state.getMem (state.getReg .x14 + 8#64) ∧
    (cmpBody state).getReg .x9 = state.getMem (state.getReg .x15 + 8#64) ∧
    (cmpBody state).getReg .x14 = state.getReg .x14 + BitVec.ofInt 64 (-8) ∧
    (cmpBody state).getReg .x15 = state.getReg .x15 + BitVec.ofInt 64 (-8) ∧
    (∀ address, (cmpBody state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x9 → reg ≠ .x14 → reg ≠ .x15 → (cmpBody state).getReg reg = state.getReg reg) := by
  simp only [cmpBody, cmpInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext8, extm8, reg_zero]
  refine ⟨by bv_omega, ?_, ?_, ?_, ?_, fun _ => trivial, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg a b c d; cases reg <;> simp_all [reg_zero]

theorem run_cmpBody (state : State) (X Y : BitVec 64) (sX : SlotSafe X) (sY : SlotSafe Y) (j : Nat)
    (hj : j < 256) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1770))
    (r14 : state.getReg .x14 = cA X (j + 1)) (r15 : state.getReg .x15 = cA Y (j + 1)) :
    Runs Program.image state (cmpBody state) 4 4 := by
  apply run_path cmpInstructions [1770, 1771, 1772, 1773] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [cmpInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact load_ok _ _ _ _ X (16 + 8 * j) sX (by omega) (by omega) (by
        simp only [cmpInstructions, List.take, List.foldl_nil, List.getElem_cons_zero, Fin.val_zero]
        rw [r14, ext8]; exact cA_limb X j)
    · exact load_ok _ _ _ _ Y (16 + 8 * j) sY (by omega) (by omega) (by
        simp only [cmpInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc, reg_set,
          reduceCtorEq, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [r15, ext8]; exact cA_limb Y j)
    · rfl
    · rfl
  · intro i; fin_cases i <;> rfl

theorem ofNat_inj_B (x y : Nat) (hx : x < B) (hy : y < B) :
    BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y := by
  have hB : B = 4294967296 := rfl
  constructor
  · intro e; have := congrArg BitVec.toNat e; simp at this; omega
  · intro e; rw [e]

/-- The top-down comparison loop. -/
theorem run_cmp (X Y : BitVec 64) (sX : SlotSafe X) (sY : SlotSafe Y) (a b : ℕ → ℕ)
    (ha : ∀ x, a x < B) (hb : ∀ x, b x < B) (L : Nat) (hL : L < 256) :
    ∀ (j : Nat) (state : State), j ≤ L →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 1769) →
      state.getReg .x11 = X → state.getReg .x12 = Y →
      state.getReg .x14 = cA X j → state.getReg .x15 = cA Y j →
      (∀ x < L, state.getMem (limbA X x) = BitVec.ofNat 64 (a x)) →
      (∀ x < L, state.getMem (limbA Y x) = BitVec.ofNat 64 (b x)) →
      ∃ finish steps, Runs Program.image state finish steps steps ∧
        (∀ address, finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x4 → reg ≠ .x9 → reg ≠ .x14 → reg ≠ .x15 → finish.getReg reg = state.getReg reg) ∧
        ((steps = 6 * j + 1 ∧ finish.pc = BitVec.ofNat 64 (4096 + 4 * 1829) ∧ ∀ x < j, a x = b x) ∨
         (∃ i < j, steps = 6 * (j - i) ∧ finish.pc = BitVec.ofNat 64 (4096 + 4 * 1775) ∧ a i ≠ b i ∧
          (∀ x, i < x → x < j → a x = b x) ∧ finish.getReg .x4 = BitVec.ofNat 64 (a i) ∧
          finish.getReg .x9 = BitVec.ofNat 64 (b i) ∧ finish.getReg .x14 = cA X i)) := by
  intro j
  induction j with
  | zero =>
    intro state _ pc r11 _ r14 _ _ _
    have run := run_beq_taken state 1769 .x14 .x11 240 pc (by decide) rfl (by rw [r14, r11]; simp [cA, wordAddress])
    refine ⟨_, _, run, fun _ => mem_pc _ _ _, fun reg _ _ _ _ => reg_pc _ _ _, Or.inl ⟨rfl, ?_, fun x hx => absurd hx (by omega)⟩⟩
    show state.pc + _ = _; rw [pc]; decide
  | succ j ih =>
    intro state hj pc r11 r12 r14 r15 xmem ymem
    have run1 := run_beq_fall state 1769 .x14 .x11 240 pc (by decide) rfl (by
      rw [r14, r11]; intro e
      exact wa_ne sX (8 * (j + 1)) 0 (by omega) (by omega) (by omega) (by rw [D_wa]; exact e))
    let s1 := state.setPC (BitVec.ofNat 64 (4096 + 4 * (1769 + 1)))
    have f2 := cmpBody_fields s1 rfl
    have run2 := run_cmpBody s1 X Y sX sY j (by omega) rfl (by rw [reg_pc, r14]) (by rw [reg_pc, r15])
    let s2 := cmpBody s1
    have x4 : s2.getReg .x4 = BitVec.ofNat 64 (a j) := by
      rw [f2.2.1, reg_pc, r14, cA_limb, mem_pc, xmem j (by omega)]
    have x9 : s2.getReg .x9 = BitVec.ofNat 64 (b j) := by
      rw [f2.2.2.1, reg_pc, r15, cA_limb, mem_pc, ymem j (by omega)]
    have x14 : s2.getReg .x14 = cA X j := by rw [f2.2.2.2.1, reg_pc, r14, cA_prev]
    have x15 : s2.getReg .x15 = cA Y j := by rw [f2.2.2.2.2.1, reg_pc, r15, cA_prev]
    have mem2 : ∀ address, s2.getMem address = state.getMem address := by
      intro address; rw [f2.2.2.2.2.2.1, mem_pc]
    have reg2 : ∀ reg, reg ≠ .x4 → reg ≠ .x9 → reg ≠ .x14 → reg ≠ .x15 → s2.getReg reg = state.getReg reg := by
      intro reg a b c d; rw [f2.2.2.2.2.2.2 reg a b c d, reg_pc]
    by_cases e : a j = b j
    · have run3 := run_beq_taken s2 1774 .x4 .x9 (BitVec.ofInt 13 (-20)) f2.1 (by decide) rfl
        (by rw [x4, x9, e])
      let s3 := s2.setPC (s2.pc + signExtend13 (BitVec.ofInt 13 (-20)))
      have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 1769) := by
        show (cmpBody s1).pc + _ = _; rw [f2.1]; decide
      obtain ⟨finish, steps, run4, mem4, reg4, res⟩ :=
        ih s3 (by omega) pc3
          (by rw [reg_pc, reg2 .x11 (by decide) (by decide) (by decide) (by decide), r11])
          (by rw [reg_pc, reg2 .x12 (by decide) (by decide) (by decide) (by decide), r12])
          (by rw [reg_pc, x14]) (by rw [reg_pc, x15])
          (by intro x hx; rw [mem_pc, mem2, xmem x hx]) (by intro x hx; rw [mem_pc, mem2, ymem x hx])
      refine ⟨finish, _, ((run1.thenDo run2).thenDo run3).thenDo run4, ?_, ?_, ?_⟩
      · intro address; rw [mem4, mem_pc, mem2]
      · intro reg a b c d; rw [reg4 reg a b c d, reg_pc, reg2 reg a b c d]
      · rcases res with ⟨st, p, eq⟩ | ⟨i, hi, st, p, ne, eq, y4, y9, y14⟩
        · left; refine ⟨by omega, p, fun x hx => ?_⟩
          by_cases hx' : x = j
          · rw [hx']; exact e
          · exact eq x (by omega)
        · right; refine ⟨i, by omega, by omega, p, ne, fun x h1 h2 => ?_, y4, y9, y14⟩
          by_cases hx' : x = j
          · rw [hx']; exact e
          · exact eq x h1 (by omega)
    · have run3 := run_beq_fall s2 1774 .x4 .x9 (BitVec.ofInt 13 (-20)) f2.1 (by decide) rfl
        (by rw [x4, x9]; exact fun h => e ((ofNat_inj_B _ _ (ha j) (hb j)).mp h))
      refine ⟨_, _, (run1.thenDo run2).thenDo run3, ?_, ?_, Or.inr ⟨j, by omega, by omega, rfl, e,
        fun x h1 h2 => absurd h2 (by omega), ?_, ?_, ?_⟩⟩
      · intro address; rw [mem_pc, mem2]
      · intro reg a b c d; rw [reg_pc, reg2 reg a b c d]
      · rw [reg_pc, x4]
      · rw [reg_pc, x9]
      · rw [reg_pc, x14]

/-! ### After the comparison: effective length of both operands -/

def cmpPostInstructions : List Instr :=
  [.SUB .x7 .x14 .x11, .SRLI .x7 .x7 3, .ADDI .x7 .x7 1, .ADDI .x8 .x7 0]
def cmpPost (state : State) : State := cmpPostInstructions.foldl execInstrBr state

theorem cA_len (X : BitVec 64) (i : Nat) (hi : i < 2 ^ 20) :
    (cA X i - X) >>> 3 + 1#64 = BitVec.ofNat 64 (i + 1) := by
  unfold cA wordAddress
  have e : X + BitVec.ofNat 64 (8 * i) - X = BitVec.ofNat 64 (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := X.isLt; omega
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem cmpPost_fields (state : State) (X : BitVec 64) (i : Nat) (hi : i < 2 ^ 20)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1775)) (r11 : state.getReg .x11 = X)
    (r14 : state.getReg .x14 = cA X i) :
    (cmpPost state).pc = BitVec.ofNat 64 (4096 + 4 * 1779) ∧
    (cmpPost state).getReg .x7 = BitVec.ofNat 64 (i + 1) ∧
    (cmpPost state).getReg .x8 = BitVec.ofNat 64 (i + 1) ∧
    (∀ address, (cmpPost state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x7 → reg ≠ .x8 → (cmpPost state).getReg reg = state.getReg reg) := by
  simp only [cmpPost, cmpPostInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext1, BitVec.add_zero, reg_zero, r11, r14]
  refine ⟨by bv_omega, cA_len X i hi, cA_len X i hi, fun _ => trivial, ?_⟩
  intro reg a b; cases reg <;> simp_all [reg_zero]

theorem run_cmpPost (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1775)) :
    Runs Program.image state (cmpPost state) 4 4 := by
  apply run_path cmpPostInstructions [1775, 1776, 1777, 1778] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [cmpPostInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### Exits -/

def afinInstructions : List Instr := [.SD .x14 .x4 0, .ADD .x7 .x7 .x4, .SD .x10 .x7 8, .JALR .x0 .x1 0]
def afinEnd (state : State) : State := afinInstructions.foldl execInstrBr state

theorem afinEnd_fields (state : State) (D : BitVec 64) (r10 : state.getReg .x10 = D) :
    (afinEnd state).pc = state.getReg .x1 &&& ~~~(1#64) ∧
    (∀ address, (afinEnd state).getMem address =
      if address = D + 8#64 then state.getReg .x7 + state.getReg .x4
      else if address = state.getReg .x14 then state.getReg .x4 else state.getMem address) ∧
    (∀ reg, reg ≠ .x7 → (afinEnd state).getReg reg = state.getReg reg) := by
  simp only [afinEnd, afinInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, ext0, ext8, BitVec.add_zero, reg_zero, r10]
  refine ⟨?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg h; cases reg <;> simp_all [reg_zero]

theorem run_afin (state : State) (D : BitVec 64) (sD : SlotSafe D) (la : Nat) (hla : la < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1753)) (r10 : state.getReg .x10 = D)
    (r14 : state.getReg .x14 = limbA D la) :
    Runs Program.image state (afinEnd state) 4 4 := by
  apply run_path afinInstructions [1753, 1754, 1755, 1756] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [afinInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact store_ok _ _ _ _ D (16 + 8 * la) sD (by omega) (by omega) (by simp [afinInstructions, r14, ext0', limbA])
    · rfl
    · exact store_ok _ _ _ _ D 8 sD (by decide) (by decide) (by
        simp [afinInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext8', wordAddress])
    · rfl
  · intro i; fin_cases i <;> rfl

def sfinInstructions : List Instr := [.SD .x10 .x7 8, .JALR .x0 .x1 0]
def sfinEnd (state : State) : State := sfinInstructions.foldl execInstrBr state

theorem sfinEnd_fields (state : State) (D : BitVec 64) (r10 : state.getReg .x10 = D) :
    (sfinEnd state).pc = state.getReg .x1 &&& ~~~(1#64) ∧
    (∀ address, (sfinEnd state).getMem address =
      if address = D + 8#64 then state.getReg .x7 else state.getMem address) ∧
    (∀ reg, (sfinEnd state).getReg reg = state.getReg reg) := by
  simp only [sfinEnd, sfinInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, ext0, ext8, BitVec.add_zero, reg_zero, r10]
  refine ⟨?_, fun _ => ?_, fun reg => ?_⟩
  all_goals try (first | rfl | trivial)
  cases reg <;> simp_all [reg_zero]

theorem run_sfin (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1755)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (sfinEnd state) 2 2 := by
  apply run_path sfinInstructions [1755, 1756] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [sfinInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact store_ok _ _ _ _ D 8 sD (by decide) (by decide) (by simp [sfinInstructions, r10, ext8', wordAddress])
    · rfl
  · intro i; fin_cases i <;> rfl

theorem run_szero (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1829)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (MulWide.zeroEnd state) 3 3 := by
  apply run_path MulWide.zeroInstructions [1829, 1830, 1831] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [MulWide.zeroInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact store_ok _ _ _ _ D 0 sD (by decide) (by decide) (by simp [MulWide.zeroInstructions, r10, ext0', wordAddress])
    · exact store_ok _ _ _ _ D 8 sD (by decide) (by decide) (by
        simp [MulWide.zeroInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext8', wordAddress])
    · rfl
  · intro i; fin_cases i <;> rfl

/-! ### Trimming leading zero digits after a subtraction -/

set_option maxRecDepth 100000 in
theorem limbA_pred (D : BitVec 64) (t : Nat) : limbA D (t + 1) + BitVec.ofInt 64 (-8) = limbA D t := by
  have m8 : BitVec.ofInt 64 (-8) = BitVec.ofNat 64 (2 ^ 64 - 8) := by decide
  unfold limbA wordAddress; rw [m8, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  apply congrArg (fun s => D + s)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 100000 in
theorem ofNat_pred (t : Nat) (h : t < 2 ^ 20) : BitVec.ofNat 64 (t + 1) + BitVec.allOnes 64 = BitVec.ofNat 64 t := by
  have a1 : BitVec.allOnes 64 = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  rw [a1, BitVec.ofNat_add_ofNat, show t + 1 + (2 ^ 64 - 1) = t + 2 ^ 64 by omega]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.add_mod_right]

def trimLdInstructions : List Instr := [.LD .x5 .x14 (BitVec.ofInt 12 (-8)), .ADDI .x14 .x14 (BitVec.ofInt 12 (-8))]

theorem run_trim (D : BitVec 64) (sD : SlotSafe D) (o : ℕ → ℕ) (ho : ∀ x, o x < B) :
    ∀ (t : Nat) (state : State), t < 256 →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 1814) →
      state.getReg .x14 = limbA D t →
      (∀ x < t, state.getMem (limbA D x) = BitVec.ofNat 64 (o x)) →
      (∃ x < t, o x ≠ 0) →
      ∃ finish steps, Runs Program.image state finish steps steps ∧
        (∀ address, finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x5 → reg ≠ .x14 → finish.getReg reg = state.getReg reg) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 1817) ∧
        ∃ t', 1 ≤ t' ∧ t' ≤ t ∧ o (t' - 1) ≠ 0 ∧ (∀ x, t' ≤ x → x < t → o x = 0) ∧
          steps = 3 * (t - t') + 3 ∧ finish.getReg .x14 = limbA D (t' - 1) := by
  intro t
  induction t with
  | zero => intro state _ _ _ _ ⟨x, hx, _⟩; omega
  | succ t ih =>
    intro state ht pc r14 dmem nz
    let s1 := trimLdInstructions.foldl execInstrBr state
    have run1 : Runs Program.image state s1 2 2 := by
      apply run_path trimLdInstructions [1814, 1815] state rfl
      · intro i; fin_cases i <;> rfl
      · intro i; fin_cases i <;>
          simp [trimLdInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
      · intro i; fin_cases i <;> decide
      · intro i; fin_cases i
        · exact load_ok _ _ _ _ D (16 + 8 * t) sD (by omega) (by omega) (by
            simp only [trimLdInstructions, List.take, List.foldl_nil, List.getElem_cons_zero, Fin.val_zero]
            rw [r14, extm8, limbA_pred]; rfl)
        · rfl
      · intro i; fin_cases i <;> rfl
    have f1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 1816) ∧
        s1.getReg .x5 = BitVec.ofNat 64 (o t) ∧ s1.getReg .x14 = limbA D t ∧
        (∀ address, s1.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x5 → reg ≠ .x14 → s1.getReg reg = state.getReg reg) := by
      simp only [s1, trimLdInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
        reg_pc, reg_set, mem_pc, reduceCtorEq, ↓reduceIte, extm8]
      refine ⟨by rw [pc]; bv_omega, ?_, ?_, fun _ => rfl, ?_⟩
      · rw [r14, limbA_pred, dmem t (by omega)]
      · rw [r14, limbA_pred]
      · intro reg a b
        by_cases r0 : reg = .x0
        · subst r0; rfl
        · simp only [r0, a, b, ↓reduceIte]
    by_cases z : o t = 0
    · have run2 := run_beq_taken s1 1816 .x5 .x0 (BitVec.ofInt 13 (-8)) f1.1 (by decide) rfl
        (by rw [f1.2.1, z, reg_zero])
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-8)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1814) := by
        show s1.pc + _ = _; rw [f1.1]; decide
      obtain ⟨finish, steps, run3, mem3, reg3, p3, t', h1, h2, h3, h4, h5, h6⟩ :=
        ih s2 (by omega) pc2 (by rw [reg_pc, f1.2.2.1])
          (by intro x hx; rw [mem_pc, f1.2.2.2.1, dmem x (by omega)])
          (by obtain ⟨x, hx, nx⟩ := nz; exact ⟨x, by by_contra h; exact nx (by rw [show x = t by omega]; exact z), nx⟩)
      refine ⟨finish, _, (run1.thenDo run2).thenDo run3, ?_, ?_, p3,
        t', h1, by omega, h3, ?_, by omega, h6⟩
      · intro address; rw [mem3, mem_pc, f1.2.2.2.1]
      · intro reg a b; rw [reg3 reg a b, reg_pc, f1.2.2.2.2 reg a b]
      · intro x hx1 hx2
        by_cases e : x = t
        · rw [e]; exact z
        · exact h4 x hx1 (by omega)
    · have run2 := run_beq_fall s1 1816 .x5 .x0 (BitVec.ofInt 13 (-8)) f1.1 (by decide) rfl (by
        rw [f1.2.1, reg_zero]; intro e; exact z ((ofNat_inj_B _ 0 (ho t) B_pos).mp e))
      refine ⟨_, _, run1.thenDo run2, fun _ => by rw [mem_pc, f1.2.2.2.1], ?_, rfl, t + 1, by omega, le_rfl,
        by simpa using z, fun x h1 h2 => absurd h2 (by omega), by omega, ?_⟩
      · intro reg a b; rw [reg_pc, f1.2.2.2.2 reg a b]
      · rw [reg_pc, f1.2.2.1]; rfl

def tlenInstructions : List Instr := [.SUB .x7 .x14 .x10, .SRLI .x7 .x7 3, .ADDI .x7 .x7 (BitVec.ofInt 12 (-1))]

theorem tlen_value (D : BitVec 64) (t : Nat) (ht : t < 256) :
    (limbA D t - D) >>> (3 : BitVec 6).toNat + signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (t + 1) := by
  have e : limbA D t - D = BitVec.ofNat 64 (16 + 8 * t) := by
    unfold limbA wordAddress; rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [extm1, e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_allOnes, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, show (3 : BitVec 6).toNat = 3 from rfl]
  omega

/-- The length of the trimmed difference from the pointer to its top digit, then the jump to the
shared length store at 1755. -/
theorem run_tlen (state : State) (D : BitVec 64) (t : Nat) (ht : t < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1817))
    (r10 : state.getReg .x10 = D) (r14 : state.getReg .x14 = limbA D t) :
    ∃ finish, Runs Program.image state finish 4 4 ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 1755) ∧
      finish.getReg .x7 = BitVec.ofNat 64 (t + 1) ∧
      (∀ address, finish.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x7 → finish.getReg reg = state.getReg reg) := by
  let s1 := tlenInstructions.foldl execInstrBr state
  have run1 : Runs Program.image state s1 3 3 := by
    apply run_path tlenInstructions [1817, 1818, 1819] state rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;>
        simp [tlenInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
  have f1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 1820) ∧ s1.getReg .x7 = BitVec.ofNat 64 (t + 1) ∧
      (∀ address, s1.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x7 → s1.getReg reg = state.getReg reg) := by
    simp only [s1, tlenInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
      reg_pc, reg_set, mem_pc, reduceCtorEq, ↓reduceIte, r10, r14]
    refine ⟨by rw [pc]; bv_omega, tlen_value D t ht, fun _ => rfl, ?_⟩
    intro reg a
    by_cases r0 : reg = .x0
    · subst r0; rfl
    · simp only [r0, a, ↓reduceIte]
  have run2 := run_jal s1 1820 (BitVec.ofInt 21 (-260)) f1.1 (by decide) rfl
  refine ⟨_, run1.thenDo run2, ?_, ?_, ?_, ?_⟩
  · rw [jal_pc, f1.1]; decide
  · rw [jal_regs, f1.2.1]
  · intro address; rw [jal_mem, f1.2.2.1]
  · intro reg a; rw [jal_regs, f1.2.2.2 reg a]

end HermiteSVP.RiscvCandidate.AddSubWide
