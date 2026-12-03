import RiscvCandidate.MulFast

/-!
Second fast path of `mul64` (image indices 2484..2551): one operand of at most two
limbs (one word) times one of three or four limbs (two words). The operands are
swapped when the short one is on the right. Two `MUL`/`MULHU` pairs and one carry
give the 192-bit product.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ### Digits of a product below `2^192` and at least `2^64` -/

def wideDigits (P : Nat) : List Nat :=
  if P < 2 ^ 96 then [P % 2 ^ 32, P / 2 ^ 32 % 2 ^ 32, P / 2 ^ 64 % 2 ^ 32]
  else if P < 2 ^ 128 then [P % 2 ^ 32, P / 2 ^ 32 % 2 ^ 32, P / 2 ^ 64 % 2 ^ 32, P / 2 ^ 96 % 2 ^ 32]
  else if P < 2 ^ 160 then
    [P % 2 ^ 32, P / 2 ^ 32 % 2 ^ 32, P / 2 ^ 64 % 2 ^ 32, P / 2 ^ 96 % 2 ^ 32, P / 2 ^ 128 % 2 ^ 32]
  else [P % 2 ^ 32, P / 2 ^ 32 % 2 ^ 32, P / 2 ^ 64 % 2 ^ 32, P / 2 ^ 96 % 2 ^ 32, P / 2 ^ 128 % 2 ^ 32,
    P / 2 ^ 160 % 2 ^ 32]

def wideLength (P : Nat) : Nat :=
  3 + (if 2 ^ 96 ≤ P then 1 else 0) + (if 2 ^ 128 ≤ P then 1 else 0) + (if 2 ^ 160 ≤ P then 1 else 0)

theorem wideDigits_length (P : Nat) : (wideDigits P).length = wideLength P := by
  unfold wideDigits wideLength
  split_ifs <;> simp <;> omega

theorem wideDigits_get (P : Nat) (i : Nat) (hi : i < (wideDigits P).length) :
    (wideDigits P)[i] = P / 2 ^ (32 * i) % 2 ^ 32 := by
  unfold wideDigits at hi ⊢
  split_ifs at hi ⊢ <;> simp at hi <;> interval_cases i <;> simp

theorem wideDigits_valid (P : Nat) : ValidLimbs (wideDigits P) := by
  unfold ValidLimbs
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  rw [wideDigits_get P i hi]
  unfold limbBase; omega

theorem wideDigits_value (P : Nat) (hP : P < 2 ^ 192) : limbValue (wideDigits P) = P := by
  unfold wideDigits
  split_ifs with h1 h2 h3 <;> simp [limbValue, limbBase] <;> omega

theorem wideDigits_last (P : Nat) (hP : P < 2 ^ 192) (big : 2 ^ 64 ≤ P) : (wideDigits P).getLast! ≠ 0 := by
  unfold wideDigits
  split_ifs with h1 h2 h3 <;> simp <;> omega

theorem wideDigits_ne (P : Nat) : wideDigits P ≠ [] := by
  unfold wideDigits; split_ifs <;> simp

/-! ### Word arithmetic of the tail -/

theorem wide_words (X0 X1 : Nat) (hX0 : X0 < 2 ^ 128) (hX1 : X1 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1)) (lo0 h0 lo1 h1 : BitVec 64)
    (e0 : lo0.toNat = X0 % 2 ^ 64) (f0 : h0.toNat = X0 / 2 ^ 64)
    (e1 : lo1.toNat = X1 % 2 ^ 64) (f1 : h1.toNat = X1 / 2 ^ 64) :
    lo0.toNat = (X0 + 2 ^ 64 * X1) % 2 ^ 64 ∧
    (h0 + lo1).toNat = (X0 + 2 ^ 64 * X1) / 2 ^ 64 % 2 ^ 64 ∧
    (h1 + (if (h0 + lo1).ult lo1 = true then (1 : BitVec 64) else 0)).toNat = (X0 + 2 ^ 64 * X1) / 2 ^ 128 := by
  have w1v : (h0 + lo1).toNat = (X0 / 2 ^ 64 + X1 % 2 ^ 64) % 2 ^ 64 := by
    rw [BitVec.toNat_add, f0, e1]
  have cv : (if (h0 + lo1).ult lo1 = true then (1 : BitVec 64) else 0).toNat =
      if X0 / 2 ^ 64 + X1 % 2 ^ 64 < 2 ^ 64 then 0 else 1 := by
    simp only [BitVec.ult, decide_eq_true_eq, w1v, e1]
    split_ifs <;> first | rfl | omega
  refine ⟨by rw [e0]; omega, by rw [w1v]; omega, ?_⟩
  rw [BitVec.toNat_add, f1, cv]
  split_ifs <;> omega

theorem wlen_word (w1 w2 : BitVec 64) (Q : Nat) (hQ : Q < 2 ^ 128)
    (h1 : w1.toNat = Q % 2 ^ 64) (h2 : w2.toNat = Q / 2 ^ 64) :
    (((if (0#64).ult (w1 >>> (32 : BitVec 6).toNat ||| w2) = true then (1 : BitVec 64) else 0) +
        if (0#64).ult w2 = true then (1 : BitVec 64) else 0) +
      if (0#64).ult (w2 >>> (32 : BitVec 6).toNat) = true then (1 : BitVec 64) else 0) + 3#64 =
      BitVec.ofNat 64 (fastLength Q + 2) := by
  simp only [BitVec.ult, BitVec.toNat_or, BitVec.toNat_ushiftRight, h1, h2, BitVec.toNat_ofNat,
    decide_eq_true_eq, fpos_or, Nat.shiftRight_eq_div_pow, show (32 : BitVec 6).toNat = 32 from rfl,
    Nat.zero_mod]
  unfold fastLength
  rcases (show Q < 2^32 ∨ (2^32 ≤ Q ∧ Q < 2^64) ∨ (2^64 ≤ Q ∧ Q < 2^96) ∨ 2^96 ≤ Q by omega) with h|h|h|h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]; decide
  · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
      if_neg (by omega)]; decide
  · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega),
      if_neg (by omega)]; decide
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_pos (by omega)]; decide

theorem wideLength_eq (P : Nat) (big : 2 ^ 64 ≤ P) : fastLength (P / 2 ^ 64) + 2 = wideLength P := by
  unfold fastLength wideLength
  split_ifs <;> omega

/-! ### Size test (2484..2486) and operand choice (2488, 2490) -/

def check2Instructions : List Instr := [.SLTIU .x3 .x13 5, .SLTIU .x4 .x14 5, .AND .x3 .x3 .x4]
def check2End (state : State) : State := check2Instructions.foldl execInstrBr state

theorem check2End_fields (state : State) (l r : Nat) (hl : l < 2 ^ 64) (hr : r < 2 ^ 64)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2484))
    (r13 : state.getReg .x13 = BitVec.ofNat 64 l) (r14 : state.getReg .x14 = BitVec.ofNat 64 r) :
    (check2End state).pc = BitVec.ofNat 64 (4096 + 4 * 2487) ∧
    ((check2End state).getReg .x3 = 0#64 ↔ ¬ (l < 5 ∧ r < 5)) ∧
    (∀ address, (check2End state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → (check2End state).getReg reg = state.getReg reg) := by
  have e5 : signExtend12 (5 : BitVec 12) = BitVec.ofNat 64 5 := by decide
  simp only [check2End, check2Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r13, r14, e5,
    fult_ofNat _ _ hl (by norm_num : 5 < 2 ^ 64), fult_ofNat _ _ hr (by norm_num : 5 < 2 ^ 64)]
  refine ⟨by bv_omega, ?_, fun _ => trivial, ?_⟩
  · by_cases a : l < 5 <;> by_cases b : r < 5 <;> simp [a, b]
  · intro reg h3 h4; cases reg <;> simp_all [reg_zero]

theorem run_check2 (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2484)) :
    Runs Program.image state (check2End state) 3 3 := by
  apply run_path check2Instructions [2484, 2485, 2486] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [check2Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

def smallEnd (state : State) (rs : Reg) : State := execInstrBr state (.SLTIU .x3 rs 3)

theorem smallEnd_fields (state : State) (rs : Reg) (L : Nat) (hL : L < 2 ^ 64)
    (r : state.getReg rs = BitVec.ofNat 64 L) :
    (smallEnd state rs).pc = state.pc + 4 ∧
    ((smallEnd state rs).getReg .x3 = 0#64 ↔ ¬ L < 3) ∧
    (∀ address, (smallEnd state rs).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → (smallEnd state rs).getReg reg = state.getReg reg) := by
  have e3 : signExtend12 (3 : BitVec 12) = BitVec.ofNat 64 3 := by decide
  simp only [smallEnd, execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, r, e3, fult_ofNat _ _ hL (by norm_num : 3 < 2 ^ 64)]
  refine ⟨by first | trivial | rfl, ?_, fun _ => trivial, ?_⟩
  · by_cases a : L < 3 <;> simp [a]
  · intro reg h3; cases reg <;> simp_all [reg_zero]

theorem run_small (state : State) (rs : Reg) (index : Nat) (hidx : index < 2 ^ 40)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index))
    (decoded : (Program.image.code[index]?).bind decodeInstruction = some (.base (.SLTIU .x3 rs 3))) :
    Runs Program.image state (smallEnd state rs) 1 1 := by
  apply run_path [.SLTIU .x3 rs 3] [index] state rfl
  · intro i; fin_cases i; exact decoded
  · intro i; fin_cases i; simpa using pc
  · intro i; fin_cases i; exact hidx
  · intro i; fin_cases i; rfl
  · intro i; fin_cases i; rfl

/-! ### Operand swap (2492..2497) -/

def swapInstructions : List Instr :=
  [.ADD .x5 .x11 .x0, .ADD .x11 .x12 .x0, .ADD .x12 .x5 .x0,
   .ADD .x5 .x13 .x0, .ADD .x13 .x14 .x0, .ADD .x14 .x5 .x0]
def swapEnd (state : State) : State := swapInstructions.foldl execInstrBr state

theorem swapEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2492)) :
    (swapEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 2498) ∧
    (swapEnd state).getReg .x11 = state.getReg .x12 ∧ (swapEnd state).getReg .x12 = state.getReg .x11 ∧
    (swapEnd state).getReg .x13 = state.getReg .x14 ∧ (swapEnd state).getReg .x14 = state.getReg .x13 ∧
    (∀ address, (swapEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
      (swapEnd state).getReg reg = state.getReg reg) := by
  simp only [swapEnd, swapInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, reg_zero, BitVec.add_zero]
  refine ⟨by bv_omega, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg a b c d e; cases reg <;> simp_all [reg_zero]

theorem run_swap (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2492)) :
    Runs Program.image state (swapEnd state) 6 6 := by
  apply run_path swapInstructions [2492, 2493, 2494, 2495, 2496, 2497] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [swapInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### Loads (2499..2519) -/

def load2Instructions : List Instr :=
  [.LD .x5 .x11 0, .LD .x6 .x12 0, .XOR .x5 .x5 .x6,
   .LD .x7 .x11 16, .LD .x8 .x11 24, .SLTIU .x3 .x13 2, .ADDI .x3 .x3 (BitVec.ofInt 12 (-1)),
   .AND .x8 .x8 .x3, .SLLI .x8 .x8 32, .ADD .x7 .x8 .x7,
   .LD .x8 .x12 16, .LD .x9 .x12 24, .SLLI .x9 .x9 32, .ADD .x8 .x9 .x8,
   .LD .x9 .x12 32, .LD .x6 .x12 40, .SLTIU .x3 .x14 4, .ADDI .x3 .x3 (BitVec.ofInt 12 (-1)),
   .AND .x6 .x6 .x3, .SLLI .x6 .x6 32, .ADD .x9 .x6 .x9]
def load2End (state : State) : State := load2Instructions.foldl execInstrBr state

theorem fmask4_eq (L : Nat) (hL : L < 2 ^ 64) :
    (if BitVec.ult (BitVec.ofNat 64 L) (signExtend12 4) then (1 : BitVec 64) else 0) +
      signExtend12 (BitVec.ofInt 12 (-1)) = if L < 4 then 0#64 else BitVec.allOnes 64 := by
  rw [show signExtend12 (4 : BitVec 12) = BitVec.ofNat 64 4 by decide, fult_ofNat _ _ hL (by norm_num),
    show signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 by decide]
  by_cases h : L < 4
  · simp only [h, decide_true, ↓reduceIte]; decide
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide

theorem word_ofNat_value4 (r b2 b3 : Nat) (hb2 : b2 < 2 ^ 32) (hb3 : b3 < 2 ^ 32) (g : BitVec 64)
    (hg : 4 ≤ r → g = BitVec.ofNat 64 b3) :
    (if r < 4 then 0#64 else g) <<< (32 : BitVec 6).toNat + BitVec.ofNat 64 b2 =
      BitVec.ofNat 64 ((if 4 ≤ r then b3 else 0) * 2 ^ 32 + b2) := by
  by_cases h : r < 4
  · rw [if_pos h, if_neg (by omega), ← fhi_lo 0 b2 (by norm_num) hb2]
  · rw [if_neg h, if_pos (by omega), hg (by omega)]; exact fhi_lo b3 b2 hb3 hb2

theorem ext32g : signExtend12 (32 : BitVec 12) = 32#64 := by decide
theorem ext40g : signExtend12 (40 : BitVec 12) = 40#64 := by decide

set_option maxRecDepth 100000 in
theorem load2End_fields (state : State) (X Y : BitVec 64) (l r a0 a1 b0 b1 b2 b3 : Nat)
    (hl : l < 2 ^ 64) (hr : r < 2 ^ 64)
    (ha0 : a0 < 2 ^ 32) (ha1 : a1 < 2 ^ 32) (hb0 : b0 < 2 ^ 32) (hb1 : b1 < 2 ^ 32)
    (hb2 : b2 < 2 ^ 32) (hb3 : b3 < 2 ^ 32)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2499))
    (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (r13 : state.getReg .x13 = BitVec.ofNat 64 l) (r14 : state.getReg .x14 = BitVec.ofNat 64 r)
    (ma0 : state.getMem (X + 16#64) = BitVec.ofNat 64 a0)
    (ma1 : 2 ≤ l → state.getMem (X + 24#64) = BitVec.ofNat 64 a1)
    (mb0 : state.getMem (Y + 16#64) = BitVec.ofNat 64 b0)
    (mb1 : state.getMem (Y + 24#64) = BitVec.ofNat 64 b1)
    (mb2 : state.getMem (Y + 32#64) = BitVec.ofNat 64 b2)
    (mb3 : 4 ≤ r → state.getMem (Y + 40#64) = BitVec.ofNat 64 b3) :
    (load2End state).pc = BitVec.ofNat 64 (4096 + 4 * 2520) ∧
    (load2End state).getReg .x5 = state.getMem X ^^^ state.getMem Y ∧
    (load2End state).getReg .x7 = BitVec.ofNat 64 ((if 2 ≤ l then a1 else 0) * 2 ^ 32 + a0) ∧
    (load2End state).getReg .x8 = BitVec.ofNat 64 (b1 * 2 ^ 32 + b0) ∧
    (load2End state).getReg .x9 = BitVec.ofNat 64 ((if 4 ≤ r then b3 else 0) * 2 ^ 32 + b2) ∧
    (∀ address, (load2End state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
      (load2End state).getReg reg = state.getReg reg) := by
  have m1 := fmask_eq l hl
  have m4 := fmask4_eq r hr
  simp only [load2End, load2Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext16, ext24f, ext32g,
    ext40g, BitVec.add_zero, r11, r12, r13, r14, m1, m4, fand_ite, ma0, mb0, mb1, mb2]
  refine ⟨by first | trivial | bv_omega, by first | trivial | rfl, ?_, ?_, ?_,
    fun _ => by first | trivial | rfl, ?_⟩
  · exact word_ofNat_value l a0 a1 ha0 ha1 _ ma1
  · exact fhi_lo b1 b0 hb1 hb0
  · exact word_ofNat_value4 r b2 b3 hb2 hb3 _ mb3
  · intro reg h3 h5 h6 h7 h8 h9; cases reg <;> simp_all [reg_zero]

theorem run_load2 (state : State) (X Y : BitVec 64) (sX : SlotSafe X) (sY : SlotSafe Y)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2499))
    (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y) :
    Runs Program.image state (load2End state) 21 21 := by
  apply run_path load2Instructions
    [2499,2500,2501,2502,2503,2504,2505,2506,2507,2508,2509,2510,2511,2512,2513,2514,2515,2516,2517,2518,2519]
    state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [load2Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact load_ok _ _ _ _ X 0 sX (by decide) (by decide) (by simp [load2Instructions, r11, ext0', wordAddress])
    · exact load_ok _ _ _ _ Y 0 sY (by decide) (by decide) (by
        simp [load2Instructions, execInstrBr, reg_pc, reg_set, r12, ext0', wordAddress])
    · rfl
    · exact load_ok _ _ _ _ X 16 sX (by decide) (by decide) (by
        simp [load2Instructions, execInstrBr, reg_pc, reg_set, r11, ext16', wordAddress])
    · exact load_ok _ _ _ _ X 24 sX (by decide) (by decide) (by
        simp [load2Instructions, execInstrBr, reg_pc, reg_set, r11, ext24f', wordAddress])
    all_goals try rfl
    · exact load_ok _ _ _ _ Y 16 sY (by decide) (by decide) (by
        simp [load2Instructions, execInstrBr, reg_pc, reg_set, r12, ext16', wordAddress])
    · exact load_ok _ _ _ _ Y 24 sY (by decide) (by decide) (by
        simp [load2Instructions, execInstrBr, reg_pc, reg_set, r12, ext24f', wordAddress])
    all_goals try rfl
    · exact load_ok _ _ _ _ Y 32 sY (by decide) (by decide) (by
        simp [load2Instructions, execInstrBr, reg_pc, reg_set, r12, ext32f', wordAddress])
    · exact load_ok _ _ _ _ Y 40 sY (by decide) (by decide) (by
        simp [load2Instructions, execInstrBr, reg_pc, reg_set, r12, ext40f', wordAddress])
  · intro i; fin_cases i <;> rfl

/-! ### Products and stores (2520..2551) -/

def tail2Instructions : List Instr :=
  [.SD .x10 .x5 0, .MUL .x5 .x7 .x8, .MULHU .x6 .x7 .x8, .MUL .x8 .x7 .x9, .MULHU .x9 .x7 .x9,
   .ADD .x6 .x6 .x8, .SLTU .x8 .x6 .x8, .ADD .x9 .x9 .x8,
   .ADDI .x3 .x0 (BitVec.ofInt 12 (-1)), .SRLI .x3 .x3 32,
   .AND .x4 .x5 .x3, .SD .x10 .x4 16, .SRLI .x4 .x5 32, .SD .x10 .x4 24,
   .AND .x4 .x6 .x3, .SD .x10 .x4 32, .SRLI .x4 .x6 32, .SD .x10 .x4 40,
   .AND .x4 .x9 .x3, .SD .x10 .x4 48, .SRLI .x15 .x9 32, .SD .x10 .x15 56,
   .SRLI .x4 .x6 32, .OR .x4 .x4 .x9, .SLTU .x4 .x0 .x4, .SLTU .x5 .x0 .x9, .SLTU .x6 .x0 .x15,
   .ADD .x4 .x4 .x5, .ADD .x4 .x4 .x6, .ADDI .x4 .x4 3, .SD .x10 .x4 8, .JALR .x0 .x1 0]
def tail2End (state : State) : State := tail2Instructions.foldl execInstrBr state

theorem tail2Cycles : pathCycles tail2Instructions = 44 := by decide

theorem ext48g : signExtend12 (48 : BitVec 12) = 48#64 := by decide
theorem ext56g : signExtend12 (56 : BitVec 12) = 56#64 := by decide
theorem ext3g : signExtend12 (3 : BitVec 12) = 3#64 := by decide

set_option maxRecDepth 100000 in
theorem tail2End_fields (state : State) (D S : BitVec 64) (A B0 B1 : Nat) (hA : A < 2 ^ 64)
    (hB0 : B0 < 2 ^ 64) (hB1 : B1 < 2 ^ 64)
    (r5 : state.getReg .x5 = S) (r7 : state.getReg .x7 = BitVec.ofNat 64 A)
    (r8 : state.getReg .x8 = BitVec.ofNat 64 B0) (r9 : state.getReg .x9 = BitVec.ofNat 64 B1)
    (r10 : state.getReg .x10 = D) :
    (tail2End state).pc = state.getReg .x1 &&& ~~~(1#64) ∧
    (∀ address, (tail2End state).getMem address =
      if address = D + 8#64 then BitVec.ofNat 64 (fastLength (A * (B0 + 2 ^ 64 * B1) / 2 ^ 64) + 2)
      else if address = D + 56#64 then BitVec.ofNat 64 (A * (B0 + 2 ^ 64 * B1) / 2 ^ 128 / 2 ^ 32)
      else if address = D + 48#64 then BitVec.ofNat 64 (A * (B0 + 2 ^ 64 * B1) / 2 ^ 128 % 2 ^ 32)
      else if address = D + 40#64 then BitVec.ofNat 64 (A * (B0 + 2 ^ 64 * B1) / 2 ^ 64 % 2 ^ 64 / 2 ^ 32)
      else if address = D + 32#64 then BitVec.ofNat 64 (A * (B0 + 2 ^ 64 * B1) / 2 ^ 64 % 2 ^ 64 % 2 ^ 32)
      else if address = D + 24#64 then BitVec.ofNat 64 (A * (B0 + 2 ^ 64 * B1) % 2 ^ 64 / 2 ^ 32)
      else if address = D + 16#64 then BitVec.ofNat 64 (A * (B0 + 2 ^ 64 * B1) % 2 ^ 64 % 2 ^ 32)
      else if address = D then S else state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x15 →
      (tail2End state).getReg reg = state.getReg reg) := by
  have bA0 : A * B0 < 2 ^ 128 := by
    calc A * B0 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hA hB0
      _ = 2 ^ 128 := by norm_num
  have bA1 : A * B1 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have eP : A * (B0 + 2 ^ 64 * B1) = A * B0 + 2 ^ 64 * (A * B1) := by ring
  obtain ⟨hw0, hw1, hw2⟩ := wide_words (A * B0) (A * B1) bA0 bA1 _ _ _ _
    (fmul_lo A B0 hA hB0) (fmul_hi A B0 hA hB0) (fmul_lo A B1 hA hB1) (fmul_hi A B1 hA hB1)
  rw [← eP] at hw0 hw1 hw2
  have hP : A * (B0 + 2 ^ 64 * B1) < 2 ^ 192 := by
    rw [eP]; have : A * B1 < 2 ^ 128 := by omega
    omega
  have len := wlen_word _ _ (A * (B0 + 2 ^ 64 * B1) / 2 ^ 64) (by omega) hw1
    (by rw [hw2, Nat.div_div_eq_div_mul]; norm_num)
  simp only [tail2End, tail2Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, ext0, ext8, ext16, ext24f, ext32f, ext40f, ext48g, ext56g, ext3g,
    BitVec.add_zero, reg_zero, r5, r7, r8, r9, r10]
  refine ⟨by first | trivial | rfl, fun address => ?_, ?_⟩
  · rw [len, fmask_const, fand_mask, fand_mask, fand_mask, fshr32, fshr32, fshr32, hw0, hw1, hw2]
  · intro reg h3 h4 h5 h6 h8 h9 h15; cases reg <;> simp_all [reg_zero]

theorem run_tail2 (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2520)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (tail2End state) 32 44 := by
  have h := run_pathPriced tail2Instructions
    [2520,2521,2522,2523,2524,2525,2526,2527,2528,2529,2530,2531,2532,2533,2534,2535,2536,2537,2538,2539,
     2540,2541,2542,2543,2544,2545,2546,2547,2548,2549,2550,2551] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [tail2Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.setMem, pc] <;>
        bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · exact store_ok _ _ _ _ D 0 sD (by decide) (by decide) (by simp [tail2Instructions, r10, ext0', wordAddress])
      all_goals try rfl
      · exact store_ok _ _ _ _ D 16 sD (by decide) (by decide) (by
          simp [tail2Instructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext16', wordAddress])
      · exact store_ok _ _ _ _ D 24 sD (by decide) (by decide) (by
          simp [tail2Instructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext24f', wordAddress])
      · exact store_ok _ _ _ _ D 32 sD (by decide) (by decide) (by
          simp [tail2Instructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext32f', wordAddress])
      · exact store_ok _ _ _ _ D 40 sD (by decide) (by decide) (by
          simp [tail2Instructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext40f', wordAddress])
      · exact store_ok _ _ _ _ D 48 sD (by decide) (by decide) (by
          simp [tail2Instructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, show signExtend12 48#12 = 48#64 by decide, wordAddress])
      · exact store_ok _ _ _ _ D 56 sD (by decide) (by decide) (by
          simp [tail2Instructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, show signExtend12 56#12 = 56#64 by decide, wordAddress])
      · exact store_ok _ _ _ _ D 8 sD (by decide) (by decide) (by
          simp [tail2Instructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext8', wordAddress]))
  rwa [tail2Cycles] at h

/-! ### Operands of three or four limbs -/

theorem operand_words2 (st : State) (Y : BitVec 64) (sg : Bool) (rd : List Nat) (h : Stores st Y sg rd)
    (h3 : 3 ≤ rd.length) (h4 : rd.length ≤ 4) :
    ∃ b0 b1 b2 b3, b0 < 2 ^ 32 ∧ b1 < 2 ^ 32 ∧ b2 < 2 ^ 32 ∧ b3 < 2 ^ 32 ∧
      st.getMem (Y + 16#64) = BitVec.ofNat 64 b0 ∧ st.getMem (Y + 24#64) = BitVec.ofNat 64 b1 ∧
      st.getMem (Y + 32#64) = BitVec.ofNat 64 b2 ∧
      (4 ≤ rd.length → st.getMem (Y + 40#64) = BitVec.ofNat 64 b3) ∧
      limbValue rd = (b1 * 2 ^ 32 + b0) + 2 ^ 64 * ((if 4 ≤ rd.length then b3 else 0) * 2 ^ 32 + b2) ∧
      2 ^ 64 ≤ limbValue rd := by
  obtain ⟨_, _, _, valid, _, last, limbs⟩ := h
  rcases rd with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, t⟩⟩⟩⟩⟩
  · simp at h3
  · simp at h3
  · simp at h3
  · have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    have v1 : d1 < 2 ^ 32 := valid d1 (by simp)
    have v2 : d2 < 2 ^ 32 := valid d2 (by simp)
    have l2 : d2 ≠ 0 := by simpa using last (by simp)
    refine ⟨d0, d1, d2, 0, v0, v1, v2, by norm_num, by simpa [limbAddress] using limbs ⟨0, by simp⟩,
      by simpa [limbAddress] using limbs ⟨1, by simp⟩, by simpa [limbAddress] using limbs ⟨2, by simp⟩,
      by simp, ?_, ?_⟩
    · simp [limbValue, limbBase]; ring
    · simp [limbValue, limbBase]; omega
  · have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    have v1 : d1 < 2 ^ 32 := valid d1 (by simp)
    have v2 : d2 < 2 ^ 32 := valid d2 (by simp)
    have v3 : d3 < 2 ^ 32 := valid d3 (by simp)
    have l3 : d3 ≠ 0 := by simpa using last (by simp)
    refine ⟨d0, d1, d2, d3, v0, v1, v2, v3, by simpa [limbAddress] using limbs ⟨0, by simp⟩,
      by simpa [limbAddress] using limbs ⟨1, by simp⟩, by simpa [limbAddress] using limbs ⟨2, by simp⟩,
      fun _ => by simpa [limbAddress] using limbs ⟨3, by simp⟩, ?_, ?_⟩
    · simp [limbValue, limbBase]; ring
    · simp [limbValue, limbBase]; omega
  · simp at h4; omega

theorem wide_length_le (A B l r : Nat) (hl : 1 ≤ l) (hl2 : l ≤ 2) (hr : 3 ≤ r) (hr2 : r ≤ 4)
    (hA : A < 2 ^ (32 * l)) (hB : B < 2 ^ (32 * r)) : wideLength (A * B) ≤ l + r := by
  have hP : A * B < 2 ^ (32 * (l + r)) := by
    rw [show 32 * (l + r) = 32 * l + 32 * r by ring, pow_add]; exact Nat.mul_lt_mul'' hA hB
  unfold wideLength
  interval_cases l <;> interval_cases r <;> norm_num at hP ⊢ <;> split_ifs <;> omega

theorem MulOut_swap {state finish : State} {D : BitVec 64} {ls rs : Bool} {ld rd : List Nat}
    (h : MulOut state finish D rs ls rd ld) : MulOut state finish D ls rs ld rd := by
  obtain ⟨⟨sg, dg, st, v, len⟩, p, r, m⟩ := h
  exact ⟨⟨sg, dg, st, by rw [v, mul_comm], by omega⟩, p, r, m⟩

theorem cword_lt (c : Prop) [Decidable c] (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (if c then x else 0) * 2 ^ 32 + y < 2 ^ 64 := by
  split_ifs <;> omega

theorem prod192 (A B0 B1 : Nat) (hA : A < 2 ^ 64) (h0 : B0 < 2 ^ 64) (h1 : B1 < 2 ^ 64) :
    A * (B0 + 2 ^ 64 * B1) < 2 ^ 192 := by
  have : A * (B0 + 2 ^ 64 * B1) < 2 ^ 64 * 2 ^ 128 := Nat.mul_lt_mul'' hA (by omega)
  omega

theorem short_pow (L a0 a1 : Nat) (h1 : 1 ≤ L) (h2 : L ≤ 2) (ha0 : a0 < 2 ^ 32) (ha1 : a1 < 2 ^ 32) :
    (if 2 ≤ L then a1 else 0) * 2 ^ 32 + a0 < 2 ^ (32 * L) := by
  rcases (show L = 1 ∨ L = 2 by omega) with e | e <;> subst e <;> norm_num <;> omega

theorem long_pow (R b0 b1 b2 b3 : Nat) (h3 : 3 ≤ R) (h4 : R ≤ 4) (hb0 : b0 < 2 ^ 32) (hb1 : b1 < 2 ^ 32)
    (hb2 : b2 < 2 ^ 32) (hb3 : b3 < 2 ^ 32) :
    (b1 * 2 ^ 32 + b0) + 2 ^ 64 * ((if 4 ≤ R then b3 else 0) * 2 ^ 32 + b2) < 2 ^ (32 * R) := by
  rcases (show R = 3 ∨ R = 4 by omega) with e | e <;> subst e <;> norm_num <;> omega

/-! ### From the zero test at 2498 -/

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem run_core2 (state s : State) (D X Y : BitVec 64) (ls rs : Bool) (ld rd : List Nat)
    (sD : SlotSafe D) (sX : SlotSafe X) (sY : SlotSafe Y)
    (hl : ld.length ≤ 2) (hr3 : 3 ≤ rd.length) (hr4 : rd.length ≤ 4)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2498))
    (x10 : s.getReg .x10 = D) (x11 : s.getReg .x11 = X) (x12 : s.getReg .x12 = Y)
    (x13 : s.getReg .x13 = BitVec.ofNat 64 ld.length) (x14 : s.getReg .x14 = BitVec.ofNat 64 rd.length)
    (mem : ∀ a, s.getMem a = state.getMem a)
    (keep : ∀ reg, ¬ MulScratch reg → s.getReg reg = state.getReg reg)
    (left : Stores state X ls ld) (right : Stores state Y rs rd) :
    ∃ finish steps cycles, Runs Program.image s finish steps cycles ∧ cycles ≤ 66 ∧
      MulOut state finish D ls rs ld rd := by
  have x1 : s.getReg .x1 = state.getReg .x1 := keep .x1 (by simp [MulScratch])
  by_cases z1 : ld.length = 0
  · have run1 := run_beq_taken s 2498 .x13 .x0 (BitVec.ofInt 13 (-3156)) pc (by decide) rfl
      (by rw [x13, z1, reg_zero])
    let s1 := s.setPC (s.pc + signExtend13 (BitVec.ofInt 13 (-3156)))
    have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 1709) := by
      show s.pc + _ = _; rw [pc]; decide
    obtain ⟨run2, res, rpc, rreg, rmem⟩ := zero_result s1 D sD (by rw [reg_pc, x10]) pc1 ls rs ld rd
      (Or.inl (List.length_eq_zero_iff.mp z1))
    refine ⟨_, _, _, run1.thenDo run2, by omega, res, ?_, ?_, ?_⟩
    · rw [rpc, reg_pc, x1]
    · intro reg h; rw [rreg, reg_pc, keep reg h]
    · intro address o; rw [rmem address o, mem_pc, mem]
  have run1 := run_beq_fall s 2498 .x13 .x0 (BitVec.ofInt 13 (-3156)) pc (by decide) rfl
    (by rw [x13, reg_zero]; exact ofNat_ne_zero_of _ (by omega) (by omega))
  let s1 := s.setPC (BitVec.ofNat 64 (4096 + 4 * (2498 + 1)))
  have mem1 : ∀ a, s1.getMem a = state.getMem a := fun a => by rw [mem_pc, mem]
  obtain ⟨a0, a1, ha0, ha1, ma0, ma1, va, pa⟩ := operand_words state X ls ld left (by omega) hl
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, mb0, mb1, mb2, mb3, vb, pb⟩ :=
    operand_words2 state Y rs rd right hr3 hr4
  have hl64 : ld.length < 2 ^ 64 := by omega
  have hr64 : rd.length < 2 ^ 64 := by omega
  have f2 := load2End_fields s1 X Y ld.length rd.length a0 a1 b0 b1 b2 b3 hl64 hr64 ha0 ha1 hb0 hb1 hb2 hb3
    rfl (by rw [reg_pc, x11]) (by rw [reg_pc, x12]) (by rw [reg_pc, x13]) (by rw [reg_pc, x14])
    (by rw [mem1, ma0]) (fun h => by rw [mem1, ma1 h]) (by rw [mem1, mb0]) (by rw [mem1, mb1])
    (by rw [mem1, mb2]) (fun h => by rw [mem1, mb3 h])
  have run2 := run_load2 s1 X Y sX sY rfl (by rw [reg_pc, x11]) (by rw [reg_pc, x12])
  let s2 := load2End s1
  set A := limbValue ld with hA
  set B := limbValue rd with hB
  set B0 := b1 * 2 ^ 32 + b0 with hB0
  set B1 := (if 4 ≤ rd.length then b3 else 0) * 2 ^ 32 + b2 with hB1
  have hA64 : A < 2 ^ 64 := by rw [va]; exact cword_lt _ a1 a0 ha1 ha0
  have hB064 : B0 < 2 ^ 64 := by omega
  have hB164 : B1 < 2 ^ 64 := cword_lt _ b3 b2 hb3 hb2
  have eB : B = B0 + 2 ^ 64 * B1 := vb
  have x10_2 : s2.getReg .x10 = D := by
    rw [f2.2.2.2.2.2.2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), reg_pc, x10]
  have f3 := tail2End_fields s2 D (s1.getMem X ^^^ s1.getMem Y) A B0 B1 hA64 hB064 hB164 f2.2.1
    (by rw [f2.2.2.1, ← va]) f2.2.2.2.1 f2.2.2.2.2.1 x10_2
  have run3 := run_tail2 s2 D sD f2.1 x10_2
  let s3 := tail2End s2
  rw [← eB] at f3
  have hP : A * B < 2 ^ 192 := by rw [eB]; exact prod192 A B0 B1 hA64 hB064 hB164
  have big : 2 ^ 64 ≤ A * B := by
    have : 1 * 2 ^ 64 ≤ A * B := Nat.mul_le_mul (by omega) pb
    omega
  have mem3 : ∀ address, s3.getMem address =
      if address = D + 8#64 then BitVec.ofNat 64 (wideLength (A * B))
      else if address = D + 56#64 then BitVec.ofNat 64 (A * B / 2 ^ 128 / 2 ^ 32)
      else if address = D + 48#64 then BitVec.ofNat 64 (A * B / 2 ^ 128 % 2 ^ 32)
      else if address = D + 40#64 then BitVec.ofNat 64 (A * B / 2 ^ 64 % 2 ^ 64 / 2 ^ 32)
      else if address = D + 32#64 then BitVec.ofNat 64 (A * B / 2 ^ 64 % 2 ^ 64 % 2 ^ 32)
      else if address = D + 24#64 then BitVec.ofNat 64 (A * B % 2 ^ 64 / 2 ^ 32)
      else if address = D + 16#64 then BitVec.ofNat 64 (A * B % 2 ^ 64 % 2 ^ 32)
      else if address = D then state.getMem X ^^^ state.getMem Y else state.getMem address := by
    intro address; rw [f3.2.1, ← wideLength_eq _ big, f2.2.2.2.2.2.1, mem1, mem1, mem1]
  have lenLe : wideLength (A * B) ≤ ld.length + rd.length := by
    apply wide_length_le A B _ _ (by omega) hl hr3 hr4
    · rw [va]; exact short_pow _ a0 a1 (by omega) hl ha0 ha1
    · rw [vb]; exact long_pow _ b0 b1 b2 b3 hr3 hr4 hb0 hb1 hb2 hb3
  have value : signedLimbValue (xor ls rs) (wideDigits (A * B)) = signedLimbValue ls ld * signedLimbValue rs rd := by
    unfold signedLimbValue
    rw [wideDigits_value _ hP]
    cases ls <;> cases rs <;> simp [hA, hB] <;> push_cast <;> ring
  refine ⟨s3, _, _, (run1.thenDo run2).thenDo run3, by omega,
    ⟨xor ls rs, wideDigits (A * B), ?_, value, by rw [wideDigits_length]; exact lenLe⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, wideDigits_valid _, fun h => absurd h (wideDigits_ne _),
      fun _ => wideDigits_last _ hP big, ?_⟩
    · rw [mem3, if_neg (show D ≠ D + 8#64 from (waD_ne0 sD 8 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 56#64 from (waD_ne0 sD 56 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 48#64 from (waD_ne0 sD 48 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 40#64 from (waD_ne0 sD 40 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 32#64 from (waD_ne0 sD 32 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 24#64 from (waD_ne0 sD 24 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 16#64 from (waD_ne0 sD 16 (by omega) (by omega)).symm), if_pos rfl,
        left.1, right.1, sign_xor]
    · rw [mem3, if_pos (show (D + 8 : BitVec 64) = D + 8#64 from rfl), wideDigits_length]
    · rw [wideDigits_length]; unfold wideLength Program.limbCapacity; split_ifs <;> omega
    · intro ⟨i, hi⟩
      rw [wideDigits_length] at hi
      have h6 : i < 6 := by unfold wideLength at hi; split_ifs at hi <;> omega
      rw [wideDigits_get _ i (by rw [wideDigits_length]; exact hi)]
      show s3.getMem (D + BitVec.ofNat 64 (16 + 8 * i)) = _
      have ne : ∀ p q : Nat, p ≤ 4096 → q ≤ 4096 → p ≠ q → D + BitVec.ofNat 64 p ≠ D + BitVec.ofNat 64 q :=
        fun p q hp hq h => waD_ne sD p q hp hq h
      interval_cases i
      · show s3.getMem (D + 16#64) = _
        rw [mem3, if_neg (ne 16 8 (by omega) (by omega) (by omega)), if_neg (ne 16 56 (by omega) (by omega) (by omega)),
          if_neg (ne 16 48 (by omega) (by omega) (by omega)), if_neg (ne 16 40 (by omega) (by omega) (by omega)),
          if_neg (ne 16 32 (by omega) (by omega) (by omega)), if_neg (ne 16 24 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 24#64) = _
        rw [mem3, if_neg (ne 24 8 (by omega) (by omega) (by omega)), if_neg (ne 24 56 (by omega) (by omega) (by omega)),
          if_neg (ne 24 48 (by omega) (by omega) (by omega)), if_neg (ne 24 40 (by omega) (by omega) (by omega)),
          if_neg (ne 24 32 (by omega) (by omega) (by omega)), if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 32#64) = _
        rw [mem3, if_neg (ne 32 8 (by omega) (by omega) (by omega)), if_neg (ne 32 56 (by omega) (by omega) (by omega)),
          if_neg (ne 32 48 (by omega) (by omega) (by omega)), if_neg (ne 32 40 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 40#64) = _
        rw [mem3, if_neg (ne 40 8 (by omega) (by omega) (by omega)), if_neg (ne 40 56 (by omega) (by omega) (by omega)),
          if_neg (ne 40 48 (by omega) (by omega) (by omega)), if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 48#64) = _
        rw [mem3, if_neg (ne 48 8 (by omega) (by omega) (by omega)), if_neg (ne 48 56 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 56#64) = _
        rw [mem3, if_neg (ne 56 8 (by omega) (by omega) (by omega)), if_pos rfl]
        all_goals (congr 1 <;> omega)
  · rw [f3.1, f2.2.2.2.2.2.2 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      reg_pc, x1]
  · intro reg h
    have h' := h
    simp only [MulScratch, not_or] at h'
    rw [f3.2.2 reg h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.2.1 h'.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.2.2.2.2,
      f2.2.2.2.2.2.2 reg h'.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1 h'.2.2.2.2.2.1 h'.2.2.2.2.2.2.1, reg_pc, keep reg h]
  · intro address o
    rw [mem3, if_neg (show address ≠ D + 8#64 from o 8 (by omega)),
      if_neg (show address ≠ D + 56#64 from o 56 (by omega)),
      if_neg (show address ≠ D + 48#64 from o 48 (by omega)),
      if_neg (show address ≠ D + 40#64 from o 40 (by omega)),
      if_neg (show address ≠ D + 32#64 from o 32 (by omega)),
      if_neg (show address ≠ D + 24#64 from o 24 (by omega)),
      if_neg (show address ≠ D + 16#64 from o 16 (by omega)),
      if_neg (show address ≠ D by rw [← D_wa D]; exact o 0 (by omega))]

/-! ### From 2484 -/

def mwCycles (l r : Nat) : Nat :=
  if l ≤ 4 ∧ r ≤ 4 ∧ (l ≤ 2 ∨ r ≤ 2) then 80 else mul64SlowCycles l r + 6

set_option maxHeartbeats 8000000 in
theorem run_mw (state s3 : State) (D X Y : BitVec 64) (ls rs : Bool) (ld rd : List Nat)
    (sD : SlotSafe D) (sX : SlotSafe X) (sY : SlotSafe Y)
    (sepX : SlotsDisjoint X D) (sepY : SlotsDisjoint Y D)
    (fit : ld.length + rd.length ≤ 256)
    (left : Stores state X ls ld) (right : Stores state Y rs rd)
    (pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 2484))
    (x10 : s3.getReg .x10 = D) (x11 : s3.getReg .x11 = X) (x12 : s3.getReg .x12 = Y)
    (x13 : s3.getReg .x13 = BitVec.ofNat 64 ld.length) (x14 : s3.getReg .x14 = BitVec.ofNat 64 rd.length)
    (mem3 : ∀ address, s3.getMem address = state.getMem address)
    (keep3 : ∀ reg, ¬ MulScratch reg → s3.getReg reg = state.getReg reg)
    (notSmall : ¬ (ld.length < 3 ∧ rd.length < 3)) :
    ∃ finish steps cycles, Runs Program.image s3 finish steps cycles ∧
      cycles ≤ mwCycles ld.length rd.length ∧ MulOut state finish D ls rs ld rd := by
  have hl : ld.length < 2 ^ 64 := by omega
  have hr : rd.length < 2 ^ 64 := by omega
  have f4 := check2End_fields s3 ld.length rd.length hl hr pc3 x13 x14
  have run4 := run_check2 s3 pc3
  let s4 := check2End s3
  have reg4 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s4.getReg reg = s3.getReg reg := f4.2.2.2
  have mem4 : ∀ a, s4.getMem a = state.getMem a := fun a => by rw [f4.2.2.1, mem3]
  have keep4 : ∀ reg, ¬ MulScratch reg → s4.getReg reg = state.getReg reg := by
    intro reg h; simp only [MulScratch, not_or] at h
    rw [reg4 reg h.1 h.2.1]; exact keep3 reg (by simp only [MulScratch, not_or]; exact h)
  have budgetSlow : ∀ c, c + 2 ≤ mul64SlowCycles ld.length rd.length →
      ¬ (ld.length ≤ 4 ∧ rd.length ≤ 4 ∧ (ld.length ≤ 2 ∨ rd.length ≤ 2)) →
      8 + c ≤ mwCycles ld.length rd.length := by
    intro c hc hn; unfold mwCycles; rw [if_neg hn]; omega
  by_cases big : ld.length < 5 ∧ rd.length < 5
  swap
  · have run5 := run_beq_taken s4 2487 .x3 .x0 (BitVec.ofInt 13 (-3436)) f4.1 (by decide) rfl
      (by rw [(f4.2.1).2 big, reg_zero])
    let s5 := s4.setPC (s4.pc + signExtend13 (BitVec.ofInt 13 (-3436)))
    have pc5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 1628) := by
      show (check2End s3).pc + _ = _; rw [f4.1]; decide
    obtain ⟨finish, steps, cycles, run6, cyc, res⟩ :=
      run_mul64_slow state s5 D X Y ls rs ld rd sD sX sY sepX sepY fit pc5
        (by rw [reg_pc, reg4 _ (by decide) (by decide), x10]) (by rw [reg_pc, reg4 _ (by decide) (by decide), x11])
        (by rw [reg_pc, reg4 _ (by decide) (by decide), x12]) (by rw [reg_pc, reg4 _ (by decide) (by decide), x13])
        (by rw [reg_pc, reg4 _ (by decide) (by decide), x14])
        (fun a => by rw [mem_pc, mem4]) (fun reg h => by rw [reg_pc, keep4 reg h]) left right
    refine ⟨finish, _, _, (run4.thenDo run5).thenDo run6, ?_, res⟩
    have := budgetSlow cycles cyc (by omega); omega
  have run5 := run_beq_fall s4 2487 .x3 .x0 (BitVec.ofInt 13 (-3436)) f4.1 (by decide) rfl
    (by rw [reg_zero]; intro e; exact ((f4.2.1).1 e) big)
  let s5 := s4.setPC (BitVec.ofNat 64 (4096 + 4 * (2487 + 1)))
  have x13_5 : s5.getReg .x13 = BitVec.ofNat 64 ld.length := by rw [reg_pc, reg4 _ (by decide) (by decide), x13]
  have f6 := smallEnd_fields s5 .x13 ld.length hl x13_5
  have run6 := run_small s5 .x13 2488 (by decide) rfl rfl
  let s6 := smallEnd s5 .x13
  have pc6 : s6.pc = BitVec.ofNat 64 (4096 + 4 * 2489) := by rw [f6.1]; rfl
  have reg6 : ∀ reg, reg ≠ .x3 → s6.getReg reg = s4.getReg reg := fun reg h => by rw [f6.2.2.2 reg h, reg_pc]
  have mem6 : ∀ a, s6.getMem a = state.getMem a := fun a => by rw [f6.2.2.1, mem_pc, mem4]
  by_cases lsmall : ld.length < 3
  · have run7 := run_bne_taken s6 2489 .x3 .x0 36 pc6 (by decide) rfl
      (by rw [reg_zero]; intro e; exact ((f6.2.1).1 e) lsmall)
    let s7 := s6.setPC (s6.pc + signExtend13 36)
    have pc7 : s7.pc = BitVec.ofNat 64 (4096 + 4 * 2498) := by
      show s6.pc + _ = _; rw [pc6]; decide
    have regs7 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s7.getReg reg = s3.getReg reg :=
      fun reg a b => by rw [reg_pc, reg6 reg a, reg4 reg a b]
    obtain ⟨finish, steps, cycles, run8, cyc, res⟩ :=
      run_core2 state s7 D X Y ls rs ld rd sD sX sY (by omega) (by omega) (by omega) pc7
        (by rw [regs7 _ (by decide) (by decide), x10]) (by rw [regs7 _ (by decide) (by decide), x11])
        (by rw [regs7 _ (by decide) (by decide), x12]) (by rw [regs7 _ (by decide) (by decide), x13])
        (by rw [regs7 _ (by decide) (by decide), x14]) (fun a => by rw [mem_pc, mem6])
        (fun reg h => by
          have h' := h; simp only [MulScratch, not_or] at h'
          rw [regs7 reg h'.1 h'.2.1, keep3 reg h]) left right
    refine ⟨finish, _, _, (((run4.thenDo run5).thenDo run6).thenDo run7).thenDo run8, ?_, res⟩
    unfold mwCycles; rw [if_pos (by omega)]; omega
  have run7 := run_bne_fall s6 2489 .x3 .x0 36 pc6 (by decide) rfl (by rw [(f6.2.1).2 lsmall, reg_zero])
  let s7 := s6.setPC (BitVec.ofNat 64 (4096 + 4 * (2489 + 1)))
  have x14_7 : s7.getReg .x14 = BitVec.ofNat 64 rd.length := by
    rw [reg_pc, reg6 _ (by decide), reg4 _ (by decide) (by decide), x14]
  have f8 := smallEnd_fields s7 .x14 rd.length hr x14_7
  have run8 := run_small s7 .x14 2490 (by decide) rfl rfl
  let s8 := smallEnd s7 .x14
  have pc8 : s8.pc = BitVec.ofNat 64 (4096 + 4 * 2491) := by rw [f8.1]; rfl
  have regs8 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s8.getReg reg = s3.getReg reg :=
    fun reg a b => by rw [f8.2.2.2 reg a, reg_pc, reg6 reg a, reg4 reg a b]
  have mem8 : ∀ a, s8.getMem a = state.getMem a := fun a => by rw [f8.2.2.1, mem_pc, mem6]
  by_cases rsmall : rd.length < 3
  swap
  · have run9 := run_beq_taken s8 2491 .x3 .x0 (BitVec.ofInt 13 (-3452)) pc8 (by decide) rfl
      (by rw [(f8.2.1).2 rsmall, reg_zero])
    let s9 := s8.setPC (s8.pc + signExtend13 (BitVec.ofInt 13 (-3452)))
    have pc9 : s9.pc = BitVec.ofNat 64 (4096 + 4 * 1628) := by
      show s8.pc + _ = _; rw [pc8]; decide
    obtain ⟨finish, steps, cycles, run10, cyc, res⟩ :=
      run_mul64_slow state s9 D X Y ls rs ld rd sD sX sY sepX sepY fit pc9
        (by rw [reg_pc, regs8 _ (by decide) (by decide), x10]) (by rw [reg_pc, regs8 _ (by decide) (by decide), x11])
        (by rw [reg_pc, regs8 _ (by decide) (by decide), x12]) (by rw [reg_pc, regs8 _ (by decide) (by decide), x13])
        (by rw [reg_pc, regs8 _ (by decide) (by decide), x14])
        (fun a => by rw [mem_pc, mem8])
        (fun reg h => by
          have h' := h; simp only [MulScratch, not_or] at h'
          rw [reg_pc, regs8 reg h'.1 h'.2.1, keep3 reg h]) left right
    refine ⟨finish, _, _, (((((run4.thenDo run5).thenDo run6).thenDo run7).thenDo run8).thenDo run9).thenDo run10,
      ?_, res⟩
    unfold mwCycles; rw [if_neg (by omega)]; omega
  have run9 := run_beq_fall s8 2491 .x3 .x0 (BitVec.ofInt 13 (-3452)) pc8 (by decide) rfl
    (by rw [reg_zero]; intro e; exact ((f8.2.1).1 e) rsmall)
  let s9 := s8.setPC (BitVec.ofNat 64 (4096 + 4 * (2491 + 1)))
  have f10 := swapEnd_fields s9 rfl
  have run10 := run_swap s9 rfl
  let s10 := swapEnd s9
  have regs9 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s9.getReg reg = s3.getReg reg :=
    fun reg a b => by rw [reg_pc, regs8 reg a b]
  obtain ⟨finish, steps, cycles, run11, cyc, res⟩ :=
    run_core2 state s10 D Y X rs ls rd ld sD sY sX (by omega) (by omega) (by omega) f10.1
      (by rw [f10.2.2.2.2.2.2 _ (by decide) (by decide) (by decide) (by decide) (by decide),
        regs9 _ (by decide) (by decide), x10])
      (by rw [f10.2.1, regs9 _ (by decide) (by decide), x12])
      (by rw [f10.2.2.1, regs9 _ (by decide) (by decide), x11])
      (by rw [f10.2.2.2.1, regs9 _ (by decide) (by decide), x14])
      (by rw [f10.2.2.2.2.1, regs9 _ (by decide) (by decide), x13])
      (fun a => by rw [f10.2.2.2.2.2.1, mem_pc, mem8])
      (fun reg h => by
        have h' := h; simp only [MulScratch, not_or] at h'
        rw [f10.2.2.2.2.2.2 reg h'.2.2.1 h'.2.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.2.2.1
          h'.2.2.2.2.2.2.2.2.2.2.1, regs9 reg h'.1 h'.2.1, keep3 reg h]) right left
  refine ⟨finish, _, _,
    (((((run4.thenDo run5).thenDo run6).thenDo run7).thenDo run8).thenDo run9).thenDo (run10.thenDo run11),
    ?_, MulOut_swap res⟩
  unfold mwCycles; rw [if_pos (by omega)]; omega

/-! ### The whole call -/

def mul64Cycles (l r : Nat) : Nat := if l ≤ 2 ∧ r ≤ 2 then 55 else mwCycles l r + 7

theorem run_mul64 (state : State) (D X Y : BitVec 64) (ls rs : Bool) (ld rd : List Nat)
    (sD : SlotSafe D) (sX : SlotSafe X) (sY : SlotSafe Y)
    (sepX : SlotsDisjoint X D) (sepY : SlotsDisjoint Y D)
    (fit : ld.length + rd.length ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1626))
    (r10 : state.getReg .x10 = D) (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (left : Stores state X ls ld) (right : Stores state Y rs rd) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ mul64Cycles ld.length rd.length ∧
      (∃ outSign outDigits, Stores finish D outSign outDigits ∧
        signedLimbValue outSign outDigits = signedLimbValue ls ld * signedLimbValue rs rd ∧
        outDigits.length ≤ ld.length + rd.length) ∧
      finish.pc = state.getReg .x1 &&& ~~~(1#64) ∧
      (∀ reg, ¬ MulScratch reg → finish.getReg reg = state.getReg reg) ∧
      (∀ address, (∀ offset < 4096, address ≠ wordAddress D offset) →
        finish.getMem address = state.getMem address) :=
  run_mul64_head state D X Y ls rs ld rd sD sX sY sepX sepY fit pc r10 r11 r12 left right
    (mwCycles ld.length rd.length)
    (fun s3 pc3 x10 x11 x12 x13 x14 mem3 keep3 ns =>
      run_mw state s3 D X Y ls rs ld rd sD sX sY sepX sepY fit left right pc3 x10 x11 x12 x13 x14 mem3 keep3 ns)

end HermiteSVP.RiscvCandidate.MulWide
