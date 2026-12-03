import RiscvCandidate.MulFast2

/-!
Third fast path of `mul64` (image indices 2552..2627): two operands of three or
four limbs (two words each). Four `MUL`/`MULHU` pairs and a carry chain give the
256-bit product.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ### Loads (2552..2576) -/

def load3Instructions : List Instr :=
  [.LD .x5 .x11 0, .LD .x6 .x12 0, .XOR .x15 .x5 .x6,
   .LD .x5 .x11 16, .LD .x6 .x11 24, .SLLI .x6 .x6 32, .ADD .x5 .x6 .x5,
   .LD .x6 .x11 32, .LD .x7 .x11 40, .SLTIU .x3 .x13 4, .ADDI .x3 .x3 (BitVec.ofInt 12 (-1)),
   .AND .x7 .x7 .x3, .SLLI .x7 .x7 32, .ADD .x6 .x7 .x6,
   .LD .x7 .x12 16, .LD .x8 .x12 24, .SLLI .x8 .x8 32, .ADD .x7 .x8 .x7,
   .LD .x8 .x12 32, .LD .x9 .x12 40, .SLTIU .x3 .x14 4, .ADDI .x3 .x3 (BitVec.ofInt 12 (-1)),
   .AND .x9 .x9 .x3, .SLLI .x9 .x9 32, .ADD .x8 .x9 .x8]
def load3End (state : State) : State := load3Instructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem load3End_fields (state : State) (X Y : BitVec 64) (l r a0 a1 a2 a3 b0 b1 b2 b3 : Nat)
    (hl : l < 2 ^ 64) (hr : r < 2 ^ 64)
    (ha0 : a0 < 2 ^ 32) (ha1 : a1 < 2 ^ 32) (ha2 : a2 < 2 ^ 32) (ha3 : a3 < 2 ^ 32)
    (hb0 : b0 < 2 ^ 32) (hb1 : b1 < 2 ^ 32) (hb2 : b2 < 2 ^ 32) (hb3 : b3 < 2 ^ 32)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2552))
    (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (r13 : state.getReg .x13 = BitVec.ofNat 64 l) (r14 : state.getReg .x14 = BitVec.ofNat 64 r)
    (ma0 : state.getMem (X + 16#64) = BitVec.ofNat 64 a0)
    (ma1 : state.getMem (X + 24#64) = BitVec.ofNat 64 a1)
    (ma2 : state.getMem (X + 32#64) = BitVec.ofNat 64 a2)
    (ma3 : 4 ≤ l → state.getMem (X + 40#64) = BitVec.ofNat 64 a3)
    (mb0 : state.getMem (Y + 16#64) = BitVec.ofNat 64 b0)
    (mb1 : state.getMem (Y + 24#64) = BitVec.ofNat 64 b1)
    (mb2 : state.getMem (Y + 32#64) = BitVec.ofNat 64 b2)
    (mb3 : 4 ≤ r → state.getMem (Y + 40#64) = BitVec.ofNat 64 b3) :
    (load3End state).pc = BitVec.ofNat 64 (4096 + 4 * 2577) ∧
    (load3End state).getReg .x15 = state.getMem X ^^^ state.getMem Y ∧
    (load3End state).getReg .x5 = BitVec.ofNat 64 (a1 * 2 ^ 32 + a0) ∧
    (load3End state).getReg .x6 = BitVec.ofNat 64 ((if 4 ≤ l then a3 else 0) * 2 ^ 32 + a2) ∧
    (load3End state).getReg .x7 = BitVec.ofNat 64 (b1 * 2 ^ 32 + b0) ∧
    (load3End state).getReg .x8 = BitVec.ofNat 64 ((if 4 ≤ r then b3 else 0) * 2 ^ 32 + b2) ∧
    (∀ address, (load3End state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x15 →
      (load3End state).getReg reg = state.getReg reg) := by
  have m1 := fmask4_eq l hl
  have m4 := fmask4_eq r hr
  simp only [load3End, load3Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext16, ext24f, ext32g,
    ext40g, BitVec.add_zero, r11, r12, r13, r14, m1, m4, fand_ite, ma0, ma1, ma2, mb0, mb1, mb2]
  refine ⟨by first | trivial | bv_omega, by first | trivial | rfl, ?_, ?_, ?_, ?_,
    fun _ => by first | trivial | rfl, ?_⟩
  · exact fhi_lo a1 a0 ha1 ha0
  · exact word_ofNat_value4 l a2 a3 ha2 ha3 _ ma3
  · exact fhi_lo b1 b0 hb1 hb0
  · exact word_ofNat_value4 r b2 b3 hb2 hb3 _ mb3
  · intro reg h3 h5 h6 h7 h8 h9 h15; cases reg <;> simp_all [reg_zero]

theorem run_load3 (state : State) (X Y : BitVec 64) (sX : SlotSafe X) (sY : SlotSafe Y)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2552))
    (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y) :
    Runs Program.image state (load3End state) 25 25 := by
  apply run_path load3Instructions
    [2552,2553,2554,2555,2556,2557,2558,2559,2560,2561,2562,2563,2564,2565,2566,2567,2568,2569,2570,2571,
     2572,2573,2574,2575,2576] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [load3Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact load_ok _ _ _ _ X 0 sX (by decide) (by decide) (by simp [load3Instructions, r11, ext0', wordAddress])
    · exact load_ok _ _ _ _ Y 0 sY (by decide) (by decide) (by
        simp [load3Instructions, execInstrBr, reg_pc, reg_set, r12, ext0', wordAddress])
    · rfl
    · exact load_ok _ _ _ _ X 16 sX (by decide) (by decide) (by
        simp [load3Instructions, execInstrBr, reg_pc, reg_set, r11, ext16', wordAddress])
    · exact load_ok _ _ _ _ X 24 sX (by decide) (by decide) (by
        simp [load3Instructions, execInstrBr, reg_pc, reg_set, r11, ext24f', wordAddress])
    · rfl
    · rfl
    · exact load_ok _ _ _ _ X 32 sX (by decide) (by decide) (by
        simp [load3Instructions, execInstrBr, reg_pc, reg_set, r11, ext32f', wordAddress])
    · exact load_ok _ _ _ _ X 40 sX (by decide) (by decide) (by
        simp [load3Instructions, execInstrBr, reg_pc, reg_set, r11, ext40f', wordAddress])
    all_goals try rfl
    · exact load_ok _ _ _ _ Y 16 sY (by decide) (by decide) (by
        simp [load3Instructions, execInstrBr, reg_pc, reg_set, r12, ext16', wordAddress])
    · exact load_ok _ _ _ _ Y 24 sY (by decide) (by decide) (by
        simp [load3Instructions, execInstrBr, reg_pc, reg_set, r12, ext24f', wordAddress])
    all_goals try rfl
    · exact load_ok _ _ _ _ Y 32 sY (by decide) (by decide) (by
        simp [load3Instructions, execInstrBr, reg_pc, reg_set, r12, ext32f', wordAddress])
    · exact load_ok _ _ _ _ Y 40 sY (by decide) (by decide) (by
        simp [load3Instructions, execInstrBr, reg_pc, reg_set, r12, ext40f', wordAddress])
  · intro i; fin_cases i <;> rfl

/-! ### Products (2577..2599) -/

def ddArithInstructions : List Instr :=
  [.SD .x10 .x15 0,
   .MUL .x9 .x5 .x7, .MULHU .x11 .x5 .x7, .MUL .x12 .x5 .x8, .MULHU .x13 .x5 .x8,
   .ADD .x11 .x11 .x12, .SLTU .x14 .x11 .x12,
   .MUL .x12 .x6 .x7, .MULHU .x15 .x6 .x7,
   .ADD .x11 .x11 .x12, .SLTU .x12 .x11 .x12, .ADD .x14 .x14 .x12,
   .ADD .x13 .x13 .x14, .SLTU .x14 .x13 .x14,
   .ADD .x13 .x13 .x15, .SLTU .x15 .x13 .x15, .ADD .x14 .x14 .x15,
   .MUL .x15 .x6 .x8, .MULHU .x7 .x6 .x8,
   .ADD .x13 .x13 .x15, .SLTU .x15 .x13 .x15, .ADD .x14 .x14 .x15,
   .ADD .x7 .x7 .x14]
def ddArithEnd (state : State) : State := ddArithInstructions.foldl execInstrBr state

theorem ddArithCycles : pathCycles ddArithInstructions = 47 := by decide

def bit (c : Bool) : BitVec 64 := if c then 1 else 0

/-- The four result words, as the machine forms them. -/
def ddS1 (a0 b1 b0 : BitVec 64) : BitVec 64 := rv64_mulhu a0 b0 + a0 * b1
def ddW1 (a0 a1 b0 b1 : BitVec 64) : BitVec 64 := ddS1 a0 b1 b0 + a1 * b0
def ddC (a0 a1 b0 b1 : BitVec 64) : BitVec 64 :=
  bit ((ddS1 a0 b1 b0).ult (a0 * b1)) + bit ((ddW1 a0 a1 b0 b1).ult (a1 * b0))
def ddT1 (a0 a1 b0 b1 : BitVec 64) : BitVec 64 := rv64_mulhu a0 b1 + ddC a0 a1 b0 b1
def ddT2 (a0 a1 b0 b1 : BitVec 64) : BitVec 64 := ddT1 a0 a1 b0 b1 + rv64_mulhu a1 b0
def ddW2 (a0 a1 b0 b1 : BitVec 64) : BitVec 64 := ddT2 a0 a1 b0 b1 + a1 * b1
def ddW3 (a0 a1 b0 b1 : BitVec 64) : BitVec 64 :=
  rv64_mulhu a1 b1 + ((bit ((ddT1 a0 a1 b0 b1).ult (ddC a0 a1 b0 b1)) +
    bit ((ddT2 a0 a1 b0 b1).ult (rv64_mulhu a1 b0))) + bit ((ddW2 a0 a1 b0 b1).ult (a1 * b1)))

set_option maxRecDepth 100000 in
theorem ddArithEnd_fields (state : State) (D a0 a1 b0 b1 : BitVec 64) (r10 : state.getReg .x10 = D)
    (r5 : state.getReg .x5 = a0) (r6 : state.getReg .x6 = a1) (r7 : state.getReg .x7 = b0)
    (r8 : state.getReg .x8 = b1) :
    (ddArithEnd state).getReg .x9 = a0 * b0 ∧
    (ddArithEnd state).getReg .x11 = ddW1 a0 a1 b0 b1 ∧
    (ddArithEnd state).getReg .x13 = ddW2 a0 a1 b0 b1 ∧
    (ddArithEnd state).getReg .x7 = ddW3 a0 a1 b0 b1 ∧
    (ddArithEnd state).getReg .x10 = D ∧ (ddArithEnd state).getReg .x1 = state.getReg .x1 ∧
    (ddArithEnd state).pc = state.pc + 92#64 ∧
    (∀ address, (ddArithEnd state).getMem address =
      if address = D then state.getReg .x15 else state.getMem address) ∧
    (∀ reg, reg ≠ .x7 → reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
      (ddArithEnd state).getReg reg = state.getReg reg) := by
  simp only [ddArithEnd, ddArithInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, ext0, BitVec.add_zero, reg_zero, r10, r5, r6, r7, r8, and_true, true_and]
  and_intros
  all_goals try (unfold ddW3 ddW2 ddT2 ddT1 ddC ddW1 ddS1 bit; with_reducible rfl)
  all_goals try (unfold ddW2 ddT2 ddT1 ddC ddW1 ddS1 bit; with_reducible rfl)
  all_goals try (unfold ddW1 ddS1; with_reducible rfl)
  all_goals try (intro _; trivial)
  · bv_omega
  · intro reg h7 h9 h11 h12 h13 h14 h15
    by_cases h0 : reg = .x0
    · rw [if_pos h0, h0, reg_zero]; rfl
    · simp only [h0, h7, h9, h11, h12, h13, h14, h15, ↓reduceIte]

/-! ### Word arithmetic of the products -/

theorem carry_bit (x y : BitVec 64) :
    (bit ((x + y).ult y)).toNat = (x.toNat + y.toNat) / 2 ^ 64 := by
  unfold bit
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.ult, BitVec.toNat_add, decide_eq_true_eq]
  split_ifs with h <;> simp at h ⊢ <;> omega

theorem bit_le (c : Bool) : (bit c).toNat ≤ 1 := by
  unfold bit; split_ifs <;> simp

theorem quad_words (a0 a1 b0 b1 : BitVec 64) (X00 X01 X10 X11 : Nat)
    (b00 : X00 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1)) (b01 : X01 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1))
    (b10 : X10 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1)) (b11 : X11 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1))
    (l00 : (a0 * b0).toNat = X00 % 2 ^ 64) (h00 : (rv64_mulhu a0 b0).toNat = X00 / 2 ^ 64)
    (l01 : (a0 * b1).toNat = X01 % 2 ^ 64) (h01 : (rv64_mulhu a0 b1).toNat = X01 / 2 ^ 64)
    (l10 : (a1 * b0).toNat = X10 % 2 ^ 64) (h10 : (rv64_mulhu a1 b0).toNat = X10 / 2 ^ 64)
    (l11 : (a1 * b1).toNat = X11 % 2 ^ 64) (h11 : (rv64_mulhu a1 b1).toNat = X11 / 2 ^ 64) :
    (a0 * b0).toNat = (X00 + 2 ^ 64 * (X01 + X10) + 2 ^ 128 * X11) % 2 ^ 64 ∧
    (ddW1 a0 a1 b0 b1).toNat = (X00 + 2 ^ 64 * (X01 + X10) + 2 ^ 128 * X11) / 2 ^ 64 % 2 ^ 64 ∧
    (ddW2 a0 a1 b0 b1).toNat = (X00 + 2 ^ 64 * (X01 + X10) + 2 ^ 128 * X11) / 2 ^ 128 % 2 ^ 64 ∧
    (ddW3 a0 a1 b0 b1).toNat = (X00 + 2 ^ 64 * (X01 + X10) + 2 ^ 128 * X11) / 2 ^ 192 := by
  unfold ddW3 ddW2 ddT2 ddT1 ddC ddW1 ddS1
  have cs1 := carry_bit (rv64_mulhu a0 b0) (a0 * b1)
  have cw1 := carry_bit (rv64_mulhu a0 b0 + a0 * b1) (a1 * b0)
  have ct1 := carry_bit (rv64_mulhu a0 b1)
    (bit ((rv64_mulhu a0 b0 + a0 * b1).ult (a0 * b1)) + bit ((rv64_mulhu a0 b0 + a0 * b1 + a1 * b0).ult (a1 * b0)))
  have ct2 := carry_bit (rv64_mulhu a0 b1 +
    (bit ((rv64_mulhu a0 b0 + a0 * b1).ult (a0 * b1)) + bit ((rv64_mulhu a0 b0 + a0 * b1 + a1 * b0).ult (a1 * b0))))
    (rv64_mulhu a1 b0)
  have cw2 := carry_bit (rv64_mulhu a0 b1 +
    (bit ((rv64_mulhu a0 b0 + a0 * b1).ult (a0 * b1)) + bit ((rv64_mulhu a0 b0 + a0 * b1 + a1 * b0).ult (a1 * b0)))
    + rv64_mulhu a1 b0) (a1 * b1)
  simp only [BitVec.toNat_add, l00, h00, l01, h01, l10, h10, l11, h11] at cs1 cw1 ct1 ct2 cw2 ⊢
  omega

/-! ### Stores (2600..2627) -/

def tail3Instructions : List Instr :=
  [.ADDI .x3 .x0 (BitVec.ofInt 12 (-1)), .SRLI .x3 .x3 32,
   .AND .x4 .x9 .x3, .SD .x10 .x4 16, .SRLI .x4 .x9 32, .SD .x10 .x4 24,
   .AND .x4 .x11 .x3, .SD .x10 .x4 32, .SRLI .x4 .x11 32, .SD .x10 .x4 40,
   .AND .x4 .x13 .x3, .SD .x10 .x4 48, .SRLI .x4 .x13 32, .SD .x10 .x4 56,
   .AND .x4 .x7 .x3, .SD .x10 .x4 64, .SRLI .x15 .x7 32, .SD .x10 .x15 72,
   .SRLI .x4 .x13 32, .OR .x4 .x4 .x7, .SLTU .x4 .x0 .x4, .SLTU .x5 .x0 .x7, .SLTU .x6 .x0 .x15,
   .ADD .x4 .x4 .x5, .ADD .x4 .x4 .x6, .ADDI .x4 .x4 5, .SD .x10 .x4 8, .JALR .x0 .x1 0]
def tail3End (state : State) : State := tail3Instructions.foldl execInstrBr state

theorem tail3Cycles : pathCycles tail3Instructions = 28 := by decide

theorem ext64g : signExtend12 (64 : BitVec 12) = 64#64 := by decide
theorem ext72g : signExtend12 (72 : BitVec 12) = 72#64 := by decide
theorem ext5g : signExtend12 (5 : BitVec 12) = 5#64 := by decide

theorem qlen_word (w1 w2 : BitVec 64) (Q : Nat) (hQ : Q < 2 ^ 128)
    (h1 : w1.toNat = Q % 2 ^ 64) (h2 : w2.toNat = Q / 2 ^ 64) :
    (((if (0#64).ult (w1 >>> (32 : BitVec 6).toNat ||| w2) = true then (1 : BitVec 64) else 0) +
        if (0#64).ult w2 = true then (1 : BitVec 64) else 0) +
      if (0#64).ult (w2 >>> (32 : BitVec 6).toNat) = true then (1 : BitVec 64) else 0) + 5#64 =
      BitVec.ofNat 64 (fastLength Q + 4) := by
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

set_option maxRecDepth 100000 in
theorem tail3End_fields (state : State) (D w0 w1 w2 w3 : BitVec 64) (P : Nat) (hP : P < 2 ^ 256)
    (hw0 : w0.toNat = P % 2 ^ 64) (hw1 : w1.toNat = P / 2 ^ 64 % 2 ^ 64)
    (hw2 : w2.toNat = P / 2 ^ 128 % 2 ^ 64) (hw3 : w3.toNat = P / 2 ^ 192)
    (r9 : state.getReg .x9 = w0) (r11 : state.getReg .x11 = w1) (r13 : state.getReg .x13 = w2)
    (r7 : state.getReg .x7 = w3) (r10 : state.getReg .x10 = D) :
    (tail3End state).pc = state.getReg .x1 &&& ~~~(1#64) ∧
    (∀ address, (tail3End state).getMem address =
      if address = D + 8#64 then BitVec.ofNat 64 (fastLength (P / 2 ^ 128) + 4)
      else if address = D + 72#64 then BitVec.ofNat 64 (P / 2 ^ 192 / 2 ^ 32)
      else if address = D + 64#64 then BitVec.ofNat 64 (P / 2 ^ 192 % 2 ^ 32)
      else if address = D + 56#64 then BitVec.ofNat 64 (P / 2 ^ 128 % 2 ^ 64 / 2 ^ 32)
      else if address = D + 48#64 then BitVec.ofNat 64 (P / 2 ^ 128 % 2 ^ 64 % 2 ^ 32)
      else if address = D + 40#64 then BitVec.ofNat 64 (P / 2 ^ 64 % 2 ^ 64 / 2 ^ 32)
      else if address = D + 32#64 then BitVec.ofNat 64 (P / 2 ^ 64 % 2 ^ 64 % 2 ^ 32)
      else if address = D + 24#64 then BitVec.ofNat 64 (P % 2 ^ 64 / 2 ^ 32)
      else if address = D + 16#64 then BitVec.ofNat 64 (P % 2 ^ 64 % 2 ^ 32)
      else state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x15 →
      (tail3End state).getReg reg = state.getReg reg) := by
  have len := qlen_word w2 w3 (P / 2 ^ 128) (by omega) hw2 (by rw [hw3, Nat.div_div_eq_div_mul]; norm_num)
  simp only [tail3End, tail3Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, ext0, ext8, ext16, ext24f, ext32f, ext40f, ext48g, ext56g, ext64g, ext72g, ext5g,
    BitVec.add_zero, reg_zero, r9, r11, r13, r7, r10]
  refine ⟨by first | trivial | rfl, fun address => ?_, ?_⟩
  · rw [len, fmask_const, fand_mask, fand_mask, fand_mask, fand_mask, fshr32, fshr32, fshr32, fshr32, hw0, hw1, hw2, hw3]
  · intro reg h3 h4 h5 h6 h15; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_tail3 (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2600)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (tail3End state) 28 28 := by
  have h := run_pathPriced tail3Instructions
    [2600,2601,2602,2603,2604,2605,2606,2607,2608,2609,2610,2611,2612,2613,2614,2615,2616,2617,2618,2619,
     2620,2621,2622,2623,2624,2625,2626,2627] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [tail3Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.setMem, pc] <;>
        bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      all_goals try rfl
      · exact store_ok _ _ _ _ D 16 sD (by decide) (by decide) (by
          simp [tail3Instructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext16', wordAddress])
      · exact store_ok _ _ _ _ D 24 sD (by decide) (by decide) (by
          simp [tail3Instructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext24f', wordAddress])
      · exact store_ok _ _ _ _ D 32 sD (by decide) (by decide) (by
          simp [tail3Instructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext32f', wordAddress])
      · exact store_ok _ _ _ _ D 40 sD (by decide) (by decide) (by
          simp [tail3Instructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext40f', wordAddress])
      · exact store_ok _ _ _ _ D 48 sD (by decide) (by decide) (by
          simp [tail3Instructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, show signExtend12 48#12 = 48#64 by decide, wordAddress])
      · exact store_ok _ _ _ _ D 56 sD (by decide) (by decide) (by
          simp [tail3Instructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, show signExtend12 56#12 = 56#64 by decide, wordAddress])
      · exact store_ok _ _ _ _ D 64 sD (by decide) (by decide) (by
          simp [tail3Instructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, show signExtend12 64#12 = 64#64 by decide, wordAddress])
      · exact store_ok _ _ _ _ D 72 sD (by decide) (by decide) (by
          simp [tail3Instructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, show signExtend12 72#12 = 72#64 by decide, wordAddress])
      · exact store_ok _ _ _ _ D 8 sD (by decide) (by decide) (by
          simp [tail3Instructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext8', wordAddress]))
  rwa [tail3Cycles] at h

set_option maxRecDepth 100000 in
theorem run_ddArith (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2577)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (ddArithEnd state) 23 47 := by
  have h := run_pathPriced ddArithInstructions
    [2577,2578,2579,2580,2581,2582,2583,2584,2585,2586,2587,2588,2589,2590,2591,2592,2593,2594,2595,2596,
     2597,2598,2599] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [ddArithInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.setMem, pc] <;>
        bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · exact store_ok _ _ _ _ D 0 sD (by decide) (by decide) (by simp [ddArithInstructions, r10, ext0', wordAddress])
      all_goals rfl)
  rwa [ddArithCycles] at h

/-! ### Digits of a product at least `2^128` and below `2^256` -/

def quadDigits (P : Nat) : List Nat :=
  if P < 2 ^ 160 then
    [P % 2 ^ 32, P / 2 ^ 32 % 2 ^ 32, P / 2 ^ 64 % 2 ^ 32, P / 2 ^ 96 % 2 ^ 32, P / 2 ^ 128 % 2 ^ 32]
  else if P < 2 ^ 192 then
    [P % 2 ^ 32, P / 2 ^ 32 % 2 ^ 32, P / 2 ^ 64 % 2 ^ 32, P / 2 ^ 96 % 2 ^ 32, P / 2 ^ 128 % 2 ^ 32,
      P / 2 ^ 160 % 2 ^ 32]
  else if P < 2 ^ 224 then
    [P % 2 ^ 32, P / 2 ^ 32 % 2 ^ 32, P / 2 ^ 64 % 2 ^ 32, P / 2 ^ 96 % 2 ^ 32, P / 2 ^ 128 % 2 ^ 32,
      P / 2 ^ 160 % 2 ^ 32, P / 2 ^ 192 % 2 ^ 32]
  else [P % 2 ^ 32, P / 2 ^ 32 % 2 ^ 32, P / 2 ^ 64 % 2 ^ 32, P / 2 ^ 96 % 2 ^ 32, P / 2 ^ 128 % 2 ^ 32,
    P / 2 ^ 160 % 2 ^ 32, P / 2 ^ 192 % 2 ^ 32, P / 2 ^ 224 % 2 ^ 32]

def quadLength (P : Nat) : Nat :=
  5 + (if 2 ^ 160 ≤ P then 1 else 0) + (if 2 ^ 192 ≤ P then 1 else 0) + (if 2 ^ 224 ≤ P then 1 else 0)

theorem quadDigits_length (P : Nat) : (quadDigits P).length = quadLength P := by
  unfold quadDigits quadLength
  split_ifs <;> simp <;> omega

theorem quadDigits_get (P : Nat) (i : Nat) (hi : i < (quadDigits P).length) :
    (quadDigits P)[i] = P / 2 ^ (32 * i) % 2 ^ 32 := by
  unfold quadDigits at hi ⊢
  split_ifs at hi ⊢ <;> simp at hi <;> interval_cases i <;> simp

theorem quadDigits_valid (P : Nat) : ValidLimbs (quadDigits P) := by
  unfold ValidLimbs
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  rw [quadDigits_get P i hi]
  unfold limbBase; omega

theorem quadDigits_value (P : Nat) (hP : P < 2 ^ 256) : limbValue (quadDigits P) = P := by
  unfold quadDigits
  split_ifs with h1 h2 h3 <;> simp [limbValue, limbBase] <;> omega

theorem quadDigits_last (P : Nat) (hP : P < 2 ^ 256) (big : 2 ^ 128 ≤ P) : (quadDigits P).getLast! ≠ 0 := by
  unfold quadDigits
  split_ifs with h1 h2 h3 <;> simp <;> omega

theorem quadDigits_ne (P : Nat) : quadDigits P ≠ [] := by
  unfold quadDigits; split_ifs <;> simp

theorem quadLength_eq (P : Nat) (big : 2 ^ 128 ≤ P) : fastLength (P / 2 ^ 128) + 4 = quadLength P := by
  unfold fastLength quadLength
  split_ifs <;> omega

theorem quad_length_le (A B l r : Nat) (hl : 3 ≤ l) (hl2 : l ≤ 4) (hr : 3 ≤ r) (hr2 : r ≤ 4)
    (hA : A < 2 ^ (32 * l)) (hB : B < 2 ^ (32 * r)) : quadLength (A * B) ≤ l + r := by
  have hP : A * B < 2 ^ (32 * (l + r)) := by
    rw [show 32 * (l + r) = 32 * l + 32 * r by ring, pow_add]; exact Nat.mul_lt_mul'' hA hB
  unfold quadLength
  interval_cases l <;> interval_cases r <;> norm_num at hP ⊢ <;> split_ifs <;> omega

theorem sq_bound (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
  Nat.mul_le_mul (by omega) (by omega)

theorem word_lt (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : x * 2 ^ 32 + y < 2 ^ 64 := by
  omega

theorem big128 (A B : Nat) (pa : 2 ^ 64 ≤ A) (pb : 2 ^ 64 ≤ B) : 2 ^ 128 ≤ A * B := by
  have : 2 ^ 64 * 2 ^ 64 ≤ A * B := Nat.mul_le_mul pa pb
  omega

theorem prod256 (A0 A1 B0 B1 : Nat) (h0 : A0 < 2 ^ 64) (h1 : A1 < 2 ^ 64) (g0 : B0 < 2 ^ 64) (g1 : B1 < 2 ^ 64) :
    (A0 + 2 ^ 64 * A1) * (B0 + 2 ^ 64 * B1) < 2 ^ 256 := by
  have : (A0 + 2 ^ 64 * A1) * (B0 + 2 ^ 64 * B1) < 2 ^ 128 * 2 ^ 128 := Nat.mul_lt_mul'' (by omega) (by omega)
  omega

theorem prod_expand (A0 A1 B0 B1 : Nat) :
    (A0 + 2 ^ 64 * A1) * (B0 + 2 ^ 64 * B1) = A0 * B0 + 2 ^ 64 * (A0 * B1 + A1 * B0) + 2 ^ 128 * (A1 * B1) := by
  ring

/-! ### From 2552 -/

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem run_dd (state s : State) (D X Y : BitVec 64) (ls rs : Bool) (ld rd : List Nat)
    (sD : SlotSafe D) (sX : SlotSafe X) (sY : SlotSafe Y)
    (hl3 : 3 ≤ ld.length) (hl4 : ld.length ≤ 4) (hr3 : 3 ≤ rd.length) (hr4 : rd.length ≤ 4)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2552))
    (x10 : s.getReg .x10 = D) (x11 : s.getReg .x11 = X) (x12 : s.getReg .x12 = Y)
    (x13 : s.getReg .x13 = BitVec.ofNat 64 ld.length) (x14 : s.getReg .x14 = BitVec.ofNat 64 rd.length)
    (mem : ∀ a, s.getMem a = state.getMem a)
    (keep : ∀ reg, ¬ MulScratch reg → s.getReg reg = state.getReg reg)
    (left : Stores state X ls ld) (right : Stores state Y rs rd) :
    ∃ finish steps cycles, Runs Program.image s finish steps cycles ∧ cycles ≤ 100 ∧
      MulOut state finish D ls rs ld rd := by
  have x1 : s.getReg .x1 = state.getReg .x1 := keep .x1 (by simp [MulScratch])
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, ma0, ma1, ma2, ma3, va, pa⟩ :=
    operand_words2 state X ls ld left hl3 hl4
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, mb0, mb1, mb2, mb3, vb, pb⟩ :=
    operand_words2 state Y rs rd right hr3 hr4
  have hl64 : ld.length < 2 ^ 64 := by omega
  have hr64 : rd.length < 2 ^ 64 := by omega
  have f1 := load3End_fields s X Y ld.length rd.length a0 a1 a2 a3 b0 b1 b2 b3 hl64 hr64 ha0 ha1 ha2 ha3
    hb0 hb1 hb2 hb3 pc x11 x12 x13 x14
    (by rw [mem, ma0]) (by rw [mem, ma1]) (by rw [mem, ma2]) (fun h => by rw [mem, ma3 h])
    (by rw [mem, mb0]) (by rw [mem, mb1]) (by rw [mem, mb2]) (fun h => by rw [mem, mb3 h])
  have run1 := run_load3 s X Y sX sY pc x11 x12
  let s1 := load3End s
  set A := limbValue ld with hA
  set B := limbValue rd with hB
  set A0 := a1 * 2 ^ 32 + a0 with hA0
  set A1 := (if 4 ≤ ld.length then a3 else 0) * 2 ^ 32 + a2 with hA1
  set B0 := b1 * 2 ^ 32 + b0 with hB0
  set B1 := (if 4 ≤ rd.length then b3 else 0) * 2 ^ 32 + b2 with hB1
  have hA064 : A0 < 2 ^ 64 := word_lt a1 a0 ha1 ha0
  have hA164 : A1 < 2 ^ 64 := cword_lt _ a3 a2 ha3 ha2
  have hB064 : B0 < 2 ^ 64 := word_lt b1 b0 hb1 hb0
  have hB164 : B1 < 2 ^ 64 := cword_lt _ b3 b2 hb3 hb2
  have eA : A = A0 + 2 ^ 64 * A1 := va
  have eB : B = B0 + 2 ^ 64 * B1 := vb
  have x10_1 : s1.getReg .x10 = D := by
    rw [f1.2.2.2.2.2.2.2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x10]
  have f2 := ddArithEnd_fields s1 D (BitVec.ofNat 64 A0) (BitVec.ofNat 64 A1) (BitVec.ofNat 64 B0)
    (BitVec.ofNat 64 B1) x10_1 f1.2.2.1 f1.2.2.2.1 f1.2.2.2.2.1 f1.2.2.2.2.2.1
  have run2 := run_ddArith s1 D sD f1.1 x10_1
  let s2 := ddArithEnd s1
  have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 2600) := by rw [f2.2.2.2.2.2.2.1, f1.1]; decide
  have q := quad_words (BitVec.ofNat 64 A0) (BitVec.ofNat 64 A1) (BitVec.ofNat 64 B0) (BitVec.ofNat 64 B1)
    (A0 * B0) (A0 * B1) (A1 * B0) (A1 * B1) (sq_bound _ _ hA064 hB064) (sq_bound _ _ hA064 hB164)
    (sq_bound _ _ hA164 hB064) (sq_bound _ _ hA164 hB164)
    (fmul_lo _ _ hA064 hB064) (fmul_hi _ _ hA064 hB064) (fmul_lo _ _ hA064 hB164) (fmul_hi _ _ hA064 hB164)
    (fmul_lo _ _ hA164 hB064) (fmul_hi _ _ hA164 hB064) (fmul_lo _ _ hA164 hB164) (fmul_hi _ _ hA164 hB164)
  have eP : A * B = A0 * B0 + 2 ^ 64 * (A0 * B1 + A1 * B0) + 2 ^ 128 * (A1 * B1) := by
    rw [eA, eB]; exact prod_expand A0 A1 B0 B1
  rw [← eP] at q
  have hP : A * B < 2 ^ 256 := by rw [eA, eB]; exact prod256 A0 A1 B0 B1 hA064 hA164 hB064 hB164
  have big : 2 ^ 128 ≤ A * B := by
    exact big128 A B pa pb
  have f3 := tail3End_fields s2 D _ _ _ _ (A * B) hP q.1 q.2.1 q.2.2.1 q.2.2.2 f2.1 f2.2.1 f2.2.2.1
    f2.2.2.2.1 f2.2.2.2.2.1
  have run3 := run_tail3 s2 D sD pc2 f2.2.2.2.2.1
  let s3 := tail3End s2
  have mem3 : ∀ address, s3.getMem address =
      if address = D + 8#64 then BitVec.ofNat 64 (quadLength (A * B))
      else if address = D + 72#64 then BitVec.ofNat 64 (A * B / 2 ^ 192 / 2 ^ 32)
      else if address = D + 64#64 then BitVec.ofNat 64 (A * B / 2 ^ 192 % 2 ^ 32)
      else if address = D + 56#64 then BitVec.ofNat 64 (A * B / 2 ^ 128 % 2 ^ 64 / 2 ^ 32)
      else if address = D + 48#64 then BitVec.ofNat 64 (A * B / 2 ^ 128 % 2 ^ 64 % 2 ^ 32)
      else if address = D + 40#64 then BitVec.ofNat 64 (A * B / 2 ^ 64 % 2 ^ 64 / 2 ^ 32)
      else if address = D + 32#64 then BitVec.ofNat 64 (A * B / 2 ^ 64 % 2 ^ 64 % 2 ^ 32)
      else if address = D + 24#64 then BitVec.ofNat 64 (A * B % 2 ^ 64 / 2 ^ 32)
      else if address = D + 16#64 then BitVec.ofNat 64 (A * B % 2 ^ 64 % 2 ^ 32)
      else if address = D then state.getMem X ^^^ state.getMem Y else state.getMem address := by
    intro address; rw [f3.2.1, ← quadLength_eq _ big, f2.2.2.2.2.2.2.2.1, f1.2.1, f1.2.2.2.2.2.2.1, mem, mem, mem]
  have lenLe : quadLength (A * B) ≤ ld.length + rd.length := by
    apply quad_length_le A B _ _ hl3 hl4 hr3 hr4
    · rw [va]; exact long_pow _ a0 a1 a2 a3 hl3 hl4 ha0 ha1 ha2 ha3
    · rw [vb]; exact long_pow _ b0 b1 b2 b3 hr3 hr4 hb0 hb1 hb2 hb3
  have value : signedLimbValue (xor ls rs) (quadDigits (A * B)) = signedLimbValue ls ld * signedLimbValue rs rd := by
    unfold signedLimbValue
    rw [quadDigits_value _ hP]
    cases ls <;> cases rs <;> simp [hA, hB] <;> push_cast <;> ring
  refine ⟨s3, _, _, (run1.thenDo run2).thenDo run3, by omega,
    ⟨xor ls rs, quadDigits (A * B), ?_, value, by rw [quadDigits_length]; exact lenLe⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, quadDigits_valid _, fun h => absurd h (quadDigits_ne _),
      fun _ => quadDigits_last _ hP big, ?_⟩
    · rw [mem3, if_neg (show D ≠ D + 8#64 from (waD_ne0 sD 8 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 72#64 from (waD_ne0 sD 72 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 64#64 from (waD_ne0 sD 64 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 56#64 from (waD_ne0 sD 56 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 48#64 from (waD_ne0 sD 48 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 40#64 from (waD_ne0 sD 40 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 32#64 from (waD_ne0 sD 32 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 24#64 from (waD_ne0 sD 24 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 16#64 from (waD_ne0 sD 16 (by omega) (by omega)).symm), if_pos rfl,
        left.1, right.1, sign_xor]
    · rw [mem3, if_pos (show (D + 8 : BitVec 64) = D + 8#64 from rfl), quadDigits_length]
    · rw [quadDigits_length]; unfold quadLength Program.limbCapacity; split_ifs <;> omega
    · intro ⟨i, hi⟩
      rw [quadDigits_length] at hi
      have h8 : i < 8 := by unfold quadLength at hi; split_ifs at hi <;> omega
      rw [quadDigits_get _ i (by rw [quadDigits_length]; exact hi)]
      show s3.getMem (D + BitVec.ofNat 64 (16 + 8 * i)) = _
      have ne : ∀ p q : Nat, p ≤ 4096 → q ≤ 4096 → p ≠ q → D + BitVec.ofNat 64 p ≠ D + BitVec.ofNat 64 q :=
        fun p q hp hq h => waD_ne sD p q hp hq h
      interval_cases i
      · show s3.getMem (D + 16#64) = _
        rw [mem3, if_neg (ne 16 8 (by omega) (by omega) (by omega)), if_neg (ne 16 72 (by omega) (by omega) (by omega)),
          if_neg (ne 16 64 (by omega) (by omega) (by omega)),
          if_neg (ne 16 56 (by omega) (by omega) (by omega)),
          if_neg (ne 16 48 (by omega) (by omega) (by omega)), if_neg (ne 16 40 (by omega) (by omega) (by omega)),
          if_neg (ne 16 32 (by omega) (by omega) (by omega)), if_neg (ne 16 24 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 24#64) = _
        rw [mem3, if_neg (ne 24 8 (by omega) (by omega) (by omega)), if_neg (ne 24 72 (by omega) (by omega) (by omega)),
          if_neg (ne 24 64 (by omega) (by omega) (by omega)),
          if_neg (ne 24 56 (by omega) (by omega) (by omega)),
          if_neg (ne 24 48 (by omega) (by omega) (by omega)), if_neg (ne 24 40 (by omega) (by omega) (by omega)),
          if_neg (ne 24 32 (by omega) (by omega) (by omega)), if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 32#64) = _
        rw [mem3, if_neg (ne 32 8 (by omega) (by omega) (by omega)), if_neg (ne 32 72 (by omega) (by omega) (by omega)),
          if_neg (ne 32 64 (by omega) (by omega) (by omega)),
          if_neg (ne 32 56 (by omega) (by omega) (by omega)),
          if_neg (ne 32 48 (by omega) (by omega) (by omega)), if_neg (ne 32 40 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 40#64) = _
        rw [mem3, if_neg (ne 40 8 (by omega) (by omega) (by omega)), if_neg (ne 40 72 (by omega) (by omega) (by omega)),
          if_neg (ne 40 64 (by omega) (by omega) (by omega)),
          if_neg (ne 40 56 (by omega) (by omega) (by omega)),
          if_neg (ne 40 48 (by omega) (by omega) (by omega)), if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 48#64) = _
        rw [mem3, if_neg (ne 48 8 (by omega) (by omega) (by omega)), if_neg (ne 48 72 (by omega) (by omega) (by omega)),
          if_neg (ne 48 64 (by omega) (by omega) (by omega)),
          if_neg (ne 48 56 (by omega) (by omega) (by omega)), if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 56#64) = _
        rw [mem3, if_neg (ne 56 8 (by omega) (by omega) (by omega)), if_neg (ne 56 72 (by omega) (by omega) (by omega)),
          if_neg (ne 56 64 (by omega) (by omega) (by omega)), if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 64#64) = _
        rw [mem3, if_neg (ne 64 8 (by omega) (by omega) (by omega)), if_neg (ne 64 72 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 72#64) = _
        rw [mem3, if_neg (ne 72 8 (by omega) (by omega) (by omega)), if_pos rfl]
        all_goals (congr 1 <;> omega)
  · rw [f3.1, f2.2.2.2.2.2.1, f1.2.2.2.2.2.2.2 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), x1]
  · intro reg h
    have h' := h
    simp only [MulScratch, not_or] at h'
    rw [f3.2.2 reg h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.2.2.2.2.2.2.2,
      f2.2.2.2.2.2.2.2.2 reg h'.2.2.2.2.1 h'.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.2.1
        h'.2.2.2.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.2.2.2.2,
      f1.2.2.2.2.2.2.2 reg h'.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1 h'.2.2.2.2.2.1 h'.2.2.2.2.2.2.1
        h'.2.2.2.2.2.2.2.2.2.2.2, keep reg h]
  · intro address o
    rw [mem3, if_neg (show address ≠ D + 8#64 from o 8 (by omega)),
      if_neg (show address ≠ D + 72#64 from o 72 (by omega)),
      if_neg (show address ≠ D + 64#64 from o 64 (by omega)),
      if_neg (show address ≠ D + 56#64 from o 56 (by omega)),
      if_neg (show address ≠ D + 48#64 from o 48 (by omega)),
      if_neg (show address ≠ D + 40#64 from o 40 (by omega)),
      if_neg (show address ≠ D + 32#64 from o 32 (by omega)),
      if_neg (show address ≠ D + 24#64 from o 24 (by omega)),
      if_neg (show address ≠ D + 16#64 from o 16 (by omega)),
      if_neg (show address ≠ D by rw [← D_wa D]; exact o 0 (by omega))]

/-! ### The whole call -/

def mul64Cycles (l r : Nat) : Nat := if l ≤ 2 ∧ r ≤ 2 then 55 else mwCycles l r 100 + 7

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
    (mwCycles ld.length rd.length 100)
    (fun s3 pc3 x10 x11 x12 x13 x14 mem3 keep3 ns =>
      run_mw state s3 D X Y ls rs ld rd sD sX sY sepX sepY fit left right pc3 x10 x11 x12 x13 x14 mem3 keep3 ns
        100 (fun s9 pc9 y10 y11 y12 y13 y14 mem9 keep9 l3 l4 r3 r4 =>
          run_dd state s9 D X Y ls rs ld rd sD sX sY l3 l4 r3 r4 pc9 y10 y11 y12 y13 y14 mem9 keep9 left right))

end HermiteSVP.RiscvCandidate.MulWide
