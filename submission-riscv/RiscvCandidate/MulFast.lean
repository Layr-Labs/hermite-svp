import RiscvCandidate.MulWideRun

/-!
Fast path of `mul64` for one-word operands (image indices 2436..2483).

Word 1626 jumps here. The block loads both lengths. If both are at most two limbs
(one 64-bit word), it forms the 128-bit product with one `MUL` and one `MULHU`,
stores up to four limbs, the sign and the exact length, and returns through `x1`.
Zero operands take the shared zero exit at 1709. Otherwise it continues with the
general routine at 1628 with both lengths already loaded.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ### Arithmetic helpers -/

theorem fult_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem fmask_eq (L : Nat) (hL : L < 2 ^ 64) :
    (if BitVec.ult (BitVec.ofNat 64 L) (signExtend12 2) then (1 : BitVec 64) else 0) +
      signExtend12 (BitVec.ofInt 12 (-1)) = if L < 2 then 0#64 else BitVec.allOnes 64 := by
  rw [show signExtend12 (2 : BitVec 12) = BitVec.ofNat 64 2 by decide, fult_ofNat _ _ hL (by norm_num),
    show signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 by decide]
  by_cases h : L < 2
  · simp only [h, decide_true, ↓reduceIte]; decide
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide

theorem fand_ite (x : BitVec 64) (p : Prop) [Decidable p] :
    (x &&& if p then 0#64 else BitVec.allOnes 64) = if p then 0#64 else x := by
  split
  · simp
  · exact BitVec.and_allOnes

set_option maxRecDepth 100000 in
theorem fhi_lo (v a : Nat) (hv : v < 2 ^ 32) (ha : a < 2 ^ 32) :
    BitVec.ofNat 64 v <<< (32 : BitVec 6).toNat + BitVec.ofNat 64 a = BitVec.ofNat 64 (v * 2 ^ 32 + a) := by
  apply BitVec.eq_of_toNat_eq
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by norm_num
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, show (32 : BitVec 6).toNat = 32 from rfl,
    Nat.shiftLeft_eq, h32, h64] at *
  omega

theorem fzero_ite (p : Prop) [Decidable p] (v : Nat) (hv : v < 2 ^ 32) :
    (if p then 0#64 else BitVec.ofNat 64 v) = BitVec.ofNat 64 (if p then 0 else v) := by
  split <;> rfl

/-- The limbs of a product below `2^128`, without leading zero limbs. -/
def fastDigits (P : Nat) : List Nat :=
  if P < 2 ^ 32 then [P]
  else if P < 2 ^ 64 then [P % 2 ^ 32, P / 2 ^ 32]
  else if P < 2 ^ 96 then [P % 2 ^ 32, P / 2 ^ 32 % 2 ^ 32, P / 2 ^ 64]
  else [P % 2 ^ 32, P / 2 ^ 32 % 2 ^ 32, P / 2 ^ 64 % 2 ^ 32, P / 2 ^ 96]

def fastLength (P : Nat) : Nat :=
  1 + (if 2 ^ 32 ≤ P then 1 else 0) + (if 2 ^ 64 ≤ P then 1 else 0) + (if 2 ^ 96 ≤ P then 1 else 0)

theorem fastDigits_length (P : Nat) : (fastDigits P).length = fastLength P := by
  unfold fastDigits fastLength
  split_ifs <;> simp <;> omega

theorem fastDigits_get (P : Nat) (hP : P < 2 ^ 128) (i : Nat) (hi : i < (fastDigits P).length) :
    (fastDigits P)[i] = P / 2 ^ (32 * i) % 2 ^ 32 := by
  rcases (show P < 2^32 ∨ (2^32 ≤ P ∧ P < 2^64) ∨ (2^64 ≤ P ∧ P < 2^96) ∨ 2^96 ≤ P by omega) with h|h|h|h
  · have e : fastDigits P = [P] := by unfold fastDigits; rw [if_pos h]
    have hi' : i < 1 := by simpa [e] using hi
    simp only [e]
    interval_cases i; simp; omega
  · have e : fastDigits P = [P % 2 ^ 32, P / 2 ^ 32] := by
      unfold fastDigits; rw [if_neg (by omega), if_pos h.2]
    have hi' : i < 2 := by simpa [e] using hi
    simp only [e]
    interval_cases i <;> simp <;> omega
  · have e : fastDigits P = [P % 2 ^ 32, P / 2 ^ 32 % 2 ^ 32, P / 2 ^ 64] := by
      unfold fastDigits; rw [if_neg (by omega), if_neg (by omega), if_pos h.2]
    have hi' : i < 3 := by simpa [e] using hi
    simp only [e]
    interval_cases i <;> simp <;> omega
  · have e : fastDigits P = [P % 2 ^ 32, P / 2 ^ 32 % 2 ^ 32, P / 2 ^ 64 % 2 ^ 32, P / 2 ^ 96] := by
      unfold fastDigits; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hi' : i < 4 := by simpa [e] using hi
    simp only [e]
    interval_cases i <;> simp <;> omega

theorem fastDigits_valid (P : Nat) (hP : P < 2 ^ 128) : ValidLimbs (fastDigits P) := by
  unfold ValidLimbs
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  rw [fastDigits_get P hP i hi]
  unfold limbBase; omega

theorem fastDigits_value (P : Nat) (hP : P < 2 ^ 128) : limbValue (fastDigits P) = P := by
  unfold fastDigits
  split_ifs with h1 h2 h3 <;> simp [limbValue, limbBase] <;> omega

theorem fastDigits_last (P : Nat) (hP : P < 2 ^ 128) (pos : 0 < P) : (fastDigits P).getLast! ≠ 0 := by
  unfold fastDigits
  split_ifs with h1 h2 h3 <;> simp <;> omega

theorem fastDigits_ne (P : Nat) : fastDigits P ≠ [] := by
  unfold fastDigits; split_ifs <;> simp

/-! ### Length check (2438..2440) -/

def checkInstructions : List Instr := [.SLTIU .x3 .x13 3, .SLTIU .x4 .x14 3, .AND .x3 .x3 .x4]
def checkEnd (state : State) : State := checkInstructions.foldl execInstrBr state

theorem checkEnd_fields (state : State) (l r : Nat) (hl : l < 2 ^ 64) (hr : r < 2 ^ 64)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2438))
    (r13 : state.getReg .x13 = BitVec.ofNat 64 l) (r14 : state.getReg .x14 = BitVec.ofNat 64 r) :
    (checkEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 2441) ∧
    ((checkEnd state).getReg .x3 = 0#64 ↔ ¬ (l < 3 ∧ r < 3)) ∧
    (∀ address, (checkEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → (checkEnd state).getReg reg = state.getReg reg) := by
  have e3 : signExtend12 (3 : BitVec 12) = BitVec.ofNat 64 3 := by decide
  simp only [checkEnd, checkInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r13, r14, e3,
    fult_ofNat _ _ hl (by norm_num : 3 < 2 ^ 64), fult_ofNat _ _ hr (by norm_num : 3 < 2 ^ 64)]
  refine ⟨by bv_omega, ?_, fun _ => trivial, ?_⟩
  · by_cases a : l < 3 <;> by_cases b : r < 3 <;> simp [a, b]
  · intro reg h3 h4; cases reg <;> simp_all [reg_zero]

theorem run_check (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2438)) :
    Runs Program.image state (checkEnd state) 3 3 := by
  apply run_path checkInstructions [2438, 2439, 2440] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [checkInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### Loads (2444..2460): sign and both one-word operands -/

def loadInstructions : List Instr :=
  [.LD .x5 .x11 0, .LD .x6 .x12 0, .XOR .x5 .x5 .x6,
   .LD .x7 .x11 16, .LD .x8 .x11 24, .SLTIU .x3 .x13 2, .ADDI .x3 .x3 (BitVec.ofInt 12 (-1)),
   .AND .x8 .x8 .x3, .SLLI .x8 .x8 32, .ADD .x7 .x8 .x7,
   .LD .x8 .x12 16, .LD .x9 .x12 24, .SLTIU .x3 .x14 2, .ADDI .x3 .x3 (BitVec.ofInt 12 (-1)),
   .AND .x9 .x9 .x3, .SLLI .x9 .x9 32, .ADD .x8 .x9 .x8]
def loadEnd (state : State) : State := loadInstructions.foldl execInstrBr state

theorem ext24f : signExtend12 (24 : BitVec 12) = 24#64 := by decide

theorem word_ofNat_value (l a0 a1 : Nat) (ha0 : a0 < 2 ^ 32) (ha1 : a1 < 2 ^ 32) (g : BitVec 64)
    (hg : 2 ≤ l → g = BitVec.ofNat 64 a1) :
    (if l < 2 then 0#64 else g) <<< (32 : BitVec 6).toNat + BitVec.ofNat 64 a0 =
      BitVec.ofNat 64 ((if 2 ≤ l then a1 else 0) * 2 ^ 32 + a0) := by
  by_cases h : l < 2
  · rw [if_pos h, if_neg (by omega), ← fhi_lo 0 a0 (by norm_num) ha0]
  · rw [if_neg h, if_pos (by omega), hg (by omega)]; exact fhi_lo a1 a0 ha1 ha0

set_option maxRecDepth 100000 in
theorem loadEnd_fields (state : State) (X Y : BitVec 64) (l r a0 a1 b0 b1 : Nat)
    (hl : l < 2 ^ 64) (hr : r < 2 ^ 64)
    (ha0 : a0 < 2 ^ 32) (ha1 : a1 < 2 ^ 32) (hb0 : b0 < 2 ^ 32) (hb1 : b1 < 2 ^ 32)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2444))
    (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (r13 : state.getReg .x13 = BitVec.ofNat 64 l) (r14 : state.getReg .x14 = BitVec.ofNat 64 r)
    (ma0 : state.getMem (X + 16#64) = BitVec.ofNat 64 a0)
    (ma1 : 2 ≤ l → state.getMem (X + 24#64) = BitVec.ofNat 64 a1)
    (mb0 : state.getMem (Y + 16#64) = BitVec.ofNat 64 b0)
    (mb1 : 2 ≤ r → state.getMem (Y + 24#64) = BitVec.ofNat 64 b1) :
    (loadEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 2461) ∧
    (loadEnd state).getReg .x5 = state.getMem X ^^^ state.getMem Y ∧
    (loadEnd state).getReg .x7 = BitVec.ofNat 64 ((if 2 ≤ l then a1 else 0) * 2 ^ 32 + a0) ∧
    (loadEnd state).getReg .x8 = BitVec.ofNat 64 ((if 2 ≤ r then b1 else 0) * 2 ^ 32 + b0) ∧
    (∀ address, (loadEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
      (loadEnd state).getReg reg = state.getReg reg) := by
  have m1 := fmask_eq l hl
  have m2 := fmask_eq r hr
  simp only [loadEnd, loadInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext16, ext24f,
    BitVec.add_zero, r11, r12, r13, r14, m1, m2, fand_ite, ma0, mb0]
  refine ⟨by first | trivial | bv_omega, by first | trivial | rfl, ?_, ?_, fun _ => by first | trivial | rfl, ?_⟩
  · exact word_ofNat_value l a0 a1 ha0 ha1 _ ma1
  · exact word_ofNat_value r b0 b1 hb0 hb1 _ mb1
  · intro reg h3 h5 h6 h7 h8 h9; cases reg <;> simp_all [reg_zero]

/-! ### Product and stores (2461..2483) -/

def tailInstructions : List Instr :=
  [.SD .x10 .x5 0, .MUL .x9 .x7 .x8, .MULHU .x15 .x7 .x8, .ADDI .x3 .x0 (BitVec.ofInt 12 (-1)),
   .SRLI .x3 .x3 32, .AND .x4 .x9 .x3, .SD .x10 .x4 16, .SRLI .x4 .x9 32, .SD .x10 .x4 24,
   .AND .x4 .x15 .x3, .SD .x10 .x4 32, .SRLI .x6 .x15 32, .SD .x10 .x6 40,
   .SRLI .x4 .x9 32, .OR .x4 .x4 .x15, .SLTU .x4 .x0 .x4, .SLTU .x5 .x0 .x15, .SLTU .x6 .x0 .x6,
   .ADD .x4 .x4 .x5, .ADD .x4 .x4 .x6, .ADDI .x4 .x4 1, .SD .x10 .x4 8, .JALR .x0 .x1 0]
def tailEnd (state : State) : State := tailInstructions.foldl execInstrBr state

theorem tailCycles : pathCycles tailInstructions = 29 := by decide

theorem ext32f : signExtend12 (32 : BitVec 12) = 32#64 := by decide
theorem ext40f : signExtend12 (40 : BitVec 12) = 40#64 := by decide
theorem ext24f' : signExtend12 24#12 = 24#64 := by decide
theorem ext32f' : signExtend12 32#12 = 32#64 := by decide
theorem ext40f' : signExtend12 40#12 = 40#64 := by decide
theorem ext1f : signExtend12 (1 : BitVec 12) = 1#64 := by decide

theorem fmask_const : (0#64 + signExtend12 (BitVec.ofInt 12 (-1))) >>> (32 : BitVec 6).toNat =
    BitVec.ofNat 64 (2 ^ 32 - 1) := by decide

theorem fand_mask (x : BitVec 64) : x &&& BitVec.ofNat 64 (2 ^ 32 - 1) = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2 ^ 32 - 1 < 2 ^ 64 by norm_num), Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem fshr32 (x : BitVec 64) : x >>> (32 : BitVec 6).toNat = BitVec.ofNat 64 (x.toNat / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    show (32 : BitVec 6).toNat = 32 from rfl]
  have := x.isLt
  omega

theorem fpos_or (a b : Nat) : 0 < a ||| b ↔ 0 < a ∨ 0 < b := by
  simp only [Nat.pos_iff_ne_zero, ne_eq, Nat.or_eq_zero_iff, not_and_or]

theorem flen_word (lo hi : BitVec 64) (P : Nat) (hP : P < 2 ^ 128)
    (hlo : lo.toNat = P % 2 ^ 64) (hhi : hi.toNat = P / 2 ^ 64) :
    (((if (0#64).ult (lo >>> (32 : BitVec 6).toNat ||| hi) = true then (1 : BitVec 64) else 0) +
        if (0#64).ult hi = true then (1 : BitVec 64) else 0) +
      if (0#64).ult (hi >>> (32 : BitVec 6).toNat) = true then (1 : BitVec 64) else 0) + signExtend12 1 =
      BitVec.ofNat 64 (fastLength P) := by
  simp only [BitVec.ult, BitVec.toNat_or, BitVec.toNat_ushiftRight, hlo, hhi, BitVec.toNat_ofNat,
    decide_eq_true_eq, fpos_or, Nat.shiftRight_eq_div_pow, show (32 : BitVec 6).toNat = 32 from rfl,
    Nat.zero_mod]
  unfold fastLength
  rcases (show P < 2^32 ∨ (2^32 ≤ P ∧ P < 2^64) ∨ (2^64 ≤ P ∧ P < 2^96) ∨ 2^96 ≤ P by omega) with h|h|h|h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]; decide
  · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
      if_neg (by omega)]; decide
  · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega),
      if_neg (by omega)]; decide
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_pos (by omega)]; decide

theorem fmul_lo (A B : Nat) (hA : A < 2 ^ 64) (hB : B < 2 ^ 64) :
    (BitVec.ofNat 64 A * BitVec.ofNat 64 B).toNat = A * B % 2 ^ 64 := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB]

theorem fmul_hi (A B : Nat) (hA : A < 2 ^ 64) (hB : B < 2 ^ 64) :
    (rv64_mulhu (BitVec.ofNat 64 A) (BitVec.ofNat 64 B)).toNat = A * B / 2 ^ 64 := by
  rw [mulhu_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB]

set_option maxRecDepth 100000 in
theorem tailEnd_fields (state : State) (D S : BitVec 64) (A B : Nat) (hA : A < 2 ^ 64) (hB : B < 2 ^ 64)
    (r5 : state.getReg .x5 = S) (r7 : state.getReg .x7 = BitVec.ofNat 64 A)
    (r8 : state.getReg .x8 = BitVec.ofNat 64 B) (r10 : state.getReg .x10 = D) :
    (tailEnd state).pc = state.getReg .x1 &&& ~~~(1#64) ∧
    (∀ address, (tailEnd state).getMem address =
      if address = D + 8#64 then BitVec.ofNat 64 (fastLength (A * B))
      else if address = D + 40#64 then BitVec.ofNat 64 (A * B / 2 ^ 64 / 2 ^ 32)
      else if address = D + 32#64 then BitVec.ofNat 64 (A * B / 2 ^ 64 % 2 ^ 32)
      else if address = D + 24#64 then BitVec.ofNat 64 (A * B % 2 ^ 64 / 2 ^ 32)
      else if address = D + 16#64 then BitVec.ofNat 64 (A * B % 2 ^ 64 % 2 ^ 32)
      else if address = D then S else state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x9 → reg ≠ .x15 →
      (tailEnd state).getReg reg = state.getReg reg) := by
  have hP : A * B < 2 ^ 128 := by
    calc A * B < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hA hB
      _ = 2 ^ 128 := by norm_num
  have len := flen_word _ _ (A * B) hP (fmul_lo A B hA hB) (fmul_hi A B hA hB)
  simp only [tailEnd, tailInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, ext0, ext8, ext16, ext24f, ext32f, ext40f, ext1f, BitVec.add_zero, reg_zero,
    r5, r7, r8, r10]
  rw [ext1f] at len
  refine ⟨trivial, fun address => ?_, ?_⟩
  · rw [len]
    rw [fmask_const, fand_mask, fand_mask, fshr32, fshr32, fmul_lo A B hA hB, fmul_hi A B hA hB]
  · intro reg h3 h4 h5 h6 h9 h15; cases reg <;> simp_all [reg_zero]

theorem run_tail (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2461)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (tailEnd state) 23 29 := by
  have h := run_pathPriced tailInstructions
    [2461,2462,2463,2464,2465,2466,2467,2468,2469,2470,2471,2472,2473,2474,2475,2476,2477,2478,2479,2480,
     2481,2482,2483] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [tailInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.setMem, pc] <;>
        bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · exact store_ok _ _ _ _ D 0 sD (by decide) (by decide) (by simp [tailInstructions, r10, ext0', wordAddress])
      all_goals try rfl
      · exact store_ok _ _ _ _ D 16 sD (by decide) (by decide) (by
          simp [tailInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext16', wordAddress])
      · exact store_ok _ _ _ _ D 24 sD (by decide) (by decide) (by
          simp [tailInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext24f', wordAddress])
      · exact store_ok _ _ _ _ D 32 sD (by decide) (by decide) (by
          simp [tailInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext32f', wordAddress])
      · exact store_ok _ _ _ _ D 40 sD (by decide) (by decide) (by
          simp [tailInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext40f', wordAddress])
      · exact store_ok _ _ _ _ D 8 sD (by decide) (by decide) (by
          simp [tailInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext8', wordAddress]))
  rwa [tailCycles] at h

/-! ### Operands and output -/

theorem operand_words (st : State) (X : BitVec 64) (sg : Bool) (ld : List Nat) (h : Stores st X sg ld)
    (h1 : 1 ≤ ld.length) (h2 : ld.length ≤ 2) :
    ∃ a0 a1, a0 < 2 ^ 32 ∧ a1 < 2 ^ 32 ∧ st.getMem (X + 16#64) = BitVec.ofNat 64 a0 ∧
      (2 ≤ ld.length → st.getMem (X + 24#64) = BitVec.ofNat 64 a1) ∧
      limbValue ld = (if 2 ≤ ld.length then a1 else 0) * 2 ^ 32 + a0 ∧ 0 < limbValue ld := by
  obtain ⟨_, _, _, valid, _, last, limbs⟩ := h
  rcases ld with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, t⟩⟩⟩
  · simp at h1
  · have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    have l0 : d0 ≠ 0 := by simpa using last (by simp)
    have m0 := limbs ⟨0, by simp⟩
    refine ⟨d0, 0, v0, by norm_num, by simpa [limbAddress] using m0, by simp, ?_, ?_⟩
    · simp [limbValue]
    · simp [limbValue]; omega
  · have v0 : d0 < 2 ^ 32 := valid d0 (by simp)
    have v1 : d1 < 2 ^ 32 := valid d1 (by simp)
    have l1 : d1 ≠ 0 := by simpa using last (by simp)
    have m0 := limbs ⟨0, by simp⟩
    have m1 := limbs ⟨1, by simp⟩
    refine ⟨d0, d1, v0, v1, by simpa [limbAddress] using m0, fun _ => by simpa [limbAddress] using m1, ?_, ?_⟩
    · simp [limbValue, limbBase]; ring
    · simp [limbValue, limbBase]; omega
  · simp at h2

theorem fast_length_le (A B l r : Nat) (hl : 1 ≤ l) (hr : 1 ≤ r) (hl2 : l ≤ 2) (hr2 : r ≤ 2)
    (hA : A < 2 ^ (32 * l)) (hB : B < 2 ^ (32 * r)) : fastLength (A * B) ≤ l + r := by
  have hP : A * B < 2 ^ (32 * (l + r)) := by
    rw [show 32 * (l + r) = 32 * l + 32 * r by ring, pow_add]; exact Nat.mul_lt_mul'' hA hB
  unfold fastLength
  interval_cases l <;> interval_cases r <;> norm_num at hP ⊢ <;> split_ifs <;> omega

theorem fast_signed (ls rs : Bool) (ld rd : List Nat) :
    signedLimbValue (xor ls rs) (fastDigits (limbValue ld * limbValue rd)) =
      signedLimbValue ls ld * signedLimbValue rs rd ∨ limbValue ld * limbValue rd ≥ 2 ^ 128 := by
  by_cases hP : limbValue ld * limbValue rd < 2 ^ 128
  · left
    unfold signedLimbValue
    rw [fastDigits_value _ hP]
    cases ls <;> cases rs <;> simp <;> push_cast <;> ring
  · right; omega

theorem run_load (state : State) (X Y : BitVec 64) (sX : SlotSafe X) (sY : SlotSafe Y)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2444))
    (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y) :
    Runs Program.image state (loadEnd state) 17 17 := by
  apply run_path loadInstructions
    [2444,2445,2446,2447,2448,2449,2450,2451,2452,2453,2454,2455,2456,2457,2458,2459,2460] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [loadInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact load_ok _ _ _ _ X 0 sX (by decide) (by decide) (by simp [loadInstructions, r11, ext0', wordAddress])
    · exact load_ok _ _ _ _ Y 0 sY (by decide) (by decide) (by
        simp [loadInstructions, execInstrBr, reg_pc, reg_set, r12, ext0', wordAddress])
    · rfl
    · exact load_ok _ _ _ _ X 16 sX (by decide) (by decide) (by
        simp [loadInstructions, execInstrBr, reg_pc, reg_set, r11, ext16', wordAddress])
    · exact load_ok _ _ _ _ X 24 sX (by decide) (by decide) (by
        simp [loadInstructions, execInstrBr, reg_pc, reg_set, r11, ext24f', wordAddress])
    all_goals try rfl
    · exact load_ok _ _ _ _ Y 16 sY (by decide) (by decide) (by
        simp [loadInstructions, execInstrBr, reg_pc, reg_set, r12, ext16', wordAddress])
    · exact load_ok _ _ _ _ Y 24 sY (by decide) (by decide) (by
        simp [loadInstructions, execInstrBr, reg_pc, reg_set, r12, ext24f', wordAddress])
  · intro i; fin_cases i <;> rfl

/-! ### The whole call -/

/-- What a `mul64` call guarantees about its final state. -/
abbrev MulOut (state finish : State) (D : BitVec 64) (ls rs : Bool) (ld rd : List Nat) : Prop :=
  (∃ outSign outDigits, Stores finish D outSign outDigits ∧
    signedLimbValue outSign outDigits = signedLimbValue ls ld * signedLimbValue rs rd ∧
    outDigits.length ≤ ld.length + rd.length) ∧
  finish.pc = state.getReg .x1 &&& ~~~(1#64) ∧
  (∀ reg, ¬ MulScratch reg → finish.getReg reg = state.getReg reg) ∧
  (∀ address, (∀ offset < 4096, address ≠ wordAddress D offset) →
    finish.getMem address = state.getMem address)

theorem waD_ne {D : BitVec 64} (sD : SlotSafe D) (k j : Nat) (hk : k ≤ 4096) (hj : j ≤ 4096) (h : k ≠ j) :
    wordAddress D k ≠ D + BitVec.ofNat 64 j := wa_ne sD k j hk hj h

theorem waD_ne0 {D : BitVec 64} (sD : SlotSafe D) (k : Nat) (hk : k ≤ 4096) (h : k ≠ 0) :
    wordAddress D k ≠ D := fun e => wa_ne sD k 0 hk (by omega) h (by rw [D_wa]; exact e)

set_option maxHeartbeats 8000000 in
/-- The call from word 1626. Operands that are not both one word continue at 2484
(`cont`), with both lengths loaded. -/
theorem run_mul64_head (state : State) (D X Y : BitVec 64) (ls rs : Bool) (ld rd : List Nat)
    (sD : SlotSafe D) (sX : SlotSafe X) (sY : SlotSafe Y)
    (sepX : SlotsDisjoint X D) (sepY : SlotsDisjoint Y D)
    (fit : ld.length + rd.length ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1626))
    (r10 : state.getReg .x10 = D) (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (left : Stores state X ls ld) (right : Stores state Y rs rd) (C : Nat)
    (cont : ∀ s3 : State, s3.pc = BitVec.ofNat 64 (4096 + 4 * 2484) →
      s3.getReg .x10 = D → s3.getReg .x11 = X → s3.getReg .x12 = Y →
      s3.getReg .x13 = BitVec.ofNat 64 ld.length → s3.getReg .x14 = BitVec.ofNat 64 rd.length →
      (∀ address, s3.getMem address = state.getMem address) →
      (∀ reg, ¬ MulScratch reg → s3.getReg reg = state.getReg reg) →
      ¬ (ld.length < 3 ∧ rd.length < 3) →
      ∃ finish steps cycles, Runs Program.image s3 finish steps cycles ∧ cycles ≤ C ∧
        MulOut state finish D ls rs ld rd) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ (if ld.length ≤ 2 ∧ rd.length ≤ 2 then 55 else C + 7) ∧
      MulOut state finish D ls rs ld rd := by
  -- the jump into the block
  have run0 := run_jal0' state 1626 (3240 : BitVec 21) pc (by decide) rfl
  let s0 := execInstrBr state (.JAL .x0 (3240 : BitVec 21))
  have pc0 : s0.pc = BitVec.ofNat 64 (4096 + 4 * 2436) := by rw [jal0_pc', pc]; decide
  have reg0 : ∀ reg, s0.getReg reg = state.getReg reg := jal0_regs' state _
  have mem0 : ∀ a, s0.getMem a = state.getMem a := jal0_mem' state _
  -- the two length loads
  have f1 := entryEnd_fields s0 pc0
  have run1 := run_entry s0 X Y sX sY pc0 (by rw [reg0, r11]) (by rw [reg0, r12])
  let s1 := entryEnd s0
  have x13 : s1.getReg .x13 = BitVec.ofNat 64 ld.length := by
    rw [f1.2.1, reg0, r11, mem0]; exact left.2.1
  have x14 : s1.getReg .x14 = BitVec.ofNat 64 rd.length := by
    rw [f1.2.2.1, reg0, r12, mem0]; exact right.2.1
  have mem1 : ∀ a, s1.getMem a = state.getMem a := fun a => by rw [f1.2.2.2.1, mem0]
  have reg1 : ∀ reg, reg ≠ .x13 → reg ≠ .x14 → s1.getReg reg = state.getReg reg :=
    fun reg a b => by rw [f1.2.2.2.2 reg a b, reg0]
  -- the size check
  have hl : ld.length < 2 ^ 64 := by omega
  have hr : rd.length < 2 ^ 64 := by omega
  have f2 := checkEnd_fields s1 ld.length rd.length hl hr f1.1 x13 x14
  have run2 := run_check s1 f1.1
  let s2 := checkEnd s1
  have mem2 : ∀ a, s2.getMem a = state.getMem a := fun a => by rw [f2.2.2.1, mem1]
  have reg2 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x13 → reg ≠ .x14 → s2.getReg reg = state.getReg reg :=
    fun reg a b c d => by rw [f2.2.2.2 reg a b, reg1 reg c d]
  have x13_2 : s2.getReg .x13 = BitVec.ofNat 64 ld.length := by rw [f2.2.2.2 _ (by decide) (by decide), x13]
  have x14_2 : s2.getReg .x14 = BitVec.ofNat 64 rd.length := by rw [f2.2.2.2 _ (by decide) (by decide), x14]
  have keep2 : ∀ reg, ¬ MulScratch reg → s2.getReg reg = state.getReg reg := by
    intro reg h; simp only [MulScratch, not_or] at h
    exact reg2 reg h.1 h.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1
  have x10_2 : s2.getReg .x10 = D := by rw [keep2 .x10 (by simp [MulScratch]), r10]
  have x11_2 : s2.getReg .x11 = X := by rw [reg2 .x11 (by decide) (by decide) (by decide) (by decide), r11]
  have x12_2 : s2.getReg .x12 = Y := by rw [reg2 .x12 (by decide) (by decide) (by decide) (by decide), r12]
  have x1_2 : s2.getReg .x1 = state.getReg .x1 := keep2 .x1 (by simp [MulScratch])
  by_cases small : ld.length < 3 ∧ rd.length < 3
  swap
  · -- general routine
    have z : s2.getReg .x3 = s2.getReg .x0 := by rw [(f2.2.1).2 small, reg_zero]
    have run3 := run_beq_taken s2 2441 .x3 .x0 172 f2.1 (by decide) rfl z
    let s3 := s2.setPC (s2.pc + signExtend13 172)
    have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 2484) := by
      show (checkEnd s1).pc + _ = _; rw [f2.1]; decide
    obtain ⟨finish, steps, cycles, run4, cyc, res⟩ :=
      cont s3 pc3 (by rw [reg_pc, x10_2]) (by rw [reg_pc, x11_2]) (by rw [reg_pc, x12_2])
        (by rw [reg_pc, x13_2]) (by rw [reg_pc, x14_2])
        (fun a => by rw [mem_pc, mem2]) (fun reg h => by rw [reg_pc, keep2 reg h]) small
    refine ⟨finish, _, _, ((run0.thenDo run1).thenDo run2).thenDo (run3.thenDo run4), ?_, res⟩
    rw [if_neg (by omega)]; omega
  · have nz : s2.getReg .x3 ≠ s2.getReg .x0 := by
      rw [reg_zero]; intro e; exact ((f2.2.1).1 e) small
    have run3 := run_beq_fall s2 2441 .x3 .x0 172 f2.1 (by decide) rfl nz
    let s3 := s2.setPC (BitVec.ofNat 64 (4096 + 4 * (2441 + 1)))
    have budget : (if ld.length ≤ 2 ∧ rd.length ≤ 2 then 55 else C + 7) = 55 := by
      rw [if_pos (by omega)]
    by_cases z1 : ld.length = 0
    · have run4 := run_beq_taken s3 2442 .x13 .x0 (BitVec.ofInt 13 (-2932)) rfl (by decide) rfl
        (by rw [reg_pc, x13_2, z1, reg_zero])
      let s4 := s3.setPC (s3.pc + signExtend13 (BitVec.ofInt 13 (-2932)))
      have pc4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 1709) := by
        show BitVec.ofNat 64 (4096 + 4 * (2441 + 1)) + _ = _; decide
      obtain ⟨run5, res, rpc, rreg, rmem⟩ := zero_result s4 D sD (by rw [reg_pc, reg_pc, x10_2]) pc4 ls rs ld rd
        (Or.inl (List.length_eq_zero_iff.mp z1))
      refine ⟨_, _, _, ((run0.thenDo run1).thenDo run2).thenDo ((run3.thenDo run4).thenDo run5),
        by omega, res, ?_, ?_, ?_⟩
      · rw [rpc, reg_pc, reg_pc, x1_2]
      · intro reg h; rw [rreg, reg_pc, reg_pc, keep2 reg h]
      · intro address o; rw [rmem address o, mem_pc, mem_pc, mem2]
    have run4 := run_beq_fall s3 2442 .x13 .x0 (BitVec.ofInt 13 (-2932)) rfl (by decide) rfl
      (by rw [reg_pc, x13_2, reg_zero]; exact ofNat_ne_zero_of _ (by omega) (by omega))
    let s4 := s3.setPC (BitVec.ofNat 64 (4096 + 4 * (2442 + 1)))
    by_cases z2 : rd.length = 0
    · have run5 := run_beq_taken s4 2443 .x14 .x0 (BitVec.ofInt 13 (-2936)) rfl (by decide) rfl
        (by rw [reg_pc, reg_pc, x14_2, z2, reg_zero])
      let s5 := s4.setPC (s4.pc + signExtend13 (BitVec.ofInt 13 (-2936)))
      have pc5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 1709) := by
        show BitVec.ofNat 64 (4096 + 4 * (2442 + 1)) + _ = _; decide
      obtain ⟨run6, res, rpc, rreg, rmem⟩ := zero_result s5 D sD (by rw [reg_pc, reg_pc, reg_pc, x10_2]) pc5
        ls rs ld rd (Or.inr (List.length_eq_zero_iff.mp z2))
      refine ⟨_, _, _, ((run0.thenDo run1).thenDo run2).thenDo (((run3.thenDo run4).thenDo run5).thenDo run6),
        by omega, res, ?_, ?_, ?_⟩
      · rw [rpc, reg_pc, reg_pc, reg_pc, x1_2]
      · intro reg h; rw [rreg, reg_pc, reg_pc, reg_pc, keep2 reg h]
      · intro address o; rw [rmem address o, mem_pc, mem_pc, mem_pc, mem2]
    have run5 := run_beq_fall s4 2443 .x14 .x0 (BitVec.ofInt 13 (-2936)) rfl (by decide) rfl
      (by rw [reg_pc, reg_pc, x14_2, reg_zero]; exact ofNat_ne_zero_of _ (by omega) (by omega))
    let s5 := s4.setPC (BitVec.ofNat 64 (4096 + 4 * (2443 + 1)))
    have mem5 : ∀ a, s5.getMem a = state.getMem a := fun a => by rw [mem_pc, mem_pc, mem_pc, mem2]
    have keep5 : ∀ reg, ¬ MulScratch reg → s5.getReg reg = state.getReg reg :=
      fun reg h => by rw [reg_pc, reg_pc, reg_pc, keep2 reg h]
    -- operands
    obtain ⟨a0, a1, ha0, ha1, ma0, ma1, va, pa⟩ := operand_words state X ls ld left (by omega) (by omega)
    obtain ⟨b0, b1, hb0, hb1, mb0, mb1, vb, pb⟩ := operand_words state Y rs rd right (by omega) (by omega)
    have f6 := loadEnd_fields s5 X Y ld.length rd.length a0 a1 b0 b1 hl hr ha0 ha1 hb0 hb1 rfl
      (by rw [reg_pc, reg_pc, reg_pc, x11_2]) (by rw [reg_pc, reg_pc, reg_pc, x12_2])
      (by rw [reg_pc, reg_pc, reg_pc, x13_2]) (by rw [reg_pc, reg_pc, reg_pc, x14_2])
      (by rw [mem5, ma0]) (fun h => by rw [mem5, ma1 h]) (by rw [mem5, mb0]) (fun h => by rw [mem5, mb1 h])
    have run6 := run_load s5 X Y sX sY rfl (by rw [reg_pc, reg_pc, reg_pc, x11_2])
      (by rw [reg_pc, reg_pc, reg_pc, x12_2])
    let s6 := loadEnd s5
    set A := limbValue ld with hA
    set B := limbValue rd with hB
    have hA64 : A < 2 ^ 64 := by rw [va]; split_ifs <;> omega
    have hB64 : B < 2 ^ 64 := by rw [vb]; split_ifs <;> omega
    have x10_6 : s6.getReg .x10 = D := by
      rw [f6.2.2.2.2.2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        keep5 .x10 (by simp [MulScratch]), r10]
    have f7 := tailEnd_fields s6 D (s5.getMem X ^^^ s5.getMem Y) A B hA64 hB64 f6.2.1
      (by rw [f6.2.2.1, ← va]) (by rw [f6.2.2.2.1, ← vb]) x10_6
    have run7 := run_tail s6 D sD f6.1 x10_6
    let s7 := tailEnd s6
    have hP : A * B < 2 ^ 128 := by
      calc A * B < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hA64 hB64
        _ = 2 ^ 128 := by norm_num
    have mem7 : ∀ address, s7.getMem address =
        if address = D + 8#64 then BitVec.ofNat 64 (fastLength (A * B))
        else if address = D + 40#64 then BitVec.ofNat 64 (A * B / 2 ^ 64 / 2 ^ 32)
        else if address = D + 32#64 then BitVec.ofNat 64 (A * B / 2 ^ 64 % 2 ^ 32)
        else if address = D + 24#64 then BitVec.ofNat 64 (A * B % 2 ^ 64 / 2 ^ 32)
        else if address = D + 16#64 then BitVec.ofNat 64 (A * B % 2 ^ 64 % 2 ^ 32)
        else if address = D then state.getMem X ^^^ state.getMem Y else state.getMem address := by
      intro address; rw [f7.2.1, f6.2.2.2.2.1, mem5, mem5, mem5]
    have lenLe : fastLength (A * B) ≤ ld.length + rd.length := by
      apply fast_length_le A B _ _ (by omega) (by omega) (by omega) (by omega)
      · rw [va]; rcases (show ld.length = 1 ∨ ld.length = 2 by omega) with e | e <;> simp only [e] <;> norm_num <;> omega
      · rw [vb]; rcases (show rd.length = 1 ∨ rd.length = 2 by omega) with e | e <;> simp only [e] <;> norm_num <;> omega
    have value : signedLimbValue (xor ls rs) (fastDigits (A * B)) = signedLimbValue ls ld * signedLimbValue rs rd := by
      rcases fast_signed ls rs ld rd with h | h
      · exact h
      · exact absurd h (by rw [← hA, ← hB]; omega)
    refine ⟨s7, _, _, ((run0.thenDo run1).thenDo run2).thenDo ((((run3.thenDo run4).thenDo run5).thenDo run6).thenDo run7),
      by omega, ⟨xor ls rs, fastDigits (A * B), ?_, value, by rw [fastDigits_length]; exact lenLe⟩, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, fastDigits_valid _ hP, fun h => absurd h (fastDigits_ne _),
        fun _ => fastDigits_last _ hP (Nat.mul_pos pa pb), ?_⟩
      · rw [mem7, if_neg (show D ≠ D + 8#64 from (waD_ne0 sD 8 (by omega) (by omega)).symm),
          if_neg (show D ≠ D + 40#64 from (waD_ne0 sD 40 (by omega) (by omega)).symm),
          if_neg (show D ≠ D + 32#64 from (waD_ne0 sD 32 (by omega) (by omega)).symm),
          if_neg (show D ≠ D + 24#64 from (waD_ne0 sD 24 (by omega) (by omega)).symm),
          if_neg (show D ≠ D + 16#64 from (waD_ne0 sD 16 (by omega) (by omega)).symm), if_pos rfl, left.1, right.1,
          sign_xor]
      · rw [mem7, if_pos (show (D + 8 : BitVec 64) = D + 8#64 from rfl), fastDigits_length]
      · rw [fastDigits_length]; unfold fastLength Program.limbCapacity; split_ifs <;> omega
      · intro ⟨i, hi⟩
        rw [fastDigits_length] at hi
        have h4 : i < 4 := by unfold fastLength at hi; split_ifs at hi <;> omega
        rw [fastDigits_get _ hP i (by rw [fastDigits_length]; exact hi)]
        show s7.getMem (D + BitVec.ofNat 64 (16 + 8 * i)) = _
        interval_cases i
        · show s7.getMem (D + 16#64) = _
          rw [mem7, if_neg (show D + 16#64 ≠ D + 8#64 from waD_ne sD 16 8 (by omega) (by omega) (by omega)),
            if_neg (show D + 16#64 ≠ D + 40#64 from waD_ne sD 16 40 (by omega) (by omega) (by omega)),
            if_neg (show D + 16#64 ≠ D + 32#64 from waD_ne sD 16 32 (by omega) (by omega) (by omega)),
            if_neg (show D + 16#64 ≠ D + 24#64 from waD_ne sD 16 24 (by omega) (by omega) (by omega)), if_pos rfl]
          congr 1 <;> omega
        · show s7.getMem (D + 24#64) = _
          rw [mem7, if_neg (show D + 24#64 ≠ D + 8#64 from waD_ne sD 24 8 (by omega) (by omega) (by omega)),
            if_neg (show D + 24#64 ≠ D + 40#64 from waD_ne sD 24 40 (by omega) (by omega) (by omega)),
            if_neg (show D + 24#64 ≠ D + 32#64 from waD_ne sD 24 32 (by omega) (by omega) (by omega)), if_pos rfl]
          congr 1 <;> omega
        · show s7.getMem (D + 32#64) = _
          rw [mem7, if_neg (show D + 32#64 ≠ D + 8#64 from waD_ne sD 32 8 (by omega) (by omega) (by omega)),
            if_neg (show D + 32#64 ≠ D + 40#64 from waD_ne sD 32 40 (by omega) (by omega) (by omega)), if_pos rfl]
        · show s7.getMem (D + 40#64) = _
          rw [mem7, if_neg (show D + 40#64 ≠ D + 8#64 from waD_ne sD 40 8 (by omega) (by omega) (by omega)),
            if_pos rfl]
          congr 1 <;> omega
    · rw [f7.1, f6.2.2.2.2.2 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        keep5 .x1 (by simp [MulScratch])]
    · intro reg h
      have h' := h
      simp only [MulScratch, not_or] at h'
      rw [f7.2.2 reg h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.2.2.2.2,
        f6.2.2.2.2.2 reg h'.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1 h'.2.2.2.2.2.1 h'.2.2.2.2.2.2.1, keep5 reg h]
    · intro address o
      rw [mem7, if_neg (show address ≠ D + 8#64 from o 8 (by omega)),
        if_neg (show address ≠ D + 40#64 from o 40 (by omega)),
        if_neg (show address ≠ D + 32#64 from o 32 (by omega)),
        if_neg (show address ≠ D + 24#64 from o 24 (by omega)),
        if_neg (show address ≠ D + 16#64 from o 16 (by omega)),
        if_neg (show address ≠ D by rw [← D_wa D]; exact o 0 (by omega))]

end HermiteSVP.RiscvCandidate.MulWide
