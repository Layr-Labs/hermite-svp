import RiscvCandidate.ExactDivWork

/-!
One-word fast path of the prepared exact division (image words 3529..3556).

When the quotient window has at most two limbs (`8·Q ≤ 16`, tested at 3316), the quotient
fits one 64-bit word. The block builds the low 64 bits of the numerator shifted right by
`32·a + t` bits from three masked numerator limbs, multiplies by the cached inverse of the
odd shifted divisor modulo `2^64` (cache word 4056), and stores the two quotient limbs and the
length directly.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def qfAInstructions : List Instr :=
  [.LD .x8 .x6 0, .LD .x14 .x6 8, .SUB .x13 .x7 .x6, .SLTIU .x9 .x13 9,
   .ADDI .x9 .x9 (BitVec.ofInt 12 (-1)), .AND .x14 .x14 .x9, .SLLI .x14 .x14 32, .ADD .x8 .x8 .x14,
   .SRL .x8 .x8 .x4, .LD .x14 .x6 16, .SLTIU .x9 .x13 17, .ADDI .x9 .x9 (BitVec.ofInt 12 (-1)),
   .AND .x14 .x14 .x9, .SLLI .x14 .x14 1, .XORI .x13 .x4 63, .SLL .x14 .x14 .x13, .ADD .x8 .x8 .x14]
def qfAEnd (state : State) : State := qfAInstructions.foldl execInstrBr state

def qfBInstructions : List Instr :=
  [.LUI .x13 538, .LD .x13 .x13 (BitVec.ofInt 12 (-40)), .MUL .x8 .x8 .x13, .AND .x13 .x8 .x3,
   .SD .x10 .x13 16, .SRLI .x14 .x8 32, .SD .x10 .x14 24, .SLTU .x14 .x0 .x14, .ADDI .x14 .x14 1,
   .SD .x10 .x14 8, .JALR .x0 .x1 0]
def qfBEnd (state : State) : State := qfBInstructions.foldl execInstrBr state

/-- Mask built by `SLTIU m, d, b; ADDI m, m, -1`: all ones when `d ≥ b`, zero otherwise. -/
def qfMask (d : BitVec 64) (b : BitVec 12) : BitVec 64 :=
  (if BitVec.ult d (signExtend12 b) then 1 else 0) + signExtend12 (BitVec.ofInt 12 (-1))

/-- The word left in `x8` by the first segment. -/
def qfWord (s : State) : BitVec 64 :=
  ((s.getMem (s.getReg .x6 + signExtend12 0) +
      ((s.getMem (s.getReg .x6 + signExtend12 8) &&& qfMask (s.getReg .x7 - s.getReg .x6) 9) <<<
        (32 : BitVec 6).toNat)) >>> ((s.getReg .x4).toNat % 64)) +
    (((s.getMem (s.getReg .x6 + signExtend12 16) &&& qfMask (s.getReg .x7 - s.getReg .x6) 17) <<<
        (1 : BitVec 6).toNat) <<< ((s.getReg .x4 ^^^ signExtend12 63).toNat % 64))

theorem qfAEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3529)) :
    (qfAEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 3546) ∧
    (qfAEnd state).getReg .x8 = qfWord state ∧
    (∀ address, (qfAEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x14 →
      (qfAEnd state).getReg reg = state.getReg reg) := by
  simp only [qfAEnd, qfAInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc]
  refine ⟨?_, ?_, fun _ => by first | rfl | trivial, ?_⟩
  · rfl
  · rfl
  · intro reg h8 h9 h13 h14; cases reg <;> simp_all [reg_zero]

theorem run_qfA (state : State) (num i : Nat) (hn : num < 288) (hi : 16 + 8 * i + 24 ≤ 4096)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3529))
    (r6 : state.getReg .x6 = wordAddress (workSlot num) (16 + 8 * i)) :
    Runs Program.image state (qfAEnd state) 17 17 := by
  apply run_path qfAInstructions
    [3529,3530,3531,3532,3533,3534,3535,3536,3537,3538,3539,3540,3541,3542,3543,3544,3545] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [qfAInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro k; fin_cases k
    · refine load_valid _ _ _ _ num (16 + 8 * i) hn (by omega) (by omega) ?_
      simp [qfAInstructions, r6, ext0']
    · refine load_valid _ _ _ _ num (16 + 8 * i + 8) hn (by omega) (by omega) ?_
      simp [qfAInstructions, execInstrBr, reg_pc, reg_set, r6, ext8', wordAddress_add]
    all_goals try rfl
    · refine load_valid _ _ _ _ num (16 + 8 * i + 16) hn (by omega) (by omega) ?_
      simp [qfAInstructions, execInstrBr, reg_pc, reg_set, r6, ext16', wordAddress_add]
  · intro i; fin_cases i <;> rfl

/-- The product left in `x8` by the multiplication of the second segment. -/
def qfProd (s : State) : BitVec 64 :=
  s.getReg .x8 * s.getMem (BitVec.signExtend 64 (BitVec.zeroExtend 32 (538 : BitVec 20) <<< 12) +
    signExtend12 (BitVec.ofInt 12 (-40)))

theorem qfBEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3546)) :
    (qfBEnd state).pc = state.getReg .x1 &&& ~~~(1#64) ∧
    (∀ address, (qfBEnd state).getMem address =
      if address = state.getReg .x10 + signExtend12 8 then
        (if BitVec.ult 0#64 (qfProd state >>> (32 : BitVec 6).toNat) then 1#64 else 0#64) + signExtend12 1
      else if address = state.getReg .x10 + signExtend12 24 then qfProd state >>> (32 : BitVec 6).toNat
      else if address = state.getReg .x10 + signExtend12 16 then qfProd state &&& state.getReg .x3
      else state.getMem address) ∧
    (∀ reg, reg ≠ .x8 → reg ≠ .x13 → reg ≠ .x14 → (qfBEnd state).getReg reg = state.getReg reg) := by
  simp only [qfBEnd, qfBInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, pc_setReg,
    reduceCtorEq, ↓reduceIte, pc, reg_zero]
  refine ⟨?_, fun _ => ?_, ?_⟩
  · rw [ext0, BitVec.add_zero]
  · rfl
  · intro reg h8 h13 h14; cases reg <;> simp_all [reg_zero]

theorem qfInvAddr : BitVec.signExtend 64 (BitVec.zeroExtend 32 (538 : BitVec 20) <<< 12) +
    signExtend12 (BitVec.ofInt 12 (-40)) = cAddr 4056 := by decide

theorem run_qfB (state : State) (dest : Nat) (hd : dest < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3546)) (r10 : state.getReg .x10 = workSlot dest) :
    Runs Program.image state (qfBEnd state) 11 14 := by
  have h := run_pathPriced qfBInstructions
    [3546,3547,3548,3549,3550,3551,3552,3553,3554,3555,3556] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [qfBInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.setMem,
        pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · rfl
      · refine load_valid _ _ _ _ 281 4056 (by decide) (by decide) (by decide) ?_
        simp only [qfBInstructions, List.take, List.foldl, execInstrBr, reg_pc, reg_set,
          List.getElem_cons_succ, List.getElem_cons_zero, reduceCtorEq, ↓reduceIte]
        exact qfInvAddr
      · rfl
      · rfl
      · refine store_valid _ _ _ _ dest 16 hd (by decide) (by decide) ?_
        simp [qfBInstructions, execInstrBr, reg_pc, reg_set, r10, ext16', wordAddress]
      · rfl
      · refine store_valid _ _ _ _ dest 24 hd (by decide) (by decide) ?_
        simp only [qfBInstructions, List.take, List.foldl, execInstrBr, reg_pc, reg_set, reg_setMem,
          List.getElem_cons_succ, List.getElem_cons_zero, reduceCtorEq, ↓reduceIte, r10]
        rfl
      · rfl
      · rfl
      · refine store_valid _ _ _ _ dest 8 hd (by decide) (by decide) ?_
        simp only [qfBInstructions, List.take, List.foldl, execInstrBr, reg_pc, reg_set, reg_setMem,
          List.getElem_cons_succ, List.getElem_cons_zero, reduceCtorEq, ↓reduceIte, r10]
        rfl
      · rfl)
  exact h

/-! ### Arithmetic of the block -/

theorem qfMask_value (d b g : Nat) (M : BitVec 64) (B12 : BitVec 12) (hd : d < 2 ^ 32) (hb : b < 2 ^ 11)
    (hB : signExtend12 B12 = BitVec.ofNat 64 b)
    (inside : b ≤ d → M = BitVec.ofNat 64 g) (outside : d < b → g = 0) :
    M &&& qfMask (BitVec.ofNat 64 d) B12 = BitVec.ofNat 64 g := by
  unfold qfMask
  have ult : BitVec.ult (BitVec.ofNat 64 d) (signExtend12 B12) = decide (d < b) := by
    rw [hB]; simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [ult, show signExtend12 (BitVec.ofInt 12 (-1)) = 0#64 - 1#64 by decide]
  by_cases h : d < b
  · simp only [h, decide_true, if_true]
    have e : (1 : BitVec 64) + (0#64 - 1#64) = 0#64 := by decide
    rw [outside h, e, BitVec.and_zero]
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    rw [inside (by omega)]
    have e : (0 : BitVec 64) + (0#64 - 1#64) = BitVec.allOnes 64 := by decide
    rw [e, BitVec.and_allOnes]

theorem xor63 (t : Nat) (ht : t < 32) :
    (BitVec.ofNat 64 t ^^^ signExtend12 (63 : BitVec 12)).toNat % 64 = 63 - t := by
  rw [show signExtend12 (63 : BitVec 12) = BitVec.ofNat 64 63 by decide, BitVec.toNat_xor,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  interval_cases t <;> rfl

theorem qfWord_value (f0 g1 g2 t : Nat) (L0 L1 L2 : BitVec 64)
    (h0 : f0 < 2 ^ 32) (h1 : g1 < 2 ^ 32) (h2 : g2 < 2 ^ 32) (ht : t < 32)
    (e0 : L0 = BitVec.ofNat 64 f0) (e1 : L1 = BitVec.ofNat 64 g1) (e2 : L2 = BitVec.ofNat 64 g2) :
    ((L0 + (L1 <<< (32 : BitVec 6).toNat)) >>> ((BitVec.ofNat 64 t).toNat % 64)) +
      ((L2 <<< (1 : BitVec 6).toNat) <<< ((BitVec.ofNat 64 t ^^^ signExtend12 (63 : BitVec 12)).toNat % 64)) =
    BitVec.ofNat 64 ((f0 + g1 * 2 ^ 32 + g2 * 2 ^ 64) / 2 ^ t % 2 ^ 64) := by
  subst e0 e1 e2
  rw [xor63 t ht]
  apply BitVec.eq_of_toNat_eq
  have h32 : (32 : BitVec 6).toNat = 32 := rfl
  have h1' : (1 : BitVec 6).toNat = 1 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h32, h1']
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (a := t) (by omega), Nat.mod_eq_of_lt (a := t) (by omega),
    Nat.mod_eq_of_lt (a := f0) (by omega), Nat.mod_eq_of_lt (a := g1) (by omega),
    Nat.mod_eq_of_lt (a := g2) (by omega), Nat.mod_eq_of_lt (a := g1 * 2 ^ 32) (by omega),
    Nat.mod_eq_of_lt (a := f0 + g1 * 2 ^ 32) (by omega), Nat.mod_eq_of_lt (a := g2 * 2 ^ 1) (by omega)]
  have split : 2 ^ 64 = 2 ^ t * 2 ^ (64 - t) := by rw [← pow_add]; congr 1; omega
  have shift : g2 * 2 ^ 1 * 2 ^ (63 - t) = g2 * 2 ^ (64 - t) := by
    rw [mul_assoc, ← pow_add]; congr 2; omega
  rw [shift, show f0 + g1 * 2 ^ 32 + g2 * 2 ^ 64 = f0 + g1 * 2 ^ 32 + g2 * 2 ^ (64 - t) * 2 ^ t by
      rw [split]; ring,
    Nat.add_mul_div_right _ _ (by positivity), Nat.add_mod_mod, Nat.mod_mod]

/-- The stored quotient: `P = W · inv mod 2^64` is the quotient when it is below `2^64`. -/
theorem qf_quotient (W inv q d : Nat) (hinv : d * inv % 2 ^ 64 = 1) (hW : W % 2 ^ 64 = q * d % 2 ^ 64)
    (hq : q < 2 ^ 64) : W * inv % 2 ^ 64 = q := by
  rw [Nat.mul_mod, hW, ← Nat.mul_mod, mul_assoc, Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod,
    Nat.mod_eq_of_lt hq]

/-- The three masked limbs starting at limb `a`, shifted right by `t`, give the low word of the
numerator shifted right by `32·a + t` bits. -/
theorem qf_window (digits : List Nat) (valid : ValidLimbs digits) (a t : Nat) (ht : t < 32) :
    (fz (fun k => digits.getD k 0) digits.length a + fz (fun k => digits.getD k 0) digits.length (a + 1) * 2 ^ 32 +
      fz (fun k => digits.getD k 0) digits.length (a + 2) * 2 ^ 64) / 2 ^ t % 2 ^ 64 =
    limbValue digits / 2 ^ (32 * a + t) % 2 ^ 64 := by
  set V := limbValue digits
  have fzEq : ∀ k, fz (fun k => digits.getD k 0) digits.length k = V / B ^ k % B := by
    intro k
    unfold fz
    rw [limbValue_digit digits valid k]
    split
    · rfl
    · rw [List.getD_eq_default _ _ (by omega)]
  rw [fzEq, fzEq, fzEq]
  set X := V / B ^ a
  have h1 : V / B ^ (a + 1) = X / B := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
  have h2 : V / B ^ (a + 2) = X / B / B := by
    rw [show a + 2 = a + 1 + 1 by rfl, pow_succ, ← Nat.div_div_eq_div_mul, h1]
  rw [h1, h2]
  have low : X % B + X / B % B * 2 ^ 32 + X / B / B % B * 2 ^ 64 = X % (2 ^ t * 2 ^ (96 - t)) := by
    rw [← pow_add, show t + (96 - t) = 96 by omega,
      show (2 : Nat) ^ 96 = B * B * B by rw [B_val]; norm_num,
      Nat.mod_mul, Nat.mod_mul, Nat.div_div_eq_div_mul X B B, B_val]
    ring
  rw [low, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : 64 ≤ 96 - t)), Nat.div_div_eq_div_mul]
  congr 2
  rw [pow_add, B_val, ← pow_mul]

theorem ext24q : signExtend12 (24 : BitVec 12) = 24#64 := by decide
theorem ext1q : signExtend12 (1 : BitVec 12) = 1#64 := by decide

/-- The fast tail from the window test at 3317 to the return: branch, word, product and stores. -/
theorem run_preFast (s : State) (dest num N a t q d : Nat) (negative : Bool) (f : ℕ → ℕ)
    (hd : dest < 280) (hn : num < 280) (dn : dest ≠ num) (haN : a < N) (hN : N ≤ 256) (ht : t < 32)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 3317)) (r8 : s.getReg .x8 = 1#64)
    (r3 : s.getReg .x3 = mask32) (r4 : s.getReg .x4 = BitVec.ofNat 64 t)
    (r6 : s.getReg .x6 = wordAddress (workSlot num) (16 + 8 * a))
    (r7 : s.getReg .x7 = wordAddress (workSlot num) (16 + 8 * N))
    (r10 : s.getReg .x10 = workSlot dest)
    (memory : ∀ k < N, s.getMem (wordAddress (workSlot num) (16 + 8 * k)) = BitVec.ofNat 64 (f k))
    (digitsLt : ∀ k < N, f k < 2 ^ 32)
    (sign : s.getMem (workSlot dest) = if negative then 1 else 0)
    (hinv : d * (s.getMem (cAddr 4056)).toNat % 2 ^ 64 = 1)
    (hW : (fz f N a + fz f N (a + 1) * 2 ^ 32 + fz f N (a + 2) * 2 ^ 64) / 2 ^ t % 2 ^ 64 = q * d % 2 ^ 64)
    (hq0 : 0 < q) (hq : q < 2 ^ 64) :
    ∃ finish, Runs Program.image s finish 29 32 ∧
      ∃ digits, Stores finish (workSlot dest) negative digits ∧ limbValue digits = q ∧
        finish.pc = s.getReg .x1 &&& ~~~(1#64) ∧ Keep s finish ∧ MemFrame s finish [dest, 280] := by
  -- branch to the fast block
  have run1 := run_bne_taken s 3317 .x8 .x0 (BitVec.ofInt 13 848) pc (by decide) rfl
    (by rw [r8, reg_zero]; decide)
  let s1 := s.setPC (s.pc + signExtend13 (BitVec.ofInt 13 848))
  have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 3529) := by
    show s.pc + signExtend13 (BitVec.ofInt 13 848) = _; rw [pc]; decide
  have regs1 : ∀ reg, s1.getReg reg = s.getReg reg := fun reg => reg_pc _ _ _
  have mem1 : ∀ address, s1.getMem address = s.getMem address := fun address => mem_pc _ _ _
  -- the shifted word
  have run2 := run_qfA s1 num a (by omega) (by omega) pc1 (by rw [regs1, r6])
  obtain ⟨pc2, x8_2, mem2, regs2⟩ := qfAEnd_fields s1 pc1
  let s2 := qfAEnd s1
  set W := (fz f N a + fz f N (a + 1) * 2 ^ 32 + fz f N (a + 2) * 2 ^ 64) / 2 ^ t % 2 ^ 64 with hWdef
  have fzlt : ∀ k, fz f N k < 2 ^ 32 := by
    intro k; unfold fz; split
    · exact digitsLt k ‹_›
    · positivity
  have wordEq : qfWord s1 = BitVec.ofNat 64 W := by
    have diff : s1.getReg .x7 - s1.getReg .x6 = BitVec.ofNat 64 (8 * (N - a)) := by
      rw [regs1, regs1, r6, r7]; unfold wordAddress; bv_omega
    have a0 : s1.getReg .x6 + signExtend12 0 = wordAddress (workSlot num) (16 + 8 * a) := by
      rw [regs1, r6, ext0, BitVec.add_zero]
    have a1 : s1.getReg .x6 + signExtend12 8 = wordAddress (workSlot num) (16 + 8 * (a + 1)) := by
      rw [regs1, r6, ext8, wordAddress_add]; congr 1
    have a2 : s1.getReg .x6 + signExtend12 16 = wordAddress (workSlot num) (16 + 8 * (a + 2)) := by
      rw [regs1, r6, ext16, wordAddress_add]; congr 1
    unfold qfWord
    rw [diff, a0, a1, a2, regs1 .x4, r4]
    refine qfWord_value (fz f N a) (fz f N (a + 1)) (fz f N (a + 2)) t _ _ _ (fzlt _) (fzlt _) (fzlt _) ht
      ?_ ?_ ?_
    · rw [mem1, memory a haN]; unfold fz; rw [if_pos haN]
    · refine qfMask_value (8 * (N - a)) 9 _ _ 9 (by omega) (by norm_num) (by decide) ?_ ?_
      · intro h; rw [mem1, memory (a + 1) (by omega)]; unfold fz; rw [if_pos (by omega)]
      · intro h; unfold fz; rw [if_neg (by omega)]
    · refine qfMask_value (8 * (N - a)) 17 _ _ 17 (by omega) (by norm_num) (by decide) ?_ ?_
      · intro h; rw [mem1, memory (a + 2) (by omega)]; unfold fz; rw [if_pos (by omega)]
      · intro h; unfold fz; rw [if_neg (by omega)]
  -- product, stores and return
  have x10_2 : s2.getReg .x10 = workSlot dest := by
    rw [regs2 .x10 (by decide) (by decide) (by decide) (by decide), regs1, r10]
  have run3 := run_qfB s2 dest (by omega) pc2 x10_2
  obtain ⟨pc3, mem3, regs3⟩ := qfBEnd_fields s2 pc2
  let s3 := qfBEnd s2
  have hWq : W * (s.getMem (cAddr 4056)).toNat % 2 ^ 64 = q :=
    qf_quotient W _ q d hinv (by rw [Nat.mod_eq_of_lt (show W < 2 ^ 64 from Nat.mod_lt _ (by positivity))]; exact hW) hq
  have prod : qfProd s2 = BitVec.ofNat 64 q := by
    unfold qfProd
    rw [x8_2, wordEq, qfInvAddr, mem2, mem1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := W) (by omega),
      Nat.mod_eq_of_lt hq, hWq]
  have x3_2 : s2.getReg .x3 = mask32 := by
    rw [regs2 .x3 (by decide) (by decide) (by decide) (by decide), regs1, r3]
  set lo := q % 2 ^ 32
  set hi := q / 2 ^ 32
  have hhi : hi < 2 ^ 32 := by omega
  have loEq : qfProd s2 &&& s2.getReg .x3 = BitVec.ofNat 64 lo := by
    rw [prod, x3_2]; unfold mask32; rw [and_mask32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]
  have hiEq : qfProd s2 >>> (32 : BitVec 6).toNat = BitVec.ofNat 64 hi := by
    rw [prod]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
    rfl
  set len := if hi = 0 then 1 else 2 with hlen
  have lenEq : (if BitVec.ult 0#64 (qfProd s2 >>> (32 : BitVec 6).toNat) then 1#64 else 0#64) + signExtend12 1 =
      BitVec.ofNat 64 len := by
    rw [hiEq, ext1q]
    by_cases h : hi = 0
    · rw [hlen, if_pos h, h]; decide
    · have : BitVec.ult 0#64 (BitVec.ofNat 64 hi) = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
      rw [this, hlen, if_neg h]; decide
  have memFinal : ∀ address, s3.getMem address =
      if address = wordAddress (workSlot dest) 8 then BitVec.ofNat 64 len
      else if address = wordAddress (workSlot dest) 24 then BitVec.ofNat 64 hi
      else if address = wordAddress (workSlot dest) 16 then BitVec.ofNat 64 lo
      else s.getMem address := by
    intro address
    rw [mem3, x10_2, ext8, ext24q, ext16, lenEq, hiEq, loEq, mem2, mem1]
    rfl
  -- the stored quotient
  set out : ℕ → ℕ := fun x => q / B ^ x % B with hout
  have outLt : ∀ x, out x < B := fun x => Nat.mod_lt _ (by decide)
  have out0 : out 0 = lo := by show q / B ^ 0 % B = q % 2 ^ 32; rw [pow_zero, Nat.div_one]; rfl
  have out1 : out 1 = hi := by
    simp only [hout, pow_one, B_val]; exact Nat.mod_eq_of_lt (by omega)
  have lenPos : 0 < len := by rw [hlen]; split <;> omega
  have lenLe : len ≤ 2 := by rw [hlen]; split <;> omega
  have dlen : (digitList out 0 len).length = len := digitList_length _ _ _
  have ne8 : ∀ off, off < 4096 → off ≠ 8 → wordAddress (workSlot dest) off ≠ wordAddress (workSlot dest) 8 :=
    fun off h1 h2 => wordAddress_ne dest off 8 (by omega) (by omega) (by decide) h2
  have ne24 : ∀ off, off < 4096 → off ≠ 24 → wordAddress (workSlot dest) off ≠ wordAddress (workSlot dest) 24 :=
    fun off h1 h2 => wordAddress_ne dest off 24 (by omega) (by omega) (by decide) h2
  have ne16 : ∀ off, off < 4096 → off ≠ 16 → wordAddress (workSlot dest) off ≠ wordAddress (workSlot dest) 16 :=
    fun off h1 h2 => wordAddress_ne dest off 16 (by omega) (by omega) (by decide) h2
  have stored : Stores s3 (workSlot dest) negative (digitList out 0 len) := by
    refine ⟨?_, ?_, ?_, digitList_valid out outLt 0 len, ?_, ?_, ?_⟩
    · have e8 := ne8 0 (by decide) (by decide)
      have e24 := ne24 0 (by decide) (by decide)
      have e16 := ne16 0 (by decide) (by decide)
      rw [wordAddress_zero] at e8 e24 e16
      rw [memFinal, if_neg e8, if_neg e24, if_neg e16]; exact sign
    · rw [dlen]; show s3.getMem (wordAddress (workSlot dest) 8) = _; rw [memFinal, if_pos rfl]
    · rw [dlen]; show len ≤ 256; omega
    · intro h; have := dlen; rw [h] at this; simp at this; omega
    · intro _
      rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by rw [dlen]; omega), Option.getD_some, digitList_getElem, dlen, zero_add]
      by_cases h : hi = 0
      · have : len = 1 := by rw [hlen, if_pos h]
        rw [this, show 1 - 1 = 0 from rfl, out0]; omega
      · have : len = 2 := by rw [hlen, if_neg h]
        rw [this, show 2 - 1 = 1 from rfl, out1]; exact h
    · intro i
      have hi' : i.val < len := lt_of_lt_of_eq i.isLt dlen
      show s3.getMem (wordAddress (workSlot dest) (16 + 8 * i.val)) = BitVec.ofNat 64 (digitList out 0 len)[i.val]
      rw [digitList_getElem, zero_add, memFinal, if_neg (ne8 _ (by omega) (by omega))]
      by_cases h0 : i.val = 0
      · rw [h0, if_neg (ne24 _ (by omega) (by omega)), if_pos rfl, out0]
      · have h1 : i.val = 1 := by omega
        rw [h1, if_pos rfl, out1]
  have value : limbValue (digitList out 0 len) = q := by
    rw [digitList_value, winVal_zero_start,
      arrVal_congr out (fun i => q / B ^ i % B) len (fun j _ => rfl), arrVal_digits]
    apply Nat.mod_eq_of_lt
    by_cases h : hi = 0
    · have : len = 1 := by rw [hlen, if_pos h]
      rw [this, pow_one, B_val]; omega
    · have : len = 2 := by rw [hlen, if_neg h]
      rw [this, B_val]; omega
  refine ⟨s3, run1.thenDo (run2.thenDo run3), digitList out 0 len, stored, value, ?_, ?_, ?_⟩
  · rw [pc3, regs2 .x1 (by decide) (by decide) (by decide) (by decide), regs1]
  · refine keep_scratch (fun reg h => ?_)
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := notScratch h
    rw [regs3 reg h8 h13 h14, regs2 reg h8 h9 h13 h14, regs1]
  · intro address outside
    have h8 := outside dest (by simp) 8 (by decide)
    have h24 := outside dest (by simp) 24 (by decide)
    have h16 := outside dest (by simp) 16 (by decide)
    rw [memFinal, if_neg h8, if_neg h24, if_neg h16]

end HermiteSVP.RiscvCandidate.ExactDiv
