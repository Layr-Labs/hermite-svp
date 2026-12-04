import RiscvCandidate.AxpyCode2
import RiscvCandidate.PivotFoldMath
import RiscvCandidate.NQCode

/-!
Machine segments of the fused pivot update at image indices 4357..4436 (entered by the jump at
214 once the nearest quotient `q = ±m` is known): the setup, the signed-carry loop over the
divisor's low limbs (two copies, one per sign direction), the final masked limb, and the
length/sign epilogue.
-/
namespace HermiteSVP.RiscvCandidate.PivotFold

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDiv Axpy
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ### Setup -/

def setupAInstructions : List Instr :=
  [.SLLI .x10 .x19 3, .ADD .x10 .x10 .x20, .SLLI .x10 .x10 12, .LUI .x13 320, .ADD .x10 .x10 .x13]
def setupAEnd (state : State) : State := setupAInstructions.foldl execInstrBr state

def setupBInstructions : List Instr :=
  [.LD .x13 .x10 8, .SLTU .x13 .x13 .x4, .ADDI .x13 .x13 (BitVec.ofInt 12 (-1)),
   .ADDI .x6 .x10 16, .ADDI .x15 .x11 16, .SLLI .x3 .x4 3, .ADD .x3 .x3 .x6,
   .ADDI .x3 .x3 (BitVec.ofInt 12 (-8)), .ADDI .x14 .x0 0, .ADDI .x5 .x10 16,
   .ANDI .x7 .x7 1, .XORI .x7 .x7 1]
def setupBEnd (state : State) : State := setupBInstructions.foldl execInstrBr state

theorem lenMask (la L : Nat) (ha : la < 2 ^ 20) (hL : L < 2 ^ 20) :
    (if BitVec.ult (BitVec.ofNat 64 la) (BitVec.ofNat 64 L) then (1 : BitVec 64) else 0) +
      signExtend12 (BitVec.ofInt 12 (-1)) = if la < L then 0#64 else BitVec.allOnes 64 := by
  have e : BitVec.ult (BitVec.ofNat 64 la) (BitVec.ofNat 64 L) = decide (la < L) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show la < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show L < 2 ^ 64 by omega)]
  rw [e]
  by_cases h : la < L
  · simp [h]; decide
  · simp [h]; decide

theorem endAddr (T L : Nat) (hL : 1 ≤ L) (hL9 : L ≤ 400) :
    (BitVec.ofNat 64 L <<< (3 : BitVec 6).toNat) + tAddr T 0 + signExtend12 (BitVec.ofInt 12 (-8)) =
      tAddr T (L - 1) := by
  unfold tAddr wordAddress
  have e8 : signExtend12 (BitVec.ofInt 12 (-8)) = BitVec.ofInt 64 (-8) := by decide
  rw [e8, show (3 : BitVec 6).toNat = 3 from rfl, ExactDiv.shl_ofNat L 3 (by norm_num; omega),
    show 16 + 8 * (L - 1) = 8 + L * 2 ^ 3 by rw [pow_succ, pow_succ, pow_one]; omega,
    show 16 + 8 * 0 = 16 from rfl,
    show BitVec.ofNat 64 (8 + L * 2 ^ 3) = BitVec.ofNat 64 8 + BitVec.ofNat 64 (L * 2 ^ 3) from
      (BitVec.ofNat_add_ofNat ..).symm,
    show BitVec.ofNat 64 16 = BitVec.ofNat 64 8 + BitVec.ofNat 64 8 from rfl]
  have : BitVec.ofInt 64 (-8) = -(8#64) := by decide
  rw [this]
  ring

theorem parityWord (P : Nat) (hP : P < 2 ^ 64) :
    (BitVec.ofNat 64 P &&& signExtend12 1) ^^^ signExtend12 1 = bitWord (decide (P % 2 = 0)) := by
  have e1 : signExtend12 (1 : BitVec 12) = 1#64 := by decide
  rw [e1]
  apply BitVec.eq_of_toNat_eq
  unfold bitWord
  rw [BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP]
  have : P &&& (1#64).toNat = P % 2 := by
    rw [show (1#64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [this]
  by_cases h : P % 2 = 0
  · simp [h]
  · have h1 : P % 2 = 1 := by omega
    simp [h1]

theorem setupAEnd_fields (state : State) (k j : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4357))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k) (rj : state.getReg .x20 = BitVec.ofNat 64 j) :
    (setupAEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 4362) ∧
    (setupAEnd state).getReg .x10 = workSlot (64 + 8 * k + j) ∧
    (∀ address, (setupAEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x10 → reg ≠ .x13 → (setupAEnd state).getReg reg = state.getReg reg) := by
  simp only [setupAEnd, setupAInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, rk, rj, lui320]
  refine ⟨by bv_omega, ?_, fun _ => trivial, ?_⟩
  · have h := reduceCoefficientAddress_calc k j
    rw [reduceRowSlot_work] at h
    simpa [reduceRowWork] using h
  · intro reg h10 h13; cases reg <;> simp_all [reg_zero]

theorem run_setupA (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4357)) :
    Runs Program.image state (setupAEnd state) 5 5 := by
  apply run_path setupAInstructions [4357,4358,4359,4360,4361] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [setupAInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem tAddr0 (T : Nat) : workSlot T + signExtend12 16 = tAddr T 0 := by unfold tAddr wordAddress; rfl

theorem setupBEnd_fields (state : State) (T S la L P : Nat) (hla : la < 2 ^ 20) (hL1 : 1 ≤ L)
    (hL : L ≤ 400) (hP : P < 2 ^ 64)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4362))
    (r10 : state.getReg .x10 = workSlot T) (r4 : state.getReg .x4 = BitVec.ofNat 64 L)
    (r11 : state.getReg .x11 = workSlot S) (r7 : state.getReg .x7 = BitVec.ofNat 64 P)
    (mla : state.getMem (workSlot T + 8#64) = BitVec.ofNat 64 la) :
    (setupBEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 4374) ∧
    (setupBEnd state).getReg .x13 = (if la < L then 0#64 else BitVec.allOnes 64) ∧
    (setupBEnd state).getReg .x6 = tAddr T 0 ∧
    (setupBEnd state).getReg .x15 = tAddr S 0 ∧
    (setupBEnd state).getReg .x3 = tAddr T (L - 1) ∧
    (setupBEnd state).getReg .x14 = BitVec.ofInt 64 0 ∧
    (setupBEnd state).getReg .x5 = tAddr T 0 ∧
    (setupBEnd state).getReg .x7 = bitWord (decide (P % 2 = 0)) ∧
    (∀ address, (setupBEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
      (setupBEnd state).getReg reg = state.getReg reg) := by
  have m := lenMask la L hla (by omega)
  have ea := endAddr T L hL1 hL
  have pw := parityWord P hP
  simp only [setupBEnd, setupBInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r10, r4, r11, r7, ext8,
    mla, m, tAddr0, ea, reg_zero]
  refine ⟨by bv_omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => trivial, ?_⟩
  all_goals try (first | rfl | trivial | exact pw | decide)
  intro reg h3 h5 h6 h7 h13 h14 h15; cases reg <;> simp_all [reg_zero]

theorem run_setupB (state : State) (T : Nat) (hT : T < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4362)) (r10 : state.getReg .x10 = workSlot T) :
    Runs Program.image state (setupBEnd state) 12 12 := by
  apply run_path setupBInstructions [4362,4363,4364,4365,4366,4367,4368,4369,4370,4371,4372,4373] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [setupBInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro k; fin_cases k
    · refine load_valid _ _ _ _ T 8 hT (by decide) (by decide) ?_
      simp [setupBInstructions, r10, ext8', wordAddress]
    all_goals rfl
  · intro i; fin_cases i <;> rfl

/-! ### Loop body -/

def bodyBase (odd : Bool) : Nat := if odd then 4402 else 4376
def fsub (odd : Bool) : Instr := if odd then .SUB .x8 .x9 .x8 else .SUB .x8 .x8 .x9
def bodyInstructions (odd : Bool) : List Instr :=
  [.LD .x8 .x6 0, .LD .x9 .x15 0, .MUL .x9 .x9 .x12, fsub odd, .ADD .x8 .x8 .x14, .AND .x9 .x8 .x1,
   .SD .x6 .x9 0, .SRAI .x14 .x8 32, .ADDI .x6 .x6 8, .ADDI .x15 .x15 8]
def bodyEnd (odd : Bool) (state : State) : State := (bodyInstructions odd).foldl execInstrBr state

def foldAcc (odd : Bool) (state : State) : BitVec 64 :=
  (if odd then state.getMem (state.getReg .x15) * state.getReg .x12 - state.getMem (state.getReg .x6)
   else state.getMem (state.getReg .x6) - state.getMem (state.getReg .x15) * state.getReg .x12) +
    state.getReg .x14

theorem body_fields (odd : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * bodyBase odd)) :
    (bodyEnd odd state).pc = BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 10)) ∧
    (bodyEnd odd state).getReg .x14 = BitVec.sshiftRight (foldAcc odd state) 32 ∧
    (bodyEnd odd state).getReg .x6 = state.getReg .x6 + 8#64 ∧
    (bodyEnd odd state).getReg .x15 = state.getReg .x15 + 8#64 ∧
    (bodyEnd odd state).getReg .x9 = foldAcc odd state &&& state.getReg .x1 ∧
    (∀ address, (bodyEnd odd state).getMem address =
      if address = state.getReg .x6 then foldAcc odd state &&& state.getReg .x1 else state.getMem address) ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x14 → reg ≠ .x15 →
      (bodyEnd odd state).getReg reg = state.getReg reg) := by
  cases odd <;>
  simp only [bodyEnd, bodyInstructions, fsub, bodyBase, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, foldAcc, Bool.false_eq_true] at pc ⊢ <;>
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩ <;>
  (try first | rfl | trivial | bv_omega) <;>
  (intro reg h6 h8 h9 h14 h15; cases reg <;> simp_all [reg_zero])

theorem run_body (odd : Bool) (state : State) (T S j : Nat) (hT : T < 288) (hS : S < 288) (hj : j < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * bodyBase odd))
    (r6 : state.getReg .x6 = tAddr T j) (r15 : state.getReg .x15 = tAddr S j) :
    Runs Program.image state (bodyEnd odd state) 10 13 := by
  cases odd
  · have h := run_pathPriced (bodyInstructions false) [4376,4377,4378,4379,4380,4381,4382,4383,4384,4385] state rfl
      (by intro i; fin_cases i <;> rfl)
      (by intro i; fin_cases i <;>
        simp [bodyInstructions, fsub, bodyBase, execInstrBr, MachineState.setPC, MachineState.setReg] at pc ⊢ <;>
        simp [pc] <;> bv_omega)
      (by intro i; fin_cases i <;> decide)
      (by
        intro k; fin_cases k
        · refine load_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
          simp [bodyInstructions, r6, ext0', tAddr]
        · refine load_valid _ _ _ _ S (16 + 8 * j) hS (by omega) (by omega) ?_
          simp [bodyInstructions, execInstrBr, reg_pc, reg_set, r15, ext0', tAddr]
        all_goals try rfl
        · refine store_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
          simp [bodyInstructions, fsub, execInstrBr, reg_pc, reg_set, r6, ext0', tAddr]
        all_goals rfl)
    exact h
  · have h := run_pathPriced (bodyInstructions true) [4402,4403,4404,4405,4406,4407,4408,4409,4410,4411] state rfl
      (by intro i; fin_cases i <;> rfl)
      (by intro i; fin_cases i <;>
        simp [bodyInstructions, fsub, bodyBase, execInstrBr, MachineState.setPC, MachineState.setReg] at pc ⊢ <;>
        simp [pc] <;> bv_omega)
      (by intro i; fin_cases i <;> decide)
      (by
        intro k; fin_cases k
        · refine load_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
          simp [bodyInstructions, r6, ext0', tAddr]
        · refine load_valid _ _ _ _ S (16 + 8 * j) hS (by omega) (by omega) ?_
          simp [bodyInstructions, execInstrBr, reg_pc, reg_set, r15, ext0', tAddr]
        all_goals try rfl
        · refine store_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
          simp [bodyInstructions, fsub, execInstrBr, reg_pc, reg_set, r6, ext0', tAddr]
        all_goals rfl)
    exact h

def sgn (odd : Bool) : ℤ := if odd then -1 else 1
def emul (odd : Bool) (m : ℕ) : ℤ := if odd then (m : ℤ) else -(m : ℤ)

theorem acc_value (odd : Bool) (state : State) (a d m : ℕ) (c : ℤ)
    (ma : state.getMem (state.getReg .x6) = BitVec.ofNat 64 a)
    (md : state.getMem (state.getReg .x15) = BitVec.ofNat 64 d)
    (r12 : state.getReg .x12 = BitVec.ofNat 64 m) (r14 : state.getReg .x14 = BitVec.ofInt 64 c) :
    foldAcc odd state = BitVec.ofInt 64 (sgn odd * a + emul odd m * d + c) := by
  unfold foldAcc sgn emul
  rw [ma, md, r12, r14]
  rw [← BitVec.ofInt_natCast (w := 64) a, ← BitVec.ofInt_natCast (w := 64) d, ← BitVec.ofInt_natCast (w := 64) m]
  cases odd
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hs : ∀ x y : ℤ, BitVec.ofInt 64 x - BitVec.ofInt 64 y = BitVec.ofInt 64 (x - y) := fun x y => by
      rw [sub_eq_add_neg x y, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
    rw [← BitVec.ofInt_mul, hs, ← BitVec.ofInt_add]
    congr 1; ring
  · simp only [↓reduceIte]
    have hs : ∀ x y : ℤ, BitVec.ofInt 64 x - BitVec.ofInt 64 y = BitVec.ofInt 64 (x - y) := fun x y => by
      rw [sub_eq_add_neg x y, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
    rw [← BitVec.ofInt_mul, hs, ← BitVec.ofInt_add]
    congr 1; ring

theorem track5_fields (state : State) :
    (execInstrBr state (.ADDI .x5 .x6 0)).pc = state.pc + 4 ∧
    (execInstrBr state (.ADDI .x5 .x6 0)).getReg .x5 = state.getReg .x6 ∧
    (∀ address, (execInstrBr state (.ADDI .x5 .x6 0)).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → (execInstrBr state (.ADDI .x5 .x6 0)).getReg reg = state.getReg reg) := by
  simp only [execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq,
    ↓reduceIte, signExtend12, BitVec.add_zero]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  · simp
  · intro reg ne; cases reg <;> simp_all [reg_zero]

/-! ### The loop over the divisor's low limbs -/

theorem dec_beq (odd : Bool) :
    (fastCode (bodyBase odd + 10)).bind decodeInstruction = some (.base (.BEQ .x9 .x0 8)) := by
  cases odd <;> rfl
theorem dec_track (odd : Bool) :
    (fastCode (bodyBase odd + 11)).bind decodeInstruction = some (.base (.ADDI .x5 .x6 0)) := by
  cases odd <;> rfl
theorem dec_bne (odd : Bool) :
    (fastCode (bodyBase odd + 12)).bind decodeInstruction =
      some (.base (.BNE .x6 .x3 (BitVec.ofInt 13 (-48)))) := by
  cases odd <;> rfl
theorem base_lt (odd : Bool) (i : Nat) (hi : i ≤ 30) : bodyBase odd + i < 2 ^ 40 := by
  cases odd <;> simp [bodyBase] <;> omega
theorem pc_beq (odd : Bool) :
    BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 10)) + signExtend13 8 =
      BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 12)) := by
  cases odd <;> decide
theorem pc_track (odd : Bool) :
    BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 10 + 1)) + 4 =
      BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 12)) := by
  cases odd <;> decide
theorem pc_bne (odd : Bool) :
    BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 12)) + signExtend13 (BitVec.ofInt 13 (-48)) =
      BitVec.ofNat 64 (4096 + 4 * bodyBase odd) := by
  cases odd <;> decide

theorem fc_bound (af df : ℕ → ℕ) (odd : Bool) (m : ℕ) (hm : m ≤ 2 ^ 28)
    (ha : ∀ x, af x < ExactDivMath.B) (hd : ∀ x, df x < ExactDivMath.B) (t : ℕ) :
    -((m : ℤ) + 1) ≤ (fc af df (sgn odd) (emul odd m) t).2 ∧ (fc af df (sgn odd) (emul odd m) t).2 ≤ m + 1 := by
  have := fc_spec af df (sgn odd) (emul odd m) m ha hd
    (by cases odd <;> simp [sgn]) (by cases odd <;> simp [emul]) (by cases odd <;> simp [emul]) t
  exact ⟨this.2.2.1, this.2.2.2⟩

open ExactDivMath AxpyMath in
theorem run_foldLoop (odd : Bool) (T S : ℕ) (hT : T < 288) (hS : S < 288) (TS : T ≠ S) (n : ℕ) (hn : n ≤ 256)
    (af df : ℕ → ℕ) (ha : ∀ x, af x < B) (hd : ∀ x, df x < B) (m : ℕ) (hm : m ≤ 2 ^ 28) :
    ∀ (count j : ℕ) (state : State), j + count = n → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * bodyBase odd) → state.getReg .x1 = mask32 →
      state.getReg .x12 = BitVec.ofNat 64 m →
      state.getReg .x3 = tAddr T n → state.getReg .x6 = tAddr T j → state.getReg .x15 = tAddr S j →
      state.getReg .x14 = BitVec.ofInt 64 (fc af df (sgn odd) (emul odd m) j).2 →
      state.getReg .x5 = tAddr T (lastNZ (fc af df (sgn odd) (emul odd m) n).1 j) →
      (∀ x < j, state.getMem (tAddr T x) = BitVec.ofNat 64 ((fc af df (sgn odd) (emul odd m) j).1 x)) →
      (∀ x, j ≤ x → x < n → state.getMem (tAddr T x) = BitVec.ofNat 64 (af x)) →
      (∀ x < n, state.getMem (tAddr S x) = BitVec.ofNat 64 (df x)) →
      ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ 16 * count ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 13)) ∧
        finish.getReg .x14 = BitVec.ofInt 64 (fc af df (sgn odd) (emul odd m) n).2 ∧
        finish.getReg .x6 = tAddr T n ∧ finish.getReg .x15 = tAddr S n ∧
        finish.getReg .x5 = tAddr T (lastNZ (fc af df (sgn odd) (emul odd m) n).1 n) ∧
        (∀ x < n, finish.getMem (tAddr T x) = BitVec.ofNat 64 ((fc af df (sgn odd) (emul odd m) n).1 x)) ∧
        (∀ address, (∀ x < n, address ≠ tAddr T x) → finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x14 → reg ≠ .x15 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro j state h0 h; omega
  | succ count ih =>
    intro j state total _ pc r1 r12 r3 r6 r15 r14 r5 memV memA memD
    have f1 := body_fields odd state pc
    have run1 := run_body odd state T S j hT hS (by omega) pc r6 r15
    let s1 := bodyEnd odd state
    have keep := f1.2.2.2.2.2.2
    set σ := sgn odd
    set e := emul odd m
    obtain ⟨_, _, c1, c2⟩ := fc_spec af df σ e m ha hd (by cases odd <;> simp [σ, sgn])
      (by cases odd <;> simp [e, emul]) (by cases odd <;> simp [e, emul]) j
    set c := (fc af df σ e j).2 with hc
    set V := (fc af df σ e j).1 with hV
    set a : ℤ := σ * (af j : ℤ) + e * (df j : ℤ) + c with ha'
    have acc : foldAcc odd state = BitVec.ofInt 64 a := by
      rw [acc_value odd state (af j) (df j) m c (by rw [r6, memA j le_rfl (by omega)])
        (by rw [r15, memD j (by omega)]) r12 r14]
    have aj := ha j
    have dj := hd j
    rw [B_eq] at aj dj
    have bounds : -2^63 ≤ a ∧ a < 2^63 := by
      have p1 : e * (df j : ℤ) ≤ 2 ^ 28 * 4294967295 := by
        have : (df j : ℤ) ≤ 4294967295 := by omega
        have : (0 : ℤ) ≤ df j := by positivity
        cases odd <;> simp only [e, emul, Bool.false_eq_true, ↓reduceIte] <;> nlinarith
      have p2 : -(2 ^ 28 * 4294967295 : ℤ) ≤ e * (df j : ℤ) := by
        have : (df j : ℤ) ≤ 4294967295 := by omega
        have : (0 : ℤ) ≤ df j := by positivity
        cases odd <;> simp only [e, emul, Bool.false_eq_true, ↓reduceIte] <;> nlinarith
      have p3 : -4294967295 ≤ σ * (af j : ℤ) ∧ σ * (af j : ℤ) ≤ 4294967295 := by
        cases odd <;> simp only [σ, sgn, Bool.false_eq_true, ↓reduceIte] <;> omega
      constructor <;> omega
    have step : fc af df σ e (j + 1) = (Function.update V j (a % 4294967296).toNat, a / 4294967296) := rfl
    have newCarry : s1.getReg .x14 = BitVec.ofInt 64 (fc af df σ e (j + 1)).2 := by
      rw [f1.2.1, acc, sra_ofInt a bounds.1 bounds.2, step]
    have digit : foldAcc odd state &&& state.getReg .x1 = BitVec.ofNat 64 ((a % 4294967296).toNat) := by
      rw [acc, r1, mask_ofInt]
    set dg := (a % 4294967296).toNat with hdg
    have dlt : dg < 2 ^ 32 := by have := emod_toNat_lt a; rw [B_eq] at this; exact this
    have dfinal : (fc af df σ e n).1 j = dg := by
      have := fc_stable af df σ e (j + 1) (n - (j + 1)) j (by omega)
      rw [show j + 1 + (n - (j + 1)) = n by omega] at this
      rw [this, step]; exact Function.update_self ..
    have mem1 : ∀ x < j + 1, s1.getMem (tAddr T x) = BitVec.ofNat 64 ((fc af df σ e (j + 1)).1 x) := by
      intro x hx
      rw [f1.2.2.2.2.2.1, step]
      dsimp only
      by_cases hxj : x = j
      · subst hxj; rw [if_pos r6.symm, digit, Function.update_self]
      · rw [if_neg (by rw [r6]; exact tAddr_ne T x j hT (by omega) (by omega) hxj),
          Function.update_of_ne hxj, memV x (by omega)]
    have frame1 : ∀ address, address ≠ tAddr T j → s1.getMem address = state.getMem address := by
      intro address h; rw [f1.2.2.2.2.2.1, r6, if_neg h]
    have memA1 : ∀ x, j + 1 ≤ x → x < n → s1.getMem (tAddr T x) = BitVec.ofNat 64 (af x) := by
      intro x h1 h2
      rw [frame1 _ (tAddr_ne T x j hT (by omega) (by omega) (by omega)), memA x (by omega) h2]
    have memD1 : ∀ x < n, s1.getMem (tAddr S x) = BitVec.ofNat 64 (df x) := by
      intro x hx
      rw [frame1 _ (tAddr_cross T S j x hT hS (by omega) (by omega) TS).symm, memD x hx]
    have x6 : s1.getReg .x6 = tAddr T (j + 1) := by rw [f1.2.2.1, r6, tAddr_succ]
    have x15 : s1.getReg .x15 = tAddr S (j + 1) := by rw [f1.2.2.2.1, r15, tAddr_succ]
    have x9 : s1.getReg .x9 = BitVec.ofNat 64 dg := by rw [f1.2.2.2.2.1, digit]
    -- the tracking branch
    have trackStep : ∃ s1' st cyc, Runs Program.image s1 s1' st cyc ∧ cyc ≤ 2 ∧
        s1'.pc = BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 12)) ∧
        s1'.getReg .x5 = tAddr T (lastNZ (fc af df σ e n).1 (j + 1)) ∧
        (∀ address, s1'.getMem address = s1.getMem address) ∧
        (∀ reg, reg ≠ .x5 → s1'.getReg reg = s1.getReg reg) := by
      have lnz : lastNZ (fc af df σ e n).1 (j + 1) =
          if dg = 0 then lastNZ (fc af df σ e n).1 j else j + 1 := by
        show (if (fc af df σ e n).1 j = 0 then _ else _) = _
        rw [dfinal]
      by_cases dz : dg = 0
      · have same : s1.getReg .x9 = s1.getReg .x0 := by
          rw [x9, dz]; rfl
        have r := run_beq_taken s1 (bodyBase odd + 10) .x9 .x0 8 f1.1 (base_lt odd 10 (by omega)) (dec_beq odd) same
        refine ⟨_, 1, 1, r, by omega, ?_, ?_, fun a => mem_pc _ _ a, fun reg _ => reg_pc _ _ reg⟩
        · show s1.pc + signExtend13 8 = _
          rw [f1.1]; exact pc_beq odd
        · rw [reg_pc, lnz, if_pos dz, keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide), r5]
      · have ne : s1.getReg .x9 ≠ s1.getReg .x0 := by
          rw [x9]; intro h; exact dz ((digit_word_zero dg dlt).mp h)
        have r := run_beq_fall s1 (bodyBase odd + 10) .x9 .x0 8 f1.1 (base_lt odd 10 (by omega)) (dec_beq odd) ne
        let s1a := s1.setPC (BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 10 + 1)))
        have ra : Runs Program.image s1a (execInstrBr s1a (.ADDI .x5 .x6 0)) 1 1 :=
          Runs.ordinary (fetch_fast Program.image s1a (bodyBase odd + 11) _ (base_lt odd 11 (by omega)) rfl
            (dec_track odd)) (by rfl)
        obtain ⟨tp, t5, tm, tr⟩ := track5_fields s1a
        refine ⟨_, _, _, r.thenDo ra, by omega, ?_, ?_, ?_, ?_⟩
        · rw [tp]; exact pc_track odd
        · rw [t5, reg_pc, x6, lnz, if_neg dz]
        · intro address; rw [tm, mem_pc]
        · intro reg ne; rw [tr reg ne, reg_pc]
    obtain ⟨s1', st1, cyc1, run1', cycEq, pc1', x5', mem1', regs1'⟩ := trackStep
    have keep' : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x14 → reg ≠ .x15 →
        s1'.getReg reg = state.getReg reg := by
      intro reg h5 h6 h8 h9 h14 h15; rw [regs1' reg h5, keep reg h6 h8 h9 h14 h15]
    have x6' : s1'.getReg .x6 = tAddr T (j + 1) := by rw [regs1' .x6 (by decide), x6]
    have x3' : s1'.getReg .x3 = tAddr T n := by
      rw [keep' .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r3]
    by_cases last : count = 0
    · subst last
      have same : s1'.getReg .x6 = s1'.getReg .x3 := by rw [x6', x3', show j + 1 = n by omega]
      have run2 := run_bne_fall s1' (bodyBase odd + 12) .x6 .x3 _ pc1' (base_lt odd 12 (by omega)) (dec_bne odd) same
      refine ⟨_, _, _, (run1.thenDo run1').thenDo run2, by omega, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, regs1' .x14 (by decide), newCarry, show j + 1 = n by omega]
      · rw [reg_pc, x6', show j + 1 = n by omega]
      · rw [reg_pc, regs1' .x15 (by decide), x15, show j + 1 = n by omega]
      · rw [reg_pc, x5', show j + 1 = n by omega]
      · intro x hx
        rw [mem_pc, mem1', ← show j + 1 = n by omega]
        exact mem1 x (by omega)
      · intro address outside
        rw [mem_pc, mem1', frame1 address (outside _ (by omega))]
      · intro reg h5 h6 h8 h9 h14 h15
        rw [reg_pc, keep' reg h5 h6 h8 h9 h14 h15]
    · have different : s1'.getReg .x6 ≠ s1'.getReg .x3 := by
        rw [x6', x3']; exact tAddr_ne T _ _ hT (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1' (bodyBase odd + 12) .x6 .x3 _ pc1' (base_lt odd 12 (by omega)) (dec_bne odd) different
      let s2 := s1'.setPC (s1'.pc + signExtend13 (BitVec.ofInt 13 (-48)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * bodyBase odd) := by
        show s1'.pc + signExtend13 (BitVec.ofInt 13 (-48)) = _
        rw [pc1']; exact pc_bne odd
      have k : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x14 → reg ≠ .x15 →
          s2.getReg reg = state.getReg reg := by
        intro reg a b c d e f; rw [reg_pc]; exact keep' reg a b c d e f
      obtain ⟨finish, steps, cycles, run3, cost3, p3, c3, t6, t15, t5, mem3, frame3, regs3⟩ :=
        ih (j + 1) s2 (by omega) (by omega) pc2
        (by rw [k .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r1])
        (by rw [k .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r12])
        (by rw [reg_pc, x3']) (by rw [reg_pc, x6'])
        (by rw [reg_pc, regs1' .x15 (by decide), x15])
        (by rw [reg_pc, regs1' .x14 (by decide), newCarry]) (by rw [reg_pc, x5'])
        (by intro x hx; rw [mem_pc, mem1', mem1 x hx])
        (by intro x h1 h2; rw [mem_pc, mem1', memA1 x h1 h2])
        (by intro x hx; rw [mem_pc, mem1', memD1 x hx])
      refine ⟨finish, _, _, ((run1.thenDo run1').thenDo run2).thenDo run3,
        by omega, p3, c3, t6, t15, t5, mem3, ?_, ?_⟩
      · intro address outside
        rw [frame3 address outside, mem_pc, mem1', frame1 address (outside _ (by omega))]
      · intro reg h5 h6 h8 h9 h14 h15
        rw [regs3 reg h5 h6 h8 h9 h14 h15, k reg h5 h6 h8 h9 h14 h15]

/-! ### The final, masked limb -/

def finInstructions (odd : Bool) : List Instr :=
  [.LD .x8 .x6 0, .AND .x8 .x8 .x13, .LD .x9 .x15 0, .MUL .x9 .x9 .x12, fsub odd, .ADD .x8 .x8 .x14,
   .AND .x9 .x8 .x1, .SD .x6 .x9 0, .ADDI .x6 .x6 8]
def finEnd (odd : Bool) (state : State) : State := (finInstructions odd).foldl execInstrBr state

def finAcc (odd : Bool) (state : State) : BitVec 64 :=
  (if odd then state.getMem (state.getReg .x15) * state.getReg .x12 -
      (state.getMem (state.getReg .x6) &&& state.getReg .x13)
   else (state.getMem (state.getReg .x6) &&& state.getReg .x13) -
      state.getMem (state.getReg .x15) * state.getReg .x12) + state.getReg .x14

theorem fin_fields (odd : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 13))) :
    (finEnd odd state).pc = BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 22)) ∧
    (finEnd odd state).getReg .x6 = state.getReg .x6 + 8#64 ∧
    (finEnd odd state).getReg .x9 = finAcc odd state &&& state.getReg .x1 ∧
    (∀ address, (finEnd odd state).getMem address =
      if address = state.getReg .x6 then finAcc odd state &&& state.getReg .x1 else state.getMem address) ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 →
      (finEnd odd state).getReg reg = state.getReg reg) := by
  cases odd <;>
  simp only [finEnd, finInstructions, fsub, bodyBase, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, finAcc, Bool.false_eq_true] at pc ⊢ <;>
  refine ⟨?_, ?_, ?_, fun _ => ?_, ?_⟩ <;>
  (try first | rfl | trivial | bv_omega) <;>
  (intro reg h6 h8 h9; cases reg <;> simp_all [reg_zero])

theorem run_fin (odd : Bool) (state : State) (T S j : Nat) (hT : T < 288) (hS : S < 288) (hj : j < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 13)))
    (r6 : state.getReg .x6 = tAddr T j) (r15 : state.getReg .x15 = tAddr S j) :
    Runs Program.image state (finEnd odd state) 9 12 := by
  cases odd
  · have h := run_pathPriced (finInstructions false) [4389,4390,4391,4392,4393,4394,4395,4396,4397] state rfl
      (by intro i; fin_cases i <;> rfl)
      (by intro i; fin_cases i <;>
        simp [finInstructions, fsub, bodyBase, execInstrBr, MachineState.setPC, MachineState.setReg] at pc ⊢ <;>
        simp [pc] <;> bv_omega)
      (by intro i; fin_cases i <;> decide)
      (by
        intro k; fin_cases k
        · refine load_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
          simp [finInstructions, r6, ext0', tAddr]
        · rfl
        · refine load_valid _ _ _ _ S (16 + 8 * j) hS (by omega) (by omega) ?_
          simp [finInstructions, execInstrBr, reg_set, r15, ext0', tAddr]
        all_goals try rfl
        · refine store_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
          simp [finInstructions, fsub, execInstrBr, reg_set, r6, ext0', tAddr]
        all_goals rfl)
    exact h
  · have h := run_pathPriced (finInstructions true) [4415,4416,4417,4418,4419,4420,4421,4422,4423] state rfl
      (by intro i; fin_cases i <;> rfl)
      (by intro i; fin_cases i <;>
        simp [finInstructions, fsub, bodyBase, execInstrBr, MachineState.setPC, MachineState.setReg] at pc ⊢ <;>
        simp [pc] <;> bv_omega)
      (by intro i; fin_cases i <;> decide)
      (by
        intro k; fin_cases k
        · refine load_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
          simp [finInstructions, r6, ext0', tAddr]
        · rfl
        · refine load_valid _ _ _ _ S (16 + 8 * j) hS (by omega) (by omega) ?_
          simp [finInstructions, execInstrBr, reg_set, r15, ext0', tAddr]
        all_goals try rfl
        · refine store_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
          simp [finInstructions, fsub, execInstrBr, reg_set, r6, ext0', tAddr]
        all_goals rfl)
    exact h

theorem finAcc_value (odd : Bool) (state : State) (a d m : ℕ) (c : ℤ)
    (ma : state.getMem (state.getReg .x6) &&& state.getReg .x13 = BitVec.ofNat 64 a)
    (md : state.getMem (state.getReg .x15) = BitVec.ofNat 64 d)
    (r12 : state.getReg .x12 = BitVec.ofNat 64 m) (r14 : state.getReg .x14 = BitVec.ofInt 64 c) :
    finAcc odd state = BitVec.ofInt 64 (sgn odd * a + emul odd m * d + c) := by
  unfold finAcc sgn emul
  rw [ma, md, r12, r14]
  rw [← BitVec.ofInt_natCast (w := 64) a, ← BitVec.ofInt_natCast (w := 64) d, ← BitVec.ofInt_natCast (w := 64) m]
  have hs : ∀ x y : ℤ, BitVec.ofInt 64 x - BitVec.ofInt 64 y = BitVec.ofInt 64 (x - y) := fun x y => by
    rw [sub_eq_add_neg x y, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
  cases odd
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← BitVec.ofInt_mul, hs, ← BitVec.ofInt_add]
    congr 1; ring
  · simp only [↓reduceIte]
    rw [← BitVec.ofInt_mul, hs, ← BitVec.ofInt_add]
    congr 1; ring

theorem dec_fbeq (odd : Bool) :
    (fastCode (bodyBase odd + 22)).bind decodeInstruction = some (.base (.BEQ .x9 .x0 8)) := by
  cases odd <;> rfl
theorem dec_ftrack (odd : Bool) :
    (fastCode (bodyBase odd + 23)).bind decodeInstruction = some (.base (.ADDI .x5 .x6 0)) := by
  cases odd <;> rfl
def jalOff (odd : Bool) : BitVec 21 := if odd then 4 else 108
theorem dec_fjal (odd : Bool) :
    (fastCode (bodyBase odd + 24)).bind decodeInstruction = some (.base (.JAL .x0 (jalOff odd))) := by
  cases odd <;> rfl
theorem pc_fbeq (odd : Bool) :
    BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 22)) + signExtend13 8 =
      BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 24)) := by
  cases odd <;> decide
theorem pc_ftrack (odd : Bool) :
    BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 22 + 1)) + 4 =
      BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 24)) := by
  cases odd <;> decide
theorem pc_fjal (odd : Bool) :
    BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 24)) + signExtend21 (jalOff odd) =
      BitVec.ofNat 64 (4096 + 4 * 4427) := by
  cases odd <;> decide
theorem dec_pre (odd : Bool) :
    (fastCode (bodyBase odd - 1)).bind decodeInstruction = some (.base (.BEQ .x6 .x3 56)) := by
  cases odd <;> rfl
theorem pc_pre (odd : Bool) :
    BitVec.ofNat 64 (4096 + 4 * (bodyBase odd - 1)) + signExtend13 56 =
      BitVec.ofNat 64 (4096 + 4 * (bodyBase odd + 13)) := by
  cases odd <;> decide
theorem pc_prefall (odd : Bool) :
    BitVec.ofNat 64 (4096 + 4 * (bodyBase odd - 1 + 1)) = BitVec.ofNat 64 (4096 + 4 * bodyBase odd) := by
  cases odd <;> decide

/-! ### Length, sign, and the jump to the basis-row update -/

def epiInstructions : List Instr :=
  [.ADDI .x9 .x10 16, .SUB .x8 .x5 .x9, .SRLI .x8 .x8 3, .SD .x10 .x8 8, .LD .x9 .x10 0,
   .XOR .x9 .x9 .x7, .SLTU .x8 .x0 .x8, .AND .x9 .x9 .x8, .SD .x10 .x9 0,
   .JAL .x0 (BitVec.ofInt 21 (-9792))]
def epiEnd (state : State) : State := epiInstructions.foldl execInstrBr state

theorem epiEnd_fields (state : State) (T L : Nat) (sig odd : Bool) (hT : T < 288) (hL : L ≤ 400)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4427))
    (r10 : state.getReg .x10 = workSlot T)
    (r5 : state.getReg .x5 = tAddr T L) (r7 : state.getReg .x7 = bitWord odd)
    (ms : state.getMem (workSlot T) = bitWord sig) :
    (epiEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1988) ∧
    (∀ address, (epiEnd state).getMem address =
      if address = workSlot T then bitWord ((sig ^^ odd) && decide (L ≠ 0))
      else if address = workSlot T + 8#64 then BitVec.ofNat 64 L else state.getMem address) ∧
    (∀ reg, reg ≠ .x8 → reg ≠ .x9 → (epiEnd state).getReg reg = state.getReg reg) := by
  have z : workSlot T + signExtend12 16 = tAddr T 0 := tAddr0 T
  have ne : workSlot T ≠ workSlot T + 8#64 := by
    have := wordAddress_ne T 0 8 hT (by decide) (by decide) (by decide)
    rwa [wordAddress_zero] at this
  simp only [epiEnd, epiInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, r10, z, r5, r7,
    len_word T L hL, nonzero_bit L hL, if_neg ne.symm, ms, bit_logic]
  refine ⟨?_, ?_, ?_⟩
  · decide
  · intro address
    by_cases h0 : address = workSlot T
    · simp only [h0, ↓reduceIte, if_neg ne]; exact bit_logic _ _ _
    · simp [h0]
  · intro reg h8 h9; cases reg <;> simp_all [reg_zero]

theorem run_epi (state : State) (T : Nat) (hT : T < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4427)) (r10 : state.getReg .x10 = workSlot T) :
    Runs Program.image state (epiEnd state) 10 10 := by
  apply run_path epiInstructions [4427,4428,4429,4430,4431,4432,4433,4434,4435,4436] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [epiInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro k; fin_cases k
    all_goals try rfl
    · refine store_valid _ _ _ _ T 8 hT (by decide) (by decide) ?_
      simp [epiInstructions, execInstrBr, reg_pc, reg_set, r10, ext8', wordAddress]
    · refine load_valid _ _ _ _ T 0 hT (by decide) (by decide) ?_
      simp [epiInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext0', wordAddress]
    · refine store_valid _ _ _ _ T 0 hT (by decide) (by decide) ?_
      simp [epiInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext0', wordAddress]
  · intro i; fin_cases i <;> rfl

end HermiteSVP.RiscvCandidate.PivotFold
