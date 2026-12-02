import RiscvCandidate.ExactDivCode
import RiscvCandidate.ExactColMath

/-!
Machine-level proof of the column Hensel loop of `exact_div` (image index 1832
onward). Word 1431 jumps to `hb`, which extracts only the `E = D - a` limbs of the
shifted divisor into slot 281 and returns to the Newton inverse at 1438. Word 1457
jumps to `hs`, which sets up the column loop; the loop writes the quotient digits
straight into the destination slot and ends at the trimming code at 1487.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem run_jal0 (state : State) (index : Nat) (offset : BitVec 21)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index)) (bounded : index < 2 ^ 40)
    (decoded : (Program.image.code[index]?).bind decodeInstruction = some (.base (.JAL .x0 offset))) :
    Runs Program.image state (execInstrBr state (.JAL .x0 offset)) 1 1 :=
  Runs.ordinary (fetch_of_code Program.image state index _ bounded pc decoded) (by rfl)

theorem jal0_regs (state : State) (offset : BitVec 21) (reg : Reg) :
    (execInstrBr state (.JAL .x0 offset)).getReg reg = state.getReg reg := by
  cases reg <;> simp [execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg]

theorem jal0_mem (state : State) (offset : BitVec 21) (a : BitVec 64) :
    (execInstrBr state (.JAL .x0 offset)).getMem a = state.getMem a := rfl

theorem jal0_pc (state : State) (offset : BitVec 21) :
    (execInstrBr state (.JAL .x0 offset)).pc = state.pc + signExtend21 offset := by
  simp [execInstrBr, MachineState.setPC, MachineState.setReg]

theorem wa_sub (X : BitVec 64) (p q : Nat) (hq : q ≤ p) (hp : p < 2 ^ 63) :
    wordAddress X p - wordAddress X q = BitVec.ofNat 64 (p - q) := by
  unfold wordAddress
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := X.isLt
  omega

theorem wa_offset (X : BitVec 64) (p : Nat) : wordAddress X p = X + BitVec.ofNat 64 p := rfl

/-! ### `hb`: extraction of the effective divisor limbs -/

def hbInstructions : List Instr :=
  [.ADDI .x6 .x12 0, .ADDI .x7 .x14 0, .SUB .x13 .x14 .x12, .ADDI .x14 .x11 0, .LUI .x9 537,
   .ADDI .x9 .x9 16, .ADD .x11 .x9 .x13, .JAL .x5 (BitVec.ofInt 21 (-1360))]
def hbEnd (state : State) : State := hbInstructions.foldl execInstrBr state

theorem hbEnd_fields (state : State) (den a D : Nat) (haD : a ≤ D) (hD : D ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1832))
    (r12 : state.getReg .x12 = wordAddress (workSlot den) (16 + 8 * a))
    (r14 : state.getReg .x14 = wordAddress (workSlot den) (16 + 8 * D)) :
    (hbEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1499) ∧
    (hbEnd state).getReg .x5 = BitVec.ofNat 64 (4096 + 4 * 1840) ∧
    (hbEnd state).getReg .x6 = state.getReg .x12 ∧
    (hbEnd state).getReg .x7 = state.getReg .x14 ∧
    (hbEnd state).getReg .x9 = wordAddress (workSlot 281) 16 ∧
    (hbEnd state).getReg .x11 = wordAddress (workSlot 281) (16 + 8 * (D - a)) ∧
    (hbEnd state).getReg .x14 = state.getReg .x11 ∧
    (∀ address, (hbEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x14 →
      (hbEnd state).getReg reg = state.getReg reg) := by
  have diff : state.getReg .x14 - state.getReg .x12 = BitVec.ofNat 64 (8 * (D - a)) := by
    rw [r12, r14, wa_sub _ _ _ (by omega) (by omega)]; congr 1; omega
  simp only [hbEnd, hbInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, diff,
    ext0, ext16, slot281, lui537, BitVec.add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => by first | rfl | trivial, ?_⟩
  all_goals try (simp [signExtend21]; done)
  all_goals try (first | rfl | (simp [signExtend21]; rfl))
  all_goals try (simp only [wordAddress]; bv_omega)
  all_goals try (simp only [wordAddress, slot281]
                 apply BitVec.eq_of_toNat_eq
                 simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                 omega)
  all_goals (intro reg h5 h6 h7 h9 h11 h13 h14; cases reg <;> simp_all [reg_zero])

theorem run_hb (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1832)) :
    Runs Program.image state (hbEnd state) 8 8 := by
  apply run_path hbInstructions [1832,1833,1834,1835,1836,1837,1838,1839] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [hbInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### `hs`: setup of the column loop -/

def qAddr' (dest x : Nat) : BitVec 64 := wordAddress (workSlot dest) (16 + 8 * x)

def hsInstructions : List Instr :=
  [.LUI .x6 536, .SUB .x13 .x14 .x6, .ADD .x13 .x13 .x10, .SD .x6 .x13 0, .ADDI .x12 .x11 0,
   .LUI .x9 537, .LD .x11 .x9 16, .ADDI .x9 .x9 24, .ADDI .x14 .x10 16, .ADDI .x4 .x0 0]
def hsEnd (state : State) : State := hsInstructions.foldl execInstrBr state

theorem ext24 : signExtend12 (24 : BitVec 12) = 24#64 := by decide

theorem slot280_ne_dAddr0 : workSlot 280 ≠ dAddr 0 := by decide

theorem hsEnd_fields (state : State) (dest Q E : Nat) (hQ : Q ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1841))
    (r10 : state.getReg .x10 = workSlot dest)
    (r11 : state.getReg .x11 = dAddr E)
    (r14 : state.getReg .x14 = wordAddress (workSlot 280) (16 + 8 * Q)) :
    (hsEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1851) ∧
    (hsEnd state).getReg .x4 = BitVec.ofNat 64 0 ∧
    (hsEnd state).getReg .x9 = dAddr 1 ∧
    (hsEnd state).getReg .x11 = state.getMem (dAddr 0) ∧
    (hsEnd state).getReg .x12 = dAddr E ∧
    (hsEnd state).getReg .x14 = qAddr dest 0 ∧
    (∀ address, (hsEnd state).getMem address =
      if address = workSlot 280 then qAddr dest Q else state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
      (hsEnd state).getReg reg = state.getReg reg) := by
  have qe : state.getReg .x14 - 0x218000#64 + state.getReg .x10 = qAddr dest Q := by
    rw [r14, r10, ← slot280]; unfold qAddr wordAddress
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (workSlot 280).isLt; have := (workSlot dest).isLt
    omega
  simp only [hsEnd, hsInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext16, ext24, lui536, lui537, BitVec.add_zero, reg_zero, qe]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun address => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  all_goals try (simp only [dAddr, wordAddress, slot281]; bv_omega)
  all_goals try (rw [if_neg (show (0x219000#64 + 16#64) ≠ 0x218000#64 by decide)]; rfl)
  all_goals try (rw [if_neg (show (0x219000#64 + 16#64) ≠ 0x218000#64 by decide)]; congr 1)
  all_goals try (rw [r11]; done)
  all_goals try (rw [r10]; rfl)
  all_goals try (intro reg h4 h6 h9 h11 h12 h13 h14; cases reg <;> simp_all [reg_zero]; done)

theorem run_hs (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1841)) :
    Runs Program.image state (hsEnd state) 10 10 := by
  apply run_path hsInstructions [1841,1842,1843,1844,1845,1846,1847,1848,1849,1850] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [hsInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    all_goals try rfl
    · refine store_valid _ _ _ _ 280 0 (by decide) (by decide) (by decide) ?_
      simp [hsInstructions, execInstrBr, reg_pc, reg_set, ext0', lui536, wordAddress, slot280]
    · refine load_valid _ _ _ _ 281 16 (by decide) (by decide) (by decide) ?_
      simp [hsInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, ext16, ext16', lui537, wordAddress, slot281]
  · intro i; fin_cases i <;> rfl

/-! ### Word arithmetic of the column loop -/

/-- Adding a product to the 128-bit accumulator `(x4, x15)`. -/
theorem acc_step (V p : Nat) (hp : p < 2 ^ 64) (hV : V < 2 ^ 120) :
    BitVec.ofNat 64 V + BitVec.ofNat 64 p = BitVec.ofNat 64 (V + p) ∧
    BitVec.ofNat 64 (V / 2 ^ 64) +
      (if BitVec.ult (BitVec.ofNat 64 (V + p)) (BitVec.ofNat 64 p) then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 ((V + p) / 2 ^ 64) := by
  refine ⟨by rw [BitVec.ofNat_add_ofNat], ?_⟩
  have hlt : BitVec.ult (BitVec.ofNat 64 (V + p)) (BitVec.ofNat 64 p) = decide (V % 2 ^ 64 + p ≥ 2 ^ 64) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]
    have : (V + p) % 2 ^ 64 = if V % 2 ^ 64 + p ≥ 2 ^ 64 then V % 2 ^ 64 + p - 2 ^ 64 else V % 2 ^ 64 + p := by
      split <;> omega
    rw [this]; split <;> simp <;> omega
  rw [hlt]
  by_cases h : V % 2 ^ 64 + p ≥ 2 ^ 64
  · rw [decide_eq_true h, if_pos rfl, show (V + p) / 2 ^ 64 = V / 2 ^ 64 + 1 by omega,
      ← BitVec.ofNat_add_ofNat]; rfl
  · rw [decide_eq_false h, if_neg (by simp), show (V + p) / 2 ^ 64 = V / 2 ^ 64 by omega]
    exact BitVec.add_zero _

/-- The outgoing carry `T / 2^32` from the accumulator. -/
theorem carry_shift (T : Nat) (hT : T / 2 ^ 64 < 2 ^ 32) :
    BitVec.ofNat 64 T >>> (32 : BitVec 6).toNat + BitVec.ofNat 64 (T / 2 ^ 64) <<< (32 : BitVec 6).toNat =
      BitVec.ofNat 64 (T / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  simp only [show (32 : BitVec 6).toNat = 32 from rfl, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

/-- The quotient digit chosen by the machine. -/
theorem qdigit_eq (Rc V : Nat) (inv : BitVec 64) (hR : Rc < 2 ^ 32) :
    ((BitVec.ofNat 64 Rc - BitVec.ofNat 64 V) * inv) &&& mask32 =
      BitVec.ofNat 64 ((Rc + ExactDivMath.B - V % ExactDivMath.B) % ExactDivMath.B * inv.toNat % ExactDivMath.B) := by
  unfold mask32
  apply BitVec.eq_of_toNat_eq
  rw [show (0xFFFFFFFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) from rfl, BitVec.toNat_and,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 ^ 32 - 1 < 2 ^ 64 by norm_num),
    Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [show (ExactDivMath.B : Nat) = 2 ^ 32 from rfl]
  have hd : (2 : Nat) ^ 32 ∣ 2 ^ 64 := pow_dvd_pow 2 (by norm_num)
  rw [Nat.mod_mod_of_dvd _ hd,
    Nat.mod_eq_of_lt (show (Rc + 2^32 - V % 2^32) % 2^32 * inv.toNat % 2^32 < 2^64 by omega)]
  rw [Nat.mul_mod, Nat.mul_mod ((Rc + 2 ^ 32 - V % 2 ^ 32) % 2 ^ 32), Nat.mod_mod_of_dvd _ hd]
  congr 2
  rw [Nat.mod_mod]
  have := Nat.mod_mod_of_dvd V hd
  have h2 : V % 2 ^ 64 % 2 ^ 32 = V % 2 ^ 32 := this
  omega

/-! ### Column head and inner product loop -/

def cheadInstructions : List Instr :=
  [.ADDI .x15 .x0 0, .ADDI .x5 .x14 (BitVec.ofInt 12 (-8)), .LUI .x8 537, .ADDI .x8 .x8 24]
def cheadEnd (state : State) : State := cheadInstructions.foldl execInstrBr state

theorem cheadEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1851)) :
    (cheadEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1855) ∧
    (cheadEnd state).getReg .x15 = BitVec.ofNat 64 0 ∧
    (cheadEnd state).getReg .x5 = state.getReg .x14 + -8#64 ∧
    (cheadEnd state).getReg .x8 = dAddr 1 ∧
    (∀ address, (cheadEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x15 → (cheadEnd state).getReg reg = state.getReg reg) := by
  simp only [cheadEnd, cheadInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext24, extm8,
    lui537, BitVec.add_zero, reg_zero]
  refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  all_goals try (simp only [dAddr, wordAddress, slot281]; bv_omega)
  all_goals try (intro reg h5 h8 h15; cases reg <;> simp_all [reg_zero]; done)

theorem run_chead (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1851)) :
    Runs Program.image state (cheadEnd state) 4 4 := by
  apply run_path cheadInstructions [1851,1852,1853,1854] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [cheadInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

def cinInstructions : List Instr :=
  [.LD .x13 .x5 0, .LD .x6 .x8 0, .MUL .x13 .x13 .x6, .ADD .x4 .x4 .x13, .SLTU .x13 .x4 .x13,
   .ADD .x15 .x15 .x13, .ADDI .x5 .x5 (BitVec.ofInt 12 (-8)), .ADDI .x8 .x8 8]
def cinEnd (state : State) : State := cinInstructions.foldl execInstrBr state

def cinProd (state : State) : BitVec 64 :=
  state.getMem (state.getReg .x5) * state.getMem (state.getReg .x8)

theorem cinEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1856)) :
    (cinEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1864) ∧
    (cinEnd state).getReg .x4 = state.getReg .x4 + cinProd state ∧
    (cinEnd state).getReg .x15 = state.getReg .x15 +
      (if BitVec.ult (state.getReg .x4 + cinProd state) (cinProd state) then (1 : BitVec 64) else 0) ∧
    (cinEnd state).getReg .x5 = state.getReg .x5 + -8#64 ∧
    (cinEnd state).getReg .x8 = state.getReg .x8 + 8#64 ∧
    (∀ address, (cinEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x13 → reg ≠ .x15 →
      (cinEnd state).getReg reg = state.getReg reg) := by
  simp only [cinEnd, cinInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext8, extm8,
    BitVec.add_zero, reg_zero, cinProd]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  all_goals try (intro reg h4 h5 h6 h8 h13 h15; cases reg <;> simp_all [reg_zero]; done)

theorem run_cin1 (state : State) (dest i j : Nat) (hd : dest < 288) (hi : 16 + 8 * i + 8 ≤ 4096)
    (hj : 16 + 8 * j + 8 ≤ 4096)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1856))
    (r5 : state.getReg .x5 = qAddr dest i) (r8 : state.getReg .x8 = dAddr j) :
    Runs Program.image state (cinEnd state) 8 11 := by
  have h := run_pathPriced cinInstructions [1856,1857,1858,1859,1860,1861,1862,1863] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [cinInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · refine load_valid _ _ _ _ dest (16 + 8 * i) hd (by omega) hi ?_
        simp [cinInstructions, r5, ext0', qAddr]
      · refine load_valid _ _ _ _ 281 (16 + 8 * j) (by decide) (by omega) hj ?_
        simp [cinInstructions, execInstrBr, reg_pc, reg_set, r8, ext0', dAddr]
      all_goals rfl)
  exact h

theorem dAddr_ne (x y : Nat) (hx : 16 + 8 * x ≤ 4096) (hy : 16 + 8 * y ≤ 4096) (h : x ≠ y) : dAddr x ≠ dAddr y :=
  wordAddress_ne 281 _ _ (by decide) hx hy (by omega)

theorem qAddr_ne (dest x y : Nat) (hd : dest < 288) (hx : 16 + 8 * x ≤ 4096) (hy : 16 + 8 * y ≤ 4096)
    (h : x ≠ y) : qAddr dest x ≠ qAddr dest y :=
  wordAddress_ne dest _ _ hd hx hy (by omega)

theorem dAddr_succ (x : Nat) : dAddr x + 8#64 = dAddr (x + 1) := by
  unfold dAddr; rw [wordAddress_add]; congr 1

theorem prod_ofNat (a b : Nat) (ha : a < ExactDivMath.B) (hb : b < ExactDivMath.B) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) ∧ a * b < 2 ^ 64 := by
  refine ⟨by rw [BitVec.ofNat_mul], ?_⟩
  have hB : ExactDivMath.B = 2 ^ 32 := ExactDivMath.B_eq
  have h1 : a ≤ 2 ^ 32 - 1 := by omega
  have h2 : b ≤ 2 ^ 32 - 1 := by omega
  have := Nat.mul_le_mul h1 h2
  have : (2 ^ 32 - 1) * (2 ^ 32 - 1) < 2 ^ 64 := by norm_num
  omega

open ExactDivMath in
theorem run_cin (Df qd : ℕ → ℕ) (dest c m carry : ℕ) (hd : dest < 280) (hc : 16 + 8 * c + 8 ≤ 4096)
    (hm : m ≤ c) (hm2 : m < 256) (hD : ∀ j, Df j < B) (hq : ∀ j, qd j < B) (hcarry : carry < 2 ^ 72) :
    ∀ (count i : ℕ) (state : State), i + count = m → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 1856) →
      state.getReg .x5 = qAddr dest (c - 1 - i) → state.getReg .x8 = dAddr (i + 1) →
      state.getReg .x9 = dAddr (m + 1) →
      state.getReg .x4 = BitVec.ofNat 64 (carry + colTerms Df qd c i) →
      state.getReg .x15 = BitVec.ofNat 64 ((carry + colTerms Df qd c i) / 2 ^ 64) →
      (∀ x < c, state.getMem (qAddr dest x) = BitVec.ofNat 64 (qd x)) →
      (∀ x, x ≤ m → state.getMem (dAddr x) = BitVec.ofNat 64 (Df x)) →
      ∃ finish steps, Runs Program.image state finish steps (12 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 1865) ∧
        finish.getReg .x4 = BitVec.ofNat 64 (carry + colTerms Df qd c m) ∧
        finish.getReg .x15 = BitVec.ofNat 64 ((carry + colTerms Df qd c m) / 2 ^ 64) ∧
        (∀ address, finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x13 → reg ≠ .x15 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro i state _ h; omega
  | succ count ih =>
    intro i state total _ pc r5 r8 r9 r4 r15 memQ memD
    have f1 := cinEnd_fields state pc
    have run1 := run_cin1 state dest (c - 1 - i) (i + 1) (by omega) (by omega) (by omega) pc r5 r8
    let s1 := cinEnd state
    have regs1 := f1.2.2.2.2.2.2
    set p := qd (c - (i + 1)) * Df (i + 1) with hp
    have prod := prod_ofNat (qd (c - (i + 1))) (Df (i + 1)) (hq _) (hD _)
    have cp : cinProd state = BitVec.ofNat 64 p := by
      unfold cinProd
      rw [r5, r8, memQ _ (by omega), memD _ (by omega), show c - 1 - i = c - (i + 1) by omega, prod.1]
    have bnd := colTerms_bound Df qd c hD hq i
    have hB : B = 2 ^ 32 := B_eq
    have hV : carry + colTerms Df qd c i < 2 ^ 120 := by
      have : i * ((B - 1) * (B - 1)) ≤ 256 * (2 ^ 64) := by
        rw [hB]; exact Nat.mul_le_mul (by omega) (by norm_num)
      omega
    have acc := acc_step _ p prod.2 hV
    have next : carry + colTerms Df qd c (i + 1) = carry + colTerms Df qd c i + p := by
      simp only [colTerms, hp]; ring
    have x4 : s1.getReg .x4 = BitVec.ofNat 64 (carry + colTerms Df qd c (i + 1)) := by
      rw [f1.2.1, cp, r4, acc.1, next]
    have x15 : s1.getReg .x15 = BitVec.ofNat 64 ((carry + colTerms Df qd c (i + 1)) / 2 ^ 64) := by
      rw [f1.2.2.1, cp, r4, r15, acc.1, acc.2, next]
    have x8 : s1.getReg .x8 = dAddr (i + 2) := by rw [f1.2.2.2.2.1, r8, dAddr_succ]
    have x9 : s1.getReg .x9 = dAddr (m + 1) := by
      rw [regs1 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r9]
    have pc1 := f1.1
    by_cases last : count = 0
    · subst last
      have same : s1.getReg .x8 = s1.getReg .x9 := by rw [x8, x9, show i + 2 = m + 1 by omega]
      have run2 := run_bne_fall s1 1864 .x8 .x9 _ pc1 (by decide) rfl same
      refine ⟨_, _, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, x4, show i + 1 = m by omega]
      · rw [reg_pc, x15, show i + 1 = m by omega]
      · intro address; rw [mem_pc, f1.2.2.2.2.2.1]
      · intro reg h4 h5 h6 h8 h13 h15
        rw [reg_pc, regs1 reg h4 h5 h6 h8 h13 h15]
    · have different : s1.getReg .x8 ≠ s1.getReg .x9 := by
        rw [x8, x9]; exact dAddr_ne _ _ (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1 1864 .x8 .x9 _ pc1 (by decide) rfl different
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-32)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1856) := by
        show (cinEnd state).pc + signExtend13 (BitVec.ofInt 13 (-32)) = _
        rw [pc1]; decide
      have x5 : s1.getReg .x5 = qAddr dest (c - 1 - (i + 1)) := by
        rw [f1.2.2.2.1, r5, show c - 1 - i = c - 1 - (i + 1) + 1 by omega, qAddr_pred]
      obtain ⟨finish, steps, run3, p3, y4, y15, mem3, regs3⟩ :=
        ih (i + 1) s2 (by omega) (by omega) pc2 (by rw [reg_pc, x5]) (by rw [reg_pc, x8])
          (by rw [reg_pc, x9]) (by rw [reg_pc, x4]) (by rw [reg_pc, x15])
          (by intro x hx; rw [mem_pc, f1.2.2.2.2.2.1, memQ x hx])
          (by intro x hx; rw [mem_pc, f1.2.2.2.2.2.1, memD x hx])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 11 + 1 + 12 * count = 12 * (count + 1) by ring] at run
      refine ⟨finish, _, run, p3, y4, y15, ?_, ?_⟩
      · intro address; rw [mem3, mem_pc, f1.2.2.2.2.2.1]
      · intro reg h4 h5 h6 h8 h13 h15
        rw [regs3 reg h4 h5 h6 h8 h13 h15, reg_pc, regs1 reg h4 h5 h6 h8 h13 h15]

/-! ### Column prefix: head and inner products -/

open ExactDivMath in
theorem run_cpre (Df qd : ℕ → ℕ) (dest c m carry : ℕ) (hd : dest < 280) (hc : 16 + 8 * c + 8 ≤ 4096)
    (hm : m ≤ c) (hm2 : m < 256) (hD : ∀ j, Df j < B) (hq : ∀ j, qd j < B) (hcarry : carry < 2 ^ 64)
    (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1851))
    (r14 : state.getReg .x14 = qAddr dest c) (r9 : state.getReg .x9 = dAddr (m + 1))
    (r4 : state.getReg .x4 = BitVec.ofNat 64 carry)
    (memQ : ∀ x < c, state.getMem (qAddr dest x) = BitVec.ofNat 64 (qd x))
    (memD : ∀ x, x ≤ m → state.getMem (dAddr x) = BitVec.ofNat 64 (Df x)) :
    ∃ finish steps, Runs Program.image state finish steps (5 + 12 * m) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 1865) ∧
      finish.getReg .x4 = BitVec.ofNat 64 (carry + colTerms Df qd c m) ∧
      finish.getReg .x15 = BitVec.ofNat 64 ((carry + colTerms Df qd c m) / 2 ^ 64) ∧
      (∀ address, finish.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x13 → reg ≠ .x15 →
        finish.getReg reg = state.getReg reg) := by
  have f0 := cheadEnd_fields state pc
  have run0 := run_chead state pc
  let s0 := cheadEnd state
  have regs0 := f0.2.2.2.2.2
  have x9 : s0.getReg .x9 = dAddr (m + 1) := by
    rw [regs0 .x9 (by decide) (by decide) (by decide), r9]
  have x4 : s0.getReg .x4 = BitVec.ofNat 64 carry := by
    rw [regs0 .x4 (by decide) (by decide) (by decide), r4]
  by_cases m0 : m = 0
  · subst m0
    have same : s0.getReg .x8 = s0.getReg .x9 := by rw [f0.2.2.2.1, x9]
    have run1 := run_beq_taken s0 1855 .x8 .x9 _ f0.1 (by decide) rfl same
    refine ⟨_, _, run0.thenDo run1, ?_, ?_, ?_, ?_, ?_⟩
    · show s0.pc + signExtend13 40 = _
      rw [f0.1]; decide
    · rw [reg_pc, x4]; simp [colTerms]
    · rw [reg_pc, f0.2.1]; simp only [colTerms, Nat.add_zero]
      rw [Nat.div_eq_of_lt hcarry]
    · intro address; rw [mem_pc, f0.2.2.2.2.1]
    · intro reg h4 h5 h6 h8 h13 h15
      rw [reg_pc, regs0 reg h5 h8 h15]
  · have different : s0.getReg .x8 ≠ s0.getReg .x9 := by
      rw [f0.2.2.2.1, x9]; exact dAddr_ne _ _ (by omega) (by omega) (by omega)
    have run1 := run_beq_fall s0 1855 .x8 .x9 _ f0.1 (by decide) rfl different
    let s1 := s0.setPC (BitVec.ofNat 64 (4096 + 4 * (1855 + 1)))
    obtain ⟨finish, steps, run2, p2, y4, y15, mem2, regs2⟩ :=
      run_cin Df qd dest c m carry hd hc hm hm2 hD hq (by omega) m 0 s1 (by omega) (by omega) rfl
        (by
          have e : qAddr dest c = qAddr dest (c - 1 - 0 + 1) := by congr 1; omega
          rw [reg_pc, f0.2.2.1, r14, e, qAddr_pred])
        (by rw [reg_pc, f0.2.2.2.1])
        (by rw [reg_pc, x9])
        (by rw [reg_pc, x4]; simp [colTerms])
        (by rw [reg_pc, f0.2.1]; simp only [colTerms, Nat.add_zero]; rw [Nat.div_eq_of_lt hcarry])
        (by intro x hx; rw [mem_pc, f0.2.2.2.2.1, memQ x hx])
        (by intro x hx; rw [mem_pc, f0.2.2.2.2.1, memD x hx])
    have run := (run0.thenDo run1).thenDo run2
    rw [show 4 + 1 + 12 * m = 5 + 12 * m by ring] at run
    refine ⟨finish, _, run, p2, y4, y15, ?_, ?_⟩
    · intro address; rw [mem2, mem_pc, f0.2.2.2.2.1]
    · intro reg h4 h5 h6 h8 h13 h15
      rw [regs2 reg h4 h5 h6 h8 h13 h15, reg_pc, regs0 reg h5 h8 h15]

/-! ### Column tail: quotient digit, carry, and loop control -/

def ctailInstructions : List Instr :=
  [.SUB .x13 .x14 .x10, .LUI .x6 536, .ADD .x13 .x13 .x6, .LD .x13 .x13 0, .SUB .x13 .x13 .x4,
   .MUL .x13 .x13 .x7, .AND .x13 .x13 .x3, .SD .x14 .x13 0, .MUL .x13 .x13 .x11, .ADD .x4 .x4 .x13,
   .SLTU .x13 .x4 .x13, .ADD .x15 .x15 .x13, .SRLI .x4 .x4 32, .SLLI .x15 .x15 32, .ADD .x4 .x4 .x15,
   .ADDI .x14 .x14 8]
def ctailEnd (state : State) : State := ctailInstructions.foldl execInstrBr state

def tailR (state : State) : BitVec 64 := state.getReg .x14 - state.getReg .x10 + 0x218000#64
def tailQ (state : State) : BitVec 64 :=
  ((state.getMem (tailR state) - state.getReg .x4) * state.getReg .x7) &&& state.getReg .x3
def tailP (state : State) : BitVec 64 := tailQ state * state.getReg .x11

theorem ctailEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1865)) :
    (ctailEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1881) ∧
    (ctailEnd state).getReg .x4 = (state.getReg .x4 + tailP state) >>> (32 : BitVec 6).toNat +
      (state.getReg .x15 + (if BitVec.ult (state.getReg .x4 + tailP state) (tailP state) then
        (1 : BitVec 64) else 0)) <<< (32 : BitVec 6).toNat ∧
    (ctailEnd state).getReg .x14 = state.getReg .x14 + 8#64 ∧
    (∀ address, (ctailEnd state).getMem address =
      if address = state.getReg .x14 then tailQ state else state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
      (ctailEnd state).getReg reg = state.getReg reg) := by
  simp only [ctailEnd, ctailInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, reduceCtorEq,
    ↓reduceIte, pc, ext0, ext8, lui536, BitVec.add_zero, reg_zero, tailP, tailQ, tailR]
  refine ⟨?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  all_goals try (intro reg h4 h6 h13 h14 h15; cases reg <;> simp_all [reg_zero]; done)

theorem tailR_eq (dest c : Nat) : qAddr dest c - workSlot dest + 0x218000#64 = rAddr c := by
  unfold qAddr rAddr wordAddress
  rw [slot280]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := (workSlot dest).isLt
  omega

theorem run_ctail (state : State) (dest c : Nat) (hd : dest < 288) (hc : 16 + 8 * c + 8 ≤ 4096)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1865))
    (r10 : state.getReg .x10 = workSlot dest) (r14 : state.getReg .x14 = qAddr dest c) :
    Runs Program.image state (ctailEnd state) 16 22 := by
  have h := run_pathPriced ctailInstructions
    [1865,1866,1867,1868,1869,1870,1871,1872,1873,1874,1875,1876,1877,1878,1879,1880] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [ctailInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · rfl
      · rfl
      · rfl
      · refine load_valid _ _ _ _ 280 (16 + 8 * c) (by decide) (by omega) hc ?_
        simp only [ctailInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, ext0', BitVec.add_zero, r10, r14, lui536]
        rw [ext0, BitVec.add_zero]; exact tailR_eq dest c
      · rfl
      · rfl
      · rfl
      · refine store_valid _ _ _ _ dest (16 + 8 * c) hd (by omega) hc ?_
        simp [ctailInstructions, execInstrBr, reg_pc, reg_set, r14, ext0', qAddr]
      all_goals rfl)
  exact h

def hnInstructions : List Instr := [.LUI .x6 536, .LD .x6 .x6 0]
def hnEnd (state : State) : State := hnInstructions.foldl execInstrBr state

theorem hnEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1883)) :
    (hnEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1885) ∧
    (hnEnd state).getReg .x6 = state.getMem (workSlot 280) ∧
    (∀ address, (hnEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x6 → (hnEnd state).getReg reg = state.getReg reg) := by
  simp only [hnEnd, hnInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, lui536,
    BitVec.add_zero, reg_zero, slot280]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  all_goals try (intro reg h6; cases reg <;> simp_all [reg_zero]; done)

theorem run_hn (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1883)) :
    Runs Program.image state (hnEnd state) 2 2 := by
  have h := run_pathPriced hnInstructions [1883,1884] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [hnInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · rfl
      · refine load_valid _ _ _ _ 280 0 (by decide) (by decide) (by decide) ?_
        simp [hnInstructions, execInstrBr, reg_pc, reg_set, ext0', lui536, wordAddress, slot280])
  exact h

/-! ### One column -/

def colStep (E c : Nat) : Nat := 32 + 12 * min c (E - 1)

theorem run_addi_one (state : State) (index : Nat) (rd rs : Reg) (imm : BitVec 12)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index)) (bounded : index < 2 ^ 40)
    (decoded : (Program.image.code[index]?).bind decodeInstruction = some (.base (.ADDI rd rs imm))) :
    Runs Program.image state (execInstrBr state (.ADDI rd rs imm)) 1 1 :=
  Runs.ordinary (fetch_of_code _ state index _ bounded pc decoded) rfl

open ExactDivMath in
theorem run_column (Df Rf : ℕ → ℕ) (E Q dest : ℕ) (inv : BitVec 64) (hd : dest < 280)
    (hQ : 16 + 8 * Q + 8 ≤ 4096) (hE1 : 1 ≤ E) (hE : E ≤ 256)
    (hD : ∀ j, Df j < B) (hR : ∀ j, Rf j < B) (hDE : ∀ i, E ≤ i → Df i = 0)
    (hinv : Df 0 * inv.toNat % B = 1) (c : ℕ) (hc : c < Q) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1851))
    (r3 : state.getReg .x3 = mask32) (r7 : state.getReg .x7 = inv)
    (r10 : state.getReg .x10 = workSlot dest) (r11 : state.getReg .x11 = BitVec.ofNat 64 (Df 0))
    (r12 : state.getReg .x12 = dAddr E) (r9 : state.getReg .x9 = dAddr (min c (E - 1) + 1))
    (r14 : state.getReg .x14 = qAddr dest c)
    (r4 : state.getReg .x4 = BitVec.ofNat 64 (colRun Df E inv.toNat Rf c).2)
    (m280 : state.getMem (workSlot 280) = qAddr dest Q)
    (memR : ∀ x < Q, state.getMem (rAddr x) = BitVec.ofNat 64 (Rf x))
    (memD : ∀ x < E, state.getMem (dAddr x) = BitVec.ofNat 64 (Df x))
    (memQ : ∀ x < c, state.getMem (qAddr dest x) = BitVec.ofNat 64 ((colRun Df E inv.toNat Rf c).1 x)) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles + 1 ≤ colStep E c ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 1885) ∧
      finish.getReg .x9 = dAddr (min (c + 1) (E - 1) + 1) ∧
      finish.getReg .x14 = qAddr dest (c + 1) ∧
      finish.getReg .x6 = qAddr dest Q ∧
      finish.getReg .x4 = BitVec.ofNat 64 (colRun Df E inv.toNat Rf (c + 1)).2 ∧
      finish.getMem (qAddr dest c) = BitVec.ofNat 64 ((colRun Df E inv.toNat Rf (c + 1)).1 c) ∧
      (∀ address, address ≠ qAddr dest c → finish.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x14 →
        reg ≠ .x15 → finish.getReg reg = state.getReg reg) := by
  obtain ⟨digits, _, _, cbound⟩ := colRun_spec Df E inv.toNat Rf hD hR hDE hE1 hinv c
  set qd := (colRun Df E inv.toNat Rf c).1 with hqd
  set carry := (colRun Df E inv.toNat Rf c).2 with hcarry
  set m := min c (E - 1) with hm
  have hB : B = 2 ^ 32 := B_eq
  have cb : carry < 2 ^ 40 := by
    have : E * B ≤ 256 * 2 ^ 32 := by rw [hB]; exact Nat.mul_le_mul hE (le_refl _)
    omega
  have hdest : dest < 288 := by omega
  -- prefix
  obtain ⟨s1, steps1, run1, p1, x4a, x15a, mem1, regs1⟩ :=
    run_cpre Df qd dest c m carry hd (by omega) (by omega) (by omega) hD digits (by omega) state pc r14
      r9 r4 memQ (by intro x hx; exact memD x (by omega))
  set S := carry + colTerms Df qd c m with hS
  have Sb : S < 2 ^ 73 := by
    have bnd := colTerms_bound Df qd c hD digits m
    have : m * ((B - 1) * (B - 1)) ≤ 256 * (2 ^ 64) := by
      rw [hB]; exact Nat.mul_le_mul (by omega) (by norm_num)
    omega
  have keep1 : ∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x13 → reg ≠ .x15 →
      s1.getReg reg = state.getReg reg := regs1
  -- tail
  have f2 := ctailEnd_fields s1 p1
  have run2 := run_ctail s1 dest c hdest (by omega) p1
    (by rw [keep1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r10])
    (by rw [keep1 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r14])
  let s2 := ctailEnd s1
  set q := (Rf c + B - S % B) % B * inv.toNat % B with hq
  have qb : q < B := Nat.mod_lt _ B_pos
  have tr : tailR s1 = rAddr c := by
    unfold tailR
    rw [keep1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r10,
      keep1 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r14, tailR_eq]
  have tq : tailQ s1 = BitVec.ofNat 64 q := by
    unfold tailQ
    rw [tr, mem1, memR c hc, x4a,
      keep1 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r7,
      keep1 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r3]
    exact qdigit_eq _ _ _ (by rw [← hB]; exact hR c)
  have pr := prod_ofNat q (Df 0) qb (hD 0)
  have tp : tailP s1 = BitVec.ofNat 64 (q * Df 0) := by
    unfold tailP
    rw [tq, keep1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r11, pr.1]
  have acc := acc_step S (q * Df 0) pr.2 (by omega)
  have newCarry : s2.getReg .x4 = BitVec.ofNat 64 (colRun Df E inv.toNat Rf (c + 1)).2 := by
    rw [f2.2.1, tp, x4a, x15a, acc.1, acc.2]
    rw [carry_shift _ (by omega)]
    show _ = BitVec.ofNat 64 ((S + q * Df 0) / B)
    rw [hB]
  have newDigit : (colRun Df E inv.toNat Rf (c + 1)).1 c = q := by
    show (Function.update qd c q) c = q
    rw [Function.update_self]
  have x14b : s2.getReg .x14 = qAddr dest (c + 1) := by
    rw [f2.2.2.1, keep1 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r14]
    unfold qAddr; rw [wordAddress_add]; congr 1
  have keep2 : ∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x13 → reg ≠ .x14 →
      reg ≠ .x15 → s2.getReg reg = state.getReg reg := by
    intro reg h4 h5 h6 h8 h13 h14 h15
    rw [f2.2.2.2.2 reg h4 h6 h13 h14 h15, keep1 reg h4 h5 h6 h8 h13 h15]
  have mem2 : ∀ address, s2.getMem address =
      if address = qAddr dest c then BitVec.ofNat 64 q else state.getMem address := by
    intro address
    rw [f2.2.2.2.1, keep1 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r14, tq,
      mem1]
  have pc2 := f2.1
  have x9s : s2.getReg .x9 = dAddr (m + 1) := by
    rw [keep2 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r9]
  have x12s : s2.getReg .x12 = dAddr E := by
    rw [keep2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r12]
  -- the dLim update: reach 1883 with x9 = dAddr (min (c+1) (E-1) + 1)
  have mid : ∃ s3 steps3 cycles3, Runs Program.image s2 s3 steps3 cycles3 ∧ cycles3 ≤ 2 ∧
      s3.pc = BitVec.ofNat 64 (4096 + 4 * 1883) ∧ s3.getReg .x9 = dAddr (min (c + 1) (E - 1) + 1) ∧
      (∀ reg, reg ≠ .x9 → s3.getReg reg = s2.getReg reg) ∧ (∀ address, s3.getMem address = s2.getMem address) := by
    by_cases full : m + 1 = E
    · have same : s2.getReg .x9 = s2.getReg .x12 := by rw [x9s, x12s, full]
      have r := run_beq_taken s2 1881 .x9 .x12 _ pc2 (by decide) rfl same
      refine ⟨_, _, _, r, by omega, ?_, ?_, ?_, ?_⟩
      · show s2.pc + signExtend13 8 = _
        rw [pc2]; decide
      · rw [reg_pc, x9s]; congr 2; omega
      · intro reg _; rw [reg_pc]
      · intro address; rw [mem_pc]
    · have different : s2.getReg .x9 ≠ s2.getReg .x12 := by
        rw [x9s, x12s]; exact dAddr_ne _ _ (by omega) (by omega) full
      have r := run_beq_fall s2 1881 .x9 .x12 _ pc2 (by decide) rfl different
      let t := s2.setPC (BitVec.ofNat 64 (4096 + 4 * (1881 + 1)))
      have r' := run_addi_one t 1882 .x9 .x9 8 rfl (by decide) rfl
      refine ⟨_, _, _, r.thenDo r', by omega, ?_, ?_, ?_, ?_⟩
      · show t.pc + 4#64 = _; rfl
      · show (t.setReg .x9 (t.getReg .x9 + signExtend12 8)).getReg .x9 = _
        rw [reg_set, if_neg (by decide), if_pos rfl, reg_pc, x9s, ext8, dAddr_succ]
        congr 2; omega
      · intro reg h
        show (t.setReg .x9 (t.getReg .x9 + signExtend12 8)).getReg reg = _
        rw [reg_set]; split
        · subst_vars; rfl
        · first | (rw [if_neg h, reg_pc]) | rw [reg_pc]
      · intro address; rfl
  obtain ⟨s3, steps3, cycles3, run3, c3, pc3, x9c, keep3, mem3⟩ := mid
  have f4 := hnEnd_fields s3 pc3
  have run4 := run_hn s3 pc3
  have ne280 : workSlot 280 ≠ qAddr dest c := by
    have h := slots_ne 280 dest 0 (16 + 8 * c) (by decide) hdest (by decide) (by omega) (by omega)
    simpa [wordAddress, qAddr] using h
  have run := ((run1.thenDo run2).thenDo run3).thenDo run4
  refine ⟨_, _, _, run, ?_, f4.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold colStep; omega
  · rw [f4.2.2.2 .x9 (by decide), x9c]
  · rw [f4.2.2.2 .x14 (by decide), keep3 .x14 (by decide), x14b]
  · rw [f4.2.1, mem3, mem2, if_neg ne280, m280]
  · rw [f4.2.2.2 .x4 (by decide), keep3 .x4 (by decide), newCarry]
  · rw [f4.2.2.1, mem3, mem2, if_pos rfl, newDigit]
  · intro address h; rw [f4.2.2.1, mem3, mem2, if_neg h]
  · intro reg h4 h5 h6 h8 h9 h13 h14 h15
    rw [f4.2.2.2 reg h6, keep3 reg h9, keep2 reg h4 h5 h6 h8 h13 h14 h15]

/-! ### The column loop -/

def colCycles (E : Nat) : Nat → Nat → Nat
  | _, 0 => 1
  | c, n + 1 => colStep E c + colCycles E (c + 1) n

open ExactDivMath in
theorem run_columns (Df Rf : ℕ → ℕ) (E Q dest : ℕ) (inv : BitVec 64) (hd : dest < 280)
    (hQ : 16 + 8 * Q + 8 ≤ 4096) (hE1 : 1 ≤ E) (hE : E ≤ 256)
    (hD : ∀ j, Df j < B) (hR : ∀ j, Rf j < B) (hDE : ∀ i, E ≤ i → Df i = 0)
    (hinv : Df 0 * inv.toNat % B = 1) :
    ∀ (count c : ℕ) (state : State), c + count = Q → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 1851) →
      state.getReg .x3 = mask32 → state.getReg .x7 = inv →
      state.getReg .x10 = workSlot dest → state.getReg .x11 = BitVec.ofNat 64 (Df 0) →
      state.getReg .x12 = dAddr E → state.getReg .x9 = dAddr (min c (E - 1) + 1) →
      state.getReg .x14 = qAddr dest c →
      state.getReg .x4 = BitVec.ofNat 64 (colRun Df E inv.toNat Rf c).2 →
      state.getMem (workSlot 280) = qAddr dest Q →
      (∀ x < Q, state.getMem (rAddr x) = BitVec.ofNat 64 (Rf x)) →
      (∀ x < E, state.getMem (dAddr x) = BitVec.ofNat 64 (Df x)) →
      (∀ x < c, state.getMem (qAddr dest x) = BitVec.ofNat 64 ((colRun Df E inv.toNat Rf c).1 x)) →
      ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ colCycles E c count ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 1487) ∧
        finish.getReg .x14 = qAddr dest Q ∧
        (∀ x < Q, finish.getMem (qAddr dest x) = BitVec.ofNat 64 ((colRun Df E inv.toNat Rf Q).1 x)) ∧
        (∀ address, (∀ x, c ≤ x → x < Q → address ≠ qAddr dest x) →
          finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x14 →
          reg ≠ .x15 → finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro c state _ h; omega
  | succ count ih =>
    intro c state total _ pc r3 r7 r10 r11 r12 r9 r14 r4 m280 memR memD memQ
    have hdest : dest < 288 := by omega
    obtain ⟨s1, steps1, cycles1, run1, cb1, pc1, x9, x14, x6, x4, qc, frame1, keep1⟩ :=
      run_column Df Rf E Q dest inv hd hQ hE1 hE hD hR hDE hinv c (by omega) state pc r3 r7 r10 r11 r12 r9
        r14 r4 m280 memR memD memQ
    have memQ1 : ∀ x < c + 1, s1.getMem (qAddr dest x) =
        BitVec.ofNat 64 ((colRun Df E inv.toNat Rf (c + 1)).1 x) := by
      intro x hx
      by_cases hxc : x = c
      · subst hxc; exact qc
      · rw [frame1 _ (qAddr_ne dest x c hdest (by omega) (by omega) hxc), memQ x (by omega)]
        show _ = BitVec.ofNat 64 (Function.update (colRun Df E inv.toNat Rf c).1 c _ x)
        rw [Function.update_of_ne hxc]
    have qne : ∀ x, 16 + 8 * x < 4096 → qAddr dest c ≠ rAddr x := fun x hx =>
      slots_ne dest 280 _ _ hdest (by decide) (by omega) hx (by omega)
    have qneD : ∀ x, 16 + 8 * x < 4096 → qAddr dest c ≠ dAddr x := fun x hx =>
      slots_ne dest 281 _ _ hdest (by decide) (by omega) hx (by omega)
    have k := fun reg (h : reg ∈ [Reg.x3, .x7, .x10, .x11, .x12]) =>
      keep1 reg (by simp at h; rcases h with h | h | h | h | h <;> subst h <;> decide)
        (by simp at h; rcases h with h | h | h | h | h <;> subst h <;> decide)
        (by simp at h; rcases h with h | h | h | h | h <;> subst h <;> decide)
        (by simp at h; rcases h with h | h | h | h | h <;> subst h <;> decide)
        (by simp at h; rcases h with h | h | h | h | h <;> subst h <;> decide)
        (by simp at h; rcases h with h | h | h | h | h <;> subst h <;> decide)
        (by simp at h; rcases h with h | h | h | h | h <;> subst h <;> decide)
        (by simp at h; rcases h with h | h | h | h | h <;> subst h <;> decide)
    by_cases last : count = 0
    · subst last
      have same : s1.getReg .x14 = s1.getReg .x6 := by rw [x14, x6, show c + 1 = Q by omega]
      have run2 := run_bne_fall s1 1885 .x14 .x6 _ pc1 (by decide) rfl same
      let s2 := s1.setPC (BitVec.ofNat 64 (4096 + 4 * (1885 + 1)))
      have run3 := run_jal0 s2 1886 (BitVec.ofInt 21 (-1596)) rfl (by decide) rfl
      refine ⟨_, _, _, (run1.thenDo run2).thenDo run3, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [colCycles]; omega
      · rw [jal0_pc, pc_set]; decide
      · rw [jal0_regs, reg_pc, x14, show c + 1 = Q by omega]
      · intro x hx
        rw [jal0_mem, mem_pc, show Q = c + 1 by omega]; exact memQ1 x (by omega)
      · intro address h
        rw [jal0_mem, mem_pc, frame1 address (h c (le_refl _) (by omega))]
      · intro reg h4 h5 h6 h8 h9 h13 h14 h15
        rw [jal0_regs, reg_pc, keep1 reg h4 h5 h6 h8 h9 h13 h14 h15]
    · have different : s1.getReg .x14 ≠ s1.getReg .x6 := by
        rw [x14, x6]; exact qAddr_ne dest _ _ hdest (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1 1885 .x14 .x6 _ pc1 (by decide) rfl different
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-136)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1851) := by
        show s1.pc + signExtend13 (BitVec.ofInt 13 (-136)) = _
        rw [pc1]; decide
      obtain ⟨finish, steps3, cycles3, run3, cb3, p3, y14, yq, frame3, keep3⟩ :=
        ih (c + 1) s2 (by omega) (by omega) pc2
          (by rw [reg_pc, k .x3 (by simp), r3]) (by rw [reg_pc, k .x7 (by simp), r7])
          (by rw [reg_pc, k .x10 (by simp), r10]) (by rw [reg_pc, k .x11 (by simp), r11])
          (by rw [reg_pc, k .x12 (by simp), r12]) (by rw [reg_pc, x9]) (by rw [reg_pc, x14])
          (by rw [reg_pc, x4])
          (by
            have ne280 : workSlot 280 ≠ qAddr dest c := by
              have h := slots_ne 280 dest 0 (16 + 8 * c) (by decide) hdest (by decide) (by omega) (by omega)
              simpa [wordAddress, qAddr] using h
            rw [mem_pc, frame1 _ ne280, m280])
          (by intro x hx; rw [mem_pc, frame1 _ (qne x (by omega)).symm, memR x hx])
          (by intro x hx; rw [mem_pc, frame1 _ (qneD x (by omega)).symm, memD x hx])
          (by intro x hx; rw [mem_pc, memQ1 x hx])
      refine ⟨finish, _, _, (run1.thenDo run2).thenDo run3, ?_, p3, y14, yq, ?_, ?_⟩
      · simp only [colCycles]; omega
      · intro address h
        rw [frame3 address (fun x h1 h2 => h x (by omega) h2), mem_pc,
          frame1 address (h c (le_refl _) (by omega))]
      · intro reg h4 h5 h6 h8 h9 h13 h14 h15
        rw [keep3 reg h4 h5 h6 h8 h9 h13 h14 h15, reg_pc, keep1 reg h4 h5 h6 h8 h9 h13 h14 h15]

theorem colStep_mono {E E' : Nat} (h : E ≤ E') (c : Nat) : colStep E c ≤ colStep E' c := by
  unfold colStep
  have : min c (E - 1) ≤ min c (E' - 1) := by omega
  omega

theorem colCycles_monoE {E E' : Nat} (h : E ≤ E') : ∀ n c, colCycles E c n ≤ colCycles E' c n
  | 0, _ => le_refl _
  | n + 1, c => by
    simp only [colCycles]
    have := colStep_mono h c
    have := colCycles_monoE h n (c + 1)
    omega

theorem colCycles_succ (E : Nat) : ∀ n c, colCycles E c n ≤ colCycles E c (n + 1)
  | 0, c => by simp only [colCycles]; omega
  | n + 1, c => by
    simp only [colCycles] at *
    have := colCycles_succ E n (c + 1)
    simp only [colCycles] at this
    omega

theorem colCycles_monoN (E : Nat) {n n' : Nat} (h : n ≤ n') (c : Nat) : colCycles E c n ≤ colCycles E c n' := by
  induction n' with
  | zero => have : n = 0 := by omega
            subst this; exact le_refl _
  | succ n' ih =>
    rcases Nat.lt_or_eq_of_le h with h' | h'
    · exact (ih (by omega)).trans (colCycles_succ E n' c)
    · rw [h']

end HermiteSVP.RiscvCandidate.ExactDiv
