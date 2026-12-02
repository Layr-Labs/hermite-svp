import RiscvCandidate.MulWideBase

/-!
Machine segments of the 64-bit-word multiplication block `mul64` at image
indices 1626..1711.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ### Word lemmas -/

theorem shl3w (x : BitVec 64) : x <<< (3 : BitVec 6).toNat = x * 8#64 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl

theorem len_addr (base : BitVec 64) (L : Nat) (hL : L < 2 ^ 20) :
    (BitVec.ofNat 64 L <<< (3 : BitVec 6).toNat) + base + 16#64 = wordAddress base (16 + 8 * L) := by
  rw [shl3w]; unfold wordAddress
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem or_pack (lo hi : Nat) (hlo : lo < B) (hhi : hi < B) :
    BitVec.ofNat 64 lo ||| (BitVec.ofNat 64 hi <<< 32) = BitVec.ofNat 64 (lo + B * hi) := by
  have hB : B = 2 ^ 32 := rfl
  rw [hB] at hlo hhi ⊢
  have h2 : hi * 2 ^ 32 + lo < 2 ^ 64 := by
    have : hi * 2 ^ 32 ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
    omega
  have e1 : lo % 2 ^ 64 = lo := Nat.mod_eq_of_lt (by omega)
  have e2 : hi % 2 ^ 64 = hi := Nat.mod_eq_of_lt (by omega)
  have key : hi * 2 ^ 32 ||| lo = hi * 2 ^ 32 + lo := by
    have := Nat.shiftLeft_add_eq_or_of_lt hlo hi; rw [Nat.shiftLeft_eq] at this; exact this.symm
  have e3 : hi * 2 ^ 32 % 2 ^ 64 = hi * 2 ^ 32 := Nat.mod_eq_of_lt (a := hi * 2 ^ 32) (b := 2 ^ 64) (lt_of_le_of_lt (Nat.le_add_right _ _) h2)
  have e4 : (lo + 2 ^ 32 * hi) % 2 ^ 64 = lo + 2 ^ 32 * hi := Nat.mod_eq_of_lt (by rw [Nat.add_comm, Nat.mul_comm]; exact h2)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, e1, e2, Nat.shiftLeft_eq, e3, e4]
  rw [Nat.or_comm, key]; ring

/-- The masked high limb and the packed word. -/
theorem pack_word (lo hi : Nat) (g : BitVec 64) (valid : Bool) (hlo : lo < B) (hhi : hi < B)
    (hg : valid = true → g = BitVec.ofNat 64 hi) :
    BitVec.ofNat 64 lo ||| ((g &&& ((if valid then 0#64 else 1#64) + BitVec.allOnes 64)) <<< 32) =
      BitVec.ofNat 64 (lo + B * (if valid then hi else 0)) := by
  cases valid
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have : (1#64 + BitVec.allOnes 64) = 0#64 := by decide
    rw [this, BitVec.and_zero, BitVec.zero_shiftLeft, BitVec.or_zero, mul_zero, add_zero]
  · simp only [↓reduceIte, BitVec.zero_add, BitVec.and_allOnes]
    rw [hg rfl, or_pack lo hi hlo hhi]

theorem mulhu_toNat (a b : BitVec 64) : (rv64_mulhu a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  unfold rv64_mulhu
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.mod_eq_of_lt (a := b.toNat) (by omega)]
  have hp : a.toNat * b.toNat < 2 ^ 128 := by
    calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := by norm_num
  rw [Nat.mod_eq_of_lt hp, Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  exact Nat.div_lt_of_lt_mul (by simpa [pow_add] using hp)

/-- One multiply-accumulate step of the inner loop. -/
theorem mac_word (a b t c : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (ht : t < 2 ^ 64) (hc : c < 2 ^ 64) :
    let p := BitVec.ofNat 64 a * BitVec.ofNat 64 b
    let h := rv64_mulhu (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)
    let s1 := p + BitVec.ofNat 64 t
    let c1 := if BitVec.ult s1 (BitVec.ofNat 64 t) then 1#64 else 0#64
    let s2 := s1 + BitVec.ofNat 64 c
    let c2 := if BitVec.ult s2 (BitVec.ofNat 64 c) then 1#64 else 0#64
    s2 = BitVec.ofNat 64 ((t + a * b + c) % 2 ^ 64) ∧
      h + c1 + c2 = BitVec.ofNat 64 ((t + a * b + c) / 2 ^ 64) := by
  intro p h s1 c1 s2 c2
  have pv : p.toNat = a * b % 2 ^ 64 := by
    simp only [p, BitVec.toNat_mul, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hv : h.toNat = a * b / 2 ^ 64 := by
    simp only [h, mulhu_toNat, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have big : a * b ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have s1v : s1.toNat = (a * b % 2 ^ 64 + t) % 2 ^ 64 := by
    simp only [s1, BitVec.toNat_add, pv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
  have s2v : s2.toNat = ((a * b % 2 ^ 64 + t) % 2 ^ 64 + c) % 2 ^ 64 := by
    simp only [s2, BitVec.toNat_add, s1v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  generalize a * b = X at pv hv big s1v s2v ⊢
  have c1v : c1.toNat = if X % 2 ^ 64 + t ≥ 2 ^ 64 then 1 else 0 := by
    simp only [c1, BitVec.ult, s1v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
    by_cases hh : X % 2 ^ 64 + t ≥ 2 ^ 64
    · rw [if_pos hh, if_pos (by simp only [decide_eq_true_eq]; omega)]; rfl
    · rw [if_neg hh, if_neg (by simp only [decide_eq_true_eq]; omega)]; rfl
  have c2v : c2.toNat = if (X % 2 ^ 64 + t) % 2 ^ 64 + c ≥ 2 ^ 64 then 1 else 0 := by
    simp only [c2, BitVec.ult, s2v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
    by_cases hh : (X % 2 ^ 64 + t) % 2 ^ 64 + c ≥ 2 ^ 64
    · rw [if_pos hh, if_pos (by simp only [decide_eq_true_eq]; omega)]; rfl
    · rw [if_neg hh, if_neg (by simp only [decide_eq_true_eq]; omega)]; rfl
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [s2v, BitVec.toNat_ofNat]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, hv, c1v, c2v, BitVec.toNat_ofNat]
    split <;> split <;> omega

theorem unpack_lo (v : Nat) (hv : v < W) :
    BitVec.ofNat 64 v &&& (BitVec.allOnes 64 >>> 32) = BitVec.ofNat 64 (v % B) := by
  apply BitVec.eq_of_toNat_eq
  have hB : B = 2 ^ 32 := rfl
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_allOnes, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.shiftRight_eq_div_pow]
  rw [show (2 ^ 64 - 1) / 2 ^ 32 = 2 ^ 32 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, hB]
  exact (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) hv)).symm

theorem unpack_hi (v : Nat) (hv : v < W) :
    BitVec.ofNat 64 v >>> 32 = BitVec.ofNat 64 (v / B) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
    Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hv)).symm

/-! ### Addresses -/

def pA (D : BitVec 64) (w : Nat) : BitVec 64 := wordAddress D (16 + 16 * w)
def bA (D : BitVec 64) (w : Nat) : BitVec 64 := wordAddress D (24 + 16 * w)
def limbA (base : BitVec 64) (k : Nat) : BitVec 64 := wordAddress base (16 + 8 * k)

/-! ### Entry and the zero result -/

def entryInstructions : List Instr := [.LD .x13 .x11 8, .LD .x14 .x12 8]
def entryEnd (state : State) : State := entryInstructions.foldl execInstrBr state

theorem entryEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1626)) :
    (entryEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1628) ∧
    (entryEnd state).getReg .x13 = state.getMem (state.getReg .x11 + 8#64) ∧
    (entryEnd state).getReg .x14 = state.getMem (state.getReg .x12 + 8#64) ∧
    (∀ address, (entryEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x13 → reg ≠ .x14 → (entryEnd state).getReg reg = state.getReg reg) := by
  simp only [entryEnd, entryInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext8]
  refine ⟨by bv_omega, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg h13 h14; cases reg <;> simp_all [reg_zero]

theorem run_entry (state : State) (X Y : BitVec 64) (sX : SlotSafe X) (sY : SlotSafe Y)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1626))
    (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y) :
    Runs Program.image state (entryEnd state) 2 2 := by
  apply run_path entryInstructions [1626, 1627] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [entryInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact load_ok _ _ _ _ X 8 sX (by decide) (by decide) (by simp [entryInstructions, r11, ext8', wordAddress])
    · exact load_ok _ _ _ _ Y 8 sY (by decide) (by decide) (by
        simp [entryInstructions, execInstrBr, reg_pc, reg_set, r12, ext8', wordAddress])
  · intro i; fin_cases i <;> rfl

def zeroInstructions : List Instr := [.SD .x10 .x0 0, .SD .x10 .x0 8, .JALR .x0 .x1 0]
def zeroEnd (state : State) : State := zeroInstructions.foldl execInstrBr state

theorem zeroEnd_fields (state : State) (D : BitVec 64) (r10 : state.getReg .x10 = D) :
    (zeroEnd state).pc = state.getReg .x1 &&& ~~~(1#64) ∧
    (∀ address, (zeroEnd state).getMem address =
      if address = D + 8#64 then 0#64 else if address = D then 0#64 else state.getMem address) ∧
    (∀ reg, (zeroEnd state).getReg reg = state.getReg reg) := by
  simp only [zeroEnd, zeroInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, ext0, ext8, BitVec.add_zero, reg_zero, r10]
  refine ⟨?_, fun _ => ?_, fun reg => ?_⟩
  all_goals try (first | rfl | trivial)
  cases reg <;> simp_all [reg_zero]

theorem run_zero (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1709)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (zeroEnd state) 3 3 := by
  apply run_path zeroInstructions [1709, 1710, 1711] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [zeroInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact store_ok _ _ _ _ D 0 sD (by decide) (by decide) (by simp [zeroInstructions, r10, ext0', wordAddress])
    · exact store_ok _ _ _ _ D 8 sD (by decide) (by decide) (by
        simp [zeroInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext8', wordAddress])
    · rfl
  · intro i; fin_cases i <;> rfl

/-! ### Sign, and the packing pointers -/

def setupInstructions : List Instr :=
  [.LD .x5 .x11 0, .LD .x6 .x12 0, .XOR .x5 .x5 .x6, .SD .x10 .x5 0, .SLLI .x8 .x14 3,
   .ADD .x8 .x8 .x12, .ADDI .x8 .x8 16, .ADDI .x6 .x12 16, .ADDI .x7 .x10 24]
def setupEnd (state : State) : State := setupInstructions.foldl execInstrBr state

theorem setupEnd_fields (state : State) (D X Y : BitVec 64) (L2 : Nat) (hL : L2 < 2 ^ 20)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1630))
    (r10 : state.getReg .x10 = D) (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (r14 : state.getReg .x14 = BitVec.ofNat 64 L2) :
    (setupEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1639) ∧
    (setupEnd state).getReg .x8 = limbA Y L2 ∧
    (setupEnd state).getReg .x6 = wordAddress Y (16 + 16 * 0) ∧
    (setupEnd state).getReg .x7 = bA D 0 ∧
    (∀ address, (setupEnd state).getMem address =
      if address = D then state.getMem X ^^^ state.getMem Y else state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 →
      (setupEnd state).getReg reg = state.getReg reg) := by
  simp only [setupEnd, setupInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext16, ext24, BitVec.add_zero, reg_zero, r10, r11, r12, r14]
  refine ⟨by bv_omega, len_addr Y L2 hL, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | (unfold bA wordAddress; rfl) | (unfold wordAddress; rfl))
  intro reg h5 h6 h7 h8; cases reg <;> simp_all [reg_zero]

theorem run_setup (state : State) (D X Y : BitVec 64) (sD : SlotSafe D) (sX : SlotSafe X) (sY : SlotSafe Y)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1630))
    (r10 : state.getReg .x10 = D) (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y) :
    Runs Program.image state (setupEnd state) 9 9 := by
  apply run_path setupInstructions [1630,1631,1632,1633,1634,1635,1636,1637,1638] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [setupInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact load_ok _ _ _ _ X 0 sX (by decide) (by decide) (by simp [setupInstructions, r11, ext0', wordAddress])
    · exact load_ok _ _ _ _ Y 0 sY (by decide) (by decide) (by
        simp [setupInstructions, execInstrBr, reg_pc, reg_set, r12, ext0', wordAddress])
    · rfl
    · exact store_ok _ _ _ _ D 0 sD (by decide) (by decide) (by
        simp [setupInstructions, execInstrBr, reg_pc, reg_set, r10, ext0', wordAddress])
    all_goals rfl
  · intro i; fin_cases i <;> rfl

/-! ### Packing the right operand into the odd destination words -/

def pbInstructions : List Instr :=
  [.LD .x15 .x6 0, .LD .x9 .x6 8, .ADDI .x6 .x6 16, .SLTU .x3 .x8 .x6,
   .ADDI .x3 .x3 (BitVec.ofInt 12 (-1)), .AND .x9 .x9 .x3, .SLLI .x9 .x9 32, .OR .x15 .x15 .x9,
   .SD .x7 .x15 0, .ADDI .x7 .x7 16]
def pbBody (state : State) : State := pbInstructions.foldl execInstrBr state

def pbWord (state : State) : BitVec 64 :=
  state.getMem (state.getReg .x6) |||
    ((state.getMem (state.getReg .x6 + 8#64) &&&
      ((if BitVec.ult (state.getReg .x8) (state.getReg .x6 + 16#64) then 1#64 else 0#64) +
        BitVec.allOnes 64)) <<< 32)

theorem pbBody_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1639)) :
    (pbBody state).pc = BitVec.ofNat 64 (4096 + 4 * 1649) ∧
    (pbBody state).getReg .x6 = state.getReg .x6 + 16#64 ∧
    (pbBody state).getReg .x7 = state.getReg .x7 + 16#64 ∧
    (∀ address, (pbBody state).getMem address =
      if address = state.getReg .x7 then pbWord state else state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x9 → reg ≠ .x15 →
      (pbBody state).getReg reg = state.getReg reg) := by
  simp only [pbBody, pbInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, ext16, extm1, BitVec.add_zero, reg_zero, pbWord]
  refine ⟨by bv_omega, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg h3 h6 h7 h9 h15; cases reg <;> simp_all [reg_zero]

theorem run_pbBody (state : State) (D Y : BitVec 64) (sD : SlotSafe D) (sY : SlotSafe Y) (w : Nat)
    (hw : w < 128) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1639))
    (r6 : state.getReg .x6 = wordAddress Y (16 + 16 * w)) (r7 : state.getReg .x7 = bA D w) :
    Runs Program.image state (pbBody state) 10 10 := by
  apply run_path pbInstructions [1639,1640,1641,1642,1643,1644,1645,1646,1647,1648] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [pbInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact load_ok _ _ _ _ Y (16 + 16 * w) sY (by omega) (by omega) (by simp [pbInstructions, r6, ext0'])
    · exact load_ok _ _ _ _ Y (24 + 16 * w) sY (by omega) (by omega) (by
        simp [pbInstructions, execInstrBr, reg_pc, reg_set, r6, ext8', wa_add]; ring_nf)
    all_goals try rfl
    · exact store_ok _ _ _ _ D (24 + 16 * w) sD (by omega) (by omega) (by
        simp [pbInstructions, execInstrBr, reg_pc, reg_set, r7, ext0', bA])
  · intro i; fin_cases i <;> rfl

theorem bA_ne {D : BitVec 64} (sD : SlotSafe D) (x y : Nat) (hx : x < 200) (hy : y < 200) (h : x ≠ y) :
    bA D x ≠ bA D y := wa_ne sD _ _ (by omega) (by omega) (by omega)

/-- The packing loop: `count` words starting at word `w`. -/
theorem run_pb (D Y : BitVec 64) (sD : SlotSafe D) (sY : SlotSafe Y) (sep : SlotsDisjoint Y D)
    (L2 : Nat) (hL : L2 ≤ 256) (F : ℕ → ℕ) (hF : ∀ x, F x < B) :
    ∀ (count w : Nat) (state : State), w + count = (L2 + 1) / 2 → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 1639) →
      state.getReg .x6 = wordAddress Y (16 + 16 * w) → state.getReg .x7 = bA D w →
      state.getReg .x8 = limbA Y L2 →
      (∀ k < L2, state.getMem (limbA Y k) = BitVec.ofNat 64 (F k)) →
      (∀ x < w, state.getMem (bA D x) = BitVec.ofNat 64 (pack (fz F L2) x)) →
      ∃ finish, Runs Program.image state finish (11 * count) (11 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 1650) ∧
        finish.getReg .x7 = bA D ((L2 + 1) / 2) ∧
        (∀ x < (L2 + 1) / 2, finish.getMem (bA D x) = BitVec.ofNat 64 (pack (fz F L2) x)) ∧
        (∀ address, (∀ x < (L2 + 1) / 2, address ≠ bA D x) → finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x3 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x9 → reg ≠ .x15 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro w state h0 h; omega
  | succ count ih =>
    intro w state total _ pc r6 r7 r8 limbs done
    have f1 := pbBody_fields state pc
    have run1 := run_pbBody state D Y sD sY w (by omega) pc r6 r7
    let s1 := pbBody state
    have keep := f1.2.2.2.2
    have validEq : (if BitVec.ult (state.getReg .x8) (state.getReg .x6 + 16#64) then 1#64 else 0#64) =
        (if decide (2 * w + 1 < L2) then 0#64 else 1#64) := by
      rw [r8, r6, wa_add, limbA, wa_ult sY _ _ (by omega) (by omega)]
      by_cases h : 2 * w + 1 < L2
      · rw [if_neg (by simp; omega), if_pos (by simpa using h)]
      · rw [if_pos (by simp; omega), if_neg (by simpa using h)]
    have word : pbWord state = BitVec.ofNat 64 (pack (fz F L2) w) := by
      unfold pbWord
      rw [validEq, r6]
      have lo : state.getMem (wordAddress Y (16 + 16 * w)) = BitVec.ofNat 64 (fz F L2 (2 * w)) := by
        have := limbs (2 * w) (by omega); unfold limbA at this
        rw [show 16 + 8 * (2 * w) = 16 + 16 * w by ring] at this
        rw [this]; unfold fz; rw [if_pos (by omega)]
      rw [lo, wa_add, pack_word _ (F (2 * w + 1)) _ _ (fz_lt F L2 hF _) (hF _) (by
        intro hv
        have := limbs (2 * w + 1) (by simpa using hv); unfold limbA at this
        rw [show 16 + 8 * (2 * w + 1) = 16 + 16 * w + 8 by ring] at this
        exact this)]
      unfold pack fz
      by_cases h : 2 * w + 1 < L2 <;> simp [h]
    have mem1 : ∀ x < w + 1, s1.getMem (bA D x) = BitVec.ofNat 64 (pack (fz F L2) x) := by
      intro x hx
      rw [f1.2.2.2.1, r7]
      by_cases hxw : x = w
      · subst hxw; rw [if_pos rfl, word]
      · rw [if_neg (bA_ne sD x w (by omega) (by omega) hxw), done x (by omega)]
    have frame1 : ∀ address, address ≠ bA D w → s1.getMem address = state.getMem address := by
      intro address h; rw [f1.2.2.2.1, r7, if_neg h]
    have limbs1 : ∀ k < L2, s1.getMem (limbA Y k) = BitVec.ofNat 64 (F k) := by
      intro k hk
      rw [frame1 _ (by unfold limbA bA; exact wa_sep sY sD sep (16 + 8 * k) (24 + 16 * w) (by omega) (by omega)),
        limbs k hk]
    have x6 : s1.getReg .x6 = wordAddress Y (16 + 16 * (w + 1)) := by
      rw [f1.2.1, r6, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, wa_add]; ring_nf
    have x7 : s1.getReg .x7 = bA D (w + 1) := by
      rw [f1.2.2.1, r7, bA, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, wa_add, bA]; ring_nf
    have x8 : s1.getReg .x8 = limbA Y L2 := by
      rw [keep .x8 (by decide) (by decide) (by decide) (by decide) (by decide), r8]
    have cmp : BitVec.ult (s1.getReg .x6) (s1.getReg .x8) = decide (w + 1 < (L2 + 1) / 2) := by
      rw [x6, x8, limbA, wa_ult sY _ _ (by omega) (by omega)]
      by_cases h : w + 1 < (L2 + 1) / 2
      · rw [decide_eq_true (by omega), decide_eq_true h]
      · rw [decide_eq_false (by omega), decide_eq_false h]
    by_cases last : count = 0
    · subst last
      have run2 := run_bltu_fall s1 1649 .x6 .x8 _ f1.1 (by decide) rfl (by rw [cmp]; simp; omega)
      refine ⟨_, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, x7, show w + 1 = (L2 + 1) / 2 by omega]
      · intro x hx; rw [mem_pc]; exact mem1 x (by omega)
      · intro address outside; rw [mem_pc, frame1 address (outside w (by omega))]
      · intro reg a b c d e; rw [reg_pc, keep reg a b c d e]
    · have run2 := run_bltu_taken s1 1649 .x6 .x8 _ f1.1 (by decide) rfl (by rw [cmp]; simp; omega)
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-40)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1639) := by
        show (pbBody state).pc + _ = _; rw [f1.1]; decide
      obtain ⟨finish, run3, p3, x7f, mem3, frame3, regs3⟩ :=
        ih (w + 1) s2 (by omega) (by omega) pc2 (by rw [reg_pc, x6]) (by rw [reg_pc, x7])
          (by rw [reg_pc, x8]) (by intro k hk; rw [mem_pc, limbs1 k hk])
          (by intro x hx; rw [mem_pc, mem1 x hx])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 10 + 1 + 11 * count = 11 * (count + 1) by ring] at run
      refine ⟨finish, run, p3, x7f, mem3, ?_, ?_⟩
      · intro address outside
        rw [frame3 address outside, mem_pc, frame1 address (outside w (by omega))]
      · intro reg a b c d e
        rw [regs3 reg a b c d e, reg_pc, keep reg a b c d e]

/-! ### Clearing the first product words -/

def clPreInstructions : List Instr := [.ADDI .x8 .x7 0, .ADDI .x7 .x10 16]
def clPre (state : State) : State := clPreInstructions.foldl execInstrBr state

theorem clPre_fields (state : State) (D : BitVec 64) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1650))
    (r10 : state.getReg .x10 = D) :
    (clPre state).pc = BitVec.ofNat 64 (4096 + 4 * 1652) ∧
    (clPre state).getReg .x8 = state.getReg .x7 ∧
    (clPre state).getReg .x7 = pA D 0 ∧
    (∀ address, (clPre state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x7 → reg ≠ .x8 → (clPre state).getReg reg = state.getReg reg) := by
  simp only [clPre, clPreInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext16,
    BitVec.add_zero, reg_zero, r10]
  refine ⟨by bv_omega, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | (unfold pA wordAddress; rfl))
  intro reg h7 h8; cases reg <;> simp_all [reg_zero]

theorem run_clPre (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1650)) :
    Runs Program.image state (clPre state) 2 2 := by
  apply run_path clPreInstructions [1650, 1651] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [clPreInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

def clInstructions : List Instr := [.SD .x7 .x0 0, .ADDI .x7 .x7 16]
def clBody (state : State) : State := clInstructions.foldl execInstrBr state

theorem clBody_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1652)) :
    (clBody state).pc = BitVec.ofNat 64 (4096 + 4 * 1654) ∧
    (clBody state).getReg .x7 = state.getReg .x7 + 16#64 ∧
    (∀ address, (clBody state).getMem address =
      if address = state.getReg .x7 then 0#64 else state.getMem address) ∧
    (∀ reg, reg ≠ .x7 → (clBody state).getReg reg = state.getReg reg) := by
  simp only [clBody, clInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext16, BitVec.add_zero, reg_zero]
  refine ⟨by bv_omega, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg h7; cases reg <;> simp_all [reg_zero]

theorem run_clBody (state : State) (D : BitVec 64) (sD : SlotSafe D) (w : Nat) (hw : w < 250)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1652)) (r7 : state.getReg .x7 = pA D w) :
    Runs Program.image state (clBody state) 2 2 := by
  apply run_path clInstructions [1652, 1653] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [clInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact store_ok _ _ _ _ D (16 + 16 * w) sD (by omega) (by omega) (by simp [clInstructions, r7, ext0', pA])
    · rfl
  · intro i; fin_cases i <;> rfl

theorem pA_ne {D : BitVec 64} (sD : SlotSafe D) (x y : Nat) (hx : x < 250) (hy : y < 250) (h : x ≠ y) :
    pA D x ≠ pA D y := wa_ne sD _ _ (by omega) (by omega) (by omega)

theorem pA_bA {D : BitVec 64} (sD : SlotSafe D) (x y : Nat) (hx : x < 250) (hy : y < 250) :
    pA D x ≠ bA D y := wa_ne sD _ _ (by omega) (by omega) (by omega)

theorem pA_succ (D : BitVec 64) (w : Nat) : pA D w + 16#64 = pA D (w + 1) := by
  rw [pA, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, wa_add, pA]; ring_nf

theorem bA_succ (D : BitVec 64) (w : Nat) : bA D w + 16#64 = bA D (w + 1) := by
  rw [bA, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, wa_add, bA]; ring_nf

theorem run_cl (D : BitVec 64) (sD : SlotSafe D) (WB : Nat) (hWB : WB < 200) :
    ∀ (count w : Nat) (state : State), w + count = WB + 1 → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 1652) →
      state.getReg .x7 = pA D w → state.getReg .x8 = bA D WB →
      ∃ finish, Runs Program.image state finish (3 * count) (3 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 1655) ∧
        (∀ x, w ≤ x → x ≤ WB → finish.getMem (pA D x) = 0#64) ∧
        (∀ address, (∀ x, w ≤ x → x ≤ WB → address ≠ pA D x) → finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x7 → finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro w state h0 h; omega
  | succ count ih =>
    intro w state total _ pc r7 r8
    have f1 := clBody_fields state pc
    have run1 := run_clBody state D sD w (by omega) pc r7
    let s1 := clBody state
    have x7 : s1.getReg .x7 = pA D (w + 1) := by rw [f1.2.1, r7, pA_succ]
    have x8 : s1.getReg .x8 = bA D WB := by rw [f1.2.2.2 .x8 (by decide), r8]
    have cmp : BitVec.ult (s1.getReg .x7) (s1.getReg .x8) = decide (w + 1 < WB + 1) := by
      rw [x7, x8, pA, bA, wa_ult sD _ _ (by omega) (by omega)]
      by_cases h : w + 1 < WB + 1
      · rw [decide_eq_true (by omega), decide_eq_true h]
      · rw [decide_eq_false (by omega), decide_eq_false h]
    have mem1 : s1.getMem (pA D w) = 0#64 := by rw [f1.2.2.1, r7, if_pos rfl]
    have frame1 : ∀ address, address ≠ pA D w → s1.getMem address = state.getMem address := by
      intro address h; rw [f1.2.2.1, r7, if_neg h]
    by_cases last : count = 0
    · subst last
      have run2 := run_bltu_fall s1 1654 .x7 .x8 _ f1.1 (by decide) rfl (by rw [cmp]; simp; omega)
      refine ⟨_, run1.thenDo run2, rfl, ?_, ?_, ?_⟩
      · intro x h1 h2; rw [mem_pc, show x = w by omega]; exact mem1
      · intro address outside; rw [mem_pc, frame1 address (outside w le_rfl (by omega))]
      · intro reg h; rw [reg_pc, f1.2.2.2 reg h]
    · have run2 := run_bltu_taken s1 1654 .x7 .x8 _ f1.1 (by decide) rfl (by rw [cmp]; simp; omega)
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-8)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1652) := by
        show (clBody state).pc + _ = _; rw [f1.1]; decide
      obtain ⟨finish, run3, p3, zero3, frame3, regs3⟩ :=
        ih (w + 1) s2 (by omega) (by omega) pc2 (by rw [reg_pc, x7]) (by rw [reg_pc, x8])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 2 + 1 + 3 * count = 3 * (count + 1) by ring] at run
      refine ⟨finish, run, p3, ?_, ?_, ?_⟩
      · intro x h1 h2
        by_cases hx : x = w
        · subst hx
          rw [frame3 _ (fun y hy _ => pA_ne sD _ _ (by omega) (by omega) (by omega)), mem_pc, mem1]
        · exact zero3 x (by omega) h2
      · intro address outside
        rw [frame3 address (fun y h1 h2 => outside y (by omega) h2), mem_pc,
          frame1 address (outside w le_rfl (by omega))]
      · intro reg h; rw [regs3 reg h, reg_pc, f1.2.2.2 reg h]

/-! ### Length store and row pointers -/

def prepInstructions : List Instr :=
  [.ADD .x14 .x13 .x14, .SD .x10 .x14 8, .SLLI .x12 .x13 3, .ADD .x12 .x12 .x11, .ADDI .x12 .x12 16,
   .ADDI .x11 .x11 16, .ADDI .x7 .x10 16]
def prepEnd (state : State) : State := prepInstructions.foldl execInstrBr state

theorem prepEnd_fields (state : State) (D X : BitVec 64) (L1 L2 : Nat) (hL : L1 < 2 ^ 20)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1655))
    (r10 : state.getReg .x10 = D) (r11 : state.getReg .x11 = X)
    (r13 : state.getReg .x13 = BitVec.ofNat 64 L1) (r14 : state.getReg .x14 = BitVec.ofNat 64 L2) :
    (prepEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1662) ∧
    (prepEnd state).getReg .x12 = limbA X L1 ∧
    (prepEnd state).getReg .x11 = wordAddress X (16 + 16 * 0) ∧
    (prepEnd state).getReg .x7 = pA D 0 ∧
    (∀ address, (prepEnd state).getMem address =
      if address = D + 8#64 then BitVec.ofNat 64 (L1 + L2) else state.getMem address) ∧
    (∀ reg, reg ≠ .x7 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x14 →
      (prepEnd state).getReg reg = state.getReg reg) := by
  simp only [prepEnd, prepInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, ext16, BitVec.add_zero, reg_zero, r10, r11, r13, r14]
  have l : X + BitVec.ofNat 64 L1 <<< (3 : BitVec 6).toNat + 16#64 = limbA X L1 := by
    rw [show X + BitVec.ofNat 64 L1 <<< (3 : BitVec 6).toNat = BitVec.ofNat 64 L1 <<< (3 : BitVec 6).toNat + X
      by rw [BitVec.add_comm]]
    exact len_addr X L1 hL
  refine ⟨by bv_omega, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | (unfold pA wordAddress; rfl) | (unfold wordAddress; rfl))
  · rw [BitVec.add_comm (BitVec.ofNat 64 L1 <<< _) X] at *; exact l
  · rw [BitVec.ofNat_add_ofNat]
  · intro reg h7 h11 h12 h14; cases reg <;> simp_all [reg_zero]

theorem run_prep (state : State) (D : BitVec 64) (sD : SlotSafe D)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1655)) (r10 : state.getReg .x10 = D) :
    Runs Program.image state (prepEnd state) 7 7 := by
  apply run_path prepInstructions [1655,1656,1657,1658,1659,1660,1661] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [prepInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · rfl
    · exact store_ok _ _ _ _ D 8 sD (by decide) (by decide) (by
        simp [prepInstructions, execInstrBr, reg_pc, reg_set, r10, ext8', wordAddress])
    all_goals rfl
  · intro i; fin_cases i <;> rfl

/-! ### Row header: the packed multiplier word -/

def rowInstructions : List Instr :=
  [.LD .x5 .x11 0, .LD .x15 .x11 8, .ADDI .x11 .x11 16, .SLTU .x3 .x12 .x11,
   .ADDI .x3 .x3 (BitVec.ofInt 12 (-1)), .AND .x15 .x15 .x3, .SLLI .x15 .x15 32, .OR .x5 .x5 .x15,
   .ADDI .x6 .x10 24, .ADDI .x9 .x0 0, .ADDI .x13 .x7 0]
def rowHead (state : State) : State := rowInstructions.foldl execInstrBr state

def rowWord (state : State) : BitVec 64 :=
  state.getMem (state.getReg .x11) |||
    ((state.getMem (state.getReg .x11 + 8#64) &&&
      ((if BitVec.ult (state.getReg .x12) (state.getReg .x11 + 16#64) then 1#64 else 0#64) +
        BitVec.allOnes 64)) <<< 32)

theorem rowHead_fields (state : State) (D : BitVec 64) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1662))
    (r10 : state.getReg .x10 = D) :
    (rowHead state).pc = BitVec.ofNat 64 (4096 + 4 * 1673) ∧
    (rowHead state).getReg .x5 = rowWord state ∧
    (rowHead state).getReg .x11 = state.getReg .x11 + 16#64 ∧
    (rowHead state).getReg .x6 = bA D 0 ∧
    (rowHead state).getReg .x9 = 0#64 ∧
    (rowHead state).getReg .x13 = state.getReg .x7 ∧
    (∀ address, (rowHead state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x15 →
      (rowHead state).getReg reg = state.getReg reg) := by
  simp only [rowHead, rowInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext8,
    ext16, ext24, extm1, BitVec.add_zero, reg_zero, rowWord, r10]
  refine ⟨by bv_omega, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | decide | (unfold bA wordAddress; rfl))
  intro reg a b c d e f g; cases reg <;> simp_all [reg_zero]

theorem run_rowHead (state : State) (X : BitVec 64) (sX : SlotSafe X) (i : Nat) (hi : i < 128)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1662))
    (r11 : state.getReg .x11 = wordAddress X (16 + 16 * i)) :
    Runs Program.image state (rowHead state) 11 11 := by
  apply run_path rowInstructions [1662,1663,1664,1665,1666,1667,1668,1669,1670,1671,1672] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [rowInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro k; fin_cases k
    · exact load_ok _ _ _ _ X (16 + 16 * i) sX (by omega) (by omega) (by simp [rowInstructions, r11, ext0'])
    · exact load_ok _ _ _ _ X (24 + 16 * i) sX (by omega) (by omega) (by
        simp [rowInstructions, execInstrBr, reg_pc, reg_set, r11, ext8', wa_add]; ring_nf)
    all_goals rfl
  · intro i; fin_cases i <;> rfl

/-! ### Inner loop: one 64×64-bit multiply-accumulate per packed word -/

def innerInstructions : List Instr :=
  [.LD .x14 .x6 0, .MULHU .x15 .x5 .x14, .MUL .x14 .x5 .x14, .LD .x3 .x13 0,
   .ADD .x14 .x14 .x3, .SLTU .x4 .x14 .x3, .ADD .x14 .x14 .x9, .SLTU .x3 .x14 .x9,
   .ADD .x15 .x15 .x4, .ADD .x9 .x15 .x3, .SD .x13 .x14 0, .ADDI .x6 .x6 16, .ADDI .x13 .x13 16]
def innerBody (state : State) : State := innerInstructions.foldl execInstrBr state

theorem innerBody_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1673)) :
    let a := state.getReg .x5
    let b := state.getMem (state.getReg .x6)
    let t := state.getMem (state.getReg .x13)
    let c := state.getReg .x9
    let s1 := a * b + t
    let s2 := s1 + c
    (innerBody state).pc = BitVec.ofNat 64 (4096 + 4 * 1686) ∧
    (innerBody state).getReg .x9 = rv64_mulhu a b + (if BitVec.ult s1 t then 1#64 else 0#64) +
      (if BitVec.ult s2 c then 1#64 else 0#64) ∧
    (innerBody state).getReg .x6 = state.getReg .x6 + 16#64 ∧
    (innerBody state).getReg .x13 = state.getReg .x13 + 16#64 ∧
    (∀ address, (innerBody state).getMem address =
      if address = state.getReg .x13 then s2 else state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
      (innerBody state).getReg reg = state.getReg reg) := by
  intro a b t c s1 s2
  simp only [innerBody, innerInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext16, BitVec.add_zero, reg_zero]
  refine ⟨by bv_omega, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg h3 h4 h6 h9 h13 h14 h15; cases reg <;> simp_all [reg_zero]

theorem innerCycles : pathCycles innerInstructions = 19 := by decide

theorem run_innerBody (state : State) (D : BitVec 64) (sD : SlotSafe D) (j p : Nat) (hj : j < 200)
    (hp : p < 250) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1673))
    (r6 : state.getReg .x6 = bA D j) (r13 : state.getReg .x13 = pA D p) :
    Runs Program.image state (innerBody state) 13 19 := by
  have h := run_pathPriced innerInstructions
    [1673,1674,1675,1676,1677,1678,1679,1680,1681,1682,1683,1684,1685] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [innerInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · exact load_ok _ _ _ _ D (24 + 16 * j) sD (by omega) (by omega) (by simp [innerInstructions, r6, ext0', bA])
      · rfl
      · rfl
      · exact load_ok _ _ _ _ D (16 + 16 * p) sD (by omega) (by omega) (by
          simp [innerInstructions, execInstrBr, reg_pc, reg_set, r13, ext0', pA])
      all_goals try rfl
      · exact store_ok _ _ _ _ D (16 + 16 * p) sD (by omega) (by omega) (by
          simp [innerInstructions, execInstrBr, reg_pc, reg_set, r13, ext0', pA]))
  rwa [innerCycles] at h

theorem run_inner (D : BitVec 64) (sD : SlotSafe D) (P : ℕ → ℕ) (a : ℕ) (Bf : ℕ → ℕ) (i WB : ℕ)
    (hP : ∀ x, P x < W) (ha : a < W) (hB : ∀ x, Bf x < W) (room : i + WB < 250) (hWB : WB < 200) :
    ∀ (count j : Nat) (state : State), j + count = WB → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 1673) →
      state.getReg .x5 = BitVec.ofNat 64 a → state.getReg .x6 = bA D j → state.getReg .x8 = bA D WB →
      state.getReg .x13 = pA D (i + j) → state.getReg .x9 = BitVec.ofNat 64 (inner P a Bf i j).2 →
      (∀ x < WB, state.getMem (bA D x) = BitVec.ofNat 64 (Bf x)) →
      (∀ x, i ≤ x → x < i + WB → state.getMem (pA D x) = BitVec.ofNat 64 ((inner P a Bf i j).1 x)) →
      ∃ finish, Runs Program.image state finish (14 * count) (20 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 1687) ∧
        finish.getReg .x13 = pA D (i + WB) ∧
        finish.getReg .x9 = BitVec.ofNat 64 (inner P a Bf i WB).2 ∧
        (∀ x, i ≤ x → x < i + WB → finish.getMem (pA D x) = BitVec.ofNat 64 ((inner P a Bf i WB).1 x)) ∧
        (∀ address, (∀ x, i ≤ x → x < i + WB → address ≠ pA D x) →
          finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro j state h0 h; omega
  | succ count ih =>
    intro j state total _ pc r5 r6 r8 r13 r9 bmem pmem
    obtain ⟨_, dI, cI, fI⟩ := inner_spec P a Bf i hP ha hB j
    have f1 := innerBody_fields state pc
    have run1 := run_innerBody state D sD j (i + j) (by omega) (by omega) pc r6 r13
    let s1 := innerBody state
    set r := inner P a Bf i j with hr
    have step : inner P a Bf i (j + 1) =
        (Function.update r.1 (i + j) ((r.1 (i + j) + a * Bf j + r.2) % W),
          (r.1 (i + j) + a * Bf j + r.2) / W) := rfl
    have bj : state.getMem (state.getReg .x6) = BitVec.ofNat 64 (Bf j) := by rw [r6, bmem j (by omega)]
    have tj : state.getMem (state.getReg .x13) = BitVec.ofNat 64 (r.1 (i + j)) := by
      rw [r13, pmem (i + j) (by omega) (by omega)]
    obtain ⟨sum, carry⟩ := mac_word a (Bf j) (r.1 (i + j)) r.2 ha (hB j) (dI _) cI
    have keep := f1.2.2.2.2.2
    have x9 : s1.getReg .x9 = BitVec.ofNat 64 (inner P a Bf i (j + 1)).2 := by
      rw [f1.2.1, r5, bj, tj, r9, carry, step]
    have mem1 : ∀ x, i ≤ x → x < i + WB →
        s1.getMem (pA D x) = BitVec.ofNat 64 ((inner P a Bf i (j + 1)).1 x) := by
      intro x h1 h2
      rw [f1.2.2.2.2.1, r13, step]
      dsimp only
      by_cases hx : x = i + j
      · subst hx
        rw [if_pos rfl, Function.update_self, r5, bj, pmem (i + j) (by omega) (by omega), r9, sum]
      · rw [if_neg (pA_ne sD _ _ (by omega) (by omega) hx), Function.update_of_ne hx, pmem x h1 h2]
    have frame1 : ∀ address, address ≠ pA D (i + j) → s1.getMem address = state.getMem address := by
      intro address h; rw [f1.2.2.2.2.1, r13, if_neg h]
    have bmem1 : ∀ x < WB, s1.getMem (bA D x) = BitVec.ofNat 64 (Bf x) := by
      intro x hx
      rw [frame1 _ (fun e => pA_bA sD (i + j) x (by omega) (by omega) e.symm), bmem x hx]
    have x6 : s1.getReg .x6 = bA D (j + 1) := by rw [f1.2.2.1, r6, bA_succ]
    have x13 : s1.getReg .x13 = pA D (i + (j + 1)) := by rw [f1.2.2.2.1, r13, pA_succ]; ring_nf
    have x8 : s1.getReg .x8 = bA D WB := by
      rw [keep .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r8]
    have x5 : s1.getReg .x5 = BitVec.ofNat 64 a := by
      rw [keep .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r5]
    by_cases last : count = 0
    · subst last
      have same : s1.getReg .x6 = s1.getReg .x8 := by rw [x6, x8, show j + 1 = WB by omega]
      have run2 := run_bne_fall s1 1686 .x6 .x8 _ f1.1 (by decide) rfl same
      refine ⟨_, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, x13, show j + 1 = WB by omega]
      · rw [reg_pc, x9, show j + 1 = WB by omega]
      · intro x h1 h2; rw [mem_pc, ← show j + 1 = WB by omega]; exact mem1 x h1 (by omega)
      · intro address outside; rw [mem_pc, frame1 address (outside _ (by omega) (by omega))]
      · intro reg a b c d e f g; rw [reg_pc, keep reg a b c d e f g]
    · have different : s1.getReg .x6 ≠ s1.getReg .x8 := by
        rw [x6, x8]; exact bA_ne sD _ _ (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1 1686 .x6 .x8 _ f1.1 (by decide) rfl different
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-52)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1673) := by
        show (innerBody state).pc + _ = _; rw [f1.1]; decide
      obtain ⟨finish, run3, p3, x13f, x9f, mem3, frame3, regs3⟩ :=
        ih (j + 1) s2 (by omega) (by omega) pc2 (by rw [reg_pc, x5]) (by rw [reg_pc, x6])
          (by rw [reg_pc, x8]) (by rw [reg_pc, x13]) (by rw [reg_pc, x9])
          (by intro x hx; rw [mem_pc, bmem1 x hx]) (by intro x h1 h2; rw [mem_pc, mem1 x h1 h2])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 13 + 1 + 14 * count = 14 * (count + 1) by ring,
        show 19 + 1 + 20 * count = 20 * (count + 1) by ring] at run
      refine ⟨finish, run, p3, x13f, x9f, mem3, ?_, ?_⟩
      · intro address outside
        rw [frame3 address outside, mem_pc, frame1 address (outside _ (by omega) (by omega))]
      · intro reg a b c d e f g
        rw [regs3 reg a b c d e f g, reg_pc, keep reg a b c d e f g]

/-! ### Row footer and the rows loop -/

def footInstructions : List Instr := [.SD .x13 .x9 0, .ADDI .x7 .x7 16]
def rowFoot (state : State) : State := footInstructions.foldl execInstrBr state

theorem rowFoot_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1687)) :
    (rowFoot state).pc = BitVec.ofNat 64 (4096 + 4 * 1689) ∧
    (rowFoot state).getReg .x7 = state.getReg .x7 + 16#64 ∧
    (∀ address, (rowFoot state).getMem address =
      if address = state.getReg .x13 then state.getReg .x9 else state.getMem address) ∧
    (∀ reg, reg ≠ .x7 → (rowFoot state).getReg reg = state.getReg reg) := by
  simp only [rowFoot, footInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext16, BitVec.add_zero, reg_zero]
  refine ⟨by bv_omega, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg h7; cases reg <;> simp_all [reg_zero]

theorem run_rowFoot (state : State) (D : BitVec 64) (sD : SlotSafe D) (p : Nat) (hp : p < 250)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1687)) (r13 : state.getReg .x13 = pA D p) :
    Runs Program.image state (rowFoot state) 2 2 := by
  apply run_path footInstructions [1687, 1688] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [footInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact store_ok _ _ _ _ D (16 + 16 * p) sD (by omega) (by omega) (by simp [footInstructions, r13, ext0', pA])
    · rfl
  · intro i; fin_cases i <;> rfl

theorem limbA_pA_ne {X D : BitVec 64} (sX : SlotSafe X) (sD : SlotSafe D) (sep : SlotsDisjoint X D)
    (k x : Nat) (hk : k < 256) (hx : x < 250) : limbA X k ≠ pA D x := by
  unfold limbA pA; exact wa_sep sX sD sep _ _ (by omega) (by omega)

theorem run_rows (D X : BitVec 64) (sD : SlotSafe D) (sX : SlotSafe X) (sep : SlotsDisjoint X D)
    (L1 : Nat) (hL1 : L1 ≤ 256) (E : ℕ → ℕ) (hE : ∀ x, E x < B) (Bf : ℕ → ℕ) (hB : ∀ x, Bf x < W)
    (WB : Nat) (hWB : 1 ≤ WB) (room : (L1 + 1) / 2 + WB < 200) (P0 : ℕ → ℕ) (hP0 : ∀ x, P0 x < W)
    (zero : ∀ x < WB, P0 x = 0) :
    ∀ (count i : Nat) (state : State), i + count = (L1 + 1) / 2 → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 1662) → state.getReg .x10 = D →
      state.getReg .x11 = wordAddress X (16 + 16 * i) → state.getReg .x12 = limbA X L1 →
      state.getReg .x7 = pA D i → state.getReg .x8 = bA D WB →
      (∀ k < L1, state.getMem (limbA X k) = BitVec.ofNat 64 (E k)) →
      (∀ x < WB, state.getMem (bA D x) = BitVec.ofNat 64 (Bf x)) →
      (∀ x < i + WB, state.getMem (pA D x) =
        BitVec.ofNat 64 (rows P0 (pack (fz E L1)) Bf WB i x)) →
      ∃ finish steps, Runs Program.image state finish steps (count * (14 + 20 * WB)) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 1690) ∧
        finish.getReg .x13 = pA D ((L1 + 1) / 2 - 1 + WB) ∧
        (∀ x < (L1 + 1) / 2 + WB, finish.getMem (pA D x) =
          BitVec.ofNat 64 (rows P0 (pack (fz E L1)) Bf WB ((L1 + 1) / 2) x)) ∧
        (∀ address, (∀ x < (L1 + 1) / 2 + WB, address ≠ pA D x) →
          finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x9 → reg ≠ .x11 →
          reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → finish.getReg reg = state.getReg reg) := by
  set A := pack (fz E L1) with hA
  have hAl : ∀ x, A x < W := pack_lt _ (fz_lt E L1 hE)
  intro count
  induction count with
  | zero => intro i state h0 h; omega
  | succ count ih =>
    intro i state total _ pc r10 r11 r12 r7 r8 xmem bmem pmem
    obtain ⟨_, dR⟩ := rows_spec P0 A Bf WB hP0 zero hAl hB i
    -- header
    have fH := rowHead_fields state D pc r10
    have runH := run_rowHead state X sX i (by omega) pc r11
    let sH := rowHead state
    have validEq : (if BitVec.ult (state.getReg .x12) (state.getReg .x11 + 16#64) then 1#64 else 0#64) =
        (if decide (2 * i + 1 < L1) then 0#64 else 1#64) := by
      rw [r12, r11, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, wa_add, limbA,
        wa_ult sX _ _ (by omega) (by omega)]
      by_cases h : 2 * i + 1 < L1
      · rw [if_neg (by simp; omega), if_pos (by simpa using h)]
      · rw [if_pos (by simp; omega), if_neg (by simpa using h)]
    have x5 : sH.getReg .x5 = BitVec.ofNat 64 (A i) := by
      rw [fH.2.1]; unfold rowWord
      rw [validEq, r11]
      have lo : state.getMem (wordAddress X (16 + 16 * i)) = BitVec.ofNat 64 (fz E L1 (2 * i)) := by
        have := xmem (2 * i) (by omega); unfold limbA at this
        rw [show 16 + 8 * (2 * i) = 16 + 16 * i by ring] at this
        rw [this]; unfold fz; rw [if_pos (by omega)]
      rw [lo, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, wa_add,
        pack_word _ (E (2 * i + 1)) _ _ (fz_lt E L1 hE _) (hE _) (by
        intro hv
        have := xmem (2 * i + 1) (by simpa using hv); unfold limbA at this
        rw [show 16 + 8 * (2 * i + 1) = 16 + 16 * i + 8 by ring] at this
        exact this)]
      rw [hA]; unfold pack fz
      by_cases h : 2 * i + 1 < L1 <;> simp [h]
    have keepH := fH.2.2.2.2.2.2.2
    -- inner loop
    obtain ⟨sI, runI, pcI, x13I, x9I, memI, frameI, regsI⟩ :=
      run_inner D sD (rows P0 A Bf WB i) (A i) Bf i WB dR (hAl i) hB (by omega) (by omega)
        WB 0 sH (by omega) (by omega) fH.1 x5 fH.2.2.2.1
        (by rw [keepH .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r8])
        (by rw [fH.2.2.2.2.2.1, r7, Nat.add_zero]) (by rw [fH.2.2.2.2.1]; rfl)
        (by intro x hx; rw [fH.2.2.2.2.2.2.1, bmem x hx])
        (by intro x h1 h2; rw [fH.2.2.2.2.2.2.1, pmem x (by omega)]; rfl)
    obtain ⟨_, _, _, fI⟩ := inner_spec (rows P0 A Bf WB i) (A i) Bf i dR (hAl i) hB WB
    -- footer
    have fF := rowFoot_fields sI pcI
    have runF := run_rowFoot sI D sD (i + WB) (by omega) pcI x13I
    let sF := rowFoot sI
    have regIH : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x9 → reg ≠ .x11 →
        reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → sI.getReg reg = state.getReg reg := by
      intro reg a b c d e f g h k
      rw [regsI reg a b d e g h k, keepH reg a c d e f g k]
    have memF : ∀ x < i + 1 + WB, sF.getMem (pA D x) =
        BitVec.ofNat 64 (rows P0 A Bf WB (i + 1) x) := by
      intro x hx
      rw [fF.2.2.1, x13I]
      show _ = BitVec.ofNat 64 (rowRes (rows P0 A Bf WB i) (A i) Bf i WB x)
      unfold rowRes
      by_cases h1 : x = i + WB
      · subst h1; rw [if_pos rfl, Function.update_self, x9I]
      · rw [if_neg (pA_ne sD _ _ (by omega) (by omega) h1), Function.update_of_ne h1]
        by_cases h2 : i ≤ x
        · exact memI x h2 (by omega)
        · rw [frameI _ (fun y _ _ => pA_ne sD _ _ (by omega) (by omega) (by omega)),
            fH.2.2.2.2.2.2.1, pmem x (by omega), fI x (Or.inl (by omega))]
    have frameF : ∀ address, (∀ x, i ≤ x → x ≤ i + WB → address ≠ pA D x) →
        sF.getMem address = state.getMem address := by
      intro address outside
      rw [fF.2.2.1, x13I, if_neg (outside _ (by omega) le_rfl),
        frameI address (fun y h1 h2 => outside y h1 (by omega)), fH.2.2.2.2.2.2.1]
    have x11F : sF.getReg .x11 = wordAddress X (16 + 16 * (i + 1)) := by
      rw [fF.2.2.2 .x11 (by decide), regsI .x11 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), fH.2.2.1, r11,
        show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, wa_add]; ring_nf
    have x12F : sF.getReg .x12 = limbA X L1 := by
      rw [fF.2.2.2 .x12 (by decide), regIH .x12 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), r12]
    have cmp : BitVec.ult (sF.getReg .x11) (sF.getReg .x12) = decide (i + 1 < (L1 + 1) / 2) := by
      rw [x11F, x12F, limbA, wa_ult sX _ _ (by omega) (by omega)]
      by_cases h : i + 1 < (L1 + 1) / 2
      · rw [decide_eq_true (by omega), decide_eq_true h]
      · rw [decide_eq_false (by omega), decide_eq_false h]
    have regF : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x9 →
        reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → sF.getReg reg = state.getReg reg := by
      intro reg a b c d e f g h k l
      rw [fF.2.2.2 reg e, regIH reg a b c d f g h k l]
    have xmemF : ∀ k < L1, sF.getMem (limbA X k) = BitVec.ofNat 64 (E k) := by
      intro k hk
      rw [frameF _ (fun y _ _ => limbA_pA_ne sX sD sep k y (by omega) (by omega)), xmem k hk]
    have bmemF : ∀ x < WB, sF.getMem (bA D x) = BitVec.ofNat 64 (Bf x) := by
      intro x hx
      rw [frameF _ (fun y _ _ e => pA_bA sD y x (by omega) (by omega) e.symm), bmem x hx]
    have run0 := (runH.thenDo runI).thenDo runF
    by_cases last : count = 0
    · subst last
      have run2 := run_bltu_fall sF 1689 .x11 .x12 _ fF.1 (by decide) rfl (by rw [cmp]; simp; omega)
      have run := run0.thenDo run2
      rw [show 11 + 20 * WB + 2 + 1 = (0 + 1) * (14 + 20 * WB) by ring] at run
      refine ⟨_, _, run, rfl, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, fF.2.2.2 .x13 (by decide), x13I, show (L1 + 1) / 2 - 1 = i by omega]
      · intro x hx; rw [mem_pc, ← show i + 1 = (L1 + 1) / 2 by omega]; exact memF x (by omega)
      · intro address outside
        rw [mem_pc, frameF address (fun y _ h2 => outside y (by omega))]
      · intro reg a b c d e f g h k l; rw [reg_pc, regF reg a b c d e f g h k l]
    · have run2 := run_bltu_taken sF 1689 .x11 .x12 _ fF.1 (by decide) rfl (by rw [cmp]; simp; omega)
      let s2 := sF.setPC (sF.pc + signExtend13 (BitVec.ofInt 13 (-108)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1662) := by
        show (rowFoot sI).pc + _ = _; rw [fF.1]; decide
      obtain ⟨finish, steps, run3, p3, x13f, mem3, frame3, regs3⟩ :=
        ih (i + 1) s2 (by omega) (by omega) pc2
          (by rw [reg_pc, regF .x10 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide), r10])
          (by rw [reg_pc, x11F]) (by rw [reg_pc, x12F])
          (by rw [reg_pc, fF.2.1, regIH .x7 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide), r7, pA_succ])
          (by rw [reg_pc, regF .x8 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide), r8])
          (by intro k hk; rw [mem_pc, xmemF k hk]) (by intro x hx; rw [mem_pc, bmemF x hx])
          (by intro x hx; rw [mem_pc, memF x hx])
      have run := (run0.thenDo run2).thenDo run3
      rw [show 11 + 20 * WB + 2 + 1 + count * (14 + 20 * WB) = (count + 1) * (14 + 20 * WB) by ring] at run
      refine ⟨finish, _, run, p3, x13f, mem3, ?_, ?_⟩
      · intro address outside
        rw [frame3 address outside, mem_pc, frameF address (fun y _ h2 => outside y (by omega))]
      · intro reg a b c d e f g h k l
        rw [regs3 reg a b c d e f g h k l, reg_pc, regF reg a b c d e f g h k l]

/-! ### Unpacking the 64-bit product words into 32-bit limbs -/

def upPreInstructions : List Instr :=
  [.ADDI .x8 .x13 16, .ADDI .x6 .x10 16, .ADDI .x3 .x0 (BitVec.ofInt 12 (-1)), .SRLI .x3 .x3 32]
def upPre (state : State) : State := upPreInstructions.foldl execInstrBr state

theorem upPre_fields (state : State) (D : BitVec 64) (N : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1690)) (r10 : state.getReg .x10 = D)
    (r13 : state.getReg .x13 = pA D (N - 1)) (hN : 1 ≤ N) :
    (upPre state).pc = BitVec.ofNat 64 (4096 + 4 * 1694) ∧
    (upPre state).getReg .x8 = pA D N ∧
    (upPre state).getReg .x6 = pA D 0 ∧
    (upPre state).getReg .x3 = BitVec.allOnes 64 >>> 32 ∧
    (∀ address, (upPre state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x6 → reg ≠ .x8 → (upPre state).getReg reg = state.getReg reg) := by
  simp only [upPre, upPreInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext16, extm1, BitVec.add_zero, reg_zero, r10, r13]
  refine ⟨by bv_omega, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | (unfold pA wordAddress; rfl))
  · rw [pA_succ, Nat.sub_add_cancel hN]
  · intro reg a b c; cases reg <;> simp_all [reg_zero]

theorem run_upPre (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1690)) :
    Runs Program.image state (upPre state) 4 4 := by
  apply run_path upPreInstructions [1690, 1691, 1692, 1693] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [upPreInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

def upInstructions : List Instr :=
  [.LD .x14 .x6 0, .AND .x15 .x14 .x3, .SD .x6 .x15 0, .SRLI .x14 .x14 32, .SD .x6 .x14 8,
   .ADDI .x6 .x6 16]
def upBody (state : State) : State := upInstructions.foldl execInstrBr state

theorem upBody_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1694))
    (apart : state.getReg .x6 + 8#64 ≠ state.getReg .x6) :
    (upBody state).pc = BitVec.ofNat 64 (4096 + 4 * 1700) ∧
    (upBody state).getReg .x6 = state.getReg .x6 + 16#64 ∧
    (∀ address, (upBody state).getMem address =
      if address = state.getReg .x6 + 8#64 then state.getMem (state.getReg .x6) >>> 32
      else if address = state.getReg .x6 then state.getMem (state.getReg .x6) &&& state.getReg .x3
      else state.getMem address) ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x14 → reg ≠ .x15 → (upBody state).getReg reg = state.getReg reg) := by
  simp only [upBody, upInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, ext16, BitVec.add_zero, reg_zero]
  refine ⟨by bv_omega, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  · intro reg a b c; cases reg <;> simp_all [reg_zero]

theorem limbA_pA (D : BitVec 64) (w : Nat) : limbA D (2 * w) = pA D w := by
  unfold limbA pA; ring_nf

theorem limbA_bA (D : BitVec 64) (w : Nat) : limbA D (2 * w + 1) = bA D w := by
  unfold limbA bA; ring_nf

theorem pA_eight (D : BitVec 64) (w : Nat) : pA D w + 8#64 = bA D w := by
  rw [pA, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, wa_add, bA]; ring_nf

theorem run_upBody (state : State) (D : BitVec 64) (sD : SlotSafe D) (w : Nat) (hw : w < 250)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1694)) (r6 : state.getReg .x6 = pA D w) :
    Runs Program.image state (upBody state) 6 6 := by
  apply run_path upInstructions [1694, 1695, 1696, 1697, 1698, 1699] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [upInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact load_ok _ _ _ _ D (16 + 16 * w) sD (by omega) (by omega) (by simp [upInstructions, r6, ext0', pA])
    · rfl
    · exact store_ok _ _ _ _ D (16 + 16 * w) sD (by omega) (by omega) (by
        simp [upInstructions, execInstrBr, reg_pc, reg_set, r6, ext0', pA])
    · rfl
    · exact store_ok _ _ _ _ D (24 + 16 * w) sD (by omega) (by omega) (by
        simp [upInstructions, execInstrBr, reg_set, reg_setMem, r6, ext8']; rw [pA_eight]; rfl)
    · rfl
  · intro i; fin_cases i <;> rfl

theorem limbA_ne {D : BitVec 64} (sD : SlotSafe D) (x y : Nat) (hx : x < 500) (hy : y < 500) (h : x ≠ y) :
    limbA D x ≠ limbA D y := wa_ne sD _ _ (by omega) (by omega) (by omega)

theorem run_up (D : BitVec 64) (sD : SlotSafe D) (P : ℕ → ℕ) (hP : ∀ x, P x < W) (N : Nat)
    (hN : N < 240) :
    ∀ (count w : Nat) (state : State), w + count = N → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 1694) →
      state.getReg .x6 = pA D w → state.getReg .x8 = pA D N →
      state.getReg .x3 = BitVec.allOnes 64 >>> 32 →
      (∀ x, w ≤ x → x < N → state.getMem (pA D x) = BitVec.ofNat 64 (P x)) →
      ∃ finish, Runs Program.image state finish (7 * count) (7 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 1701) ∧
        (∀ k, 2 * w ≤ k → k < 2 * N → finish.getMem (limbA D k) = BitVec.ofNat 64 (unpack P k)) ∧
        (∀ address, (∀ k, 2 * w ≤ k → k < 2 * N → address ≠ limbA D k) →
          finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x6 → reg ≠ .x14 → reg ≠ .x15 → finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro w state h0 h; omega
  | succ count ih =>
    intro w state total _ pc r6 r8 r3 pmem
    have apart : state.getReg .x6 + 8#64 ≠ state.getReg .x6 := by
      rw [r6, pA_eight]; exact (pA_bA sD w w (by omega) (by omega)).symm
    have f1 := upBody_fields state pc apart
    have run1 := run_upBody state D sD w (by omega) pc r6
    let s1 := upBody state
    have x6 : s1.getReg .x6 = pA D (w + 1) := by rw [f1.2.1, r6, pA_succ]
    have x8 : s1.getReg .x8 = pA D N := by rw [f1.2.2.2 .x8 (by decide) (by decide) (by decide), r8]
    have v : state.getMem (state.getReg .x6) = BitVec.ofNat 64 (P w) := by rw [r6, pmem w le_rfl (by omega)]
    have lo : s1.getMem (limbA D (2 * w)) = BitVec.ofNat 64 (unpack P (2 * w)) := by
      rw [f1.2.2.1, limbA_pA, ← r6, if_neg (Ne.symm apart), if_pos rfl, v, r3, unpack_lo _ (hP w)]
      unfold unpack; rw [if_pos (by omega), show 2 * w / 2 = w by omega]
    have hi : s1.getMem (limbA D (2 * w + 1)) = BitVec.ofNat 64 (unpack P (2 * w + 1)) := by
      rw [f1.2.2.1, limbA_bA, ← pA_eight, ← r6, if_pos rfl, v, unpack_hi _ (hP w)]
      unfold unpack; rw [if_neg (by omega), show (2 * w + 1) / 2 = w by omega]
    have frame1 : ∀ address, address ≠ limbA D (2 * w) → address ≠ limbA D (2 * w + 1) →
        s1.getMem address = state.getMem address := by
      intro address h1 h2
      rw [f1.2.2.1, r6, pA_eight, if_neg (by rwa [← limbA_bA]), if_neg (by rwa [← limbA_pA])]
    have run2Pc := f1.1
    by_cases last : count = 0
    · subst last
      have run2 := run_bne_fall s1 1700 .x6 .x8 _ f1.1 (by decide) rfl (by rw [x6, x8, show w + 1 = N by omega])
      refine ⟨_, run1.thenDo run2, rfl, ?_, ?_, ?_⟩
      · intro k h1 h2
        rw [mem_pc]
        rcases (show k = 2 * w ∨ k = 2 * w + 1 by omega) with e | e <;> subst e
        · exact lo
        · exact hi
      · intro address outside
        rw [mem_pc, frame1 address (outside _ le_rfl (by omega)) (outside _ (by omega) (by omega))]
      · intro reg a b c; rw [reg_pc, f1.2.2.2 reg a b c]
    · have run2 := run_bne_taken s1 1700 .x6 .x8 _ f1.1 (by decide) rfl
        (by rw [x6, x8]; exact pA_ne sD _ _ (by omega) (by omega) (by omega))
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-24)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1694) := by
        show (upBody state).pc + _ = _; rw [f1.1]; decide
      obtain ⟨finish, run3, p3, mem3, frame3, regs3⟩ :=
        ih (w + 1) s2 (by omega) (by omega) pc2 (by rw [reg_pc, x6]) (by rw [reg_pc, x8])
          (by rw [reg_pc, f1.2.2.2 .x3 (by decide) (by decide) (by decide), r3])
          (by
            intro x h1 h2
            rw [mem_pc, frame1 _ (by rw [limbA_pA]; exact pA_ne sD _ _ (by omega) (by omega) (by omega))
              (by rw [limbA_bA]; exact pA_bA sD _ _ (by omega) (by omega)), pmem x (by omega) h2])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 6 + 1 + 7 * count = 7 * (count + 1) by ring] at run
      refine ⟨finish, run, p3, ?_, ?_, ?_⟩
      · intro k h1 h2
        by_cases hk : k < 2 * w + 2
        · rw [frame3 _ (fun y hy _ => limbA_ne sD _ _ (by omega) (by omega) (by omega)), mem_pc]
          rcases (show k = 2 * w ∨ k = 2 * w + 1 by omega) with e | e <;> subst e
          · exact lo
          · exact hi
        · exact mem3 k (by omega) h2
      · intro address outside
        rw [frame3 address (fun y h1 h2 => outside y (by omega) h2), mem_pc,
          frame1 address (outside _ le_rfl (by omega)) (outside _ (by omega) (by omega))]
      · intro reg a b c; rw [regs3 reg a b c, reg_pc, f1.2.2.2 reg a b c]

/-! ### Final length correction and return -/

def finInstructions : List Instr :=
  [.LD .x13 .x10 8, .SLLI .x14 .x13 3, .ADD .x14 .x14 .x10, .LD .x15 .x14 8, .SLTIU .x15 .x15 1,
   .SUB .x13 .x13 .x15, .SD .x10 .x13 8, .JALR .x0 .x1 0]
def finEnd (state : State) : State := finInstructions.foldl execInstrBr state

theorem fin_addr (D : BitVec 64) (L : Nat) (hL : L < 2 ^ 20) (h1 : 1 ≤ L) :
    (BitVec.ofNat 64 L <<< (3 : BitVec 6).toNat) + D + 8#64 = limbA D (L - 1) := by
  rw [shl3w]; unfold limbA wordAddress
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem fin_len (L t : Nat) (hL : L < 2 ^ 20) (h1 : 1 ≤ L) (ht : t < B) :
    BitVec.ofNat 64 L - (if (BitVec.ofNat 64 t).ult 1#64 = true then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 (if t = 0 then L - 1 else L) := by
  have hB : B = 2 ^ 32 := rfl
  by_cases h : t = 0
  · subst h; rw [if_pos (by decide), if_pos rfl]
    have one : (1 : BitVec 64).toNat = 1 := rfl
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, one]; omega
  · rw [if_neg, if_neg h]
    · apply BitVec.eq_of_toNat_eq; simp
    · simp only [BitVec.ult, BitVec.toNat_ofNat]; rw [hB] at ht; simp; omega

theorem finEnd_fields (state : State) (D : BitVec 64) (L t : Nat) (hL : L < 2 ^ 20) (h1 : 1 ≤ L) (ht : t < B)
    (r10 : state.getReg .x10 = D) (len : state.getMem (D + 8#64) = BitVec.ofNat 64 L)
    (top : state.getMem (limbA D (L - 1)) = BitVec.ofNat 64 t) :
    (finEnd state).pc = state.getReg .x1 &&& ~~~(1#64) ∧
    (∀ address, (finEnd state).getMem address =
      if address = D + 8#64 then BitVec.ofNat 64 (if t = 0 then L - 1 else L) else state.getMem address) ∧
    (∀ reg, reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → (finEnd state).getReg reg = state.getReg reg) := by
  simp only [finEnd, finInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, ext0, ext8, ext1, BitVec.add_zero, reg_zero, r10, len,
    fin_addr D L hL h1, top]
  refine ⟨?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  · rw [fin_len L t hL h1 ht]
  · intro reg a b c; cases reg <;> simp_all [reg_zero]

theorem run_fin (state : State) (D : BitVec 64) (sD : SlotSafe D) (L : Nat) (hL : L ≤ 400) (h1 : 1 ≤ L)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1701)) (r10 : state.getReg .x10 = D)
    (len : state.getMem (D + 8#64) = BitVec.ofNat 64 L) :
    Runs Program.image state (finEnd state) 8 8 := by
  apply run_path finInstructions [1701, 1702, 1703, 1704, 1705, 1706, 1707, 1708] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [finInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact load_ok _ _ _ _ D 8 sD (by decide) (by decide) (by simp [finInstructions, r10, ext8', wordAddress])
    · rfl
    · rfl
    · exact load_ok _ _ _ _ D (16 + 8 * (L - 1)) sD (by omega) (by omega) (by
        simp only [finInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, mem_pc, reduceCtorEq, ↓reduceIte, ext8, ext8', r10]
        rw [show D + 8#64 = D + 8#64 from rfl, len]
        exact fin_addr D L (by omega) h1)
    · rfl
    · rfl
    · exact store_ok _ _ _ _ D 8 sD (by decide) (by decide) (by
        simp [finInstructions, execInstrBr, reg_pc, reg_set, r10, ext8', wordAddress])
    · rfl
  · intro i; fin_cases i <;> rfl

end HermiteSVP.RiscvCandidate.MulWide
