import RiscvCandidate.ExactDivCode
import RiscvCandidate.AxpyMath
import RiscvCandidate.MainReduceBasisFast

/-!
Machine segments of the fused update `T ← T - q·S` at image indices 1517..1625.
-/
namespace HermiteSVP.RiscvCandidate.Axpy

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDiv
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ### Call prefixes -/

def nuInstructions : List Instr :=
  [.SLLI .x10 .x19 3, .ADD .x10 .x10 .x21, .SLLI .x10 .x10 12, .LUI .x15 320, .ADD .x10 .x10 .x15,
   .SLLI .x11 .x20 3, .ADD .x11 .x11 .x21, .SLLI .x11 .x11 12, .ADD .x11 .x11 .x15,
   .LUI .x1 1, .ADDI .x1 .x1 1060, .JAL .x0 44]
def nuEnd (state : State) : State := nuInstructions.foldl execInstrBr state

theorem lui320 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (320 : BitVec 20) <<< 12) = 1310720#64 := by decide
theorem lui448 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (448 : BitVec 20) <<< 12) = 0x1c0000#64 := by decide
theorem lui528 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (528 : BitVec 20) <<< 12) = 0x210000#64 := by decide

theorem nuEnd_fields (state : State) (k j i : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1517))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k) (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (ri : state.getReg .x21 = BitVec.ofNat 64 i) :
    (nuEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1539) ∧
    (nuEnd state).getReg .x10 = reduceRowSlot true k i ∧
    (nuEnd state).getReg .x11 = reduceRowSlot true j i ∧
    (nuEnd state).getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 265) ∧
    (∀ address, (nuEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x15 →
      (nuEnd state).getReg reg = state.getReg reg) := by
  simp only [nuEnd, nuInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, rk, rj, ri, lui320]
  refine ⟨by first | (simp [signExtend21]; done) | (simp [signExtend21]; rfl), ?_, ?_, by decide, fun _ => trivial, ?_⟩
  · rw [← reduceCoefficientAddress_calc]; rfl
  · rw [← reduceCoefficientAddress_calc]; rfl
  · intro reg h1 h10 h11 h15; cases reg <;> simp_all [reg_zero]

def pivotInstructions : List Instr :=
  [.SLLI .x10 .x19 3, .ADD .x10 .x10 .x20, .SLLI .x10 .x10 12, .LUI .x15 320, .ADD .x10 .x10 .x15,
   .SLLI .x11 .x24 12, .LUI .x15 448, .ADD .x11 .x11 .x15, .LUI .x1 1, .ADDI .x1 .x1 1152]
def pivotEnd (state : State) : State := pivotInstructions.foldl execInstrBr state

theorem pivotEnd_fields (state : State) (k j index : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1529))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k) (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (rnext : state.getReg .x24 = BitVec.ofNat 64 index) (hi : index ≤ 8) :
    (pivotEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1539) ∧
    (pivotEnd state).getReg .x10 = reduceRowSlot true k j ∧
    (pivotEnd state).getReg .x11 = workSlot (192 + index) ∧
    (pivotEnd state).getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 288) ∧
    (∀ address, (pivotEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x15 →
      (pivotEnd state).getReg reg = state.getReg reg) := by
  simp only [pivotEnd, pivotInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, rk, rj, rnext, lui320, lui448]
  refine ⟨by bv_omega, ?_, ?_, by decide, fun _ => trivial, ?_⟩
  · rw [← reduceCoefficientAddress_calc]; rfl
  · unfold workSlot indexedSlot Program.basisBase
    interval_cases index <;> decide
  · intro reg h1 h10 h11 h15; cases reg <;> simp_all [reg_zero]

/-! ### Decoding the quotient -/

def qInstructions : List Instr :=
  [.LUI .x5 528, .LD .x6 .x5 0, .LD .x7 .x5 8, .LD .x9 .x5 16,
   .SUB .x7 .x0 .x7, .AND .x9 .x9 .x7, .SUB .x6 .x0 .x6, .XOR .x9 .x9 .x6, .SUB .x9 .x9 .x6]
def qEnd (state : State) : State := qInstructions.foldl execInstrBr state

theorem slot272 : workSlot 272 = 0x210000#64 := by decide

theorem qEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1539)) :
    (qEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1548) ∧
    (qEnd state).getReg .x9 = MainExecution.shortWord state (workSlot 272) ∧
    (∀ address, (qEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x9 →
      (qEnd state).getReg reg = state.getReg reg) := by
  simp only [qEnd, qInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, lui528, slot272,
    MainExecution.shortWord, reg_zero]
  refine ⟨by bv_omega, by first | rfl | trivial, fun _ => trivial, ?_⟩
  intro reg h5 h6 h7 h9; cases reg <;> simp_all [reg_zero]

/-! ### Setup -/

def bitWord (b : Bool) : BitVec 64 := if b then 1#64 else 0#64

theorem max_word (a b : Nat) (ha : a < 2 ^ 20) (hb : b < 2 ^ 20) :
    ((BitVec.ofNat 64 a - BitVec.ofNat 64 b) &&&
        (0#64 - if BitVec.ult (BitVec.ofNat 64 b) (BitVec.ofNat 64 a) then (1 : BitVec 64) else 0)) +
      BitVec.ofNat 64 b = BitVec.ofNat 64 (max a b) := by
  by_cases h : b < a
  · have hu : BitVec.ult (BitVec.ofNat 64 b) (BitVec.ofNat 64 a) = true := by
      simp [BitVec.ult]; omega
    have m : (0#64 - (1 : BitVec 64)) = BitVec.allOnes 64 := by decide
    simp only [hu, ↓reduceIte, m, BitVec.and_allOnes, max_eq_left (show b ≤ a by omega)]
    bv_omega
  · have hu : BitVec.ult (BitVec.ofNat 64 b) (BitVec.ofNat 64 a) = false := by
      simp [BitVec.ult]; omega
    have z : (0#64 - (0 : BitVec 64)) = 0#64 := by decide
    simp only [hu, Bool.false_eq_true, ↓reduceIte, z, BitVec.and_zero, BitVec.zero_add,
      max_eq_right (show a ≤ b by omega)]

theorem one_word (a : Nat) (ha : a < 2 ^ 20) :
    BitVec.ofNat 64 a + (if BitVec.ult (BitVec.ofNat 64 a) (signExtend12 1) then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 (max a 1) := by
  rw [ult_one]
  by_cases h : a = 0
  · subst h; decide
  · have ne : BitVec.ofNat 64 a ≠ 0#64 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    simp only [ne, decide_false, Bool.false_eq_true, ↓reduceIte, max_eq_left (show 1 ≤ a by omega)]
    bv_omega

/-- Factor applied to the source magnitude: `-q` when the signs agree. -/
def effective (q : ℤ) (sigma rho : Bool) : ℤ := if sigma = rho then -q else q

theorem neg_word (v : BitVec 64) : (v ^^^ 18446744073709551615#64) - 18446744073709551615#64 = -v := by
  have h : (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 := by decide
  rw [h, BitVec.xor_allOnes, BitVec.neg_eq_not_add, BitVec.sub_eq_add_neg]
  congr 1

theorem effective_word (q : ℤ) (sigma rho : Bool) :
    (BitVec.ofInt 64 q ^^^ ((bitWord sigma ^^^ bitWord rho) + signExtend12 (BitVec.ofInt 12 (-1)))) -
        ((bitWord sigma ^^^ bitWord rho) + signExtend12 (BitVec.ofInt 12 (-1))) =
      BitVec.ofInt 64 (effective q sigma rho) := by
  have m1 : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 := by decide
  rw [m1]
  cases sigma <;> cases rho <;> simp [bitWord, effective, BitVec.ofInt_neg, neg_word]

def tAddr (T x : Nat) : BitVec 64 := wordAddress (workSlot T) (16 + 8 * x)

theorem addr_word (T L : Nat) : (BitVec.ofNat 64 L <<< (3 : BitVec 6).toNat) + workSlot T + 16#64 = tAddr T L := by
  unfold tAddr wordAddress
  rw [shl3]
  bv_omega

def setupAInstructions : List Instr :=
  [.LD .x5 .x10 0, .LD .x6 .x11 0, .XOR .x7 .x5 .x6, .ADDI .x7 .x7 (BitVec.ofInt 12 (-1)),
   .XOR .x9 .x9 .x7, .SUB .x9 .x9 .x7, .LD .x12 .x10 8, .LD .x13 .x11 8]
def setupA (state : State) : State := setupAInstructions.foldl execInstrBr state
def setupBInstructions : List Instr :=
  [.SUB .x14 .x12 .x13, .SLTU .x15 .x13 .x12, .SUB .x15 .x0 .x15, .AND .x14 .x14 .x15,
   .ADD .x14 .x14 .x13, .SLTIU .x15 .x14 1, .ADD .x14 .x14 .x15]
def setupB (state : State) : State := setupBInstructions.foldl execInstrBr state
def setupCInstructions : List Instr :=
  [.SLLI .x12 .x12 3, .ADD .x12 .x12 .x10, .ADDI .x12 .x12 16,
   .SLLI .x13 .x13 3, .ADD .x13 .x13 .x11, .ADDI .x13 .x13 16,
   .SLLI .x14 .x14 3, .ADD .x14 .x14 .x10, .ADDI .x14 .x14 16,
   .ADDI .x6 .x10 16, .ADDI .x7 .x11 16, .ADDI .x4 .x0 0, .ADDI .x3 .x0 (BitVec.ofInt 12 (-1)),
   .SRLI .x3 .x3 32]
def setupC (state : State) : State := setupCInstructions.foldl execInstrBr state

theorem setupA_fields (state : State) (T S : Nat) (sigma rho : Bool) (LT LS : Nat) (q : ℤ)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1548))
    (r10 : state.getReg .x10 = workSlot T) (r11 : state.getReg .x11 = workSlot S)
    (r9 : state.getReg .x9 = BitVec.ofInt 64 q)
    (mT : state.getMem (workSlot T) = bitWord sigma) (mS : state.getMem (workSlot S) = bitWord rho)
    (mLT : state.getMem (workSlot T + 8#64) = BitVec.ofNat 64 LT)
    (mLS : state.getMem (workSlot S + 8#64) = BitVec.ofNat 64 LS) :
    (setupA state).pc = BitVec.ofNat 64 (4096 + 4 * 1556) ∧
    (setupA state).getReg .x5 = bitWord sigma ∧
    (setupA state).getReg .x9 = BitVec.ofInt 64 (effective q sigma rho) ∧
    (setupA state).getReg .x12 = BitVec.ofNat 64 LT ∧
    (setupA state).getReg .x13 = BitVec.ofNat 64 LS ∧
    (∀ address, (setupA state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x9 → reg ≠ .x12 → reg ≠ .x13 →
      (setupA state).getReg reg = state.getReg reg) := by
  simp only [setupA, setupAInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r10, r11, r9,
    ext0, ext8, BitVec.add_zero, mT, mS, mLT, mLS]
  refine ⟨by bv_omega, by first | rfl | trivial, effective_word q sigma rho, by first | rfl | trivial,
    by first | rfl | trivial, fun _ => trivial, ?_⟩
  intro reg h5 h6 h7 h9 h12 h13; cases reg <;> simp_all [reg_zero]

theorem setupB_fields (state : State) (LT LS : Nat) (hT : LT ≤ 256) (hS : LS ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1556))
    (r12 : state.getReg .x12 = BitVec.ofNat 64 LT) (r13 : state.getReg .x13 = BitVec.ofNat 64 LS) :
    (setupB state).pc = BitVec.ofNat 64 (4096 + 4 * 1563) ∧
    (setupB state).getReg .x14 = BitVec.ofNat 64 (max (max LT LS) 1) ∧
    (∀ address, (setupB state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x14 → reg ≠ .x15 → (setupB state).getReg reg = state.getReg reg) := by
  simp only [setupB, setupBInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r12, r13, reg_zero]
  refine ⟨by bv_omega, ?_, fun _ => trivial, ?_⟩
  · rw [max_word LT LS (by omega) (by omega), one_word _ (by omega)]
  · intro reg h14 h15; cases reg <;> simp_all [reg_zero]

theorem setupC_fields (state : State) (T S LT LS n : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1563))
    (r10 : state.getReg .x10 = workSlot T) (r11 : state.getReg .x11 = workSlot S)
    (r12 : state.getReg .x12 = BitVec.ofNat 64 LT) (r13 : state.getReg .x13 = BitVec.ofNat 64 LS)
    (r14 : state.getReg .x14 = BitVec.ofNat 64 n) :
    (setupC state).pc = BitVec.ofNat 64 (4096 + 4 * 1577) ∧
    (setupC state).getReg .x12 = tAddr T LT ∧
    (setupC state).getReg .x13 = tAddr S LS ∧
    (setupC state).getReg .x14 = tAddr T n ∧
    (setupC state).getReg .x6 = tAddr T 0 ∧
    (setupC state).getReg .x7 = tAddr S 0 ∧
    (setupC state).getReg .x4 = 0#64 ∧
    (setupC state).getReg .x3 = mask32 ∧
    (∀ address, (setupC state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
      (setupC state).getReg reg = state.getReg reg) := by
  simp only [setupC, setupCInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r10, r11, r12, r13, r14,
    ext16, reg_zero]
  refine ⟨by bv_omega, addr_word T LT, addr_word S LS, addr_word T n, ?_, ?_, rfl, by decide,
    fun _ => trivial, ?_⟩
  · unfold tAddr wordAddress; rfl
  · unfold tAddr wordAddress; rfl
  · intro reg h3 h4 h6 h7 h12 h13 h14; cases reg <;> simp_all [reg_zero]

/-! ### Runs of the straight-line segments -/

theorem run_nu (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1517)) :
    Runs Program.image state (nuEnd state) 12 12 := by
  apply run_path nuInstructions [1517,1518,1519,1520,1521,1522,1523,1524,1525,1526,1527,1528] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [nuInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem run_pivotPrefix (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1529)) :
    Runs Program.image state (pivotEnd state) 10 10 := by
  apply run_path pivotInstructions [1529,1530,1531,1532,1533,1534,1535,1536,1537,1538] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [pivotInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem run_q (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1539)) :
    Runs Program.image state (qEnd state) 9 9 := by
  apply run_path qInstructions [1539,1540,1541,1542,1543,1544,1545,1546,1547] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [qInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> first
      | rfl
      | (refine slot_load _ _ _ _ 272 (by decide) ?_ (by decide)
         simp [qInstructions, execInstrBr, reg_pc, reg_set, lui528, slot272])
  · intro i; fin_cases i <;> rfl

theorem run_setupA (state : State) (T S : Nat) (hT : T < 288) (hS : S < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1548))
    (r10 : state.getReg .x10 = workSlot T) (r11 : state.getReg .x11 = workSlot S) :
    Runs Program.image state (setupA state) 8 8 := by
  apply run_path setupAInstructions [1548,1549,1550,1551,1552,1553,1554,1555] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [setupAInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> first
      | rfl
      | (refine slot_load _ _ _ _ T hT ?_ (by decide)
         simp [setupAInstructions, execInstrBr, reg_pc, reg_set, r10]; done)
      | (refine slot_load _ _ _ _ S hS ?_ (by decide)
         simp [setupAInstructions, execInstrBr, reg_pc, reg_set, r11])
  · intro i; fin_cases i <;> rfl

theorem run_setupB (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1556)) :
    Runs Program.image state (setupB state) 7 7 := by
  apply run_path setupBInstructions [1556,1557,1558,1559,1560,1561,1562] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [setupBInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem run_setupC (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1563)) :
    Runs Program.image state (setupC state) 14 14 := by
  apply run_path setupCInstructions [1563,1564,1565,1566,1567,1568,1569,1570,1571,1572,1573,1574,1575,1576] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [setupCInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### First pass: `|T| + e·|S|` with a signed carry -/

theorem bm64 (x : ℤ) (h1 : -2^63 ≤ x) (h2 : x < 2^63) : x.bmod (2^64) = x :=
  Int.bmod_eq_of_le_mul_two (by push_cast; omega) (by push_cast; omega)

theorem sra_ofInt (a : ℤ) (h1 : -2^63 ≤ a) (h2 : a < 2^63) :
    BitVec.sshiftRight (BitVec.ofInt 64 a) 32 = BitVec.ofInt 64 (a / 4294967296) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_ofInt, BitVec.toInt_ofInt, Int.shiftRight_eq_div_pow, bm64 a h1 h2]
  have q1 : -2^31 ≤ a / 2^32 := by omega
  have q2 : a / 2^32 < 2^31 := by omega
  push_cast
  have := bm64 (a / 4294967296) (by omega) (by omega)
  norm_num at this ⊢
  rw [this]

theorem sra63_ofInt (a : ℤ) (h1 : -2^63 ≤ a) (h2 : a < 2^63) :
    BitVec.sshiftRight (BitVec.ofInt 64 a) 63 = BitVec.ofInt 64 (if a < 0 then -1 else 0) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_ofInt, BitVec.toInt_ofInt, Int.shiftRight_eq_div_pow, bm64 a h1 h2]
  split <;> rename_i h
  · rw [bm64 _ (by omega) (by omega)]; push_cast; omega
  · rw [bm64 _ (by omega) (by omega)]; push_cast; omega

theorem mask_ofInt (a : ℤ) :
    (BitVec.ofInt 64 a &&& mask32) = BitVec.ofNat 64 (a % 4294967296).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [mask32, BitVec.toNat_and, BitVec.toNat_ofInt]
  have hm : (0xFFFFFFFF#64).toNat = 2^32 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  have h0 : 0 ≤ a % 2^32 := Int.emod_nonneg _ (by norm_num)
  have hl : a % 2^32 < 2^32 := Int.emod_lt_of_pos _ (by norm_num)
  push_cast
  have h64 : 0 ≤ a % 2^64 := Int.emod_nonneg _ (by norm_num)
  have : (a % 2^64).toNat % 2^32 = (a % 2^32).toNat := by
    zify [h64, h0]
    rw [Int.toNat_of_nonneg h64, Int.toNat_of_nonneg h0]
    rw [Int.emod_emod_of_dvd _ (by norm_num)]
  norm_num at this h0 hl ⊢
  rw [this, Nat.mod_eq_of_lt]
  omega

theorem acc_word (t s : ℕ) (e c : ℤ) :
    BitVec.ofNat 64 t + BitVec.ofInt 64 e * BitVec.ofNat 64 s + BitVec.ofInt 64 c =
      BitVec.ofInt 64 ((t : ℤ) + e * s + c) := by
  rw [BitVec.ofInt_add, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_natCast, BitVec.ofInt_natCast]

def pass1Instructions : List Instr :=
  [.LD .x8 .x6 0, .SLTU .x15 .x6 .x12, .SUB .x15 .x0 .x15, .AND .x8 .x8 .x15,
   .LD .x11 .x7 0, .SLTU .x15 .x7 .x13, .SUB .x15 .x0 .x15, .AND .x11 .x11 .x15,
   .MUL .x11 .x9 .x11, .ADD .x8 .x8 .x11, .ADD .x8 .x8 .x4,
   .AND .x11 .x8 .x3, .SD .x6 .x11 0, .SRAI .x4 .x8 32, .ADDI .x6 .x6 8, .ADDI .x7 .x7 8]
def pass1Body (state : State) : State := pass1Instructions.foldl execInstrBr state

def pass1Acc (state : State) : BitVec 64 :=
  (state.getMem (state.getReg .x6) &&&
      (0#64 - if BitVec.ult (state.getReg .x6) (state.getReg .x12) then (1 : BitVec 64) else 0)) +
    state.getReg .x9 * (state.getMem (state.getReg .x7) &&&
      (0#64 - if BitVec.ult (state.getReg .x7) (state.getReg .x13) then (1 : BitVec 64) else 0)) +
    state.getReg .x4

theorem pass1Body_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1577)) :
    (pass1Body state).pc = BitVec.ofNat 64 (4096 + 4 * 1593) ∧
    (pass1Body state).getReg .x4 = BitVec.sshiftRight (pass1Acc state) 32 ∧
    (pass1Body state).getReg .x6 = state.getReg .x6 + 8#64 ∧
    (pass1Body state).getReg .x7 = state.getReg .x7 + 8#64 ∧
    (∀ address, (pass1Body state).getMem address =
      if address = state.getReg .x6 then pass1Acc state &&& state.getReg .x3 else state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x15 →
      (pass1Body state).getReg reg = state.getReg reg) := by
  simp only [pass1Body, pass1Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, pass1Acc]
  refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  intro reg h4 h6 h7 h8 h11 h15; cases reg <;> simp_all [reg_zero]

theorem run_pass1Body (state : State) (T S j : Nat) (hT : T < 288) (hS : S < 288) (hj : j < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1577))
    (r6 : state.getReg .x6 = tAddr T j) (r7 : state.getReg .x7 = tAddr S j) :
    Runs Program.image state (pass1Body state) 16 19 := by
  have h := run_pathPriced pass1Instructions
    [1577,1578,1579,1580,1581,1582,1583,1584,1585,1586,1587,1588,1589,1590,1591,1592] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [pass1Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · refine load_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
        simp [pass1Instructions, r6, ext0', tAddr]
      all_goals try rfl
      · refine load_valid _ _ _ _ S (16 + 8 * j) hS (by omega) (by omega) ?_
        simp [pass1Instructions, execInstrBr, reg_pc, reg_set, r7, ext0', tAddr]
      · refine store_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
        simp [pass1Instructions, execInstrBr, reg_pc, reg_set, r6, ext0', tAddr])
  exact h

theorem tAddr_succ (T x : Nat) : tAddr T x + 8#64 = tAddr T (x + 1) := by
  unfold tAddr; rw [wordAddress_add]; congr 1

theorem tAddr_ne (T x y : Nat) (hT : T < 288) (hx : x ≤ 256) (hy : y ≤ 256) (h : x ≠ y) :
    tAddr T x ≠ tAddr T y :=
  wordAddress_ne T _ _ hT (by omega) (by omega) (by omega)

theorem tAddr_cross (T S x y : Nat) (hT : T < 288) (hS : S < 288) (hx : x ≤ 256) (hy : y ≤ 256)
    (h : T ≠ S) : tAddr T x ≠ tAddr S y :=
  slots_ne T S _ _ hT hS (by omega) (by omega) h

theorem tAddr_ult (T x y : Nat) (hT : T < 288) (hx : x ≤ 256) (hy : y ≤ 256) :
    BitVec.ult (tAddr T x) (tAddr T y) = decide (x < y) := by
  unfold tAddr; rw [wordAddress_ult T _ _ hT (by omega) (by omega)]; simp

theorem masked_load (w : BitVec 64) (f : ℕ → ℕ) (L j : ℕ) (T : Nat) (hT : T < 288) (hj : j ≤ 256) (hL : L ≤ 256)
    (value : j < L → w = BitVec.ofNat 64 (f j)) :
    (w &&& (0#64 - if BitVec.ult (tAddr T j) (tAddr T L) then (1 : BitVec 64) else 0)) =
      BitVec.ofNat 64 (fz f L j) := by
  rw [tAddr_ult T j L hT hj hL, mask_select]
  unfold fz
  by_cases h : j < L
  · simp [h, value h]
  · simp [h]

open AxpyMath ExactDivMath in
theorem run_pass1 (T S LT LS n : ℕ) (hT : T < 288) (hS : S < 288) (TS : T ≠ S) (hn : n ≤ 256)
    (hLT : LT ≤ 256) (hLS : LS ≤ 256) (tf sf : ℕ → ℕ) (ht : ∀ x, tf x < B) (hs : ∀ x, sf x < B)
    (e : ℤ) (E : ℕ) (he1 : -(E : ℤ) ≤ e) (he2 : e ≤ E) (hE : E ≤ 2 ^ 30) :
    ∀ (count j : ℕ) (state : State), j + count = n → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 1577) → state.getReg .x3 = mask32 →
      state.getReg .x9 = BitVec.ofInt 64 e →
      state.getReg .x12 = tAddr T LT → state.getReg .x13 = tAddr S LS → state.getReg .x14 = tAddr T n →
      state.getReg .x6 = tAddr T j → state.getReg .x7 = tAddr S j →
      state.getReg .x4 = BitVec.ofInt 64 (p1 (fz tf LT) (fz sf LS) e j).2 →
      (∀ x < j, state.getMem (tAddr T x) = BitVec.ofNat 64 ((p1 (fz tf LT) (fz sf LS) e j).1 x)) →
      (∀ x, j ≤ x → x < LT → state.getMem (tAddr T x) = BitVec.ofNat 64 (tf x)) →
      (∀ x < LS, state.getMem (tAddr S x) = BitVec.ofNat 64 (sf x)) →
      ∃ finish steps, Runs Program.image state finish steps (20 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 1594) ∧
        finish.getReg .x4 = BitVec.ofInt 64 (p1 (fz tf LT) (fz sf LS) e n).2 ∧
        (∀ x < n, finish.getMem (tAddr T x) = BitVec.ofNat 64 ((p1 (fz tf LT) (fz sf LS) e n).1 x)) ∧
        (∀ address, (∀ x < n, address ≠ tAddr T x) → finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x15 →
          finish.getReg reg = state.getReg reg) := by
  have hF : ∀ x, fz tf LT x < B := by intro x; unfold fz; split <;> [exact ht x; exact B_pos]
  have hG : ∀ x, fz sf LS x < B := by intro x; unfold fz; split <;> [exact hs x; exact B_pos]
  intro count
  induction count with
  | zero => intro j state h0 h; omega
  | succ count ih =>
    intro j state total _ pc r3 r9 r12 r13 r14 r6 r7 r4 memW memT memS
    have f1 := pass1Body_fields state pc
    have run1 := run_pass1Body state T S j hT hS (by omega) pc r6 r7
    let s1 := pass1Body state
    have regs1 := f1.2.2.2.2.2
    obtain ⟨_, _, c1, c2⟩ := p1_spec (fz tf LT) (fz sf LS) e E hF hG he1 he2 j
    set c := (p1 (fz tf LT) (fz sf LS) e j).2 with hc
    set W := (p1 (fz tf LT) (fz sf LS) e j).1 with hW
    have tload : (state.getMem (state.getReg .x6) &&&
        (0#64 - if BitVec.ult (state.getReg .x6) (state.getReg .x12) then (1 : BitVec 64) else 0)) =
        BitVec.ofNat 64 (fz tf LT j) := by
      rw [r6, r12]; exact masked_load _ tf LT j T hT (by omega) hLT (fun h => memT j le_rfl h)
    have sload : (state.getMem (state.getReg .x7) &&&
        (0#64 - if BitVec.ult (state.getReg .x7) (state.getReg .x13) then (1 : BitVec 64) else 0)) =
        BitVec.ofNat 64 (fz sf LS j) := by
      rw [r7, r13]; exact masked_load _ sf LS j S hS (by omega) hLS (fun h => memS j h)
    set a : ℤ := (fz tf LT j : ℤ) + e * (fz sf LS j : ℤ) + c with ha
    have acc : pass1Acc state = BitVec.ofInt 64 a := by
      unfold pass1Acc; rw [tload, sload, r9, r4, acc_word]
    have bounds : -2^63 ≤ a ∧ a < 2^63 := by
      have hft := hF j; have hgs := hG j
      rw [B_eq] at hft hgs
      have : e * (fz sf LS j : ℤ) ≤ E * 4294967295 := by
        have : (fz sf LS j : ℤ) ≤ 4294967295 := by omega
        have : (0 : ℤ) ≤ fz sf LS j := by positivity
        nlinarith
      have : -(E * 4294967295 : ℤ) ≤ e * (fz sf LS j : ℤ) := by
        have : (fz sf LS j : ℤ) ≤ 4294967295 := by omega
        have : (0 : ℤ) ≤ fz sf LS j := by positivity
        nlinarith
      constructor <;> omega
    have step : p1 (fz tf LT) (fz sf LS) e (j + 1) =
        (Function.update W j (a % 4294967296).toNat, a / 4294967296) := rfl
    have newCarry : s1.getReg .x4 = BitVec.ofInt 64 (p1 (fz tf LT) (fz sf LS) e (j + 1)).2 := by
      rw [f1.2.1, acc, sra_ofInt a bounds.1 bounds.2, step]
    have digit : pass1Acc state &&& state.getReg .x3 = BitVec.ofNat 64 ((a % 4294967296).toNat) := by
      rw [acc, r3, mask_ofInt]
    have mem1 : ∀ x < j + 1, s1.getMem (tAddr T x) =
        BitVec.ofNat 64 ((p1 (fz tf LT) (fz sf LS) e (j + 1)).1 x) := by
      intro x hx
      rw [f1.2.2.2.2.1, step]
      dsimp only
      by_cases hxj : x = j
      · subst hxj; rw [if_pos r6.symm, digit, Function.update_self]
      · rw [if_neg (by rw [r6]; exact tAddr_ne T x j hT (by omega) (by omega) hxj),
          Function.update_of_ne hxj, memW x (by omega)]
    have frame1 : ∀ address, address ≠ tAddr T j → s1.getMem address = state.getMem address := by
      intro address h; rw [f1.2.2.2.2.1, r6, if_neg h]
    have memT1 : ∀ x, j + 1 ≤ x → x < LT → s1.getMem (tAddr T x) = BitVec.ofNat 64 (tf x) := by
      intro x h1 h2
      rw [frame1 _ (tAddr_ne T x j hT (by omega) (by omega) (by omega)), memT x (by omega) h2]
    have memS1 : ∀ x < LS, s1.getMem (tAddr S x) = BitVec.ofNat 64 (sf x) := by
      intro x hx
      rw [frame1 _ (tAddr_cross T S j x hT hS (by omega) (by omega) TS).symm, memS x hx]
    have x6 : s1.getReg .x6 = tAddr T (j + 1) := by rw [f1.2.2.1, r6, tAddr_succ]
    have x7 : s1.getReg .x7 = tAddr S (j + 1) := by rw [f1.2.2.2.1, r7, tAddr_succ]
    have keep : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x15 →
        s1.getReg reg = state.getReg reg := regs1
    have x14 : s1.getReg .x14 = tAddr T n := by
      rw [keep .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r14]
    by_cases last : count = 0
    · subst last
      have same : s1.getReg .x6 = s1.getReg .x14 := by rw [x6, x14, show j + 1 = n by omega]
      have run2 := run_bne_fall s1 1593 .x6 .x14 _ f1.1 (by decide) rfl same
      refine ⟨_, _, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, newCarry, show j + 1 = n by omega]
      · intro x hx
        rw [mem_pc, ← show j + 1 = n by omega]
        exact mem1 x (by omega)
      · intro address outside
        rw [mem_pc, frame1 address (outside _ (by omega))]
      · intro reg h4 h6 h7 h8 h11 h15
        rw [reg_pc, keep reg h4 h6 h7 h8 h11 h15]
    · have different : s1.getReg .x6 ≠ s1.getReg .x14 := by
        rw [x6, x14]; exact tAddr_ne T _ _ hT (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1 1593 .x6 .x14 _ f1.1 (by decide) rfl different
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-64)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1577) := by
        show (pass1Body state).pc + signExtend13 (BitVec.ofInt 13 (-64)) = _
        rw [f1.1]; decide
      have k : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x15 →
          s2.getReg reg = state.getReg reg := by
        intro reg a b c d e f; rw [reg_pc]; exact keep reg a b c d e f
      obtain ⟨finish, steps, run3, p3, c3, mem3, frame3, regs3⟩ :=
        ih (j + 1) s2 (by omega) (by omega) pc2
        (by rw [k .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r3])
        (by rw [k .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r9])
        (by rw [k .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r12])
        (by rw [k .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r13])
        (by rw [reg_pc, x14]) (by rw [reg_pc, x6]) (by rw [reg_pc, x7]) (by rw [reg_pc, newCarry])
        (by intro x hx; rw [mem_pc, mem1 x hx]) (by intro x h1 h2; rw [mem_pc, memT1 x h1 h2])
        (by intro x hx; rw [mem_pc, memS1 x hx])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 19 + 1 + 20 * count = 20 * (count + 1) by ring] at run
      refine ⟨finish, _, run, p3, c3, mem3, ?_, ?_⟩
      · intro address outside
        rw [frame3 address outside, mem_pc, frame1 address (outside _ (by omega))]
      · intro reg h4 h6 h7 h8 h11 h15
        rw [regs3 reg h4 h6 h7 h8 h11 h15, k reg h4 h6 h7 h8 h11 h15]

/-! ### Between the passes -/

def midInstructions : List Instr :=
  [.SRAI .x15 .x4 63, .XOR .x4 .x4 .x15, .SUB .x4 .x4 .x15, .ADDI .x6 .x10 16, .ADDI .x8 .x0 0]
def midEnd (state : State) : State := midInstructions.foldl execInstrBr state

def signMask (c : ℤ) : ℤ := if c < 0 then -1 else 0

theorem abs_word (c : ℤ) :
    (BitVec.ofInt 64 c ^^^ BitVec.ofInt 64 (signMask c)) - BitVec.ofInt 64 (signMask c) =
      BitVec.ofInt 64 |c| := by
  unfold signMask
  by_cases h : c < 0
  · have m : BitVec.ofInt 64 (-1) = 18446744073709551615#64 := by decide
    rw [if_pos h, abs_of_neg h, m, neg_word, BitVec.ofInt_neg]
  · rw [if_neg h, abs_of_nonneg (by omega)]
    simp

theorem midEnd_fields (state : State) (T : Nat) (c : ℤ) (hc1 : -2^62 ≤ c) (hc2 : c < 2^62)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1594))
    (r4 : state.getReg .x4 = BitVec.ofInt 64 c) (r10 : state.getReg .x10 = workSlot T) :
    (midEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1599) ∧
    (midEnd state).getReg .x15 = BitVec.ofInt 64 (signMask c) ∧
    (midEnd state).getReg .x4 = BitVec.ofInt 64 |c| ∧
    (midEnd state).getReg .x6 = tAddr T 0 ∧
    (midEnd state).getReg .x8 = BitVec.ofInt 64 0 ∧
    (∀ address, (midEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x15 →
      (midEnd state).getReg reg = state.getReg reg) := by
  have sm : BitVec.sshiftRight (BitVec.ofInt 64 c) (63 : BitVec 6).toNat = BitVec.ofInt 64 (signMask c) :=
    sra63_ofInt c (by omega) (by omega)
  simp only [midEnd, midInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r4, r10, reg_zero, ext16, sm]
  refine ⟨by bv_omega, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | exact abs_word c | decide | (unfold tAddr wordAddress; rfl))
  intro reg h4 h6 h8 h15; cases reg <;> simp_all [reg_zero]

theorem run_mid (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1594)) :
    Runs Program.image state (midEnd state) 5 5 := by
  apply run_path midInstructions [1594,1595,1596,1597,1598] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [midInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### Second pass: conditional negation -/

def pass2Instructions : List Instr :=
  [.LD .x11 .x6 0, .XOR .x11 .x11 .x15, .SUB .x11 .x11 .x15, .ADD .x11 .x11 .x8,
   .AND .x13 .x11 .x3, .SD .x6 .x13 0, .SRAI .x8 .x11 32, .ADDI .x6 .x6 8]
def pass2Body (state : State) : State := pass2Instructions.foldl execInstrBr state

def pass2Acc (state : State) : BitVec 64 :=
  ((state.getMem (state.getReg .x6) ^^^ state.getReg .x15) - state.getReg .x15) + state.getReg .x8

theorem pass2Body_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1599)) :
    (pass2Body state).pc = BitVec.ofNat 64 (4096 + 4 * 1607) ∧
    (pass2Body state).getReg .x8 = BitVec.sshiftRight (pass2Acc state) 32 ∧
    (pass2Body state).getReg .x6 = state.getReg .x6 + 8#64 ∧
    (∀ address, (pass2Body state).getMem address =
      if address = state.getReg .x6 then pass2Acc state &&& state.getReg .x3 else state.getMem address) ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x13 →
      (pass2Body state).getReg reg = state.getReg reg) := by
  simp only [pass2Body, pass2Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, pass2Acc]
  refine ⟨?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  intro reg h6 h8 h11 h13; cases reg <;> simp_all [reg_zero]

theorem run_pass2Body (state : State) (T j : Nat) (hT : T < 288) (hj : j < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1599)) (r6 : state.getReg .x6 = tAddr T j) :
    Runs Program.image state (pass2Body state) 8 8 := by
  have h := run_pathPriced pass2Instructions
    [1599,1600,1601,1602,1603,1604,1605,1606] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [pass2Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · refine load_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
        simp [pass2Instructions, r6, ext0', tAddr]
      all_goals try rfl
      · refine store_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
        simp [pass2Instructions, execInstrBr, reg_pc, reg_set, r6, ext0', tAddr])
  exact h

theorem sign_word (w : ℕ) (neg : Bool) :
    (BitVec.ofNat 64 w ^^^ BitVec.ofInt 64 (if neg then -1 else 0)) - BitVec.ofInt 64 (if neg then -1 else 0) =
      BitVec.ofInt 64 (if neg then -(w : ℤ) else w) := by
  cases neg
  · simp
  · have m : BitVec.ofInt 64 (-1) = 18446744073709551615#64 := by decide
    simp only [↓reduceIte, m, neg_word, BitVec.ofInt_neg, BitVec.ofInt_natCast]

open AxpyMath ExactDivMath in
theorem run_pass2 (T n : ℕ) (hT : T < 288) (hn : n ≤ 256) (W : ℕ → ℕ) (hw : ∀ x, W x < B) (neg : Bool) :
    ∀ (count j : ℕ) (state : State), j + count = n → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 1599) → state.getReg .x3 = mask32 →
      state.getReg .x15 = BitVec.ofInt 64 (if neg then -1 else 0) →
      state.getReg .x14 = tAddr T n → state.getReg .x6 = tAddr T j →
      state.getReg .x8 = BitVec.ofInt 64 (p2 W neg j).2 →
      (∀ x < j, state.getMem (tAddr T x) = BitVec.ofNat 64 ((p2 W neg j).1 x)) →
      (∀ x, j ≤ x → x < n → state.getMem (tAddr T x) = BitVec.ofNat 64 (W x)) →
      ∃ finish steps, Runs Program.image state finish steps (9 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 1608) ∧
        finish.getReg .x8 = BitVec.ofInt 64 (p2 W neg n).2 ∧
        (∀ x < n, finish.getMem (tAddr T x) = BitVec.ofNat 64 ((p2 W neg n).1 x)) ∧
        (∀ address, (∀ x < n, address ≠ tAddr T x) → finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x13 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro j state h0 h; omega
  | succ count ih =>
    intro j state total _ pc r3 r15 r14 r6 r8 memV memW
    have f1 := pass2Body_fields state pc
    have run1 := run_pass2Body state T j hT (by omega) pc r6
    let s1 := pass2Body state
    have keep := f1.2.2.2.2
    obtain ⟨_, _, c1, c2⟩ := p2_spec W neg hw j
    set c := (p2 W neg j).2 with hc
    set V := (p2 W neg j).1 with hV
    set a : ℤ := (if neg then -(W j : ℤ) else (W j : ℤ)) + c with ha
    have acc : pass2Acc state = BitVec.ofInt 64 a := by
      unfold pass2Acc
      rw [r6, memW j le_rfl (by omega), r15, sign_word, r8, ← BitVec.ofInt_add]
    have wj := hw j
    rw [B_eq] at wj
    have bounds : -2^63 ≤ a ∧ a < 2^63 := by
      constructor <;> cases neg <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;> omega
    have step : p2 W neg (j + 1) = (Function.update V j (a % 4294967296).toNat, a / 4294967296) := rfl
    have newCarry : s1.getReg .x8 = BitVec.ofInt 64 (p2 W neg (j + 1)).2 := by
      rw [f1.2.1, acc, sra_ofInt a bounds.1 bounds.2, step]
    have digit : pass2Acc state &&& state.getReg .x3 = BitVec.ofNat 64 ((a % 4294967296).toNat) := by
      rw [acc, r3, mask_ofInt]
    have mem1 : ∀ x < j + 1, s1.getMem (tAddr T x) = BitVec.ofNat 64 ((p2 W neg (j + 1)).1 x) := by
      intro x hx
      rw [f1.2.2.2.1, step]
      dsimp only
      by_cases hxj : x = j
      · subst hxj; rw [if_pos r6.symm, digit, Function.update_self]
      · rw [if_neg (by rw [r6]; exact tAddr_ne T x j hT (by omega) (by omega) hxj),
          Function.update_of_ne hxj, memV x (by omega)]
    have frame1 : ∀ address, address ≠ tAddr T j → s1.getMem address = state.getMem address := by
      intro address h; rw [f1.2.2.2.1, r6, if_neg h]
    have memW1 : ∀ x, j + 1 ≤ x → x < n → s1.getMem (tAddr T x) = BitVec.ofNat 64 (W x) := by
      intro x h1 h2
      rw [frame1 _ (tAddr_ne T x j hT (by omega) (by omega) (by omega)), memW x (by omega) h2]
    have x6 : s1.getReg .x6 = tAddr T (j + 1) := by rw [f1.2.2.1, r6, tAddr_succ]
    have x14 : s1.getReg .x14 = tAddr T n := by
      rw [keep .x14 (by decide) (by decide) (by decide) (by decide), r14]
    by_cases last : count = 0
    · subst last
      have same : s1.getReg .x6 = s1.getReg .x14 := by rw [x6, x14, show j + 1 = n by omega]
      have run2 := run_bne_fall s1 1607 .x6 .x14 _ f1.1 (by decide) rfl same
      refine ⟨_, _, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, newCarry, show j + 1 = n by omega]
      · intro x hx
        rw [mem_pc, ← show j + 1 = n by omega]
        exact mem1 x (by omega)
      · intro address outside
        rw [mem_pc, frame1 address (outside _ (by omega))]
      · intro reg h6 h8 h11 h13
        rw [reg_pc, keep reg h6 h8 h11 h13]
    · have different : s1.getReg .x6 ≠ s1.getReg .x14 := by
        rw [x6, x14]; exact tAddr_ne T _ _ hT (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1 1607 .x6 .x14 _ f1.1 (by decide) rfl different
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-32)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1599) := by
        show (pass2Body state).pc + signExtend13 (BitVec.ofInt 13 (-32)) = _
        rw [f1.1]; decide
      have k : ∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x13 →
          s2.getReg reg = state.getReg reg := by
        intro reg a b c d; rw [reg_pc]; exact keep reg a b c d
      obtain ⟨finish, steps, run3, p3, c3, mem3, frame3, regs3⟩ :=
        ih (j + 1) s2 (by omega) (by omega) pc2
        (by rw [k .x3 (by decide) (by decide) (by decide) (by decide), r3])
        (by rw [k .x15 (by decide) (by decide) (by decide) (by decide), r15])
        (by rw [reg_pc, x14]) (by rw [reg_pc, x6]) (by rw [reg_pc, newCarry])
        (by intro x hx; rw [mem_pc, mem1 x hx]) (by intro x h1 h2; rw [mem_pc, memW1 x h1 h2])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 8 + 1 + 9 * count = 9 * (count + 1) by ring] at run
      refine ⟨finish, _, run, p3, c3, mem3, ?_, ?_⟩
      · intro address outside
        rw [frame3 address outside, mem_pc, frame1 address (outside _ (by omega))]
      · intro reg h6 h8 h11 h13
        rw [regs3 reg h6 h8 h11 h13, k reg h6 h8 h11 h13]

/-! ### Top digit -/

def postInstructions : List Instr :=
  [.ADD .x4 .x4 .x8, .SD .x14 .x4 0, .ADDI .x14 .x14 8, .ADDI .x12 .x10 16]
def postEnd (state : State) : State := postInstructions.foldl execInstrBr state

theorem postEnd_fields (state : State) (T n : Nat) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1608))
    (r14 : state.getReg .x14 = tAddr T n) (r10 : state.getReg .x10 = workSlot T) :
    (postEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1612) ∧
    (postEnd state).getReg .x14 = tAddr T (n + 1) ∧
    (postEnd state).getReg .x12 = tAddr T 0 ∧
    (∀ address, (postEnd state).getMem address =
      if address = tAddr T n then state.getReg .x4 + state.getReg .x8 else state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x12 → reg ≠ .x14 → (postEnd state).getReg reg = state.getReg reg) := by
  simp only [postEnd, postInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, ext16, BitVec.add_zero, reg_zero, r14, r10]
  refine ⟨by bv_omega, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | exact tAddr_succ T n | (unfold tAddr wordAddress; rfl))
  intro reg h4 h12 h14; cases reg <;> simp_all [reg_zero]

theorem run_post (state : State) (T n : Nat) (hT : T < 288) (hn : n ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1608)) (r14 : state.getReg .x14 = tAddr T n) :
    Runs Program.image state (postEnd state) 4 4 := by
  apply run_path postInstructions [1608,1609,1610,1611] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [postInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · rfl
    · refine store_valid _ _ _ _ T (16 + 8 * n) hT (by omega) (by omega) ?_
      simp [postInstructions, execInstrBr, reg_pc, reg_set, r14, ext0', tAddr]
    · rfl
    · rfl
  · intro i; fin_cases i <;> rfl

/-! ### Trimming leading zero digits -/

theorem tAddr_ne' (T x y : Nat) (hT : T < 288) (hx : x ≤ 400) (hy : y ≤ 400) (h : x ≠ y) :
    tAddr T x ≠ tAddr T y :=
  wordAddress_ne T _ _ hT (by omega) (by omega) (by omega)

theorem tAddr_pred (T k : Nat) : tAddr T (k + 1) + -8#64 = tAddr T k := ExactDiv.qAddr_pred T k

def axAdvanceInstructions : List Instr :=
  [.ADDI .x14 .x14 (BitVec.ofInt 12 (-8)), .JAL .x0 (BitVec.ofInt 21 (-16))]
def axAdvance (state : State) : State := axAdvanceInstructions.foldl execInstrBr state

theorem axAdvance_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1615)) :
    (axAdvance state).pc = BitVec.ofNat 64 (4096 + 4 * 1612) ∧
    (axAdvance state).getReg .x14 = state.getReg .x14 + -8#64 ∧
    (∀ address, (axAdvance state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x14 → (axAdvance state).getReg reg = state.getReg reg) := by
  simp only [axAdvance, axAdvanceInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ExactDiv.extm8]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | (simp [signExtend21]; done) | (simp [signExtend21]; rfl))
  intro reg h; cases reg <;> simp_all [reg_zero]

theorem run_axAdvance (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1615)) :
    Runs Program.image state (axAdvance state) 2 2 := by
  apply run_path axAdvanceInstructions [1615, 1616] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [axAdvanceInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem run_axLoad (state : State) (T k : Nat) (hT : T < 288) (hk : k ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1613)) (r14 : state.getReg .x14 = tAddr T (k + 1)) :
    Runs Program.image state (ExactDiv.trimLoad state) 1 1 :=
  Runs.ordinary (fetch_of_code _ _ 1613 (.base (.LD .x13 .x14 (BitVec.ofInt 12 (-8)))) (by decide) pc rfl)
    (load_valid state .x13 .x14 _ T (16 + 8 * k) hT (by omega) (by omega)
      (by rw [r14, ExactDiv.extm8, tAddr_pred]; rfl))

/-- Trimming `m` zero digits below position `k`, stopping at a nonzero digit or at the base. -/
theorem run_axTrim (T : Nat) (hT : T < 288) : ∀ (m k : Nat) (state : State),
    k ≤ 257 → m ≤ k →
    state.pc = BitVec.ofNat 64 (4096 + 4 * 1612) →
    state.getReg .x14 = tAddr T k → state.getReg .x12 = tAddr T 0 →
    (∀ z < m, state.getMem (tAddr T (k - 1 - z)) = 0#64) →
    (m = k ∨ state.getMem (tAddr T (k - 1 - m)) ≠ 0#64) →
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ 5 * m + 3 ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 1617) ∧
      finish.getReg .x14 = tAddr T (k - m) ∧
      (∀ address, finish.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x13 → reg ≠ .x14 → finish.getReg reg = state.getReg reg) := by
  intro m
  induction m with
  | zero =>
    intro k state hk _ pc r14 r12 _ stop
    by_cases k0 : k = 0
    · subst k0
      have run1 := run_beq_taken state 1612 .x14 .x12 20 pc (by decide) rfl (by rw [r14, r12])
      refine ⟨_, _, _, run1, by omega, ?_, ?_, ?_, ?_⟩
      · rw [pc_set, pc]; rfl
      · rw [reg_pc, r14]
      · intro address; rw [mem_pc]
      · intro reg _ _; rw [reg_pc]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have nonzero : state.getMem (tAddr T k') ≠ 0#64 := by
        rcases stop with h | h
        · omega
        · simpa using h
      have run1 := run_beq_fall state 1612 .x14 .x12 20 pc (by decide) rfl (by
        rw [r14, r12]; exact tAddr_ne' T _ _ hT (by omega) (by omega) (by omega))
      set s1 := state.setPC (BitVec.ofNat 64 (4096 + 4 * (1612 + 1)))
      have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 1613) := rfl
      have f2 := ExactDiv.trimLoad_fields s1
      have run2 := run_axLoad s1 T k' hT (by omega) pc1 (by rw [reg_pc, r14])
      have x13 : (ExactDiv.trimLoad s1).getReg .x13 = state.getMem (tAddr T k') := by
        rw [f2.2.1, reg_pc, r14, tAddr_pred, mem_pc]
      have pc2 : (ExactDiv.trimLoad s1).pc = BitVec.ofNat 64 (4096 + 4 * 1614) := by rw [f2.1, pc1]; rfl
      have run3 := run_bne_taken (ExactDiv.trimLoad s1) 1614 .x13 .x0 12 pc2 (by decide) rfl (by
        rw [x13, reg_zero]; exact nonzero)
      refine ⟨_, _, _, (run1.thenDo run2).thenDo run3, by omega, ?_, ?_, ?_, ?_⟩
      · rw [pc_set, pc2]; rfl
      · rw [reg_pc, f2.2.2.2 .x14 (by decide), reg_pc, r14]; rfl
      · intro address; rw [mem_pc, f2.2.2.1, mem_pc]
      · intro reg h13 h14; rw [reg_pc, f2.2.2.2 reg h13, reg_pc]
  | succ m ih =>
    intro k state hk hm pc r14 r12 zeros stop
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have run1 := run_beq_fall state 1612 .x14 .x12 20 pc (by decide) rfl (by
      rw [r14, r12]; exact tAddr_ne' T _ _ hT (by omega) (by omega) (by omega))
    set s1 := state.setPC (BitVec.ofNat 64 (4096 + 4 * (1612 + 1)))
    have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 1613) := rfl
    have f2 := ExactDiv.trimLoad_fields s1
    have run2 := run_axLoad s1 T k' hT (by omega) pc1 (by rw [reg_pc, r14])
    have x13 : (ExactDiv.trimLoad s1).getReg .x13 = 0#64 := by
      rw [f2.2.1, reg_pc, r14, tAddr_pred, mem_pc]; simpa using zeros 0 (by omega)
    have pc2 : (ExactDiv.trimLoad s1).pc = BitVec.ofNat 64 (4096 + 4 * 1614) := by rw [f2.1, pc1]; rfl
    have run3 := run_bne_fall (ExactDiv.trimLoad s1) 1614 .x13 .x0 12 pc2 (by decide) rfl (by rw [x13, reg_zero])
    set s3 := (ExactDiv.trimLoad s1).setPC (BitVec.ofNat 64 (4096 + 4 * (1614 + 1)))
    have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 1615) := rfl
    have f4 := axAdvance_fields s3 pc3
    have run4 := run_axAdvance s3 pc3
    have r14' : (axAdvance s3).getReg .x14 = tAddr T k' := by
      rw [f4.2.1, reg_pc, f2.2.2.2 .x14 (by decide), reg_pc, r14, tAddr_pred]
    have r12' : (axAdvance s3).getReg .x12 = tAddr T 0 := by
      rw [f4.2.2.2 .x12 (by decide), reg_pc, f2.2.2.2 .x12 (by decide), reg_pc, r12]
    have mem4 : ∀ address, (axAdvance s3).getMem address = state.getMem address := by
      intro address; rw [f4.2.2.1, mem_pc, f2.2.2.1, mem_pc]
    obtain ⟨finish, steps, cycles, run5, budget5, p5, x14', m5, r5⟩ :=
      ih k' (axAdvance s3) (by omega) (by omega) f4.1 r14' r12'
      (by intro z hz; rw [mem4, show k' - 1 - z = k' + 1 - 1 - (z + 1) by omega]; exact zeros (z + 1) (by omega))
      (by
        rcases stop with h | h
        · left; omega
        · right; rw [mem4, show k' - 1 - m = k' + 1 - 1 - (m + 1) by omega]; exact h)
    refine ⟨finish, _, _, ((run1.thenDo run2).thenDo run3).thenDo (run4.thenDo run5), by omega, p5, ?_, ?_, ?_⟩
    · rw [x14', show k' - m = k' + 1 - (m + 1) by omega]
    · intro address; rw [m5, mem4]
    · intro reg h13 h14
      rw [r5 reg h13 h14, f4.2.2.2 reg h14, reg_pc, f2.2.2.2 reg h13, reg_pc]

/-! ### Length, sign, and return -/

def lenInstructions : List Instr :=
  [.SUB .x13 .x14 .x12, .SRLI .x13 .x13 3, .SD .x10 .x13 8, .SRLI .x15 .x15 63, .XOR .x5 .x5 .x15,
   .SLTU .x13 .x0 .x13, .AND .x5 .x5 .x13, .SD .x10 .x5 0, .JALR .x0 .x1 0]
def lenEnd (state : State) : State := lenInstructions.foldl execInstrBr state

theorem len_word (T L : Nat) (hL : L ≤ 400) :
    (tAddr T L - tAddr T 0) >>> (3 : BitVec 6).toNat = BitVec.ofNat 64 L := by
  unfold tAddr wordAddress
  rw [show workSlot T + BitVec.ofNat 64 (16 + 8 * L) - (workSlot T + BitVec.ofNat 64 (16 + 8 * 0)) =
      BitVec.ofNat 64 (8 * L) by
    rw [show 16 + 8 * L = 8 * L + 16 by ring, ← BitVec.ofNat_add_ofNat]
    ring_nf]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have : (3 : BitVec 6).toNat = 3 := rfl
  rw [this]
  omega

theorem sign_bit (c : ℤ) : BitVec.ofInt 64 (signMask c) >>> (63 : BitVec 6).toNat = bitWord (decide (c < 0)) := by
  unfold signMask bitWord
  by_cases h : c < 0 <;> simp [h] <;> decide

theorem nonzero_bit (L : Nat) (hL : L ≤ 400) :
    (if BitVec.ult 0#64 (BitVec.ofNat 64 L) then (1 : BitVec 64) else 0) = bitWord (decide (L ≠ 0)) := by
  unfold bitWord
  by_cases h : L = 0
  · subst h; decide
  · have : BitVec.ult 0#64 (BitVec.ofNat 64 L) = true := by simp [BitVec.ult]; omega
    simp [this, h]

theorem bit_logic (a b c : Bool) : (bitWord a ^^^ bitWord b) &&& bitWord c = bitWord ((a ^^ b) && c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem lenEnd_fields (state : State) (T L : Nat) (sigma : Bool) (c : ℤ) (hL : L ≤ 400)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1617))
    (r10 : state.getReg .x10 = workSlot T) (r12 : state.getReg .x12 = tAddr T 0)
    (r14 : state.getReg .x14 = tAddr T L) (r5 : state.getReg .x5 = bitWord sigma)
    (r15 : state.getReg .x15 = BitVec.ofInt 64 (signMask c)) :
    (lenEnd state).pc = state.getReg .x1 &&& ~~~(1#64) ∧
    (∀ address, (lenEnd state).getMem address =
      if address = workSlot T then bitWord ((sigma ^^ decide (c < 0)) && decide (L ≠ 0))
      else if address = workSlot T + 8#64 then BitVec.ofNat 64 L else state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x13 → reg ≠ .x15 → (lenEnd state).getReg reg = state.getReg reg) := by
  simp only [lenEnd, lenInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, r10, r12, r14, r5, r15,
    len_word T L hL, sign_bit, nonzero_bit L hL, bit_logic]
  refine ⟨?_, ?_, ?_⟩
  · first | rfl | trivial
  · intro address
    by_cases h0 : address = workSlot T
    · simp [h0]
    · simp [h0]
  · intro reg h5 h13 h15; cases reg <;> simp_all [reg_zero]

theorem run_len (state : State) (T : Nat) (hT : T < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1617)) (r10 : state.getReg .x10 = workSlot T) :
    Runs Program.image state (lenEnd state) 9 9 := by
  apply run_path lenInstructions [1617,1618,1619,1620,1621,1622,1623,1624,1625] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [lenInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro k; fin_cases k
    all_goals try rfl
    · refine store_valid _ _ _ _ T 8 hT (by decide) (by decide) ?_
      simp [lenInstructions, execInstrBr, reg_pc, reg_set, r10, ext8', wordAddress]
    · refine store_valid _ _ _ _ T 0 hT (by decide) (by decide) ?_
      simp [lenInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, r10, ext0', wordAddress]
  · intro i; fin_cases i <;> rfl

end HermiteSVP.RiscvCandidate.Axpy
