import RiscvCandidate.ReductionCycles
import RiscvCandidate.MainReduceBlocks
import RiscvCandidate.MainWorkCalls
import RiscvCandidate.ProgramSetWordStored

/-!
Register-level update of one basis coordinate during size reduction.

Instruction 215 jumps to a straight-line block at the end of the image. The block
decodes the quotient and the source coordinate (each at most one limb), and the
target coordinate (at most two limbs), into signed 64-bit registers without
branches. It then computes `target - quotient * source` in a register and
tail-calls `set_word` with the return address preset to instruction 238, the
increment of the row loop.
-/
namespace HermiteSVP.RiscvCandidate.MainExecution

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramSetWord
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem reg_set (state : State) (dst reg : Reg) (word : BitVec 64) :
    (state.setReg dst word).getReg reg =
      if reg = .x0 then 0 else if reg = dst then word else state.getReg reg := by
  cases reg <;> cases dst <;> simp [MachineState.setReg, MachineState.getReg]
private theorem pc_set (state : State) (word : BitVec 64) : (state.setPC word).pc = word := rfl
private theorem reg_pc (state : State) (word : BitVec 64) (reg : Reg) :
    (state.setPC word).getReg reg = state.getReg reg := rfl
private theorem mem_pc (state : State) (word address : BitVec 64) :
    (state.setPC word).getMem address = state.getMem address := rfl
private theorem reg_zero (state : State) : state.getReg .x0 = 0#64 := rfl

/-! ### Branch-free decoders -/

/-- Signed value of a slot holding at most one limb. -/
def shortWord (state : State) (address : BitVec 64) : BitVec 64 :=
  ((state.getMem (address + signExtend12 16) &&& (0#64 - state.getMem (address + signExtend12 8))) ^^^
      (0#64 - state.getMem (address + signExtend12 0))) -
    (0#64 - state.getMem (address + signExtend12 0))

/-- Signed value of a slot holding at most two limbs. -/
def longWord (state : State) (address : BitVec 64) : BitVec 64 :=
  (((state.getMem (address + signExtend12 16) &&&
        (0#64 - if BitVec.ult 0#64 (state.getMem (address + signExtend12 8)) then 1#64 else 0#64)) +
      ((state.getMem (address + signExtend12 24) &&&
        ((if BitVec.ult (state.getMem (address + signExtend12 8)) (signExtend12 2) then 1#64 else 0#64) +
          signExtend12 (BitVec.ofInt 12 (-1)))) <<< (32 : BitVec 6).toNat)) ^^^
      (0#64 - state.getMem (address + signExtend12 0))) -
    (0#64 - state.getMem (address + signExtend12 0))

private theorem limbValue_last_lower (digits : List Nat) (nonempty : digits ≠ [])
    (top : digits.getLast! ≠ 0) : limbBase ^ (digits.length - 1) ≤ limbValue digits := by
  induction digits with
  | nil => exact absurd rfl nonempty
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [limbValue] at top ⊢
      omega
    | cons b tail =>
      have inner := ih (by simp) (by simpa using top)
      simp only [List.length_cons, Nat.add_sub_cancel] at inner ⊢
      rw [limbValue]
      have : limbBase ^ (tail.length + 1) = limbBase * limbBase ^ tail.length := by ring
      rw [this]
      have := Nat.mul_le_mul_left limbBase inner
      omega

theorem stores_length_le {state : State} {address : BitVec 64} {negative : Bool} {digits : List Nat}
    (stored : Stores state address negative digits) (count : Nat)
    (bound : (signedLimbValue negative digits).natAbs < limbBase ^ count) : digits.length ≤ count := by
  by_contra more
  have nonempty : digits ≠ [] := by
    intro h; subst h; simp at more
  have lower := limbValue_last_lower digits nonempty (stored.2.2.2.2.2.1 nonempty)
  have natAbs : (signedLimbValue negative digits).natAbs = limbValue digits := by
    unfold signedLimbValue; split <;> simp
  rw [natAbs] at bound
  have grow : limbBase ^ count ≤ limbBase ^ (digits.length - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem extend_zero : signExtend12 (0 : BitVec 12) = 0#64 := by decide
private theorem extend_eight : signExtend12 (8 : BitVec 12) = 8#64 := by decide
private theorem extend_sixteen : signExtend12 (16 : BitVec 12) = 16#64 := by decide
private theorem extend_twentyfour : signExtend12 (24 : BitVec 12) = 24#64 := by decide

private theorem allOnes_neg : BitVec.allOnes 64 = -1#64 := by decide

/-- Conditional negation by the mask `0 - sign`. -/
private theorem conditional_negate (v : BitVec 64) (negative : Bool) :
    (v ^^^ (0#64 - if negative then (1 : BitVec 64) else 0)) -
        (0#64 - if negative then (1 : BitVec 64) else 0) =
      if negative then -v else v := by
  cases negative
  · simp
  · have h : (0#64 - if true = true then (1 : BitVec 64) else 0) = BitVec.allOnes 64 := by decide
    rw [h, BitVec.xor_allOnes, BitVec.neg_eq_not_add, allOnes_neg, sub_neg_eq_add]
    rfl

private theorem ofInt_signed (negative : Bool) (value : Nat) :
    BitVec.ofInt 64 (if negative then -(value : Int) else (value : Int)) =
      if negative then -BitVec.ofNat 64 value else BitVec.ofNat 64 value := by
  cases negative <;> simp [BitVec.ofInt_neg]

private theorem short_mask (length : Nat) (short : length ≤ 1) :
    (0#64 - BitVec.ofNat 64 length) = if length = 0 then 0#64 else BitVec.allOnes 64 := by
  interval_cases length <;> decide

private theorem low_mask (length : Nat) (short : length ≤ 2) :
    (0#64 - if BitVec.ult 0#64 (BitVec.ofNat 64 length) then 1#64 else 0#64) =
      if length = 0 then 0#64 else BitVec.allOnes 64 := by
  interval_cases length <;> decide

private theorem high_mask (length : Nat) (short : length ≤ 2) :
    ((if BitVec.ult (BitVec.ofNat 64 length) (signExtend12 2) then 1#64 else 0#64) +
      signExtend12 (BitVec.ofInt 12 (-1))) = if length = 2 then BitVec.allOnes 64 else 0#64 := by
  interval_cases length <;> decide

private theorem two_limbs (a b : Nat) (ha : a < limbBase) (hb : b < limbBase) :
    BitVec.ofNat 64 a + (BitVec.ofNat 64 b <<< 32) = BitVec.ofNat 64 (a + limbBase * b) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 a + BitVec.ofNat 64 b * BitVec.ofNat 64 (2^32) = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  unfold limbBase
  congr 1
  ring

theorem shortWord_value {state : State} {address : BitVec 64} {negative : Bool} {digits : List Nat}
    (stored : Stores state address negative digits) (short : digits.length ≤ 1) :
    shortWord state address = BitVec.ofInt 64 (signedLimbValue negative digits) := by
  obtain ⟨sign, length0, _, valid, zeroSign, _, limbs⟩ := stored
  have length : state.getMem (address + 8#64) = BitVec.ofNat 64 digits.length := length0
  unfold shortWord signedLimbValue
  rw [extend_zero, extend_eight, extend_sixteen, BitVec.add_zero, sign, length,
    short_mask _ short, conditional_negate, ofInt_signed]
  match digits, short with
  | [], _ =>
    have : negative = false := zeroSign rfl
    subst this
    simp [limbValue]
  | [d], _ =>
    have limb := limbs ⟨0, by simp⟩
    simp only [limbAddress, List.getElem_cons_zero] at limb
    rw [show address + 16#64 = address + BitVec.ofNat 64 (16 + 8 * 0) by rfl, limb]
    simp only [List.length_singleton, Nat.one_ne_zero, ↓reduceIte, BitVec.and_allOnes, limbValue,
      Nat.mul_zero, Nat.add_zero]

theorem longWord_value {state : State} {address : BitVec 64} {negative : Bool} {digits : List Nat}
    (stored : Stores state address negative digits) (short : digits.length ≤ 2) :
    longWord state address = BitVec.ofInt 64 (signedLimbValue negative digits) := by
  obtain ⟨sign, length0, _, valid, zeroSign, _, limbs⟩ := stored
  have length : state.getMem (address + 8#64) = BitVec.ofNat 64 digits.length := length0
  unfold longWord signedLimbValue
  rw [extend_zero, extend_eight, extend_sixteen, extend_twentyfour, BitVec.add_zero, sign, length,
    low_mask _ short, high_mask _ short, conditional_negate, ofInt_signed]
  match digits, short with
  | [], _ =>
    have : negative = false := zeroSign rfl
    subst this
    simp [limbValue]
  | [d], _ =>
    have limb := limbs ⟨0, by simp⟩
    simp only [limbAddress, List.getElem_cons_zero] at limb
    rw [show address + 16#64 = address + BitVec.ofNat 64 (16 + 8 * 0) by rfl, limb]
    simp (config := { decide := true }) only [List.length_singleton, ↓reduceIte, BitVec.and_allOnes,
      BitVec.and_zero, BitVec.zero_shiftLeft, BitVec.add_zero, limbValue, Nat.mul_zero, Nat.add_zero]
  | [d, e], _ =>
    have limb0 := limbs ⟨0, by simp⟩
    have limb1 := limbs ⟨1, by simp⟩
    simp only [limbAddress, List.getElem_cons_zero, List.getElem_cons_succ] at limb0 limb1
    rw [show address + 16#64 = address + BitVec.ofNat 64 (16 + 8 * 0) by rfl, limb0,
      show address + 24#64 = address + BitVec.ofNat 64 (16 + 8 * 1) by rfl, limb1]
    have shift : (32 : BitVec 6).toNat = 32 := rfl
    simp (config := { decide := true }) only [List.length_cons, List.length_nil, ↓reduceIte,
      BitVec.and_allOnes, shift, two_limbs d e (valid d (by simp)) (valid e (by simp)), limbValue,
      Nat.mul_zero, Nat.add_zero]

/-! ### The block, in five straight-line segments -/

def fastAddressInstructions : List Instr :=
  [.JAL .x0 4464, .SLLI .x5 .x20 3, .ADD .x5 .x5 .x21, .SLLI .x5 .x5 12, .LUI .x15 256,
   .ADD .x5 .x5 .x15, .LUI .x7 528]
def fastAddress (state : State) : State := fastAddressInstructions.foldl execInstrBr state

def fastDecodeInstructions : List Instr :=
  [.LD .x8 .x7 8, .LD .x9 .x7 16, .SUB .x8 .x0 .x8, .AND .x9 .x9 .x8, .LD .x8 .x7 0,
   .SUB .x8 .x0 .x8, .XOR .x9 .x9 .x8, .SUB .x9 .x9 .x8,
   .LD .x8 .x5 8, .LD .x6 .x5 16, .SUB .x8 .x0 .x8, .AND .x6 .x6 .x8, .LD .x8 .x5 0,
   .SUB .x8 .x0 .x8, .XOR .x6 .x6 .x8, .SUB .x6 .x6 .x8]
def fastDecode (state : State) : State := fastDecodeInstructions.foldl execInstrBr state

def fastMul (state : State) : State := execInstrBr state (.MUL .x9 .x9 .x6)

def fastTargetInstructions : List Instr :=
  [.SLLI .x10 .x19 3, .ADD .x10 .x10 .x21, .SLLI .x10 .x10 12, .ADD .x10 .x10 .x15]
def fastTarget (state : State) : State := fastTargetInstructions.foldl execInstrBr state

def fastUpdateInstructions : List Instr :=
  [.LD .x11 .x10 8, .LD .x12 .x10 16, .LD .x13 .x10 24, .SLTU .x14 .x0 .x11,
   .SUB .x14 .x0 .x14, .AND .x12 .x12 .x14, .SLTIU .x14 .x11 2,
   .ADDI .x14 .x14 (BitVec.ofInt 12 (-1)), .AND .x13 .x13 .x14, .SLLI .x13 .x13 32,
   .ADD .x12 .x12 .x13, .LD .x11 .x10 0, .SUB .x11 .x0 .x11, .XOR .x12 .x12 .x11,
   .SUB .x12 .x12 .x11, .SUB .x11 .x12 .x9, .LUI .x1 1, .ADDI .x1 .x1 952,
   .JAL .x0 (BitVec.ofInt 21 (-3368))]
def fastUpdate (state : State) : State := fastUpdateInstructions.foldl execInstrBr state

theorem fastAddress_fields (state : State) (j i : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 215))
    (rj : state.getReg .x20 = BitVec.ofNat 64 j) (ri : state.getReg .x21 = BitVec.ofNat 64 i) :
    (fastAddress state).pc = BitVec.ofNat 64 (4096 + 4 * 1337) ∧
    (fastAddress state).getReg .x5 = reduceRowSlot false j i ∧
    (fastAddress state).getReg .x7 = workSlot 272 ∧
    (fastAddress state).getReg .x15 = 1048576#64 ∧
    (∀ address, (fastAddress state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x7 → reg ≠ .x15 →
      (fastAddress state).getReg reg = state.getReg reg) := by
  simp only [fastAddress, fastAddressInstructions, List.foldl_cons, List.foldl_nil,
    execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, pc, rj, ri]
  refine ⟨by simp [signExtend21], ?_, by decide, by decide, (by intro address; trivial), ?_⟩
  · rw [← reduceBasisAddress_calc]
    rfl
  · intro reg h5 h7 h15
    cases reg <;> simp_all [reg_zero]

theorem fastDecode_fields (state : State) :
    (fastDecode state).pc = state.pc + 64#64 ∧
    (fastDecode state).getReg .x9 = shortWord state (state.getReg .x7) ∧
    (fastDecode state).getReg .x6 = shortWord state (state.getReg .x5) ∧
    (∀ address, (fastDecode state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 →
      (fastDecode state).getReg reg = state.getReg reg) := by
  simp only [fastDecode, fastDecodeInstructions, List.foldl_cons, List.foldl_nil,
    execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte]
  refine ⟨by bv_omega, rfl, rfl, (by intro address; trivial), ?_⟩
  intro reg h6 h8 h9
  cases reg <;> simp_all [reg_zero]

theorem fastTarget_fields (state : State) (k i : Nat)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k) (ri : state.getReg .x21 = BitVec.ofNat 64 i)
    (base : state.getReg .x15 = 1048576#64) :
    (fastTarget state).pc = state.pc + 16#64 ∧
    (fastTarget state).getReg .x10 = reduceRowSlot false k i ∧
    (∀ address, (fastTarget state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x10 → (fastTarget state).getReg reg = state.getReg reg) := by
  simp only [fastTarget, fastTargetInstructions, List.foldl_cons, List.foldl_nil,
    execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, rk, ri, base]
  refine ⟨by bv_omega, ?_, (by intro address; trivial), ?_⟩
  · rw [← reduceBasisAddress_calc]
    rfl
  · intro reg h10
    cases reg <;> simp_all [reg_zero]

theorem fastUpdate_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1358)) :
    (fastUpdate state).pc = BitVec.ofNat 64 (4096 + 4 * 534) ∧
    (fastUpdate state).getReg .x11 = longWord state (state.getReg .x10) - state.getReg .x9 ∧
    (fastUpdate state).getReg .x10 = state.getReg .x10 ∧
    (fastUpdate state).getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 238) ∧
    (∀ address, (fastUpdate state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
      (fastUpdate state).getReg reg = state.getReg reg) := by
  simp only [fastUpdate, fastUpdateInstructions, List.foldl_cons, List.foldl_nil,
    execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, pc]
  refine ⟨(by first | rfl | (simp [signExtend21]; done) | (simp [signExtend21]; rfl)), rfl,
    (by first | rfl | trivial), (by first | rfl | (simp [signExtend12]; done) | (simp [signExtend12]; rfl)),
    (by intro address; trivial), ?_⟩
  intro reg h1 h11 h12 h13 h14
  cases reg <;> simp_all [reg_zero]

theorem slot_load (state : State) (rd rs : Reg) (off : BitVec 12) (index : Nat) (inside : index < 288)
    (reg : state.getReg rs = workSlot index) (offs : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24) :
    ordinaryStep state (.base (.LD rd rs off)) = some (execInstrBr state (.LD rd rs off)) := by
  change (if accessValid (state.getReg rs + signExtend12 off) 8 then some _ else none) = _
  have safe := workSlot_safe index inside
  have valid : accessValid (state.getReg rs + signExtend12 off) 8 = true := by
    rw [reg]
    rcases offs with h|h|h|h <;> subst h
    · simpa [wordAddress, signExtend12] using slotWord_access safe 0 (by decide)
    · simpa [wordAddress, signExtend12] using slotWord_access safe 1 (by decide)
    · simpa [wordAddress, signExtend12] using slotWord_access safe 2 (by decide)
    · simpa [wordAddress, signExtend12] using slotWord_access safe 3 (by decide)
  rw [valid]; rfl

theorem run_fastAddress (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 215)) :
    Runs Program.image state (fastAddress state) 7 7 := by
  apply run_path fastAddressInstructions [215,1331,1332,1333,1334,1335,1336] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [fastAddressInstructions, execInstrBr, MachineState.setPC, MachineState.setReg,
        signExtend21, pc] <;> rfl
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem run_fastDecode (state : State) (source : Nat) (inside : source < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1337))
    (r5 : state.getReg .x5 = workSlot source) (r7 : state.getReg .x7 = workSlot 272) :
    Runs Program.image state (fastDecode state) 16 16 := by
  apply run_path fastDecodeInstructions
    [1337,1338,1339,1340,1341,1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [fastDecodeInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> first
      | rfl
      | (refine slot_load _ _ _ _ 272 (by decide) ?_ (by decide)
         simp [fastDecodeInstructions, execInstrBr, reg_pc, reg_set, r7]
         done)
      | (refine slot_load _ _ _ _ source inside ?_ (by decide)
         simp [fastDecodeInstructions, execInstrBr, reg_pc, reg_set, r5])
  · intro i; fin_cases i <;> rfl

theorem run_fastMul (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1353)) :
    Runs Program.image state (fastMul state) 1 4 :=
  Runs.ordinary (fetch_of_code _ _ 1353 (.base (.MUL .x9 .x9 .x6)) (by decide) pc rfl) rfl

theorem run_fastTarget (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1354)) :
    Runs Program.image state (fastTarget state) 4 4 := by
  apply run_path fastTargetInstructions [1354,1355,1356,1357] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [fastTargetInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem run_fastUpdate (state : State) (target : Nat) (inside : target < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1358))
    (r10 : state.getReg .x10 = workSlot target) :
    Runs Program.image state (fastUpdate state) 19 19 := by
  apply run_path fastUpdateInstructions
    [1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,1368,1369,1370,1371,1372,1373,1374,1375,1376]
    state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [fastUpdateInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> first
      | rfl
      | (refine slot_load _ _ _ _ target inside ?_ (by decide)
         simp [fastUpdateInstructions, execInstrBr, reg_pc, reg_set, r10])
  · intro i; fin_cases i <;> rfl

theorem wordEnd_workEffect (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 534))
    (index : Nat) (inside : index < 288) (slot : state.getReg .x10 = workSlot index) :
    WorkEffect state (wordEnd state) [index] := by
  have fields := wordEnd_fields state pc
  refine ⟨?_, ?_⟩
  · intro reg saved
    apply fields.2.1 reg <;> rcases saved with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> decide
  · intro other otherInside outside offset bound
    have different : other ≠ index := by simpa using outside
    have disjoint := workSlot_disjoint other index otherInside inside different
    have safe := workSlot_safe other otherInside
    have targetSafe := workSlot_safe index inside
    rw [fields.2.2, slot]
    have h0 := wordAddress_separate safe targetSafe disjoint offset 0 bound (show 0 < 4096 by decide)
    have h8 := wordAddress_separate safe targetSafe disjoint offset 8 bound (show 8 < 4096 by decide)
    have h16 := wordAddress_separate safe targetSafe disjoint offset 16 bound (show 16 < 4096 by decide)
    have h24 := wordAddress_separate safe targetSafe disjoint offset 24 bound (show 24 < 4096 by decide)
    unfold wordAddress at h0 h8 h16 h24 ⊢
    simp only [BitVec.add_zero] at h0
    simp [h0, h8, h16, h24]

private theorem shortWord_memory {a b : State} (address : BitVec 64)
    (memory : ∀ x, b.getMem x = a.getMem x) : shortWord b address = shortWord a address := by
  simp only [shortWord, memory]
private theorem longWord_memory {a b : State} (address : BitVec 64)
    (memory : ∀ x, b.getMem x = a.getMem x) : longWord b address = longWord a address := by
  simp only [longWord, memory]

/-- One basis-coordinate update `target ← target - quotient * source` through the
register block and `set_word`. -/
theorem run_reduceCoordinateFast (state : State) (k j i : Nat) (quotient source target : Int)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 215))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (ri : state.getReg .x21 = BitVec.ofNat 64 i)
    (hk : k < 8) (hj : j < 8) (hi : i < 8)
    (qStored : StoresInt state (temporarySlot 16) quotient)
    (sourceStored : StoresInt state (reduceRowSlot false j i) source)
    (targetStored : StoresInt state (reduceRowSlot false k i) target)
    (qBound : quotient.natAbs ≤ 2^29) (sourceBound : source.natAbs ≤ 2^19)
    (targetBound : target.natAbs ≤ 2^52) (productBound : (quotient*source).natAbs ≤ 2^52) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ 68 ∧
      StoresInt finish (reduceRowSlot false k i) (target - quotient*source) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 238) ∧
      WorkEffect state finish [reduceRowWork false k i] := by
  have sourceIndex : reduceRowWork false j i < 288 := by
    have := reduceRowWork_lt false j i hj hi; omega
  have targetIndex : reduceRowWork false k i < 288 := by
    have := reduceRowWork_lt false k i hk hi; omega
  -- segment 1: addresses
  let s1 := fastAddress state
  have f1 := fastAddress_fields state j i pc rj ri
  have e1 : WorkEffect state s1 [] := by
    apply WorkEffect.of_memory _ f1.2.2.2.2.1
    intro reg saved
    apply f1.2.2.2.2.2 reg <;> rcases saved with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> decide
  have r5 : s1.getReg .x5 = workSlot (reduceRowWork false j i) :=
    f1.2.1.trans (reduceRowSlot_work false j i)
  -- segment 2: decode
  let s2 := fastDecode s1
  have f2 := fastDecode_fields s1
  have run2 := run_fastDecode s1 _ sourceIndex f1.1 r5 f1.2.2.1
  have e2 : WorkEffect s1 s2 [] := by
    apply WorkEffect.of_memory _ f2.2.2.2.1
    intro reg saved
    apply f2.2.2.2.2 reg <;> rcases saved with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> decide
  have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1353) := by rw [f2.1, f1.1]; rfl
  have q2 : s2.getReg .x9 = BitVec.ofInt 64 quotient := by
    rw [f2.2.1, f1.2.2.1, shortWord_memory _ f1.2.2.2.2.1]
    obtain ⟨negative, digits, stored, value⟩ := qStored
    rw [temporarySlot_work] at stored
    have short := stores_length_le stored 1 (by rw [value]; unfold limbBase; omega)
    rw [shortWord_value stored short, value]
  have src2 : s2.getReg .x6 = BitVec.ofInt 64 source := by
    rw [f2.2.2.1, f1.2.1, shortWord_memory _ f1.2.2.2.2.1]
    obtain ⟨negative, digits, stored, value⟩ := sourceStored
    have short := stores_length_le stored 1 (by rw [value]; unfold limbBase; omega)
    rw [shortWord_value stored short, value]
  -- segment 3: multiply
  let s3 := fastMul s2
  have run3 := run_fastMul s2 pc2
  have regs3 : ∀ reg, reg ≠ .x9 → s3.getReg reg = s2.getReg reg := by
    intro reg h9
    simp only [s3, fastMul, execInstrBr, reg_pc, reg_set]
    cases reg <;> simp_all [reg_zero]
  have mem3 : ∀ address, s3.getMem address = s2.getMem address := by
    intro address; rfl
  have prod3 : s3.getReg .x9 = BitVec.ofInt 64 quotient * BitVec.ofInt 64 source := by
    simp only [s3, fastMul, execInstrBr, reg_pc, reg_set, reduceCtorEq, ↓reduceIte, q2, src2]
  have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 1354) := by
    simp only [s3, fastMul, execInstrBr, pc_set, pc2]; rfl
  have e3 : WorkEffect s2 s3 [] := by
    apply WorkEffect.of_memory _ mem3
    intro reg saved
    apply regs3 reg; rcases saved with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> decide
  -- segment 4: target address
  have e123 := (e1.trans e2).trans e3
  have k3 : s3.getReg .x19 = BitVec.ofNat 64 k := (e123.main .x19 (by simp [MainRegister])).trans rk
  have i3 : s3.getReg .x21 = BitVec.ofNat 64 i := (e123.main .x21 (by simp [MainRegister])).trans ri
  have base3 : s3.getReg .x15 = 1048576#64 := by
    rw [regs3 .x15 (by decide), f2.2.2.2.2 .x15 (by decide) (by decide) (by decide), f1.2.2.2.1]
  let s4 := fastTarget s3
  have f4 := fastTarget_fields s3 k i k3 i3 base3
  have run4 := run_fastTarget s3 pc3
  have e4 : WorkEffect s3 s4 [] := by
    apply WorkEffect.of_memory _ f4.2.2.1
    intro reg saved
    apply f4.2.2.2 reg; rcases saved with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> decide
  have pc4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 1358) := by rw [f4.1, pc3]; rfl
  have r10 : s4.getReg .x10 = workSlot (reduceRowWork false k i) :=
    f4.2.1.trans (reduceRowSlot_work false k i)
  -- segment 5: update value
  let s5 := fastUpdate s4
  have f5 := fastUpdate_fields s4 pc4
  have run5 := run_fastUpdate s4 _ targetIndex pc4 r10
  have e5 : WorkEffect s4 s5 [] := by
    apply WorkEffect.of_memory _ f5.2.2.2.2.1
    intro reg saved
    apply f5.2.2.2.2.2 reg <;> rcases saved with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> decide
  have memory4 : ∀ address, s4.getMem address = state.getMem address := by
    intro address
    rw [f4.2.2.1, mem3, f2.2.2.2.1, f1.2.2.2.2.1]
  have t4 : longWord s4 (s4.getReg .x10) = BitVec.ofInt 64 target := by
    rw [f4.2.1, longWord_memory _ memory4]
    obtain ⟨negative, digits, stored, value⟩ := targetStored
    have short := stores_length_le stored 2 (by rw [value]; unfold limbBase; omega)
    rw [longWord_value stored short, value]
  have x9eq : s4.getReg .x9 = BitVec.ofInt 64 quotient * BitVec.ofInt 64 source := by
    rw [f4.2.2.2 .x9 (by decide), prod3]
  have value5 : s5.getReg .x11 = BitVec.ofInt 64 (target - quotient * source) := by
    rw [f5.2.1, t4, x9eq, ← BitVec.ofInt_mul,
      show target - quotient * source = target + -(quotient * source) by ring,
      BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
  have pc5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 534) := f5.1
  have slot5 : s5.getReg .x10 = workSlot (reduceRowWork false k i) := f5.2.2.1.trans r10
  -- set_word
  have safe5 : SlotSafe (s5.getReg .x10) := by rw [slot5]; exact workSlot_safe _ targetIndex
  obtain ⟨t6, run6, bound6⟩ := run_word s5 pc5 safe5
  have e6 := wordEnd_workEffect s5 pc5 _ targetIndex slot5
  have stored6 : StoresInt (wordEnd s5) (reduceRowSlot false k i) (target - quotient * source) := by
    refine ⟨wordNegative (s5.getReg .x11), wordDigits (wordMagnitude (s5.getReg .x11)), ?_, ?_⟩
    · have stored := wordEnd_stores s5 pc5
      rwa [slot5, ← reduceRowSlot_work] at stored
    · rw [wordEnd_value, value5]
      apply BitVec.toInt_ofInt_eq_self (by decide)
      · have := Int.natAbs_sub_le target (quotient * source)
        omega
      · have := Int.natAbs_sub_le target (quotient * source)
        omega
  refine ⟨wordEnd s5, 7 + 16 + 1 + 4 + 19 + t6, 7 + 16 + 4 + 4 + 19 + t6,
    ((((run_fastAddress state pc).thenDo run2).thenDo run3).thenDo run4 |>.thenDo run5).thenDo run6,
    by omega, stored6, ?_, ?_⟩
  · rw [(wordEnd_fields s5 pc5).1, f5.2.2.2.1]; rfl
  · simpa using ((((e1.trans e2).trans e3).trans e4).trans e5).trans e6

end HermiteSVP.RiscvCandidate.MainExecution
