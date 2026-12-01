import RiscvCandidate.ProgramDivSeedMath
import RiscvCandidate.ProgramNormalize

/-! Select and store the number of initial dividend limbs in the remainder. -/
namespace HermiteSVP.RiscvCandidate.ProgramDivSeed
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize

set_option maxRecDepth 20000
set_option maxHeartbeats 1400000

theorem wordNat {a : Nat} (small : a < 2^64) :
    (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

theorem wordSub {a b : Nat} (order : b ≤ a) (small : a < 2^64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a-b) := by
  have aNat := wordNat small
  have bNat : (BitVec.ofNat 64 b).toNat = b := wordNat (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by simpa only [BitVec.le_def, aNat, bNat] using order),
    aNat, bNat, wordNat (by omega)]

theorem wordShift (a bits : Nat) :
    BitVec.ofNat 64 a <<< bits = BitVec.ofNat 64 (a * 2^bits) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem wordReadCount {a : Nat} (small : a ≤ 256) :
    BitVec.ofNat 64 (32*a) >>> 5 = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, wordNat (by omega), wordNat (by omega), Nat.shiftRight_eq_div_pow]
  omega

theorem wordLess {a b : Nat} (ha : a ≤ 256) (hb : b ≤ 256) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a<b) := by
  unfold BitVec.ult
  rw [wordNat (by omega), wordNat (by omega)]

theorem wordZero {a : Nat} (bound : a ≤ 256) :
    BitVec.ofNat 64 a = 0 ↔ a = 0 := by
  constructor
  · intro equal
    have value := congrArg BitVec.toNat equal
    rwa [wordNat (by omega)] at value
  · rintro rfl
    rfl

@[local simp] theorem regSetMem (state : State) (address value : Word) (reg : Reg) :
    (state.setMem address value).getReg reg = state.getReg reg := by cases reg <;> rfl
@[local simp] theorem regSetReg (state : State) (dst reg : Reg) (value : Word) :
    (state.setReg dst value).getReg reg =
      if dst = .x0 then state.getReg reg else if reg = dst then value else state.getReg reg := by
  cases dst <;> cases reg <;> rfl
@[local simp] theorem memSetMem (state : State) (address value location : Word) :
    (state.setMem address value).getMem location =
      if location = address then value else state.getMem location := by
  simp [MachineState.setMem, MachineState.getMem]
@[local simp] theorem regZero (state : State) : state.getReg .x0 = 0 := rfl
@[local simp] theorem pcSet (state : State) (value : Word) : (state.setPC value).pc = value := rfl

theorem ordinary_store (state : State) (base value : Reg) (offset : BitVec 12)
    (access : accessValid (state.getReg base + signExtend12 offset) 8 = true) :
    ordinaryStep state (.base (.SD base value offset)) =
      some (execInstrBr state (.SD base value offset)) := by
  change (if accessValid (state.getReg base + signExtend12 offset) 8 then some _ else none) = _
  rw [access]
  rfl

theorem ordinary_load (state : State) (dst base : Reg) (offset : BitVec 12)
    (access : accessValid (state.getReg base + signExtend12 offset) 8 = true) :
    ordinaryStep state (.base (.LD dst base offset)) =
      some (execInstrBr state (.LD dst base offset)) := by
  change (if accessValid (state.getReg base + signExtend12 offset) 8 then some _ else none) = _
  rw [access]
  rfl

def Stable (start finish : State) : Prop :=
  ∀ reg, reg ∈ [Reg.x1,.x2,.x10,.x16,.x17,.x18,.x19] → finish.getReg reg = start.getReg reg

theorem Stable.trans {a b c : State} (ab : Stable a b) (bc : Stable b c) : Stable a c :=
  fun reg member => (bc reg member).trans (ab reg member)

def selectInstructions (smaller : Bool) : List Instr :=
  [.SD .x10 .x0 0, .LD .x5 .x18 8, .ADDI .x5 .x5 (-1), .SRLI .x6 .x20 5, .BLTU .x5 .x6 8] ++
    (if smaller then [] else [.ADDI .x5 .x6 0])

def selectPositions (smaller : Bool) : List Nat :=
  [930,931,932,933,934] ++ (if smaller then [] else [935])

def selectEnd (state : State) (smaller : Bool) : State :=
  (selectInstructions smaller).foldl execInstrBr state

theorem run_select (state : State) (smaller : Bool)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*930))
    (comparison : ((state.getMem (state.getReg .x18 + 8))-1).ult
      (state.getReg .x20 >>> 5) = smaller)
    (unchangedCount : state.getReg .x18 + 8 ≠ state.getReg .x10)
    (divisorSafe : SlotSafe (state.getReg .x18)) (destinationSafe : SlotSafe (state.getReg .x10)) :
    Runs Program.image state (selectEnd state smaller)
      (selectInstructions smaller).length (selectInstructions smaller).length := by
  have different : state.getReg .x18 + 8#64 ≠ state.getReg .x10 := unchangedCount
  have compared : ((state.getMem (state.getReg .x18 + 8#64)) +
      18446744073709551615#64).ult (state.getReg .x20 >>> 5) = smaller := by
    rw [BitVec.sub_eq_add_neg] at comparison
    have negOne : -(1 : Word) = 18446744073709551615#64 := by decide
    rw [negOne] at comparison
    exact comparison
  apply run_path (selectInstructions smaller) (selectPositions smaller) state
    (by cases smaller <;> rfl)
  · intro i
    cases smaller <;> fin_cases i <;> rfl
  · intro i
    cases smaller <;> fin_cases i <;>
      simp [selectInstructions,selectPositions,execInstrBr,MachineState.getReg_setPC,
        MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.pc_setReg,
        MachineState.pc_setMem,signExtend12,signExtend13,pc,BitVec.sub_eq_add_neg,
        different,compared,regSetMem,memSetMem,BitVec.add_assoc]
  · intro i
    cases smaller <;> fin_cases i <;> simp [selectPositions]
  · intro i
    cases smaller <;> fin_cases i <;> try rfl
    all_goals first
      | exact ordinary_store _ .x10 .x0 0 (by
          simpa [wordAddress,signExtend12] using (slotWord_access destinationSafe 0 (by decide)))
      | apply ordinary_load _ .x5 .x18 8
        simpa [selectInstructions,execInstrBr,signExtend12,MachineState.getReg_setPC,regSetMem,wordAddress] using
          (slotWord_access divisorSafe 1 (by decide))
  · intro i
    cases smaller <;> fin_cases i <;> rfl

theorem select_fields (state : State) (smaller : Bool)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*930))
    (comparison : ((state.getMem (state.getReg .x18 + 8))-1).ult
      (state.getReg .x20 >>> 5) = smaller)
    (unchangedCount : state.getReg .x18 + 8 ≠ state.getReg .x10) :
    (selectEnd state smaller).pc = BitVec.ofNat 64 (4096+4*936) ∧
      (selectEnd state smaller).getReg .x5 =
        (if smaller then state.getMem (state.getReg .x18 + 8) - 1 else state.getReg .x20 >>> 5) ∧
      (selectEnd state smaller).getReg .x6 = state.getReg .x20 >>> 5 ∧
      (selectEnd state smaller).getMem (state.getReg .x10) = 0 ∧
      Stable state (selectEnd state smaller) ∧
      (∀ address, address ≠ state.getReg .x10 →
        (selectEnd state smaller).getMem address = state.getMem address) := by
  have different : state.getReg .x18 + 8#64 ≠ state.getReg .x10 := unchangedCount
  have compared : ((state.getMem (state.getReg .x18 + 8#64)) +
      18446744073709551615#64).ult (state.getReg .x20 >>> 5) = smaller := by
    rw [BitVec.sub_eq_add_neg] at comparison
    have negOne : -(1 : Word) = 18446744073709551615#64 := by decide
    rw [negOne] at comparison
    exact comparison
  cases smaller <;>
    simp [selectEnd,selectInstructions,execInstrBr,MachineState.getReg_setPC,
      MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.pc_setReg,
      MachineState.pc_setMem,signExtend12,signExtend13,pc,BitVec.sub_eq_add_neg,
      different,compared,regSetMem,memSetMem,BitVec.add_assoc,Stable]
  all_goals
    intro address h differentAddress
    exact False.elim (h differentAddress)


private theorem beq_zero_state (state : State) (offset : BitVec 13) :
    execInstrBr state (.BEQ .x5 .x0 offset) =
      state.setPC (state.pc + (if state.getReg .x5 = 0#64 then signExtend13 offset else 4)) := by
  by_cases zero : state.getReg .x5 = 0#64 <;> simp [execInstrBr,regZero,beq_iff_eq,zero]

private theorem bne_zero_state (state : State) (offset : BitVec 13) :
    execInstrBr state (.BNE .x5 .x0 offset) =
      state.setPC (state.pc + (if state.getReg .x5 = 0#64 then 4 else signExtend13 offset)) := by
  by_cases zero : state.getReg .x5 = 0#64 <;> simp [execInstrBr,regZero,bne_iff_ne,zero]

def beginPrefix : List Instr :=
  [.SD .x10 .x5 8, .SUB .x7 .x6 .x5, .SLLI .x20 .x7 5,
   .SLLI .x7 .x7 3, .ADD .x7 .x17 .x7, .ADDI .x8 .x10 0]

def beginInstructions : List Instr := beginPrefix ++ [.BEQ .x5 .x0 28]

def beginEnd (state : State) : State :=
  execInstrBr (beginPrefix.foldl execInstrBr state) (.BEQ .x5 .x0 28)

theorem run_begin (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*936))
    (safe : SlotSafe (state.getReg .x10)) :
    Runs Program.image state (beginEnd state) 7 7 := by
  have endEq : beginInstructions.foldl execInstrBr state = beginEnd state := by
    rw [beginInstructions,List.foldl_append]
    rfl
  rw [← endEq]
  apply run_path beginInstructions [936,937,938,939,940,941,942] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [beginInstructions,beginPrefix,execInstrBr,MachineState.pc_setReg,MachineState.pc_setMem,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> try rfl
    exact ordinary_store _ .x10 .x5 8 (by
      simpa [signExtend12,wordAddress] using slotWord_access safe 1 (by decide))
  · intro i; fin_cases i <;> rfl

theorem begin_fields (state : State) (whole count : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*936))
    (wholeReg : state.getReg .x6 = BitVec.ofNat 64 whole)
    (countReg : state.getReg .x5 = BitVec.ofNat 64 count)
    (capacity : whole ≤ 256) (within : count ≤ whole) :
    (beginEnd state).pc = BitVec.ofNat 64 (4096+4*(if count=0 then 949 else 943)) ∧
    (beginEnd state).getReg .x20 = BitVec.ofNat 64 (32*(whole-count)) ∧
    (beginEnd state).getReg .x5 = BitVec.ofNat 64 count ∧
    (beginEnd state).getReg .x7 = wordAddress (state.getReg .x17) (8*(whole-count)) ∧
    (beginEnd state).getReg .x8 = state.getReg .x10 ∧
    Stable state (beginEnd state) ∧
    (∀ address, (beginEnd state).getMem address =
      if address = state.getReg .x10 + 8 then BitVec.ofNat 64 count else state.getMem address) := by
  have small : whole < 2 ^ 64 := by omega
  have sub := wordSub within small
  have zero : BitVec.ofNat 64 count = 0#64 ↔ count = 0 := wordZero (by omega)
  have shift5 : ((5 : BitVec 6).toNat) = 5 := rfl
  have shift3 : ((3 : BitVec 6).toNat) = 3 := rfl
  have offset0 : signExtend12 0#12 = 0#64 := by decide
  have offset8 : signExtend12 8#12 = 8#64 := by decide
  have branchOffset : signExtend13 28#13 = 28#64 := by decide
  rw [beginEnd, beq_zero_state]
  by_cases empty : count = 0 <;>
    simp [beginPrefix,execInstrBr,
      MachineState.getReg_setPC,MachineState.getMem_setPC,MachineState.getMem_setReg,
      MachineState.pc_setMem,MachineState.pc_setReg,regSetMem,regSetReg,regZero,pcSet,
      offset0,offset8,branchOffset,wholeReg,countReg,sub,beq_iff_eq,zero,empty,
      wordAddress,wordShift,shift3,shift5,BitVec.add_assoc,pc,Nat.mul_comm,Stable]
  all_goals
    first | decide | (intro address; rfl) |
      (intro reg member; simp only [List.mem_cons,List.not_mem_nil,or_false] at member;
       rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)


def copyPrefix : List Instr :=
  [.LD .x9 .x7 16, .SD .x8 .x9 16, .ADDI .x7 .x7 8,
   .ADDI .x8 .x8 8, .ADDI .x5 .x5 (-1)]

def copyInstructions : List Instr := copyPrefix ++ [.BNE .x5 .x0 (-20)]

def copyEnd (state : State) : State :=
  copyInstructions.foldl execInstrBr state

theorem run_copy_step (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*943))
    (source : accessValid (state.getReg .x7 + 16) 8 = true)
    (dest : accessValid (state.getReg .x8 + 16) 8 = true) :
    Runs Program.image state (copyEnd state) 6 6 := by
  apply run_path copyInstructions [943,944,945,946,947,948] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [copyInstructions,copyPrefix,execInstrBr,MachineState.pc_setReg,MachineState.pc_setMem,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> try rfl
    · exact ordinary_load _ .x9 .x7 16 (by simpa [signExtend12] using source)
    · apply ordinary_store _ .x8 .x9 16
      simpa [copyInstructions,copyPrefix,execInstrBr,MachineState.getReg_setPC,signExtend12] using dest
  · intro i; fin_cases i <;> rfl

theorem copy_fields (state : State) (remaining : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*943))
    (count : state.getReg .x5 = BitVec.ofNat 64 (remaining+1))
    (capacity : remaining+1 ≤ 256) :
    (copyEnd state).pc = BitVec.ofNat 64 (4096+4*(if remaining=0 then 949 else 943)) ∧
    (copyEnd state).getReg .x5 = BitVec.ofNat 64 remaining ∧
    (copyEnd state).getReg .x7 = state.getReg .x7 + 8 ∧
    (copyEnd state).getReg .x8 = state.getReg .x8 + 8 ∧
    (copyEnd state).getReg .x20 = state.getReg .x20 ∧
    Stable state (copyEnd state) ∧
    (∀ address, (copyEnd state).getMem address =
      if address = state.getReg .x8 + 16 then state.getMem (state.getReg .x7 + 16)
      else state.getMem address) := by
  have sub' : BitVec.ofNat 64 (remaining+1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 remaining := by
    rw [wordSub (by omega) (by omega), Nat.add_sub_cancel]
  have negativeOne : -(BitVec.ofNat 64 1) = 18446744073709551615#64 := by decide
  have sub : BitVec.ofNat 64 (remaining+1) + 18446744073709551615#64 = BitVec.ofNat 64 remaining := by
    rw [BitVec.sub_eq_add_neg, negativeOne] at sub'
    exact sub'
  have last : (1#64) + 18446744073709551615#64 = 0#64 := by decide
  have minusOffset : signExtend12 4095#12 = 18446744073709551615#64 := by decide
  have zero : BitVec.ofNat 64 remaining = 0#64 ↔ remaining = 0 := wordZero (by omega)
  have offset8 : signExtend12 8#12 = 8#64 := by decide
  have offset16 : signExtend12 16#12 = 16#64 := by decide
  have branchOffset : signExtend13 8172#13 = 18446744073709551596#64 := by decide
  simp only [copyEnd,copyInstructions,List.foldl_append,List.foldl_cons,List.foldl_nil,bne_zero_state]
  by_cases empty : remaining = 0 <;>
    simp [copyPrefix,execInstrBr,
      MachineState.getReg_setPC,MachineState.getMem_setPC,MachineState.getMem_setReg,
      MachineState.pc_setMem,MachineState.pc_setReg,regSetMem,regSetReg,regZero,pcSet,
      offset8,offset16,branchOffset,count,minusOffset,sub,last,bne_iff_ne,zero,empty,BitVec.add_assoc,pc,Stable]
  all_goals
    first | decide | (intro address; rfl) |
      (intro reg member; simp only [List.mem_cons,List.not_mem_nil,or_false] at member;
       rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)


def returnEnd (state : State) : State :=
  execInstrBr state (.JALR .x0 .x1 0)

theorem run_return (state : State) (pc : state.pc = BitVec.ofNat 64 (4096+4*949)) :
    Runs Program.image state (returnEnd state) 1 1 :=
  Runs.ordinary (fetch_of_code Program.image state 949 _ (by decide) pc (by rfl)) (by rfl)

theorem return_fields (state : State)
    (address : state.getReg .x1 = BitVec.ofNat 64 (4096+4*868)) :
    (returnEnd state).pc = BitVec.ofNat 64 (4096+4*868) ∧
    (∀ reg, (returnEnd state).getReg reg = state.getReg reg) ∧
    (∀ location, (returnEnd state).getMem location = state.getMem location) := by
  simp [returnEnd,execInstrBr,address]
  decide

attribute [irreducible] selectEnd beginEnd copyEnd returnEnd

end HermiteSVP.RiscvCandidate.ProgramDivSeed
