import RiscvCandidate.ProgramDivSeedHead
import RiscvCandidate.ProgramDivLoop
import RiscvCandidate.LimbAddSub
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate

/-- Long division by a positive single base-2^32 digit. Raw quotient digits
have the same length as the dividend; normalization removes high zeros. -/
def shortDiv : List Nat → Nat → List Nat × Nat
  | [], _ => ([], 0)
  | digit :: further, divisor =>
    let higher := shortDiv further divisor
    let word := limbBase * higher.2 + digit
    (word / divisor :: higher.1, word % divisor)

theorem shortDiv_spec (digits : List Nat) (divisor : Nat)
    (valid : ValidLimbs digits) (positive : 0 < divisor) :
    ValidLimbs (shortDiv digits divisor).1 ∧
      (shortDiv digits divisor).1.length = digits.length ∧
      (shortDiv digits divisor).2 < divisor ∧
      divisor * limbValue (shortDiv digits divisor).1 + (shortDiv digits divisor).2 =
        limbValue digits := by
  induction digits with
  | nil =>
    simp [shortDiv, ValidLimbs, limbValue, positive]
  | cons d digits ih =>
    have hd : d < limbBase := valid d (by simp)
    have tailValid : ValidLimbs digits := fun a member => valid a (by simp [member])
    obtain ⟨higherValid, higherLength, higherRemainder, higherSplit⟩ := ih tailValid
    let high := shortDiv digits divisor
    let word := limbBase * high.2 + d
    have highBound : high.2 + 1 ≤ divisor := by exact higherRemainder
    have scaled := Nat.mul_le_mul_left limbBase highBound
    rw [Nat.mul_add, Nat.mul_one] at scaled
    have wordBound : word < divisor * limbBase := by rw [Nat.mul_comm divisor]; dsimp [word]; omega
    have qBound := (Nat.div_lt_iff_lt_mul positive).2 (by rwa [Nat.mul_comm])
    have newRemainder := Nat.mod_lt word positive
    have formula := Nat.div_add_mod word divisor
    refine ⟨?_, ?_, newRemainder, ?_⟩
    · intro a member
      change a ∈ word / divisor :: high.1 at member
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · exact qBound
      · exact higherValid a member
    · simpa only [shortDiv,List.length_cons] using congrArg Nat.succ higherLength
    · change divisor * (word / divisor + limbBase * limbValue high.1) + word % divisor =
        d + limbBase * limbValue digits
      calc
        _ = (divisor * (word / divisor) + word % divisor) +
            limbBase * (divisor * limbValue high.1) := by ring
        _ = d + limbBase * (divisor * limbValue high.1 + high.2) := by
          rw [formula]
          unfold word
          ring
        _ = _ := congrArg (fun x => d + limbBase * x) higherSplit

theorem shortDiv_values (digits : List Nat) (divisor : Nat)
    (valid : ValidLimbs digits) (positive : 0 < divisor) :
    limbValue (shortDiv digits divisor).1 = limbValue digits / divisor ∧
      (shortDiv digits divisor).2 = limbValue digits % divisor := by
  obtain ⟨_,_,bounded,equal⟩ := shortDiv_spec digits divisor valid positive
  have quotient : limbValue digits / divisor = limbValue (shortDiv digits divisor).1 :=
    Nat.div_eq_of_lt_le (by nlinarith [equal])
      (by nlinarith [equal, bounded])
  have split := Nat.div_add_mod (limbValue digits) divisor
  rw [quotient] at split
  exact ⟨quotient.symm, by omega⟩

open Riscv RiscvZkvm.Rv64 ProgramDivSeed

theorem shortDiv_suffix_step (digits : List Nat) (d i : Nat) (inside : i < digits.length) :
    let prev := shortDiv (digits.drop (i+1)) d
    let w := limbBase * prev.2 + digits[i]
    shortDiv (digits.drop i) d = (w/d :: prev.1,w%d) := by
  rw [List.drop_eq_getElem_cons inside]
  rfl

theorem shortDiv_word_step (remainder digit divisor : Nat)
    (valid : digit < limbBase) (positive : 0 < divisor) (dBound : divisor < limbBase)
    (invariant : remainder < divisor) :
    let w := ((BitVec.ofNat 64 remainder <<< (32 : Nat)) + BitVec.ofNat 64 digit)
    let d := BitVec.ofNat 64 divisor
    rv64_divu w d = BitVec.ofNat 64 ((limbBase*remainder+digit)/divisor) ∧
    rv64_remu w d = BitVec.ofNat 64 ((limbBase*remainder+digit)%divisor) := by
  let total := limbBase*remainder+digit
  have dFits := dBound.trans (by decide : limbBase < 2^64)
  have bound : total < 2^64 := by unfold total limbBase at *; omega
  have qFits := (Nat.div_le_self total divisor).trans_lt bound
  have rFits := (Nat.mod_lt total positive).trans dFits
  have word : ((BitVec.ofNat 64 remainder <<< (32 : Nat)) + BitVec.ofNat 64 digit) =
      BitVec.ofNat 64 total := by
    rw [wordShift,← BitVec.ofNat_add]
    congr 1
    simp [total,limbBase,Nat.mul_comm]
  have nonzero : BitVec.ofNat 64 divisor ≠ 0#64 := by
    intro zero
    have := congrArg BitVec.toNat zero
    rw [wordNat dFits] at this
    change divisor = 0 at this
    omega
  dsimp only
  rw [word]
  constructor <;> apply BitVec.eq_of_toNat_eq
  · change (rv64_divu (BitVec.ofNat 64 total) (BitVec.ofNat 64 divisor)).toNat =
      (BitVec.ofNat 64 (total/divisor)).toNat
    rw [wordNat qFits]
    simp [rv64_divu,nonzero,BitVec.toNat_udiv,wordNat bound,wordNat dFits]
  · change (rv64_remu (BitVec.ofNat 64 total) (BitVec.ofNat 64 divisor)).toNat =
      (BitVec.ofNat 64 (total%divisor)).toNat
    rw [wordNat rFits]
    simp [rv64_remu,nonzero,BitVec.toNat_umod,wordNat bound,wordNat dFits]

theorem shortDiv_offset (i : Nat) (fits : i ≤ 256) :
    BitVec.ofNat 64 (32*i) >>> (2:Nat) = BitVec.ofNat 64 (8*i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,wordNat (by omega),wordNat (by omega),Nat.shiftRight_eq_div_pow]
  omega

end HermiteSVP.RiscvCandidate

namespace HermiteSVP.RiscvCandidate.OneLimbDivision
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDiv (remainderAddress)
open ProgramDivSeed (wordNat wordSub wordZero regSetReg regSetMem memSetMem regZero pcSet ordinary_load ordinary_store)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private def prepareInstructions : List Instr :=
  [.ADDI .x20 .x20 (-32),.SRLI .x5 .x20 2,.ADD .x7 .x17 .x5,.LD .x8 .x7 16,
    .SLLI .x6 .x6 32,.ADD .x8 .x8 .x6]

private def prepareEnd (s : State) : State := prepareInstructions.foldl execInstrBr s
private def prepareCount (s : State) : Word := s.getReg .x20 + signExtend12 (-32)
private def prepareOffset (s : State) : Word := prepareCount s >>> (2:Nat)

private theorem prepare_fields (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1048)) :
    (prepareEnd s).pc = BitVec.ofNat 64 (4096+4*1054) ∧
    (prepareEnd s).getReg .x20 = prepareCount s ∧
    (prepareEnd s).getReg .x5 = prepareOffset s ∧
    (prepareEnd s).getReg .x8 =
      (s.getReg .x6 <<< (32:Nat)) + s.getMem (s.getReg .x17+prepareOffset s+16) ∧
    (∀ reg, reg≠.x20 → reg≠.x5 → reg≠.x6 → reg≠.x7 → reg≠.x8 →
      (prepareEnd s).getReg reg = s.getReg reg) ∧
    (∀ address, (prepareEnd s).getMem address = s.getMem address) := by
  simp [prepareEnd,prepareInstructions,prepareCount,prepareOffset,execInstrBr,regSetReg,pcSet,pc,
    MachineState.getMem_setReg,MachineState.getMem_setPC,MachineState.getReg_setPC,signExtend12,BitVec.add_comm]
  intro reg h20 h5 h6 h7 h8
  simp [h20,h5,h6,h7,h8]

private theorem run_prepare (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1048))
    (safe : accessValid (s.getReg .x17+prepareOffset s+16) 8 = true) :
    Runs Program.image s (prepareEnd s) 6 6 := by
  apply run_path prepareInstructions [1048,1049,1050,1051,1052,1053] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [prepareInstructions,execInstrBr,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> try rfl
    apply ordinary_load
    simpa [prepareInstructions,prepareOffset,prepareCount,execInstrBr,regSetReg,MachineState.getReg_setPC,
      signExtend12] using safe
  · intro i; fin_cases i <;> rfl

private def divide (s : State) : State := execInstrBr s (.DIVU .x9 .x8 .x12)
private def divideEnd (s : State) : State := execInstrBr (divide s) (.REMU .x6 .x8 .x12)

private theorem divide_fields (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1054)) :
    (divideEnd s).pc = BitVec.ofNat 64 (4096+4*1056) ∧
    (divideEnd s).getReg .x9 = rv64_divu (s.getReg .x8) (s.getReg .x12) ∧
    (divideEnd s).getReg .x6 = rv64_remu (s.getReg .x8) (s.getReg .x12) ∧
    (∀ reg, reg≠.x9 → reg≠.x6 → (divideEnd s).getReg reg = s.getReg reg) ∧
    (∀ address, (divideEnd s).getMem address = s.getMem address) := by
  simp [divideEnd,divide,execInstrBr,regSetReg,pcSet,pc,MachineState.getReg_setPC,
    MachineState.getMem_setPC,MachineState.getMem_setReg]
  intro reg h9 h6
  simp [h9,h6]

private theorem run_divide (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1054)) :
    Runs Program.image s (divideEnd s) 2 8 := by
  have nextPc : (divide s).pc = BitVec.ofNat 64 (4096+4*1055) := by
    simp [divide,execInstrBr,pcSet,pc]
  have first : Runs Program.image s (divide s) 1 4 :=
    Runs.ordinary (fetch_fast Program.image s 1054 _ (by decide) pc (by rfl)) (by rfl)
  have second : Runs Program.image (divide s) (divideEnd s) 1 4 :=
    Runs.ordinary (fetch_fast Program.image (divide s) 1055 _ (by decide) nextPc (by rfl)) (by rfl)
  exact first.thenDo second

private def writeInstructions : List Instr := [.ADD .x7 .x16 .x5,.SD .x7 .x9 16,.BNE .x20 .x0 (-40)]
private def writeEnd (s : State) : State := writeInstructions.foldl execInstrBr s

private theorem write_fields (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1056)) :
    (writeEnd s).pc = BitVec.ofNat 64 (4096+4*(if s.getReg .x20=0#64 then 1059 else 1048)) ∧
    (∀ reg, reg≠.x7 → (writeEnd s).getReg reg = s.getReg reg) ∧
    (∀ address, (writeEnd s).getMem address =
      if address=s.getReg .x16+s.getReg .x5+16 then s.getReg .x9 else s.getMem address) := by
  by_cases zero : s.getReg .x20=0#64 <;>
    simp [writeEnd,writeInstructions,execInstrBr,pcSet,pc,signExtend12,signExtend13,regZero,
      regSetMem,regSetReg,memSetMem,MachineState.pc_setMem,MachineState.getReg_setPC,
      MachineState.getMem_setPC,MachineState.getMem_setReg,bne_iff_ne,zero]
  all_goals intro reg other; simp [other]

private theorem run_write (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1056))
    (safe : accessValid (s.getReg .x16+s.getReg .x5+16) 8 = true) :
    Runs Program.image s (writeEnd s) 3 3 := by
  apply run_path writeInstructions [1056,1057,1058] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [writeInstructions,execInstrBr,pcSet,pc,MachineState.pc_setMem]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> try rfl
    apply ordinary_store
    simpa [writeInstructions,execInstrBr,regSetReg,MachineState.getReg_setPC,signExtend12] using safe
  · intro i; fin_cases i <;> rfl

private theorem run_prepare_spec (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1048))
    (safe : accessValid (s.getReg .x17+prepareOffset s+16) 8 = true) :
    ∃ t, Runs Program.image s t 6 6 ∧
    t.pc = BitVec.ofNat 64 (4096+4*1054) ∧
    t.getReg .x20 = prepareCount s ∧
    t.getReg .x5 = prepareOffset s ∧
    t.getReg .x8 =
      (s.getReg .x6 <<< (32:Nat)) + s.getMem (s.getReg .x17+prepareOffset s+16) ∧
    (∀ reg, reg≠.x20 → reg≠.x5 → reg≠.x6 → reg≠.x7 → reg≠.x8 →
      t.getReg reg = s.getReg reg) ∧
    (∀ address, t.getMem address = s.getMem address) :=
  ⟨prepareEnd s, run_prepare s pc safe, prepare_fields s pc⟩

private theorem run_divide_spec (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1054))
     :
    ∃ t, Runs Program.image s t 2 8 ∧
    t.pc = BitVec.ofNat 64 (4096+4*1056) ∧
    t.getReg .x9 = rv64_divu (s.getReg .x8) (s.getReg .x12) ∧
    t.getReg .x6 = rv64_remu (s.getReg .x8) (s.getReg .x12) ∧
    (∀ reg, reg≠.x9 → reg≠.x6 → t.getReg reg = s.getReg reg) ∧
    (∀ address, t.getMem address = s.getMem address) :=
  ⟨divideEnd s, run_divide s pc, divide_fields s pc⟩

private theorem run_write_spec (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1056))
    (safe : accessValid (s.getReg .x16+s.getReg .x5+16) 8 = true) :
    ∃ t, Runs Program.image s t 3 3 ∧
    t.pc = BitVec.ofNat 64 (4096+4*(if s.getReg .x20=0#64 then 1059 else 1048)) ∧
    (∀ reg, reg≠.x7 → t.getReg reg = s.getReg reg) ∧
    (∀ address, t.getMem address =
      if address=s.getReg .x16+s.getReg .x5+16 then s.getReg .x9 else s.getMem address) :=
  ⟨writeEnd s, run_write s pc safe, write_fields s pc⟩

private theorem count_after (s : State) (i : Nat) (small : i < 256)
    (counter : s.getReg .x20 = BitVec.ofNat 64 (32*(i+1))) :
    prepareCount s = BitVec.ofNat 64 (32*i) := by
  unfold prepareCount
  rw [counter]
  change BitVec.ofNat 64 (32*(i+1)) + -BitVec.ofNat 64 32 = _
  rw [← BitVec.sub_eq_add_neg,wordSub (by omega) (by omega)]
  congr 1

private theorem indexed_address (base : Word) (i : Nat) :
    base + BitVec.ofNat 64 (8*i) + (16 : Word) = limbAddress base i := by
  unfold limbAddress
  change base + BitVec.ofNat 64 (8*i) + BitVec.ofNat 64 16 = _
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_comm (8*i) 16]

def Preserved (s t : State) : Prop :=
  ∀ reg ∈ [Reg.x2,.x10,.x12,.x16,.x17,.x18,.x19], t.getReg reg = s.getReg reg

structure DigitResult (s t : State) (i digit rem den : Nat) : Prop where
  pc : t.pc = BitVec.ofNat 64 (4096+4*(if i=0 then 1059 else 1048))
  counter : t.getReg .x20 = BitVec.ofNat 64 (32*i)
  remainder : t.getReg .x6 = BitVec.ofNat 64 ((limbBase*rem+digit)%den)
  stored : t.getMem (limbAddress (s.getReg .x16) i) = BitVec.ofNat 64 ((limbBase*rem+digit)/den)
  preserved : Preserved s t
  memory : ∀ address, address ≠ limbAddress (s.getReg .x16) i → t.getMem address = s.getMem address

theorem run_digit (s : State) (i digit rem den : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*1048))
    (counter : s.getReg .x20 = BitVec.ofNat 64 (32*(i+1))) (room : i < 256)
    (value : s.getMem (limbAddress (s.getReg .x17) i) = BitVec.ofNat 64 digit)
    (remainder : s.getReg .x6 = BitVec.ofNat 64 rem)
    (denominator : s.getReg .x12 = BitVec.ofNat 64 den)
    (valid : digit < limbBase) (positive : 0 < den) (smallDen : den < limbBase) (smallRem : rem < den)
    (source : SlotSafe (s.getReg .x17)) (destination : SlotSafe (s.getReg .x16)) :
    ∃ t, Runs Program.image s t 11 17 ∧ DigitResult s t i digit rem den := by
  have newCount := count_after s i room counter
  have offset : prepareOffset s = BitVec.ofNat 64 (8*i) := by
    unfold prepareOffset
    rw [newCount, shortDiv_offset i room.le]
  have sourceAddr := indexed_address (s.getReg .x17) i
  have sourceAccess : accessValid (s.getReg .x17+prepareOffset s+16) 8 = true := by
    rw [offset,sourceAddr]
    exact slotLimb_access source i room
  obtain ⟨ready, prepareRun, prepare⟩ := run_prepare_spec s pc sourceAccess
  obtain ⟨divided, divideRun, divide⟩ := run_divide_spec ready prepare.1
  have addresses : divided.getReg .x16 + divided.getReg .x5 + 16 = limbAddress (s.getReg .x16) i := by
    rw [divide.2.2.2.1 .x16 (by decide) (by decide), divide.2.2.2.1 .x5 (by decide) (by decide)]
    rw [prepare.2.2.2.2.1 .x16 (by decide) (by decide) (by decide) (by decide) (by decide),
      prepare.2.2.1, offset,indexed_address]
  have word : ready.getReg .x8 = (BitVec.ofNat 64 rem <<< (32:Nat)) + BitVec.ofNat 64 digit := by
    rw [prepare.2.2.2.1,remainder,offset,sourceAddr,value]
  have divisor : ready.getReg .x12 = BitVec.ofNat 64 den :=
    (prepare.2.2.2.2.1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans denominator
  have divValues := shortDiv_word_step rem digit den valid positive smallDen smallRem
  have qValue : divided.getReg .x9 = BitVec.ofNat 64 ((limbBase*rem+digit)/den) := by
    rw [divide.2.1,word,divisor]
    exact divValues.1
  have rValue : divided.getReg .x6 = BitVec.ofNat 64 ((limbBase*rem+digit)%den) := by
    rw [divide.2.2.1,word,divisor]
    exact divValues.2
  have counterValue : divided.getReg .x20 = BitVec.ofNat 64 (32*i) :=
    (divide.2.2.2.1 .x20 (by decide) (by decide)).trans (prepare.2.1.trans newCount)
  have noBits : divided.getReg .x20 = 0#64 ↔ i=0 := by
    rw [counterValue]
    constructor
    · intro zero
      have tested := congrArg BitVec.toNat zero
      rw [wordNat (by omega : 32*i < 2^64)] at tested
      change 32*i=0 at tested
      omega
    · rintro rfl
      rfl
  have destAccess : accessValid (divided.getReg .x16+divided.getReg .x5+16) 8 = true := by
    rw [addresses]
    exact slotLimb_access destination i room
  obtain ⟨finish, writeRun, write⟩ := run_write_spec divided divide.1 destAccess
  refine ⟨finish,(prepareRun.thenDo divideRun).thenDo writeRun,?_⟩
  refine ⟨?_,(write.2.1 .x20 (by decide)).trans counterValue,(write.2.1 .x6 (by decide)).trans rValue,?_,?_,?_⟩
  · rw [write.1]
    by_cases zero : i=0
    · simp [zero,noBits.mpr zero]
    · have remaining : divided.getReg .x20 ≠ 0#64 := fun h => zero (noBits.mp h)
      simp [zero,remaining]
  · rw [write.2.2,addresses,if_pos rfl,qValue]
  · intro reg member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (write.2.1 _ (by decide)).trans ((divide.2.2.2.1 _ (by decide) (by decide)).trans
        (prepare.2.2.2.2.1 _ (by decide) (by decide) (by decide) (by decide) (by decide)))
  · intro address outside
    rw [write.2.2,addresses,if_neg outside,divide.2.2.2.2,prepare.2.2.2.2.2]

def StoredSuffix (s : State) (base : Word) (start : Nat) (digits : List Nat) : Prop :=
  ∀ j < digits.length, s.getMem (limbAddress base (start+j)) =
    BitVec.ofNat 64 (digits[j]?.getD 0)

structure ScanPosition (s : State) (negative : Bool) (numerator : List Nat)
    (den remaining : Nat) : Prop where
  pc : s.pc = BitVec.ofNat 64 (4096+4*(if remaining=0 then 1059 else 1048))
  counter : s.getReg .x20 = BitVec.ofNat 64 (32*remaining)
  divisor : s.getReg .x12 = BitVec.ofNat 64 den
  remainder : s.getReg .x6 = BitVec.ofNat 64 (shortDiv (numerator.drop remaining) den).2
  stored : Stores s (s.getReg .x17) negative numerator
  written : StoredSuffix s (s.getReg .x16) remaining (shortDiv (numerator.drop remaining) den).1
  numeratorSafe : SlotSafe (s.getReg .x17)
  quotientSafe : SlotSafe (s.getReg .x16)
  apart : SlotsDisjoint (s.getReg .x17) (s.getReg .x16)

private theorem Preserved.trans {s m t : State} (first : Preserved s m) (second : Preserved m t) :
    Preserved s t := fun reg member => (second reg member).trans (first reg member)

/-- Scan the still-unread low digits. The processed high suffix agrees with
the reference long division on the corresponding suffix of the input. -/
theorem run_scan (s : State) (negative : Bool) (numerator : List Nat) (den remaining : Nat)
    (positive : 0 < den) (smallDen : den < limbBase) (hcount : remaining ≤ numerator.length)
    (pos : ScanPosition s negative numerator den remaining) :
    ∃ t, Runs Program.image s t (11*remaining) (17*remaining) ∧
      ScanPosition t negative numerator den 0 ∧ Preserved s t ∧
      (∀ address, (∀ j < remaining, address ≠ limbAddress (s.getReg .x16) j) →
        t.getMem address=s.getMem address) := by
  induction remaining generalizing s with
  | zero =>
    exact ⟨s,Runs.zero _ _,pos,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ i ih =>
    have inside : i < numerator.length := by omega
    have room : i < 256 := inside.trans_le pos.stored.2.2.1
    have prefixValid : ValidLimbs (numerator.drop (i+1)) :=
      fun digit member => pos.stored.2.2.2.1 digit (List.mem_of_mem_drop member)
    have prevSpec := shortDiv_spec (numerator.drop (i+1)) den prefixValid positive
    let prev := shortDiv (numerator.drop (i+1)) den
    let d := numerator[i]
    have value : s.getMem (limbAddress (s.getReg .x17) i) = BitVec.ofNat 64 d :=
      pos.stored.2.2.2.2.2.2 ⟨i,inside⟩
    have valid : d < limbBase := pos.stored.2.2.2.1 d (List.getElem_mem inside)
    obtain ⟨next,firstRun,result⟩ := run_digit s i d prev.2 den (by simpa only [Nat.succ_ne_zero, if_false] using pos.pc)
      pos.counter room value pos.remainder pos.divisor valid positive smallDen prevSpec.2.2.1
      pos.numeratorSafe pos.quotientSafe
    have update := shortDiv_suffix_step numerator den i inside
    have baseQ : next.getReg .x16 = s.getReg .x16 := result.preserved _ (by simp)
    have baseN : next.getReg .x17 = s.getReg .x17 := result.preserved _ (by simp)
    have nextStored : Stores next (next.getReg .x17) negative numerator := by
      rw [baseN]
      apply stores_of_slot_memory s next _ negative numerator pos.stored
      intro offset off
      apply result.memory
      exact wordAddress_separate pos.numeratorSafe pos.quotientSafe pos.apart offset
        (16+8*i) off (by change 16+8*i < 4096; omega)
    have nextSuffix : StoredSuffix next (next.getReg .x16) i (shortDiv (numerator.drop i) den).1 := by
      rw [baseQ]
      have newDigits : (shortDiv (numerator.drop i) den).1 = (limbBase*prev.2+d)/den :: prev.1 :=
        congrArg Prod.fst update
      rw [newDigits]
      intro j hj
      cases j with
      | zero =>
        simpa using result.stored
      | succ j =>
        have inPrev : j < prev.1.length := by simpa using hj
        have len := prevSpec.2.1
        rw [List.length_drop] at len
        have index : i+j+1 < 256 := by
          have cap : numerator.length ≤ 256 := pos.stored.2.2.1
          change prev.1.length = _ at len
          omega
        have distinct : limbAddress (s.getReg .x16) (i+(j+1)) ≠ limbAddress (s.getReg .x16) i :=
          slotLimb_distinct pos.quotientSafe _ _ (by change i+(j+1)<256; omega) room (by omega)
        rw [result.memory _ distinct]
        change s.getMem (limbAddress (s.getReg .x16) (i+(j+1))) =
          BitVec.ofNat 64 (prev.1[j]?.getD 0)
        simpa only [Nat.add_assoc,Nat.add_comm 1 j] using pos.written j inPrev
    have nextPos : ScanPosition next negative numerator den i := by
      refine ⟨result.pc,result.counter,(result.preserved _ (by simp)).trans pos.divisor,?_,
        nextStored,nextSuffix,?_,?_,?_⟩
      · rw [update]; exact result.remainder
      · rw [baseN]; exact pos.numeratorSafe
      · rw [baseQ]; exact pos.quotientSafe
      · rw [baseN,baseQ]; exact pos.apart
    obtain ⟨finish,tailRun,finished,regs,mem⟩ := ih next (by omega) nextPos
    refine ⟨finish,?_,finished,result.preserved.trans regs,?_⟩
    · simpa only [Nat.mul_succ,Nat.add_comm] using firstRun.thenDo tailRun
    · intro address outside
      have before (j : Nat) (less : j < i) : address ≠ limbAddress (next.getReg .x16) j := by
        rw [baseQ]
        exact outside j (by omega)
      exact (mem address before).trans (result.memory _ (outside i (Nat.lt_succ_self i)))

private def entryInstructions : List Instr :=
  [.ADDI .x6 .x0 1,.BNE .x5 .x6 92,.LD .x12 .x18 16,.ADDI .x6 .x0 0]
private def entryEnd (s : State) : State := entryInstructions.foldl execInstrBr s

private theorem run_entry (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1044))
    (one : s.getReg .x5 = 1#64) (readable : accessValid (s.getReg .x18+16) 8 = true) :
    Runs Program.image s (entryEnd s) 4 4 := by
  apply run_path entryInstructions [1044,1045,1046,1047] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [entryInstructions,execInstrBr,regSetReg,regZero,
      MachineState.getReg_setPC,pcSet,pc,signExtend12,one,bne_iff_ne,signExtend13]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> try rfl
    apply ordinary_load
    simpa [entryInstructions,execInstrBr,regSetReg,regZero,MachineState.getReg_setPC,
      signExtend12,one,bne_iff_ne,signExtend13] using readable
  · intro i; fin_cases i <;> rfl

private theorem entry_fields (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1044))
    (one : s.getReg .x5 = 1#64) :
    (entryEnd s).pc = BitVec.ofNat 64 (4096+4*1048) ∧
    (entryEnd s).getReg .x12 = s.getMem (s.getReg .x18+16) ∧
    (entryEnd s).getReg .x6 = 0#64 ∧
    (∀ reg, reg≠.x12 → reg≠.x6 → (entryEnd s).getReg reg = s.getReg reg) ∧
    (∀ address, (entryEnd s).getMem address = s.getMem address) := by
  simp [entryEnd,entryInstructions,execInstrBr,regSetReg,regZero,pcSet,pc,
    MachineState.getReg_setPC,MachineState.getMem_setPC,MachineState.getMem_setReg,
    one,bne_iff_ne,signExtend12,signExtend13]
  intro reg h12 h6
  simp [h12,h6]

private def headerInstructions : List Instr :=
  [.LD .x5 .x17 8,.SD .x16 .x5 8,.SD .x10 .x6 16,.SLTU .x5 .x0 .x6,
    .SD .x10 .x5 8,.SD .x10 .x0 0,.ADDI .x10 .x16 0,.JAL .x1 (-2056)]
private def headerEnd (s : State) : State := headerInstructions.foldl execInstrBr s
private def present (w : Word) : Word := if (0#64).ult w then 1#64 else 0#64

private theorem run_header (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1059))
    (source : SlotSafe (s.getReg .x17)) (quotient : SlotSafe (s.getReg .x16))
    (remainder : SlotSafe (s.getReg .x10)) :
    Runs Program.image s (headerEnd s) 8 8 := by
  apply run_path headerInstructions [1059,1060,1061,1062,1063,1064,1065,1066] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [headerInstructions,execInstrBr,pcSet,pc,MachineState.pc_setMem]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> try rfl
    · exact ordinary_load s .x5 .x17 8 (slotWord_access source 1 (by decide))
    all_goals
      apply ordinary_store
      simp [headerInstructions,execInstrBr,regSetReg,regSetMem,MachineState.getReg_setPC,signExtend12]
      first
      | exact slotWord_access quotient 1 (by decide)
      | exact slotLimb_access remainder 0 (by decide)
      | exact slotWord_access remainder 1 (by decide)
      | simpa [wordAddress] using slotWord_access remainder 0 (by decide)
  · intro i; fin_cases i <;> rfl

private theorem header_fields (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1059)) :
    (headerEnd s).pc = BitVec.ofNat 64 (4096+4*552) ∧
    (headerEnd s).getReg .x1 = BitVec.ofNat 64 (4096+4*1067) ∧
    (headerEnd s).getReg .x10 = s.getReg .x16 ∧
    (∀ reg, reg≠.x1 → reg≠.x5 → reg≠.x10 → (headerEnd s).getReg reg = s.getReg reg) ∧
    (∀ address, (headerEnd s).getMem address =
      if address=s.getReg .x10 then 0
      else if address=s.getReg .x10+8 then present (s.getReg .x6)
      else if address=s.getReg .x10+16 then s.getReg .x6
      else if address=s.getReg .x16+8 then s.getMem (s.getReg .x17+8)
      else s.getMem address) := by
  simp [headerEnd,headerInstructions,execInstrBr,regSetReg,regSetMem,regZero,pcSet,pc,
    MachineState.getReg_setPC,MachineState.getMem_setPC,MachineState.getMem_setReg,
    MachineState.pc_setReg,MachineState.pc_setMem,memSetMem,signExtend12,signExtend21,present]
  intro reg h1 h5 h10
  simp [h1,h5,h10]

private theorem present_nat (n : Nat) (small : n < limbBase) :
    present (BitVec.ofNat 64 n) = BitVec.ofNat 64 (if n=0 then 0 else 1) := by
  unfold present
  have good : (0#64).ult (BitVec.ofNat 64 n) = decide (0<n) := by
    unfold BitVec.ult
    rw [wordNat (small.trans (by decide : limbBase < 2^64))]
    rfl
  rw [good]
  by_cases zero : n=0
  · simp [zero]
  · have positive : 0<n := Nat.pos_of_ne_zero zero
    simp [positive,zero]

private theorem run_return (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1067)) :
    Runs Program.image s (execInstrBr s (.JAL .x0 (-796))) 1 1 :=
  Runs.ordinary (fetch_fast Program.image s 1067 _ (by decide) pc (by rfl)) (by rfl)

private theorem head_off (base : Word) (h : SlotSafe base) :
    base+8 ≠ base ∧ base+16 ≠ base ∧ base+16 ≠ base+8 := by
  refine ⟨?_,?_,?_⟩
  · simpa [wordAddress] using
      ((wordAddress_injective h 8 0 (by decide) (by decide)).not.mpr (by decide : (8:Nat) ≠ 0))
  · simpa [wordAddress] using
      ((wordAddress_injective h 16 0 (by decide) (by decide)).not.mpr (by decide : (16:Nat) ≠ 0))
  · exact (ProgramNormalize.limb_ne_headers h 0 (by decide)).2

private theorem mem_headers (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1059))
    (address : Word) (outsideR : OutsideSlot address (s.getReg .x10)) :
    (headerEnd s).getMem address = if address=s.getReg .x16+8 then s.getMem (s.getReg .x17+8)
      else s.getMem address := by
  rw [(header_fields s pc).2.2.2.2]
  have sign : address ≠ s.getReg .x10 := by simpa [wordAddress] using outsideR 0 (by decide)
  have length : address ≠ s.getReg .x10+8 := outsideR 8 (by decide)
  have limb : address ≠ s.getReg .x10+16 := outsideR 16 (by decide)
  rw [if_neg sign,if_neg length,if_neg limb]

private theorem store_short_remainder (s : State)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*1059)) (r : Nat) (valid : r < limbBase)
    (value : s.getReg .x6 = BitVec.ofNat 64 r) (safe : SlotSafe (s.getReg .x10)) :
    ∃ digits, Stores (headerEnd s) (s.getReg .x10) false digits ∧ limbValue digits=r := by
  let base := s.getReg .x10
  have distinct := head_off base safe
  have mem (address : Word) := (header_fields s pc).2.2.2.2 address
  have sign : (headerEnd s).getMem base = 0#64 := by
    rw [mem,if_pos rfl]
    rfl
  have length : (headerEnd s).getMem (base+8) = BitVec.ofNat 64 (if r=0 then 0 else 1) := by
    have d : base+8 ≠ s.getReg .x10 := distinct.1
    rw [mem,if_neg d]
    change (if base+8=base+8 then present (s.getReg .x6) else _) = _
    rw [if_pos rfl,value,present_nat r valid]
  have limb : (headerEnd s).getMem (limbAddress base 0) = BitVec.ofNat 64 r := by
    change (headerEnd s).getMem (base+16) = _
    have s0 : base+16 ≠ s.getReg .x10 := distinct.2.1
    have s8 : base+16 ≠ s.getReg .x10+8 := distinct.2.2
    rw [mem,if_neg s0,if_neg s8]
    change (if base+16=base+16 then s.getReg .x6 else _) = _
    rw [if_pos rfl,value]
  by_cases zero : r=0
  · refine ⟨[],⟨sign,?_,by decide,by simp [ValidLimbs],fun _ => rfl,by simp,?_⟩,?_⟩
    · simpa [zero] using length
    · intro i; exact Fin.elim0 i
    · simp [zero,limbValue]
  · refine ⟨[r],⟨sign,?_,(by change 1≤256; decide),?_,fun _ => rfl,?_,?_⟩,by simp [limbValue]⟩
    · simpa [zero] using length
    · simpa [ValidLimbs]
    · simp [zero]
    · intro i
      have index : i.val=0 := Fin.val_eq_zero i
      simpa [index] using limb

/-- The positive one-limb divisor path scans the dividend once, then invokes
the existing canonicalizer on the raw quotient. -/
theorem run_one_limb (entry : State) (negative : Bool) (numerator : List Nat) (den : Nat)
    (pc : entry.pc = BitVec.ofNat 64 (4096+4*1044))
    (denLength : entry.getReg .x5 = 1#64)
    (counter : entry.getReg .x20 = BitVec.ofNat 64 (32*numerator.length))
    (destination : entry.getReg .x10 = remainderAddress)
    (numeratorStored : Stores entry (entry.getReg .x17) negative numerator)
    (divisorStored : Stores entry (entry.getReg .x18) false [den])
    (quotientStored : Stores entry (entry.getReg .x16) false [])
    (positive : 0 < den) (wide : 2 < numerator.length) (layout : ProgramDiv.LoopLayout entry) :
    ∃ finish steps cycles outputQ outputR, Runs Program.image entry finish steps cycles ∧
      cycles ≤ 20+25*numerator.length ∧
      ProgramDiv.LoopResult entry finish negative numerator [den] outputQ outputR := by
  have countRoom : numerator.length≤256 := numeratorStored.2.2.1
  have denBound : den<limbBase := divisorStored.2.2.2.1 den (by simp)
  have denWord : entry.getMem (entry.getReg .x18+16) = BitVec.ofNat 64 den :=
    divisorStored.2.2.2.2.2.2 ⟨0,by simp⟩
  let first := entryEnd entry
  have setup := entry_fields entry pc denLength
  have runSetup := run_entry entry pc denLength (slotLimb_access layout.divisorSafe 0 (by decide))
  have firstN : first.getReg .x17 = entry.getReg .x17 := setup.2.2.2.1 _ (by decide) (by decide)
  have firstQ : first.getReg .x16 = entry.getReg .x16 := setup.2.2.2.1 _ (by decide) (by decide)
  have firstPos : ScanPosition first negative numerator den numerator.length := by
    refine ⟨?_,(setup.2.2.2.1 _ (by decide) (by decide)).trans counter,setup.2.1.trans denWord,?_,
      ?_,?_,?_,?_,?_⟩
    · simpa [show numerator.length≠0 by omega] using setup.1
    · simpa [shortDiv] using setup.2.2.1
    · rw [firstN]
      exact ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ numeratorStored setup.2.2.2.2
    · simp [StoredSuffix,shortDiv]
    · rw [firstN]; exact layout.numeratorSafe
    · rw [firstQ]; exact layout.quotientSafe
    · rw [firstN,firstQ]; exact layout.numeratorQuotient
  obtain ⟨scanned,scanRun,scan,scanRegs,scanMemory⟩ :=
    run_scan first negative numerator den numerator.length positive denBound le_rfl firstPos
  have qPointer : scanned.getReg .x16 = entry.getReg .x16 := (scanRegs _ (by simp)).trans firstQ
  have nPointer : scanned.getReg .x17 = entry.getReg .x17 := (scanRegs _ (by simp)).trans firstN
  have rPointer : scanned.getReg .x10 = remainderAddress :=
    (scanRegs _ (by simp)).trans ((setup.2.2.2.1 _ (by decide) (by decide)).trans destination)
  have scanPC : scanned.pc = BitVec.ofNat 64 (4096+4*1059) := by simpa using scan.pc
  have scanRem : scanned.getReg .x6 = BitVec.ofNat 64 (shortDiv numerator den).2 := by
    simpa using scan.remainder
  have valid := shortDiv_spec numerator den numeratorStored.2.2.2.1 positive
  have exactValues := shortDiv_values numerator den numeratorStored.2.2.2.1 positive
  have scanRemainderSafe : SlotSafe (scanned.getReg .x10) := by rw [rPointer]; exact layout.remainderSafe
  let prepared := headerEnd scanned
  have headFields := header_fields scanned scanPC
  have qReady : prepared.getReg .x10 = entry.getReg .x16 := headFields.2.2.1.trans qPointer
  have headRun := run_header scanned scanPC scan.numeratorSafe scan.quotientSafe scanRemainderSafe
  obtain ⟨rDigits,rDigitsStored,rValue⟩ := store_short_remainder scanned scanPC _
    (valid.2.2.1.trans denBound) scanRem scanRemainderSafe
  have rDigitsStored' : Stores prepared remainderAddress false rDigits := by
    simpa only [rPointer] using rDigitsStored
  have qLength : (shortDiv numerator den).1.length = numerator.length := valid.2.1
  have scanOutside (address : Word) (outside : OutsideSlot address (entry.getReg .x16)) :
      scanned.getMem address = entry.getMem address := by
    refine (scanMemory address ?_).trans (setup.2.2.2.2 address)
    intro j hj
    rw [firstQ]
    exact outside (16+8*j) (by omega)
  have qOffsets {offset : Nat} (inside : offset < 4096) :
      OutsideSlot (wordAddress (scanned.getReg .x16) offset) (scanned.getReg .x10) := by
    rw [qPointer,rPointer]
    exact outside_of_disjoint layout.quotientSafe layout.remainderSafe layout.quotientRemainder offset inside
  have raw : RawStores prepared (prepared.getReg .x10) false (shortDiv numerator den).1 := by
    rw [qReady,← qPointer]
    refine ⟨?_,?_,by rw [qLength]; exact countRoom,valid.1,?_⟩
    · change prepared.getMem (scanned.getReg .x16)=0#64
      have outsideR : OutsideSlot (scanned.getReg .x16) (scanned.getReg .x10) := by
        simpa [wordAddress] using qOffsets (offset:=0) (by decide)
      have apart : scanned.getReg .x16 ≠ scanned.getReg .x16+8 := (head_off _ scan.quotientSafe).1.symm
      rw [mem_headers scanned scanPC _ outsideR,if_neg apart]
      have keepSign (j : Nat) (idx : j<numerator.length) :
          scanned.getReg .x16 ≠ limbAddress (first.getReg .x16) j := by
        rw [firstQ,qPointer]
        exact (ProgramNormalize.limb_ne_headers layout.quotientSafe j (by omega)).1.symm
      rw [scanMemory _ keepSign,setup.2.2.2.2,qPointer]
      exact quotientStored.1
    · have outsideR : OutsideSlot (scanned.getReg .x16+8) (scanned.getReg .x10) :=
        qOffsets (offset:=8) (by decide)
      rw [mem_headers scanned scanPC _ outsideR,if_pos rfl,qLength]
      exact scan.stored.2.1
    · intro i
      have inside : i.val < 256 := i.isLt.trans_le (by omega)
      have outsideR : OutsideSlot (limbAddress (scanned.getReg .x16) i.val) (scanned.getReg .x10) :=
        qOffsets (offset:=16+8*i.val) (by omega)
      have apart : limbAddress (scanned.getReg .x16) i.val ≠ scanned.getReg .x16+8 :=
        (ProgramNormalize.limb_ne_headers scan.quotientSafe i.val inside).2
      rw [mem_headers scanned scanPC _ outsideR,if_neg apart]
      have digit := scan.written i.val (by simpa using i.isLt)
      rw [List.getElem?_eq_getElem (by simpa using i.isLt),Option.getD_some] at digit
      simpa using digit
  have normSafe : SlotSafe (prepared.getReg .x10) := by rw [qReady]; exact layout.quotientSafe
  obtain ⟨normalized,normalSteps,normalRun,normalCost,normal⟩ :=
    ProgramNormalize.run_normalize prepared false _ headFields.1 raw normSafe
  obtain ⟨outSign,qDigits,qDigitsStored,qValue,_⟩ := normal.1
  have sign := stored_nonnegative_sign normalized _ outSign qDigits qDigitsStored (by
    rw [qValue]; simp [signedLimbValue])
  subst outSign
  have qExact : limbValue qDigits = limbValue numerator/den := by
    have cast : (limbValue qDigits : Int) = limbValue (shortDiv numerator den).1 := by
      simpa [signedLimbValue] using qValue
    exact (by exact_mod_cast cast : limbValue qDigits = limbValue (shortDiv numerator den).1).trans exactValues.1
  have normalPC : normalized.pc = BitVec.ofNat 64 (4096+4*1067) := by
    rw [normal.2.2.2,headFields.2.1]
    rfl
  let finish := execInstrBr normalized (.JAL .x0 (-796))
  have finishPC : finish.pc = BitVec.ofNat 64 (4096+4*868) := by
    simp [finish,execInstrBr,pcSet,normalPC,signExtend21]
  have finishMemory (address : Word) : finish.getMem address = normalized.getMem address := by
    simp [finish,execInstrBr,MachineState.getMem_setPC,MachineState.getMem_setReg]
  have finishRegister (reg : Reg) : finish.getReg reg = normalized.getReg reg := by
    simp [finish,execInstrBr,MachineState.getReg_setPC,regSetReg]
  have memory (address : Word) (outsideQ : OutsideSlot address (entry.getReg .x16))
      (outsideR : OutsideSlot address remainderAddress) : finish.getMem address = entry.getMem address := by
    have nq : address ≠ prepared.getReg .x10 := by
      rw [qReady]
      simpa [wordAddress] using outsideQ 0 (by decide)
    have nq8 : address ≠ prepared.getReg .x10+8 := by rw [qReady]; exact outsideQ 8 (by decide)
    have hq8 : address ≠ scanned.getReg .x16+8 := by rw [qPointer]; exact outsideQ 8 (by decide)
    have hr : OutsideSlot address (scanned.getReg .x10) := by rwa [rPointer]
    rw [finishMemory,normal.2.2.1 address nq nq8,mem_headers scanned scanPC address hr,if_neg hq8,
      scanOutside address outsideQ]
  have restRun := (headRun.thenDo normalRun).thenDo (run_return normalized normalPC)
  refine ⟨finish,_,_,qDigits,rDigits,((runSetup.thenDo scanRun).thenDo restRun),by omega,?_⟩
  refine ⟨finishPC,?_,?_,?_,?_,by simpa [limbValue] using qExact,by simpa [limbValue] using rValue.trans exactValues.2,
    ?_,?_,fun address outsideQ outsideR _ _ => memory address outsideQ outsideR⟩
  · rw [qReady] at qDigitsStored
    exact ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ qDigitsStored finishMemory
  · apply stores_of_slot_memory prepared finish _ false rDigits rDigitsStored'
    intro offset inside
    have onlyR := outside_of_disjoint layout.remainderSafe layout.quotientSafe
      layout.quotientRemainder.symm offset inside
    refine (finishMemory _).trans (normal.2.2.1 _ ?_ ?_)
    · rw [qReady]; simpa [wordAddress] using onlyR 0 (by decide)
    · rw [qReady]; exact onlyR 8 (by decide)
  · apply stores_of_slot_memory entry finish _ negative numerator numeratorStored
    intro offset inside
    exact memory _ (outside_of_disjoint layout.numeratorSafe layout.quotientSafe layout.numeratorQuotient offset inside)
      (outside_of_disjoint layout.numeratorSafe layout.remainderSafe layout.numeratorRemainder offset inside)
  · apply stores_of_slot_memory entry finish _ false [den] divisorStored
    intro offset inside
    exact memory _ (outside_of_disjoint layout.divisorSafe layout.quotientSafe layout.quotientDivisor.symm offset inside)
      (outside_of_disjoint layout.divisorSafe layout.remainderSafe layout.divisorRemainder offset inside)
  · intro reg member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl <;>
      exact (finishRegister _).trans ((normal.2.1 _ (by decide) (by decide) (by decide)).trans
        ((headFields.2.2.2.1 _ (by decide) (by decide) (by decide)).trans
          ((scanRegs _ (by simp)).trans (setup.2.2.2.1 _ (by decide) (by decide)))))
  · exact (finishRegister .x20).trans ((normal.2.1 _ (by decide) (by decide) (by decide)).trans
      ((headFields.2.2.2.1 _ (by decide) (by decide) (by decide)).trans scan.counter))

end HermiteSVP.RiscvCandidate.OneLimbDivision
