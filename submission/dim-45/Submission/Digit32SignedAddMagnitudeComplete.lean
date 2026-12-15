import Submission.Digit32SignedAddMagnitude

namespace HermiteSVP.Lll.Digit32SignedAdd.Arithmetic
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbMemory LimbArithmetic SignedMemory Digit32AddSubControl Digit32
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def completed (subtract : Bool) (count tail : Nat) (s : State) : State :=
  Digit32TrimCell.run (initializedLength subtract count tail) (initialized subtract count tail s)
def completeSteps (subtract : Bool) (count tail : Nat) (s : State) : Nat :=
  4+(13*count+2+11*tail)+3+Digit32TrimCell.steps (initializedLength subtract count tail) (initialized subtract count tail s)

def WriteAccess (whole : Image) (regions : Option MemoryRegions) (base : Word) (len : Nat) : Prop :=
  ∀i<len,MemoryCopy.allows regions whole (base+BitVec.ofNat 64 (8*i)) true=true ∧
    accessValid (base+BitVec.ofNat 64 (8*i)) 8=true

structure Input (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (subtract : Bool) (count tail : Nat) (s : State) : Prop where
  positive : 0<count
  bound : count+tail+1<2^64
  pc : s.pc=pcAt start (prepIndex subtract)
  lenA : s.getReg .x12=BitVec.ofNat 64 (count+tail)
  lenB : s.getReg .x13=BitVec.ofNat 64 count
  saved : s.getReg .x23=s.getReg .x20
  readA : Digit32TrimCell.ReadAccess whole regions (s.getReg .x18) (count+tail)
  readB : Digit32TrimCell.ReadAccess whole regions (s.getReg .x19) count
  writeOut : WriteAccess whole regions (s.getReg .x20) (count+tail+1)
  readOut : Digit32TrimCell.ReadAccess whole regions (s.getReg .x20) (count+tail+1)
  lengthPermit : MemoryCopy.allows regions whole (s.getReg .x20-16) true=true
  signPermit : MemoryCopy.allows regions whole (s.getReg .x20-8) true=true
  lengthAligned : accessValid (s.getReg .x20-16) 8=true
  signAligned : accessValid (s.getReg .x20-8) 8=true

structure ValueInput (subtract : Bool) (count tail : Nat) (s : State) (negative : Bool) : Prop where
  positive : 0<count
  bound : count+tail+1<2^64
  lenA : s.getReg .x12=BitVec.ofNat 64 (count+tail)
  saved : s.getReg .x23=s.getReg .x20
  desired : s.getReg .x28=bitWord negative
  room : 16≤(s.getReg .x20).toNat
  space : (s.getReg .x20).toNat+8*(count+tail+1)≤2^64
  apartA : Apart (s.getReg .x20) (s.getReg .x18) (count+tail) (count+tail)
  apartB : Apart (s.getReg .x20) (s.getReg .x19) (count+tail) count
  digitsA : Digits (s.readWords (s.getReg .x18) (count+tail))
  digitsB : Digits (s.readWords (s.getReg .x19) count)
  larger : subtract=true → Digit32.value (s.readWords (s.getReg .x19) count)≤Digit32.value (s.readWords (s.getReg .x18) (count+tail))

theorem initializedLength_bounds (subtract : Bool) (count tail : Nat) (positive : 0<count) :
    0 < initializedLength subtract count tail ∧ initializedLength subtract count tail≤count+tail+1 := by
  cases subtract <;> simp only [initializedLength,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero] <;> omega

theorem initialized_words (subtract : Bool) (count tail : Nat) (s : State)
    (space : (s.getReg .x20).toNat+8*(count+tail+1)≤2^64)
    (apartA : Apart (s.getReg .x20) (s.getReg .x18) (count+tail) (count+tail))
    (apartB : Apart (s.getReg .x20) (s.getReg .x19) (count+tail) count) :
    (initialized subtract count tail s).readWords (s.getReg .x20) (initializedLength subtract count tail)=
      answer subtract (s.readWords (s.getReg .x18) (count+tail)) (s.readWords (s.getReg .x19) count) := by
  have length := answer_length subtract (s.readWords (s.getReg .x18) (count+tail))
    (s.readWords (s.getReg .x19) count) (by simp only [readWords_length];omega)
  rw [readWords_length] at length
  change _=initializedLength subtract count tail at length
  have lenBound : initializedLength subtract count tail≤count+tail+1 := by
    cases subtract <;> simp only [initializedLength,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero] <;> omega
  have h := readWords_of_write_effect s (initialized subtract count tail s) (s.getReg .x20) _
    (initialized_effect subtract count tail s (by omega) apartA apartB) (by rw [length];omega)
  rw [length] at h
  exact h

theorem completed_value (subtract : Bool) (count tail : Nat) (s : State) (negative : Bool)
    (input : ValueInput subtract count tail s negative) :
    Digit32Cell.value (completed subtract count tail s) (s.getReg .x20)=
      Digit32Cell.signedValue negative
        (answer subtract (s.readWords (s.getReg .x18) (count+tail)) (s.readWords (s.getReg .x19) count)) := by
  have bounds := initializedLength_bounds subtract count tail input.positive
  have fields := initialized_fields subtract count tail input.positive s input.lenA input.saved
  have ptr : (initialized subtract count tail s).getReg .x20=
      (initialized subtract count tail s).getReg .x19+BitVec.ofNat 64 (8*(initializedLength subtract count tail-1)) := by
    rw [fields.1];exact fields.2.1
  have desired := (initialized_register subtract count tail s .x28 (by decide)).trans input.desired
  have h := Digit32TrimCell.run_value (initializedLength subtract count tail) bounds.1 (by have := input.bound;omega)
    (initialized subtract count tail s) fields.2.2 ptr negative desired
    (by rw [fields.1];exact input.room) (by rw [fields.1];have := input.space;omega)
  rw [fields.1,initialized_words subtract count tail s input.space input.apartA input.apartB] at h
  exact h

theorem completed_valid (subtract : Bool) (count tail capacity : Nat) (s : State) (negative : Bool)
    (input : ValueInput subtract count tail s negative) (fits : count+tail+1≤capacity) :
    Digit32Cell.Valid (completed subtract count tail s) (s.getReg .x20) capacity := by
  have bounds := initializedLength_bounds subtract count tail input.positive
  have fields := initialized_fields subtract count tail input.positive s input.lenA input.saved
  have ptr : (initialized subtract count tail s).getReg .x20=
      (initialized subtract count tail s).getReg .x19+BitVec.ofNat 64 (8*(initializedLength subtract count tail-1)) := by
    rw [fields.1];exact fields.2.1
  have desired := (initialized_register subtract count tail s .x28 (by decide)).trans input.desired
  have digits : Digits ((initialized subtract count tail s).readWords
      ((initialized subtract count tail s).getReg .x19) (initializedLength subtract count tail)) := by
    rw [fields.1,initialized_words subtract count tail s input.space input.apartA input.apartB]
    exact (answer_spec subtract _ _ (by simp only [readWords_length];omega) input.digitsA input.digitsB input.larger).1
  have h := Digit32TrimCell.run_valid (initializedLength subtract count tail) capacity bounds.1 (by have := input.bound;omega) (by omega)
    (initialized subtract count tail s) fields.2.2 ptr negative desired
    (by rw [fields.1];exact input.room) (by rw [fields.1];have := input.space;omega) digits
  rw [fields.1] at h
  exact h

theorem completed_register (subtract : Bool) (count tail : Nat) (s : State) (r : Reg)
    (apart : r∉[.x2,.x3,.x4,.x8,.x11,.x18,.x19,.x20,.x21,.x22,.x28,.x31]) :
    (completed subtract count tail s).getReg r=s.getReg r := by
  have a : r∉[.x2,.x3,.x20,.x28,.x31] := by simp only [List.mem_cons,List.mem_singleton,not_or] at *;tauto
  have b : r∉[.x2,.x3,.x4,.x8,.x11,.x18,.x19,.x20,.x21,.x22,.x31] := by simp only [List.mem_cons,List.mem_singleton,not_or] at *;tauto
  exact (Digit32TrimCell.run_register _ _ r a).trans (initialized_register subtract count tail s r b)

theorem completed_pointer (subtract : Bool) (count tail : Nat) (positive : 0<count) (s : State)
    (lenA : s.getReg .x12=BitVec.ofNat 64 (count+tail)) (base : s.getReg .x23=s.getReg .x20) :
    (completed subtract count tail s).getReg .x20=s.getReg .x20 :=
  (Digit32TrimCell.run_pointer _ _).trans (initialized_fields subtract count tail positive s lenA base).1

theorem completeSteps_bound (subtract : Bool) (count tail : Nat) (s : State) (positive : 0<count) :
    completeSteps subtract count tail s≤20*(count+tail)+19 := by
  have bounds := initializedLength_bounds subtract count tail positive
  have h := Digit32TrimCell.steps_bound (initializedLength subtract count tail) (initialized subtract count tail s) bounds.1
  unfold completeSteps
  omega

 theorem initialized_pc (subtract : Bool) (whole : Image) (regions : Option MemoryRegions) (start count tail : Nat)
    (s : State) (input : Input whole regions start subtract count tail s) :
    (initialized subtract count tail s).pc=pcAt start 108 := by
  have p := prepared_fields subtract s
  have c : (prepared subtract s).getReg .x21=BitVec.ofNat 64 count := p.2.2.1.trans input.lenB
  have tc : (prepared subtract s).getReg .x22=BitVec.ofNat 64 tail := by
    rw [p.2.1,input.lenA,input.lenB,Nat.add_comm count tail,BitVec.ofNat_add,BitVec.add_sub_cancel]
  exact finished_pc subtract _ start (arithmetic_pc subtract start count tail input.positive (by have := input.bound;omega)
    (by have := input.bound;omega) (prepared subtract s) c tc (prepared_pc subtract s start input.pc))

theorem completed_pc (subtract : Bool) (whole : Image) (regions : Option MemoryRegions) (start count tail : Nat)
    (s : State) (input : Input whole regions start subtract count tail s) :
    (completed subtract count tail s).pc=pcAt start 121 := by
  have bounds := initializedLength_bounds subtract count tail input.positive
  have fields := initialized_fields subtract count tail input.positive s input.lenA input.saved
  have ptr : (initialized subtract count tail s).getReg .x20=
      (initialized subtract count tail s).getReg .x19+BitVec.ofNat 64 (8*(initializedLength subtract count tail-1)) := by
    rw [fields.1];exact fields.2.1
  have h := Digit32TrimCell.run_pc (initializedLength subtract count tail) bounds.1 (by have := input.bound;omega)
    (initialized subtract count tail s) fields.2.2 ptr (start+108) (initialized_pc subtract whole regions start count tail s input)
  have target : Digit32Trim.atPC (start+108) 13=pcAt start 121 := by
    unfold Digit32Trim.atPC pcAt
    congr 1
  exact h.trans target

theorem initialized_cps (subtract : Bool) (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (count tail : Nat) (s : State)
    (input : Input whole regions start subtract count tail s) :
    Cps whole regions s (initialized subtract count tail s) (4+(13*count+2+11*tail)+3) := by
  have p := prepared_pointers subtract s
  have fields := prepared_fields subtract s
  have counter : (prepared subtract s).getReg .x21=BitVec.ofNat 64 count := fields.2.2.1.trans input.lenB
  have tc : (prepared subtract s).getReg .x22=BitVec.ofNat 64 tail := by
    rw [fields.2.1,input.lenA,input.lenB,Nat.add_comm count tail,BitVec.ofNat_add,BitVec.add_sub_cancel]
  have commonAccess : Access (kind subtract) whole regions ((prepared subtract s).getReg .x18)
      ((prepared subtract s).getReg .x19) ((prepared subtract s).getReg .x20) count := by
    rw [p.1,p.2.1,p.2.2]
    intro i hi
    have a := input.readA i (by omega)
    have b := input.readB i hi
    have o := input.writeOut i (by omega)
    exact ⟨a.1,fun _ => b.1,o.1,a.2,fun _ => b.2,o.2⟩
  have tailAccess : Access (tailKind subtract) whole regions
      ((prepared subtract s).getReg .x18+BitVec.ofNat 64 (8*count))
      ((prepared subtract s).getReg .x19+BitVec.ofNat 64 (8*count))
      ((prepared subtract s).getReg .x20+BitVec.ofNat 64 (8*count)) tail := by
    rw [p.1,p.2.1,p.2.2]
    intro i hi
    have a := input.readA (count+i) (by omega)
    have o := input.writeOut (count+i) (by omega)
    have never : (tailKind subtract).binary≠true := by cases subtract <;> decide
    rw [At,offset_add,offset_add,offset_add]
    exact ⟨a.1,fun h => False.elim (never h),o.1,a.2,fun h => False.elim (never h),o.2⟩
  have prepPC := prepared_pc subtract s start input.pc
  have middle := arithmetic_cps subtract whole regions start bounded placed count tail input.positive
    (by have := input.bound;omega) (by have := input.bound;omega) (prepared subtract s) counter tc prepPC commonAccess tailAccess
  have endPC := arithmetic_pc subtract start count tail input.positive
    (by have := input.bound;omega) (by have := input.bound;omega) (prepared subtract s) counter tc prepPC
  have endPointer := (arithmetic_pointers subtract count tail (prepared subtract s)).2.2
  rw [p.2.2] at endPointer
  have guard := input.writeOut (count+tail) (by omega)
  have last := finished_cps subtract whole regions start bounded placed (arithmetic subtract count tail (prepared subtract s)) endPC
    (by intro _;rw [endPointer];exact guard.1) (by intro _;rw [endPointer];exact guard.2)
  exact ((prepared_cps subtract whole regions start bounded placed s input.pc).trans middle).trans last

theorem completed_cps (subtract : Bool) (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (count tail : Nat) (s : State)
    (input : Input whole regions start subtract count tail s) :
    Cps whole regions s (completed subtract count tail s) (completeSteps subtract count tail s) := by
  have bounds := initializedLength_bounds subtract count tail input.positive
  have fields := initialized_fields subtract count tail input.positive s input.lenA input.saved
  have ptr : (initialized subtract count tail s).getReg .x20=
      (initialized subtract count tail s).getReg .x19+BitVec.ofNat 64 (8*(initializedLength subtract count tail-1)) := by
    rw [fields.1];exact fields.2.1
  apply Cps.trans (initialized_cps subtract whole regions start bounded placed count tail s input)
  intro fuel
  apply Digit32TrimCell.run_at whole (start+108) (by omega)
    (by intro j hj;rw [show start+108+j=start+(108+j) by omega,placed (108+j) (by omega)];interval_cases j <;> rfl)
    regions (initializedLength subtract count tail) bounds.1 (by have := input.bound;omega)
    (initialized subtract count tail s) fields.2.2 ptr (initialized_pc subtract whole regions start count tail s input)
  · intro i hi
    rw [fields.1]
    exact input.readOut i (by omega)
  · rw [fields.1];exact input.lengthPermit
  · rw [fields.1];exact input.signPermit
  · rw [fields.1];exact input.lengthAligned
  · rw [fields.1];exact input.signAligned


theorem initialized_frame (subtract : Bool) (count tail : Nat) (s : State) (address : Word)
    (space : (s.getReg .x20).toNat+8*(count+tail+1)≤2^64)
    (apartA : Apart (s.getReg .x20) (s.getReg .x18) (count+tail) (count+tail))
    (apartB : Apart (s.getReg .x20) (s.getReg .x19) (count+tail) count)
    (outside : ∀i<count+tail+1,address≠s.getReg .x20+BitVec.ofNat 64 (8*i)) :
    (initialized subtract count tail s).getMem address=s.getMem address := by
  have effect := initialized_effect subtract count tail s (by omega) apartA apartB
  have len := answer_length subtract (s.readWords (s.getReg .x18) (count+tail))
    (s.readWords (s.getReg .x19) count) (by simp only [readWords_length];omega)
  rw [readWords_length] at len
  have small : (answer subtract (s.readWords (s.getReg .x18) (count+tail))
      (s.readWords (s.getReg .x19) count)).length≤count+tail+1 := by
    rw [len];cases subtract <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> omega
  exact (congrFun effect address).trans (writeWords_frame s (s.getReg .x20) _ address
    (fun i hi => outside i (by omega)))

theorem completed_frame (subtract : Bool) (count tail : Nat) (s : State) (negative : Bool)
    (input : ValueInput subtract count tail s negative) (address : Word)
    (outside : ∀i<count+tail+1,address≠s.getReg .x20+BitVec.ofNat 64 (8*i))
    (apartLength : address≠s.getReg .x20-16) (apartSign : address≠s.getReg .x20-8) :
    (completed subtract count tail s).getMem address=s.getMem address := by
  have fields := initialized_fields subtract count tail input.positive s input.lenA input.saved
  have bounds := initializedLength_bounds subtract count tail input.positive
  have frame := Digit32TrimCell.run_frame (initializedLength subtract count tail) bounds.1
    (initialized subtract count tail s) fields.2.2 address
    (by rw [fields.1];exact apartLength) (by rw [fields.1];exact apartSign)
  exact frame.trans (initialized_frame subtract count tail s address input.space input.apartA input.apartB outside)

theorem completed_semantic (subtract : Bool) (count tail : Nat) (s : State) (negative : Bool)
    (input : ValueInput subtract count tail s negative) :
    Digit32Cell.value (completed subtract count tail s) (s.getReg .x20)=
      Digit32Cell.signedValue negative (s.readWords (s.getReg .x18) (count+tail))+
      Digit32Cell.signedValue (if subtract then !negative else negative) (s.readWords (s.getReg .x19) count) := by
  rw [completed_value subtract count tail s negative input]
  have spec := (answer_spec subtract _ _ (by simp only [readWords_length];omega)
    input.digitsA input.digitsB input.larger).2
  cases subtract
  · exact signed_sum negative _ _ _ spec
  · exact signed_difference negative _ _ _ (input.larger rfl) spec

end HermiteSVP.Lll.Digit32SignedAdd.Arithmetic
