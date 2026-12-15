import Submission.Digit32SignedAddArithmeticExecution
import Submission.Digit32TrimCell

namespace HermiteSVP.Lll.Digit32SignedAdd.Arithmetic
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbMemory SignedMemory Digit32AddSubControl Digit32
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def initializedLength (subtract : Bool) (count tail : Nat) : Nat := count+tail+(if subtract then 0 else 1)
def initialized (subtract : Bool) (count tail : Nat) (s : State) : State :=
  finished subtract (arithmetic subtract count tail (prepared subtract s))
def answer (subtract : Bool) (us vs : List Word) : List Word :=
  let operation := long (kind subtract) us vs 0
  if subtract then operation.1 else operation.1++[operation.2]

theorem long_length (subtract : Bool) (us vs : List Word) (length : vs.length≤us.length) :
    (long (kind subtract) us vs 0).1.length=us.length := by
  apply array_length
  simp only [pad,List.length_append,List.length_replicate]
  omega

 theorem answer_length (subtract : Bool) (us vs : List Word) (length : vs.length≤us.length) :
    (answer subtract us vs).length=us.length+(if subtract then 0 else 1) := by
  have len := long_length subtract us vs length
  cases subtract <;> simp only [answer,Bool.false_eq_true,ite_false,ite_true,List.length_append,List.length_singleton,Nat.add_zero] at *
  · exact congrArg (fun n => n+1) len
  · exact len

theorem answer_spec (subtract : Bool) (us vs : List Word) (length : vs.length≤us.length)
    (hu : Digits us) (hv : Digits vs) (larger : subtract=true → value vs≤value us) :
    Digits (answer subtract us vs) ∧ value (answer subtract us vs)=
      (if subtract then value us-value vs else value us+value vs) := by
  cases subtract
  · exact ⟨(append_carry_spec us vs length hu hv).1,(append_carry_spec us vs length hu hv).2.2⟩
  · exact ⟨(subLong_spec us vs 0 length hu hv (by decide)).2.1,
      (subLong_exact us vs length hu hv (larger rfl)).2⟩

theorem prepared_pointers (subtract : Bool) (s : State) :
    (prepared subtract s).getReg .x18=s.getReg .x18 ∧
    (prepared subtract s).getReg .x19=s.getReg .x19 ∧
    (prepared subtract s).getReg .x20=s.getReg .x20 :=
  ⟨prepared_register subtract s .x18 (by decide),prepared_register subtract s .x19 (by decide),
    prepared_register subtract s .x20 (by decide)⟩

theorem prepared_result (subtract : Bool) (count tail : Nat) (s : State) :
    long (kind subtract) ((prepared subtract s).readWords ((prepared subtract s).getReg .x18) (count+tail))
      ((prepared subtract s).readWords ((prepared subtract s).getReg .x19) count) ((prepared subtract s).getReg .x11)=
    long (kind subtract) (s.readWords (s.getReg .x18) (count+tail)) (s.readWords (s.getReg .x19) count) 0 := by
  rw [(prepared_pointers subtract s).1,(prepared_pointers subtract s).2.1,
    readWords_of_mem_eq _ _ (prepared_memory subtract s),readWords_of_mem_eq _ _ (prepared_memory subtract s),
    (prepared_fields subtract s).2.2.2]

theorem initialized_effect (subtract : Bool) (count tail : Nat) (s : State)
    (nowrap : (s.getReg .x20).toNat+8*(count+tail)≤2^64)
    (apartA : Apart (s.getReg .x20) (s.getReg .x18) (count+tail) (count+tail))
    (apartB : Apart (s.getReg .x20) (s.getReg .x19) (count+tail) count) :
    (initialized subtract count tail s).mem=(s.writeWords (s.getReg .x20)
      (answer subtract (s.readWords (s.getReg .x18) (count+tail)) (s.readWords (s.getReg .x19) count))).mem := by
  have p := prepared_pointers subtract s
  have effect := arithmetic_effect subtract count tail (prepared subtract s)
    (by rw [p.2.2];exact nowrap) (by rw [p.2.2,p.1];exact apartA) (by rw [p.2.2,p.2.1];exact apartB)
  dsimp only at effect
  rw [prepared_result,p.2.2,Digit32Loop.writeWords_mem_eq _ _ (prepared_memory subtract s)] at effect
  have pointer := (arithmetic_pointers subtract count tail (prepared subtract s)).2.2
  rw [p.2.2] at pointer
  have length : (long (kind subtract) (s.readWords (s.getReg .x18) (count+tail))
      (s.readWords (s.getReg .x19) count) 0).1.length=count+tail :=
    (long_length subtract _ _ (by simp only [readWords_length];omega)).trans (readWords_length _ _ _)
  cases subtract
  · have guard := add_finish_effect s (arithmetic false count tail (prepared false s)) (s.getReg .x20)
      (long (kind false) (s.readWords (s.getReg .x18) (count+tail)) (s.readWords (s.getReg .x19) count) 0).1
      effect.1 (by rw [length];exact pointer)
    rw [effect.2] at guard
    exact guard
  · exact (finished_memory true (arithmetic true count tail (prepared true s))).trans effect.1

theorem initialized_register (subtract : Bool) (count tail : Nat) (s : State) (r : Reg)
    (apart : r∉[.x2,.x3,.x4,.x8,.x11,.x18,.x19,.x20,.x21,.x22,.x31]) :
    (initialized subtract count tail s).getReg r=s.getReg r := by
  have e : r∉[.x19,.x20] := by simp only [List.mem_cons,List.mem_singleton,not_or] at *;tauto
  have a : r∉[.x2,.x3,.x4,.x8,.x11,.x18,.x19,.x20,.x21] := by simp only [List.mem_cons,List.mem_singleton,not_or] at *;tauto
  have p : r∉[.x31,.x22,.x21,.x11] := by simp only [List.mem_cons,List.mem_singleton,not_or] at *;tauto
  exact (finished_register subtract _ r e).trans
    ((arithmetic_register subtract count tail _ r a).trans (prepared_register subtract s r p))

theorem initialized_fields (subtract : Bool) (count tail : Nat) (positive : 0<count) (s : State)
    (lenA : s.getReg .x12=BitVec.ofNat 64 (count+tail)) (base : s.getReg .x23=s.getReg .x20) :
    (initialized subtract count tail s).getReg .x19=s.getReg .x20 ∧
    (initialized subtract count tail s).getReg .x20=s.getReg .x20+BitVec.ofNat 64 (8*(initializedLength subtract count tail-1)) ∧
    (initialized subtract count tail s).getReg .x31=BitVec.ofNat 64 (initializedLength subtract count tail) := by
  have output := (arithmetic_pointers subtract count tail (prepared subtract s)).2.2
  rw [(prepared_pointers subtract s).2.2] at output
  have saved : (arithmetic subtract count tail (prepared subtract s)).getReg .x23=s.getReg .x20 :=
    (arithmetic_register subtract count tail _ .x23 (by decide)).trans
      ((prepared_register subtract s .x23 (by decide)).trans base)
  have length := (prepared_fields subtract s).1
  rw [lenA] at length
  have countField := (finished_register subtract (arithmetic subtract count tail (prepared subtract s)) .x31 (by decide)).trans
    ((arithmetic_register subtract count tail (prepared subtract s) .x31 (by decide)).trans length)
  have outField := finished_fields subtract (arithmetic subtract count tail (prepared subtract s))
  refine ⟨outField.1.trans saved,?_,?_⟩
  · rw [show (initialized subtract count tail s).getReg .x20=_ from outField.2,output]
    cases subtract
    · simp only [initializedLength,Bool.false_eq_true,ite_false,Nat.add_sub_cancel]
    · change (s.getReg .x20+BitVec.ofNat 64 (8*(count+tail)))-8=_
      have eq : 8*(count+tail)=8*(count+tail-1)+8 := by omega
      simp only [initializedLength,ite_true,Nat.add_zero,eq,BitVec.ofNat_add]
      bv_omega
  · rw [show (initialized subtract count tail s).getReg .x31=_ from countField]
    cases subtract <;> simp only [initializedLength,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero,BitVec.ofNat_add]
    rfl

end HermiteSVP.Lll.Digit32SignedAdd.Arithmetic
