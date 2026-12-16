import Submission.Digit32Multiply
import Submission.MemoryView

namespace HermiteSVP.Lll.Digit32Cell
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

/-- A nonzero representation ends in a nonzero most-significant digit; zero uses one word. -/
def Canonical (ws : List Word) : Prop :=
  ws=[0] ∨ (ws≠[] ∧ ws.getLast?≠some 0)

/-- Remove all most-significant zero digits. The temporary empty zero is normalized below. -/
def trim : List Word → List Word
  | [] => []
  | w::ws => let tail := trim ws; if tail=[] ∧ w=0 then [] else w::tail

def normalize (ws : List Word) : List Word := if trim ws=[] then [0] else trim ws

def signedValue (negative : Bool) (ws : List Word) : Int :=
  if negative then -(Digit32.value ws : Int) else (Digit32.value ws : Int)

def canonicalSign (negative : Bool) (ws : List Word) : Bool := negative && Digit32.value ws != 0

/-- Header words are at -16 and -8 bytes relative to the digit pointer. Padding is unconstrained. -/
def usedLength (s : State) (pointer : Word) : Nat := (s.getMem (pointer-16)).toNat
def sign (s : State) (pointer : Word) : Bool := s.getMem (pointer-8) != 0
def words (s : State) (pointer : Word) : List Word := s.readWords pointer (usedLength s pointer)
def value (s : State) (pointer : Word) : Int := signedValue (sign s pointer) (words s pointer)

structure Valid (s : State) (pointer : Word) (capacity : Nat) : Prop where
  positive : 0<usedLength s pointer
  fits : usedLength s pointer≤capacity
  digits : Digits (words s pointer)
  canonical : Canonical (words s pointer)
  signBit : s.getMem (pointer-8)=0 ∨ s.getMem (pointer-8)=1

theorem value_zeroes (n : Nat) : Digit32.value (List.replicate n (0 : Word))=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,Digit32.value,ih,Nat.mul_zero,Nat.add_zero];rfl

theorem trim_prefix (ws : List Word) : ∃k,ws=trim ws++List.replicate k 0 := by
  induction ws with
  | nil => exact ⟨0,rfl⟩
  | cons w ws ih =>
    obtain ⟨k,h⟩ := ih
    by_cases gone : trim ws=[] ∧ w=0
    · refine ⟨k+1,?_⟩
      rw [trim,if_pos gone,List.nil_append,List.replicate_succ,gone.2]
      simpa only [gone.1,List.nil_append] using congrArg (fun tail : List Word => (0 : Word)::tail) h
    · refine ⟨k,?_⟩
      rw [trim,if_neg gone,List.cons_append]
      exact congrArg (fun tail : List Word => w::tail) h

theorem trim_length (ws : List Word) : (trim ws).length≤ws.length := by
  obtain ⟨k,h⟩ := trim_prefix ws
  have lengths := congrArg List.length h
  simp only [List.length_append] at lengths
  omega

theorem trim_value (ws : List Word) : Digit32.value (trim ws)=Digit32.value ws := by
  obtain ⟨k,h⟩ := trim_prefix ws
  conv_rhs => rw [h,Digit32.value_append,value_zeroes,Nat.mul_zero,Nat.add_zero]

theorem trim_digits (ws : List Word) (valid : Digits ws) : Digits (trim ws) := by
  obtain ⟨k,h⟩ := trim_prefix ws
  intro w member
  exact valid w (h ▸ List.mem_append_left _ member)

theorem trim_last (ws : List Word) : (trim ws).getLast?≠some 0 := by
  induction ws with
  | nil => simp [trim]
  | cons w ws ih =>
    by_cases gone : trim ws=[] ∧ w=0
    · simp only [trim,if_pos gone,List.getLast?_nil,ne_eq,reduceCtorEq,not_false_eq_true]
    · rw [trim,if_neg gone]
      cases tail : trim ws with
      | nil =>
        have nonzero : w≠0 := by intro hw;exact gone ⟨tail,hw⟩
        simpa only [List.getLast?_singleton,ne_eq,Option.some.injEq] using nonzero
      | cons v vs =>
        rw [tail] at ih
        simpa only [List.getLast?_cons_cons] using ih

theorem normalize_nonempty (ws : List Word) : normalize ws≠[] := by
  unfold normalize
  split <;> simp_all

theorem normalize_canonical (ws : List Word) : Canonical (normalize ws) := by
  unfold normalize
  split
  · exact Or.inl rfl
  · rename_i nonempty
    exact Or.inr ⟨nonempty,trim_last ws⟩

theorem normalize_value (ws : List Word) : Digit32.value (normalize ws)=Digit32.value ws := by
  unfold normalize
  split
  · rename_i empty
    have h := trim_value ws
    rw [empty] at h
    change 0=Digit32.value ws
    exact h
  · exact trim_value ws

theorem normalize_digits (ws : List Word) (valid : Digits ws) : Digits (normalize ws) := by
  unfold normalize
  split
  · intro w member
    have eq : w=0 := by simpa using member
    subst w
    change 0<2^32
    decide
  · exact trim_digits ws valid

theorem normalize_length (ws : List Word) : (normalize ws).length≤max 1 ws.length := by
  unfold normalize
  split
  · simp
  · exact (trim_length ws).trans (Nat.le_max_right _ _)

theorem normalize_prefix (ws : List Word) (nonempty : ws≠[]) :
    ∃k,ws=normalize ws++List.replicate k 0 := by
  obtain ⟨k,h⟩ := trim_prefix ws
  unfold normalize
  split
  · rename_i empty
    rw [empty,List.nil_append] at h
    cases k with
    | zero => exact (nonempty h).elim
    | succ k => exact ⟨k,by simpa only [List.replicate_succ,List.cons_append,List.nil_append] using h⟩
  · exact ⟨k,h⟩

theorem normalize_length_of_nonempty (ws : List Word) (nonempty : ws≠[]) :
    0<(normalize ws).length ∧ (normalize ws).length≤ws.length := by
  have positive : 0<(normalize ws).length := List.length_pos_iff.mpr (normalize_nonempty ws)
  have h := normalize_length ws
  have posInput : 0<ws.length := List.length_pos_iff.mpr nonempty
  exact ⟨positive,by omega⟩

theorem normalize_signed (negative : Bool) (ws : List Word) :
    signedValue (canonicalSign negative ws) (normalize ws)=signedValue negative ws := by
  cases negative <;> by_cases zero : Digit32.value ws=0 <;>
    simp [signedValue,canonicalSign,normalize_value,zero]

theorem normalize_spec (ws : List Word) (valid : Digits ws) (nonempty : ws≠[]) :
    Digits (normalize ws) ∧ Canonical (normalize ws) ∧
    0<(normalize ws).length ∧ (normalize ws).length≤ws.length ∧
    Digit32.value (normalize ws)=Digit32.value ws :=
  ⟨normalize_digits ws valid,normalize_canonical ws,(normalize_length_of_nonempty ws nonempty).1,
    (normalize_length_of_nonempty ws nonempty).2,normalize_value ws⟩

end HermiteSVP.Lll.Digit32Cell
