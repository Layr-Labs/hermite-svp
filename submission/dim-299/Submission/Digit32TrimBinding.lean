import Submission.Digit32Cell
import Submission.Digit32TrimComplete
import Submission.SignedMemory

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.Digit32TrimBinding
open RiscvZkvm.Rv64 Riscv RiscvCandidate Digit32 SignedMemory LimbMemory
open Digit32Cell (normalize)

def used (s : State) (address : Word) (len : Nat) : Nat := (normalize (s.readWords address len)).length
def discarded (s : State) (address : Word) (len : Nat) : Nat := len-used s address len

theorem used_bounds (s : State) (address : Word) (len : Nat) (positive : 0 < len) :
    0 < used s address len ∧ used s address len ≤ len := by
  have nonempty : s.readWords address len ≠ [] := by
    intro empty
    have length := congrArg List.length empty
    rw [readWords_length] at length
    simp only [List.length_nil] at length
    omega
  simpa only [used,readWords_length] using Digit32Cell.normalize_length_of_nonempty _ nonempty

theorem normalized_read (s : State) (address : Word) (len : Nat) (positive : 0 < len) :
    s.readWords address (used s address len) = normalize (s.readWords address len) := by
  have bounds := used_bounds s address len positive
  have nonempty : s.readWords address len ≠ [] := by
    intro empty
    have length := congrArg List.length empty
    simp only [readWords_length,List.length_nil] at length
    omega
  obtain ⟨count,decomposition⟩ := Digit32Cell.normalize_prefix (s.readWords address len) nonempty
  apply List.ext_getElem
  · rw [readWords_length];rfl
  · intro i hi hj
    have index : i < used s address len := by simpa only [readWords_length] using hi
    have inside : i < len := by omega
    have lookup := congrArg (fun ws : List Word => ws[i]?) decomposition
    rw [List.getElem?_append_left hj,List.getElem?_eq_getElem (by rw [readWords_length];exact inside),
      List.getElem?_eq_getElem hj] at lookup
    rw [← Option.some.inj lookup,readWords_get s address len i inside,readWords_get s address _ i index]

theorem backward_address (address : Word) (len i : Nat) (inside : i < len) :
    (address+BitVec.ofNat 64 (8*(len-1)))-BitVec.ofNat 64 (8*i) =
      address+BitVec.ofNat 64 (8*(len-1-i)) := by
  have equation : 8*(len-1) = 8*(len-1-i)+8*i := by omega
  rw [equation,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_sub_cancel]

theorem zero_high (s : State) (address : Word) (len : Nat) (positive : 0 < len)
    (pointer : s.getReg .x20 = address+BitVec.ofNat 64 (8*(len-1))) :
    Digit32Trim.ZeroesBefore s (discarded s address len) := by
  have bounds := used_bounds s address len positive
  have nonempty : s.readWords address len ≠ [] := by
    intro empty
    have length := congrArg List.length empty
    simp only [readWords_length,List.length_nil] at length
    omega
  obtain ⟨count,decomposition⟩ := Digit32Cell.normalize_prefix (s.readWords address len) nonempty
  intro i hi
  have before : i < len := by unfold discarded at hi;omega
  have index : len-1-i < len := by omega
  have inZeros : (normalize (s.readWords address len)).length ≤ len-1-i := by
    change used s address len ≤ len-1-i
    unfold discarded at hi
    omega
  have lengths := congrArg List.length decomposition
  simp only [readWords_length,List.length_append,List.length_replicate] at lengths
  have lookup := congrArg (fun ws : List Word => ws[len-1-i]?) decomposition
  rw [List.getElem?_append_right inZeros,List.getElem?_replicate_of_lt (by omega),
    List.getElem?_eq_getElem (by rw [readWords_length];exact index)] at lookup
  rw [pointer,backward_address address len i before,← readWords_get s address len (len-1-i) index]
  exact Option.some.inj lookup

theorem top_last (s : State) (address : Word) (len : Nat) (positive : 0 < len)
    (pointer : s.getReg .x20 = address+BitVec.ofNat 64 (8*(len-1))) :
    (normalize (s.readWords address len)).getLast? =
      some (s.getMem (s.getReg .x20-BitVec.ofNat 64 (8*discarded s address len))) := by
  have bounds := used_bounds s address len positive
  have nonempty : s.readWords address len ≠ [] := by
    intro empty
    have length := congrArg List.length empty
    simp only [readWords_length,List.length_nil] at length
    omega
  obtain ⟨count,decomposition⟩ := Digit32Cell.normalize_prefix (s.readWords address len) nonempty
  have discardedSmall : discarded s address len < len := by unfold discarded;omega
  have indexEq : len-1-discarded s address len = used s address len-1 := by unfold discarded;omega
  rw [pointer,backward_address address len _ discardedSmall,indexEq,List.getLast?_eq_getElem?]
  have inside : used s address len-1 < len := by omega
  have lookup := congrArg (fun ws : List Word => ws[used s address len-1]?) decomposition
  rw [List.getElem?_append_left (by change used s address len-1 < used s address len;omega)] at lookup
  change (normalize (s.readWords address len))[used s address len-1]? = _
  rw [← lookup,List.getElem?_eq_getElem (by rw [readWords_length];exact inside),readWords_get s address len _ inside]

theorem terminal (s : State) (address : Word) (len : Nat) (positive : 0 < len)
    (pointer : s.getReg .x20 = address+BitVec.ofNat 64 (8*(len-1)))
    (zero : s.getMem (s.getReg .x20-BitVec.ofNat 64 (8*discarded s address len)) = 0) :
    used s address len = 1 := by
  have last := top_last s address len positive pointer
  rw [zero] at last
  rcases Digit32Cell.normalize_canonical (s.readWords address len) with small|nonzero
  · simp only [used,small,List.length_singleton]
  · exact (nonzero.2 last).elim

theorem value_zero_member (ws : List Word) (zero : Digit32.value ws = 0) : ∀ w ∈ ws, w = 0 := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have equation : w.toNat+base*Digit32.value ws = 0 := zero
    have head : w = 0 := by apply BitVec.eq_of_toNat_eq;change w.toNat=0;omega
    have tail : Digit32.value ws = 0 := by
      have positive : 0 < base := by decide
      nlinarith
    intro v member
    rcases List.mem_cons.mp member with same|member
    · exact same.trans head
    · exact ih tail v member

theorem top_zero_iff (s : State) (address : Word) (len : Nat) (positive : 0 < len)
    (pointer : s.getReg .x20 = address+BitVec.ofNat 64 (8*(len-1))) :
    s.getMem (s.getReg .x20-BitVec.ofNat 64 (8*discarded s address len)) = 0 ↔
      Digit32.value (s.readWords address len) = 0 := by
  constructor
  · intro zero
    have last := top_last s address len positive pointer
    rw [zero] at last
    rcases Digit32Cell.normalize_canonical (s.readWords address len) with small|nonzero
    · rw [← Digit32Cell.normalize_value,small]
      rfl
    · exact (nonzero.2 last).elim
  · intro zero
    have bounds := used_bounds s address len positive
    have discardedSmall : discarded s address len < len := by unfold discarded;omega
    rw [pointer,backward_address address len _ discardedSmall,
      ← readWords_get s address len (len-1-discarded s address len) (by omega)]
    exact value_zero_member _ zero _ (List.getElem_mem _)

theorem binding (s : State) (address : Word) (len : Nat) (positive : 0 < len)
    (pointer : s.getReg .x20 = address+BitVec.ofNat 64 (8*(len-1)))
    (counter : s.getReg .x31 = BitVec.ofNat 64 len) :
    0 < used s address len ∧ used s address len+discarded s address len = len ∧
      s.getReg .x31 = BitVec.ofNat 64 (used s address len+discarded s address len) ∧
      Digit32Trim.ZeroesBefore s (discarded s address len) ∧
      (Digit32Trim.top (discarded s address len) s = 0 → used s address len = 1) ∧
      (Digit32Trim.top (discarded s address len) s = 0 ↔ Digit32.value (s.readWords address len) = 0) := by
  have bounds := used_bounds s address len positive
  have total : used s address len+discarded s address len = len := by unfold discarded;omega
  exact ⟨bounds.1,total,total.symm ▸ counter,zero_high s address len positive pointer,
    terminal s address len positive pointer,top_zero_iff s address len positive pointer⟩

theorem header_apart (address : Word) (len i : Nat) (inside : i < len)
    (headerRoom : 16 ≤ address.toNat) (nowrap : address.toNat+8*len ≤ 2^64) :
    address+BitVec.ofNat 64 (8*i) ≠ address-16 ∧
      address+BitVec.ofNat 64 (8*i) ≠ address-8 := by
  have indexFit : 8*i < 2^64 := by omega
  have fit : address.toNat+8*i < 2^64 := by omega
  have digitNat : (address+BitVec.ofNat 64 (8*i)).toNat = address.toNat+8*i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt indexFit,Nat.mod_eq_of_lt fit]
  have apart (offset : Nat) (positive : 0 < offset) (small : offset ≤ 16) :
      address+BitVec.ofNat 64 (8*i) ≠ address-BitVec.ofNat 64 offset := by
    have offsetFit : offset < 2^64 := by omega
    have less : BitVec.ofNat 64 offset ≤ address := by
      rw [BitVec.le_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt offsetFit]
      omega
    intro same
    have values := congrArg BitVec.toNat same
    rw [digitNat,BitVec.toNat_sub_of_le less,BitVec.toNat_ofNat,Nat.mod_eq_of_lt offsetFit] at values
    omega
  exact ⟨apart 16 (by omega) (by omega),apart 8 (by omega) (by omega)⟩

end HermiteSVP.Lll.Digit32TrimBinding
