import Submission.WideOutputInvariant

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace HermiteSVP.Lll.WideOutput
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic ControlLoop64 Digit32MemorySplice CellLayout64 CellIo64 CellHeap64 CellControl64

variable {s t u : State} {heap base limbs j k : Nat} {source : Cell}

theorem Inv.keep (inv : Inv s t heap base limbs j source k) (kept : KeepPack t u) :
    Inv s u heap base limbs j source k := by
  refine ⟨(kept.2 .x4 (by decide)).trans inv.current, (kept.2 .x5 (by decide)).trans inv.stop,
    ?_, ?_, ?_, (kept.2 .x8 (by decide)).trans inv.complement,
    (kept.2 .x9 (by decide)).trans inv.digits, (kept.2 .x10 (by decide)).trans inv.index, ?_,?_,?_⟩
  · rw [kept.2 .x6 (by decide)];exact inv.used
  · rw [kept.2 .x7 (by decide)];exact inv.bounded
  · rw [kept.2 .x7 (by decide)];exact inv.carry
  · intro r h
    exact (kept.2 r (by rcases h with rfl|rfl|rfl <;> decide)).trans (inv.retained r h)
  · intro i hi;exact (congrFun kept.1 _).trans (inv.written i hi)
  · intro address outside;exact (congrFun kept.1 _).trans (inv.frame address outside)

theorem Inv.internal (inv : Inv s t heap base limbs j source k)
    (space : heap+scratchBytes≤2^64) (done : k≤limbs)
    (external : ∀i<limbs, External heap (outputAddress base (j*limbs+i))) (cell : Cell) (placed : cell.placed) :
    Frame s t heap cell := by
  intro index valid
  apply inv.frame
  intro i hi
  exact (external_cell heap _ (external i (by omega)) space cell placed index valid).symm

theorem Inv.controls (inv : Inv s t heap base limbs j source k)
    (space : heap+scratchBytes≤2^64) (done : k≤limbs)
    (external : ∀i<limbs, External heap (outputAddress base (j*limbs+i))) :
    ControlFrame s t heap := by
  intro slot valid
  apply inv.frame
  intro i hi
  exact (external_control heap _ (external i (by omega)) space slot valid).symm

theorem different (base first limbs i k : Nat) (room : base+8*(first+limbs)<2^64)
    (before : i<k) (inside : k≤limbs) :
    outputAddress base (first+i) ≠ outputAddress base (first+k) := by
  have left : base+8*(first+i)<2^64 := by omega
  have right : base+8*(first+k)<2^64 := by omega
  intro h
  have eq := congrArg BitVec.toNat h
  simp only [outputAddress,BitVec.toNat_ofNat,Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right] at eq
  omega

theorem output_advance (base first k : Nat) :
    outputAddress base (first+k)+8=outputAddress base (first+(k+1)) := by
  rw [←output_succ,Nat.add_assoc]

theorem Inv.branch (inv : Inv s t heap base limbs j source k) (inside : k<limbs)
    (room : base+8*(j*limbs+limbs)<2^64) (leaf : Nat) (pc : t.pc=pcAt (leaf+21)) :
    (jump t).pc=if k+1=limbs then pcAt (leaf+29) else pcAt (leaf+13) := by
  rw [jump_pc t pc,inv.current,inv.stop,output_advance]
  by_cases last : k+1=limbs
  · simp [last]
  · rw [ite_eq_right last,ite_eq_right (different base (j*limbs) limbs (k+1) limbs room (by omega) (by omega))]

theorem Inv.advance (inv : Inv s t heap base limbs j source k) (inside : k<limbs)
    (room : base+8*(j*limbs+limbs)<2^64)
    (valid : Digit32Cell.Valid s (source.pointer heap) source.kind.capacity)
    (word : t.getReg .x11=pair ((Digit32Cell.words s (source.pointer heap)).drop (2*k))) :
    Inv s (jump t) heap base limbs j source (k+1) := by
  have digs : Digit32.Digits ((Digit32Cell.words s (source.pointer heap)).drop (2*k)) :=
    fun w h => valid.digits w (List.mem_of_mem_drop h)
  have result := convert _ digs (Digit32Cell.sign s (source.pointer heap)) _ inv.bounded
  dsimp only at result
  rw [inv.carry,shifted_word,List.drop_drop,←Nat.mul_succ,←shifted_succ] at result
  obtain ⟨ptr,src,idx,carry⟩ := jump_fields t
  refine ⟨?_,(jump_keep t .x5 (by decide)).trans inv.stop,?_,?_,?_,
    (jump_keep t .x8 (by decide)).trans inv.complement,?_,?_,?_,?_,?_⟩
  · rw [ptr,inv.current,output_advance]
  · rw [jump_keep t .x6 (by decide)];exact inv.used
  · rw [carry];exact next_small _ _
  · rw [carry,word,inv.complement];exact result.2
  · rw [src,inv.digits,Nat.mul_succ,offset_succ,offset_succ,BitVec.add_assoc]
    rfl
  · rw [idx,inv.index,Nat.mul_succ,BitVec.ofNat_add];rfl
  · intro r h
    exact (jump_keep t r (by rcases h with rfl|rfl|rfl <;> decide)).trans (inv.retained r h)
  · intro i hi
    rw [jump_mem,inv.current]
    by_cases same : i=k
    · subst i
      rw [ite_eq_left rfl,word,inv.complement]
      exact result.1
    · rw [ite_eq_right (different base (j*limbs) limbs i k room (by omega) (by omega))]
      exact inv.written i (by omega)
  · intro address apart
    rw [jump_mem,inv.current,ite_eq_right (apart k (by omega))]
    exact inv.frame address (fun i hi => apart i (by omega))

end HermiteSVP.Lll.WideOutput
