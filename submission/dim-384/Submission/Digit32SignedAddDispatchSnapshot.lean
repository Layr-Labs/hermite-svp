import Submission.Digit32SignedAddDispatchControl
import Submission.Digit32SignedAddDispatchEntry

namespace HermiteSVP.Lll.Digit32SignedAdd.Dispatch
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbArithmetic LimbMemory SignedMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

structure Snapshot (s t : State) (m n : Nat) (sa sb : Bool) : Prop where
  memory : t.mem=s.mem
  registers : ∀r,Reserved r → t.getReg r=s.getReg r
  pointerA : t.getReg .x18=s.getReg .x18
  pointerB : t.getReg .x19=s.getReg .x19
  lengthA : t.getReg .x12=BitVec.ofNat 64 m
  lengthB : t.getReg .x13=BitVec.ofNat 64 n
  signA : t.getReg .x28=bitWord sa
  signB : t.getReg .x14=bitWord sb
  saved : t.getReg .x23=s.getReg .x20

theorem Snapshot.entry (whole : Image) (regions : Option MemoryRegions) (start : Nat) (subtract : Bool)
    (s : State) (m n : Nat) (sa sb : Bool) (input : Input whole regions start subtract s m n sa sb) :
    Snapshot s (Entry.run subtract s) m n sa (sb != subtract) := by
  have fields := Entry.run_fields whole regions start subtract s m n sa sb input
  exact ⟨Entry.run_memory subtract s,
    fun r hr => Entry.run_register subtract s r (by simp only [Reserved,List.mem_cons,List.mem_singleton,not_or] at *;tauto),
    (Entry.run_pointers subtract s).1,(Entry.run_pointers subtract s).2.1,
    fields.1,fields.2.1,fields.2.2.1,fields.2.2.2.1,fields.2.2.2.2⟩

theorem Snapshot.transfer (s t u : State) (m n : Nat) (sa sb : Bool) (snapshot : Snapshot s t m n sa sb)
    (memory : u.mem=t.mem) (registers : ∀r,r∉[.x2,.x3,.x5,.x6] → u.getReg r=t.getReg r) :
    Snapshot s u m n sa sb := by
  exact ⟨memory.trans snapshot.memory,
    fun r hr => (registers r (by simp only [Reserved,List.mem_cons,List.mem_singleton,not_or] at *;tauto)).trans (snapshot.registers r hr),
    (registers .x18 (by decide)).trans snapshot.pointerA,(registers .x19 (by decide)).trans snapshot.pointerB,
    (registers .x12 (by decide)).trans snapshot.lengthA,(registers .x13 (by decide)).trans snapshot.lengthB,
    (registers .x28 (by decide)).trans snapshot.signA,(registers .x14 (by decide)).trans snapshot.signB,
    (registers .x23 (by decide)).trans snapshot.saved⟩

theorem Snapshot.branch (s t : State) (m n : Nat) (sa sb : Bool) (snapshot : Snapshot s t m n sa sb) (kind : Branch) :
    Snapshot s (branchState kind t) m n sa sb :=
  snapshot.transfer s t _ m n sa sb (branch_memory kind t) (fun r _ => branch_register kind t r)

theorem Snapshot.compare (s t : State) (m n : Nat) (sa sb : Bool) (snapshot : Snapshot s t m n sa sb) :
    Snapshot s (compareReady t) m n sa sb :=
  snapshot.transfer s t _ m n sa sb (compareReady_memory t)
    (fun r hr => compareReady_register t r (by simp only [List.mem_cons,List.mem_singleton,not_or] at hr;tauto))

theorem Snapshot.wordsA (s t : State) (m n : Nat) (sa sb : Bool) (snapshot : Snapshot s t m n sa sb) :
    t.readWords (t.getReg .x18) m=s.readWords (s.getReg .x18) m := by
  rw [snapshot.pointerA,readWords_of_mem_eq _ _ snapshot.memory]

theorem Snapshot.wordsB (s t : State) (m n : Nat) (sa sb : Bool) (snapshot : Snapshot s t m n sa sb) :
    t.readWords (t.getReg .x19) n=s.readWords (s.getReg .x19) n := by
  rw [snapshot.pointerB,readWords_of_mem_eq _ _ snapshot.memory]

theorem Snapshot.noSwap (start : Nat) (s t : State) (m n : Nat) (sa sb sub : Bool)
    (snapshot : Snapshot s t m n sa sb) (pc : t.pc=pcAt start (Arithmetic.prepIndex sub))
    (length : n≤m) (operation : sub=(sa != sb))
    (larger : sub=true → Digit32.value (s.readWords (s.getReg .x19) n)≤Digit32.value (s.readWords (s.getReg .x18) m)) :
    Result start s t m n sa sb := by
  have maxEq : max m n=m := max_eq_left length
  have minEq : min m n=n := min_eq_right length
  refine ⟨snapshot.memory,snapshot.registers,snapshot.saved,Or.inl ⟨sub,false,?_⟩⟩
  constructor
  · exact pc
  · exact snapshot.pointerA
  · exact snapshot.pointerB
  · rw [maxEq];exact snapshot.lengthA
  · rw [minEq];exact snapshot.lengthB
  · exact maxEq.symm
  · exact minEq.symm
  · exact snapshot.signA
  · exact operation
  · rw [maxEq,minEq,snapshot.wordsA s t m n sa sb,snapshot.wordsB s t m n sa sb]
    exact larger

def orderSwap (sub : Bool) (s : State) : State := if sub then signSwapped s else swapped s

theorem orderSwap_memory (sub : Bool) (s : State) : (orderSwap sub s).mem=s.mem := by
  cases sub
  · exact swapped_memory s
  · exact signSwapped_memory s

theorem orderSwap_register (sub : Bool) (s : State) (r : Reg)
    (apart : r∉[.x2,.x18,.x19,.x12,.x13,.x28]) : (orderSwap sub s).getReg r=s.getReg r := by
  cases sub
  · exact swapped_register s r (by simp only [List.mem_cons,List.mem_singleton,not_or] at *;tauto)
  · exact signSwapped_register s r apart

theorem orderSwap_fields (sub : Bool) (s : State) :
    (orderSwap sub s).getReg .x18=s.getReg .x19 ∧ (orderSwap sub s).getReg .x19=s.getReg .x18 ∧
    (orderSwap sub s).getReg .x12=s.getReg .x13 ∧ (orderSwap sub s).getReg .x13=s.getReg .x12 ∧
    (orderSwap sub s).getReg .x28=if sub then s.getReg .x14 else s.getReg .x28 := by
  cases sub
  · have h := swapped_fields s
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,swapped_register s .x28 (by decide)⟩
  · exact signSwapped_fields s

theorem orderSwap_pc (sub : Bool) (s : State) (start : Nat) (pc : s.pc=pcAt start (if sub then 68 else 11)) :
    (orderSwap sub s).pc=pcAt start (Arithmetic.prepIndex sub) := by
  cases sub
  · change (swapped s).pc=_
    rw [swapped_pc,pc]
    exact pcAt_add start 11 6
  · change (signSwapped s).pc=_
    rw [signSwapped_pc,pc]
    exact pcAt_add start 68 7

theorem orderSwap_cps (sub : Bool) (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (s : State)
    (pc : s.pc=pcAt start (if sub then 68 else 11)) :
    Cps whole regions s (orderSwap sub s) (if sub then 7 else 6) := by
  cases sub
  · exact swapped_cps false whole regions start bounded placed s pc
  · exact signSwapped_cps whole regions start bounded placed s pc

theorem Snapshot.withSwap (start : Nat) (s t : State) (m n : Nat) (sa sb sub : Bool)
    (snapshot : Snapshot s t m n sa sb) (pc : t.pc=pcAt start (if sub then 68 else 11))
    (length : m≤n) (operation : sub=(sa != sb))
    (larger : sub=true → Digit32.value (s.readWords (s.getReg .x18) m)≤Digit32.value (s.readWords (s.getReg .x19) n)) :
    Result start s (orderSwap sub t) m n sa sb := by
  have maxEq : max m n=n := max_eq_right length
  have minEq : min m n=m := min_eq_left length
  have fields := orderSwap_fields sub t
  have memory := (orderSwap_memory sub t).trans snapshot.memory
  have pointerA := fields.1.trans snapshot.pointerB
  have pointerB := fields.2.1.trans snapshot.pointerA
  have sign : (if sub then bitWord sb else bitWord sa)=bitWord sb := by
    cases sa <;> cases sb <;> cases sub <;> simp at operation ⊢
  refine ⟨memory,?_,?_,Or.inl ⟨sub,true,?_⟩⟩
  · intro r hr
    exact (orderSwap_register sub t r (by simp only [Reserved,List.mem_cons,List.mem_singleton,not_or] at *;tauto)).trans
      (snapshot.registers r hr)
  · exact (orderSwap_register sub t .x23 (by decide)).trans snapshot.saved
  · constructor
    · exact orderSwap_pc sub t start pc
    · exact pointerA
    · exact pointerB
    · rw [maxEq];exact fields.2.2.1.trans snapshot.lengthB
    · rw [minEq];exact fields.2.2.2.1.trans snapshot.lengthA
    · exact maxEq.symm
    · exact minEq.symm
    · rw [fields.2.2.2.2,snapshot.signA,snapshot.signB,sign]
      rfl
    · exact operation
    · rw [maxEq,minEq,pointerA,pointerB,readWords_of_mem_eq _ _ memory,readWords_of_mem_eq _ _ memory]
      exact larger

theorem Snapshot.sign_taken (s t : State) (m n : Nat) (sa sb : Bool) (snapshot : Snapshot s t m n sa sb) :
    branchTaken .sign t ↔ sa≠sb := by
  change t.getReg .x28≠t.getReg .x14 ↔ _
  rw [snapshot.signA,snapshot.signB]
  cases sa <;> cases sb <;> decide

theorem Snapshot.lengths (s t : State) (m n : Nat) (sa sb : Bool) (snapshot : Snapshot s t m n sa sb)
    (mb : m<2^64) (nb : n<2^64) : (t.getReg .x12).toNat=m ∧ (t.getReg .x13).toNat=n := by
  rw [snapshot.lengthA,snapshot.lengthB,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt mb,Nat.mod_eq_of_lt nb]
  exact ⟨rfl,rfl⟩

end HermiteSVP.Lll.Digit32SignedAdd.Dispatch
