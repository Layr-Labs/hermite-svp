import Submission.Digit32SignedAddDispatchSnapshot

namespace HermiteSVP.Lll.Digit32SignedAdd.Dispatch
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbArithmetic LimbMemory SignedMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem same_sign (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (s t : State) (m n : Nat) (sa sb : Bool)
    (snapshot : Snapshot s t m n sa sb) (pc : t.pc=pcAt start 10) (same : sa=sb)
    (mb : m<2^64) (nb : n<2^64) :
    ∃u cycles,Cps whole regions t u cycles ∧ cycles≤7 ∧ Result start s u m n sa sb := by
  have fields := snapshot.lengths s t m n sa sb mb nb
  have step := branch_cps .addOrder whole regions start bounded placed t pc
  have next := snapshot.branch s t m n sa sb .addOrder
  have op : false=(sa != sb) := by simp [same]
  by_cases le : n≤m
  · have take : branchTaken .addOrder t := by change (t.getReg .x13).toNat≤(t.getReg .x12).toNat;rw [fields.1,fields.2];exact le
    have here : (branchState .addOrder t).pc=pcAt start 17 := by
      rw [branch_pc .addOrder t start pc,ite_eq_left take];rfl
    exact ⟨_,1,step,by omega,next.noSwap start s _ m n sa sb false here le op (by intro h;contradiction)⟩
  · have skip : ¬branchTaken .addOrder t := by change ¬(t.getReg .x13).toNat≤(t.getReg .x12).toNat;rw [fields.1,fields.2];exact le
    have here : (branchState .addOrder t).pc=pcAt start 11 := by
      rw [branch_pc .addOrder t start pc,ite_eq_right skip];rfl
    exact ⟨_,7,step.trans (orderSwap_cps false whole regions start bounded placed _ here),by omega,
      next.withSwap start s _ m n sa sb false here (by omega) op (by intro h;contradiction)⟩

theorem compare_offset (m : Nat) (positive : 0<m) :
    ((BitVec.ofNat 64 m : Word)-1)<<<3=BitVec.ofNat 64 (8*(m-1)) := by
  have equal : m=(m-1)+1 := by omega
  have down : (BitVec.ofNat 64 m : Word)-1=BitVec.ofNat 64 (m-1) := by
    conv_lhs => rw [equal,BitVec.ofNat_add]
    bv_omega
  rw [down,BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 (m-1)*BitVec.ofNat 64 8=_
  rw [← BitVec.ofNat_mul,Nat.mul_comm]

theorem compare_equal_length (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (subtract : Bool) (s t : State)
    (m n : Nat) (sa rawB sb : Bool) (source : Input whole regions start subtract s m n sa rawB)
    (snapshot : Snapshot s t m n sa sb) (pc : t.pc=pcAt start 52) (same : m=n) :
    ∃u cycles,Cps whole regions t u cycles ∧ cycles≤6*m+4 ∧ Snapshot s u m n sa sb ∧
      Compare.Result start (Digit32.value (s.readWords (s.getReg .x18) m))
        (Digit32.value (s.readWords (s.getReg .x19) n)) u := by
  subst n
  have positive := source.positiveA
  have len : m-1+1=m := by omega
  have snap := snapshot.compare s t m m sa sb
  have here : (compareReady t).pc=pcAt start 56 := by
    rw [compareReady_pc,pc];exact pcAt_add start 52 4
  have ptr := compareReady_pointers t
  rw [snapshot.lengthA,compare_offset m positive] at ptr
  have input : Compare.Input whole regions start (compareReady t) (m-1) := by
    constructor
    · exact here
    · rw [snap.pointerA];have := source.roomA;omega
    · rw [snap.pointerA,len];exact source.spaceA
    · rw [snap.pointerB,len];exact source.spaceB
    · rw [compareReady_register t .x18 (by decide)];exact ptr.1
    · rw [compareReady_register t .x19 (by decide)];exact ptr.2
    · rw [snap.pointerA,len];exact source.accessA
    · rw [snap.pointerB,len];exact source.accessB
    · rw [len,snap.wordsA s _ m m sa sb];exact source.digitsA
    · rw [len,snap.wordsB s _ m m sa sb];exact source.digitsB
  obtain ⟨u,cycles,execute,bound,memory,registers,comparison⟩ := Compare.complete whole regions start bounded placed (m-1) (compareReady t) input
  rw [len,snap.wordsA s _ m m sa sb,snap.wordsB s _ m m sa sb] at comparison
  refine ⟨u,4+cycles,(compareReady_cps whole regions start bounded placed t pc).trans execute,?_,
    snap.transfer s _ u m m sa sb memory registers,comparison⟩
  rw [len] at bound
  omega

theorem length_greater (whole : Image) (regions : Option MemoryRegions) (start : Nat) (subtract : Bool)
    (s : State) (m n : Nat) (sa sb : Bool) (source : Input whole regions start subtract s m n sa sb) :
    (m<n → Digit32.value (s.readWords (s.getReg .x18) m)<Digit32.value (s.readWords (s.getReg .x19) n)) ∧
    (n<m → Digit32.value (s.readWords (s.getReg .x19) n)<Digit32.value (s.readWords (s.getReg .x18) m)) := by
  constructor
  · intro less
    refine Digit32CompareMath.longer_gt _ _ ?_ source.digitsA source.canonicalB ?_
    · intro empty
      have h := congrArg List.length empty
      simp only [readWords_length,List.length_nil] at h
      have := source.positiveA;omega
    · simpa only [readWords_length] using less
  · intro less
    refine Digit32CompareMath.longer_gt _ _ ?_ source.digitsB source.canonicalA ?_
    · intro empty
      have h := congrArg List.length empty
      simp only [readWords_length,List.length_nil] at h
      have := source.positiveB;omega
    · simpa only [readWords_length] using less

end HermiteSVP.Lll.Digit32SignedAdd.Dispatch
