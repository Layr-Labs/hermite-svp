import Submission.Digit32FloorEntryCompare

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.Digit32FloorEntry.Compare
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 LimbMemory

def Access (whole : Image) (regions : Option MemoryRegions) (base : Word) (count : Nat) : Prop :=
  ∀ i<count,Read whole regions (base+BitVec.ofNat 64 (8*i))

structure Input (whole : Image) (regions : Option MemoryRegions) (start : Nat) (s : State) (lower : Nat) : Prop where
  pc : s.pc=pcAt start 18
  nowrapA : (s.getReg .x18).toNat+8*(lower+1)≤2^64
  nowrapB : (s.getReg .x19).toNat+8*(lower+1)≤2^64
  pointerA : s.getReg .x5=s.getReg .x18+BitVec.ofNat 64 (8*lower)
  pointerB : s.getReg .x6=s.getReg .x19+BitVec.ofNat 64 (8*lower)
  counter : s.getReg .x7=BitVec.ofNat 64 (lower+1)
  accessA : Access whole regions (s.getReg .x18) (lower+1)
  accessB : Access whole regions (s.getReg .x19) (lower+1)
  digitsA : Digits (s.readWords (s.getReg .x18) (lower+1))
  digitsB : Digits (s.readWords (s.getReg .x19) (lower+1))

theorem readWords_snoc (s : State) (base : Word) (count : Nat) :
    s.readWords base (count+1)=s.readWords base count++[s.getMem (base+BitVec.ofNat 64 (8*count))] := by
  rw [Digit32MemoryLists.readWords_append]
  rfl

theorem Input.splits {whole : Image} {regions : Option MemoryRegions} {start lower : Nat} {s : State}
    (input : Input whole regions start s lower) :
    s.readWords (s.getReg .x18) (lower+1)=s.readWords (s.getReg .x18) lower++[s.getMem (s.getReg .x5)] ∧
    s.readWords (s.getReg .x19) (lower+1)=s.readWords (s.getReg .x19) lower++[s.getMem (s.getReg .x6)] := by
  constructor
  · rw [input.pointerA];exact readWords_snoc s _ lower
  · rw [input.pointerB];exact readWords_snoc s _ lower

theorem Input.prefix_digits {whole : Image} {regions : Option MemoryRegions} {start lower : Nat} {s : State}
    (input : Input whole regions start s lower) :
    Digits (s.readWords (s.getReg .x18) lower) ∧ Digits (s.readWords (s.getReg .x19) lower) := by
  have a := input.digitsA
  have b := input.digitsB
  rw [input.splits.1] at a
  rw [input.splits.2] at b
  exact ⟨fun w h => a w (List.mem_append_left _ h),fun w h => b w (List.mem_append_left _ h)⟩

theorem Input.head_access {whole : Image} {regions : Option MemoryRegions} {start lower : Nat} {s : State}
    (input : Input whole regions start s lower) :
    Read whole regions (s.getReg .x5) ∧ Read whole regions (s.getReg .x6) := by
  have a := input.accessA lower (Nat.lt_succ_self lower)
  have b := input.accessB lower (Nat.lt_succ_self lower)
  rw [← input.pointerA] at a
  rw [← input.pointerB] at b
  exact ⟨a,b⟩

theorem Input.equal_relations {whole : Image} {regions : Option MemoryRegions} {start lower : Nat} {s : State}
    (input : Input whole regions start s lower) (equal : s.getMem (s.getReg .x5)=s.getMem (s.getReg .x6)) :
    (value (s.readWords (s.getReg .x18) (lower+1))=value (s.readWords (s.getReg .x19) (lower+1)) ↔
      value (s.readWords (s.getReg .x18) lower)=value (s.readWords (s.getReg .x19) lower)) ∧
    (value (s.readWords (s.getReg .x18) (lower+1))<value (s.readWords (s.getReg .x19) (lower+1)) ↔
      value (s.readWords (s.getReg .x18) lower)<value (s.readWords (s.getReg .x19) lower)) ∧
    (value (s.readWords (s.getReg .x19) (lower+1))<value (s.readWords (s.getReg .x18) (lower+1)) ↔
      value (s.readWords (s.getReg .x19) lower)<value (s.readWords (s.getReg .x18) lower)) := by
  rw [input.splits.1,input.splits.2]
  exact ⟨Digit32CompareMath.high_eq_eq _ _ _ _ (by simp [readWords_length]) equal,
    Digit32CompareMath.high_eq_lt _ _ _ _ (by simp [readWords_length]) equal,
    Digit32CompareMath.high_eq_lt _ _ _ _ (by simp [readWords_length]) equal.symm⟩

theorem previous_at (base : Word) (n : Nat) :
    (base+BitVec.ofNat 64 (8*(n+1)))-8=base+BitVec.ofNat 64 (8*n) := by
  have equation : 8*(n+1)=8*n+8 := by omega
  rw [equation,BitVec.ofNat_add,← BitVec.add_assoc]
  exact BitVec.add_sub_cancel _ _

theorem equal_words (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x5,.x6,.x7]) (count : Nat) :
    (equalState s).readWords ((equalState s).getReg r) count=s.readWords (s.getReg r) count := by
  rw [equal_register s r apart]
  exact readWords_of_mem_eq _ _ (equal_memory s) _ _

theorem Input.tail {whole : Image} {regions : Option MemoryRegions} {start lower : Nat} {s : State}
    (input : Input whole regions start s (lower+1)) (equal : s.getMem (s.getReg .x5)=s.getMem (s.getReg .x6)) :
    Input whole regions start (equalState s) lower := by
  have baseA := equal_register s .x18 (by simp)
  have baseB := equal_register s .x19 (by simp)
  have addrA : (equalState s).getReg .x5=s.getReg .x18+BitVec.ofNat 64 (8*lower) :=
    (equal_pointers s).1.trans ((congrArg (fun p : Word => p-8) input.pointerA).trans (previous_at _ lower))
  have addrB : (equalState s).getReg .x6=s.getReg .x19+BitVec.ofNat 64 (8*lower) :=
    (equal_pointers s).2.1.trans ((congrArg (fun p : Word => p-8) input.pointerB).trans (previous_at _ lower))
  have notOne : s.getReg .x7≠1 := by
    rw [input.counter]
    intro same
    have value := congrArg BitVec.toNat same
    have fit : lower+1+1<2^64 := by have h := input.nowrapA;omega
    have impossible : lower+1+1=1 := by
      simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,show (1:Word).toNat=1 from rfl] using value
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [equal_pc s start input.pc equal,ite_eq_right notOne]
  · rw [baseA];have h := input.nowrapA;omega
  · rw [baseB];have h := input.nowrapB;omega
  · exact addrA.trans (congrArg (fun p : Word => p+BitVec.ofNat 64 (8*lower)) baseA.symm)
  · exact addrB.trans (congrArg (fun p : Word => p+BitVec.ofNat 64 (8*lower)) baseB.symm)
  · rw [(equal_pointers s).2.2,input.counter,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  · rw [baseA];intro i hi;exact input.accessA i (by omega)
  · rw [baseB];intro i hi;exact input.accessB i (by omega)
  · rw [equal_words s .x18 (by simp)];exact input.prefix_digits.1
  · rw [equal_words s .x19 (by simp)];exact input.prefix_digits.2

def Result (start a b : Nat) (t : State) : Prop :=
  (t.pc=pcAt start 26 ∧ a=b) ∨ (t.pc=pcAt start 28 ∧ a<b) ∨ (t.pc=pcAt start 37 ∧ b<a)

theorem Result.lift {start a b aa bb : Nat} {t : State}
    (eq : a=b ↔ aa=bb) (lt : a<b ↔ aa<bb) (gt : b<a ↔ bb<aa) (result : Result start aa bb t) : Result start a b t := by
  rcases result with ⟨pc,equal⟩ | ⟨pc,less⟩ | ⟨pc,greater⟩
  · exact Or.inl ⟨pc,eq.mpr equal⟩
  · exact Or.inr (Or.inl ⟨pc,lt.mpr less⟩)
  · exact Or.inr (Or.inr ⟨pc,gt.mpr greater⟩)

theorem less_result {whole : Image} {regions : Option MemoryRegions} {start lower : Nat} {s : State}
    (input : Input whole regions start s lower)
    (less : (s.getMem (s.getReg .x5)).toNat<(s.getMem (s.getReg .x6)).toNat) :
    Result start (value (s.readWords (s.getReg .x18) (lower+1))) (value (s.readWords (s.getReg .x19) (lower+1))) (first s) := by
  refine Or.inr (Or.inl ⟨?_,?_⟩)
  · rw [first_pc s start input.pc,ite_eq_left less]
  · rw [input.splits.1,input.splits.2]
    exact Digit32CompareMath.high_lt _ _ _ _ (by simp [readWords_length]) input.prefix_digits.1 input.prefix_digits.2 less

theorem greater_result {whole : Image} {regions : Option MemoryRegions} {start lower : Nat} {s : State}
    (input : Input whole regions start s lower)
    (greater : (s.getMem (s.getReg .x6)).toNat<(s.getMem (s.getReg .x5)).toNat) :
    Result start (value (s.readWords (s.getReg .x18) (lower+1))) (value (s.readWords (s.getReg .x19) (lower+1))) (second s) := by
  refine Or.inr (Or.inr ⟨?_,?_⟩)
  · rw [second_pc s start input.pc (by omega),ite_eq_left greater]
  · rw [input.splits.1,input.splits.2]
    exact Digit32CompareMath.high_lt _ _ _ _ (by simp [readWords_length]) input.prefix_digits.2 input.prefix_digits.1 greater

/-- The actual two-branch digit comparison costs at most eight cycles per digit. -/
theorem complete (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+251<2^40) (placed : Placed whole start) (lower : Nat) (s : State)
    (input : Input whole regions start s lower) :
    ∃ t cycles,Cps whole regions s t cycles ∧ cycles≤8*(lower+1) ∧ t.mem=s.mem ∧
      (∀ r,r∉[.x2,.x3,.x5,.x6,.x7] → t.getReg r=s.getReg r) ∧
      Result start (value (s.readWords (s.getReg .x18) (lower+1))) (value (s.readWords (s.getReg .x19) (lower+1))) t := by
  induction lower generalizing s with
  | zero =>
    have access := input.head_access
    rcases lt_trichotomy (s.getMem (s.getReg .x5)).toNat (s.getMem (s.getReg .x6)).toNat with less|equal|greater
    · exact ⟨first s,3,first_cps whole start bounded placed regions s input.pc access.1 access.2,
        by omega,first_memory s,fun r h => first_register s r (by simp_all),less_result input less⟩
    · have same : s.getMem (s.getReg .x5)=s.getMem (s.getReg .x6) := BitVec.eq_of_toNat_eq equal
      refine ⟨equalState s,8,equal_cps whole start bounded placed regions s input.pc access.1 access.2 same,
        by omega,equal_memory s,fun r h => equal_register s r h,Or.inl ⟨?_,?_⟩⟩
      · rw [equal_pc s start input.pc same,show s.getReg .x7=1 from input.counter,ite_eq_left rfl]
      · exact (input.equal_relations same).1.mpr rfl
    · exact ⟨second s,4,second_cps whole start bounded placed regions s input.pc access.1 access.2 (by omega),
        by omega,second_memory s,fun r h => second_register s r (by simp_all),greater_result input greater⟩
  | succ lower ih =>
    have access := input.head_access
    rcases lt_trichotomy (s.getMem (s.getReg .x5)).toNat (s.getMem (s.getReg .x6)).toNat with less|equal|greater
    · exact ⟨first s,3,first_cps whole start bounded placed regions s input.pc access.1 access.2,
        by omega,first_memory s,fun r h => first_register s r (by simp_all),less_result input less⟩
    · have same : s.getMem (s.getReg .x5)=s.getMem (s.getReg .x6) := BitVec.eq_of_toNat_eq equal
      obtain ⟨t,cycles,run,bound,memory,frame,result⟩ := ih (equalState s) (input.tail same)
      refine ⟨t,8+cycles,(equal_cps whole start bounded placed regions s input.pc access.1 access.2 same).trans run,
        by omega,memory.trans (equal_memory s),?_,?_⟩
      · intro r apart;exact (frame r apart).trans (equal_register s r apart)
      · rw [equal_words s .x18 (by simp),equal_words s .x19 (by simp)] at result
        exact Result.lift (input.equal_relations same).1 (input.equal_relations same).2.1 (input.equal_relations same).2.2 result
    · exact ⟨second s,4,second_cps whole start bounded placed regions s input.pc access.1 access.2 (by omega),
        by omega,second_memory s,fun r h => second_register s r (by simp_all),greater_result input greater⟩

end HermiteSVP.Lll.Digit32FloorEntry.Compare
