import Submission.Digit32CompareControl
import Submission.Digit32MemoryLists

namespace HermiteSVP.Lll.Digit32SignedAdd.Compare
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 LimbMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def Access (whole : Image) (regions : Option MemoryRegions) (base : Word) (count : Nat) : Prop :=
  ∀i<count,MemoryCopy.allows regions whole (base+BitVec.ofNat 64 (8*i)) false=true ∧
    accessValid (base+BitVec.ofNat 64 (8*i)) 8=true

structure Input (whole : Image) (regions : Option MemoryRegions) (start : Nat) (s : State) (lower : Nat) : Prop where
  pc : s.pc=pcAt start 56
  basePositive : 8≤(s.getReg .x18).toNat
  nowrapA : (s.getReg .x18).toNat+8*(lower+1)≤2^64
  nowrapB : (s.getReg .x19).toNat+8*(lower+1)≤2^64
  pointerA : s.getReg .x5=s.getReg .x18+BitVec.ofNat 64 (8*lower)
  pointerB : s.getReg .x6=s.getReg .x19+BitVec.ofNat 64 (8*lower)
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
    MemoryCopy.allows regions whole (s.getReg .x5) false=true ∧
    MemoryCopy.allows regions whole (s.getReg .x6) false=true ∧
    accessValid (s.getReg .x5) 8=true ∧ accessValid (s.getReg .x6) 8=true := by
  have a := input.accessA lower (Nat.lt_succ_self lower)
  have b := input.accessB lower (Nat.lt_succ_self lower)
  rw [← input.pointerA] at a
  rw [← input.pointerB] at b
  exact ⟨a.1,b.1,a.2,b.2⟩

theorem Input.equal_relations {whole : Image} {regions : Option MemoryRegions} {start lower : Nat} {s : State}
    (input : Input whole regions start s lower) (equal : s.getMem (s.getReg .x5)=s.getMem (s.getReg .x6)) :
    (value (s.readWords (s.getReg .x18) (lower+1))=value (s.readWords (s.getReg .x19) (lower+1)) ↔
      value (s.readWords (s.getReg .x18) lower)=value (s.readWords (s.getReg .x19) lower)) ∧
    (value (s.readWords (s.getReg .x18) (lower+1))<value (s.readWords (s.getReg .x19) (lower+1)) ↔
      value (s.readWords (s.getReg .x18) lower)<value (s.readWords (s.getReg .x19) lower)) := by
  rw [input.splits.1,input.splits.2]
  exact ⟨Digit32CompareMath.high_eq_eq _ _ _ _ (by simp [readWords_length]) equal,
    Digit32CompareMath.high_eq_lt _ _ _ _ (by simp [readWords_length]) equal⟩

theorem previous_at (base : Word) (n : Nat) :
    (base+BitVec.ofNat 64 (8*(n+1)))-8=base+BitVec.ofNat 64 (8*n) := by
  have eq : 8*(n+1)=8*n+8 := by omega
  rw [eq,BitVec.ofNat_add]
  bv_omega

theorem offset_toNat (base : Word) (n : Nat) (fit : base.toNat+8*n<2^64) :
    (base+BitVec.ofNat 64 (8*n)).toNat=base.toNat+8*n := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 8*n<2^64),Nat.mod_eq_of_lt fit]

theorem equal_words (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x5,.x6]) (count : Nat) :
    (equalState s).readWords ((equalState s).getReg r) count=s.readWords (s.getReg r) count := by
  rw [equal_register s r apart]
  exact readWords_of_mem_eq _ _ (equal_memory s) _ _

theorem Input.zero_pc {whole : Image} {regions : Option MemoryRegions} {start : Nat} {s : State}
    (input : Input whole regions start s 0) (equal : s.getMem (s.getReg .x5)=s.getMem (s.getReg .x6)) :
    (equalState s).pc=pcAt start 62 := by
  have ptr : s.getReg .x5=s.getReg .x18 := by
    simpa only [Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] using input.pointerA
  have lower : (s.getReg .x18-8).toNat<(s.getReg .x18).toNat := by
    have h := input.basePositive
    bv_omega
  rw [equal_pc s start input.pc equal,ptr,ite_eq_left lower]

theorem Input.tail {whole : Image} {regions : Option MemoryRegions} {start lower : Nat} {s : State}
    (input : Input whole regions start s (lower+1)) (equal : s.getMem (s.getReg .x5)=s.getMem (s.getReg .x6)) :
    Input whole regions start (equalState s) lower := by
  have baseA := equal_register s .x18 (by simp)
  have baseB := equal_register s .x19 (by simp)
  have addrA : (equalState s).getReg .x5=s.getReg .x18+BitVec.ofNat 64 (8*lower) :=
    (equal_pointers s).1.trans ((congrArg (fun p : Word => p-8) input.pointerA).trans (previous_at _ lower))
  have addrB : (equalState s).getReg .x6=s.getReg .x19+BitVec.ofNat 64 (8*lower) :=
    (equal_pointers s).2.trans ((congrArg (fun p : Word => p-8) input.pointerB).trans (previous_at _ lower))
  have greater : ¬(s.getReg .x5-8).toNat<(s.getReg .x18).toNat := by
    rw [input.pointerA,previous_at,offset_toNat _ lower (by have h := input.nowrapA;omega)]
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [equal_pc s start input.pc equal,ite_eq_right greater]
  · rw [baseA];exact input.basePositive
  · rw [baseA];have h := input.nowrapA;omega
  · rw [baseB];have h := input.nowrapB;omega
  · exact addrA.trans (congrArg (fun p : Word => p+BitVec.ofNat 64 (8*lower)) baseA.symm)
  · exact addrB.trans (congrArg (fun p : Word => p+BitVec.ofNat 64 (8*lower)) baseB.symm)
  · rw [baseA];intro i hi;exact input.accessA i (by omega)
  · rw [baseB];intro i hi;exact input.accessB i (by omega)
  · rw [equal_words s .x18 (by simp)];exact input.prefix_digits.1
  · rw [equal_words s .x19 (by simp)];exact input.prefix_digits.2

def Result (start a b : Nat) (t : State) : Prop :=
  (t.pc=pcAt start 62 ∧ a=b) ∨
  (t.pc=pcAt start 67 ∧ t.getReg .x2≠t.getReg .x3 ∧ ((t.getReg .x2).toNat<(t.getReg .x3).toNat ↔ a<b))

theorem Result.lift {start a b aa bb : Nat} {t : State}
    (eq : a=b ↔ aa=bb) (lt : a<b ↔ aa<bb) (result : Result start aa bb t) : Result start a b t := by
  rcases result with ⟨pc,equal⟩ | ⟨pc,ne,less⟩
  · exact Or.inl ⟨pc,eq.mpr equal⟩
  · exact Or.inr ⟨pc,ne,less.trans lt.symm⟩

theorem different_result {whole : Image} {regions : Option MemoryRegions} {start lower : Nat} {s : State}
    (input : Input whole regions start s lower) (different : s.getMem (s.getReg .x5)≠s.getMem (s.getReg .x6)) :
    Result start (value (s.readWords (s.getReg .x18) (lower+1))) (value (s.readWords (s.getReg .x19) (lower+1))) (tested s) := by
  refine Or.inr ⟨tested_different_pc s start input.pc different,?_,?_⟩
  · intro eq
    exact different ((tested_digits s).1.symm.trans (eq.trans (tested_digits s).2))
  · rw [(tested_digits s).1,(tested_digits s).2,input.splits.1,input.splits.2]
    have relation := Digit32CompareMath.high_lt_iff _ _ (s.getMem (s.getReg .x5)) (s.getMem (s.getReg .x6)) (by simp [readWords_length]) input.prefix_digits.1 input.prefix_digits.2
    exact (relation.trans (or_iff_left (by rintro ⟨eq,_⟩;exact different eq))).symm

/-- The actual high-to-low scan returns a correct magnitude comparison in at most six cycles per digit. -/
theorem complete (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (lower : Nat) (s : State)
    (input : Input whole regions start s lower) :
    ∃t cycles,Cps whole regions s t cycles ∧ cycles≤6*(lower+1) ∧ t.mem=s.mem ∧
      (∀r,r∉[.x2,.x3,.x5,.x6] → t.getReg r=s.getReg r) ∧
      Result start (value (s.readWords (s.getReg .x18) (lower+1))) (value (s.readWords (s.getReg .x19) (lower+1))) t := by
  induction lower generalizing s with
  | zero =>
    have access := input.head_access
    by_cases equal : s.getMem (s.getReg .x5)=s.getMem (s.getReg .x6)
    · refine ⟨equalState s,6,equal_cps whole start bounded placed regions s input.pc access.1 access.2.1 access.2.2.1 access.2.2.2 equal,
        by omega,equal_memory s,fun r h => equal_register s r h,Or.inl ⟨input.zero_pc equal,?_⟩⟩
      exact (input.equal_relations equal).1.mpr rfl
    · refine ⟨tested s,3,tested_cps whole start bounded placed regions s input.pc access.1 access.2.1 access.2.2.1 access.2.2.2,
        by omega,tested_memory s,?_,different_result input equal⟩
      intro r apart;exact tested_register s r (by simp_all)
  | succ lower ih =>
    have access := input.head_access
    by_cases equal : s.getMem (s.getReg .x5)=s.getMem (s.getReg .x6)
    · obtain ⟨t,cycles,run,bound,memory,frame,result⟩ := ih (equalState s) (input.tail equal)
      have step := equal_cps whole start bounded placed regions s input.pc access.1 access.2.1 access.2.2.1 access.2.2.2 equal
      refine ⟨t,6+cycles,step.trans run,by omega,memory.trans (equal_memory s),?_,?_⟩
      · intro r apart;exact (frame r apart).trans (equal_register s r apart)
      · rw [equal_words s .x18 (by simp),equal_words s .x19 (by simp)] at result
        exact Result.lift (input.equal_relations equal).1 (input.equal_relations equal).2 result
    · refine ⟨tested s,3,tested_cps whole start bounded placed regions s input.pc access.1 access.2.1 access.2.2.1 access.2.2.2,
        by omega,tested_memory s,?_,different_result input equal⟩
      intro r apart;exact tested_register s r (by simp_all)

end HermiteSVP.Lll.Digit32SignedAdd.Compare
