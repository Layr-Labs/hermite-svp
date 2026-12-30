import Submission.Digit32SignedAddDispatchPaths

namespace HermiteSVP.Lll.Digit32SignedAdd.Dispatch
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbArithmetic LimbMemory SignedMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem after_comparison (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (s t : State) (m n : Nat) (sa sb : Bool)
    (snapshot : Snapshot s t m n sa sb) (same : m=n) (different : sa≠sb)
    (comparison : Compare.Result start (Digit32.value (s.readWords (s.getReg .x18) m))
      (Digit32.value (s.readWords (s.getReg .x19) n)) t) :
    ∃u cycles,Cps whole regions t u cycles ∧ cycles≤8 ∧ Result start s u m n sa sb := by
  have op : true=(sa != sb) := (bne_iff_ne.mpr different).symm
  rcases comparison with zero|digit
  · exact ⟨t,0,Cps.zero whole regions t,by omega,
      snapshot.memory,snapshot.registers,snapshot.saved,Or.inr ⟨zero.1,different,zero.2⟩⟩
  · have step := branch_cps .digitOrder whole regions start bounded placed t digit.1
    have next := snapshot.branch s t m n sa sb .digitOrder
    by_cases take : branchTaken .digitOrder t
    · have here : (branchState .digitOrder t).pc=pcAt start 75 := by
        rw [branch_pc .digitOrder t start digit.1,ite_eq_left take];rfl
      have larger : Digit32.value (s.readWords (s.getReg .x19) n)≤Digit32.value (s.readWords (s.getReg .x18) m) := by
        have notLess : ¬(t.getReg .x2).toNat<(t.getReg .x3).toNat := by change (t.getReg .x3).toNat≤(t.getReg .x2).toNat at take;omega
        have no := mt digit.2.2.mpr notLess
        omega
      exact ⟨_,1,step,by omega,next.noSwap start s _ m n sa sb true here (by omega) op (fun _ => larger)⟩
    · have here : (branchState .digitOrder t).pc=pcAt start 68 := by
        rw [branch_pc .digitOrder t start digit.1,ite_eq_right take];rfl
      have smaller : Digit32.value (s.readWords (s.getReg .x18) m)≤Digit32.value (s.readWords (s.getReg .x19) n) := by
        have less : (t.getReg .x2).toNat<(t.getReg .x3).toNat := by change ¬(t.getReg .x3).toNat≤(t.getReg .x2).toNat at take;omega
        exact Nat.le_of_lt (digit.2.2.mp less)
      exact ⟨_,8,step.trans (orderSwap_cps true whole regions start bounded placed _ here),by omega,
        next.withSwap start s _ m n sa sb true here (by omega) op (fun _ => smaller)⟩

theorem different_sign (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (subtract : Bool) (s t : State)
    (m n : Nat) (sa rawB sb : Bool) (source : Input whole regions start subtract s m n sa rawB)
    (snapshot : Snapshot s t m n sa sb) (pc : t.pc=pcAt start 50) (different : sa≠sb)
    (mb : m<2^64) (nb : n<2^64) :
    ∃u cycles,Cps whole regions t u cycles ∧ cycles≤6*max m n+14 ∧ Result start s u m n sa sb := by
  have op : true=(sa != sb) := (bne_iff_ne.mpr different).symm
  have fields := snapshot.lengths s t m n sa sb mb nb
  have first := branch_cps .firstLength whole regions start bounded placed t pc
  have next := snapshot.branch s t m n sa sb .firstLength
  have geometry := length_greater whole regions start subtract s m n sa rawB source
  by_cases less : m<n
  · have take : branchTaken .firstLength t := by change (t.getReg .x12).toNat<(t.getReg .x13).toNat;rw [fields.1,fields.2];exact less
    have here : (branchState .firstLength t).pc=pcAt start 68 := by
      rw [branch_pc .firstLength t start pc,ite_eq_left take];rfl
    exact ⟨_,8,first.trans (orderSwap_cps true whole regions start bounded placed _ here),by omega,
      next.withSwap start s _ m n sa sb true here (by omega) op (fun _ => Nat.le_of_lt (geometry.1 less))⟩
  · have skip : ¬branchTaken .firstLength t := by change ¬(t.getReg .x12).toNat<(t.getReg .x13).toNat;rw [fields.1,fields.2];exact less
    have here : (branchState .firstLength t).pc=pcAt start 51 := by
      rw [branch_pc .firstLength t start pc,ite_eq_right skip];rfl
    have second := branch_cps .secondLength whole regions start bounded placed _ here
    have after := next.branch s _ m n sa sb .secondLength
    have fields := next.lengths s _ m n sa sb mb nb
    by_cases greater : n<m
    · have take : branchTaken .secondLength (branchState .firstLength t) := by
        change ((branchState .firstLength t).getReg .x13).toNat<((branchState .firstLength t).getReg .x12).toNat
        rw [fields.1,fields.2];exact greater
      have endPC : (branchState .secondLength (branchState .firstLength t)).pc=pcAt start 75 := by
        rw [branch_pc .secondLength _ start here,ite_eq_left take];rfl
      exact ⟨_,2,first.trans second,by omega,
        after.noSwap start s _ m n sa sb true endPC (by omega) op (fun _ => Nat.le_of_lt (geometry.2 greater))⟩
    · have skip : ¬branchTaken .secondLength (branchState .firstLength t) := by
        change ¬((branchState .firstLength t).getReg .x13).toNat<((branchState .firstLength t).getReg .x12).toNat
        rw [fields.1,fields.2];exact greater
      have setupPC : (branchState .secondLength (branchState .firstLength t)).pc=pcAt start 52 := by
        rw [branch_pc .secondLength _ start here,ite_eq_right skip];rfl
      have same : m=n := by omega
      obtain ⟨compared,compCycles,comparisonRun,comparisonBound,compSnapshot,comparison⟩ :=
        compare_equal_length whole regions start bounded placed subtract s _ m n sa rawB sb source after setupPC same
      obtain ⟨u,finalCycles,finish,finishBound,result⟩ :=
        after_comparison whole regions start bounded placed s compared m n sa sb compSnapshot same different comparison
      refine ⟨u,(1+1)+compCycles+finalCycles,((first.trans second).trans comparisonRun).trans finish,?_,result⟩
      omega

/-- The fixed literal entry and dispatch reach a correct arithmetic or zero route. -/
theorem complete (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (subtract : Bool) (s : State)
    (m n : Nat) (sa sb : Bool) (source : Input whole regions start subtract s m n sa sb) :
    ∃t cycles,Cps whole regions s t cycles ∧ cycles≤6*max m n+61 ∧ Result start s t m n sa (sb != subtract) := by
  have snapshot := Snapshot.entry whole regions start subtract s m n sa sb source
  have pc := Entry.run_pc subtract s start source.pc
  have begin := Entry.run_cps whole regions start bounded placed subtract s m n sa sb source
  have signStep := branch_cps .sign whole regions start bounded placed (Entry.run subtract s) pc
  have next := snapshot.branch s _ m n sa (sb != subtract) .sign
  have mb : m<2^64 := by have := source.roomA;have := source.spaceA;omega
  have nb : n<2^64 := by have := source.roomB;have := source.spaceB;omega
  have initialBound := Entry.steps_bound subtract
  by_cases same : sa=(sb != subtract)
  · have skip : ¬branchTaken .sign (Entry.run subtract s) := by
      rw [snapshot.sign_taken s _ m n sa (sb != subtract)];exact not_not_intro same
    have here : (branchState .sign (Entry.run subtract s)).pc=pcAt start 10 := by
      rw [branch_pc .sign _ start pc,ite_eq_right skip];rfl
    obtain ⟨u,cycles,finish,bound,result⟩ := same_sign whole regions start bounded placed s _ m n sa (sb != subtract) next here same mb nb
    exact ⟨u,Entry.steps subtract+1+cycles,(begin.trans signStep).trans finish,by omega,result⟩
  · have take : branchTaken .sign (Entry.run subtract s) := (snapshot.sign_taken s _ m n sa (sb != subtract)).mpr same
    have here : (branchState .sign (Entry.run subtract s)).pc=pcAt start 50 := by
      rw [branch_pc .sign _ start pc,ite_eq_left take];rfl
    obtain ⟨u,cycles,finish,bound,result⟩ := different_sign whole regions start bounded placed subtract s _ m n sa sb (sb != subtract) source next here same mb nb
    exact ⟨u,Entry.steps subtract+1+cycles,(begin.trans signStep).trans finish,by omega,result⟩

end HermiteSVP.Lll.Digit32SignedAdd.Dispatch
