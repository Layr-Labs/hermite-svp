import RiscvCandidate.MainSwapLaterIteration

namespace HermiteSVP.RiscvCandidate.MainSwapLater

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
open MainSwapRows (MainExceptColumn)
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def PrefixStored (state : State) (n k stop : Nat)
    (previous next B den : Int) (a b : Nat → Int) : Prop :=
  ∀ i, i < n → k < i →
    StoresInt state (workSlot (64+8*i+(k-1)))
      (if i<stop then (previous*a i+B*b i)/den else b i) ∧
    StoresInt state (workSlot (64+8*i+k))
      (if i<stop then (next*b i-B*a i)/den else a i)

def temporaryIndices : List Nat := [256,257,258,259,275,276,277,280,281]
def Untouched (k stop slot : Nat) : Prop :=
  slot∉temporaryIndices ∧ ∀ i, k < i → i<stop → slot≠64+8*i+(k-1) ∧ slot≠64+8*i+k

theorem different_row (k i r : Nat) (positive : 0<k) (hk : k<8) (hi : i<8) (hr : r<8)
    (different : i≠r) :
    64+8*i+(k-1) ∉ rowWritten k r ∧ 64+8*i+k ∉ rowWritten k r := by
  constructor <;> simp [rowWritten] <;> omega

theorem untouched_row {k stop slot : Nat} (untouched : Untouched k (stop+1) slot)
    (later : k<stop) : slot∉rowWritten k stop := by
  have last := untouched.2 stop later (by omega)
  have tmp := untouched.1
  simp only [temporaryIndices,List.mem_cons,List.not_mem_nil,or_false,not_or] at tmp
  simp only [rowWritten,List.mem_cons,List.not_mem_nil,or_false,not_or]
  tauto

theorem run_prefix (state : State) (n k count : Nat) (previous next B den : Int) (a b : Nat → Int) (denBits : Nat) (denBitsCap : denBits ≤ gramDetBits k)
    (positiveIndex : 0<k) (hk : k<n) (hn : n≤8) (within : k+1+count≤n)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*(if k+1<n then 447 else 485)))
    (control : MainSwapRows.Control state n k (k+1)) (ptr : k+1<n → Pointers state k (k+1))
    (stable : StableStored state k previous next B den)
    (stored : PrefixStored state n k (k+1) previous next B den a b)
    (pB nB : Nat) (pBcap : pB ≤ gramDetBits (k - 1)) (nBcap : nB ≤ gramDetBits (k + 1)) (pairCap : pB + nB ≤ 2*denBits+1)
    (previousBound : previous.natAbs ≤ 2 ^ pB) (nextBound : next.natAbs ≤ 2 ^ nB)
    (BBound : B.natAbs ≤ 2 ^ (denBits-1)) (denBound : den.natAbs ≤ 2 ^ denBits) (positive : 0<den)
    (aBound : ∀ i, i < n → k < i → (a i).natAbs ≤ 2 ^ swapCoefficientBits k denBits pB nB k)
    (bBound : ∀ i, i < n → k < i → (b i).natAbs ≤ 2 ^ swapCoefficientBits k denBits pB nB (k- 1))
    (quotientBounds : ∀ i, i < n → k < i →
      ((previous*a i+B*b i)/den).natAbs ≤ 2^swapCoefficientBits k denBits pB nB (k-1) ∧
      ((next*b i-B*a i)/den).natAbs ≤ 2^swapCoefficientBits k denBits pB nB k)
    (divisible : ∀ i, i < n → k < i → den ∣ previous*a i+B*b i ∧ den ∣ next*b i-B*a i)
    (wideBounds : previous.natAbs < 2^192 → next.natAbs < 2^192 → den.natAbs < 2^128 → ∀ i, i < n → k < i →
      ((previous*a i+B*b i)/den).natAbs ≤ 2^179 ∧ ((next*b i-B*a i)/den).natAbs ≤ 2^179) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧ cycles + count ≤ swapLaterIterationBudget k denBits pB nB*count ∧
      finish.pc=BitVec.ofNat 64 (4096+4*(if k+1+count<n then 447 else 485)) ∧
      MainSwapRows.Control finish n k (k+1+count) ∧ (k+1+count<n → Pointers finish k (k+1+count)) ∧
      LaterExcept state finish ∧
      StableStored finish k previous next B den ∧
      PrefixStored finish n k (k+1+count) previous next B den a b ∧
      (∀ slot, slot<288 → Untouched k (k+1+count) slot → SlotMemoryEq state finish (workSlot slot)) := by
  induction count with
  | zero =>
    exact ⟨state,0,0,Runs.zero _ _,by omega,pc,control,ptr,LaterExcept.refl state,
      stable,stored,fun _ _ _ => SlotMemoryEq.refl _ _⟩
  | succ count ih =>
    have before : k+1+count<n := by omega
    have later : k<k+1+count := by omega
    obtain ⟨middle,steps,cycles,run,budget,middlePc,middleControl,middlePtr,main,middleStable,middleStored,memory⟩ :=
      ih (by omega)
    have current := middleStored (k+1+count) before later
    simp only [lt_self_iff_false,↓reduceIte] at current
    obtain ⟨finish,nextSteps,nextCycles,nextRun,nextBudget,nextPc,nextControl,nextPtr,nextMain,
        nextStable,bResult,aResult,nextMemory⟩ :=
      run_iteration middle n k (k+1+count) previous next B (a (k+1+count)) (b (k+1+count)) den
        denBits denBitsCap positiveIndex (by omega) (by omega) hn
        (by simpa only [if_pos before] using middlePc) middleControl (middlePtr before) middleStable current.2 current.1
        pB nB pBcap nBcap pairCap previousBound nextBound BBound (aBound _ before later) (bBound _ before later) denBound positive
        (quotientBounds _ before later).1 (quotientBounds _ before later).2
        (divisible _ before later).1 (divisible _ before later).2
        (fun h1 h2 h3 => wideBounds h1 h2 h3 _ before later)
    refine ⟨finish,steps+nextSteps,cycles+nextCycles,run.thenDo nextRun,by rw [Nat.mul_succ]; omega,?_,?_,
      fun _ => by simpa only [Nat.add_assoc] using nextPtr,
      main.trans nextMain,nextStable,?_,?_⟩
    · simpa only [Nat.add_assoc] using nextPc
    · simpa only [Nat.add_assoc] using nextControl
    · intro r hr rLater
      by_cases equal : r=k+1+count
      · subst r
        simp only [show k+1+count<k+1+(count+1) by omega,↓reduceIte]
        exact ⟨bResult,aResult⟩
      · have separate := different_row k r (k+1+count) positiveIndex (by omega) (by omega) (by omega) equal
        have old := middleStored r hr rLater
        have framedB := old.1.frame (nextMemory _ (by omega) separate.1)
        have framedA := old.2.frame (nextMemory _ (by omega) separate.2)
        have sameTest : r<k+1+(count+1) ↔ r<k+1+count := by omega
        simpa only [sameTest] using And.intro framedB framedA
    · intro slot inside untouched
      have prior : Untouched k (k+1+count) slot :=
        ⟨untouched.1,fun r lower upper => untouched.2 r lower (by omega)⟩
      have last : slot∉rowWritten k (k+1+count) :=
        untouched_row (by simpa only [Nat.add_assoc] using untouched) later
      exact (memory slot inside prior).trans (nextMemory slot inside last)

theorem run_loop (state : State) (n k j : Nat) (previous next B den : Int) (a b : Nat → Int) (denBits : Nat) (denBitsCap : denBits ≤ gramDetBits k)
    (positiveIndex : 0<k) (hk : k<n) (hn : n≤8)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*417))
    (control : MainSwapRows.Control state n k j)
    (stable : StableStored state k previous next B den)
    (stored : ∀ i, i < n → k < i →
      StoresInt state (workSlot (64+8*i+(k-1))) (b i) ∧
      StoresInt state (workSlot (64+8*i+k)) (a i))
    (pB nB : Nat) (pBcap : pB ≤ gramDetBits (k - 1)) (nBcap : nB ≤ gramDetBits (k + 1)) (pairCap : pB + nB ≤ 2*denBits+1)
    (previousBound : previous.natAbs ≤ 2 ^ pB) (nextBound : next.natAbs ≤ 2 ^ nB)
    (BBound : B.natAbs ≤ 2 ^ (denBits-1)) (denBound : den.natAbs ≤ 2 ^ denBits) (positive : 0<den)
    (aBound : ∀ i, i < n → k < i → (a i).natAbs ≤ 2 ^ swapCoefficientBits k denBits pB nB k)
    (bBound : ∀ i, i < n → k < i → (b i).natAbs ≤ 2 ^ swapCoefficientBits k denBits pB nB (k- 1))
    (quotientBounds : ∀ i, i < n → k < i →
      ((previous*a i+B*b i)/den).natAbs ≤ 2^swapCoefficientBits k denBits pB nB (k-1) ∧
      ((next*b i-B*a i)/den).natAbs ≤ 2^swapCoefficientBits k denBits pB nB k)
    (divisible : ∀ i, i < n → k < i → den ∣ previous*a i+B*b i ∧ den ∣ next*b i-B*a i)
    (wideBounds : previous.natAbs < 2^192 → next.natAbs < 2^192 → den.natAbs < 2^128 → ∀ i, i < n → k < i →
      ((previous*a i+B*b i)/den).natAbs ≤ 2^179 ∧ ((next*b i-B*a i)/den).natAbs ≤ 2^179) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧
      cycles≤2+(if k+1<n then 13 else 0)+swapLaterIterationBudget k denBits pB nB*(n-(k+1)) ∧
      finish.pc=BitVec.ofNat 64 (4096+4*485) ∧
      MainSwapRows.Control finish n k n ∧ LaterExcept state finish ∧
      StableStored finish k previous next B den ∧
      (∀ i, i < n → k < i →
        StoresInt finish (workSlot (64+8*i+(k-1))) ((previous*a i+B*b i)/den) ∧
        StoresInt finish (workSlot (64+8*i+k)) ((next*b i-B*a i)/den)) ∧
      (∀ slot, slot<288 → Untouched k n slot → SlotMemoryEq state finish (workSlot slot)) := by
  have beginRun := run_entry state pc
  have fields := entryEnd_fields state n k j pc control (by omega) hn
  have initialStored : PrefixStored (entryEnd state) n k (k+1) previous next B den a b := by
    intro r hr later
    simp only [show ¬r<k+1 by omega,↓reduceIte]
    exact ⟨(stored r hr later).1.frame (fun _ _ => fields.2.2.2 _),
      (stored r hr later).2.frame (fun _ _ => fields.2.2.2 _)⟩
  -- When a later row exists, the jump at 419 enters the pointer setup at 434, which falls into 447.
  obtain ⟨entered,jSteps,jCycles,jRun,jBound,jCost,jPc,jControl,jPtr,jMain,jMem⟩ : ∃ entered jSteps jCycles,
      Runs Program.image (entryEnd state) entered jSteps jCycles ∧ jSteps = jCycles ∧
      jCycles ≤ (if k+1<n then 14 else 0) ∧
      entered.pc=BitVec.ofNat 64 (4096+4*(if k+1<n then 447 else 485)) ∧
      MainSwapRows.Control entered n k (k+1) ∧ (k+1<n → Pointers entered k (k+1)) ∧
      LaterExcept (entryEnd state) entered ∧
      (∀ address,entered.getMem address=(entryEnd state).getMem address) := by
    by_cases more : k+1<n
    · have epc : (entryEnd state).pc=BitVec.ofNat 64 (4096+4*419) := by simpa [more] using fields.1
      have jf := jumpEnd_fields (entryEnd state) epc
      have jc : MainSwapRows.Control (jumpEnd (entryEnd state)) n k (k+1) :=
        fields.2.1.after_column (fun reg _ _ => jf.2.1 reg) ((jf.2.1 .x21).trans fields.2.1.column)
      have sf := setupEnd_fields (jumpEnd (entryEnd state)) n k (k+1) jf.1 jc positiveIndex
      have sMain : LaterExcept (entryEnd state) (setupEnd (jumpEnd (entryEnd state))) := by
        intro reg kept
        rw [sf.2.2.2 reg (by rintro rfl; simp [LaterKept,MainRegister] at kept) kept.2.2.1 kept.2.2.2.1
          kept.2.2.2.2.1 kept.2.2.2.2.2.1 kept.2.2.2.2.2.2, jf.2.1]
      refine ⟨setupEnd (jumpEnd (entryEnd state)),1+13,1+13,
        (run_jump _ epc).thenDo (run_setupBlock _ jf.1),rfl,by simp [more],
        by simpa [more] using sf.1,Control.after_later jc ?_ ?_,fun _ => sf.2.1,sMain,?_⟩
      · intro reg kept
        rw [sf.2.2.2 reg (by rintro rfl; simp [LaterKept,MainRegister] at kept) kept.2.2.1 kept.2.2.2.1
          kept.2.2.2.2.1 kept.2.2.2.2.2.1 kept.2.2.2.2.2.2]
      · rw [sf.2.2.2 .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), jf.2.1]
        exact fields.2.1.column
      · intro address; rw [sf.2.2.1, jf.2.2]
    · exact ⟨entryEnd state,0,0,Runs.zero _ _,by simp,by simp [more],by simpa [more] using fields.1,
        fields.2.1,fun h => absurd h more,LaterExcept.refl _,fun _ => rfl⟩
  have jStored : PrefixStored entered n k (k+1) previous next B den a b := by
    intro r hr later
    exact ⟨(initialStored r hr later).1.frame (fun _ _ => jMem _),
      (initialStored r hr later).2.frame (fun _ _ => jMem _)⟩
  obtain ⟨finish,steps,cycles,run,budget,finishPc,finishControl,_,main,finishStable,finishStored,memory⟩ :=
    run_prefix entered n k (n-(k+1)) previous next B den a b denBits denBitsCap positiveIndex hk hn
      (by omega) jPc jControl jPtr ((stable.frame fields.2.2.2).frame jMem) jStored
      pB nB pBcap nBcap pairCap previousBound nextBound BBound denBound positive aBound bBound quotientBounds divisible
      wideBounds
  have total : k+1+(n-(k+1))=n := by omega
  rw [total] at finishPc finishControl finishStored memory
  refine ⟨finish,2+jSteps+steps,2+jCycles+cycles,(beginRun.thenDo jRun).thenDo run,by
      by_cases more : k+1<n
      · simp only [more,if_true] at jCost ⊢
        have : 1 ≤ n-(k+1) := by omega
        have := Nat.mul_le_mul_left (swapLaterIterationBudget k denBits pB nB) this
        omega
      · simp only [more,if_false] at jCost ⊢
        omega,?_,finishControl,
    ((LaterExcept.of_column fields.2.2.1).trans jMain).trans main,finishStable,?_,?_⟩
  · simpa only [lt_self_iff_false,↓reduceIte] using finishPc
  · intro r hr later
    simpa only [if_pos hr] using finishStored r hr later
  · intro slot inside untouched
    exact (show SlotMemoryEq state entered (workSlot slot) from
      fun _ _ => (jMem _).trans (fields.2.2.2 _)).trans (memory slot inside untouched)

end HermiteSVP.RiscvCandidate.MainSwapLater
