import RiscvCandidate.MainSwapLaterControl
import RiscvCandidate.MainSwapLaterRowFz

namespace HermiteSVP.RiscvCandidate.MainSwapLater

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
open MainSwapRows (MainExceptColumn)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

structure StableStored (state : State) (k : Nat) (previous next B den : Int) : Prop where
  previous : StoresInt state (workSlot (192+(k-1))) previous
  next : StoresInt state (workSlot (192+(k+1))) next
  coefficient : StoresInt state (workSlot 274) B
  denominator : StoresInt state (workSlot 273) den
  one : StoresInt state (workSlot 282) 1
  prepared : ExactDiv.Prepared state 273 den

theorem StableStored.after_row {start finish : State} {k i : Nat} {previous next B den : Int}
    (stable : StableStored start k previous next B den) (hk : k<8) (hi : i<8)
    (memory : ∀ slot,slot<288 → slot∉rowWritten k i → SlotMemoryEq start finish (workSlot slot)) :
    StableStored finish k previous next B den := by
  constructor
  · exact stable.previous.frame (memory _ (by omega) (by simp [rowWritten]; omega))
  · exact stable.next.frame (memory _ (by omega) (by simp [rowWritten]; omega))
  · exact stable.coefficient.frame (memory _ (by decide) (by simp [rowWritten]; omega))
  · exact stable.denominator.frame (memory _ (by decide) (by simp [rowWritten]; omega))
  · exact stable.one.frame (memory _ (by decide) (by simp [rowWritten]; omega))
  · exact stable.prepared.frame (memory _ (by decide) (by simp [rowWritten]; omega))
      (memory _ (by decide) (by simp [rowWritten]; omega))

theorem StableStored.frame {start finish : State} {k : Nat} {previous next B den : Int}
    (stable : StableStored start k previous next B den)
    (memory : ∀ address,finish.getMem address=start.getMem address) :
    StableStored finish k previous next B den :=
  ⟨stable.previous.frame (fun _ _ => memory _),stable.next.frame (fun _ _ => memory _),
   stable.coefficient.frame (fun _ _ => memory _),stable.denominator.frame (fun _ _ => memory _),
   stable.one.frame (fun _ _ => memory _),
   stable.prepared.frame (fun _ _ => memory _) (fun _ _ => memory _)⟩

theorem run_iteration (state : State) (n k i : Nat) (previous next B a b den : Int) (denBits : Nat) (denBitsCap : denBits ≤ gramDetBits k)
    (positiveIndex : 0<k) (hk : k<8) (hi : i<8) (hn : n≤8)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*447))
    (control : MainSwapRows.Control state n k i) (ptr : Pointers state k i)
    (stable : StableStored state k previous next B den)
    (aStored : StoresInt state (workSlot (64+8*i+k)) a)
    (bStored : StoresInt state (workSlot (64+8*i+(k-1))) b)
    (pB nB : Nat) (pBcap : pB ≤ gramDetBits (k - 1)) (nBcap : nB ≤ gramDetBits (k + 1)) (pairCap : pB + nB ≤ 2*denBits+1)
    (previousBound : previous.natAbs ≤ 2 ^ pB) (nextBound : next.natAbs ≤ 2 ^ nB)
    (BBound : B.natAbs ≤ 2 ^ (denBits-1)) (aBound : a.natAbs ≤ 2 ^ swapCoefficientBits k denBits pB nB k) (bBound : b.natAbs ≤ 2 ^ swapCoefficientBits k denBits pB nB (k- 1))
    (denBound : den.natAbs ≤ 2 ^ denBits) (positive : 0<den)
    (previousQuotientBound : ((previous*a+B*b)/den).natAbs ≤ 2^swapCoefficientBits k denBits pB nB (k-1))
    (currentQuotientBound : ((next*b-B*a)/den).natAbs ≤ 2^swapCoefficientBits k denBits pB nB k)
    (previousDivisible : den ∣ previous*a+B*b) (currentDivisible : den ∣ next*b-B*a)
    (wideBound : previous.natAbs < 2^192 → next.natAbs < 2^192 → den.natAbs < 2^128 →
      ((previous*a+B*b)/den).natAbs ≤ 2^179 ∧ ((next*b-B*a)/den).natAbs ≤ 2^179) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧ cycles + 1 ≤ swapLaterIterationBudget k denBits pB nB ∧
      finish.pc=BitVec.ofNat 64 (4096+4*(if i+1<n then 447 else 485)) ∧
      MainSwapRows.Control finish n k (i+1) ∧ Pointers finish k (i+1) ∧ LaterExcept state finish ∧
      StableStored finish k previous next B den ∧
      StoresInt finish (workSlot (64+8*i+(k-1))) ((previous*a+B*b)/den) ∧
      StoresInt finish (workSlot (64+8*i+k)) ((next*b-B*a)/den) ∧
      (∀ slot,slot<288 → slot∉rowWritten k i → SlotMemoryEq state finish (workSlot slot)) := by
  obtain ⟨middle,steps,cycles,run,budget,middlePc,middleControl,middlePtr,bResult,aResult,effect⟩ :=
    run_row state n k i previous next B a b den denBits denBitsCap positiveIndex hk hi pc control ptr
      stable.previous stable.next stable.coefficient aStored bStored stable.denominator stable.prepared stable.one
      pB nB pBcap nBcap pairCap previousBound nextBound BBound aBound bBound denBound positive previousQuotientBound currentQuotientBound
      previousDivisible currentDivisible wideBound
  have fields := tailEnd_fields middle n i middlePc middleControl.column middleControl.dimension hi hn
  have main : LaterExcept middle (tailEnd middle) := fun reg kept =>
    fields.2.2.2.1 reg kept.2.1 kept.2.2.2.2.1 kept.2.2.2.2.2.1
  have memory : ∀ slot,slot<288 → slot∉rowWritten k i →
      SlotMemoryEq state (tailEnd middle) (workSlot slot) := by
    intro slot inside outside
    exact (effect.memory slot inside outside).trans (fun _ _ => fields.2.2.1 _)
  refine ⟨tailEnd middle,steps+4,cycles+4,run.thenDo (run_tail middle middlePc),
    by omega,fields.1,Control.after_later middleControl main fields.2.1,
    tail_pointers middle n k i middlePc middleControl.column middleControl.dimension hi hn middlePtr,
    (LaterExcept.of_main effect.main).trans main,
    stable.after_row hk hi memory,?_,?_,memory⟩
  · exact bResult.frame (fun _ _ => fields.2.2.1 _)
  · exact aResult.frame (fun _ _ => fields.2.2.1 _)

end HermiteSVP.RiscvCandidate.MainSwapLater
