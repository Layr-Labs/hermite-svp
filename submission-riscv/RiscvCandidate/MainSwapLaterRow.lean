import RiscvCandidate.MainSwapLaterPrevious
import RiscvCandidate.MainSwapLaterCurrent

namespace HermiteSVP.RiscvCandidate.MainSwapLater

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def rowWritten (k i : Nat) : List Nat :=
  [256,257,258,277,280,256,257,258,64+8*i+k,280,64+8*i+(k-1)]

/-- The no-op at the head of each later-row iteration (word 419). -/
def nopEnd (state : State) : State := execInstrBr state (.ADDI .x0 .x0 0)

theorem run_nop (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*419)) :
    Runs Program.image state (nopEnd state) 1 1 := by
  apply ProgramNormalize.run_path [.ADDI .x0 .x0 0] [419] state rfl
  · intro i; fin_cases i; rfl
  · intro i; fin_cases i; simpa using pc
  · intro i; fin_cases i; decide
  · intro i; fin_cases i; rfl
  · intro i; fin_cases i; rfl

theorem nopEnd_fields (state : State) :
    (nopEnd state).pc=state.pc+4 ∧ (∀ reg,(nopEnd state).getReg reg=state.getReg reg) ∧
    (∀ address,(nopEnd state).getMem address=state.getMem address) := by
  refine ⟨rfl,?_,fun _ => rfl⟩
  intro reg
  simp [nopEnd,execInstrBr,MachineState.setReg,MachineState.setPC,MachineState.getReg]

/-- One complete later-row formula update, using the saved old pivot and
coefficient. Both divisions are the checked signed integer division routine. -/
theorem run_row (state : State) (n k i : Nat) (previous next B a b den : Int) (denBits : Nat) (denBitsCap : denBits ≤ gramDetBits k)
    (positiveIndex : 0<k) (hk : k<8) (hi : i<8)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*419))
    (control : MainSwapRows.Control state n k i)
    (previousStored : StoresInt state (workSlot (192+(k-1))) previous)
    (nextStored : StoresInt state (workSlot (192+(k+1))) next)
    (BStored : StoresInt state (workSlot 274) B)
    (aStored : StoresInt state (workSlot (64+8*i+k)) a)
    (bStored : StoresInt state (workSlot (64+8*i+(k-1))) b)
    (denStored : StoresInt state (workSlot 273) den)
    (prepared : ExactDiv.Prepared state 273 den)
    (oneStored : StoresInt state (workSlot 282) 1)
    (pB nB : Nat) (pBcap : pB ≤ gramDetBits (k - 1)) (nBcap : nB ≤ gramDetBits (k + 1)) (pairCap : pB + nB ≤ 2*denBits+1)
    (previousBound : previous.natAbs ≤ 2 ^ pB) (nextBound : next.natAbs ≤ 2 ^ nB)
    (BBound : B.natAbs ≤ 2 ^ (denBits-1)) (aBound : a.natAbs ≤ 2 ^ swapCoefficientBits k denBits pB nB k) (bBound : b.natAbs ≤ 2 ^ swapCoefficientBits k denBits pB nB (k- 1))
    (denBound : den.natAbs ≤ 2 ^ denBits) (positive : 0<den)
    (previousQuotientBound : ((previous*a+B*b)/den).natAbs ≤ 2^swapCoefficientBits k denBits pB nB (k-1))
    (currentQuotientBound : ((next*b-B*a)/den).natAbs ≤ 2^swapCoefficientBits k denBits pB nB k)
    (previousDivisible : den ∣ previous*a+B*b) (currentDivisible : den ∣ next*b-B*a) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧ cycles ≤ swapLaterPreviousBudget k denBits pB nB + swapLaterCurrentBudget k denBits pB nB + swapLaterCopyBudget k denBits pB nB ∧
      finish.pc=BitVec.ofNat 64 (4096+4*483) ∧ MainSwapRows.Control finish n k i ∧
      StoresInt finish (workSlot (64+8*i+(k-1))) ((previous*a+B*b)/den) ∧
      StoresInt finish (workSlot (64+8*i+k)) ((next*b-B*a)/den) ∧
      WorkEffect state finish (rowWritten k i) := by
  have run0 := run_nop state pc
  have f0 := nopEnd_fields state
  let s0 := nopEnd state
  have pc0 : s0.pc=BitVec.ofNat 64 (4096+4*420) := by rw [f0.1,pc]; decide
  have main0 : MainPreserved state s0 := fun reg _ => f0.2.1 reg
  have control0 := control.after main0
  have keep0 : ∀ slot, SlotMemoryEq state s0 (workSlot slot) := fun _ _ _ => f0.2.2 _
  obtain ⟨s3,t3,c3,run3,budget3,pc3,control3,previous3,effect3⟩ :=
    run_previous s0 n k i previous a B b den denBits denBitsCap hk hi pc0 control0
      (previousStored.frame (keep0 _)) (aStored.frame (keep0 _)) (BStored.frame (keep0 _))
      (bStored.frame (keep0 _)) (denStored.frame (keep0 _)) (prepared.frame (keep0 _) (keep0 _))
      (oneStored.frame (keep0 _))
      pB nB pBcap nBcap previousBound aBound BBound bBound denBound positive previousQuotientBound previousDivisible
  have next3 : StoresInt s3 (workSlot (192+(k+1))) next :=
    effect3.frame _ (by omega) (by simp; omega) (nextStored.frame (keep0 _))
  have b3 : StoresInt s3 (workSlot (64+8*i+(k-1))) b :=
    effect3.frame _ (by omega) (by simp; omega) (bStored.frame (keep0 _))
  have a3 : StoresInt s3 (workSlot (64+8*i+k)) a :=
    effect3.frame _ (by omega) (by simp; omega) (aStored.frame (keep0 _))
  have B3 : StoresInt s3 (workSlot 274) B :=
    effect3.frame _ (by decide) (by simp) (BStored.frame (keep0 _))
  have den3 : StoresInt s3 (workSlot 273) den :=
    effect3.frame _ (by decide) (by simp) (denStored.frame (keep0 _))
  have one3 : StoresInt s3 (workSlot 282) 1 :=
    effect3.frame _ (by decide) (by simp) (oneStored.frame (keep0 _))
  obtain ⟨s4,t4,c4,run4,budget4,pc4,control4,current4,effect4⟩ :=
    run_current s3 n k i next b B a den denBits denBitsCap hk hi pc3 control3 next3 b3 B3 a3 den3
      (((prepared.frame (keep0 _) (keep0 _))).frame (effect3.memory 273 (by decide) (by simp))
        (effect3.memory 281 (by decide) (by simp))) one3
      pB nB pBcap nBcap nextBound bBound BBound aBound denBound positive currentQuotientBound currentDivisible
  have previous4 : StoresInt s4 (workSlot 277) ((previous*a+B*b)/den) :=
    effect4.frame _ (by decide) (by simp; omega) previous3
  obtain ⟨s5,t5,run5,budget5,result5⟩ :=
    run_copyCall .storePrevious s4 n k i ((previous*a+B*b)/den) (swapCoefficientBits k denBits pB nB (k-1)) (by simp [IsCopy])
      hk hi pc4 control4 previous4 previousQuotientBound
  have current5 : StoresInt s5 (workSlot (64+8*i+k)) ((next*b-B*a)/den) :=
    result5.effect.frame _ (by omega) (by simp [destination]; omega) current4
  have effect0 : WorkEffect state s0 [] := by
    apply WorkEffect.of_memory
    · intro reg _; exact f0.2.1 reg
    · intro address; exact f0.2.2 address
  have effect := (((effect0.trans effect3).trans effect4).trans result5.effect)
  refine ⟨s5,1+t3+t4+t5,1+c3+c4+t5,
    (((run0.thenDo run3).thenDo run4).thenDo run5),
    by unfold swapLaterCopyBudget; omega,result5.pc,control.after effect.main,result5.stored,current5,?_⟩
  simpa [rowWritten,destination,List.append_assoc] using effect

end HermiteSVP.RiscvCandidate.MainSwapLater
