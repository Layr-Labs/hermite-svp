import RiscvCandidate.MainSwapRowsControl

namespace HermiteSVP.RiscvCandidate.MainSwapRows

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def PrefixStored (state : State) (region : Section) (k total count : Nat)
    (top bottom : Nat → Int) : Prop :=
  ∀ j, j<total →
    StoresInt state (workSlot (rowSlot region k j)) (if j<count then bottom j else top j) ∧
    StoresInt state (workSlot (rowSlot region (k-1) j)) (if j<count then top j else bottom j)

def Untouched (region : Section) (k count slot : Nat) : Prop :=
  slot≠265 ∧ ∀ j, j<count → slot≠rowSlot region k j ∧ slot≠rowSlot region (k-1) j

theorem different_column (region : Section) (k j c : Nat) (positive : 0<k)
    (bound : k<8) (hj : j<8) (hc : c<8) (different : j≠c) :
    rowSlot region k j ∉ [265,rowSlot region k c,rowSlot region (k-1) c] ∧
    rowSlot region (k-1) j ∉ [265,rowSlot region k c,rowSlot region (k-1) c] := by
  have topBound := rowSlot_bound region k j bound hj
  have bottomBound := rowSlot_bound region (k-1) j (by omega) hj
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
  constructor <;> refine ⟨by omega,?_,?_⟩
  all_goals rw [rowSlot_injective region _ j _ c hj hc]; omega

/-- The actual finite prefix of either row exchange loop. The count controls
both the executed iterations and exactly which stored coordinates have exchanged. -/
theorem run_prefix (region : Section) (state : State) (n k count : Nat)
    (top bottom : Nat → Int) (positive : 0<k) (bound : k<8)
    (nonempty : 0<limit region n k) (limitBound : limit region n k≤8)
    (within : count≤limit region n k)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*startIndex region))
    (control : Control state n k 0)
    (stored : PrefixStored state region k (limit region n k) 0 top bottom)
    (small : ∀ j, j<limit region n k →
      (top j).natAbs ≤ 2^cellBits region ∧ (bottom j).natAbs ≤ 2^cellBits region) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ iterationBudget region*count ∧
      finish.pc = BitVec.ofNat 64 (4096+4*
        (if count<limit region n k then startIndex region else endIndex region)) ∧
      Control finish n k count ∧ MainExceptColumn state finish ∧
      PrefixStored finish region k (limit region n k) count top bottom ∧
      (∀ slot, slot<288 → Untouched region k count slot →
        SlotMemoryEq state finish (workSlot slot)) := by
  induction count with
  | zero =>
    refine ⟨state,0,Runs.zero _ _,by omega,?_,control,MainExceptColumn.refl state,stored,?_⟩
    · simpa only [if_pos nonempty] using pc
    · intro slot inside untouched; exact SlotMemoryEq.refl _ _
  | succ count ih =>
    have before : count<limit region n k := by omega
    obtain ⟨middle,steps,run,budget,middlePc,middleControl,main,middleStored,memory⟩ := ih (by omega)
    have current := middleStored count before
    simp only [lt_self_iff_false,↓reduceIte] at current
    obtain ⟨finish,nextSteps,nextRun,nextBudget,nextPc,nextControl,nextMain,topResult,bottomResult,nextMemory⟩ :=
      run_iteration region middle n k count (top count) (bottom count) positive bound
        (by omega) limitBound (by simpa only [if_pos before] using middlePc)
        middleControl current.1 current.2 (small count before).1 (small count before).2
    refine ⟨finish,steps+nextSteps,run.thenDo nextRun,by rw [Nat.mul_succ]; omega,nextPc,nextControl,
      main.trans nextMain,?_,?_⟩
    · intro j hj
      by_cases equal : j=count
      · subst j
        simp only [Nat.lt_succ_self,↓reduceIte]
        exact ⟨topResult,bottomResult⟩
      · have old := middleStored j hj
        have separate := different_column region k j count positive bound (by omega) (by omega) equal
        have topBound := rowSlot_bound region k j bound (by omega)
        have bottomBound := rowSlot_bound region (k-1) j (by omega) (by omega)
        have topFramed := old.1.frame (nextMemory _ (by omega) separate.1)
        have bottomFramed := old.2.frame (nextMemory _ (by omega) separate.2)
        have sameTest : j<count+1 ↔ j<count := by omega
        simpa only [sameTest] using And.intro topFramed bottomFramed
    · intro slot inside untouched
      have prior : Untouched region k count slot :=
        ⟨untouched.1,fun j hj => untouched.2 j (by omega)⟩
      have last := untouched.2 count (by omega)
      exact (memory slot inside prior).trans (nextMemory slot inside (by
        simpa only [List.mem_cons,List.not_mem_nil,or_false,not_or] using
          And.intro untouched.1 last))

theorem run_loop (region : Section) (state : State) (n k : Nat) (top bottom : Nat → Int)
    (positive : 0<k) (bound : k<8)
    (nonempty : 0<limit region n k) (limitBound : limit region n k≤8)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*startIndex region))
    (control : Control state n k 0)
    (stored : ∀ j, j<limit region n k →
      StoresInt state (workSlot (rowSlot region k j)) (top j) ∧
      StoresInt state (workSlot (rowSlot region (k-1) j)) (bottom j))
    (small : ∀ j, j<limit region n k →
      (top j).natAbs ≤ 2^cellBits region ∧ (bottom j).natAbs ≤ 2^cellBits region) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ iterationBudget region*limit region n k ∧
      finish.pc = BitVec.ofNat 64 (4096+4*endIndex region) ∧
      Control finish n k (limit region n k) ∧ MainExceptColumn state finish ∧
      (∀ j, j<limit region n k →
        StoresInt finish (workSlot (rowSlot region k j)) (bottom j) ∧
        StoresInt finish (workSlot (rowSlot region (k-1) j)) (top j)) ∧
      (∀ slot, slot<288 → Untouched region k (limit region n k) slot →
        SlotMemoryEq state finish (workSlot slot)) := by
  obtain ⟨finish,steps,run,budget,finishPc,finishControl,main,finishStored,memory⟩ :=
    run_prefix region state n k (limit region n k) top bottom positive bound nonempty limitBound
      (by omega) pc control (by simpa only [PrefixStored,Nat.not_lt_zero,↓reduceIte] using stored) small
  refine ⟨finish,steps,run,budget,?_,finishControl,main,?_,memory⟩
  · simpa only [lt_self_iff_false,↓reduceIte] using finishPc
  · intro j hj
    simpa only [if_pos hj] using finishStored j hj

end HermiteSVP.RiscvCandidate.MainSwapRows
