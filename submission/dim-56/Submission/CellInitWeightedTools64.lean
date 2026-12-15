import Submission.CellInitExecution64
import Submission.Initializer64ProfilesPrefix
import Submission.Initializer64ProfilesSigmaCost
import Submission.ControlLoop64Weighted

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
namespace HermiteSVP.Lll.CellProfileCost64
open CellHeap64

theorem initializer_profiles_range_step (body : Nat → Annotated) (count : Nat) (values : Heap)
    (profile : Profiles ((List.range count).flatMap body) values) (index : Nat) (inside : index<count) :
    Profiles (body index) (CellPlan64.executeCalls (calls ((List.range index).flatMap body)) values) := by
  induction count generalizing index with
  | zero => omega
  | succ count ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,profiles_append] at profile
    by_cases same : index=count
    · subst index;exact profile.2
    · exact ih profile.1 index (by omega)

end HermiteSVP.Lll.CellProfileCost64
namespace HermiteSVP.Lll.CellInitWeighted64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64
open CellCallChain64 CellInitializerSafety64 CellIo64.Loops CellInitExecution64

def sigmaAnnotation (i j p : Nat) : CellProfileCost64.Annotated :=
  Initializer64Profiles.lift (Initializer64Profiles.sigmaStep i j p)
def sigmaAnnotations (i j count : Nat) : CellProfileCost64.Annotated :=
  (List.range count).flatMap (fun p => sigmaAnnotation i j (p+1))
def sigmaPrice (p : Nat) : Nat := Initializer64Profiles.sigmaCore p+639004

theorem sigmaAnnotation_calls (i j p : Nat) :
    CellProfileCost64.calls (sigmaAnnotation i j p)=(Initializer64.sigmaStep i j p).map CellPlan64.liftCall := by
  rw [sigmaAnnotation,Initializer64Profiles.lift_calls,Initializer64Profiles.sigmaStep_calls]

theorem sigmaAnnotations_calls (i j count : Nat) :
    CellProfileCost64.calls (sigmaAnnotations i j count)=sigmaPrefix i j count := by
  unfold sigmaAnnotations
  simp only [CellProfileCost64.calls,List.map_flatMap]
  change (List.range count).flatMap (fun p => CellProfileCost64.calls (sigmaAnnotation i j (p+1)))=_
  simp only [sigmaAnnotation_calls]
  rfl

theorem sigmaAnnotations_source (i j count : Nat) : sigmaAnnotations i j count=
    Initializer64Profiles.lift ((List.range' 1 count).flatMap (Initializer64Profiles.sigmaStep i j)) := by
  simp [sigmaAnnotations,sigmaAnnotation,Initializer64Profiles.lift,List.range'_eq_map_range,
    List.flatMap_map,List.map_flatMap,Nat.add_comm]

theorem sigmaStep_at (regions : Option MemoryRegions) (s : State) (heap i j p : Nat)
    (row : i<64) (col : j<64) (index : p≤62) (positive : 0<p)
    (pc : s.pc=ControlLoop64.pcAt 650) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (storedP : s.getMem (slotAddress heap 8)=BitVec.ofNat 64 p)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access CellImage64.image regions heap)
    (safe : AllSafe ((Initializer64.sigmaStep i j p).map CellPlan64.liftCall) values)
    (profile : CellProfileCost64.Profiles (sigmaAnnotation i j p) values) :
    ∃t steps cycles,CellCallChain64.Result CellImage64.image regions 813 heap s t
      (CellPlan64.executeCalls ((Initializer64.sigmaStep i j p).map CellPlan64.liftCall) values) steps cycles ∧
      steps ≤ sigmaPrice p ∧ cycles ≤ sigmaPrice p := by
  have physical := sigmaStep_physical s heap i j p row col (by omega) positive base storedI storedJ storedP
  have safe' : AllSafe (physicalCalls sigmaStepCalls s) values := by rw [physical];exact safe
  have matching : physicalCalls sigmaStepCalls s=CellProfileCost64.calls (sigmaAnnotation i j p) := by
    rw [physical,sigmaAnnotation_calls]
  obtain ⟨t,steps,cycles,result,stepBound,cycleBound⟩ :=
    CellProfileCost64.chain_at_profiled sigmaStepCalls (sigmaAnnotation i j p) CellImage64.image regions 650 heap
      sigmaStep_sites s pc base values realizes space ports safe' matching profile
  rw [sigmaStep_span,physical] at result
  have cost := Initializer64Profiles.sigmaStep_cost i j p index
  have setupSteps : CellProfileCost64.setupSteps sigmaStepCalls ≤ 256 := by decide
  have setupCycles : CellProfileCost64.setupCycles sigmaStepCalls ≤ 256 := by decide
  refine ⟨t,steps,cycles,result,?_,?_⟩ <;> unfold sigmaPrice <;> change _≤_ at cost <;>
    dsimp only [sigmaAnnotation] at stepBound cycleBound <;> omega

end HermiteSVP.Lll.CellInitWeighted64
