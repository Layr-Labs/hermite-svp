import Submission.CellAbi64
import Submission.CellInitExecution64
import Submission.CellOuter64NativeRun

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace HermiteSVP.Lll.CellRiscv64
open RiscvZkvm.Rv64 Riscv RiscvCandidate ControlLoop64 CellLayout64 CellHeap64 CellPlan64 CellStaging64 LLLBounds CellAbi64

def loaded {n : Nat} (p : Nat) (basis : Basis n) : Heap :=
  CellStartup64.loadedValues (initial p basis) DIMENSION_INPUT_BASE n
def initialized {n : Nat} (p : Nat) (basis : Basis n) : Heap :=
  executeCalls ((Initializer64.plan n).map liftCall) (loaded p basis)
def reduced {n : Nat} (p : Nat) (basis : Basis n) : Heap :=
  (CellController64.run (initialized p basis) n 1 19756862).1
def coreBudget : Nat := CapacityBudget.initCap+CellOuter64.nativeBudget+500000

theorem startup_bounds (n : Nat) (small : n ≤ 64) :
    41*n*n+13*n+212581 ≤ 500000 ∧ 43*n*n+13*n+225081 ≤ 500000 := by
  have square := square_bound n small
  constructor <;> nlinarith

structure CoreResult {n : Nat} (p : Nat) (basis : Basis n) (t : State) (steps cycles : Nat) : Prop where
  execution : Cps CellImage64.image (some (regions n)) (initial p basis) t steps cycles
  pc : t.pc=pcAt 2989
  realizes : Realizes t (heap n) (reduced p basis)
  invariant : ∃passes swaps,CellOuter64.NativeInvariant (LLLInputBasis.fromBasis basis) (reduced p basis) n passes swaps
  global : t.getReg .x29=BitVec.ofNat 64 (heap n)
  dimension : t.getReg .x30=BitVec.ofNat 64 n
  destination : t.getMem (CellControl64.slotAddress (heap n) 1)=BitVec.ofNat 64 (outputBase n)
  size : t.getMem (CellControl64.slotAddress (heap n) 2)=BitVec.ofNat 64 n
  steps_bound : steps ≤ coreBudget
  cycles_bound : cycles ≤ coreBudget

theorem core_at {n : Nat} (p : Nat) (basis : Basis n) (positive : 0 < n)
    (dimension : n ≤ p) (precision : p ≤ 16) (input : RiscvDimensionInput p basis) :
    ∃t steps cycles,CoreResult p basis t steps cycles := by
  have small : n ≤ 16 := by omega
  have small64 : n ≤ 64 := by omega
  have prec64 : p ≤ 64 := by omega
  have data := input_data p basis positive precision dimension input
  have loadedResult := CellStartup64.input_at data
  have bounded := TargetBounds.fromBasis_entries precision basis input
  have independent := LLLInputBasis.fromBasis_independent basis input.1
  have stored := loaded_stores p basis precision dimension input
  obtain ⟨⟨a,initSteps,initCycles,initResult⟩,nativeView⟩ := CellInitExecution64.initializer_native_at (some (regions n))
    (CellStartup64.inputState n (initial p basis)) (heap n) small loadedResult.pc loadedResult.global loadedResult.size
    (loaded p basis) loadedResult.realizes data.space data.access (LLLInputBasis.fromBasis basis) bounded independent stored
  have constant : CellLovasz64.Constants (initialized p basis) := by
    constructor
    · rw [initialized,CellOuter64.initializer_constant]
      exact CellStartup64.loaded_constants (initial p basis) DIMENSION_INPUT_BASE n ⟨3,by decide⟩
    · rw [initialized,CellOuter64.initializer_fifty]
      exact CellStartup64.loaded_constants (initial p basis) DIMENSION_INPUT_BASE n ⟨2,by decide⟩
  have dimensionA := (initResult.persistent.registers .x30 (Or.inr rfl)).trans loadedResult.dimension
  have sizeA := (initResult.persistent.controls 2 (by decide) (by decide)).trans loadedResult.size
  obtain ⟨t,outerSteps,outerCycles,outer⟩ := CellOuter64.native_run_at (LLLInputBasis.fromBasis basis) (some (regions n)) a (heap n)
    (initialized p basis) positive small bounded independent nativeView constant initResult.pc
    ((initResult.persistent.registers .x29 (Or.inl rfl)).trans loadedResult.global) dimensionA sizeA initResult.realizes data.space data.access
  have inputSteps := (startup_bounds n small64).1
  have inputCycles := (startup_bounds n small64).2
  refine ⟨t,(41*n*n+13*n+212581)+initSteps+outerSteps,(43*n*n+13*n+225081)+initCycles+outerCycles,
    (loadedResult.execution.trans initResult.execution).trans outer.execution,outer.pc,outer.realizes,outer.invariant,
    outer.global,outer.dimension,?_,?_,?_,?_⟩
  · exact (outer.controls 1 (by simp)).trans ((initResult.persistent.controls 1 (by decide) (by decide)).trans
      (loadedResult.destination.trans (initial_destination p basis prec64)))
  · exact (outer.controls 2 (by simp)).trans sizeA
  · have initBound := initResult.steps_bound.trans (CapacityBudget.init_bounds n small).1
    have outerBound := outer.steps_bound
    unfold coreBudget
    omega
  · have initBound := initResult.cycles_bound.trans (CapacityBudget.init_bounds n small).2
    have outerBound := outer.cycles_bound
    unfold coreBudget
    omega

theorem CoreResult.quality {p n : Nat} {basis : Basis n} {t : State} {steps cycles : Nat}
    (result : CoreResult p basis t steps cycles) (positive : 0 < n) (dimension : n ≤ p) (precision : p ≤ 16)
    (input : RiscvDimensionInput p basis) :
    HermiteShortVector 3278560231 1059990848 basis (fun i => reduced p basis (CellStaging64.basis 0 i.val)) := by
  obtain ⟨passes,swaps,invariant⟩ := result.invariant
  exact CellOuter64.native_quality basis (reduced p basis) passes swaps positive dimension precision input invariant

theorem CoreResult.row_bound {p n : Nat} {basis : Basis n} {t : State} {steps cycles : Nat}
    (result : CoreResult p basis t steps cycles) (dimension : n ≤ p) (precision : p ≤ 16)
    (input : RiscvDimensionInput p basis) (i j : Fin n) :
    |reduced p basis (CellStaging64.basis i.val j.val)|<(2:Int)^38 := by
  obtain ⟨passes,swaps,invariant⟩ := result.invariant
  exact CellOuter64.native_row_bound (LLLInputBasis.fromBasis basis) _ n passes swaps (by omega)
    (TargetBounds.fromBasis_entries precision basis input) (LLLInputBasis.fromBasis_independent basis input.1) invariant i j

end HermiteSVP.Lll.CellRiscv64
