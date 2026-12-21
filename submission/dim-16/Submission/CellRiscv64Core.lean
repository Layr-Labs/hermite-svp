import Submission.CellAbi64
import Submission.CellInitExecution64
import Submission.CellOuter64NativeRun

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace HermiteSVP.Lll.CellRiscv64
open RiscvZkvm.Rv64 Riscv RiscvCandidate ControlLoop64 CellLayout64 CellHeap64 CellPlan64 CellStaging64 LLLBounds CellAbi64

def loaded {n : Nat} (p : Nat) (basis : Basis n) : Heap :=
  CellStartup64.loadedValues (initial p basis) DIMENSION_INPUT_BASE n (inputLimbs p)
def initialized {n : Nat} (p : Nat) (basis : Basis n) : Heap :=
  executeCalls ((Initializer64.plan n).map liftCall) (loaded p basis)
def reduced {n : Nat} (p : Nat) (basis : Basis n) : Heap :=
  (CellController64.run (initialized p basis) n 1 767693054).1
def coreBudget : Nat := CapacityBudget.initCap+CellOuter64.nativeBudget+1000000000

theorem startup_bounds (n limbs : Nat) (hi : limbs ≤ 2) (small : n ≤ 16) :
    (51+19*limbs)*n*n+13*n+14293 ≤ 1000000000 ∧ (58+20*limbs)*n*n+13*n+15129 ≤ 1000000000 := by
  have a := Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 19 hi) 51) small) small
  have b := Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 20 hi) 58) small) small
  constructor <;> omega

structure CoreResult {n : Nat} (p : Nat) (basis : Basis n) (t : State) (steps cycles : Nat) : Prop where
  execution : Cps CellImage64.image (some (regions p n)) (initial p basis) t steps cycles
  pc : t.pc=pcAt 2989
  realizes : Realizes t (heap p n) (reduced p basis)
  invariant : ∃passes swaps,CellOuter64.NativeInvariant (LLLInputBasis.fromBasis basis) (reduced p basis) n passes swaps
  global : t.getReg .x29=BitVec.ofNat 64 (heap p n)
  dimension : t.getReg .x30=BitVec.ofNat 64 n
  destination : t.getMem (CellControl64.slotAddress (heap p n) 1)=BitVec.ofNat 64 (outputBase p n)
  size : t.getMem (CellControl64.slotAddress (heap p n) 2)=BitVec.ofNat 64 n
  steps_bound : steps ≤ coreBudget
  cycles_bound : cycles ≤ coreBudget

theorem core_at {n : Nat} (p : Nat) (basis : Basis n) (positive : 0 < n)
    (dimension : n ≤ p) (precision16 : p ≤ 16) (input : RiscvDimensionInput p basis) :
    ∃t steps cycles,CoreResult p basis t steps cycles := by
  have small16 : n ≤ 16 := by omega
  have precision : p ≤ 16 := by omega
  have small : n ≤ 16 := by omega
  have data := input_data p basis positive precision dimension input
  have loadedResult := CellStartup64.input_at data
  have bounded := TargetBounds.fromBasis_entries (by omega) basis input
  have independent := LLLInputBasis.fromBasis_independent basis input.1
  have stored := loaded_stores p basis precision dimension input
  obtain ⟨⟨a,initSteps,initCycles,initResult⟩,nativeView⟩ := CellInitExecution64.initializer_native_at (some (regions p n))
    (CellStartup64.inputState n (inputLimbs p) (initial p basis)) (heap p n) small16 loadedResult.pc loadedResult.global loadedResult.size
    (loaded p basis) loadedResult.realizes data.space data.access (LLLInputBasis.fromBasis basis) bounded independent stored
  have constant : CellLovasz64.Constants (initialized p basis) := by
    constructor
    · rw [initialized,CellOuter64.initializer_constant]
      exact CellStartup64.loaded_constants (initial p basis) DIMENSION_INPUT_BASE n (inputLimbs p) ⟨3,by decide⟩
    · rw [initialized,CellOuter64.initializer_fifty]
      exact CellStartup64.loaded_constants (initial p basis) DIMENSION_INPUT_BASE n (inputLimbs p) ⟨2,by decide⟩
  have dimensionA := (initResult.persistent.registers .x30 (Or.inr rfl)).trans loadedResult.dimension
  have sizeA := (initResult.persistent.controls 2 (by decide) (by decide)).trans loadedResult.size
  obtain ⟨t,outerSteps,outerCycles,outer⟩ := CellOuter64.native_run_at (LLLInputBasis.fromBasis basis) (some (regions p n)) a (heap p n)
    (initialized p basis) positive small16 bounded independent nativeView constant initResult.pc
    ((initResult.persistent.registers .x29 (Or.inl rfl)).trans loadedResult.global) dimensionA sizeA initResult.realizes data.space data.access
  have inputSteps := (startup_bounds n (inputLimbs p) (le_trans (widths p precision).2.1 (by decide)) small).1
  have inputCycles := (startup_bounds n (inputLimbs p) (le_trans (widths p precision).2.1 (by decide)) small).2
  refine ⟨t,((51+19*(inputLimbs p))*n*n+13*n+14293)+initSteps+outerSteps,((58+20*(inputLimbs p))*n*n+13*n+15129)+initCycles+outerCycles,
    (loadedResult.execution.trans initResult.execution).trans outer.execution,outer.pc,outer.realizes,outer.invariant,
    outer.global,outer.dimension,?_,?_,?_,?_⟩
  · exact (outer.controls 1 (by simp)).trans ((initResult.persistent.controls 1 (by decide) (by decide)).trans
      (loadedResult.destination.trans (initial_destination p basis precision)))
  · exact (outer.controls 2 (by simp)).trans sizeA
  · have initBound := initResult.steps_bound.trans (CapacityBudget.init_bounds n (by unfold CapacityBudget.cutoff; omega)).1
    have outerBound := outer.steps_bound
    unfold coreBudget
    omega
  · have initBound := initResult.cycles_bound.trans (CapacityBudget.init_bounds n (by unfold CapacityBudget.cutoff; omega)).2
    have outerBound := outer.cycles_bound
    unfold coreBudget
    omega

theorem CoreResult.quality {p n : Nat} {basis : Basis n} {t : State} {steps cycles : Nat}
    (result : CoreResult p basis t steps cycles) (positive : 0 < n) (dimension : n ≤ p) (precision : p ≤ 16)
    (input : RiscvDimensionInput p basis) :
    HermiteShortVector 217009061 1 basis (fun i => reduced p basis (CellStaging64.basis 0 i.val)) := by
  obtain ⟨passes,swaps,invariant⟩ := result.invariant
  exact CellOuter64.native_quality basis (reduced p basis) passes swaps positive dimension precision input invariant

theorem CoreResult.row_bound {p n : Nat} {basis : Basis n} {t : State} {steps cycles : Nat}
    (result : CoreResult p basis t steps cycles) (dimension : n ≤ p) (precision : p ≤ 16)
    (input : RiscvDimensionInput p basis) (i j : Fin n) :
    |reduced p basis (CellStaging64.basis i.val j.val)|<(2:Int)^89 := by
  obtain ⟨passes,swaps,invariant⟩ := result.invariant
  exact CellOuter64.native_row_bound (LLLInputBasis.fromBasis basis) _ n passes swaps (by omega)
    (TargetBounds.fromBasis_entries (by omega) basis input) (LLLInputBasis.fromBasis_independent basis input.1) invariant i j

def coreBudget16 : Nat := CapacityBudget.initCap16+CellOuter64.nativeBudget16+4000000

theorem startup_bounds_16 (n limbs : Nat) (hi : limbs ≤ 2) (small : n ≤ 16) :
    (51+19*limbs)*n*n+13*n+14293 ≤ 4000000 ∧ (58+20*limbs)*n*n+13*n+15129 ≤ 4000000 := by
  have a := Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 19 hi) 51) small) small
  have b := Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 20 hi) 58) small) small
  constructor <;> omega

theorem core_at_16 {n : Nat} (p : Nat) (basis : Basis n) (positive : 0 < n)
    (dimension : n ≤ p) (precision : p ≤ 16) (input : RiscvDimensionInput p basis) :
    ∃t steps cycles,
      Cps CellImage64.image (some (regions p n)) (initial p basis) t steps cycles ∧
      t.pc=pcAt 2989 ∧
      Realizes t (heap p n) (reduced p basis) ∧
      (∃passes swaps,CellOuter64.NativeInvariant (LLLInputBasis.fromBasis basis) (reduced p basis) n passes swaps) ∧
      t.getReg .x29=BitVec.ofNat 64 (heap p n) ∧
      t.getReg .x30=BitVec.ofNat 64 n ∧
      t.getMem (CellControl64.slotAddress (heap p n) 1)=BitVec.ofNat 64 (outputBase p n) ∧
      t.getMem (CellControl64.slotAddress (heap p n) 2)=BitVec.ofNat 64 n ∧
      steps ≤ coreBudget16 ∧
      cycles ≤ coreBudget16 := by
  have small16 : n ≤ 16 := by omega
  have small : n ≤ 16 := by omega
  have prec256 : p ≤ 16 := by omega
  have data := input_data p basis positive prec256 dimension input
  have loadedResult := CellStartup64.input_at data
  have bounded := TargetBounds.fromBasis_entries (by omega) basis input
  have independent := LLLInputBasis.fromBasis_independent basis input.1
  have stored := loaded_stores p basis prec256 dimension input
  obtain ⟨⟨a,initSteps,initCycles,initResult⟩,nativeView⟩ := CellInitExecution64.initializer_native_at (some (regions p n))
    (CellStartup64.inputState n (inputLimbs p) (initial p basis)) (heap p n) small16 loadedResult.pc loadedResult.global loadedResult.size
    (loaded p basis) loadedResult.realizes data.space data.access (LLLInputBasis.fromBasis basis) bounded independent stored
  have constant : CellLovasz64.Constants (initialized p basis) := by
    constructor
    · rw [initialized,CellOuter64.initializer_constant]
      exact CellStartup64.loaded_constants (initial p basis) DIMENSION_INPUT_BASE n (inputLimbs p) ⟨3,by decide⟩
    · rw [initialized,CellOuter64.initializer_fifty]
      exact CellStartup64.loaded_constants (initial p basis) DIMENSION_INPUT_BASE n (inputLimbs p) ⟨2,by decide⟩
  have dimensionA := (initResult.persistent.registers .x30 (Or.inr rfl)).trans loadedResult.dimension
  have sizeA := (initResult.persistent.controls 2 (by decide) (by decide)).trans loadedResult.size
  obtain ⟨t,outerSteps,outerCycles,outerExec,outerPC,outerReal,outerInv,outerGlob,outerDim,outerCtrls,outerSt,outerCy⟩ :=
    CellOuter64.native_run_at_16 (LLLInputBasis.fromBasis basis) (some (regions p n)) a (heap p n)
      (initialized p basis) positive small16 bounded independent nativeView constant initResult.pc
      ((initResult.persistent.registers .x29 (Or.inl rfl)).trans loadedResult.global) dimensionA sizeA initResult.realizes data.space data.access
  have inputSteps := (startup_bounds_16 n (inputLimbs p) (le_trans (widths p prec256).2.1 (by decide)) small16).1
  have inputCycles := (startup_bounds_16 n (inputLimbs p) (le_trans (widths p prec256).2.1 (by decide)) small16).2
  have initBound := CapacityBudget.init_bounds_16 n small16
  have hInitSt := initResult.steps_bound.trans initBound.1
  have hInitCy := initResult.cycles_bound.trans initBound.2
  refine ⟨t,((51+19*(inputLimbs p))*n*n+13*n+14293)+initSteps+outerSteps,
    ((58+20*(inputLimbs p))*n*n+13*n+15129)+initCycles+outerCycles,
    (loadedResult.execution.trans initResult.execution).trans outerExec,outerPC,outerReal,outerInv,
    outerGlob,outerDim,?_,?_,by unfold coreBudget16; omega,by unfold coreBudget16; omega⟩
  · exact (outerCtrls 1 (by simp)).trans ((initResult.persistent.controls 1 (by decide) (by decide)).trans
      (loadedResult.destination.trans (initial_destination p basis prec256)))
  · exact (outerCtrls 2 (by simp)).trans sizeA

end HermiteSVP.Lll.CellRiscv64
