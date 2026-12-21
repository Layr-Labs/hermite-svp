import Submission.CellOuter64Callbacks
import Submission.CellOuter64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellOuter64
open RiscvZkvm.Rv64 Riscv RiscvCandidate ControlLoop64 CellLayout64 CellHeap64 CellPlan64 CellStaging64 LLLBounds

def nativeBudget : Nat := 767693053*(CapacityBudget.phaseCap+44)+383846399*CapacityBudget.swapCap+17

structure NativeResult {n : Nat} (basis : Hex.Matrix Int n n) (regions : Option MemoryRegions)
    (s t : State) (heap : Nat) (values : Heap) (steps cycles : Nat) : Prop where
  execution : Cps CellImage64.image regions s t steps cycles
  pc : t.pc=pcAt 2989
  realizes : Realizes t heap (CellController64.run values n 1 767693054).1
  invariant : ∃passes swaps,NativeInvariant basis (CellController64.run values n 1 767693054).1 n passes swaps
  global : t.getReg .x29=BitVec.ofNat 64 heap
  dimension : t.getReg .x30=BitVec.ofNat 64 n
  controls : ∀slot∈([0,1,2]:List Nat),t.getMem (CellControl64.slotAddress heap slot)=s.getMem (CellControl64.slotAddress heap slot)
  steps_bound : steps ≤ nativeBudget
  cycles_bound : cycles ≤ nativeBudget

theorem native_run_at {n : Nat} (basis : Hex.Matrix Int n n) (regions : Option MemoryRegions)
    (s : State) (heap : Nat) (values : Heap) (positive : 1 ≤ n) (small16 : n ≤ 16)
    (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (view : Controller64.NativeView (project values) (Core.initial basis)) (three : CellLovasz64.Constants (values))
    (pc : s.pc=pcAt 988) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (dimension : s.getReg .x30=BitVec.ofNat 64 n)
    (size : s.getMem (CellControl64.slotAddress heap 2)=BitVec.ofNat 64 n)
    (realizes : Realizes s heap values) (space : heap+scratchBytes ≤ 2^64)
    (ports : CellPorts64.Access CellImage64.image regions heap) :
    ∃t steps cycles,NativeResult basis regions s t heap values steps cycles := by
  have small : n ≤ 256 := by omega
  have callbacks := native_callbacks basis regions heap small16 bounded independent space ports
  have termination : ∀v k pass swaps,NativeInvariant basis v k pass swaps → pass<767693054 := by
    intro v k pass swaps invariant
    have counts := native_counts basis v k pass swaps positive small bounded independent invariant
    omega
  obtain ⟨t,steps,cycles,used,switched,execution,result,finalPC,finalIndex,controls⟩ := complete_at callbacks termination
    values s (native_initial basis values view three) positive small pc base dimension size realizes space ports
  have numeric := result.native_budget positive small bounded independent
  have invariant := result.invariant
  rw [finalIndex,Nat.zero_add,Nat.zero_add] at invariant
  exact ⟨t,10+steps,10+cycles,execution,finalPC,result.realizes,⟨used,switched,invariant⟩,
    result.live.base,result.live.dimension,controls,by unfold nativeBudget;omega,by unfold nativeBudget;omega⟩

theorem initializer_constant (values : Heap) (n : Nat) :
    executeCalls ((Initializer64.plan n).map liftCall) values CellLovasz64.constantThree=values CellLovasz64.constantThree := by
  apply executeCalls_frame
  intro call member
  obtain ⟨original,_,rfl⟩ := List.mem_map.mp member
  rw [lift_target]
  have apart (cell : Initializer64.Cell) : CellLovasz64.constantThree≠cell.toLayout := by
    cases cell <;> simp [Initializer64.Cell.toLayout,CellLovasz64.constantThree]
  exact apart original.target

theorem initializer_fifty (values : Heap) (n : Nat) :
    executeCalls ((Initializer64.plan n).map liftCall) values CellLovasz64.constantFifty=values CellLovasz64.constantFifty := by
  apply executeCalls_frame
  intro call member
  obtain ⟨original,_,rfl⟩ := List.mem_map.mp member
  rw [lift_target]
  have apart (cell : Initializer64.Cell) : CellLovasz64.constantFifty≠cell.toLayout := by
    cases cell <;> simp [Initializer64.Cell.toLayout,CellLovasz64.constantFifty]
  exact apart original.target

theorem NativeResult.quality {p n : Nat} (basis : Basis n) {regions : Option MemoryRegions}
    {s t : State} {heap : Nat} {values : Heap} {steps cycles : Nat}
    (result : NativeResult (LLLInputBasis.fromBasis basis) regions s t heap values steps cycles)
    (positive : 0 < n) (dimension : n ≤ p) (precision : p ≤ 256) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 217009061 1 basis (fun i => (CellController64.run values n 1 767693054).1 (CellStaging64.basis 0 i.val)) := by
  obtain ⟨passes,swaps,invariant⟩ := result.invariant
  exact native_quality basis _ passes swaps positive dimension precision input invariant

theorem NativeResult.row_bound {n : Nat} {basis : Hex.Matrix Int n n} {regions : Option MemoryRegions}
    {s t : State} {heap : Nat} {values : Heap} {steps cycles : Nat}
    (result : NativeResult basis regions s t heap values steps cycles)
    (small : n ≤ 256) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (i j : Fin n) : |(CellController64.run values n 1 767693054).1 (CellStaging64.basis i.val j.val)|<(2:Int)^89 := by
  obtain ⟨passes,swaps,invariant⟩ := result.invariant
  exact native_row_bound basis _ n passes swaps small bounded independent invariant i j

def nativeBudget16 : Nat := 2782093*(CapacityBudget.phaseCap16+44)+1391039*CapacityBudget.swapCap16+17

theorem native_run_at_16 {n : Nat} (basis : Hex.Matrix Int n n) (regions : Option MemoryRegions)
    (s : State) (heap : Nat) (values : Heap) (positive : 1 ≤ n) (small16 : n ≤ 16)
    (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (view : Controller64.NativeView (project values) (Core.initial basis)) (three : CellLovasz64.Constants (values))
    (pc : s.pc=pcAt 988) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (dimension : s.getReg .x30=BitVec.ofNat 64 n)
    (size : s.getMem (CellControl64.slotAddress heap 2)=BitVec.ofNat 64 n)
    (realizes : Realizes s heap values) (space : heap+scratchBytes ≤ 2^64)
    (ports : CellPorts64.Access CellImage64.image regions heap) :
    ∃t steps cycles,
      Cps CellImage64.image regions s t steps cycles ∧
      t.pc=pcAt 2989 ∧
      Realizes t heap (CellController64.run values n 1 767693054).1 ∧
      (∃passes swaps,NativeInvariant basis (CellController64.run values n 1 767693054).1 n passes swaps) ∧
      t.getReg .x29=BitVec.ofNat 64 heap ∧
      t.getReg .x30=BitVec.ofNat 64 n ∧
      (∀slot∈([0,1,2]:List Nat),t.getMem (CellControl64.slotAddress heap slot)=s.getMem (CellControl64.slotAddress heap slot)) ∧
      steps ≤ nativeBudget16 ∧
      cycles ≤ nativeBudget16 := by
  have small : n ≤ 256 := by omega
  have callbacks := native_callbacks_16 basis regions heap small16 bounded independent space ports
  have termination : ∀v k pass swaps,NativeInvariant basis v k pass swaps → pass<767693054 := by
    intro v k pass swaps invariant
    have counts := native_counts basis v k pass swaps positive small bounded independent invariant
    omega
  obtain ⟨t,steps,cycles,used,switched,execution,result,finalPC,finalIndex,controls⟩ := complete_at callbacks termination
    values s (native_initial basis values view three) positive small pc base dimension size realizes space ports
  have numeric := result.native_budget_16 positive small16 bounded independent
  have invariant := result.invariant
  rw [finalIndex,Nat.zero_add,Nat.zero_add] at invariant
  exact ⟨t,10+steps,10+cycles,execution,finalPC,result.realizes,⟨used,switched,invariant⟩,
    result.live.base,result.live.dimension,controls,by unfold nativeBudget16;omega,by unfold nativeBudget16;omega⟩

end HermiteSVP.Lll.CellOuter64
