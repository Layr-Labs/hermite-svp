import Submission.CellOuter64Loop
import Submission.CellOuter64Output

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellOuter64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellIo64.Loops

theorem complete_at {regions : Option MemoryRegions} {heap n phaseCap swapCap : Nat}
    {P : Heap → Nat → Nat → Nat → Prop} (callbacks : Callbacks regions heap n phaseCap swapCap P)
    (termination : ∀values k pass swaps,P values k pass swaps → pass<846782)
    (values : Heap) (s : State) (invariant : P values 1 0 0) (positive : 1≤n) (cutoff : n≤64)
    (pc : s.pc=pcAt 988) (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (dimension : s.getReg .x30=BitVec.ofNat 64 n) (size : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (ports : CellPorts64.Access CellImage64.image regions heap) :
    ∃t steps cycles used switched,
      Cps CellImage64.image regions s t (10+steps) (10+cycles) ∧
      LoopResult regions heap n 1 0 0 846782 phaseCap swapCap P values (initialState s) t steps cycles used switched ∧
      t.pc=pcAt 2989 ∧ (CellController64.run values n 1 846782).2=n ∧
      (∀slot∈([0,1,2]:List Nat),t.getMem (slotAddress heap slot)=s.getMem (slotAddress heap slot)) := by
  have initialized := initial_at regions s heap values pc base realizes space ports
  have live : Live (initialState s) heap n 1 0 :=
    ⟨initialized.global.trans base,initialized.dimension.trans dimension,
      (initialized.controls 2 (by decide) (by simp)).trans size,initialized.k,initialized.pass,initialized.fuel⟩
  obtain ⟨t,steps,cycles,used,switched,result⟩ := loop_at callbacks 846782 values 1 0 0 (initialState s) invariant
    (by decide) positive cutoff rfl live initialized.realizes initialized.pc space ports
  have bounded := termination _ _ _ _ result.invariant
  have output := result.output_pc rfl bounded
  have done := result.finished rfl bounded
  have inside := (model_bounds 846782 values n 1 (by decide) positive).2
  refine ⟨t,steps,cycles,used,switched,initialized.execution.trans result.execution,result,output,by omega,?_⟩
  intro slot member
  have keep : slot∈([0,1,2,15]:List Nat) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
    omega
  have small : slot<64 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at member;omega
  have unchanged : slot∉([3,15,16]:List Nat) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
    omega
  exact (result.retained.controls slot keep).trans (initialized.controls slot small unchanged)

end HermiteSVP.Lll.CellOuter64
