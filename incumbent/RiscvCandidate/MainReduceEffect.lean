import RiscvCandidate.MainReduceSweep
import RiscvCandidate.MainLoopEffect
import RiscvCandidate.MainStartup

/-! Standard main-loop frame and constant preservation for size reduction. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def reductionWrites (k : Nat) : List Nat :=
  List.range' 256 26 ++
    (List.range 8).map (reduceRowWork false k) ++
    (List.range 8).map (reduceRowWork true k)

theorem ColumnMemory.constants {a b : State} {k : Nat}
    (memory : ColumnMemory a b k 7) (hk : k < 8) (constants : ProgramConstants a) :
    ProgramConstants b := by
  intro index
  have old := constants index
  rw [temporarySlot_work] at old ⊢
  apply memory.frame (by have := index.isLt; omega) _ old
  exact columnOutside_constant k 7 _ hk (by decide) (by omega)

theorem ReduceSweepResult.effect {n : Nat} {a b : State} {s : LLLState n n} {k : Fin n}
    (result : ReduceSweepResult a b s k) :
    LoopEffect a b [.x16,.x17,.x20,.x21,.x22,.x24] (reductionWrites k.val) := by
  constructor
  · intro reg main outside
    have apart : reg ≠ .x16 ∧ reg ≠ .x17 ∧ reg ≠ .x20 ∧ reg ≠ .x21 ∧ reg ≠ .x22 ∧ reg ≠ .x24 := by
      simpa using outside
    exact result.registers reg ⟨main, apart.1, apart.2.1, apart.2.2.2.2.1⟩ apart.2.2.1 apart.2.2.2.1
      apart.2.2.2.2.2
  · intro index hi outside
    have parts : index ∉ List.range' 256 26 ∧
        index ∉ (List.range 8).map (reduceRowWork false k.val) ∧
        index ∉ (List.range 8).map (reduceRowWork true k.val) := by
      simpa only [reductionWrites,List.mem_append,not_or,and_assoc] using outside
    apply result.memory index hi
    refine ⟨?_,?_,?_⟩
    · have notRange := parts.1
      simp only [List.mem_range'_1] at notRange
      omega
    · intro col hc same
      apply parts.2.1
      exact List.mem_map.mpr ⟨col,List.mem_range.mpr hc,same.symm⟩
    · intro col hc same
      apply parts.2.2
      exact List.mem_map.mpr ⟨col,List.mem_range.mpr (by omega),same.symm⟩

end HermiteSVP.RiscvCandidate.MainExecution
