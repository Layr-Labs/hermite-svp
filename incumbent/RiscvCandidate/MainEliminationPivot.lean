import RiscvCandidate.MainEliminationCalls
import RiscvCandidate.MainEliminationCheck
import RiscvCandidate.MainLoopEffect

/-! Copy and check each positive Bareiss pivot using the actual instructions. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace Elimination

private theorem main_ne {reg other : Reg} (saved : MainRegister reg) (scratch : ¬MainRegister other) :
    reg ≠ other := by
  intro equal
  exact scratch (equal ▸ saved)

theorem setupEnd_loop (stage : Stage) (state : State) :
    LoopEffect state (setupEnd stage state) [.x20] [] := by
  refine ⟨?_, ?_⟩
  · intro reg saved outside
    exact setupEnd_registers stage state reg (main_ne saved (by simp [MainRegister])) (main_ne saved (by simp [MainRegister]))
      (main_ne saved (by simp [MainRegister])) (main_ne saved (by simp [MainRegister])) (main_ne saved (by simp [MainRegister]))
      (by simpa using outside)
  · intro index inside outside offset bound
    exact setupEnd_memory stage state _

theorem checkEnd_loop (state : State) (k : Nat) (pivot : Int)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 92))
    (counter : state.getReg .x20 = BitVec.ofNat 64 (k+1))
    (stored : StoresInt state (determinantSlot (k+1)) pivot) (positive : 0 < pivot) :
    LoopEffect state (checkEnd state) [.x20] [] := by
  have fields := checkEnd_fields state k pivot pc counter stored positive
  refine ⟨?_, ?_⟩
  · intro reg saved outside
    exact fields.2.2.2 reg (main_ne saved (by simp [MainRegister])) (main_ne saved (by simp [MainRegister]))
      (main_ne saved (by simp [MainRegister])) (by simpa using outside)
  · intro index inside outside offset bound
    exact fields.2.2.1 _

theorem run_pivot (state : State) (k : Nat) (value : Int) (hk : k < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 82))
    (kreg : state.getReg .x19 = BitVec.ofNat 64 k)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop)
    (stored : StoresInt state (gramSlot k k) value) (positive : 0 < value)
    (V : Nat) (bound : value.natAbs ≤ 2^V) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ copyCallBudget V + 18 ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 100) ∧
      finish.getReg .x20 = BitVec.ofNat 64 k ∧
      StoresInt finish (determinantSlot (k+1)) value ∧
      LoopEffect state finish [.x20] [192+(k+1)] := by
  have args := setupEnd_arguments .pivot state k (state.getReg .x20).toNat (state.getReg .x21).toNat
    kreg (by simp) (by simp)
  have prep := setupEnd_loop .pivot state
  have prepSP : (setupEnd .pivot state).getReg .x2 = BitVec.ofNat 64 Program.stackTop :=
    (prep.main .x2 (by simp [MainRegister]) (by simp)).trans sp
  have dest : (setupEnd .pivot state).getReg .x10 = workSlot (192+(k+1)) := by
    simpa only [destination, determinantSlot_work] using args.1
  have source : (setupEnd .pivot state).getReg .x11 = workSlot (128+8*k+k) := by
    simpa only [leftAddress, gramSlot_work] using args.2.1
  have inputStored : StoresInt (setupEnd .pivot state) (workSlot (128+8*k+k)) value := by
    simpa only [gramSlot_work] using setupEnd_stored .pivot state _ _ stored
  obtain ⟨copied, copySteps, copyRun, copyBudget, copyResult⟩ :=
    run_workCopyBounded (setupEnd .pivot state) (192+(k+1)) (128+8*k+k) value V
      (setupEnd_pc .pivot state pc) dest source inputStored (by omega) (by omega) (by omega) bound prepSP
  have copyPC : copied.pc = BitVec.ofNat 64 (4096+4*92) :=
    copyResult.pc.trans (setupEnd_return_mask .pivot state pc)
  have copyCounter : copied.getReg .x20 = BitVec.ofNat 64 (k+1) := by
    exact (copyResult.effect.main .x20 (by simp [MainRegister])).trans args.2.2.2
  have copyStored : StoresInt copied (determinantSlot (k+1)) value := by
    simpa only [determinantSlot_work] using copyResult.stored
  have safe : SlotSafe (determinantSlot (k+1)) := by
    rw [determinantSlot_work]
    exact workSlot_safe _ (by omega)
  have checkRun := run_check copied k value copyPC copyCounter copyStored positive safe
  have checked := checkEnd_fields copied k value copyPC copyCounter copyStored positive
  have checkEffect := checkEnd_loop copied k value copyPC copyCounter copyStored positive
  refine ⟨checkEnd copied, 10 + copySteps + 8, ((run_setup .pivot state pc).thenDo copyRun).thenDo checkRun,
    by omega, checked.1, ?_, ?_, ?_⟩
  · rw [checked.2.1, copyResult.effect.main .x19 (by simp [MainRegister]),
      setupEnd_registers .pivot state .x19 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]
    exact kreg
  · exact copyStored.frame (fun offset inside => checked.2.2.1 _)
  · apply (prep.trans copyResult.effect.loop |>.trans checkEffect).weaken
    · intro reg member
      simpa using member
    · intro index member
      simpa using member

end Elimination
end HermiteSVP.RiscvCandidate.MainExecution
