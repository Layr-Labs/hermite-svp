import RiscvCandidate.ProgramAddSubSetup

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64

set_option maxRecDepth 20000
set_option maxHeartbeats 400000

def leftEnd (addition : Bool) (state : State) : State :=
  if addition then loadEnd true (setupEnd addition state) else setupEnd addition state

def inputsEnd (addition : Bool) (state : State) : State := loadEnd false (leftEnd addition state)

def inputSteps (addition : Bool) (state : State) : Nat :=
  1 + setupTailCount addition +
    (if addition then loadSteps true (setupEnd addition state) else 0) +
    loadSteps false (leftEnd addition state)

theorem leftEnd_memory (addition : Bool) (state : State) (address : BitVec 64) :
    (leftEnd addition state).getMem address = state.getMem address := by
  cases addition <;>
    simp only [leftEnd, Bool.false_eq_true, if_false, if_true, loadEnd_memory, setupEnd_memory]

theorem leftEnd_preserves_register (addition : Bool) (state : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h7 : reg ≠ .x7) :
    (leftEnd addition state).getReg reg = state.getReg reg := by
  cases addition
  · exact setupEnd_preserves_register false state reg h5 h6 h7
  · rw [leftEnd, if_pos rfl, loadEnd_preserves_register true _ reg h6,
      setupEnd_preserves_register true state reg h5 h6 h7]

theorem leftEnd_offset (addition : Bool) (state : State) :
    (leftEnd addition state).getReg .x5 = state.getReg .x22 <<< 3 := by
  cases addition
  · exact (setupEnd_registers false state).1
  · rw [leftEnd, if_pos rfl, loadEnd_preserves_register true _ .x5 (by decide)]
    exact (setupEnd_registers true state).1

theorem leftEnd_rightZero (addition : Bool) (state : State) :
    (leftEnd addition state).getReg .x7 = 0 := by
  cases addition
  · exact (setupEnd_registers false state).2.2
  · rw [leftEnd, if_pos rfl, loadEnd_preserves_register true _ .x7 (by decide)]
    exact (setupEnd_registers true state).2.2

theorem leftEnd_pc (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * digitLoopIndex addition))
    (active : digitActive addition state = true) :
    (leftEnd addition state).pc =
      BitVec.ofNat 64 (4096 + 4 * (if addition then 662 else 631)) := by
  cases addition
  · exact setupEnd_pc false state pc active
  · rw [leftEnd, if_pos rfl, loadEnd_pc, setupEnd_pc true state pc active]
    rfl

theorem inputsEnd_pc (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * digitLoopIndex addition))
    (active : digitActive addition state = true) :
    (inputsEnd addition state).pc =
      BitVec.ofNat 64 (4096 + 4 * coreIndex addition) := by
  rw [inputsEnd, loadEnd_pc, leftEnd_pc addition state pc active]
  cases addition <;> rfl

theorem inputsEnd_memory (addition : Bool) (state : State) (address : BitVec 64) :
    (inputsEnd addition state).getMem address = state.getMem address := by
  rw [inputsEnd, loadEnd_memory, leftEnd_memory]

theorem inputsEnd_preserves_register (addition : Bool) (state : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h7 : reg ≠ .x7) :
    (inputsEnd addition state).getReg reg = state.getReg reg := by
  rw [inputsEnd, loadEnd_preserves_register false _ reg h7,
    leftEnd_preserves_register addition state reg h5 h6 h7]

theorem inputsEnd_offset (addition : Bool) (state : State) :
    (inputsEnd addition state).getReg .x5 = state.getReg .x22 <<< 3 := by
  rw [inputsEnd, loadEnd_preserves_register false _ .x5 (by decide), leftEnd_offset]

theorem inputsEnd_right (addition : Bool) (state : State) :
    (inputsEnd addition state).getReg .x7 =
      if loadPresent false state then
        state.getMem (state.getReg .x18 + (state.getReg .x22 <<< 3) + 16)
      else 0 := by
  have present : loadPresent false (leftEnd addition state) = loadPresent false state := by
    simp [loadPresent, loadLimit, leftEnd_preserves_register]
  change (loadEnd false (leftEnd addition state)).getReg (loadDestination false) = _
  rw [loadEnd_value, present, leftEnd_offset]
  simp only [loadBase, Bool.false_eq_true, if_false]
  rw [leftEnd_preserves_register addition state .x18 (by decide) (by decide) (by decide),
    leftEnd_memory]
  exact congrArg (fun v => if loadPresent false state then
    state.getMem (state.getReg .x18 + (state.getReg .x22 <<< 3) + 16) else v)
    (leftEnd_rightZero addition state)

theorem inputsEnd_left (addition : Bool) (state : State) :
    (inputsEnd addition state).getReg .x6 =
      if addition then
        if loadPresent true state then
          state.getMem (state.getReg .x17 + (state.getReg .x22 <<< 3) + 16) else 0
      else state.getMem (state.getReg .x17 + (state.getReg .x22 <<< 3) + 16) := by
  rw [inputsEnd, loadEnd_preserves_register false _ .x6 (by decide)]
  cases addition
  · exact (setupEnd_registers false state).2.1
  · have present : loadPresent true (setupEnd true state) = loadPresent true state := by
      simp [loadPresent, loadLimit, setupEnd_preserves_register]
    change (loadEnd true (setupEnd true state)).getReg (loadDestination true) = _
    rw [loadEnd_value, present]
    simp only [loadBase, loadDestination, if_true]
    rw [setupEnd_preserves_register true state .x17 (by decide) (by decide) (by decide),
      (setupEnd_registers true state).1, setupEnd_memory, (setupEnd_registers true state).2.1]
    simp

theorem run_inputs (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * digitLoopIndex addition))
    (active : digitActive addition state = true)
    (sourceLeft : accessValid (state.getReg .x17 + (state.getReg .x22 <<< 3) + 16) 8 = true)
    (sourceRight : accessValid (state.getReg .x18 + (state.getReg .x22 <<< 3) + 16) 8 = true) :
    Runs Program.image state (inputsEnd addition state)
      (inputSteps addition state) (inputSteps addition state) := by
  have setupRun := run_setup addition state pc active (fun _ => sourceLeft)
  have leftRun : Runs Program.image (setupEnd addition state) (leftEnd addition state)
      (if addition then loadSteps true (setupEnd addition state) else 0)
      (if addition then loadSteps true (setupEnd addition state) else 0) := by
    cases addition
    · exact Runs.zero _ _
    · apply run_optionalLoad true (setupEnd true state) 659 (Or.inl ⟨rfl, rfl⟩)
        (setupEnd_pc true state pc active)
      intro _
      simp only [loadBase, if_true]
      rw [setupEnd_preserves_register true state .x17 (by decide) (by decide) (by decide),
        (setupEnd_registers true state).1]
      exact sourceLeft
  have rightRun := run_optionalLoad false (leftEnd addition state)
    (if addition then 662 else 631)
    (Or.inr ⟨rfl, by cases addition <;> simp⟩) (leftEnd_pc addition state pc active)
    (by intro _
        simp only [loadBase, Bool.false_eq_true, if_false]
        rw [leftEnd_preserves_register addition state .x18 (by decide) (by decide) (by decide),
          leftEnd_offset]
        exact sourceRight)
  exact (setupRun.thenDo leftRun).thenDo rightRun

theorem inputSteps_bound (addition : Bool) (state : State) :
    inputSteps addition state ≤ if addition then 10 else 8 := by
  unfold inputSteps loadSteps setupTailCount
  cases addition <;> split_ifs <;> omega

attribute [irreducible] leftEnd inputsEnd

end HermiteSVP.RiscvCandidate.ProgramAddSub
