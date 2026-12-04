import RiscvMachine
import Mathlib.Tactic

/-!
# Composition for the fixed Hermite-SVP RV64 executor

Adapted from `submission/CommitGolfCandidate/Execution.lean`,
`Layout2Blocks.lean`, and `CapCountedLoop.lean` in Layr-Labs/commit.golf,
commit `181f74f6b24a913bdca4ea4488709f4b1e8eade7` (Apache-2.0).
The present lemmas use the challenge's deterministic executor directly.

Every block premise checks fetching from the actual submitted image and taking
the actual guarded instruction step. The lemmas only compose those executions;
they do not introduce an alternative machine or an abstract operation oracle.
-/

namespace HermiteSVP.RiscvCandidate

open Riscv RiscvZkvm.Rv64

theorem charge_zero (result : Riscv.Execution) : result.charge 0 = result := by
  cases result
  simp [Riscv.Execution.charge]

theorem charge_add (result : Riscv.Execution) (first second : Nat) :
    (result.charge second).charge first = result.charge (first + second) := by
  cases result
  simp [Riscv.Execution.charge, Nat.add_assoc]

/-- A block runs for exactly `steps` ordinary instructions and charges `cycles`,
then leaves all remaining fuel to its continuation. -/
def Runs (image : Image) (start finish : State) (steps cycles : Nat) : Prop :=
  ∀ fuel, execute image (steps + fuel) start =
    (execute image fuel finish).charge cycles

theorem Runs.zero (image : Image) (state : State) : Runs image state state 0 0 := by
  intro fuel
  simp [charge_zero]

theorem Runs.thenDo {image : Image} {start middle finish : State}
    {steps₁ cycles₁ steps₂ cycles₂ : Nat}
    (first : Runs image start middle steps₁ cycles₁)
    (second : Runs image middle finish steps₂ cycles₂) :
    Runs image start finish (steps₁ + steps₂) (cycles₁ + cycles₂) := by
  intro fuel
  rw [Nat.add_assoc, first, second, charge_add]

/-- One checked ordinary instruction with its precise modeled price. -/
theorem execute_ordinary_step (image : Image) (instruction : Instruction)
    (state next : State) (fuel : Nat)
    (fetched : fetch image state = some instruction)
    (stepped : ordinaryStep state instruction = some next) :
    execute image (fuel + 1) state =
      (execute image fuel next).charge (instructionCycles instruction) := by
  cases instruction with
  | base instruction =>
      cases instruction <;> simp_all [execute, ordinaryStep]
  | word op rd rs1 rs2 => simp only [execute, fetched, stepped]
  | sraiw rd rs shift => simp only [execute, fetched, stepped]

theorem Runs.ordinary {image : Image} {instruction : Instruction}
    {state next : State}
    (fetched : fetch image state = some instruction)
    (stepped : ordinaryStep state instruction = some next) :
    Runs image state next 1 (instructionCycles instruction) := by
  intro fuel
  rw [Nat.add_comm 1 fuel]
  exact execute_ordinary_step image instruction state next fuel fetched stepped

/-- Decode an actual word at a bounded instruction position. -/
theorem fetch_of_code (image : Image) (state : State)
    (index : Nat) (instruction : Instruction) (bounded : index < 2 ^ 40)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index))
    (decoded : (image.code[index]?).bind decodeInstruction = some instruction) :
    fetch image state = some instruction := by
  have numeric : state.pc.toNat = 4096 + 4 * index := by
    rw [pc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    omega
  rw [fetch, numeric, if_pos (by omega)]
  rw [show (4096 + 4 * index - 4096) / 4 = index by omega]
  cases entry : image.code[index]? with
  | none => simp [entry] at decoded
  | some word => simpa only [entry, Option.bind_some] using decoded

/-- HALT success requires the exact syscall and exit status from the contract. -/
theorem execute_halt_success (image : Image) (state : State) (fuel : Nat)
    (fetched : fetch image state = some (.base .ECALL))
    (halt : state.getReg .x5 = 1) (status : state.getReg .x10 = 0) :
    execute image (fuel + 1) state =
      { exit := .success, state := state, cycles := 1 } := by
  simp [execute, fetched, halt, status]

theorem Runs.halt_success {image : Image} {start finish : State}
    {steps cycles : Nat} (run : Runs image start finish steps cycles)
    (fetched : fetch image finish = some (.base .ECALL))
    (halt : finish.getReg .x5 = 1) (status : finish.getReg .x10 = 0)
    (extra : Nat) :
    execute image (steps + (extra + 1)) start =
      { exit := .success, state := finish, cycles := cycles + 1 } := by
  rw [run, execute_halt_success image finish extra fetched halt status]
  rfl

/-- Concatenate an indexed family of checked blocks with uniform budgets.
The block premises may establish loop invariants or branch-specific behavior. -/
theorem Runs.blocks {image : Image} (states : Nat → State)
    (count blockSteps blockCycles : Nat)
    (blocks : ∀ i < count,
      Runs image (states i) (states (i + 1)) blockSteps blockCycles) :
    Runs image (states 0) (states count)
      (blockSteps * count) (blockCycles * count) := by
  induction count with
  | zero => simpa using Runs.zero image (states 0)
  | succ count ih =>
      have first := ih (fun i hi => blocks i (by omega))
      have last := blocks count (by omega)
      simpa only [Nat.mul_succ] using first.thenDo last

/-- A trace of ordinary instructions gives a block proof. All instructions have
the same price in this helper; heterogeneous blocks use `Runs.thenDo`. -/
theorem Runs.trace {image : Image} (states : Nat → State) (count price : Nat)
    (trace : ∀ i < count, ∃ instruction,
      fetch image (states i) = some instruction ∧
      ordinaryStep (states i) instruction = some (states (i + 1)) ∧
      instructionCycles instruction = price) :
    Runs image (states 0) (states count) count (price * count) := by
  have blocks : ∀ i < count, Runs image (states i) (states (i + 1)) 1 price := by
    intro i hi
    obtain ⟨instruction, fetched, stepped, cost⟩ := trace i hi
    simpa only [cost] using Runs.ordinary fetched stepped
  simpa using Runs.blocks states count 1 price blocks

/-- After a successful halt or a fault, extra instruction fuel changes neither
the final state nor the charged cycles. -/
theorem execute_extra_fuel (image : Image) (steps extra : Nat) (state : State)
    (finished : (execute image steps state).exit ≠ .unfinished) :
    execute image (steps + extra) state = execute image steps state := by
  induction steps generalizing state with
  | zero => simp [execute] at finished
  | succ steps ih =>
      rw [Nat.succ_add]
      cases fetched : fetch image state with
      | none => simp [execute, fetched]
      | some instruction =>
          cases stepped : ordinaryStep state instruction with
          | none =>
              cases instruction with
              | base instruction =>
                  cases instruction <;> simp [execute, fetched, stepped]
              | word op rd rs1 rs2 => simp [execute, fetched, stepped]
              | sraiw rd rs shift => simp [execute, fetched, stepped]
          | some next =>
              have first := execute_ordinary_step image instruction state next steps
                fetched stepped
              have later := execute_ordinary_step image instruction state next
                (steps + extra) fetched stepped
              rw [later, first]
              have nextFinished : (execute image steps next).exit ≠ .unfinished := by
                simpa only [first, Riscv.Execution.charge] using finished
              rw [ih next nextFinished]

/-- Extend an already completed run to a larger absolute fuel bound. -/
theorem execute_of_finished_le (image : Image) (steps budget : Nat) (state : State)
    (enough : steps ≤ budget)
    (finished : (execute image steps state).exit ≠ .unfinished) :
    execute image budget state = execute image steps state := by
  have extended := execute_extra_fuel image steps (budget - steps) state finished
  simpa only [Nat.add_sub_of_le enough] using extended

theorem instructionCycles_le_four (instruction : Instruction) :
    instructionCycles instruction ≤ 4 := by
  cases instruction with
  | base instruction => cases instruction <;> simp [instructionCycles]
  | word op rd rs1 rs2 => cases op <;> simp [instructionCycles]
  | sraiw rd rs shift => simp [instructionCycles]

/-- Every run costs at most four cycles per available instruction. This bound
does not assert successful termination; callers must establish HALT separately. -/
theorem execute_cycles_le_four_mul (image : Image) (steps : Nat) (state : State) :
    (execute image steps state).cycles ≤ 4 * steps := by
  induction steps generalizing state with
  | zero => simp [execute]
  | succ steps ih =>
      cases fetched : fetch image state with
      | none => simp [execute, fetched]
      | some instruction =>
          cases stepped : ordinaryStep state instruction with
          | none =>
              cases instruction with
              | base instruction =>
                  cases instruction <;> simp [execute, fetched, stepped] <;> omega
              | word op rd rs1 rs2 => simp [execute, fetched, stepped]; omega
              | sraiw rd rs shift => simp [execute, fetched, stepped]; omega
          | some next =>
              rw [execute_ordinary_step image instruction state next steps fetched stepped]
              have later := ih next
              have first := instructionCycles_le_four instruction
              simp only [Riscv.Execution.charge]
              omega

/-- State after the ordinary instructions in the one-coordinate copy routine.
It copies the word at `a0 + 8` to `a1`, then sets the successful HALT registers. -/
def copyOneEnd (state : State) : State :=
  execInstrBr
    (execInstrBr
      (execInstrBr
        (execInstrBr state (.LD .x6 .x10 8))
        (.SD .x11 .x6 0))
      (.ADDI .x5 .x0 1))
    (.ADDI .x10 .x0 0)

/-- A small load/store block with an arbitrary initial memory. Keeping the
initial state abstract avoids unfolding the input byte encoder while proving
instruction execution. The caller separately interprets the copied word. -/
theorem execute_copy_one (image : Image) (state : State) (tail : List (BitVec 32))
    (code : image.code =
      [0x00853303, 0x0065b023, 0x00100293, 0x00000513, 0x00000073] ++ tail)
    (pc : state.pc = 0x1000)
    (source : accessValid (state.getReg .x10 + 8) 8 = true)
    (destination : accessValid (state.getReg .x11) 8 = true)
    (extra : Nat) :
    execute image (5 + extra) state =
      { exit := .success, state := copyOneEnd state, cycles := 5 } := by
  let s1 := execInstrBr state (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x6 0)
  let s3 := execInstrBr s2 (.ADDI .x5 .x0 1)
  let s4 := execInstrBr s3 (.ADDI .x10 .x0 0)
  have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 1) := by
    simp [s1, execInstrBr, MachineState.setPC, pc]
  have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 2) := by
    simp [s2, execInstrBr, MachineState.setPC, pc1]
  have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 3) := by
    simp [s3, execInstrBr, MachineState.setPC, pc2]
  have pc4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 4) := by
    simp [s4, execInstrBr, MachineState.setPC, pc3]
  have f0 := fetch_of_code image state 0 (.base (.LD .x6 .x10 8))
    (by decide) (by simpa using pc) (by rw [code]; rfl)
  have f1 := fetch_of_code image s1 1 (.base (.SD .x11 .x6 0))
    (by decide) pc1 (by rw [code]; rfl)
  have f2 := fetch_of_code image s2 2 (.base (.ADDI .x5 .x0 1))
    (by decide) pc2 (by rw [code]; rfl)
  have f3 := fetch_of_code image s3 3 (.base (.ADDI .x10 .x0 0))
    (by decide) pc3 (by rw [code]; rfl)
  have f4 := fetch_of_code image s4 4 (.base .ECALL)
    (by decide) pc4 (by rw [code]; rfl)
  have r0 : Runs image state s1 1 1 := by
    apply Runs.ordinary f0
    change (if accessValid (state.getReg .x10 + 8) 8 then some s1 else none) = some s1
    rw [source]
    rfl
  have r1 : Runs image s1 s2 1 1 := by
    apply Runs.ordinary f1
    have dest1 : accessValid (s1.getReg .x11) 8 = true := by
      simpa [s1, execInstrBr, MachineState.getReg, MachineState.setPC,
        MachineState.setReg] using destination
    simp [ordinaryStep, memoryArgumentsValid, memAccess, signExtend12, dest1, s2]
  have r2 : Runs image s2 s3 1 1 := Runs.ordinary f2 (by rfl)
  have r3 : Runs image s3 s4 1 1 := Runs.ordinary f3 (by rfl)
  have run : Runs image state s4 4 4 := r0.thenDo r1 |>.thenDo r2 |>.thenDo r3
  have halt : s4.getReg .x5 = 1 := by
    simp [s4, s3, execInstrBr, MachineState.getReg, MachineState.setPC,
      MachineState.setReg, signExtend12]
  have status : s4.getReg .x10 = 0 := by
    simp [s4, execInstrBr, MachineState.getReg, MachineState.setPC,
      MachineState.setReg, signExtend12]
  have result := run.halt_success f4 halt status extra
  simpa only [show 4 + (extra + 1) = 5 + extra by omega, copyOneEnd,
    s4, s3, s2, s1] using result

theorem copyOneEnd_output (state : State) :
    (copyOneEnd state).getMem (state.getReg .x11) =
      state.getMem (state.getReg .x10 + 8) := by
  simp [copyOneEnd, execInstrBr, MachineState.getReg, MachineState.getMem,
    MachineState.setReg, MachineState.setMem, MachineState.setPC, signExtend12]

end HermiteSVP.RiscvCandidate
