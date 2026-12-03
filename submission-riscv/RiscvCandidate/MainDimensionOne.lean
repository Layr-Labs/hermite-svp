import RiscvCandidate.MainExecution
import RiscvCandidate.ProgramInitialInput
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.MainExecution.One
open Riscv RiscvZkvm.Rv64
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem execute_copy (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*3))
    (source : accessValid (state.getReg .x10 + 8) 8 = true)
    (destination : accessValid (state.getReg .x11) 8 = true)
    (extra : Nat) :
    execute Program.image (5 + extra) state =
      { exit := .success, state := copyOneEnd state, cycles := 5 } := by
  let s1 := execInstrBr state (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x6 0)
  let s3 := execInstrBr s2 (.ADDI .x5 .x0 1)
  let s4 := execInstrBr s3 (.ADDI .x10 .x0 0)
  have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 4) := by
    simp [s1, execInstrBr, MachineState.setPC, pc]
  have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 5) := by
    simp [s2, execInstrBr, MachineState.setPC, pc1]
  have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 6) := by
    simp [s3, execInstrBr, MachineState.setPC, pc2]
  have pc4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 7) := by
    simp [s4, execInstrBr, MachineState.setPC, pc3]
  have f0 := fetch_fast Program.image state 3 (.base (.LD .x6 .x10 8))
    (by decide) (by simpa using pc) (by rfl)
  have f1 := fetch_fast Program.image s1 4 (.base (.SD .x11 .x6 0))
    (by decide) pc1 (by rfl)
  have f2 := fetch_fast Program.image s2 5 (.base (.ADDI .x5 .x0 1))
    (by decide) pc2 (by rfl)
  have f3 := fetch_fast Program.image s3 6 (.base (.ADDI .x10 .x0 0))
    (by decide) pc3 (by rfl)
  have f4 := fetch_fast Program.image s4 7 (.base .ECALL)
    (by decide) pc4 (by rfl)
  have r0 : Runs Program.image state s1 1 1 := by
    apply Runs.ordinary f0
    change (if accessValid (state.getReg .x10 + 8) 8 then some s1 else none) = some s1
    rw [source]
    rfl
  have r1 : Runs Program.image s1 s2 1 1 := by
    apply Runs.ordinary f1
    have dest1 : accessValid (s1.getReg .x11) 8 = true := by
      simpa [s1, execInstrBr, MachineState.getReg, MachineState.setPC,
        MachineState.setReg] using destination
    simp [ordinaryStep, memoryArgumentsValid, memAccess, signExtend12, dest1, s2]
  have r2 : Runs Program.image s2 s3 1 1 := Runs.ordinary f2 (by rfl)
  have r3 : Runs Program.image s3 s4 1 1 := Runs.ordinary f3 (by rfl)
  have run : Runs Program.image state s4 4 4 := r0.thenDo r1 |>.thenDo r2 |>.thenDo r3
  have halt : s4.getReg .x5 = 1 := by
    simp [s4, s3, execInstrBr, MachineState.getReg, MachineState.setPC,
      MachineState.setReg, signExtend12]
  have status : s4.getReg .x10 = 0 := by
    simp [s4, execInstrBr, MachineState.getReg, MachineState.setPC,
      MachineState.setReg, signExtend12]
  have result := run.halt_success f4 halt status extra
  simpa only [show 4 + (extra + 1) = 5 + extra by omega, copyOneEnd,
    s4, s3, s2, s1] using result

def finishState (basis : Basis 1) : State :=
  copyOneEnd (entryEnd (riscvInitial Program.image basis) true)

theorem execute_dimensionOne (basis : Basis 1) (extra : Nat) :
    execute Program.image (7+extra) (riscvInitial Program.image basis) =
      { exit := .success, state := finishState basis, cycles := 7 } := by
  have dimension : ((riscvInitial Program.image basis).getReg .x12=1#64) ↔ true=true := by
    constructor <;> intro h <;> rfl
  have front := run_entry (riscvInitial Program.image basis) true rfl dimension
  have fields := entryEnd_fields (riscvInitial Program.image basis) true rfl dimension
  have inputReg : (entryEnd (riscvInitial Program.image basis) true).getReg .x10 = 65536#64 :=
    (fields.2.2 .x10 (by decide)).trans rfl
  have outputReg : (entryEnd (riscvInitial Program.image basis) true).getReg .x11 = 131072#64 :=
    (fields.2.2 .x11 (by decide)).trans rfl
  have tailRun := execute_copy (entryEnd (riscvInitial Program.image basis) true) fields.1
    (by rw [inputReg]; decide) (by rw [outputReg]; decide) extra
  change Runs Program.image (riscvInitial Program.image basis)
    (entryEnd (riscvInitial Program.image basis) true) 2 2 at front
  rw [show 7+extra=2+(5+extra) by omega,front,tailRun]
  rfl

theorem dimensionOne_output (basis : Basis 1) (fits : EntriesFit riscvEntryBits basis) :
    riscvOutput (finishState basis) = (fun _ => basis 0 0 : Vector 1) := by
  have dimension : ((riscvInitial Program.image basis).getReg .x12=1#64) ↔ true=true := by
    constructor <;> intro h <;> rfl
  have fields := entryEnd_fields (riscvInitial Program.image basis) true rfl dimension
  have inputReg : (entryEnd (riscvInitial Program.image basis) true).getReg .x10 = 65536#64 :=
    (fields.2.2 .x10 (by decide)).trans rfl
  have outputReg : (entryEnd (riscvInitial Program.image basis) true).getReg .x11 = 131072#64 :=
    (fields.2.2 .x11 (by decide)).trans rfl
  have copied := copyOneEnd_output (entryEnd (riscvInitial Program.image basis) true)
  rw [inputReg,outputReg,fields.2.1] at copied
  have encoded : (riscvInitial Program.image basis).getMem 65544#64 =
      BitVec.ofInt 64 (basis 0 0) := by
    have bytes := ProgramInitialInput.input_word basis (by decide) 1 (by decide)
    have entry := ProgramInitialInput.input_words_entry basis 0 0
    change (riscvInputWords basis)[1]?=some (BitVec.ofInt 64 (basis 0 0)) at entry
    rw [entry] at bytes
    exact bytes
  rw [show 65536#64+8=65544#64 by rfl,encoded] at copied
  funext i
  fin_cases i
  change (readBuffer (finishState basis) 131072 8).toInt = _
  rw [DimensionOne.output_word]
  change ((copyOneEnd (entryEnd (riscvInitial Program.image basis) true)).getMem 131072#64).toInt = _
  rw [copied,DimensionOne.decode_entry basis fits]

theorem solves_dimensionOne (basis : Basis 1) (input : RiscvInput basis) (extra : Nat) :
    let result := execute Program.image (7+extra) (riscvInitial Program.image basis)
    result.exit = .success ∧ ShortVector basis (riscvOutput result.state) ∧ result.cycles=7 := by
  dsimp only
  rw [execute_dimensionOne]
  refine ⟨rfl,?_,rfl⟩
  rw [dimensionOne_output basis input.2.2.2]
  exact DimensionOne.sole_column_short basis input.2.2.1

end HermiteSVP.RiscvCandidate.MainExecution.One
