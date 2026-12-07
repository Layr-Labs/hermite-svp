import Submission.Input
import RiscvCandidate.Execution

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64

/-- Two fixed-offset loads and stores copy the column. Three instructions halt. -/
def image : Image := ⟨[
  0x00853303, -- ld x6, 8(a0)
  0x01853383, -- ld x7, 24(a0)
  0x0065b023, -- sd x6, 0(a1)
  0x0075b423, -- sd x7, 8(a1)
  0x00100293, -- addi t0, zero, 1
  0x00000513, -- addi a0, zero, 0
  0x00000073  -- ecall
], []⟩

private theorem runWords (s : State) (pc : s.pc = 0x1000)
    (src : s.getReg .x10 = 0x10000) (dst : s.getReg .x11 = 0x20000) :
    let result := execute image 7 s
    result.exit = .success ∧ result.cycles = 7 ∧
      result.state.getMem 0x20000 = s.getMem 0x10008 ∧
      result.state.getMem 0x20008 = s.getMem 0x10018 := by
  let s1 := execInstrBr s (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.LD .x7 .x10 24)
  let s3 := execInstrBr s2 (.SD .x11 .x6 0)
  let s4 := execInstrBr s3 (.SD .x11 .x7 8)
  let s5 := execInstrBr s4 (.ADDI .x5 .x0 1)
  let s6 := execInstrBr s5 (.ADDI .x10 .x0 0)
  have p1 : s1.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have p2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [p1]; rfl
  have p3 : s3.pc = 0x100c := by change s2.pc + 4 = _; rw [p2]; rfl
  have p4 : s4.pc = 0x1010 := by change s3.pc + 4 = _; rw [p3]; rfl
  have p5 : s5.pc = 0x1014 := by change s4.pc + 4 = _; rw [p4]; rfl
  have p6 : s6.pc = 0x1018 := by change s5.pc + 4 = _; rw [p5]; rfl
  have r1 : Runs image s s1 1 1 := by
    apply Runs.ordinary (fetch_of_code image s 0 (.base (.LD .x6 .x10 8)) (by decide) pc rfl)
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [src]; rfl
  have r2 : Runs image s1 s2 1 1 := by
    apply Runs.ordinary (fetch_of_code image s1 1 (.base (.LD .x7 .x10 24)) (by decide) p1 rfl)
    change (if accessValid (s.getReg .x10 + 24) 8 then some s2 else none) = _
    rw [src]; rfl
  have r3 : Runs image s2 s3 1 1 := by
    apply Runs.ordinary (fetch_of_code image s2 2 (.base (.SD .x11 .x6 0)) (by decide) p2 rfl)
    change (if accessValid (s.getReg .x11 + 0) 8 then some s3 else none) = _
    rw [dst]; rfl
  have r4 : Runs image s3 s4 1 1 := by
    apply Runs.ordinary (fetch_of_code image s3 3 (.base (.SD .x11 .x7 8)) (by decide) p3 rfl)
    change (if accessValid (s.getReg .x11 + 8) 8 then some s4 else none) = _
    rw [dst]; rfl
  have r5 : Runs image s4 s5 1 1 := Runs.ordinary
    (fetch_of_code image s4 4 (.base (.ADDI .x5 .x0 1)) (by decide) p4 rfl) rfl
  have r6 : Runs image s5 s6 1 1 := Runs.ordinary
    (fetch_of_code image s5 5 (.base (.ADDI .x10 .x0 0)) (by decide) p5 rfl) rfl
  have steps := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6
  have halt := steps.halt_success (fetch_of_code image s6 6 (.base .ECALL) (by decide) p6 rfl) rfl rfl 0
  change execute image 7 s = _ at halt
  dsimp only; rw [halt]
  refine ⟨rfl, rfl, ?_, ?_⟩ <;>
    simp [s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.getMem,
      MachineState.setReg, MachineState.setMem, MachineState.setPC, signExtend12,
      MachineState.getReg] at src dst ⊢ <;> simp_all

/-- The signed outputs at the two ABI addresses are the first basis column. -/
theorem run (basis : Basis 2) (input : RiscvDimensionInput basis) :
    let result := execute image 7 (riscvDimensionInitial image basis)
    result.exit = .success ∧ result.cycles = 7 ∧
      riscvOutputAt (riscvDimensionOutputBase 2) result.state = (fun i => basis i 0) := by
  let s := riscvDimensionInitial image basis
  obtain ⟨pc, src, dst, _⟩ := Starter.initial_registers image basis
  obtain ⟨ok, cost, a, c⟩ := runWords s pc src dst
  refine ⟨ok, cost, ?_⟩
  funext i
  have signedEq : (BitVec.ofInt 64 (basis i 0)).toInt = basis i 0 := by
    have bound := input.2 i 0
    change (basis i 0).natAbs < 4294967296 at bound
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  apply Eq.trans _ signedEq
  change (readBuffer (execute image 7 s).state (131072 + 8 * i.val) 8).toInt = _
  rw [Starter.readBuffer_word _ _ (by omega) (by have := i.isLt; omega)]
  apply congrArg BitVec.toInt
  have loaded := Starter.initial_firstColumn image basis (by decide) i
  fin_cases i
  · exact a.trans loaded
  · exact c.trans loaded

end HermiteSVP.FirstColumnCopy
