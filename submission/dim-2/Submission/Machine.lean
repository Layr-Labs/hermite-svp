import Submission.Input
import Submission.Image
import Submission.Gauss

set_option linter.unusedSimpArgs false

namespace HermiteSVP.GaussMachine
open Riscv RiscvZkvm.Rv64 RiscvCandidate Starter Gauss

abbrev word := BitVec.ofInt 64

structure Registers (pair : Pair) (state : State) : Prop where
  ux : state.getReg .x8 = word pair.u.x
  uy : state.getReg .x9 = word pair.u.y
  vx : state.getReg .x18 = word pair.v.x
  vy : state.getReg .x19 = word pair.v.y

structure Preserved (before after : State) : Prop where
  memory : after.getMem = before.getMem
  output : after.getReg .x11 = before.getReg .x11

theorem Preserved.refl (state : State) : Preserved state state := ⟨rfl, rfl⟩
theorem Preserved.trans {a b c : State} (ab : Preserved a b) (bc : Preserved b c) :
    Preserved a c := ⟨bc.memory.trans ab.memory, bc.output.trans ab.output⟩

private theorem reg_write (s : State) (rd r : Reg) (v : Word) :
    (s.setReg rd v).getReg r = if r = .x0 then 0 else if rd = r then v else s.getReg r := by
  cases rd <;> cases r <;> rfl
attribute [local simp] reg_write

private theorem zero_reg (s : State) : s.getReg .x0 = 0 := rfl
attribute [local simp] zero_reg

private theorem word_add (a b : Int) : word a + word b = word (a+b) := (BitVec.ofInt_add ..).symm
private theorem word_mul (a b : Int) : word a * word b = word (a*b) := (BitVec.ofInt_mul ..).symm
private theorem word_neg (a : Int) : -word a = word (-a) := BitVec.ofInt_neg.symm
private theorem word_sub (a b : Int) : word a - word b = word (a-b) := by
  rw [BitVec.sub_eq_add_neg, word_neg, word_add, sub_eq_add_neg]
attribute [local simp] word_add word_mul word_neg word_sub

private theorem step_6 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1018) :
    GuardedRuns regions image s (execInstrBr s (.MUL .x5 .x8 .x8)) 1 2 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 6 (.base (.MUL .x5 .x8 .x8)) (by decide) pc (by rfl)) rfl rfl

private theorem step_7 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x101c) :
    GuardedRuns regions image s (execInstrBr s (.MUL .x6 .x9 .x9)) 1 2 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 7 (.base (.MUL .x6 .x9 .x9)) (by decide) pc (by rfl)) rfl rfl

private theorem step_8 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1020) :
    GuardedRuns regions image s (execInstrBr s (.ADD .x5 .x5 .x6)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 8 (.base (.ADD .x5 .x5 .x6)) (by decide) pc (by rfl)) rfl rfl

private theorem step_9 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1024) :
    GuardedRuns regions image s (execInstrBr s (.MUL .x6 .x18 .x18)) 1 2 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 9 (.base (.MUL .x6 .x18 .x18)) (by decide) pc (by rfl)) rfl rfl

private theorem step_10 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1028) :
    GuardedRuns regions image s (execInstrBr s (.MUL .x7 .x19 .x19)) 1 2 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 10 (.base (.MUL .x7 .x19 .x19)) (by decide) pc (by rfl)) rfl rfl

private theorem step_11 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x102c) :
    GuardedRuns regions image s (execInstrBr s (.ADD .x6 .x6 .x7)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 11 (.base (.ADD .x6 .x6 .x7)) (by decide) pc (by rfl)) rfl rfl

private theorem step_12 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1030) :
    GuardedRuns regions image s (execInstrBr s (.BGEU .x6 .x5 40)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 12 (.base (.BGEU .x6 .x5 40)) (by decide) pc (by rfl)) rfl rfl

private theorem step_13 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1034) :
    GuardedRuns regions image s (execInstrBr s (.ADDI .x7 .x8 0)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 13 (.base (.ADDI .x7 .x8 0)) (by decide) pc (by rfl)) rfl rfl

private theorem step_14 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1038) :
    GuardedRuns regions image s (execInstrBr s (.ADDI .x8 .x18 0)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 14 (.base (.ADDI .x8 .x18 0)) (by decide) pc (by rfl)) rfl rfl

private theorem step_15 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x103c) :
    GuardedRuns regions image s (execInstrBr s (.ADDI .x18 .x7 0)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 15 (.base (.ADDI .x18 .x7 0)) (by decide) pc (by rfl)) rfl rfl

private theorem step_16 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1040) :
    GuardedRuns regions image s (execInstrBr s (.ADDI .x7 .x9 0)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 16 (.base (.ADDI .x7 .x9 0)) (by decide) pc (by rfl)) rfl rfl

private theorem step_17 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1044) :
    GuardedRuns regions image s (execInstrBr s (.ADDI .x9 .x19 0)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 17 (.base (.ADDI .x9 .x19 0)) (by decide) pc (by rfl)) rfl rfl

private theorem step_18 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1048) :
    GuardedRuns regions image s (execInstrBr s (.ADDI .x19 .x7 0)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 18 (.base (.ADDI .x19 .x7 0)) (by decide) pc (by rfl)) rfl rfl

private theorem step_19 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x104c) :
    GuardedRuns regions image s (execInstrBr s (.ADDI .x7 .x5 0)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 19 (.base (.ADDI .x7 .x5 0)) (by decide) pc (by rfl)) rfl rfl

private theorem step_20 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1050) :
    GuardedRuns regions image s (execInstrBr s (.ADDI .x5 .x6 0)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 20 (.base (.ADDI .x5 .x6 0)) (by decide) pc (by rfl)) rfl rfl

private theorem step_21 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1054) :
    GuardedRuns regions image s (execInstrBr s (.ADDI .x6 .x7 0)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 21 (.base (.ADDI .x6 .x7 0)) (by decide) pc (by rfl)) rfl rfl

private theorem step_22 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1058) :
    GuardedRuns regions image s (execInstrBr s (.MUL .x7 .x8 .x18)) 1 2 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 22 (.base (.MUL .x7 .x8 .x18)) (by decide) pc (by rfl)) rfl rfl

private theorem step_23 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x105c) :
    GuardedRuns regions image s (execInstrBr s (.MUL .x28 .x9 .x19)) 1 2 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 23 (.base (.MUL .x28 .x9 .x19)) (by decide) pc (by rfl)) rfl rfl

private theorem step_24 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1060) :
    GuardedRuns regions image s (execInstrBr s (.ADD .x7 .x7 .x28)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 24 (.base (.ADD .x7 .x7 .x28)) (by decide) pc (by rfl)) rfl rfl

private theorem step_25 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1064) :
    GuardedRuns regions image s (execInstrBr s (.BGE .x7 .x0 16)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 25 (.base (.BGE .x7 .x0 16)) (by decide) pc (by rfl)) rfl rfl

private theorem step_26 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1068) :
    GuardedRuns regions image s (execInstrBr s (.SUB .x18 .x0 .x18)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 26 (.base (.SUB .x18 .x0 .x18)) (by decide) pc (by rfl)) rfl rfl

private theorem step_27 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x106c) :
    GuardedRuns regions image s (execInstrBr s (.SUB .x19 .x0 .x19)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 27 (.base (.SUB .x19 .x0 .x19)) (by decide) pc (by rfl)) rfl rfl

private theorem step_28 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1070) :
    GuardedRuns regions image s (execInstrBr s (.SUB .x7 .x0 .x7)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 28 (.base (.SUB .x7 .x0 .x7)) (by decide) pc (by rfl)) rfl rfl

private theorem step_29 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1074) :
    GuardedRuns regions image s (execInstrBr s (.SLLI .x28 .x7 1)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 29 (.base (.SLLI .x28 .x7 1)) (by decide) pc (by rfl)) rfl rfl

private theorem step_30 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1078) :
    GuardedRuns regions image s (execInstrBr s (.BGEU .x5 .x28 36)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 30 (.base (.BGEU .x5 .x28 36)) (by decide) pc (by rfl)) rfl rfl

private theorem step_31 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x107c) :
    GuardedRuns regions image s (execInstrBr s (.SRLI .x28 .x5 1)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 31 (.base (.SRLI .x28 .x5 1)) (by decide) pc (by rfl)) rfl rfl

private theorem step_32 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1080) :
    GuardedRuns regions image s (execInstrBr s (.ADD .x28 .x7 .x28)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 32 (.base (.ADD .x28 .x7 .x28)) (by decide) pc (by rfl)) rfl rfl

private theorem step_33 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1084) :
    GuardedRuns regions image s (execInstrBr s (.DIVU .x28 .x28 .x5)) 1 4 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 33 (.base (.DIVU .x28 .x28 .x5)) (by decide) pc (by rfl)) rfl rfl

private theorem step_34 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1088) :
    GuardedRuns regions image s (execInstrBr s (.MUL .x29 .x28 .x8)) 1 2 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 34 (.base (.MUL .x29 .x28 .x8)) (by decide) pc (by rfl)) rfl rfl

private theorem step_35 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x108c) :
    GuardedRuns regions image s (execInstrBr s (.SUB .x18 .x18 .x29)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 35 (.base (.SUB .x18 .x18 .x29)) (by decide) pc (by rfl)) rfl rfl

private theorem step_36 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1090) :
    GuardedRuns regions image s (execInstrBr s (.MUL .x29 .x28 .x9)) 1 2 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 36 (.base (.MUL .x29 .x28 .x9)) (by decide) pc (by rfl)) rfl rfl

private theorem step_37 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1094) :
    GuardedRuns regions image s (execInstrBr s (.SUB .x19 .x19 .x29)) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 37 (.base (.SUB .x19 .x19 .x29)) (by decide) pc (by rfl)) rfl rfl

private theorem step_38 (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1098) :
    GuardedRuns regions image s (execInstrBr s (.JAL .x0 (-128))) 1 1 := by
  exact GuardedRuns.ordinary
    (fetch_of_code image s 38 (.base (.JAL .x0 (-128))) (by decide) pc (by rfl)) rfl rfl

private def normsExec (s : State) : State :=
  let s := execInstrBr s (.MUL .x5 .x8 .x8)
  let s := execInstrBr s (.MUL .x6 .x9 .x9)
  let s := execInstrBr s (.ADD .x5 .x5 .x6)
  let s := execInstrBr s (.MUL .x6 .x18 .x18)
  let s := execInstrBr s (.MUL .x7 .x19 .x19)
  let s := execInstrBr s (.ADD .x6 .x6 .x7)
  s

private theorem normsRuns (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1018) :
    GuardedRuns regions image s (normsExec s) 6 10 := by
  let s1 := execInstrBr s (.MUL .x5 .x8 .x8)
  have h1 := step_6 s regions pc
  have pc1 : s1.pc = 0x101c := by
    change s.pc + 4 = _
    rw [pc]
    rfl
  let s2 := execInstrBr s1 (.MUL .x6 .x9 .x9)
  have h2 := step_7 s1 regions pc1
  have pc2 : s2.pc = 0x1020 := by
    change s1.pc + 4 = _
    rw [pc1]
    rfl
  let s3 := execInstrBr s2 (.ADD .x5 .x5 .x6)
  have h3 := step_8 s2 regions pc2
  have pc3 : s3.pc = 0x1024 := by
    change s2.pc + 4 = _
    rw [pc2]
    rfl
  let s4 := execInstrBr s3 (.MUL .x6 .x18 .x18)
  have h4 := step_9 s3 regions pc3
  have pc4 : s4.pc = 0x1028 := by
    change s3.pc + 4 = _
    rw [pc3]
    rfl
  let s5 := execInstrBr s4 (.MUL .x7 .x19 .x19)
  have h5 := step_10 s4 regions pc4
  have pc5 : s5.pc = 0x102c := by
    change s4.pc + 4 = _
    rw [pc4]
    rfl
  let s6 := execInstrBr s5 (.ADD .x6 .x6 .x7)
  have h6 := step_11 s5 regions pc5
  exact (((((h1.thenDo h2).thenDo h3).thenDo h4).thenDo h5).thenDo h6)

private theorem normsPreserved (s : State) : Preserved s (normsExec s) := by
  constructor
  · funext address; simp [normsExec, execInstrBr]
  · simp [normsExec, execInstrBr, signExtend12]

private theorem normsPC (s : State) (pc : s.pc = 0x1018) :
    (normsExec s).pc = 0x1030 := by
  simp [normsExec, execInstrBr, MachineState.setPC, pc] <;> rfl

private def swapExec (s : State) : State :=
  let s := execInstrBr s (.ADDI .x7 .x8 0)
  let s := execInstrBr s (.ADDI .x8 .x18 0)
  let s := execInstrBr s (.ADDI .x18 .x7 0)
  let s := execInstrBr s (.ADDI .x7 .x9 0)
  let s := execInstrBr s (.ADDI .x9 .x19 0)
  let s := execInstrBr s (.ADDI .x19 .x7 0)
  let s := execInstrBr s (.ADDI .x7 .x5 0)
  let s := execInstrBr s (.ADDI .x5 .x6 0)
  let s := execInstrBr s (.ADDI .x6 .x7 0)
  s

private theorem swapRuns (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1034) :
    GuardedRuns regions image s (swapExec s) 9 9 := by
  let s1 := execInstrBr s (.ADDI .x7 .x8 0)
  have h1 := step_13 s regions pc
  have pc1 : s1.pc = 0x1038 := by
    change s.pc + 4 = _
    rw [pc]
    rfl
  let s2 := execInstrBr s1 (.ADDI .x8 .x18 0)
  have h2 := step_14 s1 regions pc1
  have pc2 : s2.pc = 0x103c := by
    change s1.pc + 4 = _
    rw [pc1]
    rfl
  let s3 := execInstrBr s2 (.ADDI .x18 .x7 0)
  have h3 := step_15 s2 regions pc2
  have pc3 : s3.pc = 0x1040 := by
    change s2.pc + 4 = _
    rw [pc2]
    rfl
  let s4 := execInstrBr s3 (.ADDI .x7 .x9 0)
  have h4 := step_16 s3 regions pc3
  have pc4 : s4.pc = 0x1044 := by
    change s3.pc + 4 = _
    rw [pc3]
    rfl
  let s5 := execInstrBr s4 (.ADDI .x9 .x19 0)
  have h5 := step_17 s4 regions pc4
  have pc5 : s5.pc = 0x1048 := by
    change s4.pc + 4 = _
    rw [pc4]
    rfl
  let s6 := execInstrBr s5 (.ADDI .x19 .x7 0)
  have h6 := step_18 s5 regions pc5
  have pc6 : s6.pc = 0x104c := by
    change s5.pc + 4 = _
    rw [pc5]
    rfl
  let s7 := execInstrBr s6 (.ADDI .x7 .x5 0)
  have h7 := step_19 s6 regions pc6
  have pc7 : s7.pc = 0x1050 := by
    change s6.pc + 4 = _
    rw [pc6]
    rfl
  let s8 := execInstrBr s7 (.ADDI .x5 .x6 0)
  have h8 := step_20 s7 regions pc7
  have pc8 : s8.pc = 0x1054 := by
    change s7.pc + 4 = _
    rw [pc7]
    rfl
  let s9 := execInstrBr s8 (.ADDI .x6 .x7 0)
  have h9 := step_21 s8 regions pc8
  exact ((((((((h1.thenDo h2).thenDo h3).thenDo h4).thenDo h5).thenDo h6).thenDo h7).thenDo h8).thenDo h9)

private theorem swapPreserved (s : State) : Preserved s (swapExec s) := by
  constructor
  · funext address; simp [swapExec, execInstrBr]
  · simp [swapExec, execInstrBr, signExtend12]

private theorem swapPC (s : State) (pc : s.pc = 0x1034) :
    (swapExec s).pc = 0x1058 := by
  simp [swapExec, execInstrBr, MachineState.setPC, pc] <;> rfl

private def dotExec (s : State) : State :=
  let s := execInstrBr s (.MUL .x7 .x8 .x18)
  let s := execInstrBr s (.MUL .x28 .x9 .x19)
  let s := execInstrBr s (.ADD .x7 .x7 .x28)
  s

private theorem dotRuns (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1058) :
    GuardedRuns regions image s (dotExec s) 3 5 := by
  let s1 := execInstrBr s (.MUL .x7 .x8 .x18)
  have h1 := step_22 s regions pc
  have pc1 : s1.pc = 0x105c := by
    change s.pc + 4 = _
    rw [pc]
    rfl
  let s2 := execInstrBr s1 (.MUL .x28 .x9 .x19)
  have h2 := step_23 s1 regions pc1
  have pc2 : s2.pc = 0x1060 := by
    change s1.pc + 4 = _
    rw [pc1]
    rfl
  let s3 := execInstrBr s2 (.ADD .x7 .x7 .x28)
  have h3 := step_24 s2 regions pc2
  exact ((h1.thenDo h2).thenDo h3)

private theorem dotPreserved (s : State) : Preserved s (dotExec s) := by
  constructor
  · funext address; simp [dotExec, execInstrBr]
  · simp [dotExec, execInstrBr, signExtend12]

private theorem dotPC (s : State) (pc : s.pc = 0x1058) :
    (dotExec s).pc = 0x1064 := by
  simp [dotExec, execInstrBr, MachineState.setPC, pc] <;> rfl

private def flipExec (s : State) : State :=
  let s := execInstrBr s (.SUB .x18 .x0 .x18)
  let s := execInstrBr s (.SUB .x19 .x0 .x19)
  let s := execInstrBr s (.SUB .x7 .x0 .x7)
  s

private theorem flipRuns (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1068) :
    GuardedRuns regions image s (flipExec s) 3 3 := by
  let s1 := execInstrBr s (.SUB .x18 .x0 .x18)
  have h1 := step_26 s regions pc
  have pc1 : s1.pc = 0x106c := by
    change s.pc + 4 = _
    rw [pc]
    rfl
  let s2 := execInstrBr s1 (.SUB .x19 .x0 .x19)
  have h2 := step_27 s1 regions pc1
  have pc2 : s2.pc = 0x1070 := by
    change s1.pc + 4 = _
    rw [pc1]
    rfl
  let s3 := execInstrBr s2 (.SUB .x7 .x0 .x7)
  have h3 := step_28 s2 regions pc2
  exact ((h1.thenDo h2).thenDo h3)

private theorem flipPreserved (s : State) : Preserved s (flipExec s) := by
  constructor
  · funext address; simp [flipExec, execInstrBr]
  · simp [flipExec, execInstrBr, signExtend12]

private theorem flipPC (s : State) (pc : s.pc = 0x1068) :
    (flipExec s).pc = 0x1074 := by
  simp [flipExec, execInstrBr, MachineState.setPC, pc] <;> rfl

private def doubleExec (s : State) : State :=
  let s := execInstrBr s (.SLLI .x28 .x7 1)
  s

private theorem doubleRuns (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1074) :
    GuardedRuns regions image s (doubleExec s) 1 1 := by
  let s1 := execInstrBr s (.SLLI .x28 .x7 1)
  have h1 := step_29 s regions pc
  exact h1

private theorem doublePreserved (s : State) : Preserved s (doubleExec s) := by
  constructor
  · funext address; simp [doubleExec, execInstrBr]
  · simp [doubleExec, execInstrBr, signExtend12]

private theorem doublePC (s : State) (pc : s.pc = 0x1074) :
    (doubleExec s).pc = 0x1078 := by
  simp [doubleExec, execInstrBr, MachineState.setPC, pc] <;> rfl

private def reduceExec (s : State) : State :=
  let s := execInstrBr s (.SRLI .x28 .x5 1)
  let s := execInstrBr s (.ADD .x28 .x7 .x28)
  let s := execInstrBr s (.DIVU .x28 .x28 .x5)
  let s := execInstrBr s (.MUL .x29 .x28 .x8)
  let s := execInstrBr s (.SUB .x18 .x18 .x29)
  let s := execInstrBr s (.MUL .x29 .x28 .x9)
  let s := execInstrBr s (.SUB .x19 .x19 .x29)
  let s := execInstrBr s (.JAL .x0 (-128))
  s

private theorem reduceRuns (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x107c) :
    GuardedRuns regions image s (reduceExec s) 8 13 := by
  let s1 := execInstrBr s (.SRLI .x28 .x5 1)
  have h1 := step_31 s regions pc
  have pc1 : s1.pc = 0x1080 := by
    change s.pc + 4 = _
    rw [pc]
    rfl
  let s2 := execInstrBr s1 (.ADD .x28 .x7 .x28)
  have h2 := step_32 s1 regions pc1
  have pc2 : s2.pc = 0x1084 := by
    change s1.pc + 4 = _
    rw [pc1]
    rfl
  let s3 := execInstrBr s2 (.DIVU .x28 .x28 .x5)
  have h3 := step_33 s2 regions pc2
  have pc3 : s3.pc = 0x1088 := by
    change s2.pc + 4 = _
    rw [pc2]
    rfl
  let s4 := execInstrBr s3 (.MUL .x29 .x28 .x8)
  have h4 := step_34 s3 regions pc3
  have pc4 : s4.pc = 0x108c := by
    change s3.pc + 4 = _
    rw [pc3]
    rfl
  let s5 := execInstrBr s4 (.SUB .x18 .x18 .x29)
  have h5 := step_35 s4 regions pc4
  have pc5 : s5.pc = 0x1090 := by
    change s4.pc + 4 = _
    rw [pc4]
    rfl
  let s6 := execInstrBr s5 (.MUL .x29 .x28 .x9)
  have h6 := step_36 s5 regions pc5
  have pc6 : s6.pc = 0x1094 := by
    change s5.pc + 4 = _
    rw [pc5]
    rfl
  let s7 := execInstrBr s6 (.SUB .x19 .x19 .x29)
  have h7 := step_37 s6 regions pc6
  have pc7 : s7.pc = 0x1098 := by
    change s6.pc + 4 = _
    rw [pc6]
    rfl
  let s8 := execInstrBr s7 (.JAL .x0 (-128))
  have h8 := step_38 s7 regions pc7
  exact (((((((h1.thenDo h2).thenDo h3).thenDo h4).thenDo h5).thenDo h6).thenDo h7).thenDo h8)

private theorem reducePreserved (s : State) : Preserved s (reduceExec s) := by
  constructor
  · funext address; simp [reduceExec, execInstrBr]
  · simp [reduceExec, execInstrBr, signExtend12]

private theorem reducePC (s : State) (pc : s.pc = 0x107c) :
    (reduceExec s).pc = 0x1018 := by
  simp [reduceExec, execInstrBr, MachineState.setPC, pc] <;> rfl

private structure Norms (pair : Pair) (state : State) extends Registers pair state : Prop where
  nu : state.getReg .x5 = word (norm pair.u)
  nv : state.getReg .x6 = word (norm pair.v)

private structure Core (pair : Pair) (state : State) extends Registers pair state : Prop where
  nu : state.getReg .x5 = word (norm pair.u)
  dot : state.getReg .x7 = word (dot pair.u pair.v)

private theorem normsRegs (s : State) (pair : Pair) (regs : Registers pair s) :
    Norms pair (normsExec s) := by
  constructor
  · constructor <;> simp [normsExec, execInstrBr, regs.ux, regs.uy, regs.vx, regs.vy]
  · simp [normsExec, execInstrBr, regs.ux, regs.uy, Gauss.norm, pow_two]
  · simp [normsExec, execInstrBr, regs.vx, regs.vy, Gauss.norm, pow_two]

private theorem branch_reg (s : State) (r a b : Reg) (offset : BitVec 13) :
    (execInstrBr s (.BGEU a b offset)).getReg r = s.getReg r := by
  dsimp [execInstrBr]; split <;> simp
private theorem signed_branch_reg (s : State) (r a b : Reg) (offset : BitVec 13) :
    (execInstrBr s (.BGE a b offset)).getReg r = s.getReg r := by
  dsimp [execInstrBr]; split <;> simp
private theorem branch_mem (s : State) (a b : Reg) (offset : BitVec 13) (address : Word) :
    (execInstrBr s (.BGEU a b offset)).getMem address = s.getMem address := by
  dsimp [execInstrBr]; split <;> simp
private theorem signed_branch_mem (s : State) (a b : Reg) (offset : BitVec 13) (address : Word) :
    (execInstrBr s (.BGE a b offset)).getMem address = s.getMem address := by
  dsimp [execInstrBr]; split <;> simp
attribute [local simp] branch_reg signed_branch_reg branch_mem signed_branch_mem

private theorem ult_words (x y : Int) (hx : 0 ≤ x) (hx' : x < 2^36)
    (hy : 0 ≤ y) (hy' : y < 2^36) :
    (word x).ult (word y) = decide (x < y) := by
  rw [BitVec.ult_eq_decide]
  have a := unsigned_word_exact x hx hx'
  have b := unsigned_word_exact y hy hy'
  have eqv : (word x).toNat < (word y).toNat ↔ x < y := by
    dsimp only [word] at *
    omega
  exact decide_eq_decide.mpr eqv

private theorem slt_word_zero (x : Int) (hx : -(2^36) < x) (hx' : x < 2^36) :
    (word x).slt 0#64 = decide (x < 0) := by
  simp [BitVec.slt, signed_word_exact x hx hx']

private theorem sortBlock (s : State) (regions : MemoryRegions) (pair : Pair)
    (pc : s.pc = 0x1018) (regs : Registers pair s) (bounded : Bounded pair) :
    ∃ t steps cycles, GuardedRuns regions image s t steps cycles ∧
      steps ≤ cycles ∧ cycles ≤ 20 ∧ t.pc = 0x1058 ∧
      Norms (sorted pair) t ∧ Preserved s t := by
  let a := normsExec s
  have apc : a.pc = 0x1030 := normsPC s pc
  have ar : Norms pair a := normsRegs s pair regs
  have bounds := norm_bounds pair bounded
  have branch : BitVec.ult (a.getReg .x6) (a.getReg .x5) =
      decide (Gauss.norm pair.v < Gauss.norm pair.u) := by
    rw [ar.nv, ar.nu]
    exact ult_words _ _ bounds.2.2.1 bounds.2.2.2 bounds.1 bounds.2.1
  let b := execInstrBr a (.BGEU .x6 .x5 40)
  have run := (normsRuns s regions pc).thenDo (step_12 a regions apc)
  have br : Norms pair b := by
    constructor
    · constructor <;> simp [b, ar.ux, ar.uy, ar.vx, ar.vy]
    · simpa [b] using ar.nu
    · simpa [b] using ar.nv
  have preserved : Preserved s b := (normsPreserved s).trans (by
    constructor
    · funext address; simp [b] <;> rfl
    · simp [b] <;> rfl)
  by_cases order : Gauss.norm pair.v < Gauss.norm pair.u
  · have bpc : b.pc = 0x1034 := by simp [b, execInstrBr, branch, order, apc, MachineState.setPC]
    refine ⟨swapExec b, 16, 20, run.thenDo (swapRuns b regions bpc), by decide,
      by decide, swapPC b bpc, ?_, preserved.trans (swapPreserved b)⟩
    have sorted_eq : sorted pair = swap pair := by simp [sorted, order]
    rw [sorted_eq]
    constructor
    · constructor <;> simp [swapExec, execInstrBr, signExtend12, swap, br.ux, br.uy, br.vx, br.vy]
    · simp [swapExec, execInstrBr, signExtend12, swap, br.nv]
    · simp [swapExec, execInstrBr, signExtend12, swap, br.nu]
  · have bpc : b.pc = 0x1058 := by simp [b, execInstrBr, branch, order, apc, MachineState.setPC]; rfl
    exact ⟨b, 7, 11, run, by decide, by decide, bpc, by simpa [sorted, order] using br, preserved⟩

private theorem dotRegs (s : State) (pair : Pair) (regs : Norms pair s) :
    Core pair (dotExec s) := by
  constructor
  · constructor <;> simp [dotExec, execInstrBr, regs.ux, regs.uy, regs.vx, regs.vy]
  · simp [dotExec, execInstrBr, regs.nu]
  · simp [dotExec, execInstrBr, regs.ux, regs.uy, regs.vx, regs.vy, Gauss.dot]

private theorem signBlock (s : State) (regions : MemoryRegions) (pair : Pair)
    (pc : s.pc = 0x1058) (regs : Norms pair s) (bounded : Bounded pair) :
    ∃ t steps cycles, GuardedRuns regions image s t steps cycles ∧
      steps ≤ cycles ∧ cycles ≤ 9 ∧ t.pc = 0x1074 ∧
      Core (if Gauss.dot pair.u pair.v < 0 then flip pair else pair) t ∧ Preserved s t := by
  let a := dotExec s
  have apc : a.pc = 0x1064 := dotPC s pc
  have ar : Core pair a := dotRegs s pair regs
  have bounds := dot_word_bound pair bounded
  have branch : BitVec.slt (a.getReg .x7) 0#64 =
      decide (Gauss.dot pair.u pair.v < 0) := by
    rw [ar.dot]
    exact slt_word_zero _ bounds.1 bounds.2
  let b := execInstrBr a (.BGE .x7 .x0 16)
  have run := (dotRuns s regions pc).thenDo (step_25 a regions apc)
  have br : Core pair b := by
    constructor
    · constructor <;> simp [b, ar.ux, ar.uy, ar.vx, ar.vy]
    · simpa [b] using ar.nu
    · simpa [b] using ar.dot
  have preserved : Preserved s b := (dotPreserved s).trans (by
    constructor
    · funext address; simp [b] <;> rfl
    · simp [b] <;> rfl)
  by_cases negative : Gauss.dot pair.u pair.v < 0
  · have bpc : b.pc = 0x1068 := by simp [b, execInstrBr, branch, negative, apc, MachineState.setPC]
    refine ⟨flipExec b, 7, 9, run.thenDo (flipRuns b regions bpc), by decide,
      by decide, flipPC b bpc, ?_, preserved.trans (flipPreserved b)⟩
    rw [if_pos negative]
    constructor
    · constructor <;> simp [flipExec, execInstrBr, Gauss.flip, Gauss.neg, br.ux, br.uy, br.vx, br.vy]
    · simp [flipExec, execInstrBr, Gauss.flip, br.nu]
    · simp [flipExec, execInstrBr, Gauss.flip, dot_neg, br.dot]
  · have bpc : b.pc = 0x1074 := by simp [b, execInstrBr, branch, negative, apc, MachineState.setPC]; rfl
    exact ⟨b, 4, 6, run, by decide, by decide, bpc, by simpa [negative] using br, preserved⟩

private theorem normalizeBlock (s : State) (regions : MemoryRegions) (pair : Pair)
    (pc : s.pc = 0x1018) (regs : Registers pair s) (bounded : Bounded pair) :
    ∃ t steps cycles, GuardedRuns regions image s t steps cycles ∧
      steps ≤ cycles ∧ cycles ≤ 29 ∧ t.pc = 0x1074 ∧
      Core (normalize pair) t ∧ Preserved s t := by
  obtain ⟨a, as_, ac, arun, acost, amax, apc, aregs, apres⟩ := sortBlock s regions pair pc regs bounded
  have abounded : Bounded (sorted pair) := by
    unfold sorted
    split
    · simpa [Bounded, total_swap] using bounded
    · exact bounded
  obtain ⟨b, bs, bc, brun, bcost, bmax, bpc, bregs, bpres⟩ := signBlock a regions (sorted pair) apc aregs abounded
  exact ⟨b, as_+bs, ac+bc, arun.thenDo brun, by omega, by omega, bpc, bregs, apres.trans bpres⟩

private theorem word_half (x : Int) (lo : 0 ≤ x) (hi : x < 2^36) :
    word x >>> 1 = word (x / 2) := by
  have halfLo : 0 ≤ x / 2 := by omega
  have halfHi : x / 2 < 2^36 := by omega
  have a := unsigned_word_exact x lo hi
  have b := unsigned_word_exact (x / 2) halfLo halfHi
  apply BitVec.eq_of_toNat_eq
  apply Int.ofNat_inj.mp
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  norm_num only [pow_one, Int.natCast_ediv, Int.cast_ofNat_Int]
  rw [a, b]

private theorem word_div (x y : Int) (lo : 0 ≤ x) (hi : x < 2^36)
    (positive : 0 < y) (upper : y < 2^36) :
    rv64_divu (word x) (word y) = word (x / y) := by
  have divLo : 0 ≤ x / y := Int.ediv_nonneg lo positive.le
  have divHi : x / y < 2^36 := lt_of_le_of_lt (Int.ediv_le_self y lo) hi
  have a := unsigned_word_exact x lo hi
  have b := unsigned_word_exact y positive.le upper
  have c := unsigned_word_exact (x/y) divLo divHi
  have nonzero : word y ≠ 0#64 := by
    intro eq
    have := congrArg BitVec.toNat eq
    change (word y).toNat = 0 at this
    dsimp only [word] at *
    omega
  simp only [rv64_divu, beq_iff_eq, nonzero, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  apply Int.ofNat_inj.mp
  rw [BitVec.toNat_udiv, Int.natCast_ediv, a, b, c]

private theorem word_double (x : Int) : word x <<< 1 = word (2*x) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word x * word 2 = word (2*x)
  rw [word_mul, mul_comm]

private theorem checkBlock (s : State) (regions : MemoryRegions) (pair : Pair)
    (pc : s.pc = 0x1074) (regs : Core pair s) (bounded : Bounded pair)
    (angle : 0 ≤ Gauss.dot pair.u pair.v) :
    ∃ t, GuardedRuns regions image s t 2 2 ∧
      t.pc = (if finished pair then 0x109c else 0x107c) ∧
      Core pair t ∧ Preserved s t := by
  let a := doubleExec s
  have apc : a.pc = 0x1078 := doublePC s pc
  have norms := norm_bounds pair bounded
  have dots := dot_bounds pair
  have doubleLo : 0 ≤ 2 * Gauss.dot pair.u pair.v := by omega
  have doubleHi : 2 * Gauss.dot pair.u pair.v < 2^36 := lt_of_le_of_lt dots.2 bounded
  have ar : Core pair a := by
    constructor
    · constructor <;> simp [a, doubleExec, execInstrBr, regs.ux, regs.uy, regs.vx, regs.vy]
    · simp [a, doubleExec, execInstrBr, regs.nu]
    · simp [a, doubleExec, execInstrBr, regs.dot]
  have doubleReg : a.getReg .x28 = word (2*Gauss.dot pair.u pair.v) := by
    simp [a, doubleExec, execInstrBr, regs.dot, word_double]
  have branch : BitVec.ult (a.getReg .x5) (a.getReg .x28) =
      decide (Gauss.norm pair.u < 2*Gauss.dot pair.u pair.v) := by
    rw [ar.nu, doubleReg]
    exact ult_words _ _ norms.1 norms.2.1 doubleLo doubleHi
  let b := execInstrBr a (.BGEU .x5 .x28 36)
  refine ⟨b, (doubleRuns s regions pc).thenDo (step_30 a regions apc), ?_, ?_, ?_⟩
  · by_cases done : finished pair
    · have cmp : ¬Gauss.norm pair.u < 2*Gauss.dot pair.u pair.v := by unfold finished at done; omega
      simp [b, execInstrBr, branch, cmp, done, apc, MachineState.setPC] <;> rfl
    · have cmp : Gauss.norm pair.u < 2*Gauss.dot pair.u pair.v := by unfold finished at done; omega
      simp [b, execInstrBr, branch, cmp, done, apc, MachineState.setPC]
  · constructor
    · constructor <;> simp [b, ar.ux, ar.uy, ar.vx, ar.vy]
    · simpa [b] using ar.nu
    · simpa [b] using ar.dot
  · exact (doublePreserved s).trans (by
      constructor
      · funext address; simp [b] <;> rfl
      · simp [b] <;> rfl)

private theorem reduceRegs (s : State) (pair : Pair) (regs : Core pair s)
    (bounded : Bounded pair) (nonzero : det pair ≠ 0)
    (angle : 0 ≤ Gauss.dot pair.u pair.v) :
    Registers (reduce pair) (reduceExec s) := by
  have norms := norm_bounds pair bounded
  have pos := norm_pos pair nonzero
  have numerator := numerator_bound pair bounded angle
  have half : word (Gauss.norm pair.u) >>> 1 = word (Gauss.norm pair.u / 2) :=
    word_half _ norms.1 norms.2.1
  have division : rv64_divu (word (Gauss.dot pair.u pair.v + Gauss.norm pair.u / 2))
      (word (Gauss.norm pair.u)) = word (quotient pair) :=
    word_div _ _ numerator.1 numerator.2 pos norms.2.1
  constructor <;>
    simp [reduceExec, execInstrBr, regs.ux, regs.uy, regs.vx, regs.vy, regs.nu, regs.dot,
      half, division, reduce]

/-- Refinement of every abstract Gauss round by the exact guarded RV64 image.
The loop uses no memory and preserves the output pointer. Its cycle bound counts
actual reductions and the final normalized stop round, rather than the fuel. -/
theorem loop (fuel : Nat) (pair : Pair) (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1018) (regs : Registers pair s)
    (nonzero : det pair ≠ 0) (bounded : Bounded pair) (enough : measure pair ≤ fuel) :
    ∃ t steps cycles, GuardedRuns regions image s t steps cycles ∧
      steps ≤ cycles ∧ cycles ≤ 44 * rounds fuel pair ∧
      t.pc = 0x109c ∧ Registers (runFuel fuel pair) t ∧ Preserved s t := by
  induction fuel generalizing pair s with
  | zero =>
    have pos := norm_pos pair nonzero
    have other := norm_nonneg pair.v
    unfold Gauss.measure total at enough
    omega
  | succ fuel ih =>
    let normalized := normalize pair
    have nz : det normalized ≠ 0 := normalize_det_ne pair nonzero
    have bound : Bounded normalized := normalize_bounded pair bounded
    have angle : 0 ≤ Gauss.dot normalized.u normalized.v := normalize_dot pair
    obtain ⟨a, astep, acycle, arun, acost, amax, apc, ar, apres⟩ :=
      normalizeBlock s regions pair pc regs bounded
    obtain ⟨b, brun, bpc, br, bpres⟩ := checkBlock a regions normalized apc ar bound angle
    have headRun := arun.thenDo brun
    have preserved := apres.trans bpres
    by_cases done : finished normalized
    · refine ⟨b, astep+2, acycle+2, headRun, by omega, ?_, ?_, ?_, preserved⟩
      · simpa only [rounds, show normalize pair = normalized from rfl, if_pos done] using
          (show acycle + 2 ≤ 44 * 1 by omega)
      · simpa only [if_pos done] using bpc
      · simpa only [runFuel, show normalize pair = normalized from rfl, if_pos done] using br.toRegisters
    · have bstart : b.pc = 0x107c := by simpa only [if_neg done] using bpc
      let c := reduceExec b
      have cpc : c.pc = 0x1018 := reducePC b bstart
      have cr : Registers (reduce normalized) c := reduceRegs b normalized br bound nz angle
      have crun := reduceRuns b regions bstart
      have smaller := reduce_measure_lt normalized nz done
      have measure_eq : measure normalized = measure pair := normalize_measure pair
      have child_fuel : measure (reduce normalized) ≤ fuel := by omega
      have child_nonzero : det (reduce normalized) ≠ 0 := by simpa only [reduce_det] using nz
      have child_bounded : Bounded (reduce normalized) := reduce_bounded normalized nz done bound
      obtain ⟨t, tstep, tcycle, trun, tcost, tmax, tpc, tr, tpres⟩ :=
        ih (reduce normalized) c cpc cr child_nonzero child_bounded child_fuel
      refine ⟨t, (astep+2)+8+tstep, (acycle+2)+13+tcycle,
        (headRun.thenDo crun).thenDo trun, by omega, ?_, tpc, ?_,
        (preserved.trans (reducePreserved b)).trans tpres⟩
      · simp only [rounds, show normalize pair = normalized from rfl, if_neg done]
        omega
      · simpa only [runFuel, show normalize pair = normalized from rfl, if_neg done] using tr

/-- Coarser fuel bound, useful when binding a uniform prefix certificate. -/
theorem loop_fuel (fuel : Nat) (pair : Pair) (s : State) (regions : MemoryRegions)
    (pc : s.pc = 0x1018) (regs : Registers pair s)
    (nonzero : det pair ≠ 0) (bounded : Bounded pair) (enough : measure pair ≤ fuel) :
    ∃ t steps cycles, GuardedRuns regions image s t steps cycles ∧
      steps ≤ cycles ∧ cycles ≤ 44 * fuel ∧
      t.pc = 0x109c ∧ Registers (runFuel fuel pair) t ∧ Preserved s t := by
  obtain ⟨t, steps, cycles, run, costs, bound, pc, regs, preserved⟩ :=
    loop fuel pair s regions pc regs nonzero bounded enough
  have count := rounds_le_fuel fuel pair
  exact ⟨t, steps, cycles, run, costs, by omega, pc, regs, preserved⟩

end HermiteSVP.GaussMachine
