import Submission.Bounds
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter


 theorem trace3_block6 {p : Nat} (hp0 : 0 < p) (hkp : 3 ≤ p) (hp_basis : p ≤ 6)
    (basis : Basis 3) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 3 regions)
    (pcstart : s.pc = 0x1078)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 3))
    (dimstart : s.getReg .x12 = word 3)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 69241 1).mem)
    (hr1 : s.getReg .x1 = (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1)))))
    (hr18 : s.getReg .x18 = (BitVec.ofInt 64 (basis 0 0)))
    (hr19 : s.getReg .x19 = (BitVec.ofInt 64 (basis 0 1)))
    (hr20 : s.getReg .x20 = (BitVec.ofInt 64 (basis 0 2)))
    (hr21 : s.getReg .x21 = (BitVec.ofInt 64 (basis 1 0)))
    (hr22 : s.getReg .x22 = (BitVec.ofInt 64 (basis 1 1)))
    (hr23 : s.getReg .x23 = (BitVec.ofInt 64 (basis 1 2)))
    (hr24 : s.getReg .x24 = (BitVec.ofInt 64 (basis 2 0)))
    (hr25 : s.getReg .x25 = (BitVec.ofInt 64 (basis 2 1)))
    (hr26 : s.getReg .x26 = (BitVec.ofInt 64 (basis 2 2))) :
    ∃ finish, GuardedRuns regions image s finish 4 7 ∧ finish.pc = 0x1088 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 3) ∧ finish.getReg .x12 = word 3 ∧ finish.mem = (riscvDimensionInitial p image basis S 69241 1).mem ∧ finish.getReg .x1 = (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))) ∧ finish.getReg .x19 = (BitVec.ofInt 64 (basis 0 1)) ∧ finish.getReg .x20 = (BitVec.ofInt 64 (basis 0 2)) ∧ finish.getReg .x21 = (BitVec.ofInt 64 (basis 1 0)) ∧ finish.getReg .x22 = (BitVec.ofInt 64 (basis 1 1)) ∧ finish.getReg .x24 = (BitVec.ofInt 64 (basis 2 0)) ∧ finish.getReg .x25 = (BitVec.ofInt 64 (basis 2 1)) ∧ finish.getReg .x30 = ((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) := by
  let s0 := execInstrBr s ((.MUL .x30 .x18 .x1))
  have pc0 : s0.pc = 0x107c := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 3)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 3) := by
    change s.getReg .x12 = _; exact dimstart
  have q19_0 : s0.getReg .x19 = (BitVec.ofInt 64 (basis 0 1)) := by
    change s.getReg .x19 = _; exact hr19
  have q20_0 : s0.getReg .x20 = (BitVec.ofInt 64 (basis 0 2)) := by
    change s.getReg .x20 = _; exact hr20
  have q21_0 : s0.getReg .x21 = (BitVec.ofInt 64 (basis 1 0)) := by
    change s.getReg .x21 = _; exact hr21
  have q22_0 : s0.getReg .x22 = (BitVec.ofInt 64 (basis 1 1)) := by
    change s.getReg .x22 = _; exact hr22
  have q23_0 : s0.getReg .x23 = (BitVec.ofInt 64 (basis 1 2)) := by
    change s.getReg .x23 = _; exact hr23
  have q24_0 : s0.getReg .x24 = (BitVec.ofInt 64 (basis 2 0)) := by
    change s.getReg .x24 = _; exact hr24
  have q25_0 : s0.getReg .x25 = (BitVec.ofInt 64 (basis 2 1)) := by
    change s.getReg .x25 = _; exact hr25
  have q26_0 : s0.getReg .x26 = (BitVec.ofInt 64 (basis 2 2)) := by
    change s.getReg .x26 = _; exact hr26
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x30 = ((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) := by
    change s.getReg .x18  *  s.getReg .x1 = _
    rw [hr18, hr1]
  have run0 : GuardedRuns regions image s s0 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 30 (.base (.MUL .x30 .x18 .x1)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.MUL .x1 .x21 .x26))
  have pc1 : s1.pc = 0x1080 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 3)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 3) := by
    change s0.getReg .x12 = _; exact dim0
  have q19_1 : s1.getReg .x19 = (BitVec.ofInt 64 (basis 0 1)) := by
    change s0.getReg .x19 = _; exact q19_0
  have q20_1 : s1.getReg .x20 = (BitVec.ofInt 64 (basis 0 2)) := by
    change s0.getReg .x20 = _; exact q20_0
  have q21_1 : s1.getReg .x21 = (BitVec.ofInt 64 (basis 1 0)) := by
    change s0.getReg .x21 = _; exact q21_0
  have q22_1 : s1.getReg .x22 = (BitVec.ofInt 64 (basis 1 1)) := by
    change s0.getReg .x22 = _; exact q22_0
  have q23_1 : s1.getReg .x23 = (BitVec.ofInt 64 (basis 1 2)) := by
    change s0.getReg .x23 = _; exact q23_0
  have q24_1 : s1.getReg .x24 = (BitVec.ofInt 64 (basis 2 0)) := by
    change s0.getReg .x24 = _; exact q24_0
  have q25_1 : s1.getReg .x25 = (BitVec.ofInt 64 (basis 2 1)) := by
    change s0.getReg .x25 = _; exact q25_0
  have q30_1 : s1.getReg .x30 = ((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) := by
    change s0.getReg .x30 = _; exact r0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x1 = ((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) := by
    change s0.getReg .x21  *  s0.getReg .x26 = _
    rw [q21_0, q26_0]
  have run1 : GuardedRuns regions image s0 s1 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 31 (.base (.MUL .x1 .x21 .x26)) (by decide) pc0 rfl)
    · rfl
    · rfl
  let s2 := execInstrBr s1 ((.MUL .x15 .x23 .x24))
  have pc2 : s2.pc = 0x1084 := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q1_2 : s2.getReg .x1 = ((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) := by
    change s1.getReg .x1 = _; exact r1
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 3)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 3) := by
    change s1.getReg .x12 = _; exact dim1
  have q19_2 : s2.getReg .x19 = (BitVec.ofInt 64 (basis 0 1)) := by
    change s1.getReg .x19 = _; exact q19_1
  have q20_2 : s2.getReg .x20 = (BitVec.ofInt 64 (basis 0 2)) := by
    change s1.getReg .x20 = _; exact q20_1
  have q21_2 : s2.getReg .x21 = (BitVec.ofInt 64 (basis 1 0)) := by
    change s1.getReg .x21 = _; exact q21_1
  have q22_2 : s2.getReg .x22 = (BitVec.ofInt 64 (basis 1 1)) := by
    change s1.getReg .x22 = _; exact q22_1
  have q24_2 : s2.getReg .x24 = (BitVec.ofInt 64 (basis 2 0)) := by
    change s1.getReg .x24 = _; exact q24_1
  have q25_2 : s2.getReg .x25 = (BitVec.ofInt 64 (basis 2 1)) := by
    change s1.getReg .x25 = _; exact q25_1
  have q30_2 : s2.getReg .x30 = ((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) := by
    change s1.getReg .x30 = _; exact q30_1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x15 = ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0))) := by
    change s1.getReg .x23  *  s1.getReg .x24 = _
    rw [q23_1, q24_1]
  have run2 : GuardedRuns regions image s1 s2 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 32 (.base (.MUL .x15 .x23 .x24)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.SUB .x1 .x1 .x15))
  have pc3 : s3.pc = 0x1088 := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 3)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 3) := by
    change s2.getReg .x12 = _; exact dim2
  have q19_3 : s3.getReg .x19 = (BitVec.ofInt 64 (basis 0 1)) := by
    change s2.getReg .x19 = _; exact q19_2
  have q20_3 : s3.getReg .x20 = (BitVec.ofInt 64 (basis 0 2)) := by
    change s2.getReg .x20 = _; exact q20_2
  have q21_3 : s3.getReg .x21 = (BitVec.ofInt 64 (basis 1 0)) := by
    change s2.getReg .x21 = _; exact q21_2
  have q22_3 : s3.getReg .x22 = (BitVec.ofInt 64 (basis 1 1)) := by
    change s2.getReg .x22 = _; exact q22_2
  have q24_3 : s3.getReg .x24 = (BitVec.ofInt 64 (basis 2 0)) := by
    change s2.getReg .x24 = _; exact q24_2
  have q25_3 : s3.getReg .x25 = (BitVec.ofInt 64 (basis 2 1)) := by
    change s2.getReg .x25 = _; exact q25_2
  have q30_3 : s3.getReg .x30 = ((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) := by
    change s2.getReg .x30 = _; exact q30_2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x1 = (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))) := by
    change s2.getReg .x1  -  s2.getReg .x15 = _
    rw [q1_2, r2]
  have run3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 33 (.base (.SUB .x1 .x1 .x15)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 7 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 r3 q19_3 q20_3 q21_3 q22_3 q24_3 q25_3 q30_3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, r3, q19_3, q20_3, q21_3, q22_3, q24_3, q25_3, q30_3⟩


 theorem trace3_block7 {p : Nat} (hp0 : 0 < p) (hkp : 3 ≤ p) (hp_basis : p ≤ 6)
    (basis : Basis 3) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 3 regions)
    (pcstart : s.pc = 0x1088)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 3))
    (dimstart : s.getReg .x12 = word 3)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 69241 1).mem)
    (hr1 : s.getReg .x1 = (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))))
    (hr19 : s.getReg .x19 = (BitVec.ofInt 64 (basis 0 1)))
    (hr20 : s.getReg .x20 = (BitVec.ofInt 64 (basis 0 2)))
    (hr21 : s.getReg .x21 = (BitVec.ofInt 64 (basis 1 0)))
    (hr22 : s.getReg .x22 = (BitVec.ofInt 64 (basis 1 1)))
    (hr24 : s.getReg .x24 = (BitVec.ofInt 64 (basis 2 0)))
    (hr25 : s.getReg .x25 = (BitVec.ofInt 64 (basis 2 1)))
    (hr30 : s.getReg .x30 = ((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1)))))) :
    ∃ finish, GuardedRuns regions image s finish 4 7 ∧ finish.pc = 0x1098 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 3) ∧ finish.getReg .x12 = word 3 ∧ finish.mem = (riscvDimensionInitial p image basis S 69241 1).mem ∧ finish.getReg .x1 = ((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 1))) ∧ finish.getReg .x15 = ((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 0))) ∧ finish.getReg .x20 = (BitVec.ofInt 64 (basis 0 2)) ∧ finish.getReg .x30 = (((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) - ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))))) := by
  let s0 := execInstrBr s ((.MUL .x31 .x19 .x1))
  have pc0 : s0.pc = 0x108c := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 3)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 3) := by
    change s.getReg .x12 = _; exact dimstart
  have q20_0 : s0.getReg .x20 = (BitVec.ofInt 64 (basis 0 2)) := by
    change s.getReg .x20 = _; exact hr20
  have q21_0 : s0.getReg .x21 = (BitVec.ofInt 64 (basis 1 0)) := by
    change s.getReg .x21 = _; exact hr21
  have q22_0 : s0.getReg .x22 = (BitVec.ofInt 64 (basis 1 1)) := by
    change s.getReg .x22 = _; exact hr22
  have q24_0 : s0.getReg .x24 = (BitVec.ofInt 64 (basis 2 0)) := by
    change s.getReg .x24 = _; exact hr24
  have q25_0 : s0.getReg .x25 = (BitVec.ofInt 64 (basis 2 1)) := by
    change s.getReg .x25 = _; exact hr25
  have q30_0 : s0.getReg .x30 = ((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) := by
    change s.getReg .x30 = _; exact hr30
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x31 = ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0))))) := by
    change s.getReg .x19  *  s.getReg .x1 = _
    rw [hr19, hr1]
  have run0 : GuardedRuns regions image s s0 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 34 (.base (.MUL .x31 .x19 .x1)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.SUB .x30 .x30 .x31))
  have pc1 : s1.pc = 0x1090 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 3)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 3) := by
    change s0.getReg .x12 = _; exact dim0
  have q20_1 : s1.getReg .x20 = (BitVec.ofInt 64 (basis 0 2)) := by
    change s0.getReg .x20 = _; exact q20_0
  have q21_1 : s1.getReg .x21 = (BitVec.ofInt 64 (basis 1 0)) := by
    change s0.getReg .x21 = _; exact q21_0
  have q22_1 : s1.getReg .x22 = (BitVec.ofInt 64 (basis 1 1)) := by
    change s0.getReg .x22 = _; exact q22_0
  have q24_1 : s1.getReg .x24 = (BitVec.ofInt 64 (basis 2 0)) := by
    change s0.getReg .x24 = _; exact q24_0
  have q25_1 : s1.getReg .x25 = (BitVec.ofInt 64 (basis 2 1)) := by
    change s0.getReg .x25 = _; exact q25_0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x30 = (((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) - ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))))) := by
    change s0.getReg .x30  -  s0.getReg .x31 = _
    rw [q30_0, r0]
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 35 (.base (.SUB .x30 .x30 .x31)) (by decide) pc0 rfl)
    · rfl
    · rfl
  let s2 := execInstrBr s1 ((.MUL .x1 .x21 .x25))
  have pc2 : s2.pc = 0x1094 := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 3)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 3) := by
    change s1.getReg .x12 = _; exact dim1
  have q20_2 : s2.getReg .x20 = (BitVec.ofInt 64 (basis 0 2)) := by
    change s1.getReg .x20 = _; exact q20_1
  have q22_2 : s2.getReg .x22 = (BitVec.ofInt 64 (basis 1 1)) := by
    change s1.getReg .x22 = _; exact q22_1
  have q24_2 : s2.getReg .x24 = (BitVec.ofInt 64 (basis 2 0)) := by
    change s1.getReg .x24 = _; exact q24_1
  have q30_2 : s2.getReg .x30 = (((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) - ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))))) := by
    change s1.getReg .x30 = _; exact r1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x1 = ((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 1))) := by
    change s1.getReg .x21  *  s1.getReg .x25 = _
    rw [q21_1, q25_1]
  have run2 : GuardedRuns regions image s1 s2 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 36 (.base (.MUL .x1 .x21 .x25)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.MUL .x15 .x22 .x24))
  have pc3 : s3.pc = 0x1098 := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q1_3 : s3.getReg .x1 = ((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 1))) := by
    change s2.getReg .x1 = _; exact r2
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 3)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 3) := by
    change s2.getReg .x12 = _; exact dim2
  have q20_3 : s3.getReg .x20 = (BitVec.ofInt 64 (basis 0 2)) := by
    change s2.getReg .x20 = _; exact q20_2
  have q30_3 : s3.getReg .x30 = (((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) - ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))))) := by
    change s2.getReg .x30 = _; exact q30_2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x15 = ((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 0))) := by
    change s2.getReg .x22  *  s2.getReg .x24 = _
    rw [q22_2, q24_2]
  have run3 : GuardedRuns regions image s2 s3 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 37 (.base (.MUL .x15 .x22 .x24)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 7 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q1_3 r3 q20_3 q30_3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q1_3, r3, q20_3, q30_3⟩


 theorem trace3_block8 {p : Nat} (hp0 : 0 < p) (hkp : 3 ≤ p) (hp_basis : p ≤ 6)
    (basis : Basis 3) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 3 regions)
    (pcstart : s.pc = 0x1098)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 3))
    (dimstart : s.getReg .x12 = word 3)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 69241 1).mem)
    (hr1 : s.getReg .x1 = ((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 1))))
    (hr15 : s.getReg .x15 = ((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 0))))
    (hr20 : s.getReg .x20 = (BitVec.ofInt 64 (basis 0 2)))
    (hr30 : s.getReg .x30 = (((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) - ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0))))))) :
    ∃ finish, GuardedRuns regions image s finish 4 5 ∧ finish.pc = 0x10a8 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 3) ∧ finish.getReg .x12 = word 3 ∧ finish.mem = (riscvDimensionInitial p image basis S 69241 1).mem ∧ finish.getReg .x28 = ((((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) - ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))))) + ((BitVec.ofInt 64 (basis 0 2)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 1))) - ((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 0)))))) ∧ finish.getReg .x29 = (((((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) - ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))))) + ((BitVec.ofInt 64 (basis 0 2)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 1))) - ((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 0)))))).sshiftRight 63) := by
  let s0 := execInstrBr s ((.SUB .x1 .x1 .x15))
  have pc0 : s0.pc = 0x109c := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 3)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 3) := by
    change s.getReg .x12 = _; exact dimstart
  have q20_0 : s0.getReg .x20 = (BitVec.ofInt 64 (basis 0 2)) := by
    change s.getReg .x20 = _; exact hr20
  have q30_0 : s0.getReg .x30 = (((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) - ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))))) := by
    change s.getReg .x30 = _; exact hr30
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x1 = (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 1))) - ((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 0)))) := by
    change s.getReg .x1  -  s.getReg .x15 = _
    rw [hr1, hr15]
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 38 (.base (.SUB .x1 .x1 .x15)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.MUL .x31 .x20 .x1))
  have pc1 : s1.pc = 0x10a0 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 3)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 3) := by
    change s0.getReg .x12 = _; exact dim0
  have q30_1 : s1.getReg .x30 = (((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) - ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))))) := by
    change s0.getReg .x30 = _; exact q30_0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x31 = ((BitVec.ofInt 64 (basis 0 2)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 1))) - ((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 0))))) := by
    change s0.getReg .x20  *  s0.getReg .x1 = _
    rw [q20_0, r0]
  have run1 : GuardedRuns regions image s0 s1 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 39 (.base (.MUL .x31 .x20 .x1)) (by decide) pc0 rfl)
    · rfl
    · rfl
  let s2 := execInstrBr s1 ((.ADD .x28 .x30 .x31))
  have pc2 : s2.pc = 0x10a4 := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 3)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 3) := by
    change s1.getReg .x12 = _; exact dim1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x28 = ((((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) - ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))))) + ((BitVec.ofInt 64 (basis 0 2)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 1))) - ((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 0)))))) := by
    change s1.getReg .x30  +  s1.getReg .x31 = _
    rw [q30_1, r1]
  have run2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 40 (.base (.ADD .x28 .x30 .x31)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.SRAI .x29 .x28 63))
  have pc3 : s3.pc = 0x10a8 := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 3)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 3) := by
    change s2.getReg .x12 = _; exact dim2
  have q28_3 : s3.getReg .x28 = ((((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) - ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))))) + ((BitVec.ofInt 64 (basis 0 2)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 1))) - ((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 0)))))) := by
    change s2.getReg .x28 = _; exact r2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x29 = (((((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) - ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))))) + ((BitVec.ofInt 64 (basis 0 2)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 1))) - ((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 0)))))).sshiftRight 63) := by
    change (s2.getReg .x28).sshiftRight 63 = _
    rw [r2]
  have run3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 41 (.base (.SRAI .x29 .x28 63)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 5 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q28_3 r3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q28_3, r3⟩


 theorem trace3_block9 {p : Nat} (hp0 : 0 < p) (hkp : 3 ≤ p) (hp_basis : p ≤ 6)
    (basis : Basis 3) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 3 regions)
    (pcstart : s.pc = 0x10a8)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 3))
    (dimstart : s.getReg .x12 = word 3)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 69241 1).mem)
    (hr28 : s.getReg .x28 = ((((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) - ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))))) + ((BitVec.ofInt 64 (basis 0 2)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 1))) - ((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 0)))))))
    (hr29 : s.getReg .x29 = (((((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) - ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))))) + ((BitVec.ofInt 64 (basis 0 2)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 1))) - ((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 0)))))).sshiftRight 63)) :
    ∃ finish, GuardedRuns regions image s finish 1 1 ∧ finish.pc = 0x1750 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 3) ∧ finish.getReg .x12 = word 3 ∧ finish.mem = (riscvDimensionInitial p image basis S 69241 1).mem ∧ finish.getReg .x28 = ((((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) - ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))))) + ((BitVec.ofInt 64 (basis 0 2)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 1))) - ((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 0)))))) ∧ finish.getReg .x29 = (((((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) - ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))))) + ((BitVec.ofInt 64 (basis 0 2)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 1))) - ((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 0)))))).sshiftRight 63) := by
  let s0 := execInstrBr s ((.JAL .x0 1704))
  have pc0 : s0.pc = 0x1750 := by
    change s.pc + signExtend21 1704 = _; rw [pcstart]; rfl
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 3)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 3) := by
    change s.getReg .x12 = _; exact dimstart
  have q28_0 : s0.getReg .x28 = ((((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) - ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))))) + ((BitVec.ofInt 64 (basis 0 2)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 1))) - ((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 0)))))) := by
    change s.getReg .x28 = _; exact hr28
  have q29_0 : s0.getReg .x29 = (((((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) - ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))))) + ((BitVec.ofInt 64 (basis 0 2)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 1))) - ((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 0)))))).sshiftRight 63) := by
    change s.getReg .x29 = _; exact hr29
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s.mem = _; exact memstart
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 42 (.base (.JAL .x0 1704)) (by decide) pcstart rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s0 1 1 := by
    exact run0
  generalize s0 = finish at composed pc0 base0 out0 dim0 mem0 q28_0 q29_0
  exact ⟨finish, composed, pc0, base0, out0, dim0, mem0, q28_0, q29_0⟩

end HermiteSVP.RiscvChallenge
