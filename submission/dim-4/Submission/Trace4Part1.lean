import Submission.Bounds
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter


 theorem trace4_block5 {p : Nat} (hp0 : 0 < p) (hkp : 4 ≤ p) (hp_basis : p ≤ 4)
    (basis : Basis 4) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 4 regions)
    (pcstart : s.pc = 0x10dc)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 4))
    (dimstart : s.getReg .x12 = word 4)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 11586 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr1 : s.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))))
    (hr18 : s.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)))
    (hr19 : s.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)))
    (hr20 : s.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)))
    (hr21 : s.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))
    (hr22 : s.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))
    (hr23 : s.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))
    (hr24 : s.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))
    (hr25 : s.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)))
    (hr26 : s.getReg .x26 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩)))
    (hr28 : s.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64))) :
    ∃ finish, GuardedRuns regions image s finish 4 7 ∧ finish.pc = 0x10ec ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 4) ∧ finish.getReg .x12 = word 4 ∧ finish.mem = (riscvDimensionInitial p image basis S 11586 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) ∧ finish.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) ∧ finish.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) ∧ finish.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) ∧ finish.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) ∧ finish.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) ∧ finish.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)) ∧ finish.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) ∧ finish.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x30 = ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) := by
  let s0 := execInstrBr s ((.MUL .x15 .x23 .x25))
  have pc0 : s0.pc = 0x10e0 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have q1_0 : s0.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) := by
    change s.getReg .x1 = _; exact hr1
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 4) := by
    change s.getReg .x12 = _; exact dimstart
  have q18_0 : s0.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) := by
    change s.getReg .x18 = _; exact hr18
  have q19_0 : s0.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s.getReg .x19 = _; exact hr19
  have q20_0 : s0.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s.getReg .x20 = _; exact hr20
  have q21_0 : s0.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) := by
    change s.getReg .x21 = _; exact hr21
  have q22_0 : s0.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s.getReg .x22 = _; exact hr22
  have q23_0 : s0.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) := by
    change s.getReg .x23 = _; exact hr23
  have q24_0 : s0.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)) := by
    change s.getReg .x24 = _; exact hr24
  have q25_0 : s0.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) := by
    change s.getReg .x25 = _; exact hr25
  have q26_0 : s0.getReg .x26 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩)) := by
    change s.getReg .x26 = _; exact hr26
  have q28_0 : s0.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x28 = _; exact hr28
  have q29_0 : s0.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x29 = _; exact hr29
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x15 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) := by
    change s.getReg .x23  *  s.getReg .x25 = _
    rw [hr23, hr25]
  have run0 : GuardedRuns regions image s s0 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 55 (.base (.MUL .x15 .x23 .x25)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.SUB .x1 .x1 .x15))
  have pc1 : s1.pc = 0x10e4 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 4) := by
    change s0.getReg .x12 = _; exact dim0
  have q18_1 : s1.getReg .x18 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) := by
    change s0.getReg .x18 = _; exact q18_0
  have q19_1 : s1.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s0.getReg .x19 = _; exact q19_0
  have q20_1 : s1.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s0.getReg .x20 = _; exact q20_0
  have q21_1 : s1.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) := by
    change s0.getReg .x21 = _; exact q21_0
  have q22_1 : s1.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s0.getReg .x22 = _; exact q22_0
  have q23_1 : s1.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) := by
    change s0.getReg .x23 = _; exact q23_0
  have q24_1 : s1.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)) := by
    change s0.getReg .x24 = _; exact q24_0
  have q25_1 : s1.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) := by
    change s0.getReg .x25 = _; exact q25_0
  have q26_1 : s1.getReg .x26 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩)) := by
    change s0.getReg .x26 = _; exact q26_0
  have q28_1 : s1.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x28 = _; exact q28_0
  have q29_1 : s1.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x29 = _; exact q29_0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x1 = (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)))) := by
    change s0.getReg .x1  -  s0.getReg .x15 = _
    rw [q1_0, r0]
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 56 (.base (.SUB .x1 .x1 .x15)) (by decide) pc0 rfl)
    · rfl
    · rfl
  let s2 := execInstrBr s1 ((.MUL .x30 .x18 .x1))
  have pc2 : s2.pc = 0x10e8 := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 4) := by
    change s1.getReg .x12 = _; exact dim1
  have q19_2 : s2.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s1.getReg .x19 = _; exact q19_1
  have q20_2 : s2.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s1.getReg .x20 = _; exact q20_1
  have q21_2 : s2.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) := by
    change s1.getReg .x21 = _; exact q21_1
  have q22_2 : s2.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s1.getReg .x22 = _; exact q22_1
  have q23_2 : s2.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) := by
    change s1.getReg .x23 = _; exact q23_1
  have q24_2 : s2.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)) := by
    change s1.getReg .x24 = _; exact q24_1
  have q25_2 : s2.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) := by
    change s1.getReg .x25 = _; exact q25_1
  have q26_2 : s2.getReg .x26 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩)) := by
    change s1.getReg .x26 = _; exact q26_1
  have q28_2 : s2.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x28 = _; exact q28_1
  have q29_2 : s2.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x29 = _; exact q29_1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x30 = ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) := by
    change s1.getReg .x18  *  s1.getReg .x1 = _
    rw [q18_1, r1]
  have run2 : GuardedRuns regions image s1 s2 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 57 (.base (.MUL .x30 .x18 .x1)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.MUL .x1 .x21 .x26))
  have pc3 : s3.pc = 0x10ec := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 4) := by
    change s2.getReg .x12 = _; exact dim2
  have q19_3 : s3.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s2.getReg .x19 = _; exact q19_2
  have q20_3 : s3.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s2.getReg .x20 = _; exact q20_2
  have q21_3 : s3.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) := by
    change s2.getReg .x21 = _; exact q21_2
  have q22_3 : s3.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s2.getReg .x22 = _; exact q22_2
  have q23_3 : s3.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) := by
    change s2.getReg .x23 = _; exact q23_2
  have q24_3 : s3.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)) := by
    change s2.getReg .x24 = _; exact q24_2
  have q25_3 : s3.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) := by
    change s2.getReg .x25 = _; exact q25_2
  have q28_3 : s3.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x28 = _; exact q28_2
  have q29_3 : s3.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x29 = _; exact q29_2
  have q30_3 : s3.getReg .x30 = ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) := by
    change s2.getReg .x30 = _; exact r2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) := by
    change s2.getReg .x21  *  s2.getReg .x26 = _
    rw [q21_2, q26_2]
  have run3 : GuardedRuns regions image s2 s3 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 58 (.base (.MUL .x1 .x21 .x26)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 7 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 r3 q19_3 q20_3 q21_3 q22_3 q23_3 q24_3 q25_3 q28_3 q29_3 q30_3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, r3, q19_3, q20_3, q21_3, q22_3, q23_3, q24_3, q25_3, q28_3, q29_3, q30_3⟩


 theorem trace4_block6 {p : Nat} (hp0 : 0 < p) (hkp : 4 ≤ p) (hp_basis : p ≤ 4)
    (basis : Basis 4) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 4 regions)
    (pcstart : s.pc = 0x10ec)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 4))
    (dimstart : s.getReg .x12 = word 4)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 11586 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr1 : s.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))))
    (hr19 : s.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)))
    (hr20 : s.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)))
    (hr21 : s.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))
    (hr22 : s.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))
    (hr23 : s.getReg .x23 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)))
    (hr24 : s.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))
    (hr25 : s.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)))
    (hr28 : s.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr30 : s.getReg .x30 = ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)))))) :
    ∃ finish, GuardedRuns regions image s finish 4 6 ∧ finish.pc = 0x10fc ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 4) ∧ finish.getReg .x12 = word 4 ∧ finish.mem = (riscvDimensionInitial p image basis S 11586 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) ∧ finish.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) ∧ finish.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) ∧ finish.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)) ∧ finish.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) ∧ finish.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x30 = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) := by
  let s0 := execInstrBr s ((.MUL .x15 .x23 .x24))
  have pc0 : s0.pc = 0x10f0 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have q1_0 : s0.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) := by
    change s.getReg .x1 = _; exact hr1
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 4) := by
    change s.getReg .x12 = _; exact dimstart
  have q19_0 : s0.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s.getReg .x19 = _; exact hr19
  have q20_0 : s0.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s.getReg .x20 = _; exact hr20
  have q21_0 : s0.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) := by
    change s.getReg .x21 = _; exact hr21
  have q22_0 : s0.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s.getReg .x22 = _; exact hr22
  have q24_0 : s0.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)) := by
    change s.getReg .x24 = _; exact hr24
  have q25_0 : s0.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) := by
    change s.getReg .x25 = _; exact hr25
  have q28_0 : s0.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x28 = _; exact hr28
  have q29_0 : s0.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x29 = _; exact hr29
  have q30_0 : s0.getReg .x30 = ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) := by
    change s.getReg .x30 = _; exact hr30
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x15 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))) := by
    change s.getReg .x23  *  s.getReg .x24 = _
    rw [hr23, hr24]
  have run0 : GuardedRuns regions image s s0 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 59 (.base (.MUL .x15 .x23 .x24)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.SUB .x1 .x1 .x15))
  have pc1 : s1.pc = 0x10f4 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 4) := by
    change s0.getReg .x12 = _; exact dim0
  have q19_1 : s1.getReg .x19 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
    change s0.getReg .x19 = _; exact q19_0
  have q20_1 : s1.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s0.getReg .x20 = _; exact q20_0
  have q21_1 : s1.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) := by
    change s0.getReg .x21 = _; exact q21_0
  have q22_1 : s1.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s0.getReg .x22 = _; exact q22_0
  have q24_1 : s1.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)) := by
    change s0.getReg .x24 = _; exact q24_0
  have q25_1 : s1.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) := by
    change s0.getReg .x25 = _; exact q25_0
  have q28_1 : s1.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x28 = _; exact q28_0
  have q29_1 : s1.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x29 = _; exact q29_0
  have q30_1 : s1.getReg .x30 = ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) := by
    change s0.getReg .x30 = _; exact q30_0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x1 = (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))) := by
    change s0.getReg .x1  -  s0.getReg .x15 = _
    rw [q1_0, r0]
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 60 (.base (.SUB .x1 .x1 .x15)) (by decide) pc0 rfl)
    · rfl
    · rfl
  let s2 := execInstrBr s1 ((.MUL .x31 .x19 .x1))
  have pc2 : s2.pc = 0x10f8 := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 4) := by
    change s1.getReg .x12 = _; exact dim1
  have q20_2 : s2.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s1.getReg .x20 = _; exact q20_1
  have q21_2 : s2.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) := by
    change s1.getReg .x21 = _; exact q21_1
  have q22_2 : s2.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s1.getReg .x22 = _; exact q22_1
  have q24_2 : s2.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)) := by
    change s1.getReg .x24 = _; exact q24_1
  have q25_2 : s2.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) := by
    change s1.getReg .x25 = _; exact q25_1
  have q28_2 : s2.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x28 = _; exact q28_1
  have q29_2 : s2.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x29 = _; exact q29_1
  have q30_2 : s2.getReg .x30 = ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) := by
    change s1.getReg .x30 = _; exact q30_1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x31 = ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))) := by
    change s1.getReg .x19  *  s1.getReg .x1 = _
    rw [q19_1, r1]
  have run2 : GuardedRuns regions image s1 s2 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 61 (.base (.MUL .x31 .x19 .x1)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.SUB .x30 .x30 .x31))
  have pc3 : s3.pc = 0x10fc := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 4) := by
    change s2.getReg .x12 = _; exact dim2
  have q20_3 : s3.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s2.getReg .x20 = _; exact q20_2
  have q21_3 : s3.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) := by
    change s2.getReg .x21 = _; exact q21_2
  have q22_3 : s3.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s2.getReg .x22 = _; exact q22_2
  have q24_3 : s3.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)) := by
    change s2.getReg .x24 = _; exact q24_2
  have q25_3 : s3.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)) := by
    change s2.getReg .x25 = _; exact q25_2
  have q28_3 : s3.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x28 = _; exact q28_2
  have q29_3 : s3.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x29 = _; exact q29_2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x30 = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) := by
    change s2.getReg .x30  -  s2.getReg .x31 = _
    rw [q30_2, r2]
  have run3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 62 (.base (.SUB .x30 .x30 .x31)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 6 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 q20_3 q21_3 q22_3 q24_3 q25_3 q28_3 q29_3 r3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, q20_3, q21_3, q22_3, q24_3, q25_3, q28_3, q29_3, r3⟩


 theorem trace4_block7 {p : Nat} (hp0 : 0 < p) (hkp : 4 ≤ p) (hp_basis : p ≤ 4)
    (basis : Basis 4) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 4 regions)
    (pcstart : s.pc = 0x10fc)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 4))
    (dimstart : s.getReg .x12 = word 4)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 11586 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr20 : s.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)))
    (hr21 : s.getReg .x21 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)))
    (hr22 : s.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)))
    (hr24 : s.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))
    (hr25 : s.getReg .x25 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩)))
    (hr28 : s.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr30 : s.getReg .x30 = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) :
    ∃ finish, GuardedRuns regions image s finish 4 7 ∧ finish.pc = 0x110c ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 4) ∧ finish.getReg .x12 = word 4 ∧ finish.mem = (riscvDimensionInitial p image basis S 11586 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x30 = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) ∧ finish.getReg .x31 = ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))) := by
  let s0 := execInstrBr s ((.MUL .x1 .x21 .x25))
  have pc0 : s0.pc = 0x1100 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 4) := by
    change s.getReg .x12 = _; exact dimstart
  have q20_0 : s0.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s.getReg .x20 = _; exact hr20
  have q22_0 : s0.getReg .x22 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s.getReg .x22 = _; exact hr22
  have q24_0 : s0.getReg .x24 = (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)) := by
    change s.getReg .x24 = _; exact hr24
  have q28_0 : s0.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x28 = _; exact hr28
  have q29_0 : s0.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x29 = _; exact hr29
  have q30_0 : s0.getReg .x30 = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) := by
    change s.getReg .x30 = _; exact hr30
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) := by
    change s.getReg .x21  *  s.getReg .x25 = _
    rw [hr21, hr25]
  have run0 : GuardedRuns regions image s s0 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 63 (.base (.MUL .x1 .x21 .x25)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.MUL .x15 .x22 .x24))
  have pc1 : s1.pc = 0x1104 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have q1_1 : s1.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) := by
    change s0.getReg .x1 = _; exact r0
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 4) := by
    change s0.getReg .x12 = _; exact dim0
  have q20_1 : s1.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s0.getReg .x20 = _; exact q20_0
  have q28_1 : s1.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x28 = _; exact q28_0
  have q29_1 : s1.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x29 = _; exact q29_0
  have q30_1 : s1.getReg .x30 = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) := by
    change s0.getReg .x30 = _; exact q30_0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x15 = ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))) := by
    change s0.getReg .x22  *  s0.getReg .x24 = _
    rw [q22_0, q24_0]
  have run1 : GuardedRuns regions image s0 s1 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 64 (.base (.MUL .x15 .x22 .x24)) (by decide) pc0 rfl)
    · rfl
    · rfl
  let s2 := execInstrBr s1 ((.SUB .x1 .x1 .x15))
  have pc2 : s2.pc = 0x1108 := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 4) := by
    change s1.getReg .x12 = _; exact dim1
  have q20_2 : s2.getReg .x20 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by
    change s1.getReg .x20 = _; exact q20_1
  have q28_2 : s2.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x28 = _; exact q28_1
  have q29_2 : s2.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x29 = _; exact q29_1
  have q30_2 : s2.getReg .x30 = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) := by
    change s1.getReg .x30 = _; exact q30_1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x1 = (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))) := by
    change s1.getReg .x1  -  s1.getReg .x15 = _
    rw [q1_1, r1]
  have run2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 65 (.base (.SUB .x1 .x1 .x15)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.MUL .x31 .x20 .x1))
  have pc3 : s3.pc = 0x110c := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 4) := by
    change s2.getReg .x12 = _; exact dim2
  have q28_3 : s3.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x28 = _; exact q28_2
  have q29_3 : s3.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x29 = _; exact q29_2
  have q30_3 : s3.getReg .x30 = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) := by
    change s2.getReg .x30 = _; exact q30_2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x31 = ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))) := by
    change s2.getReg .x20  *  s2.getReg .x1 = _
    rw [q20_2, r2]
  have run3 : GuardedRuns regions image s2 s3 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 66 (.base (.MUL .x31 .x20 .x1)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 7 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 q28_3 q29_3 q30_3 r3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, q28_3, q29_3, q30_3, r3⟩


 theorem trace4_block8 {p : Nat} (hp0 : 0 < p) (hkp : 4 ≤ p) (hp_basis : p ≤ 4)
    (basis : Basis 4) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 4 regions)
    (pcstart : s.pc = 0x110c)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 4))
    (dimstart : s.getReg .x12 = word 4)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 11586 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr28 : s.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr30 : s.getReg .x30 = (((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))
    (hr31 : s.getReg .x31 = ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) :
    ∃ finish, GuardedRuns regions image s finish 4 6 ∧ finish.pc = 0x111c ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 4) ∧ finish.getReg .x12 = word 4 ∧ finish.mem = (riscvDimensionInitial p image basis S 11586 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x30 = ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) ∧ finish.getReg .x31 = (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) := by
  let s0 := execInstrBr s ((.ADD .x30 .x30 .x31))
  have pc0 : s0.pc = 0x1110 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 4) := by
    change s.getReg .x12 = _; exact dimstart
  have q28_0 : s0.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x28 = _; exact hr28
  have q29_0 : s0.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x29 = _; exact hr29
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x30 = ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) := by
    change s.getReg .x30  +  s.getReg .x31 = _
    rw [hr30, hr31]
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 67 (.base (.ADD .x30 .x30 .x31)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.LD .x27 .x10 8))
  have pc1 : s1.pc = 0x1114 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 4) := by
    change s0.getReg .x12 = _; exact dim0
  have q28_1 : s1.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x28 = _; exact q28_0
  have q29_1 : s1.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x29 = _; exact q29_0
  have q30_1 : s1.getReg .x30 = ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) := by
    change s0.getReg .x30 = _; exact r0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x27 = (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 8) = _
    rw [base0]
    change s0.mem (word (source 4 0 0)) = _
    rw [mem0]
    change (riscvDimensionInitial p image basis S 11586 1).getMem (word (source 4 0 0)) = _
    exact initial_entry hkp hp_basis basis S ⟨0, by decide⟩ ⟨0, by decide⟩
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 68 (.base (.LD .x27 .x10 8)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + signExtend12 8).toNat 8 false = true
      rw [base0]
      change regions.permits image (word 0x200008).toNat 8 false = true
      exact access.inputAddress ⟨0, by decide⟩ ⟨0, by decide⟩
    · change (if accessValid (s0.getReg .x10 + signExtend12 8) 8 then some s1 else none) = some s1
      rw [base0]
      change (if accessValid (word 0x200008) 8 then some s1 else none) = some s1
      rw [access_word (by decide) (by decide)]; rfl
  let s2 := execInstrBr s1 ((.MULH .x31 .x27 .x30))
  have pc2 : s2.pc = 0x1118 := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 4) := by
    change s1.getReg .x12 = _; exact dim1
  have q27_2 : s2.getReg .x27 = (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) := by
    change s1.getReg .x27 = _; exact r1
  have q28_2 : s2.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x28 = _; exact q28_1
  have q29_2 : s2.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x29 = _; exact q29_1
  have q30_2 : s2.getReg .x30 = ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) := by
    change s1.getReg .x30 = _; exact q30_1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x31 = (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) := by
    change rv64_mulh (s1.getReg .x27) (s1.getReg .x30) = _
    rw [r1, q30_1]
  have run2 : GuardedRuns regions image s1 s2 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 69 (.base (.MULH .x31 .x27 .x30)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.MUL .x30 .x27 .x30))
  have pc3 : s3.pc = 0x111c := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 4) := by
    change s2.getReg .x12 = _; exact dim2
  have q28_3 : s3.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x28 = _; exact q28_2
  have q29_3 : s3.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x29 = _; exact q29_2
  have q31_3 : s3.getReg .x31 = (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) := by
    change s2.getReg .x31 = _; exact r2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x30 = ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) := by
    change s2.getReg .x27  *  s2.getReg .x30 = _
    rw [q27_2, q30_2]
  have run3 : GuardedRuns regions image s2 s3 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 70 (.base (.MUL .x30 .x27 .x30)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 6 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 q28_3 q29_3 r3 q31_3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, q28_3, q29_3, r3, q31_3⟩


 theorem trace4_block9 {p : Nat} (hp0 : 0 < p) (hkp : 4 ≤ p) (hp_basis : p ≤ 4)
    (basis : Basis 4) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 4 regions)
    (pcstart : s.pc = 0x111c)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 4))
    (dimstart : s.getReg .x12 = word 4)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 11586 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr28 : s.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr30 : s.getReg .x30 = ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))))
    (hr31 : s.getReg .x31 = (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) :
    ∃ finish, GuardedRuns regions image s finish 4 4 ∧ finish.pc = 0x112c ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 4) ∧ finish.getReg .x12 = word 4 ∧ finish.mem = (riscvDimensionInitial p image basis S 11586 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x15 = (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0) ∧ finish.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) ∧ finish.getReg .x29 = (((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) := by
  let s0 := execInstrBr s ((.ADD .x1 .x28 .x30))
  have pc0 : s0.pc = 0x1120 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 4) := by
    change s.getReg .x12 = _; exact dimstart
  have q29_0 : s0.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x29 = _; exact hr29
  have q30_0 : s0.getReg .x30 = ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) := by
    change s.getReg .x30 = _; exact hr30
  have q31_0 : s0.getReg .x31 = (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) := by
    change s.getReg .x31 = _; exact hr31
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x1 = (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) := by
    change s.getReg .x28  +  s.getReg .x30 = _
    rw [hr28, hr30]
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 71 (.base (.ADD .x1 .x28 .x30)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.SLTU .x15 .x1 .x30))
  have pc1 : s1.pc = 0x1124 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have q1_1 : s1.getReg .x1 = (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) := by
    change s0.getReg .x1 = _; exact r0
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 4) := by
    change s0.getReg .x12 = _; exact dim0
  have q29_1 : s1.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x29 = _; exact q29_0
  have q31_1 : s1.getReg .x31 = (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) := by
    change s0.getReg .x31 = _; exact q31_0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x15 = (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0) := by
    change (if BitVec.ult (s0.getReg .x1) (s0.getReg .x30) then 1 else 0) = _
    rw [r0, q30_0]
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 72 (.base (.SLTU .x15 .x1 .x30)) (by decide) pc0 rfl)
    · rfl
    · rfl
  let s2 := execInstrBr s1 ((.ADD .x29 .x29 .x31))
  have pc2 : s2.pc = 0x1128 := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have q1_2 : s2.getReg .x1 = (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) := by
    change s1.getReg .x1 = _; exact q1_1
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 4) := by
    change s1.getReg .x12 = _; exact dim1
  have q15_2 : s2.getReg .x15 = (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0) := by
    change s1.getReg .x15 = _; exact r1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x29 = (((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) := by
    change s1.getReg .x29  +  s1.getReg .x31 = _
    rw [q29_1, q31_1]
  have run2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 73 (.base (.ADD .x29 .x29 .x31)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.ADD .x28 .x1 .x0))
  have pc3 : s3.pc = 0x112c := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 4)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 4) := by
    change s2.getReg .x12 = _; exact dim2
  have q15_3 : s3.getReg .x15 = (if BitVec.ult (((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩))))))) then 1 else 0) := by
    change s2.getReg .x15 = _; exact q15_2
  have q29_3 : s3.getReg .x29 = (((0 : BitVec 64) + (0 : BitVec 64)) + (rv64_mulh (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) := by
    change s2.getReg .x29 = _; exact r2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 11586 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x28 = ((((0 : BitVec 64) + (0 : BitVec 64)) + ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * ((((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))))) - ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨3, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))) + ((BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) * (((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨2, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨3, by decide⟩ ⟨1, by decide⟩)))))))) + (0 : BitVec 64)) := by
    change s2.getReg .x1  +  s2.getReg .x0 = _
    rw [q1_2, q0_2]
  have run3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 74 (.base (.ADD .x28 .x1 .x0)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 4 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 q15_3 r3 q29_3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, q15_3, r3, q29_3⟩

end HermiteSVP.RiscvChallenge
