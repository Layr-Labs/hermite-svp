import Submission.Bounds
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter


 theorem trace5_block10 {p : Nat} (hp0 : 0 < p) (hkp : 5 ≤ p) (hp_basis : p ≤ 6)
    (basis : Basis 5) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 5 regions)
    (pcstart : s.pc = 0x1340)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 5))
    (dimstart : s.getReg .x12 = word 5)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 69241 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr1 : s.getReg .x1 = ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))))
    (hr3 : s.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr4 : s.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr5 : s.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr6 : s.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr28 : s.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr30 : s.getReg .x30 = ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) :
    ∃ finish, GuardedRuns regions image s finish 4 5 ∧ finish.pc = 0x1350 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 5) ∧ finish.getReg .x12 = word 5 ∧ finish.mem = (riscvDimensionInitial p image basis S 69241 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x1 = ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) ∧ finish.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
  let s0 := execInstrBr s ((.SUB .x7 .x1 .x30))
  have pc0 : s0.pc = 0x1344 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have q3_0 : s0.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x3 = _; exact hr3
  have q4_0 : s0.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x4 = _; exact hr4
  have q5_0 : s0.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x5 = _; exact hr5
  have q6_0 : s0.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x6 = _; exact hr6
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 5) := by
    change s.getReg .x12 = _; exact dimstart
  have q28_0 : s0.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x28 = _; exact hr28
  have q29_0 : s0.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x29 = _; exact hr29
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s.getReg .x1  -  s.getReg .x30 = _
    rw [hr1, hr30]
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 208 (.base (.SUB .x7 .x1 .x30)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.LD .x1 .x10 16))
  have pc1 : s1.pc = 0x1348 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have q3_1 : s1.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x3 = _; exact q3_0
  have q4_1 : s1.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x4 = _; exact q4_0
  have q5_1 : s1.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x5 = _; exact q5_0
  have q6_1 : s1.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x6 = _; exact q6_0
  have q7_1 : s1.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s0.getReg .x7 = _; exact r0
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 5) := by
    change s0.getReg .x12 = _; exact dim0
  have q28_1 : s1.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x28 = _; exact q28_0
  have q29_1 : s1.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x29 = _; exact q29_0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x1 = (BitVec.ofInt 64 (basis 0 1)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 16) = _
    rw [base0]
    change s0.mem (word (source 5 0 1)) = _
    rw [mem0]
    change (riscvDimensionInitial p image basis S 69241 1).getMem (word (source 5 0 1)) = _
    exact initial_entry hkp hp_basis basis S ⟨0, by decide⟩ ⟨1, by decide⟩
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 209 (.base (.LD .x1 .x10 16)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + signExtend12 16).toNat 8 false = true
      rw [base0]
      change regions.permits image (word 0x200010).toNat 8 false = true
      exact access.inputAddress ⟨0, by decide⟩ ⟨1, by decide⟩
    · change (if accessValid (s0.getReg .x10 + signExtend12 16) 8 then some s1 else none) = some s1
      rw [base0]
      change (if accessValid (word 0x200010) 8 then some s1 else none) = some s1
      rw [access_word (by decide) (by decide)]; rfl
  let s2 := execInstrBr s1 ((.LD .x15 .x10 72))
  have pc2 : s2.pc = 0x134c := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have q1_2 : s2.getReg .x1 = (BitVec.ofInt 64 (basis 0 1)) := by
    change s1.getReg .x1 = _; exact r1
  have q3_2 : s2.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x3 = _; exact q3_1
  have q4_2 : s2.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x4 = _; exact q4_1
  have q5_2 : s2.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x5 = _; exact q5_1
  have q6_2 : s2.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x6 = _; exact q6_1
  have q7_2 : s2.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s1.getReg .x7 = _; exact q7_1
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 5) := by
    change s1.getReg .x12 = _; exact dim1
  have q28_2 : s2.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x28 = _; exact q28_1
  have q29_2 : s2.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x29 = _; exact q29_1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x15 = (BitVec.ofInt 64 (basis 1 3)) := by
    change s1.getMem (s1.getReg .x10 + signExtend12 72) = _
    rw [base1]
    change s1.mem (word (source 5 1 3)) = _
    rw [mem1]
    change (riscvDimensionInitial p image basis S 69241 1).getMem (word (source 5 1 3)) = _
    exact initial_entry hkp hp_basis basis S ⟨1, by decide⟩ ⟨3, by decide⟩
  have run2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 210 (.base (.LD .x15 .x10 72)) (by decide) pc1 rfl)
    · change regions.permits image (s1.getReg .x10 + signExtend12 72).toNat 8 false = true
      rw [base1]
      change regions.permits image (word 0x200048).toNat 8 false = true
      exact access.inputAddress ⟨1, by decide⟩ ⟨3, by decide⟩
    · change (if accessValid (s1.getReg .x10 + signExtend12 72) 8 then some s2 else none) = some s2
      rw [base1]
      change (if accessValid (word 0x200048) 8 then some s2 else none) = some s2
      rw [access_word (by decide) (by decide)]; rfl
  let s3 := execInstrBr s2 ((.MUL .x1 .x1 .x15))
  have pc3 : s3.pc = 0x1350 := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have q3_3 : s3.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x3 = _; exact q3_2
  have q4_3 : s3.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x4 = _; exact q4_2
  have q5_3 : s3.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x5 = _; exact q5_2
  have q6_3 : s3.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x6 = _; exact q6_2
  have q7_3 : s3.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s2.getReg .x7 = _; exact q7_2
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 5) := by
    change s2.getReg .x12 = _; exact dim2
  have q28_3 : s3.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x28 = _; exact q28_2
  have q29_3 : s3.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x29 = _; exact q29_2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x1 = ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) := by
    change s2.getReg .x1  *  s2.getReg .x15 = _
    rw [q1_2, r2]
  have run3 : GuardedRuns regions image s2 s3 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 211 (.base (.MUL .x1 .x1 .x15)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 5 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 r3 q3_3 q4_3 q5_3 q6_3 q7_3 q28_3 q29_3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, r3, q3_3, q4_3, q5_3, q6_3, q7_3, q28_3, q29_3⟩


 theorem trace5_block11 {p : Nat} (hp0 : 0 < p) (hkp : 5 ≤ p) (hp_basis : p ≤ 6)
    (basis : Basis 5) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 5 regions)
    (pcstart : s.pc = 0x1350)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 5))
    (dimstart : s.getReg .x12 = word 5)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 69241 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr1 : s.getReg .x1 = ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))))
    (hr3 : s.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr4 : s.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr5 : s.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr6 : s.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr7 : s.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr28 : s.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64))) :
    ∃ finish, GuardedRuns regions image s finish 4 5 ∧ finish.pc = 0x1360 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 5) ∧ finish.getReg .x12 = word 5 ∧ finish.mem = (riscvDimensionInitial p image basis S 69241 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
  let s0 := execInstrBr s ((.LD .x30 .x10 32))
  have pc0 : s0.pc = 0x1354 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have q1_0 : s0.getReg .x1 = ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) := by
    change s.getReg .x1 = _; exact hr1
  have q3_0 : s0.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x3 = _; exact hr3
  have q4_0 : s0.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x4 = _; exact hr4
  have q5_0 : s0.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x5 = _; exact hr5
  have q6_0 : s0.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x6 = _; exact hr6
  have q7_0 : s0.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s.getReg .x7 = _; exact hr7
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 5) := by
    change s.getReg .x12 = _; exact dimstart
  have q28_0 : s0.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x28 = _; exact hr28
  have q29_0 : s0.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x29 = _; exact hr29
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x30 = (BitVec.ofInt 64 (basis 0 3)) := by
    change s.getMem (s.getReg .x10 + signExtend12 32) = _
    rw [basestart]
    change s.mem (word (source 5 0 3)) = _
    rw [memstart]
    change (riscvDimensionInitial p image basis S 69241 1).getMem (word (source 5 0 3)) = _
    exact initial_entry hkp hp_basis basis S ⟨0, by decide⟩ ⟨3, by decide⟩
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 212 (.base (.LD .x30 .x10 32)) (by decide) pcstart rfl)
    · change regions.permits image (s.getReg .x10 + signExtend12 32).toNat 8 false = true
      rw [basestart]
      change regions.permits image (word 0x200020).toNat 8 false = true
      exact access.inputAddress ⟨0, by decide⟩ ⟨3, by decide⟩
    · change (if accessValid (s.getReg .x10 + signExtend12 32) 8 then some s0 else none) = some s0
      rw [basestart]
      change (if accessValid (word 0x200020) 8 then some s0 else none) = some s0
      rw [access_word (by decide) (by decide)]; rfl
  let s1 := execInstrBr s0 ((.LD .x31 .x10 56))
  have pc1 : s1.pc = 0x1358 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have q1_1 : s1.getReg .x1 = ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) := by
    change s0.getReg .x1 = _; exact q1_0
  have q3_1 : s1.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x3 = _; exact q3_0
  have q4_1 : s1.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x4 = _; exact q4_0
  have q5_1 : s1.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x5 = _; exact q5_0
  have q6_1 : s1.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x6 = _; exact q6_0
  have q7_1 : s1.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s0.getReg .x7 = _; exact q7_0
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 5) := by
    change s0.getReg .x12 = _; exact dim0
  have q28_1 : s1.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x28 = _; exact q28_0
  have q29_1 : s1.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x29 = _; exact q29_0
  have q30_1 : s1.getReg .x30 = (BitVec.ofInt 64 (basis 0 3)) := by
    change s0.getReg .x30 = _; exact r0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x31 = (BitVec.ofInt 64 (basis 1 1)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 56) = _
    rw [base0]
    change s0.mem (word (source 5 1 1)) = _
    rw [mem0]
    change (riscvDimensionInitial p image basis S 69241 1).getMem (word (source 5 1 1)) = _
    exact initial_entry hkp hp_basis basis S ⟨1, by decide⟩ ⟨1, by decide⟩
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 213 (.base (.LD .x31 .x10 56)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + signExtend12 56).toNat 8 false = true
      rw [base0]
      change regions.permits image (word 0x200038).toNat 8 false = true
      exact access.inputAddress ⟨1, by decide⟩ ⟨1, by decide⟩
    · change (if accessValid (s0.getReg .x10 + signExtend12 56) 8 then some s1 else none) = some s1
      rw [base0]
      change (if accessValid (word 0x200038) 8 then some s1 else none) = some s1
      rw [access_word (by decide) (by decide)]; rfl
  let s2 := execInstrBr s1 ((.MUL .x30 .x30 .x31))
  have pc2 : s2.pc = 0x135c := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have q1_2 : s2.getReg .x1 = ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) := by
    change s1.getReg .x1 = _; exact q1_1
  have q3_2 : s2.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x3 = _; exact q3_1
  have q4_2 : s2.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x4 = _; exact q4_1
  have q5_2 : s2.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x5 = _; exact q5_1
  have q6_2 : s2.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x6 = _; exact q6_1
  have q7_2 : s2.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s1.getReg .x7 = _; exact q7_1
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 5) := by
    change s1.getReg .x12 = _; exact dim1
  have q28_2 : s2.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x28 = _; exact q28_1
  have q29_2 : s2.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x29 = _; exact q29_1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x30 = ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1))) := by
    change s1.getReg .x30  *  s1.getReg .x31 = _
    rw [q30_1, r1]
  have run2 : GuardedRuns regions image s1 s2 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 214 (.base (.MUL .x30 .x30 .x31)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.SUB .x8 .x1 .x30))
  have pc3 : s3.pc = 0x1360 := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have q3_3 : s3.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x3 = _; exact q3_2
  have q4_3 : s3.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x4 = _; exact q4_2
  have q5_3 : s3.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x5 = _; exact q5_2
  have q6_3 : s3.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x6 = _; exact q6_2
  have q7_3 : s3.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s2.getReg .x7 = _; exact q7_2
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 5) := by
    change s2.getReg .x12 = _; exact dim2
  have q28_3 : s3.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x28 = _; exact q28_2
  have q29_3 : s3.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x29 = _; exact q29_2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s2.getReg .x1  -  s2.getReg .x30 = _
    rw [q1_2, r2]
  have run3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 215 (.base (.SUB .x8 .x1 .x30)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 5 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 q3_3 q4_3 q5_3 q6_3 q7_3 r3 q28_3 q29_3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, q3_3, q4_3, q5_3, q6_3, q7_3, r3, q28_3, q29_3⟩


 theorem trace5_block12 {p : Nat} (hp0 : 0 < p) (hkp : 5 ≤ p) (hp_basis : p ≤ 6)
    (basis : Basis 5) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 5 regions)
    (pcstart : s.pc = 0x1360)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 5))
    (dimstart : s.getReg .x12 = word 5)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 69241 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr3 : s.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr4 : s.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr5 : s.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr6 : s.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr7 : s.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr8 : s.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr28 : s.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64))) :
    ∃ finish, GuardedRuns regions image s finish 4 5 ∧ finish.pc = 0x1370 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 5) ∧ finish.getReg .x12 = word 5 ∧ finish.mem = (riscvDimensionInitial p image basis S 69241 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x1 = ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) ∧ finish.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x30 = (BitVec.ofInt 64 (basis 0 4)) := by
  let s0 := execInstrBr s ((.LD .x1 .x10 16))
  have pc0 : s0.pc = 0x1364 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have q3_0 : s0.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x3 = _; exact hr3
  have q4_0 : s0.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x4 = _; exact hr4
  have q5_0 : s0.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x5 = _; exact hr5
  have q6_0 : s0.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x6 = _; exact hr6
  have q7_0 : s0.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s.getReg .x7 = _; exact hr7
  have q8_0 : s0.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s.getReg .x8 = _; exact hr8
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 5) := by
    change s.getReg .x12 = _; exact dimstart
  have q28_0 : s0.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x28 = _; exact hr28
  have q29_0 : s0.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x29 = _; exact hr29
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x1 = (BitVec.ofInt 64 (basis 0 1)) := by
    change s.getMem (s.getReg .x10 + signExtend12 16) = _
    rw [basestart]
    change s.mem (word (source 5 0 1)) = _
    rw [memstart]
    change (riscvDimensionInitial p image basis S 69241 1).getMem (word (source 5 0 1)) = _
    exact initial_entry hkp hp_basis basis S ⟨0, by decide⟩ ⟨1, by decide⟩
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 216 (.base (.LD .x1 .x10 16)) (by decide) pcstart rfl)
    · change regions.permits image (s.getReg .x10 + signExtend12 16).toNat 8 false = true
      rw [basestart]
      change regions.permits image (word 0x200010).toNat 8 false = true
      exact access.inputAddress ⟨0, by decide⟩ ⟨1, by decide⟩
    · change (if accessValid (s.getReg .x10 + signExtend12 16) 8 then some s0 else none) = some s0
      rw [basestart]
      change (if accessValid (word 0x200010) 8 then some s0 else none) = some s0
      rw [access_word (by decide) (by decide)]; rfl
  let s1 := execInstrBr s0 ((.LD .x15 .x10 80))
  have pc1 : s1.pc = 0x1368 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have q1_1 : s1.getReg .x1 = (BitVec.ofInt 64 (basis 0 1)) := by
    change s0.getReg .x1 = _; exact r0
  have q3_1 : s1.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x3 = _; exact q3_0
  have q4_1 : s1.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x4 = _; exact q4_0
  have q5_1 : s1.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x5 = _; exact q5_0
  have q6_1 : s1.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x6 = _; exact q6_0
  have q7_1 : s1.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s0.getReg .x7 = _; exact q7_0
  have q8_1 : s1.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s0.getReg .x8 = _; exact q8_0
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 5) := by
    change s0.getReg .x12 = _; exact dim0
  have q28_1 : s1.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x28 = _; exact q28_0
  have q29_1 : s1.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x29 = _; exact q29_0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x15 = (BitVec.ofInt 64 (basis 1 4)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 80) = _
    rw [base0]
    change s0.mem (word (source 5 1 4)) = _
    rw [mem0]
    change (riscvDimensionInitial p image basis S 69241 1).getMem (word (source 5 1 4)) = _
    exact initial_entry hkp hp_basis basis S ⟨1, by decide⟩ ⟨4, by decide⟩
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 217 (.base (.LD .x15 .x10 80)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + signExtend12 80).toNat 8 false = true
      rw [base0]
      change regions.permits image (word 0x200050).toNat 8 false = true
      exact access.inputAddress ⟨1, by decide⟩ ⟨4, by decide⟩
    · change (if accessValid (s0.getReg .x10 + signExtend12 80) 8 then some s1 else none) = some s1
      rw [base0]
      change (if accessValid (word 0x200050) 8 then some s1 else none) = some s1
      rw [access_word (by decide) (by decide)]; rfl
  let s2 := execInstrBr s1 ((.MUL .x1 .x1 .x15))
  have pc2 : s2.pc = 0x136c := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have q3_2 : s2.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x3 = _; exact q3_1
  have q4_2 : s2.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x4 = _; exact q4_1
  have q5_2 : s2.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x5 = _; exact q5_1
  have q6_2 : s2.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x6 = _; exact q6_1
  have q7_2 : s2.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s1.getReg .x7 = _; exact q7_1
  have q8_2 : s2.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s1.getReg .x8 = _; exact q8_1
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 5) := by
    change s1.getReg .x12 = _; exact dim1
  have q28_2 : s2.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x28 = _; exact q28_1
  have q29_2 : s2.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x29 = _; exact q29_1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x1 = ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) := by
    change s1.getReg .x1  *  s1.getReg .x15 = _
    rw [q1_1, r1]
  have run2 : GuardedRuns regions image s1 s2 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 218 (.base (.MUL .x1 .x1 .x15)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.LD .x30 .x10 40))
  have pc3 : s3.pc = 0x1370 := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have q1_3 : s3.getReg .x1 = ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) := by
    change s2.getReg .x1 = _; exact r2
  have q3_3 : s3.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x3 = _; exact q3_2
  have q4_3 : s3.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x4 = _; exact q4_2
  have q5_3 : s3.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x5 = _; exact q5_2
  have q6_3 : s3.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x6 = _; exact q6_2
  have q7_3 : s3.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s2.getReg .x7 = _; exact q7_2
  have q8_3 : s3.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s2.getReg .x8 = _; exact q8_2
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 5) := by
    change s2.getReg .x12 = _; exact dim2
  have q28_3 : s3.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x28 = _; exact q28_2
  have q29_3 : s3.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x29 = _; exact q29_2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x30 = (BitVec.ofInt 64 (basis 0 4)) := by
    change s2.getMem (s2.getReg .x10 + signExtend12 40) = _
    rw [base2]
    change s2.mem (word (source 5 0 4)) = _
    rw [mem2]
    change (riscvDimensionInitial p image basis S 69241 1).getMem (word (source 5 0 4)) = _
    exact initial_entry hkp hp_basis basis S ⟨0, by decide⟩ ⟨4, by decide⟩
  have run3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 219 (.base (.LD .x30 .x10 40)) (by decide) pc2 rfl)
    · change regions.permits image (s2.getReg .x10 + signExtend12 40).toNat 8 false = true
      rw [base2]
      change regions.permits image (word 0x200028).toNat 8 false = true
      exact access.inputAddress ⟨0, by decide⟩ ⟨4, by decide⟩
    · change (if accessValid (s2.getReg .x10 + signExtend12 40) 8 then some s3 else none) = some s3
      rw [base2]
      change (if accessValid (word 0x200028) 8 then some s3 else none) = some s3
      rw [access_word (by decide) (by decide)]; rfl
  have composed : GuardedRuns regions image s s3 4 5 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 q1_3 q3_3 q4_3 q5_3 q6_3 q7_3 q8_3 q28_3 q29_3 r3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, q1_3, q3_3, q4_3, q5_3, q6_3, q7_3, q8_3, q28_3, q29_3, r3⟩


 theorem trace5_block13 {p : Nat} (hp0 : 0 < p) (hkp : 5 ≤ p) (hp_basis : p ≤ 6)
    (basis : Basis 5) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 5 regions)
    (pcstart : s.pc = 0x1370)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 5))
    (dimstart : s.getReg .x12 = word 5)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 69241 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr1 : s.getReg .x1 = ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))))
    (hr3 : s.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr4 : s.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr5 : s.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr6 : s.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr7 : s.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr8 : s.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))))
    (hr28 : s.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr30 : s.getReg .x30 = (BitVec.ofInt 64 (basis 0 4))) :
    ∃ finish, GuardedRuns regions image s finish 4 5 ∧ finish.pc = 0x1380 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 5) ∧ finish.getReg .x12 = word 5 ∧ finish.mem = (riscvDimensionInitial p image basis S 69241 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x1 = (BitVec.ofInt 64 (basis 0 2)) ∧ finish.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) ∧ finish.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
  let s0 := execInstrBr s ((.LD .x31 .x10 56))
  have pc0 : s0.pc = 0x1374 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have q1_0 : s0.getReg .x1 = ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) := by
    change s.getReg .x1 = _; exact hr1
  have q3_0 : s0.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x3 = _; exact hr3
  have q4_0 : s0.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x4 = _; exact hr4
  have q5_0 : s0.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x5 = _; exact hr5
  have q6_0 : s0.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x6 = _; exact hr6
  have q7_0 : s0.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s.getReg .x7 = _; exact hr7
  have q8_0 : s0.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s.getReg .x8 = _; exact hr8
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 5) := by
    change s.getReg .x12 = _; exact dimstart
  have q28_0 : s0.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x28 = _; exact hr28
  have q29_0 : s0.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x29 = _; exact hr29
  have q30_0 : s0.getReg .x30 = (BitVec.ofInt 64 (basis 0 4)) := by
    change s.getReg .x30 = _; exact hr30
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x31 = (BitVec.ofInt 64 (basis 1 1)) := by
    change s.getMem (s.getReg .x10 + signExtend12 56) = _
    rw [basestart]
    change s.mem (word (source 5 1 1)) = _
    rw [memstart]
    change (riscvDimensionInitial p image basis S 69241 1).getMem (word (source 5 1 1)) = _
    exact initial_entry hkp hp_basis basis S ⟨1, by decide⟩ ⟨1, by decide⟩
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 220 (.base (.LD .x31 .x10 56)) (by decide) pcstart rfl)
    · change regions.permits image (s.getReg .x10 + signExtend12 56).toNat 8 false = true
      rw [basestart]
      change regions.permits image (word 0x200038).toNat 8 false = true
      exact access.inputAddress ⟨1, by decide⟩ ⟨1, by decide⟩
    · change (if accessValid (s.getReg .x10 + signExtend12 56) 8 then some s0 else none) = some s0
      rw [basestart]
      change (if accessValid (word 0x200038) 8 then some s0 else none) = some s0
      rw [access_word (by decide) (by decide)]; rfl
  let s1 := execInstrBr s0 ((.MUL .x30 .x30 .x31))
  have pc1 : s1.pc = 0x1378 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have q1_1 : s1.getReg .x1 = ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) := by
    change s0.getReg .x1 = _; exact q1_0
  have q3_1 : s1.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x3 = _; exact q3_0
  have q4_1 : s1.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x4 = _; exact q4_0
  have q5_1 : s1.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x5 = _; exact q5_0
  have q6_1 : s1.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x6 = _; exact q6_0
  have q7_1 : s1.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s0.getReg .x7 = _; exact q7_0
  have q8_1 : s1.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s0.getReg .x8 = _; exact q8_0
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 5) := by
    change s0.getReg .x12 = _; exact dim0
  have q28_1 : s1.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x28 = _; exact q28_0
  have q29_1 : s1.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x29 = _; exact q29_0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x30 = ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1))) := by
    change s0.getReg .x30  *  s0.getReg .x31 = _
    rw [q30_0, r0]
  have run1 : GuardedRuns regions image s0 s1 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 221 (.base (.MUL .x30 .x30 .x31)) (by decide) pc0 rfl)
    · rfl
    · rfl
  let s2 := execInstrBr s1 ((.SUB .x9 .x1 .x30))
  have pc2 : s2.pc = 0x137c := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have q3_2 : s2.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x3 = _; exact q3_1
  have q4_2 : s2.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x4 = _; exact q4_1
  have q5_2 : s2.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x5 = _; exact q5_1
  have q6_2 : s2.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x6 = _; exact q6_1
  have q7_2 : s2.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s1.getReg .x7 = _; exact q7_1
  have q8_2 : s2.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s1.getReg .x8 = _; exact q8_1
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 5) := by
    change s1.getReg .x12 = _; exact dim1
  have q28_2 : s2.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x28 = _; exact q28_1
  have q29_2 : s2.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x29 = _; exact q29_1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s1.getReg .x1  -  s1.getReg .x30 = _
    rw [q1_1, r1]
  have run2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 222 (.base (.SUB .x9 .x1 .x30)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.LD .x1 .x10 24))
  have pc3 : s3.pc = 0x1380 := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have q3_3 : s3.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x3 = _; exact q3_2
  have q4_3 : s3.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x4 = _; exact q4_2
  have q5_3 : s3.getReg .x5 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x5 = _; exact q5_2
  have q6_3 : s3.getReg .x6 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x6 = _; exact q6_2
  have q7_3 : s3.getReg .x7 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s2.getReg .x7 = _; exact q7_2
  have q8_3 : s3.getReg .x8 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 3))) - ((BitVec.ofInt 64 (basis 0 3)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s2.getReg .x8 = _; exact q8_2
  have q9_3 : s3.getReg .x9 = (((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 4))) - ((BitVec.ofInt 64 (basis 0 4)) * (BitVec.ofInt 64 (basis 1 1)))) := by
    change s2.getReg .x9 = _; exact r2
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 5) := by
    change s2.getReg .x12 = _; exact dim2
  have q28_3 : s3.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x28 = _; exact q28_2
  have q29_3 : s3.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s2.getReg .x29 = _; exact q29_2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x1 = (BitVec.ofInt 64 (basis 0 2)) := by
    change s2.getMem (s2.getReg .x10 + signExtend12 24) = _
    rw [base2]
    change s2.mem (word (source 5 0 2)) = _
    rw [mem2]
    change (riscvDimensionInitial p image basis S 69241 1).getMem (word (source 5 0 2)) = _
    exact initial_entry hkp hp_basis basis S ⟨0, by decide⟩ ⟨2, by decide⟩
  have run3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 223 (.base (.LD .x1 .x10 24)) (by decide) pc2 rfl)
    · change regions.permits image (s2.getReg .x10 + signExtend12 24).toNat 8 false = true
      rw [base2]
      change regions.permits image (word 0x200018).toNat 8 false = true
      exact access.inputAddress ⟨0, by decide⟩ ⟨2, by decide⟩
    · change (if accessValid (s2.getReg .x10 + signExtend12 24) 8 then some s3 else none) = some s3
      rw [base2]
      change (if accessValid (word 0x200018) 8 then some s3 else none) = some s3
      rw [access_word (by decide) (by decide)]; rfl
  have composed : GuardedRuns regions image s s3 4 5 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 r3 q3_3 q4_3 q5_3 q6_3 q7_3 q8_3 q9_3 q28_3 q29_3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, r3, q3_3, q4_3, q5_3, q6_3, q7_3, q8_3, q9_3, q28_3, q29_3⟩

end HermiteSVP.RiscvChallenge
