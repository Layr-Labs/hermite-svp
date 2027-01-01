import Submission.Bounds
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter


 theorem trace5_block0 {p : Nat} (hp0 : 0 < p) (hkp : 5 ≤ p) (hp_basis : p ≤ 5)
    (basis : Basis 5) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 5 regions)
    (pcstart : s.pc = 0x1000)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 5))
    (dimstart : s.getReg .x12 = word 5)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 41158 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64)) :
    ∃ finish, GuardedRuns regions image s finish 2 2 ∧ finish.pc = 0x12b0 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 5) ∧ finish.getReg .x12 = word 5 ∧ finish.mem = (riscvDimensionInitial p image basis S 41158 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) := by
  let s0 := execInstrBr s ((.ADDI .x5 .x0 5))
  have pc0 : s0.pc = 0x1004 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 5) := by
    change s.getReg .x12 = _; exact dimstart
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x5 = (word 5) := by rfl
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 0 (.base (.ADDI .x5 .x0 5)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.BEQ .x12 .x5 684))
  have pc1 : s1.pc = 0x12b0 := by
    have h12 : s0.getReg .x12 = word 5 := dim0
    have h5 : s0.getReg .x5 = word 5 := r0
    simp [s1, execInstrBr, h12, h5, pc0, word]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    dsimp [s1, execInstrBr]; split <;> simp [q0_0]
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    dsimp [s1, execInstrBr]; split <;> simp [base0]
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    dsimp [s1, execInstrBr]; split <;> simp [out0]
  have dim1 : s1.getReg .x12 = (word 5) := by
    dsimp [s1, execInstrBr]; split <;> simp [dim0]
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    dsimp [s1, execInstrBr]; split <;> first | exact mem0 | rfl
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 1 (.base (.BEQ .x12 .x5 684)) (by decide) pc0 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s1 2 2 := by
    exact (run0.thenDo run1)
  generalize s1 = finish at composed pc1 base1 out1 dim1 mem1 q0_1
  exact ⟨finish, composed, pc1, base1, out1, dim1, mem1, q0_1⟩


 theorem trace5_block1 {p : Nat} (hp0 : 0 < p) (hkp : 5 ≤ p) (hp_basis : p ≤ 5)
    (basis : Basis 5) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 5 regions)
    (pcstart : s.pc = 0x12b0)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 5))
    (dimstart : s.getReg .x12 = word 5)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 41158 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64)) :
    ∃ finish, GuardedRuns regions image s finish 4 4 ∧ finish.pc = 0x12c0 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 5) ∧ finish.getReg .x12 = word 5 ∧ finish.mem = (riscvDimensionInitial p image basis S 41158 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x1 = (BitVec.ofInt 64 (basis 0 0)) ∧ finish.getReg .x15 = (BitVec.ofInt 64 (basis 1 1)) ∧ finish.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
  let s0 := execInstrBr s ((.ADD .x28 .x0 .x0))
  have pc0 : s0.pc = 0x12b4 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 5) := by
    change s.getReg .x12 = _; exact dimstart
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s.getReg .x0  +  s.getReg .x0 = _
    rw [hr0]
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 172 (.base (.ADD .x28 .x0 .x0)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.ADD .x29 .x0 .x0))
  have pc1 : s1.pc = 0x12b8 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 5) := by
    change s0.getReg .x12 = _; exact dim0
  have q28_1 : s1.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x28 = _; exact r0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s0.getReg .x0  +  s0.getReg .x0 = _
    rw [q0_0]
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 173 (.base (.ADD .x29 .x0 .x0)) (by decide) pc0 rfl)
    · rfl
    · rfl
  let s2 := execInstrBr s1 ((.LD .x1 .x10 8))
  have pc2 : s2.pc = 0x12bc := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 5)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 5) := by
    change s1.getReg .x12 = _; exact dim1
  have q28_2 : s2.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x28 = _; exact q28_1
  have q29_2 : s2.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
    change s1.getReg .x29 = _; exact r1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x1 = (BitVec.ofInt 64 (basis 0 0)) := by
    change s1.getMem (s1.getReg .x10 + signExtend12 8) = _
    rw [base1]
    change s1.mem (word (source 5 0 0)) = _
    rw [mem1]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 5 0 0)) = _
    exact initial_entry hkp hp_basis basis S ⟨0, by decide⟩ ⟨0, by decide⟩
  have run2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 174 (.base (.LD .x1 .x10 8)) (by decide) pc1 rfl)
    · change regions.permits image (s1.getReg .x10 + signExtend12 8).toNat 8 false = true
      rw [base1]
      change regions.permits image (word 0x200008).toNat 8 false = true
      exact access.inputAddress ⟨0, by decide⟩ ⟨0, by decide⟩
    · change (if accessValid (s1.getReg .x10 + signExtend12 8) 8 then some s2 else none) = some s2
      rw [base1]
      change (if accessValid (word 0x200008) 8 then some s2 else none) = some s2
      rw [access_word (by decide) (by decide)]; rfl
  let s3 := execInstrBr s2 ((.LD .x15 .x10 56))
  have pc3 : s3.pc = 0x12c0 := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have q1_3 : s3.getReg .x1 = (BitVec.ofInt 64 (basis 0 0)) := by
    change s2.getReg .x1 = _; exact r2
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
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x15 = (BitVec.ofInt 64 (basis 1 1)) := by
    change s2.getMem (s2.getReg .x10 + signExtend12 56) = _
    rw [base2]
    change s2.mem (word (source 5 1 1)) = _
    rw [mem2]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 5 1 1)) = _
    exact initial_entry hkp hp_basis basis S ⟨1, by decide⟩ ⟨1, by decide⟩
  have run3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 175 (.base (.LD .x15 .x10 56)) (by decide) pc2 rfl)
    · change regions.permits image (s2.getReg .x10 + signExtend12 56).toNat 8 false = true
      rw [base2]
      change regions.permits image (word 0x200038).toNat 8 false = true
      exact access.inputAddress ⟨1, by decide⟩ ⟨1, by decide⟩
    · change (if accessValid (s2.getReg .x10 + signExtend12 56) 8 then some s3 else none) = some s3
      rw [base2]
      change (if accessValid (word 0x200038) 8 then some s3 else none) = some s3
      rw [access_word (by decide) (by decide)]; rfl
  have composed : GuardedRuns regions image s s3 4 4 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 q1_3 r3 q28_3 q29_3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, q1_3, r3, q28_3, q29_3⟩


 theorem trace5_block2 {p : Nat} (hp0 : 0 < p) (hkp : 5 ≤ p) (hp_basis : p ≤ 5)
    (basis : Basis 5) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 5 regions)
    (pcstart : s.pc = 0x12c0)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 5))
    (dimstart : s.getReg .x12 = word 5)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 41158 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr1 : s.getReg .x1 = (BitVec.ofInt 64 (basis 0 0)))
    (hr15 : s.getReg .x15 = (BitVec.ofInt 64 (basis 1 1)))
    (hr28 : s.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64))) :
    ∃ finish, GuardedRuns regions image s finish 4 6 ∧ finish.pc = 0x12d0 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 5) ∧ finish.getReg .x12 = word 5 ∧ finish.mem = (riscvDimensionInitial p image basis S 41158 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x1 = ((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) ∧ finish.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x30 = ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0))) := by
  let s0 := execInstrBr s ((.MUL .x1 .x1 .x15))
  have pc0 : s0.pc = 0x12c4 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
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
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x1 = ((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) := by
    change s.getReg .x1  *  s.getReg .x15 = _
    rw [hr1, hr15]
  have run0 : GuardedRuns regions image s s0 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 176 (.base (.MUL .x1 .x1 .x15)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.LD .x30 .x10 16))
  have pc1 : s1.pc = 0x12c8 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have q1_1 : s1.getReg .x1 = ((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) := by
    change s0.getReg .x1 = _; exact r0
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
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x30 = (BitVec.ofInt 64 (basis 0 1)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 16) = _
    rw [base0]
    change s0.mem (word (source 5 0 1)) = _
    rw [mem0]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 5 0 1)) = _
    exact initial_entry hkp hp_basis basis S ⟨0, by decide⟩ ⟨1, by decide⟩
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 177 (.base (.LD .x30 .x10 16)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + signExtend12 16).toNat 8 false = true
      rw [base0]
      change regions.permits image (word 0x200010).toNat 8 false = true
      exact access.inputAddress ⟨0, by decide⟩ ⟨1, by decide⟩
    · change (if accessValid (s0.getReg .x10 + signExtend12 16) 8 then some s1 else none) = some s1
      rw [base0]
      change (if accessValid (word 0x200010) 8 then some s1 else none) = some s1
      rw [access_word (by decide) (by decide)]; rfl
  let s2 := execInstrBr s1 ((.LD .x31 .x10 48))
  have pc2 : s2.pc = 0x12cc := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have q1_2 : s2.getReg .x1 = ((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) := by
    change s1.getReg .x1 = _; exact q1_1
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
  have q30_2 : s2.getReg .x30 = (BitVec.ofInt 64 (basis 0 1)) := by
    change s1.getReg .x30 = _; exact r1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x31 = (BitVec.ofInt 64 (basis 1 0)) := by
    change s1.getMem (s1.getReg .x10 + signExtend12 48) = _
    rw [base1]
    change s1.mem (word (source 5 1 0)) = _
    rw [mem1]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 5 1 0)) = _
    exact initial_entry hkp hp_basis basis S ⟨1, by decide⟩ ⟨0, by decide⟩
  have run2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 178 (.base (.LD .x31 .x10 48)) (by decide) pc1 rfl)
    · change regions.permits image (s1.getReg .x10 + signExtend12 48).toNat 8 false = true
      rw [base1]
      change regions.permits image (word 0x200030).toNat 8 false = true
      exact access.inputAddress ⟨1, by decide⟩ ⟨0, by decide⟩
    · change (if accessValid (s1.getReg .x10 + signExtend12 48) 8 then some s2 else none) = some s2
      rw [base1]
      change (if accessValid (word 0x200030) 8 then some s2 else none) = some s2
      rw [access_word (by decide) (by decide)]; rfl
  let s3 := execInstrBr s2 ((.MUL .x30 .x30 .x31))
  have pc3 : s3.pc = 0x12d0 := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have q1_3 : s3.getReg .x1 = ((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) := by
    change s2.getReg .x1 = _; exact q1_2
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
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x30 = ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0))) := by
    change s2.getReg .x30  *  s2.getReg .x31 = _
    rw [q30_2, r2]
  have run3 : GuardedRuns regions image s2 s3 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 179 (.base (.MUL .x30 .x30 .x31)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 6 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 q1_3 q28_3 q29_3 r3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, q1_3, q28_3, q29_3, r3⟩


 theorem trace5_block3 {p : Nat} (hp0 : 0 < p) (hkp : 5 ≤ p) (hp_basis : p ≤ 5)
    (basis : Basis 5) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 5 regions)
    (pcstart : s.pc = 0x12d0)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 5))
    (dimstart : s.getReg .x12 = word 5)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 41158 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr1 : s.getReg .x1 = ((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))))
    (hr28 : s.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr30 : s.getReg .x30 = ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) :
    ∃ finish, GuardedRuns regions image s finish 4 5 ∧ finish.pc = 0x12e0 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 5) ∧ finish.getReg .x12 = word 5 ∧ finish.mem = (riscvDimensionInitial p image basis S 41158 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x1 = ((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) ∧ finish.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
  let s0 := execInstrBr s ((.SUB .x3 .x1 .x30))
  have pc0 : s0.pc = 0x12d4 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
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
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x1  -  s.getReg .x30 = _
    rw [hr1, hr30]
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 180 (.base (.SUB .x3 .x1 .x30)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.LD .x1 .x10 8))
  have pc1 : s1.pc = 0x12d8 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have q3_1 : s1.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x3 = _; exact r0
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
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x1 = (BitVec.ofInt 64 (basis 0 0)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 8) = _
    rw [base0]
    change s0.mem (word (source 5 0 0)) = _
    rw [mem0]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 5 0 0)) = _
    exact initial_entry hkp hp_basis basis S ⟨0, by decide⟩ ⟨0, by decide⟩
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 181 (.base (.LD .x1 .x10 8)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + signExtend12 8).toNat 8 false = true
      rw [base0]
      change regions.permits image (word 0x200008).toNat 8 false = true
      exact access.inputAddress ⟨0, by decide⟩ ⟨0, by decide⟩
    · change (if accessValid (s0.getReg .x10 + signExtend12 8) 8 then some s1 else none) = some s1
      rw [base0]
      change (if accessValid (word 0x200008) 8 then some s1 else none) = some s1
      rw [access_word (by decide) (by decide)]; rfl
  let s2 := execInstrBr s1 ((.LD .x15 .x10 64))
  have pc2 : s2.pc = 0x12dc := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have q1_2 : s2.getReg .x1 = (BitVec.ofInt 64 (basis 0 0)) := by
    change s1.getReg .x1 = _; exact r1
  have q3_2 : s2.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x3 = _; exact q3_1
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
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x15 = (BitVec.ofInt 64 (basis 1 2)) := by
    change s1.getMem (s1.getReg .x10 + signExtend12 64) = _
    rw [base1]
    change s1.mem (word (source 5 1 2)) = _
    rw [mem1]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 5 1 2)) = _
    exact initial_entry hkp hp_basis basis S ⟨1, by decide⟩ ⟨2, by decide⟩
  have run2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 182 (.base (.LD .x15 .x10 64)) (by decide) pc1 rfl)
    · change regions.permits image (s1.getReg .x10 + signExtend12 64).toNat 8 false = true
      rw [base1]
      change regions.permits image (word 0x200040).toNat 8 false = true
      exact access.inputAddress ⟨1, by decide⟩ ⟨2, by decide⟩
    · change (if accessValid (s1.getReg .x10 + signExtend12 64) 8 then some s2 else none) = some s2
      rw [base1]
      change (if accessValid (word 0x200040) 8 then some s2 else none) = some s2
      rw [access_word (by decide) (by decide)]; rfl
  let s3 := execInstrBr s2 ((.MUL .x1 .x1 .x15))
  have pc3 : s3.pc = 0x12e0 := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have q3_3 : s3.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x3 = _; exact q3_2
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
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x1 = ((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) := by
    change s2.getReg .x1  *  s2.getReg .x15 = _
    rw [q1_2, r2]
  have run3 : GuardedRuns regions image s2 s3 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 183 (.base (.MUL .x1 .x1 .x15)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 5 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 r3 q3_3 q28_3 q29_3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, r3, q3_3, q28_3, q29_3⟩


 theorem trace5_block4 {p : Nat} (hp0 : 0 < p) (hkp : 5 ≤ p) (hp_basis : p ≤ 5)
    (basis : Basis 5) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 5 regions)
    (pcstart : s.pc = 0x12e0)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 5))
    (dimstart : s.getReg .x12 = word 5)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 41158 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr1 : s.getReg .x1 = ((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))))
    (hr3 : s.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr28 : s.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64))) :
    ∃ finish, GuardedRuns regions image s finish 4 5 ∧ finish.pc = 0x12f0 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 5) ∧ finish.getReg .x12 = word 5 ∧ finish.mem = (riscvDimensionInitial p image basis S 41158 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
  let s0 := execInstrBr s ((.LD .x30 .x10 24))
  have pc0 : s0.pc = 0x12e4 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have q1_0 : s0.getReg .x1 = ((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) := by
    change s.getReg .x1 = _; exact hr1
  have q3_0 : s0.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x3 = _; exact hr3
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
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x30 = (BitVec.ofInt 64 (basis 0 2)) := by
    change s.getMem (s.getReg .x10 + signExtend12 24) = _
    rw [basestart]
    change s.mem (word (source 5 0 2)) = _
    rw [memstart]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 5 0 2)) = _
    exact initial_entry hkp hp_basis basis S ⟨0, by decide⟩ ⟨2, by decide⟩
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 184 (.base (.LD .x30 .x10 24)) (by decide) pcstart rfl)
    · change regions.permits image (s.getReg .x10 + signExtend12 24).toNat 8 false = true
      rw [basestart]
      change regions.permits image (word 0x200018).toNat 8 false = true
      exact access.inputAddress ⟨0, by decide⟩ ⟨2, by decide⟩
    · change (if accessValid (s.getReg .x10 + signExtend12 24) 8 then some s0 else none) = some s0
      rw [basestart]
      change (if accessValid (word 0x200018) 8 then some s0 else none) = some s0
      rw [access_word (by decide) (by decide)]; rfl
  let s1 := execInstrBr s0 ((.LD .x31 .x10 48))
  have pc1 : s1.pc = 0x12e8 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have q1_1 : s1.getReg .x1 = ((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) := by
    change s0.getReg .x1 = _; exact q1_0
  have q3_1 : s1.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x3 = _; exact q3_0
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
  have q30_1 : s1.getReg .x30 = (BitVec.ofInt 64 (basis 0 2)) := by
    change s0.getReg .x30 = _; exact r0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x31 = (BitVec.ofInt 64 (basis 1 0)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 48) = _
    rw [base0]
    change s0.mem (word (source 5 1 0)) = _
    rw [mem0]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 5 1 0)) = _
    exact initial_entry hkp hp_basis basis S ⟨1, by decide⟩ ⟨0, by decide⟩
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 185 (.base (.LD .x31 .x10 48)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + signExtend12 48).toNat 8 false = true
      rw [base0]
      change regions.permits image (word 0x200030).toNat 8 false = true
      exact access.inputAddress ⟨1, by decide⟩ ⟨0, by decide⟩
    · change (if accessValid (s0.getReg .x10 + signExtend12 48) 8 then some s1 else none) = some s1
      rw [base0]
      change (if accessValid (word 0x200030) 8 then some s1 else none) = some s1
      rw [access_word (by decide) (by decide)]; rfl
  let s2 := execInstrBr s1 ((.MUL .x30 .x30 .x31))
  have pc2 : s2.pc = 0x12ec := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have q1_2 : s2.getReg .x1 = ((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) := by
    change s1.getReg .x1 = _; exact q1_1
  have q3_2 : s2.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x3 = _; exact q3_1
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
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x30 = ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0))) := by
    change s1.getReg .x30  *  s1.getReg .x31 = _
    rw [q30_1, r1]
  have run2 : GuardedRuns regions image s1 s2 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 186 (.base (.MUL .x30 .x30 .x31)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.SUB .x4 .x1 .x30))
  have pc3 : s3.pc = 0x12f0 := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have q3_3 : s3.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x3 = _; exact q3_2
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
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x1  -  s2.getReg .x30 = _
    rw [q1_2, r2]
  have run3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 187 (.base (.SUB .x4 .x1 .x30)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 5 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 q3_3 r3 q28_3 q29_3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, q3_3, r3, q28_3, q29_3⟩


 theorem trace5_block5 {p : Nat} (hp0 : 0 < p) (hkp : 5 ≤ p) (hp_basis : p ≤ 5)
    (basis : Basis 5) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 5 regions)
    (pcstart : s.pc = 0x12f0)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 5))
    (dimstart : s.getReg .x12 = word 5)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 41158 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64))
    (hr3 : s.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr4 : s.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))))
    (hr28 : s.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)))
    (hr29 : s.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64))) :
    ∃ finish, GuardedRuns regions image s finish 4 5 ∧ finish.pc = 0x1300 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 5) ∧ finish.getReg .x12 = word 5 ∧ finish.mem = (riscvDimensionInitial p image basis S 41158 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x1 = ((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) ∧ finish.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) ∧ finish.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x30 = (BitVec.ofInt 64 (basis 0 3)) := by
  let s0 := execInstrBr s ((.LD .x1 .x10 8))
  have pc0 : s0.pc = 0x12f4 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have q3_0 : s0.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x3 = _; exact hr3
  have q4_0 : s0.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s.getReg .x4 = _; exact hr4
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
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x1 = (BitVec.ofInt 64 (basis 0 0)) := by
    change s.getMem (s.getReg .x10 + signExtend12 8) = _
    rw [basestart]
    change s.mem (word (source 5 0 0)) = _
    rw [memstart]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 5 0 0)) = _
    exact initial_entry hkp hp_basis basis S ⟨0, by decide⟩ ⟨0, by decide⟩
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 188 (.base (.LD .x1 .x10 8)) (by decide) pcstart rfl)
    · change regions.permits image (s.getReg .x10 + signExtend12 8).toNat 8 false = true
      rw [basestart]
      change regions.permits image (word 0x200008).toNat 8 false = true
      exact access.inputAddress ⟨0, by decide⟩ ⟨0, by decide⟩
    · change (if accessValid (s.getReg .x10 + signExtend12 8) 8 then some s0 else none) = some s0
      rw [basestart]
      change (if accessValid (word 0x200008) 8 then some s0 else none) = some s0
      rw [access_word (by decide) (by decide)]; rfl
  let s1 := execInstrBr s0 ((.LD .x15 .x10 72))
  have pc1 : s1.pc = 0x12f8 := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    change s0.getReg .x0 = _; exact q0_0
  have q1_1 : s1.getReg .x1 = (BitVec.ofInt 64 (basis 0 0)) := by
    change s0.getReg .x1 = _; exact r0
  have q3_1 : s1.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x3 = _; exact q3_0
  have q4_1 : s1.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s0.getReg .x4 = _; exact q4_0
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
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x15 = (BitVec.ofInt 64 (basis 1 3)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 72) = _
    rw [base0]
    change s0.mem (word (source 5 1 3)) = _
    rw [mem0]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 5 1 3)) = _
    exact initial_entry hkp hp_basis basis S ⟨1, by decide⟩ ⟨3, by decide⟩
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 189 (.base (.LD .x15 .x10 72)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + signExtend12 72).toNat 8 false = true
      rw [base0]
      change regions.permits image (word 0x200048).toNat 8 false = true
      exact access.inputAddress ⟨1, by decide⟩ ⟨3, by decide⟩
    · change (if accessValid (s0.getReg .x10 + signExtend12 72) 8 then some s1 else none) = some s1
      rw [base0]
      change (if accessValid (word 0x200048) 8 then some s1 else none) = some s1
      rw [access_word (by decide) (by decide)]; rfl
  let s2 := execInstrBr s1 ((.MUL .x1 .x1 .x15))
  have pc2 : s2.pc = 0x12fc := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have q0_2 : s2.getReg .x0 = (0 : BitVec 64) := by
    change s1.getReg .x0 = _; exact q0_1
  have q3_2 : s2.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x3 = _; exact q3_1
  have q4_2 : s2.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s1.getReg .x4 = _; exact q4_1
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
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x1 = ((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) := by
    change s1.getReg .x1  *  s1.getReg .x15 = _
    rw [q1_1, r1]
  have run2 : GuardedRuns regions image s1 s2 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 190 (.base (.MUL .x1 .x1 .x15)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.LD .x30 .x10 32))
  have pc3 : s3.pc = 0x1300 := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q0_3 : s3.getReg .x0 = (0 : BitVec 64) := by
    change s2.getReg .x0 = _; exact q0_2
  have q1_3 : s3.getReg .x1 = ((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 3))) := by
    change s2.getReg .x1 = _; exact r2
  have q3_3 : s3.getReg .x3 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 1))) - ((BitVec.ofInt 64 (basis 0 1)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x3 = _; exact q3_2
  have q4_3 : s3.getReg .x4 = (((BitVec.ofInt 64 (basis 0 0)) * (BitVec.ofInt 64 (basis 1 2))) - ((BitVec.ofInt 64 (basis 0 2)) * (BitVec.ofInt 64 (basis 1 0)))) := by
    change s2.getReg .x4 = _; exact q4_2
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
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x30 = (BitVec.ofInt 64 (basis 0 3)) := by
    change s2.getMem (s2.getReg .x10 + signExtend12 32) = _
    rw [base2]
    change s2.mem (word (source 5 0 3)) = _
    rw [mem2]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 5 0 3)) = _
    exact initial_entry hkp hp_basis basis S ⟨0, by decide⟩ ⟨3, by decide⟩
  have run3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 191 (.base (.LD .x30 .x10 32)) (by decide) pc2 rfl)
    · change regions.permits image (s2.getReg .x10 + signExtend12 32).toNat 8 false = true
      rw [base2]
      change regions.permits image (word 0x200020).toNat 8 false = true
      exact access.inputAddress ⟨0, by decide⟩ ⟨3, by decide⟩
    · change (if accessValid (s2.getReg .x10 + signExtend12 32) 8 then some s3 else none) = some s3
      rw [base2]
      change (if accessValid (word 0x200020) 8 then some s3 else none) = some s3
      rw [access_word (by decide) (by decide)]; rfl
  have composed : GuardedRuns regions image s s3 4 5 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q0_3 q1_3 q3_3 q4_3 q28_3 q29_3 r3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q0_3, q1_3, q3_3, q4_3, q28_3, q29_3, r3⟩

end HermiteSVP.RiscvChallenge
