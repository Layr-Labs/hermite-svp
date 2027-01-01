import Submission.Bounds
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

 theorem trace2_block0 {p : Nat} (hp0 : 0 < p) (hkp : 2 ≤ p) (hp_basis : p ≤ 5)
    (basis : Basis 2) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 2 regions)
    (pcstart : s.pc = 0x1000)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 2))
    (dimstart : s.getReg .x12 = word 2)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 41158 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64)) :
    ∃ finish, GuardedRuns regions image s finish 2 2 ∧ finish.pc = 0x1008 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 2) ∧ finish.getReg .x12 = word 2 ∧ finish.mem = (riscvDimensionInitial p image basis S 41158 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) := by
  let s0 := execInstrBr s ((.ADDI .x5 .x0 5))
  have pc0 : s0.pc = 0x1004 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 2)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 2) := by
    change s.getReg .x12 = _; exact dimstart
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x5 = (word 5) := by rfl
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 0 (.base (.ADDI .x5 .x0 5)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.BEQ .x12 .x5 684))
  have pc1 : s1.pc = 0x1008 := by
    have h12 : s0.getReg .x12 = word 2 := dim0
    have h5 : s0.getReg .x5 = word 5 := r0
    simp [s1, execInstrBr, h12, h5, pc0, word]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    dsimp [s1, execInstrBr]; split <;> simp [q0_0]
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    dsimp [s1, execInstrBr]; split <;> simp [base0]
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 2)) := by
    dsimp [s1, execInstrBr]; split <;> simp [out0]
  have dim1 : s1.getReg .x12 = (word 2) := by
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


 theorem trace2_block1 {p : Nat} (hp0 : 0 < p) (hkp : 2 ≤ p) (hp_basis : p ≤ 5)
    (basis : Basis 2) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 2 regions)
    (pcstart : s.pc = 0x1008)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 2))
    (dimstart : s.getReg .x12 = word 2)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 41158 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64)) :
    ∃ finish, GuardedRuns regions image s finish 2 2 ∧ finish.pc = 0x1010 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 2) ∧ finish.getReg .x12 = word 2 ∧ finish.mem = (riscvDimensionInitial p image basis S 41158 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) := by
  let s0 := execInstrBr s ((.ADDI .x5 .x0 4))
  have pc0 : s0.pc = 0x100c := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 2)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 2) := by
    change s.getReg .x12 = _; exact dimstart
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x5 = (word 4) := by rfl
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 2 (.base (.ADDI .x5 .x0 4)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.BEQ .x12 .x5 160))
  have pc1 : s1.pc = 0x1010 := by
    have h12 : s0.getReg .x12 = word 2 := dim0
    have h5 : s0.getReg .x5 = word 4 := r0
    simp [s1, execInstrBr, h12, h5, pc0, word]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    dsimp [s1, execInstrBr]; split <;> simp [q0_0]
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    dsimp [s1, execInstrBr]; split <;> simp [base0]
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 2)) := by
    dsimp [s1, execInstrBr]; split <;> simp [out0]
  have dim1 : s1.getReg .x12 = (word 2) := by
    dsimp [s1, execInstrBr]; split <;> simp [dim0]
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    dsimp [s1, execInstrBr]; split <;> first | exact mem0 | rfl
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 3 (.base (.BEQ .x12 .x5 160)) (by decide) pc0 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s1 2 2 := by
    exact (run0.thenDo run1)
  generalize s1 = finish at composed pc1 base1 out1 dim1 mem1 q0_1
  exact ⟨finish, composed, pc1, base1, out1, dim1, mem1, q0_1⟩


 theorem trace2_block2 {p : Nat} (hp0 : 0 < p) (hkp : 2 ≤ p) (hp_basis : p ≤ 5)
    (basis : Basis 2) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 2 regions)
    (pcstart : s.pc = 0x1010)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 2))
    (dimstart : s.getReg .x12 = word 2)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 41158 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64)) :
    ∃ finish, GuardedRuns regions image s finish 2 2 ∧ finish.pc = 0x1018 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 2) ∧ finish.getReg .x12 = word 2 ∧ finish.mem = (riscvDimensionInitial p image basis S 41158 1).mem ∧ finish.getReg .x0 = (0 : BitVec 64) := by
  let s0 := execInstrBr s ((.ADDI .x5 .x0 3))
  have pc0 : s0.pc = 0x1014 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by
    change s.getReg .x0 = _; exact hr0
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 2)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 2) := by
    change s.getReg .x12 = _; exact dimstart
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x5 = (word 3) := by rfl
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 4 (.base (.ADDI .x5 .x0 3)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.BEQ .x12 .x5 52))
  have pc1 : s1.pc = 0x1018 := by
    have h12 : s0.getReg .x12 = word 2 := dim0
    have h5 : s0.getReg .x5 = word 3 := r0
    simp [s1, execInstrBr, h12, h5, pc0, word]; rfl
  have q0_1 : s1.getReg .x0 = (0 : BitVec 64) := by
    dsimp [s1, execInstrBr]; split <;> simp [q0_0]
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    dsimp [s1, execInstrBr]; split <;> simp [base0]
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 2)) := by
    dsimp [s1, execInstrBr]; split <;> simp [out0]
  have dim1 : s1.getReg .x12 = (word 2) := by
    dsimp [s1, execInstrBr]; split <;> simp [dim0]
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    dsimp [s1, execInstrBr]; split <;> first | exact mem0 | rfl
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 5 (.base (.BEQ .x12 .x5 52)) (by decide) pc0 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s1 2 2 := by
    exact (run0.thenDo run1)
  generalize s1 = finish at composed pc1 base1 out1 dim1 mem1 q0_1
  exact ⟨finish, composed, pc1, base1, out1, dim1, mem1, q0_1⟩


 theorem trace2_block3 {p : Nat} (hp0 : 0 < p) (hkp : 2 ≤ p) (hp_basis : p ≤ 5)
    (basis : Basis 2) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 2 regions)
    (pcstart : s.pc = 0x1018)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 2))
    (dimstart : s.getReg .x12 = word 2)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 41158 1).mem)
    (hr0 : s.getReg .x0 = (0 : BitVec 64)) :
    ∃ finish, GuardedRuns regions image s finish 2 2 ∧ finish.pc = 0x1024 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 2) ∧ finish.getReg .x12 = word 2 ∧ finish.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
  let s0 := execInstrBr s ((.ADDI .x5 .x0 2))
  have pc0 : s0.pc = 0x101c := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 2)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 2) := by
    change s.getReg .x12 = _; exact dimstart
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x5 = (word 2) := by rfl
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 6 (.base (.ADDI .x5 .x0 2)) (by decide) pcstart rfl)
    · rfl
    · rfl
  let s1 := execInstrBr s0 ((.BEQ .x12 .x5 8))
  have pc1 : s1.pc = 0x1024 := by
    have h12 : s0.getReg .x12 = word 2 := dim0
    have h5 : s0.getReg .x5 = word 2 := r0
    simp [s1, execInstrBr, h12, h5, pc0, word]; rfl
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    dsimp [s1, execInstrBr]; split <;> simp [base0]
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 2)) := by
    dsimp [s1, execInstrBr]; split <;> simp [out0]
  have dim1 : s1.getReg .x12 = (word 2) := by
    dsimp [s1, execInstrBr]; split <;> simp [dim0]
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    dsimp [s1, execInstrBr]; split <;> first | exact mem0 | rfl
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 7 (.base (.BEQ .x12 .x5 8)) (by decide) pc0 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s1 2 2 := by
    exact (run0.thenDo run1)
  generalize s1 = finish at composed pc1 base1 out1 dim1 mem1
  exact ⟨finish, composed, pc1, base1, out1, dim1, mem1⟩


 theorem trace2_block4 {p : Nat} (hp0 : 0 < p) (hkp : 2 ≤ p) (hp_basis : p ≤ 5)
    (basis : Basis 2) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 2 regions)
    (pcstart : s.pc = 0x1024)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 2))
    (dimstart : s.getReg .x12 = word 2)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 41158 1).mem) :
    ∃ finish, GuardedRuns regions image s finish 4 5 ∧ finish.pc = 0x1034 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 2) ∧ finish.getReg .x12 = word 2 ∧ finish.mem = (riscvDimensionInitial p image basis S 41158 1).mem ∧ finish.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩))) ∧ finish.getReg .x30 = (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨1, by decide⟩)) := by
  let s0 := execInstrBr s ((.LD .x1 .x10 8))
  have pc0 : s0.pc = 0x1028 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 2)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 2) := by
    change s.getReg .x12 = _; exact dimstart
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x1 = (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) := by
    change s.getMem (s.getReg .x10 + signExtend12 8) = _
    rw [basestart]
    change s.mem (word (source 2 0 0)) = _
    rw [memstart]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 2 0 0)) = _
    exact initial_entry hkp hp_basis basis S ⟨0, by decide⟩ ⟨0, by decide⟩
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 9 (.base (.LD .x1 .x10 8)) (by decide) pcstart rfl)
    · change regions.permits image (s.getReg .x10 + signExtend12 8).toNat 8 false = true
      rw [basestart]
      change regions.permits image (word 0x200008).toNat 8 false = true
      exact access.inputAddress ⟨0, by decide⟩ ⟨0, by decide⟩
    · change (if accessValid (s.getReg .x10 + signExtend12 8) 8 then some s0 else none) = some s0
      rw [basestart]
      change (if accessValid (word 0x200008) 8 then some s0 else none) = some s0
      rw [access_word (by decide) (by decide)]; rfl
  let s1 := execInstrBr s0 ((.LD .x15 .x10 32))
  have pc1 : s1.pc = 0x102c := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q1_1 : s1.getReg .x1 = (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) := by
    change s0.getReg .x1 = _; exact r0
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 2)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 2) := by
    change s0.getReg .x12 = _; exact dim0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x15 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 32) = _
    rw [base0]
    change s0.mem (word (source 2 1 1)) = _
    rw [mem0]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 2 1 1)) = _
    exact initial_entry hkp hp_basis basis S ⟨1, by decide⟩ ⟨1, by decide⟩
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 10 (.base (.LD .x15 .x10 32)) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + signExtend12 32).toNat 8 false = true
      rw [base0]
      change regions.permits image (word 0x200020).toNat 8 false = true
      exact access.inputAddress ⟨1, by decide⟩ ⟨1, by decide⟩
    · change (if accessValid (s0.getReg .x10 + signExtend12 32) 8 then some s1 else none) = some s1
      rw [base0]
      change (if accessValid (word 0x200020) 8 then some s1 else none) = some s1
      rw [access_word (by decide) (by decide)]; rfl
  let s2 := execInstrBr s1 ((.MUL .x1 .x1 .x15))
  have pc2 : s2.pc = 0x1030 := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 2)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 2) := by
    change s1.getReg .x12 = _; exact dim1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩))) := by
    change s1.getReg .x1  *  s1.getReg .x15 = _
    rw [q1_1, r1]
  have run2 : GuardedRuns regions image s1 s2 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 11 (.base (.MUL .x1 .x1 .x15)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.LD .x30 .x10 16))
  have pc3 : s3.pc = 0x1034 := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have q1_3 : s3.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩))) := by
    change s2.getReg .x1 = _; exact r2
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 2)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 2) := by
    change s2.getReg .x12 = _; exact dim2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x30 = (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨1, by decide⟩)) := by
    change s2.getMem (s2.getReg .x10 + signExtend12 16) = _
    rw [base2]
    change s2.mem (word (source 2 0 1)) = _
    rw [mem2]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 2 0 1)) = _
    exact initial_entry hkp hp_basis basis S ⟨0, by decide⟩ ⟨1, by decide⟩
  have run3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 12 (.base (.LD .x30 .x10 16)) (by decide) pc2 rfl)
    · change regions.permits image (s2.getReg .x10 + signExtend12 16).toNat 8 false = true
      rw [base2]
      change regions.permits image (word 0x200010).toNat 8 false = true
      exact access.inputAddress ⟨0, by decide⟩ ⟨1, by decide⟩
    · change (if accessValid (s2.getReg .x10 + signExtend12 16) 8 then some s3 else none) = some s3
      rw [base2]
      change (if accessValid (word 0x200010) 8 then some s3 else none) = some s3
      rw [access_word (by decide) (by decide)]; rfl
  have composed : GuardedRuns regions image s s3 4 5 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q1_3 r3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q1_3, r3⟩


 theorem trace2_block5 {p : Nat} (hp0 : 0 < p) (hkp : 2 ≤ p) (hp_basis : p ≤ 5)
    (basis : Basis 2) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 2 regions)
    (pcstart : s.pc = 0x1034)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 2))
    (dimstart : s.getReg .x12 = word 2)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 41158 1).mem)
    (hr1 : s.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩))))
    (hr30 : s.getReg .x30 = (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨1, by decide⟩))) :
    ∃ finish, GuardedRuns regions image s finish 4 5 ∧ finish.pc = 0x1044 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 2) ∧ finish.getReg .x12 = word 2 ∧ finish.mem = (riscvDimensionInitial p image basis S 41158 1).mem ∧ finish.getReg .x28 = (((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)))) ∧ finish.getReg .x29 = ((((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)))).sshiftRight 63) := by
  let s0 := execInstrBr s ((.LD .x31 .x10 24))
  have pc0 : s0.pc = 0x1038 := by
    change s.pc + 4 = _; rw [pcstart]; rfl
  have q1_0 : s0.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩))) := by
    change s.getReg .x1 = _; exact hr1
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 2)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 2) := by
    change s.getReg .x12 = _; exact dimstart
  have q30_0 : s0.getReg .x30 = (BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨1, by decide⟩)) := by
    change s.getReg .x30 = _; exact hr30
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s.mem = _; exact memstart
  have r0 : s0.getReg .x31 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) := by
    change s.getMem (s.getReg .x10 + signExtend12 24) = _
    rw [basestart]
    change s.mem (word (source 2 1 0)) = _
    rw [memstart]
    change (riscvDimensionInitial p image basis S 41158 1).getMem (word (source 2 1 0)) = _
    exact initial_entry hkp hp_basis basis S ⟨1, by decide⟩ ⟨0, by decide⟩
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 13 (.base (.LD .x31 .x10 24)) (by decide) pcstart rfl)
    · change regions.permits image (s.getReg .x10 + signExtend12 24).toNat 8 false = true
      rw [basestart]
      change regions.permits image (word 0x200018).toNat 8 false = true
      exact access.inputAddress ⟨1, by decide⟩ ⟨0, by decide⟩
    · change (if accessValid (s.getReg .x10 + signExtend12 24) 8 then some s0 else none) = some s0
      rw [basestart]
      change (if accessValid (word 0x200018) 8 then some s0 else none) = some s0
      rw [access_word (by decide) (by decide)]; rfl
  let s1 := execInstrBr s0 ((.MUL .x30 .x30 .x31))
  have pc1 : s1.pc = 0x103c := by
    change s0.pc + 4 = _; rw [pc0]; rfl
  have q1_1 : s1.getReg .x1 = ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩))) := by
    change s0.getReg .x1 = _; exact q1_0
  have base1 : s1.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = (word (riscvDimensionOutputBase p 2)) := by
    change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = (word 2) := by
    change s0.getReg .x12 = _; exact dim0
  have mem1 : s1.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s0.mem = _; exact mem0
  have r1 : s1.getReg .x30 = ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩))) := by
    change s0.getReg .x30  *  s0.getReg .x31 = _
    rw [q30_0, r0]
  have run1 : GuardedRuns regions image s0 s1 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 14 (.base (.MUL .x30 .x30 .x31)) (by decide) pc0 rfl)
    · rfl
    · rfl
  let s2 := execInstrBr s1 ((.SUB .x28 .x1 .x30))
  have pc2 : s2.pc = 0x1040 := by
    change s1.pc + 4 = _; rw [pc1]; rfl
  have base2 : s2.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = (word (riscvDimensionOutputBase p 2)) := by
    change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = (word 2) := by
    change s1.getReg .x12 = _; exact dim1
  have mem2 : s2.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s1.mem = _; exact mem1
  have r2 : s2.getReg .x28 = (((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)))) := by
    change s1.getReg .x1  -  s1.getReg .x30 = _
    rw [q1_1, r1]
  have run2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 15 (.base (.SUB .x28 .x1 .x30)) (by decide) pc1 rfl)
    · rfl
    · rfl
  let s3 := execInstrBr s2 ((.SRAI .x29 .x28 63))
  have pc3 : s3.pc = 0x1044 := by
    change s2.pc + 4 = _; rw [pc2]; rfl
  have base3 : s3.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = (word (riscvDimensionOutputBase p 2)) := by
    change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = (word 2) := by
    change s2.getReg .x12 = _; exact dim2
  have q28_3 : s3.getReg .x28 = (((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)))) := by
    change s2.getReg .x28 = _; exact r2
  have mem3 : s3.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s2.mem = _; exact mem2
  have r3 : s3.getReg .x29 = ((((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)))).sshiftRight 63) := by
    change (s2.getReg .x28).sshiftRight 63 = _
    rw [r2]
  have run3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 16 (.base (.SRAI .x29 .x28 63)) (by decide) pc2 rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s3 4 5 := by
    exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 mem3 q28_3 r3
  exact ⟨finish, composed, pc3, base3, out3, dim3, mem3, q28_3, r3⟩


 theorem trace2_block6 {p : Nat} (hp0 : 0 < p) (hkp : 2 ≤ p) (hp_basis : p ≤ 5)
    (basis : Basis 2) (S : Nat) (s : State) (regions : MemoryRegions)
    (access : StaticAccess 2 regions)
    (pcstart : s.pc = 0x1044)
    (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 2))
    (dimstart : s.getReg .x12 = word 2)
    (memstart : s.mem = (riscvDimensionInitial p image basis S 41158 1).mem)
    (hr28 : s.getReg .x28 = (((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)))))
    (hr29 : s.getReg .x29 = ((((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)))).sshiftRight 63)) :
    ∃ finish, GuardedRuns regions image s finish 1 1 ∧ finish.pc = 0x1750 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 2) ∧ finish.getReg .x12 = word 2 ∧ finish.mem = (riscvDimensionInitial p image basis S 41158 1).mem ∧ finish.getReg .x28 = (((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)))) ∧ finish.getReg .x29 = ((((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)))).sshiftRight 63) := by
  let s0 := execInstrBr s ((.JAL .x0 1804))
  have pc0 : s0.pc = 0x1750 := by
    change s.pc + signExtend21 1804 = _; rw [pcstart]; rfl
  have base0 : s0.getReg .x10 = (word DIMENSION_INPUT_BASE) := by
    change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = (word (riscvDimensionOutputBase p 2)) := by
    change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = (word 2) := by
    change s.getReg .x12 = _; exact dimstart
  have q28_0 : s0.getReg .x28 = (((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)))) := by
    change s.getReg .x28 = _; exact hr28
  have q29_0 : s0.getReg .x29 = ((((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)))).sshiftRight 63) := by
    change s.getReg .x29 = _; exact hr29
  have mem0 : s0.mem = (riscvDimensionInitial p image basis S 41158 1).mem := by
    change s.mem = _; exact memstart
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 17 (.base (.JAL .x0 1804)) (by decide) pcstart rfl)
    · rfl
    · rfl
  have composed : GuardedRuns regions image s s0 1 1 := by
    exact run0
  generalize s0 = finish at composed pc0 base0 out0 dim0 mem0 q28_0 q29_0
  exact ⟨finish, composed, pc0, base0, out0, dim0, mem0, q28_0, q29_0⟩


 theorem trace2 {p : Nat} (hp0 : 0 < p) (hkp : 2 ≤ p) (hp_basis : p ≤ 5)
    (basis : Basis 2) (S : Nat) (regions : MemoryRegions)
    (input : RiscvDimensionInput p basis) (access : StaticAccess 2 regions) :
    let s := riscvDimensionInitial p image basis S 41158 1
    ∃ finish, GuardedRuns regions image s finish 17 19 ∧
      finish.pc = 0x1750 ∧
      finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧
      finish.getReg .x11 = word (riscvDimensionOutputBase p 2) ∧
      finish.getReg .x12 = word 2 ∧
      finish.mem = s.mem ∧
      pack (finish.getReg .x28) (finish.getReg .x29) = BitVec.ofInt 128 basis.det := by
  dsimp only
  have pcstart : (riscvDimensionInitial p image basis S 41158 1).pc = 0x1000 := by rfl
  have basestart : (riscvDimensionInitial p image basis S 41158 1).getReg .x10 = word DIMENSION_INPUT_BASE := by rfl
  have outstart : (riscvDimensionInitial p image basis S 41158 1).getReg .x11 = word (riscvDimensionOutputBase p 2) := by rfl
  have dimstart : (riscvDimensionInitial p image basis S 41158 1).getReg .x12 = word 2 := by rfl
  have memstart : (riscvDimensionInitial p image basis S 41158 1).mem = (riscvDimensionInitial p image basis S 41158 1).mem := rfl
  have hr0 : (riscvDimensionInitial p image basis S 41158 1).getReg .x0 = (0 : BitVec 64) := by rfl

  obtain ⟨t0, run0, pc0, base0, out0, dim0, mem0, hr0⟩ :=
    trace2_block0 hp0 hkp hp_basis basis S (riscvDimensionInitial p image basis S 41158 1) regions access pcstart basestart outstart dimstart memstart hr0
  obtain ⟨t1, run1, pc1, base1, out1, dim1, mem1, hr0⟩ :=
    trace2_block1 hp0 hkp hp_basis basis S t0 regions access pc0 base0 out0 dim0 mem0 hr0
  obtain ⟨t2, run2, pc2, base2, out2, dim2, mem2, hr0⟩ :=
    trace2_block2 hp0 hkp hp_basis basis S t1 regions access pc1 base1 out1 dim1 mem1 hr0
  obtain ⟨t3, run3, pc3, base3, out3, dim3, mem3⟩ :=
    trace2_block3 hp0 hkp hp_basis basis S t2 regions access pc2 base2 out2 dim2 mem2 hr0
  obtain ⟨t4, run4, pc4, base4, out4, dim4, mem4, hr1, hr30⟩ :=
    trace2_block4 hp0 hkp hp_basis basis S t3 regions access pc3 base3 out3 dim3 mem3
  obtain ⟨t5, run5, pc5, base5, out5, dim5, mem5, hr28, hr29⟩ :=
    trace2_block5 hp0 hkp hp_basis basis S t4 regions access pc4 base4 out4 dim4 mem4 hr1 hr30
  obtain ⟨t6, run6, pc6, base6, out6, dim6, mem6, hr28, hr29⟩ :=
    trace2_block6 hp0 hkp hp_basis basis S t5 regions access pc5 base5 out5 dim5 mem5 hr28 hr29
  refine ⟨t6, ((((((run0.thenDo run1).thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6), pc6, base6, out6, dim6, mem6, ?_⟩
  rw [hr28, hr29]
  have hlow : (((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨0, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩))) - ((BitVec.ofInt 64 (basis ⟨0, by decide⟩ ⟨1, by decide⟩)) * (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)))) = BitVec.ofInt 64 basis.det := by
    simp only [det2 basis, ofInt_sub64, BitVec.ofInt_mul, BitVec.ofInt_add]
    rfl
  rw [hlow, pack_sign]
  apply signExtend_ofInt64
  · exact det23_bounds (by omega) (by omega) hp_basis basis input |>.1
  · exact det23_bounds (by omega) (by omega) hp_basis basis input |>.2

end HermiteSVP.RiscvChallenge
