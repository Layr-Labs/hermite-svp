import Submission.DetAccum6
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

 theorem trace6_block7 {p : Nat} (hp0 : 0 < p) (hkp : 6 ≤ p) (hp_basis : p ≤ 6)
   (basis : Basis 6) (S : Nat) (s : State) (regions : MemoryRegions)
   (access : StaticAccess 6 regions) (scratch : ScratchAccess6 p S regions)
   (pcstart : s.pc = 0x17cc)
   (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
   (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 6))
   (dimstart : s.getReg .x12 = word 6)
   (scrstart : s.getReg .x15 = word (scratchBase6 p))
   (memstart : MemPreserved6 p basis S s)
   (hr0 : s.getReg .x0 = (0 : BitVec 64))
   (hr1 : s.getReg .x1 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)))
   (hr3 : s.getReg .x3 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)))
   (hr4 : s.getReg .x4 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)))
   (hr6 : s.getReg .x6 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)))
   (hr7 : s.getReg .x7 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)))
   (hr8 : s.getReg .x8 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)))
   (hr28 : s.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)))
   (hr29 : s.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64))) :
    ∃ finish, GuardedRuns regions image s finish 4 4 ∧ finish.pc = 0x17dc ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 6) ∧ finish.getReg .x12 = word 6 ∧ finish.getReg .x15 = word (scratchBase6 p) ∧ MemPreserved6 p basis S finish ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x1 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) ∧ finish.getReg .x3 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) ∧ finish.getReg .x4 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) ∧ finish.getReg .x6 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) ∧ finish.getReg .x7 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) ∧ finish.getReg .x8 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) ∧ finish.getReg .x9 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) ∧ finish.getReg .x13 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) ∧ finish.getReg .x14 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) ∧ finish.getReg .x16 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) ∧ finish.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) ∧ finish.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by
  let s0 := execInstrBr s ((.LD .x9 .x10 (104)))
  have pc0 : s0.pc = 0x17d0 := by change s.pc + 4 = _; rw [pcstart]; rfl
  have base0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := by change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = word 6 := by change s.getReg .x12 = _; exact dimstart
  have scr0 : s0.getReg .x15 = word (scratchBase6 p) := by change s.getReg .x15 = _; exact scrstart
  have mem0 : MemPreserved6 p basis S s0 := by exact memPreserved6_of_mem (s := s) (t := s0) (by rfl) memstart
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by change s.getReg .x0 = _; exact hr0
  have q0_1 : s0.getReg .x1 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) := by change s.getReg .x1 = _; exact hr1
  have q0_3 : s0.getReg .x3 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) := by change s.getReg .x3 = _; exact hr3
  have q0_4 : s0.getReg .x4 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by change s.getReg .x4 = _; exact hr4
  have q0_6 : s0.getReg .x6 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by change s.getReg .x6 = _; exact hr6
  have q0_7 : s0.getReg .x7 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) := by change s.getReg .x7 = _; exact hr7
  have q0_8 : s0.getReg .x8 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) := by change s.getReg .x8 = _; exact hr8
  have q0_9 : s0.getReg .x9 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) := by
    change s.getMem (s.getReg .x10 + signExtend12 (BitVec.ofNat 12 104)) = _
    rw [basestart]
    change s.getMem (word (source 6 2 0)) = _
    rw [memPreserved6_input hp_basis memstart ⟨2, by decide⟩ ⟨0, by decide⟩]
    exact initial_entry hkp hp_basis basis S ⟨2, by decide⟩ ⟨0, by decide⟩
  have q0_28 : s0.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by change s.getReg .x28 = _; exact hr28
  have q0_29 : s0.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by change s.getReg .x29 = _; exact hr29
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 499 (.base (.LD .x9 .x10 (104))) (by decide) pcstart rfl)
    · change regions.permits image (s.getReg .x10 + signExtend12 (BitVec.ofNat 12 104)).toNat 8 false = true
      rw [basestart]
      change regions.permits image (word (source 6 2 0)).toNat 8 false = true
      exact access.inputAddress ⟨2, by decide⟩ ⟨0, by decide⟩
    · change (if accessValid (s.getReg .x10 + signExtend12 (BitVec.ofNat 12 104)) 8 then some s0 else none) = some s0
      rw [basestart]
      change (if accessValid (word (source 6 2 0)) 8 then some s0 else none) = some s0
      rw [access_word (by decide) (by decide)]; rfl
  let s1 := execInstrBr s0 ((.LD .x13 .x10 (112)))
  have pc1 : s1.pc = 0x17d4 := by change s0.pc + 4 = _; rw [pc0]; rfl
  have base1 : s1.getReg .x10 = word DIMENSION_INPUT_BASE := by change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = word 6 := by change s0.getReg .x12 = _; exact dim0
  have scr1 : s1.getReg .x15 = word (scratchBase6 p) := by change s0.getReg .x15 = _; exact scr0
  have mem1 : MemPreserved6 p basis S s1 := by exact memPreserved6_of_mem (s := s0) (t := s1) (by rfl) mem0
  have q1_0 : s1.getReg .x0 = (0 : BitVec 64) := by change s0.getReg .x0 = _; exact q0_0
  have q1_1 : s1.getReg .x1 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) := by change s0.getReg .x1 = _; exact q0_1
  have q1_3 : s1.getReg .x3 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) := by change s0.getReg .x3 = _; exact q0_3
  have q1_4 : s1.getReg .x4 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by change s0.getReg .x4 = _; exact q0_4
  have q1_6 : s1.getReg .x6 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by change s0.getReg .x6 = _; exact q0_6
  have q1_7 : s1.getReg .x7 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) := by change s0.getReg .x7 = _; exact q0_7
  have q1_8 : s1.getReg .x8 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) := by change s0.getReg .x8 = _; exact q0_8
  have q1_9 : s1.getReg .x9 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) := by change s0.getReg .x9 = _; exact q0_9
  have q1_13 : s1.getReg .x13 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) := by
    change s0.getMem (s0.getReg .x10 + signExtend12 (BitVec.ofNat 12 112)) = _
    rw [base0]
    change s0.getMem (word (source 6 2 1)) = _
    rw [memPreserved6_input hp_basis mem0 ⟨2, by decide⟩ ⟨1, by decide⟩]
    exact initial_entry hkp hp_basis basis S ⟨2, by decide⟩ ⟨1, by decide⟩
  have q1_28 : s1.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by change s0.getReg .x28 = _; exact q0_28
  have q1_29 : s1.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by change s0.getReg .x29 = _; exact q0_29
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 500 (.base (.LD .x13 .x10 (112))) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x10 + signExtend12 (BitVec.ofNat 12 112)).toNat 8 false = true
      rw [base0]
      change regions.permits image (word (source 6 2 1)).toNat 8 false = true
      exact access.inputAddress ⟨2, by decide⟩ ⟨1, by decide⟩
    · change (if accessValid (s0.getReg .x10 + signExtend12 (BitVec.ofNat 12 112)) 8 then some s1 else none) = some s1
      rw [base0]
      change (if accessValid (word (source 6 2 1)) 8 then some s1 else none) = some s1
      rw [access_word (by decide) (by decide)]; rfl
  let s2 := execInstrBr s1 ((.LD .x14 .x10 (120)))
  have pc2 : s2.pc = 0x17d8 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have base2 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := by change s1.getReg .x10 = _; exact base1
  have out2 : s2.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s1.getReg .x11 = _; exact out1
  have dim2 : s2.getReg .x12 = word 6 := by change s1.getReg .x12 = _; exact dim1
  have scr2 : s2.getReg .x15 = word (scratchBase6 p) := by change s1.getReg .x15 = _; exact scr1
  have mem2 : MemPreserved6 p basis S s2 := by exact memPreserved6_of_mem (s := s1) (t := s2) (by rfl) mem1
  have q2_0 : s2.getReg .x0 = (0 : BitVec 64) := by change s1.getReg .x0 = _; exact q1_0
  have q2_1 : s2.getReg .x1 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) := by change s1.getReg .x1 = _; exact q1_1
  have q2_3 : s2.getReg .x3 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) := by change s1.getReg .x3 = _; exact q1_3
  have q2_4 : s2.getReg .x4 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by change s1.getReg .x4 = _; exact q1_4
  have q2_6 : s2.getReg .x6 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by change s1.getReg .x6 = _; exact q1_6
  have q2_7 : s2.getReg .x7 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) := by change s1.getReg .x7 = _; exact q1_7
  have q2_8 : s2.getReg .x8 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) := by change s1.getReg .x8 = _; exact q1_8
  have q2_9 : s2.getReg .x9 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) := by change s1.getReg .x9 = _; exact q1_9
  have q2_13 : s2.getReg .x13 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) := by change s1.getReg .x13 = _; exact q1_13
  have q2_14 : s2.getReg .x14 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
    change s1.getMem (s1.getReg .x10 + signExtend12 (BitVec.ofNat 12 120)) = _
    rw [base1]
    change s1.getMem (word (source 6 2 2)) = _
    rw [memPreserved6_input hp_basis mem1 ⟨2, by decide⟩ ⟨2, by decide⟩]
    exact initial_entry hkp hp_basis basis S ⟨2, by decide⟩ ⟨2, by decide⟩
  have q2_28 : s2.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by change s1.getReg .x28 = _; exact q1_28
  have q2_29 : s2.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by change s1.getReg .x29 = _; exact q1_29
  have run2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 501 (.base (.LD .x14 .x10 (120))) (by decide) pc1 rfl)
    · change regions.permits image (s1.getReg .x10 + signExtend12 (BitVec.ofNat 12 120)).toNat 8 false = true
      rw [base1]
      change regions.permits image (word (source 6 2 2)).toNat 8 false = true
      exact access.inputAddress ⟨2, by decide⟩ ⟨2, by decide⟩
    · change (if accessValid (s1.getReg .x10 + signExtend12 (BitVec.ofNat 12 120)) 8 then some s2 else none) = some s2
      rw [base1]
      change (if accessValid (word (source 6 2 2)) 8 then some s2 else none) = some s2
      rw [access_word (by decide) (by decide)]; rfl
  let s3 := execInstrBr s2 ((.LD .x16 .x10 (128)))
  have pc3 : s3.pc = 0x17dc := by change s2.pc + 4 = _; rw [pc2]; rfl
  have base3 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := by change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = word 6 := by change s2.getReg .x12 = _; exact dim2
  have scr3 : s3.getReg .x15 = word (scratchBase6 p) := by change s2.getReg .x15 = _; exact scr2
  have mem3 : MemPreserved6 p basis S s3 := by exact memPreserved6_of_mem (s := s2) (t := s3) (by rfl) mem2
  have q3_0 : s3.getReg .x0 = (0 : BitVec 64) := by change s2.getReg .x0 = _; exact q2_0
  have q3_1 : s3.getReg .x1 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨0, by decide⟩)) := by change s2.getReg .x1 = _; exact q2_1
  have q3_3 : s3.getReg .x3 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨1, by decide⟩)) := by change s2.getReg .x3 = _; exact q2_3
  have q3_4 : s3.getReg .x4 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨2, by decide⟩)) := by change s2.getReg .x4 = _; exact q2_4
  have q3_6 : s3.getReg .x6 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨3, by decide⟩)) := by change s2.getReg .x6 = _; exact q2_6
  have q3_7 : s3.getReg .x7 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨4, by decide⟩)) := by change s2.getReg .x7 = _; exact q2_7
  have q3_8 : s3.getReg .x8 = (BitVec.ofInt 64 (basis ⟨1, by decide⟩ ⟨5, by decide⟩)) := by change s2.getReg .x8 = _; exact q2_8
  have q3_9 : s3.getReg .x9 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨0, by decide⟩)) := by change s2.getReg .x9 = _; exact q2_9
  have q3_13 : s3.getReg .x13 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨1, by decide⟩)) := by change s2.getReg .x13 = _; exact q2_13
  have q3_14 : s3.getReg .x14 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨2, by decide⟩)) := by change s2.getReg .x14 = _; exact q2_14
  have q3_16 : s3.getReg .x16 = (BitVec.ofInt 64 (basis ⟨2, by decide⟩ ⟨3, by decide⟩)) := by
    change s2.getMem (s2.getReg .x10 + signExtend12 (BitVec.ofNat 12 128)) = _
    rw [base2]
    change s2.getMem (word (source 6 2 3)) = _
    rw [memPreserved6_input hp_basis mem2 ⟨2, by decide⟩ ⟨3, by decide⟩]
    exact initial_entry hkp hp_basis basis S ⟨2, by decide⟩ ⟨3, by decide⟩
  have q3_28 : s3.getReg .x28 = ((0 : BitVec 64) + (0 : BitVec 64)) := by change s2.getReg .x28 = _; exact q2_28
  have q3_29 : s3.getReg .x29 = ((0 : BitVec 64) + (0 : BitVec 64)) := by change s2.getReg .x29 = _; exact q2_29
  have run3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 502 (.base (.LD .x16 .x10 (128))) (by decide) pc2 rfl)
    · change regions.permits image (s2.getReg .x10 + signExtend12 (BitVec.ofNat 12 128)).toNat 8 false = true
      rw [base2]
      change regions.permits image (word (source 6 2 3)).toNat 8 false = true
      exact access.inputAddress ⟨2, by decide⟩ ⟨3, by decide⟩
    · change (if accessValid (s2.getReg .x10 + signExtend12 (BitVec.ofNat 12 128)) 8 then some s3 else none) = some s3
      rw [base2]
      change (if accessValid (word (source 6 2 3)) 8 then some s3 else none) = some s3
      rw [access_word (by decide) (by decide)]; rfl
  have composed : GuardedRuns regions image s s3 4 4 := by exact (((run0.thenDo run1).thenDo run2).thenDo run3)
  generalize s3 = finish at composed pc3 base3 out3 dim3 scr3 mem3 q3_0 q3_1 q3_3 q3_4 q3_6 q3_7 q3_8 q3_9 q3_13 q3_14 q3_16 q3_28 q3_29
  exact ⟨finish, composed, pc3, base3, out3, dim3, scr3, mem3, q3_0, q3_1, q3_3, q3_4, q3_6, q3_7, q3_8, q3_9, q3_13, q3_14, q3_16, q3_28, q3_29⟩

end HermiteSVP.RiscvChallenge
