import Submission.DetAccum6
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

 theorem trace6_block158a {p : Nat} (hp0 : 0 < p) (hkp : 6 ≤ p) (hp_basis : p ≤ 6)
   (basis : Basis 6) (S : Nat) (s : State) (regions : MemoryRegions)
   (access : StaticAccess 6 regions) (scratch : ScratchAccess6 p S regions)
   (pcstart : s.pc = 0x213c)
   (basestart : s.getReg .x10 = word DIMENSION_INPUT_BASE)
   (outstart : s.getReg .x11 = word (riscvDimensionOutputBase p 6))
   (dimstart : s.getReg .x12 = word 6)
   (scrstart : s.getReg .x15 = word (scratchBase6 p))
   (memstart : MemPreserved6 p basis S s)
   (hr0 : s.getReg .x0 = (0 : BitVec 64))
   (hr28 : s.getReg .x28 = (acc6Lo20 basis))
   (hr29 : s.getReg .x29 = (acc6Hi20 basis))
   (hm0 : s.getMem (word (scratchBase6 p + 0)) = (0 : BitVec 64))
   (hm8 : s.getMem (word (scratchBase6 p + 8)) = (0 : BitVec 64))
   (hm16 : s.getMem (word (scratchBase6 p + 16)) = (0 : BitVec 64))
   (hm24 : s.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64)) :
    ∃ finish, GuardedRuns regions image s finish 2 2 ∧ finish.pc = 0x2144 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 6) ∧ finish.getReg .x12 = word 6 ∧ finish.getReg .x15 = word (scratchBase6 p) ∧ MemPreserved6 p basis S finish ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x28 = (acc6Lo20 basis) ∧ finish.getReg .x29 = (acc6Hi20 basis) ∧ finish.getMem (word (scratchBase6 p + 0)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 8)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 16)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 32)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 40)) = (0 : BitVec 64) := by
  let s0 := execInstrBr s ((.SD .x15 .x0 (32)))
  have pc0 : s0.pc = 0x2140 := by change s.pc + 4 = _; rw [pcstart]; rfl
  have base0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := by change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = word 6 := by change s.getReg .x12 = _; exact dimstart
  have scr0 : s0.getReg .x15 = word (scratchBase6 p) := by change s.getReg .x15 = _; exact scrstart
  have mem0 : MemPreserved6 p basis S s0 := by
    apply memPreserved6_of_mem (s := s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 32)) (s.getReg .x0)) (t := s0) (by rfl)
    rw [scrstart]
    rw [scratchAddress6_word p 32 (by decide)]
    exact memPreserved6_store memstart 32 (by decide) (by decide) _
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by change s.getReg .x0 = _; exact hr0
  have q0_28 : s0.getReg .x28 = (acc6Lo20 basis) := by change s.getReg .x28 = _; exact hr28
  have q0_29 : s0.getReg .x29 = (acc6Hi20 basis) := by change s.getReg .x29 = _; exact hr29
  have m0_0 : s0.getMem (word (scratchBase6 p + 0)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 32)) (s.getReg .x0)).getMem (word (scratchBase6 p + 0)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 32 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 0) (b := 32) (by decide) (by decide) (by decide))]
    exact hm0
  have m0_8 : s0.getMem (word (scratchBase6 p + 8)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 32)) (s.getReg .x0)).getMem (word (scratchBase6 p + 8)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 32 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 8) (b := 32) (by decide) (by decide) (by decide))]
    exact hm8
  have m0_16 : s0.getMem (word (scratchBase6 p + 16)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 32)) (s.getReg .x0)).getMem (word (scratchBase6 p + 16)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 32 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 16) (b := 32) (by decide) (by decide) (by decide))]
    exact hm16
  have m0_24 : s0.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 32)) (s.getReg .x0)).getMem (word (scratchBase6 p + 24)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 32 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 24) (b := 32) (by decide) (by decide) (by decide))]
    exact hm24
  have m0_32 : s0.getMem (word (scratchBase6 p + 32)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 32)) (s.getReg .x0)).getMem (word (scratchBase6 p + 32)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 32 (by decide)]
    rw [readMem_writeMem6, if_pos rfl]
    exact q0_0
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 1103 (.base (.SD .x15 .x0 (32))) (by decide) pcstart rfl)
    · change regions.permits image (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 32)).toNat 8 true = true
      rw [scrstart]
      rw [scratchAddress6_word p 32 (by decide)]
      change regions.permits image (word (scratchBase6 p + 32)).toNat 8 true = true
      exact scratch.permit 32 (by decide) (by decide) true
    · change (if accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 32)) 8 then some s0 else none) = some s0
      rw [scrstart]
      rw [scratchAddress6_word p 32 (by decide)]
      change (if accessValid (word (scratchBase6 p + 32)) 8 then some s0 else none) = some s0
      rw [scratch.valid 32 (by decide) (by decide)]; rfl
  let s1 := execInstrBr s0 ((.SD .x15 .x0 (40)))
  have pc1 : s1.pc = 0x2144 := by change s0.pc + 4 = _; rw [pc0]; rfl
  have base1 : s1.getReg .x10 = word DIMENSION_INPUT_BASE := by change s0.getReg .x10 = _; exact base0
  have out1 : s1.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s0.getReg .x11 = _; exact out0
  have dim1 : s1.getReg .x12 = word 6 := by change s0.getReg .x12 = _; exact dim0
  have scr1 : s1.getReg .x15 = word (scratchBase6 p) := by change s0.getReg .x15 = _; exact scr0
  have mem1 : MemPreserved6 p basis S s1 := by
    apply memPreserved6_of_mem (s := s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 40)) (s0.getReg .x0)) (t := s1) (by rfl)
    rw [scr0]
    rw [scratchAddress6_word p 40 (by decide)]
    exact memPreserved6_store mem0 40 (by decide) (by decide) _
  have q1_0 : s1.getReg .x0 = (0 : BitVec 64) := by change s0.getReg .x0 = _; exact q0_0
  have q1_28 : s1.getReg .x28 = (acc6Lo20 basis) := by change s0.getReg .x28 = _; exact q0_28
  have q1_29 : s1.getReg .x29 = (acc6Hi20 basis) := by change s0.getReg .x29 = _; exact q0_29
  have m1_0 : s1.getMem (word (scratchBase6 p + 0)) = (0 : BitVec 64) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 40)) (s0.getReg .x0)).getMem (word (scratchBase6 p + 0)) = _
    rw [scr0]
    rw [scratchAddress6_word p 40 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 0) (b := 40) (by decide) (by decide) (by decide))]
    exact m0_0
  have m1_8 : s1.getMem (word (scratchBase6 p + 8)) = (0 : BitVec 64) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 40)) (s0.getReg .x0)).getMem (word (scratchBase6 p + 8)) = _
    rw [scr0]
    rw [scratchAddress6_word p 40 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 8) (b := 40) (by decide) (by decide) (by decide))]
    exact m0_8
  have m1_16 : s1.getMem (word (scratchBase6 p + 16)) = (0 : BitVec 64) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 40)) (s0.getReg .x0)).getMem (word (scratchBase6 p + 16)) = _
    rw [scr0]
    rw [scratchAddress6_word p 40 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 16) (b := 40) (by decide) (by decide) (by decide))]
    exact m0_16
  have m1_24 : s1.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 40)) (s0.getReg .x0)).getMem (word (scratchBase6 p + 24)) = _
    rw [scr0]
    rw [scratchAddress6_word p 40 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 24) (b := 40) (by decide) (by decide) (by decide))]
    exact m0_24
  have m1_32 : s1.getMem (word (scratchBase6 p + 32)) = (0 : BitVec 64) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 40)) (s0.getReg .x0)).getMem (word (scratchBase6 p + 32)) = _
    rw [scr0]
    rw [scratchAddress6_word p 40 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 32) (b := 40) (by decide) (by decide) (by decide))]
    exact m0_32
  have m1_40 : s1.getMem (word (scratchBase6 p + 40)) = (0 : BitVec 64) := by
    change (s0.setMem (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 40)) (s0.getReg .x0)).getMem (word (scratchBase6 p + 40)) = _
    rw [scr0]
    rw [scratchAddress6_word p 40 (by decide)]
    rw [readMem_writeMem6, if_pos rfl]
    exact q1_0
  have run1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 1104 (.base (.SD .x15 .x0 (40))) (by decide) pc0 rfl)
    · change regions.permits image (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 40)).toNat 8 true = true
      rw [scr0]
      rw [scratchAddress6_word p 40 (by decide)]
      change regions.permits image (word (scratchBase6 p + 40)).toNat 8 true = true
      exact scratch.permit 40 (by decide) (by decide) true
    · change (if accessValid (s0.getReg .x15 + signExtend12 (BitVec.ofNat 12 40)) 8 then some s1 else none) = some s1
      rw [scr0]
      rw [scratchAddress6_word p 40 (by decide)]
      change (if accessValid (word (scratchBase6 p + 40)) 8 then some s1 else none) = some s1
      rw [scratch.valid 40 (by decide) (by decide)]; rfl
  have composed : GuardedRuns regions image s s1 2 2 := by exact run0.thenDo run1
  generalize s1 = finish at composed pc1 base1 out1 dim1 scr1 mem1 q1_0 q1_28 q1_29 m1_0 m1_8 m1_16 m1_24 m1_32 m1_40
  exact ⟨finish, composed, pc1, base1, out1, dim1, scr1, mem1, q1_0, q1_28, q1_29, m1_0, m1_8, m1_16, m1_24, m1_32, m1_40⟩

end HermiteSVP.RiscvChallenge
