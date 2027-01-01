import Submission.DetAccum6
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

 theorem trace6_block160b {p : Nat} (hp0 : 0 < p) (hkp : 6 ≤ p) (hp_basis : p ≤ 6)
   (basis : Basis 6) (S : Nat) (s : State) (regions : MemoryRegions)
   (access : StaticAccess 6 regions) (scratch : ScratchAccess6 p S regions)
   (pcstart : s.pc = 0x2164)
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
   (hm24 : s.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64))
   (hm32 : s.getMem (word (scratchBase6 p + 32)) = (0 : BitVec 64))
   (hm40 : s.getMem (word (scratchBase6 p + 40)) = (0 : BitVec 64))
   (hm48 : s.getMem (word (scratchBase6 p + 48)) = (0 : BitVec 64))
   (hm56 : s.getMem (word (scratchBase6 p + 56)) = (0 : BitVec 64))
   (hm64 : s.getMem (word (scratchBase6 p + 64)) = (0 : BitVec 64))
   (hm72 : s.getMem (word (scratchBase6 p + 72)) = (0 : BitVec 64))
   (hm80 : s.getMem (word (scratchBase6 p + 80)) = (0 : BitVec 64))
   (hm88 : s.getMem (word (scratchBase6 p + 88)) = (0 : BitVec 64)) (hm96 : s.getMem (word (scratchBase6 p + 96)) = (0 : BitVec 64)) (hm104 : s.getMem (word (scratchBase6 p + 104)) = (0 : BitVec 64)):
    ∃ finish, GuardedRuns regions image s finish 2 2 ∧ finish.pc = 0x216c ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 6) ∧ finish.getReg .x12 = word 6 ∧ finish.getReg .x15 = word (scratchBase6 p) ∧ MemPreserved6 p basis S finish ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x28 = (acc6Lo20 basis) ∧ finish.getReg .x29 = (acc6Hi20 basis) ∧ finish.getMem (word (scratchBase6 p + 0)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 8)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 16)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 32)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 40)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 48)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 56)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 64)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 72)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 80)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 88)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 96)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 104)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 112)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 120)) = (0 : BitVec 64) := by
  let s2 := execInstrBr s ((.SD .x15 .x0 (112)))
  have pc2 : s2.pc = 0x2168 := by change s.pc + 4 = _; rw [pcstart]; rfl
  have base2 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := by change s.getReg .x10 = _; exact basestart
  have out2 : s2.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s.getReg .x11 = _; exact outstart
  have dim2 : s2.getReg .x12 = word 6 := by change s.getReg .x12 = _; exact dimstart
  have scr2 : s2.getReg .x15 = word (scratchBase6 p) := by change s.getReg .x15 = _; exact scrstart
  have mem2 : MemPreserved6 p basis S s2 := by
    apply memPreserved6_of_mem (s := s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 112)) (s.getReg .x0)) (t := s2) (by rfl)
    rw [scrstart]
    rw [scratchAddress6_word p 112 (by decide)]
    exact memPreserved6_store memstart 112 (by decide) (by decide) _
  have q2_0 : s2.getReg .x0 = (0 : BitVec 64) := by change s.getReg .x0 = _; exact hr0
  have q2_28 : s2.getReg .x28 = (acc6Lo20 basis) := by change s.getReg .x28 = _; exact hr28
  have q2_29 : s2.getReg .x29 = (acc6Hi20 basis) := by change s.getReg .x29 = _; exact hr29
  have m2_0 : s2.getMem (word (scratchBase6 p + 0)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 112)) (s.getReg .x0)).getMem (word (scratchBase6 p + 0)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 112 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 0) (b := 112) (by decide) (by decide) (by decide))]
    exact hm0
  have m2_8 : s2.getMem (word (scratchBase6 p + 8)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 112)) (s.getReg .x0)).getMem (word (scratchBase6 p + 8)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 112 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 8) (b := 112) (by decide) (by decide) (by decide))]
    exact hm8
  have m2_16 : s2.getMem (word (scratchBase6 p + 16)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 112)) (s.getReg .x0)).getMem (word (scratchBase6 p + 16)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 112 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 16) (b := 112) (by decide) (by decide) (by decide))]
    exact hm16
  have m2_24 : s2.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 112)) (s.getReg .x0)).getMem (word (scratchBase6 p + 24)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 112 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 24) (b := 112) (by decide) (by decide) (by decide))]
    exact hm24
  have m2_32 : s2.getMem (word (scratchBase6 p + 32)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 112)) (s.getReg .x0)).getMem (word (scratchBase6 p + 32)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 112 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 32) (b := 112) (by decide) (by decide) (by decide))]
    exact hm32
  have m2_40 : s2.getMem (word (scratchBase6 p + 40)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 112)) (s.getReg .x0)).getMem (word (scratchBase6 p + 40)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 112 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 40) (b := 112) (by decide) (by decide) (by decide))]
    exact hm40
  have m2_48 : s2.getMem (word (scratchBase6 p + 48)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 112)) (s.getReg .x0)).getMem (word (scratchBase6 p + 48)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 112 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 48) (b := 112) (by decide) (by decide) (by decide))]
    exact hm48
  have m2_56 : s2.getMem (word (scratchBase6 p + 56)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 112)) (s.getReg .x0)).getMem (word (scratchBase6 p + 56)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 112 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 56) (b := 112) (by decide) (by decide) (by decide))]
    exact hm56
  have m2_64 : s2.getMem (word (scratchBase6 p + 64)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 112)) (s.getReg .x0)).getMem (word (scratchBase6 p + 64)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 112 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 64) (b := 112) (by decide) (by decide) (by decide))]
    exact hm64
  have m2_72 : s2.getMem (word (scratchBase6 p + 72)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 112)) (s.getReg .x0)).getMem (word (scratchBase6 p + 72)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 112 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 72) (b := 112) (by decide) (by decide) (by decide))]
    exact hm72
  have m2_80 : s2.getMem (word (scratchBase6 p + 80)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 112)) (s.getReg .x0)).getMem (word (scratchBase6 p + 80)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 112 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 80) (b := 112) (by decide) (by decide) (by decide))]
    exact hm80
  have m2_88 : s2.getMem (word (scratchBase6 p + 88)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 112)) (s.getReg .x0)).getMem (word (scratchBase6 p + 88)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 112 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 88) (b := 112) (by decide) (by decide) (by decide))]
    exact hm88
  have m2_96 : s2.getMem (word (scratchBase6 p + 96)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 112)) (s.getReg .x0)).getMem (word (scratchBase6 p + 96)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 112 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 96) (b := 112) (by decide) (by decide) (by decide))]
    exact hm96
  have m2_104 : s2.getMem (word (scratchBase6 p + 104)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 112)) (s.getReg .x0)).getMem (word (scratchBase6 p + 104)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 112 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 104) (b := 112) (by decide) (by decide) (by decide))]
    exact hm104
  have m2_112 : s2.getMem (word (scratchBase6 p + 112)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 112)) (s.getReg .x0)).getMem (word (scratchBase6 p + 112)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 112 (by decide)]
    rw [readMem_writeMem6, if_pos rfl]
    exact q2_0
  have run2 : GuardedRuns regions image s s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 1113 (.base (.SD .x15 .x0 (112))) (by decide) pcstart rfl)
    · change regions.permits image (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 112)).toNat 8 true = true
      rw [scrstart]
      rw [scratchAddress6_word p 112 (by decide)]
      change regions.permits image (word (scratchBase6 p + 112)).toNat 8 true = true
      exact scratch.permit 112 (by decide) (by decide) true
    · change (if accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 112)) 8 then some s2 else none) = some s2
      rw [scrstart]
      rw [scratchAddress6_word p 112 (by decide)]
      change (if accessValid (word (scratchBase6 p + 112)) 8 then some s2 else none) = some s2
      rw [scratch.valid 112 (by decide) (by decide)]; rfl
  let s3 := execInstrBr s2 ((.SD .x15 .x0 (120)))
  have pc3 : s3.pc = 0x216c := by change s2.pc + 4 = _; rw [pc2]; rfl
  have base3 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := by change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = word 6 := by change s2.getReg .x12 = _; exact dim2
  have scr3 : s3.getReg .x15 = word (scratchBase6 p) := by change s2.getReg .x15 = _; exact scr2
  have mem3 : MemPreserved6 p basis S s3 := by
    apply memPreserved6_of_mem (s := s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) (s2.getReg .x0)) (t := s3) (by rfl)
    rw [scr2]
    rw [scratchAddress6_word p 120 (by decide)]
    exact memPreserved6_store mem2 120 (by decide) (by decide) _
  have q3_0 : s3.getReg .x0 = (0 : BitVec 64) := by change s2.getReg .x0 = _; exact q2_0
  have q3_28 : s3.getReg .x28 = (acc6Lo20 basis) := by change s2.getReg .x28 = _; exact q2_28
  have q3_29 : s3.getReg .x29 = (acc6Hi20 basis) := by change s2.getReg .x29 = _; exact q2_29
  have m3_0 : s3.getMem (word (scratchBase6 p + 0)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 0)) = _
    rw [scr2]
    rw [scratchAddress6_word p 120 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 0) (b := 120) (by decide) (by decide) (by decide))]
    exact m2_0
  have m3_8 : s3.getMem (word (scratchBase6 p + 8)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 8)) = _
    rw [scr2]
    rw [scratchAddress6_word p 120 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 8) (b := 120) (by decide) (by decide) (by decide))]
    exact m2_8
  have m3_16 : s3.getMem (word (scratchBase6 p + 16)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 16)) = _
    rw [scr2]
    rw [scratchAddress6_word p 120 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 16) (b := 120) (by decide) (by decide) (by decide))]
    exact m2_16
  have m3_24 : s3.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 24)) = _
    rw [scr2]
    rw [scratchAddress6_word p 120 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 24) (b := 120) (by decide) (by decide) (by decide))]
    exact m2_24
  have m3_32 : s3.getMem (word (scratchBase6 p + 32)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 32)) = _
    rw [scr2]
    rw [scratchAddress6_word p 120 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 32) (b := 120) (by decide) (by decide) (by decide))]
    exact m2_32
  have m3_40 : s3.getMem (word (scratchBase6 p + 40)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 40)) = _
    rw [scr2]
    rw [scratchAddress6_word p 120 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 40) (b := 120) (by decide) (by decide) (by decide))]
    exact m2_40
  have m3_48 : s3.getMem (word (scratchBase6 p + 48)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 48)) = _
    rw [scr2]
    rw [scratchAddress6_word p 120 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 48) (b := 120) (by decide) (by decide) (by decide))]
    exact m2_48
  have m3_56 : s3.getMem (word (scratchBase6 p + 56)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 56)) = _
    rw [scr2]
    rw [scratchAddress6_word p 120 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 56) (b := 120) (by decide) (by decide) (by decide))]
    exact m2_56
  have m3_64 : s3.getMem (word (scratchBase6 p + 64)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 64)) = _
    rw [scr2]
    rw [scratchAddress6_word p 120 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 64) (b := 120) (by decide) (by decide) (by decide))]
    exact m2_64
  have m3_72 : s3.getMem (word (scratchBase6 p + 72)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 72)) = _
    rw [scr2]
    rw [scratchAddress6_word p 120 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 72) (b := 120) (by decide) (by decide) (by decide))]
    exact m2_72
  have m3_80 : s3.getMem (word (scratchBase6 p + 80)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 80)) = _
    rw [scr2]
    rw [scratchAddress6_word p 120 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 80) (b := 120) (by decide) (by decide) (by decide))]
    exact m2_80
  have m3_88 : s3.getMem (word (scratchBase6 p + 88)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 88)) = _
    rw [scr2]
    rw [scratchAddress6_word p 120 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 88) (b := 120) (by decide) (by decide) (by decide))]
    exact m2_88
  have m3_96 : s3.getMem (word (scratchBase6 p + 96)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 96)) = _
    rw [scr2]
    rw [scratchAddress6_word p 120 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 96) (b := 120) (by decide) (by decide) (by decide))]
    exact m2_96
  have m3_104 : s3.getMem (word (scratchBase6 p + 104)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 104)) = _
    rw [scr2]
    rw [scratchAddress6_word p 120 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 104) (b := 120) (by decide) (by decide) (by decide))]
    exact m2_104
  have m3_112 : s3.getMem (word (scratchBase6 p + 112)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 112)) = _
    rw [scr2]
    rw [scratchAddress6_word p 120 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 112) (b := 120) (by decide) (by decide) (by decide))]
    exact m2_112
  have m3_120 : s3.getMem (word (scratchBase6 p + 120)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 120)) = _
    rw [scr2]
    rw [scratchAddress6_word p 120 (by decide)]
    rw [readMem_writeMem6, if_pos rfl]
    exact q3_0
  have run3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 1114 (.base (.SD .x15 .x0 (120))) (by decide) pc2 rfl)
    · change regions.permits image (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)).toNat 8 true = true
      rw [scr2]
      rw [scratchAddress6_word p 120 (by decide)]
      change regions.permits image (word (scratchBase6 p + 120)).toNat 8 true = true
      exact scratch.permit 120 (by decide) (by decide) true
    · change (if accessValid (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 120)) 8 then some s3 else none) = some s3
      rw [scr2]
      rw [scratchAddress6_word p 120 (by decide)]
      change (if accessValid (word (scratchBase6 p + 120)) 8 then some s3 else none) = some s3
      rw [scratch.valid 120 (by decide) (by decide)]; rfl
  have composed : GuardedRuns regions image s s3 2 2 := by exact run2.thenDo run3
  generalize s3 = finish at composed pc3 base3 out3 dim3 scr3 mem3 q3_0 q3_28 q3_29 m3_0 m3_8 m3_16 m3_24 m3_32 m3_40 m3_48 m3_56 m3_64 m3_72 m3_80 m3_88 m3_96 m3_104 m3_112 m3_120
  exact ⟨finish, composed, pc3, base3, out3, dim3, scr3, mem3, q3_0, q3_28, q3_29, m3_0, m3_8, m3_16, m3_24, m3_32, m3_40, m3_48, m3_56, m3_64, m3_72, m3_80, m3_88, m3_96, m3_104, m3_112, m3_120⟩

end HermiteSVP.RiscvChallenge
