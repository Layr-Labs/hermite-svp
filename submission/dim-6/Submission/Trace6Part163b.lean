import Submission.DetAccum6
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

 theorem trace6_block163b {p : Nat} (hp0 : 0 < p) (hkp : 6 ≤ p) (hp_basis : p ≤ 6)
   (basis : Basis 6) (S : Nat) (s : State) (regions : MemoryRegions)
   (access : StaticAccess 6 regions) (scratch : ScratchAccess6 p S regions)
   (pcstart : s.pc = 0x2194)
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
   (hm88 : s.getMem (word (scratchBase6 p + 88)) = (0 : BitVec 64))
   (hm96 : s.getMem (word (scratchBase6 p + 96)) = (0 : BitVec 64))
   (hm104 : s.getMem (word (scratchBase6 p + 104)) = (0 : BitVec 64))
   (hm112 : s.getMem (word (scratchBase6 p + 112)) = (0 : BitVec 64))
   (hm120 : s.getMem (word (scratchBase6 p + 120)) = (0 : BitVec 64))
   (hm128 : s.getMem (word (scratchBase6 p + 128)) = (0 : BitVec 64))
   (hm136 : s.getMem (word (scratchBase6 p + 136)) = (0 : BitVec 64))
   (hm144 : s.getMem (word (scratchBase6 p + 144)) = (0 : BitVec 64))
   (hm152 : s.getMem (word (scratchBase6 p + 152)) = (0 : BitVec 64))
   (hm160 : s.getMem (word (scratchBase6 p + 160)) = (0 : BitVec 64))
   (hm168 : s.getMem (word (scratchBase6 p + 168)) = (0 : BitVec 64))
   (hm176 : s.getMem (word (scratchBase6 p + 176)) = (0 : BitVec 64))
   (hm184 : s.getMem (word (scratchBase6 p + 184)) = (0 : BitVec 64)) (hm192 : s.getMem (word (scratchBase6 p + 192)) = (0 : BitVec 64)) (hm200 : s.getMem (word (scratchBase6 p + 200)) = (0 : BitVec 64)):
    ∃ finish, GuardedRuns regions image s finish 2 2 ∧ finish.pc = 0x219c ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 6) ∧ finish.getReg .x12 = word 6 ∧ finish.getReg .x15 = word (scratchBase6 p) ∧ MemPreserved6 p basis S finish ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x28 = (acc6Lo20 basis) ∧ finish.getReg .x29 = (acc6Hi20 basis) ∧ finish.getMem (word (scratchBase6 p + 0)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 8)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 16)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 32)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 40)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 48)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 56)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 64)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 72)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 80)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 88)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 96)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 104)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 112)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 120)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 128)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 136)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 144)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 152)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 160)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 168)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 176)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 184)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 192)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 200)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 208)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 216)) = (0 : BitVec 64) := by
  let s2 := execInstrBr s ((.SD .x15 .x0 (208)))
  have pc2 : s2.pc = 0x2198 := by change s.pc + 4 = _; rw [pcstart]; rfl
  have base2 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := by change s.getReg .x10 = _; exact basestart
  have out2 : s2.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s.getReg .x11 = _; exact outstart
  have dim2 : s2.getReg .x12 = word 6 := by change s.getReg .x12 = _; exact dimstart
  have scr2 : s2.getReg .x15 = word (scratchBase6 p) := by change s.getReg .x15 = _; exact scrstart
  have mem2 : MemPreserved6 p basis S s2 := by
    apply memPreserved6_of_mem (s := s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)) (t := s2) (by rfl)
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    exact memPreserved6_store memstart 208 (by decide) (by decide) _
  have q2_0 : s2.getReg .x0 = (0 : BitVec 64) := by change s.getReg .x0 = _; exact hr0
  have q2_28 : s2.getReg .x28 = (acc6Lo20 basis) := by change s.getReg .x28 = _; exact hr28
  have q2_29 : s2.getReg .x29 = (acc6Hi20 basis) := by change s.getReg .x29 = _; exact hr29
  have m2_0 : s2.getMem (word (scratchBase6 p + 0)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 0)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 0) (b := 208) (by decide) (by decide) (by decide))]
    exact hm0
  have m2_8 : s2.getMem (word (scratchBase6 p + 8)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 8)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 8) (b := 208) (by decide) (by decide) (by decide))]
    exact hm8
  have m2_16 : s2.getMem (word (scratchBase6 p + 16)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 16)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 16) (b := 208) (by decide) (by decide) (by decide))]
    exact hm16
  have m2_24 : s2.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 24)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 24) (b := 208) (by decide) (by decide) (by decide))]
    exact hm24
  have m2_32 : s2.getMem (word (scratchBase6 p + 32)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 32)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 32) (b := 208) (by decide) (by decide) (by decide))]
    exact hm32
  have m2_40 : s2.getMem (word (scratchBase6 p + 40)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 40)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 40) (b := 208) (by decide) (by decide) (by decide))]
    exact hm40
  have m2_48 : s2.getMem (word (scratchBase6 p + 48)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 48)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 48) (b := 208) (by decide) (by decide) (by decide))]
    exact hm48
  have m2_56 : s2.getMem (word (scratchBase6 p + 56)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 56)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 56) (b := 208) (by decide) (by decide) (by decide))]
    exact hm56
  have m2_64 : s2.getMem (word (scratchBase6 p + 64)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 64)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 64) (b := 208) (by decide) (by decide) (by decide))]
    exact hm64
  have m2_72 : s2.getMem (word (scratchBase6 p + 72)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 72)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 72) (b := 208) (by decide) (by decide) (by decide))]
    exact hm72
  have m2_80 : s2.getMem (word (scratchBase6 p + 80)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 80)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 80) (b := 208) (by decide) (by decide) (by decide))]
    exact hm80
  have m2_88 : s2.getMem (word (scratchBase6 p + 88)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 88)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 88) (b := 208) (by decide) (by decide) (by decide))]
    exact hm88
  have m2_96 : s2.getMem (word (scratchBase6 p + 96)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 96)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 96) (b := 208) (by decide) (by decide) (by decide))]
    exact hm96
  have m2_104 : s2.getMem (word (scratchBase6 p + 104)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 104)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 104) (b := 208) (by decide) (by decide) (by decide))]
    exact hm104
  have m2_112 : s2.getMem (word (scratchBase6 p + 112)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 112)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 112) (b := 208) (by decide) (by decide) (by decide))]
    exact hm112
  have m2_120 : s2.getMem (word (scratchBase6 p + 120)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 120)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 120) (b := 208) (by decide) (by decide) (by decide))]
    exact hm120
  have m2_128 : s2.getMem (word (scratchBase6 p + 128)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 128)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 128) (b := 208) (by decide) (by decide) (by decide))]
    exact hm128
  have m2_136 : s2.getMem (word (scratchBase6 p + 136)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 136)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 136) (b := 208) (by decide) (by decide) (by decide))]
    exact hm136
  have m2_144 : s2.getMem (word (scratchBase6 p + 144)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 144)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 144) (b := 208) (by decide) (by decide) (by decide))]
    exact hm144
  have m2_152 : s2.getMem (word (scratchBase6 p + 152)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 152)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 152) (b := 208) (by decide) (by decide) (by decide))]
    exact hm152
  have m2_160 : s2.getMem (word (scratchBase6 p + 160)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 160)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 160) (b := 208) (by decide) (by decide) (by decide))]
    exact hm160
  have m2_168 : s2.getMem (word (scratchBase6 p + 168)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 168)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 168) (b := 208) (by decide) (by decide) (by decide))]
    exact hm168
  have m2_176 : s2.getMem (word (scratchBase6 p + 176)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 176)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 176) (b := 208) (by decide) (by decide) (by decide))]
    exact hm176
  have m2_184 : s2.getMem (word (scratchBase6 p + 184)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 184)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 184) (b := 208) (by decide) (by decide) (by decide))]
    exact hm184
  have m2_192 : s2.getMem (word (scratchBase6 p + 192)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 192)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 192) (b := 208) (by decide) (by decide) (by decide))]
    exact hm192
  have m2_200 : s2.getMem (word (scratchBase6 p + 200)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 200)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 200) (b := 208) (by decide) (by decide) (by decide))]
    exact hm200
  have m2_208 : s2.getMem (word (scratchBase6 p + 208)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) (s.getReg .x0)).getMem (word (scratchBase6 p + 208)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 208 (by decide)]
    rw [readMem_writeMem6, if_pos rfl]
    exact q2_0
  have run2 : GuardedRuns regions image s s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 1125 (.base (.SD .x15 .x0 (208))) (by decide) pcstart rfl)
    · change regions.permits image (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)).toNat 8 true = true
      rw [scrstart]
      rw [scratchAddress6_word p 208 (by decide)]
      change regions.permits image (word (scratchBase6 p + 208)).toNat 8 true = true
      exact scratch.permit 208 (by decide) (by decide) true
    · change (if accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 208)) 8 then some s2 else none) = some s2
      rw [scrstart]
      rw [scratchAddress6_word p 208 (by decide)]
      change (if accessValid (word (scratchBase6 p + 208)) 8 then some s2 else none) = some s2
      rw [scratch.valid 208 (by decide) (by decide)]; rfl
  let s3 := execInstrBr s2 ((.SD .x15 .x0 (216)))
  have pc3 : s3.pc = 0x219c := by change s2.pc + 4 = _; rw [pc2]; rfl
  have base3 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := by change s2.getReg .x10 = _; exact base2
  have out3 : s3.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s2.getReg .x11 = _; exact out2
  have dim3 : s3.getReg .x12 = word 6 := by change s2.getReg .x12 = _; exact dim2
  have scr3 : s3.getReg .x15 = word (scratchBase6 p) := by change s2.getReg .x15 = _; exact scr2
  have mem3 : MemPreserved6 p basis S s3 := by
    apply memPreserved6_of_mem (s := s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)) (t := s3) (by rfl)
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    exact memPreserved6_store mem2 216 (by decide) (by decide) _
  have q3_0 : s3.getReg .x0 = (0 : BitVec 64) := by change s2.getReg .x0 = _; exact q2_0
  have q3_28 : s3.getReg .x28 = (acc6Lo20 basis) := by change s2.getReg .x28 = _; exact q2_28
  have q3_29 : s3.getReg .x29 = (acc6Hi20 basis) := by change s2.getReg .x29 = _; exact q2_29
  have m3_0 : s3.getMem (word (scratchBase6 p + 0)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 0)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 0) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_0
  have m3_8 : s3.getMem (word (scratchBase6 p + 8)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 8)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 8) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_8
  have m3_16 : s3.getMem (word (scratchBase6 p + 16)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 16)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 16) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_16
  have m3_24 : s3.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 24)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 24) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_24
  have m3_32 : s3.getMem (word (scratchBase6 p + 32)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 32)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 32) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_32
  have m3_40 : s3.getMem (word (scratchBase6 p + 40)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 40)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 40) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_40
  have m3_48 : s3.getMem (word (scratchBase6 p + 48)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 48)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 48) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_48
  have m3_56 : s3.getMem (word (scratchBase6 p + 56)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 56)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 56) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_56
  have m3_64 : s3.getMem (word (scratchBase6 p + 64)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 64)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 64) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_64
  have m3_72 : s3.getMem (word (scratchBase6 p + 72)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 72)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 72) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_72
  have m3_80 : s3.getMem (word (scratchBase6 p + 80)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 80)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 80) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_80
  have m3_88 : s3.getMem (word (scratchBase6 p + 88)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 88)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 88) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_88
  have m3_96 : s3.getMem (word (scratchBase6 p + 96)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 96)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 96) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_96
  have m3_104 : s3.getMem (word (scratchBase6 p + 104)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 104)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 104) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_104
  have m3_112 : s3.getMem (word (scratchBase6 p + 112)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 112)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 112) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_112
  have m3_120 : s3.getMem (word (scratchBase6 p + 120)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 120)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 120) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_120
  have m3_128 : s3.getMem (word (scratchBase6 p + 128)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 128)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 128) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_128
  have m3_136 : s3.getMem (word (scratchBase6 p + 136)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 136)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 136) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_136
  have m3_144 : s3.getMem (word (scratchBase6 p + 144)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 144)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 144) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_144
  have m3_152 : s3.getMem (word (scratchBase6 p + 152)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 152)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 152) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_152
  have m3_160 : s3.getMem (word (scratchBase6 p + 160)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 160)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 160) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_160
  have m3_168 : s3.getMem (word (scratchBase6 p + 168)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 168)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 168) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_168
  have m3_176 : s3.getMem (word (scratchBase6 p + 176)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 176)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 176) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_176
  have m3_184 : s3.getMem (word (scratchBase6 p + 184)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 184)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 184) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_184
  have m3_192 : s3.getMem (word (scratchBase6 p + 192)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 192)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 192) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_192
  have m3_200 : s3.getMem (word (scratchBase6 p + 200)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 200)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 200) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_200
  have m3_208 : s3.getMem (word (scratchBase6 p + 208)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 208)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 208) (b := 216) (by decide) (by decide) (by decide))]
    exact m2_208
  have m3_216 : s3.getMem (word (scratchBase6 p + 216)) = (0 : BitVec 64) := by
    change (s2.setMem (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) (s2.getReg .x0)).getMem (word (scratchBase6 p + 216)) = _
    rw [scr2]
    rw [scratchAddress6_word p 216 (by decide)]
    rw [readMem_writeMem6, if_pos rfl]
    exact q3_0
  have run3 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 1126 (.base (.SD .x15 .x0 (216))) (by decide) pc2 rfl)
    · change regions.permits image (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)).toNat 8 true = true
      rw [scr2]
      rw [scratchAddress6_word p 216 (by decide)]
      change regions.permits image (word (scratchBase6 p + 216)).toNat 8 true = true
      exact scratch.permit 216 (by decide) (by decide) true
    · change (if accessValid (s2.getReg .x15 + signExtend12 (BitVec.ofNat 12 216)) 8 then some s3 else none) = some s3
      rw [scr2]
      rw [scratchAddress6_word p 216 (by decide)]
      change (if accessValid (word (scratchBase6 p + 216)) 8 then some s3 else none) = some s3
      rw [scratch.valid 216 (by decide) (by decide)]; rfl
  have composed : GuardedRuns regions image s s3 2 2 := by exact run2.thenDo run3
  generalize s3 = finish at composed pc3 base3 out3 dim3 scr3 mem3 q3_0 q3_28 q3_29 m3_0 m3_8 m3_16 m3_24 m3_32 m3_40 m3_48 m3_56 m3_64 m3_72 m3_80 m3_88 m3_96 m3_104 m3_112 m3_120 m3_128 m3_136 m3_144 m3_152 m3_160 m3_168 m3_176 m3_184 m3_192 m3_200 m3_208 m3_216
  exact ⟨finish, composed, pc3, base3, out3, dim3, scr3, mem3, q3_0, q3_28, q3_29, m3_0, m3_8, m3_16, m3_24, m3_32, m3_40, m3_48, m3_56, m3_64, m3_72, m3_80, m3_88, m3_96, m3_104, m3_112, m3_120, m3_128, m3_136, m3_144, m3_152, m3_160, m3_168, m3_176, m3_184, m3_192, m3_200, m3_208, m3_216⟩

end HermiteSVP.RiscvChallenge
