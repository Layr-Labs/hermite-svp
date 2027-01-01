import Submission.DetAccum6
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

 theorem trace6_block164b {p : Nat} (hp0 : 0 < p) (hkp : 6 ≤ p) (hp_basis : p ≤ 6)
   (basis : Basis 6) (S : Nat) (s : State) (regions : MemoryRegions)
   (access : StaticAccess 6 regions) (scratch : ScratchAccess6 p S regions)
   (pcstart : s.pc = 0x21a0)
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
   (hm184 : s.getMem (word (scratchBase6 p + 184)) = (0 : BitVec 64))
   (hm192 : s.getMem (word (scratchBase6 p + 192)) = (0 : BitVec 64))
   (hm200 : s.getMem (word (scratchBase6 p + 200)) = (0 : BitVec 64))
   (hm208 : s.getMem (word (scratchBase6 p + 208)) = (0 : BitVec 64))
   (hm216 : s.getMem (word (scratchBase6 p + 216)) = (0 : BitVec 64)) (hm224 : s.getMem (word (scratchBase6 p + 224)) = (0 : BitVec 64)):
    ∃ finish, GuardedRuns regions image s finish 1 1 ∧ finish.pc = 0x21a4 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 6) ∧ finish.getReg .x12 = word 6 ∧ finish.getReg .x15 = word (scratchBase6 p) ∧ MemPreserved6 p basis S finish ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x28 = (acc6Lo20 basis) ∧ finish.getReg .x29 = (acc6Hi20 basis) ∧ finish.getMem (word (scratchBase6 p + 0)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 8)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 16)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 32)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 40)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 48)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 56)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 64)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 72)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 80)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 88)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 96)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 104)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 112)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 120)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 128)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 136)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 144)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 152)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 160)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 168)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 176)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 184)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 192)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 200)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 208)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 216)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 224)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 232)) = (0 : BitVec 64) := by
  let s1 := execInstrBr s ((.SD .x15 .x0 (232)))
  have pc1 : s1.pc = 0x21a4 := by change s.pc + 4 = _; rw [pcstart]; rfl
  have base1 : s1.getReg .x10 = word DIMENSION_INPUT_BASE := by change s.getReg .x10 = _; exact basestart
  have out1 : s1.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s.getReg .x11 = _; exact outstart
  have dim1 : s1.getReg .x12 = word 6 := by change s.getReg .x12 = _; exact dimstart
  have scr1 : s1.getReg .x15 = word (scratchBase6 p) := by change s.getReg .x15 = _; exact scrstart
  have mem1 : MemPreserved6 p basis S s1 := by
    apply memPreserved6_of_mem (s := s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)) (t := s1) (by rfl)
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    exact memPreserved6_store memstart 232 (by decide) (by decide) _
  have q1_0 : s1.getReg .x0 = (0 : BitVec 64) := by change s.getReg .x0 = _; exact hr0
  have q1_28 : s1.getReg .x28 = (acc6Lo20 basis) := by change s.getReg .x28 = _; exact hr28
  have q1_29 : s1.getReg .x29 = (acc6Hi20 basis) := by change s.getReg .x29 = _; exact hr29
  have m1_0 : s1.getMem (word (scratchBase6 p + 0)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 0)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 0) (b := 232) (by decide) (by decide) (by decide))]
    exact hm0
  have m1_8 : s1.getMem (word (scratchBase6 p + 8)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 8)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 8) (b := 232) (by decide) (by decide) (by decide))]
    exact hm8
  have m1_16 : s1.getMem (word (scratchBase6 p + 16)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 16)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 16) (b := 232) (by decide) (by decide) (by decide))]
    exact hm16
  have m1_24 : s1.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 24)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 24) (b := 232) (by decide) (by decide) (by decide))]
    exact hm24
  have m1_32 : s1.getMem (word (scratchBase6 p + 32)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 32)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 32) (b := 232) (by decide) (by decide) (by decide))]
    exact hm32
  have m1_40 : s1.getMem (word (scratchBase6 p + 40)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 40)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 40) (b := 232) (by decide) (by decide) (by decide))]
    exact hm40
  have m1_48 : s1.getMem (word (scratchBase6 p + 48)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 48)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 48) (b := 232) (by decide) (by decide) (by decide))]
    exact hm48
  have m1_56 : s1.getMem (word (scratchBase6 p + 56)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 56)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 56) (b := 232) (by decide) (by decide) (by decide))]
    exact hm56
  have m1_64 : s1.getMem (word (scratchBase6 p + 64)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 64)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 64) (b := 232) (by decide) (by decide) (by decide))]
    exact hm64
  have m1_72 : s1.getMem (word (scratchBase6 p + 72)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 72)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 72) (b := 232) (by decide) (by decide) (by decide))]
    exact hm72
  have m1_80 : s1.getMem (word (scratchBase6 p + 80)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 80)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 80) (b := 232) (by decide) (by decide) (by decide))]
    exact hm80
  have m1_88 : s1.getMem (word (scratchBase6 p + 88)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 88)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 88) (b := 232) (by decide) (by decide) (by decide))]
    exact hm88
  have m1_96 : s1.getMem (word (scratchBase6 p + 96)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 96)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 96) (b := 232) (by decide) (by decide) (by decide))]
    exact hm96
  have m1_104 : s1.getMem (word (scratchBase6 p + 104)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 104)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 104) (b := 232) (by decide) (by decide) (by decide))]
    exact hm104
  have m1_112 : s1.getMem (word (scratchBase6 p + 112)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 112)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 112) (b := 232) (by decide) (by decide) (by decide))]
    exact hm112
  have m1_120 : s1.getMem (word (scratchBase6 p + 120)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 120)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 120) (b := 232) (by decide) (by decide) (by decide))]
    exact hm120
  have m1_128 : s1.getMem (word (scratchBase6 p + 128)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 128)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 128) (b := 232) (by decide) (by decide) (by decide))]
    exact hm128
  have m1_136 : s1.getMem (word (scratchBase6 p + 136)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 136)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 136) (b := 232) (by decide) (by decide) (by decide))]
    exact hm136
  have m1_144 : s1.getMem (word (scratchBase6 p + 144)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 144)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 144) (b := 232) (by decide) (by decide) (by decide))]
    exact hm144
  have m1_152 : s1.getMem (word (scratchBase6 p + 152)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 152)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 152) (b := 232) (by decide) (by decide) (by decide))]
    exact hm152
  have m1_160 : s1.getMem (word (scratchBase6 p + 160)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 160)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 160) (b := 232) (by decide) (by decide) (by decide))]
    exact hm160
  have m1_168 : s1.getMem (word (scratchBase6 p + 168)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 168)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 168) (b := 232) (by decide) (by decide) (by decide))]
    exact hm168
  have m1_176 : s1.getMem (word (scratchBase6 p + 176)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 176)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 176) (b := 232) (by decide) (by decide) (by decide))]
    exact hm176
  have m1_184 : s1.getMem (word (scratchBase6 p + 184)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 184)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 184) (b := 232) (by decide) (by decide) (by decide))]
    exact hm184
  have m1_192 : s1.getMem (word (scratchBase6 p + 192)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 192)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 192) (b := 232) (by decide) (by decide) (by decide))]
    exact hm192
  have m1_200 : s1.getMem (word (scratchBase6 p + 200)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 200)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 200) (b := 232) (by decide) (by decide) (by decide))]
    exact hm200
  have m1_208 : s1.getMem (word (scratchBase6 p + 208)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 208)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 208) (b := 232) (by decide) (by decide) (by decide))]
    exact hm208
  have m1_216 : s1.getMem (word (scratchBase6 p + 216)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 216)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 216) (b := 232) (by decide) (by decide) (by decide))]
    exact hm216
  have m1_224 : s1.getMem (word (scratchBase6 p + 224)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 224)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 224) (b := 232) (by decide) (by decide) (by decide))]
    exact hm224
  have m1_232 : s1.getMem (word (scratchBase6 p + 232)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) (s.getReg .x0)).getMem (word (scratchBase6 p + 232)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 232 (by decide)]
    rw [readMem_writeMem6, if_pos rfl]
    exact q1_0
  have run1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 1128 (.base (.SD .x15 .x0 (232))) (by decide) pcstart rfl)
    · change regions.permits image (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)).toNat 8 true = true
      rw [scrstart]
      rw [scratchAddress6_word p 232 (by decide)]
      change regions.permits image (word (scratchBase6 p + 232)).toNat 8 true = true
      exact scratch.permit 232 (by decide) (by decide) true
    · change (if accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 232)) 8 then some s1 else none) = some s1
      rw [scrstart]
      rw [scratchAddress6_word p 232 (by decide)]
      change (if accessValid (word (scratchBase6 p + 232)) 8 then some s1 else none) = some s1
      rw [scratch.valid 232 (by decide) (by decide)]; rfl
  have composed : GuardedRuns regions image s s1 1 1 := by exact run1
  generalize s1 = finish at composed pc1 base1 out1 dim1 scr1 mem1 q1_0 q1_28 q1_29 m1_0 m1_8 m1_16 m1_24 m1_32 m1_40 m1_48 m1_56 m1_64 m1_72 m1_80 m1_88 m1_96 m1_104 m1_112 m1_120 m1_128 m1_136 m1_144 m1_152 m1_160 m1_168 m1_176 m1_184 m1_192 m1_200 m1_208 m1_216 m1_224 m1_232
  exact ⟨finish, composed, pc1, base1, out1, dim1, scr1, mem1, q1_0, q1_28, q1_29, m1_0, m1_8, m1_16, m1_24, m1_32, m1_40, m1_48, m1_56, m1_64, m1_72, m1_80, m1_88, m1_96, m1_104, m1_112, m1_120, m1_128, m1_136, m1_144, m1_152, m1_160, m1_168, m1_176, m1_184, m1_192, m1_200, m1_208, m1_216, m1_224, m1_232⟩

end HermiteSVP.RiscvChallenge
