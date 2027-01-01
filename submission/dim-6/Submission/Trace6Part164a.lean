import Submission.DetAccum6
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

 theorem trace6_block164a {p : Nat} (hp0 : 0 < p) (hkp : 6 ≤ p) (hp_basis : p ≤ 6)
   (basis : Basis 6) (S : Nat) (s : State) (regions : MemoryRegions)
   (access : StaticAccess 6 regions) (scratch : ScratchAccess6 p S regions)
   (pcstart : s.pc = 0x219c)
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
   (hm216 : s.getMem (word (scratchBase6 p + 216)) = (0 : BitVec 64)) :
    ∃ finish, GuardedRuns regions image s finish 1 1 ∧ finish.pc = 0x21a0 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 6) ∧ finish.getReg .x12 = word 6 ∧ finish.getReg .x15 = word (scratchBase6 p) ∧ MemPreserved6 p basis S finish ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x28 = (acc6Lo20 basis) ∧ finish.getReg .x29 = (acc6Hi20 basis) ∧ finish.getMem (word (scratchBase6 p + 0)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 8)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 16)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 32)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 40)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 48)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 56)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 64)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 72)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 80)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 88)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 96)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 104)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 112)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 120)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 128)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 136)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 144)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 152)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 160)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 168)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 176)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 184)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 192)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 200)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 208)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 216)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 224)) = (0 : BitVec 64) := by
  let s0 := execInstrBr s ((.SD .x15 .x0 (224)))
  have pc0 : s0.pc = 0x21a0 := by change s.pc + 4 = _; rw [pcstart]; rfl
  have base0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := by change s.getReg .x10 = _; exact basestart
  have out0 : s0.getReg .x11 = word (riscvDimensionOutputBase p 6) := by change s.getReg .x11 = _; exact outstart
  have dim0 : s0.getReg .x12 = word 6 := by change s.getReg .x12 = _; exact dimstart
  have scr0 : s0.getReg .x15 = word (scratchBase6 p) := by change s.getReg .x15 = _; exact scrstart
  have mem0 : MemPreserved6 p basis S s0 := by
    apply memPreserved6_of_mem (s := s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)) (t := s0) (by rfl)
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    exact memPreserved6_store memstart 224 (by decide) (by decide) _
  have q0_0 : s0.getReg .x0 = (0 : BitVec 64) := by change s.getReg .x0 = _; exact hr0
  have q0_28 : s0.getReg .x28 = (acc6Lo20 basis) := by change s.getReg .x28 = _; exact hr28
  have q0_29 : s0.getReg .x29 = (acc6Hi20 basis) := by change s.getReg .x29 = _; exact hr29
  have m0_0 : s0.getMem (word (scratchBase6 p + 0)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 0)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 0) (b := 224) (by decide) (by decide) (by decide))]
    exact hm0
  have m0_8 : s0.getMem (word (scratchBase6 p + 8)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 8)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 8) (b := 224) (by decide) (by decide) (by decide))]
    exact hm8
  have m0_16 : s0.getMem (word (scratchBase6 p + 16)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 16)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 16) (b := 224) (by decide) (by decide) (by decide))]
    exact hm16
  have m0_24 : s0.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 24)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 24) (b := 224) (by decide) (by decide) (by decide))]
    exact hm24
  have m0_32 : s0.getMem (word (scratchBase6 p + 32)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 32)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 32) (b := 224) (by decide) (by decide) (by decide))]
    exact hm32
  have m0_40 : s0.getMem (word (scratchBase6 p + 40)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 40)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 40) (b := 224) (by decide) (by decide) (by decide))]
    exact hm40
  have m0_48 : s0.getMem (word (scratchBase6 p + 48)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 48)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 48) (b := 224) (by decide) (by decide) (by decide))]
    exact hm48
  have m0_56 : s0.getMem (word (scratchBase6 p + 56)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 56)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 56) (b := 224) (by decide) (by decide) (by decide))]
    exact hm56
  have m0_64 : s0.getMem (word (scratchBase6 p + 64)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 64)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 64) (b := 224) (by decide) (by decide) (by decide))]
    exact hm64
  have m0_72 : s0.getMem (word (scratchBase6 p + 72)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 72)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 72) (b := 224) (by decide) (by decide) (by decide))]
    exact hm72
  have m0_80 : s0.getMem (word (scratchBase6 p + 80)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 80)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 80) (b := 224) (by decide) (by decide) (by decide))]
    exact hm80
  have m0_88 : s0.getMem (word (scratchBase6 p + 88)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 88)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 88) (b := 224) (by decide) (by decide) (by decide))]
    exact hm88
  have m0_96 : s0.getMem (word (scratchBase6 p + 96)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 96)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 96) (b := 224) (by decide) (by decide) (by decide))]
    exact hm96
  have m0_104 : s0.getMem (word (scratchBase6 p + 104)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 104)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 104) (b := 224) (by decide) (by decide) (by decide))]
    exact hm104
  have m0_112 : s0.getMem (word (scratchBase6 p + 112)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 112)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 112) (b := 224) (by decide) (by decide) (by decide))]
    exact hm112
  have m0_120 : s0.getMem (word (scratchBase6 p + 120)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 120)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 120) (b := 224) (by decide) (by decide) (by decide))]
    exact hm120
  have m0_128 : s0.getMem (word (scratchBase6 p + 128)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 128)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 128) (b := 224) (by decide) (by decide) (by decide))]
    exact hm128
  have m0_136 : s0.getMem (word (scratchBase6 p + 136)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 136)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 136) (b := 224) (by decide) (by decide) (by decide))]
    exact hm136
  have m0_144 : s0.getMem (word (scratchBase6 p + 144)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 144)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 144) (b := 224) (by decide) (by decide) (by decide))]
    exact hm144
  have m0_152 : s0.getMem (word (scratchBase6 p + 152)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 152)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 152) (b := 224) (by decide) (by decide) (by decide))]
    exact hm152
  have m0_160 : s0.getMem (word (scratchBase6 p + 160)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 160)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 160) (b := 224) (by decide) (by decide) (by decide))]
    exact hm160
  have m0_168 : s0.getMem (word (scratchBase6 p + 168)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 168)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 168) (b := 224) (by decide) (by decide) (by decide))]
    exact hm168
  have m0_176 : s0.getMem (word (scratchBase6 p + 176)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 176)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 176) (b := 224) (by decide) (by decide) (by decide))]
    exact hm176
  have m0_184 : s0.getMem (word (scratchBase6 p + 184)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 184)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 184) (b := 224) (by decide) (by decide) (by decide))]
    exact hm184
  have m0_192 : s0.getMem (word (scratchBase6 p + 192)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 192)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 192) (b := 224) (by decide) (by decide) (by decide))]
    exact hm192
  have m0_200 : s0.getMem (word (scratchBase6 p + 200)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 200)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 200) (b := 224) (by decide) (by decide) (by decide))]
    exact hm200
  have m0_208 : s0.getMem (word (scratchBase6 p + 208)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 208)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 208) (b := 224) (by decide) (by decide) (by decide))]
    exact hm208
  have m0_216 : s0.getMem (word (scratchBase6 p + 216)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 216)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_neg (scratchAddr6_ne hp_basis (a := 216) (b := 224) (by decide) (by decide) (by decide))]
    exact hm216
  have m0_224 : s0.getMem (word (scratchBase6 p + 224)) = (0 : BitVec 64) := by
    change (s.setMem (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) (s.getReg .x0)).getMem (word (scratchBase6 p + 224)) = _
    rw [scrstart]
    rw [scratchAddress6_word p 224 (by decide)]
    rw [readMem_writeMem6, if_pos rfl]
    exact q0_0
  have run0 : GuardedRuns regions image s s0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 1127 (.base (.SD .x15 .x0 (224))) (by decide) pcstart rfl)
    · change regions.permits image (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)).toNat 8 true = true
      rw [scrstart]
      rw [scratchAddress6_word p 224 (by decide)]
      change regions.permits image (word (scratchBase6 p + 224)).toNat 8 true = true
      exact scratch.permit 224 (by decide) (by decide) true
    · change (if accessValid (s.getReg .x15 + signExtend12 (BitVec.ofNat 12 224)) 8 then some s0 else none) = some s0
      rw [scrstart]
      rw [scratchAddress6_word p 224 (by decide)]
      change (if accessValid (word (scratchBase6 p + 224)) 8 then some s0 else none) = some s0
      rw [scratch.valid 224 (by decide) (by decide)]; rfl
  have composed : GuardedRuns regions image s s0 1 1 := by exact run0
  generalize s0 = finish at composed pc0 base0 out0 dim0 scr0 mem0 q0_0 q0_28 q0_29 m0_0 m0_8 m0_16 m0_24 m0_32 m0_40 m0_48 m0_56 m0_64 m0_72 m0_80 m0_88 m0_96 m0_104 m0_112 m0_120 m0_128 m0_136 m0_144 m0_152 m0_160 m0_168 m0_176 m0_184 m0_192 m0_200 m0_208 m0_216 m0_224
  exact ⟨finish, composed, pc0, base0, out0, dim0, scr0, mem0, q0_0, q0_28, q0_29, m0_0, m0_8, m0_16, m0_24, m0_32, m0_40, m0_48, m0_56, m0_64, m0_72, m0_80, m0_88, m0_96, m0_104, m0_112, m0_120, m0_128, m0_136, m0_144, m0_152, m0_160, m0_168, m0_176, m0_184, m0_192, m0_200, m0_208, m0_216, m0_224⟩

end HermiteSVP.RiscvChallenge
