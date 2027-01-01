import Submission.Trace6Jal
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

 theorem trace6_block164c {p : Nat} (hp0 : 0 < p) (hkp : 6 ≤ p) (hp_basis : p ≤ 6)
   (basis : Basis 6) (S : Nat) (s : State) (regions : MemoryRegions)
   (access : StaticAccess 6 regions) (scratch : ScratchAccess6 p S regions)
   (pcstart : s.pc = 0x21a4)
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
   (hm216 : s.getMem (word (scratchBase6 p + 216)) = (0 : BitVec 64)) (hm224 : s.getMem (word (scratchBase6 p + 224)) = (0 : BitVec 64)) (hm232 : s.getMem (word (scratchBase6 p + 232)) = (0 : BitVec 64)):
    ∃ finish, GuardedRuns regions image s finish 1 1 ∧ finish.pc = 0x1750 ∧ finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧ finish.getReg .x11 = word (riscvDimensionOutputBase p 6) ∧ finish.getReg .x12 = word 6 ∧ finish.getReg .x15 = word (scratchBase6 p) ∧ MemPreserved6 p basis S finish ∧ finish.getReg .x0 = (0 : BitVec 64) ∧ finish.getReg .x28 = (acc6Lo20 basis) ∧ finish.getReg .x29 = (acc6Hi20 basis) ∧ finish.getMem (word (scratchBase6 p + 0)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 8)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 16)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 32)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 40)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 48)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 56)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 64)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 72)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 80)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 88)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 96)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 104)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 112)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 120)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 128)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 136)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 144)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 152)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 160)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 168)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 176)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 184)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 192)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 200)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 208)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 216)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 224)) = (0 : BitVec 64) ∧ finish.getMem (word (scratchBase6 p + 232)) = (0 : BitVec 64) := by
  let s2 := s.setPC 0x1750
  have hmem : s2.mem = s.mem := by rfl
  have pc2 : s2.pc = 0x1750 := by rfl
  have base2 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := by exact basestart
  have out2 : s2.getReg .x11 = word (riscvDimensionOutputBase p 6) := by exact outstart
  have dim2 : s2.getReg .x12 = word 6 := by exact dimstart
  have scr2 : s2.getReg .x15 = word (scratchBase6 p) := by exact scrstart
  have mem2 : MemPreserved6 p basis S s2 := memPreserved6_of_mem hmem.symm memstart
  have q2_0 : s2.getReg .x0 = (0 : BitVec 64) := by exact hr0
  have q2_28 : s2.getReg .x28 = (acc6Lo20 basis) := by exact hr28
  have q2_29 : s2.getReg .x29 = (acc6Hi20 basis) := by exact hr29
  have m2_0 : s2.getMem (word (scratchBase6 p + 0)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 0)) = _
    rw [hmem]
    exact hm0
  have m2_8 : s2.getMem (word (scratchBase6 p + 8)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 8)) = _
    rw [hmem]
    exact hm8
  have m2_16 : s2.getMem (word (scratchBase6 p + 16)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 16)) = _
    rw [hmem]
    exact hm16
  have m2_24 : s2.getMem (word (scratchBase6 p + 24)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 24)) = _
    rw [hmem]
    exact hm24
  have m2_32 : s2.getMem (word (scratchBase6 p + 32)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 32)) = _
    rw [hmem]
    exact hm32
  have m2_40 : s2.getMem (word (scratchBase6 p + 40)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 40)) = _
    rw [hmem]
    exact hm40
  have m2_48 : s2.getMem (word (scratchBase6 p + 48)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 48)) = _
    rw [hmem]
    exact hm48
  have m2_56 : s2.getMem (word (scratchBase6 p + 56)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 56)) = _
    rw [hmem]
    exact hm56
  have m2_64 : s2.getMem (word (scratchBase6 p + 64)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 64)) = _
    rw [hmem]
    exact hm64
  have m2_72 : s2.getMem (word (scratchBase6 p + 72)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 72)) = _
    rw [hmem]
    exact hm72
  have m2_80 : s2.getMem (word (scratchBase6 p + 80)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 80)) = _
    rw [hmem]
    exact hm80
  have m2_88 : s2.getMem (word (scratchBase6 p + 88)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 88)) = _
    rw [hmem]
    exact hm88
  have m2_96 : s2.getMem (word (scratchBase6 p + 96)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 96)) = _
    rw [hmem]
    exact hm96
  have m2_104 : s2.getMem (word (scratchBase6 p + 104)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 104)) = _
    rw [hmem]
    exact hm104
  have m2_112 : s2.getMem (word (scratchBase6 p + 112)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 112)) = _
    rw [hmem]
    exact hm112
  have m2_120 : s2.getMem (word (scratchBase6 p + 120)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 120)) = _
    rw [hmem]
    exact hm120
  have m2_128 : s2.getMem (word (scratchBase6 p + 128)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 128)) = _
    rw [hmem]
    exact hm128
  have m2_136 : s2.getMem (word (scratchBase6 p + 136)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 136)) = _
    rw [hmem]
    exact hm136
  have m2_144 : s2.getMem (word (scratchBase6 p + 144)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 144)) = _
    rw [hmem]
    exact hm144
  have m2_152 : s2.getMem (word (scratchBase6 p + 152)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 152)) = _
    rw [hmem]
    exact hm152
  have m2_160 : s2.getMem (word (scratchBase6 p + 160)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 160)) = _
    rw [hmem]
    exact hm160
  have m2_168 : s2.getMem (word (scratchBase6 p + 168)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 168)) = _
    rw [hmem]
    exact hm168
  have m2_176 : s2.getMem (word (scratchBase6 p + 176)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 176)) = _
    rw [hmem]
    exact hm176
  have m2_184 : s2.getMem (word (scratchBase6 p + 184)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 184)) = _
    rw [hmem]
    exact hm184
  have m2_192 : s2.getMem (word (scratchBase6 p + 192)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 192)) = _
    rw [hmem]
    exact hm192
  have m2_200 : s2.getMem (word (scratchBase6 p + 200)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 200)) = _
    rw [hmem]
    exact hm200
  have m2_208 : s2.getMem (word (scratchBase6 p + 208)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 208)) = _
    rw [hmem]
    exact hm208
  have m2_216 : s2.getMem (word (scratchBase6 p + 216)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 216)) = _
    rw [hmem]
    exact hm216
  have m2_224 : s2.getMem (word (scratchBase6 p + 224)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 224)) = _
    rw [hmem]
    exact hm224
  have m2_232 : s2.getMem (word (scratchBase6 p + 232)) = (0 : BitVec 64) := by
    change s2.mem (word (scratchBase6 p + 232)) = _
    rw [hmem]
    exact hm232
  have hj : execInstrBr s (.JAL .x0 (-2644)) = s2 := by
    rw [trace6_exec_jal_x0]
    dsimp only [s2]
    rw [pcstart]
    rfl
  have runx : GuardedRuns regions image s (execInstrBr s (.JAL .x0 (-2644))) 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 1129 (.base (.JAL .x0 (-2644))) (by decide) pcstart rfl)
    · rfl
    · rfl
  have run2 : GuardedRuns regions image s s2 1 1 := by
    rwa [hj] at runx
  have composed : GuardedRuns regions image s s2 1 1 := by exact run2
  generalize s2 = finish at composed pc2 base2 out2 dim2 scr2 mem2 q2_0 q2_28 q2_29 m2_0 m2_8 m2_16 m2_24 m2_32 m2_40 m2_48 m2_56 m2_64 m2_72 m2_80 m2_88 m2_96 m2_104 m2_112 m2_120 m2_128 m2_136 m2_144 m2_152 m2_160 m2_168 m2_176 m2_184 m2_192 m2_200 m2_208 m2_216 m2_224 m2_232
  exact ⟨finish, composed, pc2, base2, out2, dim2, scr2, mem2, q2_0, q2_28, q2_29, m2_0, m2_8, m2_16, m2_24, m2_32, m2_40, m2_48, m2_56, m2_64, m2_72, m2_80, m2_88, m2_96, m2_104, m2_112, m2_120, m2_128, m2_136, m2_144, m2_152, m2_160, m2_168, m2_176, m2_184, m2_192, m2_200, m2_208, m2_216, m2_224, m2_232⟩

end HermiteSVP.RiscvChallenge
