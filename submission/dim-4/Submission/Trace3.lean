import Submission.Trace3Part0
import Submission.Trace3Part1
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

 theorem trace3 {p : Nat} (hp0 : 0 < p) (hkp : 3 ≤ p) (hp_basis : p ≤ 4)
    (basis : Basis 3) (S : Nat) (regions : MemoryRegions)
    (input : RiscvDimensionInput p basis) (access : StaticAccess 3 regions) :
    let s := riscvDimensionInitial p image basis S 11586 1
    ∃ finish, GuardedRuns regions image s finish 31 40 ∧
      finish.pc = 0x12b0 ∧
      finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧
      finish.getReg .x11 = word (riscvDimensionOutputBase p 3) ∧
      finish.getReg .x12 = word 3 ∧
      finish.mem = s.mem ∧
      pack (finish.getReg .x28) (finish.getReg .x29) = BitVec.ofInt 128 basis.det := by
  dsimp only
  have pcstart : (riscvDimensionInitial p image basis S 11586 1).pc = 0x1000 := by rfl
  have basestart : (riscvDimensionInitial p image basis S 11586 1).getReg .x10 = word DIMENSION_INPUT_BASE := by rfl
  have outstart : (riscvDimensionInitial p image basis S 11586 1).getReg .x11 = word (riscvDimensionOutputBase p 3) := by rfl
  have dimstart : (riscvDimensionInitial p image basis S 11586 1).getReg .x12 = word 3 := by rfl
  have memstart : (riscvDimensionInitial p image basis S 11586 1).mem = (riscvDimensionInitial p image basis S 11586 1).mem := rfl
  have hr0 : (riscvDimensionInitial p image basis S 11586 1).getReg .x0 = (0 : BitVec 64) := by rfl
  obtain ⟨t0, run0, pc0, base0, out0, dim0, mem0, hr0⟩ :=
    trace3_block0 hp0 hkp hp_basis basis S (riscvDimensionInitial p image basis S 11586 1) regions access pcstart basestart outstart dimstart memstart hr0
  obtain ⟨t1, run1, pc1, base1, out1, dim1, mem1, hr0⟩ :=
    trace3_block1 hp0 hkp hp_basis basis S t0 regions access pc0 base0 out0 dim0 mem0 hr0
  obtain ⟨t2, run2, pc2, base2, out2, dim2, mem2⟩ :=
    trace3_block2 hp0 hkp hp_basis basis S t1 regions access pc1 base1 out1 dim1 mem1 hr0
  obtain ⟨t3, run3, pc3, base3, out3, dim3, mem3, hr18, hr19, hr20, hr21⟩ :=
    trace3_block3 hp0 hkp hp_basis basis S t2 regions access pc2 base2 out2 dim2 mem2
  obtain ⟨t4, run4, pc4, base4, out4, dim4, mem4, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25⟩ :=
    trace3_block4 hp0 hkp hp_basis basis S t3 regions access pc3 base3 out3 dim3 mem3 hr18 hr19 hr20 hr21
  obtain ⟨t5, run5, pc5, base5, out5, dim5, mem5, hr1, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26⟩ :=
    trace3_block5 hp0 hkp hp_basis basis S t4 regions access pc4 base4 out4 dim4 mem4 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25
  obtain ⟨t6, run6, pc6, base6, out6, dim6, mem6, hr1, hr19, hr20, hr21, hr22, hr24, hr25, hr30⟩ :=
    trace3_block6 hp0 hkp hp_basis basis S t5 regions access pc5 base5 out5 dim5 mem5 hr1 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26
  obtain ⟨t7, run7, pc7, base7, out7, dim7, mem7, hr1, hr15, hr20, hr30⟩ :=
    trace3_block7 hp0 hkp hp_basis basis S t6 regions access pc6 base6 out6 dim6 mem6 hr1 hr19 hr20 hr21 hr22 hr24 hr25 hr30
  obtain ⟨t8, run8, pc8, base8, out8, dim8, mem8, hr28, hr29⟩ :=
    trace3_block8 hp0 hkp hp_basis basis S t7 regions access pc7 base7 out7 dim7 mem7 hr1 hr15 hr20 hr30
  obtain ⟨t9, run9, pc9, base9, out9, dim9, mem9, hr28, hr29⟩ :=
    trace3_block9 hp0 hkp hp_basis basis S t8 regions access pc8 base8 out8 dim8 mem8 hr28 hr29
  refine ⟨t9, (((((((((run0.thenDo run1).thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6).thenDo run7).thenDo run8).thenDo run9), pc9, base9, out9, dim9, mem9, ?_⟩
  rw [hr28, hr29]
  have hlow : ((((BitVec.ofInt 64 (basis 0 0)) * (((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 1))))) - ((BitVec.ofInt 64 (basis 0 1)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 2))) - ((BitVec.ofInt 64 (basis 1 2)) * (BitVec.ofInt 64 (basis 2 0)))))) + ((BitVec.ofInt 64 (basis 0 2)) * (((BitVec.ofInt 64 (basis 1 0)) * (BitVec.ofInt 64 (basis 2 1))) - ((BitVec.ofInt 64 (basis 1 1)) * (BitVec.ofInt 64 (basis 2 0)))))) = BitVec.ofInt 64 basis.det := by
    simp only [det3 basis, ofInt_sub64, BitVec.ofInt_mul, BitVec.ofInt_add]
  rw [hlow, pack_sign]
  apply signExtend_ofInt64
  · exact det23_bounds (by omega) (by omega) hp_basis basis input |>.1
  · exact det23_bounds (by omega) (by omega) hp_basis basis input |>.2

end HermiteSVP.RiscvChallenge
