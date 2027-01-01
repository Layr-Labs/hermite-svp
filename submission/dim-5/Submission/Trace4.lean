import Submission.Trace4Part0
import Submission.Trace4Part1
import Submission.Trace4Part2
import Submission.Trace4Part3
import Submission.Trace4Part4
import Submission.Trace4Part5
import Submission.Trace4Part6
import Submission.Trace4Part7
import Submission.Trace4Part8
import Submission.Trace4Part9
import Submission.Trace4Part10
import Submission.Trace4Part11
import Submission.Trace4Part12
import Submission.Trace4Part13
import Submission.Trace4Part14
import Submission.Trace4Part15
import Submission.Trace4Part16
import Submission.Trace4Part17
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

 theorem trace4 {p : Nat} (hp0 : 0 < p) (hkp : 4 ≤ p) (hp_basis : p ≤ 5)
    (basis : Basis 4) (S : Nat) (regions : MemoryRegions)
    (input : RiscvDimensionInput p basis) (access : StaticAccess 4 regions) :
    let s := riscvDimensionInitial p image basis S 41158 1
    ∃ finish, GuardedRuns regions image s finish 133 177 ∧
      finish.pc = 0x1750 ∧
      finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧
      finish.getReg .x11 = word (riscvDimensionOutputBase p 4) ∧
      finish.getReg .x12 = word 4 ∧
      finish.mem = s.mem ∧
      pack (finish.getReg .x28) (finish.getReg .x29) = BitVec.ofInt 128 basis.det := by
  dsimp only
  have pcstart : (riscvDimensionInitial p image basis S 41158 1).pc = 0x1000 := by rfl
  have basestart : (riscvDimensionInitial p image basis S 41158 1).getReg .x10 = word DIMENSION_INPUT_BASE := by rfl
  have outstart : (riscvDimensionInitial p image basis S 41158 1).getReg .x11 = word (riscvDimensionOutputBase p 4) := by rfl
  have dimstart : (riscvDimensionInitial p image basis S 41158 1).getReg .x12 = word 4 := by rfl
  have memstart : (riscvDimensionInitial p image basis S 41158 1).mem = (riscvDimensionInitial p image basis S 41158 1).mem := rfl
  have hr0 : (riscvDimensionInitial p image basis S 41158 1).getReg .x0 = (0 : BitVec 64) := by rfl
  obtain ⟨t0, run0, pc0, base0, out0, dim0, mem0, hr0⟩ :=
    trace4_block0 hp0 hkp hp_basis basis S (riscvDimensionInitial p image basis S 41158 1) regions access pcstart basestart outstart dimstart memstart hr0
  obtain ⟨t1, run1, pc1, base1, out1, dim1, mem1, hr0⟩ :=
    trace4_block1 hp0 hkp hp_basis basis S t0 regions access pc0 base0 out0 dim0 mem0 hr0
  obtain ⟨t2, run2, pc2, base2, out2, dim2, mem2, hr0, hr18, hr19, hr28, hr29⟩ :=
    trace4_block2 hp0 hkp hp_basis basis S t1 regions access pc1 base1 out1 dim1 mem1 hr0
  obtain ⟨t3, run3, pc3, base3, out3, dim3, mem3, hr0, hr18, hr19, hr20, hr21, hr22, hr23, hr28, hr29⟩ :=
    trace4_block3 hp0 hkp hp_basis basis S t2 regions access pc2 base2 out2 dim2 mem2 hr0 hr18 hr19 hr28 hr29
  obtain ⟨t4, run4, pc4, base4, out4, dim4, mem4, hr0, hr1, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr28, hr29⟩ :=
    trace4_block4 hp0 hkp hp_basis basis S t3 regions access pc3 base3 out3 dim3 mem3 hr0 hr18 hr19 hr20 hr21 hr22 hr23 hr28 hr29
  obtain ⟨t5, run5, pc5, base5, out5, dim5, mem5, hr0, hr1, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr28, hr29, hr30⟩ :=
    trace4_block5 hp0 hkp hp_basis basis S t4 regions access pc4 base4 out4 dim4 mem4 hr0 hr1 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr28 hr29
  obtain ⟨t6, run6, pc6, base6, out6, dim6, mem6, hr0, hr20, hr21, hr22, hr24, hr25, hr28, hr29, hr30⟩ :=
    trace4_block6 hp0 hkp hp_basis basis S t5 regions access pc5 base5 out5 dim5 mem5 hr0 hr1 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr28 hr29 hr30
  obtain ⟨t7, run7, pc7, base7, out7, dim7, mem7, hr0, hr28, hr29, hr30, hr31⟩ :=
    trace4_block7 hp0 hkp hp_basis basis S t6 regions access pc6 base6 out6 dim6 mem6 hr0 hr20 hr21 hr22 hr24 hr25 hr28 hr29 hr30
  obtain ⟨t8, run8, pc8, base8, out8, dim8, mem8, hr0, hr28, hr29, hr30, hr31⟩ :=
    trace4_block8 hp0 hkp hp_basis basis S t7 regions access pc7 base7 out7 dim7 mem7 hr0 hr28 hr29 hr30 hr31
  obtain ⟨t9, run9, pc9, base9, out9, dim9, mem9, hr0, hr15, hr28, hr29⟩ :=
    trace4_block9 hp0 hkp hp_basis basis S t8 regions access pc8 base8 out8 dim8 mem8 hr0 hr28 hr29 hr30 hr31
  obtain ⟨t10, run10, pc10, base10, out10, dim10, mem10, hr0, hr18, hr19, hr20, hr28, hr29⟩ :=
    trace4_block10 hp0 hkp hp_basis basis S t9 regions access pc9 base9 out9 dim9 mem9 hr0 hr15 hr28 hr29
  obtain ⟨t11, run11, pc11, base11, out11, dim11, mem11, hr0, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr28, hr29⟩ :=
    trace4_block11 hp0 hkp hp_basis basis S t10 regions access pc10 base10 out10 dim10 mem10 hr0 hr18 hr19 hr20 hr28 hr29
  obtain ⟨t12, run12, pc12, base12, out12, dim12, mem12, hr0, hr1, hr15, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr28, hr29⟩ :=
    trace4_block12 hp0 hkp hp_basis basis S t11 regions access pc11 base11 out11 dim11 mem11 hr0 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr28 hr29
  obtain ⟨t13, run13, pc13, base13, out13, dim13, mem13, hr0, hr1, hr15, hr19, hr20, hr21, hr22, hr24, hr25, hr28, hr29, hr30⟩ :=
    trace4_block13 hp0 hkp hp_basis basis S t12 regions access pc12 base12 out12 dim12 mem12 hr0 hr1 hr15 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr28 hr29
  obtain ⟨t14, run14, pc14, base14, out14, dim14, mem14, hr0, hr1, hr20, hr22, hr24, hr28, hr29, hr30⟩ :=
    trace4_block14 hp0 hkp hp_basis basis S t13 regions access pc13 base13 out13 dim13 mem13 hr0 hr1 hr15 hr19 hr20 hr21 hr22 hr24 hr25 hr28 hr29 hr30
  obtain ⟨t15, run15, pc15, base15, out15, dim15, mem15, hr0, hr28, hr29, hr30⟩ :=
    trace4_block15 hp0 hkp hp_basis basis S t14 regions access pc14 base14 out14 dim14 mem14 hr0 hr1 hr20 hr22 hr24 hr28 hr29 hr30
  obtain ⟨t16, run16, pc16, base16, out16, dim16, mem16, hr0, hr28, hr29, hr30, hr31⟩ :=
    trace4_block16 hp0 hkp hp_basis basis S t15 regions access pc15 base15 out15 dim15 mem15 hr0 hr28 hr29 hr30
  obtain ⟨t17, run17, pc17, base17, out17, dim17, mem17, hr0, hr15, hr28, hr29⟩ :=
    trace4_block17 hp0 hkp hp_basis basis S t16 regions access pc16 base16 out16 dim16 mem16 hr0 hr28 hr29 hr30 hr31
  obtain ⟨t18, run18, pc18, base18, out18, dim18, mem18, hr0, hr18, hr19, hr20, hr28, hr29⟩ :=
    trace4_block18 hp0 hkp hp_basis basis S t17 regions access pc17 base17 out17 dim17 mem17 hr0 hr15 hr28 hr29
  obtain ⟨t19, run19, pc19, base19, out19, dim19, mem19, hr0, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr28, hr29⟩ :=
    trace4_block19 hp0 hkp hp_basis basis S t18 regions access pc18 base18 out18 dim18 mem18 hr0 hr18 hr19 hr20 hr28 hr29
  obtain ⟨t20, run20, pc20, base20, out20, dim20, mem20, hr0, hr1, hr15, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr28, hr29⟩ :=
    trace4_block20 hp0 hkp hp_basis basis S t19 regions access pc19 base19 out19 dim19 mem19 hr0 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr28 hr29
  obtain ⟨t21, run21, pc21, base21, out21, dim21, mem21, hr0, hr1, hr15, hr19, hr20, hr21, hr22, hr24, hr25, hr28, hr29, hr30⟩ :=
    trace4_block21 hp0 hkp hp_basis basis S t20 regions access pc20 base20 out20 dim20 mem20 hr0 hr1 hr15 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr28 hr29
  obtain ⟨t22, run22, pc22, base22, out22, dim22, mem22, hr0, hr1, hr20, hr22, hr24, hr28, hr29, hr30⟩ :=
    trace4_block22 hp0 hkp hp_basis basis S t21 regions access pc21 base21 out21 dim21 mem21 hr0 hr1 hr15 hr19 hr20 hr21 hr22 hr24 hr25 hr28 hr29 hr30
  obtain ⟨t23, run23, pc23, base23, out23, dim23, mem23, hr0, hr28, hr29, hr30⟩ :=
    trace4_block23 hp0 hkp hp_basis basis S t22 regions access pc22 base22 out22 dim22 mem22 hr0 hr1 hr20 hr22 hr24 hr28 hr29 hr30
  obtain ⟨t24, run24, pc24, base24, out24, dim24, mem24, hr0, hr1, hr29, hr30, hr31⟩ :=
    trace4_block24 hp0 hkp hp_basis basis S t23 regions access pc23 base23 out23 dim23 mem23 hr0 hr28 hr29 hr30
  obtain ⟨t25, run25, pc25, base25, out25, dim25, mem25, hr0, hr28, hr29⟩ :=
    trace4_block25 hp0 hkp hp_basis basis S t24 regions access pc24 base24 out24 dim24 mem24 hr0 hr1 hr29 hr30 hr31
  obtain ⟨t26, run26, pc26, base26, out26, dim26, mem26, hr0, hr18, hr19, hr20, hr21, hr28, hr29⟩ :=
    trace4_block26 hp0 hkp hp_basis basis S t25 regions access pc25 base25 out25 dim25 mem25 hr0 hr28 hr29
  obtain ⟨t27, run27, pc27, base27, out27, dim27, mem27, hr0, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr28, hr29⟩ :=
    trace4_block27 hp0 hkp hp_basis basis S t26 regions access pc26 base26 out26 dim26 mem26 hr0 hr18 hr19 hr20 hr21 hr28 hr29
  obtain ⟨t28, run28, pc28, base28, out28, dim28, mem28, hr0, hr1, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr28, hr29⟩ :=
    trace4_block28 hp0 hkp hp_basis basis S t27 regions access pc27 base27 out27 dim27 mem27 hr0 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr28 hr29
  obtain ⟨t29, run29, pc29, base29, out29, dim29, mem29, hr0, hr1, hr19, hr20, hr21, hr22, hr24, hr25, hr28, hr29, hr30⟩ :=
    trace4_block29 hp0 hkp hp_basis basis S t28 regions access pc28 base28 out28 dim28 mem28 hr0 hr1 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr28 hr29
  obtain ⟨t30, run30, pc30, base30, out30, dim30, mem30, hr0, hr1, hr15, hr20, hr28, hr29, hr30⟩ :=
    trace4_block30 hp0 hkp hp_basis basis S t29 regions access pc29 base29 out29 dim29 mem29 hr0 hr1 hr19 hr20 hr21 hr22 hr24 hr25 hr28 hr29 hr30
  obtain ⟨t31, run31, pc31, base31, out31, dim31, mem31, hr0, hr27, hr28, hr29, hr30⟩ :=
    trace4_block31 hp0 hkp hp_basis basis S t30 regions access pc30 base30 out30 dim30 mem30 hr0 hr1 hr15 hr20 hr28 hr29 hr30
  obtain ⟨t32, run32, pc32, base32, out32, dim32, mem32, hr0, hr1, hr29, hr30, hr31⟩ :=
    trace4_block32 hp0 hkp hp_basis basis S t31 regions access pc31 base31 out31 dim31 mem31 hr0 hr27 hr28 hr29 hr30
  obtain ⟨t33, run33, pc33, base33, out33, dim33, mem33, hr28, hr29⟩ :=
    trace4_block33 hp0 hkp hp_basis basis S t32 regions access pc32 base32 out32 dim32 mem32 hr0 hr1 hr29 hr30 hr31
  obtain ⟨t34, run34, pc34, base34, out34, dim34, mem34, hr28, hr29⟩ :=
    trace4_block34 hp0 hkp hp_basis basis S t33 regions access pc33 base33 out33 dim33 mem33 hr28 hr29
  refine ⟨t34, ((((((((((((((((((((((((((((((((((run0.thenDo run1).thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6).thenDo run7).thenDo run8).thenDo run9).thenDo run10).thenDo run11).thenDo run12).thenDo run13).thenDo run14).thenDo run15).thenDo run16).thenDo run17).thenDo run18).thenDo run19).thenDo run20).thenDo run21).thenDo run22).thenDo run23).thenDo run24).thenDo run25).thenDo run26).thenDo run27).thenDo run28).thenDo run29).thenDo run30).thenDo run31).thenDo run32).thenDo run33).thenDo run34), pc34, base34, out34, dim34, mem34, ?_⟩
  rw [hr28, hr29]
  have pack_zero (lo hi : BitVec 64) : pack (lo + 0) hi = pack lo hi := by
    simp
  rw [pack_zero, pack_accum_rhs]
  iterate 3 rw [pack_zero, pack_accum_rhs]
  simp only [← BitVec.ofInt_mul, ← BitVec.ofInt_add, ← ofInt_sub128, ← ofInt_sub64]
  simp only [basis_signExtend hp_basis basis input,
    signExtend_minor2 hp_basis basis input, signExtend_minor3 hp_basis basis input,
    signExtend_neg_minor2 hp_basis basis input, signExtend_neg_minor3 hp_basis basis input]
  simp only [← BitVec.ofInt_mul, ← BitVec.ofInt_add, ← BitVec.ofInt_neg,
    ← ofInt_sub128, ← ofInt_sub64]
  simp [pack]
  rw [det4 basis]
  iterate 3 rw [← BitVec.ofInt_add]
  apply congrArg (BitVec.ofInt 128)
  ring

end HermiteSVP.RiscvChallenge
