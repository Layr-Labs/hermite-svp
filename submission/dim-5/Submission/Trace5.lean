import Submission.Trace5Part0
import Submission.Trace5Part1
import Submission.Trace5Part2
import Submission.Trace5Part3
import Submission.Trace5Part4
import Submission.Trace5Part5
import Submission.Trace5Part6
import Submission.Trace5Part7
import Submission.Trace5Part8
import Submission.Trace5Part9
import Submission.Trace5Part10
import Submission.Trace5Part11
import Submission.Trace5Part12
import Submission.Trace5Part13
import Submission.Trace5Part14
import Submission.Trace5Part15
import Submission.Trace5Part16
import Submission.Trace5Part17
import Submission.Trace5Part18
import Submission.Trace5Part19
import Submission.Trace5Part20
import Submission.Trace5Part21
import Submission.Trace5Part22
import Submission.Trace5Part23
import Submission.Trace5Part24
import Submission.Trace5Part25
import Submission.Trace5Part26
import Submission.Trace5Part27
import Submission.Trace5Part28
import Submission.Trace5Part29
import Submission.Trace5Part30
import Submission.Trace5Part31
import Submission.Trace5Part32
import Submission.Trace5Part33
import Submission.Trace5Part34
import Submission.Trace5Part35
import Submission.Trace5Part36
import Submission.Trace5Part37
import Submission.Trace5Part38
import Submission.Trace5Part39
import Submission.Trace5Part40
import Submission.Trace5Part41
import Submission.Trace5Part42
import Submission.Trace5Part43
import Submission.Trace5Part44
import Submission.Trace5Part45
import Submission.Trace5Part46
import Submission.Trace5Part47
import Submission.Trace5Part48
import Submission.Trace5Part49
import Submission.Trace5Part50
import Submission.Trace5Part51
import Submission.Trace5Part52
import Submission.Trace5Part53
import Submission.Trace5Part54
import Submission.Trace5Part55
import Submission.Trace5Part56
import Submission.Trace5Part57
import Submission.Trace5Part58
import Submission.Trace5Part59
import Submission.Trace5Part60
import Submission.Trace5Part61
import Submission.Trace5Part62
import Submission.Trace5Part63
import Submission.Trace5Part64
import Submission.Trace5Part65
import Submission.Trace5Part66
import Submission.Trace5Part67
import Submission.Trace5Part68
import Submission.Trace5Part69
import Submission.Trace5Part70
import Submission.Trace5Part71
import Submission.Trace5Part72
import Submission.Trace5Part73
import Submission.Trace5Part74
import Submission.Trace5Part75
import Submission.Trace5Part76
import Submission.Trace5Part77
import Submission.Trace5Part78
import Submission.Trace5Part79
import Submission.Trace5Part80
import Submission.Trace5Part81
import Submission.Trace5Part82
import Submission.Trace5Part83
import Submission.Trace5Part84
import Submission.Trace5Part85
import Submission.Trace5Part86
namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

 theorem trace5 {p : Nat} (hp0 : 0 < p) (hkp : 5 ≤ p) (hp_basis : p ≤ 5)
    (basis : Basis 5) (S : Nat) (regions : MemoryRegions)
    (input : RiscvDimensionInput p basis) (access : StaticAccess 5 regions) :
    let s := riscvDimensionInitial p image basis S 41158 1
    ∃ finish, GuardedRuns regions image s finish 298 388 ∧
      finish.pc = 0x1750 ∧
      finish.getReg .x10 = word DIMENSION_INPUT_BASE ∧
      finish.getReg .x11 = word (riscvDimensionOutputBase p 5) ∧
      finish.getReg .x12 = word 5 ∧
      finish.mem = s.mem ∧
      pack (finish.getReg .x28) (finish.getReg .x29) = BitVec.ofInt 128 basis.det := by
  dsimp only
  have pcstart : (riscvDimensionInitial p image basis S 41158 1).pc = 0x1000 := by rfl
  have basestart : (riscvDimensionInitial p image basis S 41158 1).getReg .x10 = word DIMENSION_INPUT_BASE := by rfl
  have outstart : (riscvDimensionInitial p image basis S 41158 1).getReg .x11 = word (riscvDimensionOutputBase p 5) := by rfl
  have dimstart : (riscvDimensionInitial p image basis S 41158 1).getReg .x12 = word 5 := by rfl
  have memstart : (riscvDimensionInitial p image basis S 41158 1).mem = (riscvDimensionInitial p image basis S 41158 1).mem := rfl
  have hr0 : (riscvDimensionInitial p image basis S 41158 1).getReg .x0 = (0 : BitVec 64) := by rfl
  obtain ⟨t0, run0, pc0, base0, out0, dim0, mem0, hr0⟩ :=
    trace5_block0 hp0 hkp hp_basis basis S (riscvDimensionInitial p image basis S 41158 1) regions access pcstart basestart outstart dimstart memstart hr0
  obtain ⟨t1, run1, pc1, base1, out1, dim1, mem1, hr0, hr1, hr15, hr28, hr29⟩ :=
    trace5_block1 hp0 hkp hp_basis basis S t0 regions access pc0 base0 out0 dim0 mem0 hr0
  obtain ⟨t2, run2, pc2, base2, out2, dim2, mem2, hr0, hr1, hr28, hr29, hr30⟩ :=
    trace5_block2 hp0 hkp hp_basis basis S t1 regions access pc1 base1 out1 dim1 mem1 hr0 hr1 hr15 hr28 hr29
  obtain ⟨t3, run3, pc3, base3, out3, dim3, mem3, hr0, hr1, hr3, hr28, hr29⟩ :=
    trace5_block3 hp0 hkp hp_basis basis S t2 regions access pc2 base2 out2 dim2 mem2 hr0 hr1 hr28 hr29 hr30
  obtain ⟨t4, run4, pc4, base4, out4, dim4, mem4, hr0, hr3, hr4, hr28, hr29⟩ :=
    trace5_block4 hp0 hkp hp_basis basis S t3 regions access pc3 base3 out3 dim3 mem3 hr0 hr1 hr3 hr28 hr29
  obtain ⟨t5, run5, pc5, base5, out5, dim5, mem5, hr0, hr1, hr3, hr4, hr28, hr29, hr30⟩ :=
    trace5_block5 hp0 hkp hp_basis basis S t4 regions access pc4 base4 out4 dim4 mem4 hr0 hr3 hr4 hr28 hr29
  obtain ⟨t6, run6, pc6, base6, out6, dim6, mem6, hr0, hr1, hr3, hr4, hr5, hr28, hr29⟩ :=
    trace5_block6 hp0 hkp hp_basis basis S t5 regions access pc5 base5 out5 dim5 mem5 hr0 hr1 hr3 hr4 hr28 hr29 hr30
  obtain ⟨t7, run7, pc7, base7, out7, dim7, mem7, hr0, hr1, hr3, hr4, hr5, hr28, hr29, hr30, hr31⟩ :=
    trace5_block7 hp0 hkp hp_basis basis S t6 regions access pc6 base6 out6 dim6 mem6 hr0 hr1 hr3 hr4 hr5 hr28 hr29
  obtain ⟨t8, run8, pc8, base8, out8, dim8, mem8, hr0, hr1, hr3, hr4, hr5, hr6, hr15, hr28, hr29⟩ :=
    trace5_block8 hp0 hkp hp_basis basis S t7 regions access pc7 base7 out7 dim7 mem7 hr0 hr1 hr3 hr4 hr5 hr28 hr29 hr30 hr31
  obtain ⟨t9, run9, pc9, base9, out9, dim9, mem9, hr0, hr1, hr3, hr4, hr5, hr6, hr28, hr29, hr30⟩ :=
    trace5_block9 hp0 hkp hp_basis basis S t8 regions access pc8 base8 out8 dim8 mem8 hr0 hr1 hr3 hr4 hr5 hr6 hr15 hr28 hr29
  obtain ⟨t10, run10, pc10, base10, out10, dim10, mem10, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr28, hr29⟩ :=
    trace5_block10 hp0 hkp hp_basis basis S t9 regions access pc9 base9 out9 dim9 mem9 hr0 hr1 hr3 hr4 hr5 hr6 hr28 hr29 hr30
  obtain ⟨t11, run11, pc11, base11, out11, dim11, mem11, hr0, hr3, hr4, hr5, hr6, hr7, hr8, hr28, hr29⟩ :=
    trace5_block11 hp0 hkp hp_basis basis S t10 regions access pc10 base10 out10 dim10 mem10 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr28 hr29
  obtain ⟨t12, run12, pc12, base12, out12, dim12, mem12, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr28, hr29, hr30⟩ :=
    trace5_block12 hp0 hkp hp_basis basis S t11 regions access pc11 base11 out11 dim11 mem11 hr0 hr3 hr4 hr5 hr6 hr7 hr8 hr28 hr29
  obtain ⟨t13, run13, pc13, base13, out13, dim13, mem13, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr28, hr29⟩ :=
    trace5_block13 hp0 hkp hp_basis basis S t12 regions access pc12 base12 out12 dim12 mem12 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr28 hr29 hr30
  obtain ⟨t14, run14, pc14, base14, out14, dim14, mem14, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr28, hr29, hr30, hr31⟩ :=
    trace5_block14 hp0 hkp hp_basis basis S t13 regions access pc13 base13 out13 dim13 mem13 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr28 hr29
  obtain ⟨t15, run15, pc15, base15, out15, dim15, mem15, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr15, hr28, hr29⟩ :=
    trace5_block15 hp0 hkp hp_basis basis S t14 regions access pc14 base14 out14 dim14 mem14 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr28 hr29 hr30 hr31
  obtain ⟨t16, run16, pc16, base16, out16, dim16, mem16, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr28, hr29, hr30⟩ :=
    trace5_block16 hp0 hkp hp_basis basis S t15 regions access pc15 base15 out15 dim15 mem15 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr15 hr28 hr29
  obtain ⟨t17, run17, pc17, base17, out17, dim17, mem17, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr28, hr29⟩ :=
    trace5_block17 hp0 hkp hp_basis basis S t16 regions access pc16 base16 out16 dim16 mem16 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr28 hr29 hr30
  obtain ⟨t18, run18, pc18, base18, out18, dim18, mem18, hr0, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr28, hr29⟩ :=
    trace5_block18 hp0 hkp hp_basis basis S t17 regions access pc17 base17 out17 dim17 mem17 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr28 hr29
  obtain ⟨t19, run19, pc19, base19, out19, dim19, mem19, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr28, hr29, hr30⟩ :=
    trace5_block19 hp0 hkp hp_basis basis S t18 regions access pc18 base18 out18 dim18 mem18 hr0 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr28 hr29
  obtain ⟨t20, run20, pc20, base20, out20, dim20, mem20, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr28, hr29⟩ :=
    trace5_block20 hp0 hkp hp_basis basis S t19 regions access pc19 base19 out19 dim19 mem19 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr28 hr29 hr30
  obtain ⟨t21, run21, pc21, base21, out21, dim21, mem21, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr28, hr29, hr30, hr31⟩ :=
    trace5_block21 hp0 hkp hp_basis basis S t20 regions access pc20 base20 out20 dim20 mem20 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr28 hr29
  obtain ⟨t22, run22, pc22, base22, out22, dim22, mem22, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr15, hr16, hr17, hr18, hr28, hr29⟩ :=
    trace5_block22 hp0 hkp hp_basis basis S t21 regions access pc21 base21 out21 dim21 mem21 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr28 hr29 hr30 hr31
  obtain ⟨t23, run23, pc23, base23, out23, dim23, mem23, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr28, hr29, hr30⟩ :=
    trace5_block23 hp0 hkp hp_basis basis S t22 regions access pc22 base22 out22 dim22 mem22 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr15 hr16 hr17 hr18 hr28 hr29
  obtain ⟨t24, run24, pc24, base24, out24, dim24, mem24, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr28, hr29⟩ :=
    trace5_block24 hp0 hkp hp_basis basis S t23 regions access pc23 base23 out23 dim23 mem23 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr28 hr29 hr30
  obtain ⟨t25, run25, pc25, base25, out25, dim25, mem25, hr0, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr28, hr29⟩ :=
    trace5_block25 hp0 hkp hp_basis basis S t24 regions access pc24 base24 out24 dim24 mem24 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr28 hr29
  obtain ⟨t26, run26, pc26, base26, out26, dim26, mem26, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr28, hr29, hr30⟩ :=
    trace5_block26 hp0 hkp hp_basis basis S t25 regions access pc25 base25 out25 dim25 mem25 hr0 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr28 hr29
  obtain ⟨t27, run27, pc27, base27, out27, dim27, mem27, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr28, hr29⟩ :=
    trace5_block27 hp0 hkp hp_basis basis S t26 regions access pc26 base26 out26 dim26 mem26 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr28 hr29 hr30
  obtain ⟨t28, run28, pc28, base28, out28, dim28, mem28, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr28, hr29, hr30, hr31⟩ :=
    trace5_block28 hp0 hkp hp_basis basis S t27 regions access pc27 base27 out27 dim27 mem27 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr28 hr29
  obtain ⟨t29, run29, pc29, base29, out29, dim29, mem29, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr28, hr29⟩ :=
    trace5_block29 hp0 hkp hp_basis basis S t28 regions access pc28 base28 out28 dim28 mem28 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr28 hr29 hr30 hr31
  obtain ⟨t30, run30, pc30, base30, out30, dim30, mem30, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr28, hr29, hr30⟩ :=
    trace5_block30 hp0 hkp hp_basis basis S t29 regions access pc29 base29 out29 dim29 mem29 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr28 hr29
  obtain ⟨t31, run31, pc31, base31, out31, dim31, mem31, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr28, hr29⟩ :=
    trace5_block31 hp0 hkp hp_basis basis S t30 regions access pc30 base30 out30 dim30 mem30 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr28 hr29 hr30
  obtain ⟨t32, run32, pc32, base32, out32, dim32, mem32, hr0, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr28, hr29⟩ :=
    trace5_block32 hp0 hkp hp_basis basis S t31 regions access pc31 base31 out31 dim31 mem31 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr28 hr29
  obtain ⟨t33, run33, pc33, base33, out33, dim33, mem33, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr28, hr29, hr30⟩ :=
    trace5_block33 hp0 hkp hp_basis basis S t32 regions access pc32 base32 out32 dim32 mem32 hr0 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr28 hr29
  obtain ⟨t34, run34, pc34, base34, out34, dim34, mem34, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr28, hr29⟩ :=
    trace5_block34 hp0 hkp hp_basis basis S t33 regions access pc33 base33 out33 dim33 mem33 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr28 hr29 hr30
  obtain ⟨t35, run35, pc35, base35, out35, dim35, mem35, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr28, hr29, hr30, hr31⟩ :=
    trace5_block35 hp0 hkp hp_basis basis S t34 regions access pc34 base34 out34 dim34 mem34 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr28 hr29
  obtain ⟨t36, run36, pc36, base36, out36, dim36, mem36, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr28, hr29⟩ :=
    trace5_block36 hp0 hkp hp_basis basis S t35 regions access pc35 base35 out35 dim35 mem35 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr28 hr29 hr30 hr31
  obtain ⟨t37, run37, pc37, base37, out37, dim37, mem37, hr0, hr1, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr28, hr29⟩ :=
    trace5_block37 hp0 hkp hp_basis basis S t36 regions access pc36 base36 out36 dim36 mem36 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr28 hr29
  obtain ⟨t38, run38, pc38, base38, out38, dim38, mem38, hr0, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr28, hr29, hr30, hr31⟩ :=
    trace5_block38 hp0 hkp hp_basis basis S t37 regions access pc37 base37 out37 dim37 mem37 hr0 hr1 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr28 hr29
  obtain ⟨t39, run39, pc39, base39, out39, dim39, mem39, hr0, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr28, hr29⟩ :=
    trace5_block39 hp0 hkp hp_basis basis S t38 regions access pc38 base38 out38 dim38 mem38 hr0 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr28 hr29 hr30 hr31
  obtain ⟨t40, run40, pc40, base40, out40, dim40, mem40, hr0, hr1, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr28, hr29⟩ :=
    trace5_block40 hp0 hkp hp_basis basis S t39 regions access pc39 base39 out39 dim39 mem39 hr0 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr28 hr29
  obtain ⟨t41, run41, pc41, base41, out41, dim41, mem41, hr0, hr1, hr4, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr28, hr29⟩ :=
    trace5_block41 hp0 hkp hp_basis basis S t40 regions access pc40 base40 out40 dim40 mem40 hr0 hr1 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr28 hr29
  obtain ⟨t42, run42, pc42, base42, out42, dim42, mem42, hr0, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr28, hr29, hr30, hr31⟩ :=
    trace5_block42 hp0 hkp hp_basis basis S t41 regions access pc41 base41 out41 dim41 mem41 hr0 hr1 hr4 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr28 hr29
  obtain ⟨t43, run43, pc43, base43, out43, dim43, mem43, hr0, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr28, hr29⟩ :=
    trace5_block43 hp0 hkp hp_basis basis S t42 regions access pc42 base42 out42 dim42 mem42 hr0 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr28 hr29 hr30 hr31
  obtain ⟨t44, run44, pc44, base44, out44, dim44, mem44, hr0, hr1, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr28, hr29⟩ :=
    trace5_block44 hp0 hkp hp_basis basis S t43 regions access pc43 base43 out43 dim43 mem43 hr0 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr28 hr29
  obtain ⟨t45, run45, pc45, base45, out45, dim45, mem45, hr0, hr1, hr5, hr6, hr7, hr8, hr9, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr28, hr29⟩ :=
    trace5_block45 hp0 hkp hp_basis basis S t44 regions access pc44 base44 out44 dim44 mem44 hr0 hr1 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr28 hr29
  obtain ⟨t46, run46, pc46, base46, out46, dim46, mem46, hr0, hr1, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr29, hr30, hr31⟩ :=
    trace5_block46 hp0 hkp hp_basis basis S t45 regions access pc45 base45 out45 dim45 mem45 hr0 hr1 hr5 hr6 hr7 hr8 hr9 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr28 hr29
  obtain ⟨t47, run47, pc47, base47, out47, dim47, mem47, hr0, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr28, hr29⟩ :=
    trace5_block47 hp0 hkp hp_basis basis S t46 regions access pc46 base46 out46 dim46 mem46 hr0 hr1 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr29 hr30 hr31
  obtain ⟨t48, run48, pc48, base48, out48, dim48, mem48, hr0, hr1, hr6, hr7, hr8, hr9, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr28, hr29⟩ :=
    trace5_block48 hp0 hkp hp_basis basis S t47 regions access pc47 base47 out47 dim47 mem47 hr0 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr28 hr29
  obtain ⟨t49, run49, pc49, base49, out49, dim49, mem49, hr0, hr6, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr28, hr29, hr30⟩ :=
    trace5_block49 hp0 hkp hp_basis basis S t48 regions access pc48 base48 out48 dim48 mem48 hr0 hr1 hr6 hr7 hr8 hr9 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr28 hr29
  obtain ⟨t50, run50, pc50, base50, out50, dim50, mem50, hr0, hr1, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr29, hr30, hr31⟩ :=
    trace5_block50 hp0 hkp hp_basis basis S t49 regions access pc49 base49 out49 dim49 mem49 hr0 hr6 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr28 hr29 hr30
  obtain ⟨t51, run51, pc51, base51, out51, dim51, mem51, hr0, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr28, hr29⟩ :=
    trace5_block51 hp0 hkp hp_basis basis S t50 regions access pc50 base50 out50 dim50 mem50 hr0 hr1 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr29 hr30 hr31
  obtain ⟨t52, run52, pc52, base52, out52, dim52, mem52, hr0, hr1, hr7, hr8, hr9, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr28, hr29⟩ :=
    trace5_block52 hp0 hkp hp_basis basis S t51 regions access pc51 base51 out51 dim51 mem51 hr0 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr26 hr28 hr29
  obtain ⟨t53, run53, pc53, base53, out53, dim53, mem53, hr0, hr7, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr28, hr29, hr30⟩ :=
    trace5_block53 hp0 hkp hp_basis basis S t52 regions access pc52 base52 out52 dim52 mem52 hr0 hr1 hr7 hr8 hr9 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr28 hr29
  obtain ⟨t54, run54, pc54, base54, out54, dim54, mem54, hr0, hr1, hr8, hr9, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr29, hr31⟩ :=
    trace5_block54 hp0 hkp hp_basis basis S t53 regions access pc53 base53 out53 dim53 mem53 hr0 hr7 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr28 hr29 hr30
  obtain ⟨t55, run55, pc55, base55, out55, dim55, mem55, hr0, hr1, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr28, hr29⟩ :=
    trace5_block55 hp0 hkp hp_basis basis S t54 regions access pc54 base54 out54 dim54 mem54 hr0 hr1 hr8 hr9 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr29 hr31
  obtain ⟨t56, run56, pc56, base56, out56, dim56, mem56, hr0, hr1, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr28, hr29⟩ :=
    trace5_block56 hp0 hkp hp_basis basis S t55 regions access pc55 base55 out55 dim55 mem55 hr0 hr1 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr25 hr28 hr29
  obtain ⟨t57, run57, pc57, base57, out57, dim57, mem57, hr0, hr8, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr28, hr29, hr30⟩ :=
    trace5_block57 hp0 hkp hp_basis basis S t56 regions access pc56 base56 out56 dim56 mem56 hr0 hr1 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr28 hr29
  obtain ⟨t58, run58, pc58, base58, out58, dim58, mem58, hr0, hr1, hr9, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr29, hr31⟩ :=
    trace5_block58 hp0 hkp hp_basis basis S t57 regions access pc57 base57 out57 dim57 mem57 hr0 hr8 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr28 hr29 hr30
  obtain ⟨t59, run59, pc59, base59, out59, dim59, mem59, hr0, hr1, hr9, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr29⟩ :=
    trace5_block59 hp0 hkp hp_basis basis S t58 regions access pc58 base58 out58 dim58 mem58 hr0 hr1 hr9 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr29 hr31
  obtain ⟨t60, run60, pc60, base60, out60, dim60, mem60, hr0, hr9, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr28, hr29⟩ :=
    trace5_block60 hp0 hkp hp_basis basis S t59 regions access pc59 base59 out59 dim59 mem59 hr0 hr1 hr9 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr29
  obtain ⟨t61, run61, pc61, base61, out61, dim61, mem61, hr0, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr28, hr29⟩ :=
    trace5_block61 hp0 hkp hp_basis basis S t60 regions access pc60 base60 out60 dim60 mem60 hr0 hr9 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr28 hr29
  obtain ⟨t62, run62, pc62, base62, out62, dim62, mem62, hr0, hr1, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr28, hr29⟩ :=
    trace5_block62 hp0 hkp hp_basis basis S t61 regions access pc61 base61 out61 dim61 mem61 hr0 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr28 hr29
  obtain ⟨t63, run63, pc63, base63, out63, dim63, mem63, hr0, hr1, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr28, hr29⟩ :=
    trace5_block63 hp0 hkp hp_basis basis S t62 regions access pc62 base62 out62 dim62 mem62 hr0 hr1 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr24 hr28 hr29
  obtain ⟨t64, run64, pc64, base64, out64, dim64, mem64, hr0, hr1, hr9, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr28, hr29⟩ :=
    trace5_block64 hp0 hkp hp_basis basis S t63 regions access pc63 base63 out63 dim63 mem63 hr0 hr1 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr28 hr29
  obtain ⟨t65, run65, pc65, base65, out65, dim65, mem65, hr0, hr1, hr9, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr28, hr29⟩ :=
    trace5_block65 hp0 hkp hp_basis basis S t64 regions access pc64 base64 out64 dim64 mem64 hr0 hr1 hr9 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr28 hr29
  obtain ⟨t66, run66, pc66, base66, out66, dim66, mem66, hr0, hr1, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr28, hr29⟩ :=
    trace5_block66 hp0 hkp hp_basis basis S t65 regions access pc65 base65 out65 dim65 mem65 hr0 hr1 hr9 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr28 hr29
  obtain ⟨t67, run67, pc67, base67, out67, dim67, mem67, hr0, hr1, hr9, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr28, hr29⟩ :=
    trace5_block67 hp0 hkp hp_basis basis S t66 regions access pc66 base66 out66 dim66 mem66 hr0 hr1 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr28 hr29
  obtain ⟨t68, run68, pc68, base68, out68, dim68, mem68, hr0, hr1, hr9, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr28, hr29⟩ :=
    trace5_block68 hp0 hkp hp_basis basis S t67 regions access pc67 base67 out67 dim67 mem67 hr0 hr1 hr9 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr28 hr29
  obtain ⟨t69, run69, pc69, base69, out69, dim69, mem69, hr0, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr28, hr29, hr30⟩ :=
    trace5_block69 hp0 hkp hp_basis basis S t68 regions access pc68 base68 out68 dim68 mem68 hr0 hr1 hr9 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr28 hr29
  obtain ⟨t70, run70, pc70, base70, out70, dim70, mem70, hr0, hr9, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr28, hr29, hr30, hr31⟩ :=
    trace5_block70 hp0 hkp hp_basis basis S t69 regions access pc69 base69 out69 dim69 mem69 hr0 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr28 hr29 hr30
  obtain ⟨t71, run71, pc71, base71, out71, dim71, mem71, hr0, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr28, hr29, hr30, hr31⟩ :=
    trace5_block71 hp0 hkp hp_basis basis S t70 regions access pc70 base70 out70 dim70 mem70 hr0 hr9 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr28 hr29 hr30 hr31
  obtain ⟨t72, run72, pc72, base72, out72, dim72, mem72, hr0, hr1, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr29, hr30, hr31⟩ :=
    trace5_block72 hp0 hkp hp_basis basis S t71 regions access pc71 base71 out71 dim71 mem71 hr0 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr28 hr29 hr30 hr31
  obtain ⟨t73, run73, pc73, base73, out73, dim73, mem73, hr0, hr1, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr29, hr31⟩ :=
    trace5_block73 hp0 hkp hp_basis basis S t72 regions access pc72 base72 out72 dim72 mem72 hr0 hr1 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr29 hr30 hr31
  obtain ⟨t74, run74, pc74, base74, out74, dim74, mem74, hr0, hr1, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr29⟩ :=
    trace5_block74 hp0 hkp hp_basis basis S t73 regions access pc73 base73 out73 dim73 mem73 hr0 hr1 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr29 hr31
  obtain ⟨t75, run75, pc75, base75, out75, dim75, mem75, hr0, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr28, hr29⟩ :=
    trace5_block75 hp0 hkp hp_basis basis S t74 regions access pc74 base74 out74 dim74 mem74 hr0 hr1 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr29
  obtain ⟨t76, run76, pc76, base76, out76, dim76, mem76, hr0, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr28, hr29⟩ :=
    trace5_block76 hp0 hkp hp_basis basis S t75 regions access pc75 base75 out75 dim75 mem75 hr0 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr28 hr29
  obtain ⟨t77, run77, pc77, base77, out77, dim77, mem77, hr0, hr1, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr28, hr29⟩ :=
    trace5_block77 hp0 hkp hp_basis basis S t76 regions access pc76 base76 out76 dim76 mem76 hr0 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr28 hr29
  obtain ⟨t78, run78, pc78, base78, out78, dim78, mem78, hr0, hr1, hr13, hr14, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr28, hr29⟩ :=
    trace5_block78 hp0 hkp hp_basis basis S t77 regions access pc77 base77 out77 dim77 mem77 hr0 hr1 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr23 hr28 hr29
  obtain ⟨t79, run79, pc79, base79, out79, dim79, mem79, hr0, hr1, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr28, hr29⟩ :=
    trace5_block79 hp0 hkp hp_basis basis S t78 regions access pc78 base78 out78 dim78 mem78 hr0 hr1 hr13 hr14 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr28 hr29
  obtain ⟨t80, run80, pc80, base80, out80, dim80, mem80, hr0, hr1, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr21, hr22, hr28, hr29⟩ :=
    trace5_block80 hp0 hkp hp_basis basis S t79 regions access pc79 base79 out79 dim79 mem79 hr0 hr1 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr20 hr21 hr22 hr28 hr29
  obtain ⟨t81, run81, pc81, base81, out81, dim81, mem81, hr0, hr1, hr13, hr14, hr16, hr17, hr18, hr19, hr21, hr22, hr28, hr29⟩ :=
    trace5_block81 hp0 hkp hp_basis basis S t80 regions access pc80 base80 out80 dim80 mem80 hr0 hr1 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr21 hr22 hr28 hr29
  obtain ⟨t82, run82, pc82, base82, out82, dim82, mem82, hr0, hr1, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr21, hr22, hr28, hr29⟩ :=
    trace5_block82 hp0 hkp hp_basis basis S t81 regions access pc81 base81 out81 dim81 mem81 hr0 hr1 hr13 hr14 hr16 hr17 hr18 hr19 hr21 hr22 hr28 hr29
  obtain ⟨t83, run83, pc83, base83, out83, dim83, mem83, hr0, hr1, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr21, hr22, hr28, hr29⟩ :=
    trace5_block83 hp0 hkp hp_basis basis S t82 regions access pc82 base82 out82 dim82 mem82 hr0 hr1 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr21 hr22 hr28 hr29
  obtain ⟨t84, run84, pc84, base84, out84, dim84, mem84, hr0, hr13, hr14, hr16, hr17, hr18, hr19, hr21, hr22, hr28, hr29, hr30⟩ :=
    trace5_block84 hp0 hkp hp_basis basis S t83 regions access pc83 base83 out83 dim83 mem83 hr0 hr1 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hr21 hr22 hr28 hr29
  obtain ⟨t85, run85, pc85, base85, out85, dim85, mem85, hr0, hr13, hr14, hr16, hr17, hr18, hr19, hr21, hr22, hr28, hr29, hr30, hr31⟩ :=
    trace5_block85 hp0 hkp hp_basis basis S t84 regions access pc84 base84 out84 dim84 mem84 hr0 hr13 hr14 hr16 hr17 hr18 hr19 hr21 hr22 hr28 hr29 hr30
  obtain ⟨t86, run86, pc86, base86, out86, dim86, mem86, hr0, hr14, hr16, hr17, hr18, hr19, hr21, hr22, hr28, hr29, hr30, hr31⟩ :=
    trace5_block86 hp0 hkp hp_basis basis S t85 regions access pc85 base85 out85 dim85 mem85 hr0 hr13 hr14 hr16 hr17 hr18 hr19 hr21 hr22 hr28 hr29 hr30 hr31
  obtain ⟨t87, run87, pc87, base87, out87, dim87, mem87, hr0, hr1, hr14, hr16, hr17, hr18, hr19, hr21, hr22, hr29, hr30, hr31⟩ :=
    trace5_block87 hp0 hkp hp_basis basis S t86 regions access pc86 base86 out86 dim86 mem86 hr0 hr14 hr16 hr17 hr18 hr19 hr21 hr22 hr28 hr29 hr30 hr31
  obtain ⟨t88, run88, pc88, base88, out88, dim88, mem88, hr0, hr1, hr14, hr15, hr16, hr17, hr18, hr19, hr21, hr22, hr29, hr31⟩ :=
    trace5_block88 hp0 hkp hp_basis basis S t87 regions access pc87 base87 out87 dim87 mem87 hr0 hr1 hr14 hr16 hr17 hr18 hr19 hr21 hr22 hr29 hr30 hr31
  obtain ⟨t89, run89, pc89, base89, out89, dim89, mem89, hr0, hr1, hr14, hr15, hr16, hr17, hr18, hr19, hr21, hr22, hr29⟩ :=
    trace5_block89 hp0 hkp hp_basis basis S t88 regions access pc88 base88 out88 dim88 mem88 hr0 hr1 hr14 hr15 hr16 hr17 hr18 hr19 hr21 hr22 hr29 hr31
  obtain ⟨t90, run90, pc90, base90, out90, dim90, mem90, hr0, hr14, hr15, hr16, hr17, hr18, hr19, hr21, hr22, hr28, hr29⟩ :=
    trace5_block90 hp0 hkp hp_basis basis S t89 regions access pc89 base89 out89 dim89 mem89 hr0 hr1 hr14 hr15 hr16 hr17 hr18 hr19 hr21 hr22 hr29
  obtain ⟨t91, run91, pc91, base91, out91, dim91, mem91, hr0, hr14, hr16, hr17, hr18, hr19, hr21, hr22, hr28, hr29⟩ :=
    trace5_block91 hp0 hkp hp_basis basis S t90 regions access pc90 base90 out90 dim90 mem90 hr0 hr14 hr15 hr16 hr17 hr18 hr19 hr21 hr22 hr28 hr29
  obtain ⟨t92, run92, pc92, base92, out92, dim92, mem92, hr0, hr1, hr14, hr16, hr17, hr18, hr19, hr21, hr22, hr28, hr29⟩ :=
    trace5_block92 hp0 hkp hp_basis basis S t91 regions access pc91 base91 out91 dim91 mem91 hr0 hr14 hr16 hr17 hr18 hr19 hr21 hr22 hr28 hr29
  obtain ⟨t93, run93, pc93, base93, out93, dim93, mem93, hr0, hr1, hr14, hr16, hr17, hr18, hr19, hr21, hr28, hr29⟩ :=
    trace5_block93 hp0 hkp hp_basis basis S t92 regions access pc92 base92 out92 dim92 mem92 hr0 hr1 hr14 hr16 hr17 hr18 hr19 hr21 hr22 hr28 hr29
  obtain ⟨t94, run94, pc94, base94, out94, dim94, mem94, hr0, hr1, hr14, hr15, hr16, hr17, hr18, hr19, hr21, hr28, hr29⟩ :=
    trace5_block94 hp0 hkp hp_basis basis S t93 regions access pc93 base93 out93 dim93 mem93 hr0 hr1 hr14 hr16 hr17 hr18 hr19 hr21 hr28 hr29
  obtain ⟨t95, run95, pc95, base95, out95, dim95, mem95, hr0, hr1, hr14, hr15, hr16, hr17, hr18, hr21, hr28, hr29⟩ :=
    trace5_block95 hp0 hkp hp_basis basis S t94 regions access pc94 base94 out94 dim94 mem94 hr0 hr1 hr14 hr15 hr16 hr17 hr18 hr19 hr21 hr28 hr29
  obtain ⟨t96, run96, pc96, base96, out96, dim96, mem96, hr0, hr1, hr14, hr16, hr17, hr18, hr21, hr28, hr29⟩ :=
    trace5_block96 hp0 hkp hp_basis basis S t95 regions access pc95 base95 out95 dim95 mem95 hr0 hr1 hr14 hr15 hr16 hr17 hr18 hr21 hr28 hr29
  obtain ⟨t97, run97, pc97, base97, out97, dim97, mem97, hr0, hr1, hr14, hr15, hr16, hr17, hr18, hr21, hr28, hr29⟩ :=
    trace5_block97 hp0 hkp hp_basis basis S t96 regions access pc96 base96 out96 dim96 mem96 hr0 hr1 hr14 hr16 hr17 hr18 hr21 hr28 hr29
  obtain ⟨t98, run98, pc98, base98, out98, dim98, mem98, hr0, hr1, hr14, hr15, hr16, hr17, hr18, hr21, hr28, hr29⟩ :=
    trace5_block98 hp0 hkp hp_basis basis S t97 regions access pc97 base97 out97 dim97 mem97 hr0 hr1 hr14 hr15 hr16 hr17 hr18 hr21 hr28 hr29
  obtain ⟨t99, run99, pc99, base99, out99, dim99, mem99, hr0, hr14, hr16, hr17, hr18, hr21, hr28, hr29, hr30⟩ :=
    trace5_block99 hp0 hkp hp_basis basis S t98 regions access pc98 base98 out98 dim98 mem98 hr0 hr1 hr14 hr15 hr16 hr17 hr18 hr21 hr28 hr29
  obtain ⟨t100, run100, pc100, base100, out100, dim100, mem100, hr0, hr14, hr16, hr17, hr18, hr21, hr28, hr29, hr30⟩ :=
    trace5_block100 hp0 hkp hp_basis basis S t99 regions access pc99 base99 out99 dim99 mem99 hr0 hr14 hr16 hr17 hr18 hr21 hr28 hr29 hr30
  obtain ⟨t101, run101, pc101, base101, out101, dim101, mem101, hr0, hr14, hr16, hr17, hr18, hr21, hr28, hr29, hr30, hr31⟩ :=
    trace5_block101 hp0 hkp hp_basis basis S t100 regions access pc100 base100 out100 dim100 mem100 hr0 hr14 hr16 hr17 hr18 hr21 hr28 hr29 hr30
  obtain ⟨t102, run102, pc102, base102, out102, dim102, mem102, hr0, hr16, hr17, hr18, hr21, hr28, hr29, hr30, hr31⟩ :=
    trace5_block102 hp0 hkp hp_basis basis S t101 regions access pc101 base101 out101 dim101 mem101 hr0 hr14 hr16 hr17 hr18 hr21 hr28 hr29 hr30 hr31
  obtain ⟨t103, run103, pc103, base103, out103, dim103, mem103, hr0, hr1, hr16, hr17, hr18, hr21, hr29, hr30, hr31⟩ :=
    trace5_block103 hp0 hkp hp_basis basis S t102 regions access pc102 base102 out102 dim102 mem102 hr0 hr16 hr17 hr18 hr21 hr28 hr29 hr30 hr31
  obtain ⟨t104, run104, pc104, base104, out104, dim104, mem104, hr0, hr1, hr15, hr16, hr17, hr18, hr21, hr29, hr31⟩ :=
    trace5_block104 hp0 hkp hp_basis basis S t103 regions access pc103 base103 out103 dim103 mem103 hr0 hr1 hr16 hr17 hr18 hr21 hr29 hr30 hr31
  obtain ⟨t105, run105, pc105, base105, out105, dim105, mem105, hr0, hr1, hr15, hr16, hr17, hr18, hr21, hr29⟩ :=
    trace5_block105 hp0 hkp hp_basis basis S t104 regions access pc104 base104 out104 dim104 mem104 hr0 hr1 hr15 hr16 hr17 hr18 hr21 hr29 hr31
  obtain ⟨t106, run106, pc106, base106, out106, dim106, mem106, hr0, hr15, hr16, hr17, hr18, hr21, hr28, hr29⟩ :=
    trace5_block106 hp0 hkp hp_basis basis S t105 regions access pc105 base105 out105 dim105 mem105 hr0 hr1 hr15 hr16 hr17 hr18 hr21 hr29
  obtain ⟨t107, run107, pc107, base107, out107, dim107, mem107, hr0, hr16, hr17, hr18, hr21, hr28, hr29⟩ :=
    trace5_block107 hp0 hkp hp_basis basis S t106 regions access pc106 base106 out106 dim106 mem106 hr0 hr15 hr16 hr17 hr18 hr21 hr28 hr29
  obtain ⟨t108, run108, pc108, base108, out108, dim108, mem108, hr0, hr1, hr16, hr17, hr18, hr21, hr28, hr29⟩ :=
    trace5_block108 hp0 hkp hp_basis basis S t107 regions access pc107 base107 out107 dim107 mem107 hr0 hr16 hr17 hr18 hr21 hr28 hr29
  obtain ⟨t109, run109, pc109, base109, out109, dim109, mem109, hr0, hr1, hr16, hr17, hr18, hr28, hr29⟩ :=
    trace5_block109 hp0 hkp hp_basis basis S t108 regions access pc108 base108 out108 dim108 mem108 hr0 hr1 hr16 hr17 hr18 hr21 hr28 hr29
  obtain ⟨t110, run110, pc110, base110, out110, dim110, mem110, hr0, hr1, hr15, hr16, hr17, hr18, hr28, hr29⟩ :=
    trace5_block110 hp0 hkp hp_basis basis S t109 regions access pc109 base109 out109 dim109 mem109 hr0 hr1 hr16 hr17 hr18 hr28 hr29
  obtain ⟨t111, run111, pc111, base111, out111, dim111, mem111, hr0, hr1, hr15, hr16, hr17, hr28, hr29⟩ :=
    trace5_block111 hp0 hkp hp_basis basis S t110 regions access pc110 base110 out110 dim110 mem110 hr0 hr1 hr15 hr16 hr17 hr18 hr28 hr29
  obtain ⟨t112, run112, pc112, base112, out112, dim112, mem112, hr0, hr1, hr16, hr17, hr28, hr29⟩ :=
    trace5_block112 hp0 hkp hp_basis basis S t111 regions access pc111 base111 out111 dim111 mem111 hr0 hr1 hr15 hr16 hr17 hr28 hr29
  obtain ⟨t113, run113, pc113, base113, out113, dim113, mem113, hr0, hr1, hr15, hr16, hr17, hr28, hr29⟩ :=
    trace5_block113 hp0 hkp hp_basis basis S t112 regions access pc112 base112 out112 dim112 mem112 hr0 hr1 hr16 hr17 hr28 hr29
  obtain ⟨t114, run114, pc114, base114, out114, dim114, mem114, hr0, hr1, hr15, hr16, hr28, hr29⟩ :=
    trace5_block114 hp0 hkp hp_basis basis S t113 regions access pc113 base113 out113 dim113 mem113 hr0 hr1 hr15 hr16 hr17 hr28 hr29
  obtain ⟨t115, run115, pc115, base115, out115, dim115, mem115, hr0, hr16, hr28, hr29, hr30⟩ :=
    trace5_block115 hp0 hkp hp_basis basis S t114 regions access pc114 base114 out114 dim114 mem114 hr0 hr1 hr15 hr16 hr28 hr29
  obtain ⟨t116, run116, pc116, base116, out116, dim116, mem116, hr0, hr16, hr28, hr29, hr30, hr31⟩ :=
    trace5_block116 hp0 hkp hp_basis basis S t115 regions access pc115 base115 out115 dim115 mem115 hr0 hr16 hr28 hr29 hr30
  obtain ⟨t117, run117, pc117, base117, out117, dim117, mem117, hr0, hr28, hr29, hr30, hr31⟩ :=
    trace5_block117 hp0 hkp hp_basis basis S t116 regions access pc116 base116 out116 dim116 mem116 hr0 hr16 hr28 hr29 hr30 hr31
  obtain ⟨t118, run118, pc118, base118, out118, dim118, mem118, hr0, hr1, hr29, hr30, hr31⟩ :=
    trace5_block118 hp0 hkp hp_basis basis S t117 regions access pc117 base117 out117 dim117 mem117 hr0 hr28 hr29 hr30 hr31
  obtain ⟨t119, run119, pc119, base119, out119, dim119, mem119, hr0, hr1, hr15, hr29, hr31⟩ :=
    trace5_block119 hp0 hkp hp_basis basis S t118 regions access pc118 base118 out118 dim118 mem118 hr0 hr1 hr29 hr30 hr31
  obtain ⟨t120, run120, pc120, base120, out120, dim120, mem120, hr0, hr1, hr15, hr29⟩ :=
    trace5_block120 hp0 hkp hp_basis basis S t119 regions access pc119 base119 out119 dim119 mem119 hr0 hr1 hr15 hr29 hr31
  obtain ⟨t121, run121, pc121, base121, out121, dim121, mem121, hr15, hr28, hr29⟩ :=
    trace5_block121 hp0 hkp hp_basis basis S t120 regions access pc120 base120 out120 dim120 mem120 hr0 hr1 hr15 hr29
  obtain ⟨t122, run122, pc122, base122, out122, dim122, mem122, hr28, hr29⟩ :=
    trace5_block122 hp0 hkp hp_basis basis S t121 regions access pc121 base121 out121 dim121 mem121 hr15 hr28 hr29
  refine ⟨t122, ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((run0.thenDo run1).thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6).thenDo run7).thenDo run8).thenDo run9).thenDo run10).thenDo run11).thenDo run12).thenDo run13).thenDo run14).thenDo run15).thenDo run16).thenDo run17).thenDo run18).thenDo run19).thenDo run20).thenDo run21).thenDo run22).thenDo run23).thenDo run24).thenDo run25).thenDo run26).thenDo run27).thenDo run28).thenDo run29).thenDo run30).thenDo run31).thenDo run32).thenDo run33).thenDo run34).thenDo run35).thenDo run36).thenDo run37).thenDo run38).thenDo run39).thenDo run40).thenDo run41).thenDo run42).thenDo run43).thenDo run44).thenDo run45).thenDo run46).thenDo run47).thenDo run48).thenDo run49).thenDo run50).thenDo run51).thenDo run52).thenDo run53).thenDo run54).thenDo run55).thenDo run56).thenDo run57).thenDo run58).thenDo run59).thenDo run60).thenDo run61).thenDo run62).thenDo run63).thenDo run64).thenDo run65).thenDo run66).thenDo run67).thenDo run68).thenDo run69).thenDo run70).thenDo run71).thenDo run72).thenDo run73).thenDo run74).thenDo run75).thenDo run76).thenDo run77).thenDo run78).thenDo run79).thenDo run80).thenDo run81).thenDo run82).thenDo run83).thenDo run84).thenDo run85).thenDo run86).thenDo run87).thenDo run88).thenDo run89).thenDo run90).thenDo run91).thenDo run92).thenDo run93).thenDo run94).thenDo run95).thenDo run96).thenDo run97).thenDo run98).thenDo run99).thenDo run100).thenDo run101).thenDo run102).thenDo run103).thenDo run104).thenDo run105).thenDo run106).thenDo run107).thenDo run108).thenDo run109).thenDo run110).thenDo run111).thenDo run112).thenDo run113).thenDo run114).thenDo run115).thenDo run116).thenDo run117).thenDo run118).thenDo run119).thenDo run120).thenDo run121).thenDo run122), pc122, base122, out122, dim122, mem122, ?_⟩
  rw [hr28, hr29]
  have pack_zero (lo hi : BitVec 64) : pack (lo + 0) hi = pack lo hi := by
    simp
  rw [pack_zero, pack_accum_rhs]
  iterate 9 rw [pack_zero, pack_accum_rhs]
  simp only [← BitVec.ofInt_mul, ← BitVec.ofInt_add, ← ofInt_sub128, ← ofInt_sub64]
  simp only [basis_signExtend hp_basis basis input,
    signExtend_minor2 hp_basis basis input, signExtend_minor3 hp_basis basis input,
    signExtend_neg_minor2 hp_basis basis input, signExtend_neg_minor3 hp_basis basis input]
  simp only [← BitVec.ofInt_mul, ← BitVec.ofInt_add, ← BitVec.ofInt_neg,
    ← ofInt_sub128, ← ofInt_sub64]
  simp [pack]
  rw [det5 basis]
  iterate 9 rw [← BitVec.ofInt_add]
  apply congrArg (BitVec.ofInt 128)
  ring

end HermiteSVP.RiscvChallenge
