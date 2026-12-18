import Submission.Machine
import Submission.Wide

namespace HermiteSVP.Cramer

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private def pair (B : Basis 4) (a b : Fin 4) : ℤ :=
  B 2 a * B 3 b - B 2 b * B 3 a

private def minor3 (B : Basis 4) (a b c : Fin 4) : ℤ :=
  B 1 a * pair B b c - B 1 b * pair B a c + B 1 c * pair B a b

private def negMinor3 (B : Basis 4) (a b c : Fin 4) : ℤ :=
  B 1 b * pair B a c - B 1 a * pair B b c - B 1 c * pair B a b

private theorem flipSign (B : Basis 4) (a b c : Fin 4) :
    (-1) * minor3 B a b c = negMinor3 B a b c := by
  unfold minor3 negMinor3
  ring

private theorem sign0 (B : Basis 4) :
    cofactor B 0 = minor3 B 1 2 3 := by
  rw [cofactor, expansion]
  change 1 * minor3 B 1 2 3 = _
  rw [one_mul]

private theorem sign1 (B : Basis 4) :
    cofactor B 1 = negMinor3 B 0 2 3 := by
  rw [cofactor, expansion]
  change (-1) * minor3 B 0 2 3 = _
  exact flipSign B 0 2 3

private theorem sign2 (B : Basis 4) :
    cofactor B 2 = minor3 B 0 1 3 := by
  rw [cofactor, expansion]
  change 1 * minor3 B 0 1 3 = _
  rw [one_mul]

private theorem sign3 (B : Basis 4) :
    cofactor B 3 = negMinor3 B 0 1 2 := by
  rw [cofactor, expansion]
  change (-1) * minor3 B 0 1 2 = _
  exact flipSign B 0 1 2

/-- Once dimension five has branched away, x31 selects dimension four.
The six bottom-row minors occupy x1–x5 and x12. The four signed cofactors
occupy x27–x30. Only live registers cross this block boundary. -/
private theorem cofactors (B : Basis 4) :
    ∃ s : State, GuardedRuns (regions 4) program (start B) s 60 84 ∧
      s.pc = 0x117c ∧ s.getMem = (start B).getMem ∧ s.getReg .x11 = 2097288#64 ∧
      s.getReg .x6 = low (B 0 0) ∧ s.getReg .x7 = low (B 0 1) ∧
      s.getReg .x8 = low (B 0 2) ∧ s.getReg .x9 = low (B 0 3) ∧
      s.getReg .x14 = low (B 1 0) ∧ s.getReg .x18 = low (B 2 0) ∧
      s.getReg .x16 = low (B 3 0) ∧
      s.getReg .x27 = low (cofactor B 0) ∧ s.getReg .x28 = low (cofactor B 1) ∧
      s.getReg .x29 = low (cofactor B 2) ∧ s.getReg .x30 = low (cofactor B 3) := by
  let init := start B
  let pre := init.setPC 0x1004
  have dispatch : GuardedRuns (regions 4) program init pre 1 1 :=
    step 0 (.BEQ .x16 .x0 504) (by decide) rfl rfl rfl rfl rfl
  let s0 := (pre.setReg .x31 (4#64)).setPC 0x1008
  have select4 : GuardedRuns (regions 4) program pre s0 1 1 :=
    step 1 (.ADDI .x31 .x0 4) (by decide) rfl rfl rfl rfl rfl
  let s1 := (s0.setReg .x6 (low (B 0 0))).setPC 0x100c
  have r0 : GuardedRuns (regions 4) program s0 s1 1 1 :=
    step 2 (.LD .x6 .x10 8) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097160#64) rfl (by decide) rfl (loaded B (by decide) 0 0)) rfl
  let s2 := s1.setPC 0x1010
  have r1 : GuardedRuns (regions 4) program s1 s2 1 1 :=
    step 3 (.BEQ .x12 .x13 128) (by decide) rfl rfl rfl rfl rfl
  let s3 := (s2.setReg .x7 (low (B 0 1))).setPC 0x1014
  have r2 : GuardedRuns (regions 4) program s2 s3 1 1 :=
    step 4 (.LD .x7 .x10 16) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097168#64) rfl (by decide) rfl (loaded B (by decide) 0 1)) rfl
  let s4 := (s3.setReg .x8 (low (B 0 2))).setPC 0x1018
  have r3 : GuardedRuns (regions 4) program s3 s4 1 1 :=
    step 5 (.LD .x8 .x10 24) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097176#64) rfl (by decide) rfl (loaded B (by decide) 0 2)) rfl
  let s5 := (s4.setReg .x9 (low (B 0 3))).setPC 0x101c
  have r4 : GuardedRuns (regions 4) program s4 s5 1 1 :=
    step 6 (.LD .x9 .x10 32) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097184#64) rfl (by decide) rfl (loaded B (by decide) 0 3)) rfl
  let s6 := (s5.setReg .x5 (2#64)).setPC 0x1020
  have r5 : GuardedRuns (regions 4) program s5 s6 1 1 :=
    step 7 (.ADDI .x5 .x0 2) (by decide) rfl rfl rfl rfl rfl
  let s7 := s6.setPC 0x1024
  have r6 : GuardedRuns (regions 4) program s6 s7 1 1 :=
    step 8 (.BEQ .x12 .x5 132) (by decide) rfl rfl rfl rfl rfl
  let s8 := (s7.setReg .x14 (low (B 1 0))).setPC 0x1028
  have r7 : GuardedRuns (regions 4) program s7 s8 1 1 :=
    step 9 (.LD .x14 .x10 40) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097192#64) rfl (by decide) rfl (loaded B (by decide) 1 0)) rfl
  let s9 := (s8.setReg .x15 (low (B 1 1))).setPC 0x102c
  have r8 : GuardedRuns (regions 4) program s8 s9 1 1 :=
    step 10 (.LD .x15 .x10 48) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097200#64) rfl (by decide) rfl (loaded B (by decide) 1 1)) rfl
  let s10 := (s9.setReg .x23 (low (B 1 2))).setPC 0x1030
  have r9 : GuardedRuns (regions 4) program s9 s10 1 1 :=
    step 11 (.LD .x23 .x10 56) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097208#64) rfl (by decide) rfl (loaded B (by decide) 1 2)) rfl
  let s11 := (s10.setReg .x17 (low (B 1 3))).setPC 0x1034
  have r10 : GuardedRuns (regions 4) program s10 s11 1 1 :=
    step 12 (.LD .x17 .x10 64) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097216#64) rfl (by decide) rfl (loaded B (by decide) 1 3)) rfl
  let s12 := (s11.setReg .x18 (low (B 2 0))).setPC 0x1038
  have r11 : GuardedRuns (regions 4) program s11 s12 1 1 :=
    step 13 (.LD .x18 .x10 72) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097224#64) rfl (by decide) rfl (loaded B (by decide) 2 0)) rfl
  let s48 := s12.setPC 0x10c8
  have r12 : GuardedRuns (regions 4) program s12 s48 1 1 :=
    step 14 (.BEQ .x12 .x31 144) (by decide) rfl rfl rfl rfl rfl
  let s49 := (s48.setReg .x19 (low (B 2 1))).setPC 0x10cc
  have r48 : GuardedRuns (regions 4) program s48 s49 1 1 :=
    step 50 (.LD .x19 .x10 80) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097232#64) rfl (by decide) rfl (loaded B (by decide) 2 1)) rfl
  let s50 := (s49.setReg .x20 (low (B 2 2))).setPC 0x10d0
  have r49 : GuardedRuns (regions 4) program s49 s50 1 1 :=
    step 51 (.LD .x20 .x10 88) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097240#64) rfl (by decide) rfl (loaded B (by decide) 2 2)) rfl
  let s51 := (s50.setReg .x21 (low (B 2 3))).setPC 0x10d4
  have r50 : GuardedRuns (regions 4) program s50 s51 1 1 :=
    step 52 (.LD .x21 .x10 96) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097248#64) rfl (by decide) rfl (loaded B (by decide) 2 3)) rfl
  let s52 := (s51.setReg .x16 (low (B 3 0))).setPC 0x10d8
  have r51 : GuardedRuns (regions 4) program s51 s52 1 1 :=
    step 53 (.LD .x16 .x10 104) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097256#64) rfl (by decide) rfl (loaded B (by decide) 3 0)) rfl
  let s53 := (s52.setReg .x24 (low (B 3 1))).setPC 0x10dc
  have r52 : GuardedRuns (regions 4) program s52 s53 1 1 :=
    step 54 (.LD .x24 .x10 112) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097264#64) rfl (by decide) rfl (loaded B (by decide) 3 1)) rfl
  let s54 := (s53.setReg .x25 (low (B 3 2))).setPC 0x10e0
  have r53 : GuardedRuns (regions 4) program s53 s54 1 1 :=
    step 55 (.LD .x25 .x10 120) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097272#64) rfl (by decide) rfl (loaded B (by decide) 3 2)) rfl
  let s55 := (s54.setReg .x26 (low (B 3 3))).setPC 0x10e4
  have r54 : GuardedRuns (regions 4) program s54 s55 1 1 :=
    step 56 (.LD .x26 .x10 128) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097280#64) rfl (by decide) rfl (loaded B (by decide) 3 3)) rfl

  -- Compute each two-column minor once.
  let v56 := B 2 0 * B 3 1
  let s56 := (s55.setReg .x1 (low v56)).setPC 0x10e8
  have r55 : GuardedRuns (regions 4) program s55 s56 1 2 :=
    step 57 (.MUL .x1 .x18 .x24) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v57 := B 2 1 * B 3 0
  let s57 := (s56.setReg .x13 (low v57)).setPC 0x10ec
  have r56 : GuardedRuns (regions 4) program s56 s57 1 2 :=
    step 58 (.MUL .x13 .x19 .x16) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v58 := v56 - v57
  let s58 := (s57.setReg .x1 (low v58)).setPC 0x10f0
  have r57 : GuardedRuns (regions 4) program s57 s58 1 1 :=
    step 59 (.SUB .x1 .x1 .x13) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let v59 := B 2 0 * B 3 2
  let s59 := (s58.setReg .x2 (low v59)).setPC 0x10f4
  have r58 : GuardedRuns (regions 4) program s58 s59 1 2 :=
    step 60 (.MUL .x2 .x18 .x25) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v60 := B 2 2 * B 3 0
  let s60 := (s59.setReg .x13 (low v60)).setPC 0x10f8
  have r59 : GuardedRuns (regions 4) program s59 s60 1 2 :=
    step 61 (.MUL .x13 .x20 .x16) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v61 := v59 - v60
  let s61 := (s60.setReg .x2 (low v61)).setPC 0x10fc
  have r60 : GuardedRuns (regions 4) program s60 s61 1 1 :=
    step 62 (.SUB .x2 .x2 .x13) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let v62 := B 2 0 * B 3 3
  let s62 := (s61.setReg .x3 (low v62)).setPC 0x1100
  have r61 : GuardedRuns (regions 4) program s61 s62 1 2 :=
    step 63 (.MUL .x3 .x18 .x26) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v63 := B 2 3 * B 3 0
  let s63 := (s62.setReg .x13 (low v63)).setPC 0x1104
  have r62 : GuardedRuns (regions 4) program s62 s63 1 2 :=
    step 64 (.MUL .x13 .x21 .x16) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v64 := v62 - v63
  let s64 := (s63.setReg .x3 (low v64)).setPC 0x1108
  have r63 : GuardedRuns (regions 4) program s63 s64 1 1 :=
    step 65 (.SUB .x3 .x3 .x13) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let v65 := B 2 1 * B 3 2
  let s65 := (s64.setReg .x4 (low v65)).setPC 0x110c
  have r64 : GuardedRuns (regions 4) program s64 s65 1 2 :=
    step 66 (.MUL .x4 .x19 .x25) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v66 := B 2 2 * B 3 1
  let s66 := (s65.setReg .x13 (low v66)).setPC 0x1110
  have r65 : GuardedRuns (regions 4) program s65 s66 1 2 :=
    step 67 (.MUL .x13 .x20 .x24) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v67 := v65 - v66
  let s67 := (s66.setReg .x4 (low v67)).setPC 0x1114
  have r66 : GuardedRuns (regions 4) program s66 s67 1 1 :=
    step 68 (.SUB .x4 .x4 .x13) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let v68 := B 2 1 * B 3 3
  let s68 := (s67.setReg .x5 (low v68)).setPC 0x1118
  have r67 : GuardedRuns (regions 4) program s67 s68 1 2 :=
    step 69 (.MUL .x5 .x19 .x26) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v69 := B 2 3 * B 3 1
  let s69 := (s68.setReg .x13 (low v69)).setPC 0x111c
  have r68 : GuardedRuns (regions 4) program s68 s69 1 2 :=
    step 70 (.MUL .x13 .x21 .x24) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v70 := v68 - v69
  let s70 := (s69.setReg .x5 (low v70)).setPC 0x1120
  have r69 : GuardedRuns (regions 4) program s69 s70 1 1 :=
    step 71 (.SUB .x5 .x5 .x13) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let v71 := B 2 2 * B 3 3
  let s71 := (s70.setReg .x12 (low v71)).setPC 0x1124
  have r70 : GuardedRuns (regions 4) program s70 s71 1 2 :=
    step 72 (.MUL .x12 .x20 .x26) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v72 := B 2 3 * B 3 2
  let s72 := (s71.setReg .x13 (low v72)).setPC 0x1128
  have r71 : GuardedRuns (regions 4) program s71 s72 1 2 :=
    step 73 (.MUL .x13 .x21 .x25) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v73 := v71 - v72
  let s73 := (s72.setReg .x12 (low v73)).setPC 0x112c
  have r72 : GuardedRuns (regions 4) program s72 s73 1 1 :=
    step 74 (.SUB .x12 .x12 .x13) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl

  -- Fold the two negative signs into the subtraction order.
  let v74 := B 1 1 * v73
  let s74 := (s73.setReg .x27 (low v74)).setPC 0x1130
  have r73 : GuardedRuns (regions 4) program s73 s74 1 2 :=
    step 75 (.MUL .x27 .x15 .x12) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v75 := B 1 2 * v70
  let s75 := (s74.setReg .x13 (low v75)).setPC 0x1134
  have r74 : GuardedRuns (regions 4) program s74 s75 1 2 :=
    step 76 (.MUL .x13 .x23 .x5) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v76 := v74 - v75
  let s76 := (s75.setReg .x27 (low v76)).setPC 0x1138
  have r75 : GuardedRuns (regions 4) program s75 s76 1 1 :=
    step 77 (.SUB .x27 .x27 .x13) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let v77 := B 1 3 * v67
  let s77 := (s76.setReg .x13 (low v77)).setPC 0x113c
  have r76 : GuardedRuns (regions 4) program s76 s77 1 2 :=
    step 78 (.MUL .x13 .x17 .x4) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v78 := v76 + v77
  let s78 := (s77.setReg .x27 (low v78)).setPC 0x1140
  have r77 : GuardedRuns (regions 4) program s77 s78 1 1 :=
    step 79 (.ADD .x27 .x27 .x13) (by decide) rfl rfl rfl
      (addStep rfl rfl) rfl
  let v79 := B 1 0 * v73
  let s79 := (s78.setReg .x28 (low v79)).setPC 0x1144
  have r78 : GuardedRuns (regions 4) program s78 s79 1 2 :=
    step 80 (.MUL .x28 .x14 .x12) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v80 := B 1 2 * v64
  let s80 := (s79.setReg .x13 (low v80)).setPC 0x1148
  have r79 : GuardedRuns (regions 4) program s79 s80 1 2 :=
    step 81 (.MUL .x13 .x23 .x3) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v81 := v80 - v79
  let s81 := (s80.setReg .x28 (low v81)).setPC 0x114c
  have r80 : GuardedRuns (regions 4) program s80 s81 1 1 :=
    step 82 (.SUB .x28 .x13 .x28) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let v82 := B 1 3 * v61
  let s82 := (s81.setReg .x13 (low v82)).setPC 0x1150
  have r81 : GuardedRuns (regions 4) program s81 s82 1 2 :=
    step 83 (.MUL .x13 .x17 .x2) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v83 := v81 - v82
  let s83 := (s82.setReg .x28 (low v83)).setPC 0x1154
  have r82 : GuardedRuns (regions 4) program s82 s83 1 1 :=
    step 84 (.SUB .x28 .x28 .x13) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let v84 := B 1 0 * v70
  let s84 := (s83.setReg .x29 (low v84)).setPC 0x1158
  have r83 : GuardedRuns (regions 4) program s83 s84 1 2 :=
    step 85 (.MUL .x29 .x14 .x5) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v85 := B 1 1 * v64
  let s85 := (s84.setReg .x13 (low v85)).setPC 0x115c
  have r84 : GuardedRuns (regions 4) program s84 s85 1 2 :=
    step 86 (.MUL .x13 .x15 .x3) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v86 := v84 - v85
  let s86 := (s85.setReg .x29 (low v86)).setPC 0x1160
  have r85 : GuardedRuns (regions 4) program s85 s86 1 1 :=
    step 87 (.SUB .x29 .x29 .x13) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let v87 := B 1 3 * v58
  let s87 := (s86.setReg .x13 (low v87)).setPC 0x1164
  have r86 : GuardedRuns (regions 4) program s86 s87 1 2 :=
    step 88 (.MUL .x13 .x17 .x1) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v88 := v86 + v87
  let s88 := (s87.setReg .x29 (low v88)).setPC 0x1168
  have r87 : GuardedRuns (regions 4) program s87 s88 1 1 :=
    step 89 (.ADD .x29 .x29 .x13) (by decide) rfl rfl rfl
      (addStep rfl rfl) rfl
  let v89 := B 1 0 * v67
  let s89 := (s88.setReg .x30 (low v89)).setPC 0x116c
  have r88 : GuardedRuns (regions 4) program s88 s89 1 2 :=
    step 90 (.MUL .x30 .x14 .x4) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v90 := B 1 1 * v61
  let s90 := (s89.setReg .x13 (low v90)).setPC 0x1170
  have r89 : GuardedRuns (regions 4) program s89 s90 1 2 :=
    step 91 (.MUL .x13 .x15 .x2) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v91 := v90 - v89
  let s91 := (s90.setReg .x30 (low v91)).setPC 0x1174
  have r90 : GuardedRuns (regions 4) program s90 s91 1 1 :=
    step 92 (.SUB .x30 .x13 .x30) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let v92 := B 1 2 * v58
  let s92 := (s91.setReg .x13 (low v92)).setPC 0x1178
  have r91 : GuardedRuns (regions 4) program s91 s92 1 2 :=
    step 93 (.MUL .x13 .x23 .x1) (by decide) rfl rfl rfl
      (mulStep rfl rfl) rfl
  let v93 := v91 - v92
  let s93 := (s92.setReg .x30 (low v93)).setPC 0x117c
  have r92 : GuardedRuns (regions 4) program s92 s93 1 1 :=
    step 94 (.SUB .x30 .x30 .x13) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  have block := dispatch.thenDo select4 |>.thenDo r0 |>.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5
      |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo r11
      |>.thenDo r12 |>.thenDo r48 |>.thenDo r49 |>.thenDo r50 |>.thenDo r51 |>.thenDo r52
      |>.thenDo r53 |>.thenDo r54 |>.thenDo r55 |>.thenDo r56 |>.thenDo r57 |>.thenDo r58
      |>.thenDo r59 |>.thenDo r60 |>.thenDo r61 |>.thenDo r62 |>.thenDo r63 |>.thenDo r64
      |>.thenDo r65 |>.thenDo r66 |>.thenDo r67 |>.thenDo r68 |>.thenDo r69 |>.thenDo r70
      |>.thenDo r71 |>.thenDo r72 |>.thenDo r73 |>.thenDo r74 |>.thenDo r75 |>.thenDo r76
      |>.thenDo r77 |>.thenDo r78 |>.thenDo r79 |>.thenDo r80 |>.thenDo r81 |>.thenDo r82
      |>.thenDo r83 |>.thenDo r84 |>.thenDo r85 |>.thenDo r86 |>.thenDo r87 |>.thenDo r88
      |>.thenDo r89 |>.thenDo r90 |>.thenDo r91 |>.thenDo r92
  refine ⟨s93, block, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [sign0]
    rfl
  · rw [sign1]
    rfl
  · rw [sign2]
    rfl
  · rw [sign3]
    rfl

private theorem mulHighStep {s : State} {r p q : Reg} {B : Basis 4}
    (h : EntriesFit 18 B) (j : Fin 4)
    (left : s.getReg p = low (B 0 j)) (right : s.getReg q = low (cofactor B j)) :
    ordinaryStep s (.base (.MULH r p q)) =
      some ((s.setReg r (high (B 0 j * cofactor B j))).setPC (s.pc + 4)) := by
  change some ((s.setReg r (rv64_mulh (s.getReg p) (s.getReg q))).setPC (s.pc + 4)) = _
  have cof := boundCofactor h j
  rw [abs_le] at cof
  rw [left, right, mulHigh (decodeEntry h 0 j) (by
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega)]

private theorem sumStep {s : State} {r p q : Reg} {v : Word}
    (value : s.getReg p + s.getReg q = v) :
    ordinaryStep s (.base (.ADD r p q)) =
      some ((s.setReg r v).setPC (s.pc + 4)) := by
  rw [← value]
  rfl

private theorem storeAllowed {s : State} {r : Reg} {off : BitVec 12}
    (base : s.getReg .x11 = 2097288#64)
    (ok : (regions 4).permits program (2097288#64 + signExtend12 off).toNat 8 true = true) :
    instructionMemoryAllowed (some (regions 4)) program s (.base (.SD .x11 r off)) = true := by
  change (regions 4).permits program (s.getReg .x11 + signExtend12 off).toNat 8 true = true
  rw [base, ok]

private theorem storeStep {s : State} {r : Reg} {off : BitVec 12} {a v : Word}
    (base : s.getReg .x11 = 2097288#64)
    (addr : 2097288#64 + signExtend12 off = a)
    (valid : accessValid a 8 = true) (value : s.getReg r = v) :
    ordinaryStep s (.base (.SD .x11 r off)) = some ((s.setMem a v).setPC (s.pc + 4)) :=
  writeStep (by rw [base, addr]) valid value

/-- Accumulate the signed products in (x21,x20). Each SLTU compares
the new low half with one addend. The final bias leaves x20 intact. -/
theorem run4 (B : Basis 4) (h : EntriesFit 18 B) :
    (Small B.det 524288 → Solved B (fun i => if i = 0 then B.det else 0)) ∧
    (¬ Small B.det 524288 → Solved B (fun i => B i 0)) := by
  obtain ⟨s93, first, pc, mem, base, a0, a1, a2, a3, b, c, d, c0, c1, c2, c3⟩ := cofactors B

  let t0 := B 0 0 * cofactor B 0
  let s94 := (s93.setReg .x21 (high t0)).setPC 0x1180
  have r93 : GuardedRuns (regions 4) program s93 s94 1 2 :=
    step 95 (.MULH .x21 .x6 .x27) (by decide) pc rfl rfl
      (by
        have firstHigh := mulHighStep (r := .x21) h 0 a0 c0
        rw [pc] at firstHigh
        exact firstHigh) rfl
  let s95 := (s94.setReg .x20 (low t0)).setPC 0x1184
  have r94 : GuardedRuns (regions 4) program s94 s95 1 2 :=
    step 96 (.MUL .x20 .x6 .x27) (by decide) rfl rfl rfl
      (mulStep a0 c0) rfl

  let t1 := B 0 1 * cofactor B 1
  let s96 := (s95.setReg .x2 (high t1)).setPC 0x1188
  have r95 : GuardedRuns (regions 4) program s95 s96 1 2 :=
    step 97 (.MULH .x2 .x7 .x28) (by decide) rfl rfl rfl
      (mulHighStep h 1 a1 c1) rfl
  let s97 := (s96.setReg .x1 (low t1)).setPC 0x118c
  have r96 : GuardedRuns (regions 4) program s96 s97 1 2 :=
    step 98 (.MUL .x1 .x7 .x28) (by decide) rfl rfl rfl
      (mulStep a1 c1) rfl
  let u1 := t0 + t1
  let s98 := (s97.setReg .x20 (low u1)).setPC 0x1190
  have r97 : GuardedRuns (regions 4) program s97 s98 1 1 :=
    step 99 (.ADD .x20 .x20 .x1) (by decide) rfl rfl rfl
      (addStep rfl rfl) rfl
  let s99 := (s98.setReg .x3 (carry (low u1) (low t1))).setPC 0x1194
  have r98 : GuardedRuns (regions 4) program s98 s99 1 1 :=
    step 100 (.SLTU .x3 .x20 .x1) (by decide) rfl rfl rfl rfl rfl
  let s100 := (s99.setReg .x21 (high t0 + high t1)).setPC 0x1198
  have r99 : GuardedRuns (regions 4) program s99 s100 1 1 :=
    step 101 (.ADD .x21 .x21 .x2) (by decide) rfl rfl rfl rfl rfl
  let s101 := (s100.setReg .x21 (high u1)).setPC 0x119c
  have r100 : GuardedRuns (regions 4) program s100 s101 1 1 :=
    step 102 (.ADD .x21 .x21 .x3) (by decide) rfl rfl rfl
      (sumStep (addHigh t0 t1)) rfl

  let t2 := B 0 2 * cofactor B 2
  let s102 := (s101.setReg .x2 (high t2)).setPC 0x11a0
  have r101 : GuardedRuns (regions 4) program s101 s102 1 2 :=
    step 103 (.MULH .x2 .x8 .x29) (by decide) rfl rfl rfl
      (mulHighStep h 2 a2 c2) rfl
  let s103 := (s102.setReg .x1 (low t2)).setPC 0x11a4
  have r102 : GuardedRuns (regions 4) program s102 s103 1 2 :=
    step 104 (.MUL .x1 .x8 .x29) (by decide) rfl rfl rfl
      (mulStep a2 c2) rfl
  let u2 := u1 + t2
  let s104 := (s103.setReg .x20 (low u2)).setPC 0x11a8
  have r103 : GuardedRuns (regions 4) program s103 s104 1 1 :=
    step 105 (.ADD .x20 .x20 .x1) (by decide) rfl rfl rfl
      (addStep rfl rfl) rfl
  let s105 := (s104.setReg .x3 (carry (low u2) (low t2))).setPC 0x11ac
  have r104 : GuardedRuns (regions 4) program s104 s105 1 1 :=
    step 106 (.SLTU .x3 .x20 .x1) (by decide) rfl rfl rfl rfl rfl
  let s106 := (s105.setReg .x21 (high u1 + high t2)).setPC 0x11b0
  have r105 : GuardedRuns (regions 4) program s105 s106 1 1 :=
    step 107 (.ADD .x21 .x21 .x2) (by decide) rfl rfl rfl rfl rfl
  let s107 := (s106.setReg .x21 (high u2)).setPC 0x11b4
  have r106 : GuardedRuns (regions 4) program s106 s107 1 1 :=
    step 108 (.ADD .x21 .x21 .x3) (by decide) rfl rfl rfl
      (sumStep (addHigh u1 t2)) rfl

  let t3 := B 0 3 * cofactor B 3
  let s108 := (s107.setReg .x2 (high t3)).setPC 0x11b8
  have r107 : GuardedRuns (regions 4) program s107 s108 1 2 :=
    step 109 (.MULH .x2 .x9 .x30) (by decide) rfl rfl rfl
      (mulHighStep h 3 a3 c3) rfl
  let s109 := (s108.setReg .x1 (low t3)).setPC 0x11bc
  have r108 : GuardedRuns (regions 4) program s108 s109 1 2 :=
    step 110 (.MUL .x1 .x9 .x30) (by decide) rfl rfl rfl
      (mulStep a3 c3) rfl
  let u3 := u2 + t3
  let s110 := (s109.setReg .x20 (low u3)).setPC 0x11c0
  have r109 : GuardedRuns (regions 4) program s109 s110 1 1 :=
    step 111 (.ADD .x20 .x20 .x1) (by decide) rfl rfl rfl
      (addStep rfl rfl) rfl
  let s111 := (s110.setReg .x3 (carry (low u3) (low t3))).setPC 0x11c4
  have r110 : GuardedRuns (regions 4) program s110 s111 1 1 :=
    step 112 (.SLTU .x3 .x20 .x1) (by decide) rfl rfl rfl rfl rfl
  let s112 := (s111.setReg .x21 (high u2 + high t3)).setPC 0x11c8
  have r111 : GuardedRuns (regions 4) program s111 s112 1 1 :=
    step 113 (.ADD .x21 .x21 .x2) (by decide) rfl rfl rfl rfl rfl
  let s113 := (s112.setReg .x21 (high u3)).setPC 0x11cc
  have r112 : GuardedRuns (regions 4) program s112 s113 1 1 :=
    step 114 (.ADD .x21 .x21 .x3) (by decide) rfl rfl rfl
      (sumStep (addHigh u2 t3)) rfl

  -- Bias before checking both words for bits above bit 19.
  let s114 := (s113.setReg .x22 (low 524288)).setPC 0x11d0
  have r113 : GuardedRuns (regions 4) program s113 s114 1 1 :=
    step 115 (.LUI .x22 128) (by decide) rfl rfl rfl rfl rfl
  let s115 := (s114.setReg .x22 (low (u3 + 524288))).setPC 0x11d4
  have r114 : GuardedRuns (regions 4) program s114 s115 1 1 :=
    step 116 (.ADD .x22 .x20 .x22) (by decide) rfl rfl rfl
      (addStep rfl rfl) rfl
  let s116 := (s115.setReg .x3 (carry (low (u3 + 524288)) (low u3))).setPC 0x11d8
  have r115 : GuardedRuns (regions 4) program s115 s116 1 1 :=
    step 117 (.SLTU .x3 .x22 .x20) (by decide) rfl rfl rfl rfl rfl
  let s117 := (s116.setReg .x21 (high (u3 + 524288))).setPC 0x11dc
  have r116 : GuardedRuns (regions 4) program s116 s117 1 1 :=
    step 118 (.ADD .x21 .x21 .x3) (by decide) rfl rfl rfl
      (sumStep (biasHigh u3)) rfl
  let s118 := (s117.setReg .x22 (low (u3 + 524288) >>> 20)).setPC 0x11e0
  have r117 : GuardedRuns (regions 4) program s117 s118 1 1 :=
    step 119 (.SRLI .x22 .x22 20) (by decide) rfl rfl rfl rfl rfl
  let s119 := (s118.setReg .x22 ((low (u3 + 524288) >>> 20) ||| high (u3 + 524288))).setPC 0x11e4
  have r118 : GuardedRuns (regions 4) program s118 s119 1 1 :=
    step 120 (.OR .x22 .x22 .x21) (by decide) rfl rfl rfl rfl rfl
  have block := first |>.thenDo r93 |>.thenDo r94 |>.thenDo r95 |>.thenDo r96 |>.thenDo r97
      |>.thenDo r98 |>.thenDo r99 |>.thenDo r100 |>.thenDo r101 |>.thenDo r102 |>.thenDo r103
      |>.thenDo r104 |>.thenDo r105 |>.thenDo r106 |>.thenDo r107 |>.thenDo r108 |>.thenDo r109
      |>.thenDo r110 |>.thenDo r111 |>.thenDo r112 |>.thenDo r113 |>.thenDo r114 |>.thenDo r115
      |>.thenDo r116 |>.thenDo r117 |>.thenDo r118
  have det : u3 = B.det := (expansion4 B).symm
  have test : s119.getReg .x22 = 0#64 ↔ Small B.det 524288 := by
    change ((low (u3 + 524288) >>> 20) ||| high (u3 + 524288) = 0#64) ↔ _
    rw [det, test4 (bound4 h)]
  constructor
  · intro branch
    have encoded : s119.getReg .x20 = low B.det := congrArg low det
    let s37 := s119.setPC 0x109c
    have r119 : GuardedRuns (regions 4) program s119 s37 1 1 :=
      step 121 (.BEQ .x22 .x0 (-328)) (by decide) rfl rfl rfl
        (taken (test.mpr branch) (by change 0x11e4#64 + signExtend13 (-328) = 0x109c#64; decide +kernel)) rfl
    let s38 := (s37.setMem 2097288#64 (low B.det)).setPC 0x10a0
    have r37 : GuardedRuns (regions 4) program s37 s38 1 1 :=
      step 39 (.SD .x11 .x20 0) (by decide) rfl rfl (storeAllowed base rfl)
        (storeStep base rfl (by decide) encoded) rfl
    let s34 := s38.setPC 0x1090
    have r38 : GuardedRuns (regions 4) program s38 s34 1 1 :=
      step 40 (.BEQ .x0 .x0 (-16)) (by decide) rfl rfl rfl
        (jump (by change 0x10a0#64 + signExtend13 (-16) = 0x1090#64; decide +kernel)) rfl
    let s35 := (s34.setReg .x5 (1#64)).setPC 0x1094
    have r34 : GuardedRuns (regions 4) program s34 s35 1 1 :=
      step 36 (.ADDI .x5 .x0 1) (by decide) rfl rfl rfl rfl rfl
    let s36 := (s35.setReg .x10 (0#64)).setPC 0x1098
    have r35 : GuardedRuns (regions 4) program s35 s36 1 1 :=
      step 37 (.ADDI .x10 .x0 0) (by decide) rfl rfl rfl rfl rfl
    refine finish (block |>.thenDo r119 |>.thenDo r37 |>.thenDo r38 |>.thenDo r34 |>.thenDo r35)
      rfl rfl rfl (by decide) (by decide) ?_
    have out : s36.getMem = (s37.setMem 2097288#64 (low B.det)).getMem := rfl
    have before : s37.getMem = (start B).getMem := mem
    funext i
    fin_cases i
    · change (s36.getMem 2097288#64).toInt = B.det
      rw [out, written]
      unfold Small at branch
      apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
    · change (s36.getMem 2097296#64).toInt = 0
      rw [out, untouched _ _ (by decide), before, vacant B _ (by decide) (by decide)]
      rfl
    · change (s36.getMem 2097304#64).toInt = 0
      rw [out, untouched _ _ (by decide), before, vacant B _ (by decide) (by decide)]
      rfl
    · change (s36.getMem 2097312#64).toInt = 0
      rw [out, untouched _ _ (by decide), before, vacant B _ (by decide) (by decide)]
      rfl
  · intro branch
    let s120 := s119.setPC 0x11e8
    have r119 : GuardedRuns (regions 4) program s119 s120 1 1 :=
      step 121 (.BEQ .x22 .x0 (-328)) (by decide) rfl rfl rfl
        (fallthrough (mt test.mp branch) rfl) rfl
    let s121 := (s120.setMem 2097312#64 (low (B 3 0))).setPC 0x11ec
    have r120 : GuardedRuns (regions 4) program s120 s121 1 1 :=
      step 122 (.SD .x11 .x16 24) (by decide) rfl rfl (storeAllowed base rfl)
        (storeStep base rfl (by decide) d) rfl
    let s122 := (s121.setMem 2097304#64 (low (B 2 0))).setPC 0x11f0
    have r121 : GuardedRuns (regions 4) program s121 s122 1 1 :=
      step 123 (.SD .x11 .x18 16) (by decide) rfl rfl (storeAllowed base rfl)
        (storeStep base rfl (by decide) c) rfl
    let s123 := (s122.setMem 2097296#64 (low (B 1 0))).setPC 0x11f4
    have r122 : GuardedRuns (regions 4) program s122 s123 1 1 :=
      step 124 (.SD .x11 .x14 8) (by decide) rfl rfl (storeAllowed base rfl)
        (storeStep base rfl (by decide) b) rfl
    let s33 := s123.setPC 0x108c
    have r123 : GuardedRuns (regions 4) program s123 s33 1 1 :=
      step 125 (.BEQ .x0 .x0 (-360)) (by decide) rfl rfl rfl
        (jump (by change 0x11f4#64 + signExtend13 (-360) = 0x108c#64; decide +kernel)) rfl
    let s34 := (s33.setMem 2097288#64 (low (B 0 0))).setPC 0x1090
    have r33 : GuardedRuns (regions 4) program s33 s34 1 1 :=
      step 35 (.SD .x11 .x6 0) (by decide) rfl rfl (storeAllowed base rfl)
        (storeStep base rfl (by decide) a0) rfl
    let s35 := (s34.setReg .x5 (1#64)).setPC 0x1094
    have r34 : GuardedRuns (regions 4) program s34 s35 1 1 :=
      step 36 (.ADDI .x5 .x0 1) (by decide) rfl rfl rfl rfl rfl
    let s36 := (s35.setReg .x10 (0#64)).setPC 0x1098
    have r35 : GuardedRuns (regions 4) program s35 s36 1 1 :=
      step 37 (.ADDI .x10 .x0 0) (by decide) rfl rfl rfl rfl rfl
    refine finish (block |>.thenDo r119 |>.thenDo r120 |>.thenDo r121 |>.thenDo r122 |>.thenDo r123
        |>.thenDo r33 |>.thenDo r34 |>.thenDo r35)
      rfl rfl rfl (by decide) (by decide) ?_
    have out : s36.getMem =
        ((((s120.setMem 2097312#64 (low (B 3 0))).setMem 2097304#64 (low (B 2 0))).setMem
          2097296#64 (low (B 1 0))).setMem 2097288#64 (low (B 0 0))).getMem := rfl
    funext i
    fin_cases i
    · change (s36.getMem 2097288#64).toInt = B 0 0
      rw [out, written, decodeEntry h]
    · change (s36.getMem 2097296#64).toInt = B 1 0
      rw [out, untouched _ _ (by decide), written, decodeEntry h]
    · change (s36.getMem 2097304#64).toInt = B 2 0
      rw [out, untouched _ _ (by decide), untouched _ _ (by decide), written, decodeEntry h]
    · change (s36.getMem 2097312#64).toInt = B 3 0
      rw [out, untouched _ _ (by decide), untouched _ _ (by decide), untouched _ _ (by decide), written, decodeEntry h]

end HermiteSVP.Cramer
