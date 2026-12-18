import Submission.Machine
import Submission.Determinant

namespace HermiteSVP.Cramer

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

/-- The dimension-five path is selected by the zero scratch length.
The ten pair minors are reused for ten triples before their registers
are recycled for rows one and zero. No memory is written in this block. -/
theorem minors5 (B : Basis 5) :
    ∃ s : State, GuardedRuns (regions 5) program (start B) s 106 156 ∧
      s.pc = 0x139c ∧ s.getMem = (start B).getMem ∧ s.getReg .x11 = 2097360#64 ∧
      s.getReg .x6 = low (B 0 0) ∧
      s.getReg .x12 = low (B 0 1) ∧
      s.getReg .x13 = low (B 0 2) ∧
      s.getReg .x14 = low (B 0 3) ∧
      s.getReg .x15 = low (B 0 4) ∧
      s.getReg .x1 = low (B 1 0) ∧
      s.getReg .x2 = low (B 1 1) ∧
      s.getReg .x3 = low (B 1 2) ∧
      s.getReg .x4 = low (B 1 3) ∧
      s.getReg .x5 = low (B 1 4) ∧
      s.getReg .x18 = low (B 2 0) ∧
      s.getReg .x24 = low (B 3 0) ∧
      s.getReg .x19 = low (B 4 0) ∧
      s.getReg .x7 = low (triple B 0 1 2) ∧
      s.getReg .x8 = low (triple B 0 1 3) ∧
      s.getReg .x9 = low (triple B 0 1 4) ∧
      s.getReg .x17 = low (triple B 0 2 3) ∧
      s.getReg .x20 = low (triple B 0 2 4) ∧
      s.getReg .x21 = low (triple B 0 3 4) ∧
      s.getReg .x22 = low (triple B 1 2 3) ∧
      s.getReg .x23 = low (triple B 1 2 4) ∧
      s.getReg .x29 = low (triple B 1 3 4) ∧
      s.getReg .x30 = low (triple B 2 3 4) := by
  let init := start B
  let s126 := init.setPC 0x11f8
  have first : GuardedRuns (regions 5) program init s126 1 1 :=
    step 0 (.BEQ .x16 .x0 504) (by decide) rfl rfl rfl rfl rfl

  -- Load row 3.
  let s127 := (s126.setReg .x24 (low (B 3 0))).setPC 0x11fc
  have r126 : GuardedRuns (regions 5) program s126 s127 1 1 :=
    step 126 (.LD .x24 .x10 128) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097280#64) rfl (by decide) rfl (loaded B (by decide) 3 0)) rfl
  let s128 := (s127.setReg .x25 (low (B 3 1))).setPC 0x1200
  have r127 : GuardedRuns (regions 5) program s127 s128 1 1 :=
    step 127 (.LD .x25 .x10 136) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097288#64) rfl (by decide) rfl (loaded B (by decide) 3 1)) rfl
  let s129 := (s128.setReg .x26 (low (B 3 2))).setPC 0x1204
  have r128 : GuardedRuns (regions 5) program s128 s129 1 1 :=
    step 128 (.LD .x26 .x10 144) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097296#64) rfl (by decide) rfl (loaded B (by decide) 3 2)) rfl
  let s130 := (s129.setReg .x27 (low (B 3 3))).setPC 0x1208
  have r129 : GuardedRuns (regions 5) program s129 s130 1 1 :=
    step 129 (.LD .x27 .x10 152) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097304#64) rfl (by decide) rfl (loaded B (by decide) 3 3)) rfl
  let s131 := (s130.setReg .x28 (low (B 3 4))).setPC 0x120c
  have r130 : GuardedRuns (regions 5) program s130 s131 1 1 :=
    step 130 (.LD .x28 .x10 160) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097312#64) rfl (by decide) rfl (loaded B (by decide) 3 4)) rfl

  -- Load row 4.
  let s132 := (s131.setReg .x19 (low (B 4 0))).setPC 0x1210
  have r131 : GuardedRuns (regions 5) program s131 s132 1 1 :=
    step 131 (.LD .x19 .x10 168) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097320#64) rfl (by decide) rfl (loaded B (by decide) 4 0)) rfl
  let s133 := (s132.setReg .x20 (low (B 4 1))).setPC 0x1214
  have r132 : GuardedRuns (regions 5) program s132 s133 1 1 :=
    step 132 (.LD .x20 .x10 176) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097328#64) rfl (by decide) rfl (loaded B (by decide) 4 1)) rfl
  let s134 := (s133.setReg .x21 (low (B 4 2))).setPC 0x1218
  have r133 : GuardedRuns (regions 5) program s133 s134 1 1 :=
    step 133 (.LD .x21 .x10 184) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097336#64) rfl (by decide) rfl (loaded B (by decide) 4 2)) rfl
  let s135 := (s134.setReg .x22 (low (B 4 3))).setPC 0x121c
  have r134 : GuardedRuns (regions 5) program s134 s135 1 1 :=
    step 134 (.LD .x22 .x10 192) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097344#64) rfl (by decide) rfl (loaded B (by decide) 4 3)) rfl
  let s136 := (s135.setReg .x23 (low (B 4 4))).setPC 0x1220
  have r135 : GuardedRuns (regions 5) program s135 s136 1 1 :=
    step 135 (.LD .x23 .x10 200) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097352#64) rfl (by decide) rfl (loaded B (by decide) 4 4)) rfl

  -- Bottom two rows.
  let v136 := (B 3 0) * (B 4 1)
  let s137 := (s136.setReg .x1 (low v136)).setPC 0x1224
  have r136 : GuardedRuns (regions 5) program s136 s137 1 2 :=
    step 136 (.MUL .x1 .x24 .x20) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 0)) (y := (B 4 1)) rfl rfl) rfl
  let v137 := (B 3 1) * (B 4 0)
  let s138 := (s137.setReg .x31 (low v137)).setPC 0x1228
  have r137 : GuardedRuns (regions 5) program s137 s138 1 2 :=
    step 137 (.MUL .x31 .x25 .x19) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 1)) (y := (B 4 0)) rfl rfl) rfl
  let s139 := (s138.setReg .x1 (low (pair5 B 0 1))).setPC 0x122c
  have r138 : GuardedRuns (regions 5) program s138 s139 1 1 :=
    step 138 (.SUB .x1 .x1 .x31) (by decide) rfl rfl rfl
      (subStep (x := v136) (y := v137) rfl rfl) rfl
  let v139 := (B 3 0) * (B 4 2)
  let s140 := (s139.setReg .x2 (low v139)).setPC 0x1230
  have r139 : GuardedRuns (regions 5) program s139 s140 1 2 :=
    step 139 (.MUL .x2 .x24 .x21) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 0)) (y := (B 4 2)) rfl rfl) rfl
  let v140 := (B 3 2) * (B 4 0)
  let s141 := (s140.setReg .x31 (low v140)).setPC 0x1234
  have r140 : GuardedRuns (regions 5) program s140 s141 1 2 :=
    step 140 (.MUL .x31 .x26 .x19) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 2)) (y := (B 4 0)) rfl rfl) rfl
  let s142 := (s141.setReg .x2 (low (pair5 B 0 2))).setPC 0x1238
  have r141 : GuardedRuns (regions 5) program s141 s142 1 1 :=
    step 141 (.SUB .x2 .x2 .x31) (by decide) rfl rfl rfl
      (subStep (x := v139) (y := v140) rfl rfl) rfl
  let v142 := (B 3 0) * (B 4 3)
  let s143 := (s142.setReg .x3 (low v142)).setPC 0x123c
  have r142 : GuardedRuns (regions 5) program s142 s143 1 2 :=
    step 142 (.MUL .x3 .x24 .x22) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 0)) (y := (B 4 3)) rfl rfl) rfl
  let v143 := (B 3 3) * (B 4 0)
  let s144 := (s143.setReg .x31 (low v143)).setPC 0x1240
  have r143 : GuardedRuns (regions 5) program s143 s144 1 2 :=
    step 143 (.MUL .x31 .x27 .x19) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 3)) (y := (B 4 0)) rfl rfl) rfl
  let s145 := (s144.setReg .x3 (low (pair5 B 0 3))).setPC 0x1244
  have r144 : GuardedRuns (regions 5) program s144 s145 1 1 :=
    step 144 (.SUB .x3 .x3 .x31) (by decide) rfl rfl rfl
      (subStep (x := v142) (y := v143) rfl rfl) rfl
  let v145 := (B 3 0) * (B 4 4)
  let s146 := (s145.setReg .x4 (low v145)).setPC 0x1248
  have r145 : GuardedRuns (regions 5) program s145 s146 1 2 :=
    step 145 (.MUL .x4 .x24 .x23) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 0)) (y := (B 4 4)) rfl rfl) rfl
  let v146 := (B 3 4) * (B 4 0)
  let s147 := (s146.setReg .x31 (low v146)).setPC 0x124c
  have r146 : GuardedRuns (regions 5) program s146 s147 1 2 :=
    step 146 (.MUL .x31 .x28 .x19) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 4)) (y := (B 4 0)) rfl rfl) rfl
  let s148 := (s147.setReg .x4 (low (pair5 B 0 4))).setPC 0x1250
  have r147 : GuardedRuns (regions 5) program s147 s148 1 1 :=
    step 147 (.SUB .x4 .x4 .x31) (by decide) rfl rfl rfl
      (subStep (x := v145) (y := v146) rfl rfl) rfl
  let v148 := (B 3 1) * (B 4 2)
  let s149 := (s148.setReg .x5 (low v148)).setPC 0x1254
  have r148 : GuardedRuns (regions 5) program s148 s149 1 2 :=
    step 148 (.MUL .x5 .x25 .x21) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 1)) (y := (B 4 2)) rfl rfl) rfl
  let v149 := (B 3 2) * (B 4 1)
  let s150 := (s149.setReg .x31 (low v149)).setPC 0x1258
  have r149 : GuardedRuns (regions 5) program s149 s150 1 2 :=
    step 149 (.MUL .x31 .x26 .x20) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 2)) (y := (B 4 1)) rfl rfl) rfl
  let s151 := (s150.setReg .x5 (low (pair5 B 1 2))).setPC 0x125c
  have r150 : GuardedRuns (regions 5) program s150 s151 1 1 :=
    step 150 (.SUB .x5 .x5 .x31) (by decide) rfl rfl rfl
      (subStep (x := v148) (y := v149) rfl rfl) rfl
  let v151 := (B 3 1) * (B 4 3)
  let s152 := (s151.setReg .x12 (low v151)).setPC 0x1260
  have r151 : GuardedRuns (regions 5) program s151 s152 1 2 :=
    step 151 (.MUL .x12 .x25 .x22) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 1)) (y := (B 4 3)) rfl rfl) rfl
  let v152 := (B 3 3) * (B 4 1)
  let s153 := (s152.setReg .x31 (low v152)).setPC 0x1264
  have r152 : GuardedRuns (regions 5) program s152 s153 1 2 :=
    step 152 (.MUL .x31 .x27 .x20) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 3)) (y := (B 4 1)) rfl rfl) rfl
  let s154 := (s153.setReg .x12 (low (pair5 B 1 3))).setPC 0x1268
  have r153 : GuardedRuns (regions 5) program s153 s154 1 1 :=
    step 153 (.SUB .x12 .x12 .x31) (by decide) rfl rfl rfl
      (subStep (x := v151) (y := v152) rfl rfl) rfl
  let v154 := (B 3 1) * (B 4 4)
  let s155 := (s154.setReg .x13 (low v154)).setPC 0x126c
  have r154 : GuardedRuns (regions 5) program s154 s155 1 2 :=
    step 154 (.MUL .x13 .x25 .x23) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 1)) (y := (B 4 4)) rfl rfl) rfl
  let v155 := (B 3 4) * (B 4 1)
  let s156 := (s155.setReg .x31 (low v155)).setPC 0x1270
  have r155 : GuardedRuns (regions 5) program s155 s156 1 2 :=
    step 155 (.MUL .x31 .x28 .x20) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 4)) (y := (B 4 1)) rfl rfl) rfl
  let s157 := (s156.setReg .x13 (low (pair5 B 1 4))).setPC 0x1274
  have r156 : GuardedRuns (regions 5) program s156 s157 1 1 :=
    step 156 (.SUB .x13 .x13 .x31) (by decide) rfl rfl rfl
      (subStep (x := v154) (y := v155) rfl rfl) rfl
  let v157 := (B 3 2) * (B 4 3)
  let s158 := (s157.setReg .x14 (low v157)).setPC 0x1278
  have r157 : GuardedRuns (regions 5) program s157 s158 1 2 :=
    step 157 (.MUL .x14 .x26 .x22) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 2)) (y := (B 4 3)) rfl rfl) rfl
  let v158 := (B 3 3) * (B 4 2)
  let s159 := (s158.setReg .x31 (low v158)).setPC 0x127c
  have r158 : GuardedRuns (regions 5) program s158 s159 1 2 :=
    step 158 (.MUL .x31 .x27 .x21) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 3)) (y := (B 4 2)) rfl rfl) rfl
  let s160 := (s159.setReg .x14 (low (pair5 B 2 3))).setPC 0x1280
  have r159 : GuardedRuns (regions 5) program s159 s160 1 1 :=
    step 159 (.SUB .x14 .x14 .x31) (by decide) rfl rfl rfl
      (subStep (x := v157) (y := v158) rfl rfl) rfl
  let v160 := (B 3 2) * (B 4 4)
  let s161 := (s160.setReg .x15 (low v160)).setPC 0x1284
  have r160 : GuardedRuns (regions 5) program s160 s161 1 2 :=
    step 160 (.MUL .x15 .x26 .x23) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 2)) (y := (B 4 4)) rfl rfl) rfl
  let v161 := (B 3 4) * (B 4 2)
  let s162 := (s161.setReg .x31 (low v161)).setPC 0x1288
  have r161 : GuardedRuns (regions 5) program s161 s162 1 2 :=
    step 161 (.MUL .x31 .x28 .x21) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 4)) (y := (B 4 2)) rfl rfl) rfl
  let s163 := (s162.setReg .x15 (low (pair5 B 2 4))).setPC 0x128c
  have r162 : GuardedRuns (regions 5) program s162 s163 1 1 :=
    step 162 (.SUB .x15 .x15 .x31) (by decide) rfl rfl rfl
      (subStep (x := v160) (y := v161) rfl rfl) rfl
  let v163 := (B 3 3) * (B 4 4)
  let s164 := (s163.setReg .x16 (low v163)).setPC 0x1290
  have r163 : GuardedRuns (regions 5) program s163 s164 1 2 :=
    step 163 (.MUL .x16 .x27 .x23) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 3)) (y := (B 4 4)) rfl rfl) rfl
  let v164 := (B 3 4) * (B 4 3)
  let s165 := (s164.setReg .x31 (low v164)).setPC 0x1294
  have r164 : GuardedRuns (regions 5) program s164 s165 1 2 :=
    step 164 (.MUL .x31 .x28 .x22) (by decide) rfl rfl rfl
      (mulStep (x := (B 3 4)) (y := (B 4 3)) rfl rfl) rfl
  let s166 := (s165.setReg .x16 (low (pair5 B 3 4))).setPC 0x1298
  have r165 : GuardedRuns (regions 5) program s165 s166 1 1 :=
    step 165 (.SUB .x16 .x16 .x31) (by decide) rfl rfl rfl
      (subStep (x := v163) (y := v164) rfl rfl) rfl

  -- Load row 2.
  let s167 := (s166.setReg .x18 (low (B 2 0))).setPC 0x129c
  have r166 : GuardedRuns (regions 5) program s166 s167 1 1 :=
    step 166 (.LD .x18 .x10 88) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097240#64) rfl (by decide) rfl (loaded B (by decide) 2 0)) rfl
  let s168 := (s167.setReg .x25 (low (B 2 1))).setPC 0x12a0
  have r167 : GuardedRuns (regions 5) program s167 s168 1 1 :=
    step 167 (.LD .x25 .x10 96) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097248#64) rfl (by decide) rfl (loaded B (by decide) 2 1)) rfl
  let s169 := (s168.setReg .x26 (low (B 2 2))).setPC 0x12a4
  have r168 : GuardedRuns (regions 5) program s168 s169 1 1 :=
    step 168 (.LD .x26 .x10 104) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097256#64) rfl (by decide) rfl (loaded B (by decide) 2 2)) rfl
  let s170 := (s169.setReg .x27 (low (B 2 3))).setPC 0x12a8
  have r169 : GuardedRuns (regions 5) program s169 s170 1 1 :=
    step 169 (.LD .x27 .x10 112) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097264#64) rfl (by decide) rfl (loaded B (by decide) 2 3)) rfl
  let s171 := (s170.setReg .x28 (low (B 2 4))).setPC 0x12ac
  have r170 : GuardedRuns (regions 5) program s170 s171 1 1 :=
    step 170 (.LD .x28 .x10 120) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097272#64) rfl (by decide) rfl (loaded B (by decide) 2 4)) rfl

  -- Expand the three-row minors along row two.
  let v171 := (B 2 0) * (pair5 B 1 2)
  let s172 := (s171.setReg .x7 (low v171)).setPC 0x12b0
  have r171 : GuardedRuns (regions 5) program s171 s172 1 2 :=
    step 171 (.MUL .x7 .x18 .x5) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 0)) (y := (pair5 B 1 2)) rfl rfl) rfl
  let v172 := (B 2 1) * (pair5 B 0 2)
  let s173 := (s172.setReg .x31 (low v172)).setPC 0x12b4
  have r172 : GuardedRuns (regions 5) program s172 s173 1 2 :=
    step 172 (.MUL .x31 .x25 .x2) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 1)) (y := (pair5 B 0 2)) rfl rfl) rfl
  let v173 := v171 - v172
  let s174 := (s173.setReg .x7 (low v173)).setPC 0x12b8
  have r173 : GuardedRuns (regions 5) program s173 s174 1 1 :=
    step 173 (.SUB .x7 .x7 .x31) (by decide) rfl rfl rfl
      (subStep (x := v171) (y := v172) rfl rfl) rfl
  let v174 := (B 2 2) * (pair5 B 0 1)
  let s175 := (s174.setReg .x31 (low v174)).setPC 0x12bc
  have r174 : GuardedRuns (regions 5) program s174 s175 1 2 :=
    step 174 (.MUL .x31 .x26 .x1) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 2)) (y := (pair5 B 0 1)) rfl rfl) rfl
  let s176 := (s175.setReg .x7 (low (triple B 0 1 2))).setPC 0x12c0
  have r175 : GuardedRuns (regions 5) program s175 s176 1 1 :=
    step 175 (.ADD .x7 .x7 .x31) (by decide) rfl rfl rfl
      (addStep (x := v173) (y := v174) rfl rfl) rfl
  let v176 := (B 2 0) * (pair5 B 1 3)
  let s177 := (s176.setReg .x8 (low v176)).setPC 0x12c4
  have r176 : GuardedRuns (regions 5) program s176 s177 1 2 :=
    step 176 (.MUL .x8 .x18 .x12) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 0)) (y := (pair5 B 1 3)) rfl rfl) rfl
  let v177 := (B 2 1) * (pair5 B 0 3)
  let s178 := (s177.setReg .x31 (low v177)).setPC 0x12c8
  have r177 : GuardedRuns (regions 5) program s177 s178 1 2 :=
    step 177 (.MUL .x31 .x25 .x3) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 1)) (y := (pair5 B 0 3)) rfl rfl) rfl
  let v178 := v176 - v177
  let s179 := (s178.setReg .x8 (low v178)).setPC 0x12cc
  have r178 : GuardedRuns (regions 5) program s178 s179 1 1 :=
    step 178 (.SUB .x8 .x8 .x31) (by decide) rfl rfl rfl
      (subStep (x := v176) (y := v177) rfl rfl) rfl
  let v179 := (B 2 3) * (pair5 B 0 1)
  let s180 := (s179.setReg .x31 (low v179)).setPC 0x12d0
  have r179 : GuardedRuns (regions 5) program s179 s180 1 2 :=
    step 179 (.MUL .x31 .x27 .x1) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 3)) (y := (pair5 B 0 1)) rfl rfl) rfl
  let s181 := (s180.setReg .x8 (low (triple B 0 1 3))).setPC 0x12d4
  have r180 : GuardedRuns (regions 5) program s180 s181 1 1 :=
    step 180 (.ADD .x8 .x8 .x31) (by decide) rfl rfl rfl
      (addStep (x := v178) (y := v179) rfl rfl) rfl
  let v181 := (B 2 0) * (pair5 B 1 4)
  let s182 := (s181.setReg .x9 (low v181)).setPC 0x12d8
  have r181 : GuardedRuns (regions 5) program s181 s182 1 2 :=
    step 181 (.MUL .x9 .x18 .x13) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 0)) (y := (pair5 B 1 4)) rfl rfl) rfl
  let v182 := (B 2 1) * (pair5 B 0 4)
  let s183 := (s182.setReg .x31 (low v182)).setPC 0x12dc
  have r182 : GuardedRuns (regions 5) program s182 s183 1 2 :=
    step 182 (.MUL .x31 .x25 .x4) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 1)) (y := (pair5 B 0 4)) rfl rfl) rfl
  let v183 := v181 - v182
  let s184 := (s183.setReg .x9 (low v183)).setPC 0x12e0
  have r183 : GuardedRuns (regions 5) program s183 s184 1 1 :=
    step 183 (.SUB .x9 .x9 .x31) (by decide) rfl rfl rfl
      (subStep (x := v181) (y := v182) rfl rfl) rfl
  let v184 := (B 2 4) * (pair5 B 0 1)
  let s185 := (s184.setReg .x31 (low v184)).setPC 0x12e4
  have r184 : GuardedRuns (regions 5) program s184 s185 1 2 :=
    step 184 (.MUL .x31 .x28 .x1) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 4)) (y := (pair5 B 0 1)) rfl rfl) rfl
  let s186 := (s185.setReg .x9 (low (triple B 0 1 4))).setPC 0x12e8
  have r185 : GuardedRuns (regions 5) program s185 s186 1 1 :=
    step 185 (.ADD .x9 .x9 .x31) (by decide) rfl rfl rfl
      (addStep (x := v183) (y := v184) rfl rfl) rfl
  let v186 := (B 2 0) * (pair5 B 2 3)
  let s187 := (s186.setReg .x17 (low v186)).setPC 0x12ec
  have r186 : GuardedRuns (regions 5) program s186 s187 1 2 :=
    step 186 (.MUL .x17 .x18 .x14) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 0)) (y := (pair5 B 2 3)) rfl rfl) rfl
  let v187 := (B 2 2) * (pair5 B 0 3)
  let s188 := (s187.setReg .x31 (low v187)).setPC 0x12f0
  have r187 : GuardedRuns (regions 5) program s187 s188 1 2 :=
    step 187 (.MUL .x31 .x26 .x3) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 2)) (y := (pair5 B 0 3)) rfl rfl) rfl
  let v188 := v186 - v187
  let s189 := (s188.setReg .x17 (low v188)).setPC 0x12f4
  have r188 : GuardedRuns (regions 5) program s188 s189 1 1 :=
    step 188 (.SUB .x17 .x17 .x31) (by decide) rfl rfl rfl
      (subStep (x := v186) (y := v187) rfl rfl) rfl
  let v189 := (B 2 3) * (pair5 B 0 2)
  let s190 := (s189.setReg .x31 (low v189)).setPC 0x12f8
  have r189 : GuardedRuns (regions 5) program s189 s190 1 2 :=
    step 189 (.MUL .x31 .x27 .x2) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 3)) (y := (pair5 B 0 2)) rfl rfl) rfl
  let s191 := (s190.setReg .x17 (low (triple B 0 2 3))).setPC 0x12fc
  have r190 : GuardedRuns (regions 5) program s190 s191 1 1 :=
    step 190 (.ADD .x17 .x17 .x31) (by decide) rfl rfl rfl
      (addStep (x := v188) (y := v189) rfl rfl) rfl
  let v191 := (B 2 0) * (pair5 B 2 4)
  let s192 := (s191.setReg .x20 (low v191)).setPC 0x1300
  have r191 : GuardedRuns (regions 5) program s191 s192 1 2 :=
    step 191 (.MUL .x20 .x18 .x15) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 0)) (y := (pair5 B 2 4)) rfl rfl) rfl
  let v192 := (B 2 2) * (pair5 B 0 4)
  let s193 := (s192.setReg .x31 (low v192)).setPC 0x1304
  have r192 : GuardedRuns (regions 5) program s192 s193 1 2 :=
    step 192 (.MUL .x31 .x26 .x4) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 2)) (y := (pair5 B 0 4)) rfl rfl) rfl
  let v193 := v191 - v192
  let s194 := (s193.setReg .x20 (low v193)).setPC 0x1308
  have r193 : GuardedRuns (regions 5) program s193 s194 1 1 :=
    step 193 (.SUB .x20 .x20 .x31) (by decide) rfl rfl rfl
      (subStep (x := v191) (y := v192) rfl rfl) rfl
  let v194 := (B 2 4) * (pair5 B 0 2)
  let s195 := (s194.setReg .x31 (low v194)).setPC 0x130c
  have r194 : GuardedRuns (regions 5) program s194 s195 1 2 :=
    step 194 (.MUL .x31 .x28 .x2) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 4)) (y := (pair5 B 0 2)) rfl rfl) rfl
  let s196 := (s195.setReg .x20 (low (triple B 0 2 4))).setPC 0x1310
  have r195 : GuardedRuns (regions 5) program s195 s196 1 1 :=
    step 195 (.ADD .x20 .x20 .x31) (by decide) rfl rfl rfl
      (addStep (x := v193) (y := v194) rfl rfl) rfl
  let v196 := (B 2 0) * (pair5 B 3 4)
  let s197 := (s196.setReg .x21 (low v196)).setPC 0x1314
  have r196 : GuardedRuns (regions 5) program s196 s197 1 2 :=
    step 196 (.MUL .x21 .x18 .x16) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 0)) (y := (pair5 B 3 4)) rfl rfl) rfl
  let v197 := (B 2 3) * (pair5 B 0 4)
  let s198 := (s197.setReg .x31 (low v197)).setPC 0x1318
  have r197 : GuardedRuns (regions 5) program s197 s198 1 2 :=
    step 197 (.MUL .x31 .x27 .x4) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 3)) (y := (pair5 B 0 4)) rfl rfl) rfl
  let v198 := v196 - v197
  let s199 := (s198.setReg .x21 (low v198)).setPC 0x131c
  have r198 : GuardedRuns (regions 5) program s198 s199 1 1 :=
    step 198 (.SUB .x21 .x21 .x31) (by decide) rfl rfl rfl
      (subStep (x := v196) (y := v197) rfl rfl) rfl
  let v199 := (B 2 4) * (pair5 B 0 3)
  let s200 := (s199.setReg .x31 (low v199)).setPC 0x1320
  have r199 : GuardedRuns (regions 5) program s199 s200 1 2 :=
    step 199 (.MUL .x31 .x28 .x3) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 4)) (y := (pair5 B 0 3)) rfl rfl) rfl
  let s201 := (s200.setReg .x21 (low (triple B 0 3 4))).setPC 0x1324
  have r200 : GuardedRuns (regions 5) program s200 s201 1 1 :=
    step 200 (.ADD .x21 .x21 .x31) (by decide) rfl rfl rfl
      (addStep (x := v198) (y := v199) rfl rfl) rfl
  let v201 := (B 2 1) * (pair5 B 2 3)
  let s202 := (s201.setReg .x22 (low v201)).setPC 0x1328
  have r201 : GuardedRuns (regions 5) program s201 s202 1 2 :=
    step 201 (.MUL .x22 .x25 .x14) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 1)) (y := (pair5 B 2 3)) rfl rfl) rfl
  let v202 := (B 2 2) * (pair5 B 1 3)
  let s203 := (s202.setReg .x31 (low v202)).setPC 0x132c
  have r202 : GuardedRuns (regions 5) program s202 s203 1 2 :=
    step 202 (.MUL .x31 .x26 .x12) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 2)) (y := (pair5 B 1 3)) rfl rfl) rfl
  let v203 := v201 - v202
  let s204 := (s203.setReg .x22 (low v203)).setPC 0x1330
  have r203 : GuardedRuns (regions 5) program s203 s204 1 1 :=
    step 203 (.SUB .x22 .x22 .x31) (by decide) rfl rfl rfl
      (subStep (x := v201) (y := v202) rfl rfl) rfl
  let v204 := (B 2 3) * (pair5 B 1 2)
  let s205 := (s204.setReg .x31 (low v204)).setPC 0x1334
  have r204 : GuardedRuns (regions 5) program s204 s205 1 2 :=
    step 204 (.MUL .x31 .x27 .x5) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 3)) (y := (pair5 B 1 2)) rfl rfl) rfl
  let s206 := (s205.setReg .x22 (low (triple B 1 2 3))).setPC 0x1338
  have r205 : GuardedRuns (regions 5) program s205 s206 1 1 :=
    step 205 (.ADD .x22 .x22 .x31) (by decide) rfl rfl rfl
      (addStep (x := v203) (y := v204) rfl rfl) rfl
  let v206 := (B 2 1) * (pair5 B 2 4)
  let s207 := (s206.setReg .x23 (low v206)).setPC 0x133c
  have r206 : GuardedRuns (regions 5) program s206 s207 1 2 :=
    step 206 (.MUL .x23 .x25 .x15) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 1)) (y := (pair5 B 2 4)) rfl rfl) rfl
  let v207 := (B 2 2) * (pair5 B 1 4)
  let s208 := (s207.setReg .x31 (low v207)).setPC 0x1340
  have r207 : GuardedRuns (regions 5) program s207 s208 1 2 :=
    step 207 (.MUL .x31 .x26 .x13) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 2)) (y := (pair5 B 1 4)) rfl rfl) rfl
  let v208 := v206 - v207
  let s209 := (s208.setReg .x23 (low v208)).setPC 0x1344
  have r208 : GuardedRuns (regions 5) program s208 s209 1 1 :=
    step 208 (.SUB .x23 .x23 .x31) (by decide) rfl rfl rfl
      (subStep (x := v206) (y := v207) rfl rfl) rfl
  let v209 := (B 2 4) * (pair5 B 1 2)
  let s210 := (s209.setReg .x31 (low v209)).setPC 0x1348
  have r209 : GuardedRuns (regions 5) program s209 s210 1 2 :=
    step 209 (.MUL .x31 .x28 .x5) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 4)) (y := (pair5 B 1 2)) rfl rfl) rfl
  let s211 := (s210.setReg .x23 (low (triple B 1 2 4))).setPC 0x134c
  have r210 : GuardedRuns (regions 5) program s210 s211 1 1 :=
    step 210 (.ADD .x23 .x23 .x31) (by decide) rfl rfl rfl
      (addStep (x := v208) (y := v209) rfl rfl) rfl
  let v211 := (B 2 1) * (pair5 B 3 4)
  let s212 := (s211.setReg .x29 (low v211)).setPC 0x1350
  have r211 : GuardedRuns (regions 5) program s211 s212 1 2 :=
    step 211 (.MUL .x29 .x25 .x16) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 1)) (y := (pair5 B 3 4)) rfl rfl) rfl
  let v212 := (B 2 3) * (pair5 B 1 4)
  let s213 := (s212.setReg .x31 (low v212)).setPC 0x1354
  have r212 : GuardedRuns (regions 5) program s212 s213 1 2 :=
    step 212 (.MUL .x31 .x27 .x13) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 3)) (y := (pair5 B 1 4)) rfl rfl) rfl
  let v213 := v211 - v212
  let s214 := (s213.setReg .x29 (low v213)).setPC 0x1358
  have r213 : GuardedRuns (regions 5) program s213 s214 1 1 :=
    step 213 (.SUB .x29 .x29 .x31) (by decide) rfl rfl rfl
      (subStep (x := v211) (y := v212) rfl rfl) rfl
  let v214 := (B 2 4) * (pair5 B 1 3)
  let s215 := (s214.setReg .x31 (low v214)).setPC 0x135c
  have r214 : GuardedRuns (regions 5) program s214 s215 1 2 :=
    step 214 (.MUL .x31 .x28 .x12) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 4)) (y := (pair5 B 1 3)) rfl rfl) rfl
  let s216 := (s215.setReg .x29 (low (triple B 1 3 4))).setPC 0x1360
  have r215 : GuardedRuns (regions 5) program s215 s216 1 1 :=
    step 215 (.ADD .x29 .x29 .x31) (by decide) rfl rfl rfl
      (addStep (x := v213) (y := v214) rfl rfl) rfl
  let v216 := (B 2 2) * (pair5 B 3 4)
  let s217 := (s216.setReg .x30 (low v216)).setPC 0x1364
  have r216 : GuardedRuns (regions 5) program s216 s217 1 2 :=
    step 216 (.MUL .x30 .x26 .x16) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 2)) (y := (pair5 B 3 4)) rfl rfl) rfl
  let v217 := (B 2 3) * (pair5 B 2 4)
  let s218 := (s217.setReg .x31 (low v217)).setPC 0x1368
  have r217 : GuardedRuns (regions 5) program s217 s218 1 2 :=
    step 217 (.MUL .x31 .x27 .x15) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 3)) (y := (pair5 B 2 4)) rfl rfl) rfl
  let v218 := v216 - v217
  let s219 := (s218.setReg .x30 (low v218)).setPC 0x136c
  have r218 : GuardedRuns (regions 5) program s218 s219 1 1 :=
    step 218 (.SUB .x30 .x30 .x31) (by decide) rfl rfl rfl
      (subStep (x := v216) (y := v217) rfl rfl) rfl
  let v219 := (B 2 4) * (pair5 B 2 3)
  let s220 := (s219.setReg .x31 (low v219)).setPC 0x1370
  have r219 : GuardedRuns (regions 5) program s219 s220 1 2 :=
    step 219 (.MUL .x31 .x28 .x14) (by decide) rfl rfl rfl
      (mulStep (x := (B 2 4)) (y := (pair5 B 2 3)) rfl rfl) rfl
  let s221 := (s220.setReg .x30 (low (triple B 2 3 4))).setPC 0x1374
  have r220 : GuardedRuns (regions 5) program s220 s221 1 1 :=
    step 220 (.ADD .x30 .x30 .x31) (by decide) rfl rfl rfl
      (addStep (x := v218) (y := v219) rfl rfl) rfl

  -- Load row 1.
  let s222 := (s221.setReg .x1 (low (B 1 0))).setPC 0x1378
  have r221 : GuardedRuns (regions 5) program s221 s222 1 1 :=
    step 221 (.LD .x1 .x10 48) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097200#64) rfl (by decide) rfl (loaded B (by decide) 1 0)) rfl
  let s223 := (s222.setReg .x2 (low (B 1 1))).setPC 0x137c
  have r222 : GuardedRuns (regions 5) program s222 s223 1 1 :=
    step 222 (.LD .x2 .x10 56) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097208#64) rfl (by decide) rfl (loaded B (by decide) 1 1)) rfl
  let s224 := (s223.setReg .x3 (low (B 1 2))).setPC 0x1380
  have r223 : GuardedRuns (regions 5) program s223 s224 1 1 :=
    step 223 (.LD .x3 .x10 64) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097216#64) rfl (by decide) rfl (loaded B (by decide) 1 2)) rfl
  let s225 := (s224.setReg .x4 (low (B 1 3))).setPC 0x1384
  have r224 : GuardedRuns (regions 5) program s224 s225 1 1 :=
    step 224 (.LD .x4 .x10 72) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097224#64) rfl (by decide) rfl (loaded B (by decide) 1 3)) rfl
  let s226 := (s225.setReg .x5 (low (B 1 4))).setPC 0x1388
  have r225 : GuardedRuns (regions 5) program s225 s226 1 1 :=
    step 225 (.LD .x5 .x10 80) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097232#64) rfl (by decide) rfl (loaded B (by decide) 1 4)) rfl

  -- Load row 0.
  let s227 := (s226.setReg .x6 (low (B 0 0))).setPC 0x138c
  have r226 : GuardedRuns (regions 5) program s226 s227 1 1 :=
    step 226 (.LD .x6 .x10 8) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097160#64) rfl (by decide) rfl (loaded B (by decide) 0 0)) rfl
  let s228 := (s227.setReg .x12 (low (B 0 1))).setPC 0x1390
  have r227 : GuardedRuns (regions 5) program s227 s228 1 1 :=
    step 227 (.LD .x12 .x10 16) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097168#64) rfl (by decide) rfl (loaded B (by decide) 0 1)) rfl
  let s229 := (s228.setReg .x13 (low (B 0 2))).setPC 0x1394
  have r228 : GuardedRuns (regions 5) program s228 s229 1 1 :=
    step 228 (.LD .x13 .x10 24) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097176#64) rfl (by decide) rfl (loaded B (by decide) 0 2)) rfl
  let s230 := (s229.setReg .x14 (low (B 0 3))).setPC 0x1398
  have r229 : GuardedRuns (regions 5) program s229 s230 1 1 :=
    step 229 (.LD .x14 .x10 32) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097184#64) rfl (by decide) rfl (loaded B (by decide) 0 3)) rfl
  let s231 := (s230.setReg .x15 (low (B 0 4))).setPC 0x139c
  have r230 : GuardedRuns (regions 5) program s230 s231 1 1 :=
    step 230 (.LD .x15 .x10 40) (by decide) rfl rfl rfl
      (readStep (B := B) (a := 2097192#64) rfl (by decide) rfl (loaded B (by decide) 0 4)) rfl
  have block := first
      |>.thenDo r126 |>.thenDo r127 |>.thenDo r128 |>.thenDo r129 |>.thenDo r130
      |>.thenDo r131 |>.thenDo r132 |>.thenDo r133 |>.thenDo r134 |>.thenDo r135
      |>.thenDo r136 |>.thenDo r137 |>.thenDo r138 |>.thenDo r139 |>.thenDo r140
      |>.thenDo r141 |>.thenDo r142 |>.thenDo r143 |>.thenDo r144 |>.thenDo r145
      |>.thenDo r146 |>.thenDo r147 |>.thenDo r148 |>.thenDo r149 |>.thenDo r150
      |>.thenDo r151 |>.thenDo r152 |>.thenDo r153 |>.thenDo r154 |>.thenDo r155
      |>.thenDo r156 |>.thenDo r157 |>.thenDo r158 |>.thenDo r159 |>.thenDo r160
      |>.thenDo r161 |>.thenDo r162 |>.thenDo r163 |>.thenDo r164 |>.thenDo r165
      |>.thenDo r166 |>.thenDo r167 |>.thenDo r168 |>.thenDo r169 |>.thenDo r170
      |>.thenDo r171 |>.thenDo r172 |>.thenDo r173 |>.thenDo r174 |>.thenDo r175
      |>.thenDo r176 |>.thenDo r177 |>.thenDo r178 |>.thenDo r179 |>.thenDo r180
      |>.thenDo r181 |>.thenDo r182 |>.thenDo r183 |>.thenDo r184 |>.thenDo r185
      |>.thenDo r186 |>.thenDo r187 |>.thenDo r188 |>.thenDo r189 |>.thenDo r190
      |>.thenDo r191 |>.thenDo r192 |>.thenDo r193 |>.thenDo r194 |>.thenDo r195
      |>.thenDo r196 |>.thenDo r197 |>.thenDo r198 |>.thenDo r199 |>.thenDo r200
      |>.thenDo r201 |>.thenDo r202 |>.thenDo r203 |>.thenDo r204 |>.thenDo r205
      |>.thenDo r206 |>.thenDo r207 |>.thenDo r208 |>.thenDo r209 |>.thenDo r210
      |>.thenDo r211 |>.thenDo r212 |>.thenDo r213 |>.thenDo r214 |>.thenDo r215
      |>.thenDo r216 |>.thenDo r217 |>.thenDo r218 |>.thenDo r219 |>.thenDo r220
      |>.thenDo r221 |>.thenDo r222 |>.thenDo r223 |>.thenDo r224 |>.thenDo r225
      |>.thenDo r226 |>.thenDo r227 |>.thenDo r228 |>.thenDo r229 |>.thenDo r230
  exact ⟨s231, block, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end HermiteSVP.Cramer
