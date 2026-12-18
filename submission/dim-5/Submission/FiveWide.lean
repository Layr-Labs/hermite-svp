import Submission.FiveMinors
import Submission.Product

namespace HermiteSVP.Cramer

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000


private theorem timesHigh {s : State} {r p q : Reg} {x y : ℤ}
    (left : s.getReg p = low x) (right : s.getReg q = low y)
    (hx : (low x).toInt = x) (hy : (low y).toInt = y) :
    ordinaryStep s (.base (.MULH r p q)) =
      some ((s.setReg r (high (x * y))).setPC (s.pc + 4)) := by
  change some ((s.setReg r (rv64_mulh (s.getReg p) (s.getReg q))).setPC (s.pc + 4)) = _
  rw [left, right, mulHigh hx hy]

private theorem plus {s : State} {r p q : Reg} {v : Word}
    (value : s.getReg p + s.getReg q = v) :
    ordinaryStep s (.base (.ADD r p q)) =
      some ((s.setReg r v).setPC (s.pc + 4)) := by
  rw [← value]
  rfl

private theorem minus {s : State} {r p q : Reg} {v : Word}
    (value : s.getReg p - s.getReg q = v) :
    ordinaryStep s (.base (.SUB r p q)) =
      some ((s.setReg r v).setPC (s.pc + 4)) := by
  rw [← value]
  rfl

/-- The accumulator for each signed cofactor is (x28,x27).
SLTU records a borrow before subtraction and a carry after addition.
The determinant accumulates in (x26,x25), moving the final low word
to x20 for the shared output path. -/
theorem determinant5 (B : Basis 5) (h : EntriesFit 18 B) :
    ∃ s : State, GuardedRuns (regions 5) program (start B) s 242 347 ∧
      s.pc = 0x15bc ∧ s.getMem = (start B).getMem ∧ s.getReg .x11 = 2097360#64 ∧
      s.getReg .x6 = low (B 0 0) ∧
      s.getReg .x1 = low (B 1 0) ∧
      s.getReg .x18 = low (B 2 0) ∧
      s.getReg .x24 = low (B 3 0) ∧
      s.getReg .x19 = low (B 4 0) ∧
      s.getReg .x20 = low B.det ∧ s.getReg .x26 = high B.det := by
  obtain ⟨s231, first, pc, mem, base, h6, h12, h13, h14, h15, h1, h2, h3, h4, h5, h18, h24, h19, h7, h8, h9, h17, h20, h21, h22, h23, h29, h30⟩ := minors5 B

  -- Signed cofactor for column 0.
  let t00 := (B 1 1) * (triple B 2 3 4)
  let s232 := (s231.setReg .x28 (high t00)).setPC 0x13a0
  have r231 : GuardedRuns (regions 5) program s231 s232 1 2 :=
    step 231 (.MULH .x28 .x2 .x30) (by decide) pc rfl rfl
      (by
        have hi := timesHigh (r := .x28) h2 h30 (decodeEntry h 1 1) (decodeTriple h 2 3 4)
        rw [pc] at hi
        exact hi) rfl
  let s233 := (s232.setReg .x27 (low t00)).setPC 0x13a4
  have r232 : GuardedRuns (regions 5) program s232 s233 1 2 :=
    step 232 (.MUL .x27 .x2 .x30) (by decide) rfl rfl rfl
      (mulStep h2 h30) rfl
  let t01 := (B 1 2) * (triple B 1 3 4)
  let s234 := (s233.setReg .x16 (high t01)).setPC 0x13a8
  have r233 : GuardedRuns (regions 5) program s233 s234 1 2 :=
    step 233 (.MULH .x16 .x3 .x29) (by decide) rfl rfl rfl
      (timesHigh h3 h29 (decodeEntry h 1 2) (decodeTriple h 1 3 4)) rfl
  let s235 := (s234.setReg .x10 (low t01)).setPC 0x13ac
  have r234 : GuardedRuns (regions 5) program s234 s235 1 2 :=
    step 234 (.MUL .x10 .x3 .x29) (by decide) rfl rfl rfl
      (mulStep h3 h29) rfl
  let m01 := t00 - t01
  let s236 := (s235.setReg .x31 (carry (low t00) (low t01))).setPC 0x13b0
  have r235 : GuardedRuns (regions 5) program s235 s236 1 1 :=
    step 235 (.SLTU .x31 .x27 .x10) (by decide) rfl rfl rfl rfl rfl
  let s237 := (s236.setReg .x27 (low m01)).setPC 0x13b4
  have r236 : GuardedRuns (regions 5) program s236 s237 1 1 :=
    step 236 (.SUB .x27 .x27 .x10) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let s238 := (s237.setReg .x28 (high t00 - high t01)).setPC 0x13b8
  have r237 : GuardedRuns (regions 5) program s237 s238 1 1 :=
    step 237 (.SUB .x28 .x28 .x16) (by decide) rfl rfl rfl rfl rfl
  let s239 := (s238.setReg .x28 (high m01)).setPC 0x13bc
  have r238 : GuardedRuns (regions 5) program s238 s239 1 1 :=
    step 238 (.SUB .x28 .x28 .x31) (by decide) rfl rfl rfl
      (minus (subHigh t00 t01)) rfl
  let t02 := (B 1 3) * (triple B 1 2 4)
  let s240 := (s239.setReg .x16 (high t02)).setPC 0x13c0
  have r239 : GuardedRuns (regions 5) program s239 s240 1 2 :=
    step 239 (.MULH .x16 .x4 .x23) (by decide) rfl rfl rfl
      (timesHigh h4 h23 (decodeEntry h 1 3) (decodeTriple h 1 2 4)) rfl
  let s241 := (s240.setReg .x10 (low t02)).setPC 0x13c4
  have r240 : GuardedRuns (regions 5) program s240 s241 1 2 :=
    step 240 (.MUL .x10 .x4 .x23) (by decide) rfl rfl rfl
      (mulStep h4 h23) rfl
  let m02 := m01 + t02
  let s242 := (s241.setReg .x27 (low m02)).setPC 0x13c8
  have r241 : GuardedRuns (regions 5) program s241 s242 1 1 :=
    step 241 (.ADD .x27 .x27 .x10) (by decide) rfl rfl rfl
      (addStep rfl rfl) rfl
  let s243 := (s242.setReg .x31 (carry (low m02) (low t02))).setPC 0x13cc
  have r242 : GuardedRuns (regions 5) program s242 s243 1 1 :=
    step 242 (.SLTU .x31 .x27 .x10) (by decide) rfl rfl rfl rfl rfl
  let s244 := (s243.setReg .x28 (high m01 + high t02)).setPC 0x13d0
  have r243 : GuardedRuns (regions 5) program s243 s244 1 1 :=
    step 243 (.ADD .x28 .x28 .x16) (by decide) rfl rfl rfl rfl rfl
  let s245 := (s244.setReg .x28 (high m02)).setPC 0x13d4
  have r244 : GuardedRuns (regions 5) program s244 s245 1 1 :=
    step 244 (.ADD .x28 .x28 .x31) (by decide) rfl rfl rfl
      (plus (addHigh m01 t02)) rfl
  let t03 := (B 1 4) * (triple B 1 2 3)
  let s246 := (s245.setReg .x16 (high t03)).setPC 0x13d8
  have r245 : GuardedRuns (regions 5) program s245 s246 1 2 :=
    step 245 (.MULH .x16 .x5 .x22) (by decide) rfl rfl rfl
      (timesHigh h5 h22 (decodeEntry h 1 4) (decodeTriple h 1 2 3)) rfl
  let s247 := (s246.setReg .x10 (low t03)).setPC 0x13dc
  have r246 : GuardedRuns (regions 5) program s246 s247 1 2 :=
    step 246 (.MUL .x10 .x5 .x22) (by decide) rfl rfl rfl
      (mulStep h5 h22) rfl
  let m03 := m02 - t03
  let s248 := (s247.setReg .x31 (carry (low m02) (low t03))).setPC 0x13e0
  have r247 : GuardedRuns (regions 5) program s247 s248 1 1 :=
    step 247 (.SLTU .x31 .x27 .x10) (by decide) rfl rfl rfl rfl rfl
  let s249 := (s248.setReg .x27 (low m03)).setPC 0x13e4
  have r248 : GuardedRuns (regions 5) program s248 s249 1 1 :=
    step 248 (.SUB .x27 .x27 .x10) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let s250 := (s249.setReg .x28 (high m02 - high t03)).setPC 0x13e8
  have r249 : GuardedRuns (regions 5) program s249 s250 1 1 :=
    step 249 (.SUB .x28 .x28 .x16) (by decide) rfl rfl rfl rfl rfl
  let s251 := (s250.setReg .x28 (high m03)).setPC 0x13ec
  have r250 : GuardedRuns (regions 5) program s250 s251 1 1 :=
    step 250 (.SUB .x28 .x28 .x31) (by decide) rfl rfl rfl
      (minus (subHigh m02 t03)) rfl
  let term0 := (B 0 0) * m03
  let s252 := (s251.setReg .x26 (rv64_mulhsu (low (B 0 0)) (low m03))).setPC 0x13f0
  have r251 : GuardedRuns (regions 5) program s251 s252 1 2 :=
    step 251 (.MULHSU .x26 .x6 .x27) (by decide) rfl rfl rfl
      (by change some ((s251.setReg .x26 (rv64_mulhsu (s231.getReg .x6) (low m03))).setPC (s251.pc + 4)) = _; rw [h6]; rfl) rfl
  let s253 := (s252.setReg .x31 (low (B 0 0) * high m03)).setPC 0x13f4
  have r252 : GuardedRuns (regions 5) program s252 s253 1 2 :=
    step 252 (.MUL .x31 .x6 .x28) (by decide) rfl rfl rfl
      (by change some ((s252.setReg .x31 (s231.getReg .x6 * high m03)).setPC (s252.pc + 4)) = _; rw [h6]; rfl) rfl
  let s254 := (s253.setReg .x26 (high term0)).setPC 0x13f8
  have r253 : GuardedRuns (regions 5) program s253 s254 1 1 :=
    step 253 (.ADD .x26 .x26 .x31) (by decide) rfl rfl rfl
      (plus (mixedHigh (decodeEntry h 0 0) m03)) rfl
  let s255 := (s254.setReg .x25 (low term0)).setPC 0x13fc
  have r254 : GuardedRuns (regions 5) program s254 s255 1 2 :=
    step 254 (.MUL .x25 .x6 .x27) (by decide) rfl rfl rfl
      (mulStep h6 rfl) rfl

  -- Signed cofactor for column 1.
  let t10 := (B 1 2) * (triple B 0 3 4)
  let s256 := (s255.setReg .x28 (high t10)).setPC 0x1400
  have r255 : GuardedRuns (regions 5) program s255 s256 1 2 :=
    step 255 (.MULH .x28 .x3 .x21) (by decide) rfl rfl rfl
      (timesHigh h3 h21 (decodeEntry h 1 2) (decodeTriple h 0 3 4)) rfl
  let s257 := (s256.setReg .x27 (low t10)).setPC 0x1404
  have r256 : GuardedRuns (regions 5) program s256 s257 1 2 :=
    step 256 (.MUL .x27 .x3 .x21) (by decide) rfl rfl rfl
      (mulStep h3 h21) rfl
  let t11 := (B 1 0) * (triple B 2 3 4)
  let s258 := (s257.setReg .x16 (high t11)).setPC 0x1408
  have r257 : GuardedRuns (regions 5) program s257 s258 1 2 :=
    step 257 (.MULH .x16 .x1 .x30) (by decide) rfl rfl rfl
      (timesHigh h1 h30 (decodeEntry h 1 0) (decodeTriple h 2 3 4)) rfl
  let s259 := (s258.setReg .x10 (low t11)).setPC 0x140c
  have r258 : GuardedRuns (regions 5) program s258 s259 1 2 :=
    step 258 (.MUL .x10 .x1 .x30) (by decide) rfl rfl rfl
      (mulStep h1 h30) rfl
  let m11 := t10 - t11
  let s260 := (s259.setReg .x31 (carry (low t10) (low t11))).setPC 0x1410
  have r259 : GuardedRuns (regions 5) program s259 s260 1 1 :=
    step 259 (.SLTU .x31 .x27 .x10) (by decide) rfl rfl rfl rfl rfl
  let s261 := (s260.setReg .x27 (low m11)).setPC 0x1414
  have r260 : GuardedRuns (regions 5) program s260 s261 1 1 :=
    step 260 (.SUB .x27 .x27 .x10) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let s262 := (s261.setReg .x28 (high t10 - high t11)).setPC 0x1418
  have r261 : GuardedRuns (regions 5) program s261 s262 1 1 :=
    step 261 (.SUB .x28 .x28 .x16) (by decide) rfl rfl rfl rfl rfl
  let s263 := (s262.setReg .x28 (high m11)).setPC 0x141c
  have r262 : GuardedRuns (regions 5) program s262 s263 1 1 :=
    step 262 (.SUB .x28 .x28 .x31) (by decide) rfl rfl rfl
      (minus (subHigh t10 t11)) rfl
  let t12 := (B 1 4) * (triple B 0 2 3)
  let s264 := (s263.setReg .x16 (high t12)).setPC 0x1420
  have r263 : GuardedRuns (regions 5) program s263 s264 1 2 :=
    step 263 (.MULH .x16 .x5 .x17) (by decide) rfl rfl rfl
      (timesHigh h5 h17 (decodeEntry h 1 4) (decodeTriple h 0 2 3)) rfl
  let s265 := (s264.setReg .x10 (low t12)).setPC 0x1424
  have r264 : GuardedRuns (regions 5) program s264 s265 1 2 :=
    step 264 (.MUL .x10 .x5 .x17) (by decide) rfl rfl rfl
      (mulStep h5 h17) rfl
  let m12 := m11 + t12
  let s266 := (s265.setReg .x27 (low m12)).setPC 0x1428
  have r265 : GuardedRuns (regions 5) program s265 s266 1 1 :=
    step 265 (.ADD .x27 .x27 .x10) (by decide) rfl rfl rfl
      (addStep rfl rfl) rfl
  let s267 := (s266.setReg .x31 (carry (low m12) (low t12))).setPC 0x142c
  have r266 : GuardedRuns (regions 5) program s266 s267 1 1 :=
    step 266 (.SLTU .x31 .x27 .x10) (by decide) rfl rfl rfl rfl rfl
  let s268 := (s267.setReg .x28 (high m11 + high t12)).setPC 0x1430
  have r267 : GuardedRuns (regions 5) program s267 s268 1 1 :=
    step 267 (.ADD .x28 .x28 .x16) (by decide) rfl rfl rfl rfl rfl
  let s269 := (s268.setReg .x28 (high m12)).setPC 0x1434
  have r268 : GuardedRuns (regions 5) program s268 s269 1 1 :=
    step 268 (.ADD .x28 .x28 .x31) (by decide) rfl rfl rfl
      (plus (addHigh m11 t12)) rfl
  let t13 := (B 1 3) * (triple B 0 2 4)
  let s270 := (s269.setReg .x16 (high t13)).setPC 0x1438
  have r269 : GuardedRuns (regions 5) program s269 s270 1 2 :=
    step 269 (.MULH .x16 .x4 .x20) (by decide) rfl rfl rfl
      (timesHigh h4 h20 (decodeEntry h 1 3) (decodeTriple h 0 2 4)) rfl
  let s271 := (s270.setReg .x10 (low t13)).setPC 0x143c
  have r270 : GuardedRuns (regions 5) program s270 s271 1 2 :=
    step 270 (.MUL .x10 .x4 .x20) (by decide) rfl rfl rfl
      (mulStep h4 h20) rfl
  let m13 := m12 - t13
  let s272 := (s271.setReg .x31 (carry (low m12) (low t13))).setPC 0x1440
  have r271 : GuardedRuns (regions 5) program s271 s272 1 1 :=
    step 271 (.SLTU .x31 .x27 .x10) (by decide) rfl rfl rfl rfl rfl
  let s273 := (s272.setReg .x27 (low m13)).setPC 0x1444
  have r272 : GuardedRuns (regions 5) program s272 s273 1 1 :=
    step 272 (.SUB .x27 .x27 .x10) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let s274 := (s273.setReg .x28 (high m12 - high t13)).setPC 0x1448
  have r273 : GuardedRuns (regions 5) program s273 s274 1 1 :=
    step 273 (.SUB .x28 .x28 .x16) (by decide) rfl rfl rfl rfl rfl
  let s275 := (s274.setReg .x28 (high m13)).setPC 0x144c
  have r274 : GuardedRuns (regions 5) program s274 s275 1 1 :=
    step 274 (.SUB .x28 .x28 .x31) (by decide) rfl rfl rfl
      (minus (subHigh m12 t13)) rfl
  let term1 := (B 0 1) * m13
  let s276 := (s275.setReg .x16 (rv64_mulhsu (low (B 0 1)) (low m13))).setPC 0x1450
  have r275 : GuardedRuns (regions 5) program s275 s276 1 2 :=
    step 275 (.MULHSU .x16 .x12 .x27) (by decide) rfl rfl rfl
      (by change some ((s275.setReg .x16 (rv64_mulhsu (s231.getReg .x12) (low m13))).setPC (s275.pc + 4)) = _; rw [h12]; rfl) rfl
  let s277 := (s276.setReg .x31 (low (B 0 1) * high m13)).setPC 0x1454
  have r276 : GuardedRuns (regions 5) program s276 s277 1 2 :=
    step 276 (.MUL .x31 .x12 .x28) (by decide) rfl rfl rfl
      (by change some ((s276.setReg .x31 (s231.getReg .x12 * high m13)).setPC (s276.pc + 4)) = _; rw [h12]; rfl) rfl
  let s278 := (s277.setReg .x16 (high term1)).setPC 0x1458
  have r277 : GuardedRuns (regions 5) program s277 s278 1 1 :=
    step 277 (.ADD .x16 .x16 .x31) (by decide) rfl rfl rfl
      (plus (mixedHigh (decodeEntry h 0 1) m13)) rfl
  let s279 := (s278.setReg .x10 (low term1)).setPC 0x145c
  have r278 : GuardedRuns (regions 5) program s278 s279 1 2 :=
    step 278 (.MUL .x10 .x12 .x27) (by decide) rfl rfl rfl
      (mulStep h12 rfl) rfl
  let det1 := term0 + term1
  let s280 := (s279.setReg .x25 (low det1)).setPC 0x1460
  have r279 : GuardedRuns (regions 5) program s279 s280 1 1 :=
    step 279 (.ADD .x25 .x25 .x10) (by decide) rfl rfl rfl
      (addStep rfl rfl) rfl
  let s281 := (s280.setReg .x31 (carry (low det1) (low term1))).setPC 0x1464
  have r280 : GuardedRuns (regions 5) program s280 s281 1 1 :=
    step 280 (.SLTU .x31 .x25 .x10) (by decide) rfl rfl rfl rfl rfl
  let s282 := (s281.setReg .x26 (high term0 + high term1)).setPC 0x1468
  have r281 : GuardedRuns (regions 5) program s281 s282 1 1 :=
    step 281 (.ADD .x26 .x26 .x16) (by decide) rfl rfl rfl rfl rfl
  let s283 := (s282.setReg .x26 (high det1)).setPC 0x146c
  have r282 : GuardedRuns (regions 5) program s282 s283 1 1 :=
    step 282 (.ADD .x26 .x26 .x31) (by decide) rfl rfl rfl
      (plus (addHigh term0 term1)) rfl

  -- Signed cofactor for column 2.
  let t20 := (B 1 0) * (triple B 1 3 4)
  let s284 := (s283.setReg .x28 (high t20)).setPC 0x1470
  have r283 : GuardedRuns (regions 5) program s283 s284 1 2 :=
    step 283 (.MULH .x28 .x1 .x29) (by decide) rfl rfl rfl
      (timesHigh h1 h29 (decodeEntry h 1 0) (decodeTriple h 1 3 4)) rfl
  let s285 := (s284.setReg .x27 (low t20)).setPC 0x1474
  have r284 : GuardedRuns (regions 5) program s284 s285 1 2 :=
    step 284 (.MUL .x27 .x1 .x29) (by decide) rfl rfl rfl
      (mulStep h1 h29) rfl
  let t21 := (B 1 1) * (triple B 0 3 4)
  let s286 := (s285.setReg .x16 (high t21)).setPC 0x1478
  have r285 : GuardedRuns (regions 5) program s285 s286 1 2 :=
    step 285 (.MULH .x16 .x2 .x21) (by decide) rfl rfl rfl
      (timesHigh h2 h21 (decodeEntry h 1 1) (decodeTriple h 0 3 4)) rfl
  let s287 := (s286.setReg .x10 (low t21)).setPC 0x147c
  have r286 : GuardedRuns (regions 5) program s286 s287 1 2 :=
    step 286 (.MUL .x10 .x2 .x21) (by decide) rfl rfl rfl
      (mulStep h2 h21) rfl
  let m21 := t20 - t21
  let s288 := (s287.setReg .x31 (carry (low t20) (low t21))).setPC 0x1480
  have r287 : GuardedRuns (regions 5) program s287 s288 1 1 :=
    step 287 (.SLTU .x31 .x27 .x10) (by decide) rfl rfl rfl rfl rfl
  let s289 := (s288.setReg .x27 (low m21)).setPC 0x1484
  have r288 : GuardedRuns (regions 5) program s288 s289 1 1 :=
    step 288 (.SUB .x27 .x27 .x10) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let s290 := (s289.setReg .x28 (high t20 - high t21)).setPC 0x1488
  have r289 : GuardedRuns (regions 5) program s289 s290 1 1 :=
    step 289 (.SUB .x28 .x28 .x16) (by decide) rfl rfl rfl rfl rfl
  let s291 := (s290.setReg .x28 (high m21)).setPC 0x148c
  have r290 : GuardedRuns (regions 5) program s290 s291 1 1 :=
    step 290 (.SUB .x28 .x28 .x31) (by decide) rfl rfl rfl
      (minus (subHigh t20 t21)) rfl
  let t22 := (B 1 3) * (triple B 0 1 4)
  let s292 := (s291.setReg .x16 (high t22)).setPC 0x1490
  have r291 : GuardedRuns (regions 5) program s291 s292 1 2 :=
    step 291 (.MULH .x16 .x4 .x9) (by decide) rfl rfl rfl
      (timesHigh h4 h9 (decodeEntry h 1 3) (decodeTriple h 0 1 4)) rfl
  let s293 := (s292.setReg .x10 (low t22)).setPC 0x1494
  have r292 : GuardedRuns (regions 5) program s292 s293 1 2 :=
    step 292 (.MUL .x10 .x4 .x9) (by decide) rfl rfl rfl
      (mulStep h4 h9) rfl
  let m22 := m21 + t22
  let s294 := (s293.setReg .x27 (low m22)).setPC 0x1498
  have r293 : GuardedRuns (regions 5) program s293 s294 1 1 :=
    step 293 (.ADD .x27 .x27 .x10) (by decide) rfl rfl rfl
      (addStep rfl rfl) rfl
  let s295 := (s294.setReg .x31 (carry (low m22) (low t22))).setPC 0x149c
  have r294 : GuardedRuns (regions 5) program s294 s295 1 1 :=
    step 294 (.SLTU .x31 .x27 .x10) (by decide) rfl rfl rfl rfl rfl
  let s296 := (s295.setReg .x28 (high m21 + high t22)).setPC 0x14a0
  have r295 : GuardedRuns (regions 5) program s295 s296 1 1 :=
    step 295 (.ADD .x28 .x28 .x16) (by decide) rfl rfl rfl rfl rfl
  let s297 := (s296.setReg .x28 (high m22)).setPC 0x14a4
  have r296 : GuardedRuns (regions 5) program s296 s297 1 1 :=
    step 296 (.ADD .x28 .x28 .x31) (by decide) rfl rfl rfl
      (plus (addHigh m21 t22)) rfl
  let t23 := (B 1 4) * (triple B 0 1 3)
  let s298 := (s297.setReg .x16 (high t23)).setPC 0x14a8
  have r297 : GuardedRuns (regions 5) program s297 s298 1 2 :=
    step 297 (.MULH .x16 .x5 .x8) (by decide) rfl rfl rfl
      (timesHigh h5 h8 (decodeEntry h 1 4) (decodeTriple h 0 1 3)) rfl
  let s299 := (s298.setReg .x10 (low t23)).setPC 0x14ac
  have r298 : GuardedRuns (regions 5) program s298 s299 1 2 :=
    step 298 (.MUL .x10 .x5 .x8) (by decide) rfl rfl rfl
      (mulStep h5 h8) rfl
  let m23 := m22 - t23
  let s300 := (s299.setReg .x31 (carry (low m22) (low t23))).setPC 0x14b0
  have r299 : GuardedRuns (regions 5) program s299 s300 1 1 :=
    step 299 (.SLTU .x31 .x27 .x10) (by decide) rfl rfl rfl rfl rfl
  let s301 := (s300.setReg .x27 (low m23)).setPC 0x14b4
  have r300 : GuardedRuns (regions 5) program s300 s301 1 1 :=
    step 300 (.SUB .x27 .x27 .x10) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let s302 := (s301.setReg .x28 (high m22 - high t23)).setPC 0x14b8
  have r301 : GuardedRuns (regions 5) program s301 s302 1 1 :=
    step 301 (.SUB .x28 .x28 .x16) (by decide) rfl rfl rfl rfl rfl
  let s303 := (s302.setReg .x28 (high m23)).setPC 0x14bc
  have r302 : GuardedRuns (regions 5) program s302 s303 1 1 :=
    step 302 (.SUB .x28 .x28 .x31) (by decide) rfl rfl rfl
      (minus (subHigh m22 t23)) rfl
  let term2 := (B 0 2) * m23
  let s304 := (s303.setReg .x16 (rv64_mulhsu (low (B 0 2)) (low m23))).setPC 0x14c0
  have r303 : GuardedRuns (regions 5) program s303 s304 1 2 :=
    step 303 (.MULHSU .x16 .x13 .x27) (by decide) rfl rfl rfl
      (by change some ((s303.setReg .x16 (rv64_mulhsu (s231.getReg .x13) (low m23))).setPC (s303.pc + 4)) = _; rw [h13]; rfl) rfl
  let s305 := (s304.setReg .x31 (low (B 0 2) * high m23)).setPC 0x14c4
  have r304 : GuardedRuns (regions 5) program s304 s305 1 2 :=
    step 304 (.MUL .x31 .x13 .x28) (by decide) rfl rfl rfl
      (by change some ((s304.setReg .x31 (s231.getReg .x13 * high m23)).setPC (s304.pc + 4)) = _; rw [h13]; rfl) rfl
  let s306 := (s305.setReg .x16 (high term2)).setPC 0x14c8
  have r305 : GuardedRuns (regions 5) program s305 s306 1 1 :=
    step 305 (.ADD .x16 .x16 .x31) (by decide) rfl rfl rfl
      (plus (mixedHigh (decodeEntry h 0 2) m23)) rfl
  let s307 := (s306.setReg .x10 (low term2)).setPC 0x14cc
  have r306 : GuardedRuns (regions 5) program s306 s307 1 2 :=
    step 306 (.MUL .x10 .x13 .x27) (by decide) rfl rfl rfl
      (mulStep h13 rfl) rfl
  let det2 := det1 + term2
  let s308 := (s307.setReg .x25 (low det2)).setPC 0x14d0
  have r307 : GuardedRuns (regions 5) program s307 s308 1 1 :=
    step 307 (.ADD .x25 .x25 .x10) (by decide) rfl rfl rfl
      (addStep rfl rfl) rfl
  let s309 := (s308.setReg .x31 (carry (low det2) (low term2))).setPC 0x14d4
  have r308 : GuardedRuns (regions 5) program s308 s309 1 1 :=
    step 308 (.SLTU .x31 .x25 .x10) (by decide) rfl rfl rfl rfl rfl
  let s310 := (s309.setReg .x26 (high det1 + high term2)).setPC 0x14d8
  have r309 : GuardedRuns (regions 5) program s309 s310 1 1 :=
    step 309 (.ADD .x26 .x26 .x16) (by decide) rfl rfl rfl rfl rfl
  let s311 := (s310.setReg .x26 (high det2)).setPC 0x14dc
  have r310 : GuardedRuns (regions 5) program s310 s311 1 1 :=
    step 310 (.ADD .x26 .x26 .x31) (by decide) rfl rfl rfl
      (plus (addHigh det1 term2)) rfl

  -- Signed cofactor for column 3.
  let t30 := (B 1 1) * (triple B 0 2 4)
  let s312 := (s311.setReg .x28 (high t30)).setPC 0x14e0
  have r311 : GuardedRuns (regions 5) program s311 s312 1 2 :=
    step 311 (.MULH .x28 .x2 .x20) (by decide) rfl rfl rfl
      (timesHigh h2 h20 (decodeEntry h 1 1) (decodeTriple h 0 2 4)) rfl
  let s313 := (s312.setReg .x27 (low t30)).setPC 0x14e4
  have r312 : GuardedRuns (regions 5) program s312 s313 1 2 :=
    step 312 (.MUL .x27 .x2 .x20) (by decide) rfl rfl rfl
      (mulStep h2 h20) rfl
  let t31 := (B 1 0) * (triple B 1 2 4)
  let s314 := (s313.setReg .x16 (high t31)).setPC 0x14e8
  have r313 : GuardedRuns (regions 5) program s313 s314 1 2 :=
    step 313 (.MULH .x16 .x1 .x23) (by decide) rfl rfl rfl
      (timesHigh h1 h23 (decodeEntry h 1 0) (decodeTriple h 1 2 4)) rfl
  let s315 := (s314.setReg .x10 (low t31)).setPC 0x14ec
  have r314 : GuardedRuns (regions 5) program s314 s315 1 2 :=
    step 314 (.MUL .x10 .x1 .x23) (by decide) rfl rfl rfl
      (mulStep h1 h23) rfl
  let m31 := t30 - t31
  let s316 := (s315.setReg .x31 (carry (low t30) (low t31))).setPC 0x14f0
  have r315 : GuardedRuns (regions 5) program s315 s316 1 1 :=
    step 315 (.SLTU .x31 .x27 .x10) (by decide) rfl rfl rfl rfl rfl
  let s317 := (s316.setReg .x27 (low m31)).setPC 0x14f4
  have r316 : GuardedRuns (regions 5) program s316 s317 1 1 :=
    step 316 (.SUB .x27 .x27 .x10) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let s318 := (s317.setReg .x28 (high t30 - high t31)).setPC 0x14f8
  have r317 : GuardedRuns (regions 5) program s317 s318 1 1 :=
    step 317 (.SUB .x28 .x28 .x16) (by decide) rfl rfl rfl rfl rfl
  let s319 := (s318.setReg .x28 (high m31)).setPC 0x14fc
  have r318 : GuardedRuns (regions 5) program s318 s319 1 1 :=
    step 318 (.SUB .x28 .x28 .x31) (by decide) rfl rfl rfl
      (minus (subHigh t30 t31)) rfl
  let t32 := (B 1 4) * (triple B 0 1 2)
  let s320 := (s319.setReg .x16 (high t32)).setPC 0x1500
  have r319 : GuardedRuns (regions 5) program s319 s320 1 2 :=
    step 319 (.MULH .x16 .x5 .x7) (by decide) rfl rfl rfl
      (timesHigh h5 h7 (decodeEntry h 1 4) (decodeTriple h 0 1 2)) rfl
  let s321 := (s320.setReg .x10 (low t32)).setPC 0x1504
  have r320 : GuardedRuns (regions 5) program s320 s321 1 2 :=
    step 320 (.MUL .x10 .x5 .x7) (by decide) rfl rfl rfl
      (mulStep h5 h7) rfl
  let m32 := m31 + t32
  let s322 := (s321.setReg .x27 (low m32)).setPC 0x1508
  have r321 : GuardedRuns (regions 5) program s321 s322 1 1 :=
    step 321 (.ADD .x27 .x27 .x10) (by decide) rfl rfl rfl
      (addStep rfl rfl) rfl
  let s323 := (s322.setReg .x31 (carry (low m32) (low t32))).setPC 0x150c
  have r322 : GuardedRuns (regions 5) program s322 s323 1 1 :=
    step 322 (.SLTU .x31 .x27 .x10) (by decide) rfl rfl rfl rfl rfl
  let s324 := (s323.setReg .x28 (high m31 + high t32)).setPC 0x1510
  have r323 : GuardedRuns (regions 5) program s323 s324 1 1 :=
    step 323 (.ADD .x28 .x28 .x16) (by decide) rfl rfl rfl rfl rfl
  let s325 := (s324.setReg .x28 (high m32)).setPC 0x1514
  have r324 : GuardedRuns (regions 5) program s324 s325 1 1 :=
    step 324 (.ADD .x28 .x28 .x31) (by decide) rfl rfl rfl
      (plus (addHigh m31 t32)) rfl
  let t33 := (B 1 2) * (triple B 0 1 4)
  let s326 := (s325.setReg .x16 (high t33)).setPC 0x1518
  have r325 : GuardedRuns (regions 5) program s325 s326 1 2 :=
    step 325 (.MULH .x16 .x3 .x9) (by decide) rfl rfl rfl
      (timesHigh h3 h9 (decodeEntry h 1 2) (decodeTriple h 0 1 4)) rfl
  let s327 := (s326.setReg .x10 (low t33)).setPC 0x151c
  have r326 : GuardedRuns (regions 5) program s326 s327 1 2 :=
    step 326 (.MUL .x10 .x3 .x9) (by decide) rfl rfl rfl
      (mulStep h3 h9) rfl
  let m33 := m32 - t33
  let s328 := (s327.setReg .x31 (carry (low m32) (low t33))).setPC 0x1520
  have r327 : GuardedRuns (regions 5) program s327 s328 1 1 :=
    step 327 (.SLTU .x31 .x27 .x10) (by decide) rfl rfl rfl rfl rfl
  let s329 := (s328.setReg .x27 (low m33)).setPC 0x1524
  have r328 : GuardedRuns (regions 5) program s328 s329 1 1 :=
    step 328 (.SUB .x27 .x27 .x10) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let s330 := (s329.setReg .x28 (high m32 - high t33)).setPC 0x1528
  have r329 : GuardedRuns (regions 5) program s329 s330 1 1 :=
    step 329 (.SUB .x28 .x28 .x16) (by decide) rfl rfl rfl rfl rfl
  let s331 := (s330.setReg .x28 (high m33)).setPC 0x152c
  have r330 : GuardedRuns (regions 5) program s330 s331 1 1 :=
    step 330 (.SUB .x28 .x28 .x31) (by decide) rfl rfl rfl
      (minus (subHigh m32 t33)) rfl
  let term3 := (B 0 3) * m33
  let s332 := (s331.setReg .x16 (rv64_mulhsu (low (B 0 3)) (low m33))).setPC 0x1530
  have r331 : GuardedRuns (regions 5) program s331 s332 1 2 :=
    step 331 (.MULHSU .x16 .x14 .x27) (by decide) rfl rfl rfl
      (by change some ((s331.setReg .x16 (rv64_mulhsu (s231.getReg .x14) (low m33))).setPC (s331.pc + 4)) = _; rw [h14]; rfl) rfl
  let s333 := (s332.setReg .x31 (low (B 0 3) * high m33)).setPC 0x1534
  have r332 : GuardedRuns (regions 5) program s332 s333 1 2 :=
    step 332 (.MUL .x31 .x14 .x28) (by decide) rfl rfl rfl
      (by change some ((s332.setReg .x31 (s231.getReg .x14 * high m33)).setPC (s332.pc + 4)) = _; rw [h14]; rfl) rfl
  let s334 := (s333.setReg .x16 (high term3)).setPC 0x1538
  have r333 : GuardedRuns (regions 5) program s333 s334 1 1 :=
    step 333 (.ADD .x16 .x16 .x31) (by decide) rfl rfl rfl
      (plus (mixedHigh (decodeEntry h 0 3) m33)) rfl
  let s335 := (s334.setReg .x10 (low term3)).setPC 0x153c
  have r334 : GuardedRuns (regions 5) program s334 s335 1 2 :=
    step 334 (.MUL .x10 .x14 .x27) (by decide) rfl rfl rfl
      (mulStep h14 rfl) rfl
  let det3 := det2 + term3
  let s336 := (s335.setReg .x25 (low det3)).setPC 0x1540
  have r335 : GuardedRuns (regions 5) program s335 s336 1 1 :=
    step 335 (.ADD .x25 .x25 .x10) (by decide) rfl rfl rfl
      (addStep rfl rfl) rfl
  let s337 := (s336.setReg .x31 (carry (low det3) (low term3))).setPC 0x1544
  have r336 : GuardedRuns (regions 5) program s336 s337 1 1 :=
    step 336 (.SLTU .x31 .x25 .x10) (by decide) rfl rfl rfl rfl rfl
  let s338 := (s337.setReg .x26 (high det2 + high term3)).setPC 0x1548
  have r337 : GuardedRuns (regions 5) program s337 s338 1 1 :=
    step 337 (.ADD .x26 .x26 .x16) (by decide) rfl rfl rfl rfl rfl
  let s339 := (s338.setReg .x26 (high det3)).setPC 0x154c
  have r338 : GuardedRuns (regions 5) program s338 s339 1 1 :=
    step 338 (.ADD .x26 .x26 .x31) (by decide) rfl rfl rfl
      (plus (addHigh det2 term3)) rfl

  -- Signed cofactor for column 4.
  let t40 := (B 1 0) * (triple B 1 2 3)
  let s340 := (s339.setReg .x28 (high t40)).setPC 0x1550
  have r339 : GuardedRuns (regions 5) program s339 s340 1 2 :=
    step 339 (.MULH .x28 .x1 .x22) (by decide) rfl rfl rfl
      (timesHigh h1 h22 (decodeEntry h 1 0) (decodeTriple h 1 2 3)) rfl
  let s341 := (s340.setReg .x27 (low t40)).setPC 0x1554
  have r340 : GuardedRuns (regions 5) program s340 s341 1 2 :=
    step 340 (.MUL .x27 .x1 .x22) (by decide) rfl rfl rfl
      (mulStep h1 h22) rfl
  let t41 := (B 1 1) * (triple B 0 2 3)
  let s342 := (s341.setReg .x16 (high t41)).setPC 0x1558
  have r341 : GuardedRuns (regions 5) program s341 s342 1 2 :=
    step 341 (.MULH .x16 .x2 .x17) (by decide) rfl rfl rfl
      (timesHigh h2 h17 (decodeEntry h 1 1) (decodeTriple h 0 2 3)) rfl
  let s343 := (s342.setReg .x10 (low t41)).setPC 0x155c
  have r342 : GuardedRuns (regions 5) program s342 s343 1 2 :=
    step 342 (.MUL .x10 .x2 .x17) (by decide) rfl rfl rfl
      (mulStep h2 h17) rfl
  let m41 := t40 - t41
  let s344 := (s343.setReg .x31 (carry (low t40) (low t41))).setPC 0x1560
  have r343 : GuardedRuns (regions 5) program s343 s344 1 1 :=
    step 343 (.SLTU .x31 .x27 .x10) (by decide) rfl rfl rfl rfl rfl
  let s345 := (s344.setReg .x27 (low m41)).setPC 0x1564
  have r344 : GuardedRuns (regions 5) program s344 s345 1 1 :=
    step 344 (.SUB .x27 .x27 .x10) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let s346 := (s345.setReg .x28 (high t40 - high t41)).setPC 0x1568
  have r345 : GuardedRuns (regions 5) program s345 s346 1 1 :=
    step 345 (.SUB .x28 .x28 .x16) (by decide) rfl rfl rfl rfl rfl
  let s347 := (s346.setReg .x28 (high m41)).setPC 0x156c
  have r346 : GuardedRuns (regions 5) program s346 s347 1 1 :=
    step 346 (.SUB .x28 .x28 .x31) (by decide) rfl rfl rfl
      (minus (subHigh t40 t41)) rfl
  let t42 := (B 1 2) * (triple B 0 1 3)
  let s348 := (s347.setReg .x16 (high t42)).setPC 0x1570
  have r347 : GuardedRuns (regions 5) program s347 s348 1 2 :=
    step 347 (.MULH .x16 .x3 .x8) (by decide) rfl rfl rfl
      (timesHigh h3 h8 (decodeEntry h 1 2) (decodeTriple h 0 1 3)) rfl
  let s349 := (s348.setReg .x10 (low t42)).setPC 0x1574
  have r348 : GuardedRuns (regions 5) program s348 s349 1 2 :=
    step 348 (.MUL .x10 .x3 .x8) (by decide) rfl rfl rfl
      (mulStep h3 h8) rfl
  let m42 := m41 + t42
  let s350 := (s349.setReg .x27 (low m42)).setPC 0x1578
  have r349 : GuardedRuns (regions 5) program s349 s350 1 1 :=
    step 349 (.ADD .x27 .x27 .x10) (by decide) rfl rfl rfl
      (addStep rfl rfl) rfl
  let s351 := (s350.setReg .x31 (carry (low m42) (low t42))).setPC 0x157c
  have r350 : GuardedRuns (regions 5) program s350 s351 1 1 :=
    step 350 (.SLTU .x31 .x27 .x10) (by decide) rfl rfl rfl rfl rfl
  let s352 := (s351.setReg .x28 (high m41 + high t42)).setPC 0x1580
  have r351 : GuardedRuns (regions 5) program s351 s352 1 1 :=
    step 351 (.ADD .x28 .x28 .x16) (by decide) rfl rfl rfl rfl rfl
  let s353 := (s352.setReg .x28 (high m42)).setPC 0x1584
  have r352 : GuardedRuns (regions 5) program s352 s353 1 1 :=
    step 352 (.ADD .x28 .x28 .x31) (by decide) rfl rfl rfl
      (plus (addHigh m41 t42)) rfl
  let t43 := (B 1 3) * (triple B 0 1 2)
  let s354 := (s353.setReg .x16 (high t43)).setPC 0x1588
  have r353 : GuardedRuns (regions 5) program s353 s354 1 2 :=
    step 353 (.MULH .x16 .x4 .x7) (by decide) rfl rfl rfl
      (timesHigh h4 h7 (decodeEntry h 1 3) (decodeTriple h 0 1 2)) rfl
  let s355 := (s354.setReg .x10 (low t43)).setPC 0x158c
  have r354 : GuardedRuns (regions 5) program s354 s355 1 2 :=
    step 354 (.MUL .x10 .x4 .x7) (by decide) rfl rfl rfl
      (mulStep h4 h7) rfl
  let m43 := m42 - t43
  let s356 := (s355.setReg .x31 (carry (low m42) (low t43))).setPC 0x1590
  have r355 : GuardedRuns (regions 5) program s355 s356 1 1 :=
    step 355 (.SLTU .x31 .x27 .x10) (by decide) rfl rfl rfl rfl rfl
  let s357 := (s356.setReg .x27 (low m43)).setPC 0x1594
  have r356 : GuardedRuns (regions 5) program s356 s357 1 1 :=
    step 356 (.SUB .x27 .x27 .x10) (by decide) rfl rfl rfl
      (subStep rfl rfl) rfl
  let s358 := (s357.setReg .x28 (high m42 - high t43)).setPC 0x1598
  have r357 : GuardedRuns (regions 5) program s357 s358 1 1 :=
    step 357 (.SUB .x28 .x28 .x16) (by decide) rfl rfl rfl rfl rfl
  let s359 := (s358.setReg .x28 (high m43)).setPC 0x159c
  have r358 : GuardedRuns (regions 5) program s358 s359 1 1 :=
    step 358 (.SUB .x28 .x28 .x31) (by decide) rfl rfl rfl
      (minus (subHigh m42 t43)) rfl
  let term4 := (B 0 4) * m43
  let s360 := (s359.setReg .x16 (rv64_mulhsu (low (B 0 4)) (low m43))).setPC 0x15a0
  have r359 : GuardedRuns (regions 5) program s359 s360 1 2 :=
    step 359 (.MULHSU .x16 .x15 .x27) (by decide) rfl rfl rfl
      (by change some ((s359.setReg .x16 (rv64_mulhsu (s231.getReg .x15) (low m43))).setPC (s359.pc + 4)) = _; rw [h15]; rfl) rfl
  let s361 := (s360.setReg .x31 (low (B 0 4) * high m43)).setPC 0x15a4
  have r360 : GuardedRuns (regions 5) program s360 s361 1 2 :=
    step 360 (.MUL .x31 .x15 .x28) (by decide) rfl rfl rfl
      (by change some ((s360.setReg .x31 (s231.getReg .x15 * high m43)).setPC (s360.pc + 4)) = _; rw [h15]; rfl) rfl
  let s362 := (s361.setReg .x16 (high term4)).setPC 0x15a8
  have r361 : GuardedRuns (regions 5) program s361 s362 1 1 :=
    step 361 (.ADD .x16 .x16 .x31) (by decide) rfl rfl rfl
      (plus (mixedHigh (decodeEntry h 0 4) m43)) rfl
  let s363 := (s362.setReg .x10 (low term4)).setPC 0x15ac
  have r362 : GuardedRuns (regions 5) program s362 s363 1 2 :=
    step 362 (.MUL .x10 .x15 .x27) (by decide) rfl rfl rfl
      (mulStep h15 rfl) rfl
  let det4 := det3 + term4
  let s364 := (s363.setReg .x20 (low det4)).setPC 0x15b0
  have r363 : GuardedRuns (regions 5) program s363 s364 1 1 :=
    step 363 (.ADD .x20 .x25 .x10) (by decide) rfl rfl rfl
      (addStep rfl rfl) rfl
  let s365 := (s364.setReg .x31 (carry (low det4) (low term4))).setPC 0x15b4
  have r364 : GuardedRuns (regions 5) program s364 s365 1 1 :=
    step 364 (.SLTU .x31 .x20 .x10) (by decide) rfl rfl rfl rfl rfl
  let s366 := (s365.setReg .x26 (high det3 + high term4)).setPC 0x15b8
  have r365 : GuardedRuns (regions 5) program s365 s366 1 1 :=
    step 365 (.ADD .x26 .x26 .x16) (by decide) rfl rfl rfl rfl rfl
  let s367 := (s366.setReg .x26 (high det4)).setPC 0x15bc
  have r366 : GuardedRuns (regions 5) program s366 s367 1 1 :=
    step 366 (.ADD .x26 .x26 .x31) (by decide) rfl rfl rfl
      (plus (addHigh det3 term4)) rfl
  have block := first
      |>.thenDo r231 |>.thenDo r232 |>.thenDo r233 |>.thenDo r234 |>.thenDo r235
      |>.thenDo r236 |>.thenDo r237 |>.thenDo r238 |>.thenDo r239 |>.thenDo r240
      |>.thenDo r241 |>.thenDo r242 |>.thenDo r243 |>.thenDo r244 |>.thenDo r245
      |>.thenDo r246 |>.thenDo r247 |>.thenDo r248 |>.thenDo r249 |>.thenDo r250
      |>.thenDo r251 |>.thenDo r252 |>.thenDo r253 |>.thenDo r254 |>.thenDo r255
      |>.thenDo r256 |>.thenDo r257 |>.thenDo r258 |>.thenDo r259 |>.thenDo r260
      |>.thenDo r261 |>.thenDo r262 |>.thenDo r263 |>.thenDo r264 |>.thenDo r265
      |>.thenDo r266 |>.thenDo r267 |>.thenDo r268 |>.thenDo r269 |>.thenDo r270
      |>.thenDo r271 |>.thenDo r272 |>.thenDo r273 |>.thenDo r274 |>.thenDo r275
      |>.thenDo r276 |>.thenDo r277 |>.thenDo r278 |>.thenDo r279 |>.thenDo r280
      |>.thenDo r281 |>.thenDo r282 |>.thenDo r283 |>.thenDo r284 |>.thenDo r285
      |>.thenDo r286 |>.thenDo r287 |>.thenDo r288 |>.thenDo r289 |>.thenDo r290
      |>.thenDo r291 |>.thenDo r292 |>.thenDo r293 |>.thenDo r294 |>.thenDo r295
      |>.thenDo r296 |>.thenDo r297 |>.thenDo r298 |>.thenDo r299 |>.thenDo r300
      |>.thenDo r301 |>.thenDo r302 |>.thenDo r303 |>.thenDo r304 |>.thenDo r305
      |>.thenDo r306 |>.thenDo r307 |>.thenDo r308 |>.thenDo r309 |>.thenDo r310
      |>.thenDo r311 |>.thenDo r312 |>.thenDo r313 |>.thenDo r314 |>.thenDo r315
      |>.thenDo r316 |>.thenDo r317 |>.thenDo r318 |>.thenDo r319 |>.thenDo r320
      |>.thenDo r321 |>.thenDo r322 |>.thenDo r323 |>.thenDo r324 |>.thenDo r325
      |>.thenDo r326 |>.thenDo r327 |>.thenDo r328 |>.thenDo r329 |>.thenDo r330
      |>.thenDo r331 |>.thenDo r332 |>.thenDo r333 |>.thenDo r334 |>.thenDo r335
      |>.thenDo r336 |>.thenDo r337 |>.thenDo r338 |>.thenDo r339 |>.thenDo r340
      |>.thenDo r341 |>.thenDo r342 |>.thenDo r343 |>.thenDo r344 |>.thenDo r345
      |>.thenDo r346 |>.thenDo r347 |>.thenDo r348 |>.thenDo r349 |>.thenDo r350
      |>.thenDo r351 |>.thenDo r352 |>.thenDo r353 |>.thenDo r354 |>.thenDo r355
      |>.thenDo r356 |>.thenDo r357 |>.thenDo r358 |>.thenDo r359 |>.thenDo r360
      |>.thenDo r361 |>.thenDo r362 |>.thenDo r363 |>.thenDo r364 |>.thenDo r365
      |>.thenDo r366
  have det : det4 = B.det := by
    rw [expansion5, signed4_0, signed4_1, signed4_2, signed4_3, signed4_4]
  exact ⟨s367, block, rfl, mem, base, h6, h1, h18, h24, h19,
    congrArg low det, congrArg high det⟩

end HermiteSVP.Cramer
