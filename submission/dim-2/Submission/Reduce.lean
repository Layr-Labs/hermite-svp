import Submission.Bits
import Submission.Input

/-!
# Machine-level proof of the two-dimensional reduction loop
-/

set_option maxRecDepth 8000

namespace HermiteSVP.GaussReduce

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.Gauss

attribute [local simp] MachineState.getReg_setReg_ne MachineState.getReg_setReg_eq

private abbrev word := BitVec.ofNat 64
private abbrev val := BitVec.ofInt 64

/-- The submitted image: 55 RV64IM instructions, no embedded data. -/
def image : Image := ⟨[
  0x00853083, 0x00100293, 0x00561863, 0x0015b023, 0x00000513, 0x00000073,
  0x01853183, 0x01053203, 0x02053303, 0x02608fb3, 0x02418433, 0x408f8fb3,
  0x000fd463, 0x41f00fb3, 0x000404b7, 0xfc748493, 0x03f48eb3, 0x00037f37,
  0x69ef0f13, 0x000809b7, 0x021083b3, 0x02318433, 0x008383b3, 0x027f0fb3,
  0x07fed463, 0x02408fb3, 0x02618433, 0x008f8fb3, 0x007384b3, 0x01ff8a33,
  0x007a0a33, 0x03348433, 0x008a0a33, 0x029a5933, 0x41390933, 0x02190433,
  0x40820233, 0x02390433, 0x40830333, 0x02420e33, 0x02630433, 0x008e0e33,
  0x00008413, 0x00020093, 0x00040213, 0x00018413, 0x00030193, 0x00040313,
  0x000e0393, 0xf8000ce3, 0x0015b023, 0x0035b423, 0x00000513, 0x00100293,
  0x00000073], []⟩

/-- State at the head of the reduction loop. `ob` is the output base, `d` the
absolute determinant, `(x₁,y₁)` the current short vector and `(x₂,y₂)` its
partner. -/
structure AtLoop (ob : Nat) (x₁ y₁ x₂ y₂ d : Int) (s : State) : Prop where
  pc : s.pc = word (4096 + 4 * 23)
  r1 : s.getReg .x1 = val x₁
  r3 : s.getReg .x3 = val y₁
  r4 : s.getReg .x4 = val x₂
  r6 : s.getReg .x6 = val y₂
  r7 : s.getReg .x7 = val (x₁ * x₁ + y₁ * y₁)
  r11 : s.getReg .x11 = word ob
  r19 : s.getReg .x19 = val 524288
  r29 : s.getReg .x29 = val (pNum * d)
  r30 : s.getReg .x30 = val qDen

@[simp] theorem signExtend12_zero : signExtend12 0#12 = 0#64 := rfl

/-- One trip through the reduction loop: 38 cycles, and the pair is replaced by
`(b₂ - μ b₁, b₁)` for a `μ` that makes the new inner product small. -/
private theorem body_step {ob : Nat} {x₁ y₁ x₂ y₂ d : Int} {u0 : State}
    {regions : MemoryRegions} (inv : AtLoop ob x₁ y₁ x₂ y₂ d u0)
    (hd : 0 < d) (hdsq : d * d = (x₁ * y₂ - y₁ * x₂) * (x₁ * y₂ - y₁ * x₂))
    (hn1pos : 0 < x₁ * x₁ + y₁ * y₁)
    (hn1 : x₁ * x₁ + y₁ * y₁ ≤ 34359738368)
    (hn2 : x₂ * x₂ + y₂ * y₂ ≤ 34359738368)
    (hfail : pNum * d < qDen * (x₁ * x₁ + y₁ * y₁)) :
    ∃ μ : Int, ∃ f : State,
      GuardedRuns regions image u0 f 27 38 ∧
      AtLoop ob (x₂ - μ * x₁) (y₂ - μ * y₁) x₁ y₁ d f ∧
      2 * (x₁ * x₂ + y₁ * y₂ - μ * (x₁ * x₁ + y₁ * y₁)) ≤ x₁ * x₁ + y₁ * y₁ ∧
      -(x₁ * x₁ + y₁ * y₁) ≤ 2 * (x₁ * x₂ + y₁ * y₂ - μ * (x₁ * x₁ + y₁ * y₁)) := by
  have hp : pNum = 262087 := rfl
  have hq : qDen = 226974 := rfl
  have hn2nn : 0 ≤ x₂ * x₂ + y₂ * y₂ := by
    have h1 := mul_self_nonneg x₂; have h2 := mul_self_nonneg y₂; omega
  -- Lagrange's identity pins the inner product and the determinant
  have hlag : (x₁ * x₁ + y₁ * y₁) * (x₂ * x₂ + y₂ * y₂)
      = (x₁ * x₂ + y₁ * y₂) * (x₁ * x₂ + y₁ * y₂) + d * d := by
    rw [hdsq]; nlinarith [lagrange x₁ y₁ x₂ y₂]
  have hip2 : (x₁ * x₂ + y₁ * y₂) * (x₁ * x₂ + y₁ * y₂)
      ≤ (x₁ * x₁ + y₁ * y₁) * (x₂ * x₂ + y₂ * y₂) := by nlinarith [mul_self_nonneg d]
  have hdd : d * d ≤ (x₁ * x₁ + y₁ * y₁) * (x₂ * x₂ + y₂ * y₂) := by
    nlinarith [mul_self_nonneg (x₁ * x₂ + y₁ * y₂)]
  have hdle : d ≤ 34359738368 := le_of_sq_le hd.le (by norm_num) (by nlinarith)
  -- the dividend is nonnegative and small
  have hipbnd := abs_bound (a := 2 * (x₁ * x₂ + y₁ * y₂))
      (b := 1048576 * (x₁ * x₁ + y₁ * y₁)) (by linarith) (by nlinarith)
  have hUnn : 0 ≤ ((x₁ * x₂ + y₁ * y₂) + (x₁ * x₂ + y₁ * y₂) + (x₁ * x₁ + y₁ * y₁))
      + ((x₁ * x₁ + y₁ * y₁) + (x₁ * x₁ + y₁ * y₁)) * 524288 := by linarith [hipbnd.1]
  have hUlt : ((x₁ * x₂ + y₁ * y₂) + (x₁ * x₂ + y₁ * y₂) + (x₁ * x₁ + y₁ * y₁))
      + ((x₁ * x₁ + y₁ * y₁) + (x₁ * x₁ + y₁ * y₁)) * 524288 < 9223372036854775808 := by
    nlinarith [hipbnd.2]
  have hDpos : (0:Int) < (x₁ * x₁ + y₁ * y₁) + (x₁ * x₁ + y₁ * y₁) := by linarith
  have hDlt : (x₁ * x₁ + y₁ * y₁) + (x₁ * x₁ + y₁ * y₁) < 9223372036854775808 := by linarith
  let u1 : State := execInstrBr u0 (.MUL .x31 .x30 .x7)
  let u2 : State := execInstrBr u1 (.BGE .x29 .x31 104)
  let u3 : State := execInstrBr u2 (.MUL .x31 .x1 .x4)
  let u4 : State := execInstrBr u3 (.MUL .x8 .x3 .x6)
  let u5 : State := execInstrBr u4 (.ADD .x31 .x31 .x8)
  let u6 : State := execInstrBr u5 (.ADD .x9 .x7 .x7)
  let u7 : State := execInstrBr u6 (.ADD .x20 .x31 .x31)
  let u8 : State := execInstrBr u7 (.ADD .x20 .x20 .x7)
  let u9 : State := execInstrBr u8 (.MUL .x8 .x9 .x19)
  let u10 : State := execInstrBr u9 (.ADD .x20 .x20 .x8)
  let u11 : State := execInstrBr u10 (.DIVU .x18 .x20 .x9)
  let u12 : State := execInstrBr u11 (.SUB .x18 .x18 .x19)
  let u13 : State := execInstrBr u12 (.MUL .x8 .x18 .x1)
  let u14 : State := execInstrBr u13 (.SUB .x4 .x4 .x8)
  let u15 : State := execInstrBr u14 (.MUL .x8 .x18 .x3)
  let u16 : State := execInstrBr u15 (.SUB .x6 .x6 .x8)
  let u17 : State := execInstrBr u16 (.MUL .x28 .x4 .x4)
  let u18 : State := execInstrBr u17 (.MUL .x8 .x6 .x6)
  let u19 : State := execInstrBr u18 (.ADD .x28 .x28 .x8)
  let u20 : State := execInstrBr u19 (.ADDI .x8 .x1 0)
  let u21 : State := execInstrBr u20 (.ADDI .x1 .x4 0)
  let u22 : State := execInstrBr u21 (.ADDI .x4 .x8 0)
  let u23 : State := execInstrBr u22 (.ADDI .x8 .x3 0)
  let u24 : State := execInstrBr u23 (.ADDI .x3 .x6 0)
  let u25 : State := execInstrBr u24 (.ADDI .x6 .x8 0)
  let u26 : State := execInstrBr u25 (.ADDI .x7 .x28 0)
  let u27 : State := execInstrBr u26 (.BEQ .x0 .x0 (-104))

  have e29 : u1.getReg .x29 = val (pNum * d) := by
    simp only [u1, execInstrBr]; simp [inv.r29]
  have e31 : u1.getReg .x31 = val (qDen * (x₁ * x₁ + y₁ * y₁)) := by
    simp only [u1, execInstrBr]; simp [inv.r7, inv.r30, BitVec.ofInt_mul, BitVec.ofInt_add]
  have hslt1 : BitVec.slt (u1.getReg .x29) (u1.getReg .x31) = true := by
    rw [e29, e31, slt_bridge (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)]
    simpa using hfail
  have q0 : u0.pc = word (4096 + 4 * 23) := inv.pc
  have q1 : u1.pc = word (4096 + 4 * 24) := by
    change u0.pc + 4 = _; rw [q0]; rfl
  have hu2 : u2 = u1.setPC (u1.pc + 4) := by
    show execInstrBr u1 (.BGE .x29 .x31 104) = _
    simp only [execInstrBr, hslt1, not_true_eq_false, if_false]
  have q2 : u2.pc = word (4096 + 4 * 25) := by
    rw [hu2]; change u1.pc + 4 = _; rw [q1]; rfl
  have q3 : u3.pc = word (4096 + 4 * 26) := by
    change u2.pc + 4 = _; rw [q2]; rfl
  have q4 : u4.pc = word (4096 + 4 * 27) := by
    change u3.pc + 4 = _; rw [q3]; rfl
  have q5 : u5.pc = word (4096 + 4 * 28) := by
    change u4.pc + 4 = _; rw [q4]; rfl
  have q6 : u6.pc = word (4096 + 4 * 29) := by
    change u5.pc + 4 = _; rw [q5]; rfl
  have q7 : u7.pc = word (4096 + 4 * 30) := by
    change u6.pc + 4 = _; rw [q6]; rfl
  have q8 : u8.pc = word (4096 + 4 * 31) := by
    change u7.pc + 4 = _; rw [q7]; rfl
  have q9 : u9.pc = word (4096 + 4 * 32) := by
    change u8.pc + 4 = _; rw [q8]; rfl
  have q10 : u10.pc = word (4096 + 4 * 33) := by
    change u9.pc + 4 = _; rw [q9]; rfl
  have q11 : u11.pc = word (4096 + 4 * 34) := by
    change u10.pc + 4 = _; rw [q10]; rfl
  have q12 : u12.pc = word (4096 + 4 * 35) := by
    change u11.pc + 4 = _; rw [q11]; rfl
  have q13 : u13.pc = word (4096 + 4 * 36) := by
    change u12.pc + 4 = _; rw [q12]; rfl
  have q14 : u14.pc = word (4096 + 4 * 37) := by
    change u13.pc + 4 = _; rw [q13]; rfl
  have q15 : u15.pc = word (4096 + 4 * 38) := by
    change u14.pc + 4 = _; rw [q14]; rfl
  have q16 : u16.pc = word (4096 + 4 * 39) := by
    change u15.pc + 4 = _; rw [q15]; rfl
  have q17 : u17.pc = word (4096 + 4 * 40) := by
    change u16.pc + 4 = _; rw [q16]; rfl
  have q18 : u18.pc = word (4096 + 4 * 41) := by
    change u17.pc + 4 = _; rw [q17]; rfl
  have q19 : u19.pc = word (4096 + 4 * 42) := by
    change u18.pc + 4 = _; rw [q18]; rfl
  have q20 : u20.pc = word (4096 + 4 * 43) := by
    change u19.pc + 4 = _; rw [q19]; rfl
  have q21 : u21.pc = word (4096 + 4 * 44) := by
    change u20.pc + 4 = _; rw [q20]; rfl
  have q22 : u22.pc = word (4096 + 4 * 45) := by
    change u21.pc + 4 = _; rw [q21]; rfl
  have q23 : u23.pc = word (4096 + 4 * 46) := by
    change u22.pc + 4 = _; rw [q22]; rfl
  have q24 : u24.pc = word (4096 + 4 * 47) := by
    change u23.pc + 4 = _; rw [q23]; rfl
  have q25 : u25.pc = word (4096 + 4 * 48) := by
    change u24.pc + 4 = _; rw [q24]; rfl
  have q26 : u26.pc = word (4096 + 4 * 49) := by
    change u25.pc + 4 = _; rw [q25]; rfl
  have hu27 : u27 = u26.setPC (u26.pc + signExtend13 (-104)) := by
    show execInstrBr u26 (.BEQ .x0 .x0 (-104)) = _
    simp only [execInstrBr, beq_self_eq_true, if_true]
  have q27 : u27.pc = word (4096 + 4 * 23) := by
    rw [hu27]; change u26.pc + signExtend13 (-104) = _; rw [q26]; rfl

  have g1 : GuardedRuns regions image u0 u1 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image u0 23 (.base (.MUL .x31 .x30 .x7))
      (by decide) q0 rfl) rfl rfl
  have g2 : GuardedRuns regions image u1 u2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u1 24 (.base (.BGE .x29 .x31 104))
      (by decide) q1 rfl) rfl rfl
  have g3 : GuardedRuns regions image u2 u3 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image u2 25 (.base (.MUL .x31 .x1 .x4))
      (by decide) q2 rfl) rfl rfl
  have g4 : GuardedRuns regions image u3 u4 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image u3 26 (.base (.MUL .x8 .x3 .x6))
      (by decide) q3 rfl) rfl rfl
  have g5 : GuardedRuns regions image u4 u5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u4 27 (.base (.ADD .x31 .x31 .x8))
      (by decide) q4 rfl) rfl rfl
  have g6 : GuardedRuns regions image u5 u6 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u5 28 (.base (.ADD .x9 .x7 .x7))
      (by decide) q5 rfl) rfl rfl
  have g7 : GuardedRuns regions image u6 u7 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u6 29 (.base (.ADD .x20 .x31 .x31))
      (by decide) q6 rfl) rfl rfl
  have g8 : GuardedRuns regions image u7 u8 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u7 30 (.base (.ADD .x20 .x20 .x7))
      (by decide) q7 rfl) rfl rfl
  have g9 : GuardedRuns regions image u8 u9 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image u8 31 (.base (.MUL .x8 .x9 .x19))
      (by decide) q8 rfl) rfl rfl
  have g10 : GuardedRuns regions image u9 u10 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u9 32 (.base (.ADD .x20 .x20 .x8))
      (by decide) q9 rfl) rfl rfl
  have g11 : GuardedRuns regions image u10 u11 1 4 :=
    GuardedRuns.ordinary (fetch_of_code image u10 33 (.base (.DIVU .x18 .x20 .x9))
      (by decide) q10 rfl) rfl rfl
  have g12 : GuardedRuns regions image u11 u12 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u11 34 (.base (.SUB .x18 .x18 .x19))
      (by decide) q11 rfl) rfl rfl
  have g13 : GuardedRuns regions image u12 u13 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image u12 35 (.base (.MUL .x8 .x18 .x1))
      (by decide) q12 rfl) rfl rfl
  have g14 : GuardedRuns regions image u13 u14 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u13 36 (.base (.SUB .x4 .x4 .x8))
      (by decide) q13 rfl) rfl rfl
  have g15 : GuardedRuns regions image u14 u15 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image u14 37 (.base (.MUL .x8 .x18 .x3))
      (by decide) q14 rfl) rfl rfl
  have g16 : GuardedRuns regions image u15 u16 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u15 38 (.base (.SUB .x6 .x6 .x8))
      (by decide) q15 rfl) rfl rfl
  have g17 : GuardedRuns regions image u16 u17 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image u16 39 (.base (.MUL .x28 .x4 .x4))
      (by decide) q16 rfl) rfl rfl
  have g18 : GuardedRuns regions image u17 u18 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image u17 40 (.base (.MUL .x8 .x6 .x6))
      (by decide) q17 rfl) rfl rfl
  have g19 : GuardedRuns regions image u18 u19 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u18 41 (.base (.ADD .x28 .x28 .x8))
      (by decide) q18 rfl) rfl rfl
  have g20 : GuardedRuns regions image u19 u20 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u19 42 (.base (.ADDI .x8 .x1 0))
      (by decide) q19 rfl) rfl rfl
  have g21 : GuardedRuns regions image u20 u21 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u20 43 (.base (.ADDI .x1 .x4 0))
      (by decide) q20 rfl) rfl rfl
  have g22 : GuardedRuns regions image u21 u22 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u21 44 (.base (.ADDI .x4 .x8 0))
      (by decide) q21 rfl) rfl rfl
  have g23 : GuardedRuns regions image u22 u23 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u22 45 (.base (.ADDI .x8 .x3 0))
      (by decide) q22 rfl) rfl rfl
  have g24 : GuardedRuns regions image u23 u24 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u23 46 (.base (.ADDI .x3 .x6 0))
      (by decide) q23 rfl) rfl rfl
  have g25 : GuardedRuns regions image u24 u25 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u24 47 (.base (.ADDI .x6 .x8 0))
      (by decide) q24 rfl) rfl rfl
  have g26 : GuardedRuns regions image u25 u26 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u25 48 (.base (.ADDI .x7 .x28 0))
      (by decide) q25 rfl) rfl rfl
  have g27 : GuardedRuns regions image u26 u27 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u26 49 (.base (.BEQ .x0 .x0 (-104)))
      (by decide) q26 rfl) rfl rfl

  have chain : GuardedRuns regions image u0 u27 27 38 := by
    have hc := g1 |>.thenDo g2 |>.thenDo g3 |>.thenDo g4 |>.thenDo g5 |>.thenDo g6 |>.thenDo g7 |>.thenDo g8 |>.thenDo g9 |>.thenDo g10 |>.thenDo g11 |>.thenDo g12 |>.thenDo g13 |>.thenDo g14 |>.thenDo g15 |>.thenDo g16 |>.thenDo g17 |>.thenDo g18 |>.thenDo g19 |>.thenDo g20 |>.thenDo g21 |>.thenDo g22 |>.thenDo g23 |>.thenDo g24 |>.thenDo g25 |>.thenDo g26 |>.thenDo g27
    simpa using hc

  -- the dividend and divisor as machine words
  have v20 : u10.getReg .x20 = val (((x₁ * x₂ + y₁ * y₂) + (x₁ * x₂ + y₁ * y₂) + (x₁ * x₁ + y₁ * y₁))
      + ((x₁ * x₁ + y₁ * y₁) + (x₁ * x₁ + y₁ * y₁)) * 524288) := by
    simp only [hu2, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, execInstrBr]
    simp [inv.r1, inv.r3, inv.r4, inv.r6, inv.r7, inv.r11, inv.r19, inv.r29, inv.r30,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
  have v9 : u10.getReg .x9 = val ((x₁ * x₁ + y₁ * y₁) + (x₁ * x₁ + y₁ * y₁)) := by
    simp only [hu2, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, execInstrBr]
    simp [inv.r1, inv.r3, inv.r4, inv.r6, inv.r7, inv.r11, inv.r19, inv.r29, inv.r30,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
    all_goals simp only [signExtend12_zero, add_zero]
    all_goals first | rfl | ring

  -- read the quotient back as a natural number
  obtain ⟨Un, hUn⟩ : ∃ n : Nat, (n : Int) = ((x₁ * x₂ + y₁ * y₂) + (x₁ * x₂ + y₁ * y₂) + (x₁ * x₁ + y₁ * y₁))
      + ((x₁ * x₁ + y₁ * y₁) + (x₁ * x₁ + y₁ * y₁)) * 524288 := ⟨_, Int.toNat_of_nonneg hUnn⟩
  obtain ⟨Dn, hDn⟩ : ∃ n : Nat, (n : Int) = (x₁ * x₁ + y₁ * y₁) + (x₁ * x₁ + y₁ * y₁) :=
    ⟨_, Int.toNat_of_nonneg hDpos.le⟩
  have hDn0 : 0 < Dn := by
    have : (0 : Int) < (Dn : Int) := by rw [hDn]; exact hDpos
    exact_mod_cast this
  have hUnlt : Un < 2 ^ 63 := by
    have : (Un : Int) < 9223372036854775808 := by rw [hUn]; exact hUlt
    exact_mod_cast this
  have hDnlt : Dn < 2 ^ 63 := by
    have : (Dn : Int) < 9223372036854775808 := by rw [hDn]; exact hDlt
    exact_mod_cast this
  have hDword : BitVec.ofNat 64 Dn ≠ 0 :=
    ofNat_ne_zero hDn0 (lt_trans hDnlt (by norm_num))
  have v18raw : u11.getReg .x18 = rv64_divu (u10.getReg .x20) (u10.getReg .x9) := by
    simp only [u11, execInstrBr]; simp
  have v18' : u11.getReg .x18 = val (((Un / Dn : Nat) : Int)) := by
    rw [v18raw, v20, v9, ← hUn, ← hDn]
    show rv64_divu (BitVec.ofInt 64 ((Un : Nat) : Int)) (BitVec.ofInt 64 ((Dn : Nat) : Int))
      = BitVec.ofInt 64 (((Un / Dn : Nat) : Int))
    rw [ofInt_natCast, ofInt_natCast, ofInt_natCast, rv64_divu, if_neg (by simpa using hDword)]
    exact udiv_bridge hUnlt hDnlt
  have w19a : u11.getReg .x19 = val 524288 := by
    simp only [hu2, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, execInstrBr]
    simp [inv.r1, inv.r3, inv.r4, inv.r6, inv.r7, inv.r11, inv.r19, inv.r29, inv.r30,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]

  have v18sub : u12.getReg .x18 = u11.getReg .x18 - u11.getReg .x19 := by
    simp only [u12, execInstrBr]; simp
  have v18 : u12.getReg .x18 = val ((((Un / Dn : Nat) : Int)) - 524288) := by
    rw [v18sub, v18', w19a, ← ofInt_sub]
  -- the bracket the quotient satisfies
  have hbr := nat_div_brackets Un Dn hDn0
  have hlo : 2 * (x₁ * x₁ + y₁ * y₁) * ((((Un / Dn : Nat) : Int)) - 524288) ≤ 2 * (x₁ * x₂ + y₁ * y₂) + (x₁ * x₁ + y₁ * y₁) := by
    have h1 := hbr.1; rw [hDn, hUn] at h1; nlinarith [h1]
  have hhi : 2 * (x₁ * x₂ + y₁ * y₂) + (x₁ * x₁ + y₁ * y₁) < 2 * (x₁ * x₁ + y₁ * y₁) * (((((Un / Dn : Nat) : Int)) - 524288) + 1) := by
    have h2 := hbr.2; rw [hDn, hUn] at h2; nlinarith [h2]
  have hres := round_residue hn1pos ⟨hlo, hhi⟩
  have wx1 : u12.getReg .x1 = val x₁ := by
    simp only [hu2, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, execInstrBr]
    simp [inv.r1, inv.r3, inv.r4, inv.r6, inv.r7, inv.r11, inv.r19, inv.r29, inv.r30,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
  have wx3 : u12.getReg .x3 = val y₁ := by
    simp only [hu2, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, execInstrBr]
    simp [inv.r1, inv.r3, inv.r4, inv.r6, inv.r7, inv.r11, inv.r19, inv.r29, inv.r30,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
  have wx4 : u12.getReg .x4 = val x₂ := by
    simp only [hu2, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, execInstrBr]
    simp [inv.r1, inv.r3, inv.r4, inv.r6, inv.r7, inv.r11, inv.r19, inv.r29, inv.r30,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
  have wx6 : u12.getReg .x6 = val y₂ := by
    simp only [hu2, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, execInstrBr]
    simp [inv.r1, inv.r3, inv.r4, inv.r6, inv.r7, inv.r11, inv.r19, inv.r29, inv.r30,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
  have wx11 : u12.getReg .x11 = word ob := by
    simp only [hu2, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, execInstrBr]
    simp [inv.r1, inv.r3, inv.r4, inv.r6, inv.r7, inv.r11, inv.r19, inv.r29, inv.r30,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
  have wx19 : u12.getReg .x19 = val 524288 := by
    simp only [hu2, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, execInstrBr]
    simp [inv.r1, inv.r3, inv.r4, inv.r6, inv.r7, inv.r11, inv.r19, inv.r29, inv.r30,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
  have wx29 : u12.getReg .x29 = val (pNum * d) := by
    simp only [hu2, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, execInstrBr]
    simp [inv.r1, inv.r3, inv.r4, inv.r6, inv.r7, inv.r11, inv.r19, inv.r29, inv.r30,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
  have wx30 : u12.getReg .x30 = val qDen := by
    simp only [hu2, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, execInstrBr]
    simp [inv.r1, inv.r3, inv.r4, inv.r6, inv.r7, inv.r11, inv.r19, inv.r29, inv.r30,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
  refine ⟨(((Un / Dn : Nat) : Int)) - 524288, u27, chain, ⟨q27, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hres.1, hres.2⟩
  · show u27.getReg .x1 = val (x₂ - (((Un / Dn : Nat) : Int) - 524288) * x₁)
    simp only [hu27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, execInstrBr]
    simp [wx1, wx3, wx4, wx6, wx11, wx19, wx29, wx30, v18,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
    all_goals simp only [signExtend12_zero, add_zero]
    all_goals first | rfl | ring
  · show u27.getReg .x3 = val (y₂ - (((Un / Dn : Nat) : Int) - 524288) * y₁)
    simp only [hu27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, execInstrBr]
    simp [wx1, wx3, wx4, wx6, wx11, wx19, wx29, wx30, v18,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
    all_goals simp only [signExtend12_zero, add_zero]
    all_goals first | rfl | ring
  · show u27.getReg .x4 = val x₁
    simp only [hu27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, execInstrBr]
    simp [wx1, wx3, wx4, wx6, wx11, wx19, wx29, wx30, v18,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
    all_goals simp only [signExtend12_zero, add_zero]
    all_goals first | rfl | ring
  · show u27.getReg .x6 = val y₁
    simp only [hu27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, execInstrBr]
    simp [wx1, wx3, wx4, wx6, wx11, wx19, wx29, wx30, v18,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
    all_goals simp only [signExtend12_zero, add_zero]
    all_goals first | rfl | ring
  · show u27.getReg .x7 = val ((x₂ - (((Un / Dn : Nat) : Int) - 524288) * x₁) * (x₂ - (((Un / Dn : Nat) : Int) - 524288) * x₁) + (y₂ - (((Un / Dn : Nat) : Int) - 524288) * y₁) * (y₂ - (((Un / Dn : Nat) : Int) - 524288) * y₁))
    simp only [hu27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, execInstrBr]
    simp [wx1, wx3, wx4, wx6, wx11, wx19, wx29, wx30, v18,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
    all_goals simp only [signExtend12_zero, add_zero]
    all_goals first | rfl | ring
  · show u27.getReg .x11 = word ob
    simp only [hu27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, execInstrBr]
    simp [wx1, wx3, wx4, wx6, wx11, wx19, wx29, wx30, v18,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
    all_goals simp only [signExtend12_zero, add_zero]
    all_goals first | rfl | ring
  · show u27.getReg .x19 = val 524288
    simp only [hu27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, execInstrBr]
    simp [wx1, wx3, wx4, wx6, wx11, wx19, wx29, wx30, v18,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
    all_goals simp only [signExtend12_zero, add_zero]
    all_goals first | rfl | ring
  · show u27.getReg .x29 = val (pNum * d)
    simp only [hu27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, execInstrBr]
    simp [wx1, wx3, wx4, wx6, wx11, wx19, wx29, wx30, v18,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
    all_goals simp only [signExtend12_zero, add_zero]
    all_goals first | rfl | ring
  · show u27.getReg .x30 = val qDen
    simp only [hu27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, execInstrBr]
    simp [wx1, wx3, wx4, wx6, wx11, wx19, wx29, wx30, v18,
      signExtend12_zero, BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
    all_goals simp only [signExtend12_zero, add_zero]
    all_goals first | rfl | ring

/-- State at the loop exit, where the answer sits in `x1`, `x3`. -/
structure AtExit (ob : Nat) (x₁ y₁ : Int) (s : State) : Prop where
  pc : s.pc = word (4096 + 4 * 50)
  r1 : s.getReg .x1 = val x₁
  r3 : s.getReg .x3 = val y₁
  r11 : s.getReg .x11 = word ob

/-- Block execution with an upper bound on steps and cycles. -/
def RunsLE (regions : MemoryRegions) (start finish : State) (budget : Nat) : Prop :=
  ∃ steps cycles, steps ≤ budget ∧ cycles ≤ budget ∧
    GuardedRuns regions image start finish steps cycles

theorem RunsLE.of_exact {regions : MemoryRegions} {start finish : State} {steps cycles budget : Nat}
    (h : GuardedRuns regions image start finish steps cycles)
    (hs : steps ≤ budget) (hc : cycles ≤ budget) : RunsLE regions start finish budget :=
  ⟨steps, cycles, hs, hc, h⟩

theorem RunsLE.trans {regions : MemoryRegions} {a b c : State} {B₁ B₂ : Nat}
    (h₁ : RunsLE regions a b B₁) (h₂ : RunsLE regions b c B₂) :
    RunsLE regions a c (B₁ + B₂) := by
  obtain ⟨s₁, c₁, hs₁, hc₁, g₁⟩ := h₁
  obtain ⟨s₂, c₂, hs₂, hc₂, g₂⟩ := h₂
  exact ⟨s₁ + s₂, c₁ + c₂, by omega, by omega, g₁.thenDo g₂⟩

theorem RunsLE.mono {regions : MemoryRegions} {a b : State} {B₁ B₂ : Nat}
    (h : RunsLE regions a b B₁) (hle : B₁ ≤ B₂) : RunsLE regions a b B₂ := by
  obtain ⟨s, c, hs, hc, g⟩ := h
  exact ⟨s, c, hs.trans hle, hc.trans hle, g⟩

/-- When the exit test passes, two instructions take the machine to the store. -/
private theorem exit_step {ob : Nat} {x₁ y₁ x₂ y₂ d : Int} {u0 : State}
    {regions : MemoryRegions} (inv : AtLoop ob x₁ y₁ x₂ y₂ d u0)
    (hd : 0 < d) (hdle : d ≤ 34359738368)
    (hn1pos : 0 < x₁ * x₁ + y₁ * y₁) (hn1 : x₁ * x₁ + y₁ * y₁ ≤ 34359738368)
    (hpass : qDen * (x₁ * x₁ + y₁ * y₁) ≤ pNum * d) :
    ∃ f : State, GuardedRuns regions image u0 f 2 3 ∧ AtExit ob x₁ y₁ f := by
  have hp : pNum = 262087 := rfl
  have hq : qDen = 226974 := rfl
  let u1 : State := execInstrBr u0 (.MUL .x31 .x30 .x7)
  let u2 : State := execInstrBr u1 (.BGE .x29 .x31 104)
  have q0 : u0.pc = word (4096 + 4 * 23) := inv.pc
  have q1 : u1.pc = word (4096 + 4 * 24) := by
    change u0.pc + 4 = _; rw [q0]; rfl
  have e29 : u1.getReg .x29 = val (pNum * d) := by
    simp only [u1, execInstrBr]; simp [inv.r29]
  have e31 : u1.getReg .x31 = val (qDen * (x₁ * x₁ + y₁ * y₁)) := by
    simp only [u1, execInstrBr]; simp [inv.r7, inv.r30, BitVec.ofInt_mul, BitVec.ofInt_add]
  have hnslt : ¬ (BitVec.slt (u1.getReg .x29) (u1.getReg .x31) = true) := by
    rw [e29, e31, slt_bridge (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)]
    simpa using hpass
  have hu2 : u2 = u1.setPC (u1.pc + signExtend13 104) := by
    show execInstrBr u1 (.BGE .x29 .x31 104) = _
    simp only [execInstrBr]
    rw [if_pos (by simpa using hnslt)]
  have q2 : u2.pc = word (4096 + 4 * 50) := by
    rw [hu2]; change u1.pc + signExtend13 104 = _; rw [q1]; rfl
  have g1 : GuardedRuns regions image u0 u1 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image u0 23 (.base (.MUL .x31 .x30 .x7))
      (by decide) q0 rfl) rfl rfl
  have g2 : GuardedRuns regions image u1 u2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image u1 24 (.base (.BGE .x29 .x31 104))
      (by decide) q1 rfl) rfl rfl
  refine ⟨u2, by simpa using g1.thenDo g2, q2, ?_, ?_, ?_⟩
  · rw [hu2]; simp only [MachineState.getReg_setPC]
    simp only [u1, execInstrBr]; simp [inv.r1]
  · rw [hu2]; simp only [MachineState.getReg_setPC]
    simp only [u1, execInstrBr]; simp [inv.r3]
  · rw [hu2]; simp only [MachineState.getReg_setPC]
    simp only [u1, execInstrBr]; simp [inv.r11]

/-- The data carried beside the machine state: both vectors stay in the input
lattice, the determinant is fixed, and both stay short. -/
structure Good (Bs : Basis 2) (d x₁ y₁ x₂ y₂ : Int) : Prop where
  lat1 : ∃ a b : Int, x₁ = Bs 0 0 * a + Bs 0 1 * b ∧ y₁ = Bs 1 0 * a + Bs 1 1 * b
  lat2 : ∃ a b : Int, x₂ = Bs 0 0 * a + Bs 0 1 * b ∧ y₂ = Bs 1 0 * a + Bs 1 1 * b
  det : d * d = (x₁ * y₂ - y₁ * x₂) * (x₁ * y₂ - y₁ * x₂)
  pos1 : 0 < x₁ * x₁ + y₁ * y₁
  bnd1 : x₁ * x₁ + y₁ * y₁ ≤ 34359738368
  bnd2 : x₂ * x₂ + y₂ * y₂ ≤ 34359738368

/-- The whole loop. Because a failing test twice in a row divides the squared
length by three, `c` iterations suffice whenever `‖b₁‖² ≤ 3^c`. -/
private theorem loop_run (Bs : Basis 2) (regions : MemoryRegions) (ob : Nat) {d : Int}
    (hd : 0 < d) (hdle : d ≤ 34359738368) :
    ∀ (c : Nat) (x₁ y₁ x₂ y₂ : Int) (s : State), AtLoop ob x₁ y₁ x₂ y₂ d s →
      Good Bs d x₁ y₁ x₂ y₂ → x₁ * x₁ + y₁ * y₁ ≤ 3 ^ c →
      ∃ (X Y : Int) (f : State), RunsLE regions s f (38 * c + 3) ∧ AtExit ob X Y f ∧
        (∃ a b : Int, X = Bs 0 0 * a + Bs 0 1 * b ∧ Y = Bs 1 0 * a + Bs 1 1 * b) ∧
        0 < X * X + Y * Y ∧ X * X + Y * Y ≤ 34359738368 ∧
        qDen * (X * X + Y * Y) ≤ pNum * d := by
  intro c
  induction c with
  | zero =>
    intro x₁ y₁ x₂ y₂ s inv good hle
    have hone : x₁ * x₁ + y₁ * y₁ = 1 := by
      have := good.pos1; norm_num at hle; omega
    have hpass : qDen * (x₁ * x₁ + y₁ * y₁) ≤ pNum * d := by
      rw [hone]; show (226974 : Int) * 1 ≤ 262087 * d; nlinarith
    obtain ⟨f, g, ex⟩ := exit_step inv hd hdle good.pos1 good.bnd1 hpass
    exact ⟨x₁, y₁, f, RunsLE.of_exact g (by omega) (by omega), ex, good.lat1, good.pos1,
      good.bnd1, hpass⟩
  | succ c ih =>
    intro x₁ y₁ x₂ y₂ s inv good hle
    by_cases hpass : qDen * (x₁ * x₁ + y₁ * y₁) ≤ pNum * d
    · obtain ⟨f, g, ex⟩ := exit_step inv hd hdle good.pos1 good.bnd1 hpass
      exact ⟨x₁, y₁, f, RunsLE.of_exact g (by omega) (by omega), ex, good.lat1, good.pos1,
        good.bnd1, hpass⟩
    · push_neg at hpass
      obtain ⟨μ, f, g, inv', hres1, hres2⟩ :=
        body_step inv hd good.det good.pos1 good.bnd1 good.bnd2 hpass
      have hlagN : (x₁ * x₁ + y₁ * y₁) * ((x₂ - μ * x₁) * (x₂ - μ * x₁) + (y₂ - μ * y₁) * (y₂ - μ * y₁)) = (x₁ * x₂ + y₁ * y₂ - μ * (x₁ * x₁ + y₁ * y₁)) ^ 2 + d ^ 2 := by
        rw [show d ^ 2 = d * d by ring, good.det]; ring
      have hstep : 4 * ((x₁ * x₁ + y₁ * y₁) * ((x₂ - μ * x₁) * (x₂ - μ * x₁) + (y₂ - μ * y₁) * (y₂ - μ * y₁))) ≤ 4 * (d * d) + (x₁ * x₁ + y₁ * y₁) * (x₁ * x₁ + y₁ * y₁) :=
        step_bound hlagN ⟨hres1, hres2⟩
      have hstrict : 4 * (d * d) < 3 * ((x₁ * x₁ + y₁ * y₁) * (x₁ * x₁ + y₁ * y₁)) :=
        test_fail_strict good.pos1 hd hpass
      have hlt : ((x₂ - μ * x₁) * (x₂ - μ * x₁) + (y₂ - μ * y₁) * (y₂ - μ * y₁)) < x₁ * x₁ + y₁ * y₁ := next_lt good.pos1 hstrict hstep
      have hpos' : 0 < ((x₂ - μ * x₁) * (x₂ - μ * x₁) + (y₂ - μ * y₁) * (y₂ - μ * y₁)) := by nlinarith [hlagN, sq_nonneg (x₁ * x₂ + y₁ * y₂ - μ * (x₁ * x₁ + y₁ * y₁)), good.pos1]
      have good' : Good Bs d (x₂ - μ * x₁) (y₂ - μ * y₁) x₁ y₁ := by
        obtain ⟨p₁, q₁, hx₁, hy₁⟩ := good.lat1
        obtain ⟨p₂, q₂, hx₂, hy₂⟩ := good.lat2
        refine ⟨⟨p₂ - μ * p₁, q₂ - μ * q₁, ?_, ?_⟩, ⟨p₁, q₁, hx₁, hy₁⟩, by rw [good.det]; ring,
          hpos', le_of_lt (lt_of_lt_of_le hlt good.bnd1), good.bnd1⟩
        · rw [hx₂, hx₁]; ring
        · rw [hy₂, hy₁]; ring
      by_cases hpass2 : qDen * ((x₂ - μ * x₁) * (x₂ - μ * x₁) + (y₂ - μ * y₁) * (y₂ - μ * y₁)) ≤ pNum * d
      · obtain ⟨f₂, g₂, ex⟩ := exit_step inv' hd hdle hpos' good'.bnd1 hpass2
        exact ⟨_, _, f₂,
          ((RunsLE.of_exact (budget := 38) g (by omega) (by omega)).trans
            (RunsLE.of_exact (budget := 3) g₂ (by omega) (by omega))).mono (by omega),
          ex, good'.lat1, hpos', good'.bnd1, hpass2⟩
      · push_neg at hpass2
        have hstrict2 : 4 * (d * d) < 3 * (((x₂ - μ * x₁) * (x₂ - μ * x₁) + (y₂ - μ * y₁) * (y₂ - μ * y₁)) * ((x₂ - μ * x₁) * (x₂ - μ * x₁) + (y₂ - μ * y₁) * (y₂ - μ * y₁))) := test_fail_strict hpos' hd hpass2
        have hthird : 3 * ((x₂ - μ * x₁) * (x₂ - μ * x₁) + (y₂ - μ * y₁) * (y₂ - μ * y₁)) < x₁ * x₁ + y₁ * y₁ := next_third hpos' hlt hstrict2 hstep
        have hle' : ((x₂ - μ * x₁) * (x₂ - μ * x₁) + (y₂ - μ * y₁) * (y₂ - μ * y₁)) ≤ 3 ^ c := by
          have h3 : (3 : Int) * ((x₂ - μ * x₁) * (x₂ - μ * x₁) + (y₂ - μ * y₁) * (y₂ - μ * y₁)) < 3 * 3 ^ c := by
            calc (3 : Int) * ((x₂ - μ * x₁) * (x₂ - μ * x₁) + (y₂ - μ * y₁) * (y₂ - μ * y₁)) < x₁ * x₁ + y₁ * y₁ := hthird
              _ ≤ 3 ^ (c + 1) := hle
              _ = 3 * 3 ^ c := by ring
          linarith
        obtain ⟨X, Y, f₂, run₂, ex, lat, pos, bnd, cert⟩ := ih _ _ _ _ f inv' good' hle'
        exact ⟨X, Y, f₂,
          ((RunsLE.of_exact (budget := 38) g (by omega) (by omega)).trans run₂).mono (by omega),
          ex, lat, pos, bnd, cert⟩

private theorem word_add_imm8 :
    word DIMENSION_INPUT_BASE + signExtend12 8 = word (DIMENSION_INPUT_BASE + 8) := by decide
private theorem word_add_imm16 :
    word DIMENSION_INPUT_BASE + signExtend12 16 = word (DIMENSION_INPUT_BASE + 16) := by decide
private theorem word_add_imm24 :
    word DIMENSION_INPUT_BASE + signExtend12 24 = word (DIMENSION_INPUT_BASE + 24) := by decide
private theorem word_add_imm32 :
    word DIMENSION_INPUT_BASE + signExtend12 32 = word (DIMENSION_INPUT_BASE + 32) := by decide

private theorem input_permits {S : Nat} {regions : MemoryRegions}
    (hreg : regions = dimensionRegions 2 2 image S 8527672 7935893)
    (off : Nat) (hlo : 8 ≤ off) (hhi : off + 8 ≤ 40) :
    regions.permits image (word (DIMENSION_INPUT_BASE + off)).toNat 8 false = true := by
  have hil : inputLimbs 2 = 1 := by decide
  have hlt : DIMENSION_INPUT_BASE + off < 2 ^ 64 := by unfold DIMENSION_INPUT_BASE; omega
  have hin : regionContains (DIMENSION_INPUT_BASE, inputBytes 2 2)
      (DIMENSION_INPUT_BASE + off) 8 = true := by
    simp only [regionContains, inputBytes, hil, decide_eq_true_eq]
    omega
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [hreg]
  simp [MemoryRegions.permits, dimensionRegions, hin]

/-- The prologue: load the basis, form the determinant and its absolute value,
the two threshold constants and the first squared length. -/
private theorem ld_ok (s : State) (rd : Reg) (off : BitVec 12) (k : Nat)
    (hr : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (hadd : word DIMENSION_INPUT_BASE + signExtend12 off = word (DIMENSION_INPUT_BASE + k))
    (hok : accessValid (word (DIMENSION_INPUT_BASE + k)) 8 = true) :
    ordinaryStep s (.base (.LD rd .x10 off)) = some (execInstrBr s (.LD rd .x10 off)) := by
  have hv : memoryArgumentsValid s (.LD rd .x10 off) = true := by
    show accessValid (s.getReg .x10 + signExtend12 off) 8 = true
    rw [hr, hadd]; exact hok
  show (if memoryArgumentsValid s (.LD rd .x10 off) then _ else _) = _
  rw [hv]; rfl

/-- Indices 14-22: load the three constants and `n_1`, arriving at the loop head. -/
private theorem constants {ob : Nat} {x1 y1 x2 y2 d : Int} {regions : MemoryRegions}
    (e0 : State) (pe0 : e0.pc = word (4096 + 4 * 14))
    (c1 : e0.getReg .x1 = val x1) (c3 : e0.getReg .x3 = val y1)
    (c4 : e0.getReg .x4 = val x2) (c6 : e0.getReg .x6 = val y2)
    (c11 : e0.getReg .x11 = word ob) (c31 : e0.getReg .x31 = val d) :
    ∃ f : State, GuardedRuns regions image e0 f 9 12 ∧ AtLoop ob x1 y1 x2 y2 d f := by
  let e1 : State := execInstrBr e0 (.LUI .x9 64)
  let e2 : State := execInstrBr e1 (.ADDI .x9 .x9 (-57))
  let e3 : State := execInstrBr e2 (.MUL .x29 .x9 .x31)
  let e4 : State := execInstrBr e3 (.LUI .x30 55)
  let e5 : State := execInstrBr e4 (.ADDI .x30 .x30 1694)
  let e6 : State := execInstrBr e5 (.LUI .x19 128)
  let e7 : State := execInstrBr e6 (.MUL .x7 .x1 .x1)
  let e8 : State := execInstrBr e7 (.MUL .x8 .x3 .x3)
  let e9 : State := execInstrBr e8 (.ADD .x7 .x7 .x8)

  have pe1 : e1.pc = word (4096 + 4 * 15) := by
    change e0.pc + 4 = _; rw [pe0]; rfl
  have pe2 : e2.pc = word (4096 + 4 * 16) := by
    change e1.pc + 4 = _; rw [pe1]; rfl
  have pe3 : e3.pc = word (4096 + 4 * 17) := by
    change e2.pc + 4 = _; rw [pe2]; rfl
  have pe4 : e4.pc = word (4096 + 4 * 18) := by
    change e3.pc + 4 = _; rw [pe3]; rfl
  have pe5 : e5.pc = word (4096 + 4 * 19) := by
    change e4.pc + 4 = _; rw [pe4]; rfl
  have pe6 : e6.pc = word (4096 + 4 * 20) := by
    change e5.pc + 4 = _; rw [pe5]; rfl
  have pe7 : e7.pc = word (4096 + 4 * 21) := by
    change e6.pc + 4 = _; rw [pe6]; rfl
  have pe8 : e8.pc = word (4096 + 4 * 22) := by
    change e7.pc + 4 = _; rw [pe7]; rfl
  have pe9 : e9.pc = word (4096 + 4 * 23) := by
    change e8.pc + 4 = _; rw [pe8]; rfl

  have ge1 : GuardedRuns regions image e0 e1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image e0 14 (.base (.LUI .x9 64))
      (by decide) pe0 rfl) (by rfl) rfl
  have ge2 : GuardedRuns regions image e1 e2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image e1 15 (.base (.ADDI .x9 .x9 (-57)))
      (by decide) pe1 rfl) (by rfl) rfl
  have ge3 : GuardedRuns regions image e2 e3 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image e2 16 (.base (.MUL .x29 .x9 .x31))
      (by decide) pe2 rfl) (by rfl) rfl
  have ge4 : GuardedRuns regions image e3 e4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image e3 17 (.base (.LUI .x30 55))
      (by decide) pe3 rfl) (by rfl) rfl
  have ge5 : GuardedRuns regions image e4 e5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image e4 18 (.base (.ADDI .x30 .x30 1694))
      (by decide) pe4 rfl) (by rfl) rfl
  have ge6 : GuardedRuns regions image e5 e6 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image e5 19 (.base (.LUI .x19 128))
      (by decide) pe5 rfl) (by rfl) rfl
  have ge7 : GuardedRuns regions image e6 e7 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image e6 20 (.base (.MUL .x7 .x1 .x1))
      (by decide) pe6 rfl) (by rfl) rfl
  have ge8 : GuardedRuns regions image e7 e8 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image e7 21 (.base (.MUL .x8 .x3 .x3))
      (by decide) pe7 rfl) (by rfl) rfl
  have ge9 : GuardedRuns regions image e8 e9 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image e8 22 (.base (.ADD .x7 .x7 .x8))
      (by decide) pe8 rfl) (by rfl) rfl

  have chaine : GuardedRuns regions image e0 e9 9 12 := by
    have hc := ge1 |>.thenDo ge2 |>.thenDo ge3 |>.thenDo ge4 |>.thenDo ge5 |>.thenDo ge6
      |>.thenDo ge7 |>.thenDo ge8 |>.thenDo ge9
    simpa using hc

  refine ⟨e9, chaine, ?_⟩
  refine ⟨pe9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [e9, e8, e7, e6, e5, e4, e3, e2, e1, execInstrBr]
    simp [c1]
  · simp only [e9, e8, e7, e6, e5, e4, e3, e2, e1, execInstrBr]
    simp [c3]
  · simp only [e9, e8, e7, e6, e5, e4, e3, e2, e1, execInstrBr]
    simp [c4]
  · simp only [e9, e8, e7, e6, e5, e4, e3, e2, e1, execInstrBr]
    simp [c6]
  · simp only [e9, e8, e7, e6, e5, e4, e3, e2, e1, execInstrBr]
    simp [c1, c3, BitVec.ofInt_mul, BitVec.ofInt_add]
  · simp only [e9, e8, e7, e6, e5, e4, e3, e2, e1, execInstrBr]
    simp [c11]
  · simp only [e9, e8, e7, e6, e5, e4, e3, e2, e1, execInstrBr]
    simp
  · simp only [e9, e8, e7, e6, e5, e4, e3, e2, e1, execInstrBr]
    simp [c31, pNum, BitVec.ofInt_mul]
    rw [show (262144#64 + signExtend12 4039#12 : BitVec 64) = 262087#64 from by decide]
  · simp only [e9, e8, e7, e6, e5, e4, e3, e2, e1, execInstrBr]
    simp [qDen]
    try decide

private theorem prologue {S : Nat} (basis : Basis 2) {regions : MemoryRegions}
    (hreg : regions = dimensionRegions 2 2 image S 8527672 7935893)
    (hentries : EntriesFit 17 basis) (hdet0 : (basis 0 0 * basis 1 1 - basis 1 0 * basis 0 1) ≠ 0)
    (a0 : State) (pa0 : a0.pc = word (4096 + 4 * 0))
    (hr10 : a0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (hr12 : a0.getReg .x12 = word 2)
    (hm8 : a0.getMem (word (DIMENSION_INPUT_BASE + 8)) = val (basis 0 0))
    (hm16 : a0.getMem (word (DIMENSION_INPUT_BASE + 16)) = val (basis 0 1))
    (hm24 : a0.getMem (word (DIMENSION_INPUT_BASE + 24)) = val (basis 1 0))
    (hm32 : a0.getMem (word (DIMENSION_INPUT_BASE + 32)) = val (basis 1 1))
    (ob : Nat) (hr11 : a0.getReg .x11 = word ob) :
    ∃ (d : Int) (f : State), RunsLE regions a0 f 25 ∧ 0 < d ∧
      d * d = (basis 0 0 * basis 1 1 - basis 1 0 * basis 0 1) * (basis 0 0 * basis 1 1 - basis 1 0 * basis 0 1) ∧
      AtLoop ob (basis 0 0) (basis 1 0) (basis 0 1) (basis 1 1) d f := by
  have hil : inputLimbs 2 = 1 := by decide
  let a1 : State := execInstrBr a0 (.LD .x1 .x10 8)
  let a2 : State := execInstrBr a1 (.ADDI .x5 .x0 1)
  let a3 : State := execInstrBr a2 (.BNE .x12 .x5 16)
  let a4 : State := execInstrBr a3 (.LD .x3 .x10 24)
  let a5 : State := execInstrBr a4 (.LD .x4 .x10 16)
  let a6 : State := execInstrBr a5 (.LD .x6 .x10 32)
  let a7 : State := execInstrBr a6 (.MUL .x31 .x1 .x6)
  let a8 : State := execInstrBr a7 (.MUL .x8 .x3 .x4)
  let a9 : State := execInstrBr a8 (.SUB .x31 .x31 .x8)

  have hkne : a2.getReg .x12 ≠ a2.getReg .x5 := by
    have h12 : a2.getReg .x12 = word 2 := by
      simp only [a2, a1, execInstrBr]; simp [hr12]
    have h5 : a2.getReg .x5 = word 1 := by
      simp only [a2, a1, execInstrBr]
      first | rfl | decide
    rw [h12, h5]; decide

  have pa1 : a1.pc = word (4096 + 4 * 1) := by
    change a0.pc + 4 = _; rw [pa0]; rfl
  have pa2 : a2.pc = word (4096 + 4 * 2) := by
    change a1.pc + 4 = _; rw [pa1]; rfl
  have ha3 : a3 = a2.setPC (a2.pc + signExtend13 16) := by
    show execInstrBr a2 (.BNE .x12 .x5 16) = _
    simp only [execInstrBr]
    rw [if_pos (by simpa using hkne)]
  have pa3 : a3.pc = word (4096 + 4 * 6) := by
    rw [ha3]; change a2.pc + signExtend13 16 = _; rw [pa2]; rfl
  have pa4 : a4.pc = word (4096 + 4 * 7) := by
    change a3.pc + 4 = _; rw [pa3]; rfl
  have pa5 : a5.pc = word (4096 + 4 * 8) := by
    change a4.pc + 4 = _; rw [pa4]; rfl
  have pa6 : a6.pc = word (4096 + 4 * 9) := by
    change a5.pc + 4 = _; rw [pa5]; rfl
  have pa7 : a7.pc = word (4096 + 4 * 10) := by
    change a6.pc + 4 = _; rw [pa6]; rfl
  have pa8 : a8.pc = word (4096 + 4 * 11) := by
    change a7.pc + 4 = _; rw [pa7]; rfl
  have pa9 : a9.pc = word (4096 + 4 * 12) := by
    change a8.pc + 4 = _; rw [pa8]; rfl

  have hr10a3 : a3.getReg .x10 = word DIMENSION_INPUT_BASE := by
    rw [ha3]; simp only [MachineState.getReg_setPC]
    simp only [a2, a1, execInstrBr]; simp [hr10]
  have hr10a4 : a4.getReg .x10 = word DIMENSION_INPUT_BASE := by
    simp only [a4, execInstrBr]; simp only [MachineState.getReg_setPC]
    exact hr10a3
  have hr10a5 : a5.getReg .x10 = word DIMENSION_INPUT_BASE := by
    simp only [a5, execInstrBr]; simp only [MachineState.getReg_setPC]
    exact hr10a4
  have mem0 : instructionMemoryAllowed (some regions) image a0 (.base (.LD .x1 .x10 8)) = true := by
    change regions.permits image (a0.getReg .x10 + signExtend12 8).toNat 8 false = true
    rw [hr10, word_add_imm8]
    exact input_permits hreg 8 (by omega) (by omega)
  have mem6 : instructionMemoryAllowed (some regions) image a3 (.base (.LD .x3 .x10 24)) = true := by
    change regions.permits image (a3.getReg .x10 + signExtend12 24).toNat 8 false = true
    rw [hr10a3, word_add_imm24]
    exact input_permits hreg 24 (by omega) (by omega)
  have mem7 : instructionMemoryAllowed (some regions) image a4 (.base (.LD .x4 .x10 16)) = true := by
    change regions.permits image (a4.getReg .x10 + signExtend12 16).toNat 8 false = true
    rw [hr10a4, word_add_imm16]
    exact input_permits hreg 16 (by omega) (by omega)
  have mem8 : instructionMemoryAllowed (some regions) image a5 (.base (.LD .x6 .x10 32)) = true := by
    change regions.permits image (a5.getReg .x10 + signExtend12 32).toNat 8 false = true
    rw [hr10a5, word_add_imm32]
    exact input_permits hreg 32 (by omega) (by omega)

  have ga1 : GuardedRuns regions image a0 a1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image a0 0 (.base (.LD .x1 .x10 8))
      (by decide) pa0 rfl) (mem0) (ld_ok a0 .x1 8 8 hr10 word_add_imm8 (by decide))
  have ga2 : GuardedRuns regions image a1 a2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image a1 1 (.base (.ADDI .x5 .x0 1))
      (by decide) pa1 rfl) (by rfl) rfl
  have ga3 : GuardedRuns regions image a2 a3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image a2 2 (.base (.BNE .x12 .x5 16))
      (by decide) pa2 rfl) (by rfl) rfl
  have ga4 : GuardedRuns regions image a3 a4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image a3 6 (.base (.LD .x3 .x10 24))
      (by decide) pa3 rfl) (mem6) (ld_ok a3 .x3 24 24 hr10a3 word_add_imm24 (by decide))
  have ga5 : GuardedRuns regions image a4 a5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image a4 7 (.base (.LD .x4 .x10 16))
      (by decide) pa4 rfl) (mem7) (ld_ok a4 .x4 16 16 hr10a4 word_add_imm16 (by decide))
  have ga6 : GuardedRuns regions image a5 a6 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image a5 8 (.base (.LD .x6 .x10 32))
      (by decide) pa5 rfl) (mem8) (ld_ok a5 .x6 32 32 hr10a5 word_add_imm32 (by decide))
  have ga7 : GuardedRuns regions image a6 a7 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image a6 9 (.base (.MUL .x31 .x1 .x6))
      (by decide) pa6 rfl) (by rfl) rfl
  have ga8 : GuardedRuns regions image a7 a8 1 2 :=
    GuardedRuns.ordinary (fetch_of_code image a7 10 (.base (.MUL .x8 .x3 .x4))
      (by decide) pa7 rfl) (by rfl) rfl
  have ga9 : GuardedRuns regions image a8 a9 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image a8 11 (.base (.SUB .x31 .x31 .x8))
      (by decide) pa8 rfl) (by rfl) rfl

  have chaina : GuardedRuns regions image a0 a9 9 11 := by
    have hc := ga1 |>.thenDo ga2 |>.thenDo ga3 |>.thenDo ga4 |>.thenDo ga5 |>.thenDo ga6 |>.thenDo ga7 |>.thenDo ga8 |>.thenDo ga9
    simpa using hc

  have hm8' : a0.getMem (word DIMENSION_INPUT_BASE + signExtend12 8#12) = val (basis 0 0) := by
    have e : word DIMENSION_INPUT_BASE + signExtend12 8#12 = word (DIMENSION_INPUT_BASE + 8) := by
      decide
    rw [e]; exact hm8
  have hm16' : a0.getMem (word DIMENSION_INPUT_BASE + signExtend12 16#12) = val (basis 0 1) := by
    have e : word DIMENSION_INPUT_BASE + signExtend12 16#12 = word (DIMENSION_INPUT_BASE + 16) := by
      decide
    rw [e]; exact hm16
  have hm24' : a0.getMem (word DIMENSION_INPUT_BASE + signExtend12 24#12) = val (basis 1 0) := by
    have e : word DIMENSION_INPUT_BASE + signExtend12 24#12 = word (DIMENSION_INPUT_BASE + 24) := by
      decide
    rw [e]; exact hm24
  have hm32' : a0.getMem (word DIMENSION_INPUT_BASE + signExtend12 32#12) = val (basis 1 1) := by
    have e : word DIMENSION_INPUT_BASE + signExtend12 32#12 = word (DIMENSION_INPUT_BASE + 32) := by
      decide
    rw [e]; exact hm32

  -- values after the prologue's first block
  have va1 : a9.getReg .x1 = val (basis 0 0) := by
    simp only [ha3, a9, a8, a7, a6, a5, a4, a3, a2, a1, execInstrBr]
    simp [hr10, hr11, hr12, signExtend12_zero,
      BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
    try exact hm8'
    try exact hm16'
    try exact hm24'
    try exact hm32'
  have va3 : a9.getReg .x3 = val (basis 1 0) := by
    simp only [ha3, a9, a8, a7, a6, a5, a4, a3, a2, a1, execInstrBr]
    simp [hr10, hr11, hr12, signExtend12_zero,
      BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
    try exact hm8'
    try exact hm16'
    try exact hm24'
    try exact hm32'
  have va4 : a9.getReg .x4 = val (basis 0 1) := by
    simp only [ha3, a9, a8, a7, a6, a5, a4, a3, a2, a1, execInstrBr]
    simp [hr10, hr11, hr12, signExtend12_zero,
      BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
    try exact hm8'
    try exact hm16'
    try exact hm24'
    try exact hm32'
  have va6 : a9.getReg .x6 = val (basis 1 1) := by
    simp only [ha3, a9, a8, a7, a6, a5, a4, a3, a2, a1, execInstrBr]
    simp [hr10, hr11, hr12, signExtend12_zero,
      BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
    try exact hm8'
    try exact hm16'
    try exact hm24'
    try exact hm32'
  have va11 : a9.getReg .x11 = word ob := by
    simp only [ha3, a9, a8, a7, a6, a5, a4, a3, a2, a1, execInstrBr]
    simp [hr10, hr11, hr12, signExtend12_zero,
      BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
    try exact hm8'
    try exact hm16'
    try exact hm24'
    try exact hm32'
  have va31 : a9.getReg .x31 = val (basis 0 0 * basis 1 1 - basis 1 0 * basis 0 1) := by
    simp only [ha3, a9, a8, a7, a6, a5, a4, a3, a2, a1, execInstrBr]
    simp [hr10, hr11, hr12, signExtend12_zero,
      BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
    rw [hm8', hm32', hm24', hm16']

  -- entry bounds, so the determinant is far inside the signed range
  have hb00 := hentries 0 0
  have hb01 := hentries 0 1
  have hb10 := hentries 1 0
  have hb11 := hentries 1 1
  have r00 : -(131072 : Int) < basis 0 0 ∧ basis 0 0 < 131072 := by
    constructor <;> omega
  have r01 : -(131072 : Int) < basis 0 1 ∧ basis 0 1 < 131072 := by
    constructor <;> omega
  have r10 : -(131072 : Int) < basis 1 0 ∧ basis 1 0 < 131072 := by
    constructor <;> omega
  have r11 : -(131072 : Int) < basis 1 1 ∧ basis 1 1 < 131072 := by
    constructor <;> omega
  have hdlo : -(34359738368 : Int) ≤ basis 0 0 * basis 1 1 - basis 1 0 * basis 0 1 := by
    nlinarith [r00.1, r00.2, r01.1, r01.2, r10.1, r10.2, r11.1, r11.2]
  have hdhi : basis 0 0 * basis 1 1 - basis 1 0 * basis 0 1 ≤ 34359738368 := by
    nlinarith [r00.1, r00.2, r01.1, r01.2, r10.1, r10.2, r11.1, r11.2]
  have hx0 : a9.getReg .x0 = (0 : BitVec 64) := rfl
  have hzero : (0 : BitVec 64) = val 0 := by decide

  let b0 : State := execInstrBr a9 (.BGE .x31 .x0 8)
  by_cases hnn : 0 ≤ basis 0 0 * basis 1 1 - basis 1 0 * basis 0 1
  · -- determinant already nonnegative: branch taken, one cycle
    have hnslt : ¬ (BitVec.slt (a9.getReg .x31) (a9.getReg .x0) = true) := by
      rw [va31, hx0, hzero,
        slt_bridge (by linarith) (by linarith) (by norm_num) (by norm_num)]
      simp only [decide_eq_true_eq]
      omega
    have hb0 : b0 = a9.setPC (a9.pc + signExtend13 8) := by
      show execInstrBr a9 (.BGE .x31 .x0 8) = _
      simp only [execInstrBr]
      rw [if_pos (by simpa using hnslt)]
    have pb0 : b0.pc = word (4096 + 4 * 14) := by
      rw [hb0]; change a9.pc + signExtend13 8 = _; rw [pa9]; rfl
    have gb0 : GuardedRuns regions image a9 b0 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image a9 12 (.base (.BGE .x31 .x0 8))
        (by decide) pa9 rfl) (by rfl) rfl
    obtain ⟨f, gf, inv⟩ := constants (ob := ob) (x1 := basis 0 0) (y1 := basis 1 0)
      (x2 := basis 0 1) (y2 := basis 1 1)
      (d := basis 0 0 * basis 1 1 - basis 1 0 * basis 0 1) (regions := regions) b0 pb0
      (by rw [hb0]; simpa using va1) (by rw [hb0]; simpa using va3)
      (by rw [hb0]; simpa using va4) (by rw [hb0]; simpa using va6)
      (by rw [hb0]; simpa using va11) (by rw [hb0]; simpa using va31)
    exact ⟨basis 0 0 * basis 1 1 - basis 1 0 * basis 0 1, f,
      RunsLE.of_exact ((chaina.thenDo gb0).thenDo gf) (by omega) (by omega),
      lt_of_le_of_ne hnn (Ne.symm hdet0), rfl, inv⟩
  · -- negative determinant: fall through and negate, two cycles
    push_neg at hnn
    have hslt : BitVec.slt (a9.getReg .x31) (a9.getReg .x0) = true := by
      rw [va31, hx0, hzero,
        slt_bridge (by linarith) (by linarith) (by norm_num) (by norm_num)]
      simp only [decide_eq_true_eq]
      omega
    have hb0 : b0 = a9.setPC (a9.pc + 4) := by
      show execInstrBr a9 (.BGE .x31 .x0 8) = _
      simp only [execInstrBr, hslt, not_true_eq_false, if_false]
    have pb0 : b0.pc = word (4096 + 4 * 13) := by
      rw [hb0]; change a9.pc + 4 = _; rw [pa9]; rfl
    let b1 : State := execInstrBr b0 (.SUB .x31 .x0 .x31)
    have pb1 : b1.pc = word (4096 + 4 * 14) := by
      change b0.pc + 4 = _; rw [pb0]; rfl
    have gb0 : GuardedRuns regions image a9 b0 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image a9 12 (.base (.BGE .x31 .x0 8))
        (by decide) pa9 rfl) (by rfl) rfl
    have gb1 : GuardedRuns regions image b0 b1 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image b0 13 (.base (.SUB .x31 .x0 .x31))
        (by decide) pb0 rfl) (by rfl) rfl
    have v31 : b1.getReg .x31
        = val (-(basis 0 0 * basis 1 1 - basis 1 0 * basis 0 1)) := by
      simp only [b1, execInstrBr]
      try simp only [MachineState.getReg_setReg_eq]
      rw [show MachineState.getReg b0 Reg.x0 = (0 : BitVec 64) from rfl, hzero]
      rw [hb0]
      simp only [MachineState.getReg_setPC]
      rw [va31, ← ofInt_sub]
      norm_num
    obtain ⟨f, gf, inv⟩ := constants (ob := ob) (x1 := basis 0 0) (y1 := basis 1 0)
      (x2 := basis 0 1) (y2 := basis 1 1)
      (d := -(basis 0 0 * basis 1 1 - basis 1 0 * basis 0 1)) (regions := regions) b1 pb1
      (by simp only [b1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC,
            hb0]; simpa using va1)
      (by simp only [b1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC,
            hb0]; simpa using va3)
      (by simp only [b1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC,
            hb0]; simpa using va4)
      (by simp only [b1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC,
            hb0]; simpa using va6)
      (by simp only [b1, execInstrBr, MachineState.getReg_setReg_ne, MachineState.getReg_setPC,
            hb0]; simpa using va11)
      v31
    exact ⟨-(basis 0 0 * basis 1 1 - basis 1 0 * basis 0 1), f,
      RunsLE.of_exact (((chaina.thenDo gb0).thenDo gb1).thenDo gf) (by omega) (by omega),
      by omega, by ring, inv⟩

@[simp] private theorem getReg_setMem (s : State) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := rfl

private theorem mem_set_get (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem toNat_word {m : Nat} (h : m < 2 ^ 64) : (word m).toNat = m :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h)

private theorem word_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := fun eq => h (by
  have := congrArg BitVec.toNat eq
  rwa [toNat_word ha, toNat_word hb] at this)

private theorem sd_ok (s : State) (rs : Reg) (off : BitVec 12) (m : Nat)
    (hr : s.getReg .x11 = word m)
    (hadd : word m + signExtend12 off = word m)
    (hok : accessValid (word m) 8 = true) :
    ordinaryStep s (.base (.SD .x11 rs off)) = some (execInstrBr s (.SD .x11 rs off)) := by
  have hv : memoryArgumentsValid s (.SD .x11 rs off) = true := by
    show accessValid (s.getReg .x11 + signExtend12 off) 8 = true
    rw [hr, hadd]; exact hok
  show (if memoryArgumentsValid s (.SD .x11 rs off) then _ else _) = _
  rw [hv]; rfl

/-- Indices 50-54: store both coordinates and halt successfully. -/
private theorem epilogue {ob fuel : Nat} {x1 y1 : Int} {s : State} {regions : MemoryRegions}
    (ex : AtExit ob x1 y1 s)
    (st0 : regions.permits image (word ob).toNat 8 true = true)
    (st1 : regions.permits image (word (ob + 8)).toNat 8 true = true)
    (hmem : ob + 16 ≤ 2 ^ 64) (halign : ob % 8 = 0) (hf : 5 ≤ fuel) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      result.state.getMem (word ob) = val x1 ∧
      result.state.getMem (word (ob + 8)) = val y1 ∧
      result.cycles = 5 := by
  have hob64 : ob < 2 ^ 64 := by omega
  have hob864 : ob + 8 < 2 ^ 64 := by omega
  have hacc0 : accessValid (word ob) 8 = true := by
    simp [accessValid, rangeValid, toNat_word hob64, MEMORY_BYTES]
    omega
  have hacc1 : accessValid (word (ob + 8)) 8 = true := by
    simp [accessValid, rangeValid, toNat_word hob864, MEMORY_BYTES]
    omega
  have hadd8 : word ob + signExtend12 8 = word (ob + 8) := by
    show BitVec.ofNat 64 ob + signExtend12 8 = BitVec.ofNat 64 (ob + 8)
    rw [BitVec.ofNat_add]
    congr 1

  let s1 : State := execInstrBr s (.SD .x11 .x1 0)
  let s2 : State := execInstrBr s1 (.SD .x11 .x3 8)
  let s3 : State := execInstrBr s2 (.ADDI .x10 .x0 0)
  let s4 : State := execInstrBr s3 (.ADDI .x5 .x0 1)

  have p0 : s.pc = word (4096 + 4 * 50) := ex.pc
  have p1 : s1.pc = word (4096 + 4 * 51) := by
    change s.pc + 4 = _; rw [p0]; rfl
  have p2 : s2.pc = word (4096 + 4 * 52) := by
    change s1.pc + 4 = _; rw [p1]; rfl
  have p3 : s3.pc = word (4096 + 4 * 53) := by
    change s2.pc + 4 = _; rw [p2]; rfl
  have p4 : s4.pc = word (4096 + 4 * 54) := by
    change s3.pc + 4 = _; rw [p3]; rfl

  have r11s : s.getReg .x11 = word ob := ex.r11
  have r11s1 : s1.getReg .x11 = word ob := by
    simp only [s1, execInstrBr]; simpa using r11s

  have mem0 : instructionMemoryAllowed (some regions) image s (.base (.SD .x11 .x1 0)) = true := by
    change regions.permits image (s.getReg .x11 + signExtend12 0).toNat 8 true = true
    rw [r11s]
    simpa using st0
  have mem1 : instructionMemoryAllowed (some regions) image s1 (.base (.SD .x11 .x3 8)) = true := by
    change regions.permits image (s1.getReg .x11 + signExtend12 8).toNat 8 true = true
    rw [r11s1, hadd8]
    exact st1

  have g1 : GuardedRuns regions image s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s 50 (.base (.SD .x11 .x1 0))
      (by decide) p0 rfl) mem0
      (sd_ok s .x1 0 ob r11s (by simpa using rfl) hacc0)
  have g2 : GuardedRuns regions image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 51 (.base (.SD .x11 .x3 8))
      (by decide) p1 rfl) mem1
      (by
        have hv : memoryArgumentsValid s1 (.SD .x11 .x3 8) = true := by
          show accessValid (s1.getReg .x11 + signExtend12 8) 8 = true
          rw [r11s1, hadd8]; exact hacc1
        show (if memoryArgumentsValid s1 (.SD .x11 .x3 8) then _ else _) = _
        rw [hv]; rfl)
  have g3 : GuardedRuns regions image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 52 (.base (.ADDI .x10 .x0 0))
      (by decide) p2 rfl) (by rfl) rfl
  have g4 : GuardedRuns regions image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 53 (.base (.ADDI .x5 .x0 1))
      (by decide) p3 rfl) (by rfl) rfl

  have steps : GuardedRuns regions image s s4 4 4 := by
    have hc := g1 |>.thenDo g2 |>.thenDo g3 |>.thenDo g4
    simpa using hc

  have hx5 : s4.getReg .x5 = 1 := by
    simp only [s4, execInstrBr]
    first | rfl | decide | simp
  have hx10 : s4.getReg .x10 = 0 := by
    simp only [s4, s3, execInstrBr]
    first | rfl | decide | simp

  have halted := steps.halt_success
    (fetch_of_code image s4 54 (.base .ECALL) (by decide) p4 rfl) hx5 hx10 (fuel - 5)

  -- the two stored words survive to the end
  have hmem2 : ∀ a : Word, s4.getMem a = s2.getMem a := by
    intro a; simp only [s4, s3, execInstrBr]; simp
  have hs2 : ∀ a : Word, s2.getMem a
      = if a = word (ob + 8) then val y1 else s1.getMem a := by
    intro a
    show (s1.setMem (s1.getReg .x11 + signExtend12 8) (s1.getReg .x3)).getMem a = _
    rw [mem_set_get, r11s1, hadd8]
    congr 1
    simp only [s1, execInstrBr]
    simpa using ex.r3
  have hs1 : ∀ a : Word, s1.getMem a = if a = word ob then val x1 else s.getMem a := by
    intro a
    show (s.setMem (s.getReg .x11 + signExtend12 0) (s.getReg .x1)).getMem a = _
    rw [mem_set_get, r11s,
      show word ob + signExtend12 (0 : BitVec 12) = word ob from by
        rw [show signExtend12 (0 : BitVec 12) = 0#64 from rfl]; exact BitVec.add_zero _]
    congr 1
    exact ex.r1
  have mv0 : s4.getMem (word ob) = val x1 := by
    rw [hmem2, hs2, if_neg (word_ne hob64 hob864 (by omega)), hs1, if_pos rfl]
  have mv1 : s4.getMem (word (ob + 8)) = val y1 := by
    rw [hmem2, hs2, if_pos rfl]

  dsimp only
  rw [show fuel = 4 + ((fuel - 5) + 1) by omega, halted]
  exact ⟨rfl, mv0, mv1, rfl⟩


/-- The certified length multiplier: `qDen * ‖v‖² ≤ pNum * d` gives
`‖v‖ ≤ (8527672/7935893) * sqrt d`, and `(4/3)^(1/4) < 8527672/7935893`. -/
private theorem hermite_bound {X Y d : Int} (hd : 0 < d)
    (hcert : qDen * (X * X + Y * Y) ≤ pNum * d) :
    Real.sqrt ((X * X + Y * Y : Int) : ℝ)
      ≤ (8527672 : ℝ) / (7935893 : ℝ) * ((d : ℝ) ^ (((2 : ℕ) : ℝ)⁻¹)) := by
  have hNz : (0 : Int) ≤ X * X + Y * Y := by nlinarith [mul_self_nonneg X, mul_self_nonneg Y]
  have hcert' : (226974 : Int) * (X * X + Y * Y) ≤ 262087 * d := by
    simpa [qDen, pNum] using hcert
  have hint : (7935893 : Int) * 7935893 * (X * X + Y * Y) ≤ 8527672 * 8527672 * d := by
    nlinarith [hcert', hd]
  have hreal : ((X * X + Y * Y : Int) : ℝ) * 7935893 ^ 2 ≤ 8527672 ^ 2 * (d : ℝ) := by
    have := (Int.cast_le (R := ℝ)).2 hint
    push_cast at this ⊢
    nlinarith [this]
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.le
  have hsq : ((X * X + Y * Y : Int) : ℝ) ≤ ((8527672 : ℝ) / 7935893) ^ 2 * (d : ℝ) := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 7935893 ^ 2)]
    linarith [hreal]
  calc Real.sqrt ((X * X + Y * Y : Int) : ℝ)
      ≤ Real.sqrt (((8527672 : ℝ) / 7935893) ^ 2 * (d : ℝ)) := Real.sqrt_le_sqrt hsq
    _ = (8527672 : ℝ) / 7935893 * Real.sqrt (d : ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    _ = (8527672 : ℝ) / (7935893 : ℝ) * ((d : ℝ) ^ (((2 : ℕ) : ℝ)⁻¹)) := by
        congr 1
        rw [Real.sqrt_eq_rpow]
        norm_num


private theorem output_permits {S : Nat} {regions : MemoryRegions}
    (hreg : regions = dimensionRegions 2 2 image S 8527672 7935893)
    (off : Nat) (hhi : off + 8 ≤ 16) :
    regions.permits image (word (DIMENSION_INPUT_BASE + 40 + off)).toNat 8 true = true := by
  have hil : inputLimbs 2 = 1 := by decide
  have hol : outputLimbs 2 8527672 7935893 = 1 := by decide
  have hlt : DIMENSION_INPUT_BASE + 40 + off < 2 ^ 64 := by
    unfold DIMENSION_INPUT_BASE; omega
  have hin : regionContains (riscvDimensionOutputBase 2 2, outputBytes 2 2 8527672 7935893)
      (DIMENSION_INPUT_BASE + 40 + off) 8 = true := by
    simp only [regionContains, riscvDimensionOutputBase, inputBytes, outputBytes, hil, hol,
      decide_eq_true_eq]
    omega
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [hreg]
  simp [MemoryRegions.permits, dimensionRegions, hin]

set_option maxHeartbeats 2000000 in
/-- The whole program at `k = 2`: at most 907 cycles, and the stored vector is a
nonzero lattice vector whose length is within `8527672/7935893` of the Hermite bound. -/
theorem run_two (basis : Basis 2) (S W : Nat) (enough : 907 ≤ W)
    (input : RiscvDimensionInput 2 basis) :
    let result := execute image W (riscvDimensionInitial 2 image basis S 8527672 7935893)
      (some (dimensionRegions 2 2 image S 8527672 7935893))
    result.exit = .success ∧
      HermiteShortVector 8527672 7935893 basis
        (riscvDimensionOutput 2 2 8527672 7935893 result.state) ∧
      result.cycles ≤ W := by
  classical
  set regions := dimensionRegions 2 2 image S 8527672 7935893 with hreg
  set a0 := riscvDimensionInitial 2 image basis S 8527672 7935893 with ha0
  have hil : inputLimbs 2 = 1 := by decide
  have hol : outputLimbs 2 8527672 7935893 = 1 := by decide
  have hbase : riscvDimensionOutputBase 2 2 = DIMENSION_INPUT_BASE + 40 := by
    simp [riscvDimensionOutputBase, inputBytes, hil]

  -- initial control and registers
  have pa0 : a0.pc = word (4096 + 4 * 0) := rfl
  have hr10 : a0.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
  have hr12 : a0.getReg .x12 = word 2 := rfl
  have hr11 : a0.getReg .x11 = word (DIMENSION_INPUT_BASE + 40) := by
    show _ = word (DIMENSION_INPUT_BASE + 40)
    rw [← hbase]; rfl

  -- the four basis entries, as laid out by the model
  have mem (i j : Fin 2) : a0.getMem (word (DIMENSION_INPUT_BASE + 8 * (2 * i.val + j.val + 1)))
      = val (basis i j) := by
    have h := dimensionInitial_limb (p := 2) (k := 2) (by omega) (by omega) image basis
      S 8527672 7935893 i j 0 (by rw [hil]; omega)
    simpa [hil, signedLimb] using h
  have hm8 : a0.getMem (word (DIMENSION_INPUT_BASE + 8)) = val (basis 0 0) := by
    simpa using mem 0 0
  have hm16 : a0.getMem (word (DIMENSION_INPUT_BASE + 16)) = val (basis 0 1) := by
    simpa using mem 0 1
  have hm24 : a0.getMem (word (DIMENSION_INPUT_BASE + 24)) = val (basis 1 0) := by
    simpa using mem 1 0
  have hm32 : a0.getMem (word (DIMENSION_INPUT_BASE + 32)) = val (basis 1 1) := by
    simpa using mem 1 1

  -- the eligible-input hypotheses, in the shape the prologue wants
  have hbits : riscvDimensionEntryBits 2 = 17 := by decide
  have hentries : EntriesFit 17 basis := by
    have := input.2; rwa [hbits] at this
  have hdetf : basis.det = basis 0 0 * basis 1 1 - basis 0 1 * basis 1 0 :=
    Matrix.det_fin_two basis
  have hdet0 : basis 0 0 * basis 1 1 - basis 1 0 * basis 0 1 ≠ 0 := by
    intro h; apply input.1; rw [hdetf]; linarith [h]

  obtain ⟨d, f0, run0, hdpos, hdsq, inv⟩ :=
    prologue basis hreg hentries hdet0 a0 pa0 hr10 hr12 hm8 hm16 hm24 hm32
      (DIMENSION_INPUT_BASE + 40) hr11

  -- entry bounds
  have e00 := hentries 0 0
  have e01 := hentries 0 1
  have e10 := hentries 1 0
  have e11 := hentries 1 1
  have b00 : -(131072 : Int) < basis 0 0 ∧ basis 0 0 < 131072 := by constructor <;> omega
  have b01 : -(131072 : Int) < basis 0 1 ∧ basis 0 1 < 131072 := by constructor <;> omega
  have b10 : -(131072 : Int) < basis 1 0 ∧ basis 1 0 < 131072 := by constructor <;> omega
  have b11 : -(131072 : Int) < basis 1 1 ∧ basis 1 1 < 131072 := by constructor <;> omega
  have hbnd1 : basis 0 0 * basis 0 0 + basis 1 0 * basis 1 0 ≤ 34359738368 := by
    nlinarith [b00.1, b00.2, b10.1, b10.2]
  have hbnd2 : basis 0 1 * basis 0 1 + basis 1 1 * basis 1 1 ≤ 34359738368 := by
    nlinarith [b01.1, b01.2, b11.1, b11.2]
  have hdle : d ≤ 34359738368 := by
    have hdhi : basis 0 0 * basis 1 1 - basis 1 0 * basis 0 1 ≤ 34359738368 := by
      nlinarith [b00.1, b00.2, b01.1, b01.2, b10.1, b10.2, b11.1, b11.2]
    have hdlo : -(34359738368 : Int) ≤ basis 0 0 * basis 1 1 - basis 1 0 * basis 0 1 := by
      nlinarith [b00.1, b00.2, b01.1, b01.2, b10.1, b10.2, b11.1, b11.2]
    nlinarith [hdsq, hdpos, hdhi, hdlo]
  have hpos1 : 0 < basis 0 0 * basis 0 0 + basis 1 0 * basis 1 0 := by
    refine sq_sum_pos ?_
    by_contra hz
    push_neg at hz
    exact hdet0 (by rw [hz.1, hz.2]; ring)

  have good : Good basis d (basis 0 0) (basis 1 0) (basis 0 1) (basis 1 1) :=
    ⟨⟨1, 0, by ring, by ring⟩, ⟨0, 1, by ring, by ring⟩, by rw [hdsq],
      hpos1, hbnd1, hbnd2⟩
  have hle23 : basis 0 0 * basis 0 0 + basis 1 0 * basis 1 0 ≤ 3 ^ 23 := by
    have : (3 : Int) ^ 23 = 94143178827 := by norm_num
    omega

  obtain ⟨X, Y, f1, run1, ex, lat, posXY, bndXY, cert⟩ :=
    loop_run basis regions (DIMENSION_INPUT_BASE + 40) hdpos hdle 23
      (basis 0 0) (basis 1 0) (basis 0 1) (basis 1 1) f0 inv good hle23

  -- the two parts of the run, as one checked block
  obtain ⟨st, cy, hst, hcy, grun⟩ := (run0.trans run1).mono (show 25 + (38 * 23 + 3) ≤ 902 by omega)

  have hepi := epilogue (ob := DIMENSION_INPUT_BASE + 40) (fuel := W - st) ex
    (by rw [hbase] at *; simpa using output_permits hreg 0 (by omega))
    (by have := output_permits hreg 8 (by omega); simpa using this)
    (by unfold DIMENSION_INPUT_BASE; omega) (by unfold DIMENSION_INPUT_BASE; omega)
    (by omega)
  obtain ⟨hsucc, hmv0, hmv1, hcyc⟩ := hepi

  dsimp only
  rw [show W = st + (W - st) by omega, grun]
  refine ⟨by simpa [Execution.charge] using hsucc, ?_, ?_⟩
  · -- the decoded output is exactly (X, Y)
    have hout : riscvDimensionOutput 2 2 8527672 7935893
        (execute image (W - st) f1 (some regions)).state = ![X, Y] := by
      funext i
      have hXb : -(2 ^ 62 : Int) ≤ X ∧ X < 2 ^ 62 := by
        constructor <;> nlinarith [posXY, bndXY, mul_self_nonneg X, mul_self_nonneg Y]
      have hYb : -(2 ^ 62 : Int) ≤ Y ∧ Y < 2 ^ 62 := by
        constructor <;> nlinarith [posXY, bndXY, mul_self_nonneg X, mul_self_nonneg Y]
      fin_cases i
      · simp only [riscvDimensionOutput, hol, decodeSigned, hbase, Nat.mul_one, Nat.add_zero,
          Matrix.cons_val_zero]
        show (MachineState.getMem _ (word (DIMENSION_INPUT_BASE + 40 + 8 * 0))).toInt = X
        rw [show DIMENSION_INPUT_BASE + 40 + 8 * 0 = DIMENSION_INPUT_BASE + 40 from by omega]
        rw [show (execute image (W - st) f1 (some regions)).state = _ from rfl] at *
        rw [hmv0]
        exact toInt_ofInt hXb.1 hXb.2
      · simp only [riscvDimensionOutput, hol, decodeSigned, hbase, Nat.mul_one, Nat.add_zero,
          Matrix.cons_val_one, Matrix.head_cons]
        show (MachineState.getMem _ (word (DIMENSION_INPUT_BASE + 40 + 8 * 1))).toInt = Y
        rw [show DIMENSION_INPUT_BASE + 40 + 8 * 1 = DIMENSION_INPUT_BASE + 40 + 8 from by omega]
        rw [hmv1]
        exact toInt_ofInt hYb.1 hYb.2
    rw [show (Execution.charge _ _).state = (execute image (W - st) f1 (some regions)).state from rfl,
      hout]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h0 : (![X, Y] : Vector 2) 0 = 0 := by rw [h]; rfl
      have h1 : (![X, Y] : Vector 2) 1 = 0 := by rw [h]; rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
      rw [h0, h1] at posXY
      norm_num at posXY
    · obtain ⟨u, v, hu, hv⟩ := lat
      refine ⟨![u, v], ?_⟩
      intro i; fin_cases i <;> simp [Fin.sum_univ_two, hu, hv] <;> ring
    · unfold HermiteLengthBound
      have hnorm : squaredNorm (![X, Y] : Vector 2) = X * X + Y * Y := by
        simp [squaredNorm, Fin.sum_univ_two]; ring
      have hdabs : |basis.det| = d := by
        have : basis.det * basis.det = d * d := by
          rw [hdetf, hdsq]; ring
        nlinarith [abs_nonneg basis.det, hdpos, sq_abs basis.det, this]
      rw [hnorm, show ((basis.det : Int) : ℝ) = (basis.det : ℝ) from rfl]
      rw [show |(basis.det : ℝ)| = ((d : Int) : ℝ) from by
        rw [← Int.cast_abs, hdabs]]
      exact hermite_bound hdpos cert
  · simp only [Execution.charge, hcyc]
    omega


set_option maxHeartbeats 1000000 in
/-- The `k = 1` path: load the single entry, store it and halt. Six cycles. -/
theorem run_one {p : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 2) (basis : Basis 1) (S W : Nat)
    (enough : 907 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 8527672 7935893)
      (some (dimensionRegions p 1 image S 8527672 7935893))
    result.exit = .success ∧
      HermiteShortVector 8527672 7935893 basis
        (riscvDimensionOutput p 1 8527672 7935893 result.state) ∧
      result.cycles ≤ W := by
  classical
  set regions := dimensionRegions p 1 image S 8527672 7935893 with hreg
  set a0 := riscvDimensionInitial p image basis S 8527672 7935893 with ha0
  have hil : inputLimbs p = 1 := by interval_cases p <;> decide
  have hol : outputLimbs p 8527672 7935893 = 1 := by interval_cases p <;> decide
  have hbase : riscvDimensionOutputBase p 1 = DIMENSION_INPUT_BASE + 16 := by
    simp [riscvDimensionOutputBase, inputBytes, hil]

  have pa0 : a0.pc = word (4096 + 4 * 0) := rfl
  have hr10 : a0.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
  have hr12 : a0.getReg .x12 = word 1 := rfl
  have hr11 : a0.getReg .x11 = word (DIMENSION_INPUT_BASE + 16) := by
    show _ = word (DIMENSION_INPUT_BASE + 16)
    rw [← hbase]; rfl
  have hm8 : a0.getMem (word (DIMENSION_INPUT_BASE + 8)) = val (basis 0 0) := by
    have h := dimensionInitial_limb (p := p) (k := 1) (by omega) (by omega) image basis
      S 8527672 7935893 0 0 0 (by rw [hil]; omega)
    simpa [hil, signedLimb] using h

  -- memory permissions
  have hlt8 : DIMENSION_INPUT_BASE + 8 < 2 ^ 64 := by unfold DIMENSION_INPUT_BASE; omega
  have hlt16 : DIMENSION_INPUT_BASE + 16 < 2 ^ 64 := by unfold DIMENSION_INPUT_BASE; omega
  have pin : regions.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true := by
    have hin : regionContains (DIMENSION_INPUT_BASE, inputBytes p 1)
        (DIMENSION_INPUT_BASE + 8) 8 = true := by
      simp only [regionContains, inputBytes, hil, decide_eq_true_eq]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt8]
    rw [hreg]
    simp [MemoryRegions.permits, dimensionRegions, hin]
  have pout : regions.permits image (word (DIMENSION_INPUT_BASE + 16)).toNat 8 true = true := by
    have hin : regionContains (riscvDimensionOutputBase p 1, outputBytes p 1 8527672 7935893)
        (DIMENSION_INPUT_BASE + 16) 8 = true := by
      simp only [regionContains, riscvDimensionOutputBase, inputBytes, outputBytes, hil, hol,
        decide_eq_true_eq]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt16]
    rw [hreg]
    simp [MemoryRegions.permits, dimensionRegions, hin]

  -- four instructions, then HALT
  let s1 : State := execInstrBr a0 (.LD .x1 .x10 8)
  let s2 : State := execInstrBr s1 (.ADDI .x5 .x0 1)
  let s3 : State := execInstrBr s2 (.BNE .x12 .x5 16)
  let s4 : State := execInstrBr s3 (.SD .x11 .x1 0)
  let s5 : State := execInstrBr s4 (.ADDI .x10 .x0 0)

  have p1 : s1.pc = word (4096 + 4 * 1) := by change a0.pc + 4 = _; rw [pa0]; rfl
  have p2 : s2.pc = word (4096 + 4 * 2) := by change s1.pc + 4 = _; rw [p1]; rfl
  have hkeq : s2.getReg .x12 = s2.getReg .x5 := by
    have h12 : s2.getReg .x12 = word 1 := by
      simp only [s2, s1, execInstrBr]; simp [hr12]
    have h5 : s2.getReg .x5 = word 1 := by
      simp only [s2, s1, execInstrBr]; first | rfl | decide
    rw [h12, h5]
  have hs3 : s3 = s2.setPC (s2.pc + 4) := by
    show execInstrBr s2 (.BNE .x12 .x5 16) = _
    simp only [execInstrBr]
    rw [if_neg (by simp [hkeq])]
  have p3 : s3.pc = word (4096 + 4 * 3) := by
    rw [hs3]; change s2.pc + 4 = _; rw [p2]; rfl
  have p4 : s4.pc = word (4096 + 4 * 4) := by change s3.pc + 4 = _; rw [p3]; rfl
  have p5 : s5.pc = word (4096 + 4 * 5) := by change s4.pc + 4 = _; rw [p4]; rfl

  have r11s3 : s3.getReg .x11 = word (DIMENSION_INPUT_BASE + 16) := by
    rw [hs3]; simp only [MachineState.getReg_setPC]
    simp only [s2, s1, execInstrBr]; simpa using hr11
  have v1s3 : s3.getReg .x1 = val (basis 0 0) := by
    rw [hs3]; simp only [MachineState.getReg_setPC]
    simp only [s2, s1, execInstrBr]
    simp [hr10]
    have e : word DIMENSION_INPUT_BASE + signExtend12 8#12
        = word (DIMENSION_INPUT_BASE + 8) := by decide
    rw [e]; exact hm8

  have hacc8 : accessValid (word (DIMENSION_INPUT_BASE + 8)) 8 = true := by
    simp [accessValid, rangeValid, toNat_word hlt8, MEMORY_BYTES, DIMENSION_INPUT_BASE]
  have hacc16 : accessValid (word (DIMENSION_INPUT_BASE + 16)) 8 = true := by
    simp [accessValid, rangeValid, toNat_word hlt16, MEMORY_BYTES, DIMENSION_INPUT_BASE]

  have g1 : GuardedRuns regions image a0 s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image a0 0 (.base (.LD .x1 .x10 8))
      (by decide) pa0 rfl)
      (by change regions.permits image (a0.getReg .x10 + signExtend12 8).toNat 8 false = true
          rw [hr10, word_add_imm8]; exact pin)
      (ld_ok a0 .x1 8 8 hr10 word_add_imm8 hacc8)
  have g2 : GuardedRuns regions image s1 s2 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.ADDI .x5 .x0 1))
      (by decide) p1 rfl) (by rfl) rfl
  have g3 : GuardedRuns regions image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.BNE .x12 .x5 16))
      (by decide) p2 rfl) (by rfl) rfl
  have g4 : GuardedRuns regions image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.SD .x11 .x1 0))
      (by decide) p3 rfl)
      (by change regions.permits image (s3.getReg .x11 + signExtend12 0).toNat 8 true = true
          rw [r11s3]; simpa using pout)
      (sd_ok s3 .x1 0 (DIMENSION_INPUT_BASE + 16) r11s3 (by simpa using rfl) hacc16)
  have g5 : GuardedRuns regions image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 4 (.base (.ADDI .x10 .x0 0))
      (by decide) p4 rfl) (by rfl) rfl

  have steps : GuardedRuns regions image a0 s5 5 5 := by
    have hc := g1 |>.thenDo g2 |>.thenDo g3 |>.thenDo g4 |>.thenDo g5
    simpa using hc

  have hx5 : s5.getReg .x5 = 1 := by
    simp only [s5, s4, execInstrBr]
    simp only [getReg_setMem, MachineState.getReg_setPC, MachineState.getReg_setReg_ne,
      reduceCtorEq, not_false_eq_true]
    rw [hs3]; simp only [MachineState.getReg_setPC]
    simp only [s2, s1, execInstrBr]
    first | rfl | decide
  have hx10 : s5.getReg .x10 = 0 := by
    simp only [s5, execInstrBr]
    first | rfl | decide | simp

  have halted := steps.halt_success
    (fetch_of_code image s5 5 (.base .ECALL) (by decide) p5 rfl) hx5 hx10 (W - 6)

  have mv : s5.getMem (word (DIMENSION_INPUT_BASE + 16)) = val (basis 0 0) := by
    simp only [s5, execInstrBr]
    simp only [MachineState.getMem_setReg, MachineState.getMem_setPC]
    show (s3.setMem (s3.getReg .x11 + signExtend12 0) (s3.getReg .x1)).getMem _ = _
    rw [mem_set_get, r11s3,
      show word (DIMENSION_INPUT_BASE + 16) + signExtend12 (0 : BitVec 12)
          = word (DIMENSION_INPUT_BASE + 16) from by
        rw [show signExtend12 (0 : BitVec 12) = 0#64 from rfl]; exact BitVec.add_zero _,
      if_pos rfl]
    exact v1s3

  -- the single entry is the determinant, so it is nonzero
  have hdet1 : basis.det = basis 0 0 := Matrix.det_fin_one basis
  have hne : basis 0 0 ≠ 0 := by rw [← hdet1]; exact input.1
  have hbits : riscvDimensionEntryBits p = 17 := by interval_cases p <;> rfl
  have hent := input.2 0 0
  rw [hbits] at hent
  have hb : -(2 ^ 62 : Int) ≤ basis 0 0 ∧ basis 0 0 < 2 ^ 62 := by
    constructor <;> [skip; skip] <;> omega

  dsimp only
  rw [show W = 5 + ((W - 6) + 1) by omega, halted]
  have hout : riscvDimensionOutput p 1 8527672 7935893 s5 = ![basis 0 0] := by
    funext i
    fin_cases i
    simp only [riscvDimensionOutput, hol, decodeSigned, hbase, Nat.mul_one, Nat.add_zero,
      Matrix.cons_val_zero]
    show (MachineState.getMem s5 (word (DIMENSION_INPUT_BASE + 16 + 8 * 0))).toInt = _
    rw [show DIMENSION_INPUT_BASE + 16 + 8 * 0 = DIMENSION_INPUT_BASE + 16 from by omega, mv]
    exact toInt_ofInt hb.1 hb.2
  refine ⟨rfl, ?_, by dsimp only; omega⟩
  dsimp only
  rw [hout]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact hne (by simpa using congrFun h 0)
  · refine ⟨![1], ?_⟩
    intro i; fin_cases i; simp
  · unfold HermiteLengthBound
    have hnorm : squaredNorm (![basis 0 0] : Vector 1) = basis 0 0 * basis 0 0 := by
      simp [squaredNorm]; ring
    rw [hnorm, hdet1]
    have habs : Real.sqrt ((basis 0 0 * basis 0 0 : Int) : ℝ) = |((basis 0 0 : Int) : ℝ)| := by
      rw [show ((basis 0 0 * basis 0 0 : Int) : ℝ) = ((basis 0 0 : Int) : ℝ) ^ 2 by push_cast; ring]
      exact Real.sqrt_sq_eq_abs _
    rw [habs, ← Int.cast_abs]
    have hpow : ((|basis 0 0| : Int) : ℝ) ^ (((1 : ℕ) : ℝ)⁻¹) = ((|basis 0 0| : Int) : ℝ) := by
      norm_num
    rw [hpow]
    have hnn : (0 : ℝ) ≤ ((|basis 0 0| : Int) : ℝ) := by
      exact_mod_cast abs_nonneg (basis 0 0)
    nlinarith [hnn]


end HermiteSVP.GaussReduce
