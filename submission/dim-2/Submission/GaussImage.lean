import Submission.StepLib

/-!
# `Gauss` — the dim-2 Lagrange-Gauss image and its execution proof

45 RV64IM instructions. Registers: `x6,x7 = u`, `x28,x29 = v`, `x30 = |u|²`,
`x31 = |v|²`, `x18,x19 = w = v - q·u`, `x20 = |w|²`, `x21,x22,x23` scratch,
`x24 = 2^18` (the `DIVU` bias), `x5 = 1` (the halt selector).

The quotient `q = round(t / |u|²)` is computed as
`q = ⌊(2t + nu + 2^19·nu) / (2·nu)⌋ - 2^18`; biasing by the exact multiple
`2^18 · (2·nu)` keeps the `DIVU` numerator nonnegative without changing the floor.

Cycle prices: `MUL 2`, `DIVU 4`, everything else `1`.
Prelude `0..12` = 17, loop body `13..30` = 27, `CONT 35..41` = 7,
`DONE 31..33` = 3 (then parked on the `ECALL` at slot 34),
`K1 42..43` = 2 (parked on the `ECALL` at slot 44).
`perIteration = 27 + 7 = 34`, so `17 + 23*34 + 1 = 800 = W (tight)`.
-/

namespace HermiteSVP.Gauss

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter Hoare StepLib

set_option maxRecDepth 8000

/-- The submitted image: a Lagrange-Gauss reduction loop with a `k = 1` shortcut. -/
def image : Image := ⟨[
  0x00853303, --  0 ld   x6, 8(x10)      ux = B00
  0x00100293, --  1 addi x5, x0, 1       t0 = 1
  0x0ad60063, --  2 beq  x12, x13, +160  if k == 1 goto K1
  0x01853383, --  3 ld   x7, 24(x10)     uy = B10
  0x01053e03, --  4 ld   x28, 16(x10)    vx = B01
  0x02053e83, --  5 ld   x29, 32(x10)    vy = B11
  0x02630f33, --  6 mul  x30, x6, x6
  0x02738b33, --  7 mul  x22, x7, x7
  0x016f0f33, --  8 add  x30, x30, x22   nu = ux^2 + uy^2
  0x03ce0fb3, --  9 mul  x31, x28, x28
  0x03de8b33, -- 10 mul  x22, x29, x29
  0x016f8fb3, -- 11 add  x31, x31, x22   nv = vx^2 + vy^2
  0x00040c37, -- 12 lui  x24, 0x40       x24 = 2^18
  0x03c30ab3, -- 13 mul  x21, x6, x28    LOOP
  0x03d38b33, -- 14 mul  x22, x7, x29
  0x016a8ab3, -- 15 add  x21, x21, x22   t = u . v
  0x001a9a93, -- 16 slli x21, x21, 1     2t
  0x01ea8ab3, -- 17 add  x21, x21, x30   2t + nu
  0x013f1b13, -- 18 slli x22, x30, 19    2^19 nu
  0x016a8ab3, -- 19 add  x21, x21, x22   numerator >= 0
  0x001f1b13, -- 20 slli x22, x30, 1     2 nu
  0x036adab3, -- 21 divu x21, x21, x22   qraw
  0x418a8bb3, -- 22 sub  x23, x21, x24   q = qraw - 2^18
  0x026b8b33, -- 23 mul  x22, x23, x6
  0x416e0933, -- 24 sub  x18, x28, x22   wx = vx - q ux
  0x027b8b33, -- 25 mul  x22, x23, x7
  0x416e89b3, -- 26 sub  x19, x29, x22   wy = vy - q uy
  0x03290a33, -- 27 mul  x20, x18, x18
  0x03398b33, -- 28 mul  x22, x19, x19
  0x016a0a33, -- 29 add  x20, x20, x22   nw = wx^2 + wy^2
  0x01ea4a63, -- 30 blt  x20, x30, +20   if nw < nu goto CONT
  0x0065b023, -- 31 sd   x6, 0(x11)      DONE
  0x0075b423, -- 32 sd   x7, 8(x11)
  0x00000513, -- 33 addi x10, x0, 0
  0x00000073, -- 34 ecall
  0x00030e13, -- 35 addi x28, x6, 0      CONT
  0x00038e93, -- 36 addi x29, x7, 0
  0x00090313, -- 37 addi x6, x18, 0
  0x00098393, -- 38 addi x7, x19, 0
  0x000f0f93, -- 39 addi x31, x30, 0
  0x000a0f13, -- 40 addi x30, x20, 0
  0xf80008e3, -- 41 beq  x0, x0, -112    goto LOOP
  0x0065b023, -- 42 sd   x6, 0(x11)      K1
  0x00000513, -- 43 addi x10, x0, 0
  0x00000073, -- 44 ecall
], []⟩

set_option maxHeartbeats 1000000

/-! ## Layout facts shared by both admitted encodings

At cutoff two every admitted precision has `b(p) = 17`, so one 64-bit limb holds a basis
entry and one holds an output coordinate. Everything the two execution proofs need from
the scored initial state is derived from those two equations, which keeps `p` abstract. -/

/-- One 64-bit limb per basis entry. -/
theorem limbs_one {p : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 2) : inputLimbs p = 1 := by
  interval_cases p <;> rfl

/-- One 64-bit limb per output coordinate. -/
theorem outlimbs_one {p : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 2) :
    outputLimbs p 10745699318157235 10000000000000000 = 1 := by
  interval_cases p <;> rfl

/-- At cutoff two every entry fits in seventeen magnitude bits. -/
theorem entry_abs {p k : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 2) {basis : Basis k}
    (input : RiscvDimensionInput p basis) (i j : Fin k) : (basis i j).natAbs < 131072 := by
  have hbits : riscvDimensionEntryBits p = 17 := by interval_cases p <;> rfl
  have h := input.2 i j
  rw [hbits] at h
  exact_mod_cast h

/-- …hence inside the signed 64-bit range. -/
theorem entry_range {p k : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 2) {basis : Basis k}
    (input : RiscvDimensionInput p basis) (i j : Fin k) :
    -(2 : Int) ^ 63 ≤ basis i j ∧ basis i j < (2 : Int) ^ 63 := by
  have h := entry_abs hp1 hp input i j
  have hp63 : (2 : Int) ^ 63 = 9223372036854775808 := by norm_num
  constructor
  · rw [hp63]; omega
  · rw [hp63]; omega

/-- An entry of the initial basis buffer, read at the literal byte address the image uses.
Kernel reduction of `riscvDimensionInitial … |>.getMem` overflows the stack, so this goes
through the scored `dimensionInitial_limb` lemma instead. -/
theorem init_entry {p k : Nat} (hp : p ≤ 2) (hk : k ≤ p) (basis : Basis k) (i j : Fin k)
    (S a b addr : Nat) (hil : inputLimbs p = 1)
    (haddr : addr = 2097152 + 8 * (k * i.val + j.val + 1)) :
    (riscvDimensionInitial p image basis S a b).getMem (BitVec.ofNat 64 addr) = iw (basis i j) := by
  subst haddr
  have h := dimensionInitial_limb (p := p) (k := k) (by omega) hk image basis S a b i j 0
    (by rw [hil]; omega)
  simp only [hil, Nat.mul_one, Nat.add_zero, DIMENSION_INPUT_BASE] at h
  exact h

/-- The `k = 1` output coordinate is the word stored at `0x200010`. -/
theorem output_k1 {p : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 2) (st : Riscv.State) :
    riscvDimensionOutput p 1 10745699318157235 10000000000000000 st 0
      = (st.getMem (BitVec.ofNat 64 2097168)).toInt := by
  interval_cases p <;> rfl

/-! ## `k = 1` — the shortcut path

`x12 = k = 1 = inputLimbs p = x13`, so the `BEQ` at slot 2 is taken and the program
stores the single loaded entry and halts after six cycles. -/

theorem run1 {p : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 2) (basis : Basis 1) (input : RiscvDimensionInput p basis)
    (fuel : Nat) (enough : 800 ≤ fuel) :
    let result := execute image fuel (riscvDimensionInitial p image basis 4000 10745699318157235 10000000000000000)
      (some (dimensionRegions p 1 image 4000 10745699318157235 10000000000000000))
    result.exit = .success ∧ result.cycles ≤ fuel ∧
      riscvDimensionOutput p 1 10745699318157235 10000000000000000 result.state = fun i => basis i 0 := by
  have hil : inputLimbs p = 1 := limbs_one hp1 hp
  have hol : outputLimbs p 10745699318157235 10000000000000000 = 1 := outlimbs_one hp1 hp
  obtain ⟨hrlo, hrhi⟩ := entry_range hp1 hp input 0 0
  -- the two register reads the straight-line path needs
  have hx0 : ((riscvDimensionInitial p image basis 4000 10745699318157235
      10000000000000000).getReg .x0).toInt = 0 := rfl
  have hx11 : ((riscvDimensionInitial p image basis 4000 10745699318157235
      10000000000000000).getReg .x11).toInt = 2097168 := by
    have e : (riscvDimensionInitial p image basis 4000 10745699318157235
        10000000000000000).getReg .x11 = BitVec.ofNat 64 (riscvDimensionOutputBase p 1) := rfl
    rw [e]
    simp only [riscvDimensionOutputBase, inputBytes, DIMENSION_INPUT_BASE, hil]
    decide
  have hx12 : (riscvDimensionInitial p image basis 4000 10745699318157235
      10000000000000000).getReg .x12 = BitVec.ofNat 64 1 := rfl
  have hx13 : (riscvDimensionInitial p image basis 4000 10745699318157235
      10000000000000000).getReg .x13 = BitVec.ofNat 64 (inputLimbs p) := rfl
  -- memory permissions
  have hpIn : (dimensionRegions p 1 image 4000 10745699318157235 10000000000000000).permits
      image 2097160 8 false = true :=
    Hoare.permits_input image (by decide)
      (by simp only [inputBytes, DIMENSION_INPUT_BASE, hil]; decide) false
  have hpOut : (dimensionRegions p 1 image 4000 10745699318157235 10000000000000000).permits
      image 2097168 8 true = true :=
    Hoare.permits_output image
      (by simp only [riscvDimensionOutputBase, inputBytes, DIMENSION_INPUT_BASE, hil]; decide)
      (by simp only [riscvDimensionOutputBase, inputBytes, outputBytes, DIMENSION_INPUT_BASE,
            hil, hol]; decide) true
  -- the five-instruction chain
  have h0 := Running.enterSelf
    (riscvDimensionInitial p image basis 4000 10745699318157235 10000000000000000)
    (dimensionRegions p 1 image 4000 10745699318157235 10000000000000000) image (index := 0) rfl
  have h1 := h0.ld (rd := .x6) (rs1 := .x10) (off := 8) (addr := 2097160) (v := basis 0 0)
    rfl hpIn (by decide) (by decide)
    (init_entry hp (by omega) basis 0 0 _ _ _ _ hil (by decide))
  have h2 := h1.addi (rd := .x5) (rs1 := .x0) (imm := 1) (c := 1)
  have h3 := h2.beqTake (rs1 := .x12) (rs2 := .x13) (off := 160) (target := 42)
    (by simp [upd, hx12, hx13, hil])
  have h4 := h3.sd (rs1 := .x11) (rs2 := .x6) (off := 0) (addr := 2097168)
    (by rw [h3.regs]; simp only [upd, reduceCtorEq, reduceIte, hx11]; decide) hpOut (by decide) (by decide)
  have h5 := h4.addi (rd := .x10) (rs1 := .x0) (imm := 0) (c := 0)
  obtain ⟨hexit, hstate, hcyc⟩ := h5.finish (W := fuel)
    (by simp [upd, hx0]) (by simp [upd, hx0])
    (RiscvCandidate.fetch_of_code image _ 44 _ (by decide) h5.reaches.at_pc rfl)
    (by omega)
  refine ⟨hexit, le_trans hcyc (by omega), ?_⟩
  funext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [output_k1 hp1 hp, hstate, h5.mems]
  simp only [upd, reduceIte]
  exact toInt_iw hrlo hrhi

end HermiteSVP.Gauss
