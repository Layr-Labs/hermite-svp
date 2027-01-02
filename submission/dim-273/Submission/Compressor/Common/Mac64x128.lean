import Submission.Compressor.Common.StepLib

/-!
# Relocatable 64×128 → 192-bit Signed MAC & Centered Round-Shift

Pure-register, zero-branch, zero-memory-touch RV64IM building blocks parameterized
over abstract `(image : Image)` and `(base : Nat)`:

- `mac64x128Code` (18 instructions, 22 cycles): computes
  `(acc0, acc1, acc2) += w * (mlo + mhi * 2^64)` exactly in 192-bit two's complement
  (with `w : int64` in `x10`, `M = (x11, x12) : int128`, `acc = (x13, x14, x15) : int192`).
- `roundShift192Code P` (8 instructions, 8 cycles, for `64 < P < 128`): computes
  `x10 := (toInt192 x13 x14 x15 + 2^(P-1)) / 2^P` (Euclidean floor division `Int.ediv`),
  matching centered Babai rounding `babaiRoundSum`.
- `roundShift192At64Code` (6 instructions, 6 cycles, for `P = 64`).
-/

namespace Compressor.Common

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter

-- =====================================================================
-- Section 1: 128-bit & 192-bit Signed/Unsigned Word Reinterpretations
-- =====================================================================

/-- Signed 128-bit two's-complement integer stored as `(lo : uint64, hi : int64)`. -/
def toInt128 (lo hi : BitVec 64) : Int :=
  hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)

/-- Unsigned 192-bit integer stored as 3 little-endian 64-bit limbs. -/
def toNat192 (a0 a1 a2 : BitVec 64) : Nat :=
  a0.toNat + a1.toNat * 2 ^ 64 + a2.toNat * 2 ^ 128

/-- Signed 192-bit two's-complement integer stored as 3 little-endian 64-bit limbs. -/
def toInt192 (a0 a1 a2 : BitVec 64) : Int :=
  a2.toInt * (2 ^ 128 : Int) + (a1.toNat : Int) * (2 ^ 64 : Int) + (a0.toNat : Int)

theorem toNat192_lt (a0 a1 a2 : BitVec 64) : toNat192 a0 a1 a2 < 2 ^ 192 := by
  unfold toNat192
  have h0 := a0.isLt; have h1 := a1.isLt; have h2 := a2.isLt
  omega

theorem toInt192_bounds (a0 a1 a2 : BitVec 64) :
    -(2 ^ 191 : Int) ≤ toInt192 a0 a1 a2 ∧ toInt192 a0 a1 a2 < (2 ^ 191 : Int) := by
  unfold toInt192
  have h0 := a0.isLt; have h1 := a1.isLt
  have h2lo := a2.le_toInt; have h2hi := a2.toInt_lt
  constructor <;> omega

theorem toInt192_eq_toNat192_sub (a0 a1 a2 : BitVec 64) :
    toInt192 a0 a1 a2 =
      if a2.toNat < 2 ^ 63 then (toNat192 a0 a1 a2 : Int)
      else (toNat192 a0 a1 a2 : Int) - (2 ^ 192 : Int) := by
  unfold toInt192 toNat192
  rw [bv64_toInt_eq a2]
  by_cases h : a2.toNat < 2 ^ 63
  · simp only [h, ↓reduceIte]; push_cast; ring
  · simp only [h, ↓reduceIte]; push_cast; ring

theorem toInt192_eq_of_mod {a0 a1 a2 : BitVec 64} {val : Int}
    (hlo : -(2 ^ 191 : Int) ≤ val) (hhi : val < (2 ^ 191 : Int))
    (hmod : ((toNat192 a0 a1 a2 : Int) - val) % (2 ^ 192 : Int) = 0) :
    toInt192 a0 a1 a2 = val := by
  rw [toInt192_eq_toNat192_sub]
  have hlt := toNat192_lt a0 a1 a2
  have h0 := a0.isLt; have h1 := a1.isLt; have h2 := a2.isLt
  have hiff : toNat192 a0 a1 a2 < 2 ^ 191 ↔ a2.toNat < 2 ^ 63 := by
    unfold toNat192; omega
  have hdvd : (2 ^ 192 : Int) ∣ (toNat192 a0 a1 a2 : Int) - val :=
    Int.dvd_of_emod_eq_zero hmod
  obtain ⟨k, hk⟩ := hdvd
  by_cases ha : a2.toNat < 2 ^ 63
  · simp only [ha, ↓reduceIte]
    have hlt191 : toNat192 a0 a1 a2 < 2 ^ 191 := hiff.mpr ha
    have hk0 : k = 0 := by nlinarith
    omega
  · simp only [ha, ↓reduceIte]
    have hge191 : 2 ^ 191 ≤ toNat192 a0 a1 a2 := Nat.le_of_not_lt fun h => ha (hiff.mp h)
    have hk1 : k = 1 := by nlinarith
    omega

-- Helper: single limb add + carry bit preserves sum
private theorem add_carry_eq (a b : BitVec 64) :
    (a + b).toNat + (if BitVec.ult (a + b) b then 1#64 else 0#64).toNat * 2 ^ 64 =
      a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  by_cases hc : BitVec.ult (a + b) b = true
  · simp only [hc, ↓reduceIte]
    have hlt : (a + b).toNat < b.toNat := BitVec.ult_iff_toNat_lt.mp hc
    rw [BitVec.toNat_add] at hlt ⊢
    have h1 : (1#64).toNat = 1 := rfl
    rw [h1]; omega
  · have hcf : BitVec.ult (a + b) b = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    have hge : b.toNat ≤ (a + b).toNat :=
      Nat.le_of_not_lt fun h => hc (BitVec.ult_iff_toNat_lt.mpr h)
    rw [BitVec.toNat_add] at hge ⊢
    have h0 : (0#64).toNat = 0 := rfl
    rw [h0]; omega

-- =====================================================================
-- Section 2: `mac64x128Code` (18 instructions, 22 cycles, relocatable)
-- =====================================================================

/-- Relocatable 18-instruction 64×128 → 192-bit signed MAC block:
- Inputs: `x10 = w` (`int64`), `(x11, x12) = (mlo, mhi)` (`int128`),
  `(x13, x14, x15) = (acc0, acc1, acc2)` (`int192`).
- Clobbers temps `x5, x6, x7, x28, x29`; updates `x13, x14, x15`; preserves all other
  registers (`ra`, `sp`, `s0..s11`, `x10..x12`, `x16..x17`, `x30..x31`) and memory. -/
def mac64x128Code : List Instruction :=
  [ .base (.MUL    .x5  .x10 .x11)      -- 0:  p0_lo  = lo(w * mlo)
  , .base (.MULHSU .x6  .x10 .x11)      -- 1:  p0_hi  = hi_su(w * mlo)
  , .base (.SRAI   .x7  .x6  (63#6))    -- 2:  p0_sgn = sgn(p0_hi)
  , .base (.MUL    .x28 .x10 .x12)      -- 3:  p1_lo  = lo(w * mhi)
  , .base (.MULH   .x29 .x10 .x12)      -- 4:  p1_hi  = hi_ss(w * mhi)
  , .base (.ADD    .x13 .x13 .x5)       -- 5:  acc0'  = acc0 + p0_lo
  , .base (.SLTU   .x5  .x13 .x5)       -- 6:  c0     = carry(acc0 + p0_lo)
  , .base (.ADD    .x14 .x14 .x5)       -- 7:  t1     = acc1 + c0
  , .base (.SLTU   .x5  .x14 .x5)       -- 8:  c1a    = carry(acc1 + c0)
  , .base (.ADD    .x14 .x14 .x6)       -- 9:  t2     = t1 + p0_hi
  , .base (.SLTU   .x6  .x14 .x6)       -- 10: c1b    = carry(t1 + p0_hi)
  , .base (.ADD    .x14 .x14 .x28)      -- 11: acc1'  = t2 + p1_lo
  , .base (.SLTU   .x28 .x14 .x28)      -- 12: c1c    = carry(t2 + p1_lo)
  , .base (.ADD    .x15 .x15 .x7)       -- 13: acc2 += p0_sgn
  , .base (.ADD    .x15 .x15 .x29)      -- 14: acc2 += p1_hi
  , .base (.ADD    .x15 .x15 .x5)       -- 15: acc2 += c1a
  , .base (.ADD    .x15 .x15 .x6)       -- 16: acc2 += c1b
  , .base (.ADD    .x15 .x15 .x28)      -- 17: acc2 += c1c
  ]

theorem mac64x128Code_encodable : mac64x128Code.all isEncodable = true := by decide

/-- Registers preserved by `mac64x128Code`. -/
def MacPreserved (r : Reg) : Prop :=
  r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x28 ∧ r ≠ .x29

/-- Pure arithmetic soundness of the 192-bit MAC register update modulo `2^192`. -/
private theorem mac64x128_arith_mod (w mlo mhi a0 a1 a2 : BitVec 64) :
    let p0_lo  := w * mlo
    let p0_hi  := rv64_mulhsu w mlo
    let p0_sgn := BitVec.sshiftRight p0_hi 63
    let p1_lo  := w * mhi
    let p1_hi  := rv64_mulh w mhi
    let a0'    := a0 + p0_lo
    let c0     := if BitVec.ult a0' p0_lo then 1#64 else 0#64
    let t1     := a1 + c0
    let c1a    := if BitVec.ult t1 c0 then 1#64 else 0#64
    let t2     := t1 + p0_hi
    let c1b    := if BitVec.ult t2 p0_hi then 1#64 else 0#64
    let a1'    := t2 + p1_lo
    let c1c    := if BitVec.ult a1' p1_lo then 1#64 else 0#64
    let a2'    := a2 + p0_sgn + p1_hi + c1a + c1b + c1c
    ((toNat192 a0' a1' a2' : Int) -
      ((toNat192 a0 a1 a2 : Int) + w.toInt * toInt128 mlo mhi)) % (2 ^ 192 : Int) = 0 := by
  dsimp only
  set p0_lo  := w * mlo
  set p0_hi  := rv64_mulhsu w mlo
  set p0_sgn := BitVec.sshiftRight p0_hi 63
  set p1_lo  := w * mhi
  set p1_hi  := rv64_mulh w mhi
  set a0'    := a0 + p0_lo
  set c0     := if BitVec.ult a0' p0_lo then 1#64 else 0#64
  set t1     := a1 + c0
  set c1a    := if BitVec.ult t1 c0 then 1#64 else 0#64
  set t2     := t1 + p0_hi
  set c1b    := if BitVec.ult t2 p0_hi then 1#64 else 0#64
  set a1'    := t2 + p1_lo
  set c1c    := if BitVec.ult a1' p1_lo then 1#64 else 0#64
  have hc0  := add_carry_eq a0 p0_lo
  have hc1a := add_carry_eq a1 c0
  have hc1b := add_carry_eq t1 p0_hi
  have hc1c := add_carry_eq t2 p1_lo
  have hp0  := rv64_mulhsu_mul_combine w mlo
  have hp1  := rv64_mulh_mul_combine w mhi
  have hsgn : (p0_hi.toNat : Int) * (2 ^ 64 : Int) + (p0_sgn.toNat : Int) * (2 ^ 128 : Int) =
      p0_hi.toInt * (2 ^ 64 : Int) +
      (if p0_hi.toNat < 2 ^ 63 then 0 else (2 ^ 192 : Int)) := by
    rw [bv64_toInt_eq p0_hi, bv64_srai63_toNat p0_hi]
    by_cases h : p0_hi.toNat < 2 ^ 63
    · simp only [h, ↓reduceIte]; norm_num
    · simp only [h, ↓reduceIte]
      have h1 : ((2 ^ 64 - 1 : Nat) : Int) = (2 ^ 64 : Int) - 1 := by decide
      rw [h1]; push_cast; ring
  have hp1_nat : (p1_hi.toNat : Int) * (2 ^ 128 : Int) =
      p1_hi.toInt * (2 ^ 128 : Int) +
      (if p1_hi.toNat < 2 ^ 63 then 0 else (2 ^ 192 : Int)) := by
    rw [bv64_toInt_eq p1_hi]
    by_cases h : p1_hi.toNat < 2 ^ 63
    · simp only [h, ↓reduceIte]; norm_num
    · simp only [h, ↓reduceIte]; push_cast; ring
  have ha2' : ((a2 + p0_sgn + p1_hi + c1a + c1b + c1c).toNat : Int) % (2 ^ 64 : Int) =
      ((a2.toNat : Int) + p0_sgn.toNat + p1_hi.toNat + c1a.toNat + c1b.toNat + c1c.toNat) %
        (2 ^ 64 : Int) := by
    have hnat : (a2 + p0_sgn + p1_hi + c1a + c1b + c1c).toNat =
        (a2.toNat + p0_sgn.toNat + p1_hi.toNat + c1a.toNat + c1b.toNat + c1c.toNat) % 2 ^ 64 := by
      simp only [BitVec.toNat_add, Nat.mod_add_mod]
    rw [hnat]; omega
  obtain ⟨q2, hq2⟩ : ∃ q2 : Int,
      ((a2 + p0_sgn + p1_hi + c1a + c1b + c1c).toNat : Int) =
        (a2.toNat : Int) + p0_sgn.toNat + p1_hi.toNat + c1a.toNat + c1b.toNat + c1c.toNat -
          q2 * (2 ^ 64 : Int) := by
    have hd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp ha2')
    obtain ⟨k, hk⟩ := hd
    exact ⟨-k, by linarith⟩
  have hdiff :
      (toNat192 a0' a1' (a2 + p0_sgn + p1_hi + c1a + c1b + c1c) : Int) -
        ((toNat192 a0 a1 a2 : Int) + w.toInt * toInt128 mlo mhi) =
      (2 ^ 192 : Int) *
        (-q2 + (if p0_hi.toNat < 2 ^ 63 then 0 else 1) +
               (if p1_hi.toNat < 2 ^ 63 then 0 else 1)) := by
    have hc0'  : (a0'.toNat : Int) + (c0.toNat : Int) * 2 ^ 64 = a0.toNat + p0_lo.toNat := by exact_mod_cast hc0
    have hc1a' : (t1.toNat : Int) + (c1a.toNat : Int) * 2 ^ 64 = a1.toNat + c0.toNat := by exact_mod_cast hc1a
    have hc1b' : (t2.toNat : Int) + (c1b.toNat : Int) * 2 ^ 64 = t1.toNat + p0_hi.toNat := by exact_mod_cast hc1b
    have hc1c' : (a1'.toNat : Int) + (c1c.toNat : Int) * 2 ^ 64 = t2.toNat + p1_lo.toNat := by exact_mod_cast hc1c
    have hmul : w.toInt * toInt128 mlo mhi =
        (p1_hi.toInt * 2 ^ 64 + p1_lo.toNat) * 2 ^ 64 + (p0_hi.toInt * 2 ^ 64 + p0_lo.toNat) := by
      unfold toInt128; rw [hp1, hp0]; ring
    rw [hmul]
    unfold toNat192
    push_cast
    rw [hq2]
    split_ifs at hsgn hp1_nat ⊢ <;> linarith
  rw [hdiff, Int.mul_emod_right]

/-- Exact relocatable specification of `mac64x128Code` (18 steps, 22 cycles, modulo `2^192`). -/
theorem mac64x128_step {regions : MemoryRegions} {image : Image} {base : Nat} {s : State}
    (hslice : SliceAt image base mac64x128Code)
    (hpc : s.pc = pcAt base) :
    ∃ s' : State, GuardedRuns regions image s s' 18 22 ∧
      s'.pc = pcAt (base + 18) ∧
      s'.mem = s.mem ∧
      (∀ r, MacPreserved r → s'.getReg r = s.getReg r) ∧
      ((toNat192 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) : Int) -
        ((toNat192 (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) : Int) +
          (s.getReg .x10).toInt * toInt128 (s.getReg .x11) (s.getReg .x12))) % (2 ^ 192 : Int) = 0 := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  -- Chunk 1: products & sign-extension (instructions 0..4, 5 steps, 9 cycles)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_mulhsu_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ :=
    step_srai_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx29_5, hr5⟩ :=
    step_mulh_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 (by decide)
  have h5_x5  : s5.getReg .x5  = s.getReg .x10 * s.getReg .x11 := by
    rw [hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hx5_1]
  have h5_x6  : s5.getReg .x6  = rv64_mulhsu (s.getReg .x10) (s.getReg .x11) := by
    rw [hr5 .x6 (by decide), hr4 .x6 (by decide), hr3 .x6 (by decide), hx6_2,
        hr1 .x10 (by decide), hr1 .x11 (by decide)]
  have h5_x7  : s5.getReg .x7  = BitVec.sshiftRight (rv64_mulhsu (s.getReg .x10) (s.getReg .x11)) 63 := by
    rw [hr5 .x7 (by decide), hr4 .x7 (by decide), hx7_3, hx6_2,
        hr1 .x10 (by decide), hr1 .x11 (by decide)]; rfl
  have h5_x28 : s5.getReg .x28 = s.getReg .x10 * s.getReg .x12 := by
    rw [hr5 .x28 (by decide), hx28_4,
        hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide),
        hr3 .x12 (by decide), hr2 .x12 (by decide), hr1 .x12 (by decide)]
  have h5_x29 : s5.getReg .x29 = rv64_mulh (s.getReg .x10) (s.getReg .x12) := by
    rw [hx29_5,
        hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide),
        hr4 .x12 (by decide), hr3 .x12 (by decide), hr2 .x12 (by decide), hr1 .x12 (by decide)]
  have h5_oth : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → s5.getReg r = s.getReg r :=
    fun r h5 h6 h7 h28 h29 =>
      (hr5 r h29).trans ((hr4 r h28).trans ((hr3 r h7).trans ((hr2 r h6).trans (hr1 r h5))))
  -- Chunk 2: limb 0 + limb 1 adds & carries (instructions 5..12, 8 steps, 8 cycles)
  obtain ⟨s6, r6, hpc6, hm6, hx13_6, hr6⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx14_8, hr8⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx14_10, hr10⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx14_12, hr12⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc11) hpc11 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx28_13, hr13⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc12) hpc12 (by decide)
  -- Chunk 3: limb 2 accumulation (instructions 13..17, 5 steps, 5 cycles)
  obtain ⟨s14, r14, hpc14, hm14, hx15_14, hr14⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc13) hpc13 (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx15_15, hr15⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc14) hpc14 (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx15_16, hr16⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc15) hpc15 (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx15_17, hr17⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc16) hpc16 (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hx15_18, hr18⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpc17) hpc17 (by decide)
  -- Track final x13, x14, x15 values
  set w := s.getReg .x10; set mlo := s.getReg .x11; set mhi := s.getReg .x12
  set a0 := s.getReg .x13; set a1 := s.getReg .x14; set a2 := s.getReg .x15
  set p0_lo := w * mlo; set p0_hi := rv64_mulhsu w mlo; set p0_sgn := BitVec.sshiftRight p0_hi 63
  set p1_lo := w * mhi; set p1_hi := rv64_mulh w mhi
  have h6_13 : s6.getReg .x13 = a0 + p0_lo := by
    rw [hx13_6, h5_oth .x13 (by decide) (by decide) (by decide) (by decide) (by decide), h5_x5]
  have h7_5 : s7.getReg .x5 = if BitVec.ult (a0 + p0_lo) p0_lo then 1#64 else 0#64 := by
    rw [hx5_7, h6_13, hr6 .x5 (by decide), h5_x5]
  have h8_14 : s8.getReg .x14 = a1 + s7.getReg .x5 := by
    rw [hx14_8, hr7 .x14 (by decide), hr6 .x14 (by decide),
        h5_oth .x14 (by decide) (by decide) (by decide) (by decide) (by decide)]
  have h9_5 : s9.getReg .x5 = if BitVec.ult (s8.getReg .x14) (s7.getReg .x5) then 1#64 else 0#64 := by
    rw [hx5_9, hr8 .x5 (by decide)]
  have h10_14 : s10.getReg .x14 = s8.getReg .x14 + p0_hi := by
    rw [hx14_10, hr9 .x14 (by decide), hr9 .x6 (by decide), hr8 .x6 (by decide),
        hr7 .x6 (by decide), hr6 .x6 (by decide), h5_x6]
  have h11_6 : s11.getReg .x6 = if BitVec.ult (s10.getReg .x14) p0_hi then 1#64 else 0#64 := by
    rw [hx6_11, hr10 .x6 (by decide), hr9 .x6 (by decide), hr8 .x6 (by decide),
        hr7 .x6 (by decide), hr6 .x6 (by decide), h5_x6]
  have h12_14 : s12.getReg .x14 = s10.getReg .x14 + p1_lo := by
    rw [hx14_12, hr11 .x14 (by decide), hr11 .x28 (by decide), hr10 .x28 (by decide),
        hr9 .x28 (by decide), hr8 .x28 (by decide), hr7 .x28 (by decide), hr6 .x28 (by decide), h5_x28]
  have h13_28 : s13.getReg .x28 = if BitVec.ult (s12.getReg .x14) p1_lo then 1#64 else 0#64 := by
    rw [hx28_13, hr12 .x28 (by decide), hr11 .x28 (by decide), hr10 .x28 (by decide),
        hr9 .x28 (by decide), hr8 .x28 (by decide), hr7 .x28 (by decide), hr6 .x28 (by decide), h5_x28]
  have h13_oth : ∀ r, MacPreserved r → s13.getReg r = s.getReg r := fun r hp => by
    have ⟨h5, h6, h7, h13, h14, _, h28, h29⟩ := hp
    exact (hr13 r h28).trans ((hr12 r h14).trans ((hr11 r h6).trans ((hr10 r h14).trans
      ((hr9 r h5).trans ((hr8 r h14).trans ((hr7 r h5).trans ((hr6 r h13).trans
        (h5_oth r h5 h6 h7 h28 h29))))))))
  have h18_13 : s18.getReg .x13 = a0 + p0_lo := by
    rw [hr18 .x13 (by decide), hr17 .x13 (by decide), hr16 .x13 (by decide), hr15 .x13 (by decide),
        hr14 .x13 (by decide), hr13 .x13 (by decide), hr12 .x13 (by decide), hr11 .x13 (by decide),
        hr10 .x13 (by decide), hr9 .x13 (by decide), hr8 .x13 (by decide), hr7 .x13 (by decide), h6_13]
  have h18_14 : s18.getReg .x14 = s12.getReg .x14 := by
    rw [hr18 .x14 (by decide), hr17 .x14 (by decide), hr16 .x14 (by decide), hr15 .x14 (by decide),
        hr14 .x14 (by decide), hr13 .x14 (by decide)]
  have h13_15 : s13.getReg .x15 = a2 := by
    rw [hr13 .x15 (by decide), hr12 .x15 (by decide), hr11 .x15 (by decide), hr10 .x15 (by decide),
        hr9 .x15 (by decide), hr8 .x15 (by decide), hr7 .x15 (by decide), hr6 .x15 (by decide),
        h5_oth .x15 (by decide) (by decide) (by decide) (by decide) (by decide)]
  have h13_7 : s13.getReg .x7 = p0_sgn := by
    rw [hr13 .x7 (by decide), hr12 .x7 (by decide), hr11 .x7 (by decide), hr10 .x7 (by decide),
        hr9 .x7 (by decide), hr8 .x7 (by decide), hr7 .x7 (by decide), hr6 .x7 (by decide), h5_x7]
  have h14_29 : s14.getReg .x29 = p1_hi := by
    rw [hr14 .x29 (by decide), hr13 .x29 (by decide), hr12 .x29 (by decide), hr11 .x29 (by decide),
        hr10 .x29 (by decide), hr9 .x29 (by decide), hr8 .x29 (by decide), hr7 .x29 (by decide),
        hr6 .x29 (by decide), h5_x29]
  have h15_5 : s15.getReg .x5 = s9.getReg .x5 := by
    rw [hr15 .x5 (by decide), hr14 .x5 (by decide), hr13 .x5 (by decide), hr12 .x5 (by decide),
        hr11 .x5 (by decide), hr10 .x5 (by decide)]
  have h16_6 : s16.getReg .x6 = s11.getReg .x6 := by
    rw [hr16 .x6 (by decide), hr15 .x6 (by decide), hr14 .x6 (by decide), hr13 .x6 (by decide),
        hr12 .x6 (by decide)]
  have h17_28 : s17.getReg .x28 = s13.getReg .x28 := by
    rw [hr17 .x28 (by decide), hr16 .x28 (by decide), hr15 .x28 (by decide), hr14 .x28 (by decide)]
  have h18_15 : s18.getReg .x15 =
      a2 + p0_sgn + p1_hi + s9.getReg .x5 + s11.getReg .x6 + s13.getReg .x28 := by
    rw [hx15_18, hx15_17, hx15_16, hx15_15, hx15_14, h13_15, h13_7, h14_29, h15_5, h16_6, h17_28]
  have hrun : GuardedRuns regions image s s18 18 22 :=
    ((((((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo
      r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15).thenDo r16).thenDo
      r17).thenDo r18
  refine ⟨s18, hrun, hpc18, ?_, ?_, ?_⟩
  · rw [hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  · intro r hp
    have h15 : r ≠ .x15 := hp.2.2.2.2.2.1
    exact (hr18 r h15).trans ((hr17 r h15).trans ((hr16 r h15).trans
      ((hr15 r h15).trans ((hr14 r h15).trans (h13_oth r hp)))))
  · rw [h18_13, h18_14, h18_15, h13_28, h12_14, h11_6, h10_14, h9_5, h8_14, h7_5]
    exact mac64x128_arith_mod w mlo mhi a0 a1 a2

/-- Exact signed 192-bit corollary of `mac64x128_step` when the updated sum stays in `[-2^191, 2^191)`. -/
theorem mac64x128_exact {regions : MemoryRegions} {image : Image} {base : Nat} {s : State}
    (hslice : SliceAt image base mac64x128Code)
    (hpc : s.pc = pcAt base)
    (hlo : -(2 ^ 191 : Int) ≤
      toInt192 (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) +
        (s.getReg .x10).toInt * toInt128 (s.getReg .x11) (s.getReg .x12))
    (hhi : toInt192 (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) +
        (s.getReg .x10).toInt * toInt128 (s.getReg .x11) (s.getReg .x12) < (2 ^ 191 : Int)) :
    ∃ s' : State, GuardedRuns regions image s s' 18 22 ∧
      s'.pc = pcAt (base + 18) ∧
      s'.mem = s.mem ∧
      (∀ r, MacPreserved r → s'.getReg r = s.getReg r) ∧
      toInt192 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) =
        toInt192 (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) +
          (s.getReg .x10).toInt * toInt128 (s.getReg .x11) (s.getReg .x12) := by
  obtain ⟨s', hr, hpc', hm', hpres, hmod⟩ := mac64x128_step (regions := regions) hslice hpc
  refine ⟨s', hr, hpc', hm', hpres, ?_⟩
  apply toInt192_eq_of_mod hlo hhi
  rw [toInt192_eq_toNat192_sub (s.getReg .x13) (s.getReg .x14) (s.getReg .x15)]
  by_cases h : (s.getReg .x15).toNat < 2 ^ 63
  · simp only [h, ↓reduceIte]; exact hmod
  · simp only [h, ↓reduceIte]
    have heq : (toNat192 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) : Int) -
        ((toNat192 (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) : Int) - (2 ^ 192 : Int) +
          (s.getReg .x10).toInt * toInt128 (s.getReg .x11) (s.getReg .x12)) =
        ((toNat192 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) : Int) -
          ((toNat192 (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) : Int) +
            (s.getReg .x10).toInt * toInt128 (s.getReg .x11) (s.getReg .x12))) + (2 ^ 192 : Int) := by ring
    rw [heq, Int.add_emod_right]; exact hmod

-- =====================================================================
-- Section 3: Centered Round-and-Shift `floor((acc + 2^(P-1)) / 2^P)`
-- =====================================================================

/-- Relocatable 8-instruction centered round-and-shift for `64 < P < 128`:
computes `x10 := (toInt192 x13 x14 x15 + 2^(P-1)) / 2^P` (Euclidean floor div),
clobbering only `x5, x6, x10, x14, x15`. -/
def roundShift192Code (P : Nat) : List Instruction :=
  let r : BitVec 6 := BitVec.ofNat 6 (P - 64)
  let r1 : BitVec 6 := BitVec.ofNat 6 (P - 65)
  let rc : BitVec 6 := BitVec.ofNat 6 (128 - P)
  [ .base (.ADDI .x5  .x0  (1 : BitVec 12))  -- 0: x5 = 1
  , .base (.SLLI .x5  .x5  r1)               -- 1: x5 = 2^(P - 65)
  , .base (.ADD  .x14 .x14 .x5)              -- 2: a1' = a1 + 2^(P - 65)
  , .base (.SLTU .x5  .x14 .x5)              -- 3: c1  = carry(a1 + 2^(P - 65))
  , .base (.ADD  .x15 .x15 .x5)              -- 4: a2' = a2 + c1
  , .base (.SRLI .x5  .x14 r)                -- 5: lo  = a1' >>> (P - 64)
  , .base (.SLLI .x6  .x15 rc)               -- 6: hi  = a2' <<< (128 - P)
  , .base (.OR   .x10 .x5  .x6)              -- 7: x10 = lo ||| hi
  ]

theorem roundShift192Code_encodable (P : Nat) : (roundShift192Code P).all isEncodable = true :=
  rfl

/-- Pure BitVec shift-combine lemma for `1 ≤ r < 64`:
`((a1 >>> r) ||| (a2 <<< (64 - r))).toNat = ((a1.toNat + a2.toNat * 2^64) / 2^r) % 2^64`. -/
private theorem bv64_shift_or_eq (a1 a2 : BitVec 64) {r : Nat} (hr0 : 0 < r) (hr64 : r < 64) :
    ((a1 >>> r) ||| (a2 <<< (64 - r))).toNat =
      ((a1.toNat + a2.toNat * 2 ^ 64) / 2 ^ r) % 2 ^ 64 := by
  have ha1 := a1.isLt; have ha2 := a2.isLt
  have h1 : (a1 >>> r).toNat = a1.toNat / 2 ^ r := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : (a2 <<< (64 - r)).toNat = (a2.toNat * 2 ^ (64 - r)) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hpow : 2 ^ 64 = 2 ^ r * 2 ^ (64 - r) := by
    rw [← Nat.pow_add, show r + (64 - r) = 64 by omega]
  have hlt1 : a1.toNat / 2 ^ r < 2 ^ (64 - r) := by
    have : a1.toNat < 2 ^ r * 2 ^ (64 - r) := hpow ▸ ha1
    exact Nat.div_lt_of_lt_mul this
  have hmod2 : (a2.toNat * 2 ^ (64 - r)) % 2 ^ 64 = (a2.toNat % 2 ^ r) * 2 ^ (64 - r) := by
    rw [hpow, Nat.mul_mod_mul_right]
  have hrem_lt : a2.toNat % 2 ^ r < 2 ^ r := Nat.mod_lt _ (by positivity)
  have hsum_lt : a1.toNat / 2 ^ r + (a2.toNat % 2 ^ r) * 2 ^ (64 - r) < 2 ^ 64 := by
    rw [hpow]
    have hmul : (a2.toNat % 2 ^ r) * 2 ^ (64 - r) ≤ (2 ^ r - 1) * 2 ^ (64 - r) :=
      Nat.mul_le_mul_right _ (by omega)
    have hadd : (2 ^ r - 1) * 2 ^ (64 - r) + 2 ^ (64 - r) = 2 ^ r * 2 ^ (64 - r) := by
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
      zify [hpos]; ring
    omega
  have hdisj : ((a1 >>> r) ||| (a2 <<< (64 - r))).toNat =
      a1.toNat / 2 ^ r + (a2.toNat % 2 ^ r) * 2 ^ (64 - r) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [BitVec.toNat_or, Nat.testBit_or, h1, h2, hmod2]
    have hmul_tb : ((a2.toNat % 2 ^ r) * 2 ^ (64 - r)).testBit i =
        (decide (64 - r ≤ i) && (a2.toNat % 2 ^ r).testBit (i - (64 - r))) := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    have hsum_tb : (a1.toNat / 2 ^ r + (a2.toNat % 2 ^ r) * 2 ^ (64 - r)).testBit i =
        if i < 64 - r then (a1.toNat / 2 ^ r).testBit i
        else (a2.toNat % 2 ^ r).testBit (i - (64 - r)) := by
      by_cases hi : i < 64 - r
      · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
        have hdvd : 2 ^ (i + 1) ∣ 2 ^ (64 - r) := Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨c, hc⟩ := hdvd
        have hdiv_eq : (a1.toNat / 2 ^ r + (a2.toNat % 2 ^ r) * 2 ^ (64 - r)) / 2 ^ i =
            (a1.toNat / 2 ^ r) / 2 ^ i + (a2.toNat % 2 ^ r) * (2 * c) := by
          rw [hc, show (a2.toNat % 2 ^ r) * (2 ^ (i + 1) * c) =
              ((a2.toNat % 2 ^ r) * (2 * c)) * 2 ^ i by rw [Nat.pow_succ]; ring,
              Nat.add_mul_div_right _ _ (by positivity)]
        rw [hdiv_eq]
        have hmod_eq : ((a1.toNat / 2 ^ r) / 2 ^ i + (a2.toNat % 2 ^ r) * (2 * c)) % 2 =
            ((a1.toNat / 2 ^ r) / 2 ^ i) % 2 := by
          rw [show (a2.toNat % 2 ^ r) * (2 * c) = 2 * ((a2.toNat % 2 ^ r) * c) by ring,
              Nat.add_mul_mod_self_left]
        rw [hmod_eq]
      · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
        have hpow_i : 2 ^ i = 2 ^ (64 - r) * 2 ^ (i - (64 - r)) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow_i, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
            Nat.div_eq_of_lt hlt1, Nat.zero_add]
    rw [hmul_tb, hsum_tb]
    by_cases hi : i < 64 - r
    · simp only [hi, show ¬(64 - r ≤ i) by omega, decide_false, Bool.false_and, Bool.or_false, ↓reduceIte]
    · have h0 : (a1.toNat / 2 ^ r).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [hi, show 64 - r ≤ i by omega, decide_true, Bool.true_and, h0, Bool.false_or, ↓reduceIte]
  rw [hdisj]
  have hdiv : (a1.toNat + a2.toNat * 2 ^ 64) / 2 ^ r =
      a1.toNat / 2 ^ r + a2.toNat * 2 ^ (64 - r) := by
    rw [hpow, show a2.toNat * (2 ^ r * 2 ^ (64 - r)) = (a2.toNat * 2 ^ (64 - r)) * 2 ^ r by ring,
        Nat.add_mul_div_right _ _ (by positivity)]
  rw [hdiv]
  have hdecomp : a2.toNat = a2.toNat % 2 ^ r + (a2.toNat / 2 ^ r) * 2 ^ r := by
    have hdm := Nat.div_add_mod a2.toNat (2 ^ r)
    rw [Nat.mul_comm] at hdm; omega
  have hsplit : a1.toNat / 2 ^ r + a2.toNat * 2 ^ (64 - r) =
      (a1.toNat / 2 ^ r + (a2.toNat % 2 ^ r) * 2 ^ (64 - r)) + (a2.toNat / 2 ^ r) * 2 ^ 64 := by
    conv_lhs => rw [hdecomp]
    rw [hpow]; ring
  rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsum_lt]

/-- Exact relocatable specification of `roundShift192Code P` (`64 < P < 128`, 8 steps, 8 cycles).
Computes `x10.toInt = (toInt192 a0 a1 a2 + 2^(P-1)) / 2^P` (Euclidean floor div) whenever the
rounded value stays inside `[-2^191, 2^191)` and the shifted quotient fits in signed 64-bit. -/
theorem roundShift192_spec {regions : MemoryRegions} {image : Image} {base P : Nat} {s : State}
    (hP_lo : 64 < P) (hP_hi : P < 128)
    (hslice : SliceAt image base (roundShift192Code P))
    (hpc : s.pc = pcAt base)
    (hsum_lo : -(2 ^ 191 : Int) ≤
      toInt192 (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) + (2 ^ (P - 1) : Int))
    (hsum_hi :
      toInt192 (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) + (2 ^ (P - 1) : Int) < (2 ^ 191 : Int))
    (hq_lo : -(2 ^ 63 : Int) ≤
      (toInt192 (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) + (2 ^ (P - 1) : Int)) / (2 ^ P : Int))
    (hq_hi :
      (toInt192 (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) + (2 ^ (P - 1) : Int)) / (2 ^ P : Int) <
        (2 ^ 63 : Int)) :
    ∃ s' : State, GuardedRuns regions image s s' 8 8 ∧
      s'.pc = pcAt (base + 8) ∧
      s'.mem = s.mem ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x10 → r ≠ .x14 → r ≠ .x15 → s'.getReg r = s.getReg r) ∧
      (s'.getReg .x10).toInt =
        (toInt192 (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) + (2 ^ (P - 1) : Int)) / (2 ^ P : Int) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (show 0 < 8 by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 1) (show 1 < 8 by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx14_3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 2) (show 2 < 8 by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 3) (show 3 < 8 by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx15_5, hr5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 4) (show 4 < 8 by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 5) (show 5 < 8 by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 6) (show 6 < 8 by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 7) (show 7 < 8 by decide) hpc7) hpc7 (by decide)
  set a0 := s.getReg .x13; set a1 := s.getReg .x14; set a2 := s.getReg .x15
  have hr_nat  : (BitVec.ofNat 6 (P - 64)).toNat = P - 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hr1_nat : (BitVec.ofNat 6 (P - 65)).toNat = P - 65 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrc_nat : (BitVec.ofNat 6 (128 - P)).toNat = 128 - P := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2_5 : s2.getReg .x5 = BitVec.ofNat 64 (2 ^ (P - 65)) := by
    rw [hx5_2, hx5_1, sext12_one, hr1_nat]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
        BitVec.toNat_ofNat]
  have h2_5_toNat : (s2.getReg .x5).toNat = 2 ^ (P - 65) := by
    rw [h2_5, bv64_toNat_eq (Nat.pow_lt_pow_right (by decide) (by omega))]
  have h3_14 : s3.getReg .x14 = a1 + s2.getReg .x5 := by
    rw [hx14_3, hr2 .x14 (by decide), hr1 .x14 (by decide)]
  have h4_5 : s4.getReg .x5 = if BitVec.ult (a1 + s2.getReg .x5) (s2.getReg .x5) then 1#64 else 0#64 := by
    rw [hx5_4, h3_14, hr3 .x5 (by decide)]
  have h5_15 : s5.getReg .x15 = a2 + s4.getReg .x5 := by
    rw [hx15_5, hr4 .x15 (by decide), hr3 .x15 (by decide), hr2 .x15 (by decide), hr1 .x15 (by decide)]
  have h8_10 : s8.getReg .x10 = (s3.getReg .x14 >>> (P - 64)) ||| (s5.getReg .x15 <<< (128 - P)) := by
    rw [hx10_8, hr7 .x5 (by decide), hx5_6, hr5 .x14 (by decide), hr4 .x14 (by decide),
        hx6_7, hr6 .x15 (by decide), hr_nat, hrc_nat]
  -- Now prove exact arithmetic!
  set T : Int := toInt192 a0 a1 a2 + (2 ^ (P - 1) : Int)
  have hT_mod : ((toNat192 a0 (s3.getReg .x14) (s5.getReg .x15) : Int) - T) % (2 ^ 192 : Int) = 0 := by
    have hc := add_carry_eq a1 (s2.getReg .x5)
    rw [← h4_5, ← h3_14, h2_5_toNat] at hc
    have hc' : ((s3.getReg .x14).toNat : Int) + ((s4.getReg .x5).toNat : Int) * 2 ^ 64 =
        a1.toNat + (2 ^ (P - 65) : Int) := by exact_mod_cast hc
    have ha2' : ((s5.getReg .x15).toNat : Int) % (2 ^ 64 : Int) =
        ((a2.toNat : Int) + (s4.getReg .x5).toNat) % (2 ^ 64 : Int) := by
      rw [h5_15, BitVec.toNat_add]; omega
    obtain ⟨k2, hk2⟩ : ∃ k2 : Int,
        ((s5.getReg .x15).toNat : Int) = (a2.toNat : Int) + (s4.getReg .x5).toNat - k2 * (2 ^ 64 : Int) := by
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp ha2')
      exact ⟨-k, by linarith⟩
    have hpowP : (2 ^ (P - 1) : Int) = (2 ^ (P - 65) : Int) * (2 ^ 64 : Int) := by
      rw [← pow_add, show P - 65 + 64 = P - 1 by omega]
    have hT_eq : T = (toNat192 a0 a1 a2 : Int) + (2 ^ (P - 1) : Int) -
        (if a2.toNat < 2 ^ 63 then 0 else (2 ^ 192 : Int)) := by
      dsimp [T]; rw [toInt192_eq_toNat192_sub]; split_ifs <;> omega
    have hdiff : (toNat192 a0 (s3.getReg .x14) (s5.getReg .x15) : Int) - T =
        (2 ^ 192 : Int) * (-k2 + if a2.toNat < 2 ^ 63 then 0 else 1) := by
      rw [hT_eq, hpowP]
      unfold toNat192; push_cast; rw [hk2]
      split_ifs <;> linarith
    rw [hdiff, Int.mul_emod_right]
  have hT_int : toInt192 a0 (s3.getReg .x14) (s5.getReg .x15) = T :=
    toInt192_eq_of_mod hsum_lo hsum_hi hT_mod
  have hx10_nat : (s8.getReg .x10).toNat =
      (toNat192 a0 (s3.getReg .x14) (s5.getReg .x15) / 2 ^ P) % 2 ^ 64 := by
    rw [h8_10, show 128 - P = 64 - (P - 64) by omega,
        bv64_shift_or_eq (s3.getReg .x14) (s5.getReg .x15) (by omega) (by omega)]
    have hdiv64 : toNat192 a0 (s3.getReg .x14) (s5.getReg .x15) / 2 ^ 64 =
        (s3.getReg .x14).toNat + (s5.getReg .x15).toNat * 2 ^ 64 := by
      unfold toNat192
      have h0 := a0.isLt
      have hrw : a0.toNat + (s3.getReg .x14).toNat * 2 ^ 64 + (s5.getReg .x15).toNat * 2 ^ 128 =
          a0.toNat + ((s3.getReg .x14).toNat + (s5.getReg .x15).toNat * 2 ^ 64) * 2 ^ 64 := by ring
      rw [hrw, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h0, Nat.zero_add]
    have hpowP : 2 ^ P = 2 ^ 64 * 2 ^ (P - 64) := by
      rw [← Nat.pow_add, show 64 + (P - 64) = P by omega]
    rw [hpowP, ← Nat.div_div_eq_div_mul, hdiv64]
  have hres : (s8.getReg .x10).toInt = T / (2 ^ P : Int) := by
    set q : Int := T / (2 ^ P : Int)
    have hU_eq : (toNat192 a0 (s3.getReg .x14) (s5.getReg .x15) : Int) =
        T + (if (s5.getReg .x15).toNat < 2 ^ 63 then 0 else (2 ^ 192 : Int)) := by
      rw [← hT_int, toInt192_eq_toNat192_sub]; split_ifs <;> omega
    have hdiv_int : ((toNat192 a0 (s3.getReg .x14) (s5.getReg .x15) / 2 ^ P : Nat) : Int) =
        q + (if (s5.getReg .x15).toNat < 2 ^ 63 then 0 else (2 ^ (192 - P) : Int)) := by
      have hcast : ((toNat192 a0 (s3.getReg .x14) (s5.getReg .x15) / 2 ^ P : Nat) : Int) =
          (toNat192 a0 (s3.getReg .x14) (s5.getReg .x15) : Int) / (2 ^ P : Int) := by
        exact_mod_cast (Int.natCast_ediv _ _)
      rw [hcast, hU_eq]
      split_ifs
      · rw [Int.add_zero, Int.add_zero]
      · have hp192 : (2 ^ 192 : Int) = (2 ^ (192 - P) : Int) * (2 ^ P : Int) := by
          rw [← pow_add, show 192 - P + P = 192 by omega]
        rw [hp192, Int.add_mul_ediv_right _ _ (by positivity)]
    have hmod64 : ((s8.getReg .x10).toNat : Int) = q % (2 ^ 64 : Int) := by
      rw [hx10_nat]
      have hcast : (((toNat192 a0 (s3.getReg .x14) (s5.getReg .x15) / 2 ^ P) % 2 ^ 64 : Nat) : Int) =
          ((toNat192 a0 (s3.getReg .x14) (s5.getReg .x15) / 2 ^ P : Nat) : Int) % (2 ^ 64 : Int) := by
        exact_mod_cast (Int.natCast_emod _ _)
      rw [hcast, hdiv_int]
      split_ifs
      · rw [Int.add_zero]
      · have hmul64 : (2 ^ (192 - P) : Int) = (2 ^ (128 - P) : Int) * (2 ^ 64 : Int) := by
          rw [← pow_add, show 128 - P + 64 = 192 - P by omega]
        rw [hmul64, Int.add_mul_emod_self_right]
    rw [bv64_toInt_eq, hmod64]
    by_cases hq : 0 ≤ q
    · have hqm : q % (2 ^ 64 : Int) = q := Int.emod_eq_of_lt hq (by omega)
      have hlt : (s8.getReg .x10).toNat < 2 ^ 63 := by omega
      simp only [hlt, hqm, ↓reduceIte]
    · have hqm : q % (2 ^ 64 : Int) = q + (2 ^ 64 : Int) := by
        rw [← Int.add_emod_right q _, Int.emod_eq_of_lt (by omega) (by omega)]
      have hge : ¬((s8.getReg .x10).toNat < 2 ^ 63) := by omega
      simp only [hge, hqm, ↓reduceIte]; push_cast; omega
  have hrun : GuardedRuns regions image s s8 8 8 :=
    ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8
  refine ⟨s8, hrun, hpc8, ?_, ?_, hres⟩
  · rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  · intro r h5 h6 h10 h14 h15
    exact (hr8 r h10).trans ((hr7 r h6).trans ((hr6 r h5).trans ((hr5 r h15).trans
      ((hr4 r h5).trans ((hr3 r h14).trans ((hr2 r h5).trans (hr1 r h5)))))))

end Compressor.Common
