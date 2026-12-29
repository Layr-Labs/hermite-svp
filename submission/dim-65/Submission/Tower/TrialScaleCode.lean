import Submission.Tower.Step3VecNormCode

/-!
# Relocatable Exact `4×3` Matrix Scaler `p · B_0` (`TrialScaleCode`)

100% relocatable `55`-instruction RV64IM leaf routine `scalePB0Code` (`≤ 66 * nEntries + 5` cyc,
zero hardcoded PCs, zero `DIVU`/`REMU`, zero `sorry`, zero `by simp`, zero stack, preserves
`IsBabaiSaved`), plus signed exactness corollary `getS4_eq_of_scalePB0`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

-- =====================================================================
-- Section 4: Relocatable `scalePB0Code` (55 Instrs, `4×3` Matrix Scale)
-- =====================================================================

/-- Relocatable 55-instruction exact low-256-bit `4×3` signed matrix scaler.
Inputs: `x10 = dstPtr`, `x11 = srcPtr`, `x12 = pPtr` (4w with `pPtr[3] = 0`), `x13 = nEntries`,
`x1 = pcAt ret`. Writes `dst[idx] = (src[idx] * p) mod 2^256` for all `idx < nEntries`! -/
def scalePB0Code : List Instruction :=
  [ .base (.LD    .x14 .x12 (0 : BitVec 12))         -- 0:  p0 = pPtr[0]
  , .base (.LD    .x15 .x12 (BitVec.ofNat 12 8))     -- 1:  p1 = pPtr[1]
  , .base (.LD    .x16 .x12 (BitVec.ofNat 12 16))    -- 2:  p2 = pPtr[2]
  , .base (.BEQ   .x13 .x0  (relBranchOff 3 54))     -- 3:  if nEntries == 0 goto ret (54)
  -- Pass 0 [4..22]: dst[0] = r0; x17 = r1; x31 = r2; x12 = r3; x5..x7 = x0..x2
  , .base (.LD    .x5  .x11 (0 : BitVec 12))         -- 4:  x0
  , .base (.MUL   .x17 .x5  .x14)                    -- 5:  r0 = x0 * p0
  , .base (.SD    .x10 .x17 (0 : BitVec 12))         -- 6:  dst[0] = r0
  , .base (.MULHU .x28 .x5  .x14)                    -- 7:  c0 = mulhu(x0, p0)
  , .base (.LD    .x6  .x11 (BitVec.ofNat 12 8))     -- 8:  x1
  , .base (.MUL   .x17 .x6  .x14)                    -- 9:  lo = x1 * p0
  , .base (.MULHU .x29 .x6  .x14)                    -- 10: hi = mulhu(x1, p0)
  , .base (.ADD   .x17 .x17 .x28)                    -- 11: r1 = lo + c0
  , .base (.SLTU  .x30 .x17 .x28)                    -- 12: k = carry
  , .base (.ADD   .x28 .x29 .x30)                    -- 13: c1 = hi + k
  , .base (.LD    .x7  .x11 (BitVec.ofNat 12 16))    -- 14: x2
  , .base (.MUL   .x31 .x7  .x14)                    -- 15: lo = x2 * p0
  , .base (.MULHU .x29 .x7  .x14)                    -- 16: hi = mulhu(x2, p0)
  , .base (.ADD   .x31 .x31 .x28)                    -- 17: r2 = lo + c1
  , .base (.SLTU  .x30 .x31 .x28)                    -- 18: k = carry
  , .base (.ADD   .x28 .x29 .x30)                    -- 19: c2 = hi + k
  , .base (.LD    .x12 .x11 (BitVec.ofNat 12 24))    -- 20: x3
  , .base (.MUL   .x29 .x12 .x14)                    -- 21: lo = x3 * p0
  , .base (.ADD   .x12 .x29 .x28)                    -- 22: r3 = lo + c2
  -- Pass 1 [23..39]: dst[1] = r1'; x31 = r2'; x12 = r3'
  , .base (.MUL   .x28 .x5  .x15)                    -- 23: lo = x0 * p1
  , .base (.MULHU .x29 .x5  .x15)                    -- 24: hi = mulhu(x0, p1)
  , .base (.ADD   .x17 .x17 .x28)                    -- 25: r1' = r1 + lo
  , .base (.SLTU  .x30 .x17 .x28)                    -- 26: k = carry
  , .base (.SD    .x10 .x17 (BitVec.ofNat 12 8))     -- 27: dst[1] = r1'
  , .base (.ADD   .x28 .x29 .x30)                    -- 28: c1 = hi + k
  , .base (.MUL   .x17 .x6  .x15)                    -- 29: lo = x1 * p1
  , .base (.MULHU .x29 .x6  .x15)                    -- 30: hi = mulhu(x1, p1)
  , .base (.ADD   .x17 .x17 .x28)                    -- 31: t = lo + c1
  , .base (.SLTU  .x30 .x17 .x28)                    -- 32: k1 = carry
  , .base (.ADD   .x28 .x29 .x30)                    -- 33: c' = hi + k1
  , .base (.ADD   .x31 .x31 .x17)                    -- 34: r2' = r2 + t
  , .base (.SLTU  .x30 .x31 .x17)                    -- 35: k2 = carry
  , .base (.ADD   .x28 .x28 .x30)                    -- 36: c2 = c' + k2
  , .base (.MUL   .x17 .x7  .x15)                    -- 37: lo = x2 * p1
  , .base (.ADD   .x12 .x12 .x17)                    -- 38: r3 + lo
  , .base (.ADD   .x12 .x12 .x28)                    -- 39: r3' = r3 + lo + c2
  -- Pass 2 [40..49]: dst[2] = r2''; dst[3] = r3''
  , .base (.MUL   .x28 .x5  .x16)                    -- 40: lo = x0 * p2
  , .base (.MULHU .x29 .x5  .x16)                    -- 41: hi = mulhu(x0, p2)
  , .base (.ADD   .x31 .x31 .x28)                    -- 42: r2'' = r2' + lo
  , .base (.SLTU  .x30 .x31 .x28)                    -- 43: k = carry
  , .base (.SD    .x10 .x31 (BitVec.ofNat 12 16))    -- 44: dst[2] = r2''
  , .base (.ADD   .x28 .x29 .x30)                    -- 45: c2 = hi + k
  , .base (.MUL   .x17 .x6  .x16)                    -- 46: lo = x1 * p2
  , .base (.ADD   .x12 .x12 .x17)                    -- 47: r3' + lo
  , .base (.ADD   .x12 .x12 .x28)                    -- 48: r3'' = r3' + lo + c2
  , .base (.SD    .x10 .x12 (BitVec.ofNat 12 24))    -- 49: dst[3] = r3''
  -- Footer [50..54]:
  , .base (.ADDI  .x10 .x10 (BitVec.ofNat 12 32))    -- 50: dst += 32
  , .base (.ADDI  .x11 .x11 (BitVec.ofNat 12 32))    -- 51: src += 32
  , .base (.ADDI  .x13 .x13 (BitVec.ofInt 12 (-1)))  -- 52: cnt -= 1
  , .base (.BNE   .x13 .x0  (relBranchOff 53 4))     -- 53: if cnt != 0 goto 4
  , .base (.JALR  .x0  .x1  (0 : BitVec 12))         -- 54: ret
  ]

theorem scalePB0Code_length : scalePB0Code.length = 55 := rfl

theorem scalePB0Code_encodable : scalePB0Code.all isEncodable = true := by
  simp only [scalePB0Code, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even]
  rfl

/-- Pure `mulAdd2_carry`: `(lo + c1) + r2` with `c2 = (hi + k1) + k2` has ZERO overflow in `c2`. -/
private theorem mul_add2_carry (x p c1 r2 : BitVec 64) :
    let lo := x * p
    let hi := rv64_mulhu x p
    let t := lo + c1
    let k1 := if BitVec.ult t c1 then 1#64 else 0#64
    let c' := hi + k1
    let r2' := r2 + t
    let k2 := if BitVec.ult r2' t then 1#64 else 0#64
    let c2 := c' + k2
    c2.toNat = c'.toNat + k2.toNat ∧
    r2'.toNat + c2.toNat * 2 ^ 64 = r2.toNat + x.toNat * p.toNat + c1.toNat := by
  dsimp only
  have hm := mul_carry_step x p c1
  have ha := add_carry_eq_right r2 (x * p + c1)
  have hx := x.isLt; have hp := p.isLt; have hc1 := c1.isLt; have hr2 := r2.isLt
  have hsum : (r2 + (x * p + c1)).toNat +
      ((rv64_mulhu x p + (if BitVec.ult (x * p + c1) c1 then 1#64 else 0#64)).toNat +
        (if BitVec.ult (r2 + (x * p + c1)) (x * p + c1) then 1#64 else 0#64).toNat) * 2 ^ 64 =
      r2.toNat + x.toNat * p.toNat + c1.toNat := by linarith [hm.2, ha]
  have hprod : x.toNat * p.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hlt : r2.toNat + x.toNat * p.toNat + c1.toNat < 2 ^ 64 * 2 ^ 64 := by omega
  have hc2_lt : (rv64_mulhu x p + (if BitVec.ult (x * p + c1) c1 then 1#64 else 0#64)).toNat +
      (if BitVec.ult (r2 + (x * p + c1)) (x * p + c1) then 1#64 else 0#64).toNat < 2 ^ 64 := by omega
  have hc2_eq : ((rv64_mulhu x p + (if BitVec.ult (x * p + c1) c1 then 1#64 else 0#64)) +
      (if BitVec.ult (r2 + (x * p + c1)) (x * p + c1) then 1#64 else 0#64)).toNat =
      (rv64_mulhu x p + (if BitVec.ult (x * p + c1) c1 then 1#64 else 0#64)).toNat +
      (if BitVec.ult (r2 + (x * p + c1)) (x * p + c1) then 1#64 else 0#64).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hc2_lt]
  exact ⟨hc2_eq, by rw [hc2_eq]; exact hsum⟩

/-- Helper 1: Pass 0 `[4..22] → 23` (`19` steps, `26` cycles). -/
private theorem scalePB0_pass0 {regions : MemoryRegions} {image : Image}
    {base dst src : Nat} {p0 : BitVec 64} {st : State}
    (hslice : SliceAt image base scalePB0Code)
    (hDst : BufOk regions image dst 4 true)
    (hSrc : BufOk regions image src 4 false)
    (hdisj : dst + 32 ≤ src ∨ src + 32 ≤ dst)
    (hpc : st.pc = pcAt (base + 4))
    (hx10 : st.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : st.getReg .x11 = BitVec.ofNat 64 src)
    (hx14 : st.getReg .x14 = p0) :
    let x0 := rdW st (src + 0); let x1 := rdW st (src + 8)
    let x2 := rdW st (src + 16); let x3 := rdW st (src + 24)
    ∃ u : State, GuardedRuns regions image st u 19 26 ∧
      u.pc = pcAt (base + 23) ∧
      MemOnlyIn st u dst (dst + 8) ∧
      u.getReg .x5 = x0 ∧ u.getReg .x6 = x1 ∧ u.getReg .x7 = x2 ∧
      ((rdW u (dst + 0)).toNat + (u.getReg .x17).toNat * 2 ^ 64 +
        (u.getReg .x31).toNat * 2 ^ 128 + (u.getReg .x12).toNat * 2 ^ 192) % 2 ^ 256 =
      ((x0.toNat + x1.toNat * 2 ^ 64 + x2.toNat * 2 ^ 128 + x3.toNat * 2 ^ 192) * p0.toNat) % 2 ^ 256 ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x12 ∧ r ≠ .x17 ∧
        r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 → u.getReg r = st.getReg r) := by
  have hSrcLt := hSrc.lt_pow64
  obtain ⟨u1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc)
      hpc hSrc (i := 0) (by decide) (by rw [hx11, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨u2, r2, hpc2, hm2, hx17_2, hr2⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨u3, r3, hpc3, hrd3, hoth3, hr3⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc2)
      hpc2 hDst (i := 0) (by decide)
      (by rw [hr2 .x10 (by decide), hr1 .x10 (by decide), hx10, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
  obtain ⟨u4, r4, hpc4, hm4, hx28_4, hr4⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc3) hpc3 (by decide)
  have hx11_4 : u4.getReg .x11 = BitVec.ofNat 64 src :=
    (hr4 .x11 (by decide)).trans ((hr3 .x11).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11)))
  have hx14_4 : u4.getReg .x14 = p0 :=
    (hr4 .x14 (by decide)).trans ((hr3 .x14).trans ((hr2 .x14 (by decide)).trans ((hr1 .x14 (by decide)).trans hx14)))
  obtain ⟨u5, r5, hpc5, hm5, hx6_5, hr5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc4)
      hpc4 hSrc (i := 1) (by decide) (by rw [hx11_4, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u6, r6, hpc6, hm6, hx17_6, hr6⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨u7, r7, hpc7, hm7, hx29_7, hr7⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨u8, r8, hpc8, hm8, hx17_8, hr8⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨u9, r9, hpc9, hm9, hx30_9, hr9⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨u10, r10, hpc10, hm10, hx28_10, hr10⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc9) hpc9 (by decide)
  have hx11_10 : u10.getReg .x11 = BitVec.ofNat 64 src :=
    (hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans
      ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans hx11_4)))))
  have hx14_10 : u10.getReg .x14 = p0 :=
    (hr10 .x14 (by decide)).trans ((hr9 .x14 (by decide)).trans ((hr8 .x14 (by decide)).trans
      ((hr7 .x14 (by decide)).trans ((hr6 .x14 (by decide)).trans ((hr5 .x14 (by decide)).trans hx14_4)))))
  obtain ⟨u11, r11, hpc11, hm11, hx7_11, hr11⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc10)
      hpc10 hSrc (i := 2) (by decide) (by rw [hx11_10, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u12, r12, hpc12, hm12, hx31_12, hr12⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc11) hpc11 (by decide)
  obtain ⟨u13, r13, hpc13, hm13, hx29_13, hr13⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc12) hpc12 (by decide)
  obtain ⟨u14, r14, hpc14, hm14, hx31_14, hr14⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpc13) hpc13 (by decide)
  obtain ⟨u15, r15, hpc15, hm15, hx30_15, hr15⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc14) hpc14 (by decide)
  obtain ⟨u16, r16, hpc16, hm16, hx28_16, hr16⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpc15) hpc15 (by decide)
  have hx11_16 : u16.getReg .x11 = BitVec.ofNat 64 src :=
    (hr16 .x11 (by decide)).trans ((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans
      ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans hx11_10)))))
  have hx14_16 : u16.getReg .x14 = p0 :=
    (hr16 .x14 (by decide)).trans ((hr15 .x14 (by decide)).trans ((hr14 .x14 (by decide)).trans
      ((hr13 .x14 (by decide)).trans ((hr12 .x14 (by decide)).trans ((hr11 .x14 (by decide)).trans hx14_10)))))
  obtain ⟨u17, r17, hpc17, hm17, hx12_17, hr17⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpc16)
      hpc16 hSrc (i := 3) (by decide) (by rw [hx11_16, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u18, r18, hpc18, hm18, hx29_18, hr18⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpc17) hpc17 (by decide)
  obtain ⟨u19, r19, hpc19, hm19, hx12_19, hr19⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpc18) hpc18 (by decide)
  have r1_10 := ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10
  have r11_19 := (((((((r11.thenDo r12).thenDo r13).thenDo r14).thenDo r15).thenDo r16).thenDo r17).thenDo r18).thenDo r19
  have hm19_3 : u19.mem = u3.mem :=
    hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans
      (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4))))))))))))))
  have hm2_st : u2.mem = st.mem := hm2.trans hm1
  have hmo : MemOnlyIn st u19 dst (dst + 8) :=
    (MemOnlyIn.of_mem_eq hm2_st _ _).trans
      ((show MemOnlyIn u2 u3 dst (dst + 8) from fun a ha hd => hoth3 a ha (by omega)).trans
        (MemOnlyIn.of_mem_eq hm19_3 _ _))
  set x0 := rdW st (src + 0); set x1 := rdW st (src + 8)
  set x2 := rdW st (src + 16); set x3 := rdW st (src + 24)
  have hx0 : u1.getReg .x5 = x0 := hx5_1
  have hx1 : u5.getReg .x6 = x1 := by
    rw [hx6_5]; have : rdW u4 (src + 8) = rdW u3 (src + 8) := by unfold rdW MachineState.getMem; rw [hm4]
    rw [show src + 8 * 1 = src + 8 by omega, this, hoth3 _ (by omega) (by omega)]
    unfold rdW MachineState.getMem; rw [hm2_st]; rfl
  have hx2 : u11.getReg .x7 = x2 := by
    rw [hx7_11]
    have hmu10 : u10.mem = u3.mem := hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4)))))
    have : rdW u10 (src + 16) = rdW u3 (src + 16) := by unfold rdW MachineState.getMem; rw [hmu10]
    rw [show src + 8 * 2 = src + 16 by omega, this, hoth3 _ (by omega) (by omega)]
    unfold rdW MachineState.getMem; rw [hm2_st]; rfl
  have hx3 : u17.getReg .x12 = x3 := by
    rw [hx12_17]
    have hmu16 : u16.mem = u3.mem := hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans
      (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4)))))))))))
    have : rdW u16 (src + 24) = rdW u3 (src + 24) := by unfold rdW MachineState.getMem; rw [hmu16]
    rw [show src + 8 * 3 = src + 24 by omega, this, hoth3 _ (by omega) (by omega)]
    unfold rdW MachineState.getMem; rw [hm2_st]; rfl
  -- Exact limb expressions:
  have hr0_eq : rdW u19 (dst + 0) = x0 * p0 := by
    have : rdW u19 (dst + 0) = rdW u3 (dst + 8 * 0) := by unfold rdW MachineState.getMem; rw [hm19_3, Nat.mul_zero]
    rw [this, hrd3, hx17_2, hx0, hr1 .x14 (by decide), hx14]
  have hc0_eq : u4.getReg .x28 = rv64_mulhu x0 p0 := by
    rw [hx28_4, hr3 .x5, hr2 .x5 (by decide), hx0, hr3 .x14, hr2 .x14 (by decide), hr1 .x14 (by decide), hx14]
  set c0 := rv64_mulhu x0 p0
  have hr1_eq : u8.getReg .x17 = x1 * p0 + c0 := by
    rw [hx17_8, hr7 .x17 (by decide), hx17_6, hx1, hr5 .x14 (by decide), hx14_4,
        hr7 .x28 (by decide), hr6 .x28 (by decide), hr5 .x28 (by decide), hc0_eq]
  have hc1_eq : u10.getReg .x28 = rv64_mulhu x1 p0 + (if BitVec.ult (x1 * p0 + c0) c0 then 1#64 else 0#64) := by
    rw [hx28_10, hr9 .x29 (by decide), hr8 .x29 (by decide), hx29_7, hr6 .x6 (by decide), hx1,
        hr6 .x14 (by decide), hr5 .x14 (by decide), hx14_4, hx30_9, hr1_eq,
        hr8 .x28 (by decide), hr7 .x28 (by decide), hr6 .x28 (by decide), hr5 .x28 (by decide), hc0_eq]
  set c1 := u10.getReg .x28
  have hr2_eq : u14.getReg .x31 = x2 * p0 + c1 := by
    rw [hx31_14, hr13 .x31 (by decide), hx31_12, hx2, hr11 .x14 (by decide), hx14_10,
        hr13 .x28 (by decide), hr12 .x28 (by decide), hr11 .x28 (by decide)]
  have hc2_eq : u16.getReg .x28 = rv64_mulhu x2 p0 + (if BitVec.ult (x2 * p0 + c1) c1 then 1#64 else 0#64) := by
    rw [hx28_16, hr15 .x29 (by decide), hr14 .x29 (by decide), hx29_13, hr12 .x7 (by decide), hx2,
        hr12 .x14 (by decide), hr11 .x14 (by decide), hx14_10, hx30_15, hr2_eq,
        hr14 .x28 (by decide), hr13 .x28 (by decide), hr12 .x28 (by decide), hr11 .x28 (by decide)]
  set c2 := u16.getReg .x28
  have hr3_eq : u19.getReg .x12 = x3 * p0 + c2 := by
    rw [hx12_19, hx29_18, hx3, hr17 .x14 (by decide), hx14_16, hr18 .x28 (by decide), hr17 .x28 (by decide)]
  have hr1_19 : u19.getReg .x17 = x1 * p0 + c0 :=
    (hr19 .x17 (by decide)).trans ((hr18 .x17 (by decide)).trans ((hr17 .x17 (by decide)).trans
      ((hr16 .x17 (by decide)).trans ((hr15 .x17 (by decide)).trans ((hr14 .x17 (by decide)).trans
        ((hr13 .x17 (by decide)).trans ((hr12 .x17 (by decide)).trans ((hr11 .x17 (by decide)).trans
          ((hr10 .x17 (by decide)).trans ((hr9 .x17 (by decide)).trans hr1_eq))))))))))
  have hr2_19 : u19.getReg .x31 = x2 * p0 + c1 :=
    (hr19 .x31 (by decide)).trans ((hr18 .x31 (by decide)).trans ((hr17 .x31 (by decide)).trans
      ((hr16 .x31 (by decide)).trans ((hr15 .x31 (by decide)).trans hr2_eq))))
  -- Modular identity mod 2^256 (zero `omega` with `2^256`!):
  have hmod256 :
      ((rdW u19 (dst + 0)).toNat + (u19.getReg .x17).toNat * 2 ^ 64 +
        (u19.getReg .x31).toNat * 2 ^ 128 + (u19.getReg .x12).toNat * 2 ^ 192) % 2 ^ 256 =
      ((x0.toNat + x1.toNat * 2 ^ 64 + x2.toNat * 2 ^ 128 + x3.toNat * 2 ^ 192) * p0.toNat) % 2 ^ 256 := by
    rw [hr0_eq, hr1_19, hr2_19, hr3_eq]
    have hm0 := rv64_mul_mulhu_combine x0 p0
    have hm1 := (mul_carry_step x1 p0 c0).2
    have hm2 := (mul_carry_step x2 p0 c1).2
    have hm3 : (x3 * p0 + c2).toNat + ((x3.toNat * p0.toNat + c2.toNat) / 2 ^ 64) * 2 ^ 64 =
        x3.toNat * p0.toNat + c2.toNat := by
      have hto : (x3 * p0 + c2).toNat = (x3.toNat * p0.toNat + c2.toNat) % 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_add_mod]
      rw [hto, Nat.add_comm]; exact Nat.div_add_mod' (x3.toNat * p0.toNat + c2.toNat) (2 ^ 64)
    set q3 := (x3.toNat * p0.toNat + c2.toNat) / 2 ^ 64
    rw [← hc1_eq] at hm1; rw [← hc2_eq] at hm2
    have hp128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by
      rw [show (128 : Nat) = 64 + 64 from rfl, Nat.pow_add]
    have hp192 : 2 ^ 192 = 2 ^ 64 * 2 ^ 64 * 2 ^ 64 := by
      rw [show (192 : Nat) = 128 + 64 from rfl, Nat.pow_add, hp128]
    have hp256 : 2 ^ 256 = 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * 2 ^ 64 := by
      rw [show (256 : Nat) = 192 + 64 from rfl, Nat.pow_add, hp192]
    rw [hp128, hp192, hp256]
    generalize (2 ^ 64 : Nat) = B at hm0 hm1 hm2 hm3 ⊢
    have hEq : (x0.toNat + x1.toNat * B + x2.toNat * (B * B) + x3.toNat * (B * B * B)) * p0.toNat =
        ((x0 * p0).toNat + (x1 * p0 + c0).toNat * B + (x2 * p0 + c1).toNat * (B * B) +
          (x3 * p0 + c2).toNat * (B * B * B)) + q3 * (B * B * B * B) := by
      have ha : x0.toNat * p0.toNat = (x0 * p0).toNat + c0.toNat * B := hm0.symm
      have hb : x1.toNat * p0.toNat + c0.toNat = (x1 * p0 + c0).toNat + c1.toNat * B := hm1.symm
      have hc' : x2.toNat * p0.toNat + c1.toNat = (x2 * p0 + c1).toNat + c2.toNat * B := hm2.symm
      have hd : x3.toNat * p0.toNat + c2.toNat = (x3 * p0 + c2).toNat + q3 * B := hm3.symm
      linear_combination ha + B * hb + (B * B) * hc' + (B * B * B) * hd
    rw [hEq, Nat.add_mul_mod_self_right]
  refine ⟨u19, r1_10.thenDo r11_19, hpc19, hmo, ?_, ?_, ?_, hmod256, fun r hr => ?_⟩
  · exact (hr19 .x5 (by decide)).trans ((hr18 .x5 (by decide)).trans ((hr17 .x5 (by decide)).trans
      ((hr16 .x5 (by decide)).trans ((hr15 .x5 (by decide)).trans ((hr14 .x5 (by decide)).trans
        ((hr13 .x5 (by decide)).trans ((hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans
          ((hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans
            ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans
              ((hr4 .x5 (by decide)).trans ((hr3 .x5).trans ((hr2 .x5 (by decide)).trans hx0)))))))))))))))))
  · exact (hr19 .x6 (by decide)).trans ((hr18 .x6 (by decide)).trans ((hr17 .x6 (by decide)).trans
      ((hr16 .x6 (by decide)).trans ((hr15 .x6 (by decide)).trans ((hr14 .x6 (by decide)).trans
        ((hr13 .x6 (by decide)).trans ((hr12 .x6 (by decide)).trans ((hr11 .x6 (by decide)).trans
          ((hr10 .x6 (by decide)).trans ((hr9 .x6 (by decide)).trans ((hr8 .x6 (by decide)).trans
            ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans hx1)))))))))))))
  · exact (hr19 .x7 (by decide)).trans ((hr18 .x7 (by decide)).trans ((hr17 .x7 (by decide)).trans
      ((hr16 .x7 (by decide)).trans ((hr15 .x7 (by decide)).trans ((hr14 .x7 (by decide)).trans
        ((hr13 .x7 (by decide)).trans ((hr12 .x7 (by decide)).trans hx2)))))))
  · exact (hr19 r hr.2.2.2.1).trans ((hr18 r hr.2.2.2.2.2.2.1).trans ((hr17 r hr.2.2.2.1).trans
      ((hr16 r hr.2.2.2.2.2.1).trans ((hr15 r hr.2.2.2.2.2.2.2.1).trans ((hr14 r hr.2.2.2.2.2.2.2.2).trans
        ((hr13 r hr.2.2.2.2.2.2.1).trans ((hr12 r hr.2.2.2.2.2.2.2.2).trans ((hr11 r hr.2.2.1).trans
          ((hr10 r hr.2.2.2.2.2.1).trans ((hr9 r hr.2.2.2.2.2.2.2.1).trans ((hr8 r hr.2.2.2.2.1).trans
            ((hr7 r hr.2.2.2.2.2.2.1).trans ((hr6 r hr.2.2.2.2.1).trans ((hr5 r hr.2.1).trans
              ((hr4 r hr.2.2.2.2.2.1).trans ((hr3 r).trans ((hr2 r hr.2.2.2.2.1).trans (hr1 r hr.1))))))))))))))))))

/-- Helper 2: Pass 1 `[23..39] → 40` (`17` steps, `22` cycles). -/
private theorem scalePB0_pass1 {regions : MemoryRegions} {image : Image}
    {base dst : Nat} {x0 x1 x2 p1 r1 r2 r3 : BitVec 64} {u : State}
    (hslice : SliceAt image base scalePB0Code)
    (hDst : BufOk regions image dst 4 true)
    (hpc : u.pc = pcAt (base + 23))
    (hx5 : u.getReg .x5 = x0) (hx6 : u.getReg .x6 = x1) (hx7 : u.getReg .x7 = x2)
    (hx10 : u.getReg .x10 = BitVec.ofNat 64 dst) (hx12 : u.getReg .x12 = r3)
    (hx15 : u.getReg .x15 = p1) (hx17 : u.getReg .x17 = r1) (hx31 : u.getReg .x31 = r2) :
    ∃ v : State, GuardedRuns regions image u v 17 22 ∧
      v.pc = pcAt (base + 40) ∧
      MemOnlyIn u v (dst + 8) (dst + 16) ∧
      ((rdW v (dst + 8)).toNat + (v.getReg .x31).toNat * 2 ^ 64 + (v.getReg .x12).toNat * 2 ^ 128) % 2 ^ 192 =
      ((r1.toNat + r2.toNat * 2 ^ 64 + r3.toNat * 2 ^ 128) +
        (x0.toNat + x1.toNat * 2 ^ 64 + x2.toNat * 2 ^ 128) * p1.toNat) % 2 ^ 192 ∧
      (∀ r, r ≠ .x12 ∧ r ≠ .x17 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 →
        v.getReg r = u.getReg r) := by
  obtain ⟨v1, rv1, hpc1, hm1, hx28_1, hr1⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpc) hpc (by decide)
  obtain ⟨v2, rv2, hpc2, hm2, hx29_2, hr2⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨v3, rv3, hpc3, hm3, hx17_3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨v4, rv4, hpc4, hm4, hx30_4, hr4⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨v5, rv5, hpc5, hrd5, hoth5, hr5⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpc4)
      hpc4 hDst (i := 1) (by decide)
      (by rw [hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide),
              hx10, bv64_add_sext12_nat (by decide)])
  obtain ⟨v6, rv6, hpc6, hm6, hx28_6, hr6⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨v7, rv7, hpc7, hm7, hx17_7, hr7⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨v8, rv8, hpc8, hm8, hx29_8, hr8⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨v9, rv9, hpc9, hm9, hx17_9, hr9⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨v10, rv10, hpc10, hm10, hx30_10, hr10⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨v11, rv11, hpc11, hm11, hx28_11, hr11⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨v12, rv12, hpc12, hm12, hx31_12, hr12⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 34) (by decide) hpc11) hpc11 (by decide)
  obtain ⟨v13, rv13, hpc13, hm13, hx30_13, hr13⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by decide) hpc12) hpc12 (by decide)
  obtain ⟨v14, rv14, hpc14, hm14, hx28_14, hr14⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 36) (by decide) hpc13) hpc13 (by decide)
  obtain ⟨v15, rv15, hpc15, hm15, hx17_15, hr15⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 37) (by decide) hpc14) hpc14 (by decide)
  obtain ⟨v16, rv16, hpc16, hm16, hx12_16, hr16⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 38) (by decide) hpc15) hpc15 (by decide)
  obtain ⟨v17, rv17, hpc17, hm17, hx12_17, hr17⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 39) (by decide) hpc16) hpc16 (by decide)
  have r1_9 := (((((((rv1.thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5).thenDo rv6).thenDo rv7).thenDo rv8).thenDo rv9
  have r10_17 := ((((((rv10.thenDo rv11).thenDo rv12).thenDo rv13).thenDo rv14).thenDo rv15).thenDo rv16).thenDo rv17
  have hm4_u : v4.mem = u.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hm17_5 : v17.mem = v5.mem :=
    hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans
      (hm10.trans (hm9.trans (hm8.trans (hm7.trans hm6))))))))))
  have hmo : MemOnlyIn u v17 (dst + 8) (dst + 16) :=
    (MemOnlyIn.of_mem_eq hm4_u _ _).trans
      ((show MemOnlyIn v4 v5 (dst + 8) (dst + 16) from fun a ha hd => hoth5 a ha (by omega)).trans
        (MemOnlyIn.of_mem_eq hm17_5 _ _))
  have hkeep : ∀ r, r ≠ .x12 ∧ r ≠ .x17 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 →
      ∀ (i : Fin 1), v17.getReg r = u.getReg r := fun r hr _ =>
    (hr17 r hr.1).trans ((hr16 r hr.1).trans ((hr15 r hr.2.1).trans ((hr14 r hr.2.2.1).trans
      ((hr13 r hr.2.2.2.2.1).trans ((hr12 r hr.2.2.2.2.2).trans ((hr11 r hr.2.2.1).trans
        ((hr10 r hr.2.2.2.2.1).trans ((hr9 r hr.2.1).trans ((hr8 r hr.2.2.2.1).trans
          ((hr7 r hr.2.1).trans ((hr6 r hr.2.2.1).trans ((hr5 r).trans ((hr4 r hr.2.2.2.2.1).trans
            ((hr3 r hr.2.1).trans ((hr2 r hr.2.2.2.1).trans (hr1 r hr.2.2.1))))))))))))))))
  have hr1'_eq : rdW v17 (dst + 8) = r1 + x0 * p1 := by
    have : rdW v17 (dst + 8) = rdW v5 (dst + 8 * 1) := by unfold rdW MachineState.getMem; rw [hm17_5]
    rw [this, hrd5, hr4 .x17 (by decide), hx17_3, hr2 .x17 (by decide), hr1 .x17 (by decide), hx17,
        hr2 .x28 (by decide), hx28_1, hx5, hx15]
  have hc1_eq : v6.getReg .x28 = rv64_mulhu x0 p1 + (if BitVec.ult (r1 + x0 * p1) (x0 * p1) then 1#64 else 0#64) := by
    rw [hx28_6, hr5 .x29, hr4 .x29 (by decide), hr3 .x29 (by decide), hx29_2, hr1 .x5 (by decide), hx5,
        hr1 .x15 (by decide), hx15, hr5 .x30, hx30_4, hx17_3, hr2 .x17 (by decide), hr1 .x17 (by decide),
        hx17, hr3 .x28 (by decide), hr2 .x28 (by decide), hx28_1, hx5, hx15]
  set c1 := v6.getReg .x28
  have hx6_6 : v6.getReg .x6 = x1 :=
    (hr6 .x6 (by decide)).trans ((hr5 .x6).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans
      ((hr2 .x6 (by decide)).trans ((hr1 .x6 (by decide)).trans hx6)))))
  have hx15_6 : v6.getReg .x15 = p1 :=
    (hr6 .x15 (by decide)).trans ((hr5 .x15).trans ((hr4 .x15 (by decide)).trans ((hr3 .x15 (by decide)).trans
      ((hr2 .x15 (by decide)).trans ((hr1 .x15 (by decide)).trans hx15)))))
  have ht_eq : v9.getReg .x17 = x1 * p1 + c1 := by
    rw [hx17_9, hr8 .x17 (by decide), hx17_7, hx6_6, hx15_6, hr8 .x28 (by decide), hr7 .x28 (by decide)]
  set t := x1 * p1 + c1
  have hc'_eq : v11.getReg .x28 = rv64_mulhu x1 p1 + (if BitVec.ult t c1 then 1#64 else 0#64) := by
    rw [hx28_11, hr10 .x29 (by decide), hr9 .x29 (by decide), hx29_8, hr7 .x6 (by decide), hx6_6,
        hr7 .x15 (by decide), hx15_6, hx30_10, ht_eq, hr9 .x28 (by decide), hr8 .x28 (by decide),
        hr7 .x28 (by decide)]
  have hr2'_eq : v12.getReg .x31 = r2 + t := by
    have hx31_11 : v11.getReg .x31 = r2 :=
      (hr11 .x31 (by decide)).trans ((hr10 .x31 (by decide)).trans ((hr9 .x31 (by decide)).trans
        ((hr8 .x31 (by decide)).trans ((hr7 .x31 (by decide)).trans ((hr6 .x31 (by decide)).trans
          ((hr5 .x31).trans ((hr4 .x31 (by decide)).trans ((hr3 .x31 (by decide)).trans
            ((hr2 .x31 (by decide)).trans ((hr1 .x31 (by decide)).trans hx31))))))))))
    rw [hx31_12, hx31_11, hr11 .x17 (by decide), hr10 .x17 (by decide), ht_eq]
  have hc2_eq : v14.getReg .x28 = (rv64_mulhu x1 p1 + (if BitVec.ult t c1 then 1#64 else 0#64)) +
      (if BitVec.ult (r2 + t) t then 1#64 else 0#64) := by
    rw [hx28_14, hr13 .x28 (by decide), hr12 .x28 (by decide), hc'_eq, hx30_13, hr2'_eq,
        hr12 .x17 (by decide), hr11 .x17 (by decide), hr10 .x17 (by decide), ht_eq]
  set c2 := v14.getReg .x28
  have hr2'_17 : v17.getReg .x31 = r2 + t :=
    (hr17 .x31 (by decide)).trans ((hr16 .x31 (by decide)).trans ((hr15 .x31 (by decide)).trans
      ((hr14 .x31 (by decide)).trans ((hr13 .x31 (by decide)).trans hr2'_eq))))
  have hr3'_17 : v17.getReg .x12 = (r3 + x2 * p1) + c2 := by
    have hx12_15 : v15.getReg .x12 = r3 :=
      (hr15 .x12 (by decide)).trans ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans
        ((hr12 .x12 (by decide)).trans ((hr11 .x12 (by decide)).trans ((hr10 .x12 (by decide)).trans
          ((hr9 .x12 (by decide)).trans ((hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans
            ((hr6 .x12 (by decide)).trans ((hr5 .x12).trans ((hr4 .x12 (by decide)).trans
              ((hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12))))))))))))))
    have hx7_14 : v14.getReg .x7 = x2 :=
      (hr14 .x7 (by decide)).trans ((hr13 .x7 (by decide)).trans ((hr12 .x7 (by decide)).trans
        ((hr11 .x7 (by decide)).trans ((hr10 .x7 (by decide)).trans ((hr9 .x7 (by decide)).trans
          ((hr8 .x7 (by decide)).trans ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans
            ((hr5 .x7).trans ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans
              ((hr2 .x7 (by decide)).trans ((hr1 .x7 (by decide)).trans hx7)))))))))))))
    have hx15_14 : v14.getReg .x15 = p1 :=
      (hr14 .x15 (by decide)).trans ((hr13 .x15 (by decide)).trans ((hr12 .x15 (by decide)).trans
        ((hr11 .x15 (by decide)).trans ((hr10 .x15 (by decide)).trans ((hr9 .x15 (by decide)).trans
          ((hr8 .x15 (by decide)).trans ((hr7 .x15 (by decide)).trans hx15_6)))))))
    rw [hx12_17, hx12_16, hx12_15, hx17_15, hx7_14, hx15_14, hr16 .x28 (by decide), hr15 .x28 (by decide)]
  have hmod192 :
      ((rdW v17 (dst + 8)).toNat + (v17.getReg .x31).toNat * 2 ^ 64 + (v17.getReg .x12).toNat * 2 ^ 128) % 2 ^ 192 =
      ((r1.toNat + r2.toNat * 2 ^ 64 + r3.toNat * 2 ^ 128) +
        (x0.toNat + x1.toNat * 2 ^ 64 + x2.toNat * 2 ^ 128) * p1.toNat) % 2 ^ 192 := by
    rw [hr1'_eq, hr2'_17, hr3'_17]
    have hm0 := mul_carry_step x0 p1 r1
    have hcomm0 : r1 + x0 * p1 = x0 * p1 + r1 := BitVec.add_comm _ _
    have hc1_nat : (r1 + x0 * p1).toNat + c1.toNat * 2 ^ 64 = r1.toNat + x0.toNat * p1.toNat := by
      have ha0 := add_carry_eq_right r1 (x0 * p1)
      have hc0 := rv64_mul_mulhu_combine x0 p1
      have hx0lt := x0.isLt; have hp1lt := p1.isLt; have hr1lt := r1.isLt
      have hprod : x0.toNat * p1.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
      have hbd : r1.toNat + x0.toNat * p1.toNat < 2 ^ 64 * 2 ^ 64 := by omega
      have hlt64 : (rv64_mulhu x0 p1).toNat + (if BitVec.ult (r1 + x0 * p1) (x0 * p1) then 1#64 else 0#64).toNat < 2 ^ 64 := by omega
      have hc1e : c1.toNat = (rv64_mulhu x0 p1).toNat + (if BitVec.ult (r1 + x0 * p1) (x0 * p1) then 1#64 else 0#64).toNat := by
        rw [hc1_eq, BitVec.toNat_add, Nat.mod_eq_of_lt hlt64]
      linarith
    have hm1 := (mul_add2_carry x1 p1 c1 r2).2
    rw [← hc2_eq] at hm1
    have hm2 : ((r3 + x2 * p1) + c2).toNat + ((r3.toNat + x2.toNat * p1.toNat + c2.toNat) / 2 ^ 64) * 2 ^ 64 =
        r3.toNat + x2.toNat * p1.toNat + c2.toNat := by
      have hto : ((r3 + x2 * p1) + c2).toNat = (r3.toNat + x2.toNat * p1.toNat + c2.toNat) % 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_add_mod,
            Nat.add_comm r3.toNat, Nat.add_assoc, Nat.mod_add_mod, ← Nat.add_assoc, Nat.add_comm _ r3.toNat]
      rw [hto, Nat.add_comm]; exact Nat.div_add_mod' (r3.toNat + x2.toNat * p1.toNat + c2.toNat) (2 ^ 64)
    set q2 := (r3.toNat + x2.toNat * p1.toNat + c2.toNat) / 2 ^ 64
    have hp128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by
      rw [show (128 : Nat) = 64 + 64 from rfl, Nat.pow_add]
    have hp192 : 2 ^ 192 = 2 ^ 64 * 2 ^ 64 * 2 ^ 64 := by
      rw [show (192 : Nat) = 128 + 64 from rfl, Nat.pow_add, hp128]
    rw [hp128, hp192]
    generalize (2 ^ 64 : Nat) = B at hc1_nat hm1 hm2 ⊢
    have hEq : (r1.toNat + r2.toNat * B + r3.toNat * (B * B)) +
        (x0.toNat + x1.toNat * B + x2.toNat * (B * B)) * p1.toNat =
        ((r1 + x0 * p1).toNat + (r2 + t).toNat * B + ((r3 + x2 * p1) + c2).toNat * (B * B)) +
        q2 * (B * B * B) := by
      linear_combination hc1_nat.symm + B * hm1.symm + (B * B) * hm2.symm
    rw [hEq, Nat.add_mul_mod_self_right]
  exact ⟨v17, r1_9.thenDo r10_17, hpc17, hmo, hmod192, fun r hr => hkeep r hr ⟨0, by decide⟩⟩

/-- Helper 3: Pass 2 `[40..49] → 50` (`10` steps, `13` cycles). -/
private theorem scalePB0_pass2 {regions : MemoryRegions} {image : Image}
    {base dst : Nat} {x0 x1 p2 r2 r3 : BitVec 64} {v : State}
    (hslice : SliceAt image base scalePB0Code)
    (hDst : BufOk regions image dst 4 true)
    (hpc : v.pc = pcAt (base + 40))
    (hx5 : v.getReg .x5 = x0) (hx6 : v.getReg .x6 = x1)
    (hx10 : v.getReg .x10 = BitVec.ofNat 64 dst) (hx12 : v.getReg .x12 = r3)
    (hx16 : v.getReg .x16 = p2) (hx31 : v.getReg .x31 = r2) :
    ∃ w : State, GuardedRuns regions image v w 10 13 ∧
      w.pc = pcAt (base + 50) ∧
      MemOnlyIn v w (dst + 16) (dst + 32) ∧
      ((rdW w (dst + 16)).toNat + (rdW w (dst + 24)).toNat * 2 ^ 64) % 2 ^ 128 =
      ((r2.toNat + r3.toNat * 2 ^ 64) + (x0.toNat + x1.toNat * 2 ^ 64) * p2.toNat) % 2 ^ 128 ∧
      (∀ r, r ≠ .x12 ∧ r ≠ .x17 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 →
        w.getReg r = v.getReg r) := by
  obtain ⟨w1, rw1, hpc1, hm1, hx28_1, hr1⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 40) (by decide) hpc) hpc (by decide)
  obtain ⟨w2, rw2, hpc2, hm2, hx29_2, hr2⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨w3, rw3, hpc3, hm3, hx31_3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨w4, rw4, hpc4, hm4, hx30_4, hr4⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 43) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨w5, rw5, hpc5, hrd5, hoth5, hr5⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 44) (by decide) hpc4)
      hpc4 hDst (i := 2) (by decide)
      (by rw [hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide),
              hx10, bv64_add_sext12_nat (by decide)])
  obtain ⟨w6, rw6, hpc6, hm6, hx28_6, hr6⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 45) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨w7, rw7, hpc7, hm7, hx17_7, hr7⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 46) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨w8, rw8, hpc8, hm8, hx12_8, hr8⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 47) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨w9, rw9, hpc9, hm9, hx12_9, hr9⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 48) (by decide) hpc8) hpc8 (by decide)
  have hx10_9 : w9.getReg .x10 = BitVec.ofNat 64 dst :=
    (hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans
      ((hr6 .x10 (by decide)).trans ((hr5 .x10).trans ((hr4 .x10 (by decide)).trans
        ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))))))))
  obtain ⟨w10, rw10, hpc10, hrd10, hoth10, hr10⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 49) (by decide) hpc9)
      hpc9 hDst (i := 3) (by decide) (by rw [hx10_9, bv64_add_sext12_nat (by decide)])
  have hm4_v : w4.mem = v.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hm9_5 : w9.mem = w5.mem := hm9.trans (hm8.trans (hm7.trans hm6))
  have hmo : MemOnlyIn v w10 (dst + 16) (dst + 32) :=
    (MemOnlyIn.of_mem_eq hm4_v _ _).trans
      ((show MemOnlyIn w4 w5 (dst + 16) (dst + 32) from fun a ha hd => hoth5 a ha (by omega)).trans
        ((MemOnlyIn.of_mem_eq hm9_5 _ _).trans
          (show MemOnlyIn w9 w10 (dst + 16) (dst + 32) from fun a ha hd => hoth10 a ha (by omega))))
  have hr2''_eq : rdW w10 (dst + 16) = r2 + x0 * p2 := by
    have hdstLt := hDst.lt_pow64
    rw [hoth10 _ (by omega) (by omega)]
    have : rdW w9 (dst + 16) = rdW w5 (dst + 8 * 2) := by unfold rdW MachineState.getMem; rw [hm9_5]
    rw [this, hrd5, hr4 .x31 (by decide), hx31_3, hr2 .x31 (by decide), hr1 .x31 (by decide), hx31,
        hr2 .x28 (by decide), hx28_1, hx5, hx16]
  have hc2_eq : w6.getReg .x28 = rv64_mulhu x0 p2 + (if BitVec.ult (r2 + x0 * p2) (x0 * p2) then 1#64 else 0#64) := by
    rw [hx28_6, hr5 .x29, hr4 .x29 (by decide), hr3 .x29 (by decide), hx29_2, hr1 .x5 (by decide), hx5,
        hr1 .x16 (by decide), hx16, hr5 .x30, hx30_4, hx31_3, hr2 .x31 (by decide), hr1 .x31 (by decide),
        hx31, hr3 .x28 (by decide), hr2 .x28 (by decide), hx28_1, hx5, hx16]
  set c2 := w6.getReg .x28
  have hr3''_eq : rdW w10 (dst + 24) = (r3 + x1 * p2) + c2 := by
    have hx6_6 : w6.getReg .x6 = x1 :=
      (hr6 .x6 (by decide)).trans ((hr5 .x6).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans
        ((hr2 .x6 (by decide)).trans ((hr1 .x6 (by decide)).trans hx6)))))
    have hx16_6 : w6.getReg .x16 = p2 :=
      (hr6 .x16 (by decide)).trans ((hr5 .x16).trans ((hr4 .x16 (by decide)).trans ((hr3 .x16 (by decide)).trans
        ((hr2 .x16 (by decide)).trans ((hr1 .x16 (by decide)).trans hx16)))))
    have hx12_7 : w7.getReg .x12 = r3 :=
      (hr7 .x12 (by decide)).trans ((hr6 .x12 (by decide)).trans ((hr5 .x12).trans ((hr4 .x12 (by decide)).trans
        ((hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12))))))
    rw [show dst + 24 = dst + 8 * 3 by omega, hrd10, hx12_9, hx12_8, hx12_7, hx17_7, hx6_6, hx16_6,
        hr8 .x28 (by decide), hr7 .x28 (by decide)]
  have hmod128 :
      ((rdW w10 (dst + 16)).toNat + (rdW w10 (dst + 24)).toNat * 2 ^ 64) % 2 ^ 128 =
      ((r2.toNat + r3.toNat * 2 ^ 64) + (x0.toNat + x1.toNat * 2 ^ 64) * p2.toNat) % 2 ^ 128 := by
    rw [hr2''_eq, hr3''_eq]
    have hc2_nat : (r2 + x0 * p2).toNat + c2.toNat * 2 ^ 64 = r2.toNat + x0.toNat * p2.toNat := by
      have ha0 := add_carry_eq_right r2 (x0 * p2)
      have hc0 := rv64_mul_mulhu_combine x0 p2
      have hx0lt := x0.isLt; have hp2lt := p2.isLt; have hr2lt := r2.isLt
      have hprod : x0.toNat * p2.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
      have hbd : r2.toNat + x0.toNat * p2.toNat < 2 ^ 64 * 2 ^ 64 := by omega
      have hlt64 : (rv64_mulhu x0 p2).toNat + (if BitVec.ult (r2 + x0 * p2) (x0 * p2) then 1#64 else 0#64).toNat < 2 ^ 64 := by omega
      have hc2e : c2.toNat = (rv64_mulhu x0 p2).toNat + (if BitVec.ult (r2 + x0 * p2) (x0 * p2) then 1#64 else 0#64).toNat := by
        rw [hc2_eq, BitVec.toNat_add, Nat.mod_eq_of_lt hlt64]
      linarith
    have hm1 : ((r3 + x1 * p2) + c2).toNat + ((r3.toNat + x1.toNat * p2.toNat + c2.toNat) / 2 ^ 64) * 2 ^ 64 =
        r3.toNat + x1.toNat * p2.toNat + c2.toNat := by
      have hto : ((r3 + x1 * p2) + c2).toNat = (r3.toNat + x1.toNat * p2.toNat + c2.toNat) % 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_add_mod,
            Nat.add_comm r3.toNat, Nat.add_assoc, Nat.mod_add_mod, ← Nat.add_assoc, Nat.add_comm _ r3.toNat]
      rw [hto, Nat.add_comm]; exact Nat.div_add_mod' (r3.toNat + x1.toNat * p2.toNat + c2.toNat) (2 ^ 64)
    set q1 := (r3.toNat + x1.toNat * p2.toNat + c2.toNat) / 2 ^ 64
    have hp128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by
      rw [show (128 : Nat) = 64 + 64 from rfl, Nat.pow_add]
    rw [hp128]; generalize (2 ^ 64 : Nat) = B at hc2_nat hm1 ⊢
    have hEq : (r2.toNat + r3.toNat * B) + (x0.toNat + x1.toNat * B) * p2.toNat =
        ((r2 + x0 * p2).toNat + ((r3 + x1 * p2) + c2).toNat * B) + q1 * (B * B) := by
      linear_combination hc2_nat.symm + B * hm1.symm
    rw [hEq, Nat.add_mul_mod_self_right]
  exact ⟨w10, ((((((((rw1.thenDo rw2).thenDo rw3).thenDo rw4).thenDo rw5).thenDo rw6).thenDo rw7).thenDo rw8).thenDo rw9).thenDo rw10,
    hpc10, hmo, hmod128, fun r hr =>
      (hr10 r).trans ((hr9 r hr.1).trans ((hr8 r hr.1).trans ((hr7 r hr.2.1).trans
        ((hr6 r hr.2.2.1).trans ((hr5 r).trans ((hr4 r hr.2.2.2.2.1).trans ((hr3 r hr.2.2.2.2.2).trans
          ((hr2 r hr.2.2.2.1).trans (hr1 r hr.2.2.1)))))))))⟩

private theorem scalePB0_combine_mod256
    (a0 a1 a2 a3 ur1 ur2 ur3 vr2 vr3 X0 X1 X2 X3 P0 P1 P2 : Nat)
    (hmod0 : (a0 + ur1 * 2 ^ 64 + ur2 * 2 ^ 128 + ur3 * 2 ^ 192) % 2 ^ 256 =
      ((X0 + X1 * 2 ^ 64 + X2 * 2 ^ 128 + X3 * 2 ^ 192) * P0) % 2 ^ 256)
    (hmod1 : (a1 + vr2 * 2 ^ 64 + vr3 * 2 ^ 128) % 2 ^ 192 =
      ((ur1 + ur2 * 2 ^ 64 + ur3 * 2 ^ 128) + (X0 + X1 * 2 ^ 64 + X2 * 2 ^ 128) * P1) % 2 ^ 192)
    (hmod2 : (a2 + a3 * 2 ^ 64) % 2 ^ 128 =
      ((vr2 + vr3 * 2 ^ 64) + (X0 + X1 * 2 ^ 64) * P2) % 2 ^ 128) :
    (a0 + a1 * 2 ^ 64 + a2 * 2 ^ 128 + a3 * 2 ^ 192) % 2 ^ 256 =
    ((X0 + X1 * 2 ^ 64 + X2 * 2 ^ 128 + X3 * 2 ^ 192) * (P0 + P1 * 2 ^ 64 + P2 * 2 ^ 128)) % 2 ^ 256 := by
  have h128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by
    rw [show (128 : Nat) = 64 + 64 from rfl, Nat.pow_add]
  have h192 : 2 ^ 192 = 2 ^ 64 * 2 ^ 64 * 2 ^ 64 := by
    rw [show (192 : Nat) = 128 + 64 from rfl, Nat.pow_add, h128]
  have h256 : 2 ^ 256 = 2 ^ 64 * 2 ^ 64 * 2 ^ 64 * 2 ^ 64 := by
    rw [show (256 : Nat) = 192 + 64 from rfl, Nat.pow_add, h192]
  rw [h128] at hmod2; rw [h128, h192] at hmod1; rw [h128, h192, h256] at hmod0 ⊢
  generalize (2 ^ 64 : Nat) = B at hmod0 hmod1 hmod2 ⊢
  have hstep2 : (a0 + a1 * B + a2 * (B * B) + a3 * (B * B * B)) % (B * B * B * B) =
      (a0 + a1 * B + ((vr2 + vr3 * B) + (X0 + X1 * B) * P2) * (B * B)) % (B * B * B * B) := by
    rw [show a0 + a1 * B + a2 * (B * B) + a3 * (B * B * B) = (a0 + a1 * B) + (a2 + a3 * B) * (B * B) by ring,
        Nat.add_mod, show B * B * B * B = (B * B) * (B * B) by ring,
        Nat.mul_mod_mul_right, hmod2, ← Nat.mul_mod_mul_right, ← Nat.add_mod]
  have hstep1 : (a0 + a1 * B + ((vr2 + vr3 * B) + (X0 + X1 * B) * P2) * (B * B)) % (B * B * B * B) =
      (a0 + ((ur1 + ur2 * B + ur3 * (B * B)) + (X0 + X1 * B + X2 * (B * B)) * P1) * B +
        (X0 + X1 * B) * P2 * (B * B)) % (B * B * B * B) := by
    rw [show a0 + a1 * B + ((vr2 + vr3 * B) + (X0 + X1 * B) * P2) * (B * B) =
          (a0 + (X0 + X1 * B) * P2 * (B * B)) + (a1 + vr2 * B + vr3 * (B * B)) * B by ring,
        Nat.add_mod, show B * B * B * B = (B * B * B) * B by ring,
        Nat.mul_mod_mul_right, hmod1, ← Nat.mul_mod_mul_right, ← Nat.add_mod]
    congr 1; ring
  have hstep0 : (a0 + ((ur1 + ur2 * B + ur3 * (B * B)) + (X0 + X1 * B + X2 * (B * B)) * P1) * B +
        (X0 + X1 * B) * P2 * (B * B)) % (B * B * B * B) =
      ((X0 + X1 * B + X2 * (B * B) + X3 * (B * B * B)) * P0 +
        (X0 + X1 * B + X2 * (B * B)) * P1 * B +
        (X0 + X1 * B) * P2 * (B * B)) % (B * B * B * B) := by
    rw [show a0 + ((ur1 + ur2 * B + ur3 * (B * B)) + (X0 + X1 * B + X2 * (B * B)) * P1) * B +
          (X0 + X1 * B) * P2 * (B * B) =
          (a0 + ur1 * B + ur2 * (B * B) + ur3 * (B * B * B)) +
          ((X0 + X1 * B + X2 * (B * B)) * P1 * B + (X0 + X1 * B) * P2 * (B * B)) by ring,
        Nat.add_mod, hmod0, ← Nat.add_mod, ← Nat.add_assoc]
  rw [hstep2, hstep1, hstep0]
  have hrem : (X0 + X1 * B + X2 * (B * B) + X3 * (B * B * B)) * (P0 + P1 * B + P2 * (B * B)) =
      ((X0 + X1 * B + X2 * (B * B) + X3 * (B * B * B)) * P0 +
        (X0 + X1 * B + X2 * (B * B)) * P1 * B +
        (X0 + X1 * B) * P2 * (B * B)) +
      (X3 * P1 + X2 * P2 + X3 * P2 * B) * (B * B * B * B) := by ring
  rw [hrem, Nat.add_mul_mod_self_right]

private theorem getU_four_eq (s : State) (ptr : Nat) :
    getU s ptr 4 = (rdW s (ptr + 0)).toNat + (rdW s (ptr + 8)).toNat * 2 ^ 64 +
      (rdW s (ptr + 16)).toNat * 2 ^ 128 + (rdW s (ptr + 24)).toNat * 2 ^ 192 := by
  rw [getU_succ, getU_succ, getU_succ, getU_succ, getU_zero, Nat.zero_add,
      show 8 * 0 = 0 by decide, show 8 * 1 = 8 by decide, show 8 * 2 = 16 by decide,
      show 8 * 3 = 24 by decide, show 64 * 1 = 64 by decide,
      show 64 * 2 = 128 by decide, show 64 * 3 = 192 by decide, pow_zero, Nat.mul_one]

private theorem bv64_decr_nat {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n + signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hse : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 := by decide
  rw [hse, BitVec.toNat_add, BitVec.toNat_allOnes, bv64_toNat_eq hlt, bv64_toNat_eq (by omega)]
  omega

/-- **Exact Specification of `scalePB0Code`:**
Scales all `nEntries` 4-limb entries (`getU sf (dstPtr + 32*idx) 4 = (getU s (srcPtr + 32*idx) 4 * p) % 2^256`)
in `≤ 50 * nEntries + 5` steps / `≤ 66 * nEntries + 5` cycles! -/
theorem scalePB0_spec {regions : MemoryRegions} {image : Image}
    {base dstPtr srcPtr pPtr nEntries ret : Nat} {s : State}
    (hslice : SliceAt image base scalePB0Code)
    (hDst : BufOk regions image dstPtr (4 * nEntries) true)
    (hSrc : BufOk regions image srcPtr (4 * nEntries) false)
    (hP : BufOk regions image pPtr 4 false)
    (hDisjS : dstPtr + 32 * nEntries ≤ srcPtr ∨ srcPtr + 32 * nEntries ≤ dstPtr)
    (hDisjP : dstPtr + 32 * nEntries ≤ pPtr ∨ pPtr + 32 ≤ dstPtr)
    (hnLt : nEntries < 2 ^ 20)
    (hp3 : rdW s (pPtr + 24) = 0#64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dstPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 srcPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 nEntries) :
    let p := getU s pPtr 4
    ∃ sf : State, GuardedRunsLe regions image s sf (50 * nEntries + 5) (66 * nEntries + 5) ∧
      sf.pc = pcAt ret ∧
      MemOnlyIn s sf dstPtr (dstPtr + 32 * nEntries) ∧
      (∀ idx, idx < nEntries →
        getU sf (dstPtr + 32 * idx) 4 = (getU s (srcPtr + 32 * idx) 4 * p) % 2 ^ 256) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) := by
  have hDstLt := hDst.lt_pow64
  have hSrcLt := hSrc.lt_pow64
  set p0 := rdW s (pPtr + 0); set p1 := rdW s (pPtr + 8); set p2 := rdW s (pPtr + 16)
  have hp_eq : getU s pPtr 4 = p0.toNat + p1.toNat * 2 ^ 64 + p2.toNat * 2 ^ 128 := by
    rw [getU_four_eq, hp3, show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero]
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨u1, r1, hpc1, hm1, hx14_1, hr1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0)
      hpc0 hP (i := 0) (by decide) (by rw [hx12, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨u2, r2, hpc2, hm2, hx15_2, hr2⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1)
      hpc1 hP (i := 1) (by decide) (by rw [hr1 .x12 (by decide), hx12, bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u3, r3, hpc3, hm3, hx16_3, hr3⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2)
      hpc2 hP (i := 2) (by decide) (by rw [hr2 .x12 (by decide), hr1 .x12 (by decide), hx12, bv64_add_sext12_nat (by decide)]) (by decide)
  have hm3s : u3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hx13_3 : u3.getReg .x13 = BitVec.ofNat 64 nEntries :=
    (hr3 .x13 (by decide)).trans ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13))
  have hsav3 : ∀ r, IsBabaiSaved r → u3.getReg r = s.getReg r := fun r hr => by
    have hne := isBabaiSaved_ne_s3Temps hr
    exact (hr3 r hne.2.2.2.2.2.2.2.2.2.1).trans ((hr2 r hne.2.2.2.2.2.2.2.2.1).trans (hr1 r hne.2.2.2.2.2.2.2.1))
  by_cases hn0 : nEntries = 0
  · obtain ⟨u4, r4, hpc4, hm4, hr4⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3
        (by rw [hx13_3, hn0, getReg_x0]) (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 54) (by decide) hpc4) hpc4
        ((hr4 .x1).trans ((hsav3 .x1 (by decide)).trans hra)) hret
    exact ⟨sf, (GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo rf)).mono
        (by omega) (by omega),
      hpcf, MemOnlyIn.of_mem_eq (hmf.trans (hm4.trans hm3s)) _ _,
      fun idx hidx => absurd hidx (by omega), fun r hr => (hrf r).trans ((hr4 r).trans (hsav3 r hr))⟩
  · obtain ⟨u4, r4, hpc4, hm4, hr4⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3
        (by rw [hx13_3, getReg_x0]; intro h; have := congrArg BitVec.toNat h
            rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; exact hn0 this)
    have hm4s : u4.mem = s.mem := hm4.trans hm3s
    let Inv : Nat → State → Prop := fun idx st =>
      st.pc = (if idx < nEntries then pcAt (base + 4) else pcAt (base + 54)) ∧
      MemOnlyIn s st dstPtr (dstPtr + 32 * idx) ∧
      (∀ j, j < idx → getU st (dstPtr + 32 * j) 4 = (getU s (srcPtr + 32 * j) 4 * getU s pPtr 4) % 2 ^ 256) ∧
      st.getReg .x10 = BitVec.ofNat 64 (dstPtr + 32 * idx) ∧
      st.getReg .x11 = BitVec.ofNat 64 (srcPtr + 32 * idx) ∧
      st.getReg .x13 = BitVec.ofNat 64 (nEntries - idx) ∧
      st.getReg .x14 = p0 ∧ st.getReg .x15 = p1 ∧ st.getReg .x16 = p2 ∧
      (∀ r, IsBabaiSaved r → st.getReg r = s.getReg r)
    obtain ⟨sEnd, rLoop, hInvEnd⟩ :=
      loop_iter_le (regions := regions) (image := image) (Inv := Inv) (cSt := 50) (cCy := 66) nEntries
        (fun idx hidx st ⟨hpct, hmot, hdone, hx10t, hx11t, hx13t, hx14t, hx15t, hx16t, hsavt⟩ => by
          have hpc4t : st.pc = pcAt (base + 4) := by simpa only [hidx, ↓reduceIte] using hpct
          have hDstI : BufOk regions image (dstPtr + 32 * idx) 4 true := by
            have h := hDst.sub (off := 4 * idx) (n := 4) (by omega)
            rwa [show dstPtr + 8 * (4 * idx) = dstPtr + 32 * idx by omega] at h
          have hSrcI : BufOk regions image (srcPtr + 32 * idx) 4 false := by
            have h := hSrc.sub (off := 4 * idx) (n := 4) (by omega)
            rwa [show srcPtr + 8 * (4 * idx) = srcPtr + 32 * idx by omega] at h
          obtain ⟨u, ru, hpcu, hmou, hx5u, hx6u, hx7u, hmod0, hothu⟩ :=
            scalePB0_pass0 (regions := regions) hslice hDstI hSrcI (by omega) hpc4t hx10t hx11t hx14t
          obtain ⟨v, rv, hpcv, hmov, hmod1, hothv⟩ :=
            scalePB0_pass1 (regions := regions) hslice hDstI hpcu hx5u hx6u hx7u
              ((hothu .x10 (by decide)).trans hx10t) rfl ((hothu .x15 (by decide)).trans hx15t) rfl rfl
          obtain ⟨w, rw_, hpcw, hmow, hmod2, hothw⟩ :=
            scalePB0_pass2 (regions := regions) hslice hDstI hpcv
              ((hothv .x5 (by decide)).trans hx5u) ((hothv .x6 (by decide)).trans hx6u)
              ((hothv .x10 (by decide)).trans ((hothu .x10 (by decide)).trans hx10t)) rfl
              ((hothv .x16 (by decide)).trans ((hothu .x16 (by decide)).trans hx16t)) rfl
          -- Combine modular identities mod 2^256:
          have hdst0_w : rdW w (dstPtr + 32 * idx + 0) = rdW u (dstPtr + 32 * idx + 0) :=
            (hmow _ (by omega) (by omega)).trans (hmov _ (by omega) (by omega))
          have hdst1_w : rdW w (dstPtr + 32 * idx + 8) = rdW v (dstPtr + 32 * idx + 8) :=
            hmow _ (by omega) (by omega)
          have hsrc_eq : ∀ j, j < 4 → rdW st (srcPtr + 32 * idx + 8 * j) = rdW s (srcPtr + 32 * idx + 8 * j) :=
            fun j hj => hmot _ (by omega) (by omega)
          have hgetU_w : getU w (dstPtr + 32 * idx) 4 =
              (getU s (srcPtr + 32 * idx) 4 * getU s pPtr 4) % 2 ^ 256 := by
            have hltw := getU_lt w (dstPtr + 32 * idx) 4
            rw [show 64 * 4 = 256 by decide] at hltw
            rw [← Nat.mod_eq_of_lt hltw]
            have hgw : getU w (dstPtr + 32 * idx) 4 =
                (rdW u (dstPtr + 32 * idx + 0)).toNat + (rdW v (dstPtr + 32 * idx + 8)).toNat * 2 ^ 64 +
                (rdW w (dstPtr + 32 * idx + 16)).toNat * 2 ^ 128 + (rdW w (dstPtr + 32 * idx + 24)).toNat * 2 ^ 192 := by
              rw [getU_four_eq, hdst0_w, hdst1_w]
            have hgs : getU s (srcPtr + 32 * idx) 4 =
                (rdW st (srcPtr + 32 * idx + 0)).toNat + (rdW st (srcPtr + 32 * idx + 8)).toNat * 2 ^ 64 +
                (rdW st (srcPtr + 32 * idx + 16)).toNat * 2 ^ 128 + (rdW st (srcPtr + 32 * idx + 24)).toNat * 2 ^ 192 := by
              rw [getU_four_eq]
              have h0 := hsrc_eq 0 (by decide); have h1 := hsrc_eq 1 (by decide)
              have h2 := hsrc_eq 2 (by decide); have h3 := hsrc_eq 3 (by decide)
              rw [Nat.mul_zero] at h0; rw [show 8 * 1 = 8 by decide] at h1
              rw [show 8 * 2 = 16 by decide] at h2; rw [show 8 * 3 = 24 by decide] at h3
              rw [h0, h1, h2, h3]
            rw [hgw, hgs, hp_eq]
            exact scalePB0_combine_mod256 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmod0 hmod1 hmod2
          -- Footer [50..53]:
          have hkeep_w : ∀ r, r = .x10 ∨ r = .x11 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 ∨ r = .x16 ∨ IsBabaiSaved r →
              w.getReg r = st.getReg r := fun r hr => by
            have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x12 ∧ r ≠ .x17 ∧
                r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | hsav
              · decide
              · decide
              · decide
              · decide
              · decide
              · decide
              · have h := isBabaiSaved_ne_s3Temps hsav
                exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
                  h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
            exact (hothw r ⟨hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1,
              hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2⟩).trans
              ((hothv r ⟨hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1,
                hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2⟩).trans (hothu r hne))
          obtain ⟨f1, rf1, hpcf1, hmf1, hx10_f1, hrf1⟩ :=
            step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 50) (by decide) hpcw) hpcw (by decide)
          obtain ⟨f2, rf2, hpcf2, hmf2, hx11_f2, hrf2⟩ :=
            step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 51) (by decide) hpcf1) hpcf1 (by decide)
          obtain ⟨f3, rf3, hpcf3, hmf3, hx13_f3, hrf3⟩ :=
            step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 52) (by decide) hpcf2) hpcf2 (by decide)
          have hmf3_w : f3.mem = w.mem := hmf3.trans (hmf2.trans hmf1)
          have hx10_f3 : f3.getReg .x10 = BitVec.ofNat 64 (dstPtr + 32 * (idx + 1)) := by
            rw [hrf3 .x10 (by decide), hrf2 .x10 (by decide), hx10_f1,
                hkeep_w .x10 (Or.inl rfl), hx10t, bv64_add_sext12_nat (by decide),
                show dstPtr + 32 * idx + 32 = dstPtr + 32 * (idx + 1) by omega]
          have hx11_f3 : f3.getReg .x11 = BitVec.ofNat 64 (srcPtr + 32 * (idx + 1)) := by
            rw [hrf3 .x11 (by decide), hx11_f2, hrf1 .x11 (by decide),
                hkeep_w .x11 (Or.inr (Or.inl rfl)), hx11t, bv64_add_sext12_nat (by decide),
                show srcPtr + 32 * idx + 32 = srcPtr + 32 * (idx + 1) by omega]
          have hx13_f3eq : f3.getReg .x13 = BitVec.ofNat 64 (nEntries - (idx + 1)) := by
            rw [hx13_f3, hrf2 .x13 (by decide), hrf1 .x13 (by decide),
                hkeep_w .x13 (Or.inr (Or.inr (Or.inl rfl))), hx13t,
                bv64_decr_nat (by omega) (by omega), show nEntries - idx - 1 = nEntries - (idx + 1) by omega]
          have hmo_w : MemOnlyIn s w dstPtr (dstPtr + 32 * (idx + 1)) := by
            have h1 : MemOnlyIn st u (dstPtr + 32 * idx) (dstPtr + 32 * (idx + 1)) :=
              hmou.mono le_rfl (by omega)
            have h2 : MemOnlyIn u v (dstPtr + 32 * idx) (dstPtr + 32 * (idx + 1)) :=
              hmov.mono (by omega) (by omega)
            have h3 : MemOnlyIn v w (dstPtr + 32 * idx) (dstPtr + 32 * (idx + 1)) :=
              hmow.mono (by omega) (by omega)
            exact (hmot.mono le_rfl (by omega)).trans
              ((h1.trans (h2.trans h3)).mono (by omega) le_rfl)
          have hdone_w : ∀ j, j < idx + 1 →
              getU w (dstPtr + 32 * j) 4 = (getU s (srcPtr + 32 * j) 4 * getU s pPtr 4) % 2 ^ 256 := by
            intro j hj
            by_cases hjeq : j = idx
            · subst hjeq; exact hgetU_w
            · have hjlt : j < idx := by omega
              have hcon : getU w (dstPtr + 32 * j) 4 = getU st (dstPtr + 32 * j) 4 :=
                getU_congr fun l hl =>
                  (hmow _ (by omega) (by omega)).trans
                    ((hmov _ (by omega) (by omega)).trans (hmou _ (by omega) (by omega)))
              rw [hcon]; exact hdone j hjlt
          have hbody := ((ru.thenDo rv).thenDo rw_).thenDo ((rf1.thenDo rf2).thenDo rf3)
          by_cases hnext : idx + 1 < nEntries
          · obtain ⟨f4, rf4, hpcf4, hmf4, hrf4⟩ :=
              step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 53) (by decide) hpcf3) hpcf3
                (by rw [hx13_f3eq, getReg_x0]; intro h; have := congrArg BitVec.toNat h
                    rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega)
                (pcAt_br base (by omega) (by decide) (by decide))
            have hmf4_w : f4.mem = w.mem := hmf4.trans hmf3_w
            refine ⟨f4, (GuardedRunsLe.of_exact (hbody.thenDo rf4)).mono (by decide) (by decide),
              by simp only [hnext, ↓reduceIte]; exact hpcf4,
              hmo_w.trans (MemOnlyIn.of_mem_eq hmf4_w _ _),
              fun j hj => (getU_congr fun l _ => by unfold rdW MachineState.getMem; rw [hmf4_w]).trans (hdone_w j hj),
              (hrf4 .x10).trans hx10_f3, (hrf4 .x11).trans hx11_f3, (hrf4 .x13).trans hx13_f3eq,
              (hrf4 .x14).trans ((hrf3 .x14 (by decide)).trans ((hrf2 .x14 (by decide)).trans
                ((hrf1 .x14 (by decide)).trans ((hkeep_w .x14 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx14t)))),
              (hrf4 .x15).trans ((hrf3 .x15 (by decide)).trans ((hrf2 .x15 (by decide)).trans
                ((hrf1 .x15 (by decide)).trans ((hkeep_w .x15 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hx15t)))),
              (hrf4 .x16).trans ((hrf3 .x16 (by decide)).trans ((hrf2 .x16 (by decide)).trans
                ((hrf1 .x16 (by decide)).trans ((hkeep_w .x16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans hx16t)))),
              fun r hr => by
                have hne := isBabaiSaved_ne_s3Temps hr
                exact (hrf4 r).trans ((hrf3 r hne.2.2.2.2.2.2.1).trans ((hrf2 r hne.2.2.2.2.1).trans
                  ((hrf1 r hne.2.2.2.1).trans ((hkeep_w r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr))))))).trans
                    (hsavt r hr)))))⟩
          · obtain ⟨f4, rf4, hpcf4, hmf4, hrf4⟩ :=
              step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 53) (by decide) hpcf3) hpcf3
                (by rw [hx13_f3eq, show nEntries - (idx + 1) = 0 by omega, getReg_x0])
            have hmf4_w : f4.mem = w.mem := hmf4.trans hmf3_w
            refine ⟨f4, (GuardedRunsLe.of_exact (hbody.thenDo rf4)).mono (by decide) (by decide),
              by simp only [hnext, ↓reduceIte]; exact hpcf4,
              hmo_w.trans (MemOnlyIn.of_mem_eq hmf4_w _ _),
              fun j hj => (getU_congr fun l _ => by unfold rdW MachineState.getMem; rw [hmf4_w]).trans (hdone_w j hj),
              (hrf4 .x10).trans hx10_f3, (hrf4 .x11).trans hx11_f3, (hrf4 .x13).trans hx13_f3eq,
              (hrf4 .x14).trans ((hrf3 .x14 (by decide)).trans ((hrf2 .x14 (by decide)).trans
                ((hrf1 .x14 (by decide)).trans ((hkeep_w .x14 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx14t)))),
              (hrf4 .x15).trans ((hrf3 .x15 (by decide)).trans ((hrf2 .x15 (by decide)).trans
                ((hrf1 .x15 (by decide)).trans ((hkeep_w .x15 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hx15t)))),
              (hrf4 .x16).trans ((hrf3 .x16 (by decide)).trans ((hrf2 .x16 (by decide)).trans
                ((hrf1 .x16 (by decide)).trans ((hkeep_w .x16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans hx16t)))),
              fun r hr => by
                have hne := isBabaiSaved_ne_s3Temps hr
                exact (hrf4 r).trans ((hrf3 r hne.2.2.2.2.2.2.1).trans ((hrf2 r hne.2.2.2.2.1).trans
                  ((hrf1 r hne.2.2.2.1).trans ((hkeep_w r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr))))))).trans
                    (hsavt r hr)))))⟩)
        ⟨by simp only [show 0 < nEntries by omega, ↓reduceIte]; exact hpc4,
         MemOnlyIn.of_mem_eq hm4s _ _, fun _ h => absurd h (Nat.not_lt_zero _),
         by rw [hr4 .x10, hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hx10, Nat.mul_zero, Nat.add_zero],
         by rw [hr4 .x11, hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11 (by decide), hx11, Nat.mul_zero, Nat.add_zero],
         by rw [hr4 .x13, hx13_3, Nat.sub_zero],
         by rw [hr4 .x14, hr3 .x14 (by decide), hr2 .x14 (by decide), hx14_1],
         by rw [hr4 .x15, hr3 .x15 (by decide), hx15_2]; unfold rdW MachineState.getMem; rw [hm1, show pPtr + 8 * 1 = pPtr + 8 by omega]; rfl,
         by rw [hr4 .x16, hx16_3]; unfold rdW MachineState.getMem; rw [hm2, hm1, show pPtr + 8 * 2 = pPtr + 16 by omega]; rfl,
         fun r hr => (hr4 r).trans (hsav3 r hr)⟩
    rcases hInvEnd with ⟨hpcEnd, hmoEnd, hdoneEnd, _, _, _, _, _, _, hsavEnd⟩
    have hpc54 : sEnd.pc = pcAt (base + 54) := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpcEnd
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 54) (by decide) hpc54) hpc54
        ((hsavEnd .x1 (by decide)).trans hra) hret
    refine ⟨sf, (((GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3).thenDo r4)).thenDo rLoop).thenDo
        (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
      hpcf, hmoEnd.trans (MemOnlyIn.of_mem_eq hmf _ _),
      fun idx hidx => (getU_congr fun l _ => by unfold rdW MachineState.getMem; rw [hmf]).trans (hdoneEnd idx hidx),
      fun r hr => (hrf r).trans (hsavEnd r hr)⟩

/-- **Signed 4-Limb Exactness Corollary of `scalePB0_spec`:**
Whenever `getU sf dst 4 = (getU s src 4 * p) % 2^256` and `|getS s src 4 * (p : Int)| < 2^255`,
we have **EXACT** `getS sf dst 4 = getS s src 4 * (p : Int)`! -/
theorem getS4_eq_of_scalePB0 {s sf : State} {dst src p : Nat}
    (hmod : getU sf dst 4 = (getU s src 4 * p) % 2 ^ 256)
    (habs : (getS s src 4 * (p : Int)).natAbs < 2 ^ 255) :
    getS sf dst 4 = getS s src 4 * (p : Int) := by
  have hltU : getU sf dst 4 < 2 ^ 256 := by
    simpa only [show 64 * 4 = 256 by decide] using getU_lt sf dst 4
  have hcong : ((getU sf dst 4 : Int) - getS s src 4 * (p : Int)) % ((2 ^ 256 : Nat) : Int) = 0 := by
    have hgetS_mod : ((getU s src 4 : Int) - getS s src 4) % ((2 ^ 256 : Nat) : Int) = 0 := by
      dsimp only [getS]; split_ifs
      · rw [sub_self, Int.zero_emod]
      · rw [show 64 * 4 = 256 by decide]
        have hsub : ∀ (U M : Int), U - (U - M) = M := fun U M => by ring
        rw [hsub, Int.emod_self]
    obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero hgetS_mod
    have hdm : (getU s src 4 * p) = (getU s src 4 * p) / 2 ^ 256 * 2 ^ 256 + (getU s src 4 * p) % 2 ^ 256 :=
      (Nat.div_add_mod' _ _).symm
    have hdmZ : ((getU s src 4 : Int) * (p : Int)) =
        (((getU s src 4 * p) / 2 ^ 256 : Nat) : Int) * ((2 ^ 256 : Nat) : Int) + (getU sf dst 4 : Int) := by
      rw [hmod]; exact_mod_cast hdm
    apply Int.emod_eq_zero_of_dvd
    refine ⟨q1 * (p : Int) - (((getU s src 4 * p) / 2 ^ 256 : Nat) : Int), ?_⟩
    have hmul : ((getU s src 4 : Int) - getS s src 4) * (p : Int) = ((2 ^ 256 : Nat) : Int) * (q1 * (p : Int)) := by
      rw [hq1, mul_assoc]
    have hlin : ∀ (U S P M Q D Uf : Int), (U - S) * P = M * Q → U * P = D * M + Uf → Uf - S * P = M * (Q - D) :=
      fun _ _ _ _ _ _ _ h1 h2 => by linear_combination h1 - h2
    exact hlin _ _ _ _ _ _ _ hmul hdmZ
  have h256 : 2 ^ 256 = 2 * 2 ^ 255 := by rw [show (256 : Nat) = 1 + 255 by decide, Nat.pow_add, pow_one]
  dsimp only [getS]; rw [show 64 * 4 - 1 = 255 by decide, show 64 * 4 = 256 by decide]
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hcong
  have hk_cases : k = 0 ∨ k = 1 := by
    have h2 : |getS s src 4 * (p : Int)| < ((2 ^ 255 : Nat) : Int) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast habs
    have hv_lo : -((2 ^ 255 : Nat) : Int) < getS s src 4 * (p : Int) := (abs_lt.mp h2).1
    have hv_hi : getS s src 4 * (p : Int) < ((2 ^ 255 : Nat) : Int) := (abs_lt.mp h2).2
    have hu_lo : (0 : Int) ≤ (getU sf dst 4 : Int) := Int.natCast_nonneg _
    have hu_hi : (getU sf dst 4 : Int) < ((2 ^ 256 : Nat) : Int) := by exact_mod_cast hltU
    have h255_pos : (0 : Int) < ((2 ^ 255 : Nat) : Int) := by exact_mod_cast (by positivity : 0 < 2 ^ 255)
    have h256Z : ((2 ^ 256 : Nat) : Int) = 2 * ((2 ^ 255 : Nat) : Int) := by exact_mod_cast h256
    rw [h256Z] at hk hu_hi
    have haux : ∀ (u v H k : Int), -H < v → v < H → 0 ≤ u → u < 2 * H → 0 < H → u - v = 2 * H * k → k = 0 ∨ k = 1 := by
      intro u v H k h1 h2 h3 h4 h5 h6
      have hgt : -H < 2 * H * k := by linarith
      have hlt : 2 * H * k < 3 * H := by linarith
      have hk_ge0 : 0 ≤ k := by nlinarith
      have hk_le1 : k ≤ 1 := by nlinarith
      omega
    exact haux _ _ _ _ hv_lo hv_hi hu_lo hu_hi h255_pos hk
  rcases hk_cases with rfl | rfl
  · rw [mul_zero] at hk
    have heq : (getU sf dst 4 : Int) = getS s src 4 * (p : Int) := by linarith
    have hlt255 : getU sf dst 4 < 2 ^ 255 := by
      have h2 : |getS s src 4 * (p : Int)| < ((2 ^ 255 : Nat) : Int) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast habs
      have h3 : (getU sf dst 4 : Int) < ((2 ^ 255 : Nat) : Int) := by linarith [(abs_lt.mp h2).2]
      exact_mod_cast h3
    rw [ite_eq_left_iff.mpr (fun h => absurd hlt255 h)]; exact heq
  · rw [mul_one] at hk
    have heq : (getU sf dst 4 : Int) - ((2 ^ 256 : Nat) : Int) = getS s src 4 * (p : Int) := by linarith
    have hge255 : ¬(getU sf dst 4 < 2 ^ 255) := by
      have h2 : |getS s src 4 * (p : Int)| < ((2 ^ 255 : Nat) : Int) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast habs
      have h256Z : ((2 ^ 256 : Nat) : Int) = 2 * ((2 ^ 255 : Nat) : Int) := by exact_mod_cast h256
      have h3 : ((2 ^ 255 : Nat) : Int) < (getU sf dst 4 : Int) := by linarith [(abs_lt.mp h2).1]
      have h4 : 2 ^ 255 < getU sf dst 4 := by exact_mod_cast h3
      exact not_lt.mpr (le_of_lt h4)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hge255)]; exact heq

end Submission.Tower
