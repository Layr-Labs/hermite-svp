import Submission.Common.StepLib
import Submission.Babai.Layout

/-!
# Step 3 In-Place 6-Limb Signed Absolute Value (`Step3AbsCode`, `B8`)

100% relocatable 17-instruction RV64IM leaf subroutine (`abs6LimbCode`, `≤ 62` cycles,
zero hardcoded PCs, zero `by simp`, preserves `IsBabaiSaved`):
overwrites `accPtr[0..5]` with `(getS s accPtr 6).natAbs` and returns `a0 = 1#64` iff negative.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option exponentiation.threshold 512

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem isBabaiSaved_ne_divTemps {r : Reg} (hr : IsBabaiSaved r) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧
    r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
  unfold IsBabaiSaved at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> decide

/-- Convenience bounded upward loop induction wrapper over `GuardedRunsLe.loop_up`. -/
theorem loop_iter_le {regions : MemoryRegions} {image : Image}
    {Inv : Nat → State → Prop} {cSt cCy : Nat} (n : Nat)
    (hstep : ∀ i, i < n → ∀ s, Inv i s →
      ∃ s', GuardedRunsLe regions image s s' cSt cCy ∧ Inv (i + 1) s')
    {s0 : State} (h0 : Inv 0 s0) :
    ∃ sf, GuardedRunsLe regions image s0 sf (n * cSt) (n * cCy) ∧ Inv n sf := by
  obtain ⟨sf, rsf, _, hInv⟩ :=
    GuardedRunsLe.loop_up (regions := regions) (image := image) (Inv := Inv)
      (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) n
      (fun i s hi hI => by obtain ⟨s', rs', hI'⟩ := hstep i hi s hI; exact ⟨s', rs', trivial, hI'⟩) h0
  exact ⟨sf, rsf, hInv⟩

def abs6LimbCode : List Instruction :=
  [ .base (.LD   .x5  .x10 (BitVec.ofNat 12 40))     -- 0:  top = acc[5]
  , .base (.SRLI .x5  .x5  (63 : BitVec 6))          -- 1:  sgn = top >>> 63 ∈ {0, 1}
  , .base (.BEQ  .x5  .x0  (relBranchOff 2 15))      -- 2:  if sgn == 0 goto done (15)
  , .base (.ADDI .x6  .x0  (BitVec.ofNat 12 1))      -- 3:  carry = 1
  , .base (.ADDI .x7  .x0  (0 : BitVec 12))          -- 4:  t = 0
  , .base (.ADDI .x11 .x0  (BitVec.ofNat 12 6))      -- 5:  6
  -- negate loop [6..14] (9 instrs/limb):
  , .base (.SLLI .x12 .x7  (3 : BitVec 6))           -- 6:  8 * t
  , .base (.ADD  .x12 .x10 .x12)                     -- 7:  accPtr + 8 * t
  , .base (.LD   .x13 .x12 (0 : BitVec 12))          -- 8:  a = acc[t]
  , .base (.XORI .x13 .x13 (BitVec.ofInt 12 (-1)))   -- 9:  ~a
  , .base (.ADD  .x13 .x13 .x6)                      -- 10: ~a + carry
  , .base (.SLTU .x6  .x13 .x6)                      -- 11: carry' = carry(~a + carry)
  , .base (.SD   .x12 .x13 (0 : BitVec 12))          -- 12: acc[t] = ~a + carry
  , .base (.ADDI .x7  .x7  (BitVec.ofNat 12 1))      -- 13: t += 1
  , .base (.BLTU .x7  .x11 (relBranchOff 14 6))      -- 14: if t < 6 goto 6
  , .base (.ADDI .x10 .x5  (0 : BitVec 12))          -- 15: a0 = sgn
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 16: ret
  ]

theorem abs6LimbCode_length : abs6LimbCode.length = 17 := rfl

theorem abs6LimbCode_encodable : abs6LimbCode.all isEncodable = true := by
  simp only [abs6LimbCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even]
  rfl

/-- **Exact Specification of `abs6LimbCode`:**
Runs in `≤ 62` cycles, touches ONLY `[accPtr, accPtr + 48)`, preserves `IsBabaiSaved`,
sets `getU sf accPtr 6 = (getS s accPtr 6).natAbs`, and returns `a0 = 1#64` iff `getS s accPtr 6 < 0`! -/
theorem abs6Limb_spec {regions : MemoryRegions} {image : Image}
    {base accPtr ret : Nat} {s : State}
    (hslice : SliceAt image base abs6LimbCode)
    (hBuf : BufOk regions image accPtr 6 true)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 accPtr) :
    ∃ sf : State, GuardedRunsLe regions image s sf 62 62 ∧
      sf.pc = pcAt ret ∧
      MemOnlyIn s sf accPtr (accPtr + 48) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      getU sf accPtr 6 = (getS s accPtr 6).natAbs ∧
      sf.getReg .x10 = (if getS s accPtr 6 < 0 then 1#64 else 0#64) := by
  have hlt64 := hBuf.lt_pow64
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  have haddr5 : s.getReg .x10 + signExtend12 (BitVec.ofNat 12 40) = BitVec.ofNat 64 (accPtr + 8 * 5) := by
    rw [hx10, bv64_add_sext12_nat (by decide)]
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0)
      hpc0 hBuf.toRead (by decide) haddr5 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  have hm2s : s2.mem = s.mem := hm2.trans hm1
  have htop_iff : getS s accPtr 6 < 0 ↔ 2 ^ 63 ≤ (rdW s (accPtr + 8 * 5)).toNat := by
    unfold getS
    have h5 := getU_lt s accPtr 5
    have h6 : getU s accPtr 6 = getU s accPtr 5 + (rdW s (accPtr + 8 * 5)).toNat * 2 ^ 320 :=
      getU_succ s accPtr 5
    have hlt6 := getU_lt s accPtr 6
    by_cases h : getU s accPtr 6 < 2 ^ (64 * 6 - 1) <;> simp only [h, ↓reduceIte] <;> omega
  have hx5_2eq : s2.getReg .x5 = if getS s accPtr 6 < 0 then 1#64 else 0#64 := by
    rw [hx5_2, hx5_1]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, show (63 : BitVec 6).toNat = 63 from rfl, Nat.shiftRight_eq_div_pow]
    have hlt := (rdW s (accPtr + 8 * 5)).isLt
    by_cases hneg : getS s accPtr 6 < 0
    · have hge := htop_iff.mp hneg; simp only [hneg, ↓reduceIte, show (1#64).toNat = 1 from rfl]; omega
    · have hlt2 : (rdW s (accPtr + 8 * 5)).toNat < 2 ^ 63 := Nat.lt_of_not_le (fun hc => hneg (htop_iff.mpr hc))
      simp only [hneg, ↓reduceIte, show (0#64).toNat = 0 from rfl]; omega
  have hsav2 : ∀ r, IsBabaiSaved r → s2.getReg r = s.getReg r := fun r hr =>
    (hr2 r (isBabaiSaved_ne_divTemps hr).1).trans (hr1 r (isBabaiSaved_ne_divTemps hr).1)
  by_cases hneg : getS s accPtr 6 < 0
  · have hne0 : s2.getReg .x5 ≠ s2.getReg .x0 := by
      rw [hx5_2eq, getReg_x0]; simp only [hneg, ↓reduceIte]; decide
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 hne0
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 (by decide)
    have r16 := ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
    have hm6s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2s)))
    have hx5_6 : s6.getReg .x5 = 1#64 := by
      rw [hr6 .x5 (by decide), hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5, hx5_2eq]
      simp only [hneg, ↓reduceIte]
    have hx10_6 : s6.getReg .x10 = BitVec.ofNat 64 accPtr :=
      (hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans
        ((hr3 .x10).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)))))
    have hsav6 : ∀ r, IsBabaiSaved r → s6.getReg r = s.getReg r := fun r hr => by
      have hne := isBabaiSaved_ne_divTemps hr
      exact (hr6 r hne.2.2.2.2.1).trans ((hr5 r hne.2.2.1).trans ((hr4 r hne.2.1).trans ((hr3 r).trans (hsav2 r hr))))
    -- Loop invariant `t = 0..6`: `getU st accPtr t + getU s accPtr t + carry * 2^(64*t) = 2^(64*t) + carry_0`
    --Wait: `getU st accPtr t + getU s accPtr t = carry * 2^(64*t)`? NO!
    -- For `t = 0`: `0 + 0 = 0`, `carry = 1`, so `getU st + getU s + 1 - carry = 0`,
    -- wait: `(~a + c) + a = (2^64 - 1 - a) + c + a = 2^64 - 1 + c`.
    -- Modulo 2^64: `(out) + carry' * 2^64 = (2^64 - 1 - a) + c`, so `out + a + carry' * 2^64 = 2^64 - 1 + c`!
    -- Summing: `getU st t + getU s t + (1 - carry) * 2^(64*t) = 2^(64*t)` -> `getU st t + getU s t = carry * 2^(64*t)`?
    -- Check `t=0, carry=1`: `0 + 0 = 1 * 1` NO! Wait: `getU st t + getU s t + (carry - 1)`?
    -- Check: `t=0, c=1`: `0 + 0 + 0 = 0`.
    -- `t=1`: `out + a = 2^64 - 1 + 1 - c1 * 2^64 = (1 - c1) * 2^64`!
    -- YES!! `getU st t + getU s t + c * 2^(64*t) = 2^(64*t)`? Check `t=0, c=1`: `0 + 0 + 1*1 = 1` YES!!
    -- Check step: `out + a + c' * 2^64 = 2^64 - 1 + c` -> multiply by `2^(64*t)` and add `getU st t + getU s t + c * 2^(64*t) = 2^(64*t)`:
    -- `getU st (t+1) + getU s (t+1) + c' * 2^(64*(t+1)) = 2^(64*t) - c*2^(64*t) + (2^64 - 1 + c)*2^(64*t) = 2^(64*(t+1))`!!
    -- WHOA!! `getU st t + getU s t + c * 2^(64*t) = 2^(64*t)` IS EXACT FOR EVERY `t`!!
    let Inv : Nat → State → Prop := fun t st =>
      st.pc = (if t < 6 then pcAt (base + 6) else pcAt (base + 15)) ∧
      MemOnlyIn s st accPtr (accPtr + 48) ∧
      (∀ j, t ≤ j → j < 6 → rdW st (accPtr + 8 * j) = rdW s (accPtr + 8 * j)) ∧
      st.getReg .x5 = 1#64 ∧ st.getReg .x10 = BitVec.ofNat 64 accPtr ∧
      st.getReg .x7 = BitVec.ofNat 64 t ∧ st.getReg .x11 = 6#64 ∧
      (st.getReg .x6).toNat ≤ 1 ∧
      getU st accPtr t + getU s accPtr t + (st.getReg .x6).toNat * 2 ^ (64 * t) = 2 ^ (64 * t) ∧
      (∀ r, IsBabaiSaved r → st.getReg r = s.getReg r)
    obtain ⟨sL, rL, hInvL⟩ :=
      loop_iter_le (regions := regions) (image := image) (Inv := Inv) (cSt := 9) (cCy := 9) 6
        (fun t ht st ⟨hpct, hmot, hremt, hx5t, hx10t, hx7t, hx11t, hcle, heqt, hsavt⟩ => by
          have hpc6t : st.pc = pcAt (base + 6) := by simpa only [ht, ↓reduceIte] using hpct
          obtain ⟨u1, ru1, hpc1, hm1, hx12_1, hr1⟩ :=
            step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6t) hpc6t (by decide)
          obtain ⟨u2, ru2, hpc2, hm2, hx12_2, hr2⟩ :=
            step_add_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc1) hpc1 (by decide)
          have hx12_2eq : u2.getReg .x12 = BitVec.ofNat 64 (accPtr + 8 * t) := by
            rw [hx12_2, hr1 .x10 (by decide), hx10t, hx12_1, hx7t, slli3_eq_mul8 (by omega), bv64_add]
          have haddr : u2.getReg .x12 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (accPtr + 8 * t) := by
            rw [sext12_zero, BitVec.add_zero, hx12_2eq]
          obtain ⟨u3, ru3, hpc3, hm3, hx13_3, hr3⟩ :=
            step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc2)
              hpc2 hBuf.toRead ht haddr (by decide)
          obtain ⟨u4, ru4, hpc4, hm4, hx13_4, hr4⟩ :=
            step_xori_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc3) hpc3 (by decide)
          obtain ⟨u5, ru5, hpc5, hm5, hx13_5, hr5⟩ :=
            step_add_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc4) hpc4 (by decide)
          obtain ⟨u6, ru6, hpc6, hm6, hx6_6, hr6⟩ :=
            step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc5) hpc5 (by decide)
          have haddr6 : u6.getReg .x12 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (accPtr + 8 * t) := by
            rw [sext12_zero, BitVec.add_zero, hr6 .x12 (by decide), hr5 .x12 (by decide),
                hr4 .x12 (by decide), hr3 .x12 (by decide), hx12_2eq]
          obtain ⟨u7, ru7, hpc7, hrd7, hoth7, hr7⟩ :=
            step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc6)
              hpc6 hBuf ht haddr6
          obtain ⟨u8, ru8, hpc8, hm8, hx7_8, hr8⟩ :=
            step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc7) hpc7 (by decide)
          have r18 := ((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8
          have hm6st : u6.mem = st.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
          have hoth8 : ∀ r, r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x12 ∧ r ≠ .x13 → u8.getReg r = st.getReg r := fun r hr =>
            (hr8 r hr.2.1).trans ((hr7 r).trans ((hr6 r hr.1).trans ((hr5 r hr.2.2.2).trans
              ((hr4 r hr.2.2.2).trans ((hr3 r hr.2.2.2).trans ((hr2 r hr.2.2.1).trans (hr1 r hr.2.2.1)))))))
          set a := rdW s (accPtr + 8 * t)
          set c := st.getReg .x6
          have ha_eq : u3.getReg .x13 = a := by
            rw [hx13_3]; unfold rdW MachineState.getMem; rw [hm2, hm1]; exact hremt t (le_refl _) ht
          have hc_eq : u4.getReg .x6 = c :=
            (hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans (hr1 .x6 (by decide))))
          have hout_eq : u5.getReg .x13 = (a ^^^ BitVec.ofInt 64 (-1)) + c := by
            rw [hx13_5, hx13_4, ha_eq, sext12_neg1, hc_eq]
          have hc'_eq : u6.getReg .x6 = if BitVec.ult ((a ^^^ BitVec.ofInt 64 (-1)) + c) c then 1#64 else 0#64 := by
            rw [hx6_6, hout_eq, hr5 .x6 (by decide), hc_eq]
          have hnot : (a ^^^ BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 - a.toNat := by
            rw [show BitVec.ofInt 64 (-1) = BitVec.allOnes 64 by decide, BitVec.xor_allOnes, BitVec.toNat_not]
          have hcarry_step : (((a ^^^ BitVec.ofInt 64 (-1)) + c).toNat +
              (if BitVec.ult ((a ^^^ BitVec.ofInt 64 (-1)) + c) c then 1#64 else 0#64).toNat * 2 ^ 64) =
              (2 ^ 64 - 1 - a.toNat) + c.toNat := by
            have ha' := a.isLt; have hc' := c.isLt
            by_cases hult : BitVec.ult ((a ^^^ BitVec.ofInt 64 (-1)) + c) c = true
            · simp only [hult, ↓reduceIte, show (1#64).toNat = 1 from rfl]
              have hlt := BitVec.ult_iff_toNat_lt.mp hult
              rw [BitVec.toNat_add, hnot] at hlt ⊢; omega
            · have hf : BitVec.ult ((a ^^^ BitVec.ofInt 64 (-1)) + c) c = false := Bool.eq_false_iff.mpr hult
              simp only [hf, Bool.false_eq_true, ↓reduceIte, show (0#64).toNat = 0 from rfl]
              have hge : c.toNat ≤ ((a ^^^ BitVec.ofInt 64 (-1)) + c).toNat :=
                Nat.le_of_not_lt fun h' => hult (BitVec.ult_iff_toNat_lt.mpr h')
              rw [BitVec.toNat_add, hnot] at hge ⊢; omega
          have hrdu8 : rdW u8 (accPtr + 8 * t) = (a ^^^ BitVec.ofInt 64 (-1)) + c := by
            have : rdW u8 (accPtr + 8 * t) = rdW u7 (accPtr + 8 * t) := by unfold rdW MachineState.getMem; rw [hm8]
            rw [this, hrd7, hr6 .x13 (by decide), hout_eq]
          have hothu8 : ∀ addr, addr < 2 ^ 64 → addr ≠ accPtr + 8 * t → rdW u8 addr = rdW st addr := fun addr ha hne => by
            have : rdW u8 addr = rdW u7 addr := by unfold rdW MachineState.getMem; rw [hm8]
            rw [this, hoth7 addr ha hne]; unfold rdW MachineState.getMem; rw [hm6st]
          have hgu8 : getU u8 accPtr t = getU st accPtr t :=
            getU_congr fun j hj => hothu8 (accPtr + 8 * j) (by omega) (by omega)
          have hpow : 2 ^ (64 * (t + 1)) = 2 ^ 64 * 2 ^ (64 * t) := by
            rw [show 64 * (t + 1) = 64 + 64 * t by omega, Nat.pow_add]
          have heq8 : getU u8 accPtr (t + 1) + getU s accPtr (t + 1) +
              (u8.getReg .x6).toNat * 2 ^ (64 * (t + 1)) = 2 ^ (64 * (t + 1)) := by
            rw [getU_succ, getU_succ, hgu8, hrdu8, hr8 .x6 (by decide), hr7 .x6, hc'_eq, hpow]
            have haLt := a.isLt
            have hstep1 : ((a ^^^ BitVec.ofInt 64 (-1)) + c).toNat + a.toNat +
                (if BitVec.ult ((a ^^^ BitVec.ofInt 64 (-1)) + c) c then 1#64 else 0#64).toNat * 2 ^ 64 =
                2 ^ 64 - 1 + c.toNat := by omega
            have hstepP := congrArg (· * 2 ^ (64 * t)) hstep1
            have h1 : (2 ^ 64 - 1 + c.toNat) * 2 ^ (64 * t) + 2 ^ (64 * t) =
                2 ^ 64 * 2 ^ (64 * t) + c.toNat * 2 ^ (64 * t) := by
              have : 2 ^ 64 - 1 + 1 = 2 ^ 64 := by decide
              calc (2 ^ 64 - 1 + c.toNat) * 2 ^ (64 * t) + 2 ^ (64 * t)
                  = ((2 ^ 64 - 1 + 1) + c.toNat) * 2 ^ (64 * t) := by ring
                _ = (2 ^ 64 + c.toNat) * 2 ^ (64 * t) := by rw [this]
                _ = 2 ^ 64 * 2 ^ (64 * t) + c.toNat * 2 ^ (64 * t) := by ring
            linarith only [hstepP, heqt, h1]
          have hc8le : (u8.getReg .x6).toNat ≤ 1 := by
            rw [hr8 .x6 (by decide), hr7 .x6, hc'_eq]; split_ifs <;> decide
          have hx7_8eq : u8.getReg .x7 = BitVec.ofNat 64 (t + 1) := by
            rw [hx7_8, hr7 .x7, hr6 .x7 (by decide), hr5 .x7 (by decide), hr4 .x7 (by decide),
                hr3 .x7 (by decide), hr2 .x7 (by decide), hr1 .x7 (by decide), hx7t, bv64_add_sext12_nat (by decide)]
          have hx11_8 : u8.getReg .x11 = 6#64 := (hoth8 .x11 (by decide)).trans hx11t
          have hmo8 : MemOnlyIn s u8 accPtr (accPtr + 48) :=
            hmot.trans fun addr ha hd => hothu8 addr ha (by omega)
          have hrem8 : ∀ j, t + 1 ≤ j → j < 6 → rdW u8 (accPtr + 8 * j) = rdW s (accPtr + 8 * j) := fun j hj1 hj2 => by
            rw [hothu8 (accPtr + 8 * j) (by omega) (by omega)]; exact hremt j (by omega) hj2
          have hsav8 : ∀ r, IsBabaiSaved r → u8.getReg r = s.getReg r := fun r hr => by
            have hne := isBabaiSaved_ne_divTemps hr
            exact (hoth8 r ⟨hne.2.1, hne.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1⟩).trans (hsavt r hr)
          by_cases hnext : t + 1 < 6
          · obtain ⟨u9, ru9, hpc9, hm9, hr9⟩ :=
              step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc8) hpc8
                (by rw [hx7_8eq, hx11_8, bv64_toNat_eq (by omega), show (6#64).toNat = 6 from rfl]; exact hnext)
                (pcAt_br base (by omega) (by decide) (by decide))
            refine ⟨u9, GuardedRunsLe.of_exact (r18.thenDo ru9),
              by simp only [hnext, ↓reduceIte]; exact hpc9,
              hmo8.trans (MemOnlyIn.of_mem_eq hm9 _ _),
              fun j hj1 hj2 => by
                have : rdW u9 (accPtr + 8 * j) = rdW u8 (accPtr + 8 * j) := by unfold rdW MachineState.getMem; rw [hm9]
                rw [this]; exact hrem8 j hj1 hj2,
              (hr9 .x5).trans ((hoth8 .x5 (by decide)).trans hx5t),
              (hr9 .x10).trans ((hoth8 .x10 (by decide)).trans hx10t),
              (hr9 .x7).trans hx7_8eq, (hr9 .x11).trans hx11_8,
              by rw [hr9 .x6]; exact hc8le,
              by have hgu9 : getU u9 accPtr (t + 1) = getU u8 accPtr (t + 1) :=
                   getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm9]
                 rw [hgu9, hr9 .x6]; exact heq8,
              fun r hr => (hr9 r).trans (hsav8 r hr)⟩
          · obtain ⟨u9, ru9, hpc9, hm9, hr9⟩ :=
              step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc8) hpc8
                (by rw [hx7_8eq, hx11_8, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
            refine ⟨u9, GuardedRunsLe.of_exact (r18.thenDo ru9),
              by simp only [hnext, ↓reduceIte]; exact hpc9,
              hmo8.trans (MemOnlyIn.of_mem_eq hm9 _ _),
              fun j hj1 hj2 => by
                have : rdW u9 (accPtr + 8 * j) = rdW u8 (accPtr + 8 * j) := by unfold rdW MachineState.getMem; rw [hm9]
                rw [this]; exact hrem8 j hj1 hj2,
              (hr9 .x5).trans ((hoth8 .x5 (by decide)).trans hx5t),
              (hr9 .x10).trans ((hoth8 .x10 (by decide)).trans hx10t),
              (hr9 .x7).trans hx7_8eq, (hr9 .x11).trans hx11_8,
              by rw [hr9 .x6]; exact hc8le,
              by have hgu9 : getU u9 accPtr (t + 1) = getU u8 accPtr (t + 1) :=
                   getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm9]
                 rw [hgu9, hr9 .x6]; exact heq8,
              fun r hr => (hr9 r).trans (hsav8 r hr)⟩)
        ⟨by simp only [show 0 < 6 by decide, ↓reduceIte]; exact hpc6,
         MemOnlyIn.of_mem_eq hm6s _ _, fun j _ _ => by unfold rdW MachineState.getMem; rw [hm6s],
         hx5_6, hx10_6, by rw [hr6 .x7 (by decide), hx7_5, sext12_zero],
         by rw [hx11_6, sext12_ofNat (by decide)],
         by rw [hr6 .x6 (by decide), hr5 .x6 (by decide), hx6_4, sext12_ofNat (by decide)]; decide,
         by rw [hr6 .x6 (by decide), hr5 .x6 (by decide), hx6_4, sext12_ofNat (by decide)]; rfl,
         hsav6⟩
    rcases hInvL with ⟨hpcL, hmoL, _, hx5L, _, _, _, hcleL, heqL, hsavL⟩
    have hpc15 : sL.pc = pcAt (base + 15) := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpcL
    obtain ⟨t1, rt1, hpct1, hmt1, hx10_1, hrt1⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc15) hpc15 (by decide)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct1) hpct1
        ((hrt1 .x1 (by decide)).trans ((hsavL .x1 (by decide)).trans hra)) hret
    have hguF : getU sf accPtr 6 = getU sL accPtr 6 :=
      getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf, hmt1]
    have hgetS_neg : getS s accPtr 6 = (getU s accPtr 6 : Int) - (2 ^ 384 : Int) := by
      unfold getS; have hge : ¬(getU s accPtr 6 < 2 ^ (64 * 6 - 1)) := by
        intro hlt; unfold getS at hneg; simp only [hlt, ↓reduceIte] at hneg; omega
      simp only [hge, ↓reduceIte]; rfl
    have hgetU_pos : 0 < getU s accPtr 6 := by
      have hge := htop_iff.mp hneg
      have h6 : getU s accPtr 6 = getU s accPtr 5 + (rdW s (accPtr + 8 * 5)).toNat * 2 ^ 320 :=
      getU_succ s accPtr 5
      omega
    have hcL0 : (sL.getReg .x6).toNat = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcleL with h0 | h1
      · exact h0
      · rw [h1, Nat.one_mul] at heqL; omega
    have habsEq : getU sL accPtr 6 = (getS s accPtr 6).natAbs := by
      rw [hcL0, Nat.zero_mul, Nat.add_zero] at heqL
      have hlt6 := getU_lt s accPtr 6
      rw [hgetS_neg]; omega
    refine ⟨sf, (((GuardedRunsLe.of_exact r16).thenDo rL).thenDo
        (GuardedRunsLe.of_exact (rt1.thenDo rf))).mono (by decide) (by decide),
      hpcf, hmoL.trans (MemOnlyIn.of_mem_eq (hmf.trans hmt1) _ _),
      fun r hr => (hrf r).trans ((hrt1 r (isBabaiSaved_ne_divTemps hr).2.2.2.1).trans (hsavL r hr)),
      hguF.trans habsEq, ?_⟩
    simp only [hneg, ↓reduceIte]; rw [hrf .x10, hx10_1, hx5L]
  · have heq0 : s2.getReg .x5 = s2.getReg .x0 := by
      rw [hx5_2eq, getReg_x0]; simp only [hneg, ↓reduceIte]
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2)
        hpc2 heq0 (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨t2, rt2, hpct2, hmt2, hx10_2, hrt2⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct1) hpct1 (by decide)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct2) hpct2
        ((hrt2 .x1 (by decide)).trans ((hrt1 .x1).trans ((hsav2 .x1 (by decide)).trans hra))) hret
    have hmfs : sf.mem = s.mem := hmf.trans (hmt2.trans (hmt1.trans hm2s))
    have hgetS_pos : getS s accPtr 6 = (getU s accPtr 6 : Int) := by
      unfold getS; have hlt : getU s accPtr 6 < 2 ^ (64 * 6 - 1) := by
        by_contra hge; apply hneg; unfold getS; simp only [hge, ↓reduceIte]
        have := getU_lt s accPtr 6; omega
      simp only [hlt, ↓reduceIte]
    refine ⟨sf, (GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo rt1).thenDo rt2).thenDo rf)).mono
        (by decide) (by decide),
      hpcf, MemOnlyIn.of_mem_eq hmfs _ _,
      fun r hr => (hrf r).trans ((hrt2 r (isBabaiSaved_ne_divTemps hr).2.2.2.1).trans ((hrt1 r).trans (hsav2 r hr))),
      by have hgu : getU sf accPtr 6 = getU s accPtr 6 :=
           getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmfs]
         rw [hgu, hgetS_pos]; exact (Int.natAbs_natCast _).symm,
      ?_⟩
    simp only [hneg, ↓reduceIte]; rw [hrf .x10, hx10_2, hrt1 .x5, hx5_2eq]; simp only [hneg, ↓reduceIte]

end Submission.Tower
