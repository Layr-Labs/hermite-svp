import Submission.Tower.Step3DivPhases

/-!
# Step 3 Exact 384-by-256 Division Phase D & Master Spec (`Step3DivCode`, `B8`)

Proves `udiv_phaseD` and the master Euclidean division theorem `udivrem6x4_spec` for
`udivrem6x4Code` (`getU sf qPtr 6 * p + getU sf remPtr 5 = getU s numPtr 6`,
`getU sf remPtr 5 < p`, `x10 = 1#64 ↔ rem = 0`).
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


/-- Helper 5: Phase D (`[44..70] → 71`, 66 steps): `rem -= p` (when `p ≤ rem`) and set bit `b` of `q`. -/
private theorem udiv_phaseD {regions : MemoryRegions} {image : Image}
    {base pPtr qPtr remPtr b : Nat} {w : State}
    (hslice : SliceAt image base udivrem6x4Code)
    (hpBuf : BufOk regions image pPtr 4 false)
    (hqBuf : BufOk regions image qPtr 6 true)
    (hremBuf : BufOk regions image remPtr 5 true)
    (hdisjPR : pPtr + 32 ≤ remPtr ∨ remPtr + 40 ≤ pPtr)
    (hdisjQR : qPtr + 48 ≤ remPtr ∨ remPtr + 40 ≤ qPtr)
    (hb : b < 384) (hge : getU w pPtr 4 ≤ getU w remPtr 5)
    (hqBit0 : (rdW w (qPtr + 8 * (b / 64))).getLsbD (b % 64) = false)
    (hpc : w.pc = pcAt (base + 44))
    (hx11 : w.getReg .x11 = BitVec.ofNat 64 pPtr)
    (hx12 : w.getReg .x12 = BitVec.ofNat 64 qPtr)
    (hx13 : w.getReg .x13 = BitVec.ofNat 64 remPtr)
    (hx14 : w.getReg .x14 = BitVec.ofNat 64 b) :
    ∃ z : State, GuardedRunsLe regions image w z 66 66 ∧
      z.pc = pcAt (base + 71) ∧
      (∀ addr, addr < 2 ^ 64 →
        (addr < qPtr ∨ qPtr + 48 ≤ addr) → (addr < remPtr ∨ remPtr + 40 ≤ addr) →
        rdW z addr = rdW w addr) ∧
      getU z remPtr 5 = getU w remPtr 5 - getU w pPtr 4 ∧
      getU z qPtr 6 = getU w qPtr 6 + 2 ^ b ∧
      (∀ j, j < b → (rdW z (qPtr + 8 * (j / 64))).getLsbD (j % 64) =
        (rdW w (qPtr + 8 * (j / 64))).getLsbD (j % 64)) ∧
      (∀ r, IsBabaiSaved r ∨ r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 →
        z.getReg r = w.getReg r) := by
  have hpLt := hpBuf.lt_pow64; have hqLt := hqBuf.lt_pow64; have hrLt := hremBuf.lt_pow64
  obtain ⟨u1, ru1, hpc1, hm1, hx15_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 44) (by decide) hpc) hpc (by decide)
  obtain ⟨u2, ru2, hpc2, hm2, hx16_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 45) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨u3, ru3, hpc3, hm3, hx17_3, hr3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 46) (by decide) hpc2) hpc2 (by decide)
  let Inv : Nat → State → Prop := fun t st =>
    st.pc = (if t < 4 then pcAt (base + 47) else pcAt (base + 60)) ∧
    MemOnlyIn w st remPtr (remPtr + 32) ∧
    (∀ j, t ≤ j → j < 4 → rdW st (remPtr + 8 * j) = rdW w (remPtr + 8 * j)) ∧
    st.getReg .x11 = BitVec.ofNat 64 pPtr ∧ st.getReg .x12 = BitVec.ofNat 64 qPtr ∧
    st.getReg .x13 = BitVec.ofNat 64 remPtr ∧ st.getReg .x14 = BitVec.ofNat 64 b ∧
    st.getReg .x16 = BitVec.ofNat 64 t ∧ st.getReg .x17 = 4#64 ∧
    (st.getReg .x15).toNat ≤ 1 ∧
    getU st remPtr t + getU w pPtr t = getU w remPtr t + (st.getReg .x15).toNat * 2 ^ (64 * t) ∧
    (∀ r, IsBabaiSaved r ∨ r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 → st.getReg r = w.getReg r)
  obtain ⟨s4, r4, hInv4⟩ :=
    loop_iter_le (regions := regions) (image := image) (Inv := Inv) (cSt := 13) (cCy := 13) 4
      (fun t ht st ⟨hpct, hmot, hremt, hx11t, hx12t, hx13t, hx14t, hx16t, hx17t, hbrle, heqt, hsavt⟩ => by
        have hpc47 : st.pc = pcAt (base + 47) := by simpa only [ht, ↓reduceIte] using hpct
        obtain ⟨v1, rv1, hpcv1, hmv1, hx5_1, hrv1⟩ :=
          step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 47) (by decide) hpc47) hpc47 (by decide)
        obtain ⟨v2, rv2, hpcv2, hmv2, hx6_2, hrv2⟩ :=
          step_add_ex (regions := regions) (fetch_of_slice hslice (k := 48) (by decide) hpcv1) hpcv1 (by decide)
        have hx5_1eq : v1.getReg .x5 = BitVec.ofNat 64 (8 * t) := by
          rw [hx5_1, hx16t]; exact slli3_eq_mul8 (by omega)
        have hx6_2eq : v2.getReg .x6 = BitVec.ofNat 64 (remPtr + 8 * t) := by
          rw [hx6_2, hrv1 .x13 (by decide), hx13t, hx5_1eq, bv64_add]
        have haddrR : v2.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (remPtr + 8 * t) := by
          rw [sext12_zero, BitVec.add_zero, hx6_2eq]
        obtain ⟨v3, rv3, hpcv3, hmv3, hx28_3, hrv3⟩ :=
          step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 49) (by decide) hpcv2)
            hpcv2 hremBuf.toRead (by omega) haddrR (by decide)
        obtain ⟨v4, rv4, hpcv4, hmv4, hx7_4, hrv4⟩ :=
          step_add_ex (regions := regions) (fetch_of_slice hslice (k := 50) (by decide) hpcv3) hpcv3 (by decide)
        have haddrP : v4.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pPtr + 8 * t) := by
          rw [sext12_zero, BitVec.add_zero, hx7_4, hrv3 .x11 (by decide), hrv2 .x11 (by decide),
              hrv1 .x11 (by decide), hx11t, hrv3 .x5 (by decide), hrv2 .x5 (by decide), hx5_1eq, bv64_add]
        obtain ⟨v5, rv5, hpcv5, hmv5, hx29_5, hrv5⟩ :=
          step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 51) (by decide) hpcv4)
            hpcv4 hpBuf ht haddrP (by decide)
        obtain ⟨v6, rv6, hpcv6, hmv6, hx30_6, hrv6⟩ :=
          step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 52) (by decide) hpcv5) hpcv5 (by decide)
        obtain ⟨v7, rv7, hpcv7, hmv7, hx28_7, hrv7⟩ :=
          step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 53) (by decide) hpcv6) hpcv6 (by decide)
        obtain ⟨v8, rv8, hpcv8, hmv8, hx31_8, hrv8⟩ :=
          step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 54) (by decide) hpcv7) hpcv7 (by decide)
        obtain ⟨v9, rv9, hpcv9, hmv9, hx28_9, hrv9⟩ :=
          step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 55) (by decide) hpcv8) hpcv8 (by decide)
        obtain ⟨v10, rv10, hpcv10, hmv10, hx15_10, hrv10⟩ :=
          step_or_ex (regions := regions) (fetch_of_slice hslice (k := 56) (by decide) hpcv9) hpcv9 (by decide)
        have haddr10 : v10.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (remPtr + 8 * t) := by
          rw [sext12_zero, BitVec.add_zero, hrv10 .x6 (by decide), hrv9 .x6 (by decide), hrv8 .x6 (by decide),
              hrv7 .x6 (by decide), hrv6 .x6 (by decide), hrv5 .x6 (by decide), hrv4 .x6 (by decide),
              hrv3 .x6 (by decide), hx6_2eq]
        obtain ⟨v11, rv11, hpcv11, hrd11, hoth11, hrv11⟩ :=
          step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 57) (by decide) hpcv10)
            hpcv10 hremBuf (by omega) haddr10
        obtain ⟨v12, rv12, hpcv12, hmv12, hx16_12, hrv12⟩ :=
          step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 58) (by decide) hpcv11) hpcv11 (by decide)
        have r16 := ((((rv1.thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5).thenDo rv6
        have r712 := ((((rv7.thenDo rv8).thenDo rv9).thenDo rv10).thenDo rv11).thenDo rv12
        have hm10st : v10.mem = st.mem :=
          hmv10.trans (hmv9.trans (hmv8.trans (hmv7.trans (hmv6.trans (hmv5.trans (hmv4.trans (hmv3.trans (hmv2.trans hmv1))))))))
        have hothv12 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 →
            v12.getReg r = st.getReg r := fun r hr =>
          (hrv12 r hr.2.2.2.2.1).trans ((hrv11 r).trans ((hrv10 r hr.2.2.2.1).trans ((hrv9 r hr.2.2.2.2.2.1).trans
            ((hrv8 r hr.2.2.2.2.2.2.2.2).trans ((hrv7 r hr.2.2.2.2.2.1).trans ((hrv6 r hr.2.2.2.2.2.2.2.1).trans
              ((hrv5 r hr.2.2.2.2.2.2.1).trans ((hrv4 r hr.2.2.1).trans ((hrv3 r hr.2.2.2.2.2.1).trans
                ((hrv2 r hr.2.1).trans (hrv1 r hr.1)))))))))))
        set a := rdW w (remPtr + 8 * t)
        set pv := rdW w (pPtr + 8 * t)
        set br := st.getReg .x15
        have ha_eq : v5.getReg .x28 = a := by
          rw [hrv5 .x28 (by decide), hrv4 .x28 (by decide), hx28_3]
          unfold rdW MachineState.getMem; rw [hmv2, hmv1]; exact hremt t (le_refl _) ht
        have hp_eq : v5.getReg .x29 = pv := by
          rw [hx29_5]; unfold rdW MachineState.getMem; rw [hmv4, hmv3, hmv2, hmv1]
          exact hmot (pPtr + 8 * t) (by omega) (by omega)
        have hbr_v7 : v7.getReg .x15 = br :=
          (hrv7 .x15 (by decide)).trans ((hrv6 .x15 (by decide)).trans ((hrv5 .x15 (by decide)).trans
            ((hrv4 .x15 (by decide)).trans ((hrv3 .x15 (by decide)).trans ((hrv2 .x15 (by decide)).trans (hrv1 .x15 (by decide)))))))
        have hd1_eq : v7.getReg .x28 = a - pv := by
          rw [hx28_7, hrv6 .x28 (by decide), ha_eq, hrv6 .x29 (by decide), hp_eq]
        have hb1_eq : v6.getReg .x30 = if BitVec.ult a pv then 1#64 else 0#64 := by
          rw [hx30_6, ha_eq, hp_eq]
        have hb2_eq : v8.getReg .x31 = if BitVec.ult (a - pv) br then 1#64 else 0#64 := by
          rw [hx31_8, hd1_eq, hbr_v7]
        have hd2_eq : v9.getReg .x28 = (a - pv) - br := by
          rw [hx28_9, hrv8 .x28 (by decide), hd1_eq, hrv8 .x15 (by decide), hbr_v7]
        have hbout_eq : v12.getReg .x15 =
            (if BitVec.ult a pv then 1#64 else 0#64) ||| (if BitVec.ult (a - pv) br then 1#64 else 0#64) := by
          rw [hrv12 .x15 (by decide), hrv11 .x15, hx15_10, hrv9 .x30 (by decide), hrv8 .x30 (by decide),
              hrv7 .x30 (by decide), hb1_eq, hrv9 .x31 (by decide), hb2_eq]
        have hsub := sub_borrow_limb a pv br hbrle
        have hrdv12 : rdW v12 (remPtr + 8 * t) = (a - pv) - br := by
          have : rdW v12 (remPtr + 8 * t) = rdW v11 (remPtr + 8 * t) := by unfold rdW MachineState.getMem; rw [hmv12]
          rw [this, hrd11, hrv10 .x28 (by decide), hd2_eq]
        have hothv12m : ∀ addr, addr < 2 ^ 64 → addr ≠ remPtr + 8 * t → rdW v12 addr = rdW st addr := fun addr ha hne => by
          have : rdW v12 addr = rdW v11 addr := by unfold rdW MachineState.getMem; rw [hmv12]
          rw [this, hoth11 addr ha hne]; unfold rdW MachineState.getMem; rw [hm10st]
        have hgu12 : getU v12 remPtr t = getU st remPtr t :=
          getU_congr fun j hj => hothv12m (remPtr + 8 * j) (by omega) (by omega)
        have hpow : 2 ^ (64 * (t + 1)) = 2 ^ 64 * 2 ^ (64 * t) := by
          rw [show 64 * (t + 1) = 64 + 64 * t by omega, Nat.pow_add]
        have heq12 : getU v12 remPtr (t + 1) + getU w pPtr (t + 1) =
            getU w remPtr (t + 1) + (v12.getReg .x15).toNat * 2 ^ (64 * (t + 1)) := by
          rw [getU_succ, getU_succ, getU_succ, hgu12, hrdv12, hbout_eq, hpow]
          have hsubP := congrArg (· * 2 ^ (64 * t)) hsub.2
          linarith only [hsubP, heqt]
        have hx16_12eq : v12.getReg .x16 = BitVec.ofNat 64 (t + 1) := by
          rw [hx16_12, hrv11 .x16, hrv10 .x16 (by decide), hrv9 .x16 (by decide), hrv8 .x16 (by decide),
              hrv7 .x16 (by decide), hrv6 .x16 (by decide), hrv5 .x16 (by decide), hrv4 .x16 (by decide),
              hrv3 .x16 (by decide), hrv2 .x16 (by decide), hrv1 .x16 (by decide), hx16t, bv64_add_sext12_nat (by decide)]
        have hx17_12 : v12.getReg .x17 = 4#64 := (hothv12 .x17 (by decide)).trans hx17t
        have hmov12 : MemOnlyIn w v12 remPtr (remPtr + 32) :=
          hmot.trans fun addr ha hd => hothv12m addr ha (by omega)
        have hremv12 : ∀ j, t + 1 ≤ j → j < 4 → rdW v12 (remPtr + 8 * j) = rdW w (remPtr + 8 * j) := fun j hj1 hj2 => by
          rw [hothv12m (remPtr + 8 * j) (by omega) (by omega)]; exact hremt j (by omega) hj2
        have hsavv12 : ∀ r, IsBabaiSaved r ∨ r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 →
            v12.getReg r = w.getReg r := fun r hr => by
          have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
            rcases hr with h | rfl | rfl | rfl | rfl | rfl
            · unfold IsBabaiSaved at h
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl <;> decide
            all_goals decide
          exact (hothv12 r hne).trans (hsavt r hr)
        by_cases hnext : t + 1 < 4
        · obtain ⟨v13, rv13, hpcv13, hmv13, hrv13⟩ :=
            step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 59) (by decide) hpcv12) hpcv12
              (by rw [hx16_12eq, hx17_12, bv64_toNat_eq (by omega), show (4#64).toNat = 4 from rfl]; exact hnext)
              (pcAt_br base (by omega) (by decide) (by decide))
          refine ⟨v13, GuardedRunsLe.of_exact ((r16.thenDo r712).thenDo rv13),
            by simp only [hnext, ↓reduceIte]; exact hpcv13,
            hmov12.trans (MemOnlyIn.of_mem_eq hmv13 _ _),
            fun j hj1 hj2 => by
              have : rdW v13 (remPtr + 8 * j) = rdW v12 (remPtr + 8 * j) := by unfold rdW MachineState.getMem; rw [hmv13]
              rw [this]; exact hremv12 j hj1 hj2,
            (hrv13 .x11).trans ((hsavv12 .x11 (by decide)).trans hx11),
            (hrv13 .x12).trans ((hsavv12 .x12 (by decide)).trans hx12),
            (hrv13 .x13).trans ((hsavv12 .x13 (by decide)).trans hx13),
            (hrv13 .x14).trans ((hsavv12 .x14 (by decide)).trans hx14),
            (hrv13 .x16).trans hx16_12eq, (hrv13 .x17).trans hx17_12,
            by rw [hrv13 .x15, hbout_eq]; exact hsub.1,
            by have hgu13 : getU v13 remPtr (t + 1) = getU v12 remPtr (t + 1) :=
                 getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmv13]
               rw [hgu13, hrv13 .x15]; exact heq12,
            fun r hr => (hrv13 r).trans (hsavv12 r hr)⟩
        · obtain ⟨v13, rv13, hpcv13, hmv13, hrv13⟩ :=
            step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 59) (by decide) hpcv12) hpcv12
              (by rw [hx16_12eq, hx17_12, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          refine ⟨v13, GuardedRunsLe.of_exact ((r16.thenDo r712).thenDo rv13),
            by simp only [hnext, ↓reduceIte]; exact hpcv13,
            hmov12.trans (MemOnlyIn.of_mem_eq hmv13 _ _),
            fun j hj1 hj2 => by
              have : rdW v13 (remPtr + 8 * j) = rdW v12 (remPtr + 8 * j) := by unfold rdW MachineState.getMem; rw [hmv13]
              rw [this]; exact hremv12 j hj1 hj2,
            (hrv13 .x11).trans ((hsavv12 .x11 (by decide)).trans hx11),
            (hrv13 .x12).trans ((hsavv12 .x12 (by decide)).trans hx12),
            (hrv13 .x13).trans ((hsavv12 .x13 (by decide)).trans hx13),
            (hrv13 .x14).trans ((hsavv12 .x14 (by decide)).trans hx14),
            (hrv13 .x16).trans hx16_12eq, (hrv13 .x17).trans hx17_12,
            by rw [hrv13 .x15, hbout_eq]; exact hsub.1,
            by have hgu13 : getU v13 remPtr (t + 1) = getU v12 remPtr (t + 1) :=
                 getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmv13]
               rw [hgu13, hrv13 .x15]; exact heq12,
            fun r hr => (hrv13 r).trans (hsavv12 r hr)⟩)
      ⟨by simp only [show 0 < 4 by decide, ↓reduceIte]; exact hpc3,
       MemOnlyIn.of_mem_eq (hm3.trans (hm2.trans hm1)) _ _,
       fun j _ _ => by unfold rdW MachineState.getMem; rw [hm3, hm2, hm1],
       (hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11)),
       (hr3 .x12 (by decide)).trans ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12)),
       (hr3 .x13 (by decide)).trans ((hr2 .x13 (by decide)).trans ((hr1 .x13 (by decide)).trans hx13)),
       (hr3 .x14 (by decide)).trans ((hr2 .x14 (by decide)).trans ((hr1 .x14 (by decide)).trans hx14)),
       by rw [hr3 .x16 (by decide), hx16_2, sext12_zero],
       by rw [hx17_3, sext12_ofNat (by decide)],
       by rw [hr3 .x15 (by decide), hr2 .x15 (by decide), hx15_1, sext12_zero]; decide,
       by rw [hr3 .x15 (by decide), hr2 .x15 (by decide), hx15_1, sext12_zero]; rfl,
       fun r hr => by
         have hne : r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 := by
           rcases hr with h | rfl | rfl | rfl | rfl | rfl
           · unfold IsBabaiSaved at h
             rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
               rfl | rfl | rfl | rfl | rfl <;> decide
           all_goals decide
         exact (hr3 r hne.2.2).trans ((hr2 r hne.2.1).trans (hr1 r hne.1))⟩
  rcases hInv4 with ⟨hpc4, hmo4, _, hx11_4, hx12_4, hx13_4, hx14_4, _, _, hbr4le, heq4, hsav4⟩
  have hpc60 : s4.pc = pcAt (base + 60) := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpc4
  -- Propagate borrow into rem[4] [60..62] + set bit b of q [63..70]
  have haddrR4 : s4.getReg .x13 + signExtend12 (BitVec.ofNat 12 32) = BitVec.ofNat 64 (remPtr + 8 * 4) := by
    rw [hx13_4, bv64_add_sext12_nat (by decide)]
  obtain ⟨z1, rz1, hpcz1, hmz1, hx28_1, hrz1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 60) (by decide) hpc60)
      hpc60 hremBuf.toRead (by decide) haddrR4 (by decide)
  obtain ⟨z2, rz2, hpcz2, hmz2, hx28_2, hrz2⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 61) (by decide) hpcz1) hpcz1 (by decide)
  have haddrR4' : z2.getReg .x13 + signExtend12 (BitVec.ofNat 12 32) = BitVec.ofNat 64 (remPtr + 8 * 4) := by
    rw [hrz2 .x13 (by decide), hrz1 .x13 (by decide), hx13_4, bv64_add_sext12_nat (by decide)]
  obtain ⟨z3, rz3, hpcz3, hrdz3, hothz3, hrz3⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 62) (by decide) hpcz2)
      hpcz2 hremBuf (by decide) haddrR4'
  obtain ⟨z4, rz4, hpcz4, hmz4, hx5_4, hrz4⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 63) (by decide) hpcz3) hpcz3 (by decide)
  obtain ⟨z5, rz5, hpcz5, hmz5, hx5_5, hrz5⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 64) (by decide) hpcz4) hpcz4 (by decide)
  obtain ⟨z6, rz6, hpcz6, hmz6, hx5_6, hrz6⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 65) (by decide) hpcz5) hpcz5 (by decide)
  have hx14_z3 : z3.getReg .x14 = BitVec.ofNat 64 b :=
    (hrz3 .x14).trans ((hrz2 .x14 (by decide)).trans ((hrz1 .x14 (by decide)).trans hx14_4))
  have hx5_4eq : z4.getReg .x5 = BitVec.ofNat 64 (b / 64) := by
    rw [hx5_4, hx14_z3]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        show (6 : BitVec 6).toNat = 6 from rfl, Nat.shiftRight_eq_div_pow]
  have hx5_6eq : z6.getReg .x5 = BitVec.ofNat 64 (qPtr + 8 * (b / 64)) := by
    rw [hx5_6, hrz5 .x12 (by decide), hrz4 .x12 (by decide), hrz3 .x12, hrz2 .x12 (by decide),
        hrz1 .x12 (by decide), hx12_4, hx5_5, hx5_4eq, slli3_eq_mul8 (by omega), bv64_add]
  have haddrQ : z6.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (qPtr + 8 * (b / 64)) := by
    rw [sext12_zero, BitVec.add_zero, hx5_6eq]
  obtain ⟨z7, rz7, hpcz7, hmz7, hx6_7, hrz7⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 66) (by decide) hpcz6)
      hpcz6 hqBuf.toRead (by omega) haddrQ (by decide)
  obtain ⟨z8, rz8, hpcz8, hmz8, hx7_8, hrz8⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 67) (by decide) hpcz7) hpcz7 (by decide)
  obtain ⟨z9, rz9, hpcz9, hmz9, hx7_9, hrz9⟩ :=
    step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 68) (by decide) hpcz8) hpcz8 (by decide)
  obtain ⟨z10, rz10, hpcz10, hmz10, hx6_10, hrz10⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 69) (by decide) hpcz9) hpcz9 (by decide)
  have haddrQ10 : z10.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (qPtr + 8 * (b / 64)) := by
    rw [sext12_zero, BitVec.add_zero, hrz10 .x5 (by decide), hrz9 .x5 (by decide),
        hrz8 .x5 (by decide), hrz7 .x5 (by decide), hx5_6eq]
  obtain ⟨z, rz11, hpcz, hrdz, hothz, hrz11⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 70) (by decide) hpcz10)
      hpcz10 hqBuf (by omega) haddrQ10
  have r15 := ((((rz1.thenDo rz2).thenDo rz3).thenDo rz4).thenDo rz5).thenDo rz6
  have r611 := ((((rz7.thenDo rz8).thenDo rz9).thenDo rz10).thenDo rz11)
  have hmz10z3 : z10.mem = z3.mem :=
    hmz10.trans (hmz9.trans (hmz8.trans (hmz7.trans (hmz6.trans (hmz5.trans hmz4)))))
  have hmz2s4 : z2.mem = s4.mem := hmz2.trans hmz1
  have hrem4_s4 : rdW s4 (remPtr + 8 * 4) = rdW w (remPtr + 8 * 4) :=
    hmo4 (remPtr + 8 * 4) (by omega) (by omega)
  have hbr_le_r4 : (s4.getReg .x15).toNat ≤ (rdW w (remPtr + 8 * 4)).toNat := by
    have hrem5w : getU w remPtr 5 = getU w remPtr 4 + (rdW w (remPtr + 8 * 4)).toNat * 2 ^ 256 :=
      getU_succ w remPtr 4
    have h4lt : getU s4 remPtr 4 < 2 ^ 256 := by
      simpa only [show 64 * 4 = 256 by decide] using getU_lt s4 remPtr 4
    rw [show 64 * 4 = 256 by decide] at heq4
    have haux : ∀ (r5 r4 s4u p4 br hi P : Nat),
        r5 = r4 + hi * P → p4 ≤ r5 → s4u < P → s4u + p4 = r4 + br * P → 0 < P → br ≤ hi := by
      intro r5 r4 s4u p4 br hi P h1 h2 h3 h4 hP; nlinarith
    exact haux _ _ _ _ _ _ (2 ^ 256) hrem5w hge h4lt heq4 (Nat.two_pow_pos 256)
  have hrem4_z : rdW z (remPtr + 8 * 4) = rdW w (remPtr + 8 * 4) - s4.getReg .x15 := by
    rw [hothz (remPtr + 8 * 4) (by omega) (by omega)]
    have : rdW z10 (remPtr + 8 * 4) = rdW z3 (remPtr + 8 * 4) := by unfold rdW MachineState.getMem; rw [hmz10z3]
    rw [this, hrdz3, hx28_2, hx28_1, hrz1 .x15 (by decide), hrem4_s4]
  have hrem_eq : getU z remPtr 5 = getU w remPtr 5 - getU w pPtr 4 := by
    have h4eq : getU z remPtr 4 = getU s4 remPtr 4 := getU_congr fun j hj => by
      rw [hothz (remPtr + 8 * j) (by omega) (by omega)]
      have : rdW z10 (remPtr + 8 * j) = rdW z3 (remPtr + 8 * j) := by unfold rdW MachineState.getMem; rw [hmz10z3]
      rw [this, hothz3 (remPtr + 8 * j) (by omega) (by omega)]; unfold rdW MachineState.getMem; rw [hmz2s4]
    have hsub4 : (rdW w (remPtr + 8 * 4) - s4.getReg .x15).toNat =
        (rdW w (remPtr + 8 * 4)).toNat - (s4.getReg .x15).toNat := by
      have ha := (rdW w (remPtr + 8 * 4)).isLt; have hb' := (s4.getReg .x15).isLt
      rw [BitVec.toNat_sub]; omega
    rw [getU_succ, h4eq, hrem4_z, hsub4]
    have hrem5w : getU w remPtr 5 = getU w remPtr 4 + (rdW w (remPtr + 8 * 4)).toNat * 2 ^ 256 :=
      getU_succ w remPtr 4
    rw [show 64 * 4 = 256 by decide] at heq4 ⊢
    have haux : ∀ (r5 r4 s4u p4 br hi P : Nat),
        r5 = r4 + hi * P → s4u + p4 = r4 + br * P → br ≤ hi → s4u + (hi - br) * P = r5 - p4 := by
      intro r5 r4 s4u p4 br hi P h1 h2 h3
      have hsubP : (hi - br) * P + br * P = hi * P := by rw [← Nat.add_mul, Nat.sub_add_cancel h3]
      omega
    exact haux _ _ _ _ _ _ (2 ^ 256) hrem5w heq4 hbr_le_r4
  have hq_pre : ∀ addr, addr < 2 ^ 64 → (addr < remPtr ∨ remPtr + 40 ≤ addr) →
      rdW z10 addr = rdW w addr := fun addr ha hdisj => by
    have : rdW z10 addr = rdW z3 addr := by unfold rdW MachineState.getMem; rw [hmz10z3]
    rw [this, hothz3 addr ha (by omega)]
    have : rdW z2 addr = rdW s4 addr := by unfold rdW MachineState.getMem; rw [hmz2s4]
    rw [this]; exact hmo4 addr ha (by omega)
  have hq_set : rdW z (qPtr + 8 * (b / 64)) = rdW w (qPtr + 8 * (b / 64)) ||| (1#64 <<< (b % 64)) := by
    rw [hrdz, hx6_10, hrz9 .x6 (by decide), hrz8 .x6 (by decide), hx6_7,
        hx7_9, hx7_8, sext12_ofNat (by decide), hrz8 .x14 (by decide), hrz7 .x14 (by decide),
        hrz6 .x14 (by decide), hrz5 .x14 (by decide), hrz4 .x14 (by decide), hx14_z3,
        bv64_toNat_eq (by omega)]
    have h1 : rdW z6 (qPtr + 8 * (b / 64)) = rdW z10 (qPtr + 8 * (b / 64)) := by
      unfold rdW MachineState.getMem; rw [hmz10, hmz9, hmz8, hmz7]
    rw [h1, hq_pre (qPtr + 8 * (b / 64)) (by omega) (by omega)]
  have hq_oth : ∀ j, j < 6 → j ≠ b / 64 → rdW z (qPtr + 8 * j) = rdW w (qPtr + 8 * j) := fun j hj hne => by
    rw [hothz (qPtr + 8 * j) (by omega) (by omega), hq_pre (qPtr + 8 * j) (by omega) (by omega)]
  have hq_eq : getU z qPtr 6 = getU w qPtr 6 + 2 ^ b := setBit_getU_add hb hqBit0 hq_set hq_oth
  have hq_bits : ∀ j, j < b → (rdW z (qPtr + 8 * (j / 64))).getLsbD (j % 64) =
      (rdW w (qPtr + 8 * (j / 64))).getLsbD (j % 64) := fun j hj => by
    by_cases hdiv : j / 64 = b / 64
    · rw [hdiv, hq_set, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      have hne : j % 64 ≠ b % 64 := by omega
      by_cases hlt : j % 64 < b % 64
      · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false]
      · have hpos : 0 < j % 64 - b % 64 := by omega
        have h1 : (1#64 : BitVec 64).getLsbD (j % 64 - b % 64) = false := by
          rw [BitVec.getLsbD_ofNat, decide_eq_true (by omega), Bool.true_and]
          exact Nat.testBit_lt_two_pow
            (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
        simp only [hlt, decide_false, Bool.not_false, h1, Bool.and_false, Bool.or_false]
    · rw [hq_oth (j / 64) (by omega) hdiv]
  refine ⟨z, (((GuardedRunsLe.of_exact ((ru1.thenDo ru2).thenDo ru3)).thenDo r4).thenDo
      (GuardedRunsLe.of_exact (r15.thenDo r611))).mono (by decide) (by decide),
    hpcz, fun addr ha hq hr => by rw [hothz addr ha (by omega)]; exact hq_pre addr ha hr,
    hrem_eq, hq_eq, hq_bits, fun r hr => ?_⟩
  have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 := by
    rcases hr with h | rfl | rfl | rfl | rfl | rfl
    · unfold IsBabaiSaved at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> decide
    all_goals decide
  exact (hrz11 r).trans ((hrz10 r hne.2.1).trans ((hrz9 r hne.2.2.1).trans ((hrz8 r hne.2.2.1).trans
    ((hrz7 r hne.2.1).trans ((hrz6 r hne.1).trans ((hrz5 r hne.1).trans ((hrz4 r hne.1).trans
      ((hrz3 r).trans ((hrz2 r hne.2.2.2).trans ((hrz1 r hne.2.2.2).trans (hsav4 r hr)))))))))))

/-- **Exact Specification of `udivrem6x4Code` (`B8`):**
Runs in `≤ 66,000` cycles, modifies ONLY `qPtr[0..5]` and `remPtr[0..4]`, preserves `IsBabaiSaved`,
and computes exact Euclidean quotient and remainder of 6-limb `N = getU s numPtr 6` divided by
4-limb `p = getU s pPtr 4` (`0 < p < 2^256`):
- `getU sf qPtr 6 * p + getU sf remPtr 5 = N`
- `getU sf remPtr 5 < p`
- `sf.getReg .x10 = 1#64` iff `getU sf remPtr 5 = 0` (`p ∣ N`)! -/
theorem udivrem6x4_spec {regions : MemoryRegions} {image : Image}
    {base numPtr pPtr qPtr remPtr ret : Nat} {s : State}
    (hslice : SliceAt image base udivrem6x4Code)
    (hnumBuf : BufOk regions image numPtr 6 false)
    (hpBuf : BufOk regions image pPtr 4 false)
    (hqBuf : BufOk regions image qPtr 6 true)
    (hremBuf : BufOk regions image remPtr 5 true)
    (hdisjNQ : numPtr + 48 ≤ qPtr ∨ qPtr + 48 ≤ numPtr)
    (hdisjNR : numPtr + 48 ≤ remPtr ∨ remPtr + 40 ≤ numPtr)
    (hdisjPQ : pPtr + 32 ≤ qPtr ∨ qPtr + 48 ≤ pPtr)
    (hdisjPR : pPtr + 32 ≤ remPtr ∨ remPtr + 40 ≤ pPtr)
    (hdisjQR : qPtr + 48 ≤ remPtr ∨ remPtr + 40 ≤ qPtr)
    (hpPos : 0 < getU s pPtr 4)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 numPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 qPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 remPtr) :
    ∃ sf : State, GuardedRunsLe regions image s sf 66000 66000 ∧
      sf.pc = pcAt ret ∧
      (∀ addr, addr < 2 ^ 64 →
        (addr < qPtr ∨ qPtr + 48 ≤ addr) → (addr < remPtr ∨ remPtr + 40 ≤ addr) →
        rdW sf addr = rdW s addr) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      getU sf qPtr 6 * getU s pPtr 4 + getU sf remPtr 5 = getU s numPtr 6 ∧
      getU sf remPtr 5 < getU s pPtr 4 ∧
      sf.getReg .x10 = (if getU sf remPtr 5 = 0 then 1#64 else 0#64) := by
  have hnLt := hnumBuf.lt_pow64; have hpLt := hpBuf.lt_pow64
  have hqLt := hqBuf.lt_pow64; have hrLt := hremBuf.lt_pow64
  obtain ⟨s0, r0, hpc0, hoth0, hq0, hr0, hx14_0, hreg0⟩ :=
    udiv_init (regions := regions) hslice hqBuf hremBuf hdisjQR hpc hx12 hx13
  set N := getU s numPtr 6
  set p := getU s pPtr 4
  -- Loop invariant `step = 0..384` (after processing bits `383` down to `b_rem = 384 - step`):
  -- `(getU st qPtr 6 / 2^(384 - step)) * p + getU st remPtr 5 = N / 2^(384 - step)`
  -- AND `getU st remPtr 5 < p` AND all bits `< 384 - step` of `q` are `0`!
  let Inv : Nat → State → Prop := fun step st =>
    let brem := 384 - step
    st.pc = (if step < 384 then pcAt (base + 12) else pcAt (base + 72)) ∧
    (∀ addr, addr < 2 ^ 64 →
      (addr < qPtr ∨ qPtr + 48 ≤ addr) → (addr < remPtr ∨ remPtr + 40 ≤ addr) →
      rdW st addr = rdW s addr) ∧
    st.getReg .x10 = BitVec.ofNat 64 numPtr ∧ st.getReg .x11 = BitVec.ofNat 64 pPtr ∧
    st.getReg .x12 = BitVec.ofNat 64 qPtr ∧ st.getReg .x13 = BitVec.ofNat 64 remPtr ∧
    st.getReg .x14 = BitVec.ofNat 64 brem ∧
    (∀ r, IsBabaiSaved r → st.getReg r = s.getReg r) ∧
    getU st remPtr 5 < p ∧
    2 ^ brem ∣ getU st qPtr 6 ∧
    (getU st qPtr 6 / 2 ^ brem) * p + getU st remPtr 5 = N / 2 ^ brem ∧
    (∀ j, j < brem → (rdW st (qPtr + 8 * (j / 64))).getLsbD (j % 64) = false)
  obtain ⟨s384, r384, hInv384⟩ :=
    loop_iter_le (regions := regions) (image := image) (Inv := Inv) (cSt := 170) (cCy := 170) 384
      (fun step hstep st ⟨hpct, hotht, hx10t, hx11t, hx12t, hx13t, hx14t, hsavt, hremLt, hdvdQ, heqT, hqZero⟩ => by
        set b := 384 - (step + 1)
        have hb : b < 384 := by omega
        have hbrem : 384 - step = b + 1 := by omega
        have hpc12 : st.pc = pcAt (base + 12) := by simpa only [hstep, ↓reduceIte] using hpct
        have hNumEq : ∀ j, j < 6 → rdW st (numPtr + 8 * j) = rdW s (numPtr + 8 * j) := fun j hj =>
          hotht (numPtr + 8 * j) (by omega) (by omega) (by omega)
        have hPEq : ∀ j, j < 4 → rdW st (pPtr + 8 * j) = rdW s (pPtr + 8 * j) := fun j hj =>
          hotht (pPtr + 8 * j) (by omega) (by omega) (by omega)
        obtain ⟨u, ru, hpcu, hmu, hx14u, hbitu, hothu⟩ :=
          udiv_phaseA (regions := regions) hslice hnumBuf hb hNumEq hpc12 hx10t (by rw [hx14t, hbrem])
        have hrem_u : getU u remPtr 5 = getU st remPtr 5 :=
          getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmu]
        obtain ⟨v, rv, hpcv, hmov, hremv, hothv⟩ :=
          udiv_phaseB (regions := regions) hslice hremBuf
            (by rw [hrem_u]; exact lt_trans hremLt (by simpa only [show 64 * 4 = 256 by decide] using getU_lt s pPtr 4))
            (by rw [hbitu]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
            hpcu ((hothu .x13 (by decide)).trans hx13t)
        have hoth_vs : ∀ addr, addr < 2 ^ 64 →
            (addr < qPtr ∨ qPtr + 48 ≤ addr) → (addr < remPtr ∨ remPtr + 40 ≤ addr) →
            rdW v addr = rdW s addr := fun addr ha hq hr => by
          rw [hmov addr ha hr]; unfold rdW MachineState.getMem; rw [hmu]; exact hotht addr ha hq hr
        have hp_v : getU v pPtr 4 = p := getU_congr fun j hj => hoth_vs (pPtr + 8 * j) (by omega) (by omega) (by omega)
        have hx10v : v.getReg .x10 = BitVec.ofNat 64 numPtr := (hothv .x10 (by decide)).trans ((hothu .x10 (by decide)).trans hx10t)
        have hx11v : v.getReg .x11 = BitVec.ofNat 64 pPtr := (hothv .x11 (by decide)).trans ((hothu .x11 (by decide)).trans hx11t)
        have hx12v : v.getReg .x12 = BitVec.ofNat 64 qPtr := (hothv .x12 (by decide)).trans ((hothu .x12 (by decide)).trans hx12t)
        have hx13v : v.getReg .x13 = BitVec.ofNat 64 remPtr := (hothv .x13 (by decide)).trans ((hothu .x13 (by decide)).trans hx13t)
        have hx14v : v.getReg .x14 = BitVec.ofNat 64 b := (hothv .x14 (by decide)).trans hx14u
        have hsavv : ∀ r, IsBabaiSaved r → v.getReg r = s.getReg r := fun r hr => by
          have hne := isBabaiSaved_ne_divTemps hr
          exact (hothv r ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.1,
            hne.2.2.2.2.2.2.2.2.2.2.1⟩).trans ((hothu r ⟨hne.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1⟩).trans (hsavt r hr))
        obtain ⟨w, rwC, hpcw, hmw, hothw⟩ :=
          udiv_phaseC (regions := regions) hslice hpBuf hremBuf.toRead hpcv hx11v hx13v
        have hrem_w : getU w remPtr 5 = 2 * getU st remPtr 5 + (N / 2 ^ b) % 2 := by
          have : getU w remPtr 5 = getU v remPtr 5 := getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmw]
          rw [this, hremv, hrem_u, hbitu]
        have hp_w : getU w pPtr 4 = p :=
          (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmw]).trans hp_v
        have hq_w : ∀ j, j < 6 → rdW w (qPtr + 8 * j) = rdW st (qPtr + 8 * j) := fun j hj => by
          have : rdW w (qPtr + 8 * j) = rdW v (qPtr + 8 * j) := by unfold rdW MachineState.getMem; rw [hmw]
          rw [this, hmov (qPtr + 8 * j) (by omega) (by omega)]; unfold rdW MachineState.getMem; rw [hmu]
        have hguq_w : getU w qPtr 6 = getU st qPtr 6 := getU_congr hq_w
        have hN_step : N / 2 ^ b = 2 * (N / 2 ^ (b + 1)) + (N / 2 ^ b) % 2 := by
          rw [show N / 2 ^ (b + 1) = (N / 2 ^ b) / 2 by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]]
          exact (Nat.div_add_mod (N / 2 ^ b) 2).symm
        obtain ⟨qCur, hqCur⟩ := hdvdQ
        rw [hbrem] at hqCur heqT
        have hqDiv1 : getU st qPtr 6 / 2 ^ (b + 1) = qCur := by
          rw [hqCur, Nat.mul_div_cancel_left _ (by positivity)]
        have hqDiv0 : getU st qPtr 6 / 2 ^ b = 2 * qCur := by
          rw [hqCur, Nat.pow_succ, show 2 ^ b * 2 * qCur = 2 ^ b * (2 * qCur) by ring,
              Nat.mul_div_cancel_left _ (by positivity)]
        have hqDvdB : 2 ^ b ∣ getU st qPtr 6 := ⟨2 * qCur, by rw [hqCur, Nat.pow_succ]; ring⟩
        have hbranch : ∃ z : State, GuardedRunsLe regions image w z 66 66 ∧
            z.pc = pcAt (base + 71) ∧
            (∀ addr, addr < 2 ^ 64 →
              (addr < qPtr ∨ qPtr + 48 ≤ addr) → (addr < remPtr ∨ remPtr + 40 ≤ addr) →
              rdW z addr = rdW s addr) ∧
            z.getReg .x10 = BitVec.ofNat 64 numPtr ∧ z.getReg .x11 = BitVec.ofNat 64 pPtr ∧
            z.getReg .x12 = BitVec.ofNat 64 qPtr ∧ z.getReg .x13 = BitVec.ofNat 64 remPtr ∧
            z.getReg .x14 = BitVec.ofNat 64 b ∧
            (∀ r, IsBabaiSaved r → z.getReg r = s.getReg r) ∧
            getU z remPtr 5 < p ∧ 2 ^ b ∣ getU z qPtr 6 ∧
            (getU z qPtr 6 / 2 ^ b) * p + getU z remPtr 5 = N / 2 ^ b ∧
            (∀ j, j < b → (rdW z (qPtr + 8 * (j / 64))).getLsbD (j % 64) = false) := by
          by_cases hge : getU v pPtr 4 ≤ getU v remPtr 5
          · have hpc44 : w.pc = pcAt (base + 44) := by simpa only [hge, ↓reduceIte] using hpcw
            have hgeW : getU w pPtr 4 ≤ getU w remPtr 5 := by
              rw [hp_w, hrem_w]; rw [hp_v, hremv, hrem_u, hbitu] at hge; exact hge
            have hqBit0 : (rdW w (qPtr + 8 * (b / 64))).getLsbD (b % 64) = false := by
              rw [hq_w (b / 64) (by omega)]; exact hqZero b (by omega)
            obtain ⟨z, rz, hpcz, hothz, hremz, hqz, hqbitsz, hregz⟩ :=
              udiv_phaseD (regions := regions) hslice hpBuf hqBuf hremBuf hdisjPR hdisjQR hb hgeW hqBit0
                hpc44 ((hothw .x11 (by decide)).trans hx11v) ((hothw .x12 (by decide)).trans hx12v)
                ((hothw .x13 (by decide)).trans hx13v) ((hothw .x14 (by decide)).trans hx14v)
            have hqZ_eq : getU z qPtr 6 = 2 ^ b * (2 * qCur + 1) := by
              rw [hqz, hguq_w, hqCur, Nat.pow_succ]; ring
            have hqZ_div : getU z qPtr 6 / 2 ^ b = 2 * qCur + 1 := by
              rw [hqZ_eq, Nat.mul_div_cancel_left _ (by positivity)]
            have hremZ_eq : getU z remPtr 5 = 2 * getU st remPtr 5 + (N / 2 ^ b) % 2 - p := by
              rw [hremz, hrem_w, hp_w]
            refine ⟨z, rz, hpcz,
              fun addr ha hq hr => by
                rw [hothz addr ha hq hr]; unfold rdW MachineState.getMem; rw [hmw]; exact hoth_vs addr ha hq hr,
              (hregz .x10 (by decide)).trans ((hothw .x10 (by decide)).trans hx10v),
              (hregz .x11 (by decide)).trans ((hothw .x11 (by decide)).trans hx11v),
              (hregz .x12 (by decide)).trans ((hothw .x12 (by decide)).trans hx12v),
              (hregz .x13 (by decide)).trans ((hothw .x13 (by decide)).trans hx13v),
              (hregz .x14 (by decide)).trans ((hothw .x14 (by decide)).trans hx14v),
              fun r hr => (hregz r (Or.inl hr)).trans ((hothw r (by
                unfold IsBabaiSaved at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hsavv r hr)),
              by have : (N / 2 ^ b) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
                 rw [hremZ_eq]; omega,
              ⟨2 * qCur + 1, hqZ_eq⟩,
              by rw [hqZ_div, hremZ_eq, hN_step]; rw [hqDiv1] at heqT
                 rw [hp_v, hremv, hrem_u, hbitu] at hge
                 have h2 : (2 * qCur + 1) * p = 2 * (qCur * p) + p := by ring
                 omega,
              fun j hj => by rw [hqbitsz j hj, hq_w (j / 64) (by omega)]; exact hqZero j (by omega)⟩
          · have hpc71 : w.pc = pcAt (base + 71) := by simpa only [hge, ↓reduceIte] using hpcw
            rw [hp_v, hremv, hrem_u, hbitu] at hge
            refine ⟨w, ⟨0, 0, by decide, by decide, fun f => by
                rw [Nat.zero_add]; cases execute image f w (some regions) <;>
                  simp only [Execution.charge, Nat.zero_add]⟩,
              hpc71,
              fun addr ha hq hr => by unfold rdW MachineState.getMem; rw [hmw]; exact hoth_vs addr ha hq hr,
              (hothw .x10 (by decide)).trans hx10v, (hothw .x11 (by decide)).trans hx11v,
              (hothw .x12 (by decide)).trans hx12v, (hothw .x13 (by decide)).trans hx13v,
              (hothw .x14 (by decide)).trans hx14v,
              fun r hr => (hothw r (by
                unfold IsBabaiSaved at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hsavv r hr),
              by rw [hrem_w]; exact Nat.lt_of_not_ge hge,
              by rw [hguq_w]; exact hqDvdB,
              by rw [hguq_w, hqDiv0, hrem_w, hN_step]; rw [hqDiv1] at heqT
                 have h2 : (2 * qCur) * p = 2 * (qCur * p) := by ring
                 omega,
              fun j hj => by rw [hq_w (j / 64) (by omega)]; exact hqZero j (by omega)⟩
        obtain ⟨z, rz, hpcz, hothz, hx10z, hx11z, hx12z, hx13z, hx14z, hsavz, hremz, hdvdQz, heqz, hq0z⟩ := hbranch
        have rAll := (((GuardedRunsLe.of_exact ru).thenDo rv).thenDo rwC).thenDo rz
        by_cases hnext : step + 1 < 384
        · have hbne : z.getReg .x14 ≠ z.getReg .x0 := by
            rw [hx14z, getReg_x0]; intro h; have := congrArg BitVec.toNat h
            rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
          obtain ⟨z2, rz2, hpcz2, hmz2, hrz2⟩ :=
            step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 71) (by decide) hpcz)
              hpcz hbne (pcAt_br base (by omega) (by decide) (by decide))
          refine ⟨z2, (rAll.thenDo (GuardedRunsLe.of_exact rz2)).mono (by decide) (by decide),
            by simp only [hnext, ↓reduceIte]; exact hpcz2,
            fun addr ha hq hr => by unfold rdW MachineState.getMem; rw [hmz2]; exact hothz addr ha hq hr,
            (hrz2 .x10).trans hx10z, (hrz2 .x11).trans hx11z, (hrz2 .x12).trans hx12z,
            (hrz2 .x13).trans hx13z, (hrz2 .x14).trans hx14z,
            fun r hr => (hrz2 r).trans (hsavz r hr),
            by have hR : getU z2 remPtr 5 = getU z remPtr 5 := getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmz2]
               rw [hR]; exact hremz,
            by have hQ : getU z2 qPtr 6 = getU z qPtr 6 := getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmz2]
               rw [hQ]; exact hdvdQz,
            by have hR : getU z2 remPtr 5 = getU z remPtr 5 := getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmz2]
               have hQ : getU z2 qPtr 6 = getU z qPtr 6 := getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmz2]
               rw [hQ, hR]; exact heqz,
            fun j hj => by unfold rdW MachineState.getMem; rw [hmz2]; exact hq0z j hj⟩
        · have hb0 : b = 0 := by omega
          have hbeq : z.getReg .x14 = z.getReg .x0 := by rw [hx14z, hb0, getReg_x0]
          obtain ⟨z2, rz2, hpcz2, hmz2, hrz2⟩ :=
            step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 71) (by decide) hpcz) hpcz hbeq
          refine ⟨z2, (rAll.thenDo (GuardedRunsLe.of_exact rz2)).mono (by decide) (by decide),
            by simp only [hnext, ↓reduceIte]; exact hpcz2,
            fun addr ha hq hr => by unfold rdW MachineState.getMem; rw [hmz2]; exact hothz addr ha hq hr,
            (hrz2 .x10).trans hx10z, (hrz2 .x11).trans hx11z, (hrz2 .x12).trans hx12z,
            (hrz2 .x13).trans hx13z, (hrz2 .x14).trans hx14z,
            fun r hr => (hrz2 r).trans (hsavz r hr),
            by have hR : getU z2 remPtr 5 = getU z remPtr 5 := getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmz2]
               rw [hR]; exact hremz,
            by have hQ : getU z2 qPtr 6 = getU z qPtr 6 := getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmz2]
               rw [hQ]; exact hdvdQz,
            by have hR : getU z2 remPtr 5 = getU z remPtr 5 := getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmz2]
               have hQ : getU z2 qPtr 6 = getU z qPtr 6 := getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmz2]
               rw [hQ, hR]; exact heqz,
            fun j hj => by unfold rdW MachineState.getMem; rw [hmz2]; exact hq0z j hj⟩)
      ⟨by simp only [show 0 < 384 by decide, ↓reduceIte]; exact hpc0, hoth0,
       (hreg0 .x10 (by decide)).trans hx10, (hreg0 .x11 (by decide)).trans hx11,
       (hreg0 .x12 (by decide)).trans hx12, (hreg0 .x13 (by decide)).trans hx13, hx14_0,
       fun r hr => hreg0 r (isBabaiSaved_ne_divTemps hr).2.2.2.2.2.2.2.1,
       by have hrz : getU s0 remPtr 5 = 0 := by
            have : ∀ L, L ≤ 5 → getU s0 remPtr L = 0 := by
              intro L; induction L with
              | zero => intro _; exact getU_zero _ _
              | succ m ih => intro hm; rw [getU_succ, ih (by omega), hr0 m (by omega), show (0#64).toNat = 0 from rfl, Nat.zero_mul]
            exact this 5 (le_refl _)
          rw [hrz]; exact hpPos,
       by have hqz : getU s0 qPtr 6 = 0 := by
            have : ∀ L, L ≤ 6 → getU s0 qPtr L = 0 := by
              intro L; induction L with
              | zero => intro _; exact getU_zero _ _
              | succ m ih => intro hm; rw [getU_succ, ih (by omega), hq0 m (by omega), show (0#64).toNat = 0 from rfl, Nat.zero_mul]
            exact this 6 (le_refl _)
          rw [hqz]; exact dvd_zero _,
       by have hrz : getU s0 remPtr 5 = 0 := by
            have : ∀ L, L ≤ 5 → getU s0 remPtr L = 0 := by
              intro L; induction L with
              | zero => intro _; exact getU_zero _ _
              | succ m ih => intro hm; rw [getU_succ, ih (by omega), hr0 m (by omega), show (0#64).toNat = 0 from rfl, Nat.zero_mul]
            exact this 5 (le_refl _)
          have hqz : getU s0 qPtr 6 = 0 := by
            have : ∀ L, L ≤ 6 → getU s0 qPtr L = 0 := by
              intro L; induction L with
              | zero => intro _; exact getU_zero _ _
              | succ m ih => intro hm; rw [getU_succ, ih (by omega), hq0 m (by omega), show (0#64).toNat = 0 from rfl, Nat.zero_mul]
            exact this 6 (le_refl _)
          have hNlt : N < 2 ^ 384 := by simpa only [show 64 * 6 = 384 by decide] using getU_lt s numPtr 6
          rw [hrz, hqz, Nat.zero_div, Nat.zero_mul, Nat.add_zero, Nat.div_eq_of_lt hNlt],
       fun j hj => by rw [hq0 (j / 64) (by omega)]; exact BitVec.getLsbD_zero⟩
  rcases hInv384 with ⟨hpcF, hothF, _, _, _, hx13F, _, hsavF, hremLtF, _, heqF, _⟩
  have hpc72 : s384.pc = pcAt (base + 72) := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpcF
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one] at heqF
  -- Epilogue [72..81]: OR rem[0..3] and return `SLTU x10, x5, 1`
  have hrAddr : ∀ j : Nat, j < 4 →
      s384.getReg .x13 + signExtend12 (BitVec.ofNat 12 (8 * j)) = BitVec.ofNat 64 (remPtr + 8 * j) :=
    fun j hj => by rw [hx13F]; exact bv64_add_sext12_nat (by omega)
  obtain ⟨e1, re1, hpce1, hme1, hx5_1, hre1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 72) (by decide) hpc72) hpc72 hremBuf.toRead
      (i := 0) (by decide) (by rw [hx13F, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx6_2, hre2⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 73) (by decide) hpce1) hpce1 hremBuf.toRead
      (i := 1) (by decide) (by rw [hre1 .x13 (by decide)]; exact hrAddr 1 (by decide)) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx5_3, hre3⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 74) (by decide) hpce2) hpce2 (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx6_4, hre4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 75) (by decide) hpce3) hpce3 hremBuf.toRead
      (i := 2) (by decide) (by rw [hre3 .x13 (by decide), hre2 .x13 (by decide), hre1 .x13 (by decide)]; exact hrAddr 2 (by decide)) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx5_5, hre5⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 76) (by decide) hpce4) hpce4 (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx6_6, hre6⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 77) (by decide) hpce5) hpce5 hremBuf.toRead
      (i := 3) (by decide) (by rw [hre5 .x13 (by decide), hre4 .x13 (by decide), hre3 .x13 (by decide),
        hre2 .x13 (by decide), hre1 .x13 (by decide)]; exact hrAddr 3 (by decide)) (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx5_7, hre7⟩ :=
    step_or_ex (regions := regions) (fetch_of_slice hslice (k := 78) (by decide) hpce6) hpce6 (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx6_8, hre8⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 79) (by decide) hpce7) hpce7 (by decide)
  obtain ⟨e9, re9, hpce9, hme9, hx10_9, hre9⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 80) (by decide) hpce8) hpce8 (by decide)
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 81) (by decide) hpce9) hpce9
      ((hre9 .x1 (by decide)).trans ((hre8 .x1 (by decide)).trans ((hre7 .x1 (by decide)).trans
        ((hre6 .x1 (by decide)).trans ((hre5 .x1 (by decide)).trans ((hre4 .x1 (by decide)).trans
          ((hre3 .x1 (by decide)).trans ((hre2 .x1 (by decide)).trans ((hre1 .x1 (by decide)).trans
            ((hsavF .x1 (by decide)).trans hra)))))))))) hret
  have re10 := ((((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo rf
  have hmf384 : sf.mem = s384.mem :=
    hmf.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))))))
  have horEq : e7.getReg .x5 =
      (((rdW s384 (remPtr + 0) ||| rdW s384 (remPtr + 8)) ||| rdW s384 (remPtr + 16)) ||| rdW s384 (remPtr + 24)) := by
    rw [hx5_7, hre6 .x5 (by decide), hx5_5, hre4 .x5 (by decide), hx5_3, hre2 .x5 (by decide), hx5_1,
        hx6_2, hx6_4, hx6_6]
    unfold rdW MachineState.getMem; rw [hme5, hme4, hme3, hme2, hme1]
  have hrem4_0 : rdW s384 (remPtr + 32) = 0#64 := by
    have hp256 : p < 2 ^ 256 := by simpa only [show 64 * 4 = 256 by decide] using getU_lt s pPtr 4
    have h5 : getU s384 remPtr 5 = getU s384 remPtr 4 + (rdW s384 (remPtr + 32)).toNat * 2 ^ 256 := by
      simpa only [show 8 * 4 = 32 by decide, show 64 * 4 = 256 by decide] using getU_succ s384 remPtr 4
    have : (rdW s384 (remPtr + 32)).toNat = 0 := by
      by_contra hnz
      have hge1 : 1 ≤ (rdW s384 (remPtr + 32)).toNat := Nat.one_le_iff_ne_zero.mpr hnz
      have hm := Nat.mul_le_mul_right (2 ^ 256) hge1
      rw [Nat.one_mul] at hm
      exact absurd (lt_of_le_of_lt (le_trans hm (Nat.le_add_left _ _)) (by rw [← h5]; exact lt_trans hremLtF hp256)) (lt_irrefl _)
    exact BitVec.eq_of_toNat_eq (by rw [this]; rfl)
  have hor_zero_iff : e7.getReg .x5 = 0#64 ↔ getU s384 remPtr 5 = 0 := by
    rw [horEq]
    have hbv0 : ∀ a b : BitVec 64, a ||| b = 0#64 ↔ a = 0#64 ∧ b = 0#64 := fun a b => by
      constructor
      · intro h; constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _
        · have := congrArg (fun x : BitVec 64 => x.getLsbD i) h
          rw [BitVec.getLsbD_or, BitVec.getLsbD_zero] at this
          cases h1 : a.getLsbD i <;> simp only [h1, Bool.true_or, Bool.false_or] at this ⊢
          · exact BitVec.getLsbD_zero.symm
          · cases this
        · have := congrArg (fun x : BitVec 64 => x.getLsbD i) h
          rw [BitVec.getLsbD_or, BitVec.getLsbD_zero] at this
          cases h2 : b.getLsbD i <;> simp only [h2, Bool.or_true, Bool.or_false] at this ⊢
          · exact BitVec.getLsbD_zero.symm
          · cases this
      · rintro ⟨rfl, rfl⟩; decide
    rw [hbv0, hbv0, hbv0]
    have hget5 : getU s384 remPtr 5 =
        (rdW s384 (remPtr + 0)).toNat + (rdW s384 (remPtr + 8)).toNat * 2 ^ 64 +
        (rdW s384 (remPtr + 16)).toNat * 2 ^ 128 + (rdW s384 (remPtr + 24)).toNat * 2 ^ 192 +
        (rdW s384 (remPtr + 32)).toNat * 2 ^ 256 := by
      rw [getU_succ, getU_succ, getU_succ, getU_succ, getU_succ, getU_zero, Nat.zero_add]
      simp only [Nat.mul_zero, pow_zero, Nat.mul_one, show 8 * 1 = 8 by decide, show 8 * 2 = 16 by decide,
        show 8 * 3 = 24 by decide, show 8 * 4 = 32 by decide, show 64 * 1 = 64 by decide,
        show 64 * 2 = 128 by decide, show 64 * 3 = 192 by decide, show 64 * 4 = 256 by decide]
    rw [hget5, hrem4_0, show (0#64).toNat = 0 from rfl, Nat.zero_mul]
    constructor
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩; rw [h0, h1, h2, h3]; rfl
    · intro h
      have hsum5 : ∀ a b c d e : Nat, a + b + c + d + e = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
        intro a b c d e hab; omega
      obtain ⟨hz0, hm1, hm2, hm3⟩ := hsum5 _ _ _ _ _ h
      have hz1 : (rdW s384 (remPtr + 8)).toNat = 0 :=
        (Nat.mul_eq_zero.mp hm1).resolve_right (Ne.symm (Nat.ne_of_lt (Nat.two_pow_pos 64)))
      have hz2 : (rdW s384 (remPtr + 16)).toNat = 0 :=
        (Nat.mul_eq_zero.mp hm2).resolve_right (Ne.symm (Nat.ne_of_lt (Nat.two_pow_pos 128)))
      have hz3 : (rdW s384 (remPtr + 24)).toNat = 0 :=
        (Nat.mul_eq_zero.mp hm3).resolve_right (Ne.symm (Nat.ne_of_lt (Nat.two_pow_pos 192)))
      refine ⟨⟨⟨BitVec.eq_of_toNat_eq hz0, BitVec.eq_of_toNat_eq hz1⟩,
               BitVec.eq_of_toNat_eq hz2⟩, BitVec.eq_of_toNat_eq hz3⟩
  have hguRemF : getU sf remPtr 5 = getU s384 remPtr 5 :=
    getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf384]
  have hguQF : getU sf qPtr 6 = getU s384 qPtr 6 :=
    getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf384]
  refine ⟨sf, (((GuardedRunsLe.of_exact r0).thenDo r384).thenDo (GuardedRunsLe.of_exact re10)).mono
      (by decide) (by decide),
    hpcf, fun addr ha hq hr => by unfold rdW MachineState.getMem; rw [hmf384]; exact hothF addr ha hq hr,
    fun r hr => by
      have hne := isBabaiSaved_ne_divTemps hr
      exact (hrf r).trans ((hre9 r hne.2.2.2.1).trans ((hre8 r hne.2.1).trans ((hre7 r hne.1).trans
        ((hre6 r hne.2.1).trans ((hre5 r hne.1).trans ((hre4 r hne.2.1).trans ((hre3 r hne.1).trans
          ((hre2 r hne.2.1).trans ((hre1 r hne.1).trans (hsavF r hr)))))))))),
    by rw [hguQF, hguRemF]; exact heqF, by rw [hguRemF]; exact hremLtF, ?_⟩
  rw [hguRemF, hrf .x10, hx10_9, hre8 .x5 (by decide), hx6_8, sext12_ofNat (by decide)]
  by_cases hz : getU s384 remPtr 5 = 0
  · have h0 := hor_zero_iff.mpr hz
    simp only [hz, h0, ↓reduceIte]; decide
  · have hne : e7.getReg .x5 ≠ 0#64 := fun h => hz (hor_zero_iff.mp h)
    have hult : BitVec.ult (e7.getReg .x5) 1#64 = false := by
      rw [Bool.eq_false_iff]; intro hlt
      rw [BitVec.ult_iff_toNat_lt, show (1#64).toNat = 1 from rfl] at hlt
      exact hne (BitVec.eq_of_toNat_eq (by rw [show (0#64).toNat = 0 from rfl]; omega))
    simp only [hz, hult, Bool.false_eq_true, ↓reduceIte]

end Submission.Tower
