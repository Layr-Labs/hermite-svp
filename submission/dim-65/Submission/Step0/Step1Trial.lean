import Submission.Step0.Step1TrialTail

/-!
# Locked Top-Level Step 1 Trial Specification (`Step1Trial`)
Proves `step1Trial_spec` for `step1TrialCode` (`59` instrs, `#158`–`#160` ABI):
`x10 = 2#64` (early HSVP solution `b_0 / p`), `x10 = 1#64` (`r_min = 1/8` abort),
or `x10 = 0#64` (Region B Klein + Babai tables ready). Zero `sorry`, `native_decide`, bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Klein

/-- **Master Locked `Step1Trial(a0=k, a1=m, a2=outPtr, a3=sb)` Specification (`step1Trial_spec`):**
Exact 3-way outcome (`x10 ∈ {0#64, 1#64, 2#64}`) matching the `#158`–`#160` ABI! -/
theorem step1Trial_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k m outPtr sp p maxSwaps ret : Nat} {T : Step1TrialBases} {s0 : State}
    {B_init : Fin k → Fin k → Int} {psi_init : Nat → Nat}
    {M_sq S1 G_sqrt : ℚ}
    (hslice : SliceAt image myBase (step1TrialCode myBase T))
    (hT : T.SlicesOk image) (hmy : myBase + 59 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hout : BufOk regions image outPtr k true)
    (hdisj_out : outPtr + 8 * k ≤ sb ∨ sb + REGION_AB_BYTES ≤ outPtr)
    (hm1 : 1 ≤ m)
    (hsp_val : rdW s0 (sb + OFF_S_P_SHIFT) = BitVec.ofNat 64 sp)
    (hsp_le : sp ≤ 139)
    (P : LLLMathParams m 0 m (2 * sp) 1 p B_init M_sq S1 G_sqrt 1 (fun _ => 1))
    (hM_le : M_sq ≤ (2 : ℚ) ^ 500)
    (hB0_eq : stateToMat sb m B_init s0 = B_init)
    (hchol0 : FPCholeskyInvGen B_init (fun a b => getS s0 (muTriAddr sb a b) 7)
      (fun a => getS s0 (dEntryAddr sb a) 14) 0 384 (2 * sp) (136 / 100) (fun _ => 1))
    (hgs0 : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ M_sq)
    (hrow0 : ∀ r (hr : r < m) (hrk : r < k), rowSqS B_init r hrk (2 * sp) ≤ S1 ^ 2)
    (hB190_0 : ∀ r (hr : r < m) (hrk : r < k), ∀ c : Fin k, |(B_init ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 190)
    (hp_pos : 0 < p) (hp_lt : p < 2 ^ 144)
    (hp_mem : getU s0 (sb + OFF_P_LIMBS) 4 = p)
    (hpsi0 : PsiInv B_init B_init (fun r => getU s0 (psiEntryAddr sb r) 4) psi_init p m)
    (hpot0 : lllPot (lllPhi (gramMat B_init)).toNat ≤ maxSwaps)
    (hT_lt : getU s0 (sb + OFF_T_SQ) 2 < 2 ^ 120)
    (hdet_lt : getU s0 sb 2 < 2 ^ 105)
    (hsTop_pos : 0 < getU s0 (sb + OFF_S_TOP_SQ) 2)
    (hsTop_lt : getU s0 (sb + OFF_S_TOP_SQ) 2 < 2 ^ 124)
    (hN_post : ∀ s_post : State,
      LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m s_post →
      ((p * p * (getU s0 sb 2 + 1)) * 2 ^ 384) / 2 ^ (2 * sp + 38) < getU s_post (dEntryAddr sb 0) 14 →
      ∀ j < m,
        let N := ((getU s_post (dEntryAddr sb j) 14 * PI_136) / 2 ^ 384) / getU s0 (sb + OFF_S_TOP_SQ) 2
        2 ^ 76 ≤ N ∧ N < 2 ^ 104)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 k)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 m)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 outPtr)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 sb) :
    let detSq := getU s0 sb 2
    let thresh := ((p * p * (detSq + 1)) * 2 ^ 384) / 2 ^ (2 * sp + 38)
    let Tsq := getU s0 (sb + OFF_T_SQ) 2
    let sTop := getU s0 (sb + OFF_S_TOP_SQ) 2
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (cyStep1Trial k m maxSwaps) (cyStep1Trial k m maxSwaps) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (Step1TrialMod sb k m outPtr) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      ( -- Outcome 2: early HSVP solution `b_0 / p` written to `outPtr`
        (sf.getReg .x10 = 2#64 ∧
          LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sf ∧
          getU sf (psiEntryAddr sb 0) 4 = 0 ∧
          let v : Nat → Int := fun c => getS sf (bEntryAddr sb k 0 c) 4 / (p : Int)
          (∑ c ∈ Finset.range k, (v c * v c).toNat) ≤ Tsq ∧
          (∀ c < k, (rdW sf (outPtr + 8 * c)).toInt = v c)) ∨
        -- Outcome 1: `r_min = 1/8` abort (either LLL `D[0] < 2^384` early exit or `D[0] ≤ thresh`)
        (sf.getReg .x10 = 1#64 ∧
          (LLLEarlyInv sb m (2 * sp) p B_init psi_init M_sq sf ∨
           (LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sf ∧
            getU sf (dEntryAddr sb 0) 14 ≤ thresh))) ∨
        -- Outcome 0: full Region B export ready for `KleinND` & `BabaiInit`
        (sf.getReg .x10 = 0#64 ∧
          LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sf ∧
          thresh < getU sf (dEntryAddr sb 0) 14 ∧
          let Dfn : Nat → Nat := fun j => getU sf (dEntryAddr sb j) 14
          let dsh := dBabaiShift sTop Dfn m
          let M_Klein : Nat → Nat → Int := fun i j => (-(getS sf (muTriAddr sb i j) 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258
          let params : Nat → KleinCoordParam := fun j => step1KleinParam (Dfn j) sTop
          (∀ outZPtr, BufOk regions image outZPtr m true →
            (outZPtr + 8 * m ≤ sb + KLEIN_OFF_M ∨ sb + KLEIN_OFF_QCNT + 32 ≤ outZPtr) →
            KleinNDMemValid regions image sf sb outZPtr m M_Klein params) ∧
          (∀ j r, j < m → r < m →
            if r < j then
              (rdW sf (muBabaiAddr sb m j r)).toInt = (getS sf (muTriAddr sb j r) 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321
            else rdW sf (muBabaiAddr sb m j r) = 0#64) ∧
          rdW sf (sb + OFF_D_BABAI_SHIFT) = BitVec.ofNat 64 dsh ∧
          (∀ j < m, rdW sf (dBabaiAddr sb j) = BitVec.ofNat 64 (Dfn j / 2 ^ dsh) ∧ Dfn j / 2 ^ dsh < 2 ^ 41) ∧
          (2 * sTop * 2 ^ 352) / 2 ^ dsh < 2 ^ 41) ) := by
  intro detSq thresh Tsq sTop
  have hsb_lt := mem.hsb_lt
  have hk1 := P.hk1; have hk65 := P.hk65; have hm_k := P.hm_k
  have hm65 : m ≤ 65 := by omega
  have hstk : BufOk regions image (sb + OFF_S0_STK) 23 true :=
    mem.sub_bufOk (by unfold OFF_S0_STK; omega) (by unfold OFF_S0_STK REGION_AB_BYTES; omega)
  have hsp_buf : BufOk regions image (sb + OFF_S_P_SHIFT) 1 false :=
    (mem.sub_bufOk (byteOff := OFF_S_P_SHIFT) (words := 1) (by unfold OFF_S_P_SHIFT; omega)
      (by unfold OFF_S_P_SHIFT REGION_AB_BYTES; omega)).toRead
  have hfl : ∀ t < 59, t < (step1TrialCode myBase T).length := fun t ht => by rw [step1TrialCode_length]; exact ht
  have ha_stk : ∀ off : Nat, off < 2048 →
      BitVec.ofNat 64 (sb + OFF_S0_STK) + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (sb + OFF_S0_STK + off) := fun off ho => by
    rw [sext12_ofNat ho, bv64_add]
  -- Prologue [0..17]
  obtain ⟨p0, rp0, hpc0, hmp0, hx5_0, hrp0⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (hfl 0 (by decide)) hpc) hpc (by decide)
  obtain ⟨p1, rp1, hpc1, hmp1, hx5_1, hrp1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (hfl 1 (by decide)) hpc0) hpc0 (by decide)
  have h5_p1 : p1.getReg .x5 = BitVec.ofNat 64 (sb + OFF_S0_STK) := by
    rw [hx5_1, hrp0 .x13 (by decide), hx13, hx5_0, lui_val_0C0_s1t, bv64_add]
  obtain ⟨s1, r1, hps1, hws1, hfs1, hrs1⟩ := step_sd_buf_ex (regions := regions) (i := 16) (fetch_of_slice hslice (k := 2) (hfl 2 (by decide)) hpc1) hpc1 hstk (by decide) (by rw [h5_p1]; exact ha_stk 128 (by decide))
  obtain ⟨s2, r2, hps2, hws2, hfs2, hrs2⟩ := step_sd_buf_ex (regions := regions) (i := 17) (fetch_of_slice hslice (k := 3) (hfl 3 (by decide)) hps1) hps1 hstk (by decide) (by rw [hrs1 .x5, h5_p1]; exact ha_stk 136 (by decide))
  obtain ⟨s3, r3, hps3, hws3, hfs3, hrs3⟩ := step_sd_buf_ex (regions := regions) (i := 18) (fetch_of_slice hslice (k := 4) (hfl 4 (by decide)) hps2) hps2 hstk (by decide) (by rw [hrs2 .x5, hrs1 .x5, h5_p1]; exact ha_stk 144 (by decide))
  obtain ⟨s4, r4, hps4, hws4, hfs4, hrs4⟩ := step_sd_buf_ex (regions := regions) (i := 19) (fetch_of_slice hslice (k := 5) (hfl 5 (by decide)) hps3) hps3 hstk (by decide) (by rw [hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact ha_stk 152 (by decide))
  obtain ⟨s5, r5, hps5, hws5, hfs5, hrs5⟩ := step_sd_buf_ex (regions := regions) (i := 20) (fetch_of_slice hslice (k := 6) (hfl 6 (by decide)) hps4) hps4 hstk (by decide) (by rw [hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact ha_stk 160 (by decide))
  obtain ⟨s6, r6, hps6, hws6, hfs6, hrs6⟩ := step_sd_buf_ex (regions := regions) (i := 21) (fetch_of_slice hslice (k := 7) (hfl 7 (by decide)) hps5) hps5 hstk (by decide) (by rw [hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact ha_stk 168 (by decide))
  obtain ⟨s7, r7, hps7, hws7, hfs7, hrs7⟩ := step_sd_buf_ex (regions := regions) (i := 22) (fetch_of_slice hslice (k := 8) (hfl 8 (by decide)) hps6) hps6 hstk (by decide) (by rw [hrs6 .x5, hrs5 .x5, hrs4 .x5, hrs3 .x5, hrs2 .x5, hrs1 .x5, h5_p1]; exact ha_stk 176 (by decide))
  have hr_s7 : ∀ r, s7.getReg r = p1.getReg r := fun r => (hrs7 r).trans ((hrs6 r).trans ((hrs5 r).trans ((hrs4 r).trans ((hrs3 r).trans ((hrs2 r).trans (hrs1 r))))))
  have hr_p1 : ∀ r, r ≠ .x5 → p1.getReg r = s0.getReg r := fun r hr => (hrp1 r hr).trans (hrp0 r hr)
  obtain ⟨q1, rq1, hpq1, hmq1, hx18_1, hrq1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 9) (hfl 9 (by decide)) hps7) hps7 (by decide)
  obtain ⟨q2, rq2, hpq2, hmq2, hx19_2, hrq2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 10) (hfl 10 (by decide)) hpq1) hpq1 (by decide)
  obtain ⟨q3, rq3, hpq3, hmq3, hx20_3, hrq3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 11) (hfl 11 (by decide)) hpq2) hpq2 (by decide)
  obtain ⟨q4, rq4, hpq4, hmq4, hx21_4, hrq4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 12) (hfl 12 (by decide)) hpq3) hpq3 (by decide)
  obtain ⟨q5, rq5, hpq5, hmq5, hx22_5, hrq5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 13) (hfl 13 (by decide)) hpq4) hpq4 (by decide)
  obtain ⟨q6, rq6, hpq6, hmq6, hx5_6, hrq6⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hpq5) hpq5 (by decide)
  obtain ⟨q7, rq7, hpq7, hmq7, hx5_7, hrq7⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpq6) hpq6 (by decide)
  have h19_q5 : q5.getReg .x19 = BitVec.ofNat 64 sb :=
    (hrq5 .x19 (by decide)).trans ((hrq4 .x19 (by decide)).trans ((hrq3 .x19 (by decide)).trans
      (hx19_2.trans ((hrq1 .x13 (by decide)).trans ((hr_s7 .x13).trans ((hr_p1 .x13 (by decide)).trans hx13))))))
  have h5_q7 : q7.getReg .x5 = BitVec.ofNat 64 (sb + 0x465000) := by
    rw [hx5_7, hrq6 .x19 (by decide), h19_q5, hx5_6, lui_val_465_s1t, bv64_add]
  obtain ⟨q8, rq8, hpq8, hmq8, hx23_8, hrq8⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpq7) hpq7 hsp_buf (by decide)
    (by rw [h5_q7, Nat.mul_zero, Nat.add_zero]; exact s1t_sp_shift_addr sb) (by decide)
  obtain ⟨q9, rq9, hpq9, hmq9, hx23_9, hrq9⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpq8) hpq8 (by decide)
  -- Setup LLL args [18..24]
  obtain ⟨a1, ra1, hpa1, hma1, hx10_a1, hra1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpq9) hpq9 (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx11_a2, hra2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx12_a3, hra3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpa2) hpa2 (by decide)
  obtain ⟨a4, ra4, hpa4, hma4, hx13_a4, hra4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpa3) hpa3 (by decide)
  obtain ⟨a5, ra5, hpa5, hma5, hx14_a5, hra5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpa4) hpa4 (by decide)
  obtain ⟨a6, ra6, hpa6, hma6, hx15_a6, hra6⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 23) (hfl 23 (by decide)) hpa5) hpa5 (by decide)
  obtain ⟨a7, ra7, hpa7, hma7, hx1_a7, hra7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpa6) hpa6
    (pcAt_jl_small (by omega) (by have := hT.hbLLL; omega)) (by decide)
  have hma7_s7 : a7.mem = s7.mem :=
    hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans (hma1.trans
      (hmq9.trans (hmq8.trans (hmq7.trans (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1))))))))))))))
  have hmem_a7 : MemExcept s0 a7 (fun a => InRange a (sb + OFF_S0_STK + 128) (sb + OFF_S0_STK + 184)) := fun a ha hn => by
    have h1 : rdW a7 a = rdW s7 a := by unfold rdW MachineState.getMem; rw [hma7_s7]
    have h2 : rdW p1 a = rdW s0 a := by unfold rdW MachineState.getMem; rw [hmp1, hmp0]
    rw [h1, hfs7 a ha (by unfold InRange at hn; omega), hfs6 a ha (by unfold InRange at hn; omega),
        hfs5 a ha (by unfold InRange at hn; omega), hfs4 a ha (by unfold InRange at hn; omega),
        hfs3 a ha (by unfold InRange at hn; omega), hfs2 a ha (by unfold InRange at hn; omega),
        hfs1 a ha (by unfold InRange at hn; omega), h2]
  have hq7_sp : rdW q7 (sb + OFF_S_P_SHIFT + 8 * 0) = BitVec.ofNat 64 sp := by
    have h1 : rdW q7 (sb + OFF_S_P_SHIFT) = rdW a7 (sb + OFF_S_P_SHIFT) := by
      unfold rdW MachineState.getMem; rw [hma7_s7, hmq7, hmq6, hmq5, hmq4, hmq3, hmq2, hmq1]
    rw [Nat.mul_zero, Nat.add_zero, h1, hmem_a7.rdW_eq (by have := hsp_buf.lt_pow64; omega)
      (by unfold InRange OFF_S_P_SHIFT OFF_S0_STK; omega), hsp_val]
  have h23_q9 : q9.getReg .x23 = BitVec.ofNat 64 (2 * sp) := by
    rw [hx23_9, hx23_8, hq7_sp, bv64_add]; congr 1; omega
  have ha7_keep : ∀ r, IsCalleeSaved r → r ≠ .x1 → a7.getReg r = q9.getReg r := fun r hr h1 =>
    (hra7 r h1).trans ((hra6 r (s1t_cs_ne hr).2.2.2.2.2.2.2.2).trans ((hra5 r (s1t_cs_ne hr).2.2.2.2.2.2.2.1).trans
      ((hra4 r (s1t_cs_ne hr).2.2.2.2.2.2.1).trans ((hra3 r (s1t_cs_ne hr).2.2.2.2.2.1).trans
        ((hra2 r (s1t_cs_ne hr).2.2.2.2.1).trans (hra1 r (s1t_cs_ne hr).2.2.2.1))))))
  have h18_q9 : q9.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) :=
    (hrq9 .x18 (by decide)).trans ((hrq8 .x18 (by decide)).trans ((hrq7 .x18 (by decide)).trans ((hrq6 .x18 (by decide)).trans
      ((hrq5 .x18 (by decide)).trans ((hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans
        (hx18_1.trans ((hr_s7 .x5).trans h5_p1)))))))))
  have h19_q9 : q9.getReg .x19 = BitVec.ofNat 64 sb :=
    (hrq9 .x19 (by decide)).trans ((hrq8 .x19 (by decide)).trans ((hrq7 .x19 (by decide)).trans ((hrq6 .x19 (by decide)).trans h19_q5)))
  have h20_q9 : q9.getReg .x20 = BitVec.ofNat 64 k :=
    (hrq9 .x20 (by decide)).trans ((hrq8 .x20 (by decide)).trans ((hrq7 .x20 (by decide)).trans ((hrq6 .x20 (by decide)).trans
      ((hrq5 .x20 (by decide)).trans ((hrq4 .x20 (by decide)).trans (hx20_3.trans ((hrq2 .x10 (by decide)).trans
        ((hrq1 .x10 (by decide)).trans ((hr_s7 .x10).trans ((hr_p1 .x10 (by decide)).trans hx10))))))))))
  have h21_q9 : q9.getReg .x21 = BitVec.ofNat 64 m :=
    (hrq9 .x21 (by decide)).trans ((hrq8 .x21 (by decide)).trans ((hrq7 .x21 (by decide)).trans ((hrq6 .x21 (by decide)).trans
      ((hrq5 .x21 (by decide)).trans (hx21_4.trans ((hrq3 .x11 (by decide)).trans ((hrq2 .x11 (by decide)).trans
        ((hrq1 .x11 (by decide)).trans ((hr_s7 .x11).trans ((hr_p1 .x11 (by decide)).trans hx11))))))))))
  have h22_q9 : q9.getReg .x22 = BitVec.ofNat 64 outPtr :=
    (hrq9 .x22 (by decide)).trans ((hrq8 .x22 (by decide)).trans ((hrq7 .x22 (by decide)).trans ((hrq6 .x22 (by decide)).trans
      (hx22_5.trans ((hrq4 .x12 (by decide)).trans ((hrq3 .x12 (by decide)).trans ((hrq2 .x12 (by decide)).trans
        ((hrq1 .x12 (by decide)).trans ((hr_s7 .x12).trans ((hr_p1 .x12 (by decide)).trans hx12))))))))))
  have hcs_oth_a7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
      a7.getReg r = s0.getReg r := fun r hr h1 h18 h19 h20 h21 h22 h23 =>
    (ha7_keep r hr h1).trans ((hrq9 r h23).trans ((hrq8 r h23).trans ((hrq7 r (s1t_cs_ne hr).1).trans
      ((hrq6 r (s1t_cs_ne hr).1).trans ((hrq5 r h22).trans ((hrq4 r h21).trans ((hrq3 r h20).trans
        ((hrq2 r h19).trans ((hrq1 r h18).trans ((hr_s7 r).trans (hr_p1 r (s1t_cs_ne hr).1)))))))))))
  let savedW : Nat → BitVec 64 := fun i => match i with
    | 0 => pcAt ret | 1 => s0.getReg .x18 | 2 => s0.getReg .x19 | 3 => s0.getReg .x20
    | 4 => s0.getReg .x21 | 5 => s0.getReg .x22 | _ => s0.getReg .x23
  have hsave_a7 : ∀ i < 7, rdW a7 (sb + OFF_S0_STK + 8 * (16 + i)) = savedW i := fun i hi => by
    have hlt := hstk.lt_pow64
    have : rdW a7 (sb + OFF_S0_STK + 8 * (16 + i)) = rdW s7 (sb + OFF_S0_STK + 8 * (16 + i)) := by
      unfold rdW MachineState.getMem; rw [hma7_s7]
    rw [this]; interval_cases i
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega), hfs4 _ (by omega) (by omega),
          hfs3 _ (by omega) (by omega), hfs2 _ (by omega) (by omega), hws1, hr_p1 .x1 (by decide), hra]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega), hfs4 _ (by omega) (by omega),
          hfs3 _ (by omega) (by omega), hws2, hrs1 .x18, hr_p1 .x18 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega), hfs4 _ (by omega) (by omega),
          hws3, hrs2 .x19, hrs1 .x19, hr_p1 .x19 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega), hfs5 _ (by omega) (by omega),
          hws4, hrs3 .x20, hrs2 .x20, hrs1 .x20, hr_p1 .x20 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), hfs6 _ (by omega) (by omega),
          hws5, hrs4 .x21, hrs3 .x21, hrs2 .x21, hrs1 .x21, hr_p1 .x21 (by decide)]; rfl
    · rw [hfs7 _ (by omega) (by omega), hws6, hrs5 .x22, hrs4 .x22, hrs3 .x22, hrs2 .x22, hrs1 .x22, hr_p1 .x22 (by decide)]; rfl
    · rw [hws7, hrs6 .x23, hrs5 .x23, hrs4 .x23, hrs3 .x23, hrs2 .x23, hrs1 .x23, hr_p1 .x23 (by decide)]; rfl
  -- Call 1: fpLLLRange(sb, k, 0, m, 2*sp, 1)
  have hB_a7 : stateToMat sb m B_init a7 = B_init := by
    rw [← hB0_eq]; funext r c; dsimp only [stateToMat]; split_ifs with hr
    · have hrk : r.val * k + c.val < 65 * 65 := by
        have := Nat.mul_le_mul (show r.val + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
      exact getS_congr fun w hw => hmem_a7.rdW_eq
        (by have := (mem.bEntry_ok (j := r.val) (i := c.val) hk65 (by omega) c.isLt).lt_pow64; clear * - this hw; omega)
        (by unfold InRange bEntryAddr OFF_PB0 OFF_S0_STK; clear * - hrk hw; omega)
    · rfl
  have hchol_a7 : FPCholeskyInvGen B_init (fun a b => getS a7 (muTriAddr sb a b) 7)
      (fun a => getS a7 (dEntryAddr sb a) 14) 0 384 (2 * sp) (136 / 100) (fun _ => 1) :=
    ⟨hchol0.hi, hchol0.hdet, hchol0.halpha_ge, hchol0.halpha_le, hchol0.hG_ge1, hchol0.hG_mono, hchol0.hG_big,
      hchol0.hlow0, hchol0.hmu, hchol0.hlov, fun _ h => by omega, fun _ _ h _ => by omega⟩
  have hpsi_a7 : 1 ≠ 0 → 0 < p ∧ p < 2 ^ 144 ∧ getU a7 (sb + OFF_P_LIMBS) 4 = p ∧
      PsiInv B_init B_init (fun r => getU a7 (psiEntryAddr sb r) 4) psi_init p m := fun _ => by
    refine ⟨hp_pos, hp_lt, (getU_congr fun w hw => hmem_a7.rdW_eq
      (by have := (mem.sub_bufOk (byteOff := OFF_P_LIMBS) (words := 4) (by unfold OFF_P_LIMBS; omega)
        (by unfold OFF_P_LIMBS REGION_AB_BYTES; omega)).lt_pow64; omega)
      (by unfold InRange OFF_P_LIMBS OFF_S0_STK; omega)).trans hp_mem, ?_⟩
    obtain ⟨_, _, U, hUB, hUpsi⟩ := hpsi0
    refine ⟨hp_pos, hm_k, U, hUB, fun r hr => ?_⟩
    have hpe : getU a7 (psiEntryAddr sb r) 4 = getU s0 (psiEntryAddr sb r) 4 :=
      getU_congr fun w hw => hmem_a7.rdW_eq (by have := (mem.psiEntry_ok (j := r) (by omega)).lt_pow64; omega)
        (by unfold InRange psiEntryAddr OFF_PSI_ARR OFF_S0_STK; omega)
    dsimp only; rw [hpe]; exact hUpsi r hr
  obtain ⟨sL, rL, hpL, hmemL, hcsL, hresL⟩ := fpLLLRange_math_spec (ret := myBase + 25) hT.hLLL hT.hL hT.hbLLL mem P
    hB_a7 hchol_a7 hgs0 hrow0 hB190_0 hpsi_a7 hpot0 (ret_lt_pow64_of_small (by omega)) hpa7
    hx1_a7
    (by rw [hra7 .x10 (by decide), hra6 .x10 (by decide), hra5 .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_a1, h19_q9])
    (by rw [hra7 .x11 (by decide), hra6 .x11 (by decide), hra5 .x11 (by decide), hra4 .x11 (by decide), hra3 .x11 (by decide), hx11_a2, hra1 .x20 (by decide), h20_q9])
    (by rw [hra7 .x12 (by decide), hra6 .x12 (by decide), hra5 .x12 (by decide), hra4 .x12 (by decide), hx12_a3]; decide)
    (by rw [hra7 .x13 (by decide), hra6 .x13 (by decide), hra5 .x13 (by decide), hx13_a4, hra3 .x21 (by decide), hra2 .x21 (by decide), hra1 .x21 (by decide), h21_q9])
    (by rw [hra7 .x14 (by decide), hra6 .x14 (by decide), hx14_a5, hra4 .x23 (by decide), hra3 .x23 (by decide), hra2 .x23 (by decide), hra1 .x23 (by decide), h23_q9])
    (by rw [hra7 .x15 (by decide), hx15_a6]; decide)
  have hsave_sL : ∀ i < 7, rdW sL (sb + OFF_S0_STK + 8 * (16 + i)) = savedW i := fun i hi => by
    rw [hmemL.rdW_eq (by have := hstk.lt_pow64; clear * - this hi; omega)
      (fun h => by have := s1t_lllRangeMod_subset hm_k hk65 h; unfold OFF_FP_TB OFF_S0_STK OFF_PSI_ARR OFF_T_SQ at *; clear * - this hi; omega)]
    exact hsave_a7 i hi
  have hmem_sL_s0 : MemExcept s0 sL (fun a => InRange a (sb + OFF_S0_STK + 128) (sb + OFF_S0_STK + 184) ∨ LLLRangeMod sb k 0 m 1 a) := fun a ha hn => by
    rw [hmemL.rdW_eq ha (fun h => hn (Or.inr h)), hmem_a7.rdW_eq ha (fun h => hn (Or.inl h))]
  have hpro_runs : GuardedRuns regions image s0 a7 25 25 :=
    ((((((((((((((((((((((((rp0.thenDo rp1).thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo rq1).thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7).thenDo rq8).thenDo rq9).thenDo ra1).thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7)
  have hrun_sL : GuardedRunsLe regions image s0 sL
      (25 + ((2 * maxSwaps + m) * LLL_ITER_CYC + 100)) (25 + ((2 * maxSwaps + m) * LLL_ITER_CYC + 100)) := by
    simpa only [Nat.sub_zero] using (GuardedRunsLe.of_exact hpro_runs).thenDo rL
  have h18_sL : sL.getReg .x18 = BitVec.ofNat 64 (sb + OFF_S0_STK) := (hcsL .x18 (by decide)).trans ((ha7_keep .x18 (by decide) (by decide)).trans h18_q9)
  have h19_sL : sL.getReg .x19 = BitVec.ofNat 64 sb := (hcsL .x19 (by decide)).trans ((ha7_keep .x19 (by decide) (by decide)).trans h19_q9)
  have h20_sL : sL.getReg .x20 = BitVec.ofNat 64 k := (hcsL .x20 (by decide)).trans ((ha7_keep .x20 (by decide) (by decide)).trans h20_q9)
  have h21_sL : sL.getReg .x21 = BitVec.ofNat 64 m := (hcsL .x21 (by decide)).trans ((ha7_keep .x21 (by decide) (by decide)).trans h21_q9)
  have h22_sL : sL.getReg .x22 = BitVec.ofNat 64 outPtr := (hcsL .x22 (by decide)).trans ((ha7_keep .x22 (by decide) (by decide)).trans h22_q9)
  have h23_sL : sL.getReg .x23 = BitVec.ofNat 64 (2 * sp) := (hcsL .x23 (by decide)).trans ((ha7_keep .x23 (by decide) (by decide)).trans h23_q9)
  have hcs_oth_sL : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
      sL.getReg r = s0.getReg r := fun r hr h1 h18 h19 h20 h21 h22 h23 =>
    (hcsL r hr).trans (hcs_oth_a7 r hr h1 h18 h19 h20 h21 h22 h23)
  -- Branch 25: BNE x10, x0, +26 -> epilogue (51) if LLL early exit
  rcases hresL with ⟨hx10_L, hInvL⟩ | ⟨hx10_L, _, hEarlyL⟩
  swap
  · -- Early exit: x10 = 1#64 -> branch taken directly to epilogue (51)!
    obtain ⟨b1, rb1, hpb1, hmb1, hrb1⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpL) hpL
      (by rw [hx10_L, getReg_x0]; decide)
      (by rw [show (BitVec.ofNat 13 104) = BitVec.ofNat 13 (4 * 26) by decide]; exact s1t_pcAt_br myBase hmy (by decide) (by decide))
    obtain ⟨sf, repi, hpcf, hmf, hx10_f, hcsf⟩ := step1Trial_epilogue hslice hmy mem hret hpb1
      ((hrb1 .x18).trans h18_sL) (fun i hi => by unfold rdW MachineState.getMem; rw [hmb1]; exact hsave_sL i hi)
      (fun r hr h1 h18 h19 h20 h21 h22 h23 => (hrb1 r).trans (hcs_oth_sL r hr h1 h18 h19 h20 h21 h22 h23)) hra
    have hmf_sL : sf.mem = sL.mem := hmf.trans hmb1
    have hEarly_sf : LLLEarlyInv sb m (2 * sp) p B_init psi_init M_sq sf := by
      have hB : stateToMat sb m B_init sf = stateToMat sb m B_init sL := by
        funext r c; dsimp only [stateToMat]; split_ifs
        · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_sL]
        · rfl
      have hpsi : (fun r => getU sf (psiEntryAddr sb r) 4) = fun r => getU sL (psiEntryAddr sb r) 4 := by
        funext r; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_sL]
      dsimp only [LLLEarlyInv] at hEarlyL ⊢; rw [hB, hpsi]; exact hEarlyL
    refine ⟨sf, ((hrun_sL.thenDo (GuardedRunsLe.of_exact rb1)).thenDo (GuardedRunsLe.of_exact repi)).mono
      (by clear * -; unfold cyStep1Trial; omega) (by clear * -; unfold cyStep1Trial; omega),
      hpcf,
      fun a ha hn => by
        have : rdW sf a = rdW sL a := by unfold rdW MachineState.getMem; rw [hmf_sL]
        rw [this]; exact hmem_sL_s0.rdW_eq ha (by
          unfold Step1TrialMod at hn; rintro (h | h)
          · exact hn (Or.inl (by unfold InRange at h ⊢; omega))
          · exact hn (Or.inr (Or.inl h))),
      hcsf, Or.inr (Or.inl ⟨hx10_f.trans ((hrb1 .x10).trans hx10_L), Or.inl hEarly_sf⟩)⟩
  -- Normal LLL completion (x10 = 0#64): branch 25 not taken -> check psi[0] == 0 [26..35]
  obtain ⟨b0, rb0, hpb0, hmb0, hrb0⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpL) hpL
    (by rw [hx10_L, getReg_x0])
  obtain ⟨c1, rc1, hpc1', hmc1, hx5_c1, hrc1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 26) (hfl 26 (by decide)) hpb0) hpb0 (by decide)
  obtain ⟨c2, rc2, hpc2', hmc2, hx5_c2, hrc2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpc1') hpc1' (by decide)
  have h5_c2 : c2.getReg .x5 = BitVec.ofNat 64 (sb + 0x464000) := by
    rw [hx5_c2, hrc1 .x19 (by decide), hrb0 .x19, h19_sL, hx5_c1, lui_val_464_s1t, bv64_add]
  have hpsi0_buf : BufOk regions image (sb + OFF_PSI_ARR) 4 false := by
    have h := (mem.psiEntry_ok (j := 0) (by decide)).toRead
    rwa [psiEntryAddr, Nat.mul_zero, Nat.add_zero] at h
  have ha_psi : ∀ i < 4, BitVec.ofNat 64 (sb + 0x464000) + signExtend12 (BitVec.ofNat 12 (32 + 8 * i)) =
      BitVec.ofNat 64 (sb + OFF_PSI_ARR + 8 * i) := fun i hi => by
    have hse : signExtend12 (BitVec.ofNat 12 (32 + 8 * i)) = BitVec.ofNat 64 (32 + 8 * i) := by interval_cases i <;> decide
    rw [hse, bv64_add]; exact congrArg (BitVec.ofNat 64) (by unfold OFF_PSI_ARR; clear * - hi; omega)
  obtain ⟨c3, rc3, hpc3', hmc3, hx6_c3, hrc3⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpc2') hpc2' hpsi0_buf (by decide) (by rw [h5_c2]; exact ha_psi 0 (by decide)) (by decide)
  obtain ⟨c4, rc4, hpc4', hmc4, hx7_c4, hrc4⟩ := step_ld_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpc3') hpc3' hpsi0_buf (by decide) (by rw [hrc3 .x5 (by decide), h5_c2]; exact ha_psi 1 (by decide)) (by decide)
  obtain ⟨c5, rc5, hpc5', hmc5, hx6_c5, hrc5⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpc4') hpc4' (by decide)
  obtain ⟨c6, rc6, hpc6', hmc6, hx7_c6, hrc6⟩ := step_ld_buf_ex (regions := regions) (i := 2) (fetch_of_slice hslice (k := 31) (hfl 31 (by decide)) hpc5') hpc5' hpsi0_buf (by decide) (by rw [hrc5 .x5 (by decide), hrc4 .x5 (by decide), hrc3 .x5 (by decide), h5_c2]; exact ha_psi 2 (by decide)) (by decide)
  obtain ⟨c7, rc7, hpc7', hmc7, hx6_c7, hrc7⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl 32 (by decide)) hpc6') hpc6' (by decide)
  obtain ⟨c8, rc8, hpc8', hmc8, hx7_c8, hrc8⟩ := step_ld_buf_ex (regions := regions) (i := 3) (fetch_of_slice hslice (k := 33) (hfl 33 (by decide)) hpc7') hpc7' hpsi0_buf (by decide) (by rw [hrc7 .x5 (by decide), hrc6 .x5 (by decide), hrc5 .x5 (by decide), hrc4 .x5 (by decide), hrc3 .x5 (by decide), h5_c2]; exact ha_psi 3 (by decide)) (by decide)
  obtain ⟨c9, rc9, hpc9', hmc9, hx6_c9, hrc9⟩ := step_or_ex (regions := regions) (fetch_of_slice hslice (k := 34) (hfl 34 (by decide)) hpc8') hpc8' (by decide)
  have hmc9_sL : c9.mem = sL.mem := hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hmb0))))))))
  have hcs_c9 : ∀ r, IsCalleeSaved r → c9.getReg r = sL.getReg r := fun r hr =>
    (hrc9 r (s1t_cs_ne hr).2.1).trans ((hrc8 r (s1t_cs_ne hr).2.2.1).trans ((hrc7 r (s1t_cs_ne hr).2.1).trans
      ((hrc6 r (s1t_cs_ne hr).2.2.1).trans ((hrc5 r (s1t_cs_ne hr).2.1).trans ((hrc4 r (s1t_cs_ne hr).2.2.1).trans
        ((hrc3 r (s1t_cs_ne hr).2.1).trans ((hrc2 r (s1t_cs_ne hr).1).trans ((hrc1 r (s1t_cs_ne hr).1).trans (hrb0 r)))))))))
  have hx6_or : c9.getReg .x6 =
      ((rdW sL (sb + OFF_PSI_ARR + 8 * 0) ||| rdW sL (sb + OFF_PSI_ARR + 8 * 1)) |||
        rdW sL (sb + OFF_PSI_ARR + 8 * 2)) ||| rdW sL (sb + OFF_PSI_ARR + 8 * 3) := by
    have hrw : ∀ s', s'.mem = sL.mem → ∀ a, rdW s' a = rdW sL a := fun _ hm a => by unfold rdW MachineState.getMem; rw [hm]
    rw [hx6_c9, hx7_c8, hrc8 .x6 (by decide), hx6_c7, hx7_c6, hrc6 .x6 (by decide), hx6_c5, hx7_c4, hrc4 .x6 (by decide), hx6_c3]
    rw [hrw c2 (hmc2.trans (hmc1.trans hmb0)), hrw c3 (hmc3.trans (hmc2.trans (hmc1.trans hmb0))),
        hrw c5 (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hmb0))))),
        hrw c7 (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hmb0)))))))]
  have hrun_c9 := hrun_sL.thenDo (GuardedRunsLe.of_exact
    (((((((((rb0.thenDo rc1).thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8).thenDo rc9))
  -- Helper for steps 3 & 4 starting from ANY state `sR` at pc = `myBase + 43` that matches `sL` outside `OFF_DIVTMP`!
  -- Now branch 35: BNE x6, x0, +8 -> rminGate (43) if psi[0] != 0
  by_cases hpsi_z : getU sL (psiEntryAddr sb 0) 4 = 0
  · -- psi[0] == 0 -> branch 35 NOT taken -> call step1DivCheck(sb, k, outPtr) [36..42]
    have hx6_z : c9.getReg .x6 = 0#64 := by
      rw [hx6_or]; exact (s1t_getU_four_eq_zero_iff_or sL (sb + OFF_PSI_ARR)).mp (by unfold psiEntryAddr at hpsi_z; simpa only [Nat.mul_zero, Nat.add_zero] using hpsi_z)
    obtain ⟨d0, rd0, hpd0, hmd0, hrd0⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 35) (hfl 35 (by decide)) hpc9') hpc9' (by rw [hx6_z, getReg_x0])
    obtain ⟨d1, rd1, hpd1, hmd1, hx10_d1, hrd1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 36) (hfl 36 (by decide)) hpd0) hpd0 (by decide)
    obtain ⟨d2, rd2, hpd2, hmd2, hx11_d2, hrd2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 37) (hfl 37 (by decide)) hpd1) hpd1 (by decide)
    obtain ⟨d3, rd3, hpd3, hmd3, hx12_d3, hrd3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 38) (hfl 38 (by decide)) hpd2) hpd2 (by decide)
    obtain ⟨d4, rd4, hpd4, hmd4, hx1_d4, hrd4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 39) (hfl 39 (by decide)) hpd3) hpd3
      (pcAt_jl_small (by clear * - hmy; omega) (by have := hT.hbDivCheck; clear * - this; omega)) (by decide)
    have hmd4_sL : d4.mem = sL.mem := hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans (hmd0.trans hmc9_sL))))
    have hp_d4 : getU d4 (sb + OFF_P_LIMBS) 4 = p :=
      (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd4_sL]).trans (hInvL.2.2.2.2.2.2.2 (by decide)).2.2.1
    have hT_d4 : getU d4 (sb + OFF_T_SQ) 2 = Tsq :=
      getU_congr fun w hw => by
        have h1 : rdW d4 (sb + OFF_T_SQ + 8 * w) = rdW sL (sb + OFF_T_SQ + 8 * w) := by unfold rdW MachineState.getMem; rw [hmd4_sL]
        have hlt64 : sb + OFF_T_SQ + 8 * w < 2 ^ 64 := by
          have := (mem.sub_bufOk (byteOff := OFF_T_SQ) (words := 2) (by clear * -; unfold OFF_T_SQ; omega) (by clear * -; unfold OFF_T_SQ REGION_AB_BYTES; omega)).lt_pow64
          clear * - this hw; omega
        rw [h1, hmem_sL_s0.rdW_eq hlt64
          (by rintro (h | h)
              · unfold InRange OFF_T_SQ OFF_S0_STK at h; clear * - h hw; omega
              · have := s1t_lllRangeMod_subset hm_k hk65 h; unfold OFF_FP_TB OFF_S0_STK OFF_PSI_ARR OFF_T_SQ at this; clear * - this hw; omega)]
    have hb_d4 : ∀ c < k, -(2 ^ 250 : Int) ≤ getS d4 (bEntryAddr sb k 0 c) 4 ∧ getS d4 (bEntryAddr sb k 0 c) 4 < (2 ^ 250 : Int) := fun c hc => by
      have h190 := hInvL.2.2.2.2.2.1 0 hm1 hk1 ⟨c, hc⟩
      have hmat0 : stateToMat sb m B_init sL ⟨0, hk1⟩ ⟨c, hc⟩ = getS d4 (bEntryAddr sb k 0 c) 4 := by
        dsimp only [stateToMat]; rw [if_pos (Nat.lt_of_lt_of_le (by decide) hm1)]
        exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd4_sL]
      rw [hmat0] at h190
      have hq : |(getS d4 (bEntryAddr sb k 0 c) 4 : ℚ)| < (2 : ℚ) ^ 250 :=
        lt_of_le_of_lt h190 (pow_lt_pow_right₀ (by norm_num) (by decide))
      exact s1t_int_bounds_of_rat_abs_lt_two_pow hq
    obtain ⟨sD, rD, hpD, hmemD, hcsD, hokD, hnoD⟩ := step1DivCheck_spec (ret := myBase + 40) hT.hDivCheck hT.hL.hB hT.hbDivCheck
      mem hout hdisj_out hk1 hk65 (by rw [hp_d4]; exact hp_pos) (by rw [hp_d4]; exact hp_lt) hb_d4
      (by rw [hT_d4]; exact hT_lt) (ret_lt_pow64_of_small (by clear * - hmy; omega)) hpd4 hx1_d4
      (by rw [hrd4 .x10 (by decide), hrd3 .x10 (by decide), hrd2 .x10 (by decide), hx10_d1, hrd0 .x19, hcs_c9 .x19 (by decide), h19_sL])
      (by rw [hrd4 .x11 (by decide), hrd3 .x11 (by decide), hx11_d2, hrd1 .x20 (by decide), hrd0 .x20, hcs_c9 .x20 (by decide), h20_sL])
      (by rw [hrd4 .x12 (by decide), hx12_d3, hrd2 .x22 (by decide), hrd1 .x22 (by decide), hrd0 .x22, hcs_c9 .x22 (by decide), h22_sL])
    have hcs_sD : ∀ r, IsCalleeSaved r → r ≠ .x1 → sD.getReg r = sL.getReg r := fun r hr h1 =>
      (hcsD r hr).trans ((hrd4 r h1).trans ((hrd3 r (s1t_cs_ne hr).2.2.2.2.2.1).trans
        ((hrd2 r (s1t_cs_ne hr).2.2.2.2.1).trans ((hrd1 r (s1t_cs_ne hr).2.2.2.1).trans ((hrd0 r).trans (hcs_c9 r hr))))))
    have hrun_sD := (hrun_c9.thenDo (GuardedRunsLe.of_exact ((((rd0.thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4))).thenDo rD
    set v0 : Nat → Int := fun c => getS d4 (bEntryAddr sb k 0 c) 4 / (p : Int)
    set nSq : Nat := ∑ c ∈ Finset.range k, (v0 c * v0 c).toNat
    by_cases hleT : nSq ≤ Tsq
    · -- Early HSVP solution! x10 = 1 -> branch 40 NOT taken -> x10 = 2 -> JAL to epilogue (51)!
      obtain ⟨hx10_D, hout_D⟩ := hokD (by simpa only [hp_d4, hT_d4] using hleT)
      obtain ⟨w0, rw0, hpw0, hmw0, hrw0⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 40) (hfl 40 (by decide)) hpD) hpD
        (by rw [hx10_D, getReg_x0]; decide)
      obtain ⟨w1, rw1, hpw1, hmw1, hx10_w1, hrw1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 41) (hfl 41 (by decide)) hpw0) hpw0 (by decide)
      obtain ⟨w2, rw2, hpw2, hmw2, hrw2⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 42) (hfl 42 (by decide)) (by simpa only [Nat.add_assoc] using hpw1)) (by simpa only [Nat.add_assoc] using hpw1)
        (by rw [show (BitVec.ofNat 21 36) = BitVec.ofNat 21 (4 * 9) by decide]; exact s1t_pcAt_j myBase hmy (idx := 42) (k := 9) (by decide) (by decide))
      have hmw2_sD : w2.mem = sD.mem := hmw2.trans (hmw1.trans hmw0)
      have hmem_sD_sL : MemExcept sL sD (fun a => InRange a (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 920) ∨ InRange a outPtr (outPtr + 8 * k)) := fun a ha hn => by
        have h1 : rdW d4 a = rdW sL a := by unfold rdW MachineState.getMem; rw [hmd4_sL]
        rw [hmemD.rdW_eq ha (fun h => hn (by rcases h with h | ⟨_, h⟩; exact Or.inl h; exact Or.inr h)), h1]
      have hsave_w2 : ∀ i < 7, rdW w2 (sb + OFF_S0_STK + 8 * (16 + i)) = savedW i := fun i hi => by
        have h1 : rdW w2 (sb + OFF_S0_STK + 8 * (16 + i)) = rdW sD (sb + OFF_S0_STK + 8 * (16 + i)) := by unfold rdW MachineState.getMem; rw [hmw2_sD]
        rw [h1, hmem_sD_sL.rdW_eq (by have := hstk.lt_pow64; clear * - this hi; omega)
          (s1t_not_divOutMod_of_in_ab hdisj_out
            (by unfold OFF_S0_STK; clear * -; omega)
            (by unfold OFF_S0_STK REGION_AB_BYTES; clear * - hi; omega)
            (by unfold InRange OFF_S0_STK OFF_DIVTMP; clear * - hi; omega))]
        exact hsave_sL i hi
      have hcs_w2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → w2.getReg r = sL.getReg r := fun r hr h1 =>
        (hrw2 r).trans ((hrw1 r (s1t_cs_ne hr).2.2.2.1).trans ((hrw0 r).trans (hcs_sD r hr h1)))
      obtain ⟨sf, repi, hpcf, hmf, hx10_f, hcsf⟩ := step1Trial_epilogue hslice hmy mem hret hpw2
        ((hcs_w2 .x18 (by decide) (by decide)).trans h18_sL) hsave_w2
        (fun r hr h1 h18 h19 h20 h21 h22 h23 => (hcs_w2 r hr h1).trans (hcs_oth_sL r hr h1 h18 h19 h20 h21 h22 h23)) hra
      have hmf_sD : sf.mem = sD.mem := hmf.trans hmw2_sD
      have hmem_sf_sL : MemExcept sL sf (fun a => InRange a (sb + OFF_DIVTMP - 8) (sb + OFF_DIVTMP + 920) ∨ InRange a outPtr (outPtr + 8 * k)) := fun a ha hn => by
        have h1 : rdW sf a = rdW sD a := by unfold rdW MachineState.getMem; rw [hmf_sD]
        rw [h1, hmem_sD_sL.rdW_eq ha hn]
      have hp_buf2 := mem.sub_bufOk (byteOff := OFF_P_LIMBS) (words := 4) (by clear * -; unfold OFF_P_LIMBS; omega) (by clear * -; unfold OFF_P_LIMBS REGION_AB_BYTES; omega)
      have hInv_sf : LLLMathInv sb m 0 m (2 * sp) 1 p B_init psi_init M_sq S1 (fun _ => 1) m sf :=
        s1t_lllMathInv_congr
          (fun r hr c hc => getS_congr fun w hw => hmem_sf_sL.rdW_eq
            (by have := (mem.bEntry_ok (j := r) (i := c) hk65 (Nat.lt_of_lt_of_le hr hm_k) hc).lt_pow64; clear * - this hw; omega)
            (s1t_not_divOutMod_of_in_ab hdisj_out
              (by unfold bEntryAddr OFF_PB0; clear * -; omega)
              (by have hmul := s1t_rk_lt_4225 hk65 (Nat.lt_of_lt_of_le hr hm65) hc
                  unfold bEntryAddr OFF_PB0 REGION_AB_BYTES; clear * - hmul hw; omega)
              (by have hmul := s1t_rk_lt_4225 hk65 (Nat.lt_of_lt_of_le hr hm65) hc
                  unfold InRange bEntryAddr OFF_PB0 OFF_DIVTMP; clear * - hmul hw; omega)))
          (fun a ha b hba => getS_congr fun w hw => hmem_sf_sL.rdW_eq
            (by have := (mem.muTri_ok (i := a) (j := b) (Nat.lt_of_lt_of_le ha hm65) hba).lt_pow64; clear * - this hw; omega)
            (s1t_not_divOutMod_of_in_ab hdisj_out
              (by unfold muTriAddr OFF_MU; clear * -; omega)
              (by have htri := s1t_tri_lt_2080 (Nat.lt_of_lt_of_le ha hm65) hba
                  unfold muTriAddr OFF_MU REGION_AB_BYTES; clear * - htri hw; omega)
              (by have htri := s1t_tri_lt_2080 (Nat.lt_of_lt_of_le ha hm65) hba
                  unfold InRange muTriAddr OFF_MU OFF_DIVTMP; clear * - htri hw; omega)))
          (fun a ha => getS_congr fun w hw => hmem_sf_sL.rdW_eq
            (by have := (mem.dEntry_ok (j := a) (Nat.lt_of_lt_of_le ha hm65)).lt_pow64; clear * - this hw; omega)
            (s1t_not_divOutMod_of_in_ab hdisj_out
              (by unfold dEntryAddr OFF_D; clear * -; omega)
              (by unfold dEntryAddr OFF_D REGION_AB_BYTES; clear * - ha hm65 hw; omega)
              (by unfold InRange dEntryAddr OFF_D OFF_DIVTMP; clear * - ha hm65 hw; omega)))
          (getU_congr fun w hw => hmem_sf_sL.rdW_eq
            (by have := hp_buf2.lt_pow64; clear * - this hw; omega)
            (s1t_not_divOutMod_of_in_ab hdisj_out
              (by unfold OFF_P_LIMBS; clear * -; omega)
              (by unfold OFF_P_LIMBS REGION_AB_BYTES; clear * - hw; omega)
              (by unfold InRange OFF_P_LIMBS OFF_DIVTMP; clear * - hw; omega)))
          (fun r hr => getU_congr fun w hw => hmem_sf_sL.rdW_eq
            (by have := (mem.psiEntry_ok (j := r) (Nat.lt_of_lt_of_le hr hm65)).lt_pow64; clear * - this hw; omega)
            (s1t_not_divOutMod_of_in_ab hdisj_out
              (by unfold psiEntryAddr OFF_PSI_ARR; clear * -; omega)
              (by unfold psiEntryAddr OFF_PSI_ARR REGION_AB_BYTES; clear * - hr hm65 hw; omega)
              (by unfold InRange psiEntryAddr OFF_PSI_ARR OFF_DIVTMP; clear * - hr hm65 hw; omega)))
          hInvL
      have hpsi_sf : getU sf (psiEntryAddr sb 0) 4 = 0 :=
        (getU_congr fun w hw => hmem_sf_sL.rdW_eq (by have := (mem.psiEntry_ok (j := 0) (by decide)).lt_pow64; clear * - this hw; omega)
          (s1t_not_divOutMod_of_in_ab hdisj_out
            (by unfold psiEntryAddr OFF_PSI_ARR; clear * -; omega)
            (by unfold psiEntryAddr OFF_PSI_ARR REGION_AB_BYTES; clear * - hw; omega)
            (by unfold InRange psiEntryAddr OFF_PSI_ARR OFF_DIVTMP; clear * - hw; omega))).trans hpsi_z
      have hb0_sf : ∀ c < k, getS sf (bEntryAddr sb k 0 c) 4 = getS d4 (bEntryAddr sb k 0 c) 4 := fun c hc =>
        getS_congr fun w hw => by
          rw [hmem_sf_sL.rdW_eq (by have := (mem.bEntry_ok (j := 0) (i := c) hk65 hk1 hc).lt_pow64; clear * - this hw; omega)
            (s1t_not_divOutMod_of_in_ab hdisj_out
              (by unfold bEntryAddr OFF_PB0; clear * -; omega)
              (by unfold bEntryAddr OFF_PB0 REGION_AB_BYTES; clear * - hc hk65 hw; omega)
              (by unfold InRange bEntryAddr OFF_PB0 OFF_DIVTMP; clear * - hc hk65 hw; omega))]
          unfold rdW MachineState.getMem; rw [hmd4_sL]
      refine ⟨sf, ((hrun_sD.thenDo (GuardedRunsLe.of_exact ((rw0.thenDo rw1).thenDo rw2))).thenDo (GuardedRunsLe.of_exact repi)).mono
        (by clear * -; unfold cyStep1Trial; omega) (by clear * -; unfold cyStep1Trial; omega),
        hpcf,
        fun a ha hn => by
          rw [hmem_sf_sL.rdW_eq ha (fun h => h.elim (fun h1 => hn (Or.inr (Or.inr (Or.inr (Or.inl (s1t_inRange_sub h1 le_rfl (by clear * -; omega))))))) (fun h2 => hn (Or.inr (Or.inr (Or.inr (Or.inr h2)))))),
              hmem_sL_s0.rdW_eq ha (fun h => h.elim (fun h1 => hn (Or.inl (s1t_inRange_sub h1 (by clear * -; omega) le_rfl))) (fun h2 => hn (Or.inr (Or.inl h2))))],
        hcsf, Or.inl ⟨hx10_f.trans ((hrw2 .x10).trans (by rw [hx10_w1]; decide)), hInv_sf, hpsi_sf, ?_, ?_⟩⟩
      · have hsum_eq : (∑ c ∈ Finset.range k, ((getS sf (bEntryAddr sb k 0 c) 4 / (p : Int)) * (getS sf (bEntryAddr sb k 0 c) 4 / (p : Int))).toNat) = nSq :=
          Finset.sum_congr rfl fun c hc => by rw [hb0_sf c (Finset.mem_range.mp hc)]
        rw [hsum_eq]; exact hleT
      · intro c hc
        have h1 : rdW sf (outPtr + 8 * c) = rdW sD (outPtr + 8 * c) := by unfold rdW MachineState.getMem; rw [hmf_sD]
        dsimp only; rw [h1, hb0_sf c hc, ← hp_d4]; exact hout_D c hc
    · -- normSq > T_sq -> x10 = 0 -> branch 40 taken to rminGate (43)!
      have hx10_D := hnoD (by simpa only [hp_d4, hT_d4] using (Nat.lt_of_not_ge hleT))
      obtain ⟨w0, rw0, hpw0, hmw0, hrw0⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 40) (hfl 40 (by decide)) hpD) hpD
        (by rw [hx10_D, getReg_x0])
        (by rw [show (BitVec.ofNat 13 12) = BitVec.ofNat 13 (4 * 3) by decide]; exact s1t_pcAt_br myBase hmy (idx := 40) (k := 3) (by decide) (by decide))
      obtain ⟨sf, rsf, hpcf, hmemsf, hcsf, hres⟩ := step1Trial_tail (outPtr := outPtr) (maxSwaps := maxSwaps) hslice hT hmy mem hm1 hm_k hk65 hm65 hsp_le hM_le hp_lt hp_mem hdet_lt hsTop_pos hsTop_lt hN_post hret hra hInvL hmem_sL_s0 h18_sL h19_sL h21_sL h23_sL hsave_sL hcs_oth_sL
        (hrun_sD.thenDo (GuardedRunsLe.of_exact rw0)) (by clear * -; omega) hpw0
        (fun r hr h1 => (hrw0 r).trans (hcs_sD r hr h1))
        (fun a ha hn => by
          have h1 : rdW w0 a = rdW sD a := by unfold rdW MachineState.getMem; rw [hmw0]
          have h2 : rdW d4 a = rdW sL a := by unfold rdW MachineState.getMem; rw [hmd4_sL]
          rw [h1, hmemD.rdW_eq ha (by rintro (h | ⟨hle, _⟩); exact hn h; rw [hp_d4, hT_d4] at hle; exact hleT hle), h2])
      exact ⟨sf, rsf, hpcf, hmemsf, hcsf, Or.inr hres⟩
  · -- psi[0] != 0 -> branch 35 taken directly to rminGate (43)!
    have hx6_nz : c9.getReg .x6 ≠ 0#64 := fun h => hpsi_z (by
      unfold psiEntryAddr; rw [Nat.mul_zero, Nat.add_zero]
      exact (s1t_getU_four_eq_zero_iff_or sL (sb + OFF_PSI_ARR)).mpr (hx6_or ▸ h))
    have hpc9_35 : c9.pc = pcAt (myBase + 35) := by simpa only [Nat.add_assoc] using hpc9'
    obtain ⟨w0, rw0, hpw0, hmw0, hrw0⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 35) (hfl 35 (by decide)) hpc9_35) hpc9_35
      (by rw [getReg_x0]; exact hx6_nz)
      (by rw [show (BitVec.ofNat 13 32) = BitVec.ofNat 13 (4 * 8) by decide]; exact s1t_pcAt_br myBase hmy (idx := 35) (k := 8) (by decide) (by decide))
    obtain ⟨sf, rsf, hpcf, hmemsf, hcsf, hres⟩ := step1Trial_tail (outPtr := outPtr) (maxSwaps := maxSwaps) hslice hT hmy mem hm1 hm_k hk65 hm65 hsp_le hM_le hp_lt hp_mem hdet_lt hsTop_pos hsTop_lt hN_post hret hra hInvL hmem_sL_s0 h18_sL h19_sL h21_sL h23_sL hsave_sL hcs_oth_sL
      (hrun_c9.thenDo (GuardedRunsLe.of_exact rw0)) (by clear * -; omega) hpw0
      (fun r hr _ => (hrw0 r).trans (hcs_c9 r hr))
      (fun a _ _ => by unfold rdW MachineState.getMem; rw [hmw0, hmc9_sL])
    exact ⟨sf, rsf, hpcf, hmemsf, hcsf, Or.inr hres⟩

end Submission.Step0
