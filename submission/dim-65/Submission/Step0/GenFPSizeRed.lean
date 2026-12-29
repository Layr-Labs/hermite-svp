import Submission.Step0.GenFPSizeRedStep

/-!
# Headline Relocatable Fixed-Point Size-Reduction Specification (`GenFPSizeRed`)

Composes the 5 factored sub-lemmas of `GenFPSizeRedStep` + `fpPsiSubMod_spec` into the
headline theorem **`fpSizeRed_spec`** (`fpSizeRedCode`, 163 instrs):
- Exact match to the pure functional mirror `srLoopFn` on `B[i][0..k-1]`, `MU_row[0..i-1]`, and `psi[i]`,
- Preserves ALL `IsCalleeSaved`, writes ONLY inside `SizeRedMod sb k i trackPsi`,
- Works identically for Step 0 (`trackPsi = 0`) and Step 1 (`trackPsi = 1`)!
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

/-- Helper: `getS` of `slot 1` initialized to `2^383`. -/
private theorem getS_pow383 {s : State} {p : Nat}
    (h5 : rdW s (p + 8 * 5) = (1#64 <<< 63))
    (hoth : ∀ w < 14, w ≠ 5 → rdW s (p + 8 * w) = 0#64) :
    getS s p 14 = (2 : Int) ^ 383 := by
  have hu : getU s p 14 = 2 ^ 383 := by
    unfold getU
    rw [Finset.sum_eq_single 5]
    · rw [h5, show ((1#64 <<< 63) : BitVec 64).toNat = 2 ^ 63 by decide,
          show 64 * 5 = 320 by decide, ← Nat.pow_add]
    · intro w hw hne
      rw [hoth w (Finset.mem_range.mp hw) hne, show (0#64).toNat = 0 from rfl, Nat.zero_mul]
    · intro h5'; exact absurd (Finset.mem_range.mpr (by decide)) h5'
  rw [getS_eq_getU_sub_sign s p 14 (by decide), show 14 - 1 = 13 by decide,
      hoth 13 (by decide) (by decide), show (0#64).toNat = 0 from rfl, if_pos (by decide), Int.sub_zero, hu]
  rfl

/-- All intermediate steps of `srLoopFn` from `rem` down to `0` satisfy `SRStepFit`. -/
def SRLoopFit (Bmat : Nat → Nat → Int) (MU : Nat → Nat → Int) (psi : Nat → Nat)
    (p trackPsi k : Nat) : Nat → SRState → Prop
  | 0, _ => True
  | rem + 1, st =>
      SRStepFit Bmat MU k rem st ∧
      SRLoopFit Bmat MU psi p trackPsi k rem (srStepFn Bmat MU psi p trackPsi rem st)

/-- Single backward step `j` (`45 → 45`) of Phase 2 of `fpSizeRedCode`. -/
private theorem sr_j_step_spec {regions : MemoryRegions} {image : Image}
    {myBase bPsi sb k i j p trackPsi : Nat} {B : Step0LeafBases} {st : State}
    {Bmat MU : Nat → Nat → Int} {psi : Nat → Nat} {sr : SRState}
    (hslice : SliceAt image myBase (fpSizeRedCode myBase B bPsi))
    (hPsi : SliceAt image bPsi (fpPsiSubModCode bPsi B))
    (hB : B.SlicesOk image) (hmy : myBase + 163 < 2 ^ 17) (hbPsi : bPsi + 75 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hi : i < 65) (hj : j < i) (htp : trackPsi ≤ 1)
    (hfit : SRStepFit Bmat MU k j sr)
    (hp_ok : trackPsi ≠ 0 → 0 < p ∧ p < 2 ^ 144 ∧ getU st (sb + OFF_P_LIMBS) 4 = p ∧
      sr.psiI < 2 ^ 144 ∧ psi j < 2 ^ 144 ∧
      getU st (psiEntryAddr sb i) 4 = sr.psiI ∧ getU st (psiEntryAddr sb j) 4 = psi j)
    (hs1 : getS st (fpSlotAddr sb 1) 14 = (2 : Int) ^ 383)
    (hB_eq : ∀ c < k, getS st (bEntryAddr sb k j c) 4 = Bmat j c)
    (hMU_eq : ∀ l < j, getS st (muTriAddr sb j l) 7 = MU j l)
    (hBTMP_eq : ∀ c < k, getS st (btmpAddr sb c) 7 = sr.row c)
    (hMUR_eq : ∀ l ≤ j, getS st (muRowAddr sb l) 14 = sr.muRow l)
    (hpc : st.pc = pcAt (myBase + 45))
    (hx18 : st.getReg .x18 = BitVec.ofNat 64 sb)
    (hx19 : st.getReg .x19 = BitVec.ofNat 64 k)
    (hx20 : st.getReg .x20 = BitVec.ofNat 64 i)
    (hx21 : st.getReg .x21 = BitVec.ofNat 64 trackPsi)
    (hx23 : st.getReg .x23 = BitVec.ofNat 64 j)
    (hx25 : st.getReg .x25 = BitVec.ofNat 64 (fpSlotAddr sb 0))
    (hx27 : st.getReg .x27 = BitVec.ofNat 64 (sb + OFF_BTMP)) :
    let sr' := srStepFn Bmat MU psi p trackPsi j sr
    ∃ st' : State, GuardedRunsLe regions image st st' (2000 * k + 2000 * j + 162000) (2000 * k + 2000 * j + 162000) ∧
      st'.pc = pcAt (myBase + 45) ∧
      st'.getReg .x23 = BitVec.ofInt 64 ((j : Int) - 1) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → r ≠ .x24 → r ≠ .x26 → st'.getReg r = st.getReg r) ∧
      MemExcept st st' (fun a =>
        (sb + OFF_DIVTMP + 88 ≤ a ∧ a < sb + OFF_DIVTMP + 304) ∨
        (fpSlotAddr sb 0 ≤ a ∧ a < fpSlotAddr sb 1) ∨
        (fpSlotAddr sb 2 ≤ a ∧ a < fpSlotAddr sb 12) ∨
        (sb + OFF_BTMP ≤ a ∧ a < sb + OFF_BTMP + 56 * k) ∨
        (sb + OFF_MU_ROW ≤ a ∧ a < sb + OFF_MU_ROW + 112 * j) ∨
        (trackPsi ≠ 0 ∧ psiEntryAddr sb i ≤ a ∧ a < psiEntryAddr sb i + 32)) ∧
      (∀ c < k, getS st' (btmpAddr sb c) 7 = sr'.row c) ∧
      (∀ l < j, getS st' (muRowAddr sb l) 14 = sr'.muRow l) ∧
      (trackPsi ≠ 0 → getU st' (psiEntryAddr sb i) 4 = sr'.psiI) := by
  intro sr'
  have hfl : ∀ t < 163, t < (fpSizeRedCode myBase B bPsi).length := fun t ht => by rw [fpSizeRedCode_len]; exact ht
  have hsb_lt := mem.hsb_lt
  -- 45: BLT x23, x0 not taken (since j >= 0)
  have hge0 : (st.getReg .x0).toInt ≤ (st.getReg .x23).toInt := by
    rw [getReg_x0, hx23, show (0#64).toInt = 0 from rfl, bv64_toInt_eq,
        bv64_toNat_eq (by omega), if_pos (by omega)]; omega
  obtain ⟨t0, rt0, hpct0, hmt0, hrt0⟩ :=
    step_blt_nt_ex (regions := regions) (fetch_of_slice hslice (k := 45) (hfl 45 (by decide)) hpc) hpc hge0
  have hmur_t0 : getS t0 (muRowAddr sb j) 14 = sr.muRow j :=
    (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmt0]).trans (hMUR_eq j le_rfl)
  have hs1_t0 : getS t0 (fpSlotAddr sb 1) 14 = (2 : Int) ^ 383 :=
    (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmt0]).trans hs1
  obtain ⟨t1, rq, hpct1, hme1, hreg1, hq1⟩ :=
    sr_compute_q_spec hslice hB hmy mem (by omega) hs1_t0
      (hmur_t0.symm ▸ hfit.1)
      (by rw [hmur_t0]; have := hfit.2.1; constructor <;> omega)
      hpct0 ((hrt0 .x18).trans hx18) ((hrt0 .x23).trans hx23) ((hrt0 .x25).trans hx25)
  rw [hmur_t0] at hpct1 hq1
  set q := (sr.muRow j + (2 : Int) ^ 383) / (2 : Int) ^ 384
  have h23_dec : BitVec.ofNat 64 j + signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofInt 64 ((j : Int) - 1) := by
    cases j with
    | zero => decide
    | succ m =>
      have hsub := bv64_sub_one (a := m + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hsub
      rw [hsub]; apply BitVec.eq_of_toNat_eq
      rw [bv64_toNat_eq (by omega), BitVec.toNat_ofInt]
      have hsub_eq : ((m + 1 : Nat) : Int) - 1 = (m : Int) := by omega
      have hmod : (m : Int) % (2 ^ 64 : Nat) = (m : Int) :=
        Int.emod_eq_of_lt (Int.natCast_nonneg m) (by exact_mod_cast (by omega : m < 2 ^ 64))
      rw [hsub_eq, hmod]; rfl
  -- Shared footer helper from pc = myBase + 135 -> myBase + 45
  have hfoot : ∀ (s135 : State), s135.pc = pcAt (myBase + 135) → s135.getReg .x23 = BitVec.ofNat 64 j →
      ∃ st' : State, GuardedRuns regions image s135 st' 2 2 ∧
        st'.pc = pcAt (myBase + 45) ∧ st'.mem = s135.mem ∧
        st'.getReg .x23 = BitVec.ofInt 64 ((j : Int) - 1) ∧
        (∀ r, r ≠ .x23 → st'.getReg r = s135.getReg r) := fun s135 hpc135 h23_135 => by
    obtain ⟨f1, rf1, hpcf1, hmf1, hx23_f1, hrf1⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 135) (hfl 135 (by decide)) hpc135) hpc135 (by decide)
    obtain ⟨f2, rf2, hpcf2, hmf2, hrf2⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 136) (hfl 136 (by decide)) hpcf1) hpcf1
        (sr_pcAt_jl myBase (by omega) (by decide) (by decide))
    exact ⟨f2, rf1.thenDo rf2, hpcf2, hmf2.trans hmf1,
      by rw [hrf2 .x23, hx23_f1, h23_135]; exact h23_dec,
      fun r hr => (hrf2 r).trans (hrf1 r hr)⟩
  by_cases hq0 : q = 0
  · simp only [hq0, ↓reduceIte] at hpct1
    obtain ⟨st', rft, hpc', hm', hx23', hr'⟩ := hfoot t1 hpct1 ((hreg1 .x23 (by decide) (by decide)).trans ((hrt0 .x23).trans hx23))
    have hsr_eq : sr' = sr := by simp only [sr', srStepFn, q, hq0, ↓reduceIte]
    refine ⟨st', ((GuardedRunsLe.of_exact rt0).thenDo rq).thenDo (GuardedRunsLe.of_exact rft) |>.mono (by omega) (by omega),
      hpc', hx23',
      fun r hcs h1 h23 _ _ => (hr' r h23).trans ((hreg1 r hcs h1).trans (hrt0 r)),
      fun a ha hnot => by
        have : rdW st' a = rdW t1 a := by unfold rdW MachineState.getMem; rw [hm']
        rw [this, hme1 a ha (by unfold fpSlotAddr at *; omega)]; unfold rdW MachineState.getMem; rw [hmt0],
      fun c hc => by
        rw [hsr_eq, ← hBTMP_eq c hc]; apply getS_congr; intro w hw
        have : rdW st' (btmpAddr sb c + 8 * w) = rdW t1 (btmpAddr sb c + 8 * w) := by unfold rdW MachineState.getMem; rw [hm']
        rw [this, hme1 _ (by unfold btmpAddr OFF_BTMP; omega) (by unfold btmpAddr fpSlotAddr OFF_BTMP OFF_FP_TB; omega)]
        unfold rdW MachineState.getMem; rw [hmt0],
      fun l hl => by
        rw [hsr_eq, ← hMUR_eq l (by omega)]; apply getS_congr; intro w hw
        have : rdW st' (muRowAddr sb l + 8 * w) = rdW t1 (muRowAddr sb l + 8 * w) := by unfold rdW MachineState.getMem; rw [hm']
        rw [this, hme1 _ (by unfold muRowAddr OFF_MU_ROW; omega) (by unfold muRowAddr fpSlotAddr OFF_MU_ROW OFF_FP_TB; omega)]
        unfold rdW MachineState.getMem; rw [hmt0],
      fun htp1 => by
        rw [hsr_eq, ← (hp_ok htp1).2.2.2.2.2.1]; apply getU_congr; intro w hw
        have : rdW st' (psiEntryAddr sb i + 8 * w) = rdW t1 (psiEntryAddr sb i + 8 * w) := by unfold rdW MachineState.getMem; rw [hm']
        rw [this, hme1 _ (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by unfold psiEntryAddr fpSlotAddr OFF_PSI_ARR OFF_FP_TB; omega)]
        unfold rdW MachineState.getMem; rw [hmt0]⟩
  · simp only [hq0, ↓reduceIte] at hpct1
    have hreg_t1 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t1.getReg r = st.getReg r := fun r hcs h1 => (hreg1 r hcs h1).trans (hrt0 r)
    have hB_t1 : ∀ c < k, getS t1 (bEntryAddr sb k j c) 4 = Bmat j c := fun c hc => by
      rw [← hB_eq c hc]; apply getS_congr; intro w hw
      rw [hme1 _ (by unfold bEntryAddr OFF_PB0; have : j * k + c < 65 * 65 := (by nlinarith); omega)
        (by unfold bEntryAddr fpSlotAddr OFF_PB0 OFF_FP_TB; omega)]
      unfold rdW MachineState.getMem; rw [hmt0]
    have hBTMP_t1 : ∀ c < k, getS t1 (btmpAddr sb c) 7 = sr.row c := fun c hc => by
      rw [← hBTMP_eq c hc]; apply getS_congr; intro w hw
      rw [hme1 _ (by unfold btmpAddr OFF_BTMP; omega) (by unfold btmpAddr fpSlotAddr OFF_BTMP OFF_FP_TB; omega)]
      unfold rdW MachineState.getMem; rw [hmt0]
    obtain ⟨t2, rB, hpct2, hme2, hreg2, hbtmp2⟩ :=
      sr_inner_B_spec hslice hB hmy mem hk1 hk65 (by omega)
        (fun c hc => by rw [hq1, hB_t1 c hc, hBTMP_t1 c hc]; exact hfit.2.2.1 c hc)
        hpct1 ((hreg_t1 .x18 (by decide) (by decide)).trans hx18) ((hreg_t1 .x19 (by decide) (by decide)).trans hx19)
        ((hreg_t1 .x23 (by decide) (by decide)).trans hx23) ((hreg_t1 .x25 (by decide) (by decide)).trans hx25)
        ((hreg_t1 .x27 (by decide) (by decide)).trans hx27)
    have hq_t2 : getS t2 (fpSlotAddr sb 0) 7 = q := by
      rw [← hq1]; apply getS_congr; intro w hw
      exact hme2 _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by unfold fpSlotAddr OFF_FP_TB OFF_BTMP; omega)
    have hMUR_t2 : ∀ l < j, getS t2 (muRowAddr sb l) 14 = sr.muRow l := fun l hl => by
      rw [← hMUR_eq l (by omega)]; apply getS_congr; intro w hw
      rw [hme2 _ (by unfold muRowAddr OFF_MU_ROW; omega) (by unfold muRowAddr fpSlotAddr OFF_MU_ROW OFF_FP_TB OFF_BTMP; omega),
          hme1 _ (by unfold muRowAddr OFF_MU_ROW; omega) (by unfold muRowAddr fpSlotAddr OFF_MU_ROW OFF_FP_TB; omega)]
      unfold rdW MachineState.getMem; rw [hmt0]
    have hMU_t2 : ∀ l < j, getS t2 (muTriAddr sb j l) 7 = MU j l := fun l hl => by
      rw [← hMU_eq l hl]; apply getS_congr; intro w hw
      rw [hme2 _ (by unfold muTriAddr OFF_MU; have : j * (j - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega)
            (by unfold muTriAddr fpSlotAddr OFF_MU OFF_FP_TB OFF_BTMP; omega),
          hme1 _ (by unfold muTriAddr OFF_MU; have : j * (j - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega)
            (by unfold muTriAddr fpSlotAddr OFF_MU OFF_FP_TB; omega)]
      unfold rdW MachineState.getMem; rw [hmt0]
    have hreg_t2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → r ≠ .x26 → t2.getReg r = st.getReg r :=
      fun r hcs h1 h24 h26 => (hreg2 r hcs h1 h24 h26).trans (hreg_t1 r hcs h1)
    obtain ⟨t3, rMU, hpct3, hme3, hreg3, hmur3⟩ :=
      sr_inner_MU_spec hslice hB hmy mem (by omega)
        (fun l hl => by rw [hq_t2, hMUR_t2 l hl, hMU_t2 l hl]; exact hfit.2.2.2 l hl)
        hpct2 ((hreg_t2 .x18 (by decide) (by decide) (by decide) (by decide)).trans hx18)
        ((hreg_t2 .x23 (by decide) (by decide) (by decide) (by decide)).trans hx23)
        ((hreg_t2 .x25 (by decide) (by decide) (by decide) (by decide)).trans hx25)
    have hreg_t3 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → r ≠ .x26 → t3.getReg r = st.getReg r :=
      fun r hcs h1 h24 h26 => (hreg3 r hcs h1 h24 h26).trans (hreg_t2 r hcs h1 h24 h26)
    have hbtmp_t3 : ∀ c < k, getS t3 (btmpAddr sb c) 7 = sr.row c - q * Bmat j c := fun c hc => by
      have : getS t3 (btmpAddr sb c) 7 = getS t2 (btmpAddr sb c) 7 := getS_congr fun w hw =>
        hme3 _ (by unfold btmpAddr OFF_BTMP; omega) (by unfold btmpAddr fpSlotAddr OFF_BTMP OFF_FP_TB OFF_MU_ROW; omega)
      rw [this, hbtmp2 c hc, hq1, hB_t1 c hc, hBTMP_t1 c hc]
    have hmur_t3 : ∀ l < j, getS t3 (muRowAddr sb l) 14 = sr.muRow l - q * MU j l := fun l hl => by
      rw [hmur3 l hl, hq_t2, hMUR_t2 l hl, hMU_t2 l hl]
    -- Optional psi update (130..134 -> 135)
    have hpsi_phase : ∃ t4 : State, GuardedRunsLe regions image t3 t4 160010 160010 ∧
        t4.pc = pcAt (myBase + 135) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → t4.getReg r = t3.getReg r) ∧
        MemExcept t3 t4 (fun a => (sb + OFF_DIVTMP + 96 < a + 8 ∧ a < sb + OFF_DIVTMP + 304) ∨
          (fpSlotAddr sb 3 < a + 8 ∧ a < fpSlotAddr sb 12) ∨
          (trackPsi ≠ 0 ∧ psiEntryAddr sb i ≤ a ∧ a < psiEntryAddr sb i + 32)) ∧
        (trackPsi ≠ 0 → getU t4 (psiEntryAddr sb i) 4 = (((sr.psiI : Int) - q * (psi j : Int)) % (p : Int)).toNat) := by
      by_cases htp0 : trackPsi = 0
      · obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ :=
          step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 130) (hfl 130 (by decide)) hpct3) hpct3
            (by rw [hreg_t3 .x21 (by decide) (by decide) (by decide) (by decide), hx21, htp0, getReg_x0])
            (sr_pcAt_br myBase (by omega) (by decide) (by decide))
        exact ⟨t4, (GuardedRunsLe.of_exact rt4).mono (by omega) (by omega), hpct4, fun r _ _ => hrt4 r,
          MemExcept.of_mem_eq hmt4 _, fun hne => absurd htp0 hne⟩
      · have hne0 : t3.getReg .x21 ≠ t3.getReg .x0 := by
          rw [hreg_t3 .x21 (by decide) (by decide) (by decide) (by decide), hx21, getReg_x0]; intro h
          have h1 := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at h1; omega
        obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 130) (hfl 130 (by decide)) hpct3) hpct3 hne0
        obtain ⟨u2, ru2, hpcu2, hmu2, hx10_2, hru2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 131) (hfl 131 (by decide)) hpcu1) hpcu1 (by decide)
        obtain ⟨u3, ru3, hpcu3, hmu3, hx11_3, hru3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 132) (hfl 132 (by decide)) hpcu2) hpcu2 (by decide)
        obtain ⟨u4, ru4, hpcu4, hmu4, hx12_4, hru4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 133) (hfl 133 (by decide)) hpcu3) hpcu3 (by decide)
        obtain ⟨uc, rjuc, hpcuc, hmuc, hx1uc, hruc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 134) (hfl 134 (by decide)) hpcu4) hpcu4 (pcAt_jl_small (by omega) (by omega)) (by decide)
        have hmuc_3 : uc.mem = t3.mem := hmuc.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1)))
        have hreg_uc : ∀ r, IsCalleeSaved r → r ≠ .x1 → uc.getReg r = t3.getReg r := fun r hcs h1 => by
          have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          have h12 : r ≠ .x12 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hruc r h1).trans ((hru4 r h12).trans ((hru3 r h11).trans ((hru2 r h10).trans (hru1 r))))
        have hpok := hp_ok htp0
        have hrd_uc_st : ∀ a, a < 2 ^ 64 → a ≥ sb + OFF_P_LIMBS → rdW uc a = rdW st a := fun a ha hge => by
          have : rdW uc a = rdW t3 a := by unfold rdW MachineState.getMem; rw [hmuc_3]
          rw [this, hme3 a ha (by unfold fpSlotAddr OFF_FP_TB OFF_MU_ROW OFF_P_LIMBS at *; omega),
              hme2 a ha (by unfold fpSlotAddr OFF_FP_TB OFF_BTMP OFF_P_LIMBS at *; omega),
              hme1 a ha (by unfold fpSlotAddr OFF_FP_TB OFF_P_LIMBS at *; omega)]
          unfold rdW MachineState.getMem; rw [hmt0]
        have hp_uc : getU uc (sb + OFF_P_LIMBS) 4 = p := (getU_congr fun w hw => hrd_uc_st _ (by unfold OFF_P_LIMBS; omega) (by omega)).trans hpok.2.2.1
        have hpi_uc : getU uc (psiEntryAddr sb i) 4 = sr.psiI := (getU_congr fun w hw => hrd_uc_st _ (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by unfold psiEntryAddr OFF_PSI_ARR OFF_P_LIMBS; omega)).trans hpok.2.2.2.2.2.1
        have hpj_uc : getU uc (psiEntryAddr sb j) 4 = psi j := (getU_congr fun w hw => hrd_uc_st _ (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by unfold psiEntryAddr OFF_PSI_ARR OFF_P_LIMBS; omega)).trans hpok.2.2.2.2.2.2
        have hq_uc : getS uc (fpSlotAddr sb 0) 7 = q := by
          rw [← hq_t2]; apply getS_congr; intro w hw
          have : rdW uc (fpSlotAddr sb 0 + 8 * w) = rdW t3 (fpSlotAddr sb 0 + 8 * w) := by unfold rdW MachineState.getMem; rw [hmuc_3]
          rw [this]; exact hme3 _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by unfold fpSlotAddr OFF_FP_TB OFF_MU_ROW; omega)
        obtain ⟨t4, rpsi, hpct4, hme4, hreg4, hpsi4⟩ :=
          fpPsiSubMod_spec hPsi hB hbPsi mem hi (by omega) (by omega)
            (hp_uc.symm ▸ hpok.1) (hp_uc.symm ▸ hpok.2.1) (hpi_uc.symm ▸ hpok.2.2.2.1) (hpj_uc.symm ▸ hpok.2.2.2.2.1)
            (hq_uc.symm ▸ hfit.2.1) hpcuc hx1uc
            (by rw [hruc .x10 (by decide), hru4 .x10 (by decide), hru3 .x10 (by decide), hx10_2, hru1 .x18, hreg_t3 .x18 (by decide) (by decide) (by decide) (by decide), hx18])
            (by rw [hruc .x11 (by decide), hru4 .x11 (by decide), hx11_3, hru2 .x20 (by decide), hru1 .x20, hreg_t3 .x20 (by decide) (by decide) (by decide) (by decide), hx20])
            (by rw [hruc .x12 (by decide), hx12_4, hru3 .x23 (by decide), hru2 .x23 (by decide), hru1 .x23, hreg_t3 .x23 (by decide) (by decide) (by decide) (by decide), hx23])
        rw [hpi_uc, hpj_uc, hp_uc, hq_uc] at hpsi4
        have rpre := (((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo rjuc
        exact ⟨t4, ((GuardedRunsLe.of_exact rpre).thenDo rpsi).mono (by omega) (by omega), hpct4,
          fun r hcs h1 => (hreg4 r hcs).trans (hreg_uc r hcs h1),
          fun a ha hnot => by
            rw [hme4 a ha (by
              unfold PsiSubMod; rintro (h | h | h)
              · exact hnot (Or.inl h)
              · exact hnot (Or.inr (Or.inl h))
              · exact hnot (Or.inr (Or.inr ⟨htp0, h⟩)))]; unfold rdW MachineState.getMem; rw [hmuc_3],
          fun _ => hpsi4⟩
    obtain ⟨t4, rpsi, hpct4, hreg4, hme4, hpsi4⟩ := hpsi_phase
    obtain ⟨st', rft, hpc', hm', hx23', hr'⟩ := hfoot t4 hpct4 ((hreg4 .x23 (by decide) (by decide)).trans ((hreg_t3 .x23 (by decide) (by decide) (by decide) (by decide)).trans hx23))
    have rtot := (((((GuardedRunsLe.of_exact rt0).thenDo rq).thenDo rB).thenDo rMU).thenDo rpsi).thenDo (GuardedRunsLe.of_exact rft)
    refine ⟨st', rtot.mono (by omega) (by omega), hpc', hx23',
      fun r hcs h1 h23 h24 h26 => (hr' r h23).trans ((hreg4 r hcs h1).trans (hreg_t3 r hcs h1 h24 h26)),
      fun a ha hnot => by
        have : rdW st' a = rdW t4 a := by unfold rdW MachineState.getMem; rw [hm']
        rw [this, hme4 a ha (by unfold fpSlotAddr at *; omega), hme3 a ha (by unfold fpSlotAddr at *; omega), hme2 a ha (by unfold fpSlotAddr at *; omega), hme1 a ha (by unfold fpSlotAddr at *; omega)]
        unfold rdW MachineState.getMem; rw [hmt0],
      fun c hc => by
        simp only [sr', srStepFn, q, hq0, ↓reduceIte]
        have : getS st' (btmpAddr sb c) 7 = getS t3 (btmpAddr sb c) 7 := getS_congr fun w hw => by
          have : rdW st' (btmpAddr sb c + 8 * w) = rdW t4 (btmpAddr sb c + 8 * w) := by unfold rdW MachineState.getMem; rw [hm']
          rw [this]; exact hme4 _ (by unfold btmpAddr OFF_BTMP; omega) (by unfold btmpAddr fpSlotAddr psiEntryAddr OFF_BTMP OFF_DIVTMP OFF_FP_TB OFF_PSI_ARR; omega)
        rw [this]; exact hbtmp_t3 c hc,
      fun l hl => by
        simp only [sr', srStepFn, q, hq0, ↓reduceIte, hl]
        have : getS st' (muRowAddr sb l) 14 = getS t3 (muRowAddr sb l) 14 := getS_congr fun w hw => by
          have : rdW st' (muRowAddr sb l + 8 * w) = rdW t4 (muRowAddr sb l + 8 * w) := by unfold rdW MachineState.getMem; rw [hm']
          rw [this]; exact hme4 _ (by unfold muRowAddr OFF_MU_ROW; omega) (by unfold muRowAddr fpSlotAddr psiEntryAddr OFF_MU_ROW OFF_DIVTMP OFF_FP_TB OFF_PSI_ARR; omega)
        rw [this]; exact hmur_t3 l hl,
      fun htp1 => by
        have hne : ¬(trackPsi = 0) := htp1
        simp only [sr', srStepFn, q, hq0, hne, ↓reduceIte]
        have : getU st' (psiEntryAddr sb i) 4 = getU t4 (psiEntryAddr sb i) 4 := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm']
        rw [this]; exact hpsi4 htp1⟩

/-- **Headline Relocatable Fixed-Point Size-Reduction Specification (`fpSizeRed_spec`):**
Executes 1-pass backward size-reduction of row `i` (`1 ≤ i < 65`) against `j = i - 1..0`,
reproducing `srLoopFn` identically on `B[i][0..k-1]` and (when `trackPsi = 1`) `psi[i]`,
preserving ALL `IsCalleeSaved` registers and writing ONLY inside `SizeRedMod sb k i trackPsi`! -/
theorem fpSizeRed_spec {regions : MemoryRegions} {image : Image}
    {myBase bPsi sb k i trackPsi ret : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image myBase (fpSizeRedCode myBase B bPsi))
    (hPsi : SliceAt image bPsi (fpPsiSubModCode bPsi B))
    (hB : B.SlicesOk image) (hmy : myBase + 163 < 2 ^ 17) (hbPsi : bPsi + 75 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hi1 : 1 ≤ i) (hi65 : i < 65) (htp : trackPsi ≤ 1)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (Bmat : Nat → Nat → Int) (MU : Nat → Nat → Int) (psi : Nat → Nat) (p : Nat)
    (hB_eq : ∀ r ≤ i, ∀ c < k, getS s0 (bEntryAddr sb k r c) 4 = Bmat r c)
    (hMU_eq : ∀ a < i, ∀ b < a, getS s0 (muTriAddr sb a b) 7 = MU a b)
    (hp_ok : trackPsi ≠ 0 → 0 < p ∧ p < 2 ^ 144 ∧ getU s0 (sb + OFF_P_LIMBS) 4 = p ∧
      ∀ r ≤ i, psi r < 2 ^ 144 ∧ getU s0 (psiEntryAddr sb r) 4 = psi r)
    (sr0 : SRState)
    (hsr0_row : ∀ c < k, sr0.row c = Bmat i c)
    (hsr0_mu : ∀ l < i, sr0.muRow l = getS s0 (muRowAddr sb l) 14)
    (hsr0_psi : trackPsi ≠ 0 → sr0.psiI = psi i)
    (hfit_loop : SRLoopFit Bmat MU psi p trackPsi k i sr0)
    (hfinal_fit : let srf := srLoopFn Bmat MU psi p trackPsi i sr0;
      ∀ c < k, -(2 ^ 255 : Int) ≤ srf.row c ∧ srf.row c < 2 ^ 255)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 i)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 trackPsi) :
    let srf := srLoopFn Bmat MU psi p trackPsi i sr0
    ∃ sf : State, GuardedRunsLe regions image s0 sf (i * (2000 * k + 2000 * i + 162000) + 150 * k + 250) (i * (2000 * k + 2000 * i + 162000) + 150 * k + 250) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (SizeRedMod sb k i trackPsi) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      (∀ c < k, getS sf (bEntryAddr sb k i c) 4 = srf.row c) ∧
      (trackPsi ≠ 0 → getU sf (psiEntryAddr sb i) 4 = srf.psiI) := by
  intro srf
  have hfl : ∀ t < 163, t < (fpSizeRedCode myBase B bPsi).length := fun t ht => by rw [fpSizeRedCode_len]; exact ht
  have hsb_lt := mem.hsb_lt
  have hpc0 : s0.pc = pcAt (myBase + 0) := hpc
  have hdt_buf : BufOk regions image (sb + OFF_DIVTMP) 11 true :=
    mem.sub_bufOk (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP REGION_AB_BYTES; omega)
  -- Prologue 0..12: save ra, x18..x27
  obtain ⟨p0, rp0, hpcp0, hmp0, hx5_p0, hrp0⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 0) (hfl 0 (by decide)) hpc0) hpc0 (by decide)
  obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 1) (hfl 1 (by decide)) hpcp0) hpcp0 (by decide)
  have h5_p1 : p1.getReg .x5 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := by
    rw [hx5_p1, hrp0 .x10 (by decide), hx10, hx5_p0, sr_lui_0B0, bv64_add]
  have ha_dt : ∀ off : Nat, off ≤ 80 → off % 8 = 0 →
      BitVec.ofNat 64 (sb + OFF_DIVTMP) + signExtend12 (BitVec.ofNat 12 off) =
        BitVec.ofNat 64 (sb + OFF_DIVTMP + 8 * (off / 8)) := fun off ho ha => by
    have hse : signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 off := by
      have : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 48 ∨ off = 56 ∨ off = 64 ∨ off = 72 ∨ off = 80 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hse, bv64_add, show 8 * (off / 8) = off by omega]
  obtain ⟨s1, r1, hpc1, hw1, hf1, hr1⟩ := step_sd_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 2) (hfl 2 (by decide)) hpcp1) hpcp1 hdt_buf (by decide) (by rw [h5_p1]; exact ha_dt 0 (by decide) (by decide))
  obtain ⟨s2, r2, hpc2, hw2, hf2, hr2⟩ := step_sd_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 3) (hfl 3 (by decide)) hpc1) hpc1 hdt_buf (by decide) (by rw [hr1 .x5, h5_p1]; exact ha_dt 8 (by decide) (by decide))
  obtain ⟨s3, r3, hpc3, hw3, hf3, hr3⟩ := step_sd_buf_ex (regions := regions) (i := 2) (fetch_of_slice hslice (k := 4) (hfl 4 (by decide)) hpc2) hpc2 hdt_buf (by decide) (by rw [hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 16 (by decide) (by decide))
  obtain ⟨s4, r4, hpc4, hw4, hf4, hr4⟩ := step_sd_buf_ex (regions := regions) (i := 3) (fetch_of_slice hslice (k := 5) (hfl 5 (by decide)) hpc3) hpc3 hdt_buf (by decide) (by rw [hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 24 (by decide) (by decide))
  obtain ⟨s5, r5, hpc5, hw5, hf5, hr5⟩ := step_sd_buf_ex (regions := regions) (i := 4) (fetch_of_slice hslice (k := 6) (hfl 6 (by decide)) hpc4) hpc4 hdt_buf (by decide) (by rw [hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 32 (by decide) (by decide))
  obtain ⟨s6, r6, hpc6, hw6, hf6, hr6⟩ := step_sd_buf_ex (regions := regions) (i := 5) (fetch_of_slice hslice (k := 7) (hfl 7 (by decide)) hpc5) hpc5 hdt_buf (by decide) (by rw [hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 40 (by decide) (by decide))
  obtain ⟨s7, r7, hpc7, hw7, hf7, hr7⟩ := step_sd_buf_ex (regions := regions) (i := 6) (fetch_of_slice hslice (k := 8) (hfl 8 (by decide)) hpc6) hpc6 hdt_buf (by decide) (by rw [hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 48 (by decide) (by decide))
  obtain ⟨s8, r8, hpc8, hw8, hf8, hr8⟩ := step_sd_buf_ex (regions := regions) (i := 7) (fetch_of_slice hslice (k := 9) (hfl 9 (by decide)) hpc7) hpc7 hdt_buf (by decide) (by rw [hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 56 (by decide) (by decide))
  obtain ⟨s9, r9, hpc9, hw9, hf9, hr9⟩ := step_sd_buf_ex (regions := regions) (i := 8) (fetch_of_slice hslice (k := 10) (hfl 10 (by decide)) hpc8) hpc8 hdt_buf (by decide) (by rw [hr8 .x5, hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 64 (by decide) (by decide))
  obtain ⟨s10, r10, hpc10, hw10, hf10, hr10⟩ := step_sd_buf_ex (regions := regions) (i := 9) (fetch_of_slice hslice (k := 11) (hfl 11 (by decide)) hpc9) hpc9 hdt_buf (by decide) (by rw [hr9 .x5, hr8 .x5, hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 72 (by decide) (by decide))
  obtain ⟨s11, r11, hpc11, hw11, hf11, hr11⟩ := step_sd_buf_ex (regions := regions) (i := 10) (fetch_of_slice hslice (k := 12) (hfl 12 (by decide)) hpc10) hpc10 hdt_buf (by decide) (by rw [hr10 .x5, hr9 .x5, hr8 .x5, hr7 .x5, hr6 .x5, hr5 .x5, hr4 .x5, hr3 .x5, hr2 .x5, hr1 .x5, h5_p1]; exact ha_dt 80 (by decide) (by decide))
  have hr_s11 : ∀ r, r ≠ .x5 → s11.getReg r = s0.getReg r := fun r hr =>
    (hr11 r).trans ((hr10 r).trans ((hr9 r).trans ((hr8 r).trans ((hr7 r).trans ((hr6 r).trans
      ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans ((hr1 r).trans ((hrp1 r hr).trans (hrp0 r hr))))))))))))
  have hme_s11 : MemExcept s0 s11 (fun a => sb + OFF_DIVTMP ≤ a ∧ a < sb + OFF_DIVTMP + 88) := fun a ha hnot => by
    rw [hf11 a ha (by omega), hf10 a ha (by omega), hf9 a ha (by omega), hf8 a ha (by omega),
        hf7 a ha (by omega), hf6 a ha (by omega), hf5 a ha (by omega), hf4 a ha (by omega),
        hf3 a ha (by omega), hf2 a ha (by omega), hf1 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hmp1, hmp0]
  have hsave_s11 : ∀ (t : Nat) (ht : t < 11), rdW s11 (sb + OFF_DIVTMP + 8 * t) =
      s0.getReg ([.x1, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27][t]) := fun t ht => by
    have hr_pre : ∀ r, r ≠ .x5 → p1.getReg r = s0.getReg r := fun r hr => (hrp1 r hr).trans (hrp0 r hr)
    interval_cases t
    · rw [hf11 _ (by unfold OFF_DIVTMP; omega) (by omega), hf10 _ (by unfold OFF_DIVTMP; omega) (by omega), hf9 _ (by unfold OFF_DIVTMP; omega) (by omega), hf8 _ (by unfold OFF_DIVTMP; omega) (by omega), hf7 _ (by unfold OFF_DIVTMP; omega) (by omega), hf6 _ (by unfold OFF_DIVTMP; omega) (by omega), hf5 _ (by unfold OFF_DIVTMP; omega) (by omega), hf4 _ (by unfold OFF_DIVTMP; omega) (by omega), hf3 _ (by unfold OFF_DIVTMP; omega) (by omega), hf2 _ (by unfold OFF_DIVTMP; omega) (by omega), hw1, hr_pre .x1 (by decide)]; rfl
    · rw [hf11 _ (by unfold OFF_DIVTMP; omega) (by omega), hf10 _ (by unfold OFF_DIVTMP; omega) (by omega), hf9 _ (by unfold OFF_DIVTMP; omega) (by omega), hf8 _ (by unfold OFF_DIVTMP; omega) (by omega), hf7 _ (by unfold OFF_DIVTMP; omega) (by omega), hf6 _ (by unfold OFF_DIVTMP; omega) (by omega), hf5 _ (by unfold OFF_DIVTMP; omega) (by omega), hf4 _ (by unfold OFF_DIVTMP; omega) (by omega), hf3 _ (by unfold OFF_DIVTMP; omega) (by omega), hw2, hr1 .x18, hr_pre .x18 (by decide)]; rfl
    · rw [hf11 _ (by unfold OFF_DIVTMP; omega) (by omega), hf10 _ (by unfold OFF_DIVTMP; omega) (by omega), hf9 _ (by unfold OFF_DIVTMP; omega) (by omega), hf8 _ (by unfold OFF_DIVTMP; omega) (by omega), hf7 _ (by unfold OFF_DIVTMP; omega) (by omega), hf6 _ (by unfold OFF_DIVTMP; omega) (by omega), hf5 _ (by unfold OFF_DIVTMP; omega) (by omega), hf4 _ (by unfold OFF_DIVTMP; omega) (by omega), hw3, hr2 .x19, hr1 .x19, hr_pre .x19 (by decide)]; rfl
    · rw [hf11 _ (by unfold OFF_DIVTMP; omega) (by omega), hf10 _ (by unfold OFF_DIVTMP; omega) (by omega), hf9 _ (by unfold OFF_DIVTMP; omega) (by omega), hf8 _ (by unfold OFF_DIVTMP; omega) (by omega), hf7 _ (by unfold OFF_DIVTMP; omega) (by omega), hf6 _ (by unfold OFF_DIVTMP; omega) (by omega), hf5 _ (by unfold OFF_DIVTMP; omega) (by omega), hw4, hr3 .x20, hr2 .x20, hr1 .x20, hr_pre .x20 (by decide)]; rfl
    · rw [hf11 _ (by unfold OFF_DIVTMP; omega) (by omega), hf10 _ (by unfold OFF_DIVTMP; omega) (by omega), hf9 _ (by unfold OFF_DIVTMP; omega) (by omega), hf8 _ (by unfold OFF_DIVTMP; omega) (by omega), hf7 _ (by unfold OFF_DIVTMP; omega) (by omega), hf6 _ (by unfold OFF_DIVTMP; omega) (by omega), hw5, hr4 .x21, hr3 .x21, hr2 .x21, hr1 .x21, hr_pre .x21 (by decide)]; rfl
    · rw [hf11 _ (by unfold OFF_DIVTMP; omega) (by omega), hf10 _ (by unfold OFF_DIVTMP; omega) (by omega), hf9 _ (by unfold OFF_DIVTMP; omega) (by omega), hf8 _ (by unfold OFF_DIVTMP; omega) (by omega), hf7 _ (by unfold OFF_DIVTMP; omega) (by omega), hw6, hr5 .x22, hr4 .x22, hr3 .x22, hr2 .x22, hr1 .x22, hr_pre .x22 (by decide)]; rfl
    · rw [hf11 _ (by unfold OFF_DIVTMP; omega) (by omega), hf10 _ (by unfold OFF_DIVTMP; omega) (by omega), hf9 _ (by unfold OFF_DIVTMP; omega) (by omega), hf8 _ (by unfold OFF_DIVTMP; omega) (by omega), hw7, hr6 .x23, hr5 .x23, hr4 .x23, hr3 .x23, hr2 .x23, hr1 .x23, hr_pre .x23 (by decide)]; rfl
    · rw [hf11 _ (by unfold OFF_DIVTMP; omega) (by omega), hf10 _ (by unfold OFF_DIVTMP; omega) (by omega), hf9 _ (by unfold OFF_DIVTMP; omega) (by omega), hw8, hr7 .x24, hr6 .x24, hr5 .x24, hr4 .x24, hr3 .x24, hr2 .x24, hr1 .x24, hr_pre .x24 (by decide)]; rfl
    · rw [hf11 _ (by unfold OFF_DIVTMP; omega) (by omega), hf10 _ (by unfold OFF_DIVTMP; omega) (by omega), hw9, hr8 .x25, hr7 .x25, hr6 .x25, hr5 .x25, hr4 .x25, hr3 .x25, hr2 .x25, hr1 .x25, hr_pre .x25 (by decide)]; rfl
    · rw [hf11 _ (by unfold OFF_DIVTMP; omega) (by omega), hw10, hr9 .x26, hr8 .x26, hr7 .x26, hr6 .x26, hr5 .x26, hr4 .x26, hr3 .x26, hr2 .x26, hr1 .x26, hr_pre .x26 (by decide)]; rfl
    · rw [hw11, hr10 .x27, hr9 .x27, hr8 .x27, hr7 .x27, hr6 .x27, hr5 .x27, hr4 .x27, hr3 .x27, hr2 .x27, hr1 .x27, hr_pre .x27 (by decide)]; rfl
  -- Setup 13..24 + init slot 1 = 2^383 (25..30)
  obtain ⟨u1, ru1, hpcu1, hmu1, hx18_1, hru1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 13) (hfl 13 (by decide)) hpc11) hpc11 (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx19_2, hru2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl 14 (by decide)) hpcu1) hpcu1 (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx20_3, hru3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl 15 (by decide)) hpcu2) hpcu2 (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx21_4, hru4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 16) (hfl 16 (by decide)) hpcu3) hpcu3 (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx5_5, hru5⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl 17 (by decide)) hpcu4) hpcu4 (by decide)
  obtain ⟨u6, ru6, hpcu6, hmu6, hx5_6, hru6⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl 18 (by decide)) hpcu5) hpcu5 (by decide)
  obtain ⟨u7, ru7, hpcu7, hmu7, hx22_7, hru7⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 19) (hfl 19 (by decide)) hpcu6) hpcu6 (by decide)
  obtain ⟨u8, ru8, hpcu8, hmu8, hx22_8, hru8⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 20) (hfl 20 (by decide)) hpcu7) hpcu7 (by decide)
  obtain ⟨u9, ru9, hpcu9, hmu9, hx22_9, hru9⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 21) (hfl 21 (by decide)) hpcu8) hpcu8 (by decide)
  have h18_u9 : u9.getReg .x18 = BitVec.ofNat 64 sb := by
    rw [hru9 .x18 (by decide), hru8 .x18 (by decide), hru7 .x18 (by decide), hru6 .x18 (by decide), hru5 .x18 (by decide),
        hru4 .x18 (by decide), hru3 .x18 (by decide), hru2 .x18 (by decide), hx18_1, hr_s11 .x10 (by decide), hx10]
  obtain ⟨u10, ru10, hpcu10, hmu10, hx25_10, hru10⟩ := step_addi_nat_ex (regions := regions) (off := 256) (fetch_of_slice hslice (k := 22) (hfl 22 (by decide)) hpcu9) hpcu9 (by decide) h18_u9 (by decide)
  obtain ⟨u11, ru11, hpcu11, hmu11, hx27_11, hru11⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 23) (hfl 23 (by decide)) hpcu10) hpcu10 (by decide)
  obtain ⟨u12, ru12, hpcu12, hmu12, hx27_12, hru12⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 24) (hfl 24 (by decide)) hpcu11) hpcu11 (by decide)
  have hmu12_11 : u12.mem = s11.mem := hmu12.trans (hmu11.trans (hmu10.trans (hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))))))))))
  have hx18_12 : u12.getReg .x18 = BitVec.ofNat 64 sb := by rw [hru12 .x18 (by decide), hru11 .x18 (by decide), hru10 .x18 (by decide), h18_u9]
  have hx19_12 : u12.getReg .x19 = BitVec.ofNat 64 k := by
    rw [hru12 .x19 (by decide), hru11 .x19 (by decide), hru10 .x19 (by decide), hru9 .x19 (by decide), hru8 .x19 (by decide),
        hru7 .x19 (by decide), hru6 .x19 (by decide), hru5 .x19 (by decide), hru4 .x19 (by decide), hru3 .x19 (by decide),
        hx19_2, hru1 .x11 (by decide), hr_s11 .x11 (by decide), hx11]
  have hx20_12 : u12.getReg .x20 = BitVec.ofNat 64 i := by
    rw [hru12 .x20 (by decide), hru11 .x20 (by decide), hru10 .x20 (by decide), hru9 .x20 (by decide), hru8 .x20 (by decide),
        hru7 .x20 (by decide), hru6 .x20 (by decide), hru5 .x20 (by decide), hru4 .x20 (by decide), hx20_3,
        hru2 .x12 (by decide), hru1 .x12 (by decide), hr_s11 .x12 (by decide), hx12]
  have hx21_12 : u12.getReg .x21 = BitVec.ofNat 64 trackPsi := by
    rw [hru12 .x21 (by decide), hru11 .x21 (by decide), hru10 .x21 (by decide), hru9 .x21 (by decide), hru8 .x21 (by decide),
        hru7 .x21 (by decide), hru6 .x21 (by decide), hru5 .x21 (by decide), hx21_4, hru3 .x13 (by decide),
        hru2 .x13 (by decide), hru1 .x13 (by decide), hr_s11 .x13 (by decide), hx13]
  have hx22_12 : u12.getReg .x22 = BitVec.ofNat 64 (bEntryAddr sb k i 0) := by
    have h5_6 : u6.getReg .x5 = BitVec.ofNat 64 (32 * (i * k)) := by
      have h20_4 : u4.getReg .x20 = BitVec.ofNat 64 i := by rw [hru4 .x20 (by decide), hx20_3, hru2 .x12 (by decide), hru1 .x12 (by decide), hr_s11 .x12 (by decide), hx12]
      have h19_4 : u4.getReg .x19 = BitVec.ofNat 64 k := by rw [hru4 .x19 (by decide), hru3 .x19 (by decide), hx19_2, hru1 .x11 (by decide), hr_s11 .x11 (by decide), hx11]
      rw [hx5_6, hx5_5, h20_4, h19_4, bv64_mul]; exact sr_slli5 (by nlinarith)
    have h18_7 : u7.getReg .x18 = BitVec.ofNat 64 sb := by rw [hru7 .x18 (by decide), hru6 .x18 (by decide), hru5 .x18 (by decide), hru4 .x18 (by decide), hru3 .x18 (by decide), hru2 .x18 (by decide), hx18_1, hr_s11 .x10 (by decide), hx10]
    rw [hru12 .x22 (by decide), hru11 .x22 (by decide), hru10 .x22 (by decide), hx22_9, hx22_8, h18_7, hx22_7, sr_lui_001, bv64_add, hru8 .x5 (by decide), hru7 .x5 (by decide), h5_6, bv64_add]
    unfold bEntryAddr; congr 1
  have hx25_12 : u12.getReg .x25 = BitVec.ofNat 64 (fpSlotAddr sb 0) := by
    rw [hru12 .x25 (by decide), hru11 .x25 (by decide), hx25_10]; unfold fpSlotAddr OFF_FP_TB; congr 1; try omega
  have hx27_12' : u12.getReg .x27 = BitVec.ofNat 64 (sb + OFF_BTMP) := by
    rw [hx27_12, hru11 .x18 (by decide), hru10 .x18 (by decide), h18_u9, hx27_11, sr_lui_052, bv64_add]
  have hreg_u12_x89 : ∀ r, r = .x8 ∨ r = .x9 → u12.getReg r = s0.getReg r := fun r hr => by
    rcases hr with rfl | rfl
    · exact (hru12 .x8 (by decide)).trans ((hru11 .x8 (by decide)).trans ((hru10 .x8 (by decide)).trans ((hru9 .x8 (by decide)).trans ((hru8 .x8 (by decide)).trans ((hru7 .x8 (by decide)).trans ((hru6 .x8 (by decide)).trans ((hru5 .x8 (by decide)).trans ((hru4 .x8 (by decide)).trans ((hru3 .x8 (by decide)).trans ((hru2 .x8 (by decide)).trans ((hru1 .x8 (by decide)).trans (hr_s11 .x8 (by decide)))))))))))))
    · exact (hru12 .x9 (by decide)).trans ((hru11 .x9 (by decide)).trans ((hru10 .x9 (by decide)).trans ((hru9 .x9 (by decide)).trans ((hru8 .x9 (by decide)).trans ((hru7 .x9 (by decide)).trans ((hru6 .x9 (by decide)).trans ((hru5 .x9 (by decide)).trans ((hru4 .x9 (by decide)).trans ((hru3 .x9 (by decide)).trans ((hru2 .x9 (by decide)).trans ((hru1 .x9 (by decide)).trans (hr_s11 .x9 (by decide)))))))))))))
  -- 25..30: init slot 1 = 2^383
  obtain ⟨z1, rz1, hpcz1, hmz1, hx10_z1, hrz1⟩ := step_addi_nat_ex (regions := regions) (off := 112) (fetch_of_slice hslice (k := 25) (hfl 25 (by decide)) hpcu12) hpcu12 (by decide) hx25_12 (by decide)
  obtain ⟨z2, rz2, hpcz2, hmz2, hx11_z2, hrz2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 26) (hfl 26 (by decide)) hpcz1) hpcz1 (by decide)
  obtain ⟨zc, rjzc, hpczc, hmzc, hx1zc, hrzc⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 27) (hfl 27 (by decide)) hpcz2) hpcz2 (pcAt_jl_small (by omega) hB.hbZero) (by decide)
  have hmzc_11 : zc.mem = s11.mem := hmzc.trans (hmz2.trans (hmz1.trans hmu12_11))
  have hreg_zc : ∀ r, IsCalleeSaved r → r ≠ .x1 → zc.getReg r = u12.getReg r := fun r hcs h1 => by
    have h10 : r ≠ .x10 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ≠ .x11 := by rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hrzc r h1).trans ((hrz2 r h11).trans (hrz1 r h10))
  obtain ⟨z3, rzero, hpcz3, hregz3, hmemz3, hz3⟩ :=
    biZero_spec hB.hZero (mem.fpSlot_ok (idx := 1) (by decide)) (by decide) (by omega) hpczc hx1zc
      (by rw [hrzc .x10 (by decide), hrz2 .x10 (by decide), hx10_z1]; unfold fpSlotAddr; congr 1; try omega)
      (by rw [hrzc .x11 (by decide), hx11_z2]; decide)
  obtain ⟨z4, rz4, hpcz4, hmz4, hx5_z4, hrz4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 28) (hfl 28 (by decide)) hpcz3) hpcz3 (by decide)
  obtain ⟨z5, rz5, hpcz5, hmz5, hx5_z5, hrz5⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 29) (hfl 29 (by decide)) hpcz4) hpcz4 (by decide)
  have ha_s1_5 : z5.getReg .x25 + signExtend12 (152 : BitVec 12) = BitVec.ofNat 64 (fpSlotAddr sb 1 + 8 * 5) := by
    rw [hrz5 .x25 (by decide), hrz4 .x25 (by decide), hregz3 .x25 (by decide), hreg_zc .x25 (by decide) (by decide), hx25_12,
        show signExtend12 (152 : BitVec 12) = BitVec.ofNat 64 152 by decide, bv64_add]; unfold fpSlotAddr; congr 1; try omega
  obtain ⟨z6, rz6, hpcz6, hwz6, hfz6, hrz6⟩ := step_sd_buf_ex (regions := regions) (i := 5) (fetch_of_slice hslice (k := 30) (hfl 30 (by decide)) hpcz5) hpcz5 (mem.fpSlot_ok (idx := 1) (by decide)) (by decide) ha_s1_5
  have hs1_z6 : getS z6 (fpSlotAddr sb 1) 14 = (2 : Int) ^ 383 := getS_pow383
    (by rw [hwz6, hx5_z5, hx5_z4, sext12_one]; decide)
    (fun w hw hne => by
      rw [hfz6 _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by omega)]
      have : rdW z5 (fpSlotAddr sb 1 + 8 * w) = rdW z3 (fpSlotAddr sb 1 + 8 * w) := by unfold rdW MachineState.getMem; rw [hmz5, hmz4]
      rw [this, (getU_eq_zero_iff z3 (fpSlotAddr sb 1) 14).mp hz3 w hw])
  have hreg_z6 : ∀ r, IsCalleeSaved r → r ≠ .x1 → z6.getReg r = u12.getReg r := fun r hcs h1 =>
    (hrz6 r).trans ((hrz5 r (sr_cs_notTemp hcs).1).trans ((hrz4 r (sr_cs_notTemp hcs).1).trans ((hregz3 r (sr_cs_notTemp hcs)).trans (hreg_zc r hcs h1))))
  have hme_z6_s0 : MemExcept s0 z6 (fun a => (sb + OFF_DIVTMP ≤ a ∧ a < sb + OFF_DIVTMP + 88) ∨
      (fpSlotAddr sb 1 ≤ a ∧ a < fpSlotAddr sb 2)) := fun a ha hnot => by
    rw [hfz6 a ha (by unfold fpSlotAddr at *; omega)]
    have : rdW z5 a = rdW z3 a := by unfold rdW MachineState.getMem; rw [hmz5, hmz4]
    rw [this, hmemz3 a ha (by unfold fpSlotAddr at *; omega)]
    have : rdW zc a = rdW s11 a := by unfold rdW MachineState.getMem; rw [hmzc_11]
    rw [this]; exact hme_s11 a ha (by omega)
  -- Phase 1 (31..44): load B[i] -> BTMP
  obtain ⟨m1, rload, hpcm1, hme_load, hreg_load, hbtmp_m1⟩ :=
    sr_load_btmp_spec hslice hB hmy mem hk1 hk65 hi65 hpcz6
      ((hreg_z6 .x19 (by decide) (by decide)).trans hx19_12)
      ((hreg_z6 .x22 (by decide) (by decide)).trans hx22_12)
      ((hreg_z6 .x27 (by decide) (by decide)).trans hx27_12')
  -- 44: j = i - 1
  obtain ⟨m2, rm2, hpcm2, hmm2, hx23_m2, hrm2⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 44) (hfl 44 (by decide)) hpcm1) hpcm1 (by decide)
  have hreg_m2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → r ≠ .x24 → m2.getReg r = u12.getReg r :=
    fun r hcs h1 h23 h24 => (hrm2 r h23).trans ((hreg_load r hcs h1 h24).trans (hreg_z6 r hcs h1))
  have hme_m2_s0 : MemExcept s0 m2 (fun a => (sb + OFF_DIVTMP ≤ a ∧ a < sb + OFF_DIVTMP + 88) ∨
      (fpSlotAddr sb 1 ≤ a ∧ a < fpSlotAddr sb 2) ∨ (sb + OFF_BTMP ≤ a ∧ a < sb + OFF_BTMP + 56 * k)) := fun a ha hnot => by
    have : rdW m2 a = rdW m1 a := by unfold rdW MachineState.getMem; rw [hmm2]
    rw [this, hme_load a ha (by omega)]; exact hme_z6_s0 a ha (by omega)
  -- Phase 2 (45..45): induction on rem = i down to 0
  have hphase2 : ∀ (rem : Nat) (hrem : rem ≤ i) (st_r : State) (sr_r : SRState),
      st_r.pc = pcAt (myBase + 45) →
      st_r.getReg .x23 = BitVec.ofInt 64 ((rem : Int) - 1) →
      st_r.getReg .x18 = BitVec.ofNat 64 sb → st_r.getReg .x19 = BitVec.ofNat 64 k →
      st_r.getReg .x20 = BitVec.ofNat 64 i → st_r.getReg .x21 = BitVec.ofNat 64 trackPsi →
      st_r.getReg .x22 = BitVec.ofNat 64 (bEntryAddr sb k i 0) →
      st_r.getReg .x25 = BitVec.ofNat 64 (fpSlotAddr sb 0) →
      st_r.getReg .x27 = BitVec.ofNat 64 (sb + OFF_BTMP) →
      SRLoopFit Bmat MU psi p trackPsi k rem sr_r →
      getS st_r (fpSlotAddr sb 1) 14 = (2 : Int) ^ 383 →
      (∀ r < rem, ∀ c < k, getS st_r (bEntryAddr sb k r c) 4 = Bmat r c) →
      (∀ a < rem, ∀ b < a, getS st_r (muTriAddr sb a b) 7 = MU a b) →
      (∀ c < k, getS st_r (btmpAddr sb c) 7 = sr_r.row c) →
      (∀ l < rem, getS st_r (muRowAddr sb l) 14 = sr_r.muRow l) →
      (trackPsi ≠ 0 → 0 < p ∧ p < 2 ^ 144 ∧ getU st_r (sb + OFF_P_LIMBS) 4 = p ∧
        sr_r.psiI < 2 ^ 144 ∧ getU st_r (psiEntryAddr sb i) 4 = sr_r.psiI ∧
        ∀ r < rem, psi r < 2 ^ 144 ∧ getU st_r (psiEntryAddr sb r) 4 = psi r) →
      ∃ sf2 : State, GuardedRunsLe regions image st_r sf2 (rem * (2000 * k + 2000 * i + 162000)) (rem * (2000 * k + 2000 * i + 162000)) ∧
        sf2.pc = pcAt (myBase + 45) ∧ sf2.getReg .x23 = BitVec.ofInt 64 (-1) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x23 → r ≠ .x24 → r ≠ .x26 → sf2.getReg r = st_r.getReg r) ∧
        MemExcept st_r sf2 (fun a =>
          (sb + OFF_DIVTMP + 88 ≤ a ∧ a < sb + OFF_DIVTMP + 304) ∨
          (fpSlotAddr sb 0 ≤ a ∧ a < fpSlotAddr sb 1) ∨
          (fpSlotAddr sb 2 ≤ a ∧ a < fpSlotAddr sb 12) ∨
          (sb + OFF_BTMP ≤ a ∧ a < sb + OFF_BTMP + 56 * k) ∨
          (sb + OFF_MU_ROW ≤ a ∧ a < sb + OFF_MU_ROW + 112 * i) ∨
          (trackPsi ≠ 0 ∧ psiEntryAddr sb i ≤ a ∧ a < psiEntryAddr sb i + 32)) ∧
        (∀ c < k, getS sf2 (btmpAddr sb c) 7 = (srLoopFn Bmat MU psi p trackPsi rem sr_r).row c) ∧
        (trackPsi ≠ 0 → getU sf2 (psiEntryAddr sb i) 4 = (srLoopFn Bmat MU psi p trackPsi rem sr_r).psiI) := by
    intro rem
    induction rem with
    | zero =>
      intro _ st_r sr_r hpc_r hx23_r _ _ _ _ _ _ _ _ _ _ _ hbtmp_r _ hpsi_r
      refine ⟨st_r, (GuardedRunsLe.zero _ _ _).mono (Nat.zero_le _) (Nat.zero_le _), hpc_r, hx23_r, fun _ _ _ _ _ _ => rfl,
        MemExcept.refl _ _, hbtmp_r, fun htp1 => (hpsi_r htp1).2.2.2.2.1⟩
    | succ rem ih =>
      intro hrem st_r sr_r hpc_r hx23_r h18r h19r h20r h21r h22r h25r h27r hfit_r hs1_r hBr hMUr hbtmp_r hmur_r hpsi_r
      have hx23_nat : st_r.getReg .x23 = BitVec.ofNat 64 rem := by
        rw [hx23_r]; apply BitVec.eq_of_toNat_eq
        have hsub_eq : ((rem + 1 : Nat) : Int) - 1 = (rem : Int) := by omega
        have hmod : (rem : Int) % (2 ^ 64 : Nat) = (rem : Int) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg rem) (by exact_mod_cast (by omega : rem < 2 ^ 64))
        rw [hsub_eq, BitVec.toNat_ofInt, hmod, bv64_toNat_eq (by omega)]; rfl
      obtain ⟨st1, rstep, hpc1', hx23_1', hreg1', hme1', hbtmp1', hmur1', hpsi1'⟩ :=
        sr_j_step_spec hslice hPsi hB hmy hbPsi mem hk1 hk65 hi65 (by omega) htp hfit_r.1
          (fun htp1 => let h := hpsi_r htp1; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, (h.2.2.2.2.2 rem (by omega)).1, h.2.2.2.2.1, (h.2.2.2.2.2 rem (by omega)).2⟩)
          hs1_r (hBr rem (by omega)) (hMUr rem (by omega)) hbtmp_r (fun l hl => hmur_r l (by omega))
          hpc_r h18r h19r h20r h21r hx23_nat h25r h27r
      have hpsi1_lt : trackPsi ≠ 0 → (srStepFn Bmat MU psi p trackPsi rem sr_r).psiI < 2 ^ 144 := fun htp1 => by
        have h := hpsi_r htp1
        unfold srStepFn; dsimp only
        by_cases hq0 : (sr_r.muRow rem + (2 : Int) ^ 383) / (2 : Int) ^ 384 = 0
        · simp only [hq0, ↓reduceIte]; exact h.2.2.2.1
        · simp only [hq0, htp1, ↓reduceIte]
          have hm := Int.emod_lt_of_pos ((sr_r.psiI : Int) - ((sr_r.muRow rem + 2 ^ 383) / 2 ^ 384) * (psi rem : Int)) (by exact_mod_cast h.1 : (0 : Int) < p)
          have hnn := Int.emod_nonneg ((sr_r.psiI : Int) - ((sr_r.muRow rem + 2 ^ 383) / 2 ^ 384) * (psi rem : Int)) (by exact_mod_cast h.1.ne' : (p : Int) ≠ 0)
          have hltp : (((sr_r.psiI : Int) - ((sr_r.muRow rem + 2 ^ 383) / 2 ^ 384) * (psi rem : Int)) % (p : Int)).toNat < p := by omega
          exact hltp.trans h.2.1
      obtain ⟨sf2, rrest, hpc2', hx23_2', hreg2', hme2', hbtmp2', hpsi2'⟩ :=
        ih (by omega) st1 (srStepFn Bmat MU psi p trackPsi rem sr_r) hpc1' hx23_1'
          ((hreg1' .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h18r)
          ((hreg1' .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h19r)
          ((hreg1' .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20r)
          ((hreg1' .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h21r)
          ((hreg1' .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h22r)
          ((hreg1' .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h25r)
          ((hreg1' .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h27r)
          hfit_r.2
          (by rw [← hs1_r]; exact getS_congr fun w hw => hme1' _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by unfold fpSlotAddr psiEntryAddr OFF_FP_TB OFF_DIVTMP OFF_BTMP OFF_MU_ROW OFF_PSI_ARR; omega))
          (fun r hr c hc => by rw [← hBr r (by omega) c hc]; exact getS_congr fun w hw => hme1' _ (by unfold bEntryAddr OFF_PB0; have : r * k + c < 65 * 65 := (by nlinarith); omega) (by unfold bEntryAddr fpSlotAddr psiEntryAddr OFF_PB0 OFF_DIVTMP OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_PSI_ARR; have : r * k + c < 65 * 65 := (by nlinarith); omega))
          (fun a ha b hb => by rw [← hMUr a (by omega) b hb]; exact getS_congr fun w hw => hme1' _ (by unfold muTriAddr OFF_MU; have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega) (by unfold muTriAddr fpSlotAddr psiEntryAddr OFF_MU OFF_DIVTMP OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_PSI_ARR; have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega))
          hbtmp1' hmur1'
          (fun htp1 => let h := hpsi_r htp1; ⟨h.1, h.2.1,
            (getU_congr fun w hw => hme1' _ (by unfold OFF_P_LIMBS; omega) (by unfold fpSlotAddr psiEntryAddr OFF_P_LIMBS OFF_DIVTMP OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_PSI_ARR; omega)).trans h.2.2.1,
            hpsi1_lt htp1, hpsi1' htp1,
            fun r hr => ⟨(h.2.2.2.2.2 r (by omega)).1,
              (getU_congr fun w hw => hme1' _ (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by unfold fpSlotAddr psiEntryAddr OFF_PSI_ARR OFF_DIVTMP OFF_FP_TB OFF_BTMP OFF_MU_ROW; omega)).trans (h.2.2.2.2.2 r (by omega)).2⟩⟩)
      have hcyc_le : (2000 * k + 2000 * rem + 162000) + rem * (2000 * k + 2000 * i + 162000) ≤
          (rem + 1) * (2000 * k + 2000 * i + 162000) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      refine ⟨sf2, (rstep.thenDo rrest).mono hcyc_le hcyc_le, hpc2', hx23_2',
        fun r hcs h1 h23 h24 h26 => (hreg2' r hcs h1 h23 h24 h26).trans (hreg1' r hcs h1 h23 h24 h26),
        fun a ha hnot => by rw [hme2' a ha hnot]; exact hme1' a ha (by
          rcases hnot with hnot; intro h; apply hnot
          rcases h with h|h|h|h|h|h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))),
        hbtmp2', hpsi2'⟩
  have hx23_m2_int : m2.getReg .x23 = BitVec.ofInt 64 ((i : Int) - 1) := by
    rw [hx23_m2, hreg_load .x20 (by decide) (by decide) (by decide), hreg_z6 .x20 (by decide) (by decide), hx20_12]
    have hsub := bv64_sub_one hi1 (by omega)
    rw [hsub]; apply BitVec.eq_of_toNat_eq
    have hsub_eq : (i : Int) - 1 = ((i - 1 : Nat) : Int) := by omega
    have hmod : ((i - 1 : Nat) : Int) % (2 ^ 64 : Nat) = ((i - 1 : Nat) : Int) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (by omega : i - 1 < 2 ^ 64))
    rw [bv64_toNat_eq (by omega), BitVec.toNat_ofInt, hsub_eq, hmod]; rfl
  obtain ⟨m3, rp2, hpcm3, hx23_m3, hreg_m3, hme_m3, hbtmp_m3, hpsi_m3⟩ :=
    hphase2 i le_rfl m2 sr0 hpcm2 hx23_m2_int
      ((hreg_m2 .x18 (by decide) (by decide) (by decide) (by decide)).trans hx18_12)
      ((hreg_m2 .x19 (by decide) (by decide) (by decide) (by decide)).trans hx19_12)
      ((hreg_m2 .x20 (by decide) (by decide) (by decide) (by decide)).trans hx20_12)
      ((hreg_m2 .x21 (by decide) (by decide) (by decide) (by decide)).trans hx21_12)
      ((hreg_m2 .x22 (by decide) (by decide) (by decide) (by decide)).trans hx22_12)
      ((hreg_m2 .x25 (by decide) (by decide) (by decide) (by decide)).trans hx25_12)
      ((hreg_m2 .x27 (by decide) (by decide) (by decide) (by decide)).trans hx27_12')
      hfit_loop
      (by rw [← hs1_z6]; exact getS_congr fun w hw => by
            have : rdW m2 (fpSlotAddr sb 1 + 8 * w) = rdW m1 (fpSlotAddr sb 1 + 8 * w) := by unfold rdW MachineState.getMem; rw [hmm2]
            rw [this]; exact hme_load _ (by unfold fpSlotAddr OFF_FP_TB; omega) (by unfold fpSlotAddr OFF_FP_TB OFF_BTMP; omega))
      (fun r hr c hc => by rw [← hB_eq r (by omega) c hc]; exact getS_congr fun w hw => hme_m2_s0 _ (by unfold bEntryAddr OFF_PB0; have : r * k + c < 65 * 65 := (by nlinarith); omega) (by unfold bEntryAddr fpSlotAddr OFF_PB0 OFF_DIVTMP OFF_FP_TB OFF_BTMP; have : r * k + c < 65 * 65 := (by nlinarith); omega))
      (fun a ha b hb => by rw [← hMU_eq a ha b hb]; exact getS_congr fun w hw => hme_m2_s0 _ (by unfold muTriAddr OFF_MU; have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega) (by unfold muTriAddr fpSlotAddr OFF_MU OFF_DIVTMP OFF_FP_TB OFF_BTMP; have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega))
      (fun c hc => by
        have h1 : getS m2 (btmpAddr sb c) 7 = getS m1 (btmpAddr sb c) 7 := getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmm2]
        have h2 : getS z6 (bEntryAddr sb k i c) 4 = getS s0 (bEntryAddr sb k i c) 4 := getS_congr fun w hw =>
          hme_z6_s0 _ (by unfold bEntryAddr OFF_PB0; have : i * k + c < 65 * 65 := (by nlinarith); omega) (by unfold bEntryAddr fpSlotAddr OFF_PB0 OFF_DIVTMP OFF_FP_TB; have : i * k + c < 65 * 65 := (by nlinarith); omega)
        rw [h1, hbtmp_m1 c hc, h2, hB_eq i le_rfl c hc, hsr0_row c hc])
      (fun l hl => by rw [hsr0_mu l hl]; exact getS_congr fun w hw => hme_m2_s0 _ (by unfold muRowAddr OFF_MU_ROW; omega) (by unfold muRowAddr fpSlotAddr OFF_MU_ROW OFF_DIVTMP OFF_FP_TB OFF_BTMP; omega))
      (fun htp1 => let h := hp_ok htp1; ⟨h.1, h.2.1,
        (getU_congr fun w hw => hme_m2_s0 _ (by unfold OFF_P_LIMBS; omega) (by unfold fpSlotAddr OFF_P_LIMBS OFF_DIVTMP OFF_FP_TB OFF_BTMP; omega)).trans h.2.2.1,
        hsr0_psi htp1 ▸ (h.2.2.2 i le_rfl).1,
        (getU_congr fun w hw => hme_m2_s0 _ (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by unfold psiEntryAddr fpSlotAddr OFF_PSI_ARR OFF_DIVTMP OFF_FP_TB OFF_BTMP; omega)).trans ((h.2.2.2 i le_rfl).2.trans (hsr0_psi htp1).symm),
        fun r hr => ⟨(h.2.2.2 r (by omega)).1, (getU_congr fun w hw => hme_m2_s0 _ (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by unfold psiEntryAddr fpSlotAddr OFF_PSI_ARR OFF_DIVTMP OFF_FP_TB OFF_BTMP; omega)).trans (h.2.2.2 r (by omega)).2⟩⟩)
  -- Exit Phase 2 (45 -> 137) + Phase 3 (137 -> 149)
  obtain ⟨m4, rm4, hpcm4, hmm4, hrm4⟩ :=
    step_blt_taken_ex (regions := regions) (fetch_of_slice hslice (k := 45) (hfl 45 (by decide)) hpcm3) hpcm3
      (by rw [hx23_m3, getReg_x0]; decide) (sr_pcAt_br myBase (by omega) (by decide) (by decide))
  have hbtmp_m4 : ∀ c < k, getS m4 (btmpAddr sb c) 7 = srf.row c := fun c hc =>
    (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmm4]).trans (hbtmp_m3 c hc)
  obtain ⟨m5, rstore, hpcm5, hme_store, hreg_store, hB_m5⟩ :=
    sr_store_btmp_spec hslice hB hmy mem hk1 hk65 hi65
      (fun c hc => by rw [hbtmp_m4 c hc]; exact hfinal_fit c hc)
      hpcm4
      ((hrm4 .x19).trans ((hreg_m3 .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hreg_m2 .x19 (by decide) (by decide) (by decide) (by decide)).trans hx19_12)))
      ((hrm4 .x22).trans ((hreg_m3 .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hreg_m2 .x22 (by decide) (by decide) (by decide) (by decide)).trans hx22_12)))
      ((hrm4 .x27).trans ((hreg_m3 .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hreg_m2 .x27 (by decide) (by decide) (by decide) (by decide)).trans hx27_12')))
  -- Epilogue (149..162): restore ra, x18..x27 & ret
  obtain ⟨e1, re1, hpce1, hme1, hx5_e1, hre1⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 149) (hfl 149 (by decide)) hpcm5) hpcm5 (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx5_e2, hre2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 150) (hfl 150 (by decide)) hpce1) hpce1 (by decide)
  have h5_e2 : e2.getReg .x5 = BitVec.ofNat 64 (sb + OFF_DIVTMP) := by
    rw [hx5_e2, hre1 .x18 (by decide), hreg_store .x18 (by decide) (by decide) (by decide), hrm4 .x18,
        hreg_m3 .x18 (by decide) (by decide) (by decide) (by decide) (by decide), hreg_m2 .x18 (by decide) (by decide) (by decide) (by decide), hx18_12, hx5_e1, sr_lui_0B0, bv64_add]
  obtain ⟨e3, re3, hpce3, hme3, hx1_e3, hre3⟩ := step_ld_buf_ex (regions := regions) (i := 0) (fetch_of_slice hslice (k := 151) (hfl 151 (by decide)) hpce2) hpce2 hdt_buf.toRead (by decide) (by rw [h5_e2]; exact ha_dt 0 (by decide) (by decide)) (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx27_e4, hre4⟩ := step_ld_buf_ex (regions := regions) (i := 10) (fetch_of_slice hslice (k := 152) (hfl 152 (by decide)) hpce3) hpce3 hdt_buf.toRead (by decide) (by rw [hre3 .x5 (by decide), h5_e2]; exact ha_dt 80 (by decide) (by decide)) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx26_e5, hre5⟩ := step_ld_buf_ex (regions := regions) (i := 9) (fetch_of_slice hslice (k := 153) (hfl 153 (by decide)) hpce4) hpce4 hdt_buf.toRead (by decide) (by rw [hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 72 (by decide) (by decide)) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx25_e6, hre6⟩ := step_ld_buf_ex (regions := regions) (i := 8) (fetch_of_slice hslice (k := 154) (hfl 154 (by decide)) hpce5) hpce5 hdt_buf.toRead (by decide) (by rw [hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 64 (by decide) (by decide)) (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx24_e7, hre7⟩ := step_ld_buf_ex (regions := regions) (i := 7) (fetch_of_slice hslice (k := 155) (hfl 155 (by decide)) hpce6) hpce6 hdt_buf.toRead (by decide) (by rw [hre6 .x5 (by decide), hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 56 (by decide) (by decide)) (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx23_e8, hre8⟩ := step_ld_buf_ex (regions := regions) (i := 6) (fetch_of_slice hslice (k := 156) (hfl 156 (by decide)) hpce7) hpce7 hdt_buf.toRead (by decide) (by rw [hre7 .x5 (by decide), hre6 .x5 (by decide), hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 48 (by decide) (by decide)) (by decide)
  obtain ⟨e9, re9, hpce9, hme9, hx22_e9, hre9⟩ := step_ld_buf_ex (regions := regions) (i := 5) (fetch_of_slice hslice (k := 157) (hfl 157 (by decide)) hpce8) hpce8 hdt_buf.toRead (by decide) (by rw [hre8 .x5 (by decide), hre7 .x5 (by decide), hre6 .x5 (by decide), hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 40 (by decide) (by decide)) (by decide)
  obtain ⟨e10, re10, hpce10, hme10, hx21_e10, hre10⟩ := step_ld_buf_ex (regions := regions) (i := 4) (fetch_of_slice hslice (k := 158) (hfl 158 (by decide)) hpce9) hpce9 hdt_buf.toRead (by decide) (by rw [hre9 .x5 (by decide), hre8 .x5 (by decide), hre7 .x5 (by decide), hre6 .x5 (by decide), hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 32 (by decide) (by decide)) (by decide)
  obtain ⟨e11, re11, hpce11, hme11, hx20_e11, hre11⟩ := step_ld_buf_ex (regions := regions) (i := 3) (fetch_of_slice hslice (k := 159) (hfl 159 (by decide)) hpce10) hpce10 hdt_buf.toRead (by decide) (by rw [hre10 .x5 (by decide), hre9 .x5 (by decide), hre8 .x5 (by decide), hre7 .x5 (by decide), hre6 .x5 (by decide), hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 24 (by decide) (by decide)) (by decide)
  obtain ⟨e12, re12, hpce12, hme12, hx19_e12, hre12⟩ := step_ld_buf_ex (regions := regions) (i := 2) (fetch_of_slice hslice (k := 160) (hfl 160 (by decide)) hpce11) hpce11 hdt_buf.toRead (by decide) (by rw [hre11 .x5 (by decide), hre10 .x5 (by decide), hre9 .x5 (by decide), hre8 .x5 (by decide), hre7 .x5 (by decide), hre6 .x5 (by decide), hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 16 (by decide) (by decide)) (by decide)
  obtain ⟨e13, re13, hpce13, hme13, hx18_e13, hre13⟩ := step_ld_buf_ex (regions := regions) (i := 1) (fetch_of_slice hslice (k := 161) (hfl 161 (by decide)) hpce12) hpce12 hdt_buf.toRead (by decide) (by rw [hre12 .x5 (by decide), hre11 .x5 (by decide), hre10 .x5 (by decide), hre9 .x5 (by decide), hre8 .x5 (by decide), hre7 .x5 (by decide), hre6 .x5 (by decide), hre5 .x5 (by decide), hre4 .x5 (by decide), hre3 .x5 (by decide), h5_e2]; exact ha_dt 8 (by decide) (by decide)) (by decide)
  have hdt_pres : ∀ (t : Nat) (ht : t < 11), rdW m5 (sb + OFF_DIVTMP + 8 * t) = rdW s11 (sb + OFF_DIVTMP + 8 * t) := fun t ht => by
    rw [hme_store _ (by unfold OFF_DIVTMP; omega) (by unfold bEntryAddr OFF_PB0 OFF_DIVTMP; have : i * k + k ≤ 65 * 65 := (by nlinarith); omega)]
    have : rdW m4 (sb + OFF_DIVTMP + 8 * t) = rdW m3 (sb + OFF_DIVTMP + 8 * t) := by unfold rdW MachineState.getMem; rw [hmm4]
    rw [this, hme_m3 _ (by unfold OFF_DIVTMP; omega) (by unfold fpSlotAddr psiEntryAddr OFF_DIVTMP OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_PSI_ARR; omega)]
    have : rdW m2 (sb + OFF_DIVTMP + 8 * t) = rdW m1 (sb + OFF_DIVTMP + 8 * t) := by unfold rdW MachineState.getMem; rw [hmm2]
    rw [this, hme_load _ (by unfold OFF_DIVTMP; omega) (by unfold OFF_DIVTMP OFF_BTMP; omega),
        hfz6 _ (by unfold OFF_DIVTMP; omega) (by unfold fpSlotAddr OFF_FP_TB OFF_DIVTMP; omega)]
    have : rdW z5 (sb + OFF_DIVTMP + 8 * t) = rdW z3 (sb + OFF_DIVTMP + 8 * t) := by unfold rdW MachineState.getMem; rw [hmz5, hmz4]
    rw [this, hmemz3 _ (by unfold OFF_DIVTMP; omega) (by unfold fpSlotAddr OFF_FP_TB OFF_DIVTMP; omega)]
    unfold rdW MachineState.getMem; rw [hmzc_11]
  have hx1_e13 : e13.getReg .x1 = pcAt ret := by
    rw [hre13 .x1 (by decide), hre12 .x1 (by decide), hre11 .x1 (by decide), hre10 .x1 (by decide), hre9 .x1 (by decide),
        hre8 .x1 (by decide), hre7 .x1 (by decide), hre6 .x1 (by decide), hre5 .x1 (by decide), hre4 .x1 (by decide), hx1_e3]
    have : rdW e2 (sb + OFF_DIVTMP + 8 * 0) = rdW m5 (sb + OFF_DIVTMP + 8 * 0) := by unfold rdW MachineState.getMem; rw [hme2, hme1]
    rw [this, hdt_pres 0 (by decide), hsave_s11 0 (by decide)]; exact hra
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 162) (hfl 162 (by decide)) hpce13) hpce13 hx1_e13 hret
  have hmf_m5 : sf.mem = m5.mem :=
    hmf.trans (hme13.trans (hme12.trans (hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))))))))))
  have rd_m5 : ∀ st : State, st.mem = m5.mem → ∀ a, rdW st a = rdW m5 a := fun _ hm a => by unfold rdW MachineState.getMem; rw [hm]
  have rpro := ((((((((((((rp0.thenDo rp1).thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11)
  have rset := (((((((((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5).thenDo ru6).thenDo ru7).thenDo ru8).thenDo ru9).thenDo ru10).thenDo ru11).thenDo ru12)
  have rZ1 := (rz1.thenDo rz2).thenDo rjzc
  have rZ2 := (rz4.thenDo rz5).thenDo rz6
  have repi := (((((((((((((re1.thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8).thenDo re9).thenDo re10).thenDo re11).thenDo re12).thenDo re13).thenDo rf)
  have rtot :=
    ((((((((GuardedRunsLe.of_exact ((rpro.thenDo rset).thenDo rZ1)).thenDo rzero).thenDo (GuardedRunsLe.of_exact rZ2)).thenDo rload).thenDo
      (GuardedRunsLe.of_exact rm2)).thenDo rp2).thenDo (GuardedRunsLe.of_exact rm4)).thenDo rstore).thenDo (GuardedRunsLe.of_exact repi)
  refine ⟨sf, rtot.mono (by omega) (by omega), hpcf,
    fun a ha hnot => by
      rw [rd_m5 sf hmf_m5 a, hme_store a ha (by unfold SizeRedMod at hnot; omega)]
      have : rdW m4 a = rdW m3 a := by unfold rdW MachineState.getMem; rw [hmm4]
      rw [this, hme_m3 a ha (by
        unfold SizeRedMod fpSlotAddr at *
        rintro (h | h | h | h | h | h)
        · exact hnot (Or.inl ⟨by omega, h.2⟩)
        · exact hnot (Or.inr (Or.inl ⟨h.1, by omega⟩))
        · exact hnot (Or.inr (Or.inl ⟨by omega, h.2⟩))
        · exact hnot (Or.inr (Or.inr (Or.inl h)))
        · exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))]
      exact hme_m2_s0 a ha (by unfold SizeRedMod fpSlotAddr at *; omega),
    (fun r hcs => by
      rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rw [hrf .x1, hx1_e13, hra]
      · exact (hrf .x8).trans ((hre13 .x8 (by decide)).trans ((hre12 .x8 (by decide)).trans ((hre11 .x8 (by decide)).trans ((hre10 .x8 (by decide)).trans ((hre9 .x8 (by decide)).trans ((hre8 .x8 (by decide)).trans ((hre7 .x8 (by decide)).trans ((hre6 .x8 (by decide)).trans ((hre5 .x8 (by decide)).trans ((hre4 .x8 (by decide)).trans ((hre3 .x8 (by decide)).trans ((hre2 .x8 (by decide)).trans ((hre1 .x8 (by decide)).trans ((hreg_store .x8 (by decide) (by decide) (by decide)).trans ((hrm4 .x8).trans ((hreg_m3 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hreg_m2 .x8 (by decide) (by decide) (by decide) (by decide)).trans (hreg_u12_x89 .x8 (Or.inl rfl)))))))))))))))))))
      · exact (hrf .x9).trans ((hre13 .x9 (by decide)).trans ((hre12 .x9 (by decide)).trans ((hre11 .x9 (by decide)).trans ((hre10 .x9 (by decide)).trans ((hre9 .x9 (by decide)).trans ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans ((hreg_store .x9 (by decide) (by decide) (by decide)).trans ((hrm4 .x9).trans ((hreg_m3 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((hreg_m2 .x9 (by decide) (by decide) (by decide) (by decide)).trans (hreg_u12_x89 .x9 (Or.inr rfl)))))))))))))))))))
      · rw [hrf .x18, hx18_e13, rd_m5 e12 (hme12.trans (hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))))))))), hdt_pres 1 (by decide), hsave_s11 1 (by decide)]; rfl
      · rw [hrf .x19, hre13 .x19 (by decide), hx19_e12, rd_m5 e11 (hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))))), hdt_pres 2 (by decide), hsave_s11 2 (by decide)]; rfl
      · rw [hrf .x20, hre13 .x20 (by decide), hre12 .x20 (by decide), hx20_e11, rd_m5 e10 (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))))))), hdt_pres 3 (by decide), hsave_s11 3 (by decide)]; rfl
      · rw [hrf .x21, hre13 .x21 (by decide), hre12 .x21 (by decide), hre11 .x21 (by decide), hx21_e10, rd_m5 e9 (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))), hdt_pres 4 (by decide), hsave_s11 4 (by decide)]; rfl
      · rw [hrf .x22, hre13 .x22 (by decide), hre12 .x22 (by decide), hre11 .x22 (by decide), hre10 .x22 (by decide), hx22_e9, rd_m5 e8 (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))))), hdt_pres 5 (by decide), hsave_s11 5 (by decide)]; rfl
      · rw [hrf .x23, hre13 .x23 (by decide), hre12 .x23 (by decide), hre11 .x23 (by decide), hre10 .x23 (by decide), hre9 .x23 (by decide), hx23_e8, rd_m5 e7 (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))), hdt_pres 6 (by decide), hsave_s11 6 (by decide)]; rfl
      · rw [hrf .x24, hre13 .x24 (by decide), hre12 .x24 (by decide), hre11 .x24 (by decide), hre10 .x24 (by decide), hre9 .x24 (by decide), hre8 .x24 (by decide), hx24_e7, rd_m5 e6 (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1))))), hdt_pres 7 (by decide), hsave_s11 7 (by decide)]; rfl
      · rw [hrf .x25, hre13 .x25 (by decide), hre12 .x25 (by decide), hre11 .x25 (by decide), hre10 .x25 (by decide), hre9 .x25 (by decide), hre8 .x25 (by decide), hre7 .x25 (by decide), hx25_e6, rd_m5 e5 (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))), hdt_pres 8 (by decide), hsave_s11 8 (by decide)]; rfl
      · rw [hrf .x26, hre13 .x26 (by decide), hre12 .x26 (by decide), hre11 .x26 (by decide), hre10 .x26 (by decide), hre9 .x26 (by decide), hre8 .x26 (by decide), hre7 .x26 (by decide), hre6 .x26 (by decide), hx26_e5, rd_m5 e4 (hme4.trans (hme3.trans (hme2.trans hme1))), hdt_pres 9 (by decide), hsave_s11 9 (by decide)]; rfl
      · rw [hrf .x27, hre13 .x27 (by decide), hre12 .x27 (by decide), hre11 .x27 (by decide), hre10 .x27 (by decide), hre9 .x27 (by decide), hre8 .x27 (by decide), hre7 .x27 (by decide), hre6 .x27 (by decide), hre5 .x27 (by decide), hx27_e4, rd_m5 e3 (hme3.trans (hme2.trans hme1)), hdt_pres 10 (by decide), hsave_s11 10 (by decide)]; rfl
    ),
    fun c hc => (getS_congr fun _ _ => rd_m5 sf hmf_m5 _).trans ((hB_m5 c hc).trans (hbtmp_m4 c hc)),
    fun htp1 => by
      have : getU sf (psiEntryAddr sb i) 4 = getU m3 (psiEntryAddr sb i) 4 := getU_congr fun w hw => by
        rw [rd_m5 sf hmf_m5 _, hme_store _ (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by unfold bEntryAddr psiEntryAddr OFF_PB0 OFF_PSI_ARR; have : i * k + k ≤ 65 * 65 := (by nlinarith); omega)]
        unfold rdW MachineState.getMem; rw [hmm4]
      rw [this]; exact hpsi_m3 htp1⟩

end Submission.Step0
