import Submission.Tower.Step3CheckCode

/-!
# Step 3 Complete Level-1 Consumer Soundness & Completeness (`Step3CheckSpec`, `B4, B8, B9`)
Proves `s3_reconCoord_spec` and `step3Check_spec` for `step3CheckCode` (304 instrs):
`≤ 6,000,000` cycles, preserves `IsBabaiSaved`, writes only `[OFF_STEP3_SCRATCH, +0x500)` and (on `a0=1`) `outPtr`,
with exact soundness & completeness (`a0 = 1#64 ↔ ∃ v, Step3Verified s sb wPtr k m v`). -/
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
private theorem s3_memOnly_frame {s s' : State} {sb : Nat}
    (h : MemOnlyIn s s' (sb + OFF_STEP3_SCRATCH) (sb + OFF_STEP3_SCRATCH + 0x500)) :
    (∀ a, a < 2 ^ 64 → (a < sb + OFF_STEP3_SCRATCH ∨ sb + OFF_STEP3_SCRATCH + 0x500 ≤ a) → rdW s' a = rdW s a) := h

/-- Helper: `ret0` exit `[99..113] → ret` (`15` steps): sets `a0 = 0#64` and restores all saved regs. -/
private theorem s3_ret0 {regions : MemoryRegions} {image : Image}
    {base sb ret : Nat} {s s0 : State}
    (h : Step3Slices image base)
    (hSaveBuf : BufOk regions image (sb + OFF_S3_SAVE) 12 false)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt (base + 99))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (sb + OFF_S3_VOUT))
    (hra0 : s0.getReg .x1 = pcAt ret)
    (hsav_mem : rdW s (sb + OFF_S3_SAVE + 0) = s0.getReg .x1 ∧
      rdW s (sb + OFF_S3_SAVE + 8) = s0.getReg .x8 ∧
      rdW s (sb + OFF_S3_SAVE + 16) = s0.getReg .x9 ∧
      rdW s (sb + OFF_S3_SAVE + 24) = s0.getReg .x18 ∧
      rdW s (sb + OFF_S3_SAVE + 32) = s0.getReg .x19 ∧
      rdW s (sb + OFF_S3_SAVE + 40) = s0.getReg .x20 ∧
      rdW s (sb + OFF_S3_SAVE + 48) = s0.getReg .x21 ∧
      rdW s (sb + OFF_S3_SAVE + 56) = s0.getReg .x22 ∧
      rdW s (sb + OFF_S3_SAVE + 64) = s0.getReg .x23 ∧
      rdW s (sb + OFF_S3_SAVE + 72) = s0.getReg .x24 ∧
      rdW s (sb + OFF_S3_SAVE + 80) = s0.getReg .x25 ∧
      rdW s (sb + OFF_S3_SAVE + 88) = s0.getReg .x26)
    (hx27 : s.getReg .x27 = s0.getReg .x27)
    (hsp : s.getReg .x2 = s0.getReg .x2 ∧ s.getReg .x3 = s0.getReg .x3 ∧ s.getReg .x4 = s0.getReg .x4) :
    ∃ sf : State, GuardedRuns regions image s sf 15 15 ∧
      sf.pc = pcAt ret ∧ sf.mem = s.mem ∧ sf.getReg .x10 = 0#64 ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s0.getReg r) := by
  obtain ⟨t1, rt1, hpct1, hmt1, hx10_1, hrt1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice h.drv (k := 99) (by decide) hpc) hpc (by decide)
  have hsav1 : rdW t1 (sb + OFF_S3_SAVE + 0) = s0.getReg .x1 ∧
      rdW t1 (sb + OFF_S3_SAVE + 8) = s0.getReg .x8 ∧
      rdW t1 (sb + OFF_S3_SAVE + 16) = s0.getReg .x9 ∧
      rdW t1 (sb + OFF_S3_SAVE + 24) = s0.getReg .x18 ∧
      rdW t1 (sb + OFF_S3_SAVE + 32) = s0.getReg .x19 ∧
      rdW t1 (sb + OFF_S3_SAVE + 40) = s0.getReg .x20 ∧
      rdW t1 (sb + OFF_S3_SAVE + 48) = s0.getReg .x21 ∧
      rdW t1 (sb + OFF_S3_SAVE + 56) = s0.getReg .x22 ∧
      rdW t1 (sb + OFF_S3_SAVE + 64) = s0.getReg .x23 ∧
      rdW t1 (sb + OFF_S3_SAVE + 72) = s0.getReg .x24 ∧
      rdW t1 (sb + OFF_S3_SAVE + 80) = s0.getReg .x25 ∧
      rdW t1 (sb + OFF_S3_SAVE + 88) = s0.getReg .x26 := by
    simpa only [rdW, MachineState.getMem, hmt1] using hsav_mem
  obtain ⟨sf, rf, hpcf, hmf, hx10f, hsavf⟩ :=
    s3_epilogue h hSaveBuf hret hpct1 ((hrt1 .x21 (by decide)).trans hx21) hra0 hsav1
      ((hrt1 .x27 (by decide)).trans hx27)
      ⟨(hrt1 .x2 (by decide)).trans hsp.1, (hrt1 .x3 (by decide)).trans hsp.2.1,
       (hrt1 .x4 (by decide)).trans hsp.2.2⟩
  exact ⟨sf, rt1.thenDo rf, hpcf, hmf.trans hmt1,
    by rw [hx10f, hx10_1, sext12_zero], hsavf⟩

/-- Helper: copy `vOut[0..k-1]` → `outPtr[0..k-1]` (`[89..98] → 100`, `≤ 7 * k + 3` steps). -/
private theorem s3_copyOut {regions : MemoryRegions} {image : Image}
    {base sb outPtr k : Nat} {s : State}
    (h : Step3Slices image base)
    (hvBuf : BufOk regions image (sb + OFF_S3_VOUT) k false)
    (houtBuf : BufOk regions image outPtr k true)
    (hdisjVO : sb + OFF_STEP3_SCRATCH + 0x500 ≤ outPtr ∨ outPtr + 8 * k ≤ sb + OFF_STEP3_SCRATCH)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65)
    (hpc : s.pc = pcAt (base + 89))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 k)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 outPtr)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (sb + OFF_S3_VOUT)) :
    ∃ sf : State, GuardedRunsLe regions image s sf (7 * k + 3) (7 * k + 3) ∧
      sf.pc = pcAt (base + 100) ∧ sf.getReg .x10 = 1#64 ∧
      MemOnlyIn s sf outPtr (outPtr + 8 * k) ∧
      (∀ i, i < k → rdW sf (outPtr + 8 * i) = rdW s (sb + OFF_S3_VOUT + 8 * i)) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) := by
  have hvLt := hvBuf.lt_pow64; have houtLt := houtBuf.lt_pow64
  obtain ⟨u0, ru0, hpc0, hm0, hx5_0, hru0⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice h.drv (k := 89) (by decide) hpc) hpc (by decide)
  let Inv : Nat → State → Prop := fun i st =>
    st.pc = (if i < k then pcAt (base + 90) else pcAt (base + 97)) ∧
    MemOnlyIn s st outPtr (outPtr + 8 * k) ∧
    (∀ j, j < i → rdW st (outPtr + 8 * j) = rdW s (sb + OFF_S3_VOUT + 8 * j)) ∧
    st.getReg .x5 = BitVec.ofNat 64 i ∧
    st.getReg .x18 = BitVec.ofNat 64 k ∧ st.getReg .x19 = BitVec.ofNat 64 outPtr ∧
    st.getReg .x21 = BitVec.ofNat 64 (sb + OFF_S3_VOUT) ∧
    (∀ r, IsBabaiSaved r → st.getReg r = s.getReg r)
  obtain ⟨sk, rk, hInvk⟩ :=
    loop_iter_le (regions := regions) (image := image) (Inv := Inv) (cSt := 7) (cCy := 7) k
      (fun i hi st ⟨hpci, hmoi, hdonei, hx5i, hx18i, hx19i, hx21i, hsavi⟩ => by
        have hpc90 : st.pc = pcAt (base + 90) := by simpa only [hi, ↓reduceIte] using hpci
        obtain ⟨t1, rt1, hpc1, hm1, hx6_1, hr1⟩ :=
          step_slli_ex (regions := regions) (fetch_of_slice h.drv (k := 90) (by decide) hpc90) hpc90 (by decide)
        obtain ⟨t2, rt2, hpc2, hm2, hx7_2, hr2⟩ :=
          step_add_ex (regions := regions) (fetch_of_slice h.drv (k := 91) (by decide) hpc1) hpc1 (by decide)
        have hx6_1eq : t1.getReg .x6 = BitVec.ofNat 64 (8 * i) := by
          rw [hx6_1, hx5i]; exact slli3_eq_mul8 (by omega)
        have haddrV : t2.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (sb + OFF_S3_VOUT + 8 * i) := by
          rw [sext12_zero, BitVec.add_zero, hx7_2, hr1 .x21 (by decide), hx21i, hx6_1eq, bv64_add]
        obtain ⟨t3, rt3, hpc3, hm3, hx14_3, hr3⟩ :=
          step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 92) (by decide) hpc2)
            hpc2 hvBuf hi haddrV (by decide)
        obtain ⟨t4, rt4, hpc4, hm4, hx7_4, hr4⟩ :=
          step_add_ex (regions := regions) (fetch_of_slice h.drv (k := 93) (by decide) hpc3) hpc3 (by decide)
        have haddrO : t4.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (outPtr + 8 * i) := by
          rw [sext12_zero, BitVec.add_zero, hx7_4, hr3 .x19 (by decide), hr2 .x19 (by decide),
              hr1 .x19 (by decide), hx19i, hr3 .x6 (by decide), hr2 .x6 (by decide), hx6_1eq, bv64_add]
        obtain ⟨t5, rt5, hpc5, hrd5, hoth5, hr5⟩ :=
          step_sd_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 94) (by decide) hpc4)
            hpc4 houtBuf hi haddrO
        obtain ⟨t6, rt6, hpc6, hm6, hx5_6, hr6⟩ :=
          step_addi_ex (regions := regions) (fetch_of_slice h.drv (k := 95) (by decide) hpc5) hpc5 (by decide)
        have r16 := ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6
        have hm4st : t4.mem = st.mem := hm4.trans (hm3.trans (hm2.trans hm1))
        have hval : rdW t6 (outPtr + 8 * i) = rdW s (sb + OFF_S3_VOUT + 8 * i) := by
          have : rdW t6 (outPtr + 8 * i) = rdW t5 (outPtr + 8 * i) := by unfold rdW MachineState.getMem; rw [hm6]
          rw [this, hrd5, hr4 .x14 (by decide), hx14_3]; unfold rdW MachineState.getMem; rw [hm2, hm1]
          exact hmoi (sb + OFF_S3_VOUT + 8 * i) (by omega) (by unfold OFF_S3_VOUT; omega)
        have hoth6 : ∀ a, a < 2 ^ 64 → a ≠ outPtr + 8 * i → rdW t6 a = rdW st a := fun a ha hne => by
          have : rdW t6 a = rdW t5 a := by unfold rdW MachineState.getMem; rw [hm6]
          rw [this, hoth5 a ha hne]; unfold rdW MachineState.getMem; rw [hm4st]
        have hmo6 : MemOnlyIn s t6 outPtr (outPtr + 8 * k) :=
          hmoi.trans fun a ha hd => hoth6 a ha (by omega)
        have hdone6 : ∀ j, j < i + 1 → rdW t6 (outPtr + 8 * j) = rdW s (sb + OFF_S3_VOUT + 8 * j) := fun j hj => by
          by_cases hji : j = i
          · subst hji; exact hval
          · rw [hoth6 (outPtr + 8 * j) (by omega) (by omega)]; exact hdonei j (by omega)
        have hx5_6eq : t6.getReg .x5 = BitVec.ofNat 64 (i + 1) := by
          rw [hx5_6, hr5 .x5, hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide),
              hr1 .x5 (by decide), hx5i, bv64_add_sext12_nat (by decide)]
        have hsav6 : ∀ r, IsBabaiSaved r → t6.getReg r = s.getReg r := fun r hr => by
          have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x14 := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl <;> decide
          exact (hr6 r hne.1).trans ((hr5 r).trans ((hr4 r hne.2.2.1).trans ((hr3 r hne.2.2.2).trans
            ((hr2 r hne.2.2.1).trans ((hr1 r hne.2.1).trans (hsavi r hr))))))
        have hx18_6 : t6.getReg .x18 = BitVec.ofNat 64 k := (hsav6 .x18 (by decide)).trans hx18
        by_cases hnext : i + 1 < k
        · obtain ⟨t7, rt7, hpc7, hm7, hr7⟩ :=
            step_bltu_taken_ex (regions := regions) (fetch_of_slice h.drv (k := 96) (by decide) hpc6) hpc6
              (by rw [hx5_6eq, hx18_6, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hnext)
              (pcAt_br base (by omega) (by decide) (by decide))
          exact ⟨t7, GuardedRunsLe.of_exact (r16.thenDo rt7),
            by simp only [hnext, ↓reduceIte]; exact hpc7,
            hmo6.trans (MemOnlyIn.of_mem_eq hm7 _ _),
            fun j hj => by unfold rdW MachineState.getMem; rw [hm7]; exact hdone6 j hj,
            (hr7 .x5).trans hx5_6eq, (hr7 .x18).trans hx18_6,
            (hr7 .x19).trans ((hsav6 .x19 (by decide)).trans hx19),
            (hr7 .x21).trans ((hsav6 .x21 (by decide)).trans hx21),
            fun r hr => (hr7 r).trans (hsav6 r hr)⟩
        · obtain ⟨t7, rt7, hpc7, hm7, hr7⟩ :=
            step_bltu_nt_ex (regions := regions) (fetch_of_slice h.drv (k := 96) (by decide) hpc6) hpc6
              (by rw [hx5_6eq, hx18_6, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          exact ⟨t7, GuardedRunsLe.of_exact (r16.thenDo rt7),
            by simp only [hnext, ↓reduceIte]; exact hpc7,
            hmo6.trans (MemOnlyIn.of_mem_eq hm7 _ _),
            fun j hj => by unfold rdW MachineState.getMem; rw [hm7]; exact hdone6 j hj,
            (hr7 .x5).trans hx5_6eq, (hr7 .x18).trans hx18_6,
            (hr7 .x19).trans ((hsav6 .x19 (by decide)).trans hx19),
            (hr7 .x21).trans ((hsav6 .x21 (by decide)).trans hx21),
            fun r hr => (hr7 r).trans (hsav6 r hr)⟩)
      ⟨by simp only [show 0 < k by omega, ↓reduceIte]; exact hpc0,
       MemOnlyIn.of_mem_eq hm0 _ _, fun _ hj => absurd hj (Nat.not_lt_zero _),
       by rw [hx5_0, sext12_zero], (hru0 .x18 (by decide)).trans hx18,
       (hru0 .x19 (by decide)).trans hx19, (hru0 .x21 (by decide)).trans hx21,
       fun r hr => hru0 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
         rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)⟩
  rcases hInvk with ⟨hpck, hmok, hdonek, _, _, _, _, hsavk⟩
  have hpc97 : sk.pc = pcAt (base + 97) := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpck
  obtain ⟨e1, re1, hpce1, hme1, hx10_1, hre1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice h.drv (k := 97) (by decide) hpc97) hpc97 (by decide)
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice h.drv (k := 98) (by decide) hpce1) hpce1
      (pcAt_jl base (by omega) (by decide) (by decide))
  refine ⟨sf, (((GuardedRunsLe.of_exact ru0).thenDo rk).thenDo (GuardedRunsLe.of_exact (re1.thenDo rf))).mono
      (by omega) (by omega),
    hpcf, by rw [hrf .x10, hx10_1, sext12_ofNat (by decide)],
    hmok.trans (MemOnlyIn.of_mem_eq (hmf.trans hme1) _ _),
    fun i hi => by unfold rdW MachineState.getMem; rw [hmf, hme1]; exact hdonek i hi,
    fun r hr => (hrf r).trans ((hre1 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hsavk r hr))⟩

/-- Pure exact range-check lemma for `[53..72]` of `step3DriverCode`:
for `p > 0` and `S : Int`, `∃ v : BitVec 64, (p : Int) * v.toInt = S` iff
`(p ∣ S.natAbs) ∧ (S.natAbs / p < 2^64) ∧ (if S < 0 then S.natAbs / p ≤ 2^63 else S.natAbs / p < 2^63)`! -/
theorem step3_div_range_iff {p : Nat} (hp : 0 < p) (S : Int) :
    (∃ v : BitVec 64, (p : Int) * v.toInt = S) ↔
      (S.natAbs % p = 0 ∧
       S.natAbs / p < 2 ^ 64 ∧
       (if S < 0 then S.natAbs / p ≤ 2 ^ 63 else S.natAbs / p < 2 ^ 63)) := by
  constructor
  · rintro ⟨v, hv⟩
    have hvlo := v.le_toInt; have hvhi := v.toInt_lt
    have habs : S.natAbs = p * v.toInt.natAbs := by
      rw [← hv, Int.natAbs_mul, Int.natAbs_natCast]
    have hmod : S.natAbs % p = 0 := by rw [habs, Nat.mul_mod_right]
    have hdiv : S.natAbs / p = v.toInt.natAbs := by rw [habs, Nat.mul_div_cancel_left _ hp]
    refine ⟨hmod, by rw [hdiv]; omega, ?_⟩
    rw [hdiv]
    by_cases hneg : S < 0
    · simp only [hneg, ↓reduceIte]; omega
    · simp only [hneg, ↓reduceIte]
      have hv0 : 0 ≤ v.toInt := by nlinarith
      omega
  · rintro ⟨hmod, hlt64, hrng⟩
    have hdvd : p * (S.natAbs / p) = S.natAbs := by
      have := Nat.div_add_mod S.natAbs p; omega
    by_cases hneg : S < 0
    · simp only [hneg, ↓reduceIte] at hrng
      have hnz : S.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
      have hpos : 0 < S.natAbs / p := by
        by_contra h0; have hz : S.natAbs / p = 0 := Nat.eq_zero_of_not_pos h0
        rw [hz, Nat.mul_zero] at hdvd; exact hnz hdvd.symm
      refine ⟨0#64 - BitVec.ofNat 64 (S.natAbs / p), ?_⟩
      have hneg_toInt : (0#64 - BitVec.ofNat 64 (S.natAbs / p)).toInt = -((S.natAbs / p : Nat) : Int) := by
        rw [bv64_toInt_eq, BitVec.toNat_sub, show (0#64).toNat = 0 from rfl, bv64_toNat_eq hlt64, Nat.add_zero]
        have hsub : (2 ^ 64 - S.natAbs / p) % 2 ^ 64 = 2 ^ 64 - S.natAbs / p := Nat.mod_eq_of_lt (by omega)
        have hge : ¬(2 ^ 64 - S.natAbs / p < 2 ^ 63) := by omega
        rw [hsub]; simp only [hge, ↓reduceIte]; omega
      rw [hneg_toInt]
      have hS : S = -((S.natAbs : Nat) : Int) := by omega
      conv_rhs => rw [hS, ← hdvd]
      push_cast; ring
    · simp only [hneg, ↓reduceIte] at hrng
      refine ⟨BitVec.ofNat 64 (S.natAbs / p), ?_⟩
      have hpos_toInt : (BitVec.ofNat 64 (S.natAbs / p)).toInt = ((S.natAbs / p : Nat) : Int) := by
        rw [bv64_toInt_eq, bv64_toNat_eq hlt64]; simp only [hrng, ↓reduceIte]
      rw [hpos_toInt]; omega

private theorem bv64_or_eq_zero_iff (a b : BitVec 64) :
    a ||| b = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h; constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro bit _
    · have := congrArg (fun x : BitVec 64 => x.getLsbD bit) h
      rw [BitVec.getLsbD_or, BitVec.getLsbD_zero] at this
      cases h1 : a.getLsbD bit <;> simp only [h1, Bool.true_or, Bool.false_or] at this ⊢
      · exact BitVec.getLsbD_zero.symm
      · cases this
    · have := congrArg (fun x : BitVec 64 => x.getLsbD bit) h
      rw [BitVec.getLsbD_or, BitVec.getLsbD_zero] at this
      cases h2 : b.getLsbD bit <;> simp only [h2, Bool.or_true, Bool.or_false] at this ⊢
      · exact BitVec.getLsbD_zero.symm
      · cases this
  · rintro ⟨rfl, rfl⟩; decide

private theorem getU_six_eq (s : State) (a : Nat) :
    getU s a 6 = (rdW s a).toNat + (rdW s (a + 8)).toNat * 2 ^ 64 +
      (rdW s (a + 16)).toNat * 2 ^ 128 + (rdW s (a + 24)).toNat * 2 ^ 192 +
      (rdW s (a + 32)).toNat * 2 ^ 256 + (rdW s (a + 40)).toNat * 2 ^ 320 := by
  rw [getU_succ, getU_succ, getU_succ, getU_succ, getU_succ, getU_succ, getU_zero, Nat.zero_add]
  simp only [Nat.mul_zero, Nat.add_zero, pow_zero, Nat.mul_one,
    show 8 * 1 = 8 by decide, show 8 * 2 = 16 by decide, show 8 * 3 = 24 by decide,
    show 8 * 4 = 32 by decide, show 8 * 5 = 40 by decide,
    show 64 * 1 = 64 by decide, show 64 * 2 = 128 by decide, show 64 * 3 = 192 by decide,
    show 64 * 4 = 256 by decide, show 64 * 5 = 320 by decide]

private theorem getU_six_hi_zero_iff (s : State) (a : Nat) :
    ((((rdW s (a + 8) ||| rdW s (a + 16)) ||| rdW s (a + 24)) ||| rdW s (a + 32)) ||| rdW s (a + 40)) = 0#64 ↔
      getU s a 6 < 2 ^ 64 := by
  rw [bv64_or_eq_zero_iff, bv64_or_eq_zero_iff, bv64_or_eq_zero_iff, bv64_or_eq_zero_iff, getU_six_eq]
  have hzeroOf : ∀ (x e : Nat), 64 ≤ e → x * 2 ^ e < 2 ^ 64 → x = 0 := fun x e he hxl => by
    by_contra hnz
    have h1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hnz
    have hp : 2 ^ 64 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
    have hm : 2 ^ 64 ≤ x * 2 ^ e := le_trans hp (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ e) h1)
    exact Nat.not_lt.mpr hm hxl
  have h0lt := (rdW s a).isLt
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩; rw [h1, h2, h3, h4, h5]
    simp only [show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero]; exact h0lt
  · intro hlt
    have hz1 := hzeroOf _ 64 (le_refl _) (lt_of_le_of_lt (le_trans (le_trans (le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) hlt)
    have hz2 := hzeroOf _ 128 (by decide) (lt_of_le_of_lt (le_trans (le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) hlt)
    have hz3 := hzeroOf _ 192 (by decide) (lt_of_le_of_lt (le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) hlt)
    have hz4 := hzeroOf _ 256 (by decide) (lt_of_le_of_lt (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hlt)
    have hz5 := hzeroOf _ 320 (by decide) (lt_of_le_of_lt (Nat.le_add_left _ _) hlt)
    exact ⟨⟨⟨⟨BitVec.eq_of_toNat_eq hz1, BitVec.eq_of_toNat_eq hz2⟩,
              BitVec.eq_of_toNat_eq hz3⟩, BitVec.eq_of_toNat_eq hz4⟩,
            BitVec.eq_of_toNat_eq hz5⟩

private theorem getU_six_eq_lo_of_lt (s : State) (a : Nat) (hlt : getU s a 6 < 2 ^ 64) :
    (rdW s a).toNat = getU s a 6 := by
  have hhi := (getU_six_hi_zero_iff s a).mpr hlt
  rw [bv64_or_eq_zero_iff, bv64_or_eq_zero_iff, bv64_or_eq_zero_iff, bv64_or_eq_zero_iff] at hhi
  rcases hhi with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  rw [getU_six_eq, h1, h2, h3, h4, h5, show (0#64).toNat = 0 from rfl]
  simp only [Nat.zero_mul, Nat.add_zero]

private theorem s3_off_bounds :
    OFF_S3_VOUT = OFF_STEP3_SCRATCH ∧
    OFF_S3_ACC = OFF_STEP3_SCRATCH + 768 ∧
    OFF_S3_Q = OFF_STEP3_SCRATCH + 832 ∧
    OFF_S3_REM = OFF_STEP3_SCRATCH + 896 ∧
    OFF_S3_SAVE = OFF_STEP3_SCRATCH + 1024 ∧
    OFF_STEP3_SCRATCH + 0x500 ≤ OFF_VEC_SCRATCH_END ∧
    OFF_PSI_ARR + 2080 ≤ OFF_STEP3_SCRATCH ∧
    OFF_P_LIMBS + 32 ≤ OFF_STEP3_SCRATCH ∧
    OFF_T_SQ + 16 ≤ OFF_STEP3_SCRATCH ∧
    S3_OFF_DOT + 26 ≤ 304 := by decide

private theorem div_pos_of_dvd_neg {S : Int} {p : Nat} (hneg : S < 0) (hrem : S.natAbs % p = 0) :
    0 < S.natAbs / p := by
  have h1 := Nat.div_add_mod S.natAbs p; rw [hrem, Nat.add_zero] at h1
  have hna : 0 < S.natAbs := Int.natAbs_pos.mpr (by omega)
  by_contra h0; have hz : S.natAbs / p = 0 := Nat.eq_zero_of_not_pos h0; rw [hz, Nat.mul_zero] at h1; omega

private theorem bv64_srli63_sub1_eq {q : BitVec 64} {n : Nat}
    (hq : q.toNat = n) (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    (q + signExtend12 (BitVec.ofInt 12 (-1))) >>> (63 : BitVec 6).toNat =
      if n ≤ 2 ^ 63 then 0#64 else 1#64 := by
  have hsub : q + signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (n - 1) := by
    rw [show q = BitVec.ofNat 64 n from BitVec.eq_of_toNat_eq (by rw [hq, bv64_toNat_eq hlt])]
    exact bv64_sub_one hpos hlt
  rw [hsub]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv64_toNat_eq (by omega), show (63 : BitVec 6).toNat = 63 from rfl, Nat.shiftRight_eq_div_pow]
  by_cases hle : n ≤ 2 ^ 63
  · simp only [hle, ↓reduceIte, show (0#64).toNat = 0 from rfl]; omega
  · simp only [hle, ↓reduceIte, show (1#64).toNat = 1 from rfl]; omega

private theorem bv64_neg_toInt_of_pos_le {q : BitVec 64} {n : Nat}
    (hq : q.toNat = n) (hpos : 0 < n) (hle : n ≤ 2 ^ 63) :
    (0#64 - q).toInt = -(n : Int) := by
  rw [bv64_toInt_eq, BitVec.toNat_sub, show (0#64).toNat = 0 from rfl, Nat.add_zero, hq]
  have hsub : (2 ^ 64 - n) % 2 ^ 64 = 2 ^ 64 - n := Nat.mod_eq_of_lt (by omega)
  have hge : ¬(2 ^ 64 - n < 2 ^ 63) := by omega
  rw [hsub]; simp only [hge, ↓reduceIte]; omega

private theorem bv64_srli63_eq {q : BitVec 64} {n : Nat} (hq : q.toNat = n) (_hlt : n < 2 ^ 64) :
    q >>> (63 : BitVec 6).toNat = if n < 2 ^ 63 then 0#64 else 1#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, hq, show (63 : BitVec 6).toNat = 63 from rfl, Nat.shiftRight_eq_div_pow]
  by_cases hlt' : n < 2 ^ 63
  · simp only [hlt', ↓reduceIte, show (0#64).toNat = 0 from rfl]; omega
  · simp only [hlt', ↓reduceIte, show (1#64).toNat = 1 from rfl]; omega

private theorem int_mul_div_of_neg {S : Int} {p : Nat} (hneg : S < 0) (hrem : S.natAbs % p = 0) :
    (p : Int) * -((S.natAbs / p : Nat) : Int) = S := by
  have hdvdI : (p : Int) * ((S.natAbs / p : Nat) : Int) = (S.natAbs : Int) := by
    exact_mod_cast (show p * (S.natAbs / p) = S.natAbs by have h1 := Nat.div_add_mod S.natAbs p; omega)
  rw [mul_neg, hdvdI]; omega

private theorem int_mul_div_of_nonneg {S : Int} {p : Nat} (hnn : ¬S < 0) (hrem : S.natAbs % p = 0) :
    (p : Int) * ((S.natAbs / p : Nat) : Int) = S := by
  have hdvdI : (p : Int) * ((S.natAbs / p : Nat) : Int) = (S.natAbs : Int) := by
    exact_mod_cast (show p * (S.natAbs / p) = S.natAbs by have h1 := Nat.div_add_mod S.natAbs p; omega)
  rw [hdvdI]; omega

/-- Helper: reconstruct one coordinate `i` (`[38..77]`), either jumping to `base + 99` (fail)
or advancing `i → i + 1` with `rdW st' (sb + OFF_S3_VOUT + 8 * i)` certified by `step3CoordValid`! -/
private theorem s3_reconCoord_step {regions : MemoryRegions} {image : Image}
    {base sb wPtr k m i : Nat} {s st : State}
    (h : Step3Slices image base)
    (hVoutBuf : BufOk regions image (sb + OFF_S3_VOUT) 65 true)
    (hAccBuf : BufOk regions image (sb + OFF_S3_ACC) 6 true)
    (hQBuf : BufOk regions image (sb + OFF_S3_Q) 6 true)
    (hRemBuf : BufOk regions image (sb + OFF_S3_REM) 5 true)
    (hpBuf : BufOk regions image (sb + OFF_P_LIMBS) 4 false)
    (hwBuf : BufOk regions image wPtr m false)
    (hPB0Buf : ∀ j, j < m → BufOk regions image (sb + OFF_PB0 + 32 * (j * k + i)) 4 false)
    (hdisjWS3 : sb + OFF_STEP3_SCRATCH + 0x500 ≤ wPtr ∨ wPtr + 8 * m ≤ sb + OFF_STEP3_SCRATCH)
    (hsbEnd : sb + OFF_VEC_SCRATCH_END < 2 ^ 64)
    (hcodeEnd : 0x1000 + 4 * (base + 304) < 2 ^ 64)
    (hpPos : 0 < getU s (sb + OFF_P_LIMBS) 4)
    (hm1 : 1 ≤ m) (hm65 : m ≤ 65) (hk65 : k ≤ 65) (hi : i < k)
    (hFrame : MemOnlyIn s st (sb + OFF_STEP3_SCRATCH) (sb + OFF_STEP3_SCRATCH + 0x500))
    (hpc : st.pc = pcAt (base + 38))
    (hx8 : st.getReg .x8 = BitVec.ofNat 64 wPtr)
    (hx9 : st.getReg .x9 = BitVec.ofNat 64 m)
    (hx18 : st.getReg .x18 = BitVec.ofNat 64 k)
    (hx20 : st.getReg .x20 = BitVec.ofNat 64 (sb + OFF_P_LIMBS))
    (hx21 : st.getReg .x21 = BitVec.ofNat 64 (sb + OFF_S3_VOUT))
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 i)
    (hx27 : st.getReg .x27 = BitVec.ofNat 64 sb) :
    let S := stridedDotS4 s (sb + OFF_PB0 + 32 * i) (32 * k) wPtr m
    let p := getU s (sb + OFF_P_LIMBS) 4
    ∃ st' : State, GuardedRunsLe regions image st st' (162 * m + 66200) (162 * m + 66200) ∧
      MemOnlyIn st st' (sb + OFF_STEP3_SCRATCH) (sb + OFF_S3_SAVE) ∧
      (∀ j, j < i → rdW st' (sb + OFF_S3_VOUT + 8 * j) = rdW st (sb + OFF_S3_VOUT + 8 * j)) ∧
      (∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → r ≠ .x26 →
        st'.getReg r = st.getReg r) ∧
      (if ∃ v : BitVec 64, (p : Int) * v.toInt = S then
          st'.pc = (if i + 1 < k then pcAt (base + 38) else pcAt (base + 78)) ∧
          st'.getReg .x24 = BitVec.ofNat 64 (i + 1) ∧
          step3CoordValid s sb wPtr k m i (rdW st' (sb + OFF_S3_VOUT + 8 * i))
       else
          st'.pc = pcAt (base + 99)) := by
  -- 1. Compute `s6 = sb + OFF_PB0 + 32 * i`, `s7 = 32 * k`, call `step3DotHelperCode` [38..43]
  obtain ⟨t1, rt1, hpc1, hm1t, hx5_1, hr1⟩ :=
    step_lui_ex (regions := regions) (fetch_of_slice h.drv (k := 38) (by decide) hpc) hpc (by decide)
  obtain ⟨t2, rt2, hpc2, hm2t, hx5_2, hr2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice h.drv (k := 39) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨t3, rt3, hpc3, hm3t, hx6_3, hr3⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice h.drv (k := 40) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨t4, rt4, hpc4, hm4t, hx22_4, hr4⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice h.drv (k := 41) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨t5, rt5, hpc5, hm5t, hx23_5, hr5⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice h.drv (k := 42) (by decide) hpc4) hpc4 (by decide)
  have hpcDot : pcAt (base + 43) + signExtend21 (relJalOff 43 S3_OFF_DOT) = pcAt (base + S3_OFF_DOT) :=
    pcAt_jl base rfl (by decide) (by decide)
  obtain ⟨t6, rt6, hpc6, hm6t, hx26_6, hr6⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice h.drv (k := 43) (by decide) hpc5) hpc5 hpcDot (by decide)
  have r16 := ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6
  have hm6st : t6.mem = st.mem := hm6t.trans (hm5t.trans (hm4t.trans (hm3t.trans (hm2t.trans hm1t))))
  have hoth6 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x26 → t6.getReg r = st.getReg r := fun r hr =>
    (hr6 r hr.2.2.2.2).trans ((hr5 r hr.2.2.2.1).trans ((hr4 r hr.2.2.1).trans
      ((hr3 r hr.2.1).trans ((hr2 r hr.1).trans (hr1 r hr.1)))))
  have hx22_6 : t6.getReg .x22 = BitVec.ofNat 64 (sb + OFF_PB0 + 32 * i) := by
    rw [hr6 .x22 (by decide), hr5 .x22 (by decide), hx22_4, hr3 .x5 (by decide), hx5_2,
        hr1 .x27 (by decide), hx27, hx5_1,
        show ((BitVec.ofNat 20 0x001).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 OFF_PB0 by decide,
        bv64_add, hx6_3, hr2 .x24 (by decide), hr1 .x24 (by decide), hx24]
    have hsh : (BitVec.ofNat 64 i <<< (5 : BitVec 6).toNat) = BitVec.ofNat 64 (32 * i) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
          show (5 : BitVec 6).toNat = 5 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hsh, bv64_add]
  have hx23_6 : t6.getReg .x23 = BitVec.ofNat 64 (32 * k) := by
    rw [hr6 .x23 (by decide), hx23_5, hr4 .x18 (by decide), hr3 .x18 (by decide),
        hr2 .x18 (by decide), hr1 .x18 (by decide), hx18]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        show (5 : BitVec 6).toNat = 5 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have hOff := s3_off_bounds
  have hPB0_step : ∀ j, j < m → (sb + OFF_PB0 + 32 * i) + j * (32 * k) = sb + OFF_PB0 + 32 * (j * k + i) :=
    fun j _ => by ring
  obtain ⟨t7, rt7, hpc7, hmo7, hdot7, hsav7⟩ :=
    s3_dotHelper_spec (regions := regions) h hAccBuf hwBuf
      (fun j hj => by rw [hPB0_step j hj]; exact hPB0Buf j hj)
      (fun j hj => by rw [hPB0_step j hj]; unfold OFF_S3_ACC OFF_STEP3_SCRATCH OFF_PB0
                      have : j * k + i ≤ 65 * 65 := by nlinarith
                      omega)
      (hdisjWS3.elim (fun h1 => Or.inl (by omega)) (fun h2 => Or.inr (by omega)))
      hm1 hm65 (by omega) (by omega) hpc6
      ((hoth6 .x8 (by decide)).trans hx8) ((hoth6 .x9 (by decide)).trans hx9)
      ((hoth6 .x21 (by decide)).trans hx21) hx22_6 hx23_6 hx26_6
  -- Show `stridedDotS4 t6 ... = stridedDotS4 s ...`
  have hS_eq : stridedDotS4 t6 (sb + OFF_PB0 + 32 * i) (32 * k) wPtr m =
      stridedDotS4 s (sb + OFF_PB0 + 32 * i) (32 * k) wPtr m := by
    have hgen : ∀ n, n ≤ m →
        stridedDotS4 t6 (sb + OFF_PB0 + 32 * i) (32 * k) wPtr n =
        stridedDotS4 s (sb + OFF_PB0 + 32 * i) (32 * k) wPtr n := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj; unfold stridedDotS4; rw [ih (by omega)]
        have hwEq : rdW t6 (wPtr + 8 * j) = rdW s (wPtr + 8 * j) := by
          unfold rdW MachineState.getMem; rw [hm6st]
          have := hwBuf.lt_pow64; exact hFrame (wPtr + 8 * j) (by omega) (by omega)
        have hxEq : getS t6 (sb + OFF_PB0 + 32 * i + j * (32 * k)) 4 =
            getS s (sb + OFF_PB0 + 32 * i + j * (32 * k)) 4 :=
          getS_congr fun q hq => by
            unfold rdW MachineState.getMem; rw [hm6st]
            rw [hPB0_step j (by omega)]
            have : j * k + i ≤ 65 * 65 := by nlinarith
            exact hFrame _ (by unfold OFF_PB0 OFF_VEC_SCRATCH_END at *; omega)
              (by unfold OFF_PB0 OFF_STEP3_SCRATCH; omega)
        rw [hwEq, hxEq]
    exact hgen m (le_refl _)
  rw [hS_eq] at hdot7
  set S := stridedDotS4 s (sb + OFF_PB0 + 32 * i) (32 * k) wPtr m
  set p := getU s (sb + OFF_P_LIMBS) 4
  -- 2. Call `abs6LimbCode` [44..46] and `udivrem6x4Code` [47..51]
  obtain ⟨a1, ra1, hpca1, hma1, hx10_a1, hra1⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice h.drv (k := 44) (by decide) hpc7) hpc7 (by decide)
  have hpcAbs : pcAt (base + 45) + signExtend21 (relJalOff 45 S3_OFF_ABS6) = pcAt (base + S3_OFF_ABS6) :=
    pcAt_jl base rfl (by decide) (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx1_a2, hra2⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice h.drv (k := 45) (by decide) hpca1) hpca1 hpcAbs (by decide)
  obtain ⟨a3, ra3, hpca3, hmo_a3, hsav_a3, habs_a3, hsgn_a3⟩ :=
    abs6Limb_spec (regions := regions) h.abs hAccBuf (by omega) hpca2 hx1_a2
      (by rw [hra2 .x10 (by decide), hx10_a1, hsav7 .x21 (by decide) (by decide) (by decide) (by decide),
              hoth6 .x21 (by decide), hx21, bv64_add_sext12_nat (by decide)]; congr 1)
  have hgetS_a2 : getS a2 (sb + OFF_S3_ACC) 6 = S :=
    (getS_congr fun q _ => by unfold rdW MachineState.getMem; rw [hma2, hma1]).trans hdot7
  rw [hgetS_a2] at habs_a3 hsgn_a3
  obtain ⟨d0, rd0, hpcd0, hmd0, hx25_d0, hrd0⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice h.drv (k := 46) (by decide) hpca3) hpca3 (by decide)
  obtain ⟨d1, rd1, hpcd1, hmd1, hx10_d1, hrd1⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice h.drv (k := 47) (by decide) hpcd0) hpcd0 (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx11_d2, hrd2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice h.drv (k := 48) (by decide) hpcd1) hpcd1 (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx12_d3, hrd3⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice h.drv (k := 49) (by decide) hpcd2) hpcd2 (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx13_d4, hrd4⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice h.drv (k := 50) (by decide) hpcd3) hpcd3 (by decide)
  have hpcDiv : pcAt (base + 51) + signExtend21 (relJalOff 51 S3_OFF_UDIV) = pcAt (base + S3_OFF_UDIV) :=
    pcAt_jl base rfl (by decide) (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hx1_d5, hrd5⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice h.drv (k := 51) (by decide) hpcd4) hpcd4 hpcDiv (by decide)
  have rd05 := ((((rd0.thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5
  have hmd5_a3 : d5.mem = a3.mem := hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans hmd0))))
  have hoth_d5 : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x25 → d5.getReg r = a3.getReg r := fun r hr h1 h25 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrd5 r h1).trans ((hrd4 r hne.2.2.2).trans ((hrd3 r hne.2.2.1).trans
      ((hrd2 r hne.2.1).trans ((hrd1 r hne.1).trans (hrd0 r h25)))))
  have hsav_a3_st : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x22 → r ≠ .x23 → r ≠ .x25 → r ≠ .x26 →
      a3.getReg r = st.getReg r := fun r hr h1 h22 h23 h25 h26 => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hsav_a3 r hr).trans ((hra2 r h1).trans ((hra1 r hne.2.2).trans
      ((hsav7 r hr h1 h22 h25).trans (hoth6 r ⟨hne.1, hne.2.1, h22, h23, h26⟩))))
  have hmo_d5 : MemOnlyIn st d5 (sb + OFF_S3_ACC) (sb + OFF_S3_ACC + 48) :=
    (MemOnlyIn.of_mem_eq hm6st _ _).trans (hmo7.trans ((MemOnlyIn.of_mem_eq (hma2.trans hma1) _ _).trans
      (hmo_a3.trans (MemOnlyIn.of_mem_eq hmd5_a3 _ _))))
  have hp_d5 : getU d5 (sb + OFF_P_LIMBS) 4 = p := getU_congr fun q hq => by
    rw [hmo_d5 (sb + OFF_P_LIMBS + 8 * q) (by unfold OFF_P_LIMBS OFF_VEC_SCRATCH_END at *; omega)
      (by unfold OFF_P_LIMBS OFF_S3_ACC OFF_STEP3_SCRATCH; omega)]
    exact hFrame (sb + OFF_P_LIMBS + 8 * q) (by unfold OFF_P_LIMBS OFF_VEC_SCRATCH_END at *; omega)
      (by unfold OFF_P_LIMBS OFF_STEP3_SCRATCH; omega)
  have hnum_d5 : getU d5 (sb + OFF_S3_ACC) 6 = S.natAbs :=
    (getU_congr fun q _ => by unfold rdW MachineState.getMem; rw [hmd5_a3]).trans habs_a3
  obtain ⟨d6, rd6, hpcd6, hoth_d6, hsav_d6, hdivEq, hremLt, hx10_d6⟩ :=
    udivrem6x4_spec (regions := regions) h.div hAccBuf.toRead hpBuf hQBuf hRemBuf
      (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (by rw [hp_d5]; exact hpPos) (by omega) hpcd5 hx1_d5
      (by rw [hrd5 .x10 (by decide), hrd4 .x10 (by decide), hrd3 .x10 (by decide), hrd2 .x10 (by decide),
              hx10_d1, hrd0 .x21 (by decide), hsav_a3_st .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hx21, bv64_add_sext12_nat (by decide)]; congr 1)
      (by rw [hrd5 .x11 (by decide), hrd4 .x11 (by decide), hrd3 .x11 (by decide), hx11_d2,
              hrd1 .x20 (by decide), hrd0 .x20 (by decide),
              hsav_a3_st .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx20])
      (by rw [hrd5 .x12 (by decide), hrd4 .x12 (by decide), hx12_d3, hrd2 .x21 (by decide),
              hrd1 .x21 (by decide), hrd0 .x21 (by decide),
              hsav_a3_st .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hx21, bv64_add_sext12_nat (by decide)]; congr 1)
      (by rw [hrd5 .x13 (by decide), hx13_d4, hrd3 .x21 (by decide), hrd2 .x21 (by decide),
              hrd1 .x21 (by decide), hrd0 .x21 (by decide),
              hsav_a3_st .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hx21, bv64_add_sext12_nat (by decide)]; congr 1)
  rw [hp_d5] at hdivEq hremLt
  rw [hnum_d5] at hdivEq
  have hqVal : getU d6 (sb + OFF_S3_Q) 6 = S.natAbs / p ∧ getU d6 (sb + OFF_S3_REM) 5 = S.natAbs % p := by
    have h1 := Nat.div_add_mod S.natAbs p
    have hqE : getU d6 (sb + OFF_S3_Q) 6 = S.natAbs / p := by
      have : (getU d6 (sb + OFF_S3_Q) 6 * p + getU d6 (sb + OFF_S3_REM) 5) / p =
          getU d6 (sb + OFF_S3_Q) 6 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hpPos, Nat.div_eq_of_lt hremLt, Nat.zero_add]
      rw [← this, hdivEq]
    exact ⟨hqE, by rw [hqE] at hdivEq; rw [Nat.mul_comm] at h1; omega⟩
  have hmo_d6 : MemOnlyIn st d6 (sb + OFF_S3_ACC) (sb + OFF_S3_SAVE) := fun a ha hdisj => by
    rw [hoth_d6 a ha (by omega) (by omega)]
    exact hmo_d5 a ha (by omega)
  have hsav_d6_st : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x22 → r ≠ .x23 → r ≠ .x25 → r ≠ .x26 →
      d6.getReg r = st.getReg r := fun r hr h1 h22 h23 h25 h26 =>
    (hsav_d6 r hr).trans ((hoth_d5 r hr h1 h25).trans (hsav_a3_st r hr h1 h22 h23 h25 h26))
  have hx25_d6 : d6.getReg .x25 = if S < 0 then 1#64 else 0#64 := by
    rw [hsav_d6 .x25 (by decide), hrd5 .x25 (by decide), hrd4 .x25 (by decide), hrd3 .x25 (by decide),
        hrd2 .x25 (by decide), hrd1 .x25 (by decide), hx25_d0, hsgn_a3]
  have rTo52 : GuardedRunsLe regions image st d6 (162 * m + 66100) (162 * m + 66100) :=
    (((((GuardedRunsLe.of_exact r16).thenDo rt7).thenDo
      ((GuardedRunsLe.of_exact (ra1.thenDo ra2)).thenDo ra3)).thenDo
      (GuardedRunsLe.of_exact rd05)).thenDo rd6).mono (by omega) (by omega)
  -- 3. Check `rem == 0` [52], `q[1..5] == 0` [53..63], signed range [64..72], store & loop [73..77]
  dsimp only
  simp only [step3_div_range_iff hpPos S]
  by_cases hrem0 : S.natAbs % p = 0
  · have hx10_one : d6.getReg .x10 = 1#64 := by rw [hx10_d6, hqVal.2]; simp only [hrem0, ↓reduceIte]
    obtain ⟨c1, rc1, hpcc1, hmc1, hrc1⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice h.drv (k := 52) (by decide) hpcd6) hpcd6
        (by rw [hx10_one, getReg_x0]; decide)
    -- Check q[1..5] == 0 [53..62]
    obtain ⟨q0, rq0, hpcq0, hmq0, hx5_q0, hrq0⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice h.drv (k := 53) (by decide) hpcc1) hpcc1 (by decide)
    have hx5_q0eq : q0.getReg .x5 = BitVec.ofNat 64 (sb + OFF_S3_Q) := by
      rw [hx5_q0, hrc1 .x21, hsav_d6_st .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hx21, bv64_add_sext12_nat (by decide)]; congr 1
    have hQA : ∀ j : Nat, j < 6 →
        BitVec.ofNat 64 (sb + OFF_S3_Q) + signExtend12 (BitVec.ofNat 12 (8 * j)) =
          BitVec.ofNat 64 (sb + OFF_S3_Q + 8 * j) := fun j hj => bv64_add_sext12_nat (by omega)
    obtain ⟨q1, rq1, hpcq1, hmq1, hx6_q1, hrq1⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 54) (by decide) hpcq0) hpcq0 hQBuf.toRead
        (i := 1) (by decide) (by rw [hx5_q0eq]; exact hQA 1 (by decide)) (by decide)
    obtain ⟨q2, rq2, hpcq2, hmq2, hx7_q2, hrq2⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 55) (by decide) hpcq1) hpcq1 hQBuf.toRead
        (i := 2) (by decide) (by rw [hrq1 .x5 (by decide), hx5_q0eq]; exact hQA 2 (by decide)) (by decide)
    obtain ⟨q3, rq3, hpcq3, hmq3, hx6_q3, hrq3⟩ :=
      step_or_ex (regions := regions) (fetch_of_slice h.drv (k := 56) (by decide) hpcq2) hpcq2 (by decide)
    obtain ⟨q4, rq4, hpcq4, hmq4, hx7_q4, hrq4⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 57) (by decide) hpcq3) hpcq3 hQBuf.toRead
        (i := 3) (by decide) (by rw [hrq3 .x5 (by decide), hrq2 .x5 (by decide), hrq1 .x5 (by decide), hx5_q0eq]; exact hQA 3 (by decide)) (by decide)
    obtain ⟨q5, rq5, hpcq5, hmq5, hx6_q5, hrq5⟩ :=
      step_or_ex (regions := regions) (fetch_of_slice h.drv (k := 58) (by decide) hpcq4) hpcq4 (by decide)
    obtain ⟨q6, rq6, hpcq6, hmq6, hx7_q6, hrq6⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 59) (by decide) hpcq5) hpcq5 hQBuf.toRead
        (i := 4) (by decide) (by rw [hrq5 .x5 (by decide), hrq4 .x5 (by decide), hrq3 .x5 (by decide),
          hrq2 .x5 (by decide), hrq1 .x5 (by decide), hx5_q0eq]; exact hQA 4 (by decide)) (by decide)
    obtain ⟨q7, rq7, hpcq7, hmq7, hx6_q7, hrq7⟩ :=
      step_or_ex (regions := regions) (fetch_of_slice h.drv (k := 60) (by decide) hpcq6) hpcq6 (by decide)
    obtain ⟨q8, rq8, hpcq8, hmq8, hx7_q8, hrq8⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 61) (by decide) hpcq7) hpcq7 hQBuf.toRead
        (i := 5) (by decide) (by rw [hrq7 .x5 (by decide), hrq6 .x5 (by decide), hrq5 .x5 (by decide), hrq4 .x5 (by decide),
          hrq3 .x5 (by decide), hrq2 .x5 (by decide), hrq1 .x5 (by decide), hx5_q0eq]; exact hQA 5 (by decide)) (by decide)
    obtain ⟨q9, rq9, hpcq9, hmq9, hx6_q9, hrq9⟩ :=
      step_or_ex (regions := regions) (fetch_of_slice h.drv (k := 62) (by decide) hpcq8) hpcq8 (by decide)
    have rq09 := (((((((((rc1.thenDo rq0).thenDo rq1).thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7).thenDo rq8).thenDo rq9
    have hmq9_d6 : q9.mem = d6.mem :=
      hmq9.trans (hmq8.trans (hmq7.trans (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans (hmq1.trans (hmq0.trans hmc1)))))))))
    have hoth_q9 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 → q9.getReg r = d6.getReg r := fun r hr =>
      (hrq9 r hr.2.1).trans ((hrq8 r hr.2.2).trans ((hrq7 r hr.2.1).trans ((hrq6 r hr.2.2).trans
        ((hrq5 r hr.2.1).trans ((hrq4 r hr.2.2).trans ((hrq3 r hr.2.1).trans ((hrq2 r hr.2.2).trans
          ((hrq1 r hr.2.1).trans ((hrq0 r hr.1).trans (hrc1 r))))))))))
    have hx5_q9 : q9.getReg .x5 = BitVec.ofNat 64 (sb + OFF_S3_Q) :=
      (hrq9 .x5 (by decide)).trans ((hrq8 .x5 (by decide)).trans ((hrq7 .x5 (by decide)).trans
        ((hrq6 .x5 (by decide)).trans ((hrq5 .x5 (by decide)).trans ((hrq4 .x5 (by decide)).trans
          ((hrq3 .x5 (by decide)).trans ((hrq2 .x5 (by decide)).trans ((hrq1 .x5 (by decide)).trans hx5_q0eq))))))))
    have horEq : q9.getReg .x6 =
        ((((rdW d6 (sb + OFF_S3_Q + 8) ||| rdW d6 (sb + OFF_S3_Q + 16)) |||
          rdW d6 (sb + OFF_S3_Q + 24)) ||| rdW d6 (sb + OFF_S3_Q + 32)) ||| rdW d6 (sb + OFF_S3_Q + 40)) := by
      rw [hx6_q9, hrq8 .x6 (by decide), hx6_q7, hrq6 .x6 (by decide), hx6_q5, hrq4 .x6 (by decide),
          hx6_q3, hrq2 .x6 (by decide), hx6_q1, hx7_q2, hx7_q4, hx7_q6, hx7_q8]
      unfold rdW MachineState.getMem; rw [hmq7, hmq6, hmq5, hmq4, hmq3, hmq2, hmq1, hmq0, hmc1]
    have hqhi_iff : q9.getReg .x6 = 0#64 ↔ S.natAbs / p < 2 ^ 64 := by
      rw [horEq, ← hqVal.1]; exact getU_six_hi_zero_iff d6 (sb + OFF_S3_Q)
    by_cases hlt64 : S.natAbs / p < 2 ^ 64
    · have hq0Eq : (rdW d6 (sb + OFF_S3_Q)).toNat = S.natAbs / p := by
        rw [← hqVal.1]; exact getU_six_eq_lo_of_lt d6 (sb + OFF_S3_Q) (hqVal.1.symm ▸ hlt64)
      obtain ⟨b0, rb0, hpcb0, hmb0, hrb0⟩ :=
        step_bne_nt_ex (regions := regions) (fetch_of_slice h.drv (k := 63) (by decide) hpcq9) hpcq9
          (by rw [hqhi_iff.mpr hlt64, getReg_x0])
      obtain ⟨b1, rb1, hpcb1, hmb1, hx6_b1, hrb1⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 64) (by decide) hpcb0) hpcb0 hQBuf.toRead
          (i := 0) (by decide) (by rw [hrb0 .x5, hx5_q9, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
      have hx6_b1eq : b1.getReg .x6 = rdW d6 (sb + OFF_S3_Q) := by
        rw [hx6_b1]; unfold rdW MachineState.getMem; rw [hmb0, hmq9_d6, Nat.mul_zero, Nat.add_zero]
      have hx25_b1 : b1.getReg .x25 = if S < 0 then 1#64 else 0#64 :=
        (hrb1 .x25 (by decide)).trans ((hrb0 .x25).trans ((hoth_q9 .x25 (by decide)).trans hx25_d6))
      have hmb1_d6 : b1.mem = d6.mem := hmb1.trans (hmb0.trans hmq9_d6)
      have hoth_b1 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 → b1.getReg r = d6.getReg r := fun r hr =>
        (hrb1 r hr.2.1).trans ((hrb0 r).trans (hoth_q9 r hr))
      -- Helper for store & loop tail [73..77] once `v_i` is in `x6`
      have hstore_tail : ∀ (sv : State), sv.pc = pcAt (base + 73) → sv.mem = d6.mem →
          (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 → sv.getReg r = d6.getReg r) →
          step3CoordValid s sb wPtr k m i (sv.getReg .x6) →
          ∃ st' : State, GuardedRuns regions image sv st' 5 5 ∧
            st'.pc = (if i + 1 < k then pcAt (base + 38) else pcAt (base + 78)) ∧
            MemOnlyIn st st' (sb + OFF_STEP3_SCRATCH) (sb + OFF_S3_SAVE) ∧
            (∀ j, j < i → rdW st' (sb + OFF_S3_VOUT + 8 * j) = rdW st (sb + OFF_S3_VOUT + 8 * j)) ∧
            st'.getReg .x24 = BitVec.ofNat 64 (i + 1) ∧
            step3CoordValid s sb wPtr k m i (rdW st' (sb + OFF_S3_VOUT + 8 * i)) ∧
            (∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → r ≠ .x26 →
              st'.getReg r = st.getReg r) := fun sv hpcsv hmsv hothsv hvalid => by
        obtain ⟨w1, rw1, hpcw1, hmw1, hx7_w1, hrw1⟩ :=
          step_slli_ex (regions := regions) (fetch_of_slice h.drv (k := 73) (by decide) hpcsv) hpcsv (by decide)
        obtain ⟨w2, rw2, hpcw2, hmw2, hx7_w2, hrw2⟩ :=
          step_add_ex (regions := regions) (fetch_of_slice h.drv (k := 74) (by decide) hpcw1) hpcw1 (by decide)
        have haddrV : w2.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (sb + OFF_S3_VOUT + 8 * i) := by
          rw [sext12_zero, BitVec.add_zero, hx7_w2, hrw1 .x21 (by decide), hothsv .x21 (by decide),
              hsav_d6_st .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx21,
              hx7_w1, hothsv .x24 (by decide),
              hsav_d6_st .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx24,
              slli3_eq_mul8 (by omega), bv64_add]
        obtain ⟨w3, rw3, hpcw3, hrdw3, hothw3, hrw3⟩ :=
          step_sd_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 75) (by decide) hpcw2)
            hpcw2 hVoutBuf (i := i) (by omega) haddrV
        obtain ⟨w4, rw4, hpcw4, hmw4, hx24_w4, hrw4⟩ :=
          step_addi_ex (regions := regions) (fetch_of_slice h.drv (k := 76) (by decide) hpcw3) hpcw3 (by decide)
        have hx24_w4eq : w4.getReg .x24 = BitVec.ofNat 64 (i + 1) := by
          rw [hx24_w4, hrw3 .x24, hrw2 .x24 (by decide), hrw1 .x24 (by decide), hothsv .x24 (by decide),
              hsav_d6_st .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx24,
              bv64_add_sext12_nat (by decide)]
        have hx18_w4 : w4.getReg .x18 = BitVec.ofNat 64 k :=
          (hrw4 .x18 (by decide)).trans ((hrw3 .x18).trans ((hrw2 .x18 (by decide)).trans
            ((hrw1 .x18 (by decide)).trans ((hothsv .x18 (by decide)).trans
              ((hsav_d6_st .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx18)))))
        have hrdw4 : rdW w4 (sb + OFF_S3_VOUT + 8 * i) = sv.getReg .x6 := by
          have : rdW w4 (sb + OFF_S3_VOUT + 8 * i) = rdW w3 (sb + OFF_S3_VOUT + 8 * i) := by
            unfold rdW MachineState.getMem; rw [hmw4]
          rw [this, hrdw3, hrw2 .x6 (by decide), hrw1 .x6 (by decide)]
        have hothw4 : ∀ a, a < 2 ^ 64 → a ≠ sb + OFF_S3_VOUT + 8 * i → rdW w4 a = rdW d6 a := fun a ha hne => by
          have : rdW w4 a = rdW w3 a := by unfold rdW MachineState.getMem; rw [hmw4]
          rw [this, hothw3 a ha hne]; unfold rdW MachineState.getMem; rw [hmw2, hmw1, hmsv]
        have hmow4 : MemOnlyIn st w4 (sb + OFF_STEP3_SCRATCH) (sb + OFF_S3_SAVE) := fun a ha hd => by
          have hStepAcc : OFF_STEP3_SCRATCH ≤ OFF_S3_ACC := by decide
          have hVoutIn : OFF_STEP3_SCRATCH ≤ OFF_S3_VOUT ∧ OFF_S3_VOUT + 8 * i < OFF_S3_SAVE := by
            unfold OFF_S3_VOUT OFF_S3_SAVE; omega
          rw [hothw4 a ha (hd.elim (fun h1 => by linarith only [h1, hVoutIn.1]) (fun h2 => by linarith only [h2, hVoutIn.2]))]
          exact hmo_d6 a ha (hd.imp (fun h1 => by linarith only [h1, hStepAcc]) id)
        have hprev4 : ∀ j, j < i → rdW w4 (sb + OFF_S3_VOUT + 8 * j) = rdW st (sb + OFF_S3_VOUT + 8 * j) := fun j hj => by
          rw [hothw4 (sb + OFF_S3_VOUT + 8 * j) (by unfold OFF_S3_VOUT OFF_VEC_SCRATCH_END at *; omega) (by omega)]
          exact hmo_d6 (sb + OFF_S3_VOUT + 8 * j) (by unfold OFF_S3_VOUT OFF_VEC_SCRATCH_END at *; omega)
            (by unfold OFF_S3_VOUT OFF_S3_ACC; omega)
        have hsavw4 : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → r ≠ .x26 →
            w4.getReg r = st.getReg r := fun r hr h1 h22 h23 h24 h25 h26 => by
          have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl <;> decide
          exact (hrw4 r h24).trans ((hrw3 r).trans ((hrw2 r hne.2.2).trans ((hrw1 r hne.2.2).trans
            ((hothsv r hne).trans (hsav_d6_st r hr h1 h22 h23 h25 h26)))))
        by_cases hnext : i + 1 < k
        · obtain ⟨w5, rw5, hpcw5, hmw5, hrw5⟩ :=
            step_bltu_taken_ex (regions := regions) (fetch_of_slice h.drv (k := 77) (by decide) hpcw4) hpcw4
              (by rw [hx24_w4eq, hx18_w4, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hnext)
              (pcAt_br base (by omega) (by decide) (by decide))
          exact ⟨w5, (((rw1.thenDo rw2).thenDo rw3).thenDo rw4).thenDo rw5,
            by simp only [hnext, ↓reduceIte]; exact hpcw5,
            hmow4.trans (MemOnlyIn.of_mem_eq hmw5 _ _),
            fun j hj => by unfold rdW MachineState.getMem; rw [hmw5]; exact hprev4 j hj,
            (hrw5 .x24).trans hx24_w4eq,
            by rw [show rdW w5 (sb + OFF_S3_VOUT + 8 * i) = rdW w4 (sb + OFF_S3_VOUT + 8 * i) by
                 unfold rdW MachineState.getMem; rw [hmw5], hrdw4]; exact hvalid,
            fun r hr h1 h22 h23 h24 h25 h26 => (hrw5 r).trans (hsavw4 r hr h1 h22 h23 h24 h25 h26)⟩
        · obtain ⟨w5, rw5, hpcw5, hmw5, hrw5⟩ :=
            step_bltu_nt_ex (regions := regions) (fetch_of_slice h.drv (k := 77) (by decide) hpcw4) hpcw4
              (by rw [hx24_w4eq, hx18_w4, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          exact ⟨w5, (((rw1.thenDo rw2).thenDo rw3).thenDo rw4).thenDo rw5,
            by simp only [hnext, ↓reduceIte]; exact hpcw5,
            hmow4.trans (MemOnlyIn.of_mem_eq hmw5 _ _),
            fun j hj => by unfold rdW MachineState.getMem; rw [hmw5]; exact hprev4 j hj,
            (hrw5 .x24).trans hx24_w4eq,
            by rw [show rdW w5 (sb + OFF_S3_VOUT + 8 * i) = rdW w4 (sb + OFF_S3_VOUT + 8 * i) by
                 unfold rdW MachineState.getMem; rw [hmw5], hrdw4]; exact hvalid,
            fun r hr h1 h22 h23 h24 h25 h26 => (hrw5 r).trans (hsavw4 r hr h1 h22 h23 h24 h25 h26)⟩
      -- Branch on sign `S < 0` [65..72]
      by_cases hneg : S < 0
      · have hposQ : 0 < S.natAbs / p := div_pos_of_dvd_neg hneg hrem0
        obtain ⟨n1, rn1, hpcn1, hmn1, hrn1⟩ :=
          step_bne_taken_ex (regions := regions) (fetch_of_slice h.drv (k := 65) (by decide) hpcb1) hpcb1
            (by rw [hx25_b1, getReg_x0]; simp only [hneg, ↓reduceIte]; decide)
            (pcAt_br base (by omega) (by decide) (by decide))
        obtain ⟨n2, rn2, hpcn2, hmn2, hx7_n2, hrn2⟩ :=
          step_addi_ex (regions := regions) (fetch_of_slice h.drv (k := 69) (by decide) hpcn1) hpcn1 (by decide)
        obtain ⟨n3, rn3, hpcn3, hmn3, hx7_n3, hrn3⟩ :=
          step_srli_ex (regions := regions) (fetch_of_slice h.drv (k := 70) (by decide) hpcn2) hpcn2 (by decide)
        have hx7_n3eq : n3.getReg .x7 = if S.natAbs / p ≤ 2 ^ 63 then 0#64 else 1#64 := by
          rw [hx7_n3, hx7_n2, hrn1 .x6, hx6_b1eq]
          exact bv64_srli63_sub1_eq hq0Eq hposQ hlt64
        by_cases hle : S.natAbs / p ≤ 2 ^ 63
        · obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ :=
            step_bne_nt_ex (regions := regions) (fetch_of_slice h.drv (k := 71) (by decide) hpcn3) hpcn3
              (by rw [hx7_n3eq, getReg_x0]; simp only [hle, ↓reduceIte])
          obtain ⟨n5, rn5, hpcn5, hmn5, hx6_n5, hrn5⟩ :=
            step_sub_ex (regions := regions) (fetch_of_slice h.drv (k := 72) (by decide) hpcn4) hpcn4 (by decide)
          have hvalN : step3CoordValid s sb wPtr k m i (n5.getReg .x6) := by
            unfold step3CoordValid
            rw [hx6_n5, getReg_x0, hrn4 .x6, hrn3 .x6 (by decide), hrn2 .x6 (by decide), hrn1 .x6, hx6_b1eq]
            change (p : Int) * (0#64 - rdW d6 (sb + OFF_S3_Q)).toInt = S
            rw [bv64_neg_toInt_of_pos_le hq0Eq hposQ hle]
            exact int_mul_div_of_neg hneg hrem0
          obtain ⟨st', rst', hpc', hmo', hprev', hx24', hval', hsav'⟩ :=
            hstore_tail n5 hpcn5 (hmn5.trans (hmn4.trans (hmn3.trans (hmn2.trans (hmn1.trans hmb1_d6)))))
              (fun r hr => (hrn5 r hr.2.1).trans ((hrn4 r).trans ((hrn3 r hr.2.2).trans
                ((hrn2 r hr.2.2).trans ((hrn1 r).trans (hoth_b1 r hr)))))) hvalN
          have hcond_true : S.natAbs % p = 0 ∧ S.natAbs / p < 2 ^ 64 ∧
              (if S < 0 then S.natAbs / p ≤ 2 ^ 63 else S.natAbs / p < 2 ^ 63) := by
            simp only [hneg, ↓reduceIte]; exact ⟨hrem0, hlt64, hle⟩
          refine ⟨st', (rTo52.thenDo (GuardedRunsLe.of_exact
              (((rq09.thenDo (rb0.thenDo rb1)).thenDo ((((rn1.thenDo rn2).thenDo rn3).thenDo rn4).thenDo rn5)).thenDo rst'))).mono
              (by omega) (by omega),
            hmo', hprev', hsav', by simp only [hcond_true]; exact ⟨hpc', hx24', hval'⟩⟩
        · obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ :=
            step_bne_taken_ex (regions := regions) (fetch_of_slice h.drv (k := 71) (by decide) hpcn3) hpcn3
              (by rw [hx7_n3eq, getReg_x0]; simp only [hle, ↓reduceIte]; decide)
              (pcAt_br base (by omega) (by decide) (by decide))
          have hcond_false : ¬(S.natAbs % p = 0 ∧ S.natAbs / p < 2 ^ 64 ∧
              (if S < 0 then S.natAbs / p ≤ 2 ^ 63 else S.natAbs / p < 2 ^ 63)) := by
            simp only [hneg, ↓reduceIte]; intro hc; exact hle hc.2.2
          refine ⟨n4, (rTo52.thenDo (GuardedRunsLe.of_exact
              ((rq09.thenDo (rb0.thenDo rb1)).thenDo (((rn1.thenDo rn2).thenDo rn3).thenDo rn4)))).mono
              (by omega) (by omega),
            (hmo_d6.trans (MemOnlyIn.of_mem_eq (hmn4.trans (hmn3.trans (hmn2.trans (hmn1.trans hmb1_d6)))) _ _)).mono
              (by unfold OFF_S3_ACC OFF_STEP3_SCRATCH; omega) (le_refl _),
            fun j hj => by
              unfold rdW MachineState.getMem; rw [hmn4, hmn3, hmn2, hmn1, hmb1_d6]
              exact hmo_d6 (sb + OFF_S3_VOUT + 8 * j) (by unfold OFF_S3_VOUT OFF_VEC_SCRATCH_END at *; omega)
                (by unfold OFF_S3_VOUT OFF_S3_ACC; omega),
            fun r hr h1 h22 h23 _ h25 h26 => by
              have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl <;> decide
              exact (hrn4 r).trans ((hrn3 r hne.2.2).trans ((hrn2 r hne.2.2).trans ((hrn1 r).trans
                ((hoth_b1 r hne).trans (hsav_d6_st r hr h1 h22 h23 h25 h26))))),
            by simp only [hcond_false, ↓reduceIte]; exact hpcn4⟩
      · obtain ⟨p1, rp1, hpcp1, hmp1, hrp1⟩ :=
          step_bne_nt_ex (regions := regions) (fetch_of_slice h.drv (k := 65) (by decide) hpcb1) hpcb1
            (by rw [hx25_b1, getReg_x0]; simp only [hneg, ↓reduceIte])
        obtain ⟨p2, rp2, hpcp2, hmp2, hx7_p2, hrp2⟩ :=
          step_srli_ex (regions := regions) (fetch_of_slice h.drv (k := 66) (by decide) hpcp1) hpcp1 (by decide)
        have hx7_p2eq : p2.getReg .x7 = if S.natAbs / p < 2 ^ 63 then 0#64 else 1#64 := by
          rw [hx7_p2, hrp1 .x6, hx6_b1eq]
          exact bv64_srli63_eq hq0Eq hlt64
        by_cases hlt : S.natAbs / p < 2 ^ 63
        · obtain ⟨p3, rp3, hpcp3, hmp3, hrp3⟩ :=
            step_bne_nt_ex (regions := regions) (fetch_of_slice h.drv (k := 67) (by decide) hpcp2) hpcp2
              (by rw [hx7_p2eq, getReg_x0]; simp only [hlt, ↓reduceIte])
          obtain ⟨p4, rp4, hpcp4, hmp4, hrp4⟩ :=
            step_j_ex (regions := regions) (fetch_of_slice h.drv (k := 68) (by decide) hpcp3) hpcp3
              (pcAt_jl base (by omega) (by decide) (by decide))
          have hvalP : step3CoordValid s sb wPtr k m i (p4.getReg .x6) := by
            unfold step3CoordValid
            rw [hrp4 .x6, hrp3 .x6, hrp2 .x6 (by decide), hrp1 .x6, hx6_b1eq, bv64_toInt_eq, hq0Eq]
            simp only [hlt, ↓reduceIte]
            exact int_mul_div_of_nonneg hneg hrem0
          obtain ⟨st', rst', hpc', hmo', hprev', hx24', hval', hsav'⟩ :=
            hstore_tail p4 hpcp4 (hmp4.trans (hmp3.trans (hmp2.trans (hmp1.trans hmb1_d6))))
              (fun r hr => (hrp4 r).trans ((hrp3 r).trans ((hrp2 r hr.2.2).trans ((hrp1 r).trans (hoth_b1 r hr))))) hvalP
          have hcond_true : S.natAbs % p = 0 ∧ S.natAbs / p < 2 ^ 64 ∧
              (if S < 0 then S.natAbs / p ≤ 2 ^ 63 else S.natAbs / p < 2 ^ 63) := by
            simp only [hneg, ↓reduceIte]; exact ⟨hrem0, hlt64, hlt⟩
          refine ⟨st', (rTo52.thenDo (GuardedRunsLe.of_exact
              (((rq09.thenDo (rb0.thenDo rb1)).thenDo (((rp1.thenDo rp2).thenDo rp3).thenDo rp4)).thenDo rst'))).mono
              (by omega) (by omega),
            hmo', hprev', hsav', by simp only [hcond_true]; exact ⟨hpc', hx24', hval'⟩⟩
        · obtain ⟨p3, rp3, hpcp3, hmp3, hrp3⟩ :=
            step_bne_taken_ex (regions := regions) (fetch_of_slice h.drv (k := 67) (by decide) hpcp2) hpcp2
              (by rw [hx7_p2eq, getReg_x0]; simp only [hlt, ↓reduceIte]; decide)
              (pcAt_br base (by omega) (by decide) (by decide))
          have hcond_false : ¬(S.natAbs % p = 0 ∧ S.natAbs / p < 2 ^ 64 ∧
              (if S < 0 then S.natAbs / p ≤ 2 ^ 63 else S.natAbs / p < 2 ^ 63)) := by
            simp only [hneg, ↓reduceIte]; intro hc; exact hlt hc.2.2
          refine ⟨p3, (rTo52.thenDo (GuardedRunsLe.of_exact
              ((rq09.thenDo (rb0.thenDo rb1)).thenDo ((rp1.thenDo rp2).thenDo rp3)))).mono
              (by omega) (by omega),
            (hmo_d6.trans (MemOnlyIn.of_mem_eq (hmp3.trans (hmp2.trans (hmp1.trans hmb1_d6))) _ _)).mono
              (by unfold OFF_S3_ACC OFF_STEP3_SCRATCH; omega) (le_refl _),
            fun j hj => by
              unfold rdW MachineState.getMem; rw [hmp3, hmp2, hmp1, hmb1_d6]
              exact hmo_d6 (sb + OFF_S3_VOUT + 8 * j) (by unfold OFF_S3_VOUT OFF_VEC_SCRATCH_END at *; omega)
                (by unfold OFF_S3_VOUT OFF_S3_ACC; omega),
            fun r hr h1 h22 h23 _ h25 h26 => by
              have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl <;> decide
              exact (hrp3 r).trans ((hrp2 r hne.2.2).trans ((hrp1 r).trans
                ((hoth_b1 r hne).trans (hsav_d6_st r hr h1 h22 h23 h25 h26)))),
            by simp only [hcond_false, ↓reduceIte]; exact hpcp3⟩
    · obtain ⟨b0, rb0, hpcb0, hmb0, hrb0⟩ :=
        step_bne_taken_ex (regions := regions) (fetch_of_slice h.drv (k := 63) (by decide) hpcq9) hpcq9
          (by rw [getReg_x0]; intro h0; exact hlt64 (hqhi_iff.mp h0))
          (pcAt_br base (by omega) (by decide) (by decide))
      have hcond_false : ¬(S.natAbs % p = 0 ∧ S.natAbs / p < 2 ^ 64 ∧
          (if S < 0 then S.natAbs / p ≤ 2 ^ 63 else S.natAbs / p < 2 ^ 63)) := fun hc => hlt64 hc.2.1
      refine ⟨b0, (rTo52.thenDo (GuardedRunsLe.of_exact (rq09.thenDo rb0))).mono (by omega) (by omega),
        (hmo_d6.trans (MemOnlyIn.of_mem_eq (hmb0.trans hmq9_d6) _ _)).mono
          (by unfold OFF_S3_ACC OFF_STEP3_SCRATCH; omega) (le_refl _),
        fun j hj => by
          unfold rdW MachineState.getMem; rw [hmb0, hmq9_d6]
          exact hmo_d6 (sb + OFF_S3_VOUT + 8 * j) (by unfold OFF_S3_VOUT OFF_VEC_SCRATCH_END at *; omega)
            (by unfold OFF_S3_VOUT OFF_S3_ACC; omega),
        fun r hr h1 h22 h23 _ h25 h26 => by
          have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl <;> decide
          exact (hrb0 r).trans ((hoth_q9 r hne).trans (hsav_d6_st r hr h1 h22 h23 h25 h26)),
        by simp only [hcond_false, ↓reduceIte]; exact hpcb0⟩
  · have hx10_zero : d6.getReg .x10 = 0#64 := by rw [hx10_d6, hqVal.2]; simp only [hrem0, ↓reduceIte]
    obtain ⟨c1, rc1, hpcc1, hmc1, hrc1⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice h.drv (k := 52) (by decide) hpcd6) hpcd6
        (by rw [hx10_zero, getReg_x0]) (pcAt_br base (by omega) (by decide) (by decide))
    have hcond_false : ¬(S.natAbs % p = 0 ∧ S.natAbs / p < 2 ^ 64 ∧
        (if S < 0 then S.natAbs / p ≤ 2 ^ 63 else S.natAbs / p < 2 ^ 63)) := fun hc => hrem0 hc.1
    refine ⟨c1, (rTo52.thenDo (GuardedRunsLe.of_exact rc1)).mono (by omega) (by omega),
      (hmo_d6.trans (MemOnlyIn.of_mem_eq hmc1 _ _)).mono
        (by unfold OFF_S3_ACC OFF_STEP3_SCRATCH; omega) (le_refl _),
      fun j hj => by
        unfold rdW MachineState.getMem; rw [hmc1]
        exact hmo_d6 (sb + OFF_S3_VOUT + 8 * j) (by unfold OFF_S3_VOUT OFF_VEC_SCRATCH_END at *; omega)
          (by unfold OFF_S3_VOUT OFF_S3_ACC; omega),
      fun r hr h1 h22 h23 _ h25 h26 => (hrc1 r).trans (hsav_d6_st r hr h1 h22 h23 h25 h26),
      by simp only [hcond_false, ↓reduceIte]; exact hpcc1⟩

set_option linter.constructorNameAsVariable false in
open Classical in
/-- **Master Specification of `step3CheckCode` (`B4, B8, B9`):**
Runs in `≤ 5,500,000` cycles on 100% of inputs, preserves ALL `IsBabaiSaved` (`ra, sp, s0..s11`),
writes ONLY `[sb + OFF_STEP3_SCRATCH, sb + OFF_STEP3_SCRATCH + 0x500)` and (ONLY when returning
`a0 = 1#64`) `[outPtr, outPtr + 8 * k)`, and satisfies exact soundness & completeness:
- `sf.getReg .x10 = 1#64 ↔ ∃ v : Fin k → BitVec 64, Step3Verified s sb wPtr k m v`
- When `sf.getReg .x10 = 1#64`: `Step3Verified s sb wPtr k m (fun i => rdW sf (outPtr + 8 * i.val))`!
- When `sf.getReg .x10 = 0#64`: `∀ i < k, rdW sf (outPtr + 8 * i) = rdW s (outPtr + 8 * i)`! -/
theorem step3Check_spec {regions : MemoryRegions} {image : Image}
    {base sb wPtr m k outPtr ret : Nat} {s : State}
    (hslice : SliceAt image base step3CheckCode)
    (hVoutBuf : BufOk regions image (sb + OFF_S3_VOUT) 65 true)
    (hAccBuf : BufOk regions image (sb + OFF_S3_ACC) 6 true)
    (hQBuf : BufOk regions image (sb + OFF_S3_Q) 6 true)
    (hRemBuf : BufOk regions image (sb + OFF_S3_REM) 5 true)
    (hSaveBuf : BufOk regions image (sb + OFF_S3_SAVE) 12 true)
    (hpBuf : BufOk regions image (sb + OFF_P_LIMBS) 4 false)
    (hPsiBuf : ∀ j, j < m → BufOk regions image (sb + OFF_PSI_ARR + 32 * j) 4 false)
    (hTsqBuf : BufOk regions image (sb + OFF_T_SQ) 2 false)
    (hPB0Buf : ∀ j, j < m → ∀ i, i < k → BufOk regions image (sb + OFF_PB0 + 32 * (j * k + i)) 4 false)
    (hwBuf : BufOk regions image wPtr m false)
    (houtBuf : BufOk regions image outPtr k true)
    (hdisjWS3 : sb + OFF_STEP3_SCRATCH + 0x500 ≤ wPtr ∨ wPtr + 8 * m ≤ sb + OFF_STEP3_SCRATCH)
    (hdisjOS3 : sb + OFF_STEP3_SCRATCH + 0x500 ≤ outPtr ∨ outPtr + 8 * k ≤ sb + OFF_STEP3_SCRATCH)
    (hsbEnd : sb + OFF_VEC_SCRATCH_END < 2 ^ 64)
    (hwEnd : wPtr + 8 * m < 2 ^ 64)
    (hcodeEnd : 0x1000 + 4 * (base + 304) < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpPos : 0 < getU s (sb + OFF_P_LIMBS) 4)
    (hm1 : 1 ≤ m) (hm65 : m ≤ 65) (hk1 : 1 ≤ k) (hk65 : k ≤ 65)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 wPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 m)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 outPtr)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 sb) :
    ∃ sf : State, GuardedRunsLe regions image s sf 5500000 5500000 ∧
      sf.pc = pcAt ret ∧
      (∀ a, a < 2 ^ 64 →
        (a < sb + OFF_STEP3_SCRATCH ∨ sb + OFF_STEP3_SCRATCH + 0x500 ≤ a) →
        (a < outPtr ∨ outPtr + 8 * k ≤ a) → rdW sf a = rdW s a) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      (if ∃ v : Fin k → BitVec 64, Step3Verified s sb wPtr k m v then
          sf.getReg .x10 = 1#64 ∧ Step3Verified s sb wPtr k m (fun i => rdW sf (outPtr + 8 * i.val))
       else
          sf.getReg .x10 = 0#64 ∧ ∀ i, i < k → rdW sf (outPtr + 8 * i) = rdW s (outPtr + 8 * i)) := by
  have h := step3Slices_of_slice hslice
  -- 1. Prologue [0..21]
  obtain ⟨p0, rp0, hpcp0, hmop0, hsav0, hsav1, hsav2, hsav3, hsav4, hsav5, hsav6, hsav7,
      hsav8, hsav9, hsav10, hsav11, hx8_0, hx9_0, hx18_0, hx19_0, hx20_0, hx21_0, hx27_0,
      hx2_0, hx3_0, hx4_0⟩ :=
    s3_prologue (regions := regions) h hSaveBuf hsbEnd hpc hx10 hx11 hx12 hx13 hx27
  have hOff := s3_off_bounds
  have hmo0 : MemOnlyIn s p0 (sb + OFF_STEP3_SCRATCH) (sb + OFF_STEP3_SCRATCH + 0x500) :=
    hmop0.mono (by omega) (by omega)
  -- Uniform helper to finish from `base + 99` (returning `0#64` with `outPtr` untouched)
  have hfail_exit : ∀ (sf0 : State) (cy : Nat), cy ≤ 5499900 →
      GuardedRunsLe regions image p0 sf0 cy cy →
      sf0.pc = pcAt (base + 99) →
      MemOnlyIn p0 sf0 (sb + OFF_STEP3_SCRATCH) (sb + OFF_S3_SAVE) →
      sf0.getReg .x21 = BitVec.ofNat 64 (sb + OFF_S3_VOUT) →
      sf0.getReg .x27 = BitVec.ofNat 64 sb →
      sf0.getReg .x2 = s.getReg .x2 ∧ sf0.getReg .x3 = s.getReg .x3 ∧ sf0.getReg .x4 = s.getReg .x4 →
      ¬(∃ v : Fin k → BitVec 64, Step3Verified s sb wPtr k m v) →
      ∃ sf : State, GuardedRunsLe regions image s sf 5500000 5500000 ∧
        sf.pc = pcAt ret ∧
        (∀ a, a < 2 ^ 64 →
          (a < sb + OFF_STEP3_SCRATCH ∨ sb + OFF_STEP3_SCRATCH + 0x500 ≤ a) →
          (a < outPtr ∨ outPtr + 8 * k ≤ a) → rdW sf a = rdW s a) ∧
        (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
        (if ∃ v : Fin k → BitVec 64, Step3Verified s sb wPtr k m v then
            sf.getReg .x10 = 1#64 ∧ Step3Verified s sb wPtr k m (fun i => rdW sf (outPtr + 8 * i.val))
         else
            sf.getReg .x10 = 0#64 ∧ ∀ i, i < k → rdW sf (outPtr + 8 * i) = rdW s (outPtr + 8 * i)) := by
    intro sf0 cy hcy rsf0 hpcsf0 hmosf0 hx21f hx27f hspf hnot
    have hsave_pres : ∀ j, j < 12 → rdW sf0 (sb + OFF_S3_SAVE + 8 * j) = rdW p0 (sb + OFF_S3_SAVE + 8 * j) :=
      fun j hj => hmosf0 (sb + OFF_S3_SAVE + 8 * j) (by omega) (Or.inr (by omega))
    obtain ⟨sf, rf, hpcf, hmf, hx10f, hsavf⟩ :=
      s3_ret0 h hSaveBuf.toRead hret hpcsf0 hx21f hra
        ⟨by rw [hsave_pres 0 (by decide)]; exact hsav0, by rw [hsave_pres 1 (by decide)]; exact hsav1,
         by rw [hsave_pres 2 (by decide)]; exact hsav2, by rw [hsave_pres 3 (by decide)]; exact hsav3,
         by rw [hsave_pres 4 (by decide)]; exact hsav4, by rw [hsave_pres 5 (by decide)]; exact hsav5,
         by rw [hsave_pres 6 (by decide)]; exact hsav6, by rw [hsave_pres 7 (by decide)]; exact hsav7,
         by rw [hsave_pres 8 (by decide)]; exact hsav8, by rw [hsave_pres 9 (by decide)]; exact hsav9,
         by rw [hsave_pres 10 (by decide)]; exact hsav10, by rw [hsave_pres 11 (by decide)]; exact hsav11⟩
        (hx27f.trans hx27.symm) hspf
    have hmo_all : MemOnlyIn s sf (sb + OFF_STEP3_SCRATCH) (sb + OFF_STEP3_SCRATCH + 0x500) :=
      hmo0.trans ((hmosf0.mono (le_refl _) (by omega)).trans (MemOnlyIn.of_mem_eq hmf _ _))
    refine ⟨sf, (((GuardedRunsLe.of_exact rp0).thenDo rsf0).thenDo (GuardedRunsLe.of_exact rf)).mono
        (by omega) (by omega),
      hpcf, fun a ha hs3 _ => hmo_all a ha hs3, hsavf, ?_⟩
    simp only [hnot, ↓reduceIte]
    exact ⟨hx10f, fun i hi => hmo_all (outPtr + 8 * i) (by have := houtBuf.lt_pow64; omega) (by omega)⟩
  -- 2. Check 1: w ≠ 0 [22..25]
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice h.drv (k := 22) (by decide) hpcp0) hpcp0 (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx11_c2, hrc2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice h.drv (k := 23) (by decide) hpcc1) hpcc1 (by decide)
  have hpcNZ1 : pcAt (base + 24) + signExtend21 (relJalOff 24 S3_OFF_VEC_NZ) = pcAt (base + S3_OFF_VEC_NZ) :=
    pcAt_jl base rfl (by decide) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx1_c3, hrc3⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice h.drv (k := 24) (by decide) hpcc2) hpcc2 hpcNZ1 (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hsav_c4, hx10_c4⟩ :=
    vecNonzero_spec (regions := regions) h.nz hwBuf hm1 hwEnd (by omega) hpcc3 hx1_c3
      ((hrc3 .x10 (by decide)).trans ((hrc2 .x10 (by decide)).trans (hx10_c1.trans hx8_0)))
      ((hrc3 .x11 (by decide)).trans (hx11_c2.trans ((hrc1 .x9 (by decide)).trans hx9_0)))
  have hmc4_p0 : c4.mem = p0.mem := hmc4.trans (hmc3.trans (hmc2.trans hmc1))
  have hw_c3 : ∀ j, j < m → rdW c3 (wPtr + 8 * j) = rdW s (wPtr + 8 * j) := fun j hj => by
    unfold rdW MachineState.getMem; rw [hmc3, hmc2, hmc1]
    exact hmo0 (wPtr + 8 * j) (by omega) (by omega)
  have hsav_c4_p0 : ∀ r, IsBabaiSaved r → r ≠ .x1 → c4.getReg r = p0.getReg r := fun r hr h1 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hsav_c4 r hr).trans ((hrc3 r h1).trans ((hrc2 r hne.2).trans (hrc1 r hne.1)))
  have hnz_iff : (∃ j, j < m ∧ rdW c3 (wPtr + 8 * j) ≠ 0#64) ↔ (∃ j, j < m ∧ rdW s (wPtr + 8 * j) ≠ 0#64) := by
    constructor
    · rintro ⟨j, hj, hne⟩; exact ⟨j, hj, by rw [← hw_c3 j hj]; exact hne⟩
    · rintro ⟨j, hj, hne⟩; exact ⟨j, hj, by rw [hw_c3 j hj]; exact hne⟩
  by_cases hnz : ∃ j, j < m ∧ rdW s (wPtr + 8 * j) ≠ 0#64
  · have hx10_c4_1 : c4.getReg .x10 = 1#64 := by rw [hx10_c4]; simp only [hnz_iff.mpr hnz, ↓reduceIte]
    obtain ⟨c5, rc5, hpcc5, hmc5, hrc5⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice h.drv (k := 25) (by decide) hpcc4) hpcc4
        (by rw [hx10_c4_1, getReg_x0]; decide)
    -- 3. Check 2: ⟨ψ, w⟩ ≡ 0 (mod p) [26..36]
    obtain ⟨m1, rm1, hpcm1, hmm1, hx22_m1, hrm1⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice h.drv (k := 26) (by decide) hpcc5) hpcc5 (by decide)
    obtain ⟨m2, rm2, hpcm2, hmm2, hx23_m2, hrm2⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice h.drv (k := 27) (by decide) hpcm1) hpcm1 (by decide)
    have hpcDot2 : pcAt (base + 28) + signExtend21 (relJalOff 28 S3_OFF_DOT) = pcAt (base + S3_OFF_DOT) :=
      pcAt_jl base rfl (by decide) (by decide)
    obtain ⟨m3, rm3, hpcm3, hmm3, hx26_m3, hrm3⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice h.drv (k := 28) (by decide) hpcm2) hpcm2 hpcDot2 (by decide)
    have hmm3_p0 : m3.mem = p0.mem := hmm3.trans (hmm2.trans (hmm1.trans (hmc5.trans hmc4_p0)))
    have hsav_m3_p0 : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x22 → r ≠ .x23 → r ≠ .x26 → m3.getReg r = p0.getReg r :=
      fun r hr h1 h22 h23 h26 =>
        (hrm3 r h26).trans ((hrm2 r h23).trans ((hrm1 r h22).trans ((hrc5 r).trans (hsav_c4_p0 r hr h1))))
    have hx22_m3 : m3.getReg .x22 = BitVec.ofNat 64 (sb + OFF_PSI_ARR) := by
      rw [hrm3 .x22 (by decide), hrm2 .x22 (by decide), hx22_m1, hrc5 .x20,
          hsav_c4_p0 .x20 (by decide) (by decide), hx20_0, bv64_add_sext12_nat (by decide)]
      congr 1
    obtain ⟨m4, rm4, hpcm4, hmo_m4, hdot_m4, hsav_m4⟩ :=
      s3_dotHelper_spec (regions := regions) h hAccBuf hwBuf
        (fun j hj => by rw [show sb + OFF_PSI_ARR + j * 32 = sb + OFF_PSI_ARR + 32 * j by ring]; exact hPsiBuf j hj)
        (fun j hj => Or.inr (by omega))
        (hdisjWS3.elim (fun h1 => Or.inl (by omega)) (fun h2 => Or.inr (by omega)))
        hm1 hm65 (by omega) (by omega) hpcm3
        ((hsav_m3_p0 .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx8_0)
        ((hsav_m3_p0 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx9_0)
        ((hsav_m3_p0 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx21_0)
        hx22_m3 (by rw [hrm3 .x23 (by decide), hx23_m2, sext12_ofNat (by decide)]) hx26_m3
    have hpsi_eq : stridedDotS4 m3 (sb + OFF_PSI_ARR) 32 wPtr m = stridedDotS4 s (sb + OFF_PSI_ARR) 32 wPtr m := by
      have hgen : ∀ n, n ≤ m → stridedDotS4 m3 (sb + OFF_PSI_ARR) 32 wPtr n = stridedDotS4 s (sb + OFF_PSI_ARR) 32 wPtr n := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj; unfold stridedDotS4; rw [ih (by omega)]
          have hwE : rdW m3 (wPtr + 8 * j) = rdW s (wPtr + 8 * j) := by
            unfold rdW MachineState.getMem; rw [hmm3_p0]; exact hmo0 (wPtr + 8 * j) (by omega) (by omega)
          have hxE : getS m3 (sb + OFF_PSI_ARR + j * 32) 4 = getS s (sb + OFF_PSI_ARR + j * 32) 4 :=
            getS_congr fun q hq => by
              unfold rdW MachineState.getMem; rw [hmm3_p0]
              exact hmo0 _ (by omega) (Or.inl (by omega))
          rw [hwE, hxE]
      exact hgen m (le_refl _)
    rw [hpsi_eq] at hdot_m4
    obtain ⟨m5, rm5, hpcm5, hmm5, hx10_m5, hrm5⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice h.drv (k := 29) (by decide) hpcm4) hpcm4 (by decide)
    have hpcAbs2 : pcAt (base + 30) + signExtend21 (relJalOff 30 S3_OFF_ABS6) = pcAt (base + S3_OFF_ABS6) :=
      pcAt_jl base rfl (by decide) (by decide)
    obtain ⟨m6, rm6, hpcm6, hmm6, hx1_m6, hrm6⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice h.drv (k := 30) (by decide) hpcm5) hpcm5 hpcAbs2 (by decide)
    obtain ⟨m7, rm7, hpcm7, hmo_m7, hsav_m7, habs_m7, _⟩ :=
      abs6Limb_spec (regions := regions) h.abs hAccBuf (by omega) hpcm6 hx1_m6
        (by rw [hrm6 .x10 (by decide), hx10_m5, hsav_m4 .x21 (by decide) (by decide) (by decide) (by decide),
                hsav_m3_p0 .x21 (by decide) (by decide) (by decide) (by decide) (by decide), hx21_0,
                bv64_add_sext12_nat (by decide)]; congr 1)
    have hgetS_m6 : getS m6 (sb + OFF_S3_ACC) 6 = stridedDotS4 s (sb + OFF_PSI_ARR) 32 wPtr m :=
      (getS_congr fun q _ => by unfold rdW MachineState.getMem; rw [hmm6, hmm5]).trans hdot_m4
    rw [hgetS_m6] at habs_m7
    obtain ⟨u1, ru1, hpcu1, hmu1, hx10_u1, hru1⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice h.drv (k := 31) (by decide) hpcm7) hpcm7 (by decide)
    obtain ⟨u2, ru2, hpcu2, hmu2, hx11_u2, hru2⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice h.drv (k := 32) (by decide) hpcu1) hpcu1 (by decide)
    obtain ⟨u3, ru3, hpcu3, hmu3, hx12_u3, hru3⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice h.drv (k := 33) (by decide) hpcu2) hpcu2 (by decide)
    obtain ⟨u4, ru4, hpcu4, hmu4, hx13_u4, hru4⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice h.drv (k := 34) (by decide) hpcu3) hpcu3 (by decide)
    have hpcDiv2 : pcAt (base + 35) + signExtend21 (relJalOff 35 S3_OFF_UDIV) = pcAt (base + S3_OFF_UDIV) :=
      pcAt_jl base rfl (by decide) (by decide)
    obtain ⟨u5, ru5, hpcu5, hmu5, hx1_u5, hru5⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice h.drv (k := 35) (by decide) hpcu4) hpcu4 hpcDiv2 (by decide)
    have ru15 := (((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5
    have hmu5_m7 : u5.mem = m7.mem := hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1)))
    have hmo_u5_p0 : MemOnlyIn p0 u5 (sb + OFF_S3_ACC) (sb + OFF_S3_ACC + 48) :=
      (MemOnlyIn.of_mem_eq hmm3_p0 _ _).trans (hmo_m4.trans ((MemOnlyIn.of_mem_eq (hmm6.trans hmm5) _ _).trans
        (hmo_m7.trans (MemOnlyIn.of_mem_eq hmu5_m7 _ _))))
    have hsav_u5_p0 : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x22 → r ≠ .x23 → r ≠ .x25 → r ≠ .x26 →
        u5.getReg r = p0.getReg r := fun r hr h1 h22 h23 h25 h26 => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hru5 r h1).trans ((hru4 r hne.2.2.2).trans ((hru3 r hne.2.2.1).trans ((hru2 r hne.2.1).trans
        ((hru1 r hne.1).trans ((hsav_m7 r hr).trans ((hrm6 r h1).trans ((hrm5 r hne.1).trans
          ((hsav_m4 r hr h1 h22 h25).trans (hsav_m3_p0 r hr h1 h22 h23 h26)))))))))
    have hp_u5 : getU u5 (sb + OFF_P_LIMBS) 4 = getU s (sb + OFF_P_LIMBS) 4 := getU_congr fun q hq => by
      rw [hmo_u5_p0 (sb + OFF_P_LIMBS + 8 * q) (by omega) (Or.inl (by omega))]
      exact hmo0 (sb + OFF_P_LIMBS + 8 * q) (by omega) (Or.inl (by omega))
    have hnum_u5 : getU u5 (sb + OFF_S3_ACC) 6 = (stridedDotS4 s (sb + OFF_PSI_ARR) 32 wPtr m).natAbs :=
      (getU_congr fun q _ => by unfold rdW MachineState.getMem; rw [hmu5_m7]).trans habs_m7
    obtain ⟨u6, ru6, hpcu6, hoth_u6, hsav_u6, hdivPsi, hremPsiLt, hx10_u6⟩ :=
      udivrem6x4_spec (regions := regions) h.div hAccBuf.toRead hpBuf hQBuf hRemBuf
        (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (by rw [hp_u5]; exact hpPos) (by omega) hpcu5 hx1_u5
        (by rw [hru5 .x10 (by decide), hru4 .x10 (by decide), hru3 .x10 (by decide), hru2 .x10 (by decide),
                hx10_u1, hsav_m7 .x21 (by decide), hrm6 .x21 (by decide), hrm5 .x21 (by decide),
                hsav_m4 .x21 (by decide) (by decide) (by decide) (by decide),
                hsav_m3_p0 .x21 (by decide) (by decide) (by decide) (by decide) (by decide), hx21_0,
                bv64_add_sext12_nat (by decide)]; congr 1)
        (by rw [hru5 .x11 (by decide), hru4 .x11 (by decide), hru3 .x11 (by decide), hx11_u2,
                hru1 .x20 (by decide), hsav_m7 .x20 (by decide), hrm6 .x20 (by decide), hrm5 .x20 (by decide),
                hsav_m4 .x20 (by decide) (by decide) (by decide) (by decide),
                hsav_m3_p0 .x20 (by decide) (by decide) (by decide) (by decide) (by decide), hx20_0])
        (by rw [hru5 .x12 (by decide), hru4 .x12 (by decide), hx12_u3, hru2 .x21 (by decide), hru1 .x21 (by decide),
                hsav_m7 .x21 (by decide), hrm6 .x21 (by decide), hrm5 .x21 (by decide),
                hsav_m4 .x21 (by decide) (by decide) (by decide) (by decide),
                hsav_m3_p0 .x21 (by decide) (by decide) (by decide) (by decide) (by decide), hx21_0,
                bv64_add_sext12_nat (by decide)]; congr 1)
        (by rw [hru5 .x13 (by decide), hx13_u4, hru3 .x21 (by decide), hru2 .x21 (by decide), hru1 .x21 (by decide),
                hsav_m7 .x21 (by decide), hrm6 .x21 (by decide), hrm5 .x21 (by decide),
                hsav_m4 .x21 (by decide) (by decide) (by decide) (by decide),
                hsav_m3_p0 .x21 (by decide) (by decide) (by decide) (by decide) (by decide), hx21_0,
                bv64_add_sext12_nat (by decide)]; congr 1)
    rw [hp_u5] at hdivPsi hremPsiLt
    rw [hnum_u5] at hdivPsi
    have hremPsi_iff : getU u6 (sb + OFF_S3_REM) 5 = 0 ↔
        (getU s (sb + OFF_P_LIMBS) 4 : Int) ∣ stridedDotS4 s (sb + OFF_PSI_ARR) 32 wPtr m := by
      rw [Int.natCast_dvd]
      constructor
      · intro h0; rw [h0, Nat.add_zero] at hdivPsi; exact ⟨getU u6 (sb + OFF_S3_Q) 6, by linarith only [hdivPsi]⟩
      · rintro ⟨q, hq⟩
        have hmod0 : (stridedDotS4 s (sb + OFF_PSI_ARR) 32 wPtr m).natAbs % getU s (sb + OFF_P_LIMBS) 4 = 0 := by
          rw [hq, Nat.mul_mod_right]
        have h1 : (getU u6 (sb + OFF_S3_Q) 6 * getU s (sb + OFF_P_LIMBS) 4 + getU u6 (sb + OFF_S3_REM) 5) %
            getU s (sb + OFF_P_LIMBS) 4 = getU u6 (sb + OFF_S3_REM) 5 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hremPsiLt]
        rw [← h1, hdivPsi, hmod0]
    have hmo_u6_p0 : MemOnlyIn p0 u6 (sb + OFF_STEP3_SCRATCH) (sb + OFF_S3_SAVE) := fun a ha hdisj => by
      rw [hoth_u6 a ha (by omega) (by omega)]
      exact hmo_u5_p0 a ha (by omega)
    have hsav_u6_p0 : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x22 → r ≠ .x23 → r ≠ .x25 → r ≠ .x26 →
        u6.getReg r = p0.getReg r := fun r hr h1 h22 h23 h25 h26 =>
      (hsav_u6 r hr).trans (hsav_u5_p0 r hr h1 h22 h23 h25 h26)
    have rTo36 : GuardedRunsLe regions image p0 u6 80000 80000 :=
      (((((((GuardedRunsLe.of_exact ((rc1.thenDo rc2).thenDo rc3)).thenDo rc4).thenDo
        (GuardedRunsLe.of_exact (((rc5.thenDo rm1).thenDo rm2).thenDo rm3))).thenDo rm4).thenDo
        ((GuardedRunsLe.of_exact (rm5.thenDo rm6)).thenDo rm7)).thenDo
        (GuardedRunsLe.of_exact ru15)).thenDo ru6).mono (by omega) (by omega)
    by_cases hpsiDvd : (getU s (sb + OFF_P_LIMBS) 4 : Int) ∣ stridedDotS4 s (sb + OFF_PSI_ARR) 32 wPtr m
    · have hx10_u6_1 : u6.getReg .x10 = 1#64 := by rw [hx10_u6]; simp only [hremPsi_iff.mpr hpsiDvd, ↓reduceIte]
      obtain ⟨u7, ru7, hpcu7, hmu7, hru7⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice h.drv (k := 36) (by decide) hpcu6) hpcu6
          (by rw [hx10_u6_1, getReg_x0]; decide)
      obtain ⟨u8, ru8, hpcu8, hmu8, hx24_u8, hru8⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice h.drv (k := 37) (by decide) hpcu7) hpcu7 (by decide)
      -- 4. Check 3: loop `i = 0..k-1` reconstructing `vOut[i]` [38..77]
      have hrem_ind : ∀ (rem : Nat) (hrem : rem ≤ k),
          ∀ (st : State),
            st.pc = (if k - rem < k then pcAt (base + 38) else pcAt (base + 78)) →
            MemOnlyIn p0 st (sb + OFF_STEP3_SCRATCH) (sb + OFF_S3_SAVE) →
            (∀ j, j < k - rem → step3CoordValid s sb wPtr k m j (rdW st (sb + OFF_S3_VOUT + 8 * j))) →
            st.getReg .x8 = BitVec.ofNat 64 wPtr → st.getReg .x9 = BitVec.ofNat 64 m →
            st.getReg .x18 = BitVec.ofNat 64 k → st.getReg .x19 = BitVec.ofNat 64 outPtr →
            st.getReg .x20 = BitVec.ofNat 64 (sb + OFF_P_LIMBS) →
            st.getReg .x21 = BitVec.ofNat 64 (sb + OFF_S3_VOUT) →
            st.getReg .x24 = BitVec.ofNat 64 (k - rem) → st.getReg .x27 = BitVec.ofNat 64 sb →
            st.getReg .x2 = s.getReg .x2 ∧ st.getReg .x3 = s.getReg .x3 ∧ st.getReg .x4 = s.getReg .x4 →
            ∃ sf : State, GuardedRunsLe regions image st sf (rem * 78000) (rem * 78000) ∧
              MemOnlyIn p0 sf (sb + OFF_STEP3_SCRATCH) (sb + OFF_S3_SAVE) ∧
              sf.getReg .x18 = BitVec.ofNat 64 k ∧ sf.getReg .x19 = BitVec.ofNat 64 outPtr ∧
              sf.getReg .x20 = BitVec.ofNat 64 (sb + OFF_P_LIMBS) ∧
              sf.getReg .x21 = BitVec.ofNat 64 (sb + OFF_S3_VOUT) ∧
              sf.getReg .x27 = BitVec.ofNat 64 sb ∧
              sf.getReg .x2 = s.getReg .x2 ∧ sf.getReg .x3 = s.getReg .x3 ∧ sf.getReg .x4 = s.getReg .x4 ∧
              (if ∀ j, k - rem ≤ j → j < k → ∃ v : BitVec 64, step3CoordValid s sb wPtr k m j v then
                  sf.pc = pcAt (base + 78) ∧
                  ∀ j, j < k → step3CoordValid s sb wPtr k m j (rdW sf (sb + OFF_S3_VOUT + 8 * j))
               else sf.pc = pcAt (base + 99)) := by
        intro rem
        induction rem with
        | zero =>
          intro _ st hpcst hmost hdone _ _ hx18s hx19s hx20s hx21s _ hx27s hsp
          refine ⟨st, (GuardedRunsLe.zero regions image st).mono (by decide) (by decide),
            hmost, hx18s, hx19s, hx20s, hx21s, hx27s, hsp.1, hsp.2.1, hsp.2.2, ?_⟩
          simp only [Nat.sub_zero, Nat.lt_irrefl, ↓reduceIte] at hpcst hdone ⊢
          have htriv : ∀ j, k ≤ j → j < k → ∃ v : BitVec 64, step3CoordValid s sb wPtr k m j v :=
            fun j h1 h2 => by omega
          rw [ite_eq_left_iff.mpr (fun hn => absurd htriv hn)]
          exact ⟨hpcst, hdone⟩
        | succ r ih =>
          intro hr st hpcst hmost hdone hx8s hx9s hx18s hx19s hx20s hx21s hx24s hx27s hsp
          set cur := k - (r + 1)
          have hcurLt : cur < k := by omega
          have hpc38 : st.pc = pcAt (base + 38) := by simpa only [hcurLt, ↓reduceIte] using hpcst
          obtain ⟨st', rst', hmost', hprev', hsav', hres'⟩ :=
            s3_reconCoord_step (regions := regions) h hVoutBuf hAccBuf hQBuf hRemBuf hpBuf hwBuf
              (fun j hj => hPB0Buf j hj cur hcurLt) hdisjWS3 hsbEnd hcodeEnd hpPos hm1 hm65 hk65 hcurLt
              (hmo0.trans (hmost.mono (le_refl _) (by omega)))
              hpc38 hx8s hx9s hx18s hx20s hx21s hx24s hx27s
          have hmo_p0' : MemOnlyIn p0 st' (sb + OFF_STEP3_SCRATCH) (sb + OFF_S3_SAVE) := hmost.trans hmost'
          by_cases hexCur : ∃ v : BitVec 64, step3CoordValid s sb wPtr k m cur v
          · simp only [step3CoordValid] at hexCur
            simp only [hexCur, ↓reduceIte] at hres'
            rcases hres' with ⟨hpc', hx24', hvalCur⟩
            have hnextEq : cur + 1 = k - r := by omega
            obtain ⟨sf, rsf, hmosf, hx18f, hx19f, hx20f, hx21f, hx27f, hx2f, hx3f, hx4f, hressf⟩ :=
              ih (by omega) st' (by rw [← hnextEq]; exact hpc') hmo_p0'
                (fun j hj => by
                  by_cases hje : j = cur
                  · subst hje; exact hvalCur
                  · rw [hprev' j (by omega)]; exact hdone j (by omega))
                ((hsav' .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx8s)
                ((hsav' .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx9s)
                ((hsav' .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx18s)
                ((hsav' .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19s)
                ((hsav' .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx20s)
                ((hsav' .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx21s)
                (by rw [← hnextEq]; exact hx24')
                ((hsav' .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx27s)
                ⟨(hsav' .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsp.1,
                 (hsav' .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsp.2.1,
                 (hsav' .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsp.2.2⟩
            have hiff : (∀ j, cur ≤ j → j < k → ∃ v : BitVec 64, step3CoordValid s sb wPtr k m j v) ↔
                (∀ j, k - r ≤ j → j < k → ∃ v : BitVec 64, step3CoordValid s sb wPtr k m j v) := by
              constructor
              · intro ha j hj1 hj2; exact ha j (by omega) hj2
              · intro ha j hj1 hj2
                by_cases hje : j = cur
                · subst hje; exact hexCur
                · exact ha j (by omega) hj2
            refine ⟨sf, (rst'.thenDo rsf).mono (by omega) (by omega), hmosf, hx18f, hx19f, hx20f, hx21f, hx27f,
              hx2f, hx3f, hx4f, ?_⟩
            simp only [hiff]; exact hressf
          · have hfailAll : ¬(∀ j, cur ≤ j → j < k → ∃ v : BitVec 64, step3CoordValid s sb wPtr k m j v) :=
              fun ha => hexCur (ha cur (le_refl _) hcurLt)
            simp only [step3CoordValid] at hexCur
            simp only [hexCur, ↓reduceIte] at hres'
            refine ⟨st', rst'.mono (by omega) (by omega), hmo_p0',
              (hsav' .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx18s,
              (hsav' .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19s,
              (hsav' .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx20s,
              (hsav' .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx21s,
              (hsav' .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx27s,
              (hsav' .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsp.1,
              (hsav' .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsp.2.1,
              (hsav' .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hsp.2.2,
              by simp only [hfailAll, ↓reduceIte]; exact hres'⟩
      obtain ⟨rF, rrF, hmo_rF, hx18_rF, hx19_rF, hx20_rF, hx21_rF, hx27_rF, hx2_rF, hx3_rF, hx4_rF, hres_rF⟩ :=
        hrem_ind k (le_refl k) u8 (by rw [Nat.sub_self]; simp only [show 0 < k by omega, ↓reduceIte]; exact hpcu8)
          (hmo_u6_p0.trans (MemOnlyIn.of_mem_eq (hmu8.trans hmu7) _ _))
          (fun _ hj => by rw [Nat.sub_self] at hj; exact absurd hj (Nat.not_lt_zero _))
          ((hru8 .x8 (by decide)).trans ((hru7 .x8).trans ((hsav_u6_p0 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx8_0)))
          ((hru8 .x9 (by decide)).trans ((hru7 .x9).trans ((hsav_u6_p0 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx9_0)))
          ((hru8 .x18 (by decide)).trans ((hru7 .x18).trans ((hsav_u6_p0 .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx18_0)))
          ((hru8 .x19 (by decide)).trans ((hru7 .x19).trans ((hsav_u6_p0 .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19_0)))
          ((hru8 .x20 (by decide)).trans ((hru7 .x20).trans ((hsav_u6_p0 .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx20_0)))
          ((hru8 .x21 (by decide)).trans ((hru7 .x21).trans ((hsav_u6_p0 .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx21_0)))
          (by rw [Nat.sub_self, hx24_u8, sext12_zero])
          ((hru8 .x27 (by decide)).trans ((hru7 .x27).trans ((hsav_u6_p0 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx27_0)))
          ⟨(hru8 .x2 (by decide)).trans ((hru7 .x2).trans ((hsav_u6_p0 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx2_0)),
           (hru8 .x3 (by decide)).trans ((hru7 .x3).trans ((hsav_u6_p0 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx3_0)),
           (hru8 .x4 (by decide)).trans ((hru7 .x4).trans ((hsav_u6_p0 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx4_0))⟩
      rw [Nat.sub_self] at hres_rF
      have rTo78 : GuardedRunsLe regions image p0 rF 5200000 5200000 :=
        ((rTo36.thenDo (GuardedRunsLe.of_exact (ru7.thenDo ru8))).thenDo rrF).mono (by omega) (by omega)
      by_cases hAllCoord : ∀ j, 0 ≤ j → j < k → ∃ v : BitVec 64, step3CoordValid s sb wPtr k m j v
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hAllCoord hn)] at hres_rF
        rcases hres_rF with ⟨hpc78, hVvalid⟩
        -- Uniqueness of reconstructed `v` (since `p > 0`!)
        have hv_uniq : ∀ (v : Fin k → BitVec 64), (∀ i : Fin k, step3CoordValid s sb wPtr k m i.val (v i)) →
            ∀ i : Fin k, v i = rdW rF (sb + OFF_S3_VOUT + 8 * i.val) := fun v hv i => by
          have h1 := hv i; have h2 := hVvalid i.val i.isLt
          unfold step3CoordValid at h1 h2
          have htoInt : (v i).toInt = (rdW rF (sb + OFF_S3_VOUT + 8 * i.val)).toInt :=
            mul_left_cancel₀ (Int.ofNat_ne_zero.mpr (by omega)) (h1.trans h2.symm)
          exact BitVec.eq_of_toInt_eq htoInt
        -- 5. Check 4: v ≠ 0 [78..81] & N_sq ≤ T_sq [82..88]
        obtain ⟨k1, rk1, hpck1, hmk1, hx10_k1, hrk1⟩ :=
          step_mv_ex (regions := regions) (fetch_of_slice h.drv (k := 78) (by decide) hpc78) hpc78 (by decide)
        obtain ⟨k2, rk2, hpck2, hmk2, hx11_k2, hrk2⟩ :=
          step_mv_ex (regions := regions) (fetch_of_slice h.drv (k := 79) (by decide) hpck1) hpck1 (by decide)
        have hpcNZ2 : pcAt (base + 80) + signExtend21 (relJalOff 80 S3_OFF_VEC_NZ) = pcAt (base + S3_OFF_VEC_NZ) :=
          pcAt_jl base rfl (by decide) (by decide)
        obtain ⟨k3, rk3, hpck3, hmk3, hx1_k3, hrk3⟩ :=
          step_jal_ex (regions := regions) (fetch_of_slice h.drv (k := 80) (by decide) hpck2) hpck2 hpcNZ2 (by decide)
        have hVoutK : BufOk regions image (sb + OFF_S3_VOUT) k false := by
          simpa only [Nat.mul_zero, Nat.add_zero] using hVoutBuf.toRead.sub (off := 0) (n := k) (by omega)
        have hVoutEnd : sb + OFF_S3_VOUT + 8 * k < 2 ^ 64 := by
          linarith only [hOff.1, hOff.2.2.2.2.2.1, hsbEnd, hk65]
        have hcodeRet81 : 0x1000 + 4 * (base + 78 + 1 + 1 + 1) < 2 ^ 64 := by linarith only [hcodeEnd]
        obtain ⟨k4, rk4, hpck4, hmk4, hsav_k4, hx10_k4⟩ :=
          vecNonzero_spec (regions := regions) h.nz hVoutK hk1 hVoutEnd
            hcodeRet81 hpck3 hx1_k3
            ((hrk3 .x10 (by decide)).trans ((hrk2 .x10 (by decide)).trans (hx10_k1.trans hx21_rF)))
            ((hrk3 .x11 (by decide)).trans (hx11_k2.trans ((hrk1 .x18 (by decide)).trans hx18_rF)))
        have hmk4_rF : k4.mem = rF.mem := hmk4.trans (hmk3.trans (hmk2.trans hmk1))
        have hvnz_iff : (∃ j, j < k ∧ rdW k3 (sb + OFF_S3_VOUT + 8 * j) ≠ 0#64) ↔
            (∃ i : Fin k, rdW rF (sb + OFF_S3_VOUT + 8 * i.val) ≠ 0#64) := by
          constructor
          · rintro ⟨j, hj, hne⟩; refine ⟨⟨j, hj⟩, ?_⟩
            simpa only [rdW, MachineState.getMem, hmk3, hmk2, hmk1] using hne
          · rintro ⟨i, hne⟩; refine ⟨i.val, i.isLt, ?_⟩
            simpa only [rdW, MachineState.getMem, hmk3, hmk2, hmk1] using hne
        have hsav_k4_rF : ∀ r, IsBabaiSaved r → r ≠ .x1 → k4.getReg r = rF.getReg r := fun r hr h1 => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 := by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl <;> decide
          exact (hsav_k4 r hr).trans ((hrk3 r h1).trans ((hrk2 r hne.2).trans (hrk1 r hne.1)))
        by_cases hvnz : ∃ i : Fin k, rdW rF (sb + OFF_S3_VOUT + 8 * i.val) ≠ 0#64
        · have hx10_k4_1 : k4.getReg .x10 = 1#64 := by rw [hx10_k4]; simp only [hvnz_iff.mpr hvnz, ↓reduceIte]
          obtain ⟨k5, rk5, hpck5, hmk5, hrk5⟩ :=
            step_beq_nt_ex (regions := regions) (fetch_of_slice h.drv (k := 81) (by decide) hpck4) hpck4
              (by rw [hx10_k4_1, getReg_x0]; decide)
          obtain ⟨n1, rn1, hpcn1, hmn1, hx10_n1, hrn1⟩ :=
            step_mv_ex (regions := regions) (fetch_of_slice h.drv (k := 82) (by decide) hpck5) hpck5 (by decide)
          obtain ⟨n2, rn2, hpcn2, hmn2, hx11_n2, hrn2⟩ :=
            step_mv_ex (regions := regions) (fetch_of_slice h.drv (k := 83) (by decide) hpcn1) hpcn1 (by decide)
          obtain ⟨n3, rn3, hpcn3, hmn3, hx5_n3, hrn3⟩ :=
            step_addi_ex (regions := regions) (fetch_of_slice h.drv (k := 84) (by decide) hpcn2) hpcn2 (by decide)
          have hx5_n3eq : n3.getReg .x5 = BitVec.ofNat 64 (sb + OFF_P_LIMBS + 2000) := by
            rw [hx5_n3, hrn2 .x20 (by decide), hrn1 .x20 (by decide), hrk5 .x20,
                hsav_k4_rF .x20 (by decide) (by decide), hx20_rF, bv64_add_sext12_nat (by decide)]
          obtain ⟨n4, rn4, hpcn4, hmn4, hx12_n4, hrn4⟩ :=
            step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 85) (by decide) hpcn3) hpcn3 hTsqBuf
              (i := 0) (by decide) (by rw [hx5_n3eq, bv64_add_sext12_nat (by decide)]; congr 1) (by decide)
          obtain ⟨n5, rn5, hpcn5, hmn5, hx13_n5, hrn5⟩ :=
            step_ld_buf_ex (regions := regions) (fetch_of_slice h.drv (k := 86) (by decide) hpcn4) hpcn4 hTsqBuf
              (i := 1) (by decide) (by rw [hrn4 .x5 (by decide), hx5_n3eq, bv64_add_sext12_nat (by decide)]; congr 1) (by decide)
          have hpcNsq : pcAt (base + 87) + signExtend21 (relJalOff 87 S3_OFF_NORMSQ) = pcAt (base + S3_OFF_NORMSQ) :=
            pcAt_jl base rfl (by decide) (by decide)
          obtain ⟨n6, rn6, hpcn6, hmn6, hx1_n6, hrn6⟩ :=
            step_jal_ex (regions := regions) (fetch_of_slice h.drv (k := 87) (by decide) hpcn5) hpcn5 hpcNsq (by decide)
          have rn16 := (((((rk5.thenDo rn1).thenDo rn2).thenDo rn3).thenDo rn4).thenDo rn5).thenDo rn6
          have hmn6_rF : n6.mem = rF.mem :=
            hmn6.trans (hmn5.trans (hmn4.trans (hmn3.trans (hmn2.trans (hmn1.trans (hmk5.trans hmk4_rF))))))
          have htsq_lo : n6.getReg .x12 = rdW s (sb + OFF_T_SQ) := by
            rw [hrn6 .x12 (by decide), hrn5 .x12 (by decide), hx12_n4]
            unfold rdW MachineState.getMem; rw [hmn3, hmn2, hmn1, hmk5, hmk4_rF]
            rw [show sb + OFF_T_SQ + 8 * 0 = sb + OFF_T_SQ by omega]
            exact (hmo0.trans (hmo_rF.mono (le_refl _) (by omega)))
              (sb + OFF_T_SQ) (by omega) (Or.inl (by omega))
          have htsq_hi : n6.getReg .x13 = rdW s (sb + OFF_T_SQ + 8) := by
            rw [hrn6 .x13 (by decide), hx13_n5]
            unfold rdW MachineState.getMem; rw [hmn4, hmn3, hmn2, hmn1, hmk5, hmk4_rF]
            exact (hmo0.trans (hmo_rF.mono (le_refl _) (by omega)))
              (sb + OFF_T_SQ + 8) (by omega) (Or.inl (by omega))
          have hcodeRet88 : 0x1000 + 4 * (base + 78 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) < 2 ^ 64 := by
            linarith only [hcodeEnd]
          obtain ⟨n7, rn7, hpcn7, hmn7, hsav_n7, hx10_n7⟩ :=
            normSq192Le_spec (regions := regions) h.nsq hVoutK hk1 hk65
              hVoutEnd hcodeRet88 hpcn6 hx1_n6
              (by rw [hrn6 .x10 (by decide), hrn5 .x10 (by decide), hrn4 .x10 (by decide), hrn3 .x10 (by decide),
                      hrn2 .x10 (by decide), hx10_n1, hrk5 .x21, hsav_k4_rF .x21 (by decide) (by decide), hx21_rF])
              (by rw [hrn6 .x11 (by decide), hrn5 .x11 (by decide), hrn4 .x11 (by decide), hrn3 .x11 (by decide),
                      hx11_n2, hrn1 .x18 (by decide), hrk5 .x18, hsav_k4_rF .x18 (by decide) (by decide), hx18_rF])
              htsq_lo htsq_hi
          have hmn7_rF : n7.mem = rF.mem := hmn7.trans hmn6_rF
          have hnsq_eq : vecSqNormNat n6 (sb + OFF_S3_VOUT) k =
              ∑ i : Fin k, (rdW rF (sb + OFF_S3_VOUT + 8 * i.val)).toInt.natAbs ^ 2 := by
            unfold vecSqNormNat
            rw [Finset.sum_fin_eq_sum_range]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjlt : j < k := Finset.mem_range.mp hj
            simp only [hjlt, ↓reduceDIte]
            unfold rdW MachineState.getMem; rw [hmn6_rF]
          have hsav_n7_rF : ∀ r, IsBabaiSaved r → r ≠ .x1 → n7.getReg r = rF.getReg r := fun r hr h1 => by
            have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl <;> decide
            exact (hsav_n7 r hr).trans ((hrn6 r h1).trans ((hrn5 r hne.2.2.2.2).trans ((hrn4 r hne.2.2.2.1).trans
              ((hrn3 r hne.1).trans ((hrn2 r hne.2.2.1).trans ((hrn1 r hne.2.1).trans ((hrk5 r).trans (hsav_k4_rF r hr h1))))))))
          have rTo88 : GuardedRunsLe regions image p0 n7 5203000 5203000 :=
            (((rTo78.thenDo ((GuardedRunsLe.of_exact ((rk1.thenDo rk2).thenDo rk3)).thenDo rk4)).thenDo
              (GuardedRunsLe.of_exact rn16)).thenDo rn7).mono (by omega) (by omega)
          by_cases hnsq : (∑ i : Fin k, (rdW rF (sb + OFF_S3_VOUT + 8 * i.val)).toInt.natAbs ^ 2) ≤
              (rdW s (sb + OFF_T_SQ)).toNat + (rdW s (sb + OFF_T_SQ + 8)).toNat * 2 ^ 64
          · -- SUCCESS PATH! Copy vOut → outPtr [89..98], epilogue [100..113], return 1#64!
            have hx10_n7_1 : n7.getReg .x10 = 1#64 := by rw [hx10_n7, hnsq_eq]; simp only [hnsq, ↓reduceIte]
            obtain ⟨n8, rn8, hpcn8, hmn8, hrn8⟩ :=
              step_beq_nt_ex (regions := regions) (fetch_of_slice h.drv (k := 88) (by decide) hpcn7) hpcn7
                (by rw [hx10_n7_1, getReg_x0]; decide)
            obtain ⟨cp, rcp, hpccp, hx10cp, hmocp, hcopycp, hsavcp⟩ :=
              s3_copyOut (regions := regions) h hVoutK houtBuf hdisjOS3 hk1 hk65 hpcn8
                ((hrn8 .x18).trans ((hsav_n7_rF .x18 (by decide) (by decide)).trans hx18_rF))
                ((hrn8 .x19).trans ((hsav_n7_rF .x19 (by decide) (by decide)).trans hx19_rF))
                ((hrn8 .x21).trans ((hsav_n7_rF .x21 (by decide) (by decide)).trans hx21_rF))
            have hsave_cp : ∀ j, j < 12 → rdW cp (sb + OFF_S3_SAVE + 8 * j) = rdW p0 (sb + OFF_S3_SAVE + 8 * j) :=
              fun j hj => by
                have hSaveLt : sb + OFF_S3_SAVE + 8 * j < 2 ^ 64 := by
                  linarith only [hOff.2.2.2.2.1, hOff.2.2.2.2.2.1, hsbEnd, hj]
                have hSaveDisj : sb + OFF_S3_SAVE + 8 * j < outPtr ∨ outPtr + 8 * k ≤ sb + OFF_S3_SAVE + 8 * j :=
                  hdisjOS3.imp (fun h => by linarith only [h, hOff.2.2.2.2.1, hj]) (fun h => by linarith only [h, hOff.2.2.2.2.1])
                rw [hmocp (sb + OFF_S3_SAVE + 8 * j) hSaveLt hSaveDisj]
                have h1 : rdW n8 (sb + OFF_S3_SAVE + 8 * j) = rdW rF (sb + OFF_S3_SAVE + 8 * j) := by
                  unfold rdW MachineState.getMem; rw [hmn8, hmn7_rF]
                rw [h1]
                exact hmo_rF (sb + OFF_S3_SAVE + 8 * j) hSaveLt (Or.inr (by omega))
            obtain ⟨sf, rf, hpcf, hmfs, hx10f, hsavf⟩ :=
              s3_epilogue h hSaveBuf.toRead hret hpccp
                ((hsavcp .x21 (by decide)).trans ((hrn8 .x21).trans ((hsav_n7_rF .x21 (by decide) (by decide)).trans hx21_rF)))
                hra
                ⟨by rw [hsave_cp 0 (by decide)]; exact hsav0, by rw [hsave_cp 1 (by decide)]; exact hsav1,
                 by rw [hsave_cp 2 (by decide)]; exact hsav2, by rw [hsave_cp 3 (by decide)]; exact hsav3,
                 by rw [hsave_cp 4 (by decide)]; exact hsav4, by rw [hsave_cp 5 (by decide)]; exact hsav5,
                 by rw [hsave_cp 6 (by decide)]; exact hsav6, by rw [hsave_cp 7 (by decide)]; exact hsav7,
                 by rw [hsave_cp 8 (by decide)]; exact hsav8, by rw [hsave_cp 9 (by decide)]; exact hsav9,
                 by rw [hsave_cp 10 (by decide)]; exact hsav10, by rw [hsave_cp 11 (by decide)]; exact hsav11⟩
                ((hsavcp .x27 (by decide)).trans ((hrn8 .x27).trans ((hsav_n7_rF .x27 (by decide) (by decide)).trans (hx27_rF.trans hx27.symm))))
                ⟨(hsavcp .x2 (by decide)).trans ((hrn8 .x2).trans ((hsav_n7_rF .x2 (by decide) (by decide)).trans hx2_rF)),
                 (hsavcp .x3 (by decide)).trans ((hrn8 .x3).trans ((hsav_n7_rF .x3 (by decide) (by decide)).trans hx3_rF)),
                 (hsavcp .x4 (by decide)).trans ((hrn8 .x4).trans ((hsav_n7_rF .x4 (by decide) (by decide)).trans hx4_rF))⟩
            have hout_eq : ∀ i : Fin k, rdW sf (outPtr + 8 * i.val) = rdW rF (sb + OFF_S3_VOUT + 8 * i.val) := fun i => by
              have : rdW sf (outPtr + 8 * i.val) = rdW cp (outPtr + 8 * i.val) := by
                unfold rdW MachineState.getMem; rw [hmfs]
              rw [this, hcopycp i.val i.isLt]; unfold rdW MachineState.getMem; rw [hmn8, hmn7_rF]
            have hVer : Step3Verified s sb wPtr k m (fun i => rdW sf (outPtr + 8 * i.val)) := by
              refine ⟨hnz, hpsiDvd, fun i => by dsimp only; rw [hout_eq i]; exact hVvalid i.val i.isLt, ?_, ?_⟩
              · rcases hvnz with ⟨i, hne⟩; exact ⟨i, by dsimp only; rw [hout_eq i]; exact hne⟩
              · simpa only [hout_eq] using hnsq
            have hexVer : ∃ v : Fin k → BitVec 64, Step3Verified s sb wPtr k m v := ⟨_, hVer⟩
            refine ⟨sf, ((((GuardedRunsLe.of_exact rp0).thenDo rTo88).thenDo
                ((GuardedRunsLe.of_exact rn8).thenDo rcp)).thenDo (GuardedRunsLe.of_exact rf)).mono
                (by omega) (by omega),
              hpcf, fun a ha hs3 hout => ?_, hsavf, ?_⟩
            · have h1 : rdW sf a = rdW cp a := by unfold rdW MachineState.getMem; rw [hmfs]
              rw [h1, hmocp a ha hout]
              have h2 : rdW n8 a = rdW rF a := by unfold rdW MachineState.getMem; rw [hmn8, hmn7_rF]
              rw [h2]
              exact (hmo0.trans (hmo_rF.mono (le_refl _) (by linarith only [hOff.2.2.2.2.1]))) a ha hs3
            · simp only [hexVer, ↓reduceIte]; exact ⟨hx10f.trans hx10cp, hVer⟩
          · -- Fail Check 4b: N_sq > T_sq
            have hx10_n7_0 : n7.getReg .x10 = 0#64 := by rw [hx10_n7, hnsq_eq]; simp only [hnsq, ↓reduceIte]
            obtain ⟨n8, rn8, hpcn8, hmn8, hrn8⟩ :=
              step_beq_taken_ex (regions := regions) (fetch_of_slice h.drv (k := 88) (by decide) hpcn7) hpcn7
                (by rw [hx10_n7_0, getReg_x0]) (pcAt_br base (by omega) (by decide) (by decide))
            exact hfail_exit n8 5203001 (by decide)
              ((rTo88.thenDo (GuardedRunsLe.of_exact rn8)).mono (by omega) (by omega)) hpcn8
              (hmo_rF.trans (MemOnlyIn.of_mem_eq (hmn8.trans hmn7_rF) _ _))
              ((hrn8 .x21).trans ((hsav_n7_rF .x21 (by decide) (by decide)).trans hx21_rF))
              ((hrn8 .x27).trans ((hsav_n7_rF .x27 (by decide) (by decide)).trans hx27_rF))
              ⟨(hrn8 .x2).trans ((hsav_n7_rF .x2 (by decide) (by decide)).trans hx2_rF),
               (hrn8 .x3).trans ((hsav_n7_rF .x3 (by decide) (by decide)).trans hx3_rF),
               (hrn8 .x4).trans ((hsav_n7_rF .x4 (by decide) (by decide)).trans hx4_rF)⟩
              (by rintro ⟨v, _, _, hvC, _, hvN⟩; apply hnsq
                  simpa only [hv_uniq v hvC] using hvN)
        · -- Fail Check 4a: v == 0
          have hx10_k4_0 : k4.getReg .x10 = 0#64 := by rw [hx10_k4]; simp only [hvnz_iff.not.mpr hvnz, ↓reduceIte]
          obtain ⟨k5, rk5, hpck5, hmk5, hrk5⟩ :=
            step_beq_taken_ex (regions := regions) (fetch_of_slice h.drv (k := 81) (by decide) hpck4) hpck4
              (by rw [hx10_k4_0, getReg_x0]) (pcAt_br base (by omega) (by decide) (by decide))
          exact hfail_exit k5 5201000 (by decide)
            (((rTo78.thenDo ((GuardedRunsLe.of_exact ((rk1.thenDo rk2).thenDo rk3)).thenDo rk4)).thenDo
              (GuardedRunsLe.of_exact rk5)).mono (by omega) (by omega)) hpck5
            (hmo_rF.trans (MemOnlyIn.of_mem_eq (hmk5.trans hmk4_rF) _ _))
            ((hrk5 .x21).trans ((hsav_k4_rF .x21 (by decide) (by decide)).trans hx21_rF))
            ((hrk5 .x27).trans ((hsav_k4_rF .x27 (by decide) (by decide)).trans hx27_rF))
            ⟨(hrk5 .x2).trans ((hsav_k4_rF .x2 (by decide) (by decide)).trans hx2_rF),
             (hrk5 .x3).trans ((hsav_k4_rF .x3 (by decide) (by decide)).trans hx3_rF),
             (hrk5 .x4).trans ((hsav_k4_rF .x4 (by decide) (by decide)).trans hx4_rF)⟩
            (by rintro ⟨v, _, _, hvC, ⟨i, hne⟩, _⟩; apply hvnz; exact ⟨i, by rw [← hv_uniq v hvC i]; exact hne⟩)
      · -- Fail Check 3: some coord failed exact div / int64 range
        rw [ite_eq_right_iff.mpr (fun h => absurd h hAllCoord)] at hres_rF
        exact hfail_exit rF 5200000 (by decide) rTo78 hres_rF hmo_rF hx21_rF hx27_rF ⟨hx2_rF, hx3_rF, hx4_rF⟩
          (by rintro ⟨v, _, _, hvC, _, _⟩; apply hAllCoord; intro j _ hj; exact ⟨v ⟨j, hj⟩, hvC ⟨j, hj⟩⟩)
    · -- Fail Check 2: ¬(p ∣ ⟨ψ, w⟩)
      have hx10_u6_0 : u6.getReg .x10 = 0#64 := by rw [hx10_u6]; simp only [hremPsi_iff.not.mpr hpsiDvd, ↓reduceIte]
      obtain ⟨u7, ru7, hpcu7, hmu7, hru7⟩ :=
        step_beq_taken_ex (regions := regions) (fetch_of_slice h.drv (k := 36) (by decide) hpcu6) hpcu6
          (by rw [hx10_u6_0, getReg_x0]) (pcAt_br base (by omega) (by decide) (by decide))
      exact hfail_exit u7 80001 (by decide)
        ((rTo36.thenDo (GuardedRunsLe.of_exact ru7)).mono (by omega) (by omega)) hpcu7
        (hmo_u6_p0.trans (MemOnlyIn.of_mem_eq hmu7 _ _))
        ((hru7 .x21).trans ((hsav_u6_p0 .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx21_0))
        ((hru7 .x27).trans ((hsav_u6_p0 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx27_0))
        ⟨(hru7 .x2).trans ((hsav_u6_p0 .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx2_0),
         (hru7 .x3).trans ((hsav_u6_p0 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx3_0),
         (hru7 .x4).trans ((hsav_u6_p0 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx4_0)⟩
        (by rintro ⟨_, _, hdvd, _, _, _⟩; exact hpsiDvd hdvd)
  · -- Fail Check 1: w == 0
    have hx10_c4_0 : c4.getReg .x10 = 0#64 := by rw [hx10_c4]; simp only [hnz_iff.not.mpr hnz, ↓reduceIte]
    obtain ⟨c5, rc5, hpcc5, hmc5, hrc5⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice h.drv (k := 25) (by decide) hpcc4) hpcc4
        (by rw [hx10_c4_0, getReg_x0]) (pcAt_br base (by omega) (by decide) (by decide))
    exact hfail_exit c5 400 (by decide)
      ((((GuardedRunsLe.of_exact ((rc1.thenDo rc2).thenDo rc3)).thenDo rc4).thenDo
        (GuardedRunsLe.of_exact rc5)).mono (by omega) (by omega)) hpcc5
      (MemOnlyIn.of_mem_eq (hmc5.trans hmc4_p0) _ _)
      ((hrc5 .x21).trans ((hsav_c4_p0 .x21 (by decide) (by decide)).trans hx21_0))
      ((hrc5 .x27).trans ((hsav_c4_p0 .x27 (by decide) (by decide)).trans hx27_0))
      ⟨(hrc5 .x2).trans ((hsav_c4_p0 .x2 (by decide) (by decide)).trans hx2_0),
       (hrc5 .x3).trans ((hsav_c4_p0 .x3 (by decide) (by decide)).trans hx3_0),
       (hrc5 .x4).trans ((hsav_c4_p0 .x4 (by decide) (by decide)).trans hx4_0)⟩
      (by rintro ⟨_, hw, _, _, _, _⟩; exact hnz hw)

end Submission.Tower
