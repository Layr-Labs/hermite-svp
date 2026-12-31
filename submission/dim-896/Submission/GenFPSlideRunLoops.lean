import Submission.FPSlideDualStdSD160Bridge

/-!
# Verified 5-Level `SlideDual` Generic Frame Engine (`GenFPSlideRunLoops`)

Modular Layer-3 machine proofs for Tail-Trim (`run_sd_trim_p/d`), Phase 1/2/3 loops
(`run_sd_p1_lp`, `run_sd_p2_lp`, `run_sd_one_pass`, `run_sd_inner_lp_dirty/clean/top`),
`run_sd_tail`, `run_sd_outer_lp_clean/top`, `run_sd_push_hdr`, `run_sd_pop`, and `run_sd_dispatch_ge22`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.SlideDualCutTree
open HermiteSVP.Gen.FPSlideDualBarrier
open HermiteSVP.Gen.FPSlideDualCut106 HermiteSVP.Gen.FPSlideDualCut144 HermiteSVP.Gen.FenchelADR

-- =====================================================================
-- 3. Verified Tail-Trim Loops (`run_sd_trim_p` 3223..3259, `run_sd_trim_d` 3268..3305)
-- =====================================================================

/-- Memory modified by Tail-Trim: only `slot 16`, `slot 18`, and `frame[sp] + 56`. -/
private def TrimMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (sp : Nat) (addr : Nat) : Prop :=
  InRange addr (dlay.slot 16) (dlay.slot 16 + 8 * FP_L_W) ∨
  InRange addr (dlay.slot 18) (dlay.slot 18 + 8 * FP_L_W) ∨
  addr = dlay.frameAddr sp + 56

private theorem trimMod_to_slideRunMod {regions : MemoryRegions} {k inL outL sp : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hsp : sp < 5) {addr : Nat}
    (h : TrimMod dlay sp addr) : SlideRunMod dlay sp addr := by
  have hord : dlay.sb + 128 ≤ dlay.slot 16 ∧ dlay.slot 16 + 8 * FP_L_W ≤ dlay.slot 20 ∧
      dlay.sb + 128 ≤ dlay.slot 18 ∧ dlay.slot 18 + 8 * FP_L_W ≤ dlay.slot 20 := by
    simp only [FPLayout.slot, FPLayout.tb]; omega
  rcases h with h | h | rfl
  · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨by unfold InRange at h; omega, by unfold InRange at h; omega⟩)))
  · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨by unfold InRange at h; omega, by unfold InRange at h; omega⟩)))
  · exact Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)

private theorem not_trimMod_dAddr {regions : MemoryRegions} {k inL outL sp j l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hj : j < k) (hl : l < FP_L_W) :
    ¬ TrimMod dlay sp (dlay.dAddr j + 8 * l) := by
  have he := dlay.enumEnd_eq
  have hmul : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
  have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
  rintro (h | h | h) <;>
    (unfold InRange at *;
     simp only [FPLayout.dAddr, FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
       FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
       FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot] at h; omega)

private theorem not_trimMod_bAddr {regions : MemoryRegions} {k inL outL sp r c l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hr : r < k) (hc : c < k) (hl : l < FP_L_B) :
    ¬ TrimMod dlay sp (dlay.bAddr r c + 8 * l) := by
  have he := dlay.enumEnd_eq
  have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
    have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
    have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
    have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
    omega
  have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  rintro (h | h | h) <;>
    (unfold InRange at *;
     simp only [FPLayout.bAddr, FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
       FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
       FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot] at h; omega)

private theorem not_trimMod_muAddr {regions : MemoryRegions} {k inL outL sp i j l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hi : i < k) (hij : j < i) (hl : l < FP_L_MU) :
    ¬ TrimMod dlay sp (dlay.muAddr i j + 8 * l) := by
  have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hij
  have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
  have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
  rintro (h | h | h) <;>
    (unfold InRange at *;
     simp only [FPLayout.muAddr, FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
       FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
       FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot] at h; omega)

private theorem not_trimMod_db_ne56 {regions : MemoryRegions} {k inL outL sp addr : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hge : dlay.db ≤ addr) (hne : addr ≠ dlay.frameAddr sp + 56) :
    ¬ TrimMod dlay sp addr := by
  have he := dlay.enumEnd_eq
  rintro (h | h | h)
  · unfold InRange at h; simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
      FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot] at h hge; omega
  · unfold InRange at h; simp only [FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
      FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot] at h hge; omega
  · exact hne h

private theorem not_eq_frameDirty_bAddr {regions : MemoryRegions} {k inL outL sp r c l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hr : r < k) (hc : c < k) (hl : l < FP_L_B) :
    dlay.bAddr r c + 8 * l ≠ dlay.frameDirty sp := by
  have he := dlay.enumEnd_eq
  have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
    have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
    have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
    have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
    omega
  have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  simp only [FPLayout.bAddr, FPSlideDualLayout.frameDirty, FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
    FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega

private theorem not_eq_frameDirty_dAddr {regions : MemoryRegions} {k inL outL sp j l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hj : j < k) (hl : l < FP_L_W) :
    dlay.dAddr j + 8 * l ≠ dlay.frameDirty sp := by
  have he := dlay.enumEnd_eq
  have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
  have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
  simp only [FPLayout.dAddr, FPSlideDualLayout.frameDirty, FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
    FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase]; omega

private theorem not_eq_frameDirty_muAddr {regions : MemoryRegions} {k inL outL sp i j l : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (hi : i < k) (hij : j < i) (hl : l < FP_L_MU) :
    dlay.muAddr i j + 8 * l ≠ dlay.frameDirty sp := by
  have he := dlay.enumEnd_eq; have htri := dlay.muTriIdx_lt hi hij
  have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
  have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
  simp only [FPLayout.muAddr, FPSlideDualLayout.frameDirty, FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
    FPLayout.sbEnd]; omega

theorem pc_branch_bwd {idx off target : Nat} (hlo : 4096 ≤ off) (hhi : off < 8192)
    (hidx : 4096 + 4 * idx < 2 ^ 64)
    (ht : 4096 + 4 * target + (8192 - off) = 4096 + 4 * idx) :
    BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 (BitVec.ofNat 13 off) =
      BitVec.ofNat 64 (4096 + 4 * target) := by
  have hse : (signExtend13 (BitVec.ofNat 13 off)).toNat = 2 ^ 64 - (8192 - off) := by
    have hmsb : (BitVec.ofNat 13 off).msb = true := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
      exact decide_eq_true (by omega)
    simp only [signExtend13, BitVec.toNat_signExtend, hmsb, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hse]
  omega

/-- Verified Primal Tail-Trim loop (`lbl_sd_trim_p = 3223..3259`), `sp < 5`, `[base, stop) ⊆ [0, hi)`. -/
theorem run_sd_trim_p {regions : MemoryRegions} {k inL outL sp ret base stop hi b1 cut rep : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {R : Fin k → Fin k → Int} {D : Nat → Int}
    (hdet : (Matrix.of R).det ≠ 0) (hsp : sp < 5) (hbase_cut : base < cut) (hstop_hi : stop ≤ hi) (hhi_k : hi ≤ k)
    (hLW_pos : 0 < FP_L_W) (hLW_lt : FP_L_W < 2 ^ 60)
    (hD_err : ∀ r (hr : r < hi), 0 < D r ∧ 1000 * D r < (2 : Int) ^ (64 * FP_L_W - 1) ∧
      (9999999 / 10000000 : ℝ) * (gsSqQ R r (by omega) : ℝ) ≤ (D r : ℝ) / (2 : ℝ) ^ FP_P ∧
      (D r : ℝ) / (2 : ℝ) ^ FP_P ≤ (10000001 / 10000000 : ℝ) * (gsSqQ R r (by omega) : ℝ)) :
    ∀ (rem : Nat) (s : State),
      cut + rem ≤ stop →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_trim_p) →
      FPRegs dlay.toFPLayout s →
      rdW s (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) →
      FrameHdr dlay sp ret 0 base stop b1 cut rep s →
      rdW s (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (cut + rem) →
      (∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j) →
      ∃ (sf : State) (trimStop : Nat),
        GuardedRunsLe regions s sf
          (35 + rem * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)))
          (35 + rem * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ∧
        cut ≤ trimStop ∧ trimStop ≤ cut + rem ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (TrimMod dlay sp) ∧
        rdW sf (dlay.frameAddr sp + 56) = BitVec.ofNat 64 trimStop ∧
        (∀ j, trimStop ≤ j → j < cut + rem → (9989 / 10000 : ℝ) * gsSqR R base ≤ gsSqR R j) ∧
        ((trimStop = cut ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_trim_clean)) ∨
         (cut < trimStop ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_final_p) ∧
           gsSqR R (trimStop - 1) ≤ gsSqR R base)) := by
  have hdb_lt := dlay.db_lt_pow64
  have hsl16_ok : BufOk regions (dlay.slot 16) FP_L_W true := by simpa using dlay.slot_ok (idx := 16) (w := 1) (by decide)
  have hsl18_ok : BufOk regions (dlay.slot 18) FP_L_W true := by simpa using dlay.slot_ok (idx := 18) (w := 1) (by decide)
  have hf_56w := dlay.dbHdr82_ok.word (show 32 + 10 * sp + 7 < 82 by omega)
  have hf_56r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 7 < 82 by omega)
  have hf_40r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 5 < 82 by omega)
  have hf_16r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 2 < 82 by omega)
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha40 : dlay.db + 8 * (32 + 10 * sp + 5) = dlay.frameAddr sp + 40 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  rw [ha56] at hf_56w hf_56r; rw [ha40] at hf_40r; rw [ha16] at hf_16r
  intro rem
  induction rem with
  | zero =>
    intro s hle hpc hregs hsp_w hhdr h56 hD
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3223) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3223
      (pc_jal_bwd (idx := 3223) (off := 2091940) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3224) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3224
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 3225) (addr := dlay.frameAddr sp + 40) (by omega) hpc2 dec_3225
      (by rw [hr2 .x6 (by decide), hx6_1v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hge_ok : ¬ BitVec.slt (s3.getReg .x29) (s3.getReg .x28) := by
      rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hcut, hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56, Nat.add_zero]
      intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mp hlt; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 3226) (target := lbl_sd_trim_clean) (by omega) hpc3 dec_3226
      (Or.inl ⟨hge_ok, pc_branch_fwd (idx := 3226) (off := 344) (target := 3312) (by decide) (by omega)⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans hm3_s
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    exact ⟨s4, cut, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      le_rfl, by omega, hregs4, MemExcept.of_mem_eq hm4_s _, (rdW_of_mem_eq hm4_s _).trans (by simpa using h56),
      fun _ h1 h2 => by omega, Or.inl ⟨rfl, hpc4⟩⟩
  | succ rem' ih =>
    intro s hle hpc hregs hsp_w hhdr h56 hD
    let cur := cut + (rem' + 1)
    have hcur_gt : cut < cur := by dsimp [cur]; omega
    have hcur_hi : cur ≤ hi := by dsimp [cur]; omega
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3223) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3223
      (pc_jal_bwd (idx := 3223) (off := 2091940) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3224) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3224
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 3225) (addr := dlay.frameAddr sp + 40) (by omega) hpc2 dec_3225
      (by rw [hr2 .x6 (by decide), hx6_1v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
    have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 cur := by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56]
    have hx29_3v : s3.getReg .x29 = BitVec.ofNat 64 cut := by rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hcut]
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 3226) (target := 3227) (by omega) hpc3 dec_3226
      (Or.inr ⟨by rw [hx29_3v, hx28_3]; exact (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mpr hcur_gt, rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3227) (a := cur) (off := 1)
      (by omega) hpc4 dec_3227 ((hr4 .x28).trans hx28_3) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_mul_nat_ex (idx := 3228) (by omega) hpc5 dec_3228 hx7_5 ((hr5 .x18 (by decide)).trans hregs4.hx18) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 3229) (by omega) hpc6 dec_3229
      ((hr6 .x23 (by decide)).trans ((hr5 .x23 (by decide)).trans hregs4.hx23)) hx7_6 (by decide)
    have hregs7 : FPRegs dlay.toFPLayout s7 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr7 r hne.2).trans ((hr6 r hne.1).trans (hr5 r hne.1))) hregs4
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3230) (slot := 16)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc7 hregs7.hx18 hregs7.hx22 dec_3230 dec_3231 dec_3232
    obtain ⟨s9, r9, hpc9, hm9, hx12_9, hr9⟩ := step_li_nat_ex (regions := regions) (idx := 3233) (rd := .x12) (rd_nat := 1000)
      (by omega) hpc8 dec_3233 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx13_10, hr10⟩ := step_mv_bv_ex (idx := 3234) (by omega) hpc9 dec_3234
      ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans hregs7.hx9)) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (idx := 3235) (target := lbl_bi_mul_small) (by omega) hpc10 dec_3235
      (pc_jal_bwd (idx := 3235) (off := 2087240) (target := 757) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm11_s : s11.mem = s.mem :=
      hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))
    have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))) hregs7
    have hsl16_lt_d : dlay.slot 16 + 8 * FP_L_W ≤ dlay.dAddr (cur - 1) := by
      simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
    obtain ⟨s12, r12, hpc12, hreg12, hmem12, hmul12⟩ := run_bi_mul_small (ret := 3236) (m := BitVec.ofNat 64 1000)
      hsl16_ok (dlay.dAddr_ok (by omega : cur - 1 < k)).toRead (Or.inr (Or.inl hsl16_lt_d)) hLW_lt (by omega) hpc11 hx1_11
      ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
      ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans
        (by simpa [FPLayout.dAddr] using hx11_7)))))
      ((hr11 .x12 (by decide)).trans ((hr10 .x12 (by decide)).trans hx12_9))
      ((hr11 .x13 (by decide)).trans hx13_10)
    have hregs12 : FPRegs dlay.toFPLayout s12 := FPRegs.of_leaf hreg12 hregs11
    have hmem_s_12 : MemExcept s s12 (TrimMod dlay sp) :=
      (MemExcept.of_mem_eq hm11_s _).trans ((MemExcept.of_memOnlyIn_range hmem12).mono fun _ h => Or.inl h)
    have hsl16_val : getS s12 (dlay.slot 16) FP_L_W = 1000 * D (cur - 1) := by
      have h1 := getS_mul_small_eq hLW_pos hmul12
      rw [getS_of_mem_eq hm11_s, hD (cur - 1) (by omega), show (BitVec.ofNat 64 1000).toNat = 1000 by decide] at h1
      have he := hD_err (cur - 1) (by omega)
      have hge0 : 0 ≤ D (cur - 1) := by linarith [he.1]
      have hneg : -((2 : Int) ^ (64 * FP_L_W - 1)) ≤ D (cur - 1) * 1000 :=
        le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg hge0 (by decide))
      have hlt : D (cur - 1) * 1000 < (2 : Int) ^ (64 * FP_L_W - 1) := by rw [mul_comm]; exact he.2.1
      rw [h1 hneg hlt]; ring
    obtain ⟨s13, r13, hpc13, hm13, hregs13, _, hx6_13, _⟩ := call_load_fp dlay (idx := 3236) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc12 dec_3236
      (pc_jal_bwd (idx := 3236) (off := 2091888) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs12
      ((hmem_s_12 _ (by omega) (not_trimMod_db_ne56 dlay (by omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans hsp_w)
    have hx6_13v : s13.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_13
    obtain ⟨s14, r14, hpc14, hm14, hx7_14, hr14⟩ := step_ld_ex (idx := 3237) (addr := dlay.frameAddr sp + 16) (by omega) hpc13 dec_3237
      (by rw [hx6_13v, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
      hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
    have hx7_14v : s14.getReg .x7 = BitVec.ofNat 64 base := by
      rw [hx7_14, rdW_of_mem_eq hm13, hmem_s_12 _ (by unfold FPSlideDualLayout.frameAddr; omega)
        (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)), hhdr.hbase]
    obtain ⟨s15, r15, hpc15, hm15, hx7_15, hr15⟩ := step_mul_nat_ex (idx := 3238) (by omega) hpc14 dec_3238 hx7_14v ((hr14 .x18 (by decide)).trans hregs13.hx18) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx11_16, hr16⟩ := step_add_nat_ex (regions := regions) (idx := 3239) (by omega) hpc15 dec_3239
      ((hr15 .x23 (by decide)).trans ((hr14 .x23 (by decide)).trans hregs13.hx23)) hx7_15 (by decide)
    have hregs16 : FPRegs dlay.toFPLayout s16 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr16 r hne.2).trans ((hr15 r hne.1).trans (hr14 r hne.1))) hregs13
    obtain ⟨s17, r17, hpc17, hm17, hx10_17, hr17⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3240) (slot := 18)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc16 hregs16.hx18 hregs16.hx22 dec_3240 dec_3241 dec_3242
    obtain ⟨s18, r18, hpc18, hm18, hx12_18, hr18⟩ := step_li_nat_ex (regions := regions) (idx := 3243) (rd := .x12) (rd_nat := 999)
      (by omega) hpc17 dec_3243 (by decide) (by decide) (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx13_19, hr19⟩ := step_mv_bv_ex (idx := 3244) (by omega) hpc18 dec_3244
      ((hr18 .x9 (by decide)).trans ((hr17 .x9 (by decide)).trans hregs16.hx9)) (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx1_20, hr20⟩ := step_jal_ex (regions := regions) (idx := 3245) (target := lbl_bi_mul_small) (by omega) hpc19 dec_3245
      (pc_jal_bwd (idx := 3245) (off := 2087200) (target := 757) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm20_12 : s20.mem = s12.mem := hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13))))))
    have hregs20 : FPRegs dlay.toFPLayout s20 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr20 r hne.1).trans ((hr19 r hne.2.2.2).trans ((hr18 r hne.2.2.1).trans (hr17 r hne.2.1)))) hregs16
    have hsl18_lt_db : dlay.slot 18 + 8 * FP_L_W ≤ dlay.dAddr base := by
      simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
    obtain ⟨s21, r21, hpc21, hreg21, hmem21, hmul21⟩ := run_bi_mul_small (ret := 3246) (m := BitVec.ofNat 64 999)
      hsl18_ok (dlay.dAddr_ok (by omega : base < k)).toRead (Or.inr (Or.inl hsl18_lt_db)) hLW_lt (by omega) hpc20 hx1_20
      ((hr20 .x10 (by decide)).trans ((hr19 .x10 (by decide)).trans ((hr18 .x10 (by decide)).trans hx10_17)))
      ((hr20 .x11 (by decide)).trans ((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans ((hr17 .x11 (by decide)).trans
        (by simpa [FPLayout.dAddr] using hx11_16)))))
      ((hr20 .x12 (by decide)).trans ((hr19 .x12 (by decide)).trans hx12_18))
      ((hr20 .x13 (by decide)).trans hx13_19)
    have hregs21 : FPRegs dlay.toFPLayout s21 := FPRegs.of_leaf hreg21 hregs20
    have hmem_12_21 : MemExcept s12 s21 (fun a => InRange a (dlay.slot 18) (dlay.slot 18 + 8 * FP_L_W)) :=
      (MemExcept.of_mem_eq hm20_12 _).trans (MemExcept.of_memOnlyIn_range hmem21)
    have hmem_s_21 : MemExcept s s21 (TrimMod dlay sp) :=
      hmem_s_12.trans (hmem_12_21.mono fun _ h => Or.inr (Or.inl h))
    have hsl18_val : getS s21 (dlay.slot 18) FP_L_W = 999 * D base := by
      have h1 := getS_mul_small_eq hLW_pos hmul21
      have hdb20 : getS s20 (dlay.dAddr base) FP_L_W = D base := by
        rw [getS_of_mem_eq hm20_12]
        exact (getS_congr fun l hl => hmem_s_12 _ (by have := (dlay.dAddr_ok (by omega : base < k)).lt_pow64; omega)
          (not_trimMod_dAddr dlay (by omega) hl)).trans (hD base (by omega))
      rw [hdb20, show (BitVec.ofNat 64 999).toNat = 999 by decide] at h1
      have he := hD_err base (by omega)
      have hge0 : 0 ≤ D base := by linarith [he.1]
      have hneg : -((2 : Int) ^ (64 * FP_L_W - 1)) ≤ D base * 999 :=
        le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg hge0 (by decide))
      have hlt : D base * 999 < (2 : Int) ^ (64 * FP_L_W - 1) :=
        lt_of_le_of_lt (by linarith [he.1]) he.2.1
      rw [h1 hneg hlt]; ring
    have hsl16_21 : getS s21 (dlay.slot 16) FP_L_W = 1000 * D (cur - 1) := by
      rw [← hsl16_val]
      exact getS_congr fun l hl => hmem_12_21 _ (by have := hsl16_ok.lt_pow64; omega) (by unfold InRange; simp [FPLayout.slot]; omega)
    obtain ⟨s22, r22, hpc22, hm22, hx10_22, hr22⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3246) (slot := 16)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc21 hregs21.hx18 hregs21.hx22 dec_3246 dec_3247 dec_3248
    obtain ⟨s23, r23, hpc23, hm23, hx11_23, hr23⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3249) (slot := 18)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc22
      ((hr22 .x18 (by decide)).trans hregs21.hx18) ((hr22 .x22 (by decide)).trans hregs21.hx22) dec_3249 dec_3250 dec_3251
    obtain ⟨s24, r24, hpc24, hm24, hx12_24, hr24⟩ := step_mv_bv_ex (idx := 3252) (by omega) hpc23 dec_3252
      ((hr23 .x9 (by decide)).trans ((hr22 .x9 (by decide)).trans hregs21.hx9)) (by decide)
    obtain ⟨s25, r25, hpc25, hm25, hx1_25, hr25⟩ := step_jal_ex (regions := regions) (idx := 3253) (target := lbl_bi_cmp_s) (by omega) hpc24 dec_3253
      (pc_jal_bwd (idx := 3253) (off := 2084864) (target := 181) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm25_21 : s25.mem = s21.mem := hm25.trans (hm24.trans (hm23.trans hm22))
    have hregs25 : FPRegs dlay.toFPLayout s25 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr25 r hne.1).trans ((hr24 r hne.2.2.2).trans ((hr23 r hne.2.2.1).trans (hr22 r hne.2.1)))) hregs21
    obtain ⟨s26, r26, hpc26, hm26, hreg26, hx10_26⟩ := run_bi_cmp_s (ret := 3254)
      hsl16_ok.toRead hsl18_ok.toRead hLW_pos hLW_lt (by omega) hpc25 hx1_25
      ((hr25 .x10 (by decide)).trans ((hr24 .x10 (by decide)).trans ((hr23 .x10 (by decide)).trans hx10_22)))
      ((hr25 .x11 (by decide)).trans ((hr24 .x11 (by decide)).trans hx11_23))
      ((hr25 .x12 (by decide)).trans hx12_24)
    have hregs26 : FPRegs dlay.toFPLayout s26 := FPRegs.of_sregs (fun r hr =>
      hreg26 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs25
    have hm26_21 : s26.mem = s21.mem := hm26.trans hm25_21
    simp only [getS_of_mem_eq hm25_21, hsl16_21, hsl18_val] at hx10_26
    have hrun_s_26 : GuardedRunsLe regions s s26
        (102 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
        (102 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) := by
      have ha := ((((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r7)).thenDo r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
        (GuardedRunsLe.of_exact r11)).thenDo r12
      have hb := (((((((((r13.thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
        (GuardedRunsLe.of_exact r16)).thenDo r17).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo
        (GuardedRunsLe.of_exact r20)).thenDo r21).thenDo r22).thenDo r23
      have hc := (((GuardedRunsLe.of_exact r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo r26)
      exact ((ha.thenDo hb).thenDo hc).mono (by omega) (by omega)
    have hmem_s_26 : MemExcept s s26 (TrimMod dlay sp) := hmem_s_21.trans (MemExcept.of_mem_eq hm26_21 _)
    by_cases hlt : 1000 * D (cur - 1) < 999 * D base
    · have hslt_t : BitVec.slt (s26.getReg .x10) (s26.getReg .x0) = true := by rw [hx10_26, if_pos hlt, getReg_x0]; decide
      obtain ⟨s27, r27, hpc27, hm27, hr27⟩ := step_blt_ex (regions := regions) (idx := 3254) (target := lbl_sd_final_p) (by omega) hpc26 dec_3254
        (Or.inl ⟨hslt_t, pc_branch_fwd (idx := 3254) (off := 24) (target := 3260) (by decide) (by omega)⟩)
      have hregs27 : FPRegs dlay.toFPLayout s27 := FPRegs.of_sregs (fun r _ => hr27 r) hregs26
      have hmem_s_27 : MemExcept s s27 (TrimMod dlay sp) := hmem_s_26.trans (MemExcept.of_mem_eq hm27 _)
      have h56_27 : rdW s27 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 cur := by
        rw [rdW_of_mem_eq hm27, rdW_of_mem_eq hm26_21, hmem_12_21 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by
          have he := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
            FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega),
          MemExcept.of_memOnlyIn_range hmem12 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by
            have he := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
              FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega),
          rdW_of_mem_eq hm11_s, h56]
      have hgs_le := trim_cmp_lt_gsSqR hdet (by omega : base < k) (by omega : cur - 1 < k)
        (hD_err base (by omega)).2.2.2 (hD_err (cur - 1) (by omega)).2.2.1 hlt
      have h1 : 1 * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) ≤
          (rem' + 1) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) := Nat.mul_le_mul_right _ (by omega)
      exact ⟨s27, cur, (hrun_s_26.thenDo (GuardedRunsLe.of_exact r27)).mono (by omega) (by omega),
        hcur_gt.le, le_rfl, hregs27, hmem_s_27, h56_27, fun _ h1 h2 => by omega,
        Or.inr ⟨hcur_gt, hpc27, hgs_le⟩⟩
    · have hge : 999 * D base ≤ 1000 * D (cur - 1) := not_lt.mp hlt
      have hslt_f : ¬ BitVec.slt (s26.getReg .x10) (s26.getReg .x0) := by
        rw [hx10_26, if_neg hlt, getReg_x0]; split_ifs <;> decide
      obtain ⟨s27, r27, hpc27, hm27, hr27⟩ := step_blt_ex (regions := regions) (idx := 3254) (target := 3255) (by omega) hpc26 dec_3254 (Or.inr ⟨hslt_f, rfl⟩)
      have hmem_s_27 : MemExcept s s27 (TrimMod dlay sp) := hmem_s_26.trans (MemExcept.of_mem_eq hm27 _)
      have h56_27 : rdW s27 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 cur := by
        rw [rdW_of_mem_eq hm27, rdW_of_mem_eq hm26_21, hmem_12_21 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by
          have he := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
            FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega),
          MemExcept.of_memOnlyIn_range hmem12 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by
            have he := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
              FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega),
          rdW_of_mem_eq hm11_s, h56]
      obtain ⟨s28, r28, hpc28, hm28, hregs28, _, hx6_28, _⟩ := call_load_fp dlay (idx := 3255) (sp := sp + 1)
        (by omega) (by omega) (by omega) hpc27 dec_3255
        (pc_jal_bwd (idx := 3255) (off := 2091812) (target := 1920) (by decide) (by decide) (by omega) (by omega))
        (FPRegs.of_sregs (fun r _ => hr27 r) hregs26)
        ((hmem_s_27 _ (by omega) (not_trimMod_db_ne56 dlay (by omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans hsp_w)
      have hx6_28v : s28.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_28
      obtain ⟨s29, r29, hpc29, hm29, hx28_29, hr29⟩ := step_ld_ex (idx := 3256) (addr := dlay.frameAddr sp + 56) (by omega) hpc28 dec_3256
        (by rw [hx6_28v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
      obtain ⟨s30, r30, hpc30, hm30, hx28_30, hr30⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3257) (a := cur) (off := 1)
        (by omega) hpc29 dec_3257 (by rw [hx28_29, rdW_of_mem_eq hm28, h56_27]) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
      obtain ⟨s31, r31, hpc31, hsd31_eq, hsd31_ne, hr31⟩ := step_sd_ex (idx := 3258) (addr := dlay.frameAddr sp + 56) (by omega) hpc30 dec_3258
        (by rw [hr30 .x6 (by decide), hr29 .x6 (by decide), hx6_28v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56w.1 hf_56w.2.1 hf_56w.2.2
      obtain ⟨s32, r32, hpc32, hm32, hr32⟩ := step_j_ex (regions := regions) (idx := 3259) (target := lbl_sd_trim_p) (by omega) hpc31 dec_3259
        (pc_jal_bwd (idx := 3259) (off := 2097008) (target := 3223) (by decide) (by decide) (by omega) (by omega))
      have hm30_27 : s30.mem = s27.mem := hm30.trans (hm29.trans hm28)
      have hmem_27_32 : MemExcept s27 s32 (TrimMod dlay sp) := fun a ha hne => by
        rw [rdW_of_mem_eq hm32, hsd31_ne a ha (fun h => hne (Or.inr (Or.inr h))), rdW_of_mem_eq hm30_27]
      have hmem_s_32 : MemExcept s s32 (TrimMod dlay sp) := hmem_s_27.trans hmem_27_32
      have hregs32 : FPRegs dlay.toFPLayout s32 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr32 r).trans ((hr31 r).trans ((hr30 r hne).trans (hr29 r hne)))) hregs28
      have hhdr32' : FrameHdr dlay sp ret 0 base stop b1 cut rep s32 := by
        have hkeep : ∀ off < 56, rdW s32 (dlay.frameAddr sp + off) = rdW s (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_s_32 _ (by unfold FPSlideDualLayout.frameAddr; omega)
            (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega))
        exact ⟨(hkeep 0 (by decide)).trans hhdr.hret, (hkeep 8 (by decide)).trans hhdr.hmode,
               (hkeep 16 (by decide)).trans hhdr.hbase, (hkeep 24 (by decide)).trans hhdr.hstop,
               (hkeep 32 (by decide)).trans hhdr.hb1, (hkeep 40 (by decide)).trans hhdr.hcut,
               (hkeep 48 (by decide)).trans hhdr.hrep⟩
      have h56_32 : rdW s32 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (cut + rem') := by
        have hsub : cur - 1 = cut + rem' := rfl
        rw [rdW_of_mem_eq hm32, hsd31_eq, hx28_30, hsub]
      obtain ⟨sf, trimStop, rf, htlo, hthi, hregsf, hmemf, h56f, htrf, houtf⟩ :=
        ih s32 (by omega) hpc32 hregs32
          ((hmem_s_32 _ (by omega) (not_trimMod_db_ne56 dlay (by omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans hsp_w)
          hhdr32' h56_32
          (fun j hj => (getS_congr fun l hl => hmem_s_32 _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega)
            (not_trimMod_dAddr dlay (by omega) hl)).trans (hD j hj))
      have hgs_cur := trim_cmp_ge_gsSqR hdet (by omega : base < k) (by omega : cur - 1 < k)
        (hD_err base (by omega)).2.2.1 (hD_err (cur - 1) (by omega)).2.2.2 hge
      have hiter := ((((((hrun_s_26.thenDo (GuardedRunsLe.of_exact r27)).thenDo r28).thenDo
        (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo
        (GuardedRunsLe.of_exact r31)).thenDo (GuardedRunsLe.of_exact r32)).mono
        (by omega : _ ≤ 140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
        (by omega : _ ≤ 140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
      have hcy_all : (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) +
          (35 + rem' * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ≤
          35 + (rem' + 1) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) := by ring_nf; omega
      refine ⟨sf, trimStop, (hiter.thenDo rf).mono hcy_all hcy_all, htlo, by omega, hregsf, hmem_s_32.trans hmemf, h56f, ?_, houtf⟩
      intro j hj1 hj2
      by_cases hj_last : j = cut + rem'
      · subst hj_last; exact hgs_cur
      · exact htrf j hj1 (by omega)

/-- Verified Dual Tail-Trim loop (`lbl_sd_trim_d = 3268..3305`), `sp < 5`, `[base, stop) ⊆ [0, hi)`. -/
theorem run_sd_trim_d {regions : MemoryRegions} {k inL outL sp ret base stop hi b1 cut rep : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {R : Fin k → Fin k → Int} {D : Nat → Int}
    (hdet : (Matrix.of R).det ≠ 0) (hsp : sp < 5) (hcut_stop : cut < stop) (hstop_hi : stop ≤ hi) (hhi_k : hi ≤ k)
    (hLW_pos : 0 < FP_L_W) (hLW_lt : FP_L_W < 2 ^ 60)
    (hD_err : ∀ r (hr : r < hi), 0 < D r ∧ 1000 * D r < (2 : Int) ^ (64 * FP_L_W - 1) ∧
      (9999999 / 10000000 : ℝ) * (gsSqQ R r (by omega) : ℝ) ≤ (D r : ℝ) / (2 : ℝ) ^ FP_P ∧
      (D r : ℝ) / (2 : ℝ) ^ FP_P ≤ (10000001 / 10000000 : ℝ) * (gsSqQ R r (by omega) : ℝ)) :
    ∀ (rem : Nat) (s : State),
      rem ≤ cut →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_trim_d) →
      FPRegs dlay.toFPLayout s →
      rdW s (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) →
      FrameHdr dlay sp ret 1 base stop b1 cut rep s →
      rdW s (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (cut - rem) →
      (∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j) →
      ∃ (sf : State) (trimBase : Nat),
        GuardedRunsLe regions s sf
          (35 + rem * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)))
          (35 + rem * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ∧
        cut - rem ≤ trimBase ∧ trimBase ≤ cut ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (TrimMod dlay sp) ∧
        rdW sf (dlay.frameAddr sp + 56) = BitVec.ofNat 64 trimBase ∧
        (∀ j, cut - rem ≤ j → j < trimBase → (9989 / 10000 : ℝ) * gsSqR R j ≤ gsSqR R (stop - 1)) ∧
        ((trimBase = cut ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_trim_clean)) ∨
         (trimBase < cut ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_final_d) ∧
           gsSqR R (stop - 1) ≤ gsSqR R trimBase)) := by
  have hdb_lt := dlay.db_lt_pow64
  have hsl16_ok : BufOk regions (dlay.slot 16) FP_L_W true := by simpa using dlay.slot_ok (idx := 16) (w := 1) (by decide)
  have hsl18_ok : BufOk regions (dlay.slot 18) FP_L_W true := by simpa using dlay.slot_ok (idx := 18) (w := 1) (by decide)
  have hf_56w := dlay.dbHdr82_ok.word (show 32 + 10 * sp + 7 < 82 by omega)
  have hf_56r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 7 < 82 by omega)
  have hf_40r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 5 < 82 by omega)
  have hf_24r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 3 < 82 by omega)
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha40 : dlay.db + 8 * (32 + 10 * sp + 5) = dlay.frameAddr sp + 40 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  rw [ha56] at hf_56w hf_56r; rw [ha40] at hf_40r; rw [ha24] at hf_24r
  intro rem
  induction rem with
  | zero =>
    intro s hle hpc hregs hsp_w hhdr h56 hD
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3268) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3268
      (pc_jal_bwd (idx := 3268) (off := 2091760) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3269) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3269
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 3270) (addr := dlay.frameAddr sp + 40) (by omega) hpc2 dec_3270
      (by rw [hr2 .x6 (by decide), hx6_1v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hge_ok : ¬ BitVec.slt (s3.getReg .x28) (s3.getReg .x29) := by
      rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hcut, hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56, Nat.sub_zero]
      intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mp hlt; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 3271) (target := lbl_sd_trim_clean) (by omega) hpc3 dec_3271
      (Or.inl ⟨hge_ok, pc_branch_fwd (idx := 3271) (off := 164) (target := 3312) (by decide) (by omega)⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans hm3_s
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    exact ⟨s4, cut, (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      by omega, le_rfl, hregs4, MemExcept.of_mem_eq hm4_s _, (rdW_of_mem_eq hm4_s _).trans (by simpa using h56),
      fun _ h1 h2 => by omega, Or.inl ⟨rfl, hpc4⟩⟩
  | succ rem' ih =>
    intro s hle hpc hregs hsp_w hhdr h56 hD
    let cur := cut - (rem' + 1)
    have hcur_lt : cur < cut := by dsimp [cur]; omega
    have hcur_hi : cur < hi := by dsimp [cur]; omega
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3268) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3268
      (pc_jal_bwd (idx := 3268) (off := 2091760) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3269) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3269
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 3270) (addr := dlay.frameAddr sp + 40) (by omega) hpc2 dec_3270
      (by rw [hr2 .x6 (by decide), hx6_1v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
    have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 cur := by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56]
    have hx29_3v : s3.getReg .x29 = BitVec.ofNat 64 cut := by rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hcut]
    have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans hx6_1v)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 3271) (target := 3272) (by omega) hpc3 dec_3271
      (Or.inr ⟨by rw [hx28_3, hx29_3v]; exact (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mpr hcur_lt, rfl⟩)
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    obtain ⟨s5a, r5a, hpc5a, hm5a, hx7_5a, hr5a⟩ := step_ld_ex (idx := 3272) (addr := dlay.frameAddr sp + 24) (by omega) hpc4 dec_3272
      (by rw [(hr4 .x6).trans hx6_3, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
      hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3273) (a := stop) (off := 1)
      (by omega) hpc5a dec_3273 (by rw [hx7_5a, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hhdr.hstop])
      (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_mul_nat_ex (idx := 3274) (by omega) hpc5 dec_3274 hx7_5
      ((hr5 .x18 (by decide)).trans ((hr5a .x18 (by decide)).trans hregs4.hx18)) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 3275) (by omega) hpc6 dec_3275
      ((hr6 .x23 (by decide)).trans ((hr5 .x23 (by decide)).trans ((hr5a .x23 (by decide)).trans hregs4.hx23))) hx7_6 (by decide)
    have hregs7 : FPRegs dlay.toFPLayout s7 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr7 r hne.2).trans ((hr6 r hne.1).trans ((hr5 r hne.1).trans (hr5a r hne.1)))) hregs4
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3276) (slot := 16)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc7 hregs7.hx18 hregs7.hx22 dec_3276 dec_3277 dec_3278
    obtain ⟨s9, r9, hpc9, hm9, hx12_9, hr9⟩ := step_li_nat_ex (regions := regions) (idx := 3279) (rd := .x12) (rd_nat := 1000)
      (by omega) hpc8 dec_3279 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx13_10, hr10⟩ := step_mv_bv_ex (idx := 3280) (by omega) hpc9 dec_3280
      ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans hregs7.hx9)) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (idx := 3281) (target := lbl_bi_mul_small) (by omega) hpc10 dec_3281
      (pc_jal_bwd (idx := 3281) (off := 2087056) (target := 757) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm11_s : s11.mem = s.mem :=
      hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm5a.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))
    have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))) hregs7
    have hsl16_lt_d : dlay.slot 16 + 8 * FP_L_W ≤ dlay.dAddr (stop - 1) := by
      simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
    obtain ⟨s12, r12, hpc12, hreg12, hmem12, hmul12⟩ := run_bi_mul_small (ret := 3282) (m := BitVec.ofNat 64 1000)
      hsl16_ok (dlay.dAddr_ok (by omega : stop - 1 < k)).toRead (Or.inr (Or.inl hsl16_lt_d)) hLW_lt (by omega) hpc11 hx1_11
      ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
      ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans
        (by simpa [FPLayout.dAddr] using hx11_7)))))
      ((hr11 .x12 (by decide)).trans ((hr10 .x12 (by decide)).trans hx12_9))
      ((hr11 .x13 (by decide)).trans hx13_10)
    have hregs12 : FPRegs dlay.toFPLayout s12 := FPRegs.of_leaf hreg12 hregs11
    have hmem_s_12 : MemExcept s s12 (TrimMod dlay sp) :=
      (MemExcept.of_mem_eq hm11_s _).trans ((MemExcept.of_memOnlyIn_range hmem12).mono fun _ h => Or.inl h)
    have hsl16_val : getS s12 (dlay.slot 16) FP_L_W = 1000 * D (stop - 1) := by
      have h1 := getS_mul_small_eq hLW_pos hmul12
      rw [getS_of_mem_eq hm11_s, hD (stop - 1) (by omega), show (BitVec.ofNat 64 1000).toNat = 1000 by decide] at h1
      have he := hD_err (stop - 1) (by omega)
      have hge0 : 0 ≤ D (stop - 1) := by linarith [he.1]
      have hneg : -((2 : Int) ^ (64 * FP_L_W - 1)) ≤ D (stop - 1) * 1000 :=
        le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg hge0 (by decide))
      have hlt : D (stop - 1) * 1000 < (2 : Int) ^ (64 * FP_L_W - 1) := by rw [mul_comm]; exact he.2.1
      rw [h1 hneg hlt]; ring
    obtain ⟨s13, r13, hpc13, hm13, hregs13, _, hx6_13, _⟩ := call_load_fp dlay (idx := 3282) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc12 dec_3282
      (pc_jal_bwd (idx := 3282) (off := 2091704) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs12
      ((hmem_s_12 _ (by omega) (not_trimMod_db_ne56 dlay (by omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans hsp_w)
    have hx6_13v : s13.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_13
    obtain ⟨s14, r14, hpc14, hm14, hx7_14, hr14⟩ := step_ld_ex (idx := 3283) (addr := dlay.frameAddr sp + 56) (by omega) hpc13 dec_3283
      (by rw [hx6_13v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    have h56_12 : rdW s12 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 cur := by
      rw [MemExcept.of_memOnlyIn_range hmem12 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by
        have he := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
          FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega),
        rdW_of_mem_eq hm11_s, h56]
    have hx7_14v : s14.getReg .x7 = BitVec.ofNat 64 cur := by rw [hx7_14, rdW_of_mem_eq hm13, h56_12]
    obtain ⟨s15, r15, hpc15, hm15, hx7_15, hr15⟩ := step_mul_nat_ex (idx := 3284) (by omega) hpc14 dec_3284 hx7_14v ((hr14 .x18 (by decide)).trans hregs13.hx18) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx11_16, hr16⟩ := step_add_nat_ex (regions := regions) (idx := 3285) (by omega) hpc15 dec_3285
      ((hr15 .x23 (by decide)).trans ((hr14 .x23 (by decide)).trans hregs13.hx23)) hx7_15 (by decide)
    have hregs16 : FPRegs dlay.toFPLayout s16 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr16 r hne.2).trans ((hr15 r hne.1).trans (hr14 r hne.1))) hregs13
    obtain ⟨s17, r17, hpc17, hm17, hx10_17, hr17⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3286) (slot := 18)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc16 hregs16.hx18 hregs16.hx22 dec_3286 dec_3287 dec_3288
    obtain ⟨s18, r18, hpc18, hm18, hx12_18, hr18⟩ := step_li_nat_ex (regions := regions) (idx := 3289) (rd := .x12) (rd_nat := 999)
      (by omega) hpc17 dec_3289 (by decide) (by decide) (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx13_19, hr19⟩ := step_mv_bv_ex (idx := 3290) (by omega) hpc18 dec_3290
      ((hr18 .x9 (by decide)).trans ((hr17 .x9 (by decide)).trans hregs16.hx9)) (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx1_20, hr20⟩ := step_jal_ex (regions := regions) (idx := 3291) (target := lbl_bi_mul_small) (by omega) hpc19 dec_3291
      (pc_jal_bwd (idx := 3291) (off := 2087016) (target := 757) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm20_12 : s20.mem = s12.mem := hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13))))))
    have hregs20 : FPRegs dlay.toFPLayout s20 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr20 r hne.1).trans ((hr19 r hne.2.2.2).trans ((hr18 r hne.2.2.1).trans (hr17 r hne.2.1)))) hregs16
    have hsl18_lt_dc : dlay.slot 18 + 8 * FP_L_W ≤ dlay.dAddr cur := by
      simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
    obtain ⟨s21, r21, hpc21, hreg21, hmem21, hmul21⟩ := run_bi_mul_small (ret := 3292) (m := BitVec.ofNat 64 999)
      hsl18_ok (dlay.dAddr_ok (by omega : cur < k)).toRead (Or.inr (Or.inl hsl18_lt_dc)) hLW_lt (by omega) hpc20 hx1_20
      ((hr20 .x10 (by decide)).trans ((hr19 .x10 (by decide)).trans ((hr18 .x10 (by decide)).trans hx10_17)))
      ((hr20 .x11 (by decide)).trans ((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans ((hr17 .x11 (by decide)).trans
        (by simpa [FPLayout.dAddr] using hx11_16)))))
      ((hr20 .x12 (by decide)).trans ((hr19 .x12 (by decide)).trans hx12_18))
      ((hr20 .x13 (by decide)).trans hx13_19)
    have hregs21 : FPRegs dlay.toFPLayout s21 := FPRegs.of_leaf hreg21 hregs20
    have hmem_12_21 : MemExcept s12 s21 (fun a => InRange a (dlay.slot 18) (dlay.slot 18 + 8 * FP_L_W)) :=
      (MemExcept.of_mem_eq hm20_12 _).trans (MemExcept.of_memOnlyIn_range hmem21)
    have hmem_s_21 : MemExcept s s21 (TrimMod dlay sp) :=
      hmem_s_12.trans (hmem_12_21.mono fun _ h => Or.inr (Or.inl h))
    have hsl18_val : getS s21 (dlay.slot 18) FP_L_W = 999 * D cur := by
      have h1 := getS_mul_small_eq hLW_pos hmul21
      have hdc20 : getS s20 (dlay.dAddr cur) FP_L_W = D cur := by
        rw [getS_of_mem_eq hm20_12]
        exact (getS_congr fun l hl => hmem_s_12 _ (by have := (dlay.dAddr_ok (by omega : cur < k)).lt_pow64; omega)
          (not_trimMod_dAddr dlay (by omega) hl)).trans (hD cur hcur_hi)
      rw [hdc20, show (BitVec.ofNat 64 999).toNat = 999 by decide] at h1
      have he := hD_err cur hcur_hi
      have hge0 : 0 ≤ D cur := by linarith [he.1]
      have hneg : -((2 : Int) ^ (64 * FP_L_W - 1)) ≤ D cur * 999 :=
        le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg hge0 (by decide))
      have hlt : D cur * 999 < (2 : Int) ^ (64 * FP_L_W - 1) :=
        lt_of_le_of_lt (by linarith [he.1]) he.2.1
      rw [h1 hneg hlt]; ring
    have hsl16_21 : getS s21 (dlay.slot 16) FP_L_W = 1000 * D (stop - 1) := by
      rw [← hsl16_val]
      exact getS_congr fun l hl => hmem_12_21 _ (by have := hsl16_ok.lt_pow64; omega) (by unfold InRange; simp [FPLayout.slot]; omega)
    obtain ⟨s22, r22, hpc22, hm22, hx10_22, hr22⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3292) (slot := 16)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc21 hregs21.hx18 hregs21.hx22 dec_3292 dec_3293 dec_3294
    obtain ⟨s23, r23, hpc23, hm23, hx11_23, hr23⟩ := step_taddr_ex (lay := dlay.toFPLayout) (idx := 3295) (slot := 18)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc22
      ((hr22 .x18 (by decide)).trans hregs21.hx18) ((hr22 .x22 (by decide)).trans hregs21.hx22) dec_3295 dec_3296 dec_3297
    obtain ⟨s24, r24, hpc24, hm24, hx12_24, hr24⟩ := step_mv_bv_ex (idx := 3298) (by omega) hpc23 dec_3298
      ((hr23 .x9 (by decide)).trans ((hr22 .x9 (by decide)).trans hregs21.hx9)) (by decide)
    obtain ⟨s25, r25, hpc25, hm25, hx1_25, hr25⟩ := step_jal_ex (regions := regions) (idx := 3299) (target := lbl_bi_cmp_s) (by omega) hpc24 dec_3299
      (pc_jal_bwd (idx := 3299) (off := 2084680) (target := 181) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm25_21 : s25.mem = s21.mem := hm25.trans (hm24.trans (hm23.trans hm22))
    have hregs25 : FPRegs dlay.toFPLayout s25 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr25 r hne.1).trans ((hr24 r hne.2.2.2).trans ((hr23 r hne.2.2.1).trans (hr22 r hne.2.1)))) hregs21
    obtain ⟨s26, r26, hpc26, hm26, hreg26, hx10_26⟩ := run_bi_cmp_s (ret := 3300)
      hsl16_ok.toRead hsl18_ok.toRead hLW_pos hLW_lt (by omega) hpc25 hx1_25
      ((hr25 .x10 (by decide)).trans ((hr24 .x10 (by decide)).trans ((hr23 .x10 (by decide)).trans hx10_22)))
      ((hr25 .x11 (by decide)).trans ((hr24 .x11 (by decide)).trans hx11_23))
      ((hr25 .x12 (by decide)).trans hx12_24)
    have hregs26 : FPRegs dlay.toFPLayout s26 := FPRegs.of_sregs (fun r hr =>
      hreg26 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs25
    have hm26_21 : s26.mem = s21.mem := hm26.trans hm25_21
    simp only [getS_of_mem_eq hm25_21, hsl16_21, hsl18_val] at hx10_26
    have hrun_s_26 : GuardedRunsLe regions s s26
        (102 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
        (102 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) := by
      have ha := (((((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5a)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
        (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo
        (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo r12
      have hb := (((((((((r13.thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
        (GuardedRunsLe.of_exact r16)).thenDo r17).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo
        (GuardedRunsLe.of_exact r20)).thenDo r21).thenDo r22).thenDo r23
      have hc := (((GuardedRunsLe.of_exact r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo r26)
      exact ((ha.thenDo hb).thenDo hc).mono (by omega) (by omega)
    have hmem_s_26 : MemExcept s s26 (TrimMod dlay sp) := hmem_s_21.trans (MemExcept.of_mem_eq hm26_21 _)
    have h56_26 : rdW s26 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 cur := by
      rw [rdW_of_mem_eq hm26_21, hmem_12_21 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by
        have he := dlay.enumEnd_eq; unfold InRange; simp only [FPSlideDualLayout.frameAddr, FPSlideDualLayout.db, he, EnumLayout.eb,
          FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega), h56_12]
    by_cases hlt : 1000 * D (stop - 1) < 999 * D cur
    · have hslt_t : BitVec.slt (s26.getReg .x10) (s26.getReg .x0) = true := by rw [hx10_26, if_pos hlt, getReg_x0]; decide
      obtain ⟨s27, r27, hpc27, hm27, hr27⟩ := step_blt_ex (regions := regions) (idx := 3300) (target := lbl_sd_final_d) (by omega) hpc26 dec_3300
        (Or.inl ⟨hslt_t, pc_branch_fwd (idx := 3300) (off := 24) (target := 3306) (by decide) (by omega)⟩)
      have hregs27 : FPRegs dlay.toFPLayout s27 := FPRegs.of_sregs (fun r _ => hr27 r) hregs26
      have hgs_le := trim_cmp_lt_gsSqR hdet (by omega : cur < k) (by omega : stop - 1 < k)
        (hD_err cur hcur_hi).2.2.2 (hD_err (stop - 1) (by omega)).2.2.1 hlt
      have h1 : 1 * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) ≤
          (rem' + 1) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) := Nat.mul_le_mul_right _ (by omega)
      exact ⟨s27, cur, (hrun_s_26.thenDo (GuardedRunsLe.of_exact r27)).mono (by omega) (by omega),
        le_rfl, hcur_lt.le, hregs27, hmem_s_26.trans (MemExcept.of_mem_eq hm27 _), (rdW_of_mem_eq hm27 _).trans h56_26,
        fun _ h1 h2 => by omega, Or.inr ⟨hcur_lt, hpc27, hgs_le⟩⟩
    · have hge : 999 * D cur ≤ 1000 * D (stop - 1) := not_lt.mp hlt
      have hslt_f : ¬ BitVec.slt (s26.getReg .x10) (s26.getReg .x0) := by
        rw [hx10_26, if_neg hlt, getReg_x0]; split_ifs <;> decide
      obtain ⟨s27, r27, hpc27, hm27, hr27⟩ := step_blt_ex (regions := regions) (idx := 3300) (target := 3301) (by omega) hpc26 dec_3300 (Or.inr ⟨hslt_f, rfl⟩)
      have hmem_s_27 : MemExcept s s27 (TrimMod dlay sp) := hmem_s_26.trans (MemExcept.of_mem_eq hm27 _)
      obtain ⟨s28, r28, hpc28, hm28, hregs28, _, hx6_28, _⟩ := call_load_fp dlay (idx := 3301) (sp := sp + 1)
        (by omega) (by omega) (by omega) hpc27 dec_3301
        (pc_jal_bwd (idx := 3301) (off := 2091628) (target := 1920) (by decide) (by decide) (by omega) (by omega))
        (FPRegs.of_sregs (fun r _ => hr27 r) hregs26)
        ((hmem_s_27 _ (by omega) (not_trimMod_db_ne56 dlay (by omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans hsp_w)
      have hx6_28v : s28.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_28
      obtain ⟨s29, r29, hpc29, hm29, hx28_29, hr29⟩ := step_ld_ex (idx := 3302) (addr := dlay.frameAddr sp + 56) (by omega) hpc28 dec_3302
        (by rw [hx6_28v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
      obtain ⟨s30, r30, hpc30, hm30, hx28_30, hr30⟩ := step_addi_nat_ex (regions := regions) (idx := 3303) (rd := .x28) (off := 1)
        (by omega) hpc29 dec_3303 (by rw [hx28_29, rdW_of_mem_eq (hm28.trans hm27), h56_26]) (by decide) (by decide) (by decide)
      obtain ⟨s31, r31, hpc31, hsd31_eq, hsd31_ne, hr31⟩ := step_sd_ex (idx := 3304) (addr := dlay.frameAddr sp + 56) (by omega) hpc30 dec_3304
        (by rw [hr30 .x6 (by decide), hr29 .x6 (by decide), hx6_28v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56w.1 hf_56w.2.1 hf_56w.2.2
      obtain ⟨s32, r32, hpc32, hm32, hr32⟩ := step_j_ex (regions := regions) (idx := 3305) (target := lbl_sd_trim_d) (by omega) hpc31 dec_3305
        (pc_jal_bwd (idx := 3305) (off := 2097004) (target := 3268) (by decide) (by decide) (by omega) (by omega))
      have hm30_27 : s30.mem = s27.mem := hm30.trans (hm29.trans hm28)
      have hmem_27_32 : MemExcept s27 s32 (TrimMod dlay sp) := fun a ha hne => by
        rw [rdW_of_mem_eq hm32, hsd31_ne a ha (fun h => hne (Or.inr (Or.inr h))), rdW_of_mem_eq hm30_27]
      have hmem_s_32 : MemExcept s s32 (TrimMod dlay sp) := hmem_s_27.trans hmem_27_32
      have hregs32 : FPRegs dlay.toFPLayout s32 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr32 r).trans ((hr31 r).trans ((hr30 r hne).trans (hr29 r hne)))) hregs28
      have hhdr32' : FrameHdr dlay sp ret 1 base stop b1 cut rep s32 := by
        have hkeep : ∀ off < 56, rdW s32 (dlay.frameAddr sp + off) = rdW s (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_s_32 _ (by unfold FPSlideDualLayout.frameAddr; omega)
            (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega))
        exact ⟨(hkeep 0 (by decide)).trans hhdr.hret, (hkeep 8 (by decide)).trans hhdr.hmode,
               (hkeep 16 (by decide)).trans hhdr.hbase, (hkeep 24 (by decide)).trans hhdr.hstop,
               (hkeep 32 (by decide)).trans hhdr.hb1, (hkeep 40 (by decide)).trans hhdr.hcut,
               (hkeep 48 (by decide)).trans hhdr.hrep⟩
      have h56_32 : rdW s32 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (cut - rem') := by
        rw [rdW_of_mem_eq hm32, hsd31_eq, hx28_30, show cur + 1 = cut - rem' by dsimp [cur]; omega]
      obtain ⟨sf, trimBase, rf, htlo, hthi, hregsf, hmemf, h56f, htrf, houtf⟩ :=
        ih s32 (by omega) hpc32 hregs32
          ((hmem_s_32 _ (by omega) (not_trimMod_db_ne56 dlay (by omega) (by unfold FPSlideDualLayout.frameAddr; omega))).trans hsp_w)
          hhdr32' h56_32
          (fun j hj => (getS_congr fun l hl => hmem_s_32 _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega)
            (not_trimMod_dAddr dlay (by omega) hl)).trans (hD j hj))
      have hgs_cur := trim_cmp_ge_gsSqR hdet (by omega : cur < k) (by omega : stop - 1 < k)
        (hD_err cur hcur_hi).2.2.1 (hD_err (stop - 1) (by omega)).2.2.2 hge
      have hiter := ((((((hrun_s_26.thenDo (GuardedRunsLe.of_exact r27)).thenDo r28).thenDo
        (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo
        (GuardedRunsLe.of_exact r31)).thenDo (GuardedRunsLe.of_exact r32)).mono
        (by omega : _ ≤ 140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
        (by omega : _ ≤ 140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))
      have hcy_all : (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) +
          (35 + rem' * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ≤
          35 + (rem' + 1) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)) := by ring_nf; omega
      refine ⟨sf, trimBase, (hiter.thenDo rf).mono hcy_all hcy_all, by omega, hthi, hregsf, hmem_s_32.trans hmemf, h56f, ?_, houtf⟩
      intro j hj1 hj2
      by_cases hj_first : j = cur
      · subst hj_first; exact hgs_cur
      · exact htrf j (by dsimp [cur] at hj1 hj_first; omega) hj2

-- =====================================================================
-- 4. Parent-Window Clean/Dirty Generic Frame Engine (`ChildRunnerWin`, P1, P2, Pass, Tail, Outer)
-- =====================================================================

/-- `m` is a tracked boundary of frame `fr` (`{base, cut, stop}`, or any interior index when `cut = 2047`). -/
def IsParentBd (fr : SDBoundaries) (m : Nat) : Prop :=
  IsFrameBd fr m

/-- Specification of a child call `[ca, cstop)` at depth `sp + 1` (`sp < 5`, `rep = 1`)
starting with parent `sp` clean (`frameDirty sp = 0`), paying `cyAt (cstop - ca)` if parent stays
clean and at most `cyAt (cstop - ca) + deltaB` if parent becomes dirty! -/
def ChildRunnerWin {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R_snap : Fin k → Fin k → Int)
    (sp lo hi b1_0 : Nat) (Cg Sg : ℚ) (frs' : Fin 5 → SDBoundaries)
    (P : Nat → Nat → Nat → Prop) (cyAt : Nat → Nat) (deltaB : Nat) : Prop :=
  ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {cmode ca cstop cret : Nat} {s : State},
    P cmode ca cstop →
    (cmode = 0 ∨ cmode = 1) →
    (hlo_ca : lo ≤ ca) → (hq2 : 2 ≤ cstop - ca) → (hcstop_hi : cstop ≤ hi) → (hhi_k : hi ≤ k) →
    (4096 + 4 * cret < 2 ^ 64) →
    StackDisjoint cmode ca cstop (sp + 1) frs' →
    F0Snap R_snap R (sp + 1) lo hi Cg p.alpha →
    SameRowLat R B0 → FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha →
    (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
    (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
    rdW s (dlay.frameDirty sp) = BitVec.ofNat 64 0 →
    s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run) →
    s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * cret) →
    s.getReg .x10 = BitVec.ofNat 64 cmode →
    s.getReg .x11 = BitVec.ofNat 64 ca →
    s.getReg .x12 = BitVec.ofNat 64 cstop →
    s.getReg .x13 = BitVec.ofNat 64 1 →
    FPRegs dlay.toFPLayout s →
    SDStatic dlay s →
    HasSDStack dlay (sp + 1) frs' s →
    (sp = 0 → rdW s (dlay.frameAddr 0 + 32) = BitVec.ofNat 64 b1_0) →
    (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
    (∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j) →
    (∀ i j, i < hi → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      let cy := cyAt (cstop - ca) + if rdW sf (dlay.frameDirty sp) = BitVec.ofNat 64 0 then 0 else deltaB
      GuardedRunsLe regions s sf cy cy ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * cret) ∧
      FPRegs dlay.toFPLayout sf ∧
      SDStatic dlay sf ∧
      HasSDStack dlay (sp + 1) frs' sf ∧
      MemExcept s sf (SlideRunMod dlay (sp + 1)) ∧
      SameRowLat Rf B0 ∧
      FPCholeskyInvGap Rf MUf Df lo Cg hi FP_P p.alpha ∧
      F0Snap R_snap Rf (sp + 1) lo hi Cg p.alpha ∧
      PrefixSpanEqB R Rf lo (by omega) ∧
      PrefixSpanEqB R Rf hi (by omega) ∧
      (∀ r (hr : r < lo), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
      (∀ r (_hr : hi ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
      (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
      (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
      DirtyTrack dlay 954 1000 (sp + 1) frs' R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ ca ∨ cstop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ ca ∨ cstop ≤ m ∨ m = if cmode = 0 then ca + 1 else cstop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (rdW sf (dlay.frameDirty sp) = BitVec.ofNat 64 0 →
        (cmode = 0 → PrimalCleanFP 9529 10000 Rf ca cstop) ∧
        (cmode = 1 → DualCleanFP 9529 10000 Rf ca cstop)) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < hi, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < hi → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j)

theorem dirtyTrack_compose_frame {regions : MemoryRegions} {k inL outL sp mode base stop : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 5 → SDBoundaries}
    {R0 R1 R2 : Fin k → Fin k → Int} {s0 s1 s2 : State}
    (hdisj : StackDisjoint mode base stop sp frs)
    (h1 : DirtyTrack dlay 954 1000 sp frs R0 R1 s0 s1)
    (h2 : DirtyTrack dlay 954 1000 sp frs R1 R2 s1 s2)
    (hbD : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
      bD (gramMat R2) m ≤ bD (gramMat R1) m) :
    DirtyTrack dlay 954 1000 sp frs R0 R2 s0 s2 := by
  intro sl hsl
  obtain ⟨h1a, h0a⟩ := h1 sl hsl
  obtain ⟨h1b, h0b⟩ := h2 sl hsl
  refine ⟨fun h => h1b (h1a h), fun h0 => ?_⟩
  rcases h0a h0 with ⟨hz1, hsp1⟩ | ⟨hd1, r, hr, hbd, hdrop1⟩
  · rcases h0b hz1 with ⟨hz2, hsp2⟩ | ⟨hd2, r, hr, hbd, hdrop2⟩
    · exact Or.inl ⟨hz2, fun r hr hbd => ⟨(hsp2 r hr hbd).1.trans (hsp1 r hr hbd).1, (hsp1 r hr hbd).2.trans (hsp2 r hr hbd).2⟩⟩
    · exact Or.inr ⟨hd2, r, hr, hbd, by rwa [(hsp1 r hr hbd).1] at hdrop2⟩
  · refine Or.inr ⟨h1b hd1, r, hr, hbd, ?_⟩
    obtain ⟨hd_fr, hne2047⟩ := hdisj sl hsl
    have hcase : r ≤ base ∨ stop ≤ r ∨ r = if mode = 0 then base + 1 else stop - 1 := by
      rcases hbd with rfl | rfl | rfl | ⟨h2047, _, _⟩
      · exact hd_fr.1
      · exact hd_fr.2.1
      · exact hd_fr.2.2
      · exact absurd h2047 hne2047
    have hle := hbD r hr hcase
    have hmul : (1000 : Int) * bD (gramMat R2) r ≤ (1000 : Int) * bD (gramMat R1) r := by linarith
    exact lt_of_le_of_lt (by simpa using hmul) hdrop1

theorem spanOrDropB_compose_le {k m : Nat} {R0 R1 R2 : Fin k → Fin k → Int} (hm : m ≤ k)
    (h1 : SpanOrDropB 9501 10000 R0 R1 m hm) (h2 : SpanOrDropB 9501 10000 R1 R2 m hm)
    (hle : bD (gramMat R2) m ≤ bD (gramMat R1) m) :
    SpanOrDropB 9501 10000 R0 R2 m hm := by
  rcases h1 with ⟨heq1, hsp1⟩ | hdrop1
  · rcases h2 with ⟨heq2, hsp2⟩ | hdrop2
    · exact Or.inl ⟨heq2.trans heq1, hsp1.trans hsp2⟩
    · exact Or.inr (by rwa [heq1] at hdrop2)
  · exact Or.inr (by
      have hmul : (10000 : Int) * bD (gramMat R2) m ≤ (10000 : Int) * bD (gramMat R1) m := by linarith
      exact lt_of_le_of_lt (by simpa using hmul) hdrop1)

theorem stackDisjoint_child {sp mode base stop cut cmode ca cstop : Nat}
    {frs frs' : Fin 5 → SDBoundaries} {hb_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hsp : sp < 5) (hfrs_lt : ∀ sl : Fin 5, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, hb_lt⟩)
    (hdisj : StackDisjoint mode base stop sp frs)
    (hca : base ≤ ca) (hcstop : cstop ≤ stop)
    (htgt_p : (if mode = 0 then base + 1 else stop - 1) ≤ ca ∨
              cstop ≤ (if mode = 0 then base + 1 else stop - 1) ∨
              (if mode = 0 then base + 1 else stop - 1) = (if cmode = 0 then ca + 1 else cstop - 1))
    (hcut_c : cut ≤ ca ∨ cstop ≤ cut ∨ cut = (if cmode = 0 then ca + 1 else cstop - 1))
    (hcut2047 : cut ≠ 2047) :
    StackDisjoint cmode ca cstop (sp + 1) frs' := by
  intro sl hsl
  by_cases hlt : sl.val < sp
  · rw [hfrs_lt sl hlt]
    obtain ⟨hp, hne2047⟩ := hdisj sl hlt
    have hlift : ∀ x, (x ≤ base ∨ stop ≤ x ∨ x = if mode = 0 then base + 1 else stop - 1) →
        x ≤ ca ∨ cstop ≤ x ∨ x = if cmode = 0 then ca + 1 else cstop - 1 := fun x hx => by
      rcases hx with h | h | rfl
      · exact Or.inl (le_trans h hca)
      · exact Or.inr (Or.inl (le_trans hcstop h))
      · exact htgt_p
    exact ⟨⟨hlift _ hp.1, hlift _ hp.2.1, hlift _ hp.2.2⟩, hne2047⟩
  · have heq : sl = ⟨sp, hsp⟩ := Fin.ext (by dsimp; omega)
    rw [heq, hfrs_sp]
    exact ⟨⟨Or.inl hca, hcut_c, Or.inr (Or.inl hcstop)⟩, hcut2047⟩

private theorem dirty_branch_of_track {regions : MemoryRegions} {k inL outL sp base cut stop : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs' : Fin 5 → SDBoundaries}
    {hb_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63}
    {R R1 : Fin k → Fin k → Int} {s0 s1 : State}
    (hdet : (Matrix.of R).det ≠ 0) (hdet1 : (Matrix.of R1).det ≠ 0)
    (hsp : sp < 5) (hbase : base ≤ k) (hcut : cut ≤ k) (hstop : stop ≤ k)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, hb_lt⟩)
    (hdir0 : rdW s0 (dlay.frameDirty sp) = BitVec.ofNat 64 0)
    (hdt : DirtyTrack dlay 954 1000 (sp + 1) frs' R R1 s0 s1)
    (hb : bD (gramMat R1) base ≤ bD (gramMat R) base)
    (hc : bD (gramMat R1) cut ≤ bD (gramMat R) cut)
    (hs : bD (gramMat R1) stop ≤ bD (gramMat R) stop) :
    (rdW s1 (dlay.frameDirty sp) = BitVec.ofNat 64 0 →
      (bD (gramMat R1) base = bD (gramMat R) base ∧ PrefixSpanEqB R R1 base hbase) ∧
      (bD (gramMat R1) cut = bD (gramMat R) cut ∧ PrefixSpanEqB R R1 cut hcut) ∧
      (bD (gramMat R1) stop = bD (gramMat R) stop ∧ PrefixSpanEqB R R1 stop hstop)) ∧
    (rdW s1 (dlay.frameDirty sp) ≠ BitVec.ofNat 64 0 →
      (1000 : Int) * (bD (gramMat R1) base * bD (gramMat R1) cut * bD (gramMat R1) stop) <
        (954 : Int) * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop)) := by
  have htr := (hdt ⟨sp, hsp⟩ (Nat.lt_succ_self sp)).2 hdir0
  rw [hfrs_sp] at htr
  have hcut2047 : cut ≠ 2047 := by have := dlay.hkN; unfold FP_N at this; omega
  constructor
  · intro hdz
    rcases htr with ⟨_, hsp_all⟩ | ⟨hd1, _⟩
    · exact ⟨hsp_all base hbase (Or.inl rfl), hsp_all cut hcut (Or.inr (Or.inl rfl)), hsp_all stop hstop (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact absurd hdz (by rw [hd1]; decide)
  · intro hne
    rcases htr with ⟨hz, _⟩ | ⟨_, r, hr, hbd, hdrop⟩
    · exact absurd hz hne
    · refine bD_triple_drop hdet hdet1 hbase hcut hstop hb hc hs ?_
      rcases hbd with rfl | rfl | rfl | ⟨h2047, _, _⟩
      · exact Or.inl hdrop
      · exact Or.inr (Or.inl hdrop)
      · exact Or.inr (Or.inr hdrop)
      · exact absurd h2047 hcut2047

private theorem lll_gsRatio_ge_200_287_sr {k lo hi a q : Nat} {R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {Cg alpha : ℚ}
    (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P alpha) (ha287 : alpha ≤ 287 / 200)
    (hlo_a : lo ≤ a) (haq : a + q ≤ hi) :
    ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsSqR R (a + j) / gsSqR R a := by
  have hdet := hinv.hdet; have hhi_k := hinv.hi
  intro j
  induction j with
  | zero => intro _; rw [pow_zero, Nat.add_zero, div_self (gsSqR_pos R hdet (by omega)).ne']
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have hlov := hinv.hlov (a + j) (by omega) (by omega)
    have haR : (alpha : ℝ) ≤ (287 : ℝ) / 200 := by have := Rat.cast_le (K := ℝ).mpr ha287; simpa using this
    have hga : 0 < gsSqR R a := gsSqR_pos R hdet (by omega)
    have hlovR : gsSqR R (a + j) ≤ (alpha : ℝ) * gsSqR R (a + j + 1) := by
      rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)]; exact_mod_cast hlov
    have hstep : ((200 : ℝ) / 287) * gsSqR R (a + j) ≤ gsSqR R (a + (j + 1)) := by
      rw [show a + (j + 1) = a + j + 1 by omega]
      have h1 : gsSqR R (a + j) ≤ ((287 : ℝ) / 200) * gsSqR R (a + j + 1) :=
        hlovR.trans (mul_le_mul_of_nonneg_right haR (gsSqR_pos R hdet (by omega)).le)
      linarith
    have hdiv := div_le_div_of_nonneg_right hstep hga.le
    rw [mul_div_assoc] at hdiv; rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left hprev (by norm_num)).trans hdiv

private theorem lll_dualGsRatio_ge_200_287_sr {k lo hi a q : Nat} {R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {Cg alpha : ℚ}
    (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P alpha) (ha287 : alpha ≤ 287 / 200)
    (hlo_a : lo ≤ a) (haq : a + q ≤ hi) :
    ∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)) := by
  have hdet := hinv.hdet; have hhi_k := hinv.hi
  intro j
  induction j with
  | zero => intro hj; rw [pow_zero, Nat.sub_zero, div_self (gsSqR_pos R hdet (by omega)).ne']
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have hgs_eq : ∀ {n1 n2 : Nat} (h1 : n1 < k) (h2 : n2 < k), n1 = n2 → gsSqQ R n1 h1 = gsSqQ R n2 h2 := by
      intro n1 n2 h1 h2 rfl; rfl
    have hlov : gsSqQ R (a + (q - 1 - (j + 1))) (by omega) ≤ alpha * gsSqQ R (a + (q - 1 - j)) (by omega) := by
      rw [← hgs_eq (by omega) (by omega) (show a + (q - 1 - (j + 1)) + 1 = a + (q - 1 - j) by omega)]
      exact hinv.hlov (a + (q - 1 - (j + 1))) (by omega) (by omega)
    have haR : (alpha : ℝ) ≤ (287 : ℝ) / 200 := by have := Rat.cast_le (K := ℝ).mpr ha287; simpa using this
    have hp_curr : 0 < gsSqR R (a + (q - 1 - (j + 1))) := gsSqR_pos R hdet (by omega)
    have hp_prev : 0 < gsSqR R (a + (q - 1 - j)) := gsSqR_pos R hdet (by omega)
    have hp_last : 0 < gsSqR R (a + (q - 1)) := gsSqR_pos R hdet (by omega)
    have hlovR : gsSqR R (a + (q - 1 - (j + 1))) ≤ ((287 : ℝ) / 200) * gsSqR R (a + (q - 1 - j)) := by
      have h1 : gsSqR R (a + (q - 1 - (j + 1))) ≤ (alpha : ℝ) * gsSqR R (a + (q - 1 - j)) := by
        rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)]; exact_mod_cast hlov
      exact h1.trans (mul_le_mul_of_nonneg_right haR hp_prev.le)
    have hdiv_step : ((200 : ℝ) / 287) * (gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j))) ≤
        gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - (j + 1))) := by
      rw [le_div_iff₀ hp_curr, show ((200 : ℝ) / 287) * (gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j))) *
        gsSqR R (a + (q - 1 - (j + 1))) = gsSqR R (a + (q - 1)) * (((200 : ℝ) / 287) * gsSqR R (a + (q - 1 - (j + 1))) / gsSqR R (a + (q - 1 - j))) by ring]
      have hfrac : ((200 : ℝ) / 287) * gsSqR R (a + (q - 1 - (j + 1))) / gsSqR R (a + (q - 1 - j)) ≤ 1 := by
        rw [div_le_one hp_prev]; linarith
      nlinarith
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left hprev (by norm_num)).trans hdiv_step

/-- Verified Phase 1 loop (`lbl_sd_p1_lp = 3143..3168`) with exact Clean/Dirty `(cyLoopSum, deltaB)` tracking! -/
private theorem run_sd_p1_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R_snap : Fin k → Fin k → Int)
    {sp lo hi ret mode base stop b1 cut rep deltaB : Nat} {Cg Sg : ℚ}
    {cyP1At : Nat → Nat} {frs frs' : Fin 5 → SDBoundaries}
    (hsp : sp < 5) (hmode : mode = 0 ∨ mode = 1) (hb1_2 : 2 ≤ b1)
    (hlo_base : lo ≤ base) (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ 2 * b1) (hstop_hi : stop ≤ hi) (hhi_k : hi ≤ k)
    (hcut : cut = if mode = 0 then base + b1 else stop - b1)
    {hb_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 5, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hchildP1 : ChildRunnerWin dlay p B0 R_snap sp lo hi b1 Cg Sg frs'
      (fun cmode ca cstop =>
        (mode = 0 → cmode = 1 ∧ ca = cut ∧ cut + 2 ≤ cstop ∧ cstop ≤ stop) ∧
        (mode = 1 → cmode = 0 ∧ base ≤ ca ∧ ca + 2 ≤ cut ∧ cstop = cut))
      cyP1At deltaB) :
    ∀ (rem : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      b1 + rem < stop - base →
      F0Snap R_snap R (sp + 1) lo hi Cg p.alpha →
      SameRowLat R B0 → FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p1_lp) →
      FPRegs dlay.toFPLayout s →
      SDStatic dlay s →
      HasSDStack dlay (sp + 1) frs' s →
      FrameHdr dlay sp ret mode base stop b1 cut rep s →
      rdW s (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (b1 + rem) →
      rdW s (dlay.frameDirty sp) = BitVec.ofNat 64 0 →
      (mode = 0 → PrimalCleanFP 9529 10000 R base cut ∧
        ∀ r, b1 + rem < r → r < stop - base → DualCleanFP 9529 10000 R cut (base + r + 1)) →
      (mode = 1 → DualCleanFP 9529 10000 R cut stop ∧
        ∀ r, b1 + rem < r → r < stop - base → PrimalCleanFP 9529 10000 R (stop - 1 - r) cut) →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < hi → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        let cy := 32 + cyLoopSum rem cyP1At + if sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p2_init) then 0 else deltaB
        GuardedRunsLe regions s sf cy cy ∧
        FPRegs dlay.toFPLayout sf ∧
        SDStatic dlay sf ∧
        HasSDStack dlay (sp + 1) frs' sf ∧
        FrameHdr dlay sp ret mode base stop b1 cut rep sf ∧
        MemExcept s sf (SlideRunMod dlay sp) ∧
        SameRowLat Rf B0 ∧
        FPCholeskyInvGap Rf MUf Df lo Cg hi FP_P p.alpha ∧
        F0Snap R_snap Rf (sp + 1) lo hi Cg p.alpha ∧
        PrefixSpanEqB R Rf lo (by omega) ∧
        PrefixSpanEqB R Rf hi hhi_k ∧
        (∀ r (hr : r < lo), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
        (∀ r (_hr : hi ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
        (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
        (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
        DirtyTrack dlay 954 1000 sp frs R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        ((sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) ∧
            (1000 : Int) * (bD (gramMat Rf) base * bD (gramMat Rf) cut * bD (gramMat Rf) stop) <
              (954 : Int) * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop)) ∨
         (sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p2_init) ∧
            sf.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) ∧
            rdW sf (dlay.frameDirty sp) = BitVec.ofNat 64 0 ∧
            (mode = 0 → PrimalCleanFP 9529 10000 Rf base cut ∧
              ∀ r, b1 < r → r < stop - base → DualCleanFP 9529 10000 Rf cut (base + r + 1)) ∧
            (mode = 1 → DualCleanFP 9529 10000 Rf cut stop ∧
              ∀ r, b1 < r → r < stop - base → PrimalCleanFP 9529 10000 Rf (stop - 1 - r) cut))) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < hi, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < hi → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hdb_lt := dlay.db_lt_pow64
  have hf_8r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 1 < 82 by omega)
  have hf_16r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 2 < 82 by omega)
  have hf_24r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 3 < 82 by omega)
  have hf_32r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 4 < 82 by omega)
  have hf_40r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 5 < 82 by omega)
  have hf_56w := dlay.dbHdr82_ok.word (show 32 + 10 * sp + 7 < 82 by omega)
  have hf_56r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 7 < 82 by omega)
  have hf_64r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 8 < 82 by omega)
  have ha8 : dlay.db + 8 * (32 + 10 * sp + 1) = dlay.frameAddr sp + 8 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha32 : dlay.db + 8 * (32 + 10 * sp + 4) = dlay.frameAddr sp + 32 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha40 : dlay.db + 8 * (32 + 10 * sp + 5) = dlay.frameAddr sp + 40 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha64 : dlay.db + 8 * (32 + 10 * sp + 8) = dlay.frameDirty sp := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
  rw [ha8] at hf_8r; rw [ha16] at hf_16r; rw [ha24] at hf_24r; rw [ha32] at hf_32r; rw [ha40] at hf_40r; rw [ha56] at hf_56w hf_56r; rw [ha64] at hf_64r
  intro rem
  induction rem with
  | zero =>
    intro R MU D s hle hsnap hlat hinv hgsR hrowsR hpc hregs hst hstk hhdr h56 hdir0 hcl0 hcl1 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3143) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3143
      (pc_jal_bwd (idx := 3143) (off := 2092260) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3144) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3144
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 3145) (addr := dlay.frameAddr sp + 32) (by omega) hpc2 dec_3145
      (by rw [hr2 .x6 (by decide), hx6_1v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hf_32r.1 hf_32r.2.1 hf_32r.2.2 (by decide)
    have hge_ok : ¬ BitVec.slt (s3.getReg .x29) (s3.getReg .x28) := by
      rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hb1, hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56, Nat.add_zero]
      intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mp hlt; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 3146) (target := lbl_sd_p2_init) (by omega) hpc3 dec_3146
      (Or.inl ⟨hge_ok, pc_branch_fwd (idx := 3146) (off := 92) (target := 3169) (by decide) (by omega)⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    exact ⟨s4, R, MU, D,
      (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono
        (by simp [hpc4, cyLoopSum_zero]) (by simp [hpc4, cyLoopSum_zero]),
      hregs4, sdStatic_of_mem_eq hst hm4_s, hasSDStack_of_mem_eq hstk hm4_s, hhdr.of_mem_eq hm4_s,
      MemExcept.of_mem_eq hm4_s _, hlat, hinv, hsnap, PrefixSpanEqB.refl R lo (by omega), PrefixSpanEqB.refl R hi hhi_k,
      fun _ _ => rfl, fun _ _ _ => rfl, hgsR, hrowsR,
      fun _ _ => ⟨fun h => (rdW_of_mem_eq hm4_s _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm4_s _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R r hr⟩⟩⟩,
      fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R m hm⟩, fun _ _ _ => le_rfl,
      Or.inr ⟨hpc4, (hr4 .x6).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans hx6_1v)),
        (rdW_of_mem_eq hm4_s _).trans hdir0, by simpa using hcl0, by simpa using hcl1⟩,
      fun r c hr hc => by rw [getS_of_mem_eq hm4_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm4_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm4_s]; exact hMU i j hi hij⟩
  | succ rem' ih =>
    intro R MU D s hle hsnap hlat hinv hgsR hrowsR hpc hregs hst hstk hhdr h56 hdir0 hcl0 hcl1 hB hD hMU
    let i := b1 + (rem' + 1)
    have hi_gt : b1 < i := by dsimp [i]; omega
    have hi_lt : i < stop - base := by dsimp [i]; omega
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3143) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3143
      (pc_jal_bwd (idx := 3143) (off := 2092260) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3144) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3144
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 3145) (addr := dlay.frameAddr sp + 32) (by omega) hpc2 dec_3145
      (by rw [hr2 .x6 (by decide), hx6_1v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hf_32r.1 hf_32r.2.1 hf_32r.2.2 (by decide)
    have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 i := by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56]
    have hx29_3v : s3.getReg .x29 = BitVec.ofNat 64 b1 := by rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hb1]
    have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans hx6_1v)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 3146) (target := 3147) (by omega) hpc3 dec_3146
      (Or.inr ⟨by rw [hx29_3v, hx28_3]; exact (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mpr hi_gt, rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (idx := 3147) (addr := dlay.frameAddr sp + 8) (by omega) hpc4 dec_3147
      (by rw [(hr4 .x6).trans hx6_3, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hx7_5v : s5.getReg .x7 = BitVec.ofNat 64 mode := by rw [hx7_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hhdr.hmode]
    have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr5 .x6 (by decide)).trans ((hr4 .x6).trans hx6_3)
    have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 i := (hr5 .x28 (by decide)).trans ((hr4 .x28).trans hx28_3)
    have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 r hne.1).trans ((hr4 r).trans ((hr3 r hne.2.2).trans (hr2 r hne.2.1)))) hregs1
    let cmode : Nat := if mode = 0 then 1 else 0
    let ca : Nat := if mode = 0 then cut else stop - 1 - i
    let cstop : Nat := if mode = 0 then base + i + 1 else cut
    have hsetup : ∃ s11 : State, GuardedRunsLe regions s5 s11 8 8 ∧
        s11.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p1_call) ∧ s11.mem = s5.mem ∧
        FPRegs dlay.toFPLayout s11 ∧
        s11.getReg .x10 = BitVec.ofNat 64 cmode ∧
        s11.getReg .x11 = BitVec.ofNat 64 ca ∧
        s11.getReg .x12 = BitVec.ofNat 64 cstop := by
      rcases hmode with rfl | rfl
      · obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_bne_ex (regions := regions) (idx := 3148) (target := 3149) (by omega) hpc5 dec_3148
          (Or.inr ⟨by rw [hx7_5v, getReg_x0], rfl⟩)
        obtain ⟨t7, rt7, hpct7, hmt7, hx10_7, hrt7⟩ := step_li_nat_ex (regions := regions) (idx := 3149) (rd := .x10) (rd_nat := 1) (by omega) hpct6 dec_3149 (by decide) (by decide) (by decide)
        obtain ⟨t8, rt8, hpct8, hmt8, hx11_8, hrt8⟩ := step_ld_ex (idx := 3150) (addr := dlay.frameAddr sp + 40) (by omega) hpct7 dec_3150
          (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
        obtain ⟨t9, rt9, hpct9, hmt9, hx12_9, hrt9⟩ := step_ld_ex (idx := 3151) (addr := dlay.frameAddr sp + 16) (by omega) hpct8 dec_3151
          (by rw [hrt8 .x6 (by decide), hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
        obtain ⟨t10, rt10, hpct10, hmt10, hx12_10, hrt10⟩ := step_add_nat_ex (regions := regions) (idx := 3152) (by omega) hpct9 dec_3152
          (by rw [hx12_9, rdW_of_mem_eq (hmt8.trans (hmt7.trans (hmt6.trans hm5_s))), hhdr.hbase])
          ((hrt9 .x28 (by decide)).trans ((hrt8 .x28 (by decide)).trans ((hrt7 .x28 (by decide)).trans ((hrt6 .x28).trans hx28_5)))) (by decide)
        obtain ⟨t11, rt11, hpct11, hmt11, hx12_11, hrt11⟩ := step_addi_nat_ex (regions := regions) (idx := 3153) (rd := .x12) (off := 1) (by omega) hpct10 dec_3153 hx12_10 (by decide) (by decide) (by decide)
        obtain ⟨t12, rt12, hpct12, hmt12, hrt12⟩ := step_j_ex (regions := regions) (idx := 3154) (target := lbl_sd_p1_call) (by omega) hpct11 dec_3154
          (pc_jal_fwd (idx := 3154) (off := 24) (target := 3160) (by decide) (by omega))
        have hregs12 : FPRegs dlay.toFPLayout t12 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt12 r).trans ((hrt11 r hne.2.2).trans ((hrt10 r hne.2.2).trans ((hrt9 r hne.2.2).trans ((hrt8 r hne.2.1).trans ((hrt7 r hne.1).trans (hrt6 r))))))) hregs5
        exact ⟨t12, (((((((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).thenDo
          (GuardedRunsLe.of_exact rt9)).thenDo (GuardedRunsLe.of_exact rt10)).thenDo (GuardedRunsLe.of_exact rt11)).thenDo
          (GuardedRunsLe.of_exact rt12)).mono (by omega) (by omega),
          hpct12, hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans hmt6))))), hregs12,
          (hrt12 .x10).trans ((hrt11 .x10 (by decide)).trans ((hrt10 .x10 (by decide)).trans ((hrt9 .x10 (by decide)).trans ((hrt8 .x10 (by decide)).trans hx10_7)))),
          (hrt12 .x11).trans ((hrt11 .x11 (by decide)).trans ((hrt10 .x11 (by decide)).trans ((hrt9 .x11 (by decide)).trans (by dsimp [ca]; rw [hx11_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_s)), hhdr.hcut])))),
          (hrt12 .x12).trans hx12_11⟩
      · obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_bne_ex (regions := regions) (idx := 3148) (target := lbl_sd_p1_dual) (by omega) hpc5 dec_3148
          (Or.inl ⟨by rw [hx7_5v, getReg_x0]; decide, pc_branch_fwd (idx := 3148) (off := 28) (target := 3155) (by decide) (by omega)⟩)
        obtain ⟨t7, rt7, hpct7, hmt7, hx10_7, hrt7⟩ := step_li_nat_ex (regions := regions) (idx := 3155) (rd := .x10) (rd_nat := 0) (by omega) hpct6 dec_3155 (by decide) (by decide) (by decide)
        obtain ⟨t8, rt8, hpct8, hmt8, hx11_8, hrt8⟩ := step_ld_ex (idx := 3156) (addr := dlay.frameAddr sp + 24) (by omega) hpct7 dec_3156
          (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
        obtain ⟨t9, rt9, hpct9, hmt9, hx11_9, hrt9⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3157) (a := stop) (off := 1) (by omega) hpct8 dec_3157
          (by rw [hx11_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_s)), hhdr.hstop]) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
        obtain ⟨t10, rt10, hpct10, hmt10, hx11_10, hrt10⟩ := step_sub_nat_ex (regions := regions) (idx := 3158) (by omega) hpct9 dec_3158 hx11_9
          ((hrt9 .x28 (by decide)).trans ((hrt8 .x28 (by decide)).trans ((hrt7 .x28 (by decide)).trans ((hrt6 .x28).trans hx28_5)))) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
        obtain ⟨t11, rt11, hpct11, hmt11, hx12_11, hrt11⟩ := step_ld_ex (idx := 3159) (addr := dlay.frameAddr sp + 40) (by omega) hpct10 dec_3159
          (by rw [hrt10 .x6 (by decide), hrt9 .x6 (by decide), hrt8 .x6 (by decide), hrt7 .x6 (by decide), hrt6 .x6, hx6_5,
                  show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
        have hregs11 : FPRegs dlay.toFPLayout t11 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt11 r hne.2.2).trans ((hrt10 r hne.2.1).trans ((hrt9 r hne.2.1).trans ((hrt8 r hne.2.1).trans ((hrt7 r hne.1).trans (hrt6 r)))))) hregs5
        exact ⟨t11, ((((((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).thenDo
          (GuardedRunsLe.of_exact rt9)).thenDo (GuardedRunsLe.of_exact rt10)).thenDo (GuardedRunsLe.of_exact rt11)).mono (by omega) (by omega),
          hpct11, hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans hmt6)))), hregs11,
          (hrt11 .x10 (by decide)).trans ((hrt10 .x10 (by decide)).trans ((hrt9 .x10 (by decide)).trans ((hrt8 .x10 (by decide)).trans hx10_7))),
          (hrt11 .x11 (by decide)).trans hx11_10,
          by dsimp [cstop]; rw [hx12_11, rdW_of_mem_eq (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans (hmt6.trans hm5_s))))), hhdr.hcut]⟩
    obtain ⟨s11, r_setup, hpc11, hm11_5, hregs11, hx10_11, hx11_11, hx12_11⟩ := hsetup
    have hm11_s : s11.mem = s.mem := hm11_5.trans hm5_s
    obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_li_nat_ex (regions := regions) (idx := 3160) (rd := .x13) (rd_nat := 1) (by omega) hpc11 dec_3160 (by decide) (by decide) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regions) (idx := 3161) (target := lbl_fp_slide_run) (by omega) hpc12 dec_3161
      (pc_jal_bwd (idx := 3161) (off := 2096908) (target := 3100) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm13_s : s13.mem = s.mem := hm13.trans (hm12.trans hm11_s)
    have hregs13 : FPRegs dlay.toFPLayout s13 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr13 r hne.1).trans (hr12 r hne.2)) hregs11
    have hdisj_c : StackDisjoint cmode ca cstop (sp + 1) frs' :=
      stackDisjoint_child hsp hfrs_lt hfrs_sp hdisj_p
        (by dsimp [ca]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [cmode, ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
            · left; omega
            · right; left; omega)
        (by dsimp [cmode, ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
            · left; omega
            · right; left; omega)
        (by have := dlay.hkN; unfold FP_N at this; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
    have hP1_cond : (mode = 0 → cmode = 1 ∧ ca = cut ∧ cut + 2 ≤ cstop ∧ cstop ≤ stop) ∧
        (mode = 1 → cmode = 0 ∧ base ≤ ca ∧ ca + 2 ≤ cut ∧ cstop = cut) := by
      dsimp [cmode, ca, cstop, i]
      rcases hmode with rfl | rfl
      · simp only [↓reduceIte] at hcut ⊢; subst hcut; exact ⟨fun _ => ⟨trivial, trivial, by omega, by omega⟩, fun h => absurd h (by decide)⟩
      · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hcut ⊢; subst hcut; exact ⟨fun h => absurd h (by decide), fun _ => ⟨trivial, by omega, by omega, trivial⟩⟩
    obtain ⟨s14, R1, MU1, D1, r14, hpc14, hregs14, hst14, hstk14, hmem14, hlat1, hinv1, hsnap1,
        hplo1, hphi1, hlt1, hge1, hgs1, hrows1, hdt1, hsod1, hbD1, hcl14, hB14, hD14, hMU14⟩ :=
      hchildP1 R MU D (cmode := cmode) (ca := ca) (cstop := cstop) (cret := 3162)
        hP1_cond (by dsimp [cmode]; split_ifs <;> simp)
        (by dsimp [ca]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        hhi_k (by omega) hdisj_c hsnap hlat hinv hgsR hrowsR
        ((rdW_of_mem_eq hm13_s _).trans hdir0) hpc13 hx1_13
        ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans hx10_11))
        ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans hx11_11))
        ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans hx12_11))
        ((hr13 .x13 (by decide)).trans hx13_12) hregs13
        (sdStatic_of_mem_eq hst hm13_s) (hasSDStack_of_mem_eq hstk hm13_s)
        (fun hsp0 => by subst hsp0; exact (rdW_of_mem_eq hm13_s _).trans (by simpa [FPSlideDualLayout.frameAddr] using hhdr.hb1))
        (fun r c hr hc => by rw [getS_of_mem_eq hm13_s]; exact hB r c hr hc)
        (fun j hj => by rw [getS_of_mem_eq hm13_s]; exact hD j hj)
        (fun i j hi hij => by rw [getS_of_mem_eq hm13_s]; exact hMU i j hi hij)
    have hmem_s_14 : MemExcept s s14 (SlideRunMod dlay (sp + 1)) := (MemExcept.of_mem_eq hm13_s _).trans hmem14
    have hhdr14 : FrameHdr dlay sp ret mode base stop b1 cut rep s14 :=
      FrameHdr.of_memExcept_slide (by omega) hsp hhdr hmem_s_14
    have h56_14 : rdW s14 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 i :=
      (hmem_s_14 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_slideRunMod_frame_nonDirty dlay (by omega) hsp (by decide))).trans h56
    obtain ⟨s15, r15, hpc15, hm15, hregs15, _, hx6_15, _⟩ := call_load_fp dlay (idx := 3162) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc14 dec_3162
      (pc_jal_bwd (idx := 3162) (off := 2092184) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs14 hstk14.hsp_w
    have hx6_15v : s15.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_15
    obtain ⟨s16, r16, hpc16, hm16, hx7_16, hr16⟩ := step_ld_ex (idx := 3163) (addr := dlay.frameDirty sp) (by omega) hpc15 dec_3163
      (by rw [hx6_15v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl) hf_64r.1 hf_64r.2.1 hf_64r.2.2 (by decide)
    have hm16_14 : s16.mem = s14.mem := hm16.trans hm15
    have hregs16 : FPRegs dlay.toFPLayout s16 := FPRegs.of_sregs (fun r hr =>
      hr16 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs15
    have hdt_s_14 : DirtyTrack dlay 954 1000 (sp + 1) frs' R R1 s s14 :=
      dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm13_s _) hdt1
    have hdt_s_14_p : DirtyTrack dlay 954 1000 sp frs R R1 s s14 := fun sl hsl => by
      have h := hdt_s_14 sl (by omega); rwa [hfrs_lt sl hsl] at h
    have hcut_le : cut ≤ k := by
      rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega
    have hbD1_all : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat R1) m ≤ bD (gramMat R) m := fun m hm hcase =>
      hbD1 m hm (by
        dsimp [cmode, ca, cstop]
        rcases hmode with rfl | rfl <;> rcases hcase with h | h | h | h <;>
          simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
    have hdir_br := dirty_branch_of_track hinv.hdet hinv1.hdet hsp (by omega) hcut_le (by omega) hfrs_sp hdir0 hdt_s_14
      (hbD1_all base (by omega) (Or.inl le_rfl)) (hbD1_all cut hcut_le (Or.inr (Or.inr (Or.inl rfl))))
      (hbD1_all stop (by omega) (Or.inr (Or.inl le_rfl)))
    have hcsize : cstop - ca = rem' + 2 := by
      dsimp [ca, cstop, i]
      rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega
    have hrun_step : GuardedRunsLe regions s s16
        (69 + (cyP1At (rem' + 2) + if rdW s14 (dlay.frameDirty sp) = BitVec.ofNat 64 0 then 0 else deltaB))
        (69 + (cyP1At (rem' + 2) + if rdW s14 (dlay.frameDirty sp) = BitVec.ofNat 64 0 then 0 else deltaB)) := by
      rw [hcsize] at r14
      have h1 := (((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r_setup).thenDo
        (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo r14
      exact ((h1.thenDo r15).thenDo (GuardedRunsLe.of_exact r16)).mono (by omega) (by omega)
    by_cases hdz : rdW s14 (dlay.frameDirty sp) = BitVec.ofNat 64 0
    · simp only [hdz, ↓reduceIte, add_zero] at hrun_step
      obtain ⟨s17, r17, hpc17, hm17, hr17⟩ := step_bne_ex (regions := regions) (idx := 3164) (target := 3165) (by omega) hpc16 dec_3164
        (Or.inr ⟨by rw [hx7_16, rdW_of_mem_eq hm15, hdz, getReg_x0], rfl⟩)
      have hx6_17 : s17.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr17 .x6).trans ((hr16 .x6 (by decide)).trans hx6_15v)
      obtain ⟨s18, r18, hpc18, hm18, hx28_18, hr18⟩ := step_ld_ex (idx := 3165) (addr := dlay.frameAddr sp + 56) (by omega) hpc17 dec_3165
        (by rw [hx6_17, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
      obtain ⟨s19, r19, hpc19, hm19, hx28_19, hr19⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3166) (a := i) (off := 1) (by omega) hpc18 dec_3166
        (by rw [hx28_18, rdW_of_mem_eq (hm17.trans hm16_14), h56_14]) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
      obtain ⟨s20, r20, hpc20, hsd20_eq, hsd20_ne, hr20⟩ := step_sd_ex (idx := 3167) (addr := dlay.frameAddr sp + 56) (by omega) hpc19 dec_3167
        (by rw [hr19 .x6 (by decide), hr18 .x6 (by decide), hx6_17, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
      obtain ⟨s21, r21, hpc21, hm21, hr21⟩ := step_j_ex (regions := regions) (idx := 3168) (target := lbl_sd_p1_lp) (by omega) hpc20 dec_3168
        (pc_jal_bwd (idx := 3168) (off := 2097052) (target := 3143) (by decide) (by decide) (by omega) (by omega))
      have hm19_14 : s19.mem = s14.mem := hm19.trans (hm18.trans (hm17.trans hm16_14))
      have hmem_14_21 : MemExcept s14 s21 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by
        rw [rdW_of_mem_eq hm21, hsd20_ne a ha hne, rdW_of_mem_eq hm19_14]
      have hmem_s_21 : MemExcept s s21 (SlideRunMod dlay sp) :=
        (hmem_s_14.mono fun _ => slideRunMod_mono_sp dlay (by omega)).trans
          (hmem_14_21.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange; omega⟩))
      have hregs21 : FPRegs dlay.toFPLayout s21 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr21 r).trans ((hr20 r).trans ((hr19 r hne).trans ((hr18 r hne).trans (hr17 r))))) hregs16
      have hst21 : SDStatic dlay s21 := sdStatic_of_loopMod hst14 (hmem_14_21.mono fun _ h => by
        rw [h]; exact slideRunMod_to_sdLoopMod dlay (Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)))
      have hstk21 : HasSDStack dlay (sp + 1) frs' s21 := by
        have hkeep : ∀ a, a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s21 a = rdW s14 a := fun a hne ha => hmem_14_21 a ha hne
        exact ⟨hstk14.hsp_le,
          (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk14.hsp_w,
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hbase sl hsl),
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hstop sl hsl),
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hcut sl hsl)⟩
      have hhdr21 : FrameHdr dlay sp ret mode base stop b1 cut rep s21 := by
        have hkeep : ∀ off < 56, rdW s21 (dlay.frameAddr sp + off) = rdW s14 (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_14_21 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
        exact ⟨(hkeep 0 (by decide)).trans hhdr14.hret, (hkeep 8 (by decide)).trans hhdr14.hmode,
               (hkeep 16 (by decide)).trans hhdr14.hbase, (hkeep 24 (by decide)).trans hhdr14.hstop,
               (hkeep 32 (by decide)).trans hhdr14.hb1, (hkeep 40 (by decide)).trans hhdr14.hcut,
               (hkeep 48 (by decide)).trans hhdr14.hrep⟩
      have hdir21 : rdW s21 (dlay.frameDirty sp) = BitVec.ofNat 64 0 :=
        (hmem_14_21 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          (by unfold FPSlideDualLayout.frameDirty; omega)).trans hdz
      obtain ⟨⟨_, hspB⟩, ⟨_, hspC⟩, ⟨_, hspS⟩⟩ := hdir_br.1 hdz
      have hcl0_next : mode = 0 → PrimalCleanFP 9529 10000 R1 base cut ∧
          ∀ r, b1 + rem' < r → r < stop - base → DualCleanFP 9529 10000 R1 cut (base + r + 1) := fun hm0 => by
        subst hm0; obtain ⟨hp0, hdu⟩ := hcl0 rfl
        have hcut0 : cut = base + b1 := by simp [hcut]
        have hp0' := primalCleanFP_of_prefixSpanEqB hinv.hdet hinv1.hdet (by omega) (by omega) hspB hspC
          (hbD1_all (base + 1) (by omega) (Or.inr (Or.inr (Or.inr rfl)))) hp0
        refine ⟨hp0', fun r hr1 hr2 => ?_⟩
        by_cases hri : r = i
        · subst hri; simpa only [cmode, ca, cstop, ↓reduceIte] using (hcl14 hdz).2 rfl
        · have hdom := fp_dual_domino_down hinv.hdet hinv1.hdet (lo := cut) (rLo := base + i + 1) (rHi := stop)
            (by dsimp [i]; omega) (by dsimp [i]; omega) (by omega) hspC hspS
            (fun m hm1 hm2 => by
              have := hdu (m - base) (by dsimp [i] at hm1 ⊢; omega) (by omega)
              simpa only [show base + (m - base) + 1 = m + 1 by omega] using this)
            (fun m hm1 hm2 => hsod1 m (by omega) (Or.inr (by simp only [cstop, ↓reduceIte]; omega)))
          exact hdom.2 (base + r) (by dsimp [i] at hr1 hri ⊢; omega) (by omega)
      have hcl1_next : mode = 1 → DualCleanFP 9529 10000 R1 cut stop ∧
          ∀ r, b1 + rem' < r → r < stop - base → PrimalCleanFP 9529 10000 R1 (stop - 1 - r) cut := fun hm1 => by
        subst hm1; obtain ⟨hd0, hpr⟩ := hcl1 rfl
        have hcut1 : cut = stop - b1 := by simp [hcut]
        have hd0' := dualCleanFP_of_prefixSpanEqB hinv.hdet hinv1.hdet (by omega) (by omega) hspC hspS
          (hbD1_all (stop - 1) (by omega) (Or.inr (Or.inr (Or.inr rfl)))) hd0
        refine ⟨hd0', fun r hr1 hr2 => ?_⟩
        by_cases hri : r = i
        · subst hri; simpa only [cmode, ca, cstop, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using (hcl14 hdz).1 rfl
        · have hdom := fp_primal_domino_up hinv.hdet hinv1.hdet (rLo := base) (rHi := stop - 1 - i) (hi := cut)
            (by dsimp [i]; omega) (by dsimp [i]; omega) (by omega) hspB hspC
            (fun m hm1 hm2 => by
              have := hpr (stop - 1 - m) (by dsimp [i] at hm2 ⊢; omega) (by omega)
              simpa only [show stop - 1 - (stop - 1 - m) = m by omega] using this)
            (fun m hm1 hm2 => hsod1 (m + 1) (by omega) (Or.inl (by simp only [ca, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega)))
          exact hdom.2 (stop - 1 - r) (by omega) (by dsimp [i] at hr1 hri ⊢; omega)
      have h56_21 : rdW s21 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (b1 + rem') := by
        have hsub : i - 1 = b1 + rem' := rfl
        rw [rdW_of_mem_eq hm21, hsd20_eq, hx28_19, hsub]
      obtain ⟨sf, Rf, MUf, Df, rf, hregsf, hstf, hstkf, hhdrf, hmemf, hlatf, hinvf, hsnapf,
          hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, houtf, hBf, hDf, hMUf⟩ :=
        ih R1 MU1 D1 s21 (by omega) hsnap1 hlat1 hinv1 hgs1 hrows1 hpc21 hregs21 hst21 hstk21 hhdr21 h56_21 hdir21 hcl0_next hcl1_next
          (fun r c hr hc => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
            have h := not_trimMod_bAddr dlay (sp := sp) hr hc hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hB14 r c hr hc))
          (fun j hj => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega) (by
            have h := not_trimMod_dAddr dlay (sp := sp) (j := j) (by omega) hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hD14 j hj))
          (fun r j hr hrj => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.muAddr_ok (by omega : r < k) hrj).lt_pow64; omega) (by
            have h := not_trimMod_muAddr dlay (sp := sp) (i := r) (by omega) hrj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hMU14 r j hr hrj))
      have hdt_s_21 : DirtyTrack dlay 954 1000 sp frs R R1 s s21 :=
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_14_p (fun sl _ => by
          have hne : dlay.frameDirty sl.val ≠ dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
          have heq := hmem_14_21 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega) hne
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩)
      have hiter := (((((hrun_step.thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
        (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).mono
        (by omega : _ ≤ 75 + cyP1At (rem' + 2)) (by omega : _ ≤ 75 + cyP1At (rem' + 2))
      have hcy_all : (75 + cyP1At (rem' + 2)) + (32 + cyLoopSum rem' cyP1At + if sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p2_init) then 0 else deltaB) ≤
          32 + cyLoopSum (rem' + 1) cyP1At + if sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p2_init) then 0 else deltaB := by
        have hstep : cyLoopSum (rem' + 1) cyP1At = (75 + cyP1At (rem' + 2)) + cyLoopSum rem' cyP1At := cyLoopSum_succ rem' cyP1At
        rw [hstep]; omega
      refine ⟨sf, Rf, MUf, Df, (hiter.thenDo rf).mono hcy_all hcy_all, hregsf, hstf, hstkf, hhdrf, hmem_s_21.trans hmemf,
        hlatf, hinvf, hsnapf, hplo1.trans hplof, hphi1.trans hphif,
        fun r hr => (hltf r hr).trans (hlt1 r hr), fun r hr hrk => (hgef r hr hrk).trans (hge1 r hr hrk),
        hgsf, hrowsf,
        dirtyTrack_compose_frame hdisj_p hdt_s_21 hdtf (fun m hm hc => hbDf m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))),
        fun m hm ho => spanOrDropB_compose_le hm (hsod1 m hm (by rcases ho with h|h; left; dsimp [ca]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega; right; dsimp [cstop]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)) (hsodf m hm ho) (hbDf m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
        fun m hm hc => (hbDf m hm hc).trans (hbD1_all m hm hc), ?_, hBf, hDf, hMUf⟩
      rcases houtf with ⟨hpc_r, hdrop_f⟩ | hdone
      · left; refine ⟨hpc_r, ?_⟩
        have hb1 := hbD1_all base (by omega) (Or.inl le_rfl)
        have hc1 := hbD1_all cut hcut_le (Or.inr (Or.inr (Or.inl rfl)))
        have hs1 := hbD1_all stop (by omega) (Or.inr (Or.inl le_rfl))
        have hprod1 : bD (gramMat R1) base * bD (gramMat R1) cut * bD (gramMat R1) stop ≤
            bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop :=
          mul_le_mul (mul_le_mul hb1 hc1 (bD_gram_pos R1 hinv1.hdet hcut_le).le (bD_gram_pos R hinv.hdet (by omega)).le)
            hs1 (bD_gram_pos R1 hinv1.hdet (by omega)).le (mul_pos (bD_gram_pos R hinv.hdet (by omega)) (bD_gram_pos R hinv.hdet hcut_le)).le
        linarith
      · exact Or.inr hdone
    · simp only [hdz, ↓reduceIte] at hrun_step
      obtain ⟨s17, r17, hpc17, hm17, hr17⟩ := step_bne_ex (regions := regions) (idx := 3164) (target := lbl_sd_frame_start) (by omega) hpc16 dec_3164
        (Or.inl ⟨by rw [hx7_16, rdW_of_mem_eq hm15, getReg_x0]; exact hdz,
          pc_branch_bwd (idx := 3164) (off := 8036) (target := 3125) (by decide) (by decide) (by omega) (by omega)⟩)
      have hm17_14 : s17.mem = s14.mem := hm17.trans hm16_14
      have hregs17 : FPRegs dlay.toFPLayout s17 := FPRegs.of_sregs (fun r _ => hr17 r) hregs16
      have hne_p2 : s17.pc ≠ BitVec.ofNat 64 (4096 + 4 * lbl_sd_p2_init) := by rw [hpc17]; decide
      have hcy_d : (69 + (cyP1At (rem' + 2) + deltaB)) + 1 ≤
          32 + cyLoopSum (rem' + 1) cyP1At + if s17.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p2_init) then 0 else deltaB := by
        rw [ite_eq_right hne_p2]; have := cyLoopSum_single_le rem' cyP1At; omega
      exact ⟨s17, R1, MU1, D1, (hrun_step.thenDo (GuardedRunsLe.of_exact r17)).mono hcy_d hcy_d,
        hregs17, sdStatic_of_mem_eq hst14 hm17_14, hasSDStack_of_mem_eq hstk14 hm17_14,
        hhdr14.of_mem_eq hm17_14, (hmem_s_14.mono fun _ => slideRunMod_mono_sp dlay (by omega)).trans (MemExcept.of_mem_eq hm17_14 _),
        hlat1, hinv1, hsnap1, hplo1, hphi1, hlt1, hge1, hgs1, hrows1,
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_14_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm17_14 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm17_14 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
        fun m hm ho => hsod1 m hm (by rcases ho with h|h; left; dsimp [ca]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega; right; dsimp [cstop]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega),
        hbD1_all, Or.inl ⟨hpc17, hdir_br.2 hdz⟩,
        fun r c hr hc => by rw [getS_of_mem_eq hm17_14]; exact hB14 r c hr hc,
        fun j hj => by rw [getS_of_mem_eq hm17_14]; exact hD14 j hj,
        fun r j hr hrj => by rw [getS_of_mem_eq hm17_14]; exact hMU14 r j hr hrj⟩

/-- Verified Phase 2 loop (`lbl_sd_p2_lp = 3171..3195`) with exact Clean/Dirty `(cyLoopSum, deltaB)` tracking! -/
private theorem run_sd_p2_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R_snap : Fin k → Fin k → Int)
    {sp lo hi ret mode base stop b1 cut rep deltaB : Nat} {Cg Sg : ℚ}
    {cyP2At : Nat → Nat} {frs frs' : Fin 5 → SDBoundaries}
    (hsp : sp < 5) (hmode : mode = 0 ∨ mode = 1) (hb1_2 : 2 ≤ b1)
    (hlo_base : lo ≤ base) (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ 2 * b1) (hstop_hi : stop ≤ hi) (hhi_k : hi ≤ k)
    (hcut : cut = if mode = 0 then base + b1 else stop - b1)
    {hb_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 5, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hchildP2 : ChildRunnerWin dlay p B0 R_snap sp lo hi b1 Cg Sg frs'
      (fun cmode ca cstop =>
        (mode = 0 → cmode = 1 ∧ ca = base + 1 ∧ base + 3 ≤ cstop ∧ cstop ≤ cut + 1) ∧
        (mode = 1 → cmode = 0 ∧ cut - 1 ≤ ca ∧ ca + 2 ≤ stop - 1 ∧ cstop = stop - 1))
      cyP2At deltaB) :
    ∀ (rem : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      rem + 1 ≤ b1 →
      F0Snap R_snap R (sp + 1) lo hi Cg p.alpha →
      SameRowLat R B0 → FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p2_lp) →
      FPRegs dlay.toFPLayout s →
      SDStatic dlay s →
      HasSDStack dlay (sp + 1) frs' s →
      FrameHdr dlay sp ret mode base stop b1 cut rep s →
      rdW s (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (rem + 1) →
      rdW s (dlay.frameDirty sp) = BitVec.ofNat 64 0 →
      (mode = 0 → PrimalCleanFP 9529 10000 R base cut ∧
        (∀ r, b1 < r → r < stop - base → DualCleanFP 9529 10000 R cut (base + r + 1)) ∧
        (∀ r, rem + 1 < r → r ≤ b1 → DualCleanFP 9529 10000 R (base + 1) (base + r + 1))) →
      (mode = 1 → DualCleanFP 9529 10000 R cut stop ∧
        (∀ r, b1 < r → r < stop - base → PrimalCleanFP 9529 10000 R (stop - 1 - r) cut) ∧
        (∀ r, rem + 1 < r → r ≤ b1 → PrimalCleanFP 9529 10000 R (stop - 1 - r) (stop - 1))) →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < hi → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        let cy := 32 + cyLoopSum rem cyP2At + if sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p3) then 0 else deltaB
        GuardedRunsLe regions s sf cy cy ∧
        FPRegs dlay.toFPLayout sf ∧
        SDStatic dlay sf ∧
        HasSDStack dlay (sp + 1) frs' sf ∧
        FrameHdr dlay sp ret mode base stop b1 cut rep sf ∧
        MemExcept s sf (SlideRunMod dlay sp) ∧
        SameRowLat Rf B0 ∧
        FPCholeskyInvGap Rf MUf Df lo Cg hi FP_P p.alpha ∧
        F0Snap R_snap Rf (sp + 1) lo hi Cg p.alpha ∧
        PrefixSpanEqB R Rf lo (by omega) ∧
        PrefixSpanEqB R Rf hi hhi_k ∧
        (∀ r (hr : r < lo), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
        (∀ r (_hr : hi ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
        (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
        (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
        DirtyTrack dlay 954 1000 sp frs R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        ((sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) ∧
            (1000 : Int) * (bD (gramMat Rf) base * bD (gramMat Rf) cut * bD (gramMat Rf) stop) <
              (954 : Int) * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop)) ∨
         (sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p3) ∧
            rdW sf (dlay.frameDirty sp) = BitVec.ofNat 64 0 ∧
            (mode = 0 → PrimalCleanFP 9529 10000 Rf base cut ∧
              ∀ r, 2 ≤ r → r < stop - base → DualCleanFP 9529 10000 Rf (base + if r ≤ b1 then 1 else b1) (base + r + 1)) ∧
            (mode = 1 → DualCleanFP 9529 10000 Rf cut stop ∧
              ∀ u, 2 ≤ u → u < stop - base → PrimalCleanFP 9529 10000 Rf (stop - 1 - u) (stop - if u ≤ b1 then 1 else b1)))) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < hi, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < hi → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hdb_lt := dlay.db_lt_pow64
  have hf_8r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 1 < 82 by omega)
  have hf_16r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 2 < 82 by omega)
  have hf_24r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 3 < 82 by omega)
  have hf_56w := dlay.dbHdr82_ok.word (show 32 + 10 * sp + 7 < 82 by omega)
  have hf_56r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 7 < 82 by omega)
  have hf_64r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 8 < 82 by omega)
  have ha8 : dlay.db + 8 * (32 + 10 * sp + 1) = dlay.frameAddr sp + 8 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha64 : dlay.db + 8 * (32 + 10 * sp + 8) = dlay.frameDirty sp := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
  rw [ha8] at hf_8r; rw [ha16] at hf_16r; rw [ha24] at hf_24r; rw [ha56] at hf_56w hf_56r; rw [ha64] at hf_64r
  intro rem
  induction rem with
  | zero =>
    intro R MU D s hle hsnap hlat hinv hgsR hrowsR hpc hregs hst hstk hhdr h56 hdir0 hcl0 hcl1 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3171) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3171
      (pc_jal_bwd (idx := 3171) (off := 2092148) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3172) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3172
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_li_nat_ex (regions := regions) (idx := 3173) (rd := .x29) (rd_nat := 2) (by omega) hpc2 dec_3173 (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_blt_ex (regions := regions) (idx := 3174) (target := lbl_sd_p3) (by omega) hpc3 dec_3174
      (Or.inl ⟨by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56, hx29_3]; decide,
        pc_branch_fwd (idx := 3174) (off := 88) (target := 3196) (by decide) (by omega)⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    refine ⟨s4, R, MU, D,
      (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono
        (by simp [hpc4, cyLoopSum_zero]) (by simp [hpc4, cyLoopSum_zero]),
      hregs4, sdStatic_of_mem_eq hst hm4_s, hasSDStack_of_mem_eq hstk hm4_s, hhdr.of_mem_eq hm4_s,
      MemExcept.of_mem_eq hm4_s _, hlat, hinv, hsnap, PrefixSpanEqB.refl R lo (by omega), PrefixSpanEqB.refl R hi hhi_k,
      fun _ _ => rfl, fun _ _ _ => rfl, hgsR, hrowsR,
      fun _ _ => ⟨fun h => (rdW_of_mem_eq hm4_s _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm4_s _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R r hr⟩⟩⟩,
      fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R m hm⟩, fun _ _ _ => le_rfl,
      Or.inr ⟨hpc4, (rdW_of_mem_eq hm4_s _).trans hdir0, ?_, ?_⟩,
      fun r c hr hc => by rw [getS_of_mem_eq hm4_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm4_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm4_s]; exact hMU i j hi hij⟩
    · intro hm0; obtain ⟨hp0, hp1, hp2⟩ := hcl0 hm0
      refine ⟨hp0, fun r hr2 hrlt => ?_⟩
      by_cases hrb : r ≤ b1
      · simp only [hrb, ↓reduceIte]; exact hp2 r (by omega) hrb
      · simp only [hrb, ↓reduceIte]; rw [show base + b1 = cut by subst hm0; simp [hcut]]; exact hp1 r (by omega) hrlt
    · intro hm1; obtain ⟨hd0, hp1, hp2⟩ := hcl1 hm1
      refine ⟨hd0, fun u hu2 hult => ?_⟩
      by_cases hub : u ≤ b1
      · simp only [hub, ↓reduceIte]; exact hp2 u (by omega) hub
      · simp only [hub, ↓reduceIte]; rw [show stop - b1 = cut by subst hm1; simp [hcut]]; exact hp1 u (by omega) hult
  | succ rem' ih =>
    intro R MU D s hle hsnap hlat hinv hgsR hrowsR hpc hregs hst hstk hhdr h56 hdir0 hcl0 hcl1 hB hD hMU
    let i := rem' + 2
    have hi_ge2 : 2 ≤ i := by dsimp [i]; omega
    have hi_le : i ≤ b1 := by dsimp [i]; omega
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3171) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3171
      (pc_jal_bwd (idx := 3171) (off := 2092148) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3172) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3172
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_li_nat_ex (regions := regions) (idx := 3173) (rd := .x29) (rd_nat := 2) (by omega) hpc2 dec_3173 (by decide) (by decide) (by decide)
    have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 i := by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56]
    have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans hx6_1v)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_blt_ex (regions := regions) (idx := 3174) (target := 3175) (by omega) hpc3 dec_3174
      (Or.inr ⟨by rw [hx28_3, hx29_3]; intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)).mp hlt; omega, rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (idx := 3175) (addr := dlay.frameAddr sp + 8) (by omega) hpc4 dec_3175
      (by rw [(hr4 .x6).trans hx6_3, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hx7_5v : s5.getReg .x7 = BitVec.ofNat 64 mode := by rw [hx7_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hhdr.hmode]
    have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr5 .x6 (by decide)).trans ((hr4 .x6).trans hx6_3)
    have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 i := (hr5 .x28 (by decide)).trans ((hr4 .x28).trans hx28_3)
    have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 r hne.1).trans ((hr4 r).trans ((hr3 r hne.2.2).trans (hr2 r hne.2.1)))) hregs1
    let cmode : Nat := if mode = 0 then 1 else 0
    let ca : Nat := if mode = 0 then base + 1 else stop - 1 - i
    let cstop : Nat := if mode = 0 then base + i + 1 else stop - 1
    have hsetup : ∃ s11 : State, GuardedRunsLe regions s5 s11 8 8 ∧
        s11.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p2_call) ∧ s11.mem = s5.mem ∧
        FPRegs dlay.toFPLayout s11 ∧
        s11.getReg .x10 = BitVec.ofNat 64 cmode ∧
        s11.getReg .x11 = BitVec.ofNat 64 ca ∧
        s11.getReg .x12 = BitVec.ofNat 64 cstop := by
      rcases hmode with rfl | rfl
      · obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_bne_ex (regions := regions) (idx := 3176) (target := 3177) (by omega) hpc5 dec_3176
          (Or.inr ⟨by rw [hx7_5v, getReg_x0], rfl⟩)
        obtain ⟨t7, rt7, hpct7, hmt7, hx10_7, hrt7⟩ := step_li_nat_ex (regions := regions) (idx := 3177) (rd := .x10) (rd_nat := 1) (by omega) hpct6 dec_3177 (by decide) (by decide) (by decide)
        obtain ⟨t8, rt8, hpct8, hmt8, hx11_8, hrt8⟩ := step_ld_ex (idx := 3178) (addr := dlay.frameAddr sp + 16) (by omega) hpct7 dec_3178
          (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
        have hx11_8v : t8.getReg .x11 = BitVec.ofNat 64 base := by rw [hx11_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_s)), hhdr.hbase]
        obtain ⟨t9, rt9, hpct9, hmt9, hx12_9, hrt9⟩ := step_add_nat_ex (regions := regions) (idx := 3179) (by omega) hpct8 dec_3179 hx11_8v
          ((hrt8 .x28 (by decide)).trans ((hrt7 .x28 (by decide)).trans ((hrt6 .x28).trans hx28_5))) (by decide)
        obtain ⟨t10, rt10, hpct10, hmt10, hx12_10, hrt10⟩ := step_addi_nat_ex (regions := regions) (idx := 3180) (rd := .x12) (off := 1) (by omega) hpct9 dec_3180 hx12_9 (by decide) (by decide) (by decide)
        obtain ⟨t11, rt11, hpct11, hmt11, hx11_11, hrt11⟩ := step_addi_nat_ex (regions := regions) (idx := 3181) (rd := .x11) (off := 1) (by omega) hpct10 dec_3181
          ((hrt10 .x11 (by decide)).trans ((hrt9 .x11 (by decide)).trans hx11_8v)) (by decide) (by decide) (by decide)
        obtain ⟨t12, rt12, hpct12, hmt12, hrt12⟩ := step_j_ex (regions := regions) (idx := 3182) (target := lbl_sd_p2_call) (by omega) hpct11 dec_3182
          (pc_jal_fwd (idx := 3182) (off := 20) (target := 3187) (by decide) (by omega))
        have hregs12 : FPRegs dlay.toFPLayout t12 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt12 r).trans ((hrt11 r hne.2.1).trans ((hrt10 r hne.2.2).trans ((hrt9 r hne.2.2).trans ((hrt8 r hne.2.1).trans ((hrt7 r hne.1).trans (hrt6 r))))))) hregs5
        exact ⟨t12, (((((((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).thenDo
          (GuardedRunsLe.of_exact rt9)).thenDo (GuardedRunsLe.of_exact rt10)).thenDo (GuardedRunsLe.of_exact rt11)).thenDo
          (GuardedRunsLe.of_exact rt12)).mono (by omega) (by omega),
          hpct12, hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans hmt6))))), hregs12,
          (hrt12 .x10).trans ((hrt11 .x10 (by decide)).trans ((hrt10 .x10 (by decide)).trans ((hrt9 .x10 (by decide)).trans ((hrt8 .x10 (by decide)).trans hx10_7)))),
          (hrt12 .x11).trans hx11_11,
          (hrt12 .x12).trans ((hrt11 .x12 (by decide)).trans hx12_10)⟩
      · obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_bne_ex (regions := regions) (idx := 3176) (target := lbl_sd_p2_dual) (by omega) hpc5 dec_3176
          (Or.inl ⟨by rw [hx7_5v, getReg_x0]; decide, pc_branch_fwd (idx := 3176) (off := 28) (target := 3183) (by decide) (by omega)⟩)
        obtain ⟨t7, rt7, hpct7, hmt7, hx10_7, hrt7⟩ := step_li_nat_ex (regions := regions) (idx := 3183) (rd := .x10) (rd_nat := 0) (by omega) hpct6 dec_3183 (by decide) (by decide) (by decide)
        obtain ⟨t8, rt8, hpct8, hmt8, hx12_8, hrt8⟩ := step_ld_ex (idx := 3184) (addr := dlay.frameAddr sp + 24) (by omega) hpct7 dec_3184
          (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
        obtain ⟨t9, rt9, hpct9, hmt9, hx12_9, hrt9⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3185) (a := stop) (off := 1) (by omega) hpct8 dec_3185
          (by rw [hx12_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_s)), hhdr.hstop]) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
        obtain ⟨t10, rt10, hpct10, hmt10, hx11_10, hrt10⟩ := step_sub_nat_ex (regions := regions) (idx := 3186) (by omega) hpct9 dec_3186 hx12_9
          ((hrt9 .x28 (by decide)).trans ((hrt8 .x28 (by decide)).trans ((hrt7 .x28 (by decide)).trans ((hrt6 .x28).trans hx28_5)))) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
        have hregs10 : FPRegs dlay.toFPLayout t10 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt10 r hne.2.1).trans ((hrt9 r hne.2.2).trans ((hrt8 r hne.2.2).trans ((hrt7 r hne.1).trans (hrt6 r))))) hregs5
        exact ⟨t10, (((((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).thenDo
          (GuardedRunsLe.of_exact rt9)).thenDo (GuardedRunsLe.of_exact rt10)).mono (by omega) (by omega),
          hpct10, hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans hmt6))), hregs10,
          (hrt10 .x10 (by decide)).trans ((hrt9 .x10 (by decide)).trans ((hrt8 .x10 (by decide)).trans hx10_7)),
          hx11_10, (hrt10 .x12 (by decide)).trans hx12_9⟩
    obtain ⟨s11, r_setup, hpc11, hm11_5, hregs11, hx10_11, hx11_11, hx12_11⟩ := hsetup
    have hm11_s : s11.mem = s.mem := hm11_5.trans hm5_s
    obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_li_nat_ex (regions := regions) (idx := 3187) (rd := .x13) (rd_nat := 1) (by omega) hpc11 dec_3187 (by decide) (by decide) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regions) (idx := 3188) (target := lbl_fp_slide_run) (by omega) hpc12 dec_3188
      (pc_jal_bwd (idx := 3188) (off := 2096800) (target := 3100) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm13_s : s13.mem = s.mem := hm13.trans (hm12.trans hm11_s)
    have hregs13 : FPRegs dlay.toFPLayout s13 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr13 r hne.1).trans (hr12 r hne.2)) hregs11
    have hdisj_c : StackDisjoint cmode ca cstop (sp + 1) frs' :=
      stackDisjoint_child hsp hfrs_lt hfrs_sp hdisj_p
        (by dsimp [ca]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [cmode, ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
            · left; omega
            · right; left; omega)
        (by dsimp [cmode, ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
            · by_cases hi_eq : i = b1
              · right; right; omega
              · right; left; omega
            · by_cases hi_eq : i = b1
              · right; right; omega
              · left; omega)
        (by have := dlay.hkN; unfold FP_N at this; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
    have hP2_cond : (mode = 0 → cmode = 1 ∧ ca = base + 1 ∧ base + 3 ≤ cstop ∧ cstop ≤ cut + 1) ∧
        (mode = 1 → cmode = 0 ∧ cut - 1 ≤ ca ∧ ca + 2 ≤ stop - 1 ∧ cstop = stop - 1) := by
      dsimp [cmode, ca, cstop, i]
      rcases hmode with rfl | rfl
      · simp only [↓reduceIte] at hcut ⊢; subst hcut; exact ⟨fun _ => ⟨trivial, trivial, by omega, by omega⟩, fun h => absurd h (by decide)⟩
      · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hcut ⊢; subst hcut; exact ⟨fun h => absurd h (by decide), fun _ => ⟨trivial, by omega, by omega, trivial⟩⟩
    obtain ⟨s14, R1, MU1, D1, r14, hpc14, hregs14, hst14, hstk14, hmem14, hlat1, hinv1, hsnap1,
        hplo1, hphi1, hlt1, hge1, hgs1, hrows1, hdt1, hsod1, hbD1, hcl14, hB14, hD14, hMU14⟩ :=
      hchildP2 R MU D (cmode := cmode) (ca := ca) (cstop := cstop) (cret := 3189)
        hP2_cond (by dsimp [cmode]; split_ifs <;> simp)
        (by dsimp [ca]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        hhi_k (by omega) hdisj_c hsnap hlat hinv hgsR hrowsR
        ((rdW_of_mem_eq hm13_s _).trans hdir0) hpc13 hx1_13
        ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans hx10_11))
        ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans hx11_11))
        ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans hx12_11))
        ((hr13 .x13 (by decide)).trans hx13_12) hregs13
        (sdStatic_of_mem_eq hst hm13_s) (hasSDStack_of_mem_eq hstk hm13_s)
        (fun hsp0 => by subst hsp0; exact (rdW_of_mem_eq hm13_s _).trans (by simpa [FPSlideDualLayout.frameAddr] using hhdr.hb1))
        (fun r c hr hc => by rw [getS_of_mem_eq hm13_s]; exact hB r c hr hc)
        (fun j hj => by rw [getS_of_mem_eq hm13_s]; exact hD j hj)
        (fun i j hi hij => by rw [getS_of_mem_eq hm13_s]; exact hMU i j hi hij)
    have hmem_s_14 : MemExcept s s14 (SlideRunMod dlay (sp + 1)) := (MemExcept.of_mem_eq hm13_s _).trans hmem14
    have hhdr14 : FrameHdr dlay sp ret mode base stop b1 cut rep s14 :=
      FrameHdr.of_memExcept_slide (by omega) hsp hhdr hmem_s_14
    have h56_14 : rdW s14 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 i :=
      (hmem_s_14 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_slideRunMod_frame_nonDirty dlay (by omega) hsp (by decide))).trans h56
    obtain ⟨s15, r15, hpc15, hm15, hregs15, _, hx6_15, _⟩ := call_load_fp dlay (idx := 3189) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc14 dec_3189
      (pc_jal_bwd (idx := 3189) (off := 2092076) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs14 hstk14.hsp_w
    have hx6_15v : s15.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_15
    obtain ⟨s16, r16, hpc16, hm16, hx7_16, hr16⟩ := step_ld_ex (idx := 3190) (addr := dlay.frameDirty sp) (by omega) hpc15 dec_3190
      (by rw [hx6_15v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl) hf_64r.1 hf_64r.2.1 hf_64r.2.2 (by decide)
    have hm16_14 : s16.mem = s14.mem := hm16.trans hm15
    have hregs16 : FPRegs dlay.toFPLayout s16 := FPRegs.of_sregs (fun r hr =>
      hr16 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs15
    have hdt_s_14 : DirtyTrack dlay 954 1000 (sp + 1) frs' R R1 s s14 :=
      dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm13_s _) hdt1
    have hdt_s_14_p : DirtyTrack dlay 954 1000 sp frs R R1 s s14 := fun sl hsl => by
      have h := hdt_s_14 sl (by omega); rwa [hfrs_lt sl hsl] at h
    have hcut_le : cut ≤ k := by
      rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega
    have hbD1_all : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat R1) m ≤ bD (gramMat R) m := fun m hm hcase =>
      hbD1 m hm (by
        dsimp [cmode, ca, cstop]
        rcases hmode with rfl | rfl <;> rcases hcase with h | h | h | h <;>
          simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
    have hdir_br := dirty_branch_of_track hinv.hdet hinv1.hdet hsp (by omega) hcut_le (by omega) hfrs_sp hdir0 hdt_s_14
      (hbD1_all base (by omega) (Or.inl le_rfl)) (hbD1_all cut hcut_le (Or.inr (Or.inr (Or.inl rfl))))
      (hbD1_all stop (by omega) (Or.inr (Or.inl le_rfl)))
    have hcsize : cstop - ca = rem' + 2 := by
      dsimp [ca, cstop, i]
      rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega
    have hrun_step : GuardedRunsLe regions s s16
        (69 + (cyP2At (rem' + 2) + if rdW s14 (dlay.frameDirty sp) = BitVec.ofNat 64 0 then 0 else deltaB))
        (69 + (cyP2At (rem' + 2) + if rdW s14 (dlay.frameDirty sp) = BitVec.ofNat 64 0 then 0 else deltaB)) := by
      rw [hcsize] at r14
      have h1 := (((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r_setup).thenDo
        (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo r14
      exact ((h1.thenDo r15).thenDo (GuardedRunsLe.of_exact r16)).mono (by omega) (by omega)
    by_cases hdz : rdW s14 (dlay.frameDirty sp) = BitVec.ofNat 64 0
    · simp only [hdz, ↓reduceIte, add_zero] at hrun_step
      obtain ⟨s17, r17, hpc17, hm17, hr17⟩ := step_bne_ex (regions := regions) (idx := 3191) (target := 3192) (by omega) hpc16 dec_3191
        (Or.inr ⟨by rw [hx7_16, rdW_of_mem_eq hm15, hdz, getReg_x0], rfl⟩)
      have hx6_17 : s17.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr17 .x6).trans ((hr16 .x6 (by decide)).trans hx6_15v)
      obtain ⟨s18, r18, hpc18, hm18, hx28_18, hr18⟩ := step_ld_ex (idx := 3192) (addr := dlay.frameAddr sp + 56) (by omega) hpc17 dec_3192
        (by rw [hx6_17, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
      obtain ⟨s19, r19, hpc19, hm19, hx28_19, hr19⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3193) (a := i) (off := 1) (by omega) hpc18 dec_3193
        (by rw [hx28_18, rdW_of_mem_eq (hm17.trans hm16_14), h56_14]) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
      obtain ⟨s20, r20, hpc20, hsd20_eq, hsd20_ne, hr20⟩ := step_sd_ex (idx := 3194) (addr := dlay.frameAddr sp + 56) (by omega) hpc19 dec_3194
        (by rw [hr19 .x6 (by decide), hr18 .x6 (by decide), hx6_17, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
      obtain ⟨s21, r21, hpc21, hm21, hr21⟩ := step_j_ex (regions := regions) (idx := 3195) (target := lbl_sd_p2_lp) (by omega) hpc20 dec_3195
        (pc_jal_bwd (idx := 3195) (off := 2097056) (target := 3171) (by decide) (by decide) (by omega) (by omega))
      have hm19_14 : s19.mem = s14.mem := hm19.trans (hm18.trans (hm17.trans hm16_14))
      have hmem_14_21 : MemExcept s14 s21 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by
        rw [rdW_of_mem_eq hm21, hsd20_ne a ha hne, rdW_of_mem_eq hm19_14]
      have hmem_s_21 : MemExcept s s21 (SlideRunMod dlay sp) :=
        (hmem_s_14.mono fun _ => slideRunMod_mono_sp dlay (by omega)).trans
          (hmem_14_21.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange; omega⟩))
      have hregs21 : FPRegs dlay.toFPLayout s21 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr21 r).trans ((hr20 r).trans ((hr19 r hne).trans ((hr18 r hne).trans (hr17 r))))) hregs16
      have hst21 : SDStatic dlay s21 := sdStatic_of_loopMod hst14 (hmem_14_21.mono fun _ h => by
        rw [h]; exact slideRunMod_to_sdLoopMod dlay (Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)))
      have hstk21 : HasSDStack dlay (sp + 1) frs' s21 := by
        have hkeep : ∀ a, a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s21 a = rdW s14 a := fun a hne ha => hmem_14_21 a ha hne
        exact ⟨hstk14.hsp_le,
          (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk14.hsp_w,
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hbase sl hsl),
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hstop sl hsl),
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hcut sl hsl)⟩
      have hhdr21 : FrameHdr dlay sp ret mode base stop b1 cut rep s21 := by
        have hkeep : ∀ off < 56, rdW s21 (dlay.frameAddr sp + off) = rdW s14 (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_14_21 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
        exact ⟨(hkeep 0 (by decide)).trans hhdr14.hret, (hkeep 8 (by decide)).trans hhdr14.hmode,
               (hkeep 16 (by decide)).trans hhdr14.hbase, (hkeep 24 (by decide)).trans hhdr14.hstop,
               (hkeep 32 (by decide)).trans hhdr14.hb1, (hkeep 40 (by decide)).trans hhdr14.hcut,
               (hkeep 48 (by decide)).trans hhdr14.hrep⟩
      have hdir21 : rdW s21 (dlay.frameDirty sp) = BitVec.ofNat 64 0 :=
        (hmem_14_21 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          (by unfold FPSlideDualLayout.frameDirty; omega)).trans hdz
      obtain ⟨⟨_, hspB⟩, ⟨_, hspC⟩, ⟨_, hspS⟩⟩ := hdir_br.1 hdz
      have hcl0_next : mode = 0 → PrimalCleanFP 9529 10000 R1 base cut ∧
          (∀ r, b1 < r → r < stop - base → DualCleanFP 9529 10000 R1 cut (base + r + 1)) ∧
          (∀ r, rem' + 1 < r → r ≤ b1 → DualCleanFP 9529 10000 R1 (base + 1) (base + r + 1)) := fun hm0 => by
        subst hm0; obtain ⟨hp0, hp1, hp2⟩ := hcl0 rfl
        have hcut0 : cut = base + b1 := by simp [hcut]
        have hp0_dom := fp_primal_domino_step hinv.hdet hinv1.hdet (by omega) (by omega) hspB hspC hp0
          (hsod1 (base + 1) (by omega) (Or.inl (by simp only [ca, ↓reduceIte]; omega)))
        have hp1_dom := fp_dual_domino_down hinv.hdet hinv1.hdet (lo := cut) (rLo := cut + 1) (rHi := stop)
          (by omega) (by omega) (by omega) hspC hspS
          (fun m hm1 hm2 => by
            have := hp1 (m - base) (by omega) (by omega)
            simpa only [show base + (m - base) + 1 = m + 1 by omega] using this)
          (fun m hm1 hm2 => hsod1 m (by omega) (Or.inr (by simp only [cstop, ↓reduceIte]; dsimp [i]; omega)))
        have hspC1 : PrefixSpanEqB R R1 (cut + 1) (by omega) := hp1_dom.1 (cut + 1) le_rfl (by omega)
        refine ⟨hp0_dom.2, fun r hr1 hr2 => hp1_dom.2 (base + r) (by omega) (by omega), fun r hr1 hr2 => ?_⟩
        by_cases hri : r = i
        · subst hri; simpa only [cmode, ca, cstop, ↓reduceIte] using (hcl14 hdz).2 rfl
        · have hp2_dom := fp_dual_domino_down hinv.hdet hinv1.hdet (lo := base + 1) (rLo := base + i + 1) (rHi := cut + 1)
            (by omega) (by dsimp [i] at hr1 hri ⊢; omega) (by omega) hp0_dom.1.2 hspC1
            (fun m hm1 hm2 => by
              have := hp2 (m - base) (by dsimp [i] at hm1 ⊢; omega) (by omega)
              simpa only [show base + (m - base) + 1 = m + 1 by omega] using this)
            (fun m hm1 hm2 => hsod1 m (by omega) (Or.inr (by simp only [cstop, ↓reduceIte]; omega)))
          exact hp2_dom.2 (base + r) (by dsimp [i] at hr1 hri ⊢; omega) (by omega)
      have hcl1_next : mode = 1 → DualCleanFP 9529 10000 R1 cut stop ∧
          (∀ r, b1 < r → r < stop - base → PrimalCleanFP 9529 10000 R1 (stop - 1 - r) cut) ∧
          (∀ r, rem' + 1 < r → r ≤ b1 → PrimalCleanFP 9529 10000 R1 (stop - 1 - r) (stop - 1)) := fun hm1 => by
        subst hm1; obtain ⟨hd0, hp1, hp2⟩ := hcl1 rfl
        have hcut1 : cut = stop - b1 := by simp [hcut]
        have hd0_dom := fp_dual_domino_step hinv.hdet hinv1.hdet (by omega) (by omega) hspC hspS hd0
          (hsod1 (stop - 1) (by omega) (Or.inr (by simp only [cstop, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega)))
        have hp1_dom := fp_primal_domino_up hinv.hdet hinv1.hdet (rLo := base) (rHi := cut - 1) (hi := cut)
          (by omega) (by omega) (by omega) hspB hspC
          (fun m hm1 hm2 => by
            have := hp1 (stop - 1 - m) (by omega) (by omega)
            simpa only [show stop - 1 - (stop - 1 - m) = m by omega] using this)
          (fun m hm1 hm2 => hsod1 (m + 1) (by omega) (Or.inl (by simp only [ca, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; dsimp [i]; omega)))
        have hspCm1 : PrefixSpanEqB R R1 (cut - 1) (by omega) := hp1_dom.1 (cut - 1) (by omega) le_rfl
        refine ⟨hd0_dom.2, fun r hr1 hr2 => hp1_dom.2 (stop - 1 - r) (by omega) (by omega), fun r hr1 hr2 => ?_⟩
        by_cases hri : r = i
        · subst hri; simpa only [cmode, ca, cstop, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using (hcl14 hdz).1 rfl
        · have hp2_dom := fp_primal_domino_up hinv.hdet hinv1.hdet (rLo := cut - 1) (rHi := stop - 1 - i) (hi := stop - 1)
            (by dsimp [i] at hr1 hri ⊢; omega) (by omega) (by omega) hspCm1 hd0_dom.1.2
            (fun m hm1 hm2 => by
              have := hp2 (stop - 1 - m) (by dsimp [i] at hm2 ⊢; omega) (by omega)
              simpa only [show stop - 1 - (stop - 1 - m) = m by omega] using this)
            (fun m hm1 hm2 => hsod1 (m + 1) (by omega) (Or.inl (by simp only [ca, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega)))
          exact hp2_dom.2 (stop - 1 - r) (by omega) (by dsimp [i] at hr1 hri ⊢; omega)
      have h56_21 : rdW s21 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (rem' + 1) := by
        have hsub : i - 1 = rem' + 1 := rfl
        rw [rdW_of_mem_eq hm21, hsd20_eq, hx28_19, hsub]
      obtain ⟨sf, Rf, MUf, Df, rf, hregsf, hstf, hstkf, hhdrf, hmemf, hlatf, hinvf, hsnapf,
          hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, houtf, hBf, hDf, hMUf⟩ :=
        ih R1 MU1 D1 s21 (by omega) hsnap1 hlat1 hinv1 hgs1 hrows1 hpc21 hregs21 hst21 hstk21 hhdr21 h56_21 hdir21 hcl0_next hcl1_next
          (fun r c hr hc => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
            have h := not_trimMod_bAddr dlay (sp := sp) hr hc hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hB14 r c hr hc))
          (fun j hj => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega) (by
            have h := not_trimMod_dAddr dlay (sp := sp) (j := j) (by omega) hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hD14 j hj))
          (fun r j hr hrj => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.muAddr_ok (by omega : r < k) hrj).lt_pow64; omega) (by
            have h := not_trimMod_muAddr dlay (sp := sp) (i := r) (by omega) hrj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hMU14 r j hr hrj))
      have hdt_s_21 : DirtyTrack dlay 954 1000 sp frs R R1 s s21 :=
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_14_p (fun sl _ => by
          have hne : dlay.frameDirty sl.val ≠ dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
          have heq := hmem_14_21 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega) hne
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩)
      have hiter := (((((hrun_step.thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
        (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).mono
        (by omega : _ ≤ 75 + cyP2At (rem' + 2)) (by omega : _ ≤ 75 + cyP2At (rem' + 2))
      have hcy_all : (75 + cyP2At (rem' + 2)) + (32 + cyLoopSum rem' cyP2At + if sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p3) then 0 else deltaB) ≤
          32 + cyLoopSum (rem' + 1) cyP2At + if sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p3) then 0 else deltaB := by
        have hstep : cyLoopSum (rem' + 1) cyP2At = (75 + cyP2At (rem' + 2)) + cyLoopSum rem' cyP2At := cyLoopSum_succ rem' cyP2At
        rw [hstep]; omega
      refine ⟨sf, Rf, MUf, Df, (hiter.thenDo rf).mono hcy_all hcy_all, hregsf, hstf, hstkf, hhdrf, hmem_s_21.trans hmemf,
        hlatf, hinvf, hsnapf, hplo1.trans hplof, hphi1.trans hphif,
        fun r hr => (hltf r hr).trans (hlt1 r hr), fun r hr hrk => (hgef r hr hrk).trans (hge1 r hr hrk),
        hgsf, hrowsf,
        dirtyTrack_compose_frame hdisj_p hdt_s_21 hdtf (fun m hm hc => hbDf m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))),
        fun m hm ho => spanOrDropB_compose_le hm (hsod1 m hm (by rcases ho with h|h; left; dsimp [ca]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega; right; dsimp [cstop]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)) (hsodf m hm ho) (hbDf m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
        fun m hm hc => (hbDf m hm hc).trans (hbD1_all m hm hc), ?_, hBf, hDf, hMUf⟩
      rcases houtf with ⟨hpc_r, hdrop_f⟩ | hdone
      · left; refine ⟨hpc_r, ?_⟩
        have hb1 := hbD1_all base (by omega) (Or.inl le_rfl)
        have hc1 := hbD1_all cut hcut_le (Or.inr (Or.inr (Or.inl rfl)))
        have hs1 := hbD1_all stop (by omega) (Or.inr (Or.inl le_rfl))
        have hprod1 : bD (gramMat R1) base * bD (gramMat R1) cut * bD (gramMat R1) stop ≤
            bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop :=
          mul_le_mul (mul_le_mul hb1 hc1 (bD_gram_pos R1 hinv1.hdet hcut_le).le (bD_gram_pos R hinv.hdet (by omega)).le)
            hs1 (bD_gram_pos R1 hinv1.hdet (by omega)).le (mul_pos (bD_gram_pos R hinv.hdet (by omega)) (bD_gram_pos R hinv.hdet hcut_le)).le
        linarith
      · exact Or.inr hdone
    · simp only [hdz, ↓reduceIte] at hrun_step
      obtain ⟨s17, r17, hpc17, hm17, hr17⟩ := step_bne_ex (regions := regions) (idx := 3191) (target := lbl_sd_frame_start) (by omega) hpc16 dec_3191
        (Or.inl ⟨by rw [hx7_16, rdW_of_mem_eq hm15, getReg_x0]; exact hdz,
          pc_branch_bwd (idx := 3191) (off := 7928) (target := 3125) (by decide) (by decide) (by omega) (by omega)⟩)
      have hm17_14 : s17.mem = s14.mem := hm17.trans hm16_14
      have hregs17 : FPRegs dlay.toFPLayout s17 := FPRegs.of_sregs (fun r _ => hr17 r) hregs16
      have hne_p3 : s17.pc ≠ BitVec.ofNat 64 (4096 + 4 * lbl_sd_p3) := by rw [hpc17]; decide
      have hcy_d : (69 + (cyP2At (rem' + 2) + deltaB)) + 1 ≤
          32 + cyLoopSum (rem' + 1) cyP2At + if s17.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p3) then 0 else deltaB := by
        rw [ite_eq_right hne_p3]; have := cyLoopSum_single_le rem' cyP2At; omega
      exact ⟨s17, R1, MU1, D1, (hrun_step.thenDo (GuardedRunsLe.of_exact r17)).mono hcy_d hcy_d,
        hregs17, sdStatic_of_mem_eq hst14 hm17_14, hasSDStack_of_mem_eq hstk14 hm17_14,
        hhdr14.of_mem_eq hm17_14, (hmem_s_14.mono fun _ => slideRunMod_mono_sp dlay (by omega)).trans (MemExcept.of_mem_eq hm17_14 _),
        hlat1, hinv1, hsnap1, hplo1, hphi1, hlt1, hge1, hgs1, hrows1,
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_14_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm17_14 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm17_14 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
        fun m hm ho => hsod1 m hm (by rcases ho with h|h; left; dsimp [ca]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega; right; dsimp [cstop]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega),
        hbD1_all, Or.inl ⟨hpc17, hdir_br.2 hdz⟩,
        fun r c hr hc => by rw [getS_of_mem_eq hm17_14]; exact hB14 r c hr hc,
        fun j hj => by rw [getS_of_mem_eq hm17_14]; exact hD14 j hj,
        fun r j hr hrj => by rw [getS_of_mem_eq hm17_14]; exact hMU14 r j hr hrj⟩

/-- Verified single inner pass (`lbl_sd_frame_start = 3125 → 3219` or restart `3125`), unified across
Clean, Dirty, and Top-Level (`L5 P0` cross-pass amortization via `P0Post`)! -/
private theorem run_sd_one_pass {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R_snap : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    {sp lo hi ret mode base stop b1 maxS rep cyP0Base nodeCapP3 deltaB : Nat} {Cg Sg : ℚ}
    {cyP1At cyP2At : Nat → Nat} {frs frs' : Fin 5 → SDBoundaries}
    {P0Pre : (Fin k → Fin k → Int) → Prop}
    {P0Post : (Fin k → Fin k → Int) → Nat → Prop}
    (hsp : sp < 5) (hmode : mode = 0 ∨ mode = 1) (hb1_2 : 2 ≤ b1)
    (hlo_def : lo = (frs' 0).base) (hhi_def : hi = (frs' 0).stop)
    (hlo_base : lo ≤ base) (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ maxS) (hmaxS_le : maxS ≤ 2 * b1)
    (hmaxS_144 : maxS ≤ FP_MAX_Q) (hstop_hi : stop ≤ hi) (hhi_k : hi ≤ k)
    (hCg_ge : 1 ≤ Cg) (hCg_le : Cg ≤ p.C_gap) (hSg1 : 1 ≤ Sg) (hSg_le : Sg ≤ p.S_gap) (hCS : Cg ≤ Sg ^ 2)
    (hp3_prof : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ min (2 * b1 - 1) (stop - base) - (b1 - 1) →
      (∀ j < q, 0 < gsRatio j) → gsRatio 0 = 1 → (∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j) →
      (∀ j, 2 ≤ j → j < q →
        (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
          ((j * (lnGbCENat144 j + 809523) : Nat) : ℝ) / 16777216) →
      (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < q, gsLoBound q ≤ gsRatio j))
    {hb_lt : base < 2 ^ 63 ∧ (if mode = 0 then base + b1 else stop - b1) < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 5, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, if mode = 0 then base + b1 else stop - b1, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hP0Post_mono : ∀ {R1 R2 : Fin k → Fin k → Int} {ex : Nat},
      bD (gramMat R2) (if mode = 0 then base + 1 else stop - 1) ≤ bD (gramMat R1) (if mode = 0 then base + 1 else stop - 1) →
      P0Post R1 ex → P0Post R2 ex)
    (hchildP0 : ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) {s : State},
      let cut := if mode = 0 then base + b1 else stop - b1
      let p0a := if mode = 0 then base else cut
      let p0stop := if mode = 0 then cut else stop
      P0Pre R →
      F0Snap R_snap R (sp + 1) lo hi Cg p.alpha →
      SameRowLat R B0 → FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      rdW s (dlay.frameDirty sp) = BitVec.ofNat 64 0 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run) →
      s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 3135) →
      s.getReg .x10 = BitVec.ofNat 64 mode →
      s.getReg .x11 = BitVec.ofNat 64 p0a →
      s.getReg .x12 = BitVec.ofNat 64 p0stop →
      s.getReg .x13 = BitVec.ofNat 64 1 →
      FPRegs dlay.toFPLayout s → SDStatic dlay s → HasSDStack dlay (sp + 1) frs' s →
      (sp = 0 → rdW s (dlay.frameAddr 0 + 32) = BitVec.ofNat 64 b1) →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < hi → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (p0Extra : Nat),
        let cy := cyP0Base + p0Extra + if rdW sf (dlay.frameDirty sp) = BitVec.ofNat 64 0 then 0 else deltaB
        GuardedRunsLe regions s sf cy cy ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 3135) ∧
        FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay (sp + 1) frs' sf ∧
        MemExcept s sf (SlideRunMod dlay (sp + 1)) ∧
        SameRowLat Rf B0 ∧ FPCholeskyInvGap Rf MUf Df lo Cg hi FP_P p.alpha ∧
        F0Snap R_snap Rf (sp + 1) lo hi Cg p.alpha ∧
        PrefixSpanEqB R Rf lo (by omega) ∧ PrefixSpanEqB R Rf hi hhi_k ∧
        (∀ r (hr : r < lo), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
        (∀ r (_hr : hi ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
        (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
        (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
        DirtyTrack dlay 954 1000 (sp + 1) frs' R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ p0a ∨ p0stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ p0a ∨ p0stop ≤ m ∨ m = if mode = 0 then p0a + 1 else p0stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        (rdW sf (dlay.frameDirty sp) = BitVec.ofNat 64 0 →
          (mode = 0 → PrimalCleanFP 9529 10000 Rf p0a p0stop) ∧
          (mode = 1 → DualCleanFP 9529 10000 Rf p0a p0stop)) ∧
        P0Post Rf p0Extra ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < hi, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < hi → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j))
    (hchildP1 : ChildRunnerWin dlay p B0 R_snap sp lo hi b1 Cg Sg frs'
      (fun cmode ca cstop =>
        (mode = 0 → cmode = 1 ∧ ca = (if mode = 0 then base + b1 else stop - b1) ∧
          (if mode = 0 then base + b1 else stop - b1) + 2 ≤ cstop ∧ cstop ≤ stop) ∧
        (mode = 1 → cmode = 0 ∧ base ≤ ca ∧ ca + 2 ≤ (if mode = 0 then base + b1 else stop - b1) ∧
          cstop = (if mode = 0 then base + b1 else stop - b1)))
      cyP1At deltaB)
    (hchildP2 : ChildRunnerWin dlay p B0 R_snap sp lo hi b1 Cg Sg frs'
      (fun cmode ca cstop =>
        (mode = 0 → cmode = 1 ∧ ca = base + 1 ∧ base + 3 ≤ cstop ∧
          cstop ≤ (if mode = 0 then base + b1 else stop - b1) + 1) ∧
        (mode = 1 → cmode = 0 ∧ (if mode = 0 then base + b1 else stop - b1) - 1 ≤ ca ∧
          ca + 2 ≤ stop - 1 ∧ cstop = stop - 1))
      cyP2At deltaB)
    (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State)
    (hP0Pre : P0Pre R)
    (hsnap : F0Snap R_snap R (sp + 1) lo hi Cg p.alpha)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha)
    (hgsR : ∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0)
    (hrowsR : ∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start))
    (hregs : FPRegs dlay.toFPLayout s)
    (hst : SDStatic dlay s)
    (hstk : HasSDStack dlay (sp + 1) frs' s)
    (hhdr : FrameHdr dlay sp ret mode base stop b1 (if mode = 0 then base + b1 else stop - b1) rep s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < hi → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    let cut := if mode = 0 then base + b1 else stop - b1
    let cyPass := 220 + (75 + cyP0Base) + cyLoopSum (maxS - 1 - b1) cyP1At +
        cyLoopSum (b1 - 1) cyP2At + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3 + deltaB
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (p0Extra : Nat),
      GuardedRunsLe regions s sf (cyPass + p0Extra) (cyPass + p0Extra) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay (sp + 1) frs' sf ∧
      FrameHdr dlay sp ret mode base stop b1 cut rep sf ∧
      MemExcept s sf (SlideRunMod dlay sp) ∧
      SameRowLat Rf B0 ∧ FPCholeskyInvGap Rf MUf Df lo Cg hi FP_P p.alpha ∧
      F0Snap R_snap Rf (sp + 1) lo hi Cg p.alpha ∧
      PrefixSpanEqB R Rf lo (by omega) ∧ PrefixSpanEqB R Rf hi hhi_k ∧
      (∀ r (hr : r < lo), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
      (∀ r (_hr : hi ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
      (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
      (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
      DirtyTrack dlay 954 1000 sp frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      P0Post Rf p0Extra ∧
      ((sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) ∧
          (1000 : Int) * (bD (gramMat Rf) base * bD (gramMat Rf) cut * bD (gramMat Rf) stop) <
            (954 : Int) * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop)) ∨
       (sf.pc = BitVec.ofNat 64 (4096 + 4 * 3219) ∧
          sf.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) ∧
          (mode = 0 → PrimalCleanFP 9529 10000 Rf base cut ∧
            PrimalCleanFP 9529 10000 Rf (cut - 1) (base + min (2 * b1 - 1) (stop - base)) ∧
            ∀ r, 2 ≤ r → r < stop - base → DualCleanFP 9529 10000 Rf (base + if r ≤ b1 then 1 else b1) (base + r + 1)) ∧
          (mode = 1 → DualCleanFP 9529 10000 Rf cut stop ∧
            DualCleanFP 9529 10000 Rf (stop - min (2 * b1 - 1) (stop - base)) (cut + 1) ∧
            ∀ u, 2 ≤ u → u < stop - base → PrimalCleanFP 9529 10000 Rf (stop - 1 - u) (stop - if u ≤ b1 then 1 else b1)))) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < hi, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < hi → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro cut cyPass
  have hdb_lt := dlay.db_lt_pow64
  have hf_8r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 1 < 82 by omega)
  have hf_16r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 2 < 82 by omega)
  have hf_24r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 3 < 82 by omega)
  have hf_32r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 4 < 82 by omega)
  have hf_40r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 5 < 82 by omega)
  have hf_56w := dlay.dbHdr82_ok.word (show 32 + 10 * sp + 7 < 82 by omega)
  have hf_64w := dlay.dbHdr82_ok.word (show 32 + 10 * sp + 8 < 82 by omega)
  have hf_64r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 8 < 82 by omega)
  have ha8 : dlay.db + 8 * (32 + 10 * sp + 1) = dlay.frameAddr sp + 8 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha32 : dlay.db + 8 * (32 + 10 * sp + 4) = dlay.frameAddr sp + 32 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha40 : dlay.db + 8 * (32 + 10 * sp + 5) = dlay.frameAddr sp + 40 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha64 : dlay.db + 8 * (32 + 10 * sp + 8) = dlay.frameDirty sp := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
  rw [ha8] at hf_8r; rw [ha16] at hf_16r; rw [ha24] at hf_24r; rw [ha32] at hf_32r; rw [ha40] at hf_40r; rw [ha56] at hf_56w; rw [ha64] at hf_64w hf_64r
  -- 3125..3134: Clear dirty (`fp[64] := 0`), setup P0 `(mode, p0a, p0stop, 1)`, call `lbl_fp_slide_run`!
  obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3125) (sp := sp + 1)
    (by omega) (by omega) (by omega) hpc dec_3125
    (pc_jal_bwd (idx := 3125) (off := 2092332) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
  have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
  obtain ⟨s2, r2, hpc2, hsd2_eq, hsd2_ne, hr2⟩ := step_sd_ex (idx := 3126) (addr := dlay.frameDirty sp) (by omega) hpc1 dec_3126
    (by rw [hx6_1v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl) hf_64w.1 hf_64w.2.1 hf_64w.2.2
  have hmem_s_2 : MemExcept s s2 (fun a => a = dlay.frameDirty sp) := fun a ha hne => by rw [hsd2_ne a ha hne, rdW_of_mem_eq hm1]
  have hdir2 : rdW s2 (dlay.frameDirty sp) = BitVec.ofNat 64 0 := by rw [hsd2_eq, getReg_x0]
  have hx6_2 : s2.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr2 .x6).trans hx6_1v
  have hregs2 : FPRegs dlay.toFPLayout s2 := FPRegs.of_sregs (fun r _ => hr2 r) hregs1
  have hkeep_2 : ∀ off < 64, rdW s2 (dlay.frameAddr sp + off) = rdW s (dlay.frameAddr sp + off) := fun off hoff =>
    hmem_s_2 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameDirty; omega)
  have hhdr2 : FrameHdr dlay sp ret mode base stop b1 cut rep s2 :=
    ⟨(hkeep_2 0 (by decide)).trans hhdr.hret, (hkeep_2 8 (by decide)).trans hhdr.hmode,
     (hkeep_2 16 (by decide)).trans hhdr.hbase, (hkeep_2 24 (by decide)).trans hhdr.hstop,
     (hkeep_2 32 (by decide)).trans hhdr.hb1, (hkeep_2 40 (by decide)).trans hhdr.hcut,
     (hkeep_2 48 (by decide)).trans hhdr.hrep⟩
  have hst2 : SDStatic dlay s2 := sdStatic_of_loopMod hst (hmem_s_2.mono fun _ h => by
    rw [h]; exact dirtyMod_to_sdLoopMod dlay (by unfold DirtyMod; rcases (show sp = 0 ∨ sp = 1 ∨ sp = 2 ∨ sp = 3 ∨ sp = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> simp))
  have hstk2 : HasSDStack dlay (sp + 1) frs' s2 := by
    have hk : ∀ a, a ≠ dlay.frameDirty sp → a < 2 ^ 64 → rdW s2 a = rdW s a := fun a hne ha => hmem_s_2 a ha hne
    exact ⟨hstk.hsp_le, (hk _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk.hsp_w,
      fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hbase sl hsl),
      fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hstop sl hsl),
      fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk.hcut sl hsl)⟩
  obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_ld_ex (idx := 3127) (addr := dlay.frameAddr sp + 8) (by omega) hpc2 dec_3127
    (by rw [hx6_2, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_ld_ex (idx := 3128) (addr := dlay.frameAddr sp + 16) (by omega) hpc3 dec_3128
    (by rw [hr3 .x6 (by decide), hx6_2, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx12_5, hr5⟩ := step_ld_ex (idx := 3129) (addr := dlay.frameAddr sp + 40) (by omega) hpc4 dec_3129
    (by rw [hr4 .x6 (by decide), hr3 .x6 (by decide), hx6_2, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
  have hm5_2 : s5.mem = s2.mem := hm5.trans (hm4.trans hm3)
  have hx10_5 : s5.getReg .x10 = BitVec.ofNat 64 mode := by rw [hr5 .x10 (by decide), hr4 .x10 (by decide), hx10_3, hhdr2.hmode]
  have hx11_5 : s5.getReg .x11 = BitVec.ofNat 64 base := by rw [hr5 .x11 (by decide), hx11_4, rdW_of_mem_eq hm3, hhdr2.hbase]
  have hx12_5v : s5.getReg .x12 = BitVec.ofNat 64 cut := by rw [hx12_5, rdW_of_mem_eq (hm4.trans hm3), hhdr2.hcut]
  have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans hx6_2))
  have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr5 r hne.2.2).trans ((hr4 r hne.2.1).trans (hr3 r hne.1))) hregs2
  let p0a : Nat := if mode = 0 then base else cut
  let p0stop : Nat := if mode = 0 then cut else stop
  have hp0_setup : ∃ s8 : State, GuardedRunsLe regions s5 s8 4 4 ∧
      s8.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p0_call) ∧ s8.mem = s5.mem ∧
      FPRegs dlay.toFPLayout s8 ∧
      s8.getReg .x10 = BitVec.ofNat 64 mode ∧ s8.getReg .x11 = BitVec.ofNat 64 p0a ∧ s8.getReg .x12 = BitVec.ofNat 64 p0stop := by
    rcases hmode with rfl | rfl
    · obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_beq_ex (regions := regions) (idx := 3130) (target := lbl_sd_p0_call) (by omega) hpc5 dec_3130
        (Or.inl ⟨by rw [hx10_5, getReg_x0], pc_branch_fwd (idx := 3130) (off := 12) (target := 3133) (by decide) (by omega)⟩)
      exact ⟨t6, (GuardedRunsLe.of_exact rt6).mono (by omega) (by omega), hpct6, hmt6,
        FPRegs.of_sregs (fun r _ => hrt6 r) hregs5, (hrt6 .x10).trans hx10_5, (hrt6 .x11).trans hx11_5, (hrt6 .x12).trans hx12_5v⟩
    · obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_beq_ex (regions := regions) (idx := 3130) (target := 3131) (by omega) hpc5 dec_3130
        (Or.inr ⟨by rw [hx10_5, getReg_x0]; decide, rfl⟩)
      obtain ⟨t7, rt7, hpct7, hmt7, hx11_7, hrt7⟩ := step_mv_bv_ex (idx := 3131) (by omega) hpct6 dec_3131 ((hrt6 .x12).trans hx12_5v) (by decide)
      obtain ⟨t8, rt8, hpct8, hmt8, hx12_8, hrt8⟩ := step_ld_ex (idx := 3132) (addr := dlay.frameAddr sp + 24) (by omega) hpct7 dec_3132
        (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
      have hregs8 : FPRegs dlay.toFPLayout t8 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrt8 r hne.2).trans ((hrt7 r hne.1).trans (hrt6 r))) hregs5
      exact ⟨t8, (((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).mono (by omega) (by omega),
        hpct8, hmt8.trans (hmt7.trans hmt6), hregs8,
        (hrt8 .x10 (by decide)).trans ((hrt7 .x10 (by decide)).trans ((hrt6 .x10).trans hx10_5)),
        (hrt8 .x11 (by decide)).trans hx11_7, by dsimp [p0stop]; rw [hx12_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_2)), hhdr2.hstop]⟩
  obtain ⟨s8, r_p0s, hpc8, hm8_5, hregs8, hx10_8, hx11_8, hx12_8⟩ := hp0_setup
  obtain ⟨s9, r9, hpc9, hm9, hx13_9, hr9⟩ := step_li_nat_ex (regions := regions) (idx := 3133) (rd := .x13) (rd_nat := 1) (by omega) hpc8 dec_3133 (by decide) (by decide) (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx1_10, hr10⟩ := step_jal_ex (regions := regions) (idx := 3134) (target := lbl_fp_slide_run) (by omega) hpc9 dec_3134
    (pc_jal_bwd (idx := 3134) (off := 2097016) (target := 3100) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hm10_2 : s10.mem = s2.mem := hm10.trans (hm9.trans (hm8_5.trans hm5_2))
  have hregs10 : FPRegs dlay.toFPLayout s10 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr10 r hne.1).trans (hr9 r hne.2)) hregs8
  obtain ⟨s11, R1, MU1, D1, p0Extra, r11, hpc11, hregs11, hst11, hstk11, hmem11, hlat1, hinv1, hsnap1,
      hplo1, hphi1, hlt1, hge1, hgs1, hrows1, hdt1, hsod1, hbD1, hcl11, hp0post1, hB11, hD11, hMU11⟩ :=
    hchildP0 R MU D hP0Pre hsnap hlat hinv hgsR hrowsR ((rdW_of_mem_eq hm10_2 _).trans hdir2) hpc10 hx1_10
      ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8))
      ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans hx11_8))
      ((hr10 .x12 (by decide)).trans ((hr9 .x12 (by decide)).trans hx12_8))
      ((hr10 .x13 (by decide)).trans hx13_9) hregs10
      (sdStatic_of_mem_eq hst2 hm10_2) (hasSDStack_of_mem_eq hstk2 hm10_2)
      (fun hsp0 => by
        subst hsp0; exact (rdW_of_mem_eq hm10_2 _).trans ((hmem_s_2 _ (by omega) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)).trans
          (by simpa [FPSlideDualLayout.frameAddr] using hhdr.hb1)))
      (fun r c hr hc => by rw [getS_of_mem_eq hm10_2]; exact (getS_congr fun l hl => hmem_s_2 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (not_eq_frameDirty_bAddr dlay hr hc hl)).trans (hB r c hr hc))
      (fun j hj => by rw [getS_of_mem_eq hm10_2]; exact (getS_congr fun l hl => hmem_s_2 _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega) (not_eq_frameDirty_dAddr dlay (by omega) hl)).trans (hD j hj))
      (fun i j hi hij => by rw [getS_of_mem_eq hm10_2]; exact (getS_congr fun l hl => hmem_s_2 _ (by have := (dlay.muAddr_ok (by omega : i < k) hij).lt_pow64; omega) (not_eq_frameDirty_muAddr dlay (by omega) hij hl)).trans (hMU i j hi hij))
  have hmem_s_11 : MemExcept s s11 (SlideRunMod dlay sp) :=
    (hmem_s_2.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange FPSlideDualLayout.frameDirty; omega⟩)).trans
      (((MemExcept.of_mem_eq hm10_2 _).trans hmem11).mono fun _ => slideRunMod_mono_sp dlay (by omega))
  have hhdr11 : FrameHdr dlay sp ret mode base stop b1 cut rep s11 :=
    FrameHdr.of_memExcept_slide (by omega) hsp hhdr2 ((MemExcept.of_mem_eq hm10_2 _).trans hmem11)
  have hdt_2_11 : DirtyTrack dlay 954 1000 (sp + 1) frs' R R1 s2 s11 :=
    dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm10_2 _) hdt1
  have hdt_s_11_p : DirtyTrack dlay 954 1000 sp frs R R1 s s11 := fun sl hsl => by
    have hne : dlay.frameDirty sl.val ≠ dlay.frameDirty sp := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
    have heq : rdW s2 (dlay.frameDirty sl.val) = rdW s (dlay.frameDirty sl.val) :=
      hmem_s_2 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega) hne
    have h := hdt_2_11 sl (by omega); rw [hfrs_lt sl hsl] at h
    exact ⟨fun h1 => h.1 (heq.trans h1), fun h0 => h.2 (heq.trans h0)⟩
  have hcut_le : cut ≤ k := by rcases hmode with rfl|rfl <;> simp only [cut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega
  have hbD1_all : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
      bD (gramMat R1) m ≤ bD (gramMat R) m := fun m hm hc =>
    hbD1 m hm (by rcases hmode with rfl|rfl <;> rcases hc with h|h|h|h <;> simp only [cut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
  have hdir_p0 := dirty_branch_of_track hinv.hdet hinv1.hdet hsp (by omega) hcut_le (by omega) hfrs_sp hdir2 hdt_2_11
    (hbD1_all base (by omega) (Or.inl le_rfl)) (hbD1_all cut hcut_le (Or.inr (Or.inr (Or.inl rfl)))) (hbD1_all stop (by omega) (Or.inr (Or.inl le_rfl)))
  obtain ⟨s12, r12, hpc12, hm12, hregs12, _, hx6_12, _⟩ := call_load_fp dlay (idx := 3135) (sp := sp + 1)
    (by omega) (by omega) (by omega) hpc11 dec_3135
    (pc_jal_bwd (idx := 3135) (off := 2092292) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs11 hstk11.hsp_w
  have hx6_12v : s12.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_12
  obtain ⟨s13, r13, hpc13, hm13, hx7_13, hr13⟩ := step_ld_ex (idx := 3136) (addr := dlay.frameDirty sp) (by omega) hpc12 dec_3136
    (by rw [hx6_12v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl) hf_64r.1 hf_64r.2.1 hf_64r.2.2 (by decide)
  have hm13_11 : s13.mem = s11.mem := hm13.trans hm12
  have hregs13 : FPRegs dlay.toFPLayout s13 := FPRegs.of_sregs (fun r hr =>
    hr13 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs12
  have hrun_p0 : GuardedRunsLe regions s s13
      (75 + cyP0Base + p0Extra + if rdW s11 (dlay.frameDirty sp) = BitVec.ofNat 64 0 then 0 else deltaB)
      (75 + cyP0Base + p0Extra + if rdW s11 (dlay.frameDirty sp) = BitVec.ofNat 64 0 then 0 else deltaB) := by
    have ha := ((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r_p0s).thenDo
      (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)
    exact (((ha.thenDo r11).thenDo r12).thenDo (GuardedRunsLe.of_exact r13)).mono (by omega) (by omega)
  by_cases hdz0 : rdW s11 (dlay.frameDirty sp) = BitVec.ofNat 64 0
  · simp only [hdz0, ↓reduceIte, add_zero] at hrun_p0
    obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_bne_ex (regions := regions) (idx := 3137) (target := 3138) (by omega) hpc13 dec_3137
      (Or.inr ⟨by rw [hx7_13, rdW_of_mem_eq hm12, hdz0, getReg_x0], rfl⟩)
    have hx6_14 : s14.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr14 .x6).trans ((hr13 .x6 (by decide)).trans hx6_12v)
    obtain ⟨s15, r15, hpc15, hm15, hx28_15, hr15⟩ := step_ld_ex (idx := 3138) (addr := dlay.frameAddr sp + 24) (by omega) hpc14 dec_3138
      (by rw [hx6_14, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx29_16, hr16⟩ := step_ld_ex (idx := 3139) (addr := dlay.frameAddr sp + 16) (by omega) hpc15 dec_3139
      (by rw [hr15 .x6 (by decide), hx6_14, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx28_17, hr17⟩ := step_sub_nat_ex (regions := regions) (idx := 3140) (by omega) hpc16 dec_3140
      (by rw [hr16 .x28 (by decide), hx28_15, rdW_of_mem_eq (hm14.trans hm13_11), hhdr11.hstop])
      (by rw [hx29_16, rdW_of_mem_eq (hm15.trans (hm14.trans hm13_11)), hhdr11.hbase]) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx28_18, hr18⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3141) (a := stop - base) (off := 1)
      (by omega) hpc17 dec_3141 hx28_17 (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
    obtain ⟨s19, r19, hpc19, hsd19_eq, hsd19_ne, hr19⟩ := step_sd_ex (idx := 3142) (addr := dlay.frameAddr sp + 56) (by omega) hpc18 dec_3142
      (by rw [hr18 .x6 (by decide), hr17 .x6 (by decide), hr16 .x6 (by decide), hr15 .x6 (by decide), hx6_14,
              show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
    have hm18_11 : s18.mem = s11.mem := hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13_11))))
    have hmem_11_19 : MemExcept s11 s19 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by rw [hsd19_ne a ha hne, rdW_of_mem_eq hm18_11]
    have hregs19 : FPRegs dlay.toFPLayout s19 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr19 r).trans ((hr18 r hne.1).trans ((hr17 r hne.1).trans ((hr16 r hne.2).trans ((hr15 r hne.1).trans (hr14 r)))))) hregs13
    have hst19 : SDStatic dlay s19 := sdStatic_of_loopMod hst11 (hmem_11_19.mono fun _ h => by
      rw [h]; exact slideRunMod_to_sdLoopMod dlay (Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)))
    have hstk19 : HasSDStack dlay (sp + 1) frs' s19 := by
      have hk : ∀ a, a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s19 a = rdW s11 a := fun a hne ha => hmem_11_19 a ha hne
      exact ⟨hstk11.hsp_le, (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk11.hsp_w,
        fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk11.hbase sl hsl),
        fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk11.hstop sl hsl),
        fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk11.hcut sl hsl)⟩
    have hhdr19 : FrameHdr dlay sp ret mode base stop b1 cut rep s19 := by
      have hk : ∀ off < 56, rdW s19 (dlay.frameAddr sp + off) = rdW s11 (dlay.frameAddr sp + off) := fun off hoff =>
        hmem_11_19 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
      exact ⟨(hk 0 (by decide)).trans hhdr11.hret, (hk 8 (by decide)).trans hhdr11.hmode,
             (hk 16 (by decide)).trans hhdr11.hbase, (hk 24 (by decide)).trans hhdr11.hstop,
             (hk 32 (by decide)).trans hhdr11.hb1, (hk 40 (by decide)).trans hhdr11.hcut, (hk 48 (by decide)).trans hhdr11.hrep⟩
    have hdir19 : rdW s19 (dlay.frameDirty sp) = BitVec.ofNat 64 0 :=
      (hmem_11_19 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameDirty; omega)).trans hdz0
    -- Run Phase 1 (`rem = stop - base - 1 - b1`)!
    obtain ⟨s20, R2, MU2, D2, r20, hregs20, hst20, hstk20, hhdr20, hmem20, hlat2, hinv2, hsnap2,
        hplo2, hphi2, hlt2, hge2, hgs2, hrows2, hdt2, hsod2, hbD2, hout20, hB20, hD20, hMU20⟩ :=
      run_sd_p1_lp dlay p B0 R_snap hsp hmode hb1_2 hlo_base hs_lo (by omega) hstop_hi hhi_k rfl hfrs_lt hfrs_sp hdisj_p hchildP1
        (stop - base - 1 - b1) R1 MU1 D1 s19 (by omega) hsnap1 hlat1 hinv1 hgs1 hrows1 hpc19 hregs19 hst19 hstk19 hhdr19
        (by rw [hsd19_eq, hx28_18, show b1 + (stop - base - 1 - b1) = stop - base - 1 by omega]) hdir19
        (fun hm0 => ⟨by simpa only [p0a, p0stop, hm0, ↓reduceIte] using (hcl11 hdz0).1 hm0, fun _ h1 h2 => by omega⟩)
        (fun hm1 => ⟨by simpa only [p0a, p0stop, hm1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using (hcl11 hdz0).2 hm1, fun _ h1 h2 => by omega⟩)
        (fun r c hr hc => (getS_congr fun l hl => hmem_11_19 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (fun heq => not_trimMod_bAddr dlay (sp := sp) hr hc hl (Or.inr (Or.inr heq)))).trans (hB11 r c hr hc))
        (fun j hj => (getS_congr fun l hl => hmem_11_19 _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega) (fun heq => not_trimMod_dAddr dlay (sp := sp) (by omega) hl (Or.inr (Or.inr heq)))).trans (hD11 j hj))
        (fun i j hi hij => (getS_congr fun l hl => hmem_11_19 _ (by have := (dlay.muAddr_ok (by omega : i < k) hij).lt_pow64; omega) (fun heq => not_trimMod_muAddr dlay (sp := sp) (by omega) hij hl (Or.inr (Or.inr heq)))).trans (hMU11 i j hi hij))
    have hmem_s_20 : MemExcept s s20 (SlideRunMod dlay sp) :=
      (hmem_s_11.trans (hmem_11_19.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange; omega⟩))).trans hmem20
    have hdt_s_19_p : DirtyTrack dlay 954 1000 sp frs R R1 s s19 :=
      DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_11_p (fun sl _ => by
        have heq := hmem_11_19 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
          (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
        exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩)
    have hdt_s_20_p : DirtyTrack dlay 954 1000 sp frs R R2 s s20 :=
      dirtyTrack_compose_frame hdisj_p hdt_s_19_p hdt2 (fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))))
    have hsod_s_20 : ∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R R2 m hm := fun m hm ho =>
      spanOrDropB_compose_le hm (hsod1 m hm (by rcases ho with h|h; left; rcases hmode with rfl|rfl <;> simp <;> omega; right; rcases hmode with rfl|rfl <;> simp <;> omega))
        (hsod2 m hm ho) (hbD2 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
    have hbD_s_20 : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat R2) m ≤ bD (gramMat R) m := fun m hm hc => (hbD2 m hm hc).trans (hbD1_all m hm hc)
    have hp0post2 : P0Post R2 p0Extra := hP0Post_mono (hbD2 _ (by split_ifs <;> omega) (Or.inr (Or.inr (Or.inr rfl)))) hp0post1
    have hrun_s_19 : GuardedRunsLe regions s s19 (82 + cyP0Base + p0Extra) (82 + cyP0Base + p0Extra) :=
      ((((((hrun_p0.thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
        (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
        (GuardedRunsLe.of_exact r19)).mono (by omega) (by omega)
    rcases hout20 with ⟨hpc20_r, hdrop20⟩ | ⟨hpc20_p2, hx6_20, hdir20, hcl0_20, hcl1_20⟩
    · have hprod1 : bD (gramMat R1) base * bD (gramMat R1) cut * bD (gramMat R1) stop ≤
          bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop :=
        mul_le_mul (mul_le_mul (hbD1_all base (by omega) (Or.inl le_rfl)) (hbD1_all cut hcut_le (Or.inr (Or.inr (Or.inl rfl))))
          (bD_gram_pos R1 hinv1.hdet hcut_le).le (bD_gram_pos R hinv.hdet (by omega)).le)
          (hbD1_all stop (by omega) (Or.inr (Or.inl le_rfl))) (bD_gram_pos R1 hinv1.hdet (by omega)).le
          (mul_pos (bD_gram_pos R hinv.hdet (by omega)) (bD_gram_pos R hinv.hdet hcut_le)).le
      have hne_p2 : s20.pc ≠ BitVec.ofNat 64 (4096 + 4 * lbl_sd_p2_init) := by rw [hpc20_r]; decide
      rw [ite_eq_right hne_p2] at r20
      have hmono := cyLoopSum_mono_rem (cyAt := cyP1At) (show stop - base - 1 - b1 ≤ maxS - 1 - b1 by omega)
      exact ⟨s20, R2, MU2, D2, p0Extra, (hrun_s_19.thenDo r20).mono (by dsimp [cyPass]; omega) (by dsimp [cyPass]; omega),
        hregs20, hst20, hstk20, hhdr20, hmem_s_20, hlat2, hinv2, hsnap2, hplo1.trans hplo2, hphi1.trans hphi2,
        fun r hr => (hlt2 r hr).trans (hlt1 r hr), fun r hr hrk => (hge2 r hr hrk).trans (hge1 r hr hrk),
        hgs2, hrows2, hdt_s_20_p, hsod_s_20, hbD_s_20, hp0post2, Or.inl ⟨hpc20_r, by linarith⟩, hB20, hD20, hMU20⟩
    · rw [ite_eq_left hpc20_p2, add_zero] at r20
      have hrun_s_20 : GuardedRunsLe regions s s20
          (114 + cyP0Base + p0Extra + cyLoopSum (stop - base - 1 - b1) cyP1At)
          (114 + cyP0Base + p0Extra + cyLoopSum (stop - base - 1 - b1) cyP1At) :=
        (hrun_s_19.thenDo r20).mono (by omega) (by omega)
      -- 3169..3170: `fp[56] := b1` -> run Phase 2 (`rem = b1 - 1`)!
      obtain ⟨s21, r21, hpc21, hm21, hx28_21, hr21⟩ := step_ld_ex (idx := 3169) (addr := dlay.frameAddr sp + 32) (by omega) hpc20_p2 dec_3169
        (by rw [hx6_20, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hf_32r.1 hf_32r.2.1 hf_32r.2.2 (by decide)
      obtain ⟨s22, r22, hpc22, hsd22_eq, hsd22_ne, hr22⟩ := step_sd_ex (idx := 3170) (addr := dlay.frameAddr sp + 56) (by omega) hpc21 dec_3170
        (by rw [hr21 .x6 (by decide), hx6_20, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
      have hmem_20_22 : MemExcept s20 s22 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by rw [hsd22_ne a ha hne, rdW_of_mem_eq hm21]
      have hregs22 : FPRegs dlay.toFPLayout s22 := FPRegs.of_sregs (fun r hr =>
        (hr22 r).trans (hr21 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs20
      have hst22 : SDStatic dlay s22 := sdStatic_of_loopMod hst20 (hmem_20_22.mono fun _ h => by
        rw [h]; exact slideRunMod_to_sdLoopMod dlay (Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)))
      have hstk22 : HasSDStack dlay (sp + 1) frs' s22 := by
        have hk : ∀ a, a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s22 a = rdW s20 a := fun a hne ha => hmem_20_22 a ha hne
        exact ⟨hstk20.hsp_le, (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk20.hsp_w,
          fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk20.hbase sl hsl),
          fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk20.hstop sl hsl),
          fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk20.hcut sl hsl)⟩
      have hhdr22 : FrameHdr dlay sp ret mode base stop b1 cut rep s22 := by
        have hk : ∀ off < 56, rdW s22 (dlay.frameAddr sp + off) = rdW s20 (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_20_22 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
        exact ⟨(hk 0 (by decide)).trans hhdr20.hret, (hk 8 (by decide)).trans hhdr20.hmode,
               (hk 16 (by decide)).trans hhdr20.hbase, (hk 24 (by decide)).trans hhdr20.hstop,
               (hk 32 (by decide)).trans hhdr20.hb1, (hk 40 (by decide)).trans hhdr20.hcut, (hk 48 (by decide)).trans hhdr20.hrep⟩
      have hdir22 : rdW s22 (dlay.frameDirty sp) = BitVec.ofNat 64 0 :=
        (hmem_20_22 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameDirty; omega)).trans hdir20
      obtain ⟨s23, R3, MU3, D3, r23, hregs23, hst23, hstk23, hhdr23, hmem23, hlat3, hinv3, hsnap3,
          hplo3, hphi3, hlt3, hge3, hgs3, hrows3, hdt3, hsod3, hbD3, hout23, hB23, hD23, hMU23⟩ :=
        run_sd_p2_lp dlay p B0 R_snap hsp hmode hb1_2 hlo_base hs_lo (by omega) hstop_hi hhi_k rfl hfrs_lt hfrs_sp hdisj_p hchildP2
          (b1 - 1) R2 MU2 D2 s22 (by omega) hsnap2 hlat2 hinv2 hgs2 hrows2 hpc22 hregs22 hst22 hstk22 hhdr22
          (by rw [hsd22_eq, hx28_21, hhdr20.hb1, show b1 - 1 + 1 = b1 by omega]) hdir22
          (fun hm0 => ⟨(hcl0_20 hm0).1, (hcl0_20 hm0).2, fun _ h1 h2 => by omega⟩)
          (fun hm1 => ⟨(hcl1_20 hm1).1, (hcl1_20 hm1).2, fun _ h1 h2 => by omega⟩)
          (fun r c hr hc => (getS_congr fun l hl => hmem_20_22 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (fun heq => not_trimMod_bAddr dlay (sp := sp) hr hc hl (Or.inr (Or.inr heq)))).trans (hB20 r c hr hc))
          (fun j hj => (getS_congr fun l hl => hmem_20_22 _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega) (fun heq => not_trimMod_dAddr dlay (sp := sp) (by omega) hl (Or.inr (Or.inr heq)))).trans (hD20 j hj))
          (fun i j hi hij => (getS_congr fun l hl => hmem_20_22 _ (by have := (dlay.muAddr_ok (by omega : i < k) hij).lt_pow64; omega) (fun heq => not_trimMod_muAddr dlay (sp := sp) (by omega) hij hl (Or.inr (Or.inr heq)))).trans (hMU20 i j hi hij))
      have hmem_s_23 : MemExcept s s23 (SlideRunMod dlay sp) :=
        (hmem_s_20.trans (hmem_20_22.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange; omega⟩))).trans hmem23
      have hdt_s_22_p : DirtyTrack dlay 954 1000 sp frs R R2 s s22 :=
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_20_p (fun sl _ => by
          have heq := hmem_20_22 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
            (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R2 r hr⟩⟩⟩)
      have hdt_s_23_p : DirtyTrack dlay 954 1000 sp frs R R3 s s23 :=
        dirtyTrack_compose_frame hdisj_p hdt_s_22_p hdt3 (fun m hm hc => hbD3 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))))
      have hsod_s_23 : ∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R R3 m hm := fun m hm ho =>
        spanOrDropB_compose_le hm (hsod_s_20 m hm ho) (hsod3 m hm ho) (hbD3 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
      have hbD_s_23 : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat R3) m ≤ bD (gramMat R) m := fun m hm hc => (hbD3 m hm hc).trans (hbD_s_20 m hm hc)
      have hp0post3 : P0Post R3 p0Extra := hP0Post_mono (hbD3 _ (by split_ifs <;> omega) (Or.inr (Or.inr (Or.inr rfl)))) hp0post2
      have hplo_s3 : PrefixSpanEqB R R3 lo (by omega) := (hplo1.trans hplo2).trans hplo3
      have hphi_s3 : PrefixSpanEqB R R3 hi hhi_k := (hphi1.trans hphi2).trans hphi3
      have hlt_s3 : ∀ r (hr : r < lo), R3 ⟨r, by omega⟩ = R ⟨r, by omega⟩ := fun r hr => (hlt3 r hr).trans ((hlt2 r hr).trans (hlt1 r hr))
      have hge_s3 : ∀ r (_hr : hi ≤ r) (hrk : r < k), R3 ⟨r, hrk⟩ = R ⟨r, hrk⟩ := fun r hr hrk => (hge3 r hr hrk).trans ((hge2 r hr hrk).trans (hge1 r hr hrk))
      rcases hout23 with ⟨hpc23_r, hdrop23⟩ | ⟨hpc23_p3, hdir23, hcl0_23, hcl1_23⟩
      · have hprod2 : bD (gramMat R2) base * bD (gramMat R2) cut * bD (gramMat R2) stop ≤
            bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop :=
          mul_le_mul (mul_le_mul (hbD_s_20 base (by omega) (Or.inl le_rfl)) (hbD_s_20 cut hcut_le (Or.inr (Or.inr (Or.inl rfl))))
            (bD_gram_pos R2 hinv2.hdet hcut_le).le (bD_gram_pos R hinv.hdet (by omega)).le)
            (hbD_s_20 stop (by omega) (Or.inr (Or.inl le_rfl))) (bD_gram_pos R2 hinv2.hdet (by omega)).le
            (mul_pos (bD_gram_pos R hinv.hdet (by omega)) (bD_gram_pos R hinv.hdet hcut_le)).le
        have hne_p3 : s23.pc ≠ BitVec.ofNat 64 (4096 + 4 * lbl_sd_p3) := by rw [hpc23_r]; decide
        rw [ite_eq_right hne_p3] at r23
        have hmono := cyLoopSum_mono_rem (cyAt := cyP1At) (show stop - base - 1 - b1 ≤ maxS - 1 - b1 by omega)
        exact ⟨s23, R3, MU3, D3, p0Extra,
          (((hrun_s_20.thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo r23).mono (by dsimp [cyPass]; omega) (by dsimp [cyPass]; omega),
          hregs23, hst23, hstk23, hhdr23, hmem_s_23, hlat3, hinv3, hsnap3, hplo_s3, hphi_s3, hlt_s3, hge_s3,
          hgs3, hrows3, hdt_s_23_p, hsod_s_23, hbD_s_23, hp0post3, Or.inl ⟨hpc23_r, by linarith⟩, hB23, hD23, hMU23⟩
      · rw [ite_eq_left hpc23_p3, add_zero] at r23
        have hrun_s_23 : GuardedRunsLe regions s s23
            (148 + cyP0Base + p0Extra + cyLoopSum (stop - base - 1 - b1) cyP1At + cyLoopSum (b1 - 1) cyP2At)
            (148 + cyP0Base + p0Extra + cyLoopSum (stop - base - 1 - b1) cyP1At + cyLoopSum (b1 - 1) cyP2At) :=
          (((hrun_s_20.thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo r23).mono (by omega) (by omega)
        -- Execute Phase 3 (`3196..3218`)!
        obtain ⟨s24, r24, hpc24, hm24, hregs24, _, hx6_24, _⟩ := call_load_fp dlay (idx := 3196) (sp := sp + 1)
          (by omega) (by omega) (by omega) hpc23_p3 dec_3196
          (pc_jal_bwd (idx := 3196) (off := 2092048) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs23 hstk23.hsp_w
        have hx6_24v : s24.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_24
        obtain ⟨s25, r25, hpc25, hm25, hx10_25, hr25⟩ := step_ld_ex (idx := 3197) (addr := dlay.frameAddr sp + 8) (by omega) hpc24 dec_3197
          (by rw [hx6_24v, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
        obtain ⟨s26, r26, hpc26, hm26, hx28_26, hr26⟩ := step_ld_ex (idx := 3198) (addr := dlay.frameAddr sp + 16) (by omega) hpc25 dec_3198
          (by rw [hr25 .x6 (by decide), hx6_24v, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
        obtain ⟨s27, r27, hpc27, hm27, hx29_27, hr27⟩ := step_ld_ex (idx := 3199) (addr := dlay.frameAddr sp + 24) (by omega) hpc26 dec_3199
          (by rw [hr26 .x6 (by decide), hr25 .x6 (by decide), hx6_24v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
        obtain ⟨s28, r28, hpc28, hm28, hx30_28, hr28⟩ := step_ld_ex (idx := 3200) (addr := dlay.frameAddr sp + 32) (by omega) hpc27 dec_3200
          (by rw [hr27 .x6 (by decide), hr26 .x6 (by decide), hr25 .x6 (by decide), hx6_24v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hf_32r.1 hf_32r.2.1 hf_32r.2.2 (by decide)
        obtain ⟨s29, r29, hpc29, hm29, hx31_29, hr29⟩ := step_ld_ex (idx := 3201) (addr := dlay.frameAddr sp + 40) (by omega) hpc28 dec_3201
          (by rw [hr28 .x6 (by decide), hr27 .x6 (by decide), hr26 .x6 (by decide), hr25 .x6 (by decide), hx6_24v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
        have hm29_23 : s29.mem = s23.mem := hm29.trans (hm28.trans (hm27.trans (hm26.trans (hm25.trans hm24))))
        have hx10_29 : s29.getReg .x10 = BitVec.ofNat 64 mode := by
          rw [hr29 .x10 (by decide), hr28 .x10 (by decide), hr27 .x10 (by decide), hr26 .x10 (by decide), hx10_25, rdW_of_mem_eq hm24, hhdr23.hmode]
        have hx28_29 : s29.getReg .x28 = BitVec.ofNat 64 base := by
          rw [hr29 .x28 (by decide), hr28 .x28 (by decide), hr27 .x28 (by decide), hx28_26, rdW_of_mem_eq (hm25.trans hm24), hhdr23.hbase]
        have hx29_29 : s29.getReg .x29 = BitVec.ofNat 64 stop := by
          rw [hr29 .x29 (by decide), hr28 .x29 (by decide), hx29_27, rdW_of_mem_eq (hm26.trans (hm25.trans hm24)), hhdr23.hstop]
        have hx30_29 : s29.getReg .x30 = BitVec.ofNat 64 b1 := by
          rw [hr29 .x30 (by decide), hx30_28, rdW_of_mem_eq (hm27.trans (hm26.trans (hm25.trans hm24))), hhdr23.hb1]
        have hx31_29v : s29.getReg .x31 = BitVec.ofNat 64 cut := by
          rw [hx31_29, rdW_of_mem_eq (hm28.trans (hm27.trans (hm26.trans (hm25.trans hm24)))), hhdr23.hcut]
        have hregs29 : FPRegs dlay.toFPLayout s29 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr29 r hne.2.2.2.2).trans ((hr28 r hne.2.2.2.1).trans ((hr27 r hne.2.2.1).trans ((hr26 r hne.2.1).trans (hr25 r hne.1))))) hregs24
        obtain ⟨s30, r30, hpc30, hm30, hx7_30, hr30⟩ := step_sub_nat_ex (regions := regions) (idx := 3202) (by omega) hpc29 dec_3202 hx29_29 hx28_29 (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
        obtain ⟨s31, r31, hpc31, hm31, hx30_31, hr31⟩ := step_slli1_nat_ex (regions := regions) (idx := 3203) (by omega) hpc30 dec_3203 ((hr30 .x30 (by decide)).trans hx30_29) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
        obtain ⟨s32, r32, hpc32, hm32, hx30_32, hr32⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3204) (a := 2 * b1) (off := 1) (by omega) hpc31 dec_3204 hx30_31 (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
        let p3len : Nat := min (2 * b1 - 1) (stop - base)
        have hp3len_setup : ∃ s34 : State, GuardedRunsLe regions s32 s34 2 2 ∧
            s34.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p3_len_ok) ∧ s34.mem = s32.mem ∧
            s34.getReg .x7 = BitVec.ofNat 64 p3len ∧ (∀ r, r ≠ .x7 → s34.getReg r = s32.getReg r) := by
          have hx7_32 : s32.getReg .x7 = BitVec.ofNat 64 (stop - base) := (hr32 .x7 (by decide)).trans ((hr31 .x7 (by decide)).trans hx7_30)
          by_cases hle : stop - base ≤ 2 * b1 - 1
          · have hge : ¬ BitVec.slt (s32.getReg .x30) (s32.getReg .x7) := by
              rw [hx30_32, hx7_32]; intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mp hlt; omega
            obtain ⟨t33, rt33, hpct33, hmt33, hrt33⟩ := step_bge_ex (regions := regions) (idx := 3205) (target := lbl_sd_p3_len_ok) (by omega) hpc32 dec_3205
              (Or.inl ⟨hge, pc_branch_fwd (idx := 3205) (off := 8) (target := 3207) (by decide) (by omega)⟩)
            exact ⟨t33, (GuardedRunsLe.of_exact rt33).mono (by omega) (by omega), hpct33, hmt33,
              by rw [hrt33 .x7, hx7_32, show p3len = stop - base by dsimp [p3len]; omega], fun r _ => hrt33 r⟩
          · have hlt : BitVec.slt (s32.getReg .x30) (s32.getReg .x7) = true := by
              rw [hx30_32, hx7_32]; exact (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mpr (by omega)
            obtain ⟨t33, rt33, hpct33, hmt33, hrt33⟩ := step_bge_ex (regions := regions) (idx := 3205) (target := 3206) (by omega) hpc32 dec_3205 (Or.inr ⟨hlt, rfl⟩)
            obtain ⟨t34, rt34, hpct34, hmt34, hx7_34, hrt34⟩ := step_mv_bv_ex (regions := regions) (idx := 3206) (by omega) hpct33 dec_3206 ((hrt33 .x30).trans hx30_32) (by decide)
            exact ⟨t34, ((GuardedRunsLe.of_exact rt33).thenDo (GuardedRunsLe.of_exact rt34)).mono (by omega) (by omega),
              hpct34, hmt34.trans hmt33, by rw [hx7_34, show p3len = 2 * b1 - 1 by dsimp [p3len]; omega], fun r hr => (hrt34 r hr).trans (hrt33 r)⟩
        obtain ⟨s34, r_p3len, hpc34, hm34_32, hx7_34, hr34⟩ := hp3len_setup
        have hm34_23 : s34.mem = s23.mem := hm34_32.trans (hm32.trans (hm31.trans (hm30.trans hm29_23)))
        have hx10_34 : s34.getReg .x10 = BitVec.ofNat 64 mode := (hr34 .x10 (by decide)).trans ((hr32 .x10 (by decide)).trans ((hr31 .x10 (by decide)).trans ((hr30 .x10 (by decide)).trans hx10_29)))
        have hx28_34 : s34.getReg .x28 = BitVec.ofNat 64 base := (hr34 .x28 (by decide)).trans ((hr32 .x28 (by decide)).trans ((hr31 .x28 (by decide)).trans ((hr30 .x28 (by decide)).trans hx28_29)))
        have hx29_34 : s34.getReg .x29 = BitVec.ofNat 64 stop := (hr34 .x29 (by decide)).trans ((hr32 .x29 (by decide)).trans ((hr31 .x29 (by decide)).trans ((hr30 .x29 (by decide)).trans hx29_29)))
        have hx31_34 : s34.getReg .x31 = BitVec.ofNat 64 cut := (hr34 .x31 (by decide)).trans ((hr32 .x31 (by decide)).trans ((hr31 .x31 (by decide)).trans ((hr30 .x31 (by decide)).trans hx31_29v)))
        have hregs34 : FPRegs dlay.toFPLayout s34 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x7 ∧ r ≠ .x30 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr34 r hne.1).trans ((hr32 r hne.2).trans ((hr31 r hne.2).trans (hr30 r hne.1)))) hregs29
        let p3a : Nat := if mode = 0 then cut - 1 else stop - p3len
        let p3stop : Nat := if mode = 0 then base + p3len else cut + 1
        have hp3_args : ∃ s37 : State, GuardedRunsLe regions s34 s37 4 4 ∧
            s37.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p3_call) ∧ s37.mem = s34.mem ∧
            FPRegs dlay.toFPLayout s37 ∧
            s37.getReg .x10 = BitVec.ofNat 64 mode ∧ s37.getReg .x11 = BitVec.ofNat 64 p3a ∧ s37.getReg .x12 = BitVec.ofNat 64 p3stop := by
          rcases hmode with rfl | rfl
          · obtain ⟨t35, rt35, hpct35, hmt35, hrt35⟩ := step_bne_ex (regions := regions) (idx := 3207) (target := 3208) (by omega) hpc34 dec_3207
              (Or.inr ⟨by rw [hx10_34, getReg_x0], rfl⟩)
            obtain ⟨t36, rt36, hpct36, hmt36, hx11_36, hrt36⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3208) (a := cut) (off := 1)
              (by omega) hpct35 dec_3208 ((hrt35 .x31).trans hx31_34) (by decide) rfl (by decide) (by decide) (by dsimp [cut]; omega) (by dsimp [cut]; have := dlay.hkN; omega)
            obtain ⟨t37, rt37, hpct37, hmt37, hx12_37, hrt37⟩ := step_add_nat_ex (regions := regions) (idx := 3209) (by omega) hpct36 dec_3209
              ((hrt36 .x28 (by decide)).trans ((hrt35 .x28).trans hx28_34)) ((hrt36 .x7 (by decide)).trans ((hrt35 .x7).trans hx7_34)) (by decide)
            obtain ⟨t38, rt38, hpct38, hmt38, hrt38⟩ := step_j_ex (regions := regions) (idx := 3210) (target := lbl_sd_p3_call) (by omega) hpct37 dec_3210
              (pc_jal_fwd (idx := 3210) (off := 12) (target := 3213) (by decide) (by omega))
            have hregs38 : FPRegs dlay.toFPLayout t38 := FPRegs.of_sregs (fun r hr => by
              have hne : r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              exact (hrt38 r).trans ((hrt37 r hne.2).trans ((hrt36 r hne.1).trans (hrt35 r)))) hregs34
            exact ⟨t38, ((((GuardedRunsLe.of_exact rt35).thenDo (GuardedRunsLe.of_exact rt36)).thenDo (GuardedRunsLe.of_exact rt37)).thenDo (GuardedRunsLe.of_exact rt38)).mono (by omega) (by omega),
              hpct38, hmt38.trans (hmt37.trans (hmt36.trans hmt35)), hregs38,
              (hrt38 .x10).trans ((hrt37 .x10 (by decide)).trans ((hrt36 .x10 (by decide)).trans ((hrt35 .x10).trans hx10_34))),
              (hrt38 .x11).trans ((hrt37 .x11 (by decide)).trans hx11_36), (hrt38 .x12).trans hx12_37⟩
          · obtain ⟨t35, rt35, hpct35, hmt35, hrt35⟩ := step_bne_ex (regions := regions) (idx := 3207) (target := lbl_sd_p3_dual) (by omega) hpc34 dec_3207
              (Or.inl ⟨by rw [hx10_34, getReg_x0]; decide, pc_branch_fwd (idx := 3207) (off := 16) (target := 3211) (by decide) (by omega)⟩)
            obtain ⟨t36, rt36, hpct36, hmt36, hx11_36, hrt36⟩ := step_sub_nat_ex (regions := regions) (idx := 3211) (by omega) hpct35 dec_3211
              ((hrt35 .x29).trans hx29_34) ((hrt35 .x7).trans hx7_34) (by dsimp [p3len]; omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
            obtain ⟨t37, rt37, hpct37, hmt37, hx12_37, hrt37⟩ := step_addi_nat_ex (regions := regions) (idx := 3212) (rd := .x12) (off := 1)
              (by omega) hpct36 dec_3212 ((hrt36 .x31 (by decide)).trans ((hrt35 .x31).trans hx31_34)) (by decide) (by decide) (by decide)
            have hregs37 : FPRegs dlay.toFPLayout t37 := FPRegs.of_sregs (fun r hr => by
              have hne : r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              exact (hrt37 r hne.2).trans ((hrt36 r hne.1).trans (hrt35 r))) hregs34
            exact ⟨t37, (((GuardedRunsLe.of_exact rt35).thenDo (GuardedRunsLe.of_exact rt36)).thenDo (GuardedRunsLe.of_exact rt37)).mono (by omega) (by omega),
              hpct37, hmt37.trans (hmt36.trans hmt35), hregs37,
              (hrt37 .x10 (by decide)).trans ((hrt36 .x10 (by decide)).trans ((hrt35 .x10).trans hx10_34)),
              (hrt37 .x11 (by decide)).trans hx11_36, hx12_37⟩
        obtain ⟨s37, r_p3a, hpc37, hm37_34, hregs37, hx10_37, hx11_37, hx12_37⟩ := hp3_args
        obtain ⟨s37a, r37a, hpc37a, hm37a, _, hr37a⟩ := step_li_nat_ex (regions := regions) (idx := 3213) (rd := .x13) (rd_nat := 0) (by omega) hpc37 dec_3213 (by decide) (by decide) (by decide)
        obtain ⟨s38, r38, hpc38, hm38, hx1_38, hr38⟩ := step_jal_ex (regions := regions) (idx := 3214) (target := lbl_fp_direct_step) (by omega) hpc37a dec_3214
          (pc_jal_bwd (idx := 3214) (off := 2096084) (target := 2947) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hm38_23 : s38.mem = s23.mem := hm38.trans (hm37a.trans (hm37_34.trans hm34_23))
        have hregs38 : FPRegs dlay.toFPLayout s38 := FPRegs.of_sregs (fun r hr =>
          (hr38 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
            (hr37a r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs37
        have hp3q_eq : p3stop - p3a = p3len - (b1 - 1) := by
          dsimp [p3a, p3stop, cut, p3len]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega
        have hp3q_le_maxS : p3stop - p3a ≤ maxS := by rw [hp3q_eq]; dsimp [p3len]; omega
        have hlo_p3a : lo ≤ p3a := by dsimp [p3a, cut, p3len]; rcases hmode with rfl | rfl <;> simp <;> omega
        have hp3stop_hi : p3stop ≤ hi := by dsimp [p3stop, cut, p3len]; rcases hmode with rfl | rfl <;> simp <;> omega
        have hdisj_p3 : StackDisjoint mode p3a p3stop (sp + 1) frs' :=
          stackDisjoint_child hsp hfrs_lt hfrs_sp hdisj_p
            (by dsimp [p3a, cut, p3len]; rcases hmode with rfl | rfl <;> simp <;> omega)
            (by dsimp [p3stop, cut, p3len]; rcases hmode with rfl | rfl <;> simp <;> omega)
            (by dsimp [p3a, p3stop, cut]; rcases hmode with rfl | rfl <;> simp
                · left; omega
                · right; left; omega)
            (by dsimp [p3a, p3stop, cut]; right; right; rcases hmode with rfl | rfl <;> simp <;> omega)
            (by have := dlay.hkN; unfold FP_N at this; omega)
        have hprof3 : (∃ ch : ChernoffProfile (p3stop - p3a)
              (if mode = 0 then (fun j => gsSqR R3 (p3a + j) / gsSqR R3 p3a)
               else (fun j => gsSqR R3 (p3a + (p3stop - p3a - 1)) / gsSqR R3 (p3a + (p3stop - p3a - 1 - j)))),
            ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
          (∀ j < p3stop - p3a, gsLoBound (p3stop - p3a) ≤
            if mode = 0 then gsSqR R3 (p3a + j) / gsSqR R3 p3a
            else gsSqR R3 (p3a + (p3stop - p3a - 1)) / gsSqR R3 (p3a + (p3stop - p3a - 1 - j))) := by
          rcases hmode with rfl | rfl
          · rw [ite_eq_left rfl]; simp only [↓reduceIte]
            exact hp3_prof (p3stop - p3a) _ (by rw [hp3q_eq]; dsimp [p3len]; omega) (by rw [hp3q_eq])
              (fun j hj => div_pos (gsSqR_pos R3 hinv3.hdet (by omega)) (gsSqR_pos R3 hinv3.hdet (by omega)))
              (by rw [Nat.add_zero, div_self (gsSqR_pos R3 hinv3.hdet (by omega)).ne'])
              (lll_gsRatio_ge_200_287_sr hinv3 hA.halpha_287_200 hlo_p3a (by omega))
              (fun j hj2 hjlt => by
                have hcl_d := (hcl0_23 rfl).2 (b1 - 1 + j) (by omega) (by dsimp [p3a, p3stop, cut, p3len] at *; omega)
                have hgt_b1 : ¬(b1 - 1 + j ≤ b1) := by omega
                simp only [hgt_b1, ↓reduceIte] at hcl_d
                have hcl_d' : DualCleanFP 9529 10000 R3 (p3a + 1) (p3a + j + 1) := by
                  simpa only [show p3a + 1 = base + b1 by dsimp [p3a, cut]; omega,
                    show p3a + j + 1 = base + (b1 - 1 + j) + 1 by dsimp [p3a, cut]; omega] using hcl_d
                have hlog := log_dual_of_cleanFP144 hinv3.hdet (base := p3a) (start := 1) (i := j)
                  (by omega) (by omega) (by omega)
                  (by dsimp [p3a, p3stop, cut, p3len] at *; unfold FP_MAX_Q at hmaxS_144; omega)
                  hcl_d' (gsSqR_pos R3 hinv3.hdet (by omega))
                  (fun u => Real.log (gsSqR R3 (p3a + u) / gsSqR R3 p3a)) (fun _ _ => rfl)
                simpa only [show j + 1 - 1 = j by omega] using hlog)
          · rw [ite_eq_right (by decide : (1 : Nat) ≠ 0)]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
            exact hp3_prof (p3stop - p3a) _ (by rw [hp3q_eq]; dsimp [p3len]; omega) (by rw [hp3q_eq])
              (fun j hj => div_pos (gsSqR_pos R3 hinv3.hdet (by omega)) (gsSqR_pos R3 hinv3.hdet (by omega)))
              (by rw [Nat.sub_zero, div_self (gsSqR_pos R3 hinv3.hdet (by omega)).ne'])
              (lll_dualGsRatio_ge_200_287_sr hinv3 hA.halpha_287_200 hlo_p3a (by omega))
              (fun j hj2 hjlt => by
                let q3 := p3stop - p3a
                have hcLast : 0 < gsSqR R3 (p3a + (q3 - 1)) := gsSqR_pos R3 hinv3.hdet (by dsimp [q3]; omega)
                let dFwd : Nat → ℝ := fun r => Real.log (gsSqR R3 (p3a + r) / gsSqR R3 (p3a + (q3 - 1)))
                have hd_rev : ∀ t < q3, Real.log (gsSqR R3 (p3a + (q3 - 1)) / gsSqR R3 (p3a + (q3 - 1 - t))) = -dFwd (q3 - 1 - t) := fun t ht => by
                  have hp : 0 < gsSqR R3 (p3a + (q3 - 1 - t)) := gsSqR_pos R3 hinv3.hdet (by dsimp [q3] at *; omega)
                  dsimp only [dFwd]; rw [Real.log_div hcLast.ne' hp.ne', Real.log_div hp.ne' hcLast.ne']; ring
                have hcl_p := (hcl1_23 rfl).2 (b1 - 1 + j) (by omega) (by dsimp [p3a, p3stop, cut, p3len] at *; omega)
                have hgt_b1 : ¬(b1 - 1 + j ≤ b1) := by omega
                simp only [hgt_b1, ↓reduceIte] at hcl_p
                have hcl_p' : PrimalCleanFP 9529 10000 R3 (p3a + (q3 - 1 - j)) (p3a + (q3 - 1)) := by
                  simpa only [show p3a + (q3 - 1 - j) = stop - 1 - (b1 - 1 + j) by dsimp [q3, p3a, p3stop, cut, p3len] at *; omega,
                    show p3a + (q3 - 1) = stop - b1 by dsimp [q3, p3a, p3stop, cut, p3len] at *; omega] using hcl_p
                have hlogP := log_primal_of_cleanFP144 hinv3.hdet (base := p3a) (i := q3 - 1 - j) (stop := q3 - 1)
                  (by dsimp [q3] at *; omega) (by dsimp [q3] at *; omega) (by dsimp [q3] at *; omega)
                  (by dsimp [q3, p3a, p3stop, cut, p3len] at *; unfold FP_MAX_Q at hmaxS_144; omega)
                  hcl_p' hcLast dFwd (fun _ _ => rfl)
                have hL_eq : q3 - 1 - (q3 - 1 - j) = j := by dsimp [q3] at *; omega
                dsimp only [] at hlogP; rw [hL_eq] at hlogP
                have hsum_eq : (∑ u ∈ Finset.Ico 1 j, Real.log (gsSqR R3 (p3a + (q3 - 1)) / gsSqR R3 (p3a + (q3 - 1 - u)))) =
                    -(∑ r ∈ Finset.Ico (q3 - 1 - j + 1) (q3 - 1), dFwd r) := by
                  rw [← Finset.sum_neg_distrib]
                  refine Finset.sum_bij (fun u _ => q3 - 1 - u)
                    (fun u hu => by simp only [Finset.mem_Ico] at hu ⊢; dsimp [q3] at *; omega)
                    (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; dsimp [q3] at *; omega)
                    (fun r hr => ⟨q3 - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; dsimp [q3] at *; omega, by simp only [Finset.mem_Ico] at hr; dsimp [q3] at *; omega⟩)
                    (fun u hu => hd_rev u (by have := (Finset.mem_Ico.mp hu).2; dsimp [q3] at *; omega))
                have hdj := hd_rev j hjlt
                change (∑ u ∈ Finset.Ico 1 j, Real.log (gsSqR R3 (p3a + (q3 - 1)) / gsSqR R3 (p3a + (q3 - 1 - u)))) -
                    ((j - 1 : Nat) : ℝ) * Real.log (gsSqR R3 (p3a + (q3 - 1)) / gsSqR R3 (p3a + (q3 - 1 - j))) ≤ _
                rw [hsum_eq, hdj]; linarith)
        obtain ⟨s39, passed3, R4, MU4, D4, r39, hpc39, hx10_39, hregs39, hst39, hstk39, hmem39, _, _, _,
            hlat4, hinv4, hsnap4, hplo4, hphi4, hlt4, hge4, hgs4, hrows4, hdt4, hsod4, hbD4, hcl4, hpass4, hB39, hD39, hMU39⟩ :=
          run_fp_direct_step dlay p B0 hA R_snap R3 MU3 D3 (sp := sp + 1) (sp_chk := sp + 1) (lo := lo) (hi := hi) (Cg := Cg) (Sg := Sg)
            (nodeCap := nodeCapP3) (kap := 953) hmode ⟨fun h => by omega, fun _ => hlo_def⟩ ⟨fun h => by omega, fun _ => hhi_def⟩
            hlo_p3a (by rw [hp3q_eq]; dsimp [p3len]; omega) (by omega) hp3stop_hi hhi_k hCg_ge hCg_le hSg1 hSg_le hCS
            (by omega) le_rfl hdisj_p3 hsnap3 hlat3 hinv3 hgs3 hrows3
            (chernoffProfileProvider_of_unclamped hprof3.1) hprof3.2 hpc38 hx1_38
            ((hr38 .x10 (by decide)).trans ((hr37a .x10 (by decide)).trans hx10_37))
            ((hr38 .x11 (by decide)).trans ((hr37a .x11 (by decide)).trans hx11_37))
            ((hr38 .x12 (by decide)).trans ((hr37a .x12 (by decide)).trans hx12_37)) hregs38
            (sdStatic_of_mem_eq hst23 hm38_23) (hasSDStack_of_mem_eq hstk23 hm38_23)
            (show SDThresh dlay (sp + 1) (p3stop - p3a) 953 s38 by
              by_cases hsp0 : sp = 0
              · subst hsp0
                refine Or.inr ⟨rfl, Or.inr ⟨rfl, b1, by rw [hp3q_eq]; dsimp [p3len]; omega, by have := dlay.hkN; unfold FP_N at this; omega, ?_⟩⟩
                exact (rdW_of_mem_eq hm38_23 _).trans (by simpa [FPSlideDualLayout.frameAddr] using hhdr23.hb1)
              · exact Or.inr ⟨rfl, Or.inl (by omega)⟩)
            (fun r c hr hc => by rw [getS_of_mem_eq hm38_23]; exact hB23 r c hr hc)
            (fun j hj => by rw [getS_of_mem_eq hm38_23]; exact hD23 j hj)
            (fun i j hi hij => by rw [getS_of_mem_eq hm38_23]; exact hMU23 i j hi hij)
        have hmem_23_39 : MemExcept s23 s39 (SlideRunMod dlay (sp + 1)) :=
          ((MemExcept.of_mem_eq hm38_23 _).trans hmem39).mono fun _ => directStepMod_to_slideRunMod dlay
        have hmem_s_39 : MemExcept s s39 (SlideRunMod dlay sp) :=
          hmem_s_23.trans (hmem_23_39.mono fun _ => slideRunMod_mono_sp dlay (by omega))
        have hhdr39 : FrameHdr dlay sp ret mode base stop b1 cut rep s39 :=
          FrameHdr.of_memExcept_slide (by omega) hsp hhdr23 hmem_23_39
        have hdt_23_39 : DirtyTrack dlay 954 1000 (sp + 1) frs' R3 R4 s23 s39 :=
          dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm38_23 _) hdt4
        have hdt_s_39_p : DirtyTrack dlay 954 1000 sp frs R R4 s s39 :=
          dirtyTrack_compose_frame hdisj_p hdt_s_23_p (fun sl hsl => by have h := hdt_23_39 sl (by omega); rwa [hfrs_lt sl hsl] at h)
            (fun m hm hc => hbD4 m hm (by
              dsimp [p3a, p3stop, cut, p3len]
              rcases hmode with rfl|rfl <;> rcases hc with h|h|h <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
              · exact Or.inl (by omega)
              · exact Or.inr (Or.inl (by omega))
              · exact Or.inl (by omega)
              · exact Or.inl (by omega)
              · exact Or.inr (Or.inl (by omega))
              · exact Or.inr (Or.inl (by omega))))
        have hbD4_all : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
            bD (gramMat R4) m ≤ bD (gramMat R3) m := fun m hm hc =>
          hbD4 m hm (by
            rcases hmode with rfl|rfl <;> rcases hc with h|h|h|h <;>
              simp only [p3a, p3stop, cut, p3len, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
            · exact Or.inl (by omega)
            · exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr (by omega))
            · exact Or.inl (by omega)
            · exact Or.inl (by omega)
            · exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr (by omega))
            · exact Or.inr (Or.inl (by omega)))
        have hsod_s_39 : ∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R R4 m hm := fun m hm ho =>
          spanOrDropB_compose_le hm (hsod_s_23 m hm ho)
            (hsod4 m hm (by
              dsimp [p3a, p3stop, cut, p3len]
              rcases hmode with rfl|rfl <;> rcases ho with h|h <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
              · exact Or.inl (by omega)
              · exact Or.inr (by omega)
              · exact Or.inl (by omega)
              · exact Or.inr (by omega)))
            (hbD4_all m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
        have hbD_s_39 : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
            bD (gramMat R4) m ≤ bD (gramMat R) m := fun m hm hc => (hbD4_all m hm hc).trans (hbD_s_23 m hm hc)
        have hp0post4 : P0Post R4 p0Extra := hP0Post_mono (hbD4_all _ (by split_ifs <;> omega) (Or.inr (Or.inr (Or.inr rfl)))) hp0post3
        have hplo_s4 : PrefixSpanEqB R R4 lo (by omega) := hplo_s3.trans hplo4
        have hphi_s4 : PrefixSpanEqB R R4 hi hhi_k := hphi_s3.trans hphi4
        have hlt_s4 : ∀ r (hr : r < lo), R4 ⟨r, by omega⟩ = R ⟨r, by omega⟩ := fun r hr => (hlt4 r hr).trans (hlt_s3 r hr)
        have hge_s4 : ∀ r (_hr : hi ≤ r) (hrk : r < k), R4 ⟨r, hrk⟩ = R ⟨r, hrk⟩ := fun r hr hrk => (hge4 r hr hrk).trans (hge_s3 r hr hrk)
        have hrun_s_39 : GuardedRunsLe regions s s39
            (188 + cyP0Base + p0Extra + cyLoopSum (maxS - 1 - b1) cyP1At + cyLoopSum (b1 - 1) cyP2At +
              cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3)
            (188 + cyP0Base + p0Extra + cyLoopSum (maxS - 1 - b1) cyP1At + cyLoopSum (b1 - 1) cyP2At +
              cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3) := by
          have h1 := ((((((((((hrun_s_23.thenDo r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo
            (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
            (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)).thenDo
            (GuardedRunsLe.of_exact r32)).thenDo r_p3len).thenDo r_p3a
          have hstep_le := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nodeCapP3) hp3q_le_maxS
          have hmono := cyLoopSum_mono_rem (cyAt := cyP1At) (show stop - base - 1 - b1 ≤ maxS - 1 - b1 by omega)
          exact (((h1.thenDo (GuardedRunsLe.of_exact r37a)).thenDo (GuardedRunsLe.of_exact r38)).thenDo r39).mono (by omega) (by omega)
        cases passed3
        · obtain ⟨rfl, hcl3_0, hcl3_1⟩ := hcl4 rfl
          obtain ⟨s40, r40, hpc40, hm40, hr40⟩ := step_bne_ex (regions := regions) (idx := 3215) (target := 3216) (by omega) hpc39 dec_3215
            (Or.inr ⟨by rw [hx10_39, getReg_x0]; decide, rfl⟩)
          obtain ⟨s41, r41, hpc41, hm41, hregs41, _, hx6_41, _⟩ := call_load_fp dlay (idx := 3216) (sp := sp + 1)
            (by omega) (by omega) (by omega) hpc40 dec_3216
            (pc_jal_bwd (idx := 3216) (off := 2091968) (target := 1920) (by decide) (by decide) (by omega) (by omega))
            (FPRegs.of_sregs (fun r _ => hr40 r) hregs39) ((rdW_of_mem_eq hm40 _).trans hstk39.hsp_w)
          have hx6_41v : s41.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_41
          obtain ⟨s42, r42, hpc42, hm42, hx7_42, hr42⟩ := step_ld_ex (idx := 3217) (addr := dlay.frameDirty sp) (by omega) hpc41 dec_3217
            (by rw [hx6_41v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl) hf_64r.1 hf_64r.2.1 hf_64r.2.2 (by decide)
          have hdir39 : rdW s39 (dlay.frameDirty sp) = BitVec.ofNat 64 0 := by
            have htr := (hdt_23_39 ⟨sp, hsp⟩ (Nat.lt_succ_self sp)).2 hdir23
            rcases htr with ⟨hz, _⟩ | ⟨_, r, hr, _, hdrop⟩
            · exact hz
            · exfalso; have hpos := bD_gram_pos R4 hinv3.hdet hr; norm_num at hdrop; linarith
          obtain ⟨s43, r43, hpc43, hm43, hr43⟩ := step_bne_ex (regions := regions) (idx := 3218) (target := 3219) (by omega) hpc42 dec_3218
            (Or.inr ⟨by rw [hx7_42, rdW_of_mem_eq (hm41.trans hm40), hdir39, getReg_x0], rfl⟩)
          have hm43_39 : s43.mem = s39.mem := hm43.trans (hm42.trans (hm41.trans hm40))
          have hregs43 : FPRegs dlay.toFPLayout s43 := FPRegs.of_sregs (fun r hr =>
            (hr43 r).trans (hr42 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs41
          refine ⟨s43, R4, MU4, D4, p0Extra,
            ((((hrun_s_39.thenDo (GuardedRunsLe.of_exact r40)).thenDo r41).thenDo (GuardedRunsLe.of_exact r42)).thenDo (GuardedRunsLe.of_exact r43)).mono
              (by dsimp [cyPass]; omega) (by dsimp [cyPass]; omega),
            hregs43, sdStatic_of_mem_eq hst39 hm43_39, hasSDStack_of_mem_eq hstk39 hm43_39, hhdr39.of_mem_eq hm43_39,
            hmem_s_39.trans (MemExcept.of_mem_eq hm43_39 _), hlat4, hinv4, hsnap4, hplo_s4, hphi_s4, hlt_s4, hge_s4,
            hgs4, hrows4,
            DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_39_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm43_39 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm43_39 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R4 r hr⟩⟩⟩),
            hsod_s_39, hbD_s_39, hp0post4,
            Or.inr ⟨hpc43, (hr43 .x6).trans ((hr42 .x6 (by decide)).trans hx6_41v),
              fun hm0 => ⟨(hcl0_23 hm0).1, by simpa only [p3a, p3stop, p3len, hm0, ↓reduceIte] using hcl3_0 hm0, (hcl0_23 hm0).2⟩,
              fun hm1 => ⟨(hcl1_23 hm1).1, by simpa only [p3a, p3stop, p3len, hm1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using hcl3_1 hm1, (hcl1_23 hm1).2⟩⟩,
            fun r c hr hc => by rw [getS_of_mem_eq hm43_39]; exact hB39 r c hr hc,
            fun j hj => by rw [getS_of_mem_eq hm43_39]; exact hD39 j hj,
            fun i j hi hij => by rw [getS_of_mem_eq hm43_39]; exact hMU39 i j hi hij⟩
        · obtain ⟨s40, r40, hpc40, hm40, hr40⟩ := step_bne_ex (regions := regions) (idx := 3215) (target := lbl_sd_frame_start) (by omega) hpc39 dec_3215
            (Or.inl ⟨by rw [hx10_39, getReg_x0]; decide,
              pc_branch_bwd (idx := 3215) (off := 7832) (target := 3125) (by decide) (by decide) (by omega) (by omega)⟩)
          have hdrop_cut : (1000 : Int) * bD (gramMat R4) cut < (954 : Int) * bD (gramMat R3) cut := by
            have h1 := (hpass4 rfl).1
            have htgt_eq : (if mode = 0 then p3a + 1 else p3stop - 1) = cut := by
              dsimp [p3a, p3stop, cut]; rcases hmode with rfl | rfl <;> simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] <;> omega
            rwa [htgt_eq] at h1
          have hdrop_all : (1000 : Int) * (bD (gramMat R4) base * bD (gramMat R4) cut * bD (gramMat R4) stop) <
              (954 : Int) * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop) := by
            have hc_le : bD (gramMat R3) cut ≤ bD (gramMat R) cut := hbD_s_23 cut hcut_le (Or.inr (Or.inr (Or.inl rfl)))
            exact bD_triple_drop hinv.hdet hinv4.hdet (by omega) hcut_le (by omega)
              (hbD_s_39 base (by omega) (Or.inl le_rfl)) (hbD_s_39 cut hcut_le (Or.inr (Or.inr (Or.inl rfl))))
              (hbD_s_39 stop (by omega) (Or.inr (Or.inl le_rfl))) (Or.inr (Or.inl (by linarith)))
          exact ⟨s40, R4, MU4, D4, p0Extra, (hrun_s_39.thenDo (GuardedRunsLe.of_exact r40)).mono (by dsimp [cyPass]; omega) (by dsimp [cyPass]; omega),
            FPRegs.of_sregs (fun r _ => hr40 r) hregs39, sdStatic_of_mem_eq hst39 hm40, hasSDStack_of_mem_eq hstk39 hm40,
            hhdr39.of_mem_eq hm40, hmem_s_39.trans (MemExcept.of_mem_eq hm40 _), hlat4, hinv4, hsnap4, hplo_s4, hphi_s4, hlt_s4, hge_s4,
            hgs4, hrows4,
            DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_39_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm40 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm40 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R4 r hr⟩⟩⟩),
            hsod_s_39, hbD_s_39, hp0post4, Or.inl ⟨hpc40, hdrop_all⟩,
            fun r c hr hc => by rw [getS_of_mem_eq hm40]; exact hB39 r c hr hc,
            fun j hj => by rw [getS_of_mem_eq hm40]; exact hD39 j hj,
            fun i j hi hij => by rw [getS_of_mem_eq hm40]; exact hMU39 i j hi hij⟩
  · simp only [hdz0, ↓reduceIte] at hrun_p0
    obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_bne_ex (regions := regions) (idx := 3137) (target := lbl_sd_frame_start) (by omega) hpc13 dec_3137
      (Or.inl ⟨by rw [hx7_13, rdW_of_mem_eq hm12, getReg_x0]; exact hdz0,
        pc_branch_bwd (idx := 3137) (off := 8144) (target := 3125) (by decide) (by decide) (by omega) (by omega)⟩)
    have hm14_11 : s14.mem = s11.mem := hm14.trans hm13_11
    exact ⟨s14, R1, MU1, D1, p0Extra, (hrun_p0.thenDo (GuardedRunsLe.of_exact r14)).mono (by dsimp [cyPass]; omega) (by dsimp [cyPass]; omega),
      FPRegs.of_sregs (fun r _ => hr14 r) hregs13, sdStatic_of_mem_eq hst11 hm14_11,
      hasSDStack_of_mem_eq hstk11 hm14_11, hhdr11.of_mem_eq hm14_11,
      hmem_s_11.trans (MemExcept.of_mem_eq hm14_11 _), hlat1, hinv1, hsnap1, hplo1, hphi1, hlt1, hge1, hgs1, hrows1,
      DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_11_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm14_11 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm14_11 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
      fun m hm ho => hsod1 m hm (by rcases ho with h|h; left; rcases hmode with rfl|rfl <;> simp <;> omega; right; rcases hmode with rfl|rfl <;> simp <;> omega),
      hbD1_all, hp0post1, Or.inl ⟨hpc14, hdir_p0.2 hdz0⟩,
      fun r c hr hc => by rw [getS_of_mem_eq hm14_11]; exact hB11 r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm14_11]; exact hD11 j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm14_11]; exact hMU11 i j hi hij⟩


/-- Verified Dirty-Fallback Inner Loop (`1 ≤ sp < 5`): after parent becomes dirty, runs up to
`rem` passes (`fuel3Mid`) using `F0Snap`-local `bD3_min`! -/
private theorem run_sd_inner_lp_dirty {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R_snap : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    {sp lo hi ret mode base stop b1 maxS rep cyP0Base nodeCapP3 deltaB : Nat} {Cg Sg bD3_min : ℚ}
    {cyP1At cyP2At : Nat → Nat} {frs frs' : Fin 5 → SDBoundaries}
    (hsp1 : 1 ≤ sp) (hsp : sp < 5) (hmode : mode = 0 ∨ mode = 1) (hb1_2 : 2 ≤ b1)
    (hlo_def : lo = (frs' 0).base) (hhi_def : hi = (frs' 0).stop)
    (hlo_base : lo ≤ base) (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ maxS) (hmaxS_le : maxS ≤ 2 * b1)
    (hmaxS_144 : maxS ≤ FP_MAX_Q) (hstop_hi : stop ≤ hi) (hhi_k : hi ≤ k)
    (hCg_ge : 1 ≤ Cg) (hCg_le : Cg ≤ p.C_gap) (hSg1 : 1 ≤ Sg) (hSg_le : Sg ≤ p.S_gap) (hCS : Cg ≤ Sg ^ 2)
    (hp3_prof : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ min (2 * b1 - 1) (stop - base) - (b1 - 1) →
      (∀ j < q, 0 < gsRatio j) → gsRatio 0 = 1 → (∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j) →
      (∀ j, 2 ≤ j → j < q →
        (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
          ((j * (lnGbCENat144 j + 809523) : Nat) : ℝ) / 16777216) →
      (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < q, gsLoBound q ≤ gsRatio j))
    {hb_lt : base < 2 ^ 63 ∧ (if mode = 0 then base + b1 else stop - b1) < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 5, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, if mode = 0 then base + b1 else stop - b1, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hbD3_lb : ∀ Rf : Fin k → Fin k → Int, (Matrix.of Rf).det ≠ 0 →
      PrefixSpanEqB R_snap Rf lo (by omega) → PrefixSpanEqB R_snap Rf hi hhi_k →
      bD3_min ≤ ((bD (gramMat Rf) base * bD (gramMat Rf) (if mode = 0 then base + b1 else stop - b1) * bD (gramMat Rf) stop : Int) : ℚ))
    (hchildP0 : ChildRunnerWin dlay p B0 R_snap sp lo hi b1 Cg Sg frs'
      (fun cmode ca cstop => cmode = mode ∧ ca = (if mode = 0 then base else if mode = 0 then base + b1 else stop - b1) ∧
        cstop = (if mode = 0 then if mode = 0 then base + b1 else stop - b1 else stop))
      (fun _ => cyP0Base) deltaB)
    (hchildP1 : ChildRunnerWin dlay p B0 R_snap sp lo hi b1 Cg Sg frs'
      (fun cmode ca cstop =>
        (mode = 0 → cmode = 1 ∧ ca = (if mode = 0 then base + b1 else stop - b1) ∧
          (if mode = 0 then base + b1 else stop - b1) + 2 ≤ cstop ∧ cstop ≤ stop) ∧
        (mode = 1 → cmode = 0 ∧ base ≤ ca ∧ ca + 2 ≤ (if mode = 0 then base + b1 else stop - b1) ∧
          cstop = (if mode = 0 then base + b1 else stop - b1)))
      cyP1At deltaB)
    (hchildP2 : ChildRunnerWin dlay p B0 R_snap sp lo hi b1 Cg Sg frs'
      (fun cmode ca cstop =>
        (mode = 0 → cmode = 1 ∧ ca = base + 1 ∧ base + 3 ≤ cstop ∧
          cstop ≤ (if mode = 0 then base + b1 else stop - b1) + 1) ∧
        (mode = 1 → cmode = 0 ∧ (if mode = 0 then base + b1 else stop - b1) - 1 ≤ ca ∧
          ca + 2 ≤ stop - 1 ∧ cstop = stop - 1))
      cyP2At deltaB) :
    let cut := if mode = 0 then base + b1 else stop - b1
    let cyPass := 220 + (75 + cyP0Base) + cyLoopSum (maxS - 1 - b1) cyP1At +
        cyLoopSum (b1 - 1) cyP2At + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3 + deltaB
    ∀ (rem : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      (954 : ℚ) ^ rem * ((bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop : Int) : ℚ) <
        (1000 : ℚ) ^ rem * bD3_min →
      F0Snap R_snap R (sp + 1) lo hi Cg p.alpha →
      SameRowLat R B0 → FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) →
      FPRegs dlay.toFPLayout s → SDStatic dlay s → HasSDStack dlay (sp + 1) frs' s →
      FrameHdr dlay sp ret mode base stop b1 cut rep s →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < hi → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf (rem * cyPass) (rem * cyPass) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 3219) ∧
        sf.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) ∧
        FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay (sp + 1) frs' sf ∧
        FrameHdr dlay sp ret mode base stop b1 cut rep sf ∧
        MemExcept s sf (SlideRunMod dlay sp) ∧
        SameRowLat Rf B0 ∧ FPCholeskyInvGap Rf MUf Df lo Cg hi FP_P p.alpha ∧
        F0Snap R_snap Rf (sp + 1) lo hi Cg p.alpha ∧
        PrefixSpanEqB R Rf lo (by omega) ∧ PrefixSpanEqB R Rf hi hhi_k ∧
        (∀ r (hr : r < lo), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
        (∀ r (_hr : hi ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
        (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
        (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
        DirtyTrack dlay 954 1000 sp frs R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        (mode = 0 → PrimalCleanFP 9529 10000 Rf base cut ∧
          PrimalCleanFP 9529 10000 Rf (cut - 1) (base + min (2 * b1 - 1) (stop - base)) ∧
          ∀ r, 2 ≤ r → r < stop - base → DualCleanFP 9529 10000 Rf (base + if r ≤ b1 then 1 else b1) (base + r + 1)) ∧
        (mode = 1 → DualCleanFP 9529 10000 Rf cut stop ∧
          DualCleanFP 9529 10000 Rf (stop - min (2 * b1 - 1) (stop - base)) (cut + 1) ∧
          ∀ u, 2 ≤ u → u < stop - base → PrimalCleanFP 9529 10000 Rf (stop - 1 - u) (stop - if u ≤ b1 then 1 else b1)) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < hi, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < hi → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro cut cyPass rem
  induction rem with
  | zero =>
    intro R MU D s hpow hsnap _ hinv _ _ _ _ _ _ _ _ _ _
    exfalso
    have hlb := hbD3_lb R hinv.hdet hsnap.hpref_lo hsnap.hpref_hi
    simp only [pow_zero, one_mul] at hpow
    linarith
  | succ rem' ih =>
    intro R MU D s hpow hsnap hlat hinv hgsR hrowsR hpc hregs hst hstk hhdr hB hD hMU
    obtain ⟨s1, R1, MU1, D1, p0Ex, r1, hregs1, hst1, hstk1, hhdr1, hmem1, hlat1, hinv1, hsnap1,
        hplo1, hphi1, hlt1, hge1, hgs1, hrows1, hdt1, hsod1, hbD1, hp0ex, hout1, hB1, hD1, hMU1⟩ :=
      run_sd_one_pass dlay p B0 R_snap hA (P0Pre := fun _ => True) (P0Post := fun _ ex => ex = 0)
        hsp hmode hb1_2 hlo_def hhi_def hlo_base hs_lo hs_hi hmaxS_le hmaxS_144 hstop_hi hhi_k
        hCg_ge hCg_le hSg1 hSg_le hCS hp3_prof hfrs_lt hfrs_sp hdisj_p (fun _ h => h)
        (fun Rc MUc Dc sc _ hsn hlt hin hgr hrr hdz hpc_c hx1 h10 h11 h12 h13 hrg hstc hstkc hb1c hBc hDc hMUc => by
          have hdisj_p0 : StackDisjoint mode (if mode = 0 then base else cut) (if mode = 0 then cut else stop) (sp + 1) frs' :=
            stackDisjoint_child hsp hfrs_lt hfrs_sp hdisj_p
              (by rcases hmode with rfl|rfl <;> simp [cut] <;> omega)
              (by rcases hmode with rfl|rfl <;> simp [cut] <;> omega)
              (by rcases hmode with rfl|rfl <;> simp [cut])
              (by rcases hmode with rfl|rfl <;> simp [cut])
              (by have := dlay.hkN; unfold FP_N at this; rcases hmode with rfl|rfl <;> simp [cut] <;> omega)
          obtain ⟨sf0, Rf0, MUf0, Df0, rf0, hpcf0, hregsf0, hstf0, hstkf0, hmemf0, hlatf0, hinvf0, hsnapf0,
              hplof0, hphif0, hltf0, hgef0, hgsf0, hrowsf0, hdtf0, hsodf0, hbDf0, hclf0, hBf0, hDf0, hMUf0⟩ :=
            hchildP0 Rc MUc Dc ⟨rfl, rfl, rfl⟩ hmode
              (by rcases hmode with rfl|rfl <;> simp [cut] <;> omega)
              (by rcases hmode with rfl|rfl <;> simp [cut] <;> omega)
              (by rcases hmode with rfl|rfl <;> simp [cut] <;> omega) hhi_k (by omega) hdisj_p0
              hsn hlt hin hgr hrr hdz hpc_c hx1 h10 h11 h12 h13 hrg hstc hstkc hb1c hBc hDc hMUc
          exact ⟨sf0, Rf0, MUf0, Df0, 0, by simpa using rf0, hpcf0, hregsf0, hstf0, hstkf0, hmemf0, hlatf0, hinvf0, hsnapf0,
            hplof0, hphif0, hltf0, hgef0, hgsf0, hrowsf0, hdtf0, hsodf0, hbDf0, hclf0, rfl, hBf0, hDf0, hMUf0⟩)
        hchildP1 hchildP2 R MU D s trivial hsnap hlat hinv hgsR hrowsR hpc hregs hst hstk hhdr hB hD hMU
    subst hp0ex; rw [Nat.add_zero] at r1
    rcases hout1 with ⟨hpc1, hdrop1⟩ | ⟨hpc1, hx6_1, hcl0, hcl1⟩
    · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hx6f, hregsf, hstf, hstkf, hhdrf, hmemf, hlatf, hinvf, hsnapf,
          hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hcl0f, hcl1f, hBf, hDf, hMUf⟩ :=
        ih R1 MU1 D1 s1 (pow954_step_q hpow hdrop1) hsnap1 hlat1 hinv1 hgs1 hrows1 hpc1 hregs1 hst1 hstk1 hhdr1 hB1 hD1 hMU1
      have hcy : cyPass + rem' * cyPass ≤ (rem' + 1) * cyPass := by rw [Nat.succ_mul]; omega
      exact ⟨sf, Rf, MUf, Df, (r1.thenDo rf).mono hcy hcy, hpcf, hx6f, hregsf, hstf, hstkf, hhdrf,
        hmem1.trans hmemf, hlatf, hinvf, hsnapf, hplo1.trans hplof, hphi1.trans hphif,
        fun r hr => (hltf r hr).trans (hlt1 r hr), fun r hr hrk => (hgef r hr hrk).trans (hge1 r hr hrk),
        hgsf, hrowsf,
        dirtyTrack_compose_frame hdisj_p hdt1 hdtf (fun m hm hc => hbDf m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))),
        fun m hm ho => spanOrDropB_compose_le hm (hsod1 m hm ho) (hsodf m hm ho) (hbDf m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
        fun m hm hc => (hbDf m hm hc).trans (hbD1 m hm hc), hcl0f, hcl1f, hBf, hDf, hMUf⟩
    · have hcy : cyPass ≤ (rem' + 1) * cyPass := Nat.le_mul_of_pos_left cyPass (by omega)
      exact ⟨s1, R1, MU1, D1, r1.mono hcy hcy, hpc1, hx6_1, hregs1, hst1, hstk1, hhdr1, hmem1, hlat1, hinv1, hsnap1,
        hplo1, hphi1, hlt1, hge1, hgs1, hrows1, hdt1, hsod1, hbD1, hcl0, hcl1, hB1, hD1, hMU1⟩

/-- Verified Parent-Window Clean Inner Loop (`1 ≤ sp < 5`): runs up to `rem` (`fuelOfD d3`) passes
while parent `sp - 1` stays clean; if parent flips dirty, transitions ONCE to `run_sd_inner_lp_dirty`
at `fuel3Mid`, paying at most `+(fuel3Mid + 1) * cyPass`! -/
private theorem run_sd_inner_lp_clean {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R_snap R_p : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    {sp lo hi pLo pHi ret mode base stop b1 maxS rep cyP0Base nodeCapP3 deltaB : Nat} {Cg Sg bD3_pmin : ℚ}
    {cyP1At cyP2At : Nat → Nat} {frs frs' : Fin 5 → SDBoundaries}
    (hsp1 : 1 ≤ sp) (hsp : sp < 5) (hmode : mode = 0 ∨ mode = 1) (hb1_2 : 2 ≤ b1)
    (hlo_def : lo = (frs' 0).base) (hhi_def : hi = (frs' 0).stop)
    (hlo_pLo : lo ≤ pLo) (hpLo_base : pLo ≤ base) (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ maxS)
    (hmaxS_le : maxS ≤ 2 * b1) (hmaxS_144 : maxS ≤ FP_MAX_Q) (hstop_pHi : stop ≤ pHi) (hpHi_hi : pHi ≤ hi) (hhi_k : hi ≤ k)
    (hCg_ge : 1 ≤ Cg) (hCg_le : Cg ≤ p.C_gap) (hSg1 : 1 ≤ Sg) (hSg_le : Sg ≤ p.S_gap) (hCS : Cg ≤ Sg ^ 2)
    (hbd_pLo : IsParentBd (frs ⟨sp - 1, by omega⟩) pLo)
    (hbd_pHi : IsParentBd (frs ⟨sp - 1, by omega⟩) pHi)
    (hp3_prof : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ min (2 * b1 - 1) (stop - base) - (b1 - 1) →
      (∀ j < q, 0 < gsRatio j) → gsRatio 0 = 1 → (∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j) →
      (∀ j, 2 ≤ j → j < q →
        (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
          ((j * (lnGbCENat144 j + 809523) : Nat) : ℝ) / 16777216) →
      (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < q, gsLoBound q ≤ gsRatio j))
    {hb_lt : base < 2 ^ 63 ∧ (if mode = 0 then base + b1 else stop - b1) < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 5, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, if mode = 0 then base + b1 else stop - b1, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hbD3_plb : ∀ Rf : Fin k → Fin k → Int, (Matrix.of Rf).det ≠ 0 →
      PrefixSpanEqB R_p Rf pLo (by omega) → PrefixSpanEqB R_p Rf pHi (by omega) →
      bD3_pmin ≤ ((bD (gramMat Rf) base * bD (gramMat Rf) (if mode = 0 then base + b1 else stop - b1) * bD (gramMat Rf) stop : Int) : ℚ))
    (hchildP0 : ChildRunnerWin dlay p B0 R_snap sp lo hi b1 Cg Sg frs'
      (fun cmode ca cstop => cmode = mode ∧ ca = (if mode = 0 then base else if mode = 0 then base + b1 else stop - b1) ∧
        cstop = (if mode = 0 then if mode = 0 then base + b1 else stop - b1 else stop))
      (fun _ => cyP0Base) deltaB)
    (hchildP1 : ChildRunnerWin dlay p B0 R_snap sp lo hi b1 Cg Sg frs'
      (fun cmode ca cstop =>
        (mode = 0 → cmode = 1 ∧ ca = (if mode = 0 then base + b1 else stop - b1) ∧
          (if mode = 0 then base + b1 else stop - b1) + 2 ≤ cstop ∧ cstop ≤ stop) ∧
        (mode = 1 → cmode = 0 ∧ base ≤ ca ∧ ca + 2 ≤ (if mode = 0 then base + b1 else stop - b1) ∧
          cstop = (if mode = 0 then base + b1 else stop - b1)))
      cyP1At deltaB)
    (hchildP2 : ChildRunnerWin dlay p B0 R_snap sp lo hi b1 Cg Sg frs'
      (fun cmode ca cstop =>
        (mode = 0 → cmode = 1 ∧ ca = base + 1 ∧ base + 3 ≤ cstop ∧
          cstop ≤ (if mode = 0 then base + b1 else stop - b1) + 1) ∧
        (mode = 1 → cmode = 0 ∧ (if mode = 0 then base + b1 else stop - b1) - 1 ≤ ca ∧
          ca + 2 ≤ stop - 1 ∧ cstop = stop - 1))
      cyP2At deltaB) :
    let cut := if mode = 0 then base + b1 else stop - b1
    let cyPass := 220 + (75 + cyP0Base) + cyLoopSum (maxS - 1 - b1) cyP1At +
        cyLoopSum (b1 - 1) cyP2At + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3 + deltaB
    ∀ (rem : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      (954 : ℚ) ^ rem * ((bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop : Int) : ℚ) <
        (1000 : ℚ) ^ rem * bD3_pmin →
      PrefixSpanEqB R_p R pLo (by omega) → PrefixSpanEqB R_p R pHi (by omega) →
      rdW s (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 →
      F0Snap R_snap R (sp + 1) lo hi Cg p.alpha →
      SameRowLat R B0 → FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) →
      FPRegs dlay.toFPLayout s → SDStatic dlay s → HasSDStack dlay (sp + 1) frs' s →
      FrameHdr dlay sp ret mode base stop b1 cut rep s →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < hi → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        let cy := rem * cyPass + if rdW sf (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else (fuel3Mid + 1) * cyPass
        GuardedRunsLe regions s sf cy cy ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 3219) ∧
        sf.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) ∧
        FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay (sp + 1) frs' sf ∧
        FrameHdr dlay sp ret mode base stop b1 cut rep sf ∧
        MemExcept s sf (SlideRunMod dlay sp) ∧
        SameRowLat Rf B0 ∧ FPCholeskyInvGap Rf MUf Df lo Cg hi FP_P p.alpha ∧
        F0Snap R_snap Rf (sp + 1) lo hi Cg p.alpha ∧
        PrefixSpanEqB R Rf lo (by omega) ∧ PrefixSpanEqB R Rf hi hhi_k ∧
        (∀ r (hr : r < lo), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
        (∀ r (_hr : hi ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
        (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
        (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
        DirtyTrack dlay 954 1000 sp frs R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        (mode = 0 → PrimalCleanFP 9529 10000 Rf base cut ∧
          PrimalCleanFP 9529 10000 Rf (cut - 1) (base + min (2 * b1 - 1) (stop - base)) ∧
          ∀ r, 2 ≤ r → r < stop - base → DualCleanFP 9529 10000 Rf (base + if r ≤ b1 then 1 else b1) (base + r + 1)) ∧
        (mode = 1 → DualCleanFP 9529 10000 Rf cut stop ∧
          DualCleanFP 9529 10000 Rf (stop - min (2 * b1 - 1) (stop - base)) (cut + 1) ∧
          ∀ u, 2 ≤ u → u < stop - base → PrimalCleanFP 9529 10000 Rf (stop - 1 - u) (stop - if u ≤ b1 then 1 else b1)) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < hi, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < hi → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro cut cyPass rem
  induction rem with
  | zero =>
    intro R MU D s hpow hpLo_eq hpHi_eq _ _ _ hinv _ _ _ _ _ _ _ _ _ _
    exfalso
    have hlb := hbD3_plb R hinv.hdet hpLo_eq hpHi_eq
    simp only [pow_zero, one_mul] at hpow
    linarith
  | succ rem' ih =>
    intro R MU D s hpow hpLo_eq hpHi_eq hdir_p0 hsnap hlat hinv hgsR hrowsR hpc hregs hst hstk hhdr hB hD hMU
    obtain ⟨s1, R1, MU1, D1, p0Ex, r1, hregs1, hst1, hstk1, hhdr1, hmem1, hlat1, hinv1, hsnap1,
        hplo1, hphi1, hlt1, hge1, hgs1, hrows1, hdt1, hsod1, hbD1, hp0ex, hout1, hB1, hD1, hMU1⟩ :=
      run_sd_one_pass dlay p B0 R_snap hA (P0Pre := fun _ => True) (P0Post := fun _ ex => ex = 0)
        hsp hmode hb1_2 hlo_def hhi_def (by omega) hs_lo hs_hi hmaxS_le hmaxS_144 (by omega) hhi_k
        hCg_ge hCg_le hSg1 hSg_le hCS hp3_prof hfrs_lt hfrs_sp hdisj_p (fun _ h => h)
        (fun Rc MUc Dc sc _ hsn hlt hin hgr hrr hdz hpc_c hx1 h10 h11 h12 h13 hrg hstc hstkc hb1c hBc hDc hMUc => by
          have hdisj_p0 : StackDisjoint mode (if mode = 0 then base else cut) (if mode = 0 then cut else stop) (sp + 1) frs' :=
            stackDisjoint_child hsp hfrs_lt hfrs_sp hdisj_p
              (by rcases hmode with rfl|rfl <;> simp [cut] <;> omega)
              (by rcases hmode with rfl|rfl <;> simp [cut] <;> omega)
              (by rcases hmode with rfl|rfl <;> simp [cut])
              (by rcases hmode with rfl|rfl <;> simp [cut])
              (by have := dlay.hkN; unfold FP_N at this; rcases hmode with rfl|rfl <;> simp [cut] <;> omega)
          obtain ⟨sf0, Rf0, MUf0, Df0, rf0, hpcf0, hregsf0, hstf0, hstkf0, hmemf0, hlatf0, hinvf0, hsnapf0,
              hplof0, hphif0, hltf0, hgef0, hgsf0, hrowsf0, hdtf0, hsodf0, hbDf0, hclf0, hBf0, hDf0, hMUf0⟩ :=
            hchildP0 Rc MUc Dc ⟨rfl, rfl, rfl⟩ hmode
              (by rcases hmode with rfl|rfl <;> simp [cut] <;> omega)
              (by rcases hmode with rfl|rfl <;> simp [cut] <;> omega)
              (by rcases hmode with rfl|rfl <;> simp [cut] <;> omega) hhi_k (by omega) hdisj_p0
              hsn hlt hin hgr hrr hdz hpc_c hx1 h10 h11 h12 h13 hrg hstc hstkc hb1c hBc hDc hMUc
          exact ⟨sf0, Rf0, MUf0, Df0, 0, by simpa using rf0, hpcf0, hregsf0, hstf0, hstkf0, hmemf0, hlatf0, hinvf0, hsnapf0,
            hplof0, hphif0, hltf0, hgef0, hgsf0, hrowsf0, hdtf0, hsodf0, hbDf0, hclf0, rfl, hBf0, hDf0, hMUf0⟩)
        hchildP1 hchildP2 R MU D s trivial hsnap hlat hinv hgsR hrowsR hpc hregs hst hstk hhdr hB hD hMU
    subst hp0ex; rw [Nat.add_zero] at r1
    rcases hout1 with ⟨hpc1, hdrop1⟩ | ⟨hpc1, hx6_1, hcl0, hcl1⟩
    · by_cases hdir_p1 : rdW s1 (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0
      · have htr1 := (hdt1 ⟨sp - 1, by omega⟩ (by dsimp; omega)).2 hdir_p0
        have hpLo_1 : PrefixSpanEqB R_p R1 pLo (by omega) := by
          rcases htr1 with ⟨_, hsp_all⟩ | ⟨hd1, _⟩
          · exact hpLo_eq.trans (hsp_all pLo (by omega) hbd_pLo).2
          · exact absurd hdir_p1 (by rw [hd1]; decide)
        have hpHi_1 : PrefixSpanEqB R_p R1 pHi (by omega) := by
          rcases htr1 with ⟨_, hsp_all⟩ | ⟨hd1, _⟩
          · exact hpHi_eq.trans (hsp_all pHi (by omega) hbd_pHi).2
          · exact absurd hdir_p1 (by rw [hd1]; decide)
        obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hx6f, hregsf, hstf, hstkf, hhdrf, hmemf, hlatf, hinvf, hsnapf,
            hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hcl0f, hcl1f, hBf, hDf, hMUf⟩ :=
          ih R1 MU1 D1 s1 (pow954_step_q hpow hdrop1) hpLo_1 hpHi_1 hdir_p1 hsnap1 hlat1 hinv1 hgs1 hrows1 hpc1 hregs1 hst1 hstk1 hhdr1 hB1 hD1 hMU1
        have hcy : cyPass + (rem' * cyPass + if rdW sf (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else (fuel3Mid + 1) * cyPass) ≤
            (rem' + 1) * cyPass + if rdW sf (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else (fuel3Mid + 1) * cyPass := by
          have hle : cyPass + rem' * cyPass = (rem' + 1) * cyPass := by rw [Nat.succ_mul, Nat.add_comm]
          omega
        exact ⟨sf, Rf, MUf, Df, (r1.thenDo rf).mono hcy hcy, hpcf, hx6f, hregsf, hstf, hstkf, hhdrf,
          hmem1.trans hmemf, hlatf, hinvf, hsnapf, hplo1.trans hplof, hphi1.trans hphif,
          fun r hr => (hltf r hr).trans (hlt1 r hr), fun r hr hrk => (hgef r hr hrk).trans (hge1 r hr hrk),
          hgsf, hrowsf,
          dirtyTrack_compose_frame hdisj_p hdt1 hdtf (fun m hm hc => hbDf m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))),
          fun m hm ho => spanOrDropB_compose_le hm (hsod1 m hm ho) (hsodf m hm ho) (hbDf m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
          fun m hm hc => (hbDf m hm hc).trans (hbD1 m hm hc), hcl0f, hcl1f, hBf, hDf, hMUf⟩
      · -- Parent `sp - 1` flipped dirty (`hdir_p1`)! Transition ONCE to `run_sd_inner_lp_dirty` at `fuel3Mid`!
        obtain ⟨bD3_min, hpow_mid, hbD3_lb⟩ :=
          f0Snap_bD3_mid_bound (by omega : 0 < sp + 1)
            (⟨by omega, by omega⟩ : lo ≤ base ∧ base ≤ hi)
            (⟨by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega, by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega⟩ : lo ≤ cut ∧ cut ≤ hi)
            (⟨by omega, by omega⟩ : lo ≤ stop ∧ stop ≤ hi) hhi_k hsnap1 hinv1
        obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hx6f, hregsf, hstf, hstkf, hhdrf, hmemf, hlatf, hinvf, hsnapf,
            hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hcl0f, hcl1f, hBf, hDf, hMUf⟩ :=
          run_sd_inner_lp_dirty dlay p B0 R_snap hA hsp1 hsp hmode hb1_2 hlo_def hhi_def
            (by omega) hs_lo hs_hi hmaxS_le hmaxS_144 (by omega) hhi_k hCg_ge hCg_le hSg1 hSg_le hCS
            hp3_prof hfrs_lt hfrs_sp hdisj_p hbD3_lb hchildP0 hchildP1 hchildP2
            fuel3Mid R1 MU1 D1 s1 hpow_mid hsnap1 hlat1 hinv1 hgs1 hrows1 hpc1 hregs1 hst1 hstk1 hhdr1 hB1 hD1 hMU1
        have hdir_p1_eq1 : rdW s1 (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 1 := by
          rcases (hdt1 ⟨sp - 1, by omega⟩ (by dsimp; omega)).2 hdir_p0 with ⟨hz, _⟩ | ⟨hd1, _⟩
          · exact absurd hz hdir_p1
          · exact hd1
        have hdir_pf_ne0 : rdW sf (dlay.frameDirty (sp - 1)) ≠ BitVec.ofNat 64 0 := by
          rw [(hdtf ⟨sp - 1, by omega⟩ (by dsimp; omega)).1 hdir_p1_eq1]; decide
        have hcy : cyPass + fuel3Mid * cyPass ≤
            (rem' + 1) * cyPass + if rdW sf (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else (fuel3Mid + 1) * cyPass := by
          rw [ite_eq_right hdir_pf_ne0]
          have hle : cyPass + fuel3Mid * cyPass = (fuel3Mid + 1) * cyPass := by rw [Nat.succ_mul, Nat.add_comm]
          rw [hle]; exact Nat.le_add_left _ _
        exact ⟨sf, Rf, MUf, Df, (r1.thenDo rf).mono hcy hcy, hpcf, hx6f, hregsf, hstf, hstkf, hhdrf,
          hmem1.trans hmemf, hlatf, hinvf, hsnapf, hplo1.trans hplof, hphi1.trans hphif,
          fun r hr => (hltf r hr).trans (hlt1 r hr), fun r hr hrk => (hgef r hr hrk).trans (hge1 r hr hrk),
          hgsf, hrowsf,
          dirtyTrack_compose_frame hdisj_p hdt1 hdtf (fun m hm hc => hbDf m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))),
          fun m hm ho => spanOrDropB_compose_le hm (hsod1 m hm ho) (hsodf m hm ho) (hbDf m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
          fun m hm hc => (hbDf m hm hc).trans (hbD1 m hm hc), hcl0f, hcl1f, hBf, hDf, hMUf⟩
    · have hcy : cyPass ≤ (rem' + 1) * cyPass + if rdW s1 (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else (fuel3Mid + 1) * cyPass := by
        have h1 : cyPass ≤ (rem' + 1) * cyPass := Nat.le_mul_of_pos_left cyPass (by omega)
        omega
      exact ⟨s1, R1, MU1, D1, r1.mono hcy hcy, hpc1, hx6_1, hregs1, hst1, hstk1, hhdr1, hmem1, hlat1, hinv1, hsnap1,
        hplo1, hphi1, hlt1, hge1, hgs1, hrows1, hdt1, hsod1, hbD1, hcl0, hcl1, hB1, hD1, hMU1⟩

/-- Verified Top-Level Inner Loop (`sp = 0, rep = 0, lo = base, hi = stop`), supporting
cross-pass `P0` amortization (`cyP0Unit` / `rem1_cur` telescopes `(rem1_cur - rem1_next) + rem1_next = rem1_cur`!). -/
private theorem run_sd_inner_lp_top {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R_snap : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    {ret mode base stop b1 maxS cyP0Base cyP0Unit nodeCapP3 deltaB : Nat} {Cg Sg bD3_min bD_edge_min : ℚ}
    {cyP1At cyP2At : Nat → Nat} {frs frs' : Fin 5 → SDBoundaries}
    (hmode : mode = 0 ∨ mode = 1) (hb1_2 : 2 ≤ b1)
    (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ maxS) (hmaxS_le : maxS ≤ 2 * b1)
    (hmaxS_144 : maxS ≤ FP_MAX_Q) (hstop_k : stop ≤ k)
    (hCg_ge : 1 ≤ Cg) (hCg_le : Cg ≤ p.C_gap) (hSg1 : 1 ≤ Sg) (hSg_le : Sg ≤ p.S_gap) (hCS : Cg ≤ Sg ^ 2)
    (hp3_prof : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ min (2 * b1 - 1) (stop - base) - (b1 - 1) →
      (∀ j < q, 0 < gsRatio j) → gsRatio 0 = 1 → (∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j) →
      (∀ j, 2 ≤ j → j < q →
        (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
          ((j * (lnGbCENat144 j + 809523) : Nat) : ℝ) / 16777216) →
      (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < q, gsLoBound q ≤ gsRatio j))
    {hb_lt : base < 2 ^ 63 ∧ (if mode = 0 then base + b1 else stop - b1) < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_sp : frs' 0 = ⟨base, if mode = 0 then base + b1 else stop - b1, stop, hb_lt⟩)
    (hbD3_lb : ∀ Rf : Fin k → Fin k → Int, (Matrix.of Rf).det ≠ 0 →
      PrefixSpanEqB R_snap Rf base (by omega) → PrefixSpanEqB R_snap Rf stop hstop_k →
      bD3_min ≤ ((bD (gramMat Rf) base * bD (gramMat Rf) (if mode = 0 then base + b1 else stop - b1) * bD (gramMat Rf) stop : Int) : ℚ))
    (hchildP0_at : ∀ (rem1_cur : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) {s : State},
      let cut := if mode = 0 then base + b1 else stop - b1
      let p0a := if mode = 0 then base else cut
      let p0stop := if mode = 0 then cut else stop
      (0 < cyP0Unit → (954 : ℚ) ^ rem1_cur * (bD (gramMat R) (if mode = 0 then base + 1 else stop - 1) : ℚ) < (1000 : ℚ) ^ rem1_cur * bD_edge_min) →
      F0Snap R_snap R 1 base stop Cg p.alpha →
      SameRowLat R B0 → FPCholeskyInvGap R MU D base Cg stop FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      rdW s (dlay.frameDirty 0) = BitVec.ofNat 64 0 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run) →
      s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 3135) →
      s.getReg .x10 = BitVec.ofNat 64 mode →
      s.getReg .x11 = BitVec.ofNat 64 p0a →
      s.getReg .x12 = BitVec.ofNat 64 p0stop →
      s.getReg .x13 = BitVec.ofNat 64 1 →
      FPRegs dlay.toFPLayout s → SDStatic dlay s → HasSDStack dlay 1 frs' s →
      rdW s (dlay.frameAddr 0 + 32) = BitVec.ofNat 64 b1 →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < stop, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < stop → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (rem1_next : Nat),
        rem1_next ≤ rem1_cur ∧
        (0 < cyP0Unit → (954 : ℚ) ^ rem1_next * (bD (gramMat Rf) (if mode = 0 then base + 1 else stop - 1) : ℚ) < (1000 : ℚ) ^ rem1_next * bD_edge_min) ∧
        let cy := cyP0Base + (rem1_cur - rem1_next) * cyP0Unit + if rdW sf (dlay.frameDirty 0) = BitVec.ofNat 64 0 then 0 else deltaB
        GuardedRunsLe regions s sf cy cy ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 3135) ∧
        FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 1 frs' sf ∧
        MemExcept s sf (SlideRunMod dlay 1) ∧
        SameRowLat Rf B0 ∧ FPCholeskyInvGap Rf MUf Df base Cg stop FP_P p.alpha ∧
        F0Snap R_snap Rf 1 base stop Cg p.alpha ∧
        PrefixSpanEqB R Rf base (by omega) ∧ PrefixSpanEqB R Rf stop hstop_k ∧
        (∀ r (hr : r < base), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
        (∀ r (_hr : stop ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
        (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
        (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
        DirtyTrack dlay 954 1000 1 frs' R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ p0a ∨ p0stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ p0a ∨ p0stop ≤ m ∨ m = if mode = 0 then p0a + 1 else p0stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        (rdW sf (dlay.frameDirty 0) = BitVec.ofNat 64 0 →
          (mode = 0 → PrimalCleanFP 9529 10000 Rf p0a p0stop) ∧
          (mode = 1 → DualCleanFP 9529 10000 Rf p0a p0stop)) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < stop, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < stop → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j))
    (hchildP1 : ChildRunnerWin dlay p B0 R_snap 0 base stop b1 Cg Sg frs'
      (fun cmode ca cstop =>
        (mode = 0 → cmode = 1 ∧ ca = (if mode = 0 then base + b1 else stop - b1) ∧
          (if mode = 0 then base + b1 else stop - b1) + 2 ≤ cstop ∧ cstop ≤ stop) ∧
        (mode = 1 → cmode = 0 ∧ base ≤ ca ∧ ca + 2 ≤ (if mode = 0 then base + b1 else stop - b1) ∧
          cstop = (if mode = 0 then base + b1 else stop - b1)))
      cyP1At deltaB)
    (hchildP2 : ChildRunnerWin dlay p B0 R_snap 0 base stop b1 Cg Sg frs'
      (fun cmode ca cstop =>
        (mode = 0 → cmode = 1 ∧ ca = base + 1 ∧ base + 3 ≤ cstop ∧
          cstop ≤ (if mode = 0 then base + b1 else stop - b1) + 1) ∧
        (mode = 1 → cmode = 0 ∧ (if mode = 0 then base + b1 else stop - b1) - 1 ≤ ca ∧
          ca + 2 ≤ stop - 1 ∧ cstop = stop - 1))
      cyP2At deltaB) :
    let cut := if mode = 0 then base + b1 else stop - b1
    let cyPass := 220 + (75 + cyP0Base) + cyLoopSum (maxS - 1 - b1) cyP1At +
        cyLoopSum (b1 - 1) cyP2At + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3 + deltaB
    ∀ (rem3 rem1_cur : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      (954 : ℚ) ^ rem3 * ((bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop : Int) : ℚ) <
        (1000 : ℚ) ^ rem3 * bD3_min →
      (0 < cyP0Unit → (954 : ℚ) ^ rem1_cur * (bD (gramMat R) (if mode = 0 then base + 1 else stop - 1) : ℚ) < (1000 : ℚ) ^ rem1_cur * bD_edge_min) →
      F0Snap R_snap R 1 base stop Cg p.alpha →
      SameRowLat R B0 → FPCholeskyInvGap R MU D base Cg stop FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) →
      FPRegs dlay.toFPLayout s → SDStatic dlay s → HasSDStack dlay 1 frs' s →
      FrameHdr dlay 0 ret mode base stop b1 cut 0 s →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < stop, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < stop → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf (rem3 * cyPass + rem1_cur * cyP0Unit) (rem3 * cyPass + rem1_cur * cyP0Unit) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 3219) ∧
        sf.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr 0) ∧
        FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 1 frs' sf ∧
        FrameHdr dlay 0 ret mode base stop b1 cut 0 sf ∧
        MemExcept s sf (SlideRunMod dlay 0) ∧
        SameRowLat Rf B0 ∧ FPCholeskyInvGap Rf MUf Df base Cg stop FP_P p.alpha ∧
        F0Snap R_snap Rf 1 base stop Cg p.alpha ∧
        PrefixSpanEqB R Rf base (by omega) ∧ PrefixSpanEqB R Rf stop hstop_k ∧
        (∀ r (hr : r < base), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
        (∀ r (_hr : stop ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
        (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
        (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        (mode = 0 → PrimalCleanFP 9529 10000 Rf base cut ∧
          PrimalCleanFP 9529 10000 Rf (cut - 1) (base + min (2 * b1 - 1) (stop - base)) ∧
          ∀ r, 2 ≤ r → r < stop - base → DualCleanFP 9529 10000 Rf (base + if r ≤ b1 then 1 else b1) (base + r + 1)) ∧
        (mode = 1 → DualCleanFP 9529 10000 Rf cut stop ∧
          DualCleanFP 9529 10000 Rf (stop - min (2 * b1 - 1) (stop - base)) (cut + 1) ∧
          ∀ u, 2 ≤ u → u < stop - base → PrimalCleanFP 9529 10000 Rf (stop - 1 - u) (stop - if u ≤ b1 then 1 else b1)) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < stop, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < stop → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro cut cyPass rem3
  have hlo_def : base = (frs' 0).base := by rw [hfrs_sp]
  have hhi_def : stop = (frs' 0).stop := by rw [hfrs_sp]
  have hdisj0 : StackDisjoint mode base stop 0 frs := fun _ h => absurd h (Nat.not_lt_zero _)
  induction rem3 with
  | zero =>
    intro _ R MU D s hpow _ hsnap _ hinv _ _ _ _ _ _ _ _ _ _
    exfalso
    have hlb := hbD3_lb R hinv.hdet hsnap.hpref_lo hsnap.hpref_hi
    simp only [pow_zero, one_mul] at hpow
    linarith
  | succ rem3' ih =>
    intro rem1_cur R MU D s hpow3 hpow1 hsnap hlat hinv hgsR hrowsR hpc hregs hst hstk hhdr hB hD hMU
    let P0P : (Fin k → Fin k → Int) → Nat → Prop := fun R1 ex =>
      ∃ rem1_next ≤ rem1_cur, ex = (rem1_cur - rem1_next) * cyP0Unit ∧
        (0 < cyP0Unit → (954 : ℚ) ^ rem1_next * (bD (gramMat R1) (if mode = 0 then base + 1 else stop - 1) : ℚ) < (1000 : ℚ) ^ rem1_next * bD_edge_min)
    obtain ⟨s1, R1, MU1, D1, p0Ex, r1, hregs1, hst1, hstk1, hhdr1, hmem1, hlat1, hinv1, hsnap1,
        hplo1, hphi1, hlt1, hge1, hgs1, hrows1, _, _, hbD1, hp0post1, hout1, hB1, hD1, hMU1⟩ :=
      run_sd_one_pass dlay p B0 R_snap hA (sp := 0) (lo := base) (hi := stop) (rep := 0) (frs := frs) (frs' := frs')
        (P0Pre := fun Rc => 0 < cyP0Unit → (954 : ℚ) ^ rem1_cur * (bD (gramMat Rc) (if mode = 0 then base + 1 else stop - 1) : ℚ) < (1000 : ℚ) ^ rem1_cur * bD_edge_min)
        (P0Post := P0P) (by decide) hmode hb1_2 hlo_def hhi_def le_rfl hs_lo hs_hi hmaxS_le hmaxS_144 le_rfl hstop_k
        hCg_ge hCg_le hSg1 hSg_le hCS hp3_prof (fun _ h => absurd h (Nat.not_lt_zero _)) hfrs_sp hdisj0
        (fun hle ⟨rn, hrn, hex, hbd⟩ => ⟨rn, hrn, hex, fun hp => pow954_mono_q (hbd hp) hle⟩)
        (fun Rc MUc Dc sc hpow_c hsn hlt hin hgr hrr hdz hpc_c hx1 h10 h11 h12 h13 hrg hstc hstkc hb1c hBc hDc hMUc => by
          obtain ⟨sf0, Rf0, MUf0, Df0, rn, hrn, hbdn, rf0, hpcf0, hregsf0, hstf0, hstkf0, hmemf0, hlatf0, hinvf0, hsnapf0,
              hplof0, hphif0, hltf0, hgef0, hgsf0, hrowsf0, hdtf0, hsodf0, hbDf0, hclf0, hBf0, hDf0, hMUf0⟩ :=
            hchildP0_at rem1_cur Rc MUc Dc hpow_c hsn hlt hin hgr hrr hdz hpc_c hx1 h10 h11 h12 h13 hrg hstc hstkc (hb1c rfl) hBc hDc hMUc
          exact ⟨sf0, Rf0, MUf0, Df0, (rem1_cur - rn) * cyP0Unit, rf0, hpcf0, hregsf0, hstf0, hstkf0, hmemf0,
            hlatf0, hinvf0, hsnapf0, hplof0, hphif0, hltf0, hgef0, hgsf0, hrowsf0, hdtf0, hsodf0, hbDf0, hclf0,
            ⟨rn, hrn, rfl, hbdn⟩, hBf0, hDf0, hMUf0⟩)
        hchildP1 hchildP2 R MU D s hpow1 hsnap hlat hinv hgsR hrowsR hpc hregs hst hstk hhdr hB hD hMU
    obtain ⟨rem1_next, hrem1_le, rfl, hpow1_next⟩ := hp0post1
    rcases hout1 with ⟨hpc1, hdrop1⟩ | ⟨hpc1, hx6_1, hcl0, hcl1⟩
    · obtain ⟨sf, Rf, MUf, Df, rf, hpcf, hx6f, hregsf, hstf, hstkf, hhdrf, hmemf, hlatf, hinvf, hsnapf,
          hplof, hphif, hltf, hgef, hgsf, hrowsf, hbDf, hcl0f, hcl1f, hBf, hDf, hMUf⟩ :=
        ih rem1_next R1 MU1 D1 s1 (pow954_step_q hpow3 hdrop1) hpow1_next hsnap1 hlat1 hinv1 hgs1 hrows1 hpc1 hregs1 hst1 hstk1 hhdr1 hB1 hD1 hMU1
      have htel : (rem1_cur - rem1_next) * cyP0Unit + rem1_next * cyP0Unit = rem1_cur * cyP0Unit := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hrem1_le]
      have hcy : (cyPass + (rem1_cur - rem1_next) * cyP0Unit) + (rem3' * cyPass + rem1_next * cyP0Unit) ≤
          (rem3' + 1) * cyPass + rem1_cur * cyP0Unit := by rw [Nat.succ_mul]; omega
      exact ⟨sf, Rf, MUf, Df, (r1.thenDo rf).mono hcy hcy, hpcf, hx6f, hregsf, hstf, hstkf, hhdrf,
        hmem1.trans hmemf, hlatf, hinvf, hsnapf, hplo1.trans hplof, hphi1.trans hphif,
        fun r hr => (hltf r hr).trans (hlt1 r hr), fun r hr hrk => (hgef r hr hrk).trans (hge1 r hr hrk),
        hgsf, hrowsf, fun m hm hc => (hbDf m hm hc).trans (hbD1 m hm hc), hcl0f, hcl1f, hBf, hDf, hMUf⟩
    · have hsub_le : (rem1_cur - rem1_next) * cyP0Unit ≤ rem1_cur * cyP0Unit := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have hcy : cyPass + (rem1_cur - rem1_next) * cyP0Unit ≤ (rem3' + 1) * cyPass + rem1_cur * cyP0Unit := by
        have h1 : cyPass ≤ (rem3' + 1) * cyPass := Nat.le_mul_of_pos_left cyPass (by omega)
        omega
      exact ⟨s1, R1, MU1, D1, r1.mono hcy hcy, hpc1, hx6_1, hregs1, hst1, hstk1, hhdr1, hmem1, hlat1, hinv1, hsnap1,
        hplo1, hphi1, hlt1, hge1, hgs1, hrows1, hbD1, hcl0, hcl1, hB1, hD1, hMU1⟩

/-- Unified Verified Tail (`3219..3312 → lbl_sd_after_final = 3313`): runs Tail-Trim + Final
for BOTH `mode ∈ {0, 1}` and BOTH `rep ∈ {0, 1}`, parameterized by `sCap` (`stop - base ≤ sCap`)
and `nodeCapFinal`! -/
theorem run_sd_tail {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R_snap : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    {sp lo hi ret mode base stop b1 pbCap sCap rep nodeCapFinal : Nat} {Cg Sg : ℚ}
    {frs frs' : Fin 5 → SDBoundaries}
    (hsp : sp < 5) (hmode : mode = 0 ∨ mode = 1) (hrep : rep = 0 ∨ rep = 1)
    (hsp_rep0 : rep = 0 → sp = 0) (hrep1_sp : rep = 1 → 1 ≤ sp)
    (htrim_ce : rep = 0 → checkTrimCE b1 (stop - base) = true)
    (hlo_def : lo = (frs' 0).base) (hhi_def : hi = (frs' 0).stop)
    (hb1_2 : 2 ≤ b1) (hb1_144 : b1 ≤ 144) (hpb_lo : b1 < pbCap) (hpb_hi : pbCap ≤ 2 * b1 - 1)
    (hlo_base : lo ≤ base) (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ sCap) (hsCap_le : sCap ≤ 2 * b1)
    (hsCap_144 : sCap ≤ 160) (hstop_hi : stop ≤ hi) (hhi_k : hi ≤ k)
    (hCg_ge : 1 ≤ Cg) (hCg_le : Cg ≤ p.C_gap) (hSg1 : 1 ≤ Sg) (hSg_le : Sg ≤ p.S_gap) (hCS : Cg ≤ Sg ^ 2)
    (hcert : ∀ (s' : Nat) (gsRatio : Nat → ℝ), b1 < s' → s' ≤ sCap → (∀ u < s', 0 < gsRatio u) →
      SlideDualProfile160Base s' b1 pbCap 6059441 809523 (fun j => Real.log (gsRatio j)) →
      ChernoffProfileProvider s' nodeCapFinal gsRatio ∧ (∀ j < s', gsLoBound s' ≤ gsRatio j))
    {hb_lt : base < 2 ^ 63 ∧ (if mode = 0 then base + b1 else stop - b1) < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 5, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, if mode = 0 then base + b1 else stop - b1, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (R1 : Fin k → Fin k → Int) (MU1 : Nat → Nat → Int) (D1 : Nat → Int) (s1 : State)
    (hsnap1 : F0Snap R_snap R1 (sp + 1) lo hi Cg p.alpha)
    (hlat1 : SameRowLat R1 B0) (hinv1 : FPCholeskyInvGap R1 MU1 D1 lo Cg hi FP_P p.alpha)
    (hgs1 : ∀ r (hr : r < k), gsSqQ R1 r hr ≤ p.M_sq_0)
    (hrows1 : ∀ r (hr : r < k), rowSqQ R1 r hr ≤ p.S1 ^ 2)
    (hpc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 3219))
    (hx6_1 : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp))
    (hregs1 : FPRegs dlay.toFPLayout s1) (hst1 : SDStatic dlay s1) (hstk1 : HasSDStack dlay (sp + 1) frs' s1)
    (hhdr1 : FrameHdr dlay sp ret mode base stop b1 (if mode = 0 then base + b1 else stop - b1) rep s1)
    (hcl0_1 : mode = 0 → PrimalCleanFP 9529 10000 R1 base (base + b1) ∧
      PrimalCleanFP 9529 10000 R1 (base + b1 - 1) (base + min (2 * b1 - 1) (stop - base)) ∧
      ∀ r, 2 ≤ r → r < stop - base → DualCleanFP 9529 10000 R1 (base + if r ≤ b1 then 1 else b1) (base + r + 1))
    (hcl1_1 : mode = 1 → DualCleanFP 9529 10000 R1 (stop - b1) stop ∧
      DualCleanFP 9529 10000 R1 (stop - min (2 * b1 - 1) (stop - base)) (stop - b1 + 1) ∧
      ∀ u, 2 ≤ u → u < stop - base → PrimalCleanFP 9529 10000 R1 (stop - 1 - u) (stop - if u ≤ b1 then 1 else b1))
    (hB1 : ∀ r c (hr : r < k) (hc : c < k), getS s1 (dlay.bAddr r c) FP_L_B = R1 ⟨r, hr⟩ ⟨c, hc⟩)
    (hD1 : ∀ j < hi, getS s1 (dlay.dAddr j) FP_L_W = D1 j)
    (hMU1 : ∀ i j, i < hi → j < i → getS s1 (dlay.muAddr i j) FP_L_MU = MU1 i j) :
    let cut := if mode = 0 then base + b1 else stop - b1
    ∃ (sa : State) (passed : Bool) (R2 : Fin k → Fin k → Int) (MU2 : Nat → Nat → Int) (D2 : Nat → Int),
      GuardedRunsLe regions s1 sa (1 + cySDTail k sCap maxSwaps BuP BuD nodeCapFinal) (1 + cySDTail k sCap maxSwaps BuP BuD nodeCapFinal) ∧
      sa.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_after_final) ∧
      sa.getReg .x10 = BitVec.ofNat 64 (if passed then 1 else 0) ∧
      FPRegs dlay.toFPLayout sa ∧ SDStatic dlay sa ∧ HasSDStack dlay (sp + 1) frs' sa ∧
      FrameHdr dlay sp ret mode base stop b1 cut rep sa ∧
      MemExcept s1 sa (SlideRunMod dlay sp) ∧
      SameRowLat R2 B0 ∧ FPCholeskyInvGap R2 MU2 D2 lo Cg hi FP_P p.alpha ∧
      F0Snap R_snap R2 (sp + 1) lo hi Cg p.alpha ∧
      PrefixSpanEqB R1 R2 lo (by omega) ∧ PrefixSpanEqB R1 R2 hi hhi_k ∧
      (∀ r (hr : r < lo), R2 ⟨r, by omega⟩ = R1 ⟨r, by omega⟩) ∧
      (∀ r (_hr : hi ≤ r) (hrk : r < k), R2 ⟨r, hrk⟩ = R1 ⟨r, hrk⟩) ∧
      (∀ r (hr : r < k), gsSqQ R2 r hr ≤ p.M_sq_0) ∧
      (∀ r (hr : r < k), rowSqQ R2 r hr ≤ p.S1 ^ 2) ∧
      DirtyTrack dlay 954 1000 sp frs R1 R2 s1 sa ∧
      (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R1 R2 m hm) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat R2) m ≤ bD (gramMat R1) m) ∧
      (rep = 1 → passed = false → (mode = 0 → PrimalCleanFP 9529 10000 R2 base stop) ∧ (mode = 1 → DualCleanFP 9529 10000 R2 base stop)) ∧
      (rep = 1 → passed = true → (1000 : Int) * bD (gramMat R2) (if mode = 0 then base + 1 else stop - 1) <
        (954 : Int) * bD (gramMat R1) (if mode = 0 then base + 1 else stop - 1)) ∧
      (rep = 0 → mode = 0 → PrimalBlockCE R1 R2 base stop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sa (dlay.bAddr r c) FP_L_B = R2 ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < hi, getS sa (dlay.dAddr j) FP_L_W = D2 j) ∧
      (∀ i j, i < hi → j < i → getS sa (dlay.muAddr i j) FP_L_MU = MU2 i j) := by
  intro cut
  have hdb_lt := dlay.db_lt_pow64
  have hf_8r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 1 < 82 by omega)
  have hf_16r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 2 < 82 by omega)
  have hf_24r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 3 < 82 by omega)
  have hf_56w := dlay.dbHdr82_ok.word (show 32 + 10 * sp + 7 < 82 by omega)
  have hf_56r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 7 < 82 by omega)
  have ha8 : dlay.db + 8 * (32 + 10 * sp + 1) = dlay.frameAddr sp + 8 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  rw [ha8] at hf_8r; rw [ha16] at hf_16r; rw [ha24] at hf_24r; rw [ha56] at hf_56w hf_56r
  obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_ld_ex (idx := 3219) (addr := dlay.frameAddr sp + 8) (by omega) hpc1 dec_3219
    (by rw [hx6_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
  have hx7_2v : s2.getReg .x7 = BitVec.ofNat 64 mode := by rw [hx7_2, hhdr1.hmode]
  have hx6_2 : s2.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr2 .x6 (by decide)).trans hx6_1
  have hregs2 : FPRegs dlay.toFPLayout s2 := FPRegs.of_sregs (fun r hr =>
    hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs1
  have hchain1 := f0Snap_chain_k_sr (sp := sp + 1) ⟨fun h => by omega, fun _ => trivial⟩ (by omega) hhi_k hsnap1 hinv1
  have hD_err1 := hA.hD_err R1 MU1 D1 lo hi Cg hCg_le hlat1 hinv1 hchain1
  rcases hmode with rfl | rfl
  · -- PRIMAL (`mode = 0`)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bne_ex (regions := regions) (idx := 3220) (target := 3221) (by omega) hpc2 dec_3220
      (Or.inr ⟨by rw [hx7_2v, getReg_x0], rfl⟩)
    obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (idx := 3221) (addr := dlay.frameAddr sp + 24) (by omega) hpc3 dec_3221
      (by rw [(hr3 .x6).trans hx6_2, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 3222) (addr := dlay.frameAddr sp + 56) (by omega) hpc4 dec_3222
      (by rw [hr4 .x6 (by decide), (hr3 .x6).trans hx6_2, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
    have hm4_1 : s4.mem = s1.mem := hm4.trans (hm3.trans hm2)
    have hmem_1_5 : MemExcept s1 s5 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by rw [hsd5_ne a ha hne, rdW_of_mem_eq hm4_1]
    have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 r).trans ((hr4 r hne).trans (hr3 r))) hregs2
    have hhdr5 : FrameHdr dlay sp ret 0 base stop b1 cut rep s5 := by
      have hk : ∀ off < 56, rdW s5 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
        hmem_1_5 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
      exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
             (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
             (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
    have hsp5 : rdW s5 (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) :=
      (hmem_1_5 _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans hstk1.hsp_w
    obtain ⟨s6, trimStop, r6, htlo, hthi, hregs6, hmem6, h56_6, htr6, hout6⟩ :=
      run_sd_trim_p dlay hinv1.hdet hsp (by dsimp [cut]; omega) hstop_hi hhi_k hA.hLW_pos hA.hLW_lt hD_err1
        (stop - cut) s5 (by dsimp [cut]; omega) hpc5 hregs5 hsp5 hhdr5
        (by rw [hsd5_eq, hx28_4, rdW_of_mem_eq (hm3.trans hm2), hhdr1.hstop, show cut + (stop - cut) = stop by dsimp [cut]; omega])
        (fun j hj => (getS_congr fun l hl => hmem_1_5 _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega)
          (fun heq => not_trimMod_dAddr dlay (sp := sp) (by omega) hl (Or.inr (Or.inr heq)))).trans (hD1 j hj))
    have hmem_1_6 : MemExcept s1 s6 (TrimMod dlay sp) := (hmem_1_5.mono fun _ h => Or.inr (Or.inr h)).trans hmem6
    have hmem_1_6_sr : MemExcept s1 s6 (SlideRunMod dlay sp) := hmem_1_6.mono fun _ => trimMod_to_slideRunMod dlay hsp
    have hst6 : SDStatic dlay s6 := sdStatic_of_loopMod hst1 (hmem_1_6_sr.mono fun _ => slideRunMod_to_sdLoopMod dlay)
    have hstk6 : HasSDStack dlay (sp + 1) frs' s6 := by
      have hk : ∀ a, dlay.db ≤ a → a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s6 a = rdW s1 a := fun a hge hne ha =>
        hmem_1_6 a ha (not_trimMod_db_ne56 dlay hge hne)
      exact ⟨hstk1.hsp_le, (hk _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk1.hsp_w,
        fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hbase sl hsl),
        fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hstop sl hsl),
        fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hcut sl hsl)⟩
    have hhdr6 : FrameHdr dlay sp ret 0 base stop b1 cut rep s6 := by
      have hk : ∀ off < 56, rdW s6 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
        hmem_1_6 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega))
      exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
             (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
             (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
    have hdt_1_6 : DirtyTrack dlay 954 1000 sp frs R1 R1 s1 s6 := fun sl _ => by
      have heq := hmem_1_6 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
        (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega))
      exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩
    have hB6 : ∀ r c (hr : r < k) (hc : c < k), getS s6 (dlay.bAddr r c) FP_L_B = R1 ⟨r, hr⟩ ⟨c, hc⟩ := fun r c hr hc =>
      (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (not_trimMod_bAddr dlay hr hc hl)).trans (hB1 r c hr hc)
    have hD6 : ∀ j < hi, getS s6 (dlay.dAddr j) FP_L_W = D1 j := fun j hj =>
      (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega) (not_trimMod_dAddr dlay (by omega) hl)).trans (hD1 j hj)
    have hMU6 : ∀ i j, i < hi → j < i → getS s6 (dlay.muAddr i j) FP_L_MU = MU1 i j := fun i j hi_lt hij =>
      (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.muAddr_ok (by omega : i < k) hij).lt_pow64; omega) (not_trimMod_muAddr dlay (by omega) hij hl)).trans (hMU1 i j hi_lt hij)
    have htrim_stop : ∀ j, trimStop ≤ j → j < stop → (9989 / 10000 : ℝ) * gsSqR R1 base ≤ gsSqR R1 j := fun j h1 h2 =>
      htr6 j h1 (by dsimp [cut] at *; omega)
    have hcy_trim : 3 + (35 + (stop - cut) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ≤ cySDTrim sCap := by
      unfold cySDTrim; rw [← Nat.add_assoc]; exact Nat.add_le_add (by decide : 3 + 35 ≤ 40) (Nat.mul_le_mul_right _ (by dsimp [cut]; omega))
    rcases hout6 with ⟨rfl, hpc6_cl⟩ | ⟨hgt_cut, hpc6_fin, hgs_trim⟩
    · obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_li_nat_ex (regions := regions) (idx := 3312) (rd := .x10) (rd_nat := 0) (by omega) hpc6_cl dec_3312 (by decide) (by decide) (by decide)
      have hrun_1_7 := (((((GuardedRunsLe.of_exact r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo (GuardedRunsLe.of_exact r7)
      exact ⟨s7, false, R1, MU1, D1, hrun_1_7.mono (by unfold cySDTail; omega) (by unfold cySDTail; omega),
        hpc7, hx10_7, FPRegs.of_sregs (fun r hr => hr7 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs6,
        sdStatic_of_mem_eq hst6 hm7, hasSDStack_of_mem_eq hstk6 hm7, hhdr6.of_mem_eq hm7,
        hmem_1_6_sr.trans (MemExcept.of_mem_eq hm7 _), hlat1, hinv1, hsnap1,
        PrefixSpanEqB.refl R1 lo (by omega), PrefixSpanEqB.refl R1 hi hhi_k, fun _ _ => rfl, fun _ _ _ => rfl, hgs1, hrows1,
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_1_6 (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm7 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm7 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
        fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R1 m hm⟩, fun _ _ _ => le_rfl,
        fun _ _ => ⟨fun _ => primalCleanFP_extend_of_trim_R (by decide) hinv1.hdet (by omega) (by omega) (by omega) (hcl0_1 rfl).1 htrim_stop, fun h => by omega⟩,
        fun _ h => Bool.noConfusion h,
        fun hr0 _ => primalBlockCE_of_trim_to_cut hinv1.hdet hb1_2 hs_lo (by omega) (hcl0_1 rfl).1 htrim_stop (htrim_ce hr0),
        fun r c hr hc => by rw [getS_of_mem_eq hm7]; exact hB6 r c hr hc,
        fun j hj => by rw [getS_of_mem_eq hm7]; exact hD6 j hj,
        fun i j hi_lt hij => by rw [getS_of_mem_eq hm7]; exact hMU6 i j hi_lt hij⟩
    · obtain ⟨s7, r7, hpc7, hm7, hregs7, _, hx6_7, _⟩ := call_load_fp dlay (idx := 3260) (sp := sp + 1)
        (by omega) (by omega) (by omega) hpc6_fin dec_3260
        (pc_jal_bwd (idx := 3260) (off := 2091792) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs6 hstk6.hsp_w
      have hx6_7v : s7.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_7
      obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_li_nat_ex (regions := regions) (idx := 3261) (rd := .x10) (rd_nat := 0) (by omega) hpc7 dec_3261 (by decide) (by decide) (by decide)
      obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_ld_ex (idx := 3262) (addr := dlay.frameAddr sp + 16) (by omega) hpc8 dec_3262
        (by rw [hr8 .x6 (by decide), hx6_7v, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
      obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_ld_ex (idx := 3263) (addr := dlay.frameAddr sp + 56) (by omega) hpc9 dec_3263
        (by rw [hr9 .x6 (by decide), hr8 .x6 (by decide), hx6_7v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
      obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (idx := 3264) (target := lbl_fp_direct_step) (by omega) hpc10 dec_3264
        (pc_jal_bwd (idx := 3264) (off := 2095884) (target := 2947) (by decide) (by decide) (by omega) (by omega)) (by decide)
      have hm11_6 : s11.mem = s6.mem := hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7)))
      have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))) hregs7
      let s' := trimStop - base
      have hs'_lo : b1 < s' := by dsimp [s', cut] at *; omega
      have hs'_hi : s' ≤ sCap := by dsimp [s', cut] at *; omega
      have hts_le : trimStop ≤ stop := by dsimp [cut] at hthi; omega
      have hprof_sd := slideDualProfile160Base_of_cleanFP R1 hinv1.hdet base s' b1 pbCap hb1_2 hb1_144 hpb_lo hpb_hi hs'_lo (by omega) (by omega) (by dsimp [s']; omega)
        (fun j hj => (hinv1.hlov (base + j) (by dsimp [s'] at hj; omega) (by omega)).trans
          (mul_le_mul_of_nonneg_right hA.halpha_287_200 (bStar_props R1 hinv1.hdet (base + (j + 1)) (by dsimp [s'] at hj; omega)).2.1.le))
        (hcl0_1 rfl).1
        (primalCleanFP_shrink_right (a := base + (b1 - 1)) (stop' := base + min pbCap s')
          (stop := base + min (2 * b1 - 1) (stop - base)) (by dsimp [s']; omega) (by dsimp [s']; omega) (by omega)
          (by simpa only [show base + b1 - 1 = base + (b1 - 1) by omega] using (hcl0_1 rfl).2.1))
        (fun i hi2 his => (hcl0_1 rfl).2.2 i hi2 (by dsimp [s'] at his; omega))
        (by simpa only [show base + (s' - 1) = trimStop - 1 by dsimp [s']; omega] using hgs_trim)
      obtain ⟨hch_prov, hch_122⟩ :=
        hcert s' (fun u => if u < s' then gsSqR R1 (base + u) / gsSqR R1 base else 1) hs'_lo hs'_hi
          (fun u hu => by simp only [hu, ↓reduceIte]; exact div_pos (gsSqR_pos R1 hinv1.hdet (by dsimp [s'] at hu; omega)) (gsSqR_pos R1 hinv1.hdet (by omega)))
          hprof_sd
      have hprof_fin : ChernoffProfileProvider (trimStop - base) nodeCapFinal (fun j => gsSqR R1 (base + j) / gsSqR R1 base) ∧
        (∀ j < trimStop - base, gsLoBound (trimStop - base) ≤ gsSqR R1 (base + j) / gsSqR R1 base) :=
        ⟨chernoffProfileProvider_congr (fun j hj => by simp [s', hj]) hch_prov,
          fun j hj => by have := hch_122 j hj; simpa [s', hj] using this⟩
      have hdisj_fin' : StackDisjoint 0 base trimStop sp frs' := fun sl hsl => by
        rw [hfrs_lt sl hsl]; obtain ⟨hp, hne⟩ := hdisj_p sl hsl
        have h1 : ∀ x, (x ≤ base ∨ stop ≤ x ∨ x = base + 1) → x ≤ base ∨ trimStop ≤ x ∨ x = base + 1 := fun x hx => by
          rcases hx with h | h | h; exact Or.inl h; exact Or.inr (Or.inl (le_trans hts_le h)); exact Or.inr (Or.inr h)
        exact ⟨⟨h1 _ hp.1, h1 _ hp.2.1, h1 _ hp.2.2⟩, hne⟩
      let kap : Nat := if rep = 0 then 999 else 953
      have hkap_s11 : SDThresh dlay (sp + 1) (trimStop - base) kap s11 := by
        rcases hrep with rfl | rfl
        · have hsp0 : sp = 0 := hsp_rep0 rfl
          refine Or.inl ⟨rfl, Or.inr ⟨by omega, b1, by dsimp [cut] at *; omega, ?_⟩⟩
          have hhb1 := hhdr6.hb1; rw [hsp0] at hhb1
          exact (rdW_of_mem_eq hm11_6 _).trans (by simpa [FPSlideDualLayout.frameAddr] using hhb1)
        · have hsp1 : 1 ≤ sp := hrep1_sp rfl
          exact Or.inr ⟨rfl, Or.inl (by omega)⟩
      obtain ⟨s12, passed, R2, MU2, D2, r12, hpc12, hx10_12, hregs12, hst12, hstk12, hmem12, _, _, _,
          hlat2, hinv2, hsnap2, hplo2, hphi2, hlt2, hge2, hgs2, hrows2, hdt2, hsod2, hbD2, hcl2, hpass2, hB12, hD12, hMU12⟩ :=
        run_fp_direct_step dlay p B0 hA R_snap R1 MU1 D1 (sp := sp + 1) (sp_chk := sp) (lo := lo) (hi := hi) (Cg := Cg) (Sg := Sg)
          (nodeCap := nodeCapFinal) (kap := kap) (Or.inl rfl) ⟨fun h => by omega, fun _ => hlo_def⟩ ⟨fun h => by omega, fun _ => hhi_def⟩
          hlo_base (by dsimp [cut] at *; omega) (by unfold FP_MAX_Q; omega) (by omega) hhi_k hCg_ge hCg_le hSg1 hSg_le hCS
          (by omega) (by omega) hdisj_fin' hsnap1 hlat1 hinv1 hgs1 hrows1 hprof_fin.1 hprof_fin.2 hpc11 hx1_11
          ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
          ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans (by rw [hx11_9, rdW_of_mem_eq (hm8.trans hm7), hhdr6.hbase])))
          ((hr11 .x12 (by decide)).trans (by rw [hx12_10, rdW_of_mem_eq (hm9.trans (hm8.trans hm7)), h56_6])) hregs11
          (sdStatic_of_mem_eq hst6 hm11_6) (hasSDStack_of_mem_eq hstk6 hm11_6) hkap_s11
          (fun r c hr hc => by rw [getS_of_mem_eq hm11_6]; exact hB6 r c hr hc)
          (fun j hj => by rw [getS_of_mem_eq hm11_6]; exact hD6 j hj)
          (fun i j hi_lt hij => by rw [getS_of_mem_eq hm11_6]; exact hMU6 i j hi_lt hij)
      obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_j_ex (regions := regions) (idx := 3265) (target := lbl_sd_after_final) (by omega) hpc12 dec_3265
        (pc_jal_fwd (idx := 3265) (off := 192) (target := 3313) (by decide) (by omega))
      have hmem_6_13_ds : MemExcept s6 s13 (DirectStepMod dlay) :=
        ((MemExcept.of_mem_eq hm11_6 _).trans hmem12).trans (MemExcept.of_mem_eq hm13 _)
      have hmem_1_13 : MemExcept s1 s13 (SlideRunMod dlay sp) :=
        hmem_1_6_sr.trans (hmem_6_13_ds.mono fun _ => directStepMod_to_slideRunMod dlay)
      have hhdr13 : FrameHdr dlay sp ret 0 base stop b1 cut rep s13 := by
        have hk : ∀ off < 64, rdW s13 (dlay.frameAddr sp + off) = rdW s6 (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_6_13_ds _ (by unfold FPSlideDualLayout.frameAddr; omega)
            (not_directStepMod_ctrl dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)
              (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; rintro (h|h|h|h|h) <;> omega))
        exact ⟨(hk 0 (by decide)).trans hhdr6.hret, (hk 8 (by decide)).trans hhdr6.hmode,
               (hk 16 (by decide)).trans hhdr6.hbase, (hk 24 (by decide)).trans hhdr6.hstop,
               (hk 32 (by decide)).trans hhdr6.hb1, (hk 40 (by decide)).trans hhdr6.hcut, (hk 48 (by decide)).trans hhdr6.hrep⟩
      have hdt_1_13 : DirtyTrack dlay 954 1000 sp frs R1 R2 s1 s13 := by
        rcases hrep with rfl | rfl
        · have hsp0 := hsp_rep0 rfl; intro sl hsl; rw [hsp0] at hsl; exact absurd hsl (Nat.not_lt_zero _)
        · have hkap_eq : kap + 1 = 954 := by dsimp [kap]
          rw [hkap_eq] at hdt2
          exact dirtyTrack_compose_frame hdisj_p hdt_1_6
            (fun sl hsl => by
              have h1 := (dirtyTrack_of_mem_right (dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm11_6 _) hdt2)
                (fun _ _ => rdW_of_mem_eq hm13 _)) sl hsl
              rwa [hfrs_lt sl hsl] at h1)
            (fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl (le_trans hts_le h)); exact Or.inr (Or.inr h)))
      have hrun_1_13 : GuardedRunsLe regions s1 s13 (1 + cySDTail k sCap maxSwaps BuP BuD nodeCapFinal) (1 + cySDTail k sCap maxSwaps BuP BuD nodeCapFinal) := by
        have h1 := ((((((((((GuardedRunsLe.of_exact r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
          (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo
          (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo r12
        have hstep_le := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nodeCapFinal) hs'_hi
        dsimp only [s'] at hstep_le
        exact (h1.thenDo (GuardedRunsLe.of_exact r13)).mono (by unfold cySDTail; omega) (by unfold cySDTail; omega)
      refine ⟨s13, passed, R2, MU2, D2, hrun_1_13, hpc13, (hr13 .x10).trans hx10_12,
        FPRegs.of_sregs (fun r _ => hr13 r) hregs12, sdStatic_of_mem_eq hst12 hm13,
        hasSDStack_of_mem_eq hstk12 hm13, hhdr13, hmem_1_13, hlat2, hinv2, hsnap2, hplo2, hphi2, hlt2, hge2, hgs2, hrows2, hdt_1_13,
        fun m hm ho => hsod2 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (le_trans hts_le h)),
        fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl (le_trans hts_le h)); exact Or.inr (Or.inr h)),
        fun hr1 hp0 => by
          obtain ⟨rfl, h0, _⟩ := hcl2 hp0
          have hkap953 : kap = 953 := by dsimp [kap]; simp [hr1]
          rw [hkap953] at h0
          exact ⟨fun _ => primalCleanFP_extend_of_trim_R (by decide) hinv1.hdet (by dsimp [cut] at *; omega) hts_le (by omega) (h0 rfl) htrim_stop, fun h => by omega⟩,
        fun hr1 hp1 => by
          have hkap953 : kap = 953 := by dsimp [kap]; simp [hr1]
          have h1 := (hpass2 hp1).1
          rw [hkap953] at h1; exact h1,
        fun hr0 _ => by
          cases passed
          · obtain ⟨rfl, h0, _⟩ := hcl2 rfl
            have hkap999 : kap = 999 := by dsimp [kap]; simp [hr0]
            rw [hkap999] at h0
            exact primalBlockCE_of_clean hinv1.hdet (primalCleanFP_extend_of_trim_R (by decide) hinv1.hdet (by dsimp [cut] at *; omega) hts_le (by omega) (h0 rfl) htrim_stop)
          · exact primalBlockCE_of_postMin hinv1.hdet (primalPostMin_extend_of_trim hinv1.hdet (by dsimp [cut] at *; omega) hts_le (by omega) ((hpass2 rfl).2 rfl) htrim_stop),
        fun r c hr hc => by rw [getS_of_mem_eq hm13]; exact hB12 r c hr hc,
        fun j hj => by rw [getS_of_mem_eq hm13]; exact hD12 j hj,
        fun i j hi_lt hij => by rw [getS_of_mem_eq hm13]; exact hMU12 i j hi_lt hij⟩
  · -- DUAL (`mode = 1`)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bne_ex (regions := regions) (idx := 3220) (target := lbl_sd_trim_d_init) (by omega) hpc2 dec_3220
      (Or.inl ⟨by rw [hx7_2v, getReg_x0]; decide, pc_branch_fwd (idx := 3220) (off := 184) (target := 3266) (by decide) (by omega)⟩)
    obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_ld_ex (idx := 3266) (addr := dlay.frameAddr sp + 16) (by omega) hpc3 dec_3266
      (by rw [(hr3 .x6).trans hx6_2, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 3267) (addr := dlay.frameAddr sp + 56) (by omega) hpc4 dec_3267
      (by rw [hr4 .x6 (by decide), (hr3 .x6).trans hx6_2, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56w.1 hf_56w.2.1 hf_56w.2.2
    have hm4_1 : s4.mem = s1.mem := hm4.trans (hm3.trans hm2)
    have hmem_1_5 : MemExcept s1 s5 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by rw [hsd5_ne a ha hne, rdW_of_mem_eq hm4_1]
    have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 r).trans ((hr4 r hne).trans (hr3 r))) hregs2
    have hhdr5 : FrameHdr dlay sp ret 1 base stop b1 cut rep s5 := by
      have hk : ∀ off < 56, rdW s5 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
        hmem_1_5 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
      exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
             (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
             (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
    have hsp5 : rdW s5 (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) :=
      (hmem_1_5 _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans hstk1.hsp_w
    obtain ⟨s6, trimBase, r6, htlo, hthi, hregs6, hmem6, h56_6, htr6, hout6⟩ :=
      run_sd_trim_d dlay hinv1.hdet hsp (by dsimp [cut]; omega) hstop_hi hhi_k hA.hLW_pos hA.hLW_lt hD_err1
        (cut - base) s5 (by dsimp [cut]; omega) hpc5 hregs5 hsp5 hhdr5
        (by rw [hsd5_eq, hx28_4, rdW_of_mem_eq (hm3.trans hm2), hhdr1.hbase, show cut - (cut - base) = base by dsimp [cut]; omega])
        (fun j hj => (getS_congr fun l hl => hmem_1_5 _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega)
          (fun heq => not_trimMod_dAddr dlay (sp := sp) (by omega) hl (Or.inr (Or.inr heq)))).trans (hD1 j hj))
    have hmem_1_6 : MemExcept s1 s6 (TrimMod dlay sp) := (hmem_1_5.mono fun _ h => Or.inr (Or.inr h)).trans hmem6
    have hmem_1_6_sr : MemExcept s1 s6 (SlideRunMod dlay sp) := hmem_1_6.mono fun _ => trimMod_to_slideRunMod dlay hsp
    have hst6 : SDStatic dlay s6 := sdStatic_of_loopMod hst1 (hmem_1_6_sr.mono fun _ => slideRunMod_to_sdLoopMod dlay)
    have hstk6 : HasSDStack dlay (sp + 1) frs' s6 := by
      have hk : ∀ a, dlay.db ≤ a → a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s6 a = rdW s1 a := fun a hge hne ha =>
        hmem_1_6 a ha (not_trimMod_db_ne56 dlay hge hne)
      exact ⟨hstk1.hsp_le, (hk _ (by omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk1.hsp_w,
        fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hbase sl hsl),
        fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hstop sl hsl),
        fun sl hsl => (hk _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk1.hcut sl hsl)⟩
    have hhdr6 : FrameHdr dlay sp ret 1 base stop b1 cut rep s6 := by
      have hk : ∀ off < 56, rdW s6 (dlay.frameAddr sp + off) = rdW s1 (dlay.frameAddr sp + off) := fun off hoff =>
        hmem_1_6 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega))
      exact ⟨(hk 0 (by decide)).trans hhdr1.hret, (hk 8 (by decide)).trans hhdr1.hmode,
             (hk 16 (by decide)).trans hhdr1.hbase, (hk 24 (by decide)).trans hhdr1.hstop,
             (hk 32 (by decide)).trans hhdr1.hb1, (hk 40 (by decide)).trans hhdr1.hcut, (hk 48 (by decide)).trans hhdr1.hrep⟩
    have hdt_1_6 : DirtyTrack dlay 954 1000 sp frs R1 R1 s1 s6 := fun sl _ => by
      have heq := hmem_1_6 (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
        (not_trimMod_db_ne56 dlay (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega))
      exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩
    have hB6 : ∀ r c (hr : r < k) (hc : c < k), getS s6 (dlay.bAddr r c) FP_L_B = R1 ⟨r, hr⟩ ⟨c, hc⟩ := fun r c hr hc =>
      (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (not_trimMod_bAddr dlay hr hc hl)).trans (hB1 r c hr hc)
    have hD6 : ∀ j < hi, getS s6 (dlay.dAddr j) FP_L_W = D1 j := fun j hj =>
      (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega) (not_trimMod_dAddr dlay (by omega) hl)).trans (hD1 j hj)
    have hMU6 : ∀ i j, i < hi → j < i → getS s6 (dlay.muAddr i j) FP_L_MU = MU1 i j := fun i j hi_lt hij =>
      (getS_congr fun l hl => hmem_1_6 _ (by have := (dlay.muAddr_ok (by omega : i < k) hij).lt_pow64; omega) (not_trimMod_muAddr dlay (by omega) hij hl)).trans (hMU1 i j hi_lt hij)
    have htrim_base : ∀ j, base ≤ j → j < trimBase → (9989 / 10000 : ℝ) * gsSqR R1 j ≤ gsSqR R1 (stop - 1) := fun j h1 h2 =>
      htr6 j (by dsimp [cut] at *; omega) h2
    have hcy_trim : 3 + (35 + (cut - base) * (140 + 2 * (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W))) ≤ cySDTrim sCap := by
      unfold cySDTrim; rw [← Nat.add_assoc]; exact Nat.add_le_add (by decide : 3 + 35 ≤ 40) (Nat.mul_le_mul_right _ (by dsimp [cut]; omega))
    rcases hout6 with ⟨rfl, hpc6_cl⟩ | ⟨hlt_cut, hpc6_fin, hgs_trim⟩
    · obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_li_nat_ex (regions := regions) (idx := 3312) (rd := .x10) (rd_nat := 0) (by omega) hpc6_cl dec_3312 (by decide) (by decide) (by decide)
      have hrun_1_7 := (((((GuardedRunsLe.of_exact r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo (GuardedRunsLe.of_exact r7)
      exact ⟨s7, false, R1, MU1, D1, hrun_1_7.mono (by unfold cySDTail; omega) (by unfold cySDTail; omega),
        hpc7, hx10_7, FPRegs.of_sregs (fun r hr => hr7 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs6,
        sdStatic_of_mem_eq hst6 hm7, hasSDStack_of_mem_eq hstk6 hm7, hhdr6.of_mem_eq hm7,
        hmem_1_6_sr.trans (MemExcept.of_mem_eq hm7 _), hlat1, hinv1, hsnap1,
        PrefixSpanEqB.refl R1 lo (by omega), PrefixSpanEqB.refl R1 hi hhi_k, fun _ _ => rfl, fun _ _ _ => rfl, hgs1, hrows1,
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_1_6 (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm7 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm7 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
        fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R1 m hm⟩, fun _ _ _ => le_rfl,
        fun _ _ => ⟨fun h => by omega, fun _ => dualCleanFP_extend_of_trim_R (by decide) hinv1.hdet (by omega) (by omega) (by omega) (hcl1_1 rfl).1 htrim_base⟩,
        fun _ h => Bool.noConfusion h, fun _ h => by omega,
        fun r c hr hc => by rw [getS_of_mem_eq hm7]; exact hB6 r c hr hc,
        fun j hj => by rw [getS_of_mem_eq hm7]; exact hD6 j hj,
        fun i j hi_lt hij => by rw [getS_of_mem_eq hm7]; exact hMU6 i j hi_lt hij⟩
    · obtain ⟨s7, r7, hpc7, hm7, hregs7, _, hx6_7, _⟩ := call_load_fp dlay (idx := 3306) (sp := sp + 1)
        (by omega) (by omega) (by omega) hpc6_fin dec_3306
        (pc_jal_bwd (idx := 3306) (off := 2091608) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs6 hstk6.hsp_w
      have hx6_7v : s7.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_7
      obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_li_nat_ex (regions := regions) (idx := 3307) (rd := .x10) (rd_nat := 1) (by omega) hpc7 dec_3307 (by decide) (by decide) (by decide)
      obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_ld_ex (idx := 3308) (addr := dlay.frameAddr sp + 56) (by omega) hpc8 dec_3308
        (by rw [hr8 .x6 (by decide), hx6_7v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
      obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_ld_ex (idx := 3309) (addr := dlay.frameAddr sp + 24) (by omega) hpc9 dec_3309
        (by rw [hr9 .x6 (by decide), hr8 .x6 (by decide), hx6_7v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
      obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (idx := 3310) (target := lbl_fp_direct_step) (by omega) hpc10 dec_3310
        (pc_jal_bwd (idx := 3310) (off := 2095700) (target := 2947) (by decide) (by decide) (by omega) (by omega)) (by decide)
      have hm11_6 : s11.mem = s6.mem := hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7)))
      have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr11 r hne.1).trans ((hr10 r hne.2.2.2).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))) hregs7
      let s' := stop - trimBase
      have htb_ge : base ≤ trimBase := by dsimp [cut] at htlo; omega
      have hs'_lo : b1 < s' := by dsimp [s', cut] at *; omega
      have hs'_hi : s' ≤ sCap := by dsimp [s', cut] at *; omega
      have hprof_sd := slideDualProfile160Base_of_cleanFP_dualSlide R1 hinv1.hdet trimBase s' b1 pbCap hb1_2 hb1_144 hpb_lo hpb_hi hs'_lo (by omega) (by omega) (by dsimp [s']; omega)
        (fun j hj => (hinv1.hlov (trimBase + j) (by dsimp [s'] at hj; omega) (by omega)).trans
          (mul_le_mul_of_nonneg_right hA.halpha_287_200 (bStar_props R1 hinv1.hdet (trimBase + (j + 1)) (by dsimp [s'] at hj; omega)).2.1.le))
        (by simpa only [show trimBase + (s' - b1) = stop - b1 by dsimp [s']; omega, show trimBase + s' = stop by dsimp [s']; omega] using (hcl1_1 rfl).1)
        (by
          have hdb := dualCleanFP_raise_left hinv1.hdet (a := stop - min (2 * b1 - 1) (stop - base))
            (a' := trimBase + (s' - min pbCap s')) (stop := stop - b1 + 1)
            (by dsimp [s']; omega) (by dsimp [s']; omega) (by omega) (hcl1_1 rfl).2.1
          simpa only [show trimBase + (s' - b1) + 1 = stop - b1 + 1 by dsimp [s']; omega] using hdb)
        (fun u hu2 hus => by
          have h := (hcl1_1 rfl).2.2 u hu2 (by dsimp [s'] at hus; omega)
          simpa only [show trimBase + (s' - 1 - u) = stop - 1 - u by dsimp [s']; omega,
            show trimBase + (s' - if u ≤ b1 then 1 else b1) = stop - if u ≤ b1 then 1 else b1 by dsimp [s']; split_ifs <;> omega] using h)
        (by simpa only [show trimBase + (s' - 1) = stop - 1 by dsimp [s']; omega] using hgs_trim)
      obtain ⟨hch_prov, hch_122⟩ :=
        hcert s' (fun u => if u < s' then gsSqR R1 (trimBase + (s' - 1)) / gsSqR R1 (trimBase + (s' - 1 - u)) else 1) hs'_lo hs'_hi
          (fun u hu => by simp only [hu, ↓reduceIte]; exact div_pos (gsSqR_pos R1 hinv1.hdet (by dsimp [s'] at hu; omega)) (gsSqR_pos R1 hinv1.hdet (by dsimp [s'] at hu; omega)))
          hprof_sd
      have hprof_fin : ChernoffProfileProvider (stop - trimBase) nodeCapFinal (fun j => gsSqR R1 (trimBase + (stop - trimBase - 1)) / gsSqR R1 (trimBase + (stop - trimBase - 1 - j))) ∧
        (∀ j < stop - trimBase, gsLoBound (stop - trimBase) ≤ gsSqR R1 (trimBase + (stop - trimBase - 1)) / gsSqR R1 (trimBase + (stop - trimBase - 1 - j))) :=
        ⟨chernoffProfileProvider_congr (fun j hj => by simp [s', hj]) hch_prov,
          fun j hj => by have := hch_122 j hj; simpa [s', hj] using this⟩
      have hdisj_fin' : StackDisjoint 1 trimBase stop sp frs' := fun sl hsl => by
        rw [hfrs_lt sl hsl]; obtain ⟨hp, hne⟩ := hdisj_p sl hsl
        have h1 : ∀ x, (x ≤ base ∨ stop ≤ x ∨ x = stop - 1) → x ≤ trimBase ∨ stop ≤ x ∨ x = stop - 1 := fun x hx => by
          rcases hx with h | h | h; exact Or.inl (le_trans h htb_ge); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
        exact ⟨⟨h1 _ hp.1, h1 _ hp.2.1, h1 _ hp.2.2⟩, hne⟩
      let kap : Nat := if rep = 0 then 999 else 953
      have hkap_s11 : SDThresh dlay (sp + 1) (stop - trimBase) kap s11 := by
        rcases hrep with rfl | rfl
        · have hsp0 : sp = 0 := hsp_rep0 rfl
          refine Or.inl ⟨rfl, Or.inr ⟨by omega, b1, by dsimp [cut] at *; omega, ?_⟩⟩
          have hhb1 := hhdr6.hb1; rw [hsp0] at hhb1
          exact (rdW_of_mem_eq hm11_6 _).trans (by simpa [FPSlideDualLayout.frameAddr] using hhb1)
        · have hsp1 : 1 ≤ sp := hrep1_sp rfl
          exact Or.inr ⟨rfl, Or.inl (by omega)⟩
      obtain ⟨s12, passed, R2, MU2, D2, r12, hpc12, hx10_12, hregs12, hst12, hstk12, hmem12, _, _, _,
          hlat2, hinv2, hsnap2, hplo2, hphi2, hlt2, hge2, hgs2, hrows2, hdt2, hsod2, hbD2, hcl2, hpass2, hB12, hD12, hMU12⟩ :=
        run_fp_direct_step dlay p B0 hA R_snap R1 MU1 D1 (sp := sp + 1) (sp_chk := sp) (lo := lo) (hi := hi) (Cg := Cg) (Sg := Sg)
          (nodeCap := nodeCapFinal) (kap := kap) (Or.inr rfl) ⟨fun h => by omega, fun _ => hlo_def⟩ ⟨fun h => by omega, fun _ => hhi_def⟩
          (by omega) (by dsimp [cut] at *; omega) (by unfold FP_MAX_Q; omega) hstop_hi hhi_k hCg_ge hCg_le hSg1 hSg_le hCS
          (by omega) (by omega) hdisj_fin' hsnap1 hlat1 hinv1 hgs1 hrows1 hprof_fin.1 hprof_fin.2 hpc11 hx1_11
          ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8)))
          ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans (by rw [hx11_9, rdW_of_mem_eq (hm8.trans hm7), h56_6])))
          ((hr11 .x12 (by decide)).trans (by rw [hx12_10, rdW_of_mem_eq (hm9.trans (hm8.trans hm7)), hhdr6.hstop])) hregs11
          (sdStatic_of_mem_eq hst6 hm11_6) (hasSDStack_of_mem_eq hstk6 hm11_6) hkap_s11
          (fun r c hr hc => by rw [getS_of_mem_eq hm11_6]; exact hB6 r c hr hc)
          (fun j hj => by rw [getS_of_mem_eq hm11_6]; exact hD6 j hj)
          (fun i j hi_lt hij => by rw [getS_of_mem_eq hm11_6]; exact hMU6 i j hi_lt hij)
      obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_j_ex (regions := regions) (idx := 3311) (target := lbl_sd_after_final) (by omega) hpc12 dec_3311
        (pc_jal_fwd (idx := 3311) (off := 8) (target := 3313) (by decide) (by omega))
      have hmem_6_13_ds : MemExcept s6 s13 (DirectStepMod dlay) :=
        ((MemExcept.of_mem_eq hm11_6 _).trans hmem12).trans (MemExcept.of_mem_eq hm13 _)
      have hmem_1_13 : MemExcept s1 s13 (SlideRunMod dlay sp) :=
        hmem_1_6_sr.trans (hmem_6_13_ds.mono fun _ => directStepMod_to_slideRunMod dlay)
      have hhdr13 : FrameHdr dlay sp ret 1 base stop b1 cut rep s13 := by
        have hk : ∀ off < 64, rdW s13 (dlay.frameAddr sp + off) = rdW s6 (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_6_13_ds _ (by unfold FPSlideDualLayout.frameAddr; omega)
            (not_directStepMod_ctrl dlay (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega)
              (by unfold InRange FPSlideDualLayout.frameAddr; omega) (by unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; rintro (h|h|h|h|h) <;> omega))
        exact ⟨(hk 0 (by decide)).trans hhdr6.hret, (hk 8 (by decide)).trans hhdr6.hmode,
               (hk 16 (by decide)).trans hhdr6.hbase, (hk 24 (by decide)).trans hhdr6.hstop,
               (hk 32 (by decide)).trans hhdr6.hb1, (hk 40 (by decide)).trans hhdr6.hcut, (hk 48 (by decide)).trans hhdr6.hrep⟩
      have hdt_1_13 : DirtyTrack dlay 954 1000 sp frs R1 R2 s1 s13 := by
        rcases hrep with rfl | rfl
        · have hsp0 := hsp_rep0 rfl; intro sl hsl; rw [hsp0] at hsl; exact absurd hsl (Nat.not_lt_zero _)
        · have hkap_eq : kap + 1 = 954 := by dsimp [kap]
          rw [hkap_eq] at hdt2
          exact dirtyTrack_compose_frame hdisj_p hdt_1_6
            (fun sl hsl => by
              have h1 := (dirtyTrack_of_mem_right (dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm11_6 _) hdt2)
                (fun _ _ => rdW_of_mem_eq hm13 _)) sl hsl
              rwa [hfrs_lt sl hsl] at h1)
            (fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl (le_trans h htb_ge); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)))
      have hrun_1_13 : GuardedRunsLe regions s1 s13 (1 + cySDTail k sCap maxSwaps BuP BuD nodeCapFinal) (1 + cySDTail k sCap maxSwaps BuP BuD nodeCapFinal) := by
        have h1 := ((((((((((GuardedRunsLe.of_exact r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
          (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo
          (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo r12
        have hstep_le := cyDirectStep_mono_q (k := k) (maxSwaps := maxSwaps) (BuP := BuP) (BuD := BuD) (nc := nodeCapFinal) hs'_hi
        dsimp only [s'] at hstep_le
        exact (h1.thenDo (GuardedRunsLe.of_exact r13)).mono (by unfold cySDTail; omega) (by unfold cySDTail; omega)
      refine ⟨s13, passed, R2, MU2, D2, hrun_1_13, hpc13, (hr13 .x10).trans hx10_12,
        FPRegs.of_sregs (fun r _ => hr13 r) hregs12, sdStatic_of_mem_eq hst12 hm13,
        hasSDStack_of_mem_eq hstk12 hm13, hhdr13, hmem_1_13, hlat2, hinv2, hsnap2, hplo2, hphi2, hlt2, hge2, hgs2, hrows2, hdt_1_13,
        fun m hm ho => hsod2 m hm (by rcases ho with h|h; exact Or.inl (le_trans h htb_ge); exact Or.inr h),
        fun m hm hc => hbD2 m hm (by rcases hc with h|h|h; exact Or.inl (le_trans h htb_ge); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)),
        fun hr1 hp0 => by
          obtain ⟨rfl, _, h1⟩ := hcl2 hp0
          have hkap953 : kap = 953 := by dsimp [kap]; simp [hr1]
          rw [hkap953] at h1
          exact ⟨fun h => by omega, fun _ => dualCleanFP_extend_of_trim_R (by decide) hinv1.hdet htb_ge (by dsimp [cut] at *; omega) (by omega) (h1 rfl) htrim_base⟩,
        fun hr1 hp1 => by
          have hkap953 : kap = 953 := by dsimp [kap]; simp [hr1]
          have h1 := (hpass2 hp1).1
          rw [hkap953] at h1; exact h1,
        fun _ h => by omega,
        fun r c hr hc => by rw [getS_of_mem_eq hm13]; exact hB12 r c hr hc,
        fun j hj => by rw [getS_of_mem_eq hm13]; exact hD12 j hj,
        fun i j hi_lt hij => by rw [getS_of_mem_eq hm13]; exact hMU12 i j hi_lt hij⟩

/-- Verified Frame Pop (`lbl_sd_pop = 3317..3322`, `Fin 5`, `dbHdr82_ok`). -/
theorem run_sd_pop {regions : MemoryRegions} {k inL outL sp ret mode base stop b1 cut rep : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {frs frs' : Fin 5 → SDBoundaries} {s : State}
    (hsp : sp < 5) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hfrs_lt : ∀ sl : Fin 5, sl.val < sp → frs' sl = frs sl)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_pop))
    (hregs : FPRegs dlay.toFPLayout s)
    (hst : SDStatic dlay s)
    (hstk : HasSDStack dlay (sp + 1) frs' s)
    (hhdr : FrameHdr dlay sp ret mode base stop b1 cut rep s) :
    ∃ sf : State, GuardedRunsLe regions s sf 30 30 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay sp frs sf ∧
      MemExcept s sf (fun a => a = dlay.db + 192) := by
  have hdb_lt := dlay.db_lt_pow64
  have hdb24w := dlay.dbHdr82_ok.word (show 24 < 82 by decide)
  have hdb24r := dlay.dbHdr82_ok.toRead.word (show 24 < 82 by decide)
  have hf_0r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 0 < 82 by omega)
  have ha0 : dlay.db + 8 * (32 + 10 * sp + 0) = dlay.frameAddr sp + 0 := by unfold FPSlideDualLayout.frameAddr; omega
  rw [ha0] at hf_0r
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, hx6_1, _⟩ := call_load_fp dlay (idx := 3317) (sp := sp + 1)
    (by omega) (by omega) (by omega) hpc dec_3317
    (pc_jal_bwd (idx := 3317) (off := 2091564) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
  have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
  obtain ⟨s2, r2, hpc2, hm2, hx1_2, hr2⟩ := step_ld_ex (idx := 3318) (addr := dlay.frameAddr sp + 0) (by omega) hpc1 dec_3318
    (by rw [hx6_1v, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)]) hf_0r.1 hf_0r.2.1 hf_0r.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 3319) (addr := dlay.db + 192) (by omega) hpc2 dec_3319
    (by rw [hr2 .x5 (by decide), hx5_1, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)]) hdb24r.1 hdb24r.2.1 hdb24r.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3320) (a := sp + 1) (off := 1) (by omega) hpc3 dec_3320
    (by rw [hx7_3, rdW_of_mem_eq (hm2.trans hm1), hstk.hsp_w]) (by decide) rfl (by decide) (by decide) (by omega) (by omega)
  obtain ⟨s5, r5, hpc5, hsd5_eq, hsd5_ne, hr5⟩ := step_sd_ex (idx := 3321) (addr := dlay.db + 192) (by omega) hpc4 dec_3321
    (by rw [hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hx5_1, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)]) hdb24w.1 hdb24w.2.1 hdb24w.2.2
  obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_ret_ex (regions := regions) (idx := 3322) (target := ret) (by omega) hpc5 dec_3322
    (by rw [hr5 .x1, hr4 .x1 (by decide), hr3 .x1 (by decide), hx1_2, rdW_of_mem_eq hm1, hhdr.hret]) hret
  have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hmem_s_6 : MemExcept s s6 (fun a => a = dlay.db + 192) := fun a ha hne => by
    rw [rdW_of_mem_eq hm6, hsd5_ne a ha hne, rdW_of_mem_eq hm4_s]
  have hregs6 : FPRegs dlay.toFPLayout s6 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr6 r).trans ((hr5 r).trans ((hr4 r hne.2).trans ((hr3 r hne.2).trans (hr2 r hne.1))))) hregs1
  have hstk6 : HasSDStack dlay sp frs s6 := by
    refine ⟨by omega, by rw [rdW_of_mem_eq hm6, hsd5_eq, hx7_4, show sp + 1 - 1 = sp by omega], ?_, ?_, ?_⟩
    · intro sl hsl; rw [← hfrs_lt sl hsl]
      exact (hmem_s_6 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans (hstk.hbase sl (by omega))
    · intro sl hsl; rw [← hfrs_lt sl hsl]
      exact (hmem_s_6 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans (hstk.hstop sl (by omega))
    · intro sl hsl; rw [← hfrs_lt sl hsl]
      exact (hmem_s_6 _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega) (by unfold FPSlideDualLayout.frameAddr; omega)).trans (hstk.hcut sl (by omega))
  exact ⟨s6, (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).mono (by omega) (by omega),
    hpc6, hregs6, sdStatic_of_loopMod hst (hmem_s_6.mono fun _ h => by rw [h]; exact slideRunMod_to_sdLoopMod dlay (sp := sp) (Or.inr (Or.inl rfl))),
    hstk6, hmem_s_6⟩

private theorem mem_preserve_BDMU_of_db192 {regions : MemoryRegions} {k inL outL hi : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {s1 s2 : State} (hhi_k : hi ≤ k)
    (hmem : MemExcept s1 s2 (fun a => a = dlay.db + 192)) :
    (∀ r c (hr : r < k) (hc : c < k), getS s2 (dlay.bAddr r c) FP_L_B = getS s1 (dlay.bAddr r c) FP_L_B) ∧
    (∀ j < hi, getS s2 (dlay.dAddr j) FP_L_W = getS s1 (dlay.dAddr j) FP_L_W) ∧
    (∀ i j, i < hi → j < i → getS s2 (dlay.muAddr i j) FP_L_MU = getS s1 (dlay.muAddr i j) FP_L_MU) := by
  have he := dlay.enumEnd_eq
  refine ⟨fun r c hr hc => getS_congr fun l hl => hmem _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
      have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
        have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
        have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
        have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
        omega
      have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
      simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
        FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega),
    fun j hj => getS_congr fun l hl => hmem _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega) (by
      have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
      have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
      simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
        FPLayout.muRowBase, FPLayout.rBase]; omega),
    fun i j hi_lt hij => getS_congr fun l hl => hmem _ (by have := (dlay.muAddr_ok (by omega : i < k) hij).lt_pow64; omega) (by
      have htri := dlay.muTriIdx_lt (by omega : i < k) hij
      have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
      have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
      simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega)⟩

/-- Verified Clean/Dirty Child Outer Loop (`1 ≤ sp < 5, rep = 1`, `3125..3322 + lbl_rep_chk 3729..3736`)!
Handles ALL 3 child regimes uniformly:
1. Frozen target (`isFrozen = true`, `rem1 = 0`): runs 1 iteration (`passed = false` exits clean;
   `passed = true` MUST dirty parent `sp - 1` and early-aborts at `3734 → 3736 → 3317`!).
2. Normal parent-window target (`isFrozen = false`, `rem1 = fuelOfD d1`): runs up to `rem1` iterations,
   paying `+(fuel3Mid + 1) * cyPass` AT MOST ONCE if parent `sp - 1` flips dirty.
3. `L5 P0` amortized (`isFrozen = false`, `rem1_in` from `F[0]` edge fuel `fuel1Edge`): returns exact
   `rem1_out ≤ rem1_in` so cycles equal `30 + (1 + (rem1_in - rem1_out)) * cyOneClean + (if dirty then deltaB else 0)`! -/
theorem run_sd_outer_lp_clean {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R_snap R_p : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    {sp lo hi pLo pHi ret mode base stop b1 pbCap maxS sCap cyP0Base nodeCapP3 nodeCapFinal deltaB d3 : Nat}
    {Cg Sg bD1_min : ℚ} {isFrozen : Bool}
    {cyP1At cyP2At : Nat → Nat} {frs frs' : Fin 5 → SDBoundaries}
    (hsp1 : 1 ≤ sp) (hsp : sp < 5) (hmode : mode = 0 ∨ mode = 1)
    (hlo_def : lo = (frs' 0).base) (hhi_def : hi = (frs' 0).stop)
    (hb1_2 : 2 ≤ b1) (hb1_144 : b1 ≤ 144) (hpb_lo : b1 < pbCap) (hpb_hi : pbCap ≤ 2 * b1 - 1)
    (hlo_pLo : lo ≤ pLo) (hpLo_base : pLo ≤ base) (hs_lo : b1 < stop - base)
    (hs_hi : stop - base ≤ maxS) (hs_cap : stop - base ≤ sCap) (hmaxS_le : maxS ≤ 2 * b1) (hsCap_le : sCap ≤ 2 * b1)
    (hmaxS_144 : maxS ≤ 160) (hsCap_144 : sCap ≤ 160)
    (hstop_pHi : stop ≤ pHi) (hpHi_hi : pHi ≤ hi) (hhi_k : hi ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hCg_ge : 1 ≤ Cg) (hCg_le : Cg ≤ p.C_gap) (hSg1 : 1 ≤ Sg) (hSg_le : Sg ≤ p.S_gap) (hCS : Cg ≤ Sg ^ 2)
    (hbd_pLo : IsParentBd (frs ⟨sp - 1, by omega⟩) pLo)
    (hbd_pHi : IsParentBd (frs ⟨sp - 1, by omega⟩) pHi)
    (hd3_pos : 1 ≤ d3)
    (hd3_le : (base - pLo) * (pHi - base) + ((if mode = 0 then base + b1 else stop - b1) - pLo) * (pHi - (if mode = 0 then base + b1 else stop - b1)) + (stop - pLo) * (pHi - stop) ≤ d3)
    (hfrz : isFrozen = true → IsParentBd (frs ⟨sp - 1, by omega⟩) (if mode = 0 then base + 1 else stop - 1))
    (hbD1_lb : isFrozen = false → ∀ Rf : Fin k → Fin k → Int, (Matrix.of Rf).det ≠ 0 →
      F0Snap R_snap Rf (sp + 1) lo hi Cg p.alpha →
      PrefixSpanEqB R_p Rf pLo (by omega) → PrefixSpanEqB R_p Rf pHi (by omega) →
      bD1_min ≤ (bD (gramMat Rf) (if mode = 0 then base + 1 else stop - 1) : ℚ))
    (hcert : ∀ (s' : Nat) (gsRatio : Nat → ℝ), b1 < s' → s' ≤ sCap → (∀ u < s', 0 < gsRatio u) →
      SlideDualProfile160Base s' b1 pbCap 6059441 809523 (fun j => Real.log (gsRatio j)) →
      ChernoffProfileProvider s' nodeCapFinal gsRatio ∧ (∀ j < s', gsLoBound s' ≤ gsRatio j))
    (hp3_prof : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ min (2 * b1 - 1) (stop - base) - (b1 - 1) →
      (∀ j < q, 0 < gsRatio j) → gsRatio 0 = 1 → (∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j) →
      (∀ j, 2 ≤ j → j < q →
        (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
          ((j * (lnGbCENat144 j + 809523) : Nat) : ℝ) / 16777216) →
      (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < q, gsLoBound q ≤ gsRatio j))
    {hb_lt : base < 2 ^ 63 ∧ (if mode = 0 then base + b1 else stop - b1) < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 5, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, if mode = 0 then base + b1 else stop - b1, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hchildP0 : ChildRunnerWin dlay p B0 R_snap sp lo hi b1 Cg Sg frs'
      (fun cmode ca cstop => cmode = mode ∧ ca = (if mode = 0 then base else if mode = 0 then base + b1 else stop - b1) ∧
        cstop = (if mode = 0 then if mode = 0 then base + b1 else stop - b1 else stop))
      (fun _ => cyP0Base) deltaB)
    (hchildP1 : ChildRunnerWin dlay p B0 R_snap sp lo hi b1 Cg Sg frs'
      (fun cmode ca cstop =>
        (mode = 0 → cmode = 1 ∧ ca = (if mode = 0 then base + b1 else stop - b1) ∧
          (if mode = 0 then base + b1 else stop - b1) + 2 ≤ cstop ∧ cstop ≤ stop) ∧
        (mode = 1 → cmode = 0 ∧ base ≤ ca ∧ ca + 2 ≤ (if mode = 0 then base + b1 else stop - b1) ∧
          cstop = (if mode = 0 then base + b1 else stop - b1)))
      cyP1At deltaB)
    (hchildP2 : ChildRunnerWin dlay p B0 R_snap sp lo hi b1 Cg Sg frs'
      (fun cmode ca cstop =>
        (mode = 0 → cmode = 1 ∧ ca = base + 1 ∧ base + 3 ≤ cstop ∧
          cstop ≤ (if mode = 0 then base + b1 else stop - b1) + 1) ∧
        (mode = 1 → cmode = 0 ∧ (if mode = 0 then base + b1 else stop - b1) - 1 ≤ ca ∧
          ca + 2 ≤ stop - 1 ∧ cstop = stop - 1))
      cyP2At deltaB) :
    let cut := if mode = 0 then base + b1 else stop - b1
    let cyPass := 220 + (75 + cyP0Base) + cyLoopSum (maxS - 1 - b1) cyP1At +
        cyLoopSum (b1 - 1) cyP2At + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3 + deltaB
    let cyOne := cyOneClean cyPass (cySDTail k sCap maxSwaps BuP BuD nodeCapFinal) d3
    ∀ (rem1 : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      (isFrozen = false → (954 : ℚ) ^ rem1 * (bD (gramMat R) (if mode = 0 then base + 1 else stop - 1) : ℚ) < (1000 : ℚ) ^ rem1 * bD1_min) →
      PrefixSpanEqB R_p R pLo (by omega) → PrefixSpanEqB R_p R pHi (by omega) →
      rdW s (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 →
      F0Snap R_snap R (sp + 1) lo hi Cg p.alpha →
      SameRowLat R B0 → FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) →
      FPRegs dlay.toFPLayout s → SDStatic dlay s → HasSDStack dlay (sp + 1) frs' s →
      FrameHdr dlay sp ret mode base stop b1 cut 1 s →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < hi → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (rem1_out : Nat),
        rem1_out ≤ rem1 ∧
        (isFrozen = false → (954 : ℚ) ^ rem1_out * (bD (gramMat Rf) (if mode = 0 then base + 1 else stop - 1) : ℚ) < (1000 : ℚ) ^ rem1_out * bD1_min) ∧
        let cy := 30 + (1 + (rem1 - rem1_out)) * cyOne +
            if rdW sf (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else (fuel3Mid + 1) * cyPass
        GuardedRunsLe regions s sf cy cy ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay sp frs sf ∧
        MemExcept s sf (SlideRunMod dlay sp) ∧
        SameRowLat Rf B0 ∧ FPCholeskyInvGap Rf MUf Df lo Cg hi FP_P p.alpha ∧
        F0Snap R_snap Rf (sp + 1) lo hi Cg p.alpha ∧
        PrefixSpanEqB R Rf lo (by omega) ∧ PrefixSpanEqB R Rf hi hhi_k ∧
        (∀ r (hr : r < lo), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
        (∀ r (_hr : hi ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
        (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧
        (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
        DirtyTrack dlay 954 1000 sp frs R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        (rdW sf (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 →
          (mode = 0 → PrimalCleanFP 9529 10000 Rf base stop) ∧
          (mode = 1 → DualCleanFP 9529 10000 Rf base stop)) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < hi, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < hi → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro cut cyPass cyOne
  have hdb_lt := dlay.db_lt_pow64
  have hdb24r := dlay.dbHdr82_ok.toRead.word (show 24 < 82 by decide)
  have hf_48r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * sp + 6 < 82 by omega)
  have hf_pdir := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * (sp - 1) + 8 < 82 by omega)
  have ha48 : dlay.db + 8 * (32 + 10 * sp + 6) = dlay.frameAddr sp + 48 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha_pdir : dlay.db + 8 * (32 + 10 * (sp - 1) + 8) = dlay.frameDirty (sp - 1) := by
    unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
  rw [ha48] at hf_48r; rw [ha_pdir] at hf_pdir
  have hsub16 : dlay.frameAddr sp - 16 = dlay.frameDirty (sp - 1) := by
    unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
  -- Helper: run ONE iteration (`inner_clean + tail`) and handle exit / early-abort / continue
  have hone : ∀ (rem1 : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      PrefixSpanEqB R_p R pLo (by omega) → PrefixSpanEqB R_p R pHi (by omega) →
      rdW s (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 →
      F0Snap R_snap R (sp + 1) lo hi Cg p.alpha →
      SameRowLat R B0 → FPCholeskyInvGap R MU D lo Cg hi FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) → (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) →
      FPRegs dlay.toFPLayout s → SDStatic dlay s → HasSDStack dlay (sp + 1) frs' s →
      FrameHdr dlay sp ret mode base stop b1 cut 1 s →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < hi, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < hi → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sn : State) (R2 : Fin k → Fin k → Int) (MU2 : Nat → Nat → Int) (D2 : Nat → Int),
        let cy := cyOne + if rdW sn (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else (fuel3Mid + 1) * cyPass
        GuardedRunsLe regions s sn cy cy ∧
        FPRegs dlay.toFPLayout sn ∧ SDStatic dlay sn ∧ HasSDStack dlay (sp + 1) frs' sn ∧
        FrameHdr dlay sp ret mode base stop b1 cut 1 sn ∧
        MemExcept s sn (SlideRunMod dlay sp) ∧
        SameRowLat R2 B0 ∧ FPCholeskyInvGap R2 MU2 D2 lo Cg hi FP_P p.alpha ∧
        F0Snap R_snap R2 (sp + 1) lo hi Cg p.alpha ∧
        PrefixSpanEqB R R2 lo (by omega) ∧ PrefixSpanEqB R R2 hi hhi_k ∧
        (∀ r (hr : r < lo), R2 ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
        (∀ r (_hr : hi ≤ r) (hrk : r < k), R2 ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
        (∀ r (hr : r < k), gsSqQ R2 r hr ≤ p.M_sq_0) ∧ (∀ r (hr : r < k), rowSqQ R2 r hr ≤ p.S1 ^ 2) ∧
        DirtyTrack dlay 954 1000 sp frs R R2 s sn ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R R2 m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat R2) m ≤ bD (gramMat R) m) ∧
        ((sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_pop) ∧
            (rdW sn (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 →
              (mode = 0 → PrimalCleanFP 9529 10000 R2 base stop) ∧ (mode = 1 → DualCleanFP 9529 10000 R2 base stop))) ∨
         (sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) ∧
            rdW sn (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 ∧
            PrefixSpanEqB R_p R2 pLo (by omega) ∧ PrefixSpanEqB R_p R2 pHi (by omega) ∧
            (1000 : Int) * bD (gramMat R2) (if mode = 0 then base + 1 else stop - 1) <
              (954 : Int) * bD (gramMat R) (if mode = 0 then base + 1 else stop - 1))) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sn (dlay.bAddr r c) FP_L_B = R2 ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < hi, getS sn (dlay.dAddr j) FP_L_W = D2 j) ∧
        (∀ i j, i < hi → j < i → getS sn (dlay.muAddr i j) FP_L_MU = MU2 i j) := by
    intro _ R MU D s hpLo_eq hpHi_eq hdir_p0 hsnap hlat hinv hgsR hrowsR hpc hregs hst hstk hhdr hB hD hMU
    obtain ⟨bD3_pmin, hpow3, hbD3_plb⟩ := pWin_bD3_local_bound hlo_pLo
      (⟨hpLo_base, by omega⟩ : pLo ≤ base ∧ base ≤ pHi)
      (⟨by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega, by dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega⟩ : pLo ≤ cut ∧ cut ≤ pHi)
      (⟨by omega, hstop_pHi⟩ : pLo ≤ stop ∧ stop ≤ pHi) hpHi_hi hhi_k hd3_pos hd3_le hpLo_eq hpHi_eq hinv
    obtain ⟨s1, R1, MU1, D1, r1, hpc1, hx6_1, hregs1, hst1, hstk1, hhdr1, hmem1, hlat1, hinv1, hsnap1,
        hplo1, hphi1, hlt1, hge1, hgs1, hrows1, hdt1, hsod1, hbD1, hcl0_1, hcl1_1, hB1, hD1, hMU1⟩ :=
      run_sd_inner_lp_clean dlay p B0 R_snap R_p hA hsp1 hsp hmode hb1_2 hlo_def hhi_def hlo_pLo hpLo_base
        hs_lo hs_hi hmaxS_le (hmaxS_144.trans (by decide)) hstop_pHi hpHi_hi hhi_k hCg_ge hCg_le hSg1 hSg_le hCS
        hbd_pLo hbd_pHi hp3_prof hfrs_lt hfrs_sp hdisj_p hbD3_plb hchildP0 hchildP1 hchildP2
        (fuelOfD d3) R MU D s hpow3 hpLo_eq hpHi_eq hdir_p0 hsnap hlat hinv hgsR hrowsR hpc hregs hst hstk hhdr hB hD hMU
    obtain ⟨sa, passed, R2, MU2, D2, r_tail, hpca, hx10a, hregsa, hsta, hstka, hhdra, hmema, hlat2, hinv2, hsnap2,
        hplo2, hphi2, hlt2, hge2, hgs2, hrows2, hdt2, hsod2, hbD2, hcl2, hdrop2, _, hBa, hDa, hMUa⟩ :=
      run_sd_tail dlay p B0 R_snap hA hsp hmode (Or.inr rfl) (fun h => by omega) (fun _ => hsp1) (fun h => by omega)
        hlo_def hhi_def hb1_2 hb1_144 hpb_lo hpb_hi (by omega) hs_lo hs_cap hsCap_le hsCap_144 (by omega) hhi_k
        hCg_ge hCg_le hSg1 hSg_le hCS hcert hfrs_lt hfrs_sp hdisj_p R1 MU1 D1 s1 hsnap1 hlat1 hinv1 hgs1 hrows1
        hpc1 hx6_1 hregs1 hst1 hstk1 hhdr1 (fun hm0 => by simpa [hm0] using hcl0_1 hm0) (fun hm1 => by simpa [hm1] using hcl1_1 hm1) hB1 hD1 hMU1
    have hmem_s_a : MemExcept s sa (SlideRunMod dlay sp) := hmem1.trans hmema
    have hdt_s_a : DirtyTrack dlay 954 1000 sp frs R R2 s sa := dirtyTrack_compose_frame hdisj_p hdt1 hdt2 hbD2
    have hsod_s_a : ∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R R2 m hm := fun m hm ho =>
      spanOrDropB_compose_le hm (hsod1 m hm ho) (hsod2 m hm ho) (hbD2 m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h)))
    have hbD_s_a : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat R2) m ≤ bD (gramMat R) m := fun m hm hc =>
      (hbD2 m hm hc).trans (hbD1 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))))
    have hdir_mono : (if rdW s1 (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else (fuel3Mid + 1) * cyPass) ≤
        if rdW sa (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else (fuel3Mid + 1) * cyPass := by
      by_cases h1 : rdW s1 (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0
      · simp [h1]
      · have h1_eq1 : rdW s1 (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 1 := by
          rcases (hdt1 ⟨sp - 1, by omega⟩ (by dsimp; omega)).2 hdir_p0 with ⟨hz, _⟩ | ⟨hd1, _⟩
          · exact absurd hz h1
          · exact hd1
        have ha_ne0 : rdW sa (dlay.frameDirty (sp - 1)) ≠ BitVec.ofNat 64 0 := by
          rw [(hdt2 ⟨sp - 1, by omega⟩ (by dsimp; omega)).1 h1_eq1]; decide
        simp [h1, ha_ne0]
    cases passed
    · obtain ⟨spop, r_pop_br, hpc_pop, hm_pop, hr_pop_br⟩ := step_beq_ex (regions := regions) (idx := 3313) (target := lbl_sd_pop) (by omega) hpca dec_3313
        (Or.inl ⟨by rw [hx10a, getReg_x0]; rfl, pc_branch_fwd (idx := 3313) (off := 16) (target := 3317) (by decide) (by omega)⟩)
      have hcy_p : (fuelOfD d3 * cyPass + if rdW s1 (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else (fuel3Mid + 1) * cyPass) +
          (1 + cySDTail k sCap maxSwaps BuP BuD nodeCapFinal) + 1 ≤
          cyOne + if rdW spop (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else (fuel3Mid + 1) * cyPass := by
        rw [rdW_of_mem_eq hm_pop]; dsimp [cyOne]; rw [cyOneClean_eq, Nat.succ_mul (fuelOfD d3)]; omega
      exact ⟨spop, R2, MU2, D2, ((r1.thenDo r_tail).thenDo (GuardedRunsLe.of_exact r_pop_br)).mono hcy_p hcy_p,
        FPRegs.of_sregs (fun r _ => hr_pop_br r) hregsa, sdStatic_of_mem_eq hsta hm_pop,
        hasSDStack_of_mem_eq hstka hm_pop, hhdra.of_mem_eq hm_pop, hmem_s_a.trans (MemExcept.of_mem_eq hm_pop _),
        hlat2, hinv2, hsnap2, hplo1.trans hplo2, hphi1.trans hphi2,
        fun r hr => (hlt2 r hr).trans (hlt1 r hr), fun r hr hrk => (hge2 r hr hrk).trans (hge1 r hr hrk),
        hgs2, hrows2,
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_a (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm_pop _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm_pop _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R2 r hr⟩⟩⟩),
        hsod_s_a, hbD_s_a, Or.inl ⟨hpc_pop, fun _ => hcl2 rfl rfl⟩,
        fun r c hr hc => by rw [getS_of_mem_eq hm_pop]; exact hBa r c hr hc,
        fun j hj => by rw [getS_of_mem_eq hm_pop]; exact hDa j hj,
        fun i j hi_lt hij => by rw [getS_of_mem_eq hm_pop]; exact hMUa i j hi_lt hij⟩
    · -- `passed = true`: 3313 not taken → 3314..3316 → `lbl_rep_chk` (3729..3736)
      obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_beq_ex (regions := regions) (idx := 3313) (target := 3314) (by omega) hpca dec_3313
        (Or.inr ⟨by rw [hx10a, getReg_x0]; decide, rfl⟩)
      obtain ⟨t2, rt2, hpct2, hmt2, hregst2, hx5_t2, hx6_t2, _⟩ := call_load_fp dlay (idx := 3314) (sp := sp + 1)
        (by omega) (by omega) (by omega) hpct1 dec_3314
        (pc_jal_bwd (idx := 3314) (off := 2091576) (target := 1920) (by decide) (by decide) (by omega) (by omega))
        (FPRegs.of_sregs (fun r _ => hrt1 r) hregsa) ((rdW_of_mem_eq hmt1 _).trans hstka.hsp_w)
      have hx6_t2v : t2.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_t2
      obtain ⟨t3, rt3, hpct3, hmt3, hx7_t3, hrt3⟩ := step_ld_ex (idx := 3315) (addr := dlay.frameAddr sp + 48) (by omega) hpct2 dec_3315
        (by rw [hx6_t2v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) hf_48r.1 hf_48r.2.1 hf_48r.2.2 (by decide)
      obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ := step_j_ex (regions := regions) (idx := 3316) (target := lbl_rep_chk) (by omega) hpct3 dec_3316
        (pc_jal_fwd (idx := 3316) (off := 1652) (target := 3729) (by decide) (by omega))
      obtain ⟨t5, rt5, hpct5, hmt5, hrt5⟩ := step_beq_ex (regions := regions) (idx := 3729) (target := 3730) (by omega) hpct4 dec_3729
        (Or.inr ⟨by rw [hrt4 .x7, hx7_t3, rdW_of_mem_eq (hmt2.trans hmt1), hhdra.hrep, getReg_x0]; decide, rfl⟩)
      obtain ⟨t6, rt6, hpct6, hmt6, hx28_t6, hrt6⟩ := step_ld_ex (idx := 3730) (addr := dlay.db + 192) (by omega) hpct5 dec_3730
        (by rw [hrt5 .x5, hrt4 .x5, hrt3 .x5 (by decide), hx5_t2, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)]) hdb24r.1 hdb24r.2.1 hdb24r.2.2 (by decide)
      obtain ⟨t7, rt7, hpct7, hmt7, hx29_t7, hrt7⟩ := step_li_nat_ex (regions := regions) (idx := 3731) (rd := .x29) (rd_nat := 2) (by omega) hpct6 dec_3731 (by decide) (by decide) (by decide)
      have hmt6_a : t6.mem = sa.mem := hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))
      have hx28_t7 : t7.getReg .x28 = BitVec.ofNat 64 (sp + 1) := by
        rw [hrt7 .x28 (by decide), hx28_t6, rdW_of_mem_eq (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))), hstka.hsp_w]
      obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ := step_blt_ex (regions := regions) (idx := 3732) (target := 3733) (by omega) hpct7 dec_3732
        (Or.inr ⟨by rw [hx28_t7, hx29_t7]; intro hlt; have := (bv64_slt_of_nat_lt63_sd (by omega) (by decide)).mp hlt; omega, rfl⟩)
      have hx6_t8 : t8.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) :=
        (hrt8 .x6).trans ((hrt7 .x6 (by decide)).trans ((hrt6 .x6 (by decide)).trans ((hrt5 .x6).trans ((hrt4 .x6).trans ((hrt3 .x6 (by decide)).trans hx6_t2v)))))
      obtain ⟨t9, rt9, hpct9, hmt9, hx28_t9, hrt9⟩ := step_ld_ex (idx := 3733) (addr := dlay.frameDirty (sp - 1)) (by omega) hpct8 dec_3733
        (by rw [hx6_t8, show (4080 : BitVec 12) = BitVec.ofNat 12 (4096 - 16) from rfl,
                bv64_add_sext12_neg_nat (by decide) (by decide) (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; omega), hsub16])
        hf_pdir.1 hf_pdir.2.1 hf_pdir.2.2 (by decide)
      have hmt9_a : t9.mem = sa.mem := hmt9.trans (hmt8.trans (hmt7.trans hmt6_a))
      have hregs_t9 : FPRegs dlay.toFPLayout t9 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrt9 r hne.2.1).trans ((hrt8 r).trans ((hrt7 r hne.2.2).trans ((hrt6 r hne.2.1).trans ((hrt5 r).trans ((hrt4 r).trans (hrt3 r hne.1))))))) hregst2
      have hrun_a_t9 : GuardedRunsLe regions sa t9 32 32 := by
        have h1 := (((((((GuardedRunsLe.of_exact rt1).thenDo rt2).thenDo (GuardedRunsLe.of_exact rt3)).thenDo
          (GuardedRunsLe.of_exact rt4)).thenDo (GuardedRunsLe.of_exact rt5)).thenDo (GuardedRunsLe.of_exact rt6)).thenDo
          (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)
        exact (h1.thenDo (GuardedRunsLe.of_exact rt9)).mono (by omega) (by omega)
      have hx28_t9v : t9.getReg .x28 = rdW sa (dlay.frameDirty (sp - 1)) := by
        rw [hx28_t9, rdW_of_mem_eq (hmt8.trans (hmt7.trans hmt6_a))]
      by_cases hdir_pa : rdW sa (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0
      · -- Parent still clean → `3734` not taken → `3735: J lbl_sd_frame_start`!
        obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ := step_bne_ex (regions := regions) (idx := 3734) (target := 3735) (by omega) hpct9 dec_3734
          (Or.inr ⟨by rw [hx28_t9v, hdir_pa, getReg_x0], rfl⟩)
        obtain ⟨t11, rt11, hpct11, hmt11, hrt11⟩ := step_j_ex (regions := regions) (idx := 3735) (target := lbl_sd_frame_start) (by omega) hpct10 dec_3735
          (pc_jal_bwd (idx := 3735) (off := 2094712) (target := 3125) (by decide) (by decide) (by omega) (by omega))
        have hmt11_a : t11.mem = sa.mem := hmt11.trans (hmt10.trans hmt9_a)
        have hdir_t11 : rdW t11 (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 := (rdW_of_mem_eq hmt11_a _).trans hdir_pa
        have htr_a := (hdt_s_a ⟨sp - 1, by omega⟩ (by dsimp; omega)).2 hdir_p0
        have hpLo_2 : PrefixSpanEqB R_p R2 pLo (by omega) := by
          rcases htr_a with ⟨_, hsp_all⟩ | ⟨hd1, _⟩
          · exact hpLo_eq.trans (hsp_all pLo (by omega) hbd_pLo).2
          · exact absurd hdir_pa (by rw [hd1]; decide)
        have hpHi_2 : PrefixSpanEqB R_p R2 pHi (by omega) := by
          rcases htr_a with ⟨_, hsp_all⟩ | ⟨hd1, _⟩
          · exact hpHi_eq.trans (hsp_all pHi (by omega) hbd_pHi).2
          · exact absurd hdir_pa (by rw [hd1]; decide)
        have hdrop_tgt : (1000 : Int) * bD (gramMat R2) (if mode = 0 then base + 1 else stop - 1) <
            (954 : Int) * bD (gramMat R) (if mode = 0 then base + 1 else stop - 1) := by
          have h1 := hdrop2 rfl rfl
          have h2 := hbD1 (if mode = 0 then base + 1 else stop - 1) (by rcases hmode with rfl|rfl <;> simp <;> omega) (Or.inr (Or.inr (Or.inr rfl)))
          linarith
        have hrun_t10_11 : GuardedRunsLe regions t9 t11 2 2 :=
          (GuardedRunsLe.of_exact rt10).thenDo (GuardedRunsLe.of_exact rt11)
        have hcy_c : (fuelOfD d3 * cyPass + if rdW s1 (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else (fuel3Mid + 1) * cyPass) +
            (1 + cySDTail k sCap maxSwaps BuP BuD nodeCapFinal) + 32 + 2 ≤
            cyOne + if rdW t11 (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else (fuel3Mid + 1) * cyPass := by
          rw [hdir_t11]; simp only [↓reduceIte, add_zero]
          have hdir_s1_0 : rdW s1 (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 := by
            by_contra hnz
            rcases (hdt1 ⟨sp - 1, by omega⟩ (by dsimp; omega)).2 hdir_p0 with ⟨hz, _⟩ | ⟨hd1, _⟩
            · exact hnz hz
            · exact absurd ((hdt2 ⟨sp - 1, by omega⟩ (by dsimp; omega)).1 hd1) (by rw [hdir_pa]; decide)
          simp only [hdir_s1_0, ↓reduceIte, add_zero]
          dsimp [cyOne]; rw [cyOneClean_eq, Nat.succ_mul (fuelOfD d3)]; omega
        exact ⟨t11, R2, MU2, D2, (((r1.thenDo r_tail).thenDo hrun_a_t9).thenDo hrun_t10_11).mono hcy_c hcy_c,
          FPRegs.of_sregs (fun r _ => (hrt11 r).trans (hrt10 r)) hregs_t9,
          sdStatic_of_mem_eq hsta hmt11_a, hasSDStack_of_mem_eq hstka hmt11_a, hhdra.of_mem_eq hmt11_a,
          hmem_s_a.trans (MemExcept.of_mem_eq hmt11_a _), hlat2, hinv2, hsnap2, hplo1.trans hplo2, hphi1.trans hphi2,
          fun r hr => (hlt2 r hr).trans (hlt1 r hr), fun r hr hrk => (hge2 r hr hrk).trans (hge1 r hr hrk),
          hgs2, hrows2,
          DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_a (fun _ _ => ⟨fun h => (rdW_of_mem_eq hmt11_a _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hmt11_a _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R2 r hr⟩⟩⟩),
          hsod_s_a, hbD_s_a, Or.inr ⟨hpct11, hdir_t11, hpLo_2, hpHi_2, hdrop_tgt⟩,
          fun r c hr hc => by rw [getS_of_mem_eq hmt11_a]; exact hBa r c hr hc,
          fun j hj => by rw [getS_of_mem_eq hmt11_a]; exact hDa j hj,
          fun i j hi_lt hij => by rw [getS_of_mem_eq hmt11_a]; exact hMUa i j hi_lt hij⟩
      · -- Parent became dirty (`hdir_pa`) → `3734` taken to `3736 → lbl_sd_pop`!
        obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ := step_bne_ex (regions := regions) (idx := 3734) (target := 3736) (by omega) hpct9 dec_3734
          (Or.inl ⟨by rw [hx28_t9v, getReg_x0]; exact hdir_pa, pc_branch_fwd (idx := 3734) (off := 8) (target := 3736) (by decide) (by omega)⟩)
        obtain ⟨t11, rt11, hpct11, hmt11, hrt11⟩ := step_j_ex (regions := regions) (idx := 3736) (target := lbl_sd_pop) (by omega) hpct10 dec_3736
          (pc_jal_bwd (idx := 3736) (off := 2095476) (target := 3317) (by decide) (by decide) (by omega) (by omega))
        have hmt11_a : t11.mem = sa.mem := hmt11.trans (hmt10.trans hmt9_a)
        have hdir_t11_ne : rdW t11 (dlay.frameDirty (sp - 1)) ≠ BitVec.ofNat 64 0 := by rw [rdW_of_mem_eq hmt11_a]; exact hdir_pa
        have hcy_d : (fuelOfD d3 * cyPass + if rdW s1 (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else (fuel3Mid + 1) * cyPass) +
            (1 + cySDTail k sCap maxSwaps BuP BuD nodeCapFinal) + 32 + 1 + 1 ≤
            cyOne + if rdW t11 (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else (fuel3Mid + 1) * cyPass := by
          rw [ite_eq_right hdir_t11_ne]; rw [ite_eq_right hdir_pa] at hdir_mono
          dsimp [cyOne]; rw [cyOneClean_eq, Nat.succ_mul (fuelOfD d3)]; omega
        exact ⟨t11, R2, MU2, D2, ((((r1.thenDo r_tail).thenDo hrun_a_t9).thenDo (GuardedRunsLe.of_exact rt10)).thenDo (GuardedRunsLe.of_exact rt11)).mono hcy_d hcy_d,
          FPRegs.of_sregs (fun r _ => (hrt11 r).trans (hrt10 r)) hregs_t9,
          sdStatic_of_mem_eq hsta hmt11_a, hasSDStack_of_mem_eq hstka hmt11_a, hhdra.of_mem_eq hmt11_a,
          hmem_s_a.trans (MemExcept.of_mem_eq hmt11_a _), hlat2, hinv2, hsnap2, hplo1.trans hplo2, hphi1.trans hphi2,
          fun r hr => (hlt2 r hr).trans (hlt1 r hr), fun r hr hrk => (hge2 r hr hrk).trans (hge1 r hr hrk),
          hgs2, hrows2,
          DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_a (fun _ _ => ⟨fun h => (rdW_of_mem_eq hmt11_a _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hmt11_a _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R2 r hr⟩⟩⟩),
          hsod_s_a, hbD_s_a, Or.inl ⟨hpct11, fun hz => absurd hz hdir_t11_ne⟩,
          fun r c hr hc => by rw [getS_of_mem_eq hmt11_a]; exact hBa r c hr hc,
          fun j hj => by rw [getS_of_mem_eq hmt11_a]; exact hDa j hj,
          fun i j hi_lt hij => by rw [getS_of_mem_eq hmt11_a]; exact hMUa i j hi_lt hij⟩
  intro rem1
  induction rem1 with
  | zero =>
    intro R MU D s hpow1 hpLo_eq hpHi_eq hdir_p0 hsnap hlat hinv hgsR hrowsR hpc hregs hst hstk hhdr hB hD hMU
    cases hfr : isFrozen
    · exfalso
      have h1 := hpow1 hfr; simp only [pow_zero, one_mul] at h1
      have hlb := hbD1_lb hfr R hinv.hdet hsnap hpLo_eq hpHi_eq
      linarith
    · obtain ⟨sn, R2, MU2, D2, rn, hregsn, hstn, hstkn, hhdrn, hmemn, hlat2, hinv2, hsnap2,
          hplo2, hphi2, hlt2, hge2, hgs2, hrows2, hdtn, hsodn, hbDn, houtn, hBn, hDn, hMUn⟩ :=
        hone 0 R MU D s hpLo_eq hpHi_eq hdir_p0 hsnap hlat hinv hgsR hrowsR hpc hregs hst hstk hhdr hB hD hMU
      rcases houtn with ⟨hpc_pop, hcln⟩ | ⟨_, hdir_sn0, _, _, hdrop_tgt⟩
      · obtain ⟨sf, r_pop, hpcf, hregsf, hstf, hstkf, hmem_pop⟩ := run_sd_pop dlay hsp hret hfrs_lt hpc_pop hregsn hstn hstkn hhdrn
        have hdir_eq : rdW sf (dlay.frameDirty (sp - 1)) = rdW sn (dlay.frameDirty (sp - 1)) :=
          hmem_pop _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
        have hpres := mem_preserve_BDMU_of_db192 dlay hhi_k hmem_pop
        have hdt_s_f : DirtyTrack dlay 954 1000 sp frs R R2 s sf :=
          DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdtn (fun sl _ => by
            have heq := hmem_pop (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
              (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
            exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R2 r hr⟩⟩⟩)
        exact ⟨sf, R2, MU2, D2, 0, le_rfl, fun h => Bool.noConfusion h,
          (rn.thenDo r_pop).mono (by rw [hdir_eq]; omega) (by rw [hdir_eq]; omega),
          hpcf, hregsf, hstf, hstkf, hmemn.trans (hmem_pop.mono fun _ h => Or.inr (Or.inl h)),
          hlat2, hinv2, hsnap2, hplo2, hphi2, hlt2, hge2, hgs2, hrows2, hdt_s_f, hsodn, hbDn,
          fun hz => hcln (hdir_eq.symm.trans hz),
          fun r c hr hc => (hpres.1 r c hr hc).trans (hBn r c hr hc),
          fun j hj => (hpres.2.1 j hj).trans (hDn j hj),
          fun i j hi_lt hij => (hpres.2.2 i j hi_lt hij).trans (hMUn i j hi_lt hij)⟩
      · -- Contradiction: `isFrozen = true` implies `tgt` is a parent boundary, so `hdir_sn0` forces `bD R2 tgt = bD R tgt`!
        exfalso
        have htr := (hdtn ⟨sp - 1, by omega⟩ (by dsimp; omega)).2 hdir_p0
        rcases htr with ⟨_, hsp_all⟩ | ⟨hd1, _⟩
        · have heq := (hsp_all (if mode = 0 then base + 1 else stop - 1) (by rcases hmode with rfl|rfl <;> simp <;> omega) (hfrz hfr)).1
          have hpos := bD_gram_pos R hinv.hdet (m := if mode = 0 then base + 1 else stop - 1) (by rcases hmode with rfl|rfl <;> simp <;> omega)
          linarith
        · exact absurd hdir_sn0 (by rw [hd1]; decide)
  | succ rem1' ih =>
    intro R MU D s hpow1 hpLo_eq hpHi_eq hdir_p0 hsnap hlat hinv hgsR hrowsR hpc hregs hst hstk hhdr hB hD hMU
    obtain ⟨sn, R2, MU2, D2, rn, hregsn, hstn, hstkn, hhdrn, hmemn, hlat2, hinv2, hsnap2,
        hplo2, hphi2, hlt2, hge2, hgs2, hrows2, hdtn, hsodn, hbDn, houtn, hBn, hDn, hMUn⟩ :=
      hone (rem1' + 1) R MU D s hpLo_eq hpHi_eq hdir_p0 hsnap hlat hinv hgsR hrowsR hpc hregs hst hstk hhdr hB hD hMU
    rcases houtn with ⟨hpc_pop, hcln⟩ | ⟨hpc_loop, hdir_sn0, hpLo_2, hpHi_2, hdrop_tgt⟩
    · obtain ⟨sf, r_pop, hpcf, hregsf, hstf, hstkf, hmem_pop⟩ := run_sd_pop dlay hsp hret hfrs_lt hpc_pop hregsn hstn hstkn hhdrn
      have hdir_eq : rdW sf (dlay.frameDirty (sp - 1)) = rdW sn (dlay.frameDirty (sp - 1)) :=
        hmem_pop _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
      have hpres := mem_preserve_BDMU_of_db192 dlay hhi_k hmem_pop
      have hdt_s_f : DirtyTrack dlay 954 1000 sp frs R R2 s sf :=
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdtn (fun sl _ => by
          have heq := hmem_pop (dlay.frameDirty sl.val) (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
            (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R2 r hr⟩⟩⟩)
      have hpow_out : isFrozen = false → (954 : ℚ) ^ (rem1' + 1) * (bD (gramMat R2) (if mode = 0 then base + 1 else stop - 1) : ℚ) < (1000 : ℚ) ^ (rem1' + 1) * bD1_min :=
        fun hf => pow954_mono_q (hpow1 hf) (hbDn _ (by rcases hmode with rfl|rfl <;> simp <;> omega) (Or.inr (Or.inr rfl)))
      exact ⟨sf, R2, MU2, D2, rem1' + 1, le_rfl, hpow_out,
        (rn.thenDo r_pop).mono (by rw [hdir_eq, Nat.sub_self]; omega) (by rw [hdir_eq, Nat.sub_self]; omega),
        hpcf, hregsf, hstf, hstkf, hmemn.trans (hmem_pop.mono fun _ h => Or.inr (Or.inl h)),
        hlat2, hinv2, hsnap2, hplo2, hphi2, hlt2, hge2, hgs2, hrows2, hdt_s_f, hsodn, hbDn,
        fun hz => hcln (hdir_eq.symm.trans hz),
        fun r c hr hc => (hpres.1 r c hr hc).trans (hBn r c hr hc),
        fun j hj => (hpres.2.1 j hj).trans (hDn j hj),
        fun i j hi_lt hij => (hpres.2.2 i j hi_lt hij).trans (hMUn i j hi_lt hij)⟩
    · simp only [hdir_sn0, ↓reduceIte, add_zero] at rn
      obtain ⟨sf, Rf, MUf, Df, rem1_out, hrem_le, hpow_out, rf, hpcf, hregsf, hstf, hstkf, hmemf, hlatf, hinvf, hsnapf,
          hplof, hphif, hltf, hgef, hgsf, hrowsf, hdtf, hsodf, hbDf, hclf, hBf, hDf, hMUf⟩ :=
        ih R2 MU2 D2 sn (fun hf => pow954_step_q (hpow1 hf) hdrop_tgt) hpLo_2 hpHi_2 hdir_sn0 hsnap2 hlat2 hinv2 hgs2 hrows2
          hpc_loop hregsn hstn hstkn hhdrn hBn hDn hMUn
      have hcy : cyOne + (30 + (1 + (rem1' - rem1_out)) * cyOne +
            if rdW sf (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else (fuel3Mid + 1) * cyPass) ≤
          30 + (1 + (rem1' + 1 - rem1_out)) * cyOne +
            if rdW sf (dlay.frameDirty (sp - 1)) = BitVec.ofNat 64 0 then 0 else (fuel3Mid + 1) * cyPass := by
        have hm : (1 + (rem1' + 1 - rem1_out)) * cyOne = cyOne + (1 + (rem1' - rem1_out)) * cyOne := by
          rw [show 1 + (rem1' + 1 - rem1_out) = 1 + (1 + (rem1' - rem1_out)) by omega, Nat.add_mul, one_mul]
        rw [hm]; omega
      exact ⟨sf, Rf, MUf, Df, rem1_out, by omega, hpow_out, (rn.thenDo rf).mono hcy hcy,
        hpcf, hregsf, hstf, hstkf, hmemn.trans hmemf, hlatf, hinvf, hsnapf, hplo2.trans hplof, hphi2.trans hphif,
        fun r hr => (hltf r hr).trans (hlt2 r hr), fun r hr hrk => (hgef r hr hrk).trans (hge2 r hr hrk),
        hgsf, hrowsf, dirtyTrack_compose_frame hdisj_p hdtn hdtf hbDf,
        fun m hm ho => spanOrDropB_compose_le hm (hsodn m hm ho) (hsodf m hm ho) (hbDf m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
        fun m hm hc => (hbDf m hm hc).trans (hbDn m hm hc), hclf, hBf, hDf, hMUf⟩

/-- Verified Top-Level Outer Execution (`sp = 0, rep = 0`, single pass + `run_sd_tail` + `lbl_rep_chk` exit + `run_sd_pop`). -/
theorem run_sd_outer_lp_top {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 R_snap : Fin k → Fin k → Int)
    {maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23 : Nat}
    (hA : SDCtrlArith p B0 maxSwaps BuP BuD PhiP UinitD MinitD fuel1 fuel3 nodeCapLLL21 nodeCapLLL22 nodeCapLLL23)
    {ret mode base stop b1 pbCap maxS sCap cyP0Base cyP0Unit nodeCapP3 nodeCapFinal deltaB d3 : Nat}
    {Cg Sg bD_edge_min : ℚ} {cyP1At cyP2At : Nat → Nat} {frs frs' : Fin 5 → SDBoundaries}
    (hmode : mode = 0 ∨ mode = 1) (htrim_ce : checkTrimCE b1 (stop - base) = true)
    (hb1_2 : 2 ≤ b1) (hb1_144 : b1 ≤ 144) (hpb_lo : b1 < pbCap) (hpb_hi : pbCap ≤ 2 * b1 - 1)
    (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ maxS) (hs_cap : stop - base ≤ sCap)
    (hmaxS_le : maxS ≤ 2 * b1) (hsCap_le : sCap ≤ 2 * b1) (hmaxS_144 : maxS ≤ 160) (hsCap_144 : sCap ≤ 160)
    (hstop_k : stop ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hCg_ge : 1 ≤ Cg) (hCg_le : Cg ≤ p.C_gap) (hSg1 : 1 ≤ Sg) (hSg_le : Sg ≤ p.S_gap) (hCS : Cg ≤ Sg ^ 2)
    (hd3_pos : 1 ≤ d3) (hd3_le : ((if mode = 0 then base + b1 else stop - b1) - base) * (stop - (if mode = 0 then base + b1 else stop - b1)) ≤ d3)
    (hcert : ∀ (s' : Nat) (gsRatio : Nat → ℝ), b1 < s' → s' ≤ sCap → (∀ u < s', 0 < gsRatio u) →
      SlideDualProfile160Base s' b1 pbCap 6059441 809523 (fun j => Real.log (gsRatio j)) →
      ChernoffProfileProvider s' nodeCapFinal gsRatio ∧ (∀ j < s', gsLoBound s' ≤ gsRatio j))
    (hp3_prof : ∀ (q : Nat) (gsRatio : Nat → ℝ), 2 ≤ q → q ≤ min (2 * b1 - 1) (stop - base) - (b1 - 1) →
      (∀ j < q, 0 < gsRatio j) → gsRatio 0 = 1 → (∀ j < q, ((200 : ℝ) / 287) ^ j ≤ gsRatio j) →
      (∀ j, 2 ≤ j → j < q →
        (∑ u ∈ Finset.Ico 1 j, Real.log (gsRatio u)) - ((j - 1 : Nat) : ℝ) * Real.log (gsRatio j) ≤
          ((j * (lnGbCENat144 j + 809523) : Nat) : ℝ) / 16777216) →
      (∃ ch : ChernoffProfile q gsRatio, ch.nodeUB ≤ nodeCapP3 ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
      (∀ j < q, gsLoBound q ≤ gsRatio j))
    {hb_lt : base < 2 ^ 63 ∧ (if mode = 0 then base + b1 else stop - b1) < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_sp : frs' 0 = ⟨base, if mode = 0 then base + b1 else stop - b1, stop, hb_lt⟩)
    (hchildP0_at : ∀ (rem1_cur : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) {s : State},
      let cut := if mode = 0 then base + b1 else stop - b1
      let p0a := if mode = 0 then base else cut
      let p0stop := if mode = 0 then cut else stop
      (0 < cyP0Unit → (954 : ℚ) ^ rem1_cur * (bD (gramMat R) (if mode = 0 then base + 1 else stop - 1) : ℚ) < (1000 : ℚ) ^ rem1_cur * bD_edge_min) →
      F0Snap R_snap R 1 base stop Cg p.alpha → SameRowLat R B0 → FPCholeskyInvGap R MU D base Cg stop FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) → (∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2) →
      rdW s (dlay.frameDirty 0) = BitVec.ofNat 64 0 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run) → s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 3135) →
      s.getReg .x10 = BitVec.ofNat 64 mode → s.getReg .x11 = BitVec.ofNat 64 p0a →
      s.getReg .x12 = BitVec.ofNat 64 p0stop → s.getReg .x13 = BitVec.ofNat 64 1 →
      FPRegs dlay.toFPLayout s → SDStatic dlay s → HasSDStack dlay 1 frs' s →
      rdW s (dlay.frameAddr 0 + 32) = BitVec.ofNat 64 b1 →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < stop, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < stop → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int) (rem1_next : Nat),
        rem1_next ≤ rem1_cur ∧
        (0 < cyP0Unit → (954 : ℚ) ^ rem1_next * (bD (gramMat Rf) (if mode = 0 then base + 1 else stop - 1) : ℚ) < (1000 : ℚ) ^ rem1_next * bD_edge_min) ∧
        let cy := cyP0Base + (rem1_cur - rem1_next) * cyP0Unit + if rdW sf (dlay.frameDirty 0) = BitVec.ofNat 64 0 then 0 else deltaB
        GuardedRunsLe regions s sf cy cy ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * 3135) ∧
        FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 1 frs' sf ∧ MemExcept s sf (SlideRunMod dlay 1) ∧
        SameRowLat Rf B0 ∧ FPCholeskyInvGap Rf MUf Df base Cg stop FP_P p.alpha ∧ F0Snap R_snap Rf 1 base stop Cg p.alpha ∧
        PrefixSpanEqB R Rf base (by omega) ∧ PrefixSpanEqB R Rf stop hstop_k ∧
        (∀ r (hr : r < base), Rf ⟨r, by omega⟩ = R ⟨r, by omega⟩) ∧
        (∀ r (_hr : stop ≤ r) (hrk : r < k), Rf ⟨r, hrk⟩ = R ⟨r, hrk⟩) ∧
        (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧ (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
        DirtyTrack dlay 954 1000 1 frs' R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ p0a ∨ p0stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ p0a ∨ p0stop ≤ m ∨ m = if mode = 0 then p0a + 1 else p0stop - 1) → bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        (rdW sf (dlay.frameDirty 0) = BitVec.ofNat 64 0 →
          (mode = 0 → PrimalCleanFP 9529 10000 Rf p0a p0stop) ∧ (mode = 1 → DualCleanFP 9529 10000 Rf p0a p0stop)) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < stop, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < stop → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j))
    (hchildP1 : ChildRunnerWin dlay p B0 R_snap 0 base stop b1 Cg Sg frs'
      (fun cmode ca cstop =>
        (mode = 0 → cmode = 1 ∧ ca = (if mode = 0 then base + b1 else stop - b1) ∧
          (if mode = 0 then base + b1 else stop - b1) + 2 ≤ cstop ∧ cstop ≤ stop) ∧
        (mode = 1 → cmode = 0 ∧ base ≤ ca ∧ ca + 2 ≤ (if mode = 0 then base + b1 else stop - b1) ∧
          cstop = (if mode = 0 then base + b1 else stop - b1)))
      cyP1At deltaB)
    (hchildP2 : ChildRunnerWin dlay p B0 R_snap 0 base stop b1 Cg Sg frs'
      (fun cmode ca cstop =>
        (mode = 0 → cmode = 1 ∧ ca = base + 1 ∧ base + 3 ≤ cstop ∧
          cstop ≤ (if mode = 0 then base + b1 else stop - b1) + 1) ∧
        (mode = 1 → cmode = 0 ∧ (if mode = 0 then base + b1 else stop - b1) - 1 ≤ ca ∧
          ca + 2 ≤ stop - 1 ∧ cstop = stop - 1))
      cyP2At deltaB)
    (rem1_init : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State)
    (hpow1_init : 0 < cyP0Unit → (954 : ℚ) ^ rem1_init * (bD (gramMat R) (if mode = 0 then base + 1 else stop - 1) : ℚ) < (1000 : ℚ) ^ rem1_init * bD_edge_min)
    (hsnap : F0Snap R_snap R 1 base stop Cg p.alpha)
    (hlat : SameRowLat R B0) (hinv : FPCholeskyInvGap R MU D base Cg stop FP_P p.alpha)
    (hgsR : ∀ r (hr : r < k), gsSqQ R r hr ≤ p.M_sq_0) (hrowsR : ∀ r (hr : r < k), rowSqQ R r hr ≤ p.S1 ^ 2)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start))
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay 1 frs' s)
    (hhdr : FrameHdr dlay 0 ret mode base stop b1 (if mode = 0 then base + b1 else stop - b1) 0 s)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩)
    (hD : ∀ j < stop, getS s (dlay.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < stop → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) :
    let cyPass := 220 + (75 + cyP0Base) + cyLoopSum (maxS - 1 - b1) cyP1At +
        cyLoopSum (b1 - 1) cyP2At + cyDirectStep k maxS maxSwaps BuP BuD nodeCapP3 + deltaB
    let cy := 80 + (fuelOfD d3 + 1) * cyPass + rem1_init * cyP0Unit + cySDTail k sCap maxSwaps BuP BuD nodeCapFinal
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf cy cy ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧ SDStatic dlay sf ∧ HasSDStack dlay 0 frs sf ∧
      MemExcept s sf (SlideRunMod dlay 0) ∧
      SameRowLat Rf B0 ∧ FPCholeskyInvGap Rf MUf Df base Cg stop FP_P p.alpha ∧
      (∀ r (hr : r < k), gsSqQ Rf r hr ≤ p.M_sq_0) ∧ (∀ r (hr : r < k), rowSqQ Rf r hr ≤ p.S1 ^ 2) ∧
      (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (mode = 0 → PrimalBlockCE R Rf base stop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < stop, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < stop → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  intro cyPass cy
  let cut := if mode = 0 then base + b1 else stop - b1
  have hdb_lt := dlay.db_lt_pow64
  have hf_48r := dlay.dbHdr82_ok.toRead.word (show 32 + 10 * 0 + 6 < 82 by decide)
  have ha48 : dlay.db + 8 * (32 + 10 * 0 + 6) = dlay.frameAddr 0 + 48 := by unfold FPSlideDualLayout.frameAddr; omega
  rw [ha48] at hf_48r
  have hlo_def : base = (frs' 0).base := by rw [hfrs_sp]
  have hhi_def : stop = (frs' 0).stop := by rw [hfrs_sp]
  have hdisj0 : StackDisjoint mode base stop 0 frs := fun _ h => absurd h (Nat.not_lt_zero _)
  obtain ⟨bD3_min, hpow3, hbD3_lb⟩ := pWin_bD3_local_bound (lo := base) (hi := stop) (pLo := base) (pHi := stop)
    (b1 := base) (b2 := if mode = 0 then base + b1 else stop - b1) (b3 := stop)
    le_rfl ⟨le_rfl, by omega⟩
    ⟨by rcases hmode with rfl|rfl <;> simp <;> omega, by rcases hmode with rfl|rfl <;> simp <;> omega⟩
    ⟨by omega, le_rfl⟩ le_rfl hstop_k hd3_pos (by simp only [Nat.sub_self, zero_mul, mul_zero, zero_add, add_zero]; exact hd3_le)
    hsnap.hpref_lo hsnap.hpref_hi hinv
  obtain ⟨s1, R1, MU1, D1, r1, hpc1, hx6_1, hregs1, hst1, hstk1, hhdr1, hmem1, hlat1, hinv1, hsnap1,
      _, _, _, _, hgs1, hrows1, hbD1, hcl0_1, hcl1_1, hB1, hD1, hMU1⟩ :=
    run_sd_inner_lp_top dlay p B0 R_snap hA (frs := frs) hmode hb1_2 hs_lo hs_hi hmaxS_le (hmaxS_144.trans (by decide)) hstop_k
      hCg_ge hCg_le hSg1 hSg_le hCS hp3_prof hfrs_sp hbD3_lb hchildP0_at hchildP1 hchildP2
      (fuelOfD d3) rem1_init R MU D s hpow3 hpow1_init hsnap hlat hinv hgsR hrowsR hpc hregs hst hstk hhdr hB hD hMU
  obtain ⟨sa, passed, R2, MU2, D2, r_tail, hpca, hx10a, hregsa, hsta, hstka, hhdra, hmema, hlat2, hinv2, _,
      _, _, _, _, hgs2, hrows2, _, _, hbD2, _, _, hce2, hBa, hDa, hMUa⟩ :=
    run_sd_tail dlay p B0 R_snap hA (by decide) hmode (Or.inl rfl) (fun _ => rfl) (fun h => by omega) (fun _ => htrim_ce)
      hlo_def hhi_def hb1_2 hb1_144 hpb_lo hpb_hi le_rfl hs_lo hs_cap hsCap_le hsCap_144 le_rfl hstop_k
      hCg_ge hCg_le hSg1 hSg_le hCS hcert (fun _ h => absurd h (Nat.not_lt_zero _)) hfrs_sp hdisj0
      R1 MU1 D1 s1 hsnap1 hlat1 hinv1 hgs1 hrows1 hpc1 hx6_1 hregs1 hst1 hstk1 hhdr1
      (fun hm0 => by simpa [hm0] using hcl0_1 hm0) (fun hm1 => by simpa [hm1] using hcl1_1 hm1) hB1 hD1 hMU1
  have hpop_state : ∃ spop : State, GuardedRunsLe regions sa spop 29 29 ∧
      spop.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_pop) ∧ spop.mem = sa.mem ∧ FPRegs dlay.toFPLayout spop := by
    cases passed
    · obtain ⟨spop, r_br, hpc_pop, hm_pop, hr_br⟩ := step_beq_ex (regions := regions) (idx := 3313) (target := lbl_sd_pop) (by omega) hpca dec_3313
        (Or.inl ⟨by rw [hx10a, getReg_x0]; rfl, pc_branch_fwd (idx := 3313) (off := 16) (target := 3317) (by decide) (by omega)⟩)
      exact ⟨spop, (GuardedRunsLe.of_exact r_br).mono (by omega) (by omega), hpc_pop, hm_pop, FPRegs.of_sregs (fun r _ => hr_br r) hregsa⟩
    · obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ := step_beq_ex (regions := regions) (idx := 3313) (target := 3314) (by omega) hpca dec_3313
        (Or.inr ⟨by rw [hx10a, getReg_x0]; decide, rfl⟩)
      obtain ⟨t2, rt2, hpct2, hmt2, hregst2, _, hx6_t2, _⟩ := call_load_fp dlay (idx := 3314) (sp := 1)
        (by omega) (by omega) (by omega) hpct1 dec_3314
        (pc_jal_bwd (idx := 3314) (off := 2091576) (target := 1920) (by decide) (by decide) (by omega) (by omega))
        (FPRegs.of_sregs (fun r _ => hrt1 r) hregsa) ((rdW_of_mem_eq hmt1 _).trans hstka.hsp_w)
      obtain ⟨t3, rt3, hpct3, hmt3, hx7_t3, hrt3⟩ := step_ld_ex (idx := 3315) (addr := dlay.frameAddr 0 + 48) (by omega) hpct2 dec_3315
        (by rw [show t2.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr 0) by simpa using hx6_t2,
                show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) hf_48r.1 hf_48r.2.1 hf_48r.2.2 (by decide)
      obtain ⟨t4, rt4, hpct4, hmt4, hrt4⟩ := step_j_ex (regions := regions) (idx := 3316) (target := lbl_rep_chk) (by omega) hpct3 dec_3316
        (pc_jal_fwd (idx := 3316) (off := 1652) (target := 3729) (by decide) (by omega))
      obtain ⟨t5, rt5, hpct5, hmt5, hrt5⟩ := step_beq_ex (regions := regions) (idx := 3729) (target := 3736) (by omega) hpct4 dec_3729
        (Or.inl ⟨by rw [hrt4 .x7, hx7_t3, rdW_of_mem_eq (hmt2.trans hmt1), hhdra.hrep, getReg_x0],
          pc_branch_fwd (idx := 3729) (off := 28) (target := 3736) (by decide) (by omega)⟩)
      obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_j_ex (regions := regions) (idx := 3736) (target := lbl_sd_pop) (by omega) hpct5 dec_3736
        (pc_jal_bwd (idx := 3736) (off := 2095476) (target := 3317) (by decide) (by decide) (by omega) (by omega))
      have hregs_t6 : FPRegs dlay.toFPLayout t6 := FPRegs.of_sregs (fun r hr =>
        (hrt6 r).trans ((hrt5 r).trans ((hrt4 r).trans (hrt3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))))) hregst2
      have hrun_a := (((((GuardedRunsLe.of_exact rt1).thenDo rt2).thenDo (GuardedRunsLe.of_exact rt3)).thenDo
        (GuardedRunsLe.of_exact rt4)).thenDo (GuardedRunsLe.of_exact rt5)).thenDo (GuardedRunsLe.of_exact rt6)
      exact ⟨t6, hrun_a.mono (by omega) (by omega), hpct6, hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))), hregs_t6⟩
  obtain ⟨spop, r_br, hpc_pop, hm_pop, hregs_pop⟩ := hpop_state
  obtain ⟨sf, r_pop, hpcf, hregsf, hstf, hstkf, hmem_pop⟩ :=
    run_sd_pop dlay (by decide) hret (fun _ h => absurd h (Nat.not_lt_zero _)) hpc_pop hregs_pop
      (sdStatic_of_mem_eq hsta hm_pop) (hasSDStack_of_mem_eq hstka hm_pop) (hhdra.of_mem_eq hm_pop)
  have hmem_a_f : MemExcept sa sf (fun a => a = dlay.db + 192) := (MemExcept.of_mem_eq hm_pop _).trans hmem_pop
  have hpres := mem_preserve_BDMU_of_db192 dlay hstop_k hmem_a_f
  have hbD_all : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
      bD (gramMat R2) m ≤ bD (gramMat R) m := fun m hm hc =>
    (hbD2 m hm hc).trans (hbD1 m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))))
  have hce_all : mode = 0 → PrimalBlockCE R R2 base stop := fun hm0 ha2 hst h144 => by
    have hce12 := hce2 rfl hm0 ha2 hst h144
    have hgb_nn : (0 : ℝ) ≤ (primalCEBound144 (stop - base) : ℝ) :=
      (mul_nonneg (by norm_num) (primalCERat144_pos_real (by omega) h144).le).trans
        (ce_9919_le_primalCEBound144 (by omega) h144)
    have hba_le : (bD (gramMat R1) base : ℝ) ≤ (bD (gramMat R) base : ℝ) := by exact_mod_cast hbD1 base (by omega) (Or.inl le_rfl)
    have hbst_le : (bD (gramMat R1) stop : ℝ) ≤ (bD (gramMat R) stop : ℝ) := by exact_mod_cast hbD1 stop hstop_k (Or.inr (Or.inl le_rfl))
    have hpa1 : (0 : ℝ) ≤ (bD (gramMat R1) base : ℝ) := by exact_mod_cast (bD_gram_pos R1 hinv1.hdet (by omega)).le
    have hps1 : (0 : ℝ) ≤ (bD (gramMat R1) stop : ℝ) := by exact_mod_cast (bD_gram_pos R1 hinv1.hdet hstop_k).le
    have he1 : (0 : ℝ) ≤ (((stop - base : Nat) : ℝ) - 1) / ((stop - base : Nat) : ℝ) := by
      have hs1 : (1 : ℝ) ≤ ((stop - base : Nat) : ℝ) := by exact_mod_cast (show 1 ≤ stop - base by omega)
      exact div_nonneg (by linarith) (by linarith)
    have he2 : (0 : ℝ) ≤ (1 : ℝ) / ((stop - base : Nat) : ℝ) := by positivity
    have hr1 := Real.rpow_le_rpow hpa1 hba_le he1
    have hr2 := Real.rpow_le_rpow hps1 hbst_le he2
    have hprod := mul_le_mul hr1 hr2 (Real.rpow_nonneg hps1 _) (Real.rpow_nonneg (le_trans hpa1 hba_le) _)
    calc (bD (gramMat R2) (base + 1) : ℝ)
        ≤ (primalCEBound144 (stop - base) : ℝ) *
            ((bD (gramMat R1) base : ℝ) ^ ((((stop - base : Nat) : ℝ) - 1) / ((stop - base : Nat) : ℝ)) *
             (bD (gramMat R1) stop : ℝ) ^ ((1 : ℝ) / ((stop - base : Nat) : ℝ))) := by linarith
      _ ≤ (primalCEBound144 (stop - base) : ℝ) *
            ((bD (gramMat R) base : ℝ) ^ ((((stop - base : Nat) : ℝ) - 1) / ((stop - base : Nat) : ℝ)) *
             (bD (gramMat R) stop : ℝ) ^ ((1 : ℝ) / ((stop - base : Nat) : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod hgb_nn
      _ = _ := by ring
  have hcy : (fuelOfD d3 * cyPass + rem1_init * cyP0Unit) + (1 + cySDTail k sCap maxSwaps BuP BuD nodeCapFinal) + 29 + 30 ≤ cy := by
    dsimp [cy]; rw [Nat.succ_mul]; omega
  exact ⟨sf, R2, MU2, D2, (((r1.thenDo r_tail).thenDo r_br).thenDo r_pop).mono hcy hcy,
    hpcf, hregsf, hstf, hstkf, (hmem1.trans hmema).trans (hmem_a_f.mono fun _ h => Or.inr (Or.inl h)),
    hlat2, hinv2, hgs2, hrows2, hbD_all, hce_all,
    fun r c hr hc => (hpres.1 r c hr hc).trans (hBa r c hr hc),
    fun j hj => (hpres.2.1 j hj).trans (hDa j hj),
    fun i j hi_lt hij => (hpres.2.2 i j hi_lt hij).trans (hMUa i j hi_lt hij)⟩

/-- Shared Frame Push helper (`lbl_sd_cut_ok = 3110..3124 → lbl_sd_frame_start = 3125`, `sp < 5`, `dbHdr82_ok`). -/
theorem run_sd_push_hdr {regions : MemoryRegions} {k inL outL sp ret mode base stop b1 rep hi : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {frs : Fin 5 → SDBoundaries} {s : State}
    (hsp : sp < 5) (hmode : mode = 0 ∨ mode = 1) (hb1_2 : 2 ≤ b1) (hs_lo : b1 < stop - base)
    (hstop_hi : stop ≤ hi) (hhi_k : hi ≤ k)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_cut_ok))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 rep)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 b1)
    (hx31 : s.getReg .x31 = BitVec.ofNat 64 (if mode = 0 then base + b1 else stop - b1))
    (hregs : FPRegs dlay.toFPLayout s) (hst : SDStatic dlay s) (hstk : HasSDStack dlay sp frs s) :
    let cut := if mode = 0 then base + b1 else stop - b1
    have hb_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63 := by
      have := dlay.hkN; unfold FP_N at this; dsimp [cut]; rcases hmode with rfl|rfl <;> simp <;> omega
    let frs' : Fin 5 → SDBoundaries := fun sl => if sl.val = sp then ⟨base, cut, stop, hb_lt⟩ else frs sl
    ∃ s15 : State, GuardedRunsLe regions s s15 35 35 ∧
      s15.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) ∧
      FPRegs dlay.toFPLayout s15 ∧ SDStatic dlay s15 ∧ HasSDStack dlay (sp + 1) frs' s15 ∧
      FrameHdr dlay sp ret mode base stop b1 cut rep s15 ∧
      MemExcept s s15 (fun a => a = dlay.db + 192 ∨ InRange a (dlay.frameAddr sp) (dlay.frameAddr sp + 56)) ∧
      MemExcept s s15 (SlideRunMod dlay sp) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS s15 (dlay.bAddr r c) FP_L_B = getS s (dlay.bAddr r c) FP_L_B) ∧
      (∀ j < hi, getS s15 (dlay.dAddr j) FP_L_W = getS s (dlay.dAddr j) FP_L_W) ∧
      (∀ i j, i < hi → j < i → getS s15 (dlay.muAddr i j) FP_L_MU = getS s (dlay.muAddr i j) FP_L_MU) := by
  intro cut hb_lt frs'
  have hdb_lt := dlay.db_lt_pow64
  have hdb24w := dlay.dbHdr82_ok.word (show 24 < 82 by decide)
  have hdb24r := dlay.dbHdr82_ok.toRead.word (show 24 < 82 by decide)
  have hf_w : ∀ off, off < 7 → (dlay.frameAddr sp + 8 * off) + 8 ≤ MEMORY_BYTES ∧
      (dlay.frameAddr sp + 8 * off) % 8 = 0 ∧ regions.permits image (dlay.frameAddr sp + 8 * off) 8 true = true := fun off hoff => by
    have h := dlay.dbHdr82_ok.word (show 32 + 10 * sp + off < 82 by omega)
    have ha : dlay.db + 8 * (32 + 10 * sp + off) = dlay.frameAddr sp + 8 * off := by unfold FPSlideDualLayout.frameAddr; omega
    rwa [ha] at h
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, hr1⟩ := call_load_db dlay (idx := 3110) (by omega) hpc dec_3110
    (pc_jal_bwd (idx := 3110) (off := 2092340) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 3111) (addr := dlay.db + 192) (by omega) hpc1 dec_3111
    (by rw [hx5_1, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)]) hdb24r.1 hdb24r.2.1 hdb24r.2.2 (by decide)
  have hx6_2v : s2.getReg .x6 = BitVec.ofNat 64 sp := by rw [hx6_2, rdW_of_mem_eq hm1, hstk.hsp_w]
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_addi_nat_ex (regions := regions) (idx := 3112) (rd := .x7) (off := 1) (by omega) hpc2 dec_3112 hx6_2v (by decide) (by decide) (by decide)
  obtain ⟨s4, r4, hpc4, hsd4_eq, hsd4_ne, hr4⟩ := step_sd_ex (idx := 3113) (addr := dlay.db + 192) (by omega) hpc3 dec_3113
    (by rw [hr3 .x5 (by decide), hr2 .x5 (by decide), hx5_1, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)]) hdb24w.1 hdb24w.2.1 hdb24w.2.2
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_li_nat_ex (regions := regions) (idx := 3114) (rd := .x7) (rd_nat := 80) (by omega) hpc4 dec_3114 (by decide) (by decide) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_mul_nat_ex (idx := 3115) (by omega) hpc5 dec_3115 ((hr5 .x6 (by decide)).trans ((hr4 .x6).trans ((hr3 .x6 (by decide)).trans hx6_2v))) hx7_5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 3116) (by omega) hpc6 dec_3116
    ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1))))) hx6_6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_addi_nat_ex (regions := regions) (idx := 3117) (rd := .x6) (off := 256) (by omega) hpc7 dec_3117 hx6_7 (by decide) (by decide) (by decide)
  have hx6_8v : s8.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by rw [hx6_8]; congr 1; unfold FPSlideDualLayout.frameAddr; ring
  have hkeep_reg : ∀ r, r ≠ .x3 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s8.getReg r = s.getReg r := fun r h3 h5 h6 h7 =>
    (hr8 r h6).trans ((hr7 r h6).trans ((hr6 r h6).trans ((hr5 r h7).trans ((hr4 r).trans ((hr3 r h7).trans ((hr2 r h6).trans (hr1 r h3 h5 h6)))))))
  have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x3 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hkeep_reg r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2) hregs
  have hm8_4 : s8.mem = s4.mem := hm8.trans (hm7.trans (hm6.trans hm5))
  obtain ⟨s9, r9, hpc9, hsd9_eq, hsd9_ne, hr9⟩ := step_sd_ex (idx := 3118) (addr := dlay.frameAddr sp + 0) (by omega) hpc8 dec_3118
    (by rw [hx6_8v, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 0 (by decide)).1 (hf_w 0 (by decide)).2.1 (hf_w 0 (by decide)).2.2
  obtain ⟨s10, r10, hpc10, hsd10_eq, hsd10_ne, hr10⟩ := step_sd_ex (idx := 3119) (addr := dlay.frameAddr sp + 8) (by omega) hpc9 dec_3119
    (by rw [hr9 .x6, hx6_8v, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 1 (by decide)).1 (hf_w 1 (by decide)).2.1 (hf_w 1 (by decide)).2.2
  obtain ⟨s11, r11, hpc11, hsd11_eq, hsd11_ne, hr11⟩ := step_sd_ex (idx := 3120) (addr := dlay.frameAddr sp + 16) (by omega) hpc10 dec_3120
    (by rw [hr10 .x6, hr9 .x6, hx6_8v, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 2 (by decide)).1 (hf_w 2 (by decide)).2.1 (hf_w 2 (by decide)).2.2
  obtain ⟨s12, r12, hpc12, hsd12_eq, hsd12_ne, hr12⟩ := step_sd_ex (idx := 3121) (addr := dlay.frameAddr sp + 24) (by omega) hpc11 dec_3121
    (by rw [hr11 .x6, hr10 .x6, hr9 .x6, hx6_8v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 3 (by decide)).1 (hf_w 3 (by decide)).2.1 (hf_w 3 (by decide)).2.2
  obtain ⟨s13, r13, hpc13, hsd13_eq, hsd13_ne, hr13⟩ := step_sd_ex (idx := 3122) (addr := dlay.frameAddr sp + 32) (by omega) hpc12 dec_3122
    (by rw [hr12 .x6, hr11 .x6, hr10 .x6, hr9 .x6, hx6_8v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 4 (by decide)).1 (hf_w 4 (by decide)).2.1 (hf_w 4 (by decide)).2.2
  obtain ⟨s14, r14, hpc14, hsd14_eq, hsd14_ne, hr14⟩ := step_sd_ex (idx := 3123) (addr := dlay.frameAddr sp + 40) (by omega) hpc13 dec_3123
    (by rw [hr13 .x6, hr12 .x6, hr11 .x6, hr10 .x6, hr9 .x6, hx6_8v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 5 (by decide)).1 (hf_w 5 (by decide)).2.1 (hf_w 5 (by decide)).2.2
  obtain ⟨s15, r15, hpc15, hsd15_eq, hsd15_ne, hr15⟩ := step_sd_ex (idx := 3124) (addr := dlay.frameAddr sp + 48) (by omega) hpc14 dec_3124
    (by rw [hr14 .x6, hr13 .x6, hr12 .x6, hr11 .x6, hr10 .x6, hr9 .x6, hx6_8v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) (hf_w 6 (by decide)).1 (hf_w 6 (by decide)).2.1 (hf_w 6 (by decide)).2.2
  have hmem_tight : MemExcept s s15 (fun a => a = dlay.db + 192 ∨ InRange a (dlay.frameAddr sp) (dlay.frameAddr sp + 56)) := fun a ha hne => by
    have hnot : ∀ off, off ≤ 48 → a ≠ dlay.frameAddr sp + off := fun off ho heq => hne (Or.inr (by rw [heq]; unfold InRange; omega))
    rw [hsd15_ne a ha (hnot 48 (by omega)), hsd14_ne a ha (hnot 40 (by omega)), hsd13_ne a ha (hnot 32 (by omega)),
        hsd12_ne a ha (hnot 24 (by omega)), hsd11_ne a ha (hnot 16 (by omega)), hsd10_ne a ha (hnot 8 (by omega)),
        hsd9_ne a ha (hnot 0 (by omega)), rdW_of_mem_eq hm8_4, hsd4_ne a ha (fun h => hne (Or.inl h)),
        rdW_of_mem_eq (hm3.trans (hm2.trans hm1))]
  have hmem_sr : MemExcept s s15 (SlideRunMod dlay sp) := hmem_tight.mono fun a h => by
    rcases h with rfl | hrg
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange at hrg ⊢; omega⟩)
  have hregs15 : FPRegs dlay.toFPLayout s15 := FPRegs.of_sregs (fun r _ =>
    (hr15 r).trans ((hr14 r).trans ((hr13 r).trans ((hr12 r).trans ((hr11 r).trans ((hr10 r).trans (hr9 r))))))) hregs8
  have hhdr15 : FrameHdr dlay sp ret mode base stop b1 cut rep s15 := by
    have hne : ∀ o1 o2 : Nat, o1 ≠ o2 → dlay.frameAddr sp + o1 ≠ dlay.frameAddr sp + o2 := fun _ _ h => by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 40 (by decide)),
          hsd13_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 32 (by decide)),
          hsd12_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 24 (by decide)),
          hsd11_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 16 (by decide)),
          hsd10_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 0 8 (by decide)),
          hsd9_eq, hkeep_reg .x1 (by decide) (by decide) (by decide) (by decide), hra]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 40 (by decide)),
          hsd13_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 32 (by decide)),
          hsd12_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 24 (by decide)),
          hsd11_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 8 16 (by decide)),
          hsd10_eq, hr9 .x10, hkeep_reg .x10 (by decide) (by decide) (by decide) (by decide), hx10]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 16 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 16 40 (by decide)),
          hsd13_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 16 32 (by decide)),
          hsd12_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 16 24 (by decide)),
          hsd11_eq, hr10 .x11, hr9 .x11, hkeep_reg .x11 (by decide) (by decide) (by decide) (by decide), hx11]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 24 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 24 40 (by decide)),
          hsd13_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 24 32 (by decide)),
          hsd12_eq, hr11 .x12, hr10 .x12, hr9 .x12, hkeep_reg .x12 (by decide) (by decide) (by decide) (by decide), hx12]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 32 48 (by decide)),
          hsd14_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 32 40 (by decide)),
          hsd13_eq, hr12 .x30, hr11 .x30, hr10 .x30, hr9 .x30, hkeep_reg .x30 (by decide) (by decide) (by decide) (by decide), hx30]
    · rw [hsd15_ne _ (by unfold FPSlideDualLayout.frameAddr; omega) (hne 40 48 (by decide)),
          hsd14_eq, hr13 .x31, hr12 .x31, hr11 .x31, hr10 .x31, hr9 .x31, hkeep_reg .x31 (by decide) (by decide) (by decide) (by decide), hx31]
    · rw [hsd15_eq, hr14 .x13, hr13 .x13, hr12 .x13, hr11 .x13, hr10 .x13, hr9 .x13, hkeep_reg .x13 (by decide) (by decide) (by decide) (by decide), hx13]
  have hstk15 : HasSDStack dlay (sp + 1) frs' s15 := by
    have hsp_w : rdW s15 (dlay.db + 192) = BitVec.ofNat 64 (sp + 1) := by
      have hnot : ∀ off, off ≤ 48 → dlay.db + 192 ≠ dlay.frameAddr sp + off := fun off _ => by unfold FPSlideDualLayout.frameAddr; omega
      rw [hsd15_ne _ (by omega) (hnot 48 (by omega)), hsd14_ne _ (by omega) (hnot 40 (by omega)),
          hsd13_ne _ (by omega) (hnot 32 (by omega)), hsd12_ne _ (by omega) (hnot 24 (by omega)),
          hsd11_ne _ (by omega) (hnot 16 (by omega)), hsd10_ne _ (by omega) (hnot 8 (by omega)),
          hsd9_ne _ (by omega) (hnot 0 (by omega)), rdW_of_mem_eq hm8_4, hsd4_eq, hx7_3]
    refine ⟨by omega, hsp_w, ?_, ?_, ?_⟩
    · intro sl hsl
      by_cases hlt : sl.val < sp
      · have hne : sl.val ≠ sp := by omega
        simp only [frs', hne, ↓reduceIte]
        exact (hmem_tight _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
          (by unfold InRange FPSlideDualLayout.frameAddr; rintro (h|⟨h1, h2⟩) <;> omega)).trans (hstk.hbase sl hlt)
      · have heq : sl.val = sp := by omega
        simp only [frs', heq, ↓reduceIte]; exact hhdr15.hbase
    · intro sl hsl
      by_cases hlt : sl.val < sp
      · have hne : sl.val ≠ sp := by omega
        simp only [frs', hne, ↓reduceIte]
        exact (hmem_tight _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
          (by unfold InRange FPSlideDualLayout.frameAddr; rintro (h|⟨h1, h2⟩) <;> omega)).trans (hstk.hstop sl hlt)
      · have heq : sl.val = sp := by omega
        simp only [frs', heq, ↓reduceIte]; exact hhdr15.hstop
    · intro sl hsl
      by_cases hlt : sl.val < sp
      · have hne : sl.val ≠ sp := by omega
        simp only [frs', hne, ↓reduceIte]
        exact (hmem_tight _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
          (by unfold InRange FPSlideDualLayout.frameAddr; rintro (h|⟨h1, h2⟩) <;> omega)).trans (hstk.hcut sl hlt)
      · have heq : sl.val = sp := by omega
        simp only [frs', heq, ↓reduceIte]; exact hhdr15.hcut
  have hlt_db : ∀ a < dlay.db, ¬ (a = dlay.db + 192 ∨ InRange a (dlay.frameAddr sp) (dlay.frameAddr sp + 56)) := fun a ha h => by
    rcases h with h | h
    · omega
    · unfold InRange FPSlideDualLayout.frameAddr at h; omega
  have he := dlay.enumEnd_eq
  have hrun_push : GuardedRunsLe regions s s15 35 35 := by
    have ha := ((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)
    have hb := ((((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
      (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
      (GuardedRunsLe.of_exact r15)
    exact (ha.thenDo hb).mono (by omega) (by omega)
  exact ⟨s15, hrun_push, hpc15, hregs15, sdStatic_of_loopMod hst (hmem_sr.mono fun _ => slideRunMod_to_sdLoopMod dlay),
    hstk15, hhdr15, hmem_tight, hmem_sr,
    fun r c hr hc => getS_congr fun l hl => hmem_tight _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (hlt_db _ (by
      have hcol : c * (8 * FP_L_B) + 8 * l < dlay.bStride := by
        have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
        have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
        have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
        omega
      have hrow : r * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
      simp only [FPLayout.bAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
        FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega)),
    fun j hj => getS_congr fun l hl => hmem_tight _ (by have := (dlay.dAddr_ok (by omega : j < k)).lt_pow64; omega) (hlt_db _ (by
      have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
      have hring : (j + 1) * (8 * FP_L_W) = j * (8 * FP_L_W) + 8 * FP_L_W := by ring
      simp only [FPLayout.dAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
        FPLayout.muRowBase, FPLayout.rBase]; omega)),
    fun i j hi_lt hij => getS_congr fun l hl => hmem_tight _ (by have := (dlay.muAddr_ok (by omega : i < k) hij).lt_pow64; omega) (hlt_db _ (by
      have htri := dlay.muTriIdx_lt (by omega : i < k) hij
      have h1 : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
      have hring : (dlay.muTriIdx i j + 1) * (8 * FP_L_MU) = dlay.muTriIdx i j * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
      simp only [FPLayout.muAddr, FPSlideDualLayout.db, he, EnumLayout.eb, FPLayout.sbEnd]; omega))⟩

/-- Step helper for `ADDI x0, x0, 0` (NOP). -/
private theorem step_nop_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12)))) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧ (∀ r, s'.getReg r = s.getReg r) := by
  refine ⟨execInstr s (.ADDI .x0 .x0 (0 : BitVec 12)),
    step_pure hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩,
    ?_, ?_, ?_⟩
  · dsimp only [execInstr]; rw [pc_setPC, pc_setReg, hpc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]; congr 1
  · dsimp only [execInstr]; rw [mem_setPC, mem_setReg]
  · intro r; dsimp only [execInstr]; rw [getReg_setPC]; cases r <;> rfl

/-- Verified `StdSD` L1..L3 Dispatch Header (`3100..3109 → 3532 → lbl_sd_b1_5L = 3740..3753 → 3104..3109`)
for `22 ≤ stop - base ≤ 98`! -/
theorem run_sd_dispatch_ge22 {regions : MemoryRegions} {k inL outL mode base stop : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {s : State}
    (hmode : mode = 0 ∨ mode = 1) (hs22 : 22 ≤ stop - base) (hs150 : stop - base ≤ 148) (hstop : stop ≤ k)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 mode)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 base)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 stop)
    (hregs : FPRegs dlay.toFPLayout s) :
    let b1 :=
      if stop - base ≤ 42 then 21
      else if stop - base ≤ 68 then 42
      else if stop - base ≤ 98 then 68
      else if stop - base ≤ 124 then 98
      else 124
    ∃ s' : State, GuardedRunsLe regions s s' 25 25 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_cut_ok) ∧ s'.mem = s.mem ∧
      FPRegs dlay.toFPLayout s' ∧
      s'.getReg .x30 = BitVec.ofNat 64 b1 ∧
      s'.getReg .x31 = BitVec.ofNat 64 (if mode = 0 then base + b1 else stop - b1) ∧
      (∀ r, r ≠ .x3 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) := by
  intro b1
  have hk63 : stop - base < 2 ^ 63 := by have := dlay.hkN; unfold FP_N at this; omega
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := step_sub_nat_ex (regions := regions) (idx := 3100) (by omega) hpc dec_3100 hx12 hx11 (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_li_nat_ex (regions := regions) (idx := 3101) (rd := .x29) (rd_nat := 22) (by omega) hpc1 dec_3101 (by decide) (by decide) (by decide)
  have hx28_2 : s2.getReg .x28 = BitVec.ofNat 64 (stop - base) := (hr2 .x28 (by decide)).trans hx28_1
  obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_blt_ex (regions := regions) (idx := 3102) (target := 3103) (by omega) hpc2 dec_3102
    (Or.inr ⟨by rw [hx28_2, hx29_2]; intro hlt; have := (bv64_slt_of_nat_lt63_sd hk63 (by decide)).mp hlt; omega, rfl⟩)
  obtain ⟨s4, r4, hpc4, hm4, hx3_4, hr4⟩ := step_jal_ex (regions := regions) (idx := 3103) (target := lbl_sd_b1) (by omega) hpc3 dec_3103
    (pc_jal_fwd (idx := 3103) (off := 1716) (target := 3532) (by decide) (by omega)) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_j_ex (regions := regions) (idx := 3532) (target := lbl_sd_b1_5L) (by omega) hpc4 dec_3532
    (pc_jal_fwd (idx := 3532) (off := 832) (target := 3740) (by decide) (by omega))
  have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 (stop - base) := (hr5 .x28).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28).trans hx28_2))
  have hx3_5 : s5.getReg .x3 = BitVec.ofNat 64 (4096 + 4 * 3104) := (hr5 .x3).trans hx3_4
  obtain ⟨t1, rt1, hpct1, hmt1, hx30_t1, hrt1⟩ := step_li_nat_ex (regions := regions) (idx := 3740) (rd := .x30) (rd_nat := 21) (by omega) hpc5 dec_3740 (by decide) (by decide) (by decide)
  obtain ⟨t2, rt2, hpct2, hmt2, hx29_t2, hrt2⟩ := step_li_nat_ex (regions := regions) (idx := 3741) (rd := .x29) (rd_nat := 43) (by omega) hpct1 dec_3741 (by decide) (by decide) (by decide)
  have hx28_t2 : t2.getReg .x28 = BitVec.ofNat 64 (stop - base) := (hrt2 .x28 (by decide)).trans ((hrt1 .x28 (by decide)).trans hx28_5)
  have hb1_body : ∃ tfin : State, GuardedRunsLe regions t2 tfin 11 11 ∧
      tfin.pc = BitVec.ofNat 64 (4096 + 4 * 3753) ∧ tfin.mem = t2.mem ∧
      tfin.getReg .x30 = BitVec.ofNat 64 b1 ∧
      (∀ r, r ≠ .x29 → r ≠ .x30 → tfin.getReg r = t2.getReg r) := by
    by_cases h42 : stop - base ≤ 42
    · obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ := step_blt_ex (regions := regions) (idx := 3742) (target := 3753) (by omega) hpct2 dec_3742
        (Or.inl ⟨by rw [hx28_t2, hx29_t2]; exact (bv64_slt_of_nat_lt63_sd hk63 (by decide)).mpr (by omega),
          pc_branch_fwd (idx := 3742) (off := 44) (target := 3753) (by decide) (by omega)⟩)
      exact ⟨u1, (GuardedRunsLe.of_exact ru1).mono (by omega) (by omega), hpcu1, hmu1,
        by rw [hru1 .x30, hrt2 .x30 (by decide), hx30_t1, show b1 = 21 by simp [b1, h42]], fun r _ _ => hru1 r⟩
    · obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ := step_blt_ex (regions := regions) (idx := 3742) (target := 3743) (by omega) hpct2 dec_3742
        (Or.inr ⟨by rw [hx28_t2, hx29_t2]; intro hlt; have := (bv64_slt_of_nat_lt63_sd hk63 (by decide)).mp hlt; omega, rfl⟩)
      obtain ⟨u2, ru2, hpcu2, hmu2, hx30_u2, hru2⟩ := step_li_nat_ex (regions := regions) (idx := 3743) (rd := .x30) (rd_nat := 42) (by omega) hpcu1 dec_3743 (by decide) (by decide) (by decide)
      obtain ⟨u3, ru3, hpcu3, hmu3, hx29_u3, hru3⟩ := step_li_nat_ex (regions := regions) (idx := 3744) (rd := .x29) (rd_nat := 69) (by omega) hpcu2 dec_3744 (by decide) (by decide) (by decide)
      have hx28_u3 : u3.getReg .x28 = BitVec.ofNat 64 (stop - base) := (hru3 .x28 (by decide)).trans ((hru2 .x28 (by decide)).trans ((hru1 .x28).trans hx28_t2))
      by_cases h68 : stop - base ≤ 68
      · obtain ⟨u4, ru4, hpcu4, hmu4, hru4⟩ := step_blt_ex (regions := regions) (idx := 3745) (target := 3753) (by omega) hpcu3 dec_3745
          (Or.inl ⟨by rw [hx28_u3, hx29_u3]; exact (bv64_slt_of_nat_lt63_sd hk63 (by decide)).mpr (by omega),
            pc_branch_fwd (idx := 3745) (off := 32) (target := 3753) (by decide) (by omega)⟩)
        exact ⟨u4, ((((GuardedRunsLe.of_exact ru1).thenDo (GuardedRunsLe.of_exact ru2)).thenDo (GuardedRunsLe.of_exact ru3)).thenDo (GuardedRunsLe.of_exact ru4)).mono (by omega) (by omega),
          hpcu4, hmu4.trans (hmu3.trans (hmu2.trans hmu1)),
          by rw [hru4 .x30, hru3 .x30 (by decide), hx30_u2, show b1 = 42 by simp [b1, h42, h68]],
          fun r h29 h30 => (hru4 r).trans ((hru3 r h29).trans ((hru2 r h30).trans (hru1 r)))⟩
      · obtain ⟨u4, ru4, hpcu4, hmu4, hru4⟩ := step_blt_ex (regions := regions) (idx := 3745) (target := 3746) (by omega) hpcu3 dec_3745
          (Or.inr ⟨by rw [hx28_u3, hx29_u3]; intro hlt; have := (bv64_slt_of_nat_lt63_sd hk63 (by decide)).mp hlt; omega, rfl⟩)
        obtain ⟨u5, ru5, hpcu5, hmu5, hx30_u5, hru5⟩ := step_li_nat_ex (regions := regions) (idx := 3746) (rd := .x30) (rd_nat := 68) (by omega) hpcu4 dec_3746 (by decide) (by decide) (by decide)
        obtain ⟨u6, ru6, hpcu6, hmu6, hx29_u6, hru6⟩ := step_li_nat_ex (regions := regions) (idx := 3747) (rd := .x29) (rd_nat := 99) (by omega) hpcu5 dec_3747 (by decide) (by decide) (by decide)
        have hx28_u6 : u6.getReg .x28 = BitVec.ofNat 64 (stop - base) := (hru6 .x28 (by decide)).trans ((hru5 .x28 (by decide)).trans ((hru4 .x28).trans hx28_u3))
        by_cases h98 : stop - base ≤ 98
        · obtain ⟨u7, ru7, hpcu7, hmu7, hru7⟩ := step_blt_ex (regions := regions) (idx := 3748) (target := 3753) (by omega) hpcu6 dec_3748
            (Or.inl ⟨by rw [hx28_u6, hx29_u6]; exact (bv64_slt_of_nat_lt63_sd hk63 (by decide)).mpr (by omega),
              pc_branch_fwd (idx := 3748) (off := 20) (target := 3753) (by decide) (by omega)⟩)
          have h1 := ((((((GuardedRunsLe.of_exact ru1).thenDo (GuardedRunsLe.of_exact ru2)).thenDo (GuardedRunsLe.of_exact ru3)).thenDo
            (GuardedRunsLe.of_exact ru4)).thenDo (GuardedRunsLe.of_exact ru5)).thenDo (GuardedRunsLe.of_exact ru6)).thenDo (GuardedRunsLe.of_exact ru7)
          exact ⟨u7, h1.mono (by omega) (by omega), hpcu7, hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))))),
            by rw [hru7 .x30, hru6 .x30 (by decide), hx30_u5, show b1 = 68 by simp [b1, h42, h68, h98]],
            fun r h29 h30 => (hru7 r).trans ((hru6 r h29).trans ((hru5 r h30).trans ((hru4 r).trans ((hru3 r h29).trans ((hru2 r h30).trans (hru1 r))))))⟩
        · obtain ⟨u7, ru7, hpcu7, hmu7, hru7⟩ := step_blt_ex (regions := regions) (idx := 3748) (target := 3749) (by omega) hpcu6 dec_3748
            (Or.inr ⟨by rw [hx28_u6, hx29_u6]; intro hlt; have := (bv64_slt_of_nat_lt63_sd hk63 (by decide)).mp hlt; omega, rfl⟩)
          obtain ⟨u8, ru8, hpcu8, hmu8, hx30_u8, hru8⟩ := step_li_nat_ex (regions := regions) (idx := 3749) (rd := .x30) (rd_nat := 98) (by omega) hpcu7 dec_3749 (by decide) (by decide) (by decide)
          obtain ⟨u9, ru9, hpcu9, hmu9, hx29_u9, hru9⟩ := step_li_nat_ex (regions := regions) (idx := 3750) (rd := .x29) (rd_nat := 125) (by omega) hpcu8 dec_3750 (by decide) (by decide) (by decide)
          have hx28_u9 : u9.getReg .x28 = BitVec.ofNat 64 (stop - base) := (hru9 .x28 (by decide)).trans ((hru8 .x28 (by decide)).trans ((hru7 .x28).trans hx28_u6))
          by_cases h124 : stop - base ≤ 124
          · obtain ⟨u10, ru10, hpcu10, hmu10, hru10⟩ := step_blt_ex (regions := regions) (idx := 3751) (target := 3753) (by omega) hpcu9 dec_3751
              (Or.inl ⟨by rw [hx28_u9, hx29_u9]; exact (bv64_slt_of_nat_lt63_sd hk63 (by decide)).mpr (by omega),
                pc_branch_fwd (idx := 3751) (off := 8) (target := 3753) (by decide) (by omega)⟩)
            have h1 := (((((((((GuardedRunsLe.of_exact ru1).thenDo (GuardedRunsLe.of_exact ru2)).thenDo (GuardedRunsLe.of_exact ru3)).thenDo
              (GuardedRunsLe.of_exact ru4)).thenDo (GuardedRunsLe.of_exact ru5)).thenDo (GuardedRunsLe.of_exact ru6)).thenDo
              (GuardedRunsLe.of_exact ru7)).thenDo (GuardedRunsLe.of_exact ru8)).thenDo (GuardedRunsLe.of_exact ru9)).thenDo (GuardedRunsLe.of_exact ru10)
            exact ⟨u10, h1.mono (by omega) (by omega), hpcu10, hmu10.trans (hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1)))))))),
              by rw [hru10 .x30, hru9 .x30 (by decide), hx30_u8, show b1 = 98 by simp [b1, h42, h68, h98, h124]],
              fun r h29 h30 => (hru10 r).trans ((hru9 r h29).trans ((hru8 r h30).trans ((hru7 r).trans ((hru6 r h29).trans ((hru5 r h30).trans ((hru4 r).trans ((hru3 r h29).trans ((hru2 r h30).trans (hru1 r)))))))))⟩
          · obtain ⟨u10, ru10, hpcu10, hmu10, hru10⟩ := step_blt_ex (regions := regions) (idx := 3751) (target := 3752) (by omega) hpcu9 dec_3751
              (Or.inr ⟨by rw [hx28_u9, hx29_u9]; intro hlt; have := (bv64_slt_of_nat_lt63_sd hk63 (by decide)).mp hlt; omega, rfl⟩)
            obtain ⟨u11, ru11, hpcu11, hmu11, hx30_u11, hru11⟩ := step_li_nat_ex (regions := regions) (idx := 3752) (rd := .x30) (rd_nat := 124) (by omega) hpcu10 dec_3752 (by decide) (by decide) (by decide)
            have h1 := ((((((((((GuardedRunsLe.of_exact ru1).thenDo (GuardedRunsLe.of_exact ru2)).thenDo (GuardedRunsLe.of_exact ru3)).thenDo
              (GuardedRunsLe.of_exact ru4)).thenDo (GuardedRunsLe.of_exact ru5)).thenDo (GuardedRunsLe.of_exact ru6)).thenDo
              (GuardedRunsLe.of_exact ru7)).thenDo (GuardedRunsLe.of_exact ru8)).thenDo (GuardedRunsLe.of_exact ru9)).thenDo
              (GuardedRunsLe.of_exact ru10)).thenDo (GuardedRunsLe.of_exact ru11)
            exact ⟨u11, h1.mono (by omega) (by omega), hpcu11, hmu11.trans (hmu10.trans (hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))))))))),
              by rw [hx30_u11, show b1 = 124 by simp [b1, h42, h68, h98, h124]],
              fun r h29 h30 => (hru11 r h30).trans ((hru10 r).trans ((hru9 r h29).trans ((hru8 r h30).trans ((hru7 r).trans ((hru6 r h29).trans ((hru5 r h30).trans ((hru4 r).trans ((hru3 r h29).trans ((hru2 r h30).trans (hru1 r))))))))))⟩
  obtain ⟨tfin, r_body, hpctfin, hmtfin, hx30_tfin, hrtfin⟩ := hb1_body
  obtain ⟨tret, rtret, hpctret, hmtret, hrtret⟩ := step_jalr_reg_ex (regions := regions) (idx := 3753) (rs1 := .x3) (target := 3104) (by omega) hpctfin dec_3753
    ((hrtfin .x3 (by decide) (by decide)).trans ((hrt2 .x3 (by decide)).trans ((hrt1 .x3 (by decide)).trans hx3_5))) (by decide)
  obtain ⟨n1, rn1, hpcn1, hmn1, hrn1⟩ := step_nop_ex (regions := regions) (idx := 3104) (by omega) hpctret dec_3104
  obtain ⟨n2, rn2, hpcn2, hmn2, hrn2⟩ := step_nop_ex (regions := regions) (idx := 3105) (by omega) hpcn1 dec_3105
  obtain ⟨n3, rn3, hpcn3, hmn3, hrn3⟩ := step_nop_ex (regions := regions) (idx := 3106) (by omega) hpcn2 dec_3106
  have hkn3 : ∀ r, r ≠ .x3 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → n3.getReg r = s.getReg r := fun r h3 h28 h29 h30 =>
    (hrn3 r).trans ((hrn2 r).trans ((hrn1 r).trans ((hrtret r).trans ((hrtfin r h29 h30).trans
      ((hrt2 r h29).trans ((hrt1 r h30).trans ((hr5 r).trans ((hr4 r h3).trans ((hr3 r).trans ((hr2 r h29).trans (hr1 r h28)))))))))))
  have hx30_n3 : n3.getReg .x30 = BitVec.ofNat 64 b1 :=
    (hrn3 .x30).trans ((hrn2 .x30).trans ((hrn1 .x30).trans ((hrtret .x30).trans hx30_tfin)))
  obtain ⟨s7, r7, hpc7, hm7, hx31_7, hr7⟩ := step_add_nat_ex (regions := regions) (idx := 3107) (by omega) hpcn3 dec_3107
    ((hkn3 .x11 (by decide) (by decide) (by decide) (by decide)).trans hx11) hx30_n3 (by decide)
  have hcut_step : ∃ s9 : State, GuardedRunsLe regions s7 s9 2 2 ∧
      s9.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_cut_ok) ∧ s9.mem = s7.mem ∧
      s9.getReg .x31 = BitVec.ofNat 64 (if mode = 0 then base + b1 else stop - b1) ∧
      (∀ r, r ≠ .x31 → s9.getReg r = s7.getReg r) := by
    rcases hmode with rfl | rfl
    · obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ := step_beq_ex (regions := regions) (idx := 3108) (target := lbl_sd_cut_ok) (by omega) hpc7 dec_3108
        (Or.inl ⟨by rw [hr7 .x10 (by decide), hkn3 .x10 (by decide) (by decide) (by decide) (by decide), hx10, getReg_x0],
          pc_branch_fwd (idx := 3108) (off := 8) (target := 3110) (by decide) (by omega)⟩)
      exact ⟨t8, (GuardedRunsLe.of_exact rt8).mono (by omega) (by omega), hpct8, hmt8, (hrt8 .x31).trans hx31_7, fun r _ => hrt8 r⟩
    · obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ := step_beq_ex (regions := regions) (idx := 3108) (target := 3109) (by omega) hpc7 dec_3108
        (Or.inr ⟨by rw [hr7 .x10 (by decide), hkn3 .x10 (by decide) (by decide) (by decide) (by decide), hx10, getReg_x0]; decide, rfl⟩)
      obtain ⟨t9, rt9, hpct9, hmt9, hx31_9, hrt9⟩ := step_sub_nat_ex (regions := regions) (idx := 3109) (by omega) hpct8 dec_3109
        ((hrt8 .x12).trans ((hr7 .x12 (by decide)).trans ((hkn3 .x12 (by decide) (by decide) (by decide) (by decide)).trans hx12)))
        ((hrt8 .x30).trans ((hr7 .x30 (by decide)).trans hx30_n3)) (by dsimp [b1]; split_ifs <;> omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
      exact ⟨t9, ((GuardedRunsLe.of_exact rt8).thenDo (GuardedRunsLe.of_exact rt9)).mono (by omega) (by omega),
        hpct9, hmt9.trans hmt8, hx31_9, fun r hr => (hrt9 r hr).trans (hrt8 r)⟩
  obtain ⟨s9, r_cut, hpc9, hm9_7, hx31_9, hr9⟩ := hcut_step
  have hk9 : ∀ r, r ≠ .x3 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s9.getReg r = s.getReg r := fun r h3 h28 h29 h30 h31 =>
    (hr9 r h31).trans ((hr7 r h31).trans (hkn3 r h3 h28 h29 h30))
  have hregs9 : FPRegs dlay.toFPLayout s9 := FPRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x3 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact hk9 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2) hregs
  have hrun := (((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact rt1)).thenDo (GuardedRunsLe.of_exact rt2)).thenDo
    r_body).thenDo (GuardedRunsLe.of_exact rtret)).thenDo (GuardedRunsLe.of_exact rn1)).thenDo
    (GuardedRunsLe.of_exact rn2)).thenDo (GuardedRunsLe.of_exact rn3)).thenDo (GuardedRunsLe.of_exact r7)).thenDo r_cut
  exact ⟨s9, hrun.mono (by omega) (by omega), hpc9,
    hm9_7.trans (hm7.trans (hmn3.trans (hmn2.trans (hmn1.trans (hmtret.trans (hmtfin.trans (hmt2.trans (hmt1.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))))),
    hregs9, (hr9 .x30 (by decide)).trans ((hr7 .x30 (by decide)).trans hx30_n3), hx31_9, hk9⟩



end HermiteSVP.Gen
