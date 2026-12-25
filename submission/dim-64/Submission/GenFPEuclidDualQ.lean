import Submission.GenFPEuclidPrimal128

/-!
# Verified Balanced Min-Pivot Dual Euclid (`GenFPEuclidDual`, PC `2357..2495`)

100% parameter-invariant across all Layer 2 Dual-BKZ tracks (`dim-64..dim-1024`):
- Proves nearest-integer division `balancedQ`: `2 * |ui - q * up| ≤ |up|`.
- Proves the universal telescoping bound `U_{t+1} * M_{t+1} ≤ 3 * U_t * M_t` and strict
  halving `2 * P_{t+1} ≤ P_t`, guaranteeing termination in `≤ Bu` rounds and zero `FP_L_B`
  overflow whenever `3 ^ Bu * 2 ^ Bu * M_0 < 2 ^ (64 * FP_L_B - 1)`.
- Preserves the dual pairing functional `∀ r < K, ⟨y_dual, B[a+r]⟩ = u[r]`, certifying
  `SameRowBlockSpan a K B B'`, `⟨y_dual, B'[a+r]⟩ = 0` (`r < K - 1`), and
  `⟨y_dual, B'[a+K-1]⟩ = g ≠ 0` (`g : ℤ`).
-/

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPDBKZ

-- =====================================================================
-- 1. Balanced Nearest-Integer Quotient & Block Entry-Bound Helpers
-- =====================================================================

/-- Balanced nearest-integer quotient matching RV64IM `(|ui| + (|up| >> 1)) / |up|` with XOR sign. -/
def balancedQ (ui up : Int) : Int :=
  let qa : Int := ((ui.natAbs + up.natAbs / 2) / up.natAbs : Nat)
  if (ui < 0 ∧ 0 ≤ up) ∨ (0 ≤ ui ∧ up < 0) then -qa else qa

theorem balancedQ_spec {ui up : Int} (hup : up ≠ 0) :
    let q := balancedQ ui up
    let rem := ui - q * up
    q.natAbs = (ui.natAbs + up.natAbs / 2) / up.natAbs ∧
    q.natAbs * up.natAbs ≤ ui.natAbs + up.natAbs / 2 ∧
    2 * rem.natAbs ≤ up.natAbs := by
  have hb : 0 < up.natAbs := Int.natAbs_pos.mpr hup
  set a : Nat := ui.natAbs
  set b : Nat := up.natAbs
  set qn : Nat := (a + b / 2) / b
  have hdm := Nat.div_add_mod (a + b / 2) b
  have hmlt := Nat.mod_lt (a + b / 2) hb
  have hqmul_le : qn * b ≤ a + b / 2 := by rw [Nat.mul_comm]; exact Nat.le.intro hdm
  have hdist : (a : Int) - (qn : Int) * (b : Int) = (((a + b / 2) % b : Nat) : Int) - ((b / 2 : Nat) : Int) := by
    have h1 : ((b * qn + (a + b / 2) % b : Nat) : Int) = ((a + b / 2 : Nat) : Int) := by exact_mod_cast hdm
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add] at h1
    have hmc : (b : Int) * (qn : Int) = (qn : Int) * (b : Int) := mul_comm _ _
    linarith
  have hrem_abs : (2 : Int) * |(a : Int) - (qn : Int) * (b : Int)| ≤ (b : Int) := by
    rw [hdist]
    have h1 : (0 : Int) ≤ (((a + b / 2) % b : Nat) : Int) := by omega
    have h2 : (((a + b / 2) % b : Nat) : Int) < (b : Int) := by exact_mod_cast hmlt
    have h3 : (2 : Int) * ((b / 2 : Nat) : Int) ≤ (b : Int) := by omega
    have h4 : (b : Int) ≤ (2 : Int) * ((b / 2 : Nat) : Int) + 1 := by omega
    rcases le_total (((a + b / 2) % b : Nat) : Int) ((b / 2 : Nat) : Int) with hle | hge
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  unfold balancedQ
  dsimp only
  have hqa_abs : (↑qn : Int).natAbs = qn := by simp
  have hneg_abs : (-(↑qn : Int)).natAbs = qn := by simp
  by_cases hu : 0 ≤ ui <;> by_cases hv : 0 ≤ up
  · have hcond : ¬((ui < 0 ∧ 0 ≤ up) ∨ (0 ≤ ui ∧ up < 0)) := by omega
    rw [if_neg hcond]
    have h1 : (a : Int) = ui := Int.natAbs_of_nonneg hu
    have h2 : (b : Int) = up := Int.natAbs_of_nonneg hv
    have hsub : ui - (qn : Int) * up = (a : Int) - (qn : Int) * (b : Int) := by rw [h1, h2]
    rw [hqa_abs, hsub]; refine ⟨rfl, hqmul_le, ?_⟩
    have : (2 : Int) * (((a : Int) - (qn : Int) * (b : Int)).natAbs : Int) ≤ (b : Int) := by
      rw [Int.natCast_natAbs]; exact hrem_abs
    exact_mod_cast this
  · have hcond : (ui < 0 ∧ 0 ≤ up) ∨ (0 ≤ ui ∧ up < 0) := Or.inr ⟨hu, by omega⟩
    rw [if_pos hcond]
    have h1 : (a : Int) = ui := Int.natAbs_of_nonneg hu
    have h2 : (b : Int) = -up := by omega
    have hsub : ui - -(qn : Int) * up = (a : Int) - (qn : Int) * (b : Int) := by nlinarith
    rw [hneg_abs, hsub]; refine ⟨rfl, hqmul_le, ?_⟩
    have : (2 : Int) * (((a : Int) - (qn : Int) * (b : Int)).natAbs : Int) ≤ (b : Int) := by
      rw [Int.natCast_natAbs]; exact hrem_abs
    exact_mod_cast this
  · have hcond : (ui < 0 ∧ 0 ≤ up) ∨ (0 ≤ ui ∧ up < 0) := Or.inl ⟨by omega, hv⟩
    rw [if_pos hcond]
    have h1 : (a : Int) = -ui := by omega
    have h2 : (b : Int) = up := Int.natAbs_of_nonneg hv
    have hsub : ui - -(qn : Int) * up = -((a : Int) - (qn : Int) * (b : Int)) := by nlinarith
    rw [hneg_abs, hsub, Int.natAbs_neg]; refine ⟨rfl, hqmul_le, ?_⟩
    have : (2 : Int) * (((a : Int) - (qn : Int) * (b : Int)).natAbs : Int) ≤ (b : Int) := by
      rw [Int.natCast_natAbs]; exact hrem_abs
    exact_mod_cast this
  · have hcond : ¬((ui < 0 ∧ 0 ≤ up) ∨ (0 ≤ ui ∧ up < 0)) := by omega
    rw [if_neg hcond]
    have h1 : (a : Int) = -ui := by omega
    have h2 : (b : Int) = -up := by omega
    have hsub : ui - (qn : Int) * up = -((a : Int) - (qn : Int) * (b : Int)) := by nlinarith
    rw [hqa_abs, hsub, Int.natAbs_neg]; refine ⟨rfl, hqmul_le, ?_⟩
    have : (2 : Int) * (((a : Int) - (qn : Int) * (b : Int)).natAbs : Int) ≤ (b : Int) := by
      rw [Int.natCast_natAbs]; exact hrem_abs
    exact_mod_cast this

/-- Maximum entry across all rows `[a, a + DBKZ_K)`. -/
def blockMax (k a q : Nat) (B : Nat → Nat → Int) : Nat :=
  (Finset.range q).sup (fun t => rowMax k B (a + t))

theorem rowMax_le_blockMax {k a q t : Nat} {B : Nat → Nat → Int} (ht : t < q) :
    rowMax k B (a + t) ≤ blockMax k a q B :=
  Finset.le_sup (f := fun t => rowMax k B (a + t)) (Finset.mem_range.mpr ht)

/-- Maximum coefficient magnitude across `u[0..DBKZ_K-1]`. -/
def uMax (q : Nat) (u : Nat → Int) : Nat :=
  (Finset.range q).sup (fun t => (u t).natAbs)

theorem natAbs_le_uMax {q : Nat} {u : Nat → Int} {t : Nat} (ht : t < q) :
    (u t).natAbs ≤ uMax q u :=
  Finset.le_sup (f := fun t => (u t).natAbs) (Finset.mem_range.mpr ht)

/-- Dual pairing `⟨y, B[row]⟩`. -/
def dualDot {k : Nat} (y : Fin k → ℝ) (B : Nat → Nat → Int) (row : Nat) : ℝ :=
  ∑ c : Fin k, y c * (B row c.val : ℝ)

theorem dualDot_addmul_eq {k dst src : Nat} {qv : Int} {y : Fin k → ℝ} {B : Nat → Nat → Int} :
    dualDot y (addmulRow B dst src qv) dst = dualDot y B dst + (qv : ℝ) * dualDot y B src := by
  unfold dualDot addmulRow
  simp only [if_true, Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem dualDot_addmul_ne {k dst src row : Nat} {qv : Int} {y : Fin k → ℝ} {B : Nat → Nat → Int}
    (hne : row ≠ dst) :
    dualDot y (addmulRow B dst src qv) row = dualDot y B row := by
  unfold dualDot addmulRow; simp [hne]

theorem dualDot_swap_eq {k r1 r2 : Nat} {y : Fin k → ℝ} {B : Nat → Nat → Int} (row : Nat) :
    dualDot y (swapRow B r1 r2) row =
      if row = r1 then dualDot y B r2 else if row = r2 then dualDot y B r1 else dualDot y B row := by
  unfold dualDot swapRow; split_ifs <;> rfl

-- =====================================================================
-- 2. Cycle Budgets & Verified `ed_cp`, `ed_scan`, `ed_red_lp`, `ed_rnd_lp`
-- =====================================================================

def cyEuclidDualRedStep (k : Nat) : Nat := 80 + cyDbRowAddmul k

def cyEuclidDualRound (k q : Nat) : Nat :=
  66 + 15 * q + q * cyEuclidDualRedStep k

def cyEuclidDual (k q Bu : Nat) : Nat :=
  100 + 26 * q + cyDbRowSwap k + Bu * cyEuclidDualRound k q

private def DualRedMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (a q : Nat) (addr : Nat) : Prop :=
  InRange addr dlay.sb (dlay.sb + 96) ∨
  InRange addr (dlay.sb + 128) (dlay.slot 16) ∨
  InRange addr (dlay.bBase + a * dlay.bStride) (dlay.bBase + (a + q) * dlay.bStride) ∨
  InRange addr dlay.uBase (dlay.uBase + 16 * FP_MAX_Q)

/-- Copy loop `ed_cp (2374..2384)`: copies `bestX[K-1-r]` into `uArr[r]` (`r = 0..K-1`). -/
private theorem ed_cp_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {q : Nat} (hq2 : 2 ≤ q) (hqK : q ≤ FP_DUAL_Q) (bestX : Nat → Int) :
    ∀ (rem j : Nat) (s : State),
      j + rem = q →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_cp) →
      FPRegs dlay.toFPLayout s →
      s.getReg .x6 = BitVec.ofNat 64 dlay.dualEnumLayout.bestXBase →
      s.getReg .x7 = BitVec.ofNat 64 dlay.uBase →
      s.getReg .x11 = BitVec.ofNat 64 q →
      s.getReg .x28 = BitVec.ofNat 64 j →
      (∀ t < q, rdW s (dlay.dualEnumLayout.bestXAddr t) = BitVec.ofInt 64 (bestX t)) →
      (∀ t < j, rdW s (dlay.uAddr t) = BitVec.ofInt 64 (bestX (q - 1 - t))) →
      ∃ sf : State,
        GuardedRunsLe regions s sf (1 + 11 * rem) (1 + 11 * rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_rnd_lp) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (fun a => InRange a dlay.uBase (dlay.uBase + 8 * FP_MAX_Q)) ∧
        (∀ t < q, rdW sf (dlay.uAddr t) = BitVec.ofInt 64 (bestX (q - 1 - t))) := by
  have hq64 : q ≤ FP_MAX_Q := by simp only [FP_DUAL_Q, FP_MAX_Q] at hqK ⊢; omega
  have hK_lt : q < 2048 := by have : FP_DUAL_Q < 2048 := by decide
                              omega
  have hu_lt_dbx : dlay.uBase + 8 * FP_MAX_Q ≤ dlay.dualEnumLayout.bestXBase := by
    have he := dlay.dualEb_eq
    simp only [EnumLayout.bestXBase, EnumLayout.xBase, dlay.dualEnumLayout_eb,
      FPSlideDualLayout.dualSb] at he ⊢; omega
  have hu_lt64 : dlay.uBase + 8 * FP_MAX_Q < 2 ^ 64 := by
    have := dlay.hsd_lt; unfold sdExtraWords at this; simp only [FPSlideDualLayout.uBase, FPSlideDualLayout.db]; omega
  intro rem
  induction rem with
  | zero =>
    intro j s hj hpc hregs hx6 hx7 hx11 hx28 hbx hu
    have hge : ¬ BitVec.slt (s.getReg .x28) (s.getReg .x11) := by
      rw [hx28, hx11, bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (idx := 2861) (target := lbl_ed_rnd_lp)
      (by decide) hpc dec_2861 (Or.inl ⟨hge, pc_branch_fwd (off := 44) (by decide) (by simp [lbl_ed_rnd_lp])⟩)
    exact ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      FPRegs.of_sregs (fun r _ => hr1 r) hregs, MemExcept.of_mem_eq hm1 _,
      fun t ht => by rw [rdW_of_mem_eq hm1]; exact hu t (by omega)⟩
  | succ rem' ih =>
    intro j s hj hpc hregs hx6 hx7 hx11 hx28 hbx hu
    have hjK : j < q := by omega
    have hlt_j : BitVec.slt (s.getReg .x28) (s.getReg .x11) = true := by
      rw [hx28, hx11, bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
    have hbx_w := (dlay.dualEnumLayout.bestXAddr_ok (r := q - 1 - j) (by omega)).toRead.word (show 0 < 2 by decide)
    simp only [mul_zero, add_zero] at hbx_w
    have hu_w := dlay.uArr_ok.word (by unfold FP_DUAL_Q FP_MAX_Q at *; omega : j < 2 * FP_MAX_Q)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (idx := 2861) (target := 2862)
      (by decide) hpc dec_2861 (Or.inr ⟨hlt_j, rfl⟩)
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_addi_neg1_ex (idx := 2862) (by decide) hpc1 dec_2862
      ((hr1 .x11).trans hx11) (by omega) (by omega) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_sub_nat_ex (idx := 2863) (by decide) hpc2 dec_2863
      hx29_2 ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28)) (by omega) (by omega) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx29_4, hr4⟩ := step_slli4_nat_ex (idx := 2864) (by decide) hpc3 dec_2864
      hx29_3 (by omega) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_add_nat_ex (idx := 2865) (by decide) hpc4 dec_2865
      ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6))))
      hx29_4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx31_6, hr6⟩ := step_ld_ex (idx := 2866)
      (addr := dlay.dualEnumLayout.bestXAddr (q - 1 - j))
      (by omega) hpc5 dec_2866 (by rw [hx30_5, sext12_zero, BitVec.add_zero]; rfl)
      hbx_w.1 hbx_w.2.1 hbx_w.2.2 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx29_7, hr7⟩ := step_slli3_nat_ex (idx := 2867) (by decide) hpc6 dec_2867
      ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans
        ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28))))))
      (by omega) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx30_8, hr8⟩ := step_add_nat_ex (idx := 2868) (by decide) hpc7 dec_2868
      ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans
        ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))))))
      hx29_7 (by decide)
    obtain ⟨s9, r9, hpc9, hsd9_eq, hsd9_ne, hr9⟩ := step_sd_ex (idx := 2869) (addr := dlay.uAddr j)
      (by decide) hpc8 dec_2869 (by rw [hx30_8, sext12_zero, BitVec.add_zero]; rfl)
      hu_w.1 hu_w.2.1 hu_w.2.2
    obtain ⟨s10, r10, hpc10, hm10, hx28_10, hr10⟩ := step_addi_nat_ex (idx := 2870) (off := 1)
      (by decide) hpc9 dec_2870
      ((hr9 .x28).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans
        ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans
          ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28)))))))))
      (by decide) rfl (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_j_ex (idx := 2871) (target := lbl_ed_cp)
      (by decide) hpc10 dec_2871 (pc_jal_bwd (off := 2097112) (by decide) (by decide) (by omega) (by simp [lbl_ed_cp]))
    have hm8s : s8.mem = s.mem :=
      hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
    have r_iter : GuardedRunsLe regions s s11 11 11 :=
      (((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
        (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
        (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
        (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
        (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
        (GuardedRunsLe.of_exact r11)).mono (by omega) (by omega)
    have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr11 reg).trans ((hr10 reg hne_r.1).trans ((hr9 reg).trans ((hr8 reg hne_r.2.2.1).trans
        ((hr7 reg hne_r.2.1).trans ((hr6 reg hne_r.2.2.2).trans ((hr5 reg hne_r.2.2.1).trans
          ((hr4 reg hne_r.2.1).trans ((hr3 reg hne_r.2.1).trans ((hr2 reg hne_r.2.1).trans (hr1 reg))))))))))) hregs
    have hmem_s_11 : MemExcept s s11 (fun addr => addr = dlay.uAddr j) := fun addr ha hne => by
      rw [rdW_of_mem_eq (hm11.trans hm10), hsd9_ne addr ha hne, rdW_of_mem_eq hm8s]
    have hbx11 : ∀ t < q, rdW s11 (dlay.dualEnumLayout.bestXAddr t) = BitVec.ofInt 64 (bestX t) := fun t ht => by
      have hlt64 : dlay.dualEnumLayout.bestXAddr t < 2 ^ 64 := by
        have := (dlay.dualEnumLayout.bestXAddr_ok (r := t) (by omega)).lt_pow64; omega
      have hne : dlay.dualEnumLayout.bestXAddr t ≠ dlay.uAddr j := by
        simp only [EnumLayout.bestXAddr, FPSlideDualLayout.uAddr]; omega
      exact (hmem_s_11 _ hlt64 hne).trans (hbx t ht)
    have hu11 : ∀ t < j + 1, rdW s11 (dlay.uAddr t) = BitVec.ofInt 64 (bestX (q - 1 - t)) := fun t ht => by
      by_cases htj : t = j
      · rw [htj, rdW_of_mem_eq (hm11.trans hm10), hsd9_eq, hr8 .x31 (by decide), hr7 .x31 (by decide),
            hx31_6, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), hbx _ (by omega)]
      · exact (hmem_s_11 _ (by simp only [FPSlideDualLayout.uAddr]; omega)
          (by simp only [FPSlideDualLayout.uAddr]; omega)).trans (hu t (by omega))
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, huf⟩ := ih (j + 1) s11 (by omega) hpc11 hregs11
      (by rw [hr11 .x6, hr10 .x6 (by decide), hr9 .x6, hr8 .x6 (by decide), hr7 .x6 (by decide),
              hr6 .x6 (by decide), hr5 .x6 (by decide), hr4 .x6 (by decide), hr3 .x6 (by decide),
              hr2 .x6 (by decide), hr1 .x6, hx6])
      (by rw [hr11 .x7, hr10 .x7 (by decide), hr9 .x7, hr8 .x7 (by decide), hr7 .x7 (by decide),
              hr6 .x7 (by decide), hr5 .x7 (by decide), hr4 .x7 (by decide), hr3 .x7 (by decide),
              hr2 .x7 (by decide), hr1 .x7, hx7])
      (by rw [hr11 .x11, hr10 .x11 (by decide), hr9 .x11, hr8 .x11 (by decide), hr7 .x11 (by decide),
              hr6 .x11 (by decide), hr5 .x11 (by decide), hr4 .x11 (by decide), hr3 .x11 (by decide),
              hr2 .x11 (by decide), hr1 .x11, hx11])
      ((hr11 .x28).trans hx28_10) hbx11 hu11
    exact ⟨sf, (r_iter.thenDo rf).mono (by omega) (by omega), hpcf, hregsf,
      (hmem_s_11.mono fun a ha => by subst ha; unfold InRange; simp only [FPSlideDualLayout.uAddr]; omega).trans hmemf, huf⟩

/-- Scan loop `ed_scan (2401..2415)`: finds nonzero count `nz_cnt`, argmin index `min_p`, and `min_abs`. -/
private theorem ed_scan_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {q : Nat} (hqK : q ≤ FP_DUAL_Q) (u : Nat → Int)
    (hu_b : ∀ t < q, (u t).natAbs < 2 ^ 62) :
    ∀ (rem j nz_cnt min_p min_abs : Nat) (s : State),
      j + rem = q →
      nz_cnt ≤ j →
      (nz_cnt = 0 → ∀ t < j, u t = 0) →
      (0 < nz_cnt → min_p < j ∧ u min_p ≠ 0 ∧ min_abs = (u min_p).natAbs ∧
        ∀ t < j, u t ≠ 0 → min_abs ≤ (u t).natAbs) →
      (nz_cnt = 1 → ∀ t < j, u t ≠ 0 → t = min_p) →
      (1 < nz_cnt → ∃ t1 < j, ∃ t2 < j, t1 ≠ t2 ∧ u t1 ≠ 0 ∧ u t2 ≠ 0) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_scan) →
      FPRegs dlay.toFPLayout s →
      s.getReg .x5 = BitVec.ofNat 64 dlay.db →
      s.getReg .x7 = BitVec.ofNat 64 dlay.uBase →
      s.getReg .x11 = BitVec.ofNat 64 q →
      s.getReg .x28 = BitVec.ofNat 64 j →
      s.getReg .x13 = BitVec.ofNat 64 nz_cnt →
      s.getReg .x14 = BitVec.ofNat 64 min_p →
      s.getReg .x15 = BitVec.ofNat 64 min_abs →
      (∀ t < q, rdW s (dlay.uAddr t) = BitVec.ofInt 64 (u t)) →
      ∃ (sf : State) (nz' mp' ma' : Nat),
        GuardedRunsLe regions s sf (1 + 15 * rem) (1 + 15 * rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_scan_done) ∧
        sf.mem = s.mem ∧
        FPRegs dlay.toFPLayout sf ∧
        sf.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
        sf.getReg .x11 = BitVec.ofNat 64 q ∧
        sf.getReg .x13 = BitVec.ofNat 64 nz' ∧
        sf.getReg .x14 = BitVec.ofNat 64 mp' ∧
        sf.getReg .x15 = BitVec.ofNat 64 ma' ∧
        nz' ≤ q ∧
        (nz' = 0 → ∀ t < q, u t = 0) ∧
        (0 < nz' → mp' < q ∧ u mp' ≠ 0 ∧ ma' = (u mp').natAbs ∧
          ∀ t < q, u t ≠ 0 → ma' ≤ (u t).natAbs) ∧
        (nz' = 1 → ∀ t < q, u t ≠ 0 → t = mp') ∧
        (1 < nz' → ∃ t1 < q, ∃ t2 < q, t1 ≠ t2 ∧ u t1 ≠ 0 ∧ u t2 ≠ 0) := by
  have hq64 : q ≤ FP_MAX_Q := by simp only [FP_DUAL_Q, FP_MAX_Q] at hqK ⊢; omega
  have hK_lt : q < 2048 := by have : FP_DUAL_Q < 2048 := by decide
                              omega
  intro rem
  induction rem with
  | zero =>
    intro j nz_cnt min_p min_abs s hj hnz_le hnz0 hnzp hnz1 hnz2 hpc hregs hx5 hx7 hx11 hx28 hx13 hx14 hx15 _
    have hge : ¬ BitVec.slt (s.getReg .x28) (s.getReg .x11) := by
      rw [hx28, hx11, bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (idx := 2879) (target := lbl_ed_scan_done)
      (by decide) hpc dec_2879 (Or.inl ⟨hge, pc_branch_fwd (off := 60) (by decide) (by simp [lbl_ed_scan_done])⟩)
    exact ⟨s1, nz_cnt, min_p, min_abs, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega),
      hpc1, hm1, FPRegs.of_sregs (fun r _ => hr1 r) hregs, (hr1 .x5).trans hx5, (hr1 .x11).trans hx11,
      (hr1 .x13).trans hx13, (hr1 .x14).trans hx14, (hr1 .x15).trans hx15,
      by omega, fun h t ht => hnz0 h t (by omega),
      fun h => let ⟨h1, h2, h3, h4⟩ := hnzp h; ⟨by omega, h2, h3, fun t ht => h4 t (by omega)⟩,
      fun h t ht => hnz1 h t (by omega),
      fun h => let ⟨t1, ht1, t2, ht2, hne, hu1, hu2⟩ := hnz2 h; ⟨t1, by omega, t2, by omega, hne, hu1, hu2⟩⟩
  | succ rem' ih =>
    intro j nz_cnt min_p min_abs s hj hnz_le hnz0 hnzp hnz1 hnz2 hpc hregs hx5 hx7 hx11 hx28 hx13 hx14 hx15 hu_w
    have hjK : j < q := by omega
    have hlt_j : BitVec.slt (s.getReg .x28) (s.getReg .x11) = true := by
      rw [hx28, hx11, bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
    have huj_rd := dlay.uArr_ok.toRead.word (by unfold FP_DUAL_Q FP_MAX_Q at *; omega : j < 2 * FP_MAX_Q)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (idx := 2879) (target := 2880)
      (by decide) hpc dec_2879 (Or.inr ⟨hlt_j, rfl⟩)
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_slli3_nat_ex (idx := 2880) (by decide) hpc1 dec_2880
      ((hr1 .x28).trans hx28) (by omega) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx30_3, hr3⟩ := step_add_nat_ex (idx := 2881) (by decide) hpc2 dec_2881
      ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)) hx29_2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx31_4, hr4⟩ := step_ld_ex (idx := 2882) (addr := dlay.uAddr j)
      (by decide) hpc3 dec_2882 (by rw [hx30_3, sext12_zero, BitVec.add_zero]; rfl)
      huj_rd.1 huj_rd.2.1 huj_rd.2.2 (by decide)
    have hm4s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hx31_4_eq : s4.getReg .x31 = BitVec.ofInt 64 (u j) := by
      rw [hx31_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hu_w j hjK]
    have hkeep4 : ∀ reg, reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → s4.getReg reg = s.getReg reg := fun reg h29 h30 h31 =>
      (hr4 reg h31).trans ((hr3 reg h30).trans ((hr2 reg h29).trans (hr1 reg)))
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun reg hreg =>
      hkeep4 reg
        (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs
    have hstep_to_next : ∃ (sn : State) (nz1 mp1 ma1 : Nat),
        GuardedRunsLe regions s4 sn 9 9 ∧
        sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_scan_next) ∧
        sn.mem = s4.mem ∧
        FPRegs dlay.toFPLayout sn ∧
        sn.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
        sn.getReg .x7 = BitVec.ofNat 64 dlay.uBase ∧
        sn.getReg .x11 = BitVec.ofNat 64 q ∧
        sn.getReg .x28 = BitVec.ofNat 64 j ∧
        sn.getReg .x13 = BitVec.ofNat 64 nz1 ∧
        sn.getReg .x14 = BitVec.ofNat 64 mp1 ∧
        sn.getReg .x15 = BitVec.ofNat 64 ma1 ∧
        nz1 ≤ j + 1 ∧
        (nz1 = 0 → ∀ t < j + 1, u t = 0) ∧
        (0 < nz1 → mp1 < j + 1 ∧ u mp1 ≠ 0 ∧ ma1 = (u mp1).natAbs ∧
          ∀ t < j + 1, u t ≠ 0 → ma1 ≤ (u t).natAbs) ∧
        (nz1 = 1 → ∀ t < j + 1, u t ≠ 0 → t = mp1) ∧
        (1 < nz1 → ∃ t1 < j + 1, ∃ t2 < j + 1, t1 ≠ t2 ∧ u t1 ≠ 0 ∧ u t2 ≠ 0) := by
      have huj_b := hu_b j hjK
      by_cases huj0 : u j = 0
      · have hx31_z : s4.getReg .x31 = s4.getReg .x0 := by rw [hx31_4_eq, huj0, getReg_x0]; rfl
        obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_beq_ex (idx := 2883) (target := lbl_ed_scan_next)
          (by decide) hpc4 dec_2883 (Or.inl ⟨hx31_z, pc_branch_fwd (off := 36) (by decide) (by simp [lbl_ed_scan_next])⟩)
        refine ⟨s5, nz_cnt, min_p, min_abs, (GuardedRunsLe.of_exact r5).mono (by omega) (by omega),
          hpc5, hm5, FPRegs.of_sregs (fun r _ => hr5 r) hregs4,
          (hr5 .x5).trans ((hkeep4 .x5 (by decide) (by decide) (by decide)).trans hx5),
          (hr5 .x7).trans ((hkeep4 .x7 (by decide) (by decide) (by decide)).trans hx7),
          (hr5 .x11).trans ((hkeep4 .x11 (by decide) (by decide) (by decide)).trans hx11),
          (hr5 .x28).trans ((hkeep4 .x28 (by decide) (by decide) (by decide)).trans hx28),
          (hr5 .x13).trans ((hkeep4 .x13 (by decide) (by decide) (by decide)).trans hx13),
          (hr5 .x14).trans ((hkeep4 .x14 (by decide) (by decide) (by decide)).trans hx14),
          (hr5 .x15).trans ((hkeep4 .x15 (by decide) (by decide) (by decide)).trans hx15),
          by omega, ?_, ?_, ?_, ?_⟩
        · intro h0 t ht
          by_cases htj : t = j
          · subst htj; exact huj0
          · exact hnz0 h0 t (by omega)
        · intro hp
          obtain ⟨h1, h2, h3, h4⟩ := hnzp hp
          refine ⟨by omega, h2, h3, fun t ht htnz => ?_⟩
          have hne : t ≠ j := fun h => by subst h; exact htnz huj0
          exact h4 t (by omega) htnz
        · intro h1 t ht htnz
          have hne : t ≠ j := fun h => by subst h; exact htnz huj0
          exact hnz1 h1 t (by omega) htnz
        · intro h2; obtain ⟨t1, ht1, t2, ht2, hne, hu1, hu2⟩ := hnz2 h2
          exact ⟨t1, by omega, t2, by omega, hne, hu1, hu2⟩
      · -- u j != 0: compute |u j| in x16, update (min_p, min_abs, nz_cnt)
        have hx31_nz : s4.getReg .x31 ≠ s4.getReg .x0 := by
          rw [hx31_4_eq, getReg_x0]; intro hc
          have ht := congrArg BitVec.toInt hc
          rw [bv64_toInt_ofInt (by omega) (by omega), BitVec.toInt_zero] at ht
          exact huj0 ht
        obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_beq_ex (idx := 2883) (target := 2884)
          (by decide) hpc4 dec_2883 (Or.inr ⟨hx31_nz, rfl⟩)
        obtain ⟨s6, r6, hpc6, hm6, hx16_6, hr6⟩ := step_mv_bv_ex (idx := 2884) (by decide) hpc5 dec_2884
          ((hr5 .x31).trans hx31_4_eq) (by decide)
        -- 2407..2408 -> 2409: x16 := |u j|
        have habs_j : ∃ s7 : State, GuardedRunsLe regions s6 s7 2 2 ∧
            s7.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_sabs) ∧ s7.mem = s6.mem ∧
            s7.getReg .x16 = BitVec.ofNat 64 (u j).natAbs ∧
            (∀ reg, reg ≠ .x16 → s7.getReg reg = s6.getReg reg) := by
          have hslt_j : BitVec.slt (s6.getReg .x16) (s6.getReg .x0) = true ↔ u j < 0 := by
            rw [hx16_6, getReg_x0, BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, bv64_toInt_ofInt (by omega) (by omega)]
          by_cases hneg : u j < 0
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2885) (target := 2886)
              (by decide) hpc6 dec_2885 (Or.inr ⟨hslt_j.mpr hneg, rfl⟩)
            obtain ⟨sb, rb, hpcb, hmb, hx16b, hrb⟩ := step_neg_int_ex (idx := 2886) (x := u j)
              (by decide) hpca dec_2886 ((hra .x16).trans hx16_6) (by decide)
            have hnat : BitVec.ofInt 64 (-u j) = BitVec.ofNat 64 (u j).natAbs := by
              rw [show (-u j) = ((u j).natAbs : Int) by omega, bv64_ofInt_natCast]
            exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
              hpcb, hmb.trans hma, hx16b.trans hnat, fun reg hne => (hrb reg hne).trans (hra reg)⟩
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2885) (target := lbl_ed_sabs)
              (by decide) hpc6 dec_2885 (Or.inl ⟨fun h => hneg (hslt_j.mp h), pc_branch_fwd (off := 8) (by decide) (by simp [lbl_ed_sabs])⟩)
            have hnat : BitVec.ofInt 64 (u j) = BitVec.ofNat 64 (u j).natAbs := by
              conv_lhs => rw [show u j = ((u j).natAbs : Int) by omega]
              rw [bv64_ofInt_natCast]
            exact ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca, hma,
              (hra .x16).trans (hx16_6.trans hnat), fun reg _ => hra reg⟩
        obtain ⟨s7, r7, hpc7, hm7, hx16_7, hr7⟩ := habs_j
        have hkeep7 : ∀ reg, reg ≠ .x16 → s7.getReg reg = s4.getReg reg := fun reg h16 =>
          (hr7 reg h16).trans ((hr6 reg h16).trans (hr5 reg))
        have hregs7 : FPRegs dlay.toFPLayout s7 := FPRegs.of_sregs (fun reg hreg =>
          hkeep7 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs4
        have hm74 : s7.mem = s4.mem := hm7.trans (hm6.trans hm5)
        -- 2409..2413 -> 2414: update (mp, ma) if nz_cnt = 0 or |u j| < min_abs; then nz_cnt += 1
        have hset_min : ∀ (sm : State),
            (nz_cnt = 0 ∨ (0 < nz_cnt ∧ (u j).natAbs < min_abs)) →
            sm.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_set_min) →
            sm.mem = s4.mem →
            FPRegs dlay.toFPLayout sm →
            sm.getReg .x5 = BitVec.ofNat 64 dlay.db →
            sm.getReg .x7 = BitVec.ofNat 64 dlay.uBase →
            sm.getReg .x11 = BitVec.ofNat 64 q →
            sm.getReg .x28 = BitVec.ofNat 64 j →
            sm.getReg .x13 = BitVec.ofNat 64 nz_cnt →
            sm.getReg .x16 = BitVec.ofNat 64 (u j).natAbs →
            ∃ sn : State, GuardedRunsLe regions sm sn 3 3 ∧
              sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_scan_next) ∧ sn.mem = s4.mem ∧
              FPRegs dlay.toFPLayout sn ∧
              sn.getReg .x5 = BitVec.ofNat 64 dlay.db ∧ sn.getReg .x7 = BitVec.ofNat 64 dlay.uBase ∧
              sn.getReg .x11 = BitVec.ofNat 64 q ∧ sn.getReg .x28 = BitVec.ofNat 64 j ∧
              sn.getReg .x13 = BitVec.ofNat 64 (nz_cnt + 1) ∧
              sn.getReg .x14 = BitVec.ofNat 64 j ∧ sn.getReg .x15 = BitVec.ofNat 64 (u j).natAbs := by
          intro sm _ hpc_m hmm hregm hm5 hm7' hm11 hm28 hm13 hm16
          obtain ⟨sa, ra, hpca, hma, hx14a, hra⟩ := step_mv_bv_ex (idx := 2889) (by decide) hpc_m dec_2889 hm28 (by decide)
          obtain ⟨sb, rb, hpcb, hmb, hx15b, hrb⟩ := step_mv_bv_ex (idx := 2890) (by decide) hpca dec_2890
            ((hra .x16 (by decide)).trans hm16) (by decide)
          obtain ⟨sc, rc, hpcc, hmc, hx13c, hrc⟩ := step_addi_nat_ex (idx := 2891) (off := 1) (by decide) hpcb dec_2891
            ((hrb .x13 (by decide)).trans ((hra .x13 (by decide)).trans hm13)) (by decide) rfl (by decide)
          exact ⟨sc, (((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).thenDo
            (GuardedRunsLe.of_exact rc)).mono (by omega) (by omega),
            hpcc, hmc.trans (hmb.trans (hma.trans hmm)),
            FPRegs.of_sregs (fun reg hreg => by
              have hne_r : reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 := by
                rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              exact (hrc reg hne_r.1).trans ((hrb reg hne_r.2.2).trans (hra reg hne_r.2.1))) hregm,
            (hrc .x5 (by decide)).trans ((hrb .x5 (by decide)).trans ((hra .x5 (by decide)).trans hm5)),
            (hrc .x7 (by decide)).trans ((hrb .x7 (by decide)).trans ((hra .x7 (by decide)).trans hm7')),
            (hrc .x11 (by decide)).trans ((hrb .x11 (by decide)).trans ((hra .x11 (by decide)).trans hm11)),
            (hrc .x28 (by decide)).trans ((hrb .x28 (by decide)).trans ((hra .x28 (by decide)).trans hm28)),
            hx13c, (hrc .x14 (by decide)).trans ((hrb .x14 (by decide)).trans hx14a),
            (hrc .x15 (by decide)).trans hx15b⟩
        have hnz_eq7 : s7.getReg .x13 = BitVec.ofNat 64 nz_cnt :=
          (hkeep7 .x13 (by decide)).trans ((hkeep4 .x13 (by decide) (by decide) (by decide)).trans hx13)
        have hma_eq7 : s7.getReg .x15 = BitVec.ofNat 64 min_abs :=
          (hkeep7 .x15 (by decide)).trans ((hkeep4 .x15 (by decide) (by decide) (by decide)).trans hx15)
        by_cases hnz_z : nz_cnt = 0
        · have hx13_z : s7.getReg .x13 = s7.getReg .x0 := by rw [hnz_eq7, hnz_z, getReg_x0]
          obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_beq_ex (idx := 2887) (target := lbl_ed_set_min)
            (by decide) hpc7 dec_2887 (Or.inl ⟨hx13_z, pc_branch_fwd (off := 8) (by decide) (by simp [lbl_ed_set_min])⟩)
          obtain ⟨sn, rn, hpcn, hmn, hregsn, h5n, h7n, h11n, h28n, h13n, h14n, h15n⟩ :=
            hset_min s8 (Or.inl hnz_z) hpc8 (hm8.trans hm74) (FPRegs.of_sregs (fun r _ => hr8 r) hregs7)
              ((hr8 .x5).trans ((hkeep7 .x5 (by decide)).trans ((hkeep4 .x5 (by decide) (by decide) (by decide)).trans hx5)))
              ((hr8 .x7).trans ((hkeep7 .x7 (by decide)).trans ((hkeep4 .x7 (by decide) (by decide) (by decide)).trans hx7)))
              ((hr8 .x11).trans ((hkeep7 .x11 (by decide)).trans ((hkeep4 .x11 (by decide) (by decide) (by decide)).trans hx11)))
              ((hr8 .x28).trans ((hkeep7 .x28 (by decide)).trans ((hkeep4 .x28 (by decide) (by decide) (by decide)).trans hx28)))
              ((hr8 .x13).trans hnz_eq7) ((hr8 .x16).trans hx16_7)
          have r_all : GuardedRunsLe regions s4 sn 9 9 :=
            (((((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo r7).thenDo
              (GuardedRunsLe.of_exact r8)).thenDo rn).mono (by omega) (by omega)
          refine ⟨sn, nz_cnt + 1, j, (u j).natAbs, r_all, hpcn, hmn, hregsn, h5n, h7n, h11n, h28n, h13n, h14n, h15n,
            by omega, fun h => by omega, ?_, ?_, fun h => by omega⟩
          · intro _; refine ⟨by omega, huj0, rfl, fun t ht htnz => ?_⟩
            by_cases htj : t = j
            · subst htj; exact le_rfl
            · exact absurd (hnz0 hnz_z t (by omega)) htnz
          · intro _ t ht htnz
            by_cases htj : t = j
            · exact htj
            · exact absurd (hnz0 hnz_z t (by omega)) htnz
        · have hnz_pos : 0 < nz_cnt := Nat.pos_of_ne_zero hnz_z
          obtain ⟨hmp_lt, hmp_nz, hma_eq, hma_min⟩ := hnzp hnz_pos
          have hma_lt62 : min_abs < 2 ^ 62 := by rw [hma_eq]; exact hu_b min_p (by omega)
          have hx13_nz : s7.getReg .x13 ≠ s7.getReg .x0 := by
            rw [hnz_eq7, getReg_x0]; intro hc
            have htn := congrArg BitVec.toNat hc
            rw [bv64_toNat_eq (by omega)] at htn; simp at htn; omega
          obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_beq_ex (idx := 2887) (target := 2888)
            (by decide) hpc7 dec_2887 (Or.inr ⟨hx13_nz, rfl⟩)
          have hslt_min : BitVec.slt (s8.getReg .x16) (s8.getReg .x15) = true ↔ (u j).natAbs < min_abs := by
            rw [hr8 .x16, hx16_7, hr8 .x15, hma_eq7, bv64_slt_of_nat_lt63 (by omega) (by omega)]
          by_cases hlt_m : (u j).natAbs < min_abs
          · obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_bge_ex (idx := 2888) (target := lbl_ed_set_min)
              (by decide) hpc8 dec_2888 (Or.inr ⟨hslt_min.mpr hlt_m, rfl⟩)
            obtain ⟨sn, rn, hpcn, hmn, hregsn, h5n, h7n, h11n, h28n, h13n, h14n, h15n⟩ :=
              hset_min s9 (Or.inr ⟨hnz_pos, hlt_m⟩) hpc9 (hm9.trans (hm8.trans hm74))
                (FPRegs.of_sregs (fun r _ => (hr9 r).trans (hr8 r)) hregs7)
                ((hr9 .x5).trans ((hr8 .x5).trans ((hkeep7 .x5 (by decide)).trans ((hkeep4 .x5 (by decide) (by decide) (by decide)).trans hx5))))
                ((hr9 .x7).trans ((hr8 .x7).trans ((hkeep7 .x7 (by decide)).trans ((hkeep4 .x7 (by decide) (by decide) (by decide)).trans hx7))))
                ((hr9 .x11).trans ((hr8 .x11).trans ((hkeep7 .x11 (by decide)).trans ((hkeep4 .x11 (by decide) (by decide) (by decide)).trans hx11))))
                ((hr9 .x28).trans ((hr8 .x28).trans ((hkeep7 .x28 (by decide)).trans ((hkeep4 .x28 (by decide) (by decide) (by decide)).trans hx28))))
                ((hr9 .x13).trans ((hr8 .x13).trans hnz_eq7)) ((hr9 .x16).trans ((hr8 .x16).trans hx16_7))
            have r_all : GuardedRunsLe regions s4 sn 9 9 :=
              ((((((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo r7).thenDo
                (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo rn).mono (by omega) (by omega)
            refine ⟨sn, nz_cnt + 1, j, (u j).natAbs, r_all, hpcn, hmn, hregsn, h5n, h7n, h11n, h28n, h13n, h14n, h15n,
              by omega, fun h => by omega, ?_, fun h => by omega, ?_⟩
            · intro _; refine ⟨by omega, huj0, rfl, fun t ht htnz => ?_⟩
              by_cases htj : t = j
              · subst htj; exact le_rfl
              · have := hma_min t (by omega) htnz; omega
            · intro _; exact ⟨min_p, by omega, j, by omega, by omega, hmp_nz, huj0⟩
          · obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_bge_ex (idx := 2888) (target := lbl_ed_cnt_only)
              (by decide) hpc8 dec_2888 (Or.inl ⟨fun h => hlt_m (hslt_min.mp h), pc_branch_fwd (off := 12) (by decide) (by simp [lbl_ed_cnt_only])⟩)
            obtain ⟨s10, r10, hpc10, hm10, hx13_10, hr10⟩ := step_addi_nat_ex (idx := 2891) (off := 1)
              (by decide) hpc9 dec_2891 ((hr9 .x13).trans ((hr8 .x13).trans hnz_eq7)) (by decide) rfl (by decide)
            have r_all : GuardedRunsLe regions s4 s10 9 9 :=
              ((((((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo r7).thenDo
                (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
                (GuardedRunsLe.of_exact r10)).mono (by omega) (by omega)
            refine ⟨s10, nz_cnt + 1, min_p, min_abs, r_all, hpc10, hm10.trans (hm9.trans (hm8.trans hm74)),
              FPRegs.of_sregs (fun reg hreg =>
                (hr10 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans
                  ((hr9 reg).trans (hr8 reg))) hregs7,
              (hr10 .x5 (by decide)).trans ((hr9 .x5).trans ((hr8 .x5).trans ((hkeep7 .x5 (by decide)).trans ((hkeep4 .x5 (by decide) (by decide) (by decide)).trans hx5)))),
              (hr10 .x7 (by decide)).trans ((hr9 .x7).trans ((hr8 .x7).trans ((hkeep7 .x7 (by decide)).trans ((hkeep4 .x7 (by decide) (by decide) (by decide)).trans hx7)))),
              (hr10 .x11 (by decide)).trans ((hr9 .x11).trans ((hr8 .x11).trans ((hkeep7 .x11 (by decide)).trans ((hkeep4 .x11 (by decide) (by decide) (by decide)).trans hx11)))),
              (hr10 .x28 (by decide)).trans ((hr9 .x28).trans ((hr8 .x28).trans ((hkeep7 .x28 (by decide)).trans ((hkeep4 .x28 (by decide) (by decide) (by decide)).trans hx28)))),
              hx13_10,
              (hr10 .x14 (by decide)).trans ((hr9 .x14).trans ((hr8 .x14).trans ((hkeep7 .x14 (by decide)).trans ((hkeep4 .x14 (by decide) (by decide) (by decide)).trans hx14)))),
              (hr10 .x15 (by decide)).trans ((hr9 .x15).trans ((hr8 .x15).trans hma_eq7)),
              by omega, fun h => by omega, ?_, fun h => by omega, ?_⟩
            · intro _; refine ⟨by omega, hmp_nz, hma_eq, fun t ht htnz => ?_⟩
              by_cases htj : t = j
              · subst htj; omega
              · exact hma_min t (by omega) htnz
            · intro _; exact ⟨min_p, by omega, j, by omega, by omega, hmp_nz, huj0⟩
    obtain ⟨sn, nz1, mp1, ma1, rn, hpcn, hmn, hregsn, h5n, h7n, h11n, h28n, h13n, h14n, h15n, hnz1_le, hnz1_0, hnz1_p, hnz1_1, hnz1_2⟩ := hstep_to_next
    -- 2414..2415: j += 1; J ed_scan
    obtain ⟨s11, r11, hpc11, hm11, hx28_11, hr11⟩ := step_addi_nat_ex (idx := 2892) (off := 1)
      (by decide) hpcn dec_2892 h28n (by decide) rfl (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hr12⟩ := step_j_ex (idx := 2893) (target := lbl_ed_scan)
      (by decide) hpc11 dec_2893 (pc_jal_bwd (off := 2097096) (by decide) (by decide) (by omega) (by simp [lbl_ed_scan]))
    have hm12s : s12.mem = s.mem := hm12.trans (hm11.trans (hmn.trans hm4s))
    obtain ⟨sf, nz', mp', ma', rf, hpcf, hmf, hregsf, h5f, h11f, h13f, h14f, h15f, hle', h0', hp', h1', h2'⟩ :=
      ih (j + 1) nz1 mp1 ma1 s12 (by omega) hnz1_le hnz1_0 hnz1_p hnz1_1 hnz1_2 hpc12
        (FPRegs.of_sregs (fun reg hreg =>
          (hr12 reg).trans (hr11 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregsn)
        ((hr12 .x5).trans ((hr11 .x5 (by decide)).trans h5n))
        ((hr12 .x7).trans ((hr11 .x7 (by decide)).trans h7n))
        ((hr12 .x11).trans ((hr11 .x11 (by decide)).trans h11n))
        ((hr12 .x28).trans hx28_11)
        ((hr12 .x13).trans ((hr11 .x13 (by decide)).trans h13n))
        ((hr12 .x14).trans ((hr11 .x14 (by decide)).trans h14n))
        ((hr12 .x15).trans ((hr11 .x15 (by decide)).trans h15n))
        (fun t ht => (rdW_of_mem_eq hm12s _).trans (hu_w t ht))
    have r_iter : GuardedRunsLe regions s s12 15 15 :=
      ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
        (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo rn).thenDo
        ((GuardedRunsLe.of_exact r11).thenDo (GuardedRunsLe.of_exact r12))).mono (by omega) (by omega)
    exact ⟨sf, nz', mp', ma', (r_iter.thenDo rf).mono (by omega) (by omega),
      hpcf, hmf.trans hm12s, hregsf, h5f, h11f, h13f, h14f, h15f, hle', h0', hp', h1', h2'⟩

set_option maxHeartbeats 800000 in
/-- Reduction round loop `ed_red_lp (2427..2483)` for fixed pivot `p < q` with `u p ≠ 0`. -/
private theorem ed_red_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a q p U0 M0 : Nat} (y : Fin k → ℝ)
    (hq2 : 2 ≤ q) (hqK : q ≤ FP_DUAL_Q) (haK : a + q ≤ k) (hpK : p < q)
    (hLB_pos : 0 < FP_L_B) (hLB_le_W : FP_L_B ≤ FP_L_W) (hLB_lt : 8 * FP_L_B < 2048)
    (hLmu_lt : 8 * FP_L_MU < 2048) (hMult_lt : 2 * q + 3 < 2048) (hConst_lt : 8 * (16 + 4 * q) < 4096)
    (hU0_lt : U0 < 2 ^ 61)
    (hfit_3UM : (3 * U0 * M0 : Int) < 2 ^ (64 * FP_L_B - 1)) :
    ∀ (rem i : Nat) (u : Nat → Int) (B : Nat → Nat → Int) (s : State),
      i + rem = q →
      u p ≠ 0 →
      (∀ t < q, (u t).natAbs ≤ U0) →
      (∀ t < i, t ≠ p → 2 * (u t).natAbs ≤ (u p).natAbs) →
      rowMax k B (a + p) ≤ M0 →
      (∀ t, i ≤ t → t < q → rowMax k B (a + t) ≤ M0) →
      (∀ t < i, (u p).natAbs * rowMax k B (a + t) ≤ 3 * U0 * M0) →
      (∀ t < q, dualDot y B (a + t) = (u t : ℝ)) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_red_lp) →
      FPRegs dlay.toFPLayout s →
      SDPtrs dlay s →
      rdW s (dlay.db + 24) = BitVec.ofNat 64 a →
      rdW s (dlay.db + 32) = BitVec.ofNat 64 q →
      rdW s (dlay.db + 40) = BitVec.ofNat 64 i →
      rdW s (dlay.db + 48) = BitVec.ofNat 64 p →
      (∀ t < q, rdW s (dlay.uAddr t) = BitVec.ofInt 64 (u t)) →
      (∀ row < k, ∀ c < k, getS s (dlay.bAddr row c) FP_L_B = B row c) →
      ∃ (sf : State) (u' : Nat → Int) (B' : Nat → Nat → Int),
        GuardedRunsLe regions s sf (22 + rem * cyEuclidDualRedStep k) (22 + rem * cyEuclidDualRedStep k) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_rnd_lp) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (PrimalEuclidMod dlay a q) ∧
        SameRowBlockSpan a q (toFinRow k B) (toFinRow k B') ∧
        u' p = u p ∧
        (∀ t < q, t ≠ p → 2 * (u' t).natAbs ≤ (u p).natAbs) ∧
        (u p).natAbs * blockMax k a q B' ≤ 3 * U0 * M0 ∧
        (∀ t < q, dualDot y B' (a + t) = (u' t : ℝ)) ∧
        (∀ t < q, rdW sf (dlay.uAddr t) = BitVec.ofInt 64 (u' t)) ∧
        (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B' row c) ∧
        rdW sf (dlay.db + 0) = rdW s (dlay.db + 0) ∧
        rdW sf (dlay.db + 24) = BitVec.ofNat 64 a ∧
        rdW sf (dlay.db + 32) = BitVec.ofNat 64 q := by
  have hq64 : q ≤ FP_MAX_Q := by simp only [FP_DUAL_Q, FP_MAX_Q] at hqK ⊢; omega
  have hN_lt : FP_N < 2 ^ 20 := by decide
  have hK_lt : q < 2048 := by have : FP_DUAL_Q < 2048 := by decide
                              omega
  have hdb_lt := dlay.db_lt_pow64
  have hu_lt64 : dlay.uBase + 8 * FP_MAX_Q < 2 ^ 64 := by
    have := dlay.hsd_lt; unfold sdExtraWords at this; simp only [FPSlideDualLayout.uBase, FPSlideDualLayout.db]; omega
  have hdb3 := dlay.dbHdr_ok.toRead.word (show 3 < 52 by decide)
  have hdb4_rd := dlay.dbHdr_ok.toRead.word (show 4 < 52 by decide)
  have hdb5 := dlay.dbHdr_ok.word (show 5 < 52 by decide)
  have hdb5_rd := dlay.dbHdr_ok.toRead.word (show 5 < 52 by decide)
  have hdb6_rd := dlay.dbHdr_ok.toRead.word (show 6 < 52 by decide)
  have hdb8_rd := dlay.dbHdr_ok.toRead.word (show 8 < 52 by decide)
  have hup_rd := dlay.uArr_ok.toRead.word (by unfold FP_DUAL_Q FP_MAX_Q at *; omega : p < 2 * FP_MAX_Q)
  have hdisj_db_w : ∀ off < 416, ¬ DualRedMod dlay a q (dlay.db + off) := fun off hoff hm => by
    have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
    have hstr_k : (a + q) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ haK
    unfold DualRedMod InRange at hm
    simp only [FPSlideDualLayout.uBase, FPSlideDualLayout.db, EnumLayout.eb, FPLayout.sbEnd,
      FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase,
      FPLayout.slot, FPLayout.tb] at he hs hm
    rcases hm with h|h|h|h <;> omega
  have hdisj_b_u : ∀ row < k, ∀ c < k, ∀ j < FP_L_B, ∀ t < q,
      dlay.bAddr row c + 8 * j ≠ dlay.uAddr t := fun row hrow c hc j hj t _ => by
    have h1 := dlay.enumEnd_eq; have h2 := dlay.sbEnd_eq
    have hcol : c * (8 * FP_L_B) + 8 * j < dlay.bStride := by
      have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
      have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
      have hs : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
      omega
    have hrow_end : row * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hrow
    simp only [FPLayout.bAddr, FPLayout.btmpBase, FPLayout.dBase, FPLayout.rBase,
      FPLayout.muRowBase, FPLayout.muBase, FPLayout.sbEnd, EnumLayout.eb,
      FPSlideDualLayout.db, FPSlideDualLayout.uAddr, FPSlideDualLayout.uBase] at h1 h2 ⊢
    omega
  intro rem
  induction rem with
  | zero =>
    intro i u B s hi hup_nz hu_le hred_lo hMp hMhi hMlo hdot hpc hregs hptrs ha_w hq_w hi_w hp_w hu_w hB
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, hr1⟩ := call_load_db dlay (idx := 2905)
      (by decide) hpc dec_2905 (pc_jal_bwd (off := 2093160) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2906) (addr := dlay.db + 40)
      (by decide) hpc1 dec_2906
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_ld_ex (idx := 2907) (addr := dlay.db + 32)
      (by decide) hpc2 dec_2907
      (by rw [hr2 .x5 (by decide), hx5_1, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
      hdb4_rd.1 hdb4_rd.2.1 hdb4_rd.2.2 (by decide)
    have hge : ¬ BitVec.slt (s3.getReg .x28) (s3.getReg .x11) := by
      rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, hi_w, hx11_3, rdW_of_mem_eq (hm2.trans hm1), hq_w,
          bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (idx := 2908) (target := lbl_ed_rnd_lp)
      (by decide) hpc3 dec_2908 (Or.inl ⟨hge, by
        apply BitVec.eq_of_toNat_eq
        have hse : (signExtend13 (8048 : BitVec 13)).toNat = 2 ^ 64 - 144 := by decide
        rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by simp [lbl_ed_rnd_lp]), hse]
        simp [lbl_ed_rnd_lp]⟩)
    have hm4s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hbm : (u p).natAbs * blockMax k a q B ≤ 3 * U0 * M0 := by
      unfold blockMax
      obtain ⟨t, ht, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range q)
        ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun t => rowMax k B (a + t))
      rw [hmax]; exact hMlo t (by have := Finset.mem_range.mp ht; omega)
    have r_all : GuardedRunsLe regions s s4 20 20 :=
      (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega)
    exact ⟨s4, u, B, r_all.mono (by omega) (by omega), hpc4,
      FPRegs.of_sregs (fun reg hreg => by
        have hne_r : reg ≠ .x11 ∧ reg ≠ .x28 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr4 reg).trans ((hr3 reg hne_r.1).trans (hr2 reg hne_r.2))) hregs1,
      MemExcept.of_mem_eq hm4s _, sameRowBlockSpan_refl _, rfl,
      fun t ht hne => hred_lo t (by omega) hne, hbm, hdot,
      fun t ht => (rdW_of_mem_eq hm4s _).trans (hu_w t ht),
      fun row hrow c hc => (getS_of_mem_eq hm4s _ _).trans (hB row hrow c hc),
      rdW_of_mem_eq hm4s _, (rdW_of_mem_eq hm4s _).trans ha_w, (rdW_of_mem_eq hm4s _).trans hq_w⟩
  | succ rem' ih =>
    intro i u B s hi hup_nz hu_le hred_lo hMp hMhi hMlo hdot hpc hregs hptrs ha_w hq_w hi_w hp_w hu_w hB
    have hiK : i < q := by omega
    have hui_ok := dlay.uArr_ok.word (by unfold FP_DUAL_Q FP_MAX_Q at *; omega : i < 2 * FP_MAX_Q)
    have hui_rd := dlay.uArr_ok.toRead.word (by unfold FP_DUAL_Q FP_MAX_Q at *; omega : i < 2 * FP_MAX_Q)
    -- 2427..2440: calc_db, i < K, load p
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, hr1⟩ := call_load_db dlay (idx := 2905)
      (by decide) hpc dec_2905 (pc_jal_bwd (off := 2093160) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2906) (addr := dlay.db + 40)
      (by decide) hpc1 dec_2906
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_ld_ex (idx := 2907) (addr := dlay.db + 32)
      (by decide) hpc2 dec_2907
      (by rw [hr2 .x5 (by decide), hx5_1, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
      hdb4_rd.1 hdb4_rd.2.1 hdb4_rd.2.2 (by decide)
    have hlt_i : BitVec.slt (s3.getReg .x28) (s3.getReg .x11) = true := by
      rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, hi_w, hx11_3, rdW_of_mem_eq (hm2.trans hm1), hq_w,
          bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (idx := 2908) (target := 2909)
      (by decide) hpc3 dec_2908 (Or.inr ⟨hlt_i, rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx14_5, hr5⟩ := step_ld_ex (idx := 2909) (addr := dlay.db + 48)
      (by decide) hpc4 dec_2909
      (by rw [hr4 .x5, hr3 .x5 (by decide), hr2 .x5 (by decide), hx5_1,
              show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      hdb6_rd.1 hdb6_rd.2.1 hdb6_rd.2.2 (by decide)
    have hm5s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x11 ∧ reg ≠ .x14 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 reg hne_r.2.1).trans ((hr4 reg).trans ((hr3 reg hne_r.1).trans (hr2 reg hne_r.2.2)))) hregs1
    have hx5_5 : s5.getReg .x5 = BitVec.ofNat 64 dlay.db :=
      (hr5 .x5 (by decide)).trans ((hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1)))
    have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 i := by
      rw [hr5 .x28 (by decide), hr4 .x28, hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, hi_w]
    have hx14_5_eq : s5.getReg .x14 = BitVec.ofNat 64 p := by
      rw [hx14_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hp_w]
    -- One step from `s5` to `lbl_ed_red_next` (2470), updating `(u, B)` -> `(u1, B1)`!
    have hstep_i : ∃ (sn : State) (u1 : Nat → Int) (B1 : Nat → Nat → Int),
        GuardedRunsLe regions s5 sn (34 + cyDbRowAddmul k) (34 + cyDbRowAddmul k) ∧
        sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_red_next) ∧
        FPRegs dlay.toFPLayout sn ∧
        MemExcept s5 sn (DualRedMod dlay a q) ∧
        SameRowBlockSpan a q (toFinRow k B) (toFinRow k B1) ∧
        u1 p = u p ∧
        (∀ t < q, (u1 t).natAbs ≤ U0) ∧
        (∀ t < i + 1, t ≠ p → 2 * (u1 t).natAbs ≤ (u p).natAbs) ∧
        rowMax k B1 (a + p) ≤ M0 ∧
        (∀ t, i + 1 ≤ t → t < q → rowMax k B1 (a + t) ≤ M0) ∧
        (∀ t < i + 1, (u p).natAbs * rowMax k B1 (a + t) ≤ 3 * U0 * M0) ∧
        (∀ t < q, dualDot y B1 (a + t) = (u1 t : ℝ)) ∧
        (∀ t < q, rdW sn (dlay.uAddr t) = BitVec.ofInt 64 (u1 t)) ∧
        (∀ row < k, ∀ c < k, getS sn (dlay.bAddr row c) FP_L_B = B1 row c) := by
      have hskip : (i = p ∨ u i = 0) →
          ∃ sn : State, GuardedRunsLe regions s5 sn 6 6 ∧
            sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_red_next) ∧
            sn.mem = s5.mem ∧ FPRegs dlay.toFPLayout sn := by
        intro hcond
        by_cases hip : i = p
        · have heq : s5.getReg .x28 = s5.getReg .x14 := by rw [hx28_5, hx14_5_eq, hip]
          obtain ⟨sa, ra, hpca, hma, hra⟩ := step_beq_ex (idx := 2910) (target := lbl_ed_red_next)
            (by decide) hpc5 dec_2910 (Or.inl ⟨heq, pc_branch_fwd (off := 116) (by decide) (by simp [lbl_ed_red_next])⟩)
          exact ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca, hma,
            FPRegs.of_sregs (fun r _ => hra r) hregs5⟩
        · have hui0 : u i = 0 := hcond.resolve_left hip
          have hne_ip : s5.getReg .x28 ≠ s5.getReg .x14 := by
            rw [hx28_5, hx14_5_eq]; intro hc
            have htn := congrArg BitVec.toNat hc
            rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at htn; exact hip htn
          obtain ⟨sa, ra, hpca, hma, hra⟩ := step_beq_ex (idx := 2910) (target := 2911)
            (by decide) hpc5 dec_2910 (Or.inr ⟨hne_ip, rfl⟩)
          obtain ⟨sb, rb, hpcb, hmb, hx7b, hrb⟩ := step_ld_ex (idx := 2911) (addr := dlay.db + 64)
            (by decide) hpca dec_2911
            (by rw [hra .x5, hx5_5, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
            hdb8_rd.1 hdb8_rd.2.1 hdb8_rd.2.2 (by decide)
          obtain ⟨sc, rc, hpcc, hmc, hx29c, hrc⟩ := step_slli3_nat_ex (idx := 2912) (by decide) hpcb dec_2912
            ((hrb .x28 (by decide)).trans ((hra .x28).trans hx28_5)) (by omega) (by decide)
          obtain ⟨sd, rd, hpcd, hmd, hx30d, hrd⟩ := step_add_nat_ex (idx := 2913) (by decide) hpcc dec_2913
            (by rw [hrc .x7 (by decide), hx7b, rdW_of_mem_eq (hma.trans hm5s), hptrs.hpu]) hx29c (by decide)
          obtain ⟨se, re, hpce, hme, hx31e, hre⟩ := step_ld_ex (idx := 2914) (addr := dlay.uAddr i)
            (by decide) hpcd dec_2914 (by rw [hx30d, sext12_zero, BitVec.add_zero]; rfl)
            hui_rd.1 hui_rd.2.1 hui_rd.2.2 (by decide)
          have hme5 : se.mem = s5.mem := hme.trans (hmd.trans (hmc.trans (hmb.trans hma)))
          have hx31z : se.getReg .x31 = se.getReg .x0 := by
            rw [hx31e, rdW_of_mem_eq (hmd.trans (hmc.trans (hmb.trans (hma.trans hm5s)))), hu_w i hiK, hui0, getReg_x0]; rfl
          obtain ⟨sf0, rf0, hpcf0, hmf0, hrf0⟩ := step_beq_ex (idx := 2915) (target := lbl_ed_red_next)
            (by decide) hpce dec_2915 (Or.inl ⟨hx31z, pc_branch_fwd (off := 96) (by decide) (by simp [lbl_ed_red_next])⟩)
          have r_sk : GuardedRunsLe regions s5 sf0 6 6 :=
            ((((((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).thenDo
              (GuardedRunsLe.of_exact rc)).thenDo (GuardedRunsLe.of_exact rd)).thenDo
              (GuardedRunsLe.of_exact re)).thenDo (GuardedRunsLe.of_exact rf0)).mono (by omega) (by omega)
          exact ⟨sf0, r_sk, hpcf0, hmf0.trans hme5,
            FPRegs.of_sregs (fun reg hreg => by
              have hne_r : reg ≠ .x7 ∧ reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
                rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              exact (hrf0 reg).trans ((hre reg hne_r.2.2.2).trans ((hrd reg hne_r.2.2.1).trans
                ((hrc reg hne_r.2.1).trans ((hrb reg hne_r.1).trans (hra reg)))))) hregs5⟩
      by_cases hcond : i = p ∨ u i = 0
      · obtain ⟨sn, rn, hpcn, hmn, hregsn⟩ := hskip hcond
        have hM_i : (u p).natAbs * rowMax k B (a + i) ≤ 3 * U0 * M0 := by
          have h1 : (u p).natAbs ≤ U0 := hu_le p hpK
          have h2 : rowMax k B (a + i) ≤ M0 := hMhi i le_rfl hiK
          have h3 : (u p).natAbs * rowMax k B (a + i) ≤ U0 * M0 := Nat.mul_le_mul h1 h2
          have hring : 3 * U0 * M0 = 3 * (U0 * M0) := by ring
          omega
        refine ⟨sn, u, B, rn.mono (by omega) (by omega), hpcn, hregsn, MemExcept.of_mem_eq hmn _,
          sameRowBlockSpan_refl _, rfl, hu_le, fun t ht hne => ?_, hMp,
          fun t h1 h2 => hMhi t (by omega) h2, fun t ht => ?_, hdot,
          fun t ht => (rdW_of_mem_eq (hmn.trans hm5s) _).trans (hu_w t ht),
          fun row hrow c hc => (getS_of_mem_eq (hmn.trans hm5s) _ _).trans (hB row hrow c hc)⟩
        · by_cases hti : t = i
          · subst hti; have hui0 : u t = 0 := hcond.resolve_left hne; simp [hui0]
          · exact hred_lo t (by omega) hne
        · by_cases hti : t = i
          · subst hti; exact hM_i
          · exact hMlo t (by omega)
      · -- Active reduction step: i != p and u i != 0!
        push_neg at hcond; obtain ⟨hip, hui_nz⟩ := hcond
        have hne_ip : s5.getReg .x28 ≠ s5.getReg .x14 := by
          rw [hx28_5, hx14_5_eq]; intro hc
          have htn := congrArg BitVec.toNat hc
          rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at htn; exact hip htn
        obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_beq_ex (idx := 2910) (target := 2911)
          (by decide) hpc5 dec_2910 (Or.inr ⟨hne_ip, rfl⟩)
        obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_ld_ex (idx := 2911) (addr := dlay.db + 64)
          (by decide) hpc6 dec_2911
          (by rw [hr6 .x5, hx5_5, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
          hdb8_rd.1 hdb8_rd.2.1 hdb8_rd.2.2 (by decide)
        obtain ⟨s8, r8, hpc8, hm8, hx29_8, hr8⟩ := step_slli3_nat_ex (idx := 2912) (by decide) hpc7 dec_2912
          ((hr7 .x28 (by decide)).trans ((hr6 .x28).trans hx28_5)) (by omega) (by decide)
        obtain ⟨s9, r9, hpc9, hm9, hx30_9, hr9⟩ := step_add_nat_ex (idx := 2913) (by decide) hpc8 dec_2913
          (by rw [hr8 .x7 (by decide), hx7_7, rdW_of_mem_eq (hm6.trans hm5s), hptrs.hpu]) hx29_8 (by decide)
        obtain ⟨s10, r10, hpc10, hm10, hx31_10, hr10⟩ := step_ld_ex (idx := 2914) (addr := dlay.uAddr i)
          (by decide) hpc9 dec_2914 (by rw [hx30_9, sext12_zero, BitVec.add_zero]; rfl)
          hui_rd.1 hui_rd.2.1 hui_rd.2.2 (by decide)
        have hm10_5 : s10.mem = s5.mem := hm10.trans (hm9.trans (hm8.trans (hm7.trans hm6)))
        have hx31_10_eq : s10.getReg .x31 = BitVec.ofInt 64 (u i) := by
          rw [hx31_10, rdW_of_mem_eq (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5s)))), hu_w i hiK]
        have hui_b : (u i).natAbs ≤ U0 := hu_le i hiK
        have hup_b : (u p).natAbs ≤ U0 := hu_le p hpK
        have hx31_nz : s10.getReg .x31 ≠ s10.getReg .x0 := by
          rw [hx31_10_eq, getReg_x0]; intro hc
          have ht := congrArg BitVec.toInt hc
          rw [bv64_toInt_ofInt (by omega) (by omega), BitVec.toInt_zero] at ht; exact hui_nz ht
        obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_beq_ex (idx := 2915) (target := 2916)
          (by decide) hpc10 dec_2915 (Or.inr ⟨hx31_nz, rfl⟩)
        obtain ⟨s12, r12, hpc12, hm12, hx29_12, hr12⟩ := step_slli3_nat_ex (idx := 2916) (by decide) hpc11 dec_2916
          ((hr11 .x14).trans ((hr10 .x14 (by decide)).trans ((hr9 .x14 (by decide)).trans
            ((hr8 .x14 (by decide)).trans ((hr7 .x14 (by decide)).trans ((hr6 .x14).trans hx14_5_eq))))))
          (by omega) (by decide)
        obtain ⟨s13, r13, hpc13, hm13, hx15_13, hr13⟩ := step_add_nat_ex (idx := 2917) (by decide) hpc12 dec_2917
          ((hr12 .x7 (by decide)).trans ((hr11 .x7).trans ((hr10 .x7 (by decide)).trans ((hr9 .x7 (by decide)).trans
            ((hr8 .x7 (by decide)).trans (by rw [hx7_7, rdW_of_mem_eq (hm6.trans hm5s), hptrs.hpu]))))))
          hx29_12 (by decide)
        obtain ⟨s14, r14, hpc14, hm14, hx29_14, hr14⟩ := step_ld_ex (idx := 2918) (addr := dlay.uAddr p)
          (by decide) hpc13 dec_2918 (by rw [hx15_13, sext12_zero, BitVec.add_zero]; rfl)
          hup_rd.1 hup_rd.2.1 hup_rd.2.2 (by decide)
        have hm14_5 : s14.mem = s5.mem := hm14.trans (hm13.trans (hm12.trans (hm11.trans hm10_5)))
        have hx29_14_eq : s14.getReg .x29 = BitVec.ofInt 64 (u p) := by
          rw [hx29_14, rdW_of_mem_eq (hm13.trans (hm12.trans (hm11.trans (hm10_5.trans hm5s)))), hu_w p hpK]
        -- 2450..2455: x13 := |up|, x16 := |ui|
        obtain ⟨s15, r15, hpc15, hm15, hx13_15, hr15⟩ := step_mv_bv_ex (idx := 2919) (by decide) hpc14 dec_2919
          hx29_14_eq (by decide)
        have habs_p : ∃ s16 : State, GuardedRunsLe regions s15 s16 2 2 ∧
            s16.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_abs1) ∧ s16.mem = s15.mem ∧
            s16.getReg .x13 = BitVec.ofNat 64 (u p).natAbs ∧
            (∀ reg, reg ≠ .x13 → s16.getReg reg = s15.getReg reg) := by
          have hslt_p : BitVec.slt (s15.getReg .x13) (s15.getReg .x0) = true ↔ u p < 0 := by
            rw [hx13_15, getReg_x0, BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, bv64_toInt_ofInt (by omega) (by omega)]
          by_cases hneg : u p < 0
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2920) (target := 2921)
              (by decide) hpc15 dec_2920 (Or.inr ⟨hslt_p.mpr hneg, rfl⟩)
            obtain ⟨sb, rb, hpcb, hmb, hx13b, hrb⟩ := step_neg_int_ex (idx := 2921) (x := u p)
              (by decide) hpca dec_2921 ((hra .x13).trans hx13_15) (by decide)
            have hnat : BitVec.ofInt 64 (-u p) = BitVec.ofNat 64 (u p).natAbs := by
              rw [show (-u p) = ((u p).natAbs : Int) by omega, bv64_ofInt_natCast]
            exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
              hpcb, hmb.trans hma, hx13b.trans hnat, fun reg hne => (hrb reg hne).trans (hra reg)⟩
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2920) (target := lbl_ed_abs1)
              (by decide) hpc15 dec_2920 (Or.inl ⟨fun h => hneg (hslt_p.mp h), pc_branch_fwd (off := 8) (by decide) (by simp [lbl_ed_abs1])⟩)
            have hnat : BitVec.ofInt 64 (u p) = BitVec.ofNat 64 (u p).natAbs := by
              conv_lhs => rw [show u p = ((u p).natAbs : Int) by omega]
              rw [bv64_ofInt_natCast]
            exact ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca, hma,
              (hra .x13).trans (hx13_15.trans hnat), fun reg _ => hra reg⟩
        obtain ⟨s16, r16, hpc16, hm16, hx13_16, hr16⟩ := habs_p
        obtain ⟨s17, r17, hpc17, hm17, hx16_17, hr17⟩ := step_mv_bv_ex (idx := 2922) (by decide) hpc16 dec_2922
          ((hr16 .x31 (by decide)).trans ((hr15 .x31 (by decide)).trans ((hr14 .x31 (by decide)).trans
            ((hr13 .x31 (by decide)).trans ((hr12 .x31 (by decide)).trans ((hr11 .x31).trans hx31_10_eq)))))) (by decide)
        have habs_i : ∃ s18 : State, GuardedRunsLe regions s17 s18 2 2 ∧
            s18.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_abs2) ∧ s18.mem = s17.mem ∧
            s18.getReg .x16 = BitVec.ofNat 64 (u i).natAbs ∧
            (∀ reg, reg ≠ .x16 → s18.getReg reg = s17.getReg reg) := by
          have hslt_i' : BitVec.slt (s17.getReg .x16) (s17.getReg .x0) = true ↔ u i < 0 := by
            rw [hx16_17, getReg_x0, BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, bv64_toInt_ofInt (by omega) (by omega)]
          by_cases hneg : u i < 0
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2923) (target := 2924)
              (by decide) hpc17 dec_2923 (Or.inr ⟨hslt_i'.mpr hneg, rfl⟩)
            obtain ⟨sb, rb, hpcb, hmb, hx16b, hrb⟩ := step_neg_int_ex (idx := 2924) (x := u i)
              (by decide) hpca dec_2924 ((hra .x16).trans hx16_17) (by decide)
            have hnat : BitVec.ofInt 64 (-u i) = BitVec.ofNat 64 (u i).natAbs := by
              rw [show (-u i) = ((u i).natAbs : Int) by omega, bv64_ofInt_natCast]
            exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
              hpcb, hmb.trans hma, hx16b.trans hnat, fun reg hne => (hrb reg hne).trans (hra reg)⟩
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2923) (target := lbl_ed_abs2)
              (by decide) hpc17 dec_2923 (Or.inl ⟨fun h => hneg (hslt_i'.mp h), pc_branch_fwd (off := 8) (by decide) (by simp [lbl_ed_abs2])⟩)
            have hnat : BitVec.ofInt 64 (u i) = BitVec.ofNat 64 (u i).natAbs := by
              conv_lhs => rw [show u i = ((u i).natAbs : Int) by omega]
              rw [bv64_ofInt_natCast]
            exact ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca, hma,
              (hra .x16).trans (hx16_17.trans hnat), fun reg _ => hra reg⟩
        obtain ⟨s18, r18, hpc18, hm18, hx16_18, hr18⟩ := habs_i
        -- 2456..2461: balanced quotient qv = balancedQ (u i) (u p) in x12
        set qv : Int := balancedQ (u i) (u p)
        set urem : Int := u i - qv * u p
        have hbspec := balancedQ_spec (ui := u i) (up := u p) hup_nz
        obtain ⟨s19, r19, hpc19, hm19, hx15_19, hr19⟩ := step_srli1_nat_ex (idx := 2925) (by decide) hpc18 dec_2925
          ((hr18 .x13 (by decide)).trans ((hr17 .x13 (by decide)).trans hx13_16)) (by omega) (by decide)
        obtain ⟨s20, r20, hpc20, hm20, hx16_20, hr20⟩ := step_add_nat_ex (idx := 2926) (by decide) hpc19 dec_2926
          ((hr19 .x16 (by decide)).trans hx16_18) hx15_19 (by decide)
        obtain ⟨s21, r21, hpc21, hm21, hx12_21, hr21⟩ := step_divu_nat_ex (idx := 2927) (by decide) hpc20 dec_2927
          hx16_20 ((hr20 .x13 (by decide)).trans ((hr19 .x13 (by decide)).trans ((hr18 .x13 (by decide)).trans
            ((hr17 .x13 (by decide)).trans hx13_16))))
          (by omega) (Int.natAbs_pos.mpr hup_nz) (by omega) (by decide)
        have hkeep21_5 : ∀ reg, reg ≠ .x7 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x15 → reg ≠ .x16 →
            reg ≠ .x29 → reg ≠ .x30 → reg ≠ .x31 → s21.getReg reg = s5.getReg reg := fun reg h7 h12 h13 h15 h16 h29 h30 h31 =>
          (hr21 reg h12).trans ((hr20 reg h16).trans ((hr19 reg h15).trans ((hr18 reg h16).trans
            ((hr17 reg h16).trans ((hr16 reg h13).trans ((hr15 reg h13).trans ((hr14 reg h29).trans
              ((hr13 reg h15).trans ((hr12 reg h29).trans ((hr11 reg).trans ((hr10 reg h31).trans
                ((hr9 reg h30).trans ((hr8 reg h29).trans ((hr7 reg h7).trans (hr6 reg)))))))))))))))
        have hx29_21 : s21.getReg .x29 = BitVec.ofInt 64 (u p) :=
          (hr21 .x29 (by decide)).trans ((hr20 .x29 (by decide)).trans ((hr19 .x29 (by decide)).trans
            ((hr18 .x29 (by decide)).trans ((hr17 .x29 (by decide)).trans ((hr16 .x29 (by decide)).trans
              ((hr15 .x29 (by decide)).trans hx29_14_eq))))))
        have hx30_21 : s21.getReg .x30 = BitVec.ofNat 64 (dlay.uAddr i) :=
          (hr21 .x30 (by decide)).trans ((hr20 .x30 (by decide)).trans ((hr19 .x30 (by decide)).trans
            ((hr18 .x30 (by decide)).trans ((hr17 .x30 (by decide)).trans ((hr16 .x30 (by decide)).trans
              ((hr15 .x30 (by decide)).trans ((hr14 .x30 (by decide)).trans ((hr13 .x30 (by decide)).trans
                ((hr12 .x30 (by decide)).trans ((hr11 .x30).trans ((hr10 .x30 (by decide)).trans hx30_9)))))))))))
        have hx31_21 : s21.getReg .x31 = BitVec.ofInt 64 (u i) :=
          (hr21 .x31 (by decide)).trans ((hr20 .x31 (by decide)).trans ((hr19 .x31 (by decide)).trans
            ((hr18 .x31 (by decide)).trans ((hr17 .x31 (by decide)).trans ((hr16 .x31 (by decide)).trans
              ((hr15 .x31 (by decide)).trans ((hr14 .x31 (by decide)).trans ((hr13 .x31 (by decide)).trans
                ((hr12 .x31 (by decide)).trans ((hr11 .x31).trans hx31_10_eq))))))))))
        obtain ⟨s22, r22, hpc22, hm22, hx15_22, hr22⟩ := step_xor_ex (idx := 2928) (by decide) hpc21 dec_2928
          hx31_21 hx29_21 (by decide)
        -- 2460..2461 -> 2462: x12 := BitVec.ofInt 64 qv
        have hq_sign : ∃ s23 : State, GuardedRunsLe regions s22 s23 2 2 ∧
            s23.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_q_pos) ∧ s23.mem = s22.mem ∧
            s23.getReg .x12 = BitVec.ofInt 64 qv ∧
            (∀ reg, reg ≠ .x12 → s23.getReg reg = s22.getReg reg) := by
          have hslt_xor : BitVec.slt (s22.getReg .x15) (s22.getReg .x0) = true ↔
              (u i < 0 ∧ 0 ≤ u p) ∨ (0 ≤ u i ∧ u p < 0) := by
            rw [hx15_22, getReg_x0]; exact bv64_xor_slt_zero_iff (by omega) (by omega) (by omega) (by omega)
          have hx12_22 : s22.getReg .x12 = BitVec.ofInt 64 (((u i).natAbs + (u p).natAbs / 2) / (u p).natAbs : Nat) := by
            rw [hr22 .x12 (by decide), hx12_21, bv64_ofInt_natCast]
          by_cases hneg_s : (u i < 0 ∧ 0 ≤ u p) ∨ (0 ≤ u i ∧ u p < 0)
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2929) (target := 2930)
              (by decide) hpc22 dec_2929 (Or.inr ⟨hslt_xor.mpr hneg_s, rfl⟩)
            obtain ⟨sb, rb, hpcb, hmb, hx12b, hrb⟩ := step_neg_int_ex (idx := 2930)
              (x := (((u i).natAbs + (u p).natAbs / 2) / (u p).natAbs : Nat))
              (by omega) hpca dec_2930 ((hra .x12).trans hx12_22) (by decide)
            have hqv_eq : qv = -((((u i).natAbs + (u p).natAbs / 2) / (u p).natAbs : Nat) : Int) := by
              simp only [qv, balancedQ, if_pos hneg_s]
            exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
              hpcb, hmb.trans hma, hx12b.trans (by rw [hqv_eq]), fun reg hne => (hrb reg hne).trans (hra reg)⟩
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2929) (target := lbl_ed_q_pos)
              (by decide) hpc22 dec_2929 (Or.inl ⟨fun h => hneg_s (hslt_xor.mp h), pc_branch_fwd (off := 8) (by decide) (by simp [lbl_ed_q_pos])⟩)
            have hqv_eq : qv = ((((u i).natAbs + (u p).natAbs / 2) / (u p).natAbs : Nat) : Int) := by
              simp only [qv, balancedQ, if_neg hneg_s]
            exact ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca, hma,
              (hra .x12).trans (hx12_22.trans (by rw [hqv_eq])), fun reg _ => hra reg⟩
        obtain ⟨s23, r23, hpc23, hm23, hx12_23, hr23⟩ := hq_sign
        -- 2462..2469: u[i] := urem, call db_row_addmul(a+i, a+p, -qv)
        obtain ⟨s24, r24, hpc24, hm24, hx15_24, hr24⟩ := step_mul_int_ex (idx := 2931) (by decide) hpc23 dec_2931
          hx12_23 ((hr23 .x29 (by decide)).trans ((hr22 .x29 (by decide)).trans hx29_21)) (by decide)
        obtain ⟨s25, r25, hpc25, hm25, hx31_25, hr25⟩ := step_sub_int_ex (idx := 2932) (by decide) hpc24 dec_2932
          ((hr24 .x31 (by decide)).trans ((hr23 .x31 (by decide)).trans ((hr22 .x31 (by decide)).trans hx31_21)))
          hx15_24 (by decide)
        obtain ⟨s26, r26, hpc26, hsd26_eq, hsd26_ne, hr26⟩ := step_sd_ex (idx := 2933) (addr := dlay.uAddr i)
          (by decide) hpc25 dec_2933
          (by rw [hr25 .x30 (by decide), hr24 .x30 (by decide), hr23 .x30 (by decide), hr22 .x30 (by decide),
                  hx30_21, sext12_zero, BitVec.add_zero]) hui_ok.1 hui_ok.2.1 hui_ok.2.2
        obtain ⟨s27, r27, hpc27, hm27, hx12_27, hr27⟩ := step_neg_int_ex (idx := 2934) (x := qv)
          (by decide) hpc26 dec_2934
          ((hr26 .x12).trans ((hr25 .x12 (by decide)).trans ((hr24 .x12 (by decide)).trans hx12_23))) (by decide)
        have hm25_5 : s25.mem = s5.mem :=
          hm25.trans (hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans
            (hm18.trans (hm17.trans (hm16.trans (hm15.trans hm14_5))))))))))
        obtain ⟨s28, r28, hpc28, hm28, hx6_28, hr28⟩ := step_ld_ex (idx := 2935) (addr := dlay.db + 24)
          (by decide) hpc27 dec_2935
          (by rw [hr27 .x5 (by decide), hr26 .x5, hr25 .x5 (by decide), hr24 .x5 (by decide),
                  hr23 .x5 (by decide), hr22 .x5 (by decide),
                  hkeep21_5 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  hx5_5, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
          hdb3.1 hdb3.2.1 hdb3.2.2 (by decide)
        obtain ⟨s29, r29, hpc29, hm29, hx10_29, hr29⟩ := step_add_nat_ex (idx := 2936) (by decide) hpc28 dec_2936
          (by rw [hx6_28, rdW_of_mem_eq hm27, hsd26_ne _ (by omega) (by simp only [FPSlideDualLayout.uAddr, FPSlideDualLayout.uBase]; omega),
                  rdW_of_mem_eq (hm25_5.trans hm5s), ha_w])
          ((hr28 .x28 (by decide)).trans ((hr27 .x28 (by decide)).trans ((hr26 .x28).trans ((hr25 .x28 (by decide)).trans
            ((hr24 .x28 (by decide)).trans ((hr23 .x28 (by decide)).trans ((hr22 .x28 (by decide)).trans
              ((hkeep21_5 .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28_5))))))))
          (by decide)
        obtain ⟨s30, r30, hpc30, hm30, hx11_30, hr30⟩ := step_add_nat_ex (idx := 2937) (by decide) hpc29 dec_2937
          (by rw [hr29 .x6 (by decide), hx6_28, rdW_of_mem_eq hm27,
                  hsd26_ne _ (by omega) (by simp only [FPSlideDualLayout.uAddr, FPSlideDualLayout.uBase]; omega),
                  rdW_of_mem_eq (hm25_5.trans hm5s), ha_w])
          ((hr29 .x14 (by decide)).trans ((hr28 .x14 (by decide)).trans ((hr27 .x14 (by decide)).trans ((hr26 .x14).trans
            ((hr25 .x14 (by decide)).trans ((hr24 .x14 (by decide)).trans ((hr23 .x14 (by decide)).trans ((hr22 .x14 (by decide)).trans
              ((hkeep21_5 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx14_5_eq)))))))))
          (by decide)
        obtain ⟨s31, r31, hpc31, hm31, hx1_31, hr31⟩ := step_jal_ex (idx := 2938) (target := lbl_db_row_addmul)
          (by decide) hpc30 dec_2938 (pc_jal_bwd (off := 2092744) (by decide) (by decide) (by omega) (by simp [lbl_db_row_addmul])) (by decide)
        have hregs31 : FPRegs dlay.toFPLayout s31 := FPRegs.of_sregs (fun reg hreg => by
          have hne_r : reg ≠ .x1 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧
              reg ≠ .x13 ∧ reg ≠ .x15 ∧ reg ≠ .x16 ∧ reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
            rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr31 reg hne_r.1).trans ((hr30 reg hne_r.2.2.2.2.1).trans ((hr29 reg hne_r.2.2.2.1).trans
            ((hr28 reg hne_r.2.1).trans ((hr27 reg hne_r.2.2.2.2.2.1).trans ((hr26 reg).trans
              ((hr25 reg hne_r.2.2.2.2.2.2.2.2.2.2.2).trans ((hr24 reg hne_r.2.2.2.2.2.2.2.1).trans
                ((hr23 reg hne_r.2.2.2.2.2.1).trans ((hr22 reg hne_r.2.2.2.2.2.2.2.1).trans
                  (hkeep21_5 reg hne_r.2.2.1 hne_r.2.2.2.2.2.1 hne_r.2.2.2.2.2.2.1 hne_r.2.2.2.2.2.2.2.1
                    hne_r.2.2.2.2.2.2.2.2.1 hne_r.2.2.2.2.2.2.2.2.2.1 hne_r.2.2.2.2.2.2.2.2.2.2.1
                    hne_r.2.2.2.2.2.2.2.2.2.2.2))))))))))) hregs5
        -- Key 3-line bound: `|up| * rowMax(B1, a+i) ≤ 3 * U0 * M0`!
        let u1 : Nat → Int := fun t => if t = i then urem else u t
        let B1 : Nat → Nat → Int := addmulRow B (a + i) (a + p) (-qv)
        have hup_pos : 1 ≤ (u p).natAbs := Int.natAbs_pos.mpr hup_nz
        have hq_nat_bound : qv.natAbs * (u p).natAbs ≤ 2 * U0 := by
          have h := hbspec.2.1; change qv.natAbs * (u p).natAbs ≤ (u i).natAbs + (u p).natAbs / 2 at h; omega
        have hqa_le_2U : qv.natAbs ≤ 2 * U0 := by
          have : qv.natAbs * 1 ≤ qv.natAbs * (u p).natAbs := Nat.mul_le_mul_left _ hup_pos
          omega
        have hrm_B1_i : (u p).natAbs * rowMax k B1 (a + i) ≤ 3 * U0 * M0 := by
          have h1 := rowMax_addmul_dst_le (k := k) (dst := a + i) (src := a + p) (qv := -qv) (B := B)
          rw [Int.natAbs_neg] at h1
          have hMi : rowMax k B (a + i) ≤ M0 := hMhi i le_rfl hiK
          have h2 : (u p).natAbs * rowMax k B1 (a + i) ≤
              (u p).natAbs * rowMax k B (a + i) + ((u p).natAbs * qv.natAbs) * rowMax k B (a + p) := by
            have := Nat.mul_le_mul_left (u p).natAbs h1
            rw [mul_add, ← mul_assoc] at this; exact this
          have h3 : (u p).natAbs * rowMax k B (a + i) ≤ U0 * M0 := Nat.mul_le_mul hup_b hMi
          have h4 : ((u p).natAbs * qv.natAbs) * rowMax k B (a + p) ≤ (2 * U0) * M0 :=
            Nat.mul_le_mul (by rw [mul_comm]; exact hq_nat_bound) hMp
          have hring : U0 * M0 + (2 * U0) * M0 = 3 * U0 * M0 := by ring
          omega
        have hfit_mul : ∀ c < k, |B (a + p) c| * |-qv| < 2 ^ (64 * FP_L_B - 1) := fun c hc => by
          have h1 : (B (a + p) c).natAbs ≤ M0 := (natAbs_le_rowMax hc).trans hMp
          have h2 : (B (a + p) c).natAbs * (-qv).natAbs ≤ 3 * U0 * M0 := by
            rw [Int.natAbs_neg]
            have hmul_le : (B (a + p) c).natAbs * qv.natAbs ≤ M0 * (2 * U0) := Nat.mul_le_mul h1 hqa_le_2U
            have hring : M0 * (2 * U0) = 2 * (U0 * M0) ∧ 3 * U0 * M0 = 3 * (U0 * M0) := ⟨by ring, by ring⟩
            omega
          have h3 : |B (a + p) c| * |-qv| = (((B (a + p) c).natAbs * (-qv).natAbs : Nat) : Int) := by
            rw [Nat.cast_mul, Int.natCast_natAbs, Int.natCast_natAbs]
          rw [h3]; exact lt_of_le_of_lt (by exact_mod_cast h2) hfit_3UM
        have hfit_add : ∀ c < k, |B (a + i) c + (-qv) * B (a + p) c| < 2 ^ (64 * FP_L_B - 1) := fun c hc => by
          have h1 : (B1 (a + i) c).natAbs ≤ rowMax k B1 (a + i) := natAbs_le_rowMax hc
          have h2 : (B1 (a + i) c).natAbs ≤ (u p).natAbs * rowMax k B1 (a + i) :=
            h1.trans (Nat.le_mul_of_pos_left _ hup_pos)
          have h3 : B1 (a + i) c = B (a + i) c + (-qv) * B (a + p) c := by simp [B1, addmulRow]
          rw [h3] at h2
          rw [← Int.natCast_natAbs]; exact lt_of_le_of_lt (by exact_mod_cast (h2.trans hrm_B1_i)) hfit_3UM
        have hmem_5_31 : MemExcept s5 s31 (fun addr => addr = dlay.uAddr i) := fun addr ha hne => by
          rw [rdW_of_mem_eq (hm31.trans (hm30.trans (hm29.trans (hm28.trans hm27)))), hsd26_ne addr ha hne,
              rdW_of_mem_eq hm25_5]
        have hB31 : ∀ row < k, ∀ c < k, getS s31 (dlay.bAddr row c) FP_L_B = B row c := fun row hrow c hc => by
          refine (getS_congr fun j hj => hmem_5_31 _ (by
            have := ((dlay.bAddr_ok hrow hc).word hj).1; unfold MEMORY_BYTES at this; omega)
            (hdisj_b_u row hrow c hc j hj i hiK)).trans ?_
          rw [getS_of_mem_eq hm5s]; exact hB row hrow c hc
        have hqv_b : qv.natAbs < 2 ^ 62 := by omega
        obtain ⟨s32, r32, hpc32, hregs32, hmem32, hB32⟩ := run_db_row_addmul dlay.toFPLayout B
          (dst := a + i) (src := a + p) (ret := lbl_ed_red_next) (qv := -qv)
          (by omega) (by omega) (by omega) hLB_pos hLB_le_W hLB_lt
          (by omega) (by omega) hfit_mul hfit_add (by simp [lbl_ed_red_next]) hpc31 hregs31 hx1_31
          ((hr31 .x10 (by decide)).trans ((hr30 .x10 (by decide)).trans hx10_29))
          ((hr31 .x11 (by decide)).trans hx11_30)
          ((hr31 .x12 (by decide)).trans ((hr30 .x12 (by decide)).trans ((hr29 .x12 (by decide)).trans
            ((hr28 .x12 (by decide)).trans hx12_27)))) hB31
        have hmem_all : MemExcept s5 s32 (DualRedMod dlay a q) := by
          refine (hmem_5_31.mono fun addr ha => by
            subst ha; unfold DualRedMod InRange
            exact Or.inr (Or.inr (Or.inr ⟨by simp only [FPSlideDualLayout.uAddr]; omega,
              by simp only [FPSlideDualLayout.uAddr]; omega⟩))).trans (hmem32.mono fun addr ha => ?_)
          unfold AddmulMod InRange at ha; unfold DualRedMod InRange
          have hge1 : a * dlay.bStride ≤ (a + i) * dlay.bStride := Nat.mul_le_mul_right _ (by omega)
          have hle1 : (a + i) * dlay.bStride + dlay.bStride ≤ (a + q) * dlay.bStride := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          have hord14 : dlay.sb + 128 ≤ dlay.slot 14 ∧ dlay.slot 14 + 8 * FP_L_B ≤ dlay.slot 16 := by
            simp only [FPLayout.slot, FPLayout.tb, FP_L_W, FP_L_B]; omega
          rcases ha with h|h|h|h
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        have hu32_eq : ∀ t < q, rdW s32 (dlay.uAddr t) = BitVec.ofInt 64 (u1 t) := fun t ht => by
          have hdisj_add : ¬ AddmulMod dlay.toFPLayout (a + i) (dlay.uAddr t) := by
            have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
            have hle1 : (a + i) * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            unfold AddmulMod InRange
            simp only [FPSlideDualLayout.uAddr, FPSlideDualLayout.uBase, FPSlideDualLayout.db, EnumLayout.eb,
              FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
              FPLayout.dBase, FPLayout.btmpBase, FPLayout.slot, FPLayout.tb] at he hs ⊢
            rintro (h|h|h|h) <;> omega
          rw [hmem32 _ (by simp only [FPSlideDualLayout.uAddr]; omega) hdisj_add,
              rdW_of_mem_eq (hm31.trans (hm30.trans (hm29.trans (hm28.trans hm27))))]
          simp only [u1]
          by_cases hti : t = i
          · rw [hti, if_pos rfl, hsd26_eq, hx31_25]
          · rw [if_neg hti, hsd26_ne _ (by simp only [FPSlideDualLayout.uAddr]; omega) (by simp only [FPSlideDualLayout.uAddr]; omega),
                rdW_of_mem_eq (hm25_5.trans hm5s), hu_w t ht]
        have r_pre31 : GuardedRunsLe regions s5 s31 34 34 := by
          have r_a : GuardedRunsLe regions s5 s14 9 9 :=
            (((((((((GuardedRunsLe.of_exact r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo
              (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
              (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
              (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo
              (GuardedRunsLe.of_exact r14)).mono (by omega) (by omega)
          have r_b : GuardedRunsLe regions s14 s22 14 14 :=
            ((((((((GuardedRunsLe.of_exact r15).thenDo r16).thenDo (GuardedRunsLe.of_exact r17)).thenDo r18).thenDo
              (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo
              (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).mono (by omega) (by omega)
          have r_c : GuardedRunsLe regions s22 s31 11 11 :=
            ((((((((r23.thenDo (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)).thenDo
              (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo
              (GuardedRunsLe.of_exact r28)).thenDo (GuardedRunsLe.of_exact r29)).thenDo
              (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)).mono (by omega) (by omega)
          exact ((r_a.thenDo r_b).thenDo r_c).mono (by omega) (by omega)
        refine ⟨s32, u1, B1, (r_pre31.thenDo r32).mono (by omega) (by omega), hpc32, hregs32, hmem_all,
          sameRowBlockSpan_addmul (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          by simp [u1, hip.symm], ?_, ?_, ?_, ?_, ?_, ?_, hu32_eq, hB32⟩
        · intro t ht; simp only [u1]; split_ifs
          · have h := hbspec.2.2; change 2 * urem.natAbs ≤ (u p).natAbs at h; omega
          · exact hu_le t ht
        · intro t ht hne; simp only [u1]; split_ifs
          · exact hbspec.2.2
          · exact hred_lo t (by omega) hne
        · rw [rowMax_addmul_ne (by omega : a + p ≠ a + i)]; exact hMp
        · intro t h1 h2; rw [rowMax_addmul_ne (by omega : a + t ≠ a + i)]; exact hMhi t (by omega) h2
        · intro t ht
          by_cases hti : t = i
          · subst hti; exact hrm_B1_i
          · rw [rowMax_addmul_ne (by omega : a + t ≠ a + i)]; exact hMlo t (by omega)
        · intro t ht; simp only [u1, B1]
          by_cases hti : t = i
          · subst hti; rw [if_pos rfl, dualDot_addmul_eq, hdot t hiK, hdot p hpK]
            simp only [urem, Int.cast_neg, Int.cast_sub, Int.cast_mul]; ring
          · rw [if_neg hti, dualDot_addmul_ne (by omega : a + t ≠ a + i), hdot t ht]
    obtain ⟨sn, u1, B1, rn, hpcn, hregsn, hmemn, hblk1, hup1, hu1_le, hred1, hMp1, hMhi1, hMlo1, hdot1, hu1w, hB1⟩ := hstep_i
    -- 2470..2483: calc_db, i := i + 1, J ed_red_lp
    obtain ⟨s6, r6, hpc6, hm6, hregs6, hx5_6, hr6⟩ := call_load_db dlay (idx := 2939)
      (by decide) hpcn dec_2939 (pc_jal_bwd (off := 2093024) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregsn
    obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := step_ld_ex (idx := 2940) (addr := dlay.db + 40)
      (by decide) hpc6 dec_2940
      (by rw [hx5_6, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := step_addi_nat_ex (idx := 2941) (off := 1)
      (by decide) hpc7 dec_2941
      (by rw [hx28_7, rdW_of_mem_eq hm6, hmemn _ (by omega) (hdisj_db_w 40 (by omega)),
              rdW_of_mem_eq hm5s, hi_w]) (by decide) rfl (by decide)
    obtain ⟨s9, r9, hpc9, hsd9_eq, hsd9_ne, hr9⟩ := step_sd_ex (idx := 2942) (addr := dlay.db + 40)
      (by decide) hpc8 dec_2942
      (by rw [hr8 .x5 (by decide), hr7 .x5 (by decide), hx5_6,
              show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5.1 hdb5.2.1 hdb5.2.2
    obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_j_ex (idx := 2943) (target := lbl_ed_red_lp)
      (by decide) hpc9 dec_2943 (pc_jal_bwd (off := 2097000) (by decide) (by decide) (by omega) (by simp [lbl_ed_red_lp]))
    have hregs10 : FPRegs dlay.toFPLayout s10 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr10 reg).trans ((hr9 reg).trans ((hr8 reg hne_r).trans (hr7 reg hne_r)))) hregs6
    have hmem_n_10 : MemExcept sn s10 (fun addr => addr = dlay.db + 40) := fun addr ha hne => by
      rw [rdW_of_mem_eq hm10, hsd9_ne addr ha hne, rdW_of_mem_eq (hm8.trans (hm7.trans hm6))]
    have hmem_s_10 : MemExcept s s10 (PrimalEuclidMod dlay a q) :=
      (((MemExcept.of_mem_eq hm5s _).trans hmemn).mono fun _ h =>
        Or.inl (by rcases h with h|h|h|h
                   · exact Or.inl h
                   · exact Or.inr (Or.inl h)
                   · exact Or.inr (Or.inr (Or.inl h))
                   · exact Or.inr (Or.inr (Or.inr (Or.inr h))))).trans
        (hmem_n_10.mono fun addr ha => by subst ha; exact Or.inr (Or.inr ⟨by omega, by omega⟩))
    have hptrs10 : SDPtrs dlay s10 := {
      hpu := (hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 64 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans hptrs.hpu)),
      hpdsb := (hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 72 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans hptrs.hpdsb)),
      hpdd := (hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 80 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans hptrs.hpdd)),
      hpdmu := (hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 88 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans hptrs.hpdmu)),
      hpdeb := (hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 96 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans hptrs.hpdeb)),
      hpeb0 := (hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 104 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans hptrs.hpeb0)),
      hs0 := (hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 112 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans hptrs.hs0)),
      hs3 := (hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 120 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans hptrs.hs3)),
      hs4 := (hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 128 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans hptrs.hs4)),
      hs5 := (hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 136 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans hptrs.hs5)),
      hs6 := (hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 144 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans hptrs.hs6)),
      hs7 := (hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 152 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans hptrs.hs7)),
      hs8 := (hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 160 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans hptrs.hs8)),
      hs9 := (hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 168 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans hptrs.hs9)),
      hs10 := (hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 176 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans hptrs.hs10)),
      hs11 := (hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 184 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans hptrs.hs11))
    }
    have hu10_w : ∀ t < q, rdW s10 (dlay.uAddr t) = BitVec.ofInt 64 (u1 t) := fun t ht =>
      (hmem_n_10 _ (by simp only [FPSlideDualLayout.uAddr]; omega) (by simp only [FPSlideDualLayout.uAddr, FPSlideDualLayout.uBase]; omega)).trans (hu1w t ht)
    have hB10 : ∀ row < k, ∀ c < k, getS s10 (dlay.bAddr row c) FP_L_B = B1 row c := fun row hrow c hc => by
      refine (getS_congr fun j hj => hmem_n_10 _ (by
        have := ((dlay.bAddr_ok hrow hc).word hj).1; unfold MEMORY_BYTES at this; omega) (by
          have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
          have hcol : c * (8 * FP_L_B) + 8 * j < dlay.bStride := by
            have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
            have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
            have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
            omega
          have hrow_end : row * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hrow
          simp only [FPLayout.bAddr, FPLayout.btmpBase, FPLayout.dBase, FPLayout.rBase,
            FPLayout.muRowBase, FPLayout.muBase, FPLayout.sbEnd, EnumLayout.eb, FPSlideDualLayout.db] at he hs ⊢
          omega)).trans (hB1 row hrow c hc)
    obtain ⟨sf, u', B', rf, hpcf, hregsf, hmemf, hblkf, hup', hred', hbm', hdot', hu'w, hBf, hra_f, ha_f, hq_f⟩ :=
      ih (i + 1) u1 B1 s10 (by omega) (by rw [hup1]; exact hup_nz) hu1_le
        (by rw [hup1]; exact hred1) hMp1 hMhi1 (by rw [hup1]; exact hMlo1) hdot1 hpc10 hregs10 hptrs10
        ((hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 24 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans ha_w)))
        ((hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 32 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans hq_w)))
        (by rw [rdW_of_mem_eq hm10, hsd9_eq, hx28_8])
        ((hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 48 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans hp_w)))
        hu10_w hB10
    have r_pre : GuardedRunsLe regions s s5 22 22 :=
      ((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).mono (by omega) (by omega)
    have r_post : GuardedRunsLe regions sn s10 22 22 :=
      ((((r6.thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
        (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).mono (by omega) (by omega)
    have hhra_eq : rdW sf (dlay.db + 0) = rdW s (dlay.db + 0) :=
      hra_f.trans ((hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 0 (by omega))).trans (rdW_of_mem_eq hm5s _)))
    have hcy_step : (rem' + 1) * cyEuclidDualRedStep k =
        rem' * cyEuclidDualRedStep k + cyEuclidDualRedStep k := by ring
    exact ⟨sf, u', B', (((r_pre.thenDo rn).thenDo r_post).thenDo rf).mono
      (by rw [hcy_step]; unfold cyEuclidDualRedStep; omega) (by rw [hcy_step]; unfold cyEuclidDualRedStep; omega),
      hpcf, hregsf, hmem_s_10.trans hmemf, sameRowBlockSpan_trans hblk1 hblkf, hup'.trans hup1,
      by rw [hup1] at hred'; exact hred', by rw [hup1] at hbm'; exact hbm',
      hdot', hu'w, hBf, hhra_eq, ha_f, hq_f⟩

set_option maxHeartbeats 800000 in
/-- Outer Balanced Min-Pivot round loop `ed_rnd_lp (2385..2495)`. -/
private theorem ed_rnd_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a q Uinit Minit Bu ret : Nat} (y : Fin k → ℝ)
    (hq2 : 2 ≤ q) (hqK : q ≤ FP_DUAL_Q) (haK : a + q ≤ k)
    (hLB_pos : 0 < FP_L_B) (hLB_le_W : FP_L_B ≤ FP_L_W) (hLB_lt : 8 * FP_L_B < 2048)
    (hLmu_lt : 8 * FP_L_MU < 2048) (hMult_lt : 2 * q + 3 < 2048) (hConst_lt : 8 * (16 + 4 * q) < 4096)
    (hU_lt : Uinit < 2 ^ 61) (hU_Bu : Uinit < 2 ^ Bu)
    (hfit_final : ((3 ^ Bu * Uinit * Minit : Nat) : Int) < 2 ^ (64 * FP_L_B - 1))
    (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (fuel : Nat) (u : Nat → Int) (B : Nat → Nat → Int) (s : State),
      fuel ≤ Bu →
      (∃ t < q, u t ≠ 0) →
      uMax q u ≤ Uinit →
      uMax q u * blockMax k a q B ≤ 3 ^ (Bu - fuel) * Uinit * Minit →
      ((∀ t1 < q, ∀ t2 < q, u t1 ≠ 0 → u t2 ≠ 0 → t1 = t2) ∨
        ∃ t < q, u t ≠ 0 ∧ (u t).natAbs < 2 ^ fuel) →
      (∀ t < q, dualDot y B (a + t) = (u t : ℝ)) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_rnd_lp) →
      FPRegs dlay.toFPLayout s →
      SDPtrs dlay s →
      rdW s (dlay.db + 0) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW s (dlay.db + 24) = BitVec.ofNat 64 a →
      rdW s (dlay.db + 32) = BitVec.ofNat 64 q →
      (∀ t < q, rdW s (dlay.uAddr t) = BitVec.ofInt 64 (u t)) →
      (∀ row < k, ∀ c < k, getS s (dlay.bAddr row c) FP_L_B = B row c) →
      ∃ (sf : State) (g : Int) (B' : Nat → Nat → Int),
        GuardedRunsLe regions s sf
          (60 + 15 * q + cyDbRowSwap k + fuel * cyEuclidDualRound k q)
          (60 + 15 * q + cyDbRowSwap k + fuel * cyEuclidDualRound k q) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (PrimalEuclidMod dlay a q) ∧
        SameRowBlockSpan a q (toFinRow k B) (toFinRow k B') ∧
        g ≠ 0 ∧
        (∀ t < q - 1, dualDot y B' (a + t) = 0) ∧
        dualDot y B' (a + (q - 1)) = (g : ℝ) ∧
        blockMax k a q B' ≤ 3 ^ Bu * Uinit * Minit ∧
        (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B' row c) := by
  have hq64 : q ≤ FP_MAX_Q := by simp only [FP_DUAL_Q, FP_MAX_Q] at hqK ⊢; omega
  have hN_lt : FP_N < 2 ^ 20 := by decide
  have hK_lt : q < 2048 := by have : FP_DUAL_Q < 2048 := by decide
                              omega
  have hdb_lt := dlay.db_lt_pow64
  have hdb0_rd := dlay.dbHdr_ok.toRead.word (show 0 < 52 by decide)
  have hdb3_rd := dlay.dbHdr_ok.toRead.word (show 3 < 52 by decide)
  have hdb4_rd := dlay.dbHdr_ok.toRead.word (show 4 < 52 by decide)
  have hdb5 := dlay.dbHdr_ok.word (show 5 < 52 by decide)
  have hdb6 := dlay.dbHdr_ok.word (show 6 < 52 by decide)
  have hdb8_rd := dlay.dbHdr_ok.toRead.word (show 8 < 52 by decide)
  -- Shared exit helper from `ed_scan_done (2416)` when `nz' = 1`!
  have hed_exit_one : ∀ (u : Nat → Int) (B : Nat → Nat → Int) (mp' : Nat) (s8 : State),
      mp' < q → u mp' ≠ 0 →
      (∀ t < q, u t ≠ 0 → t = mp') →
      (∀ t < q, dualDot y B (a + t) = (u t : ℝ)) →
      blockMax k a q B ≤ 3 ^ Bu * Uinit * Minit →
      s8.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_scan_done) →
      FPRegs dlay.toFPLayout s8 →
      s8.getReg .x5 = BitVec.ofNat 64 dlay.db →
      s8.getReg .x11 = BitVec.ofNat 64 q →
      s8.getReg .x13 = BitVec.ofNat 64 1 →
      s8.getReg .x14 = BitVec.ofNat 64 mp' →
      rdW s8 (dlay.db + 0) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW s8 (dlay.db + 24) = BitVec.ofNat 64 a →
      (∀ row < k, ∀ c < k, getS s8 (dlay.bAddr row c) FP_L_B = B row c) →
      ∃ (sf : State) (g : Int) (B' : Nat → Nat → Int),
        GuardedRunsLe regions s8 sf (32 + cyDbRowSwap k) (32 + cyDbRowSwap k) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s8 sf (PrimalEuclidMod dlay a q) ∧
        SameRowBlockSpan a q (toFinRow k B) (toFinRow k B') ∧
        g ≠ 0 ∧
        (∀ t < q - 1, dualDot y B' (a + t) = 0) ∧
        dualDot y B' (a + (q - 1)) = (g : ℝ) ∧
        blockMax k a q B' ≤ 3 ^ Bu * Uinit * Minit ∧
        (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B' row c) := by
    intro u B mp' s8 hmpK hmp_nz hmp_uniq hdot hbm hpc8 hregs8 hx5_8 hx11_8 hx13_8 hx14_8 hra_8 ha_8 hB8
    obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_li_nat_ex (idx := 2894) (rd_nat := 1)
      (by decide) hpc8 dec_2894 (by decide) rfl (by decide)
    have hnot_lt1 : ¬ BitVec.slt (s9.getReg .x6) (s9.getReg .x13) := by
      rw [hx6_9, hr9 .x13 (by decide), hx13_8, bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
    obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_blt_ex (idx := 2895) (target := 2896)
      (by decide) hpc9 dec_2895 (Or.inr ⟨hnot_lt1, rfl⟩)
    obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ := step_addi_neg1_ex (idx := 2896) (by decide) hpc10 dec_2896
      ((hr10 .x11).trans ((hr9 .x11 (by decide)).trans hx11_8)) (by omega) (by omega) (by decide)
    have hm11_8 : s11.mem = s8.mem := hm11.trans (hm10.trans hm9)
    have hregs11 : FPRegs dlay.toFPLayout s11 := FPRegs.of_sregs (fun reg hreg => by
      have h6 : reg ≠ .x6 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr11 reg h6).trans ((hr10 reg).trans (hr9 reg h6))) hregs8
    have hx14_11 : s11.getReg .x14 = BitVec.ofNat 64 mp' :=
      (hr11 .x14 (by decide)).trans ((hr10 .x14).trans ((hr9 .x14 (by decide)).trans hx14_8))
    have hx5_11 : s11.getReg .x5 = BitVec.ofNat 64 dlay.db :=
      (hr11 .x5 (by decide)).trans ((hr10 .x5).trans ((hr9 .x5 (by decide)).trans hx5_8))
    -- Helper for `ed_done (2484..2495)`
    have hdo_done : ∀ (sd : State),
        sd.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_done) →
        FPRegs dlay.toFPLayout sd →
        rdW sd (dlay.db + 0) = BitVec.ofNat 64 (4096 + 4 * ret) →
        ∃ sf : State, GuardedRunsLe regions sd sf 20 20 ∧
          sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧ sf.mem = sd.mem ∧ FPRegs dlay.toFPLayout sf := by
      intro sd hpc_d hregs_d hra_d
      obtain ⟨sa, ra, hpca, hma, hregsa, hx5a, hra⟩ := call_load_db dlay (idx := 2944)
        (by decide) hpc_d dec_2944 (pc_jal_bwd (off := 2093004) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs_d
      obtain ⟨sb, rb, hpcb, hmb, hx1b, hrb⟩ := step_ld_ex (idx := 2945) (addr := dlay.db + 0)
        (by decide) hpca dec_2945 (by rw [hx5a, sext12_zero, BitVec.add_zero]; simp)
        hdb0_rd.1 hdb0_rd.2.1 hdb0_rd.2.2 (by decide)
      obtain ⟨sc, rc, hpcc, hmc, hrc⟩ := step_ret_ex (idx := 2946) (target := ret)
        (by decide) hpcb dec_2946 (by rw [hx1b, rdW_of_mem_eq hma, hra_d]) hret
      exact ⟨sc, ((ra.thenDo (GuardedRunsLe.of_exact rb)).thenDo (GuardedRunsLe.of_exact rc)).mono (by omega) (by omega),
        hpcc, hmc.trans (hmb.trans hma), FPRegs.of_sregs (fun reg hreg => by
          have hne_r : reg ≠ .x1 := by
            rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrc reg).trans (hrb reg hne_r)) hregsa⟩
    by_cases hmpeq : mp' = q - 1
    · have heq : s11.getReg .x14 = s11.getReg .x6 := by rw [hx14_11, hx6_11, hmpeq]
      obtain ⟨s12, r12, hpc12, hm12, hr12⟩ := step_beq_ex (idx := 2897) (target := lbl_ed_done)
        (by decide) hpc11 dec_2897 (Or.inl ⟨heq, pc_branch_fwd (off := 188) (by decide) (by simp [lbl_ed_done])⟩)
      obtain ⟨sf, rf, hpcf, hmf, hregsf⟩ := hdo_done s12 hpc12
        (FPRegs.of_sregs (fun r _ => hr12 r) hregs11)
        ((rdW_of_mem_eq (hm12.trans hm11_8) _).trans hra_8)
      have hmfs : sf.mem = s8.mem := hmf.trans (hm12.trans hm11_8)
      have r_pre : GuardedRunsLe regions s8 s12 4 4 :=
        ((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo
          (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).mono (by omega) (by omega)
      refine ⟨sf, u (q - 1), B, (r_pre.thenDo rf).mono (by omega) (by omega), hpcf, hregsf,
        MemExcept.of_mem_eq hmfs _, sameRowBlockSpan_refl _, by rwa [← hmpeq], ?_, hdot (q - 1) (by omega), hbm,
        fun row hrow c hc => (getS_of_mem_eq hmfs _ _).trans (hB8 row hrow c hc)⟩
      intro t ht
      rw [hdot t (by omega)]
      have h0 : u t = 0 := by by_contra hne; have := hmp_uniq t (by omega) hne; omega
      simp [h0]
    · have hne_mp : s11.getReg .x14 ≠ s11.getReg .x6 := by
        rw [hx14_11, hx6_11]; intro hc
        have htn := congrArg BitVec.toNat hc
        rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at htn; exact hmpeq htn
      obtain ⟨s12, r12, hpc12, hm12, hr12⟩ := step_beq_ex (idx := 2897) (target := 2898)
        (by decide) hpc11 dec_2897 (Or.inr ⟨hne_mp, rfl⟩)
      obtain ⟨s13, r13, hpc13, hm13, hx28_13, hr13⟩ := step_ld_ex (idx := 2898) (addr := dlay.db + 24)
        (by decide) hpc12 dec_2898
        (by rw [hr12 .x5, hx5_11, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
        hdb3_rd.1 hdb3_rd.2.1 hdb3_rd.2.2 (by decide)
      obtain ⟨s14, r14, hpc14, hm14, hx10_14, hr14⟩ := step_add_nat_ex (idx := 2899) (by decide) hpc13 dec_2899
        (by rw [hx28_13, rdW_of_mem_eq (hm12.trans hm11_8), ha_8])
        ((hr13 .x14 (by decide)).trans ((hr12 .x14).trans hx14_11)) (by decide)
      obtain ⟨s15, r15, hpc15, hm15, hx11_15, hr15⟩ := step_add_nat_ex (idx := 2900) (by decide) hpc14 dec_2900
        (by rw [hr14 .x28 (by decide), hx28_13, rdW_of_mem_eq (hm12.trans hm11_8), ha_8])
        ((hr14 .x6 (by decide)).trans ((hr13 .x6 (by decide)).trans ((hr12 .x6).trans hx6_11))) (by decide)
      obtain ⟨s16, r16, hpc16, hm16, hx1_16, hr16⟩ := step_jal_ex (idx := 2901) (target := lbl_db_row_swap)
        (by decide) hpc15 dec_2901 (pc_jal_bwd (off := 2092836) (by decide) (by decide) (by omega) (by simp [lbl_db_row_swap])) (by decide)
      have hm16_8 : s16.mem = s8.mem := hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans hm11_8))))
      have hregs16 : FPRegs dlay.toFPLayout s16 := FPRegs.of_sregs (fun reg hreg => by
        have hne_r : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x28 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr16 reg hne_r.1).trans ((hr15 reg hne_r.2.2.1).trans ((hr14 reg hne_r.2.1).trans
          ((hr13 reg hne_r.2.2.2).trans (hr12 reg))))) hregs11
      obtain ⟨s17, r17, hpc17, hregs17, hmem17, hB17⟩ := run_db_row_swap dlay.toFPLayout B
        (r1 := a + mp') (r2 := a + (q - 1)) (ret := 2902)
        (by omega) (by omega) (by omega) dlay.bBase_end_lt63 (by omega) hpc16 hregs16 hx1_16
        ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans hx10_14))
        ((hr16 .x11 (by decide)).trans hx11_15)
        (fun row hrow c hc => (getS_of_mem_eq hm16_8 _ _).trans (hB8 row hrow c hc))
      obtain ⟨s18, r18, hpc18, hm18, hr18⟩ := step_j_ex (idx := 2902) (target := lbl_ed_done)
        (by decide) hpc17 dec_2902 (pc_jal_fwd (off := 168) (by decide) (by simp [lbl_ed_done]))
      have hdisj_db0_sw : ¬ (InRange dlay.db (dlay.bBase + (a + mp') * dlay.bStride)
          (dlay.bBase + (a + mp') * dlay.bStride + dlay.bStride) ∨
          InRange dlay.db (dlay.bBase + (a + (q - 1)) * dlay.bStride)
          (dlay.bBase + (a + (q - 1)) * dlay.bStride + dlay.bStride)) := by
        have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
        have hle1 : (a + mp') * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have hle2 : (a + (q - 1)) * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        unfold InRange; simp only [FPSlideDualLayout.db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
          FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at he hs ⊢
        rintro (h | h) <;> omega
      obtain ⟨sf, rf, hpcf, hmf, hregsf⟩ := hdo_done s18 hpc18
        (FPRegs.of_sregs (fun r _ => hr18 r) hregs17)
        (by rw [rdW_of_mem_eq hm18, show dlay.db + 0 = dlay.db by omega,
                hmem17 _ (by omega) hdisj_db0_sw, rdW_of_mem_eq hm16_8]; exact hra_8)
      let B' := swapRow B (a + mp') (a + (q - 1))
      have hbm' : blockMax k a q B' ≤ 3 ^ Bu * Uinit * Minit := by
        unfold blockMax; refine Finset.sup_le fun t ht => ?_
        have htK := Finset.mem_range.mp ht
        simp only [B', rowMax_swap_eq]
        split_ifs
        · exact (rowMax_le_blockMax (t := q - 1) (by omega)).trans hbm
        · exact (rowMax_le_blockMax (t := mp') hmpK).trans hbm
        · exact (rowMax_le_blockMax (t := t) htK).trans hbm
      have hmem_all : MemExcept s8 sf (PrimalEuclidMod dlay a q) := by
        refine ((MemExcept.of_mem_eq hm16_8 _).trans (hmem17.trans (MemExcept.of_mem_eq (hmf.trans hm18) _))).mono fun addr ha => ?_
        unfold InRange at ha
        unfold PrimalEuclidMod PrimalWMod128 InRange
        have hge1 : a * dlay.bStride ≤ (a + mp') * dlay.bStride := Nat.mul_le_mul_right _ (by omega)
        have hle1 : (a + mp') * dlay.bStride + dlay.bStride ≤ (a + q) * dlay.bStride := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have hge2 : a * dlay.bStride ≤ (a + (q - 1)) * dlay.bStride := Nat.mul_le_mul_right _ (by omega)
        have hle2 : (a + (q - 1)) * dlay.bStride + dlay.bStride ≤ (a + q) * dlay.bStride := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        rcases ha with h | h
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      have r_pre : GuardedRunsLe regions s8 s16 8 8 :=
        ((((((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo
          (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
          (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
          (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).mono (by omega) (by omega)
      refine ⟨sf, u mp', B', ((r_pre.thenDo r17).thenDo ((GuardedRunsLe.of_exact r18).thenDo rf)).mono (by omega) (by omega),
        hpcf, hregsf, hmem_all, sameRowBlockSpan_swap (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hmp_nz, ?_, ?_, hbm', fun row hrow c hc => (getS_of_mem_eq (hmf.trans hm18) _ _).trans (hB17 row hrow c hc)⟩
      · intro t ht
        simp only [B', dualDot_swap_eq]
        by_cases htmp : t = mp'
        · subst htmp; rw [if_pos rfl, hdot (q - 1) (by omega)]
          have h0 : u (q - 1) = 0 := by by_contra hne; have := hmp_uniq (q - 1) (by omega) hne; omega
          simp [h0]
        · rw [if_neg (by omega), if_neg (by omega), hdot t (by omega)]
          have h0 : u t = 0 := by by_contra hne; exact htmp (hmp_uniq t (by omega) hne)
          simp [h0]
      · simp only [B', dualDot_swap_eq, if_neg (by omega : a + (q - 1) ≠ a + mp'), if_pos rfl]
        exact hdot mp' hmpK
  -- Shared setup + scan helper from `ed_rnd_lp (2385)` to `ed_scan_done (2416)`!
  have hed_do_scan : ∀ (u : Nat → Int) (s : State),
      (∀ t < q, (u t).natAbs < 2 ^ 62) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_rnd_lp) →
      FPRegs dlay.toFPLayout s →
      SDPtrs dlay s →
      rdW s (dlay.db + 32) = BitVec.ofNat 64 q →
      (∀ t < q, rdW s (dlay.uAddr t) = BitVec.ofInt 64 (u t)) →
      ∃ (s8 : State) (nz' mp' ma' : Nat),
        GuardedRunsLe regions s s8 (27 + 15 * q) (27 + 15 * q) ∧
        s8.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_scan_done) ∧
        s8.mem = s.mem ∧ FPRegs dlay.toFPLayout s8 ∧
        s8.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
        s8.getReg .x11 = BitVec.ofNat 64 q ∧
        s8.getReg .x13 = BitVec.ofNat 64 nz' ∧
        s8.getReg .x14 = BitVec.ofNat 64 mp' ∧
        s8.getReg .x15 = BitVec.ofNat 64 ma' ∧
        nz' ≤ q ∧
        (nz' = 0 → ∀ t < q, u t = 0) ∧
        (0 < nz' → mp' < q ∧ u mp' ≠ 0 ∧ ma' = (u mp').natAbs ∧
          ∀ t < q, u t ≠ 0 → ma' ≤ (u t).natAbs) ∧
        (nz' = 1 → ∀ t < q, u t ≠ 0 → t = mp') ∧
        (1 < nz' → ∃ t1 < q, ∃ t2 < q, t1 ≠ t2 ∧ u t1 ≠ 0 ∧ u t2 ≠ 0) := by
    intro u s hub hpc hregs hptrs hq_w hu_w
    obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, hr1⟩ := call_load_db dlay (idx := 2872)
      (by decide) hpc dec_2872 (pc_jal_bwd (off := 2093292) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs
    obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_ld_ex (idx := 2873) (addr := dlay.db + 64)
      (by decide) hpc1 dec_2873
      (by rw [hx5_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hdb8_rd.1 hdb8_rd.2.1 hdb8_rd.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_ld_ex (idx := 2874) (addr := dlay.db + 32)
      (by decide) hpc2 dec_2874
      (by rw [hr2 .x5 (by decide), hx5_1, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
      hdb4_rd.1 hdb4_rd.2.1 hdb4_rd.2.2 (by decide)
    have hx11_3v : s3.getReg .x11 = BitVec.ofNat 64 q := by rw [hx11_3, rdW_of_mem_eq (hm2.trans hm1), hq_w]
    obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ := step_li_nat_ex (idx := 2875) (rd_nat := 0) (by decide) hpc3 dec_2875 (by decide) rfl (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx13_5, hr5⟩ := step_li_nat_ex (idx := 2876) (rd_nat := 0) (by decide) hpc4 dec_2876 (by decide) rfl (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx14_6, hr6⟩ := step_addi_neg1_ex (idx := 2877) (by decide) hpc5 dec_2877
      ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans hx11_3v)) (by omega) (by omega) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx15_7, hr7⟩ := step_li_nat_ex (idx := 2878) (rd_nat := 0) (by decide) hpc6 dec_2878 (by decide) rfl (by decide)
    have hm7s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
    have hregs7 : FPRegs dlay.toFPLayout s7 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x7 ∧ reg ≠ .x11 ∧ reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr7 reg hne_r.2.2.2.2.1).trans ((hr6 reg hne_r.2.2.2.1).trans ((hr5 reg hne_r.2.2.1).trans
        ((hr4 reg hne_r.2.2.2.2.2).trans ((hr3 reg hne_r.2.1).trans (hr2 reg hne_r.1)))))) hregs1
    obtain ⟨s8, nz', mp', ma', r8, hpc8, hm8, hregs8, hx5_8, hx11_8, hx13_8, hx14_8, hx15_8, hnz_le, hnz0, hnzp, hnz1, hnz2⟩ :=
      ed_scan_loop dlay hqK u hub q 0 0 (q - 1) 0 s7 (by omega) (by omega)
        (fun _ _ ht => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega)
        hpc7 hregs7
        ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans
          ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1))))))
        ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans
          ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans (by rw [hx7_2, rdW_of_mem_eq hm1, hptrs.hpu]))))))
        ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans hx11_3v))))
        ((hr7 .x28 (by decide)).trans ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans hx28_4)))
        ((hr7 .x13 (by decide)).trans ((hr6 .x13 (by decide)).trans hx13_5))
        ((hr7 .x14 (by decide)).trans hx14_6) hx15_7
        (fun t ht => (rdW_of_mem_eq hm7s _).trans (hu_w t ht))
    have r_pre : GuardedRunsLe regions s s7 24 24 :=
      ((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
        (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).mono (by omega) (by omega)
    exact ⟨s8, nz', mp', ma', (r_pre.thenDo r8).mono (by omega) (by omega), hpc8, hm8.trans hm7s,
      hregs8, hx5_8, hx11_8, hx13_8, hx14_8, hx15_8, hnz_le, hnz0, hnzp, hnz1, hnz2⟩
  intro fuel
  induction fuel with
  | zero =>
    intro u B s hfle hnz hu_le hUM huniq_or hdot hpc hregs hptrs hra_w ha_w hq_w hu_w hB
    have huniq : ∀ t1 < q, ∀ t2 < q, u t1 ≠ 0 → u t2 ≠ 0 → t1 = t2 := by
      rcases huniq_or with h | ⟨t, _, htnz, hlt⟩
      · exact h
      · have := Int.natAbs_pos.mpr htnz; simp at hlt; omega
    obtain ⟨s8, nz', mp', ma', r8, hpc8, hm8, hregs8, hx5_8, hx11_8, hx13_8, hx14_8, hx15_8, _, hnz0, hnzp, hnz1, hnz2⟩ :=
      hed_do_scan u s (fun t ht => lt_of_le_of_lt ((natAbs_le_uMax ht).trans hu_le) (by omega)) hpc hregs hptrs hq_w hu_w
    have hnz_pos : 0 < nz' := by
      by_contra h0; obtain ⟨t, ht, htnz⟩ := hnz; exact htnz (hnz0 (by omega) t ht)
    have hnz_eq1 : nz' = 1 := by
      by_contra hne1
      obtain ⟨t1, ht1, t2, ht2, hne, hu1, hu2⟩ := hnz2 (by omega)
      exact hne (huniq t1 ht1 t2 ht2 hu1 hu2)
    have hmp_spec := hnzp hnz_pos
    have huMax_pos : 1 ≤ uMax q u := by
      obtain ⟨t, ht, htnz⟩ := hnz
      exact (Int.natAbs_pos.mpr htnz).trans_le (natAbs_le_uMax ht)
    have hbm : blockMax k a q B ≤ 3 ^ Bu * Uinit * Minit := by
      have h1 : blockMax k a q B ≤ uMax q u * blockMax k a q B := Nat.le_mul_of_pos_left _ huMax_pos
      simpa using h1.trans hUM
    obtain ⟨sf, g, B', rf, hpcf, hregsf, hmemf, hblkf, hgnz, hdot0, hdotL, hbmf, hBf⟩ :=
      hed_exit_one u B mp' s8 hmp_spec.1 hmp_spec.2.1 (hnz1 hnz_eq1) hdot hbm hpc8 hregs8 hx5_8 hx11_8
        (by rw [hx13_8, hnz_eq1]) hx14_8 ((rdW_of_mem_eq hm8 _).trans hra_w)
        ((rdW_of_mem_eq hm8 _).trans ha_w) (fun row hrow c hc => (getS_of_mem_eq hm8 _ _).trans (hB row hrow c hc))
    exact ⟨sf, g, B', (r8.thenDo rf).mono (by omega) (by omega), hpcf, hregsf,
      (MemExcept.of_mem_eq hm8 _).trans hmemf, hblkf, hgnz, hdot0, hdotL, hbmf, hBf⟩
  | succ fuel' ih =>
    intro u B s hfle hnz hu_le hUM huniq_or hdot hpc hregs hptrs hra_w ha_w hq_w hu_w hB
    obtain ⟨s8, nz', mp', ma', r8, hpc8, hm8, hregs8, hx5_8, hx11_8, hx13_8, hx14_8, hx15_8, hnz_le, hnz0, hnzp, hnz1, hnz2⟩ :=
      hed_do_scan u s (fun t ht => lt_of_le_of_lt ((natAbs_le_uMax ht).trans hu_le) (by omega)) hpc hregs hptrs hq_w hu_w
    have hnz_pos : 0 < nz' := by
      by_contra h0; obtain ⟨t, ht, htnz⟩ := hnz; exact htnz (hnz0 (by omega) t ht)
    have hmp_spec := hnzp hnz_pos
    have huMax_pos : 1 ≤ uMax q u := by
      obtain ⟨t, ht, htnz⟩ := hnz
      exact (Int.natAbs_pos.mpr htnz).trans_le (natAbs_le_uMax ht)
    have hpow_le : 3 ^ (Bu - (fuel' + 1)) ≤ 3 ^ Bu := Nat.pow_le_pow_right (by decide) (by omega)
    have hbm : blockMax k a q B ≤ 3 ^ Bu * Uinit * Minit := by
      have h1 : blockMax k a q B ≤ uMax q u * blockMax k a q B := Nat.le_mul_of_pos_left _ huMax_pos
      have h2 : 3 ^ (Bu - (fuel' + 1)) * Uinit * Minit ≤ 3 ^ Bu * Uinit * Minit :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow_le)
      exact (h1.trans hUM).trans h2
    by_cases hnz1_c : nz' = 1
    · obtain ⟨sf, g, B', rf, hpcf, hregsf, hmemf, hblkf, hgnz, hdot0, hdotL, hbmf, hBf⟩ :=
        hed_exit_one u B mp' s8 hmp_spec.1 hmp_spec.2.1 (hnz1 hnz1_c) hdot hbm hpc8 hregs8 hx5_8 hx11_8
          (by rw [hx13_8, hnz1_c]) hx14_8 ((rdW_of_mem_eq hm8 _).trans hra_w)
          ((rdW_of_mem_eq hm8 _).trans ha_w) (fun row hrow c hc => (getS_of_mem_eq hm8 _ _).trans (hB row hrow c hc))
      exact ⟨sf, g, B', (r8.thenDo rf).mono (by omega) (by omega), hpcf, hregsf,
        (MemExcept.of_mem_eq hm8 _).trans hmemf, hblkf, hgnz, hdot0, hdotL, hbmf, hBf⟩
    · -- 1 < nz': enter ed_red_init (2425..2426) -> ed_red_loop -> recurse on fuel'!
      have hnz_gt1 : 1 < nz' := by omega
      have hmp_lt2f : (u mp').natAbs < 2 ^ (fuel' + 1) := by
        rcases huniq_or with huniq | ⟨t, ht, htnz, hlt⟩
        · obtain ⟨t1, ht1, t2, ht2, hne, hu1, hu2⟩ := hnz2 hnz_gt1
          exact absurd (huniq t1 ht1 t2 ht2 hu1 hu2) hne
        · have hle := hmp_spec.2.2.2 t ht htnz; rw [hmp_spec.2.2.1] at hle; omega
      obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_li_nat_ex (idx := 2894) (rd_nat := 1)
        (by decide) hpc8 dec_2894 (by decide) rfl (by decide)
      have hlt1 : BitVec.slt (s9.getReg .x6) (s9.getReg .x13) = true := by
        rw [hx6_9, hr9 .x13 (by decide), hx13_8, bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
      obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_blt_ex (idx := 2895) (target := lbl_ed_red_init)
        (by decide) hpc9 dec_2895 (Or.inl ⟨hlt1, pc_branch_fwd (off := 32) (by decide) (by simp [lbl_ed_red_init])⟩)
      obtain ⟨s11, r11, hpc11, hsd11_eq, hsd11_ne, hr11⟩ := step_sd_ex (idx := 2903) (addr := dlay.db + 48)
        (by decide) hpc10 dec_2903
        (by rw [hr10 .x5, hr9 .x5 (by decide), hx5_8, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
                bv64_add_sext12_nat (by decide)]) hdb6.1 hdb6.2.1 hdb6.2.2
      obtain ⟨s12, r12, hpc12, hsd12_eq, hsd12_ne, hr12⟩ := step_sd_ex (idx := 2904) (addr := dlay.db + 40)
        (by decide) hpc11 dec_2904
        (by rw [hr11 .x5, hr10 .x5, hr9 .x5 (by decide), hx5_8, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl,
                bv64_add_sext12_nat (by decide)]) hdb5.1 hdb5.2.1 hdb5.2.2
      have hregs12 : FPRegs dlay.toFPLayout s12 := FPRegs.of_sregs (fun reg hreg => by
        have h6 : reg ≠ .x6 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr12 reg).trans ((hr11 reg).trans ((hr10 reg).trans (hr9 reg h6)))) hregs8
      have hmem_s_12 : MemExcept s s12 (fun addr => addr = dlay.db + 40 ∨ addr = dlay.db + 48) :=
        fun addr ha hne => by
          rw [hsd12_ne addr ha (fun h => hne (Or.inl h)), hsd11_ne addr ha (fun h => hne (Or.inr h)),
              rdW_of_mem_eq (hm10.trans (hm9.trans hm8))]
      have hptrs12 : SDPtrs dlay s12 := {
        hpu := (hmem_s_12 _ (by omega) (by omega)).trans hptrs.hpu,
        hpdsb := (hmem_s_12 _ (by omega) (by omega)).trans hptrs.hpdsb,
        hpdd := (hmem_s_12 _ (by omega) (by omega)).trans hptrs.hpdd,
        hpdmu := (hmem_s_12 _ (by omega) (by omega)).trans hptrs.hpdmu,
        hpdeb := (hmem_s_12 _ (by omega) (by omega)).trans hptrs.hpdeb,
        hpeb0 := (hmem_s_12 _ (by omega) (by omega)).trans hptrs.hpeb0,
        hs0 := (hmem_s_12 _ (by omega) (by omega)).trans hptrs.hs0,
        hs3 := (hmem_s_12 _ (by omega) (by omega)).trans hptrs.hs3,
        hs4 := (hmem_s_12 _ (by omega) (by omega)).trans hptrs.hs4,
        hs5 := (hmem_s_12 _ (by omega) (by omega)).trans hptrs.hs5,
        hs6 := (hmem_s_12 _ (by omega) (by omega)).trans hptrs.hs6,
        hs7 := (hmem_s_12 _ (by omega) (by omega)).trans hptrs.hs7,
        hs8 := (hmem_s_12 _ (by omega) (by omega)).trans hptrs.hs8,
        hs9 := (hmem_s_12 _ (by omega) (by omega)).trans hptrs.hs9,
        hs10 := (hmem_s_12 _ (by omega) (by omega)).trans hptrs.hs10,
        hs11 := (hmem_s_12 _ (by omega) (by omega)).trans hptrs.hs11
      }
      have h3UM_le : 3 * uMax q u * blockMax k a q B ≤ 3 ^ (Bu - fuel') * Uinit * Minit := by
        have hpow_step : 3 * 3 ^ (Bu - (fuel' + 1)) = 3 ^ (Bu - fuel') := by
          rw [show Bu - fuel' = (Bu - (fuel' + 1)) + 1 by omega, pow_succ]; ring
        have h1 : 3 * (uMax q u * blockMax k a q B) ≤ 3 * (3 ^ (Bu - (fuel' + 1)) * Uinit * Minit) :=
          Nat.mul_le_mul_left 3 hUM
        rw [← mul_assoc] at h1
        rw [← mul_assoc, ← mul_assoc, hpow_step] at h1
        exact h1
      have h3UM_fit : ((3 * uMax q u * blockMax k a q B : Nat) : Int) < 2 ^ (64 * FP_L_B - 1) := by
        have hpow_le' : 3 ^ (Bu - fuel') ≤ 3 ^ Bu := Nat.pow_le_pow_right (by decide) (by omega)
        have hle_fin : 3 * uMax q u * blockMax k a q B ≤ 3 ^ Bu * Uinit * Minit :=
          h3UM_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow_le'))
        exact lt_of_le_of_lt (by exact_mod_cast hle_fin) hfit_final
      have h3UM_fit_int : (3 * (uMax q u : Int) * (blockMax k a q B : Int)) < 2 ^ (64 * FP_L_B - 1) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h3UM_fit; exact h3UM_fit
      have hu12_w : ∀ t < q, rdW s12 (dlay.uAddr t) = BitVec.ofInt 64 (u t) := fun t ht => by
        have hlt64 : dlay.uAddr t < 2 ^ 64 := by
          have := dlay.hsd_lt; unfold sdExtraWords at this; simp only [FPSlideDualLayout.uAddr, FPSlideDualLayout.uBase, FPSlideDualLayout.db]; omega
        exact (hmem_s_12 _ hlt64 (by simp only [FPSlideDualLayout.uAddr, FPSlideDualLayout.uBase]; omega)).trans (hu_w t ht)
      have hB12 : ∀ row < k, ∀ c < k, getS s12 (dlay.bAddr row c) FP_L_B = B row c := fun row hrow c hc => by
        refine (getS_congr fun j hj => hmem_s_12 _ (by
          have := ((dlay.bAddr_ok hrow hc).word hj).1; unfold MEMORY_BYTES at this; omega) (by
            have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
            have hcol : c * (8 * FP_L_B) + 8 * j < dlay.bStride := by
              have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
              have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
              have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
              omega
            have hrow_end : row * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hrow
            simp only [FPLayout.bAddr, FPLayout.btmpBase, FPLayout.dBase, FPLayout.rBase,
              FPLayout.muRowBase, FPLayout.muBase, FPLayout.sbEnd, EnumLayout.eb, FPSlideDualLayout.db] at he hs ⊢
            omega)).trans (hB row hrow c hc)
      obtain ⟨s13, u1, B1, r13, hpc13, hregs13, hmem13, hblk13, hup1, hred1, hbm1, hdot1, hu1w, hB13, hra13, ha13, hq13⟩ :=
        ed_red_loop dlay (a := a) (q := q) (p := mp') (U0 := uMax q u) (M0 := blockMax k a q B) y
          hq2 hqK haK hmp_spec.1 hLB_pos hLB_le_W hLB_lt hLmu_lt hMult_lt hConst_lt
          (lt_of_le_of_lt hu_le hU_lt) h3UM_fit_int
          q 0 u B s12 (by omega) hmp_spec.2.1 (fun t ht => natAbs_le_uMax ht)
          (fun t ht => by omega) (rowMax_le_blockMax hmp_spec.1)
          (fun t _ ht => rowMax_le_blockMax ht) (fun t ht => by omega) hdot hpc12 hregs12 hptrs12
          ((hmem_s_12 _ (by omega) (by omega)).trans ha_w)
          ((hmem_s_12 _ (by omega) (by omega)).trans hq_w)
          (by rw [hsd12_eq, getReg_x0])
          (by rw [hsd12_ne _ (by omega) (by omega), hsd11_eq, hr10 .x14, hr9 .x14 (by decide), hx14_8])
          hu12_w hB12
      have hdisj_ptr_pe : ∀ off, 64 ≤ off → off < 192 → ¬ PrimalEuclidMod dlay a q (dlay.db + off) :=
        fun off h1 h2 hm => by
          have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
          have hstr_k : (a + q) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ haK
          unfold PrimalEuclidMod PrimalWMod128 InRange at hm
          simp only [FPSlideDualLayout.uBase, FPSlideDualLayout.db, EnumLayout.eb, FPLayout.sbEnd,
            FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase,
            FPLayout.slot, FPLayout.tb] at he hs hm
          rcases hm with (h|h|h|h|h)|h|h <;> omega
      have hmem13_ptr : ∀ off, 64 ≤ off → off < 192 → rdW s13 (dlay.db + off) = rdW s12 (dlay.db + off) :=
        fun off h1 h2 => hmem13 _ (by omega) (hdisj_ptr_pe off h1 h2)
      have hptrs13 : SDPtrs dlay s13 := {
        hpu := (hmem13_ptr 64 (by decide) (by decide)).trans hptrs12.hpu,
        hpdsb := (hmem13_ptr 72 (by decide) (by decide)).trans hptrs12.hpdsb,
        hpdd := (hmem13_ptr 80 (by decide) (by decide)).trans hptrs12.hpdd,
        hpdmu := (hmem13_ptr 88 (by decide) (by decide)).trans hptrs12.hpdmu,
        hpdeb := (hmem13_ptr 96 (by decide) (by decide)).trans hptrs12.hpdeb,
        hpeb0 := (hmem13_ptr 104 (by decide) (by decide)).trans hptrs12.hpeb0,
        hs0 := (hmem13_ptr 112 (by decide) (by decide)).trans hptrs12.hs0,
        hs3 := (hmem13_ptr 120 (by decide) (by decide)).trans hptrs12.hs3,
        hs4 := (hmem13_ptr 128 (by decide) (by decide)).trans hptrs12.hs4,
        hs5 := (hmem13_ptr 136 (by decide) (by decide)).trans hptrs12.hs5,
        hs6 := (hmem13_ptr 144 (by decide) (by decide)).trans hptrs12.hs6,
        hs7 := (hmem13_ptr 152 (by decide) (by decide)).trans hptrs12.hs7,
        hs8 := (hmem13_ptr 160 (by decide) (by decide)).trans hptrs12.hs8,
        hs9 := (hmem13_ptr 168 (by decide) (by decide)).trans hptrs12.hs9,
        hs10 := (hmem13_ptr 176 (by decide) (by decide)).trans hptrs12.hs10,
        hs11 := (hmem13_ptr 184 (by decide) (by decide)).trans hptrs12.hs11
      }
      -- Key telescoping step: `uMax q u1 ≤ (u mp').natAbs` so `uMax q u1 * blockMax B1 ≤ 3^(Bu-fuel')*Uinit*Minit`!
      have hu1_max_le : uMax q u1 ≤ (u mp').natAbs := by
        unfold uMax; refine Finset.sup_le fun t ht => ?_
        have htK := Finset.mem_range.mp ht
        by_cases htm : t = mp'
        · subst htm; rw [hup1]
        · have := hred1 t htK htm; omega
      have hUM1 : uMax q u1 * blockMax k a q B1 ≤ 3 ^ (Bu - fuel') * Uinit * Minit :=
        (Nat.mul_le_mul_right _ hu1_max_le).trans (hbm1.trans h3UM_le)
      have huniq_or1 : (∀ t1 < q, ∀ t2 < q, u1 t1 ≠ 0 → u1 t2 ≠ 0 → t1 = t2) ∨
          ∃ t < q, u1 t ≠ 0 ∧ (u1 t).natAbs < 2 ^ fuel' := by
        by_cases hex : ∃ t < q, t ≠ mp' ∧ u1 t ≠ 0
        · obtain ⟨t, htK, hne, htnz⟩ := hex
          have h2le := hred1 t htK hne
          rw [pow_succ] at hmp_lt2f
          exact Or.inr ⟨t, htK, htnz, by omega⟩
        · push_neg at hex
          left; intro t1 ht1 t2 ht2 hu1' hu2'
          have h1 : t1 = mp' := by by_contra hne; exact hu1' (hex t1 ht1 hne)
          have h2 : t2 = mp' := by by_contra hne; exact hu2' (hex t2 ht2 hne)
          exact h1.trans h2.symm
      obtain ⟨sf, g, B', rf, hpcf, hregsf, hmemf, hblkf, hgnz, hdot0, hdotL, hbmf, hBf⟩ :=
        ih u1 B1 s13 (by omega) ⟨mp', hmp_spec.1, by rw [hup1]; exact hmp_spec.2.1⟩
          (hu1_max_le.trans (natAbs_le_uMax hmp_spec.1 |>.trans hu_le))
          hUM1 huniq_or1 hdot1 hpc13 hregs13 hptrs13
          (hra13.trans ((hmem_s_12 _ (by omega) (by omega)).trans hra_w))
          ha13 hq13 hu1w hB13
      have r_mid : GuardedRunsLe regions s8 s12 4 4 :=
        ((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo
          (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).mono (by omega) (by omega)
      have hmem_s_13 : MemExcept s s13 (PrimalEuclidMod dlay a q) :=
        (hmem_s_12.mono fun addr h => by
          rcases h with rfl | rfl <;> exact Or.inr (Or.inr ⟨by omega, by omega⟩)).trans hmem13
      have hcy_rnd : (fuel' + 1) * cyEuclidDualRound k q =
          fuel' * cyEuclidDualRound k q + cyEuclidDualRound k q := by ring
      exact ⟨sf, g, B', (((r8.thenDo r_mid).thenDo r13).thenDo rf).mono
        (by rw [hcy_rnd]; unfold cyEuclidDualRound; omega) (by rw [hcy_rnd]; unfold cyEuclidDualRound; omega),
        hpcf, hregsf, hmem_s_13.trans hmemf, sameRowBlockSpan_trans hblk13 hblkf,
        hgnz, hdot0, hdotL, hbmf, hBf⟩

/-- **Complete Verified `fp_euclid_dual` Theorem (`2357..2495`):**
Runs Balanced Min-Pivot Dual Euclid on block `[a, a + q)` using reversed dual minimizer
`bestX[0..q-1]` stored in `dualEnumLayout.bestXBase`, certifying:
1. `SameRowBlockSpan a q B B'`,
2. `∀ r < q - 1, ⟨y_dual, B'[a + r]⟩ = 0` and `⟨y_dual, B'[a + q - 1]⟩ = g ≠ 0`,
3. Universal entry bound `blockMax k a q B' ≤ 3 ^ Bu * Uinit * Minit` in `≤ cyEuclidDual k q Bu` cycles! -/
theorem run_fp_euclid_dual_q {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL)
    (B : Nat → Nat → Int) (bestX : Nat → Int) (y : Fin k → ℝ)
    {a q Uinit Minit Bu ret : Nat} {s : State}
    (hq2 : 2 ≤ q) (hqK : q ≤ FP_DUAL_Q) (haK : a + q ≤ k)
    (hLB_pos : 0 < FP_L_B) (hLB_le_W : FP_L_B ≤ FP_L_W) (hLB_lt : 8 * FP_L_B < 2048)
    (hLmu_lt : 8 * FP_L_MU < 2048) (hMult_lt : 2 * q + 3 < 2048) (hConst_lt : 8 * (16 + 4 * q) < 4096)
    (hU_lt : Uinit < 2 ^ 61) (hU_Bu : Uinit < 2 ^ Bu)
    (hfit_final : ((3 ^ Bu * Uinit * Minit : Nat) : Int) < 2 ^ (64 * FP_L_B - 1))
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hnz : ∃ t < q, bestX t ≠ 0)
    (hbx_le : ∀ t < q, (bestX t).natAbs ≤ Uinit)
    (hM_le : blockMax k a q B ≤ Minit)
    (hdot : ∀ r < q, dualDot y B (a + r) = (bestX (q - 1 - r) : ℝ))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_euclid_dual_q))
    (hregs : FPRegs dlay.toFPLayout s)
    (hptrs : SDPtrs dlay s)
    (hdbx_ptr : rdW s (dlay.dualEb + 72) = BitVec.ofNat 64 dlay.dualEnumLayout.bestXBase)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 q)
    (hbx_s : ∀ t < q, getS s (dlay.dualEnumLayout.bestXAddr t) 2 = bestX t)
    (hB : ∀ row < k, ∀ c < k, getS s (dlay.bAddr row c) FP_L_B = B row c) :
    ∃ (sf : State) (g : Int) (B' : Nat → Nat → Int),
      GuardedRunsLe regions s sf (cyEuclidDual k q Bu) (cyEuclidDual k q Bu) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧
      MemExcept s sf (PrimalEuclidMod dlay a q) ∧
      SameRowBlockSpan a q (toFinRow k B) (toFinRow k B') ∧
      g ≠ 0 ∧
      (∀ t < q - 1, dualDot y B' (a + t) = 0) ∧
      dualDot y B' (a + (q - 1)) = (g : ℝ) ∧
      blockMax k a q B' ≤ 3 ^ Bu * Uinit * Minit ∧
      (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B' row c) := by
  have hq64 : q ≤ FP_MAX_Q := by simp only [FP_DUAL_Q, FP_MAX_Q] at hqK ⊢; omega
  have hN_lt : FP_N < 2 ^ 20 := by decide
  have hK_lt : q < 2048 := by have : FP_DUAL_Q < 2048 := by decide
                              omega
  have hdb_lt := dlay.db_lt_pow64
  have hdb0 := dlay.dbHdr_ok.word (show 0 < 52 by decide)
  have hdb3 := dlay.dbHdr_ok.word (show 3 < 52 by decide)
  have hdb4 := dlay.dbHdr_ok.word (show 4 < 52 by decide)
  have hdb8 := dlay.dbHdr_ok.toRead.word (show 8 < 52 by decide)
  have hdb12 := dlay.dbHdr_ok.toRead.word (show 12 < 52 by decide)
  have hdeb9 := dlay.dualEnumLayout.ehdr_ok.toRead.word (show 9 < 16 by decide)
  rw [dlay.dualEnumLayout_eb] at hdeb9
  -- 2357..2373: calc_db, save ra/a, load dual_bestXBase & uBase, j=0, a1=K
  obtain ⟨s1, r1, hpc1, hm1, hregs1, hx5_1, hr1⟩ := call_load_db dlay (idx := 2853)
      (by decide) hpc dec_2853 (pc_jal_bwd (off := 2093368) (by decide) (by decide) (by omega) (by simp [lbl_load_db])) hregs
  obtain ⟨s2, r2, hpc2, hsd2_eq, hsd2_ne, hr2⟩ := step_sd_ex (idx := 2854) (addr := dlay.db + 0)
    (by decide) hpc1 dec_2854 (by rw [hx5_1, sext12_zero, BitVec.add_zero]; simp) hdb0.1 hdb0.2.1 hdb0.2.2
  obtain ⟨s3a, r3a, hpc3a, hsd3a_eq, hsd3a_ne, hr3a⟩ := step_sd_ex (idx := 2855) (addr := dlay.db + 24)
    (by decide) hpc2 dec_2855
    (by rw [hr2 .x5, hx5_1, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    hdb3.1 hdb3.2.1 hdb3.2.2
  obtain ⟨s3, r3b, hpc3, hsd3b_eq, hsd3b_ne, hr3b⟩ := step_sd_ex (idx := 2856) (addr := dlay.db + 32)
    (by decide) hpc3a dec_2856
    (by rw [hr3a .x5, hr2 .x5, hx5_1, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
    hdb4.1 hdb4.2.1 hdb4.2.2
  have r3 : GuardedRunsLe regions s2 s3 2 2 :=
    ((GuardedRunsLe.of_exact r3a).thenDo (GuardedRunsLe.of_exact r3b)).mono (by omega) (by omega)
  have hr3 : ∀ r, s3.getReg r = s2.getReg r := fun r => (hr3b r).trans (hr3a r)
  have hmem_s_3 : MemExcept s s3 (fun addr => addr = dlay.db ∨ InRange addr (dlay.db + 24) (dlay.db + 64)) :=
    fun addr ha hdisj => by
      have h1 : addr ≠ dlay.db := fun h => hdisj (Or.inl h)
      have h2 : ¬ InRange addr (dlay.db + 24) (dlay.db + 64) := fun h => hdisj (Or.inr h)
      unfold InRange at h2
      rw [hsd3b_ne addr ha (by omega), hsd3a_ne addr ha (by omega), hsd2_ne addr ha (by omega), rdW_of_mem_eq hm1]
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_ld_ex (idx := 2857) (addr := dlay.db + 96)
    (by decide) hpc3 dec_2857
    (by rw [hr3 .x5, hr2 .x5, hx5_1, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    hdb12.1 hdb12.2.1 hdb12.2.2 (by decide)
  have hdeb_ge : dlay.db + 416 ≤ dlay.dualEb := by
    have := dlay.dualEb_eq; simp only [FPSlideDualLayout.dualSb, FPSlideDualLayout.uBase] at this; omega
  have hdeb_lt64 : dlay.dualEb + 72 < 2 ^ 64 := by
    have := dlay.sdEnd_lt_pow64; rw [dlay.sdEnd_eq] at this; unfold fpEnumWords at this; omega
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_ld_ex (idx := 2858) (addr := dlay.dualEb + 72)
    (by decide) hpc4 dec_2858
    (by rw [hx6_4, hmem_s_3 _ (by omega) (by unfold InRange; omega), hptrs.hpdeb,
            show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    hdeb9.1 hdeb9.2.1 hdeb9.2.2 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_ld_ex (idx := 2859) (addr := dlay.db + 64)
    (by decide) hpc5 dec_2859
    (by rw [hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5, hr2 .x5, hx5_1,
            show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hdb8.1 hdb8.2.1 hdb8.2.2 (by decide)
  obtain ⟨s8, r7, hpc8, hm7, hx28_7, hr7⟩ := step_li_nat_ex (idx := 2860) (rd_nat := 0)
    (by decide) hpc6 dec_2860 (by decide) rfl (by decide)
  have hm8_3 : s8.mem = s3.mem := hm7.trans (hm6.trans (hm5.trans hm4))
  have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun reg hreg => by
    have hne_r : reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 := by
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr7 reg hne_r.2.2).trans ((hr6 reg hne_r.2.1).trans
      ((hr5 reg hne_r.1).trans ((hr4 reg hne_r.1).trans ((hr3 reg).trans (hr2 reg)))))) hregs1
  obtain ⟨s9, r9, hpc9, hregs9, hmem9, hu9⟩ := ed_cp_loop dlay hq2 hqK bestX q 0 s8 (by omega) hpc8 hregs8
    (by rw [hr7 .x6 (by decide), hr6 .x6 (by decide), hx6_5, rdW_of_mem_eq hm4,
            hmem_s_3 _ hdeb_lt64 (by unfold InRange; omega), hdbx_ptr])
    (by rw [hr7 .x7 (by decide), hx7_6, rdW_of_mem_eq (hm5.trans hm4),
            hmem_s_3 _ (by omega) (by unfold InRange; omega), hptrs.hpu])
    (by rw [hr7 .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide), hr4 .x11 (by decide),
            hr3 .x11, hr2 .x11, hr1 .x11 (by decide) (by decide) (by decide), hx11])
    hx28_7
    (fun t ht => by
      have hlt64 : dlay.dualEnumLayout.bestXAddr t < 2 ^ 64 := by
        have := (dlay.dualEnumLayout.bestXAddr_ok (r := t) (by omega)).lt_pow64; omega
      have hge : dlay.dualEb ≤ dlay.dualEnumLayout.bestXAddr t := by
        simp only [EnumLayout.bestXAddr, EnumLayout.bestXBase, EnumLayout.xBase, dlay.dualEnumLayout_eb]; omega
      have hbx_t : rdW s (dlay.dualEnumLayout.bestXAddr t) = BitVec.ofInt 64 (bestX t) :=
        rdW_of_getS2_int64 (hbx_s t ht) (by have := hbx_le t ht; omega) (by have := hbx_le t ht; omega)
      rw [rdW_of_mem_eq hm8_3, hmem_s_3 _ hlt64 (by unfold InRange; omega), hbx_t])
    (fun t ht => by omega)
  have hmem_s_9 : MemExcept s s9 (fun addr => (addr = dlay.db ∨ InRange addr (dlay.db + 24) (dlay.db + 64)) ∨
      InRange addr dlay.uBase (dlay.uBase + 8 * FP_MAX_Q)) :=
    ((hmem_s_3.trans (MemExcept.of_mem_eq hm8_3 _)).mono fun _ h => Or.inl h).trans
      (hmem9.mono fun _ h => Or.inr h)
  have hptrs9 : SDPtrs dlay s9 := {
    hpu := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hpu,
    hpdsb := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hpdsb,
    hpdd := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hpdd,
    hpdmu := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hpdmu,
    hpdeb := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hpdeb,
    hpeb0 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hpeb0,
    hs0 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs0,
    hs3 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs3,
    hs4 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs4,
    hs5 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs5,
    hs6 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs6,
    hs7 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs7,
    hs8 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs8,
    hs9 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs9,
    hs10 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs10,
    hs11 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega)).trans hptrs.hs11
  }
  let u0 : Nat → Int := fun t => bestX (q - 1 - t)
  have hu0_nz : ∃ t < q, u0 t ≠ 0 := by
    obtain ⟨t, ht, htnz⟩ := hnz
    refine ⟨q - 1 - t, by omega, ?_⟩
    simp only [u0, show q - 1 - (q - 1 - t) = t by omega]; exact htnz
  have hu0_max : uMax q u0 ≤ Uinit := by
    unfold uMax; refine Finset.sup_le fun t ht => hbx_le _ (by have := Finset.mem_range.mp ht; omega)
  have hB9 : ∀ row < k, ∀ c < k, getS s9 (dlay.bAddr row c) FP_L_B = B row c := fun row hrow c hc => by
    refine (getS_congr fun j hj => hmem_s_9 _ (by
      have := ((dlay.bAddr_ok hrow hc).word hj).1; unfold MEMORY_BYTES at this; omega) (by
        have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
        have hcol : c * (8 * FP_L_B) + 8 * j < dlay.bStride := by
          have : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
          have hring : (c + 1) * (8 * FP_L_B) = c * (8 * FP_L_B) + 8 * FP_L_B := by ring
          have hstr : dlay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
          omega
        have hrow_end : row * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hrow
        unfold InRange; simp only [FPLayout.bAddr, FPLayout.btmpBase, FPLayout.dBase, FPLayout.rBase,
          FPLayout.muRowBase, FPLayout.muBase, FPLayout.sbEnd, EnumLayout.eb,
          FPSlideDualLayout.db, FPSlideDualLayout.uBase] at he hs ⊢
        rintro ((h | h) | h) <;> omega)).trans (hB row hrow c hc)
  obtain ⟨sf, g, B', rf, hpcf, hregsf, hmemf, hblkf, hgnz, hdot0, hdotL, hbmf, hBf⟩ :=
    ed_rnd_loop dlay (a := a) (q := q) (Uinit := Uinit) (Minit := Minit) (Bu := Bu) (ret := ret) y
      hq2 hqK haK hLB_pos hLB_le_W hLB_lt hLmu_lt hMult_lt hConst_lt hU_lt hU_Bu hfit_final hret
      Bu u0 B s9 le_rfl hu0_nz hu0_max
      (by simpa [Nat.sub_self] using Nat.mul_le_mul hu0_max hM_le)
      (Or.inr (by
        obtain ⟨t, ht, htnz⟩ := hu0_nz
        exact ⟨t, ht, htnz, lt_of_le_of_lt ((natAbs_le_uMax ht).trans hu0_max) hU_Bu⟩))
      hdot hpc9 hregs9 hptrs9
      (by rw [hmem9 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega),
              rdW_of_mem_eq hm8_3, hsd3b_ne _ (by omega) (by omega), hsd3a_ne _ (by omega) (by omega), hsd2_eq,
              hr1 .x1 (by decide) (by decide) (by decide), hra])
      (by rw [hmem9 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega),
              rdW_of_mem_eq hm8_3, hsd3b_ne _ (by omega) (by omega), hsd3a_eq, hr2 .x10,
              hr1 .x10 (by decide) (by decide) (by decide), hx10])
      (by rw [hmem9 _ (by omega) (by unfold InRange; simp only [FPSlideDualLayout.uBase]; omega),
              rdW_of_mem_eq hm8_3, hsd3b_eq, hr3a .x11, hr2 .x11,
              hr1 .x11 (by decide) (by decide) (by decide), hx11])
      hu9 hB9
  have r_pre : GuardedRunsLe regions s s9 (27 + 11 * q) (27 + 11 * q) :=
    (((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo r3).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
      (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo r9).mono (by omega) (by omega)
  have hmem_all : MemExcept s sf (PrimalEuclidMod dlay a q) :=
    (hmem_s_9.mono fun addr h => by
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by have := h.2; omega⟩))))).trans hmemf
  exact ⟨sf, g, B', (r_pre.thenDo rf).mono (by unfold cyEuclidDual; omega) (by unfold cyEuclidDual; omega),
    hpcf, hregsf, hmem_all, hblkf, hgnz, hdot0, hdotL, hbmf, hBf⟩

end HermiteSVP.Gen
