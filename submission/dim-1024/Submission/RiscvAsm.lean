import Submission.BigIntMul
import Submission.Labels
import Submission.ProgressiveLLLMath

section Submission_GenFPEuclidDual

/-!
# Verified Balanced Min-Pivot Dual Euclid (`GenFPEuclidDual`, PC `2357..2495`)

100% parameter-invariant across all Layer 2 Dual-BKZ tracks (`dim-64..dim-1024`):
- Proves nearest-integer division `balancedQ`: `2 * |ui - q * up| ≤ |up|`.
- Proves the universal telescoping bound `U_{t+1} * M_{t+1} ≤ 3 * U_t * M_t` and strict
  halving `2 * P_{t+1} ≤ P_t`, guaranteeing termination in `≤ Bu` rounds and zero `FP_L_B`
  overflow whenever `3 ^ Bu * 2 ^ Bu * M_0 < 2 ^ (64 * FP_L_B - 1)`.
- Preserves the dual pairing functional `∀ r < K, ⟨y_dual, B[a+r]⟩ = u[r]`, certifying
  `SameRowBlock a K B B'`, `⟨y_dual, B'[a+r]⟩ = 0` (`r < K - 1`), and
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
def blockMax (k a : Nat) (B : Nat → Nat → Int) : Nat :=
  (Finset.range DBKZ_K).sup (fun t => rowMax k B (a + t))

theorem rowMax_le_blockMax {k a t : Nat} {B : Nat → Nat → Int} (ht : t < DBKZ_K) :
    rowMax k B (a + t) ≤ blockMax k a B :=
  Finset.le_sup (f := fun t => rowMax k B (a + t)) (Finset.mem_range.mpr ht)

/-- Maximum coefficient magnitude across `u[0..DBKZ_K-1]`. -/
def uMax (u : Nat → Int) : Nat :=
  (Finset.range DBKZ_K).sup (fun t => (u t).natAbs)

theorem natAbs_le_uMax {u : Nat → Int} {t : Nat} (ht : t < DBKZ_K) :
    (u t).natAbs ≤ uMax u :=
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

def cyEuclidDualRedStep (k : Nat) : Nat := 68 + cyDbRowAddmul k

def cyEuclidDualRound (k : Nat) : Nat :=
  40 + 15 * DBKZ_K + DBKZ_K * cyEuclidDualRedStep k

def cyEuclidDual (k Bu : Nat) : Nat :=
  66 + 26 * DBKZ_K + cyDbRowSwap k + Bu * cyEuclidDualRound k

/-- Copy loop `ed_cp (2374..2384)`: copies `bestX[K-1-r]` into `uArr[r]` (`r = 0..K-1`). -/
private theorem ed_cp_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (hkK : DBKZ_K ≤ k) (bestX : Nat → Int) :
    ∀ (rem j : Nat) (s : State),
      j + rem = DBKZ_K →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_cp) →
      FPRegs dlay.toFPLayout s →
      s.getReg .x6 = BitVec.ofNat 64 (dlay.dualEnumLayout hkK).bestXBase →
      s.getReg .x7 = BitVec.ofNat 64 dlay.uBase →
      s.getReg .x11 = BitVec.ofNat 64 DBKZ_K →
      s.getReg .x28 = BitVec.ofNat 64 j →
      (∀ t < DBKZ_K, rdW s ((dlay.dualEnumLayout hkK).bestXAddr t) = BitVec.ofInt 64 (bestX t)) →
      (∀ t < j, rdW s (dlay.uAddr t) = BitVec.ofInt 64 (bestX (DBKZ_K - 1 - t))) →
      ∃ sf : State,
        GuardedRunsLe regions s sf (1 + 11 * rem) (1 + 11 * rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_rnd_lp) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (fun a => InRange a dlay.uBase (dlay.uBase + 8 * DBKZ_K)) ∧
        (∀ t < DBKZ_K, rdW sf (dlay.uAddr t) = BitVec.ofInt 64 (bestX (DBKZ_K - 1 - t))) := by
  have hK2 := dlay.hK2
  have hK_lt : DBKZ_K < 2048 := by
    have := dlay.hKN
    have : FP_N < 2048 := by decide
    omega
  have hu_lt_dbx : dlay.uBase + 8 * DBKZ_K ≤ (dlay.dualEnumLayout hkK).bestXBase := by
    have he := dlay.dualEb_eq
    simp only [EnumLayout.bestXBase, EnumLayout.xBase, dlay.dualEnumLayout_eb hkK,
      DBKZLayout.dualSb] at he ⊢; omega
  have hu_lt64 : dlay.uBase + 8 * DBKZ_K < 2 ^ 64 := by
    have := dlay.hdbkz_lt; unfold dbkzExtraWords at this; simp only [DBKZLayout.uBase, DBKZLayout.db]; omega
  intro rem
  induction rem with
  | zero =>
    intro j s hj hpc hregs hx6 hx7 hx11 hx28 hbx hu
    have hge : ¬ BitVec.slt (s.getReg .x28) (s.getReg .x11) := by
      rw [hx28, hx11, bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (idx := 2374) (target := lbl_ed_rnd_lp)
      (by omega) hpc dec_2374 (Or.inl ⟨hge, pc_branch_fwd (off := 44) (by decide) (by simp [lbl_ed_rnd_lp])⟩)
    exact ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      FPRegs.of_sregs (fun r _ => hr1 r) hregs, MemExcept.of_mem_eq hm1 _,
      fun t ht => by rw [rdW_of_mem_eq hm1]; exact hu t (by omega)⟩
  | succ rem' ih =>
    intro j s hj hpc hregs hx6 hx7 hx11 hx28 hbx hu
    have hjK : j < DBKZ_K := by omega
    have hlt_j : BitVec.slt (s.getReg .x28) (s.getReg .x11) = true := by
      rw [hx28, hx11, bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
    have hbx_w := (dlay.dualEnumLayout hkK).bestXArr_ok.toRead.word (by rw [dlay.hK_eq]; omega : DBKZ_K - 1 - j < FP_MAX_Q)
    have hu_w := dlay.uArr_ok.word hjK
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (idx := 2374) (target := 2375)
      (by omega) hpc dec_2374 (Or.inr ⟨hlt_j, rfl⟩)
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_li_nat_ex (idx := 2375) (rd_nat := DBKZ_K - 1)
      (by omega) hpc1 dec_2375 (by decide) (by decide) (by omega)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_sub_nat_ex (idx := 2376) (by omega) hpc2 dec_2376
      hx29_2 ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28)) (by omega) (by omega) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx29_4, hr4⟩ := step_slli3_nat_ex (idx := 2377) (by omega) hpc3 dec_2377
      hx29_3 (by omega) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx30_5, hr5⟩ := step_add_nat_ex (idx := 2378) (by omega) hpc4 dec_2378
      ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6))))
      hx29_4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx31_6, hr6⟩ := step_ld_ex (idx := 2379)
      (addr := (dlay.dualEnumLayout hkK).bestXAddr (DBKZ_K - 1 - j))
      (by omega) hpc5 dec_2379 (by rw [hx30_5, sext12_zero, BitVec.add_zero]; rfl)
      hbx_w.1 hbx_w.2.1 hbx_w.2.2 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx29_7, hr7⟩ := step_slli3_nat_ex (idx := 2380) (by omega) hpc6 dec_2380
      ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans
        ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28))))))
      (by omega) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx30_8, hr8⟩ := step_add_nat_ex (idx := 2381) (by omega) hpc7 dec_2381
      ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans
        ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))))))
      hx29_7 (by decide)
    obtain ⟨s9, r9, hpc9, hsd9_eq, hsd9_ne, hr9⟩ := step_sd_ex (idx := 2382) (addr := dlay.uAddr j)
      (by omega) hpc8 dec_2382 (by rw [hx30_8, sext12_zero, BitVec.add_zero]; rfl)
      hu_w.1 hu_w.2.1 hu_w.2.2
    obtain ⟨s10, r10, hpc10, hm10, hx28_10, hr10⟩ := step_addi_nat_ex (idx := 2383) (off := 1)
      (by omega) hpc9 dec_2383
      ((hr9 .x28).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans
        ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans
          ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28)))))))))
      (by decide) rfl (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_j_ex (idx := 2384) (target := lbl_ed_cp)
      (by omega) hpc10 dec_2384 (pc_jal_bwd (off := 2097112) (by decide) (by decide) (by omega) (by simp [lbl_ed_cp]))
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
    have hbx11 : ∀ t < DBKZ_K, rdW s11 ((dlay.dualEnumLayout hkK).bestXAddr t) = BitVec.ofInt 64 (bestX t) := fun t ht => by
      have hlt64 : (dlay.dualEnumLayout hkK).bestXAddr t < 2 ^ 64 := by
        have := ((dlay.dualEnumLayout hkK).bestXArr_ok.word (by rw [dlay.hK_eq]; exact ht)).1
        unfold MEMORY_BYTES at this; simp only [EnumLayout.bestXAddr]; omega
      have hne : (dlay.dualEnumLayout hkK).bestXAddr t ≠ dlay.uAddr j := by
        simp only [EnumLayout.bestXAddr, DBKZLayout.uAddr]; omega
      exact (hmem_s_11 _ hlt64 hne).trans (hbx t ht)
    have hu11 : ∀ t < j + 1, rdW s11 (dlay.uAddr t) = BitVec.ofInt 64 (bestX (DBKZ_K - 1 - t)) := fun t ht => by
      by_cases htj : t = j
      · rw [htj, rdW_of_mem_eq (hm11.trans hm10), hsd9_eq, hr8 .x31 (by decide), hr7 .x31 (by decide),
            hx31_6, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), hbx _ (by omega)]
      · exact (hmem_s_11 _ (by simp only [DBKZLayout.uAddr]; omega)
          (by simp only [DBKZLayout.uAddr]; omega)).trans (hu t (by omega))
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
      (hmem_s_11.mono fun a ha => by subst ha; unfold InRange; simp only [DBKZLayout.uAddr]; omega).trans hmemf, huf⟩

/-- Scan loop `ed_scan (2401..2415)`: finds nonzero count `nz_cnt`, argmin index `min_p`, and `min_abs`. -/
private theorem ed_scan_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (u : Nat → Int)
    (hu_b : ∀ t < DBKZ_K, (u t).natAbs < 2 ^ 62) :
    ∀ (rem j nz_cnt min_p min_abs : Nat) (s : State),
      j + rem = DBKZ_K →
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
      s.getReg .x11 = BitVec.ofNat 64 DBKZ_K →
      s.getReg .x28 = BitVec.ofNat 64 j →
      s.getReg .x13 = BitVec.ofNat 64 nz_cnt →
      s.getReg .x14 = BitVec.ofNat 64 min_p →
      s.getReg .x15 = BitVec.ofNat 64 min_abs →
      (∀ t < DBKZ_K, rdW s (dlay.uAddr t) = BitVec.ofInt 64 (u t)) →
      ∃ (sf : State) (nz' mp' ma' : Nat),
        GuardedRunsLe regions s sf (1 + 15 * rem) (1 + 15 * rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_scan_done) ∧
        sf.mem = s.mem ∧
        FPRegs dlay.toFPLayout sf ∧
        sf.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
        sf.getReg .x13 = BitVec.ofNat 64 nz' ∧
        sf.getReg .x14 = BitVec.ofNat 64 mp' ∧
        sf.getReg .x15 = BitVec.ofNat 64 ma' ∧
        nz' ≤ DBKZ_K ∧
        (nz' = 0 → ∀ t < DBKZ_K, u t = 0) ∧
        (0 < nz' → mp' < DBKZ_K ∧ u mp' ≠ 0 ∧ ma' = (u mp').natAbs ∧
          ∀ t < DBKZ_K, u t ≠ 0 → ma' ≤ (u t).natAbs) ∧
        (nz' = 1 → ∀ t < DBKZ_K, u t ≠ 0 → t = mp') ∧
        (1 < nz' → ∃ t1 < DBKZ_K, ∃ t2 < DBKZ_K, t1 ≠ t2 ∧ u t1 ≠ 0 ∧ u t2 ≠ 0) := by
  have hK_lt : DBKZ_K < 2048 := by
    have := dlay.hKN
    have : FP_N < 2048 := by decide
    omega
  intro rem
  induction rem with
  | zero =>
    intro j nz_cnt min_p min_abs s hj hnz_le hnz0 hnzp hnz1 hnz2 hpc hregs hx5 hx7 hx11 hx28 hx13 hx14 hx15 _
    have hge : ¬ BitVec.slt (s.getReg .x28) (s.getReg .x11) := by
      rw [hx28, hx11, bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (idx := 2401) (target := lbl_ed_scan_done)
      (by omega) hpc dec_2401 (Or.inl ⟨hge, pc_branch_fwd (off := 60) (by decide) (by simp [lbl_ed_scan_done])⟩)
    exact ⟨s1, nz_cnt, min_p, min_abs, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega),
      hpc1, hm1, FPRegs.of_sregs (fun r _ => hr1 r) hregs, (hr1 .x5).trans hx5,
      (hr1 .x13).trans hx13, (hr1 .x14).trans hx14, (hr1 .x15).trans hx15,
      by omega, fun h t ht => hnz0 h t (by omega),
      fun h => let ⟨h1, h2, h3, h4⟩ := hnzp h; ⟨by omega, h2, h3, fun t ht => h4 t (by omega)⟩,
      fun h t ht => hnz1 h t (by omega),
      fun h => let ⟨t1, ht1, t2, ht2, hne, hu1, hu2⟩ := hnz2 h; ⟨t1, by omega, t2, by omega, hne, hu1, hu2⟩⟩
  | succ rem' ih =>
    intro j nz_cnt min_p min_abs s hj hnz_le hnz0 hnzp hnz1 hnz2 hpc hregs hx5 hx7 hx11 hx28 hx13 hx14 hx15 hu_w
    have hjK : j < DBKZ_K := by omega
    have hlt_j : BitVec.slt (s.getReg .x28) (s.getReg .x11) = true := by
      rw [hx28, hx11, bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
    have huj_rd := dlay.uArr_ok.toRead.word hjK
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_bge_ex (idx := 2401) (target := 2402)
      (by omega) hpc dec_2401 (Or.inr ⟨hlt_j, rfl⟩)
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_slli3_nat_ex (idx := 2402) (by omega) hpc1 dec_2402
      ((hr1 .x28).trans hx28) (by omega) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx30_3, hr3⟩ := step_add_nat_ex (idx := 2403) (by omega) hpc2 dec_2403
      ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)) hx29_2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx31_4, hr4⟩ := step_ld_ex (idx := 2404) (addr := dlay.uAddr j)
      (by omega) hpc3 dec_2404 (by rw [hx30_3, sext12_zero, BitVec.add_zero]; rfl)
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
        sn.getReg .x11 = BitVec.ofNat 64 DBKZ_K ∧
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
        obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_beq_ex (idx := 2405) (target := lbl_ed_scan_next)
          (by omega) hpc4 dec_2405 (Or.inl ⟨hx31_z, pc_branch_fwd (off := 36) (by decide) (by simp [lbl_ed_scan_next])⟩)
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
        obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_beq_ex (idx := 2405) (target := 2406)
          (by omega) hpc4 dec_2405 (Or.inr ⟨hx31_nz, rfl⟩)
        obtain ⟨s6, r6, hpc6, hm6, hx16_6, hr6⟩ := step_mv_bv_ex (idx := 2406) (by omega) hpc5 dec_2406
          ((hr5 .x31).trans hx31_4_eq) (by decide)
        -- 2407..2408 -> 2409: x16 := |u j|
        have habs_j : ∃ s7 : State, GuardedRunsLe regions s6 s7 2 2 ∧
            s7.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_sabs) ∧ s7.mem = s6.mem ∧
            s7.getReg .x16 = BitVec.ofNat 64 (u j).natAbs ∧
            (∀ reg, reg ≠ .x16 → s7.getReg reg = s6.getReg reg) := by
          have hslt_j : BitVec.slt (s6.getReg .x16) (s6.getReg .x0) = true ↔ u j < 0 := by
            rw [hx16_6, getReg_x0, BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, bv64_toInt_ofInt (by omega) (by omega)]
          by_cases hneg : u j < 0
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2407) (target := 2408)
              (by omega) hpc6 dec_2407 (Or.inr ⟨hslt_j.mpr hneg, rfl⟩)
            obtain ⟨sb, rb, hpcb, hmb, hx16b, hrb⟩ := step_neg_int_ex (idx := 2408) (x := u j)
              (by omega) hpca dec_2408 ((hra .x16).trans hx16_6) (by decide)
            have hnat : BitVec.ofInt 64 (-u j) = BitVec.ofNat 64 (u j).natAbs := by
              rw [show (-u j) = ((u j).natAbs : Int) by omega, bv64_ofInt_natCast]
            exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
              hpcb, hmb.trans hma, hx16b.trans hnat, fun reg hne => (hrb reg hne).trans (hra reg)⟩
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2407) (target := lbl_ed_sabs)
              (by omega) hpc6 dec_2407 (Or.inl ⟨fun h => hneg (hslt_j.mp h), pc_branch_fwd (off := 8) (by decide) (by simp [lbl_ed_sabs])⟩)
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
            sm.getReg .x11 = BitVec.ofNat 64 DBKZ_K →
            sm.getReg .x28 = BitVec.ofNat 64 j →
            sm.getReg .x13 = BitVec.ofNat 64 nz_cnt →
            sm.getReg .x16 = BitVec.ofNat 64 (u j).natAbs →
            ∃ sn : State, GuardedRunsLe regions sm sn 3 3 ∧
              sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_scan_next) ∧ sn.mem = s4.mem ∧
              FPRegs dlay.toFPLayout sn ∧
              sn.getReg .x5 = BitVec.ofNat 64 dlay.db ∧ sn.getReg .x7 = BitVec.ofNat 64 dlay.uBase ∧
              sn.getReg .x11 = BitVec.ofNat 64 DBKZ_K ∧ sn.getReg .x28 = BitVec.ofNat 64 j ∧
              sn.getReg .x13 = BitVec.ofNat 64 (nz_cnt + 1) ∧
              sn.getReg .x14 = BitVec.ofNat 64 j ∧ sn.getReg .x15 = BitVec.ofNat 64 (u j).natAbs := by
          intro sm _ hpc_m hmm hregm hm5 hm7' hm11 hm28 hm13 hm16
          obtain ⟨sa, ra, hpca, hma, hx14a, hra⟩ := step_mv_bv_ex (idx := 2411) (by omega) hpc_m dec_2411 hm28 (by decide)
          obtain ⟨sb, rb, hpcb, hmb, hx15b, hrb⟩ := step_mv_bv_ex (idx := 2412) (by omega) hpca dec_2412
            ((hra .x16 (by decide)).trans hm16) (by decide)
          obtain ⟨sc, rc, hpcc, hmc, hx13c, hrc⟩ := step_addi_nat_ex (idx := 2413) (off := 1) (by omega) hpcb dec_2413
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
          obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_beq_ex (idx := 2409) (target := lbl_ed_set_min)
            (by omega) hpc7 dec_2409 (Or.inl ⟨hx13_z, pc_branch_fwd (off := 8) (by decide) (by simp [lbl_ed_set_min])⟩)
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
          obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_beq_ex (idx := 2409) (target := 2410)
            (by omega) hpc7 dec_2409 (Or.inr ⟨hx13_nz, rfl⟩)
          have hslt_min : BitVec.slt (s8.getReg .x16) (s8.getReg .x15) = true ↔ (u j).natAbs < min_abs := by
            rw [hr8 .x16, hx16_7, hr8 .x15, hma_eq7, bv64_slt_of_nat_lt63 (by omega) (by omega)]
          by_cases hlt_m : (u j).natAbs < min_abs
          · obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_bge_ex (idx := 2410) (target := lbl_ed_set_min)
              (by omega) hpc8 dec_2410 (Or.inr ⟨hslt_min.mpr hlt_m, rfl⟩)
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
          · obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_bge_ex (idx := 2410) (target := lbl_ed_cnt_only)
              (by omega) hpc8 dec_2410 (Or.inl ⟨fun h => hlt_m (hslt_min.mp h), pc_branch_fwd (off := 12) (by decide) (by simp [lbl_ed_cnt_only])⟩)
            obtain ⟨s10, r10, hpc10, hm10, hx13_10, hr10⟩ := step_addi_nat_ex (idx := 2413) (off := 1)
              (by omega) hpc9 dec_2413 ((hr9 .x13).trans ((hr8 .x13).trans hnz_eq7)) (by decide) rfl (by decide)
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
    obtain ⟨s11, r11, hpc11, hm11, hx28_11, hr11⟩ := step_addi_nat_ex (idx := 2414) (off := 1)
      (by omega) hpcn dec_2414 h28n (by decide) rfl (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hr12⟩ := step_j_ex (idx := 2415) (target := lbl_ed_scan)
      (by omega) hpc11 dec_2415 (pc_jal_bwd (off := 2097096) (by decide) (by decide) (by omega) (by simp [lbl_ed_scan]))
    have hm12s : s12.mem = s.mem := hm12.trans (hm11.trans (hmn.trans hm4s))
    obtain ⟨sf, nz', mp', ma', rf, hpcf, hmf, hregsf, h5f, h13f, h14f, h15f, hle', h0', hp', h1', h2'⟩ :=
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
      hpcf, hmf.trans hm12s, hregsf, h5f, h13f, h14f, h15f, hle', h0', hp', h1', h2'⟩

set_option maxHeartbeats 800000 in
/-- Reduction round loop `ed_red_lp (2427..2483)` for fixed pivot `p < DBKZ_K` with `u p ≠ 0`. -/
private theorem ed_red_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {a p U0 M0 : Nat} (y : Fin k → ℝ)
    (haK : a + DBKZ_K ≤ k) (hpK : p < DBKZ_K)
    (hLB_pos : 0 < FP_L_B) (hLB_le_W : FP_L_B ≤ FP_L_W) (hLB_lt : 8 * FP_L_B < 2048)
    (hLmu_lt : 8 * FP_L_MU < 2048) (hMult_lt : 2 * DBKZ_K + 3 < 2048) (hConst_lt : 8 * (16 + 4 * DBKZ_K) < 2048)
    (hU0_lt : U0 < 2 ^ 61)
    (hfit_3UM : (3 * U0 * M0 : Int) < 2 ^ (64 * FP_L_B - 1)) :
    ∀ (rem i : Nat) (u : Nat → Int) (B : Nat → Nat → Int) (s : State),
      i + rem = DBKZ_K →
      u p ≠ 0 →
      (∀ t < DBKZ_K, (u t).natAbs ≤ U0) →
      (∀ t < i, t ≠ p → 2 * (u t).natAbs ≤ (u p).natAbs) →
      rowMax k B (a + p) ≤ M0 →
      (∀ t, i ≤ t → t < DBKZ_K → rowMax k B (a + t) ≤ M0) →
      (∀ t < i, (u p).natAbs * rowMax k B (a + t) ≤ 3 * U0 * M0) →
      (∀ t < DBKZ_K, dualDot y B (a + t) = (u t : ℝ)) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_red_lp) →
      FPRegs dlay.toFPLayout s →
      DBKZPtrs dlay s →
      rdW s (dlay.db + 24) = BitVec.ofNat 64 a →
      rdW s (dlay.db + 40) = BitVec.ofNat 64 i →
      rdW s (dlay.db + 48) = BitVec.ofNat 64 p →
      (∀ t < DBKZ_K, rdW s (dlay.uAddr t) = BitVec.ofInt 64 (u t)) →
      (∀ row < k, ∀ c < k, getS s (dlay.bAddr row c) FP_L_B = B row c) →
      ∃ (sf : State) (u' : Nat → Int) (B' : Nat → Nat → Int),
        GuardedRunsLe regions s sf (16 + rem * cyEuclidDualRedStep k) (16 + rem * cyEuclidDualRedStep k) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_rnd_lp) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (PrimalEuclidMod dlay a DBKZ_K) ∧
        SameRowBlock a DBKZ_K (toFinRow k B) (toFinRow k B') ∧
        u' p = u p ∧
        (∀ t < DBKZ_K, t ≠ p → 2 * (u' t).natAbs ≤ (u p).natAbs) ∧
        (u p).natAbs * blockMax k a B' ≤ 3 * U0 * M0 ∧
        (∀ t < DBKZ_K, dualDot y B' (a + t) = (u' t : ℝ)) ∧
        (∀ t < DBKZ_K, rdW sf (dlay.uAddr t) = BitVec.ofInt 64 (u' t)) ∧
        (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B' row c) ∧
        rdW sf (dlay.db + 0) = rdW s (dlay.db + 0) ∧
        rdW sf (dlay.db + 24) = BitVec.ofNat 64 a := by
  have hN_lt : FP_N < 2 ^ 20 := by decide
  have hK_lt : DBKZ_K < 2048 := by
    have := dlay.hKN
    have : FP_N < 2048 := by decide
    omega
  have hdb_lt := dlay.db_lt_pow64
  have hu_lt64 : dlay.uBase + 8 * DBKZ_K < 2 ^ 64 := by
    have := dlay.hdbkz_lt; unfold dbkzExtraWords at this; simp only [DBKZLayout.uBase, DBKZLayout.db]; omega
  have hdb3 := dlay.dbHdr_ok.toRead.word (show 3 < 24 by decide)
  have hdb5 := dlay.dbHdr_ok.word (show 5 < 24 by decide)
  have hdb5_rd := dlay.dbHdr_ok.toRead.word (show 5 < 24 by decide)
  have hdb6_rd := dlay.dbHdr_ok.toRead.word (show 6 < 24 by decide)
  have hdb8_rd := dlay.dbHdr_ok.toRead.word (show 8 < 24 by decide)
  have hup_rd := dlay.uArr_ok.toRead.word hpK
  have hdisj_db_w : ∀ off < 192, ¬ PrimalWMod dlay a DBKZ_K (dlay.db + off) := fun off hoff hm => by
    have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
    have hstr_k : (a + DBKZ_K) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ haK
    unfold PrimalWMod InRange at hm
    simp only [DBKZLayout.uBase, DBKZLayout.db, EnumLayout.eb, FPLayout.sbEnd,
      FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase,
      FPLayout.slot, FPLayout.tb] at he hs hm
    rcases hm with h|h|h|h|h <;> omega
  have hdisj_b_u : ∀ row < k, ∀ c < k, ∀ j < FP_L_B, ∀ t < DBKZ_K,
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
      DBKZLayout.db, DBKZLayout.uAddr, DBKZLayout.uBase] at h1 h2 ⊢
    omega
  intro rem
  induction rem with
  | zero =>
    intro i u B s hi hup_nz hu_le hred_lo hMp hMhi hMlo hdot hpc hregs hptrs ha_w hi_w hp_w hu_w hB
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_calc_db_ex (dlay := dlay) (idx := 2427)
      (by omega) hN_lt hLmu_lt hMult_lt hConst_lt (by decide) (by decide) (by decide) hpc hregs
      dec_2427 dec_2428 dec_2429 dec_2430 dec_2431 dec_2432 dec_2433 dec_2434 dec_2435 dec_2436
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2437) (addr := dlay.db + 40)
      (by omega) hpc1 dec_2437
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_li_nat_ex (idx := 2438) (rd_nat := DBKZ_K)
      (by omega) hpc2 dec_2438 (by decide) (by decide) hK_lt
    have hge : ¬ BitVec.slt (s3.getReg .x28) (s3.getReg .x11) := by
      rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, hi_w, hx11_3,
          bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (idx := 2439) (target := lbl_ed_rnd_lp)
      (by omega) hpc3 dec_2439 (Or.inl ⟨hge, by
        apply BitVec.eq_of_toNat_eq
        have hmsb : (BitVec.ofNat 13 (8192 - 216)).msb = true := by decide
        have hse : (signExtend13 (7976 : BitVec 13)).toNat = 2 ^ 64 - 216 := by decide
        rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by simp [lbl_ed_rnd_lp]), hse]
        simp [lbl_ed_rnd_lp]⟩)
    have hm4s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hbm : (u p).natAbs * blockMax k a B ≤ 3 * U0 * M0 := by
      unfold blockMax
      obtain ⟨t, ht, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range DBKZ_K)
        ⟨0, Finset.mem_range.mpr (by have := dlay.hK2; omega)⟩ (fun t => rowMax k B (a + t))
      rw [hmax]; exact hMlo t (by have := Finset.mem_range.mp ht; omega)
    have r_all : GuardedRunsLe regions s s4 16 16 :=
      (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega)
    exact ⟨s4, u, B, r_all.mono (by omega) (by omega), hpc4,
      FPRegs.of_sregs (fun reg hreg => by
        have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x11 ∧ reg ≠ .x28 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr4 reg).trans ((hr3 reg hne_r.2.2.1).trans ((hr2 reg hne_r.2.2.2).trans (hr1 reg hne_r.1 hne_r.2.1)))) hregs,
      MemExcept.of_mem_eq hm4s _, sameRowBlock_refl _, rfl,
      fun t ht hne => hred_lo t (by omega) hne, hbm, hdot,
      fun t ht => (rdW_of_mem_eq hm4s _).trans (hu_w t ht),
      fun row hrow c hc => (getS_of_mem_eq hm4s _ _).trans (hB row hrow c hc),
      rdW_of_mem_eq hm4s _, (rdW_of_mem_eq hm4s _).trans ha_w⟩
  | succ rem' ih =>
    intro i u B s hi hup_nz hu_le hred_lo hMp hMhi hMlo hdot hpc hregs hptrs ha_w hi_w hp_w hu_w hB
    have hiK : i < DBKZ_K := by omega
    have hui_ok := dlay.uArr_ok.word hiK
    have hui_rd := dlay.uArr_ok.toRead.word hiK
    -- 2427..2440: calc_db, i < K, load p
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_calc_db_ex (dlay := dlay) (idx := 2427)
      (by omega) hN_lt hLmu_lt hMult_lt hConst_lt (by decide) (by decide) (by decide) hpc hregs
      dec_2427 dec_2428 dec_2429 dec_2430 dec_2431 dec_2432 dec_2433 dec_2434 dec_2435 dec_2436
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2437) (addr := dlay.db + 40)
      (by omega) hpc1 dec_2437
      (by rw [hx5_1, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_li_nat_ex (idx := 2438) (rd_nat := DBKZ_K)
      (by omega) hpc2 dec_2438 (by decide) (by decide) hK_lt
    have hlt_i : BitVec.slt (s3.getReg .x28) (s3.getReg .x11) = true := by
      rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, hi_w, hx11_3,
          bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (idx := 2439) (target := 2440)
      (by omega) hpc3 dec_2439 (Or.inr ⟨hlt_i, rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx14_5, hr5⟩ := step_ld_ex (idx := 2440) (addr := dlay.db + 48)
      (by omega) hpc4 dec_2440
      (by rw [hr4 .x5, hr3 .x5 (by decide), hr2 .x5 (by decide), hx5_1,
              show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      hdb6_rd.1 hdb6_rd.2.1 hdb6_rd.2.2 (by decide)
    have hm5s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x11 ∧ reg ≠ .x14 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 reg hne_r.2.2.2.1).trans ((hr4 reg).trans ((hr3 reg hne_r.2.2.1).trans
        ((hr2 reg hne_r.2.2.2.2).trans (hr1 reg hne_r.1 hne_r.2.1))))) hregs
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
        MemExcept s5 sn (PrimalWMod dlay a DBKZ_K) ∧
        SameRowBlock a DBKZ_K (toFinRow k B) (toFinRow k B1) ∧
        u1 p = u p ∧
        (∀ t < DBKZ_K, (u1 t).natAbs ≤ U0) ∧
        (∀ t < i + 1, t ≠ p → 2 * (u1 t).natAbs ≤ (u p).natAbs) ∧
        rowMax k B1 (a + p) ≤ M0 ∧
        (∀ t, i + 1 ≤ t → t < DBKZ_K → rowMax k B1 (a + t) ≤ M0) ∧
        (∀ t < i + 1, (u p).natAbs * rowMax k B1 (a + t) ≤ 3 * U0 * M0) ∧
        (∀ t < DBKZ_K, dualDot y B1 (a + t) = (u1 t : ℝ)) ∧
        (∀ t < DBKZ_K, rdW sn (dlay.uAddr t) = BitVec.ofInt 64 (u1 t)) ∧
        (∀ row < k, ∀ c < k, getS sn (dlay.bAddr row c) FP_L_B = B1 row c) := by
      have hskip : (i = p ∨ u i = 0) →
          ∃ sn : State, GuardedRunsLe regions s5 sn 6 6 ∧
            sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_red_next) ∧
            sn.mem = s5.mem ∧ FPRegs dlay.toFPLayout sn := by
        intro hcond
        by_cases hip : i = p
        · have heq : s5.getReg .x28 = s5.getReg .x14 := by rw [hx28_5, hx14_5_eq, hip]
          obtain ⟨sa, ra, hpca, hma, hra⟩ := step_beq_ex (idx := 2441) (target := lbl_ed_red_next)
            (by omega) hpc5 dec_2441 (Or.inl ⟨heq, pc_branch_fwd (off := 116) (by decide) (by simp [lbl_ed_red_next])⟩)
          exact ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca, hma,
            FPRegs.of_sregs (fun r _ => hra r) hregs5⟩
        · have hui0 : u i = 0 := hcond.resolve_left hip
          have hne_ip : s5.getReg .x28 ≠ s5.getReg .x14 := by
            rw [hx28_5, hx14_5_eq]; intro hc
            have htn := congrArg BitVec.toNat hc
            rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at htn; exact hip htn
          obtain ⟨sa, ra, hpca, hma, hra⟩ := step_beq_ex (idx := 2441) (target := 2442)
            (by omega) hpc5 dec_2441 (Or.inr ⟨hne_ip, rfl⟩)
          obtain ⟨sb, rb, hpcb, hmb, hx7b, hrb⟩ := step_ld_ex (idx := 2442) (addr := dlay.db + 64)
            (by omega) hpca dec_2442
            (by rw [hra .x5, hx5_5, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
            hdb8_rd.1 hdb8_rd.2.1 hdb8_rd.2.2 (by decide)
          obtain ⟨sc, rc, hpcc, hmc, hx29c, hrc⟩ := step_slli3_nat_ex (idx := 2443) (by omega) hpcb dec_2443
            ((hrb .x28 (by decide)).trans ((hra .x28).trans hx28_5)) (by omega) (by decide)
          obtain ⟨sd, rd, hpcd, hmd, hx30d, hrd⟩ := step_add_nat_ex (idx := 2444) (by omega) hpcc dec_2444
            (by rw [hrc .x7 (by decide), hx7b, rdW_of_mem_eq (hma.trans hm5s), hptrs.hpu]) hx29c (by decide)
          obtain ⟨se, re, hpce, hme, hx31e, hre⟩ := step_ld_ex (idx := 2445) (addr := dlay.uAddr i)
            (by omega) hpcd dec_2445 (by rw [hx30d, sext12_zero, BitVec.add_zero]; rfl)
            hui_rd.1 hui_rd.2.1 hui_rd.2.2 (by decide)
          have hme5 : se.mem = s5.mem := hme.trans (hmd.trans (hmc.trans (hmb.trans hma)))
          have hx31z : se.getReg .x31 = se.getReg .x0 := by
            rw [hx31e, rdW_of_mem_eq (hmd.trans (hmc.trans (hmb.trans (hma.trans hm5s)))), hu_w i hiK, hui0, getReg_x0]; rfl
          obtain ⟨sf0, rf0, hpcf0, hmf0, hrf0⟩ := step_beq_ex (idx := 2446) (target := lbl_ed_red_next)
            (by omega) hpce dec_2446 (Or.inl ⟨hx31z, pc_branch_fwd (off := 96) (by decide) (by simp [lbl_ed_red_next])⟩)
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
          sameRowBlock_refl _, rfl, hu_le, fun t ht hne => ?_, hMp,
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
        obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_beq_ex (idx := 2441) (target := 2442)
          (by omega) hpc5 dec_2441 (Or.inr ⟨hne_ip, rfl⟩)
        obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_ld_ex (idx := 2442) (addr := dlay.db + 64)
          (by omega) hpc6 dec_2442
          (by rw [hr6 .x5, hx5_5, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
          hdb8_rd.1 hdb8_rd.2.1 hdb8_rd.2.2 (by decide)
        obtain ⟨s8, r8, hpc8, hm8, hx29_8, hr8⟩ := step_slli3_nat_ex (idx := 2443) (by omega) hpc7 dec_2443
          ((hr7 .x28 (by decide)).trans ((hr6 .x28).trans hx28_5)) (by omega) (by decide)
        obtain ⟨s9, r9, hpc9, hm9, hx30_9, hr9⟩ := step_add_nat_ex (idx := 2444) (by omega) hpc8 dec_2444
          (by rw [hr8 .x7 (by decide), hx7_7, rdW_of_mem_eq (hm6.trans hm5s), hptrs.hpu]) hx29_8 (by decide)
        obtain ⟨s10, r10, hpc10, hm10, hx31_10, hr10⟩ := step_ld_ex (idx := 2445) (addr := dlay.uAddr i)
          (by omega) hpc9 dec_2445 (by rw [hx30_9, sext12_zero, BitVec.add_zero]; rfl)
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
        obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_beq_ex (idx := 2446) (target := 2447)
          (by omega) hpc10 dec_2446 (Or.inr ⟨hx31_nz, rfl⟩)
        obtain ⟨s12, r12, hpc12, hm12, hx29_12, hr12⟩ := step_slli3_nat_ex (idx := 2447) (by omega) hpc11 dec_2447
          ((hr11 .x14).trans ((hr10 .x14 (by decide)).trans ((hr9 .x14 (by decide)).trans
            ((hr8 .x14 (by decide)).trans ((hr7 .x14 (by decide)).trans ((hr6 .x14).trans hx14_5_eq))))))
          (by omega) (by decide)
        obtain ⟨s13, r13, hpc13, hm13, hx15_13, hr13⟩ := step_add_nat_ex (idx := 2448) (by omega) hpc12 dec_2448
          ((hr12 .x7 (by decide)).trans ((hr11 .x7).trans ((hr10 .x7 (by decide)).trans ((hr9 .x7 (by decide)).trans
            ((hr8 .x7 (by decide)).trans (by rw [hx7_7, rdW_of_mem_eq (hm6.trans hm5s), hptrs.hpu]))))))
          hx29_12 (by decide)
        obtain ⟨s14, r14, hpc14, hm14, hx29_14, hr14⟩ := step_ld_ex (idx := 2449) (addr := dlay.uAddr p)
          (by omega) hpc13 dec_2449 (by rw [hx15_13, sext12_zero, BitVec.add_zero]; rfl)
          hup_rd.1 hup_rd.2.1 hup_rd.2.2 (by decide)
        have hm14_5 : s14.mem = s5.mem := hm14.trans (hm13.trans (hm12.trans (hm11.trans hm10_5)))
        have hx29_14_eq : s14.getReg .x29 = BitVec.ofInt 64 (u p) := by
          rw [hx29_14, rdW_of_mem_eq (hm13.trans (hm12.trans (hm11.trans (hm10_5.trans hm5s)))), hu_w p hpK]
        -- 2450..2455: x13 := |up|, x16 := |ui|
        obtain ⟨s15, r15, hpc15, hm15, hx13_15, hr15⟩ := step_mv_bv_ex (idx := 2450) (by omega) hpc14 dec_2450
          hx29_14_eq (by decide)
        have habs_p : ∃ s16 : State, GuardedRunsLe regions s15 s16 2 2 ∧
            s16.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_abs1) ∧ s16.mem = s15.mem ∧
            s16.getReg .x13 = BitVec.ofNat 64 (u p).natAbs ∧
            (∀ reg, reg ≠ .x13 → s16.getReg reg = s15.getReg reg) := by
          have hslt_p : BitVec.slt (s15.getReg .x13) (s15.getReg .x0) = true ↔ u p < 0 := by
            rw [hx13_15, getReg_x0, BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, bv64_toInt_ofInt (by omega) (by omega)]
          by_cases hneg : u p < 0
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2451) (target := 2452)
              (by omega) hpc15 dec_2451 (Or.inr ⟨hslt_p.mpr hneg, rfl⟩)
            obtain ⟨sb, rb, hpcb, hmb, hx13b, hrb⟩ := step_neg_int_ex (idx := 2452) (x := u p)
              (by omega) hpca dec_2452 ((hra .x13).trans hx13_15) (by decide)
            have hnat : BitVec.ofInt 64 (-u p) = BitVec.ofNat 64 (u p).natAbs := by
              rw [show (-u p) = ((u p).natAbs : Int) by omega, bv64_ofInt_natCast]
            exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
              hpcb, hmb.trans hma, hx13b.trans hnat, fun reg hne => (hrb reg hne).trans (hra reg)⟩
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2451) (target := lbl_ed_abs1)
              (by omega) hpc15 dec_2451 (Or.inl ⟨fun h => hneg (hslt_p.mp h), pc_branch_fwd (off := 8) (by decide) (by simp [lbl_ed_abs1])⟩)
            have hnat : BitVec.ofInt 64 (u p) = BitVec.ofNat 64 (u p).natAbs := by
              conv_lhs => rw [show u p = ((u p).natAbs : Int) by omega]
              rw [bv64_ofInt_natCast]
            exact ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca, hma,
              (hra .x13).trans (hx13_15.trans hnat), fun reg _ => hra reg⟩
        obtain ⟨s16, r16, hpc16, hm16, hx13_16, hr16⟩ := habs_p
        obtain ⟨s17, r17, hpc17, hm17, hx16_17, hr17⟩ := step_mv_bv_ex (idx := 2453) (by omega) hpc16 dec_2453
          ((hr16 .x31 (by decide)).trans ((hr15 .x31 (by decide)).trans ((hr14 .x31 (by decide)).trans
            ((hr13 .x31 (by decide)).trans ((hr12 .x31 (by decide)).trans ((hr11 .x31).trans hx31_10_eq)))))) (by decide)
        have habs_i : ∃ s18 : State, GuardedRunsLe regions s17 s18 2 2 ∧
            s18.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_abs2) ∧ s18.mem = s17.mem ∧
            s18.getReg .x16 = BitVec.ofNat 64 (u i).natAbs ∧
            (∀ reg, reg ≠ .x16 → s18.getReg reg = s17.getReg reg) := by
          have hslt_i' : BitVec.slt (s17.getReg .x16) (s17.getReg .x0) = true ↔ u i < 0 := by
            rw [hx16_17, getReg_x0, BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, bv64_toInt_ofInt (by omega) (by omega)]
          by_cases hneg : u i < 0
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2454) (target := 2455)
              (by omega) hpc17 dec_2454 (Or.inr ⟨hslt_i'.mpr hneg, rfl⟩)
            obtain ⟨sb, rb, hpcb, hmb, hx16b, hrb⟩ := step_neg_int_ex (idx := 2455) (x := u i)
              (by omega) hpca dec_2455 ((hra .x16).trans hx16_17) (by decide)
            have hnat : BitVec.ofInt 64 (-u i) = BitVec.ofNat 64 (u i).natAbs := by
              rw [show (-u i) = ((u i).natAbs : Int) by omega, bv64_ofInt_natCast]
            exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
              hpcb, hmb.trans hma, hx16b.trans hnat, fun reg hne => (hrb reg hne).trans (hra reg)⟩
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2454) (target := lbl_ed_abs2)
              (by omega) hpc17 dec_2454 (Or.inl ⟨fun h => hneg (hslt_i'.mp h), pc_branch_fwd (off := 8) (by decide) (by simp [lbl_ed_abs2])⟩)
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
        obtain ⟨s19, r19, hpc19, hm19, hx15_19, hr19⟩ := step_srli1_nat_ex (idx := 2456) (by omega) hpc18 dec_2456
          ((hr18 .x13 (by decide)).trans ((hr17 .x13 (by decide)).trans hx13_16)) (by omega) (by decide)
        obtain ⟨s20, r20, hpc20, hm20, hx16_20, hr20⟩ := step_add_nat_ex (idx := 2457) (by omega) hpc19 dec_2457
          ((hr19 .x16 (by decide)).trans hx16_18) hx15_19 (by decide)
        obtain ⟨s21, r21, hpc21, hm21, hx12_21, hr21⟩ := step_divu_nat_ex (idx := 2458) (by omega) hpc20 dec_2458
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
        obtain ⟨s22, r22, hpc22, hm22, hx15_22, hr22⟩ := step_xor_ex (idx := 2459) (by omega) hpc21 dec_2459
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
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2460) (target := 2461)
              (by omega) hpc22 dec_2460 (Or.inr ⟨hslt_xor.mpr hneg_s, rfl⟩)
            obtain ⟨sb, rb, hpcb, hmb, hx12b, hrb⟩ := step_neg_int_ex (idx := 2461)
              (x := (((u i).natAbs + (u p).natAbs / 2) / (u p).natAbs : Nat))
              (by omega) hpca dec_2461 ((hra .x12).trans hx12_22) (by decide)
            have hqv_eq : qv = -((((u i).natAbs + (u p).natAbs / 2) / (u p).natAbs : Nat) : Int) := by
              simp only [qv, balancedQ, if_pos hneg_s]
            exact ⟨sb, ((GuardedRunsLe.of_exact ra).thenDo (GuardedRunsLe.of_exact rb)).mono (by omega) (by omega),
              hpcb, hmb.trans hma, hx12b.trans (by rw [hqv_eq]), fun reg hne => (hrb reg hne).trans (hra reg)⟩
          · obtain ⟨sa, ra, hpca, hma, hra⟩ := step_bge_ex (idx := 2460) (target := lbl_ed_q_pos)
              (by omega) hpc22 dec_2460 (Or.inl ⟨fun h => hneg_s (hslt_xor.mp h), pc_branch_fwd (off := 8) (by decide) (by simp [lbl_ed_q_pos])⟩)
            have hqv_eq : qv = ((((u i).natAbs + (u p).natAbs / 2) / (u p).natAbs : Nat) : Int) := by
              simp only [qv, balancedQ, if_neg hneg_s]
            exact ⟨sa, (GuardedRunsLe.of_exact ra).mono (by omega) (by omega), hpca, hma,
              (hra .x12).trans (hx12_22.trans (by rw [hqv_eq])), fun reg _ => hra reg⟩
        obtain ⟨s23, r23, hpc23, hm23, hx12_23, hr23⟩ := hq_sign
        -- 2462..2469: u[i] := urem, call db_row_addmul(a+i, a+p, -qv)
        obtain ⟨s24, r24, hpc24, hm24, hx15_24, hr24⟩ := step_mul_int_ex (idx := 2462) (by omega) hpc23 dec_2462
          hx12_23 ((hr23 .x29 (by decide)).trans ((hr22 .x29 (by decide)).trans hx29_21)) (by decide)
        obtain ⟨s25, r25, hpc25, hm25, hx31_25, hr25⟩ := step_sub_int_ex (idx := 2463) (by omega) hpc24 dec_2463
          ((hr24 .x31 (by decide)).trans ((hr23 .x31 (by decide)).trans ((hr22 .x31 (by decide)).trans hx31_21)))
          hx15_24 (by decide)
        obtain ⟨s26, r26, hpc26, hsd26_eq, hsd26_ne, hr26⟩ := step_sd_ex (idx := 2464) (addr := dlay.uAddr i)
          (by omega) hpc25 dec_2464
          (by rw [hr25 .x30 (by decide), hr24 .x30 (by decide), hr23 .x30 (by decide), hr22 .x30 (by decide),
                  hx30_21, sext12_zero, BitVec.add_zero]) hui_ok.1 hui_ok.2.1 hui_ok.2.2
        obtain ⟨s27, r27, hpc27, hm27, hx12_27, hr27⟩ := step_neg_int_ex (idx := 2465) (x := qv)
          (by omega) hpc26 dec_2465
          ((hr26 .x12).trans ((hr25 .x12 (by decide)).trans ((hr24 .x12 (by decide)).trans hx12_23))) (by decide)
        have hm25_5 : s25.mem = s5.mem :=
          hm25.trans (hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans
            (hm18.trans (hm17.trans (hm16.trans (hm15.trans hm14_5))))))))))
        obtain ⟨s28, r28, hpc28, hm28, hx6_28, hr28⟩ := step_ld_ex (idx := 2466) (addr := dlay.db + 24)
          (by omega) hpc27 dec_2466
          (by rw [hr27 .x5 (by decide), hr26 .x5, hr25 .x5 (by decide), hr24 .x5 (by decide),
                  hr23 .x5 (by decide), hr22 .x5 (by decide),
                  hkeep21_5 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                  hx5_5, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
          hdb3.1 hdb3.2.1 hdb3.2.2 (by decide)
        obtain ⟨s29, r29, hpc29, hm29, hx10_29, hr29⟩ := step_add_nat_ex (idx := 2467) (by omega) hpc28 dec_2467
          (by rw [hx6_28, rdW_of_mem_eq hm27, hsd26_ne _ (by omega) (by simp only [DBKZLayout.uAddr, DBKZLayout.uBase]; omega),
                  rdW_of_mem_eq (hm25_5.trans hm5s), ha_w])
          ((hr28 .x28 (by decide)).trans ((hr27 .x28 (by decide)).trans ((hr26 .x28).trans ((hr25 .x28 (by decide)).trans
            ((hr24 .x28 (by decide)).trans ((hr23 .x28 (by decide)).trans ((hr22 .x28 (by decide)).trans
              ((hkeep21_5 .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28_5))))))))
          (by decide)
        obtain ⟨s30, r30, hpc30, hm30, hx11_30, hr30⟩ := step_add_nat_ex (idx := 2468) (by omega) hpc29 dec_2468
          (by rw [hr29 .x6 (by decide), hx6_28, rdW_of_mem_eq hm27,
                  hsd26_ne _ (by omega) (by simp only [DBKZLayout.uAddr, DBKZLayout.uBase]; omega),
                  rdW_of_mem_eq (hm25_5.trans hm5s), ha_w])
          ((hr29 .x14 (by decide)).trans ((hr28 .x14 (by decide)).trans ((hr27 .x14 (by decide)).trans ((hr26 .x14).trans
            ((hr25 .x14 (by decide)).trans ((hr24 .x14 (by decide)).trans ((hr23 .x14 (by decide)).trans ((hr22 .x14 (by decide)).trans
              ((hkeep21_5 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx14_5_eq)))))))))
          (by decide)
        obtain ⟨s31, r31, hpc31, hm31, hx1_31, hr31⟩ := step_jal_ex (idx := 2469) (target := lbl_db_row_addmul)
          (by omega) hpc30 dec_2469 (pc_jal_bwd (off := 2094620) (by decide) (by decide) (by omega) (by simp [lbl_db_row_addmul])) (by decide)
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
        have hmem_all : MemExcept s5 s32 (PrimalWMod dlay a DBKZ_K) := by
          refine (hmem_5_31.mono fun addr ha => by
            subst ha; unfold PrimalWMod InRange
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp only [DBKZLayout.uAddr]; omega,
              by simp only [DBKZLayout.uAddr]; omega⟩)))).trans (hmem32.mono fun addr ha => ?_)
          unfold AddmulMod InRange at ha; unfold PrimalWMod InRange
          have hge1 : a * dlay.bStride ≤ (a + i) * dlay.bStride := Nat.mul_le_mul_right _ (by omega)
          have hle1 : (a + i) * dlay.bStride + dlay.bStride ≤ (a + DBKZ_K) * dlay.bStride := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          rcases ha with h|h|h|h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        have hu32_eq : ∀ t < DBKZ_K, rdW s32 (dlay.uAddr t) = BitVec.ofInt 64 (u1 t) := fun t ht => by
          have hdisj_add : ¬ AddmulMod dlay.toFPLayout (a + i) (dlay.uAddr t) := by
            have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
            have hle1 : (a + i) * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            unfold AddmulMod InRange
            simp only [DBKZLayout.uAddr, DBKZLayout.uBase, DBKZLayout.db, EnumLayout.eb,
              FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
              FPLayout.dBase, FPLayout.btmpBase, FPLayout.slot, FPLayout.tb] at he hs ⊢
            rintro (h|h|h|h) <;> omega
          rw [hmem32 _ (by simp only [DBKZLayout.uAddr]; omega) hdisj_add,
              rdW_of_mem_eq (hm31.trans (hm30.trans (hm29.trans (hm28.trans hm27))))]
          simp only [u1]
          by_cases hti : t = i
          · rw [hti, if_pos rfl, hsd26_eq, hx31_25]
          · rw [if_neg hti, hsd26_ne _ (by simp only [DBKZLayout.uAddr]; omega) (by simp only [DBKZLayout.uAddr]; omega),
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
          sameRowBlock_addmul (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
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
    obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ := step_calc_db_ex (dlay := dlay) (idx := 2470)
      (by omega) hN_lt hLmu_lt hMult_lt hConst_lt (by decide) (by decide) (by decide) hpcn hregsn
      dec_2470 dec_2471 dec_2472 dec_2473 dec_2474 dec_2475 dec_2476 dec_2477 dec_2478 dec_2479
    obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := step_ld_ex (idx := 2480) (addr := dlay.db + 40)
      (by omega) hpc6 dec_2480
      (by rw [hx5_6, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5_rd.1 hdb5_rd.2.1 hdb5_rd.2.2 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := step_addi_nat_ex (idx := 2481) (off := 1)
      (by omega) hpc7 dec_2481
      (by rw [hx28_7, rdW_of_mem_eq hm6, hmemn _ (by omega) (hdisj_db_w 40 (by omega)),
              rdW_of_mem_eq hm5s, hi_w]) (by decide) rfl (by decide)
    obtain ⟨s9, r9, hpc9, hsd9_eq, hsd9_ne, hr9⟩ := step_sd_ex (idx := 2482) (addr := dlay.db + 40)
      (by omega) hpc8 dec_2482
      (by rw [hr8 .x5 (by decide), hr7 .x5 (by decide), hx5_6,
              show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
      hdb5.1 hdb5.2.1 hdb5.2.2
    obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_j_ex (idx := 2483) (target := lbl_ed_red_lp)
      (by omega) hpc9 dec_2483 (pc_jal_bwd (off := 2096928) (by decide) (by decide) (by omega) (by simp [lbl_ed_red_lp]))
    have hregs10 : FPRegs dlay.toFPLayout s10 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr10 reg).trans ((hr9 reg).trans ((hr8 reg hne_r.2.2).trans ((hr7 reg hne_r.2.2).trans
        (hr6 reg hne_r.1 hne_r.2.1))))) hregsn
    have hmem_n_10 : MemExcept sn s10 (fun addr => addr = dlay.db + 40) := fun addr ha hne => by
      rw [rdW_of_mem_eq hm10, hsd9_ne addr ha hne, rdW_of_mem_eq (hm8.trans (hm7.trans hm6))]
    have hmem_s_10 : MemExcept s s10 (PrimalEuclidMod dlay a DBKZ_K) :=
      (((MemExcept.of_mem_eq hm5s _).trans hmemn).mono fun _ h => Or.inl h).trans
        (hmem_n_10.mono fun addr ha => by subst ha; exact Or.inr (Or.inr ⟨by omega, by omega⟩))
    have hptrs10 : DBKZPtrs dlay s10 := {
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
    have hu10_w : ∀ t < DBKZ_K, rdW s10 (dlay.uAddr t) = BitVec.ofInt 64 (u1 t) := fun t ht =>
      (hmem_n_10 _ (by simp only [DBKZLayout.uAddr]; omega) (by simp only [DBKZLayout.uAddr, DBKZLayout.uBase]; omega)).trans (hu1w t ht)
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
            FPLayout.muRowBase, FPLayout.muBase, FPLayout.sbEnd, EnumLayout.eb, DBKZLayout.db] at he hs ⊢
          omega)).trans (hB1 row hrow c hc)
    obtain ⟨sf, u', B', rf, hpcf, hregsf, hmemf, hblkf, hup', hred', hbm', hdot', hu'w, hBf, hra_f, ha_f⟩ :=
      ih (i + 1) u1 B1 s10 (by omega) (by rw [hup1]; exact hup_nz) hu1_le
        (by rw [hup1]; exact hred1) hMp1 hMhi1 (by rw [hup1]; exact hMlo1) hdot1 hpc10 hregs10 hptrs10
        ((hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 24 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans ha_w)))
        (by rw [rdW_of_mem_eq hm10, hsd9_eq, hx28_8])
        ((hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 48 (by omega))).trans ((rdW_of_mem_eq hm5s _).trans hp_w)))
        hu10_w hB10
    have r_pre : GuardedRunsLe regions s s5 17 17 :=
      ((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).mono (by omega) (by omega)
    have r_post : GuardedRunsLe regions sn s10 17 17 :=
      ((((r6.thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
        (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).mono (by omega) (by omega)
    have hhra_eq : rdW sf (dlay.db + 0) = rdW s (dlay.db + 0) :=
      hra_f.trans ((hmem_n_10 _ (by omega) (by omega)).trans ((hmemn _ (by omega) (hdisj_db_w 0 (by omega))).trans (rdW_of_mem_eq hm5s _)))
    have hcy_step : (rem' + 1) * cyEuclidDualRedStep k =
        rem' * cyEuclidDualRedStep k + cyEuclidDualRedStep k := by ring
    exact ⟨sf, u', B', (((r_pre.thenDo rn).thenDo r_post).thenDo rf).mono
      (by rw [hcy_step]; unfold cyEuclidDualRedStep; omega) (by rw [hcy_step]; unfold cyEuclidDualRedStep; omega),
      hpcf, hregsf, hmem_s_10.trans hmemf, sameRowBlock_trans hblk1 hblkf, hup'.trans hup1,
      by rw [hup1] at hred'; exact hred', by rw [hup1] at hbm'; exact hbm',
      hdot', hu'w, hBf, hhra_eq, ha_f⟩

set_option maxHeartbeats 800000 in
/-- Outer Balanced Min-Pivot round loop `ed_rnd_lp (2385..2495)`. -/
private theorem ed_rnd_loop {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) {a Uinit Minit Bu ret : Nat} (y : Fin k → ℝ)
    (haK : a + DBKZ_K ≤ k)
    (hLB_pos : 0 < FP_L_B) (hLB_le_W : FP_L_B ≤ FP_L_W) (hLB_lt : 8 * FP_L_B < 2048)
    (hLmu_lt : 8 * FP_L_MU < 2048) (hMult_lt : 2 * DBKZ_K + 3 < 2048) (hConst_lt : 8 * (16 + 4 * DBKZ_K) < 2048)
    (hU_lt : Uinit < 2 ^ 61) (hU_Bu : Uinit < 2 ^ Bu)
    (hfit_final : ((3 ^ Bu * Uinit * Minit : Nat) : Int) < 2 ^ (64 * FP_L_B - 1))
    (hret : 4096 + 4 * ret < 2 ^ 64) :
    ∀ (fuel : Nat) (u : Nat → Int) (B : Nat → Nat → Int) (s : State),
      fuel ≤ Bu →
      (∃ t < DBKZ_K, u t ≠ 0) →
      uMax u ≤ Uinit →
      uMax u * blockMax k a B ≤ 3 ^ (Bu - fuel) * Uinit * Minit →
      ((∀ t1 < DBKZ_K, ∀ t2 < DBKZ_K, u t1 ≠ 0 → u t2 ≠ 0 → t1 = t2) ∨
        ∃ t < DBKZ_K, u t ≠ 0 ∧ (u t).natAbs < 2 ^ fuel) →
      (∀ t < DBKZ_K, dualDot y B (a + t) = (u t : ℝ)) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_rnd_lp) →
      FPRegs dlay.toFPLayout s →
      DBKZPtrs dlay s →
      rdW s (dlay.db + 0) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW s (dlay.db + 24) = BitVec.ofNat 64 a →
      (∀ t < DBKZ_K, rdW s (dlay.uAddr t) = BitVec.ofInt 64 (u t)) →
      (∀ row < k, ∀ c < k, getS s (dlay.bAddr row c) FP_L_B = B row c) →
      ∃ (sf : State) (g : Int) (B' : Nat → Nat → Int),
        GuardedRunsLe regions s sf
          (45 + 15 * DBKZ_K + cyDbRowSwap k + fuel * cyEuclidDualRound k)
          (45 + 15 * DBKZ_K + cyDbRowSwap k + fuel * cyEuclidDualRound k) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s sf (PrimalEuclidMod dlay a DBKZ_K) ∧
        SameRowBlock a DBKZ_K (toFinRow k B) (toFinRow k B') ∧
        g ≠ 0 ∧
        (∀ t < DBKZ_K - 1, dualDot y B' (a + t) = 0) ∧
        dualDot y B' (a + (DBKZ_K - 1)) = (g : ℝ) ∧
        blockMax k a B' ≤ 3 ^ Bu * Uinit * Minit ∧
        (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B' row c) := by
  have hN_lt : FP_N < 2 ^ 20 := by decide
  have hK2 := dlay.hK2
  have hK_lt : DBKZ_K < 2048 := by
    have := dlay.hKN
    have : FP_N < 2048 := by decide
    omega
  have hdb_lt := dlay.db_lt_pow64
  have hdb0_rd := dlay.dbHdr_ok.toRead.word (show 0 < 24 by decide)
  have hdb3_rd := dlay.dbHdr_ok.toRead.word (show 3 < 24 by decide)
  have hdb5 := dlay.dbHdr_ok.word (show 5 < 24 by decide)
  have hdb6 := dlay.dbHdr_ok.word (show 6 < 24 by decide)
  have hdb8_rd := dlay.dbHdr_ok.toRead.word (show 8 < 24 by decide)
  -- Shared exit helper from `ed_scan_done (2416)` when `nz' = 1`!
  have hed_exit_one : ∀ (u : Nat → Int) (B : Nat → Nat → Int) (mp' : Nat) (s8 : State),
      mp' < DBKZ_K → u mp' ≠ 0 →
      (∀ t < DBKZ_K, u t ≠ 0 → t = mp') →
      (∀ t < DBKZ_K, dualDot y B (a + t) = (u t : ℝ)) →
      blockMax k a B ≤ 3 ^ Bu * Uinit * Minit →
      s8.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_scan_done) →
      FPRegs dlay.toFPLayout s8 →
      s8.getReg .x5 = BitVec.ofNat 64 dlay.db →
      s8.getReg .x13 = BitVec.ofNat 64 1 →
      s8.getReg .x14 = BitVec.ofNat 64 mp' →
      rdW s8 (dlay.db + 0) = BitVec.ofNat 64 (4096 + 4 * ret) →
      rdW s8 (dlay.db + 24) = BitVec.ofNat 64 a →
      (∀ row < k, ∀ c < k, getS s8 (dlay.bAddr row c) FP_L_B = B row c) →
      ∃ (sf : State) (g : Int) (B' : Nat → Nat → Int),
        GuardedRunsLe regions s8 sf (25 + cyDbRowSwap k) (25 + cyDbRowSwap k) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        FPRegs dlay.toFPLayout sf ∧
        MemExcept s8 sf (PrimalEuclidMod dlay a DBKZ_K) ∧
        SameRowBlock a DBKZ_K (toFinRow k B) (toFinRow k B') ∧
        g ≠ 0 ∧
        (∀ t < DBKZ_K - 1, dualDot y B' (a + t) = 0) ∧
        dualDot y B' (a + (DBKZ_K - 1)) = (g : ℝ) ∧
        blockMax k a B' ≤ 3 ^ Bu * Uinit * Minit ∧
        (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B' row c) := by
    intro u B mp' s8 hmpK hmp_nz hmp_uniq hdot hbm hpc8 hregs8 hx5_8 hx13_8 hx14_8 hra_8 ha_8 hB8
    obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_li_nat_ex (idx := 2416) (rd_nat := 1)
      (by omega) hpc8 dec_2416 (by decide) rfl (by decide)
    have hnot_lt1 : ¬ BitVec.slt (s9.getReg .x6) (s9.getReg .x13) := by
      rw [hx6_9, hr9 .x13 (by decide), hx13_8, bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
    obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_blt_ex (idx := 2417) (target := 2418)
      (by omega) hpc9 dec_2417 (Or.inr ⟨hnot_lt1, rfl⟩)
    obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ := step_li_nat_ex (idx := 2418) (rd_nat := DBKZ_K - 1)
      (by omega) hpc10 dec_2418 (by decide) (by decide) (by omega)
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
        ∃ sf : State, GuardedRunsLe regions sd sf 15 15 ∧
          sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧ sf.mem = sd.mem ∧ FPRegs dlay.toFPLayout sf := by
      intro sd hpc_d hregs_d hra_d
      obtain ⟨sa, ra, hpca, hma, hx5a, hra⟩ := step_calc_db_ex (dlay := dlay) (idx := 2484)
        (by omega) hN_lt hLmu_lt hMult_lt hConst_lt (by decide) (by decide) (by decide) hpc_d hregs_d
        dec_2484 dec_2485 dec_2486 dec_2487 dec_2488 dec_2489 dec_2490 dec_2491 dec_2492 dec_2493
      obtain ⟨sb, rb, hpcb, hmb, hx1b, hrb⟩ := step_ld_ex (idx := 2494) (addr := dlay.db + 0)
        (by omega) hpca dec_2494 (by rw [hx5a, sext12_zero, BitVec.add_zero]; simp)
        hdb0_rd.1 hdb0_rd.2.1 hdb0_rd.2.2 (by decide)
      obtain ⟨sc, rc, hpcc, hmc, hrc⟩ := step_ret_ex (idx := 2495) (target := ret)
        (by omega) hpcb dec_2495 (by rw [hx1b, rdW_of_mem_eq hma, hra_d]) hret
      exact ⟨sc, ((ra.thenDo (GuardedRunsLe.of_exact rb)).thenDo (GuardedRunsLe.of_exact rc)).mono (by omega) (by omega),
        hpcc, hmc.trans (hmb.trans hma), FPRegs.of_sregs (fun reg hreg => by
          have hne_r : reg ≠ .x1 ∧ reg ≠ .x5 ∧ reg ≠ .x6 := by
            rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrc reg).trans ((hrb reg hne_r.1).trans (hra reg hne_r.2.1 hne_r.2.2))) hregs_d⟩
    by_cases hmpeq : mp' = DBKZ_K - 1
    · have heq : s11.getReg .x14 = s11.getReg .x6 := by rw [hx14_11, hx6_11, hmpeq]
      obtain ⟨s12, r12, hpc12, hm12, hr12⟩ := step_beq_ex (idx := 2419) (target := lbl_ed_done)
        (by omega) hpc11 dec_2419 (Or.inl ⟨heq, pc_branch_fwd (off := 260) (by decide) (by simp [lbl_ed_done])⟩)
      obtain ⟨sf, rf, hpcf, hmf, hregsf⟩ := hdo_done s12 hpc12
        (FPRegs.of_sregs (fun r _ => hr12 r) hregs11)
        ((rdW_of_mem_eq (hm12.trans hm11_8) _).trans hra_8)
      have hmfs : sf.mem = s8.mem := hmf.trans (hm12.trans hm11_8)
      have r_pre : GuardedRunsLe regions s8 s12 4 4 :=
        ((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo
          (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).mono (by omega) (by omega)
      refine ⟨sf, u (DBKZ_K - 1), B, (r_pre.thenDo rf).mono (by omega) (by omega), hpcf, hregsf,
        MemExcept.of_mem_eq hmfs _, sameRowBlock_refl _, by rwa [← hmpeq], ?_, hdot (DBKZ_K - 1) (by omega), hbm,
        fun row hrow c hc => (getS_of_mem_eq hmfs _ _).trans (hB8 row hrow c hc)⟩
      intro t ht
      rw [hdot t (by omega)]
      have h0 : u t = 0 := by by_contra hne; have := hmp_uniq t (by omega) hne; omega
      simp [h0]
    · have hne_mp : s11.getReg .x14 ≠ s11.getReg .x6 := by
        rw [hx14_11, hx6_11]; intro hc
        have htn := congrArg BitVec.toNat hc
        rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at htn; exact hmpeq htn
      obtain ⟨s12, r12, hpc12, hm12, hr12⟩ := step_beq_ex (idx := 2419) (target := 2420)
        (by omega) hpc11 dec_2419 (Or.inr ⟨hne_mp, rfl⟩)
      obtain ⟨s13, r13, hpc13, hm13, hx28_13, hr13⟩ := step_ld_ex (idx := 2420) (addr := dlay.db + 24)
        (by omega) hpc12 dec_2420
        (by rw [hr12 .x5, hx5_11, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
        hdb3_rd.1 hdb3_rd.2.1 hdb3_rd.2.2 (by decide)
      obtain ⟨s14, r14, hpc14, hm14, hx10_14, hr14⟩ := step_add_nat_ex (idx := 2421) (by omega) hpc13 dec_2421
        (by rw [hx28_13, rdW_of_mem_eq (hm12.trans hm11_8), ha_8])
        ((hr13 .x14 (by decide)).trans ((hr12 .x14).trans hx14_11)) (by decide)
      obtain ⟨s15, r15, hpc15, hm15, hx11_15, hr15⟩ := step_add_nat_ex (idx := 2422) (by omega) hpc14 dec_2422
        (by rw [hr14 .x28 (by decide), hx28_13, rdW_of_mem_eq (hm12.trans hm11_8), ha_8])
        ((hr14 .x6 (by decide)).trans ((hr13 .x6 (by decide)).trans ((hr12 .x6).trans hx6_11))) (by decide)
      obtain ⟨s16, r16, hpc16, hm16, hx1_16, hr16⟩ := step_jal_ex (idx := 2423) (target := lbl_db_row_swap)
        (by omega) hpc15 dec_2423 (pc_jal_bwd (off := 2094748) (by decide) (by decide) (by omega) (by simp [lbl_db_row_swap])) (by decide)
      have hm16_8 : s16.mem = s8.mem := hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans hm11_8))))
      have hregs16 : FPRegs dlay.toFPLayout s16 := FPRegs.of_sregs (fun reg hreg => by
        have hne_r : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x28 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr16 reg hne_r.1).trans ((hr15 reg hne_r.2.2.1).trans ((hr14 reg hne_r.2.1).trans
          ((hr13 reg hne_r.2.2.2).trans (hr12 reg))))) hregs11
      obtain ⟨s17, r17, hpc17, hregs17, hmem17, hB17⟩ := run_db_row_swap dlay.toFPLayout B
        (r1 := a + mp') (r2 := a + (DBKZ_K - 1)) (ret := 2424)
        (by omega) (by omega) (by omega) dlay.bBase_end_lt63 (by omega) hpc16 hregs16 hx1_16
        ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans hx10_14))
        ((hr16 .x11 (by decide)).trans hx11_15)
        (fun row hrow c hc => (getS_of_mem_eq hm16_8 _ _).trans (hB8 row hrow c hc))
      obtain ⟨s18, r18, hpc18, hm18, hr18⟩ := step_j_ex (idx := 2424) (target := lbl_ed_done)
        (by omega) hpc17 dec_2424 (pc_jal_fwd (off := 240) (by decide) (by simp [lbl_ed_done]))
      have hdisj_db0_sw : ¬ (InRange dlay.db (dlay.bBase + (a + mp') * dlay.bStride)
          (dlay.bBase + (a + mp') * dlay.bStride + dlay.bStride) ∨
          InRange dlay.db (dlay.bBase + (a + (DBKZ_K - 1)) * dlay.bStride)
          (dlay.bBase + (a + (DBKZ_K - 1)) * dlay.bStride + dlay.bStride)) := by
        have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
        have hle1 : (a + mp') * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have hle2 : (a + (DBKZ_K - 1)) * dlay.bStride + dlay.bStride ≤ k * dlay.bStride := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        unfold InRange; simp only [DBKZLayout.db, EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase,
          FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at he hs ⊢
        rintro (h | h) <;> omega
      obtain ⟨sf, rf, hpcf, hmf, hregsf⟩ := hdo_done s18 hpc18
        (FPRegs.of_sregs (fun r _ => hr18 r) hregs17)
        (by rw [rdW_of_mem_eq hm18, show dlay.db + 0 = dlay.db by omega,
                hmem17 _ (by omega) hdisj_db0_sw, rdW_of_mem_eq hm16_8]; exact hra_8)
      let B' := swapRow B (a + mp') (a + (DBKZ_K - 1))
      have hbm' : blockMax k a B' ≤ 3 ^ Bu * Uinit * Minit := by
        unfold blockMax; refine Finset.sup_le fun t ht => ?_
        have htK := Finset.mem_range.mp ht
        simp only [B', rowMax_swap_eq]
        split_ifs
        · exact (rowMax_le_blockMax (t := DBKZ_K - 1) (by omega)).trans hbm
        · exact (rowMax_le_blockMax (t := mp') hmpK).trans hbm
        · exact (rowMax_le_blockMax (t := t) htK).trans hbm
      have hmem_all : MemExcept s8 sf (PrimalEuclidMod dlay a DBKZ_K) := by
        refine ((MemExcept.of_mem_eq hm16_8 _).trans (hmem17.trans (MemExcept.of_mem_eq (hmf.trans hm18) _))).mono fun addr ha => ?_
        unfold InRange at ha
        unfold PrimalEuclidMod PrimalWMod InRange
        have hge1 : a * dlay.bStride ≤ (a + mp') * dlay.bStride := Nat.mul_le_mul_right _ (by omega)
        have hle1 : (a + mp') * dlay.bStride + dlay.bStride ≤ (a + DBKZ_K) * dlay.bStride := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have hge2 : a * dlay.bStride ≤ (a + (DBKZ_K - 1)) * dlay.bStride := Nat.mul_le_mul_right _ (by omega)
        have hle2 : (a + (DBKZ_K - 1)) * dlay.bStride + dlay.bStride ≤ (a + DBKZ_K) * dlay.bStride := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        rcases ha with h | h
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
      have r_pre : GuardedRunsLe regions s8 s16 8 8 :=
        ((((((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo
          (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
          (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
          (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).mono (by omega) (by omega)
      refine ⟨sf, u mp', B', ((r_pre.thenDo r17).thenDo ((GuardedRunsLe.of_exact r18).thenDo rf)).mono (by omega) (by omega),
        hpcf, hregsf, hmem_all, sameRowBlock_swap (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hmp_nz, ?_, ?_, hbm', fun row hrow c hc => (getS_of_mem_eq (hmf.trans hm18) _ _).trans (hB17 row hrow c hc)⟩
      · intro t ht
        simp only [B', dualDot_swap_eq]
        by_cases htmp : t = mp'
        · subst htmp; rw [if_pos rfl, hdot (DBKZ_K - 1) (by omega)]
          have h0 : u (DBKZ_K - 1) = 0 := by by_contra hne; have := hmp_uniq (DBKZ_K - 1) (by omega) hne; omega
          simp [h0]
        · rw [if_neg (by omega), if_neg (by omega), hdot t (by omega)]
          have h0 : u t = 0 := by by_contra hne; exact htmp (hmp_uniq t (by omega) hne)
          simp [h0]
      · simp only [B', dualDot_swap_eq, if_neg (by omega : a + (DBKZ_K - 1) ≠ a + mp'), if_pos rfl]
        exact hdot mp' hmpK
  -- Shared setup + scan helper from `ed_rnd_lp (2385)` to `ed_scan_done (2416)`!
  have hed_do_scan : ∀ (u : Nat → Int) (s : State),
      (∀ t < DBKZ_K, (u t).natAbs < 2 ^ 62) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_rnd_lp) →
      FPRegs dlay.toFPLayout s →
      DBKZPtrs dlay s →
      (∀ t < DBKZ_K, rdW s (dlay.uAddr t) = BitVec.ofInt 64 (u t)) →
      ∃ (s8 : State) (nz' mp' ma' : Nat),
        GuardedRunsLe regions s s8 (20 + 15 * DBKZ_K) (20 + 15 * DBKZ_K) ∧
        s8.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ed_scan_done) ∧
        s8.mem = s.mem ∧ FPRegs dlay.toFPLayout s8 ∧
        s8.getReg .x5 = BitVec.ofNat 64 dlay.db ∧
        s8.getReg .x13 = BitVec.ofNat 64 nz' ∧
        s8.getReg .x14 = BitVec.ofNat 64 mp' ∧
        s8.getReg .x15 = BitVec.ofNat 64 ma' ∧
        nz' ≤ DBKZ_K ∧
        (nz' = 0 → ∀ t < DBKZ_K, u t = 0) ∧
        (0 < nz' → mp' < DBKZ_K ∧ u mp' ≠ 0 ∧ ma' = (u mp').natAbs ∧
          ∀ t < DBKZ_K, u t ≠ 0 → ma' ≤ (u t).natAbs) ∧
        (nz' = 1 → ∀ t < DBKZ_K, u t ≠ 0 → t = mp') ∧
        (1 < nz' → ∃ t1 < DBKZ_K, ∃ t2 < DBKZ_K, t1 ≠ t2 ∧ u t1 ≠ 0 ∧ u t2 ≠ 0) := by
    intro u s hub hpc hregs hptrs hu_w
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_calc_db_ex (dlay := dlay) (idx := 2385)
      (by omega) hN_lt hLmu_lt hMult_lt hConst_lt (by decide) (by decide) (by decide) hpc hregs
      dec_2385 dec_2386 dec_2387 dec_2388 dec_2389 dec_2390 dec_2391 dec_2392 dec_2393 dec_2394
    obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_ld_ex (idx := 2395) (addr := dlay.db + 64)
      (by omega) hpc1 dec_2395
      (by rw [hx5_1, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hdb8_rd.1 hdb8_rd.2.1 hdb8_rd.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_li_nat_ex (idx := 2396) (rd_nat := 0) (by omega) hpc2 dec_2396 (by decide) rfl (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_li_nat_ex (idx := 2397) (rd_nat := DBKZ_K) (by omega) hpc3 dec_2397 (by decide) (by decide) hK_lt
    obtain ⟨s5, r5, hpc5, hm5, hx13_5, hr5⟩ := step_li_nat_ex (idx := 2398) (rd_nat := 0) (by omega) hpc4 dec_2398 (by decide) rfl (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx14_6, hr6⟩ := step_li_nat_ex (idx := 2399) (rd_nat := DBKZ_K - 1) (by omega) hpc5 dec_2399 (by decide) (by decide) (by omega)
    obtain ⟨s7, r7, hpc7, hm7, hx15_7, hr7⟩ := step_li_nat_ex (idx := 2400) (rd_nat := 0) (by omega) hpc6 dec_2400 (by decide) rfl (by decide)
    have hm7s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
    have hregs7 : FPRegs dlay.toFPLayout s7 := FPRegs.of_sregs (fun reg hreg => by
      have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x11 ∧ reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr7 reg hne_r.2.2.2.2.2.2.1).trans ((hr6 reg hne_r.2.2.2.2.2.1).trans ((hr5 reg hne_r.2.2.2.2.1).trans
        ((hr4 reg hne_r.2.2.2.1).trans ((hr3 reg hne_r.2.2.2.2.2.2.2).trans ((hr2 reg hne_r.2.2.1).trans
          (hr1 reg hne_r.1 hne_r.2.1))))))) hregs
    obtain ⟨s8, nz', mp', ma', r8, hpc8, hm8, hregs8, hx5_8, hx13_8, hx14_8, hx15_8, hnz_le, hnz0, hnzp, hnz1, hnz2⟩ :=
      ed_scan_loop dlay u hub DBKZ_K 0 0 (DBKZ_K - 1) 0 s7 (by omega) (by omega)
        (fun _ _ ht => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega)
        hpc7 hregs7
        ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans
          ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1))))))
        ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans
          ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans (by rw [hx7_2, rdW_of_mem_eq hm1, hptrs.hpu]))))))
        ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans hx11_4)))
        ((hr7 .x28 (by decide)).trans ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans
          ((hr4 .x28 (by decide)).trans hx28_3))))
        ((hr7 .x13 (by decide)).trans ((hr6 .x13 (by decide)).trans hx13_5))
        ((hr7 .x14 (by decide)).trans hx14_6) hx15_7
        (fun t ht => (rdW_of_mem_eq hm7s _).trans (hu_w t ht))
    have r_pre : GuardedRunsLe regions s s7 19 19 :=
      ((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
        (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).mono (by omega) (by omega)
    exact ⟨s8, nz', mp', ma', (r_pre.thenDo r8).mono (by omega) (by omega), hpc8, hm8.trans hm7s,
      hregs8, hx5_8, hx13_8, hx14_8, hx15_8, hnz_le, hnz0, hnzp, hnz1, hnz2⟩
  intro fuel
  induction fuel with
  | zero =>
    intro u B s hfle hnz hu_le hUM huniq_or hdot hpc hregs hptrs hra_w ha_w hu_w hB
    have huniq : ∀ t1 < DBKZ_K, ∀ t2 < DBKZ_K, u t1 ≠ 0 → u t2 ≠ 0 → t1 = t2 := by
      rcases huniq_or with h | ⟨t, _, htnz, hlt⟩
      · exact h
      · have := Int.natAbs_pos.mpr htnz; simp at hlt; omega
    obtain ⟨s8, nz', mp', ma', r8, hpc8, hm8, hregs8, hx5_8, hx13_8, hx14_8, hx15_8, _, hnz0, hnzp, hnz1, hnz2⟩ :=
      hed_do_scan u s (fun t ht => lt_of_le_of_lt ((natAbs_le_uMax ht).trans hu_le) (by omega)) hpc hregs hptrs hu_w
    have hnz_pos : 0 < nz' := by
      by_contra h0; obtain ⟨t, ht, htnz⟩ := hnz; exact htnz (hnz0 (by omega) t ht)
    have hnz_eq1 : nz' = 1 := by
      by_contra hne1
      obtain ⟨t1, ht1, t2, ht2, hne, hu1, hu2⟩ := hnz2 (by omega)
      exact hne (huniq t1 ht1 t2 ht2 hu1 hu2)
    have hmp_spec := hnzp hnz_pos
    have huMax_pos : 1 ≤ uMax u := by
      obtain ⟨t, ht, htnz⟩ := hnz
      exact (Int.natAbs_pos.mpr htnz).trans_le (natAbs_le_uMax ht)
    have hbm : blockMax k a B ≤ 3 ^ Bu * Uinit * Minit := by
      have h1 : blockMax k a B ≤ uMax u * blockMax k a B := Nat.le_mul_of_pos_left _ huMax_pos
      simpa using h1.trans hUM
    obtain ⟨sf, g, B', rf, hpcf, hregsf, hmemf, hblkf, hgnz, hdot0, hdotL, hbmf, hBf⟩ :=
      hed_exit_one u B mp' s8 hmp_spec.1 hmp_spec.2.1 (hnz1 hnz_eq1) hdot hbm hpc8 hregs8 hx5_8
        (by rw [hx13_8, hnz_eq1]) hx14_8 ((rdW_of_mem_eq hm8 _).trans hra_w)
        ((rdW_of_mem_eq hm8 _).trans ha_w) (fun row hrow c hc => (getS_of_mem_eq hm8 _ _).trans (hB row hrow c hc))
    exact ⟨sf, g, B', (r8.thenDo rf).mono (by omega) (by omega), hpcf, hregsf,
      (MemExcept.of_mem_eq hm8 _).trans hmemf, hblkf, hgnz, hdot0, hdotL, hbmf, hBf⟩
  | succ fuel' ih =>
    intro u B s hfle hnz hu_le hUM huniq_or hdot hpc hregs hptrs hra_w ha_w hu_w hB
    obtain ⟨s8, nz', mp', ma', r8, hpc8, hm8, hregs8, hx5_8, hx13_8, hx14_8, hx15_8, hnz_le, hnz0, hnzp, hnz1, hnz2⟩ :=
      hed_do_scan u s (fun t ht => lt_of_le_of_lt ((natAbs_le_uMax ht).trans hu_le) (by omega)) hpc hregs hptrs hu_w
    have hnz_pos : 0 < nz' := by
      by_contra h0; obtain ⟨t, ht, htnz⟩ := hnz; exact htnz (hnz0 (by omega) t ht)
    have hmp_spec := hnzp hnz_pos
    have huMax_pos : 1 ≤ uMax u := by
      obtain ⟨t, ht, htnz⟩ := hnz
      exact (Int.natAbs_pos.mpr htnz).trans_le (natAbs_le_uMax ht)
    have hpow_le : 3 ^ (Bu - (fuel' + 1)) ≤ 3 ^ Bu := Nat.pow_le_pow_right (by decide) (by omega)
    have hbm : blockMax k a B ≤ 3 ^ Bu * Uinit * Minit := by
      have h1 : blockMax k a B ≤ uMax u * blockMax k a B := Nat.le_mul_of_pos_left _ huMax_pos
      have h2 : 3 ^ (Bu - (fuel' + 1)) * Uinit * Minit ≤ 3 ^ Bu * Uinit * Minit :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow_le)
      exact (h1.trans hUM).trans h2
    by_cases hnz1_c : nz' = 1
    · obtain ⟨sf, g, B', rf, hpcf, hregsf, hmemf, hblkf, hgnz, hdot0, hdotL, hbmf, hBf⟩ :=
        hed_exit_one u B mp' s8 hmp_spec.1 hmp_spec.2.1 (hnz1 hnz1_c) hdot hbm hpc8 hregs8 hx5_8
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
      obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_li_nat_ex (idx := 2416) (rd_nat := 1)
        (by omega) hpc8 dec_2416 (by decide) rfl (by decide)
      have hlt1 : BitVec.slt (s9.getReg .x6) (s9.getReg .x13) = true := by
        rw [hx6_9, hr9 .x13 (by decide), hx13_8, bv64_slt_of_nat_lt63 (by omega) (by omega)]; omega
      obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_blt_ex (idx := 2417) (target := lbl_ed_red_init)
        (by omega) hpc9 dec_2417 (Or.inl ⟨hlt1, pc_branch_fwd (off := 32) (by decide) (by simp [lbl_ed_red_init])⟩)
      obtain ⟨s11, r11, hpc11, hsd11_eq, hsd11_ne, hr11⟩ := step_sd_ex (idx := 2425) (addr := dlay.db + 48)
        (by omega) hpc10 dec_2425
        (by rw [hr10 .x5, hr9 .x5 (by decide), hx5_8, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl,
                bv64_add_sext12_nat (by decide)]) hdb6.1 hdb6.2.1 hdb6.2.2
      obtain ⟨s12, r12, hpc12, hsd12_eq, hsd12_ne, hr12⟩ := step_sd_ex (idx := 2426) (addr := dlay.db + 40)
        (by omega) hpc11 dec_2426
        (by rw [hr11 .x5, hr10 .x5, hr9 .x5 (by decide), hx5_8, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl,
                bv64_add_sext12_nat (by decide)]) hdb5.1 hdb5.2.1 hdb5.2.2
      have hregs12 : FPRegs dlay.toFPLayout s12 := FPRegs.of_sregs (fun reg hreg => by
        have h6 : reg ≠ .x6 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr12 reg).trans ((hr11 reg).trans ((hr10 reg).trans (hr9 reg h6)))) hregs8
      have hmem_s_12 : MemExcept s s12 (fun addr => addr = dlay.db + 40 ∨ addr = dlay.db + 48) :=
        fun addr ha hne => by
          rw [hsd12_ne addr ha (fun h => hne (Or.inl h)), hsd11_ne addr ha (fun h => hne (Or.inr h)),
              rdW_of_mem_eq (hm10.trans (hm9.trans hm8))]
      have hptrs12 : DBKZPtrs dlay s12 := {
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
      have h3UM_le : 3 * uMax u * blockMax k a B ≤ 3 ^ (Bu - fuel') * Uinit * Minit := by
        have hpow_step : 3 * 3 ^ (Bu - (fuel' + 1)) = 3 ^ (Bu - fuel') := by
          rw [show Bu - fuel' = (Bu - (fuel' + 1)) + 1 by omega, pow_succ]; ring
        have h1 : 3 * (uMax u * blockMax k a B) ≤ 3 * (3 ^ (Bu - (fuel' + 1)) * Uinit * Minit) :=
          Nat.mul_le_mul_left 3 hUM
        rw [← mul_assoc] at h1
        rw [← mul_assoc, ← mul_assoc, hpow_step] at h1
        exact h1
      have h3UM_fit : ((3 * uMax u * blockMax k a B : Nat) : Int) < 2 ^ (64 * FP_L_B - 1) := by
        have hpow_le' : 3 ^ (Bu - fuel') ≤ 3 ^ Bu := Nat.pow_le_pow_right (by decide) (by omega)
        have hle_fin : 3 * uMax u * blockMax k a B ≤ 3 ^ Bu * Uinit * Minit :=
          h3UM_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow_le'))
        exact lt_of_le_of_lt (by exact_mod_cast hle_fin) hfit_final
      have h3UM_fit_int : (3 * (uMax u : Int) * (blockMax k a B : Int)) < 2 ^ (64 * FP_L_B - 1) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h3UM_fit; exact h3UM_fit
      have hu12_w : ∀ t < DBKZ_K, rdW s12 (dlay.uAddr t) = BitVec.ofInt 64 (u t) := fun t ht => by
        have hlt64 : dlay.uAddr t < 2 ^ 64 := by
          have := dlay.hdbkz_lt; unfold dbkzExtraWords at this; simp only [DBKZLayout.uAddr, DBKZLayout.uBase, DBKZLayout.db]; omega
        exact (hmem_s_12 _ hlt64 (by simp only [DBKZLayout.uAddr, DBKZLayout.uBase]; omega)).trans (hu_w t ht)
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
              FPLayout.muRowBase, FPLayout.muBase, FPLayout.sbEnd, EnumLayout.eb, DBKZLayout.db] at he hs ⊢
            omega)).trans (hB row hrow c hc)
      obtain ⟨s13, u1, B1, r13, hpc13, hregs13, hmem13, hblk13, hup1, hred1, hbm1, hdot1, hu1w, hB13, hra13, ha13⟩ :=
        ed_red_loop dlay (a := a) (p := mp') (U0 := uMax u) (M0 := blockMax k a B) y
          haK hmp_spec.1 hLB_pos hLB_le_W hLB_lt hLmu_lt hMult_lt hConst_lt
          (lt_of_le_of_lt hu_le hU_lt) h3UM_fit_int
          DBKZ_K 0 u B s12 (by omega) hmp_spec.2.1 (fun t ht => natAbs_le_uMax ht)
          (fun t ht => by omega) (rowMax_le_blockMax hmp_spec.1)
          (fun t _ ht => rowMax_le_blockMax ht) (fun t ht => by omega) hdot hpc12 hregs12 hptrs12
          ((hmem_s_12 _ (by omega) (by omega)).trans ha_w)
          (by rw [hsd12_eq, getReg_x0])
          (by rw [hsd12_ne _ (by omega) (by omega), hsd11_eq, hr10 .x14, hr9 .x14 (by decide), hx14_8])
          hu12_w hB12
      have hdisj_ptr_pe : ∀ off, 64 ≤ off → off < 192 → ¬ PrimalEuclidMod dlay a DBKZ_K (dlay.db + off) :=
        fun off h1 h2 hm => by
          have he := dlay.enumEnd_eq; have hs := dlay.sbEnd_eq
          have hstr_k : (a + DBKZ_K) * dlay.bStride ≤ k * dlay.bStride := Nat.mul_le_mul_right _ haK
          unfold PrimalEuclidMod PrimalWMod InRange at hm
          simp only [DBKZLayout.uBase, DBKZLayout.db, EnumLayout.eb, FPLayout.sbEnd,
            FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase,
            FPLayout.slot, FPLayout.tb] at he hs hm
          rcases hm with (h|h|h|h|h)|h|h <;> omega
      have hmem13_ptr : ∀ off, 64 ≤ off → off < 192 → rdW s13 (dlay.db + off) = rdW s12 (dlay.db + off) :=
        fun off h1 h2 => hmem13 _ (by omega) (hdisj_ptr_pe off h1 h2)
      have hptrs13 : DBKZPtrs dlay s13 := {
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
      -- Key telescoping step: `uMax u1 ≤ (u mp').natAbs` so `uMax u1 * blockMax B1 ≤ 3^(Bu-fuel')*Uinit*Minit`!
      have hu1_max_le : uMax u1 ≤ (u mp').natAbs := by
        unfold uMax; refine Finset.sup_le fun t ht => ?_
        have htK := Finset.mem_range.mp ht
        by_cases htm : t = mp'
        · subst htm; rw [hup1]
        · have := hred1 t htK htm; omega
      have hUM1 : uMax u1 * blockMax k a B1 ≤ 3 ^ (Bu - fuel') * Uinit * Minit :=
        (Nat.mul_le_mul_right _ hu1_max_le).trans (hbm1.trans h3UM_le)
      have huniq_or1 : (∀ t1 < DBKZ_K, ∀ t2 < DBKZ_K, u1 t1 ≠ 0 → u1 t2 ≠ 0 → t1 = t2) ∨
          ∃ t < DBKZ_K, u1 t ≠ 0 ∧ (u1 t).natAbs < 2 ^ fuel' := by
        by_cases hex : ∃ t < DBKZ_K, t ≠ mp' ∧ u1 t ≠ 0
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
          ha13 hu1w hB13
      have r_mid : GuardedRunsLe regions s8 s12 4 4 :=
        ((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo
          (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).mono (by omega) (by omega)
      have hmem_s_13 : MemExcept s s13 (PrimalEuclidMod dlay a DBKZ_K) :=
        (hmem_s_12.mono fun addr h => by
          rcases h with rfl | rfl <;> exact Or.inr (Or.inr ⟨by omega, by omega⟩)).trans hmem13
      have hcy_rnd : (fuel' + 1) * cyEuclidDualRound k =
          fuel' * cyEuclidDualRound k + cyEuclidDualRound k := by ring
      exact ⟨sf, g, B', (((r8.thenDo r_mid).thenDo r13).thenDo rf).mono
        (by rw [hcy_rnd]; unfold cyEuclidDualRound; omega) (by rw [hcy_rnd]; unfold cyEuclidDualRound; omega),
        hpcf, hregsf, hmem_s_13.trans hmemf, sameRowBlock_trans hblk13 hblkf,
        hgnz, hdot0, hdotL, hbmf, hBf⟩

/-- **Complete Verified `fp_euclid_dual` Theorem (`2357..2495`):**
Runs Balanced Min-Pivot Dual Euclid on block `[a, a + DBKZ_K)` using reversed dual minimizer
`bestX[0..DBKZ_K-1]` stored in `dualEnumLayout.bestXBase`, certifying:
1. `SameRowBlock a DBKZ_K B B'`,
2. `∀ r < DBKZ_K - 1, ⟨y_dual, B'[a + r]⟩ = 0` and `⟨y_dual, B'[a + DBKZ_K - 1]⟩ = g ≠ 0`,
3. Universal entry bound `blockMax k a B' ≤ 3 ^ Bu * Uinit * Minit` in `≤ cyEuclidDual k Bu` cycles! -/
theorem run_fp_euclid_dual {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : DBKZLayout regions k inL outL) (hkK : DBKZ_K ≤ k)
    (B : Nat → Nat → Int) (bestX : Nat → Int) (y : Fin k → ℝ)
    {a Uinit Minit Bu ret : Nat} {s : State}
    (haK : a + DBKZ_K ≤ k)
    (hLB_pos : 0 < FP_L_B) (hLB_le_W : FP_L_B ≤ FP_L_W) (hLB_lt : 8 * FP_L_B < 2048)
    (hLmu_lt : 8 * FP_L_MU < 2048) (hMult_lt : 2 * DBKZ_K + 3 < 2048) (hConst_lt : 8 * (16 + 4 * DBKZ_K) < 2048)
    (hU_lt : Uinit < 2 ^ 61) (hU_Bu : Uinit < 2 ^ Bu)
    (hfit_final : ((3 ^ Bu * Uinit * Minit : Nat) : Int) < 2 ^ (64 * FP_L_B - 1))
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hnz : ∃ t < DBKZ_K, bestX t ≠ 0)
    (hbx_le : ∀ t < DBKZ_K, (bestX t).natAbs ≤ Uinit)
    (hM_le : blockMax k a B ≤ Minit)
    (hdot : ∀ r < DBKZ_K, dualDot y B (a + r) = (bestX (DBKZ_K - 1 - r) : ℝ))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_euclid_dual))
    (hregs : FPRegs dlay.toFPLayout s)
    (hptrs : DBKZPtrs dlay s)
    (hdbx_ptr : rdW s (dlay.dualEb + 72) = BitVec.ofNat 64 (dlay.dualEnumLayout hkK).bestXBase)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hbx_w : ∀ t < DBKZ_K, rdW s ((dlay.dualEnumLayout hkK).bestXAddr t) = BitVec.ofInt 64 (bestX t))
    (hB : ∀ row < k, ∀ c < k, getS s (dlay.bAddr row c) FP_L_B = B row c) :
    ∃ (sf : State) (g : Int) (B' : Nat → Nat → Int),
      GuardedRunsLe regions s sf (cyEuclidDual k Bu) (cyEuclidDual k Bu) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs dlay.toFPLayout sf ∧
      MemExcept s sf (PrimalEuclidMod dlay a DBKZ_K) ∧
      SameRowBlock a DBKZ_K (toFinRow k B) (toFinRow k B') ∧
      g ≠ 0 ∧
      (∀ t < DBKZ_K - 1, dualDot y B' (a + t) = 0) ∧
      dualDot y B' (a + (DBKZ_K - 1)) = (g : ℝ) ∧
      blockMax k a B' ≤ 3 ^ Bu * Uinit * Minit ∧
      (∀ row < k, ∀ c < k, getS sf (dlay.bAddr row c) FP_L_B = B' row c) := by
  have hN_lt : FP_N < 2 ^ 20 := by decide
  have hK_lt : DBKZ_K < 2048 := by
    have := dlay.hKN
    have : FP_N < 2048 := by decide
    omega
  have hdb_lt := dlay.db_lt_pow64
  have hdb0 := dlay.dbHdr_ok.word (show 0 < 24 by decide)
  have hdb3 := dlay.dbHdr_ok.word (show 3 < 24 by decide)
  have hdb8 := dlay.dbHdr_ok.toRead.word (show 8 < 24 by decide)
  have hdb12 := dlay.dbHdr_ok.toRead.word (show 12 < 24 by decide)
  have hdeb9 := (dlay.dualEnumLayout hkK).ehdr_ok.toRead.word (show 9 < 16 by decide)
  rw [dlay.dualEnumLayout_eb hkK] at hdeb9
  -- 2357..2373: calc_db, save ra/a, load dual_bestXBase & uBase, j=0, a1=K
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_calc_db_ex (dlay := dlay) (idx := 2357)
    (by omega) hN_lt hLmu_lt hMult_lt hConst_lt (by decide) (by decide) (by decide) hpc hregs
    dec_2357 dec_2358 dec_2359 dec_2360 dec_2361 dec_2362 dec_2363 dec_2364 dec_2365 dec_2366
  obtain ⟨s2, r2, hpc2, hsd2_eq, hsd2_ne, hr2⟩ := step_sd_ex (idx := 2367) (addr := dlay.db + 0)
    (by omega) hpc1 dec_2367 (by rw [hx5_1, sext12_zero, BitVec.add_zero]; simp) hdb0.1 hdb0.2.1 hdb0.2.2
  obtain ⟨s3, r3, hpc3, hsd3_eq, hsd3_ne, hr3⟩ := step_sd_ex (idx := 2368) (addr := dlay.db + 24)
    (by omega) hpc2 dec_2368
    (by rw [hr2 .x5, hx5_1, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    hdb3.1 hdb3.2.1 hdb3.2.2
  have hmem_s_3 : MemExcept s s3 (fun addr => addr = dlay.db ∨ InRange addr (dlay.db + 24) (dlay.db + 64)) :=
    fun addr ha hdisj => by
      have h1 : addr ≠ dlay.db := fun h => hdisj (Or.inl h)
      have h2 : ¬ InRange addr (dlay.db + 24) (dlay.db + 64) := fun h => hdisj (Or.inr h)
      unfold InRange at h2
      rw [hsd3_ne addr ha (by omega), hsd2_ne addr ha (by omega), rdW_of_mem_eq hm1]
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_ld_ex (idx := 2369) (addr := dlay.db + 96)
    (by omega) hpc3 dec_2369
    (by rw [hr3 .x5, hr2 .x5, hx5_1, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    hdb12.1 hdb12.2.1 hdb12.2.2 (by decide)
  have hdeb_ge : dlay.db + 192 ≤ dlay.dualEb := by
    have := dlay.dualEb_eq; simp only [DBKZLayout.dualSb, DBKZLayout.uBase] at this; omega
  have hdeb_lt64 : dlay.dualEb + 72 < 2 ^ 64 := by
    have := dlay.dbkzEnd_lt_pow64; rw [dlay.dbkzEnd_eq] at this; unfold fpEnumWords at this; omega
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_ld_ex (idx := 2370) (addr := dlay.dualEb + 72)
    (by omega) hpc4 dec_2370
    (by rw [hx6_4, hmem_s_3 _ (by omega) (by unfold InRange; omega), hptrs.hpdeb,
            show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    hdeb9.1 hdeb9.2.1 hdeb9.2.2 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_ld_ex (idx := 2371) (addr := dlay.db + 64)
    (by omega) hpc5 dec_2371
    (by rw [hr5 .x5 (by decide), hr4 .x5 (by decide), hr3 .x5, hr2 .x5, hx5_1,
            show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hdb8.1 hdb8.2.1 hdb8.2.2 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := step_li_nat_ex (idx := 2372) (rd_nat := 0)
    (by omega) hpc6 dec_2372 (by decide) rfl (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_li_nat_ex (idx := 2373) (rd_nat := DBKZ_K)
    (by omega) hpc7 dec_2373 (by decide) (by decide) hK_lt
  have hm8_3 : s8.mem = s3.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4)))
  have hregs8 : FPRegs dlay.toFPLayout s8 := FPRegs.of_sregs (fun reg hreg => by
    have hne_r : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x11 ∧ reg ≠ .x28 := by
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr8 reg hne_r.2.2.2.1).trans ((hr7 reg hne_r.2.2.2.2).trans ((hr6 reg hne_r.2.2.1).trans
      ((hr5 reg hne_r.2.1).trans ((hr4 reg hne_r.2.1).trans ((hr3 reg).trans ((hr2 reg).trans
        (hr1 reg hne_r.1 hne_r.2.1)))))))) hregs
  obtain ⟨s9, r9, hpc9, hregs9, hmem9, hu9⟩ := ed_cp_loop dlay hkK bestX DBKZ_K 0 s8 (by omega) hpc8 hregs8
    (by rw [hr8 .x6 (by decide), hr7 .x6 (by decide), hr6 .x6 (by decide), hx6_5, rdW_of_mem_eq hm4,
            hmem_s_3 _ hdeb_lt64 (by unfold InRange; omega), hdbx_ptr])
    (by rw [hr8 .x7 (by decide), hr7 .x7 (by decide), hx7_6, rdW_of_mem_eq (hm5.trans hm4),
            hmem_s_3 _ (by omega) (by unfold InRange; omega), hptrs.hpu])
    hx11_8 ((hr8 .x28 (by decide)).trans hx28_7)
    (fun t ht => by
      have hlt64 : (dlay.dualEnumLayout hkK).bestXAddr t < 2 ^ 64 := by
        have := ((dlay.dualEnumLayout hkK).bestXArr_ok.word (by rw [dlay.hK_eq]; exact ht)).1
        unfold MEMORY_BYTES at this; simp only [EnumLayout.bestXAddr]; omega
      have hge : dlay.dualEb ≤ (dlay.dualEnumLayout hkK).bestXAddr t := by
        simp only [EnumLayout.bestXAddr, EnumLayout.bestXBase, EnumLayout.xBase, dlay.dualEnumLayout_eb hkK]; omega
      rw [rdW_of_mem_eq hm8_3, hmem_s_3 _ hlt64 (by unfold InRange; omega), hbx_w t ht])
    (fun t ht => by omega)
  have hmem_s_9 : MemExcept s s9 (fun addr => (addr = dlay.db ∨ InRange addr (dlay.db + 24) (dlay.db + 64)) ∨
      InRange addr dlay.uBase (dlay.uBase + 8 * DBKZ_K)) :=
    ((hmem_s_3.trans (MemExcept.of_mem_eq hm8_3 _)).mono fun _ h => Or.inl h).trans
      (hmem9.mono fun _ h => Or.inr h)
  have hptrs9 : DBKZPtrs dlay s9 := {
    hpu := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hpu,
    hpdsb := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hpdsb,
    hpdd := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hpdd,
    hpdmu := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hpdmu,
    hpdeb := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hpdeb,
    hpeb0 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hpeb0,
    hs0 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs0,
    hs3 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs3,
    hs4 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs4,
    hs5 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs5,
    hs6 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs6,
    hs7 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs7,
    hs8 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs8,
    hs9 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs9,
    hs10 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs10,
    hs11 := (hmem_s_9 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega)).trans hptrs.hs11
  }
  let u0 : Nat → Int := fun t => bestX (DBKZ_K - 1 - t)
  have hu0_nz : ∃ t < DBKZ_K, u0 t ≠ 0 := by
    obtain ⟨t, ht, htnz⟩ := hnz
    refine ⟨DBKZ_K - 1 - t, by omega, ?_⟩
    simp only [u0, show DBKZ_K - 1 - (DBKZ_K - 1 - t) = t by omega]; exact htnz
  have hu0_max : uMax u0 ≤ Uinit := by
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
          DBKZLayout.db, DBKZLayout.uBase] at he hs ⊢
        rintro ((h | h) | h) <;> omega)).trans (hB row hrow c hc)
  obtain ⟨sf, g, B', rf, hpcf, hregsf, hmemf, hblkf, hgnz, hdot0, hdotL, hbmf, hBf⟩ :=
    ed_rnd_loop dlay (a := a) (Uinit := Uinit) (Minit := Minit) (Bu := Bu) (ret := ret) y
      haK hLB_pos hLB_le_W hLB_lt hLmu_lt hMult_lt hConst_lt hU_lt hU_Bu hfit_final hret
      Bu u0 B s9 le_rfl hu0_nz hu0_max
      (by simpa [Nat.sub_self] using Nat.mul_le_mul hu0_max hM_le)
      (Or.inr (by
        obtain ⟨t, ht, htnz⟩ := hu0_nz
        exact ⟨t, ht, htnz, lt_of_le_of_lt ((natAbs_le_uMax ht).trans hu0_max) hU_Bu⟩))
      hdot hpc9 hregs9 hptrs9
      (by rw [hmem9 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega),
              rdW_of_mem_eq hm8_3, hsd3_ne _ (by omega) (by omega), hsd2_eq,
              hr1 .x1 (by decide) (by decide), hra])
      (by rw [hmem9 _ (by omega) (by unfold InRange; simp only [DBKZLayout.uBase]; omega),
              rdW_of_mem_eq hm8_3, hsd3_eq, hr2 .x10, hr1 .x10 (by decide) (by decide), hx10])
      hu9 hB9
  have r_pre : GuardedRunsLe regions s s9 (21 + 11 * DBKZ_K) (21 + 11 * DBKZ_K) :=
    ((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
      (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
      (GuardedRunsLe.of_exact r8)).thenDo r9).mono (by omega) (by omega)
  have hmem_all : MemExcept s sf (PrimalEuclidMod dlay a DBKZ_K) :=
    (hmem_s_9.mono fun addr h => by
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))).trans hmemf
  exact ⟨sf, g, B', (r_pre.thenDo rf).mono (by unfold cyEuclidDual; omega) (by unfold cyEuclidDual; omega),
    hpcf, hregsf, hmem_all, hblkf, hgnz, hdot0, hdotL, hbmf, hBf⟩

end HermiteSVP.Gen
end Submission_GenFPEuclidDual

section Submission_FPDBKZMathBridge

/-!
# Mathematical Bridges for Fixed-Point Dual-BKZ (`FPDBKZMathBridge`)

100% parameter-invariant across all Layer 2 Dual-BKZ tracks (`dim-64..dim-1024`):
1. One-line successive-minima bound: `SameRowLat R B0 → gsSqQ R (k - 1) ≤ M_init`,
   giving universal tour-independent LLL bounds `gsSqQ R r ≤ alpha^(k - 1) * M_init` and
   `rowSqQ R r ≤ (1 + k) * alpha^(k - 1) * M_init`.
2. Primal `fp_euclid_primal` Cauchy-Schwarz bound: `gsSq (rowToCol R') a ≤ fpProjQForm R a q x`.
3. Universal `dim-16` Cohn-Elkies existence on both primal (`M_primal`) and dual (`M_dual`)
   projected blocks using `cohnElkiesWitness_dim16_tight` (`h_16 = 1.740117`).
4. Relative-error `fpRho` approximation for both primal and dual blocks (scaling with `√(M_sq / gs_min) * eps8`,
   so `η < 10^-6` across all of `dim-64..dim-1024`).
5. Direct constructors of `DualBKZ.BlockStep` (`primal_blockStep_of_fp_enum_euclid` and
   `dual_blockStep_of_fp_enum_euclid`) + `small_k_hermite_of_fp_enum_euclid` (`2 ≤ k ≤ 16`).
-/

namespace HermiteSVP.Gen

open scoped BigOperators Matrix
open HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.AnthropicLattice.FPDBKZ

theorem det_sq_eq_of_sameRowLat {k : Nat} {A B : Fin k → Fin k → Int}
    (hlat : SameRowLat A B) : (Matrix.of A).det ^ 2 = (Matrix.of B).det ^ 2 := by
  choose U hU using hlat.1
  choose V hV using hlat.2
  have hB : Matrix.of B = Matrix.of U * Matrix.of A := by
    ext i c; simpa [Matrix.mul_apply] using hU i c
  have hA : Matrix.of A = Matrix.of V * Matrix.of B := by
    ext i c; simpa [Matrix.mul_apply] using hV i c
  have hdB : (Matrix.of B).det = (Matrix.of U).det * (Matrix.of A).det := by rw [hB, Matrix.det_mul]
  have hdA : (Matrix.of A).det = (Matrix.of V).det * (Matrix.of B).det := by rw [hA, Matrix.det_mul]
  by_cases h0 : (Matrix.of A).det = 0
  · rw [h0] at hdB ⊢; simp [hdB]
  · have hUV : (Matrix.of V).det * (Matrix.of U).det = 1 := by
      have h1 : (Matrix.of A).det * 1 = (Matrix.of A).det * ((Matrix.of V).det * (Matrix.of U).det) := by
        calc (Matrix.of A).det * 1 = (Matrix.of A).det := mul_one _
          _ = (Matrix.of V).det * ((Matrix.of U).det * (Matrix.of A).det) := by rw [← hdB, hdA]
          _ = (Matrix.of A).det * ((Matrix.of V).det * (Matrix.of U).det) := by ring
      exact (mul_left_cancel₀ h0 h1).symm
    have hUnz : (Matrix.of U).det ≠ 0 := fun h => by rw [h, mul_zero] at hUV; omega
    have hVnz : (Matrix.of V).det ≠ 0 := fun h => by rw [h, zero_mul] at hUV; omega
    have hU1 : (1 : Int) ≤ (Matrix.of U).det ^ 2 := by rcases lt_or_gt_of_ne hUnz with h | h <;> nlinarith
    have hV1 : (1 : Int) ≤ (Matrix.of V).det ^ 2 := by rcases lt_or_gt_of_ne hVnz with h | h <;> nlinarith
    have hsq1 : (Matrix.of V).det ^ 2 * (Matrix.of U).det ^ 2 = 1 := by
      rw [← mul_pow, hUV, one_pow]
    have hU_sq : (Matrix.of U).det ^ 2 = 1 := by nlinarith
    rw [hdB, mul_pow, hU_sq, one_mul]

private theorem qform_gramMat_eq_sqNorm {k : Nat} (B : Fin k → Fin k → Int) (x : Fin k → Int) :
    qform (gramMat B) x = squaredNorm (fun r => ∑ i : Fin k, x i * B i r) := by
  unfold qform gramMat squaredNorm; simp only [Matrix.of_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  calc ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin k, x i * (B i r * B j r) * x j
      = ∑ i : Fin k, ∑ r : Fin k, ∑ j : Fin k, x i * (B i r * B j r) * x j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, x i * (B i r * B j r) * x j := Finset.sum_comm
    _ = ∑ r : Fin k, (∑ i : Fin k, x i * B i r) ^ 2 :=
        Finset.sum_congr rfl fun r _ => by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring

-- =====================================================================
-- 1. Universal Tour-Independent LLL `gsSqQ` & `rowSqQ` Bounds
-- =====================================================================

/-- **One-Line Successive-Minima Bound:** For ANY integer row-basis `R` of `L(B0)` (`det B0 ≠ 0`),
the last Gram-Schmidt squared norm `gsSqQ R (k - 1)` never exceeds `max_i ‖B0[i]‖^2 ≤ M_init`! -/
theorem gsSqQ_last_le_of_sameRowLat {k : Nat} {R B0 : Fin k → Fin k → Int} {M_init : ℚ}
    (hk : 0 < k) (hdet0 : (Matrix.of B0).det ≠ 0) (hlat : SameRowLat R B0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ M_init) :
    gsSqQ R (k - 1) (by omega) ≤ M_init := by
  have hdetR : (Matrix.of R).det ≠ 0 := by
    have h := det_sq_eq_of_sameRowLat hlat
    intro h0; rw [h0, zero_pow (by decide)] at h
    exact hdet0 (sq_eq_zero_iff.mp h.symm)
  choose U hU using hlat.1
  let MU : Matrix (Fin k) (Fin k) Int := Matrix.of U
  have hB0_eq : Matrix.of B0 = MU * Matrix.of R := by
    ext i c; simpa [MU, Matrix.mul_apply] using hU i c
  have hdetU : MU.det ≠ 0 := by
    intro h0; apply hdet0; rw [hB0_eq, Matrix.det_mul, h0, zero_mul]
  -- Last column of MU cannot be identically zero
  have hex_i : ∃ i : Fin k, U i ⟨k - 1, by omega⟩ ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hdetU
    exact Matrix.det_eq_zero_of_column_eq_zero ⟨k - 1, by omega⟩ fun i => hall i
  obtain ⟨i, hi_nz⟩ := hex_i
  have hlast_lt : k - 1 < k := by omega
  have hgs_pos : 0 < gsSqQ R (k - 1) hlast_lt := (bStar_props R hdetR (k - 1) hlast_lt).2.1
  -- Inner product ⟨B0[i], bStar R (k-1)⟩ = U i (k-1) * gsSqQ R (k-1)
  have hdot_R : ∀ j : Fin k,
      gsDot (fun c => (R j c : ℚ)) (bStar R (k - 1) hlast_lt) =
        if j.val = k - 1 then gsSqQ R (k - 1) hlast_lt else 0 := by
    intro j
    have hdecomp : (fun c => (R j c : ℚ)) = fun c =>
        bStar R j.val j.isLt c +
        ∑ l : Fin j.val, gsMuQ R j.val l.val j.isLt (by omega) * bStar R l.val (by omega) c := by
      funext c
      conv_lhs => rw [show (R j c : ℚ) = bStar R j.val j.isLt c +
        ∑ l : Fin j.val, (gsDot (fun r => (R j r : ℚ)) (bStar R l.val (by omega)) /
          gsDot (bStar R l.val (by omega)) (bStar R l.val (by omega))) * bStar R l.val (by omega) c
        by rw [bStar]; ring]
      rfl
    rw [hdecomp]
    unfold gsDot
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    have hsum0 : ∑ c : Fin k, ∑ l : Fin j.val,
        gsMuQ R j.val l.val j.isLt (by omega) * bStar R l.val (by omega) c * bStar R (k - 1) hlast_lt c = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hfac : ∑ c : Fin k, gsMuQ R j.val l.val j.isLt (by omega) *
          bStar R l.val (by omega) c * bStar R (k - 1) hlast_lt c =
          gsMuQ R j.val l.val j.isLt (by omega) * gsDot (bStar R (k - 1) hlast_lt) (bStar R l.val (by omega)) := by
        unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hfac, (bStar_props R hdetR (k - 1) hlast_lt).1 l.val (by omega), mul_zero]
    rw [hsum0, add_zero]
    by_cases hj : j.val = k - 1
    · rw [if_pos hj]
      have hbe : bStar R j.val j.isLt = bStar R (k - 1) hlast_lt := by
        cases j with | mk jv jlt => dsimp only at hj; subst hj; rfl
      rw [hbe]; rfl
    · rw [if_neg hj]
      have hlt : j.val < k - 1 := by omega
      rw [show (∑ c : Fin k, bStar R j.val j.isLt c * bStar R (k - 1) hlast_lt c) =
            gsDot (bStar R (k - 1) hlast_lt) (bStar R j.val j.isLt) by
              unfold gsDot; exact Finset.sum_congr rfl fun c _ => mul_comm _ _]
      exact (bStar_props R hdetR (k - 1) hlast_lt).1 j.val hlt
  have hdot_B0 : gsDot (fun c => (B0 i c : ℚ)) (bStar R (k - 1) hlast_lt) =
      (U i ⟨k - 1, hlast_lt⟩ : ℚ) * gsSqQ R (k - 1) hlast_lt := by
    unfold gsDot
    have hrow : ∀ c : Fin k, (B0 i c : ℚ) = ∑ j : Fin k, (U i j : ℚ) * (R j c : ℚ) := fun c => by
      have := hU i c; exact_mod_cast this
    simp_rw [hrow, Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single ⟨k - 1, hlast_lt⟩]
    · have hfac : ∑ c : Fin k, (U i ⟨k - 1, hlast_lt⟩ : ℚ) * (R ⟨k - 1, hlast_lt⟩ c : ℚ) *
          bStar R (k - 1) hlast_lt c =
          (U i ⟨k - 1, hlast_lt⟩ : ℚ) * gsDot (fun c => (R ⟨k - 1, hlast_lt⟩ c : ℚ)) (bStar R (k - 1) hlast_lt) := by
        unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hfac, hdot_R ⟨k - 1, hlast_lt⟩, if_pos rfl]
    · intro j _ hne
      have hfac : ∑ c : Fin k, (U i j : ℚ) * (R j c : ℚ) * bStar R (k - 1) hlast_lt c =
          (U i j : ℚ) * gsDot (fun c => (R j c : ℚ)) (bStar R (k - 1) hlast_lt) := by
        unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hfac, hdot_R j, if_neg (fun h => hne (Fin.ext h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Cauchy-Schwarz over ℚ
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun c => (B0 i c : ℚ)) (bStar R (k - 1) hlast_lt)
  have hlhs : (∑ c : Fin k, (B0 i c : ℚ) * bStar R (k - 1) hlast_lt c) ^ 2 =
      (U i ⟨k - 1, hlast_lt⟩ : ℚ) ^ 2 * gsSqQ R (k - 1) hlast_lt ^ 2 := by
    have : (∑ c : Fin k, (B0 i c : ℚ) * bStar R (k - 1) hlast_lt c) =
        (U i ⟨k - 1, hlast_lt⟩ : ℚ) * gsSqQ R (k - 1) hlast_lt := hdot_B0
    rw [this, mul_pow]
  have hrhs1 : ∑ c : Fin k, (B0 i c : ℚ) ^ 2 = rowSqQ B0 i.val i.isLt := by
    rw [rowSqQ_eq_sum]
  have hrhs2 : ∑ c : Fin k, bStar R (k - 1) hlast_lt c ^ 2 = gsSqQ R (k - 1) hlast_lt := by
    unfold gsSqQ gsDot; exact Finset.sum_congr rfl fun c _ => by ring
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hu2 : (1 : ℚ) ≤ (U i ⟨k - 1, hlast_lt⟩ : ℚ) ^ 2 := by
    have : (1 : Int) ≤ U i ⟨k - 1, hlast_lt⟩ ^ 2 := by rcases lt_or_gt_of_ne hi_nz with h | h <;> nlinarith
    exact_mod_cast this
  have hgs_le_row : gsSqQ R (k - 1) hlast_lt ≤ rowSqQ B0 i.val i.isLt := by
    have h1 : gsSqQ R (k - 1) hlast_lt * gsSqQ R (k - 1) hlast_lt ≤
        rowSqQ B0 i.val i.isLt * gsSqQ R (k - 1) hlast_lt := by nlinarith
    exact le_of_mul_le_mul_right h1 hgs_pos
  exact hgs_le_row.trans (hrows0 i.val i.isLt)

/-- Universal tour-independent upper bound on `gsSqQ` and `rowSqQ` of ANY `alpha`-LLL reduced
basis `R` of `L(B0)`: `gsSqQ R r ≤ alpha^(k - 1) * M_init` and `rowSqQ R r ≤ (1 + k) * alpha^(k - 1) * M_init`. -/
theorem lll_gsSqQ_and_rowSqQ_le_init {k : Nat} {R B0 : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {P : Nat} {alpha M_init : ℚ}
    (hk : 0 < k) (hdet0 : (Matrix.of B0).det ≠ 0) (hlat : SameRowLat R B0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ M_init)
    (hM_nn : 0 ≤ M_init)
    (inv : FPCholeskyInv R MU D k P alpha) :
    (∀ r (hr : r < k), gsSqQ R r hr ≤ alpha ^ (k - 1 - r) * M_init) ∧
    (∀ r (hr : r < k), gsSqQ R r hr ≤ alpha ^ (k - 1) * M_init) ∧
    (∀ r (hr : r < k), rowSqQ R r hr ≤ (1 + (k : ℚ)) * (alpha ^ (k - 1) * M_init)) := by
  have ha1 : 1 ≤ alpha := inv.halpha_ge
  have ha0 : 0 ≤ alpha := by linarith
  have hlast := gsSqQ_last_le_of_sameRowLat hk hdet0 hlat hrows0
  have h1 : ∀ r (hr : r < k), gsSqQ R r hr ≤ alpha ^ (k - 1 - r) * M_init := fun r hr => by
    have hrat := fp_gsSqQ_ratio inv (l := r) (j := k - 1) (by omega) (by omega)
    exact hrat.trans (mul_le_mul_of_nonneg_left hlast (pow_nonneg ha0 _))
  have h2 : ∀ r (hr : r < k), gsSqQ R r hr ≤ alpha ^ (k - 1) * M_init := fun r hr => by
    have hp : alpha ^ (k - 1 - r) ≤ alpha ^ (k - 1) := pow_le_pow_right₀ ha1 (by omega)
    exact (h1 r hr).trans (mul_le_mul_of_nonneg_right hp hM_nn)
  refine ⟨h1, h2, fun r hr => ?_⟩
  rw [rowSqQ_eq_gsSqQ_add_sum R inv.hdet hr]
  have hsum : ∑ l : Fin r, gsMuQ R r l.val hr (by omega) ^ 2 * gsSqQ R l.val (by omega) ≤
      (r : ℚ) * (alpha ^ (k - 1) * M_init) := by
    calc ∑ l : Fin r, gsMuQ R r l.val hr (by omega) ^ 2 * gsSqQ R l.val (by omega)
        ≤ ∑ _l : Fin r, (1 : ℚ) * (alpha ^ (k - 1) * M_init) := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hmu := inv.hmu r l.val hr l.isLt
          have hmu2 : gsMuQ R r l.val hr (by omega) ^ 2 ≤ 1 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (gsMuQ R r l.val hr (by omega))]
          have hgs_nn : 0 ≤ gsSqQ R l.val (by omega) := (bStar_props R inv.hdet l.val (by omega)).2.1.le
          exact mul_le_mul hmu2 (h2 l.val (by omega)) hgs_nn (by norm_num)
      _ = (r : ℚ) * (alpha ^ (k - 1) * M_init) := by simp
  have hr_le : (r : ℚ) ≤ (k : ℚ) := by exact_mod_cast hr.le
  have hM2_nn : 0 ≤ alpha ^ (k - 1) * M_init := mul_nonneg (pow_nonneg ha0 _) hM_nn
  nlinarith [h2 r hr]

-- =====================================================================
-- 2. Primal Euclid Cauchy-Schwarz Bound (`gsSq R' a ≤ fpProjQForm R a q x`)
-- =====================================================================

/-- If `SameRowBlock a q R R'`, `g ≠ 0`, and `g * R'[a] = ∑_{t < q} x t * R[a + t]`,
then `gsSq (rowToCol R') a ≤ (fpProjQForm R a q haq x : ℝ)`! -/
theorem gsSq_le_fpProjQForm_of_primal_euclid {k a q : Nat} {R R' : Fin k → Fin k → Int}
    {x : Nat → Int} {g : Int}
    (hq : 1 ≤ q) (haq : a + q ≤ k) (hdetR : (Matrix.of R).det ≠ 0)
    (hblk : SameRowBlock a q R R') (hgnz : g ≠ 0)
    (hcomb : ∀ c : Fin k, g * R' ⟨a, by omega⟩ c =
      ∑ t ∈ Finset.range q, if ht : t < q then x t * R ⟨a + t, by omega⟩ c else 0) :
    gsSq (rowToCol R') a ≤ (fpProjQForm R a q haq x : ℝ) := by
  have hdetR' : (Matrix.of R').det ≠ 0 := by
    have h := det_sq_eq_of_sameRowLat hblk.sameLat
    intro h0; rw [h0, zero_pow (by decide)] at h
    exact hdetR (sq_eq_zero_iff.mp h)
  have ha_lt : a < k := by omega
  rw [gsSq_rowToCol_eq_gsSqQ R' hdetR' ha_lt]
  suffices hQ : gsSqQ R' a ha_lt ≤ fpProjQForm R a q haq x by exact_mod_cast hQ
  have hgs'_pos : 0 < gsSqQ R' a ha_lt := (bStar_props R' hdetR' a ha_lt).2.1
  -- Step 1: `bStar R' a` is orthogonal to `bStar R l` for all `l < a` (since `R'` agrees with `R` on `< a`).
  have horth_lt : ∀ l (hl : l < a), gsDot (bStar R l (by omega)) (bStar R' a ha_lt) = 0 := by
    intro l hl
    obtain ⟨_, _, cvec, _, hc0, hbs_eq⟩ := bStar_props R hdetR l (by omega)
    have hdot_R' : ∀ j : Fin k, j.val < a → gsDot (fun c => (R' j c : ℚ)) (bStar R' a ha_lt) = 0 := by
      intro j hj
      have hdecomp : (fun c => (R' j c : ℚ)) = fun c =>
          bStar R' j.val j.isLt c +
          ∑ m : Fin j.val, gsMuQ R' j.val m.val j.isLt (by omega) * bStar R' m.val (by omega) c := by
        funext c
        conv_lhs => rw [show (R' j c : ℚ) = bStar R' j.val j.isLt c +
          ∑ m : Fin j.val, (gsDot (fun r => (R' j r : ℚ)) (bStar R' m.val (by omega)) /
            gsDot (bStar R' m.val (by omega)) (bStar R' m.val (by omega))) * bStar R' m.val (by omega) c
          by rw [bStar]; ring]
        rfl
      rw [hdecomp]; unfold gsDot
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      have h1 : ∑ c : Fin k, bStar R' j.val j.isLt c * bStar R' a ha_lt c = 0 := by
        rw [show (∑ c : Fin k, bStar R' j.val j.isLt c * bStar R' a ha_lt c) =
          gsDot (bStar R' a ha_lt) (bStar R' j.val j.isLt) by
            unfold gsDot; exact Finset.sum_congr rfl fun c _ => mul_comm _ _]
        exact (bStar_props R' hdetR' a ha_lt).1 j.val hj
      have h2 : ∑ c : Fin k, ∑ m : Fin j.val,
          gsMuQ R' j.val m.val j.isLt (by omega) * bStar R' m.val (by omega) c * bStar R' a ha_lt c = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun m _ => ?_
        have hfac : ∑ c : Fin k, gsMuQ R' j.val m.val j.isLt (by omega) *
            bStar R' m.val (by omega) c * bStar R' a ha_lt c =
            gsMuQ R' j.val m.val j.isLt (by omega) * gsDot (bStar R' a ha_lt) (bStar R' m.val (by omega)) := by
          unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [hfac, (bStar_props R' hdetR' a ha_lt).1 m.val (by omega), mul_zero]
      rw [h1, h2, add_zero]
    unfold gsDot
    simp_rw [hbs_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hjl : j.val ≤ l
    · have hfac : ∑ c : Fin k, cvec j * (R j c : ℚ) * bStar R' a ha_lt c =
          cvec j * gsDot (fun c => (R' j c : ℚ)) (bStar R' a ha_lt) := by
        unfold gsDot; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hblk.fixLeft j (by omega)]; ring
      rw [hfac, hdot_R' j (by omega), mul_zero]
    · rw [hc0 j (by omega)]
      simp
  -- Step 2: Decompose w = ∑_{t < q} x_t R[a+t] into `< a` component + projected block vector `vProj`
  let u : Nat → ℚ := fun r =>
    if hr : r < q then
      (x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
        if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0
    else 0
  let vProj : Fin k → ℚ := fun c =>
    ∑ r ∈ Finset.range q, if hr : r < q then u r * bStar R (a + r) (by omega) c else 0
  have hvProj_sq : gsDot vProj vProj = fpProjQForm R a q haq x := by
    unfold gsDot fpProjQForm vProj
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrq := Finset.mem_range.mp hr
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single r]
    · simp only [dif_pos hrq, u]
      have hfac : ∑ c : Fin k,
          ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) *
            bStar R (a + r) (by omega) c *
          (((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) *
            bStar R (a + r) (by omega) c) =
          gsSqQ R (a + r) (by omega) *
          ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 := by
        unfold gsSqQ gsDot; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by ring
      exact hfac
    · intro r2 hr2 hne
      have hr2q := Finset.mem_range.mp hr2
      simp only [dif_pos hrq, dif_pos hr2q]
      have hfac : ∑ c : Fin k, u r * bStar R (a + r) (by omega) c * (u r2 * bStar R (a + r2) (by omega) c) =
          u r * u r2 * gsDot (bStar R (a + r) (by omega)) (bStar R (a + r2) (by omega)) := by
        unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hfac]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [(bStar_props R hdetR (a + r) (by omega)).1 (a + r2) (by omega), mul_zero]
      · rw [gsDot_comm, (bStar_props R hdetR (a + r2) (by omega)).1 (a + r) (by omega), mul_zero]
    · intro h; exact absurd hr h
  -- Step 3: `gsDot vProj (bStar R' a) = g * gsSqQ R' a`
  have hdot_vProj : gsDot vProj (bStar R' a ha_lt) = (g : ℚ) * gsSqQ R' a ha_lt := by
    -- Compute `gsDot (fun c => g * R'[a] c) (bStar R' a)` two ways!
    have hway1 : gsDot (fun c => (g : ℚ) * (R' ⟨a, ha_lt⟩ c : ℚ)) (bStar R' a ha_lt) =
        (g : ℚ) * gsSqQ R' a ha_lt := by
      have hdecomp : (fun c => (R' ⟨a, ha_lt⟩ c : ℚ)) = fun c =>
          bStar R' a ha_lt c + ∑ m : Fin a, gsMuQ R' a m.val ha_lt (by omega) * bStar R' m.val (by omega) c := by
        funext c
        conv_lhs => rw [show (R' ⟨a, ha_lt⟩ c : ℚ) = bStar R' a ha_lt c +
          ∑ m : Fin a, (gsDot (fun r => (R' ⟨a, ha_lt⟩ r : ℚ)) (bStar R' m.val (by omega)) /
            gsDot (bStar R' m.val (by omega)) (bStar R' m.val (by omega))) * bStar R' m.val (by omega) c
          by rw [bStar]; ring]
        rfl
      have hfac : gsDot (fun c => (g : ℚ) * (R' ⟨a, ha_lt⟩ c : ℚ)) (bStar R' a ha_lt) =
          (g : ℚ) * gsDot (fun c => (R' ⟨a, ha_lt⟩ c : ℚ)) (bStar R' a ha_lt) := by
        unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hfac, hdecomp]
      congr 1
      unfold gsDot gsSqQ
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      have h0 : ∑ c : Fin k, ∑ m : Fin a,
          gsMuQ R' a m.val ha_lt (by omega) * bStar R' m.val (by omega) c * bStar R' a ha_lt c = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun m _ => ?_
        have hf : ∑ c : Fin k, gsMuQ R' a m.val ha_lt (by omega) *
            bStar R' m.val (by omega) c * bStar R' a ha_lt c =
            gsMuQ R' a m.val ha_lt (by omega) * gsDot (bStar R' a ha_lt) (bStar R' m.val (by omega)) := by
          unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [hf, (bStar_props R' hdetR' a ha_lt).1 m.val m.isLt, mul_zero]
      rw [h0, add_zero]; rfl
    have hway2 : gsDot (fun c => (g : ℚ) * (R' ⟨a, ha_lt⟩ c : ℚ)) (bStar R' a ha_lt) =
        gsDot vProj (bStar R' a ha_lt) := by
      have hcombQ : ∀ c : Fin k, (g : ℚ) * (R' ⟨a, ha_lt⟩ c : ℚ) =
          ∑ t ∈ Finset.range q, if ht : t < q then (x t : ℚ) * (R ⟨a + t, by omega⟩ c : ℚ) else 0 := fun c => by
        have := hcomb c
        have hcast : ((g * R' ⟨a, ha_lt⟩ c : Int) : ℚ) =
            ((∑ t ∈ Finset.range q, if ht : t < q then x t * R ⟨a + t, by omega⟩ c else 0 : Int) : ℚ) := by
          exact_mod_cast this
        simpa only [Int.cast_mul, Int.cast_sum, apply_dite Int.cast, Int.cast_zero] using hcast
      -- Expand each `R[a+t]` via `bStar R` and drop `< a` terms using `horth_lt`
      have hdot_t : ∀ t (ht : t < q),
          gsDot (fun c => (R ⟨a + t, by omega⟩ c : ℚ)) (bStar R' a ha_lt) =
            gsDot (bStar R (a + t) (by omega)) (bStar R' a ha_lt) +
            ∑ r ∈ Finset.range t, if hr : r < t then
              gsMuQ R (a + t) (a + r) (by omega) (by omega) *
                gsDot (bStar R (a + r) (by omega)) (bStar R' a ha_lt) else 0 := by
        intro t ht
        have hdecomp : (fun c => (R ⟨a + t, by omega⟩ c : ℚ)) = fun c =>
            bStar R (a + t) (by omega) c +
            ∑ l : Fin (a + t), gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c := by
          funext c
          conv_lhs => rw [show (R ⟨a + t, by omega⟩ c : ℚ) = bStar R (a + t) (by omega) c +
            ∑ l : Fin (a + t), (gsDot (fun r => (R ⟨a + t, by omega⟩ r : ℚ)) (bStar R l.val (by omega)) /
              gsDot (bStar R l.val (by omega)) (bStar R l.val (by omega))) * bStar R l.val (by omega) c
            by rw [bStar]; ring]
          rfl
        rw [hdecomp]; unfold gsDot
        simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        have hsum_range := Fin.sum_univ_eq_sum_range (n := a + t) (fun l =>
          if hl : l < a + t then
            gsMuQ R (a + t) l (by omega) (by omega) * gsDot (bStar R l (by omega)) (bStar R' a ha_lt)
          else 0)
        have h1 : (∑ l : Fin (a + t), ∑ c : Fin k,
            gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c * bStar R' a ha_lt c) =
            ∑ l ∈ Finset.range (a + t),
              if hl : l < a + t then
                gsMuQ R (a + t) l (by omega) (by omega) * gsDot (bStar R l (by omega)) (bStar R' a ha_lt)
              else 0 := by
          rw [← hsum_range]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [dif_pos l.isLt]
          unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [h1, Finset.sum_range_add]
        have hlo0 : ∑ l ∈ Finset.range a,
            (if hl : l < a + t then
              gsMuQ R (a + t) l (by omega) (by omega) * gsDot (bStar R l (by omega)) (bStar R' a ha_lt)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          have hla := Finset.mem_range.mp hl
          rw [dif_pos (by omega), horth_lt l hla, mul_zero]
        rw [hlo0, zero_add]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrt := Finset.mem_range.mp hr
        rw [dif_pos (by omega), dif_pos hrt]; rfl
      unfold gsDot
      simp_rw [hcombQ, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hlhs_eq : ∑ t ∈ Finset.range q,
            ∑ c : Fin k, (if ht : t < q then (x t : ℚ) * (R ⟨a + t, by omega⟩ c : ℚ) else 0) * bStar R' a ha_lt c =
          ∑ t ∈ Finset.range q, if ht : t < q then
            (x t : ℚ) * (gsDot (bStar R (a + t) (by omega)) (bStar R' a ha_lt) +
              ∑ r ∈ Finset.range t, if hr : r < t then gsMuQ R (a + t) (a + r) (by omega) (by omega) *
                gsDot (bStar R (a + r) (by omega)) (bStar R' a ha_lt) else 0) else 0 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have htq := Finset.mem_range.mp ht
        simp only [dif_pos htq]
        have hfac : ∑ c : Fin k, (x t : ℚ) * (R ⟨a + t, by omega⟩ c : ℚ) * bStar R' a ha_lt c =
            (x t : ℚ) * gsDot (fun c => (R ⟨a + t, by omega⟩ c : ℚ)) (bStar R' a ha_lt) := by
          unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [hfac, hdot_t t htq]
      rw [hlhs_eq]
      -- Swap double sum to match `gsDot vProj (bStar R' a)`
      have hrhs_eq : ∑ c : Fin k, vProj c * bStar R' a ha_lt c =
          ∑ r ∈ Finset.range q, if hr : r < q then
            u r * gsDot (bStar R (a + r) (by omega)) (bStar R' a ha_lt) else 0 := by
        dsimp only [vProj]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrq := Finset.mem_range.mp hr
        simp only [dif_pos hrq]
        unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hrhs_eq]
      have hsplit1 : (∑ t ∈ Finset.range q, if ht : t < q then
            (x t : ℚ) * (gsDot (bStar R (a + t) (by omega)) (bStar R' a ha_lt) +
              ∑ r ∈ Finset.range t, if hr : r < t then gsMuQ R (a + t) (a + r) (by omega) (by omega) *
                gsDot (bStar R (a + r) (by omega)) (bStar R' a ha_lt) else 0) else 0) =
          (∑ t ∈ Finset.range q, if ht : t < q then
            (x t : ℚ) * gsDot (bStar R (a + t) (by omega)) (bStar R' a ha_lt) else 0) +
          (∑ t ∈ Finset.range q, ∑ r ∈ Finset.range q, if htr : r < t ∧ t < q then
            (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) *
              gsDot (bStar R (a + r) (by omega)) (bStar R' a ha_lt) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htq := Finset.mem_range.mp ht
        simp only [dif_pos htq, mul_add, Finset.mul_sum]
        congr 1
        have hfilt : (Finset.range q).filter (· < t) = Finset.range t := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hrt : r < t
        · rw [if_pos hrt, dif_pos hrt, dif_pos ⟨hrt, htq⟩]; ring
        · rw [if_neg hrt, dif_neg (by omega)]
      rw [hsplit1, Finset.sum_comm (s := Finset.range q) (t := Finset.range q), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrq := Finset.mem_range.mp hr
      simp only [dif_pos hrq, u, add_mul, Finset.sum_mul]
      congr 1
      have hfilt : (Finset.range q).filter (fun t => r < t) = Finset.Ico (r + 1) q := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htq := Finset.mem_range.mp ht
      by_cases hrt : r < t
      · rw [if_pos hrt, dif_pos ⟨hrt, htq⟩, dif_pos htq]
      · rw [if_neg hrt, dif_neg (by omega)]
    rw [← hway2, hway1]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) vProj (bStar R' a ha_lt)
  have hlhs : (∑ c : Fin k, vProj c * bStar R' a ha_lt c) ^ 2 = (g : ℚ) ^ 2 * gsSqQ R' a ha_lt ^ 2 := by
    have : (∑ c : Fin k, vProj c * bStar R' a ha_lt c) = (g : ℚ) * gsSqQ R' a ha_lt := hdot_vProj
    rw [this, mul_pow]
  have hr1 : ∑ c : Fin k, vProj c ^ 2 = fpProjQForm R a q haq x := by
    rw [← hvProj_sq]; unfold gsDot; exact Finset.sum_congr rfl fun c _ => by ring
  have hr2 : ∑ c : Fin k, bStar R' a ha_lt c ^ 2 = gsSqQ R' a ha_lt := by
    unfold gsSqQ gsDot; exact Finset.sum_congr rfl fun c _ => by ring
  rw [hlhs, hr1, hr2] at hcs
  have hg2 : (1 : ℚ) ≤ (g : ℚ) ^ 2 := by
    have : (1 : Int) ≤ g ^ 2 := by rcases lt_or_gt_of_ne hgnz with h | h <;> nlinarith
    exact_mod_cast this
  have h1 : gsSqQ R' a ha_lt * gsSqQ R' a ha_lt ≤ fpProjQForm R a q haq x * gsSqQ R' a ha_lt := by nlinarith
  exact le_of_mul_le_mul_right h1 hgs'_pos

-- =====================================================================
-- 3. Universal `dim-16` Cohn-Elkies Existence (Primal & Dual Blocks)
-- =====================================================================

/-- Strict upper bound `H_16 = 1.740117` above `cohnElkiesWitness_dim16_tight.hermiteFactor`. -/
noncomputable def h16CE : ℝ := 1740117 / 1000000

theorem h16CE_pos : (0 : ℝ) < h16CE := by unfold h16CE; norm_num

theorem h16CE_gt : CohnElkies.cohnElkiesWitness_dim16_tight.hermiteFactor < h16CE := by
  have h := CohnElkies.hermiteFactor_dim16_tight_le
  unfold h16CE; linarith

private theorem exists_short_primal_cohnElkies {K k a : Nat} (hK : 0 < K)
    (w : CohnElkies.CohnElkiesWitness K) {H : ℝ} (hH : w.hermiteFactor < H)
    {R : Fin k → Fin k → Int} (haK : a + K ≤ k) (hdet : (Matrix.of R).det ≠ 0) :
    ∃ y : Nat → Int,
      (∃ t < K, y t ≠ 0) ∧
      (fpProjQForm R a K haK y : ℝ) ≤ gsSq (rowToCol R) a ∧
      (fpProjQForm R a K haK y : ℝ) ≤
        H ^ 2 * (∏ j ∈ Finset.range K, gsSq (rowToCol R) (a + j)) ^ ((1 : ℝ) / (K : ℝ)) := by
  let M : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun s t =>
    if hst : s.val < t.val then
      Real.sqrt (gsSq (rowToCol R) (a + s.val)) * (gsMuQ R (a + t.val) (a + s.val) (by omega) (by omega) : ℝ)
    else if s.val = t.val then
      Real.sqrt (gsSq (rowToCol R) (a + s.val))
    else 0
  have hgs_pos : ∀ s : Fin K, 0 < gsSq (rowToCol R) (a + s.val) := fun s => by
    rw [gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]
    exact_mod_cast (bStar_props R hdet (a + s.val) (by omega)).2.1
  have hM_ut : M.BlockTriangular id := by
    intro s t hst
    simp only [M, Matrix.of_apply]
    have hlt : t.val < s.val := hst
    rw [dite_eq_right (by omega), ite_eq_right (by omega)]
  have hM_det : M.det = ∏ s : Fin K, Real.sqrt (gsSq (rowToCol R) (a + s.val)) := by
    rw [Matrix.det_of_isUpperTriangular hM_ut]
    refine Finset.prod_congr rfl fun s _ => by simp [M]
  have hM_det_pos : 0 < M.det := by
    rw [hM_det]; exact Finset.prod_pos fun s _ => Real.sqrt_pos.mpr (hgs_pos s)
  obtain ⟨z, hz_ne, hz_lt⟩ := exists_short_realMatrix_of_cohnElkies hK w hM_det_pos.ne' hH
  let yz : Nat → Int := fun t => if ht : t < K then z ⟨t, ht⟩ else 0
  have hyz_form : (fpProjQForm R a K haK yz : ℝ) =
      ∑ s : Fin K, (∑ r : Fin K, M s r * (z r : ℝ)) ^ 2 := by
    unfold fpProjQForm
    rw [← Fin.sum_univ_eq_sum_range (n := K)]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [dite_eq_left s.isLt]
    push_cast
    rw [← gsSq_rowToCol_eq_gsSqQ (j := a + s.val) R hdet (by omega)]
    have hsum_r : ∑ r : Fin K, M s r * (z r : ℝ) =
        Real.sqrt (gsSq (rowToCol R) (a + s.val)) *
          ((yz s.val : ℝ) + ∑ t ∈ Finset.Ico (s.val + 1) K,
            if ht : t < K then (yz t : ℝ) * (gsMuQ R (a + t) (a + s.val) (by omega) (by omega) : ℝ) else 0) := by
      have h1 := Fin.sum_univ_eq_sum_range (n := K) (fun r =>
        if hr : r < K then M s ⟨r, hr⟩ * (z ⟨r, hr⟩ : ℝ) else 0)
      have h2 : ∑ r : Fin K, M s r * (z r : ℝ) =
          ∑ r ∈ Finset.range K, if hr : r < K then M s ⟨r, hr⟩ * (z ⟨r, hr⟩ : ℝ) else 0 := by
        rw [← h1]; refine Finset.sum_congr rfl fun r _ => by rw [dite_eq_left r.isLt]
      rw [h2]
      have hmem : s.val ∈ Finset.range K := Finset.mem_range.mpr s.isLt
      rw [← Finset.add_sum_erase _ _ hmem, dite_eq_left s.isLt]
      have hdiag : M s s * (z s : ℝ) = Real.sqrt (gsSq (rowToCol R) (a + s.val)) * (yz s.val : ℝ) := by
        simp [M, yz, s.isLt]
      rw [hdiag, mul_add]
      have hfilt : ((Finset.range K).erase s.val).filter (fun r => s.val < r) = Finset.Ico (s.val + 1) K := by
        ext r; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
      have htail : (∑ r ∈ (Finset.range K).erase s.val,
            if hr : r < K then M s ⟨r, hr⟩ * (z ⟨r, hr⟩ : ℝ) else 0) =
          Real.sqrt (gsSq (rowToCol R) (a + s.val)) * ∑ t ∈ Finset.Ico (s.val + 1) K,
            if ht : t < K then (yz t : ℝ) * (gsMuQ R (a + t) (a + s.val) (by omega) (by omega) : ℝ) else 0 := by
        rw [Finset.mul_sum, ← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hne := (Finset.mem_erase.mp hr).1
        have hrK := Finset.mem_range.mp (Finset.mem_erase.mp hr).2
        by_cases hlt : s.val < r
        · rw [ite_eq_left hlt, dite_eq_left hrK, dite_eq_left hrK]
          simp only [M, Matrix.of_apply, dite_eq_left hlt, yz, dite_eq_left hrK]; ring
        · rw [ite_eq_right hlt, dite_eq_left hrK]
          simp only [M, Matrix.of_apply, dite_eq_right hlt, ite_eq_right (fun h : s.val = r => hne h.symm), zero_mul]
      rw [htail]
    rw [hsum_r, mul_pow, Real.sq_sqrt (hgs_pos s).le]
    congr 2; congr 1
    refine Finset.sum_congr rfl fun t _ => by by_cases ht : t < K <;> simp [ht]
  have hdet_rpow : |M.det| ^ ((2 : ℝ) / (K : ℝ)) =
      (∏ j ∈ Finset.range K, gsSq (rowToCol R) (a + j)) ^ ((1 : ℝ) / (K : ℝ)) := by
    rw [abs_of_pos hM_det_pos, hM_det]
    have hprod_sqrt : (∏ s : Fin K, Real.sqrt (gsSq (rowToCol R) (a + s.val))) ^ 2 =
        ∏ j ∈ Finset.range K, gsSq (rowToCol R) (a + j) := by
      rw [← Finset.prod_pow, ← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun s _ => Real.sq_sqrt (hgs_pos s).le
    have hnn : 0 ≤ ∏ s : Fin K, Real.sqrt (gsSq (rowToCol R) (a + s.val)) :=
      Finset.prod_nonneg fun s _ => Real.sqrt_nonneg _
    rw [← hprod_sqrt, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
    congr 1; push_cast; ring
  have hyz_bound : (fpProjQForm R a K haK yz : ℝ) <
      H ^ 2 * (∏ j ∈ Finset.range K, gsSq (rowToCol R) (a + j)) ^ ((1 : ℝ) / (K : ℝ)) := by
    rw [hyz_form, ← hdet_rpow]; exact hz_lt
  by_cases hle : (fpProjQForm R a K haK yz : ℝ) ≤ gsSq (rowToCol R) a
  · have hyz_nz : ∃ t < K, yz t ≠ 0 := by
      by_contra h0; push Not at h0; apply hz_ne; funext t
      have := h0 t.val t.isLt; simpa [yz, t.isLt] using this
    exact ⟨yz, hyz_nz, hle, hyz_bound.le⟩
  · let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
    have he0_form : (fpProjQForm R a K haK e0 : ℝ) = gsSq (rowToCol R) a := by
      rw [gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]
      suffices hQ : fpProjQForm R a K haK e0 = gsSqQ R a (by omega) by exact_mod_cast hQ
      unfold fpProjQForm
      rw [Finset.sum_eq_single 0]
      · simp only [hK, dite_true, Nat.add_zero]
        have hsum0 : ∑ t ∈ Finset.Ico 1 K,
            (if ht : t < K then (e0 t : ℚ) * gsMuQ R (a + t) a (by omega) (by omega) else 0) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          have ht1 := (Finset.mem_Ico.mp ht).1
          simp [e0, show t ≠ 0 by omega]
        rw [hsum0]; simp [e0]
      · intro r hr hne
        have hrK := Finset.mem_range.mp hr
        simp only [hrK, dite_true]
        have hsum0 : ∑ t ∈ Finset.Ico (r + 1) K,
            (if ht : t < K then (e0 t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          have ht1 := (Finset.mem_Ico.mp ht).1
          simp [e0, show t ≠ 0 by omega]
        rw [hsum0]; simp [e0, hne]
      · intro h; exact absurd (Finset.mem_range.mpr hK) h
    exact ⟨e0, ⟨0, hK, by simp [e0]⟩, he0_form.le, by linarith⟩

/-- **Primal `dim-16` Cohn-Elkies Existence:** On any nonsingular block `[a, a+16)`, there exists a
nonzero integer vector `y` (supported on `[0, 16)`) satisfying BOTH:
1. `fpProjQForm R a 16 y ≤ gsSq (rowToCol R) a`, and
2. `fpProjQForm R a 16 y ≤ h16CE^2 * (∏ j < 16, gsSq (rowToCol R) (a + j))^(1/16)`! -/
theorem exists_short_primal_cohnElkies16 {k a : Nat} {R : Fin k → Fin k → Int}
    (haK : a + DBKZ_K ≤ k) (hdet : (Matrix.of R).det ≠ 0) :
    ∃ y : Nat → Int,
      (∃ t < DBKZ_K, y t ≠ 0) ∧
      (fpProjQForm R a DBKZ_K haK y : ℝ) ≤ gsSq (rowToCol R) a ∧
      (fpProjQForm R a DBKZ_K haK y : ℝ) ≤
        h16CE ^ 2 * (∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R) (a + j)) ^ ((1 : ℝ) / (DBKZ_K : ℝ)) :=
  exists_short_primal_cohnElkies (K := DBKZ_K) (by decide) CohnElkies.cohnElkiesWitness_dim16_tight
    h16CE_gt haK hdet

private theorem exists_short_dual_cohnElkies {K k a : Nat} (hK : 0 < K)
    (w : CohnElkies.CohnElkiesWitness K) {H : ℝ} (hH : w.hermiteFactor < H)
    {R : Fin k → Fin k → Int} (haK : a + K ≤ k) (hdet : (Matrix.of R).det ≠ 0) :
    ∃ z : Nat → Int,
      (∃ t < K, z t ≠ 0) ∧
      ∑ c : Fin k, dualVecOfU R a K haK (fun r => (z (K - 1 - r) : ℝ)) c ^ 2 ≤
        1 / gsSq (rowToCol R) (a + (K - 1)) ∧
      ∑ c : Fin k, dualVecOfU R a K haK (fun r => (z (K - 1 - r) : ℝ)) c ^ 2 ≤
        H ^ 2 * (∏ j ∈ Finset.range K, gsSq (rowToCol R) (a + j))⁻¹ ^ ((1 : ℝ) / (K : ℝ)) := by
  have hgs_pos : ∀ s : Fin K, 0 < gsSq (rowToCol R) (a + s.val) := fun s => by
    rw [gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]
    exact_mod_cast (bStar_props R hdet (a + s.val) (by omega)).2.1
  let L : Nat → Nat → ℝ := fun i j =>
    if h : i < K ∧ j < K then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
  let Lmat : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun s t =>
    if t.val < s.val then L s.val t.val else if s = t then 1 else 0
  have hLt_ut : Lmatᵀ.BlockTriangular id := by
    intro s t hst
    simp only [Lmat, Matrix.transpose_apply, Matrix.of_apply]
    have hlt : t.val < s.val := hst
    rw [ite_eq_right (by omega), ite_eq_right (fun h => by have := congrArg Fin.val h; omega)]
  have hLdet : Lmat.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hLt_ut]
    refine Finset.prod_eq_one fun s _ => by simp [Lmat]
  have hLunit : IsUnit Lmat.det := by rw [hLdet]; exact isUnit_one
  let Dinv : Matrix (Fin K) (Fin K) ℝ :=
    Matrix.diagonal fun s => (Real.sqrt (gsSq (rowToCol R) (a + s.val)))⁻¹
  let M : Matrix (Fin K) (Fin K) ℝ := Dinv * Lmat⁻¹
  have hM_det : M.det = ∏ s : Fin K, (Real.sqrt (gsSq (rowToCol R) (a + s.val)))⁻¹ := by
    simp only [M, Matrix.det_mul, Dinv, Matrix.det_diagonal, Matrix.det_nonsing_inv, hLdet,
      Ring.inverse_one, mul_one]
  have hM_det_pos : 0 < M.det := by
    rw [hM_det]; exact Finset.prod_pos fun s _ => inv_pos.mpr (Real.sqrt_pos.mpr (hgs_pos s))
  obtain ⟨uZ, huZ_ne, huZ_lt⟩ := exists_short_realMatrix_of_cohnElkies hK w hM_det_pos.ne' hH
  let z0 : Nat → Int := fun t => if ht : t < K then uZ ⟨K - 1 - t, by omega⟩ else 0
  let u0 : Nat → ℝ := fun r => (z0 (K - 1 - r) : ℝ)
  have hu0_fin : ∀ r : Fin K, u0 r.val = (uZ r : ℝ) := fun r => by
    simp only [u0, z0, show K - 1 - r.val < K by omega, dite_true,
      show K - 1 - (K - 1 - r.val) = r.val by omega, Fin.eta]
  have hmul_eq : ∀ s : Fin K, (Lmat⁻¹ *ᵥ fun r => (uZ r : ℝ)) s = fwdSub L u0 s.val := by
    have hLmul : Lmat *ᵥ (fun s : Fin K => fwdSub L u0 s.val) = fun r : Fin K => (uZ r : ℝ) := by
      funext s
      rw [Matrix.mulVec, dotProduct]
      have h1 := Fin.sum_univ_eq_sum_range (n := K) (fun t =>
        if ht : t < K then Lmat s ⟨t, ht⟩ * fwdSub L u0 t else 0)
      have h2 : ∑ t : Fin K, Lmat s t * fwdSub L u0 t.val =
          ∑ t ∈ Finset.range K, if ht : t < K then Lmat s ⟨t, ht⟩ * fwdSub L u0 t else 0 := by
        rw [← h1]; refine Finset.sum_congr rfl fun t _ => by rw [dite_eq_left t.isLt]
      rw [h2]
      have hmem : s.val ∈ Finset.range K := Finset.mem_range.mpr s.isLt
      rw [← Finset.add_sum_erase _ _ hmem, dite_eq_left s.isLt]
      have hdiag : Lmat s s * fwdSub L u0 s.val = fwdSub L u0 s.val := by simp [Lmat]
      rw [hdiag]
      have hfilt : ((Finset.range K).erase s.val).filter (· < s.val) = Finset.range s.val := by
        ext t; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]; omega
      have hrest : ∑ t ∈ (Finset.range K).erase s.val,
            (if ht : t < K then Lmat s ⟨t, ht⟩ * fwdSub L u0 t else 0) =
          ∑ t ∈ Finset.range s.val, L s.val t * fwdSub L u0 t := by
        rw [← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hne := (Finset.mem_erase.mp ht).1
        have htK := Finset.mem_range.mp (Finset.mem_erase.mp ht).2
        by_cases hlt : t < s.val
        · rw [ite_eq_left hlt, dite_eq_left htK]
          simp only [Lmat, Matrix.of_apply, ite_eq_left hlt]
        · rw [ite_eq_right hlt, dite_eq_left htK]
          have hfin_ne : s ≠ ⟨t, htK⟩ := fun h => hne (congrArg Fin.val h).symm
          simp only [Lmat, Matrix.of_apply, ite_eq_right hlt, ite_eq_right hfin_ne, zero_mul]
      rw [hrest, fwdSub_spec L u0 s.val, hu0_fin s]
    intro s
    have hinv := congrArg (Lmat⁻¹ *ᵥ ·) hLmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Lmat hLunit, Matrix.one_mulVec] at hinv
    exact (congrFun hinv s).symm
  have hnorm_z0 : ∑ c : Fin k, dualVecOfU R a K haK u0 c ^ 2 =
      ∑ s : Fin K, (∑ r : Fin K, M s r * (uZ r : ℝ)) ^ 2 := by
    rw [dualVecOfU_normSq haK hdet u0]
    rw [← Fin.sum_univ_eq_sum_range (n := K)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hrow : ∑ r : Fin K, M s r * (uZ r : ℝ) =
        (Real.sqrt (gsSq (rowToCol R) (a + s.val)))⁻¹ * fwdSub L u0 s.val := by
      have : ∑ r : Fin K, M s r * (uZ r : ℝ) = (M *ᵥ fun r => (uZ r : ℝ)) s := rfl
      rw [this, show M *ᵥ (fun r => (uZ r : ℝ)) = Dinv *ᵥ (Lmat⁻¹ *ᵥ fun r => (uZ r : ℝ)) by
        simp only [M, Matrix.mulVec_mulVec]]
      simp only [Dinv, Matrix.mulVec_diagonal, hmul_eq s]
    rw [hrow, mul_pow, inv_pow, Real.sq_sqrt (hgs_pos s).le]; ring
  have hdet_rpow : |M.det| ^ ((2 : ℝ) / (K : ℝ)) =
      (∏ j ∈ Finset.range K, gsSq (rowToCol R) (a + j))⁻¹ ^ ((1 : ℝ) / (K : ℝ)) := by
    rw [abs_of_pos hM_det_pos, hM_det]
    have hprod_sqrt : (∏ s : Fin K, (Real.sqrt (gsSq (rowToCol R) (a + s.val)))⁻¹) ^ 2 =
        (∏ j ∈ Finset.range K, gsSq (rowToCol R) (a + j))⁻¹ := by
      rw [← Finset.prod_pow, ← Fin.prod_univ_eq_prod_range, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun s _ => by rw [inv_pow, Real.sq_sqrt (hgs_pos s).le]
    have hnn : 0 ≤ ∏ s : Fin K, (Real.sqrt (gsSq (rowToCol R) (a + s.val)))⁻¹ :=
      Finset.prod_nonneg fun s _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [← hprod_sqrt, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
    congr 1; push_cast; ring
  have hz0_bound : ∑ c : Fin k, dualVecOfU R a K haK u0 c ^ 2 <
      H ^ 2 * (∏ j ∈ Finset.range K, gsSq (rowToCol R) (a + j))⁻¹ ^ ((1 : ℝ) / (K : ℝ)) := by
    rw [hnorm_z0, ← hdet_rpow]; exact huZ_lt
  by_cases hle : ∑ c : Fin k, dualVecOfU R a K haK u0 c ^ 2 ≤
      1 / gsSq (rowToCol R) (a + (K - 1))
  · have hz0_nz : ∃ t < K, z0 t ≠ 0 := by
      by_contra h0; push Not at h0; apply huZ_ne; funext r
      have := h0 (K - 1 - r.val) (by omega)
      simpa [z0, show K - 1 - r.val < K by omega, show K - 1 - (K - 1 - r.val) = r.val by omega] using this
    exact ⟨z0, hz0_nz, hle, hz0_bound.le⟩
  · let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
    let ue : Nat → ℝ := fun r => (e0 (K - 1 - r) : ℝ)
    have hfwd_zero : ∀ s < K - 1, fwdSub L ue s = 0 := by
      intro s
      induction s using Nat.strong_induction_on with
      | ind s ih =>
        intro hsK
        rw [fwdSub]
        have hue0 : ue s = 0 := by simp [ue, e0, show K - 1 - s ≠ 0 by omega]
        rw [hue0, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj := Finset.mem_range.mp j.property
        rw [ih j.val hj (by omega), mul_zero]
    have hfwd_last : fwdSub L ue (K - 1) = 1 := by
      rw [fwdSub]
      have hue1 : ue (K - 1) = 1 := by simp [ue, e0]
      have hsum0 : ∑ j ∈ (Finset.range (K - 1)).attach, L (K - 1) j.val * fwdSub L ue j.val = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hfwd_zero j.val (Finset.mem_range.mp j.property), mul_zero]
      rw [hue1, hsum0, sub_zero]
    have he0_norm : ∑ c : Fin k, dualVecOfU R a K haK ue c ^ 2 =
        1 / gsSq (rowToCol R) (a + (K - 1)) := by
      rw [dualVecOfU_normSq haK hdet ue]
      rw [Finset.sum_eq_single (K - 1)]
      · rw [hfwd_last, one_pow]
      · intro s hs hne
        have hsK := Finset.mem_range.mp hs
        rw [hfwd_zero s (by omega), zero_pow (by decide), zero_div]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    exact ⟨e0, ⟨0, hK, by simp [e0]⟩, he0_norm.le, by linarith⟩

/-- **Dual `dim-16` Cohn-Elkies Existence:** On any nonsingular block `[a, a+16)`, there exists a
nonzero integer vector `z` (for reversed dual enumeration, so `u r = z (15 - r)`) satisfying BOTH:
1. `‖dualVecOfU R a 16 u‖^2 ≤ 1 / gsSq (rowToCol R) (a + 15)`, and
2. `‖dualVecOfU R a 16 u‖^2 ≤ h16CE^2 * (∏ j < 16, gsSq (rowToCol R) (a + j))⁻¹ ^ (1 / 16)`. -/
theorem exists_short_dual_cohnElkies16 {k a : Nat} {R : Fin k → Fin k → Int}
    (haK : a + DBKZ_K ≤ k) (hdet : (Matrix.of R).det ≠ 0) :
    ∃ z : Nat → Int,
      (∃ t < DBKZ_K, z t ≠ 0) ∧
      ∑ c : Fin k, dualVecOfU R a DBKZ_K haK (fun r => (z (DBKZ_K - 1 - r) : ℝ)) c ^ 2 ≤
        1 / gsSq (rowToCol R) (a + (DBKZ_K - 1)) ∧
      ∑ c : Fin k, dualVecOfU R a DBKZ_K haK (fun r => (z (DBKZ_K - 1 - r) : ℝ)) c ^ 2 ≤
        h16CE ^ 2 * (∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R) (a + j))⁻¹ ^ ((1 : ℝ) / (DBKZ_K : ℝ)) :=
  exists_short_dual_cohnElkies (K := DBKZ_K) (by decide) CohnElkies.cohnElkiesWitness_dim16_tight
    h16CE_gt haK hdet

-- =====================================================================
-- 4. Universal Relative-Error `fpRho` Bridges (Primal & Dual)
-- =====================================================================

/-- Helper: for any nonzero `x` on `[0, q)`, `fpProjQForm R a q haq x ≥ m_gs`. -/
theorem fpProjQForm_ge_min_of_nonzero {k a q : Nat} {R : Fin k → Fin k → Int} {m_gs : ℚ}
    (haq : a + q ≤ k) (hdet : (Matrix.of R).det ≠ 0)
    (hm : ∀ r (hr : r < q), m_gs ≤ gsSqQ R (a + r) (by omega))
    {x : Nat → Int} (hnz : ∃ t < q, x t ≠ 0) :
    m_gs ≤ fpProjQForm R a q haq x := by
  let S := (Finset.range q).filter (fun t => x t ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, htnz⟩ := hnz
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, htnz⟩⟩
  set t0 := S.max' hSne
  have ht0_mem : t0 ∈ S := Finset.max'_mem S hSne
  have ht0_q : t0 < q := Finset.mem_range.mp (Finset.mem_filter.mp ht0_mem).1
  have ht0_nz : x t0 ≠ 0 := (Finset.mem_filter.mp ht0_mem).2
  have hhi_zero : ∀ t, t0 < t → t < q → x t = 0 := by
    intro t ht1 ht2
    by_contra hne
    have hmem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht2, hne⟩
    have := Finset.le_max' S t hmem
    omega
  have hsingle := Finset.single_le_sum (s := Finset.range q)
    (f := fun r => if hr : r < q then gsSqQ R (a + r) (by omega) *
      ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
        if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 else 0)
    (fun r _ => by
      by_cases hr : r < q
      · rw [dif_pos hr]; exact mul_nonneg (bStar_props R hdet (a + r) (by omega)).2.1.le (sq_nonneg _)
      · rw [dif_neg hr])
    (Finset.mem_range.mpr ht0_q)
  simp only [dif_pos ht0_q] at hsingle
  have hsum0 : ∑ t ∈ Finset.Ico (t0 + 1) q,
      (if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + t0) (by omega) (by omega) else 0) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have h1 := Finset.mem_Ico.mp ht
    rw [dif_pos h1.2, hhi_zero t (by omega) h1.2]; simp
  rw [hsum0, add_zero] at hsingle
  have hx2 : (1 : ℚ) ≤ (x t0 : ℚ) ^ 2 := by
    have : (1 : Int) ≤ x t0 ^ 2 := by rcases lt_or_gt_of_ne ht0_nz with h | h <;> nlinarith
    exact_mod_cast this
  have hgs_pos : 0 < gsSqQ R (a + t0) (by omega) := (bStar_props R hdet (a + t0) (by omega)).2.1
  calc m_gs ≤ gsSqQ R (a + t0) (by omega) := hm t0 ht0_q
    _ ≤ gsSqQ R (a + t0) (by omega) * (x t0 : ℚ) ^ 2 := le_mul_of_one_le_right hgs_pos.le hx2
    _ ≤ fpProjQForm R a q haq x := hsingle

/-- Helper: for any nonzero `z` on `[0, 16)`, `gsSq (a + 15) * ‖dualVecOfU (rev z)‖^2 ≥ 1 / alpha^15`. -/
theorem dualNormSq_scaled_ge_of_nonzero {k a : Nat} {R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {P : Nat} {alpha : ℚ}
    (haK : a + DBKZ_K ≤ k) (inv : FPCholeskyInv R MU D k P alpha)
    {z : Nat → Int} (hnz : ∃ t < DBKZ_K, z t ≠ 0) :
    1 / (alpha : ℝ) ^ (DBKZ_K - 1) ≤
      gsSq (rowToCol R) (a + (DBKZ_K - 1)) *
        ∑ c : Fin k, dualVecOfU R a DBKZ_K haK (fun r => (z (DBKZ_K - 1 - r) : ℝ)) c ^ 2 := by
  let L : Nat → Nat → ℝ := fun i j =>
    if h : i < DBKZ_K ∧ j < DBKZ_K then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
  let u : Nat → ℝ := fun r => (z (DBKZ_K - 1 - r) : ℝ)
  let S := (Finset.range DBKZ_K).filter (fun r => z (DBKZ_K - 1 - r) ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨t, ht, htnz⟩ := hnz
    exact ⟨DBKZ_K - 1 - t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by rwa [show DBKZ_K - 1 - (DBKZ_K - 1 - t) = t by omega]⟩⟩
  set r0 := S.min' hSne
  have hr0_mem : r0 ∈ S := Finset.min'_mem S hSne
  have hr0_K : r0 < DBKZ_K := Finset.mem_range.mp (Finset.mem_filter.mp hr0_mem).1
  have hr0_nz : z (DBKZ_K - 1 - r0) ≠ 0 := (Finset.mem_filter.mp hr0_mem).2
  have hlo_zero : ∀ j < r0, fwdSub L u j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      rw [fwdSub]
      have huj : u j = 0 := by
        have hnot : j ∉ S := fun hm => by have := Finset.min'_le S j hm; omega
        simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_not] at hnot
        simp [u, hnot (by omega)]
      rw [huj, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hl := Finset.mem_range.mp l.property
      rw [ih l.val hl (by omega), mul_zero]
  have hr0_fwd : fwdSub L u r0 = u r0 := by
    rw [fwdSub]
    have hsum0 : ∑ j ∈ (Finset.range r0).attach, L r0 j.val * fwdSub L u j.val = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hlo_zero j.val (Finset.mem_range.mp j.property), mul_zero]
    rw [hsum0, sub_zero]
  have hgs_pos : ∀ s < DBKZ_K, 0 < gsSq (rowToCol R) (a + s) := fun s hs => by
    rw [gsSq_rowToCol_eq_gsSqQ R inv.hdet (by omega)]
    exact_mod_cast (bStar_props R inv.hdet (a + s) (by omega)).2.1
  rw [dualVecOfU_normSq haK inv.hdet u, Finset.mul_sum]
  have hsingle := Finset.single_le_sum (s := Finset.range DBKZ_K)
    (f := fun s => gsSq (rowToCol R) (a + (DBKZ_K - 1)) * (fwdSub L u s ^ 2 / gsSq (rowToCol R) (a + s)))
    (fun s hs => by
      have hsK := Finset.mem_range.mp hs
      exact mul_nonneg (hgs_pos (DBKZ_K - 1) (by decide)).le (div_nonneg (sq_nonneg _) (hgs_pos s hsK).le))
    (Finset.mem_range.mpr hr0_K)
  have hu2 : (1 : ℝ) ≤ u r0 ^ 2 := by
    have : (1 : Int) ≤ z (DBKZ_K - 1 - r0) ^ 2 := by rcases lt_or_gt_of_ne hr0_nz with h | h <;> nlinarith
    dsimp only [u]; exact_mod_cast this
  have hrat : gsSq (rowToCol R) (a + r0) ≤ (alpha : ℝ) ^ (DBKZ_K - 1) * gsSq (rowToCol R) (a + (DBKZ_K - 1)) := by
    rw [gsSq_rowToCol_eq_gsSqQ (j := a + r0) R inv.hdet (by omega),
        gsSq_rowToCol_eq_gsSqQ (j := a + (DBKZ_K - 1)) R inv.hdet (by omega)]
    have h1 := fp_gsSqQ_ratio inv (l := a + r0) (j := a + (DBKZ_K - 1)) (by omega) (by omega)
    have h2 : alpha ^ (a + (DBKZ_K - 1) - (a + r0)) ≤ alpha ^ (DBKZ_K - 1) :=
      pow_le_pow_right₀ inv.halpha_ge (by omega)
    have h3 : gsSqQ R (a + r0) (by omega) ≤ alpha ^ (DBKZ_K - 1) * gsSqQ R (a + (DBKZ_K - 1)) (by omega) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (bStar_props R inv.hdet (a + (DBKZ_K - 1)) (by omega)).2.1.le)
    exact_mod_cast h3
  have ha_pos : (0 : ℝ) < (alpha : ℝ) ^ (DBKZ_K - 1) := by
    have : (1 : ℝ) ≤ (alpha : ℝ) := by exact_mod_cast inv.halpha_ge
    positivity
  have h1 : 1 / (alpha : ℝ) ^ (DBKZ_K - 1) ≤
      gsSq (rowToCol R) (a + (DBKZ_K - 1)) / gsSq (rowToCol R) (a + r0) := by
    rw [div_le_div_iff₀ ha_pos (hgs_pos r0 hr0_K)]; linarith
  have h2 : gsSq (rowToCol R) (a + (DBKZ_K - 1)) / gsSq (rowToCol R) (a + r0) ≤
      gsSq (rowToCol R) (a + (DBKZ_K - 1)) * (fwdSub L u r0 ^ 2 / gsSq (rowToCol R) (a + r0)) := by
    rw [hr0_fwd, ← mul_div_assoc, mul_div_right_comm]
    exact le_mul_of_one_le_right (div_nonneg (hgs_pos (DBKZ_K - 1) (by decide)).le (hgs_pos r0 hr0_K).le) hu2
  exact (h1.trans h2).trans hsingle

/-- **Universal Primal Relative-Error Bound (`dim-64..dim-1024`).** -/
theorem primal_fpRho_rel_bounds {k a q : Nat} {R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {alpha M_gs m_gs : ℚ} {η : ℝ}
    (haq : a + q ≤ k) (hqK : q ≤ DBKZ_K)
    (inv : FPCholeskyInv R MU D k FP_P alpha)
    (hM_gs : ∀ r (hr : r < k), gsSqQ R r hr ≤ M_gs)
    (hm_gs : ∀ r (hr : r < k), m_gs ≤ gsSqQ R r hr)
    (hm_pos : 0 < m_gs)
    {x : Nat → Int} {X_sum : ℚ}
    (hnz : ∃ t < q, x t ≠ 0)
    (hsumX : ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ X_sum) (hX_nn : 0 ≤ X_sum)
    (hprec : let eps8 : ℝ := 125 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ FP_P)
             let du : ℝ := 4 * (X_sum : ℝ) * eps8
             let rat : ℝ := (M_gs : ℝ) / (m_gs : ℝ)
             (DBKZ_K : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
               (1 + eps8) * rat * du ^ 2 + (2 * (M_gs : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (m_gs : ℝ))) ≤ η) :
    (1 - η) * (fpProjQForm R a q haq x : ℝ) ≤ (fpRho FP_P MU D a q x : ℝ) / (2 : ℝ) ^ FP_P ∧
    (fpRho FP_P MU D a q x : ℝ) / (2 : ℝ) ^ FP_P ≤ (1 + η) * (fpProjQForm R a q haq x : ℝ) := by
  generalize FP_P = P at *
  obtain ⟨P2I, hP2I_eq⟩ : ∃ v : Int, v = (2 : Int) ^ P := ⟨_, rfl⟩
  have h2pI : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide : (0 : Int) < 2) P
  have hP_castR : (2 : ℝ) ^ P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have hP_castQ : (2 : ℚ) ^ P = (P2I : ℚ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have h2P_pos : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2pI
  have h2P_Q : (0 : ℚ) < (P2I : ℚ) := Int.cast_pos.mpr h2pI
  rw [hP_castR] at hprec ⊢
  have hm_R : (0 : ℝ) < (m_gs : ℝ) := by exact_mod_cast hm_pos
  have hM_ge_m : m_gs ≤ M_gs := by
    obtain ⟨t, ht, _⟩ := hnz; exact (hm_gs (a + t) (by omega)).trans (hM_gs (a + t) (by omega))
  have hM_R : (0 : ℝ) < (M_gs : ℝ) := lt_of_lt_of_le hm_R (by exact_mod_cast hM_ge_m)
  set Q : ℝ := (fpProjQForm R a q haq x : ℝ)
  have hQ_ge_m : (m_gs : ℝ) ≤ Q := by
    dsimp only [Q]
    exact_mod_cast fpProjQForm_ge_min_of_nonzero haq inv.hdet (fun r hr => hm_gs (a + r) (by omega)) hnz
  have hQ_pos : 0 < Q := lt_of_lt_of_le hm_R hQ_ge_m
  set eps8 : ℝ := 125 * ((78 / 25 : ℝ) ^ k / (P2I : ℝ))
  set du : ℝ := 4 * (X_sum : ℝ) * eps8
  set rat : ℝ := (M_gs : ℝ) / (m_gs : ℝ)
  have heps_nn : 0 ≤ eps8 := by positivity
  have hdu_nn : 0 ≤ du := by positivity
  have hrat_pos : 0 < rat := div_pos hM_R hm_R
  let term : Nat → ℝ := fun r =>
    (fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ) / (P2I : ℝ) -
      if hr : r < q then
        (gsSqQ R (a + r) (by omega) : ℝ) *
          ((x r : ℝ) + ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then (x t : ℝ) * (gsMuQ R (a + t) (a + r) (by omega) (by omega) : ℝ) else 0) ^ 2
      else 0
  have hrho_diff : (fpRho P MU D a q x : ℝ) / (P2I : ℝ) - Q = ∑ r ∈ Finset.range q, term r := by
    unfold fpRho fpTailRho Q fpProjQForm
    rw [Nat.Ico_zero_eq_range]
    push_cast
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrq := Finset.mem_range.mp hr
    dsimp only [term]
    simp only [dif_pos hrq, Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_intCast, Rat.cast_sum,
      apply_dite Rat.cast, Rat.cast_zero]
  have hterm_bound : ∀ r ∈ Finset.range q,
      |term r| ≤
      Q * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du + (1 + eps8) * rat * du ^ 2 +
        (2 * (M_gs : ℝ) + 1) / ((P2I : ℝ) * (m_gs : ℝ))) := by
    intro r hr_mem
    have hr : r < q := Finset.mem_range.mp hr_mem
    dsimp only [term]
    simp only [dif_pos hr]
    set gsr : ℝ := (gsSqQ R (a + r) (by omega) : ℝ)
    set Dr : ℝ := (D (a + r) : ℝ) / (P2I : ℝ)
    set u_fp : ℝ := (x r : ℝ) + (fpSj MU a r q x : ℝ) / (P2I : ℝ)
    set u_ex : ℝ := (x r : ℝ) + ∑ t ∈ Finset.Ico (r + 1) q,
      if ht : t < q then (x t : ℝ) * (gsMuQ R (a + t) (a + r) (by omega) (by omega) : ℝ) else 0
    have hgsr_pos : 0 < gsr := by dsimp only [gsr]; exact_mod_cast (bStar_props R inv.hdet (a + r) (by omega)).2.1
    have hgsr_leM : gsr ≤ (M_gs : ℝ) := by dsimp only [gsr]; exact_mod_cast hM_gs (a + r) (by omega)
    have hD_posI : 0 < D (a + r) := (fp_D_pos inv (by omega)).2
    have hD_err : |Dr - gsr| ≤ eps8 * gsr := by
      have h1 := inv.hD_err (a + r) (by omega)
      rw [hP_castQ] at h1
      have h8 : (78 / 25 : ℚ) ^ (a + r) ≤ (78 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : |(D (a + r) : ℚ) / (P2I : ℚ) - gsSqQ R (a + r) (by omega)| ≤
          125 * ((78 / 25 : ℚ) ^ k / (P2I : ℚ)) * gsSqQ R (a + r) (by omega) := by
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (bStar_props R inv.hdet (a + r) (by omega)).2.1.le)
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h8 h2P_Q.le) (by norm_num)
      have h2R := Rat.cast_le (K := ℝ).mpr h2
      push_cast at h2R
      dsimp only [Dr, gsr, eps8]; exact h2R
    have hDr_le : Dr ≤ (1 + eps8) * gsr := by linarith [(abs_le.mp hD_err).2]
    have hDr_nn : 0 ≤ Dr := div_nonneg (by exact_mod_cast hD_posI.le) h2P_pos.le
    have hDr_le2M : Dr ≤ 2 * (M_gs : ℝ) := by
      have he1 : eps8 ≤ 1 := by
        have h1q : 125 * (78 / 25 : ℚ) ^ k * 10000 ≤ (P2I : ℚ) := by
          have h0 := inv.hP_big
          rw [← hP_castQ]
          calc 125 * (78 / 25 : ℚ) ^ k * 10000 = (78 / 25 : ℚ) ^ k * 1250000 := by ring
            _ ≤ (78 / 25 : ℚ) ^ k * 1000000000 :=
                mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
            _ ≤ (2 : ℚ) ^ P := h0
        have h1 : 125 * (78 / 25 : ℝ) ^ k * 10000 ≤ (P2I : ℝ) := by
          have hR := Rat.cast_le (K := ℝ).mpr h1q
          push_cast at hR
          exact hR
        dsimp only [eps8]
        rw [mul_div_assoc', div_le_one h2P_pos]
        have hnn : (0 : ℝ) ≤ 125 * (78 / 25 : ℝ) ^ k := by positivity
        linarith
      calc Dr ≤ (1 + eps8) * gsr := hDr_le
        _ ≤ 2 * (M_gs : ℝ) := mul_le_mul (by linarith only [he1]) hgsr_leM hgsr_pos.le (by norm_num)
    have hdu_diff : |u_fp - u_ex| ≤ du := by
      have hdiff_eq : u_fp - u_ex = ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : r < t ∧ t < q then
            (x t : ℝ) * ((MU (a + t) (a + r) : ℝ) / (P2I : ℝ) -
              (gsMuQ R (a + t) (a + r) (by omega) (by omega) : ℝ))
          else 0 := by
        dsimp only [u_fp, u_ex, fpSj]
        push_cast; rw [Finset.sum_div, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hmem := Finset.mem_Ico.mp ht
        rw [dif_pos hmem.2, dif_pos ⟨by omega, hmem.2⟩]; ring
      rw [hdiff_eq]
      calc |∑ t ∈ Finset.Ico (r + 1) q,
              if ht : r < t ∧ t < q then
                (x t : ℝ) * ((MU (a + t) (a + r) : ℝ) / (P2I : ℝ) -
                  (gsMuQ R (a + t) (a + r) (by omega) (by omega) : ℝ))
              else 0|
          ≤ ∑ t ∈ Finset.Ico (r + 1) q,
              if ht : r < t ∧ t < q then
                |(x t : ℝ)| * |(MU (a + t) (a + r) : ℝ) / (P2I : ℝ) -
                  (gsMuQ R (a + t) (a + r) (by omega) (by omega) : ℝ)|
              else 0 := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun t ht => ?_
            have hmem := Finset.mem_Ico.mp ht
            rw [dif_pos ⟨by omega, hmem.2⟩, dif_pos ⟨by omega, hmem.2⟩, abs_mul]
        _ ≤ ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℝ)| * (4 * eps8) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hmem := Finset.mem_Ico.mp ht
            rw [dif_pos ⟨by omega, hmem.2⟩]
            have hmu := inv.hMU_err (a + t) (a + r) (by omega) (by omega)
            rw [hP_castQ] at hmu
            have h8 : (78 / 25 : ℚ) ^ (a + r) ≤ (78 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
            have hmuR : |(MU (a + t) (a + r) : ℝ) / (P2I : ℝ) -
                (gsMuQ R (a + t) (a + r) (by omega) (by omega) : ℝ)| ≤ 4 * eps8 := by
              have hstep : 189 * ((78 / 25 : ℚ) ^ (a + r) / (P2I : ℚ)) ≤
                  4 * (125 * ((78 / 25 : ℚ) ^ k / (P2I : ℚ))) := by
                have hdiv : (78 / 25 : ℚ) ^ (a + r) / (P2I : ℚ) ≤ (78 / 25 : ℚ) ^ k / (P2I : ℚ) :=
                  div_le_div_of_nonneg_right h8 h2P_Q.le
                have h1 := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℚ) ≤ 189)
                have h2 : (0 : ℚ) ≤ (78 / 25 : ℚ) ^ k / (P2I : ℚ) := by positivity
                calc 189 * ((78 / 25 : ℚ) ^ (a + r) / (P2I : ℚ))
                    ≤ 189 * ((78 / 25 : ℚ) ^ k / (P2I : ℚ)) := h1
                  _ ≤ 500 * ((78 / 25 : ℚ) ^ k / (P2I : ℚ)) :=
                      mul_le_mul_of_nonneg_right (by norm_num) h2
                  _ = 4 * (125 * ((78 / 25 : ℚ) ^ k / (P2I : ℚ))) := by ring
              have hq2 := hmu.trans hstep
              have hq2R := Rat.cast_le (K := ℝ).mpr hq2
              push_cast at hq2R
              dsimp only [eps8]; exact hq2R
            exact mul_le_mul_of_nonneg_left hmuR (abs_nonneg _)
        _ = (∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℝ)|) * (4 * eps8) := (Finset.sum_mul _ _ _).symm
        _ ≤ (X_sum : ℝ) * (4 * eps8) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hsub : Finset.Ico (r + 1) q ⊆ Finset.range q := fun t ht =>
              Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
            have hle1 : ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℝ)| ≤ ∑ t ∈ Finset.range q, |(x t : ℝ)| :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
            have hle2 : ∑ t ∈ Finset.range q, |(x t : ℝ)| ≤ (X_sum : ℝ) := by exact_mod_cast hsumX
            exact hle1.trans hle2
        _ = du := by dsimp only [du]; ring
    have hterm_le_Q : gsr * u_ex ^ 2 ≤ Q := by
      have hQ_r : gsSqQ R (a + r) (by omega) * ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 ≤
          fpProjQForm R a q haq x := by
        unfold fpProjQForm
        have h := Finset.single_le_sum (s := Finset.range q)
          (f := fun j => if hj : j < q then gsSqQ R (a + j) (by omega) *
            ((x j : ℚ) + ∑ t ∈ Finset.Ico (j + 1) q,
              if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + j) (by omega) (by omega) else 0) ^ 2 else 0)
          (fun j _ => by
            by_cases hj : j < q
            · rw [dif_pos hj]; exact mul_nonneg (bStar_props R inv.hdet (a + j) (by omega)).2.1.le (sq_nonneg _)
            · rw [dif_neg hj])
          (Finset.mem_range.mpr hr)
        rwa [dif_pos hr] at h
      have hcast : ((gsSqQ R (a + r) (by omega) * ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 : ℚ) : ℝ) ≤ Q := by
        dsimp only [Q]; exact_mod_cast hQ_r
      simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_intCast, Rat.cast_sum,
        apply_dite Rat.cast, Rat.cast_zero] using hcast
    have hsqrt_uex : Real.sqrt gsr * |u_ex| ≤ Real.sqrt Q := by
      have hsq : (Real.sqrt gsr * |u_ex|) ^ 2 = gsr * u_ex ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hgsr_pos.le, sq_abs]
      nlinarith only [hsq, hterm_le_Q, Real.sq_sqrt hQ_pos.le, Real.sqrt_nonneg Q,
        mul_nonneg (Real.sqrt_nonneg gsr) (abs_nonneg u_ex),
        sq_nonneg (Real.sqrt Q - Real.sqrt gsr * |u_ex|)]
    have hgsr_divQ : gsr ≤ Q * rat := by
      dsimp only [rat]; rw [mul_div_assoc', le_div_iff₀ hm_R]
      calc gsr * (m_gs : ℝ) ≤ (M_gs : ℝ) * Q := mul_le_mul hgsr_leM hQ_ge_m hm_R.le hM_R.le
        _ = Q * (M_gs : ℝ) := mul_comm _ _
    have hsqrt_gsr : Real.sqrt gsr ≤ Real.sqrt Q * Real.sqrt rat := by
      rw [← Real.sqrt_mul hQ_pos.le]; exact Real.sqrt_le_sqrt hgsr_divQ
    have hfpT := fpTerm_div_bounds (P := P) (D_r := D (a + r)) (sj := fpSj MU a r q x) (xr := x r) hD_posI
    have hfpT_lo : u_fp ^ 2 * Dr - (Dr + 1) / (P2I : ℝ) <
        (fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ) / (P2I : ℝ) := by
      have hq := hfpT.1; rw [hP_castQ] at hq
      dsimp only [u_fp, Dr]; exact_mod_cast hq
    have hfpT_hi : (fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℝ) / (P2I : ℝ) ≤ u_fp ^ 2 * Dr := by
      have hq := hfpT.2; rw [hP_castQ] at hq
      dsimp only [u_fp, Dr]; exact_mod_cast hq
    have hu_sq_diff : |u_fp ^ 2 - u_ex ^ 2| ≤ 2 * |u_ex| * du + du ^ 2 := by
      have heq : u_fp ^ 2 - u_ex ^ 2 = 2 * u_ex * (u_fp - u_ex) + (u_fp - u_ex) ^ 2 := by ring
      rw [heq]
      calc |2 * u_ex * (u_fp - u_ex) + (u_fp - u_ex) ^ 2|
          ≤ |2 * u_ex * (u_fp - u_ex)| + |(u_fp - u_ex) ^ 2| := abs_add_le _ _
        _ = 2 * |u_ex| * |u_fp - u_ex| + |u_fp - u_ex| ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
        _ ≤ 2 * |u_ex| * du + du ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hdu_diff (mul_nonneg (by norm_num) (abs_nonneg u_ex)))
              (pow_le_pow_left₀ (abs_nonneg _) hdu_diff 2)
    have hmid : |u_fp ^ 2 * Dr - gsr * u_ex ^ 2| ≤
        Q * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du + (1 + eps8) * rat * du ^ 2) := by
      have hdecomp : u_fp ^ 2 * Dr - gsr * u_ex ^ 2 =
          (Dr - gsr) * u_ex ^ 2 + Dr * (u_fp ^ 2 - u_ex ^ 2) := by ring
      rw [hdecomp]
      have h1 : |(Dr - gsr) * u_ex ^ 2| ≤ eps8 * Q := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg u_ex)]
        calc |Dr - gsr| * u_ex ^ 2 ≤ (eps8 * gsr) * u_ex ^ 2 :=
              mul_le_mul_of_nonneg_right hD_err (sq_nonneg _)
          _ = eps8 * (gsr * u_ex ^ 2) := by ring
          _ ≤ eps8 * Q := mul_le_mul_of_nonneg_left hterm_le_Q heps_nn
      have h2 : |Dr * (u_fp ^ 2 - u_ex ^ 2)| ≤
          (1 + eps8) * (2 * (Real.sqrt Q * Real.sqrt rat) * (Real.sqrt Q) * du + (Q * rat) * du ^ 2) := by
        rw [abs_mul, abs_of_nonneg hDr_nn]
        have ha : Dr * |u_fp ^ 2 - u_ex ^ 2| ≤ (1 + eps8) * gsr * (2 * |u_ex| * du + du ^ 2) :=
          mul_le_mul hDr_le hu_sq_diff (abs_nonneg _) (by positivity)
        have hb : gsr * (2 * |u_ex| * du) = 2 * (Real.sqrt gsr * |u_ex|) * Real.sqrt gsr * du := by
          have hsq : Real.sqrt gsr * Real.sqrt gsr = gsr := Real.mul_self_sqrt hgsr_pos.le
          calc gsr * (2 * |u_ex| * du) = (Real.sqrt gsr * Real.sqrt gsr) * (2 * |u_ex| * du) := by rw [hsq]
            _ = 2 * (Real.sqrt gsr * |u_ex|) * Real.sqrt gsr * du := by ring
        have hc : gsr * (2 * |u_ex| * du) ≤ 2 * (Real.sqrt Q * Real.sqrt rat) * Real.sqrt Q * du := by
          rw [hb]
          have hmul : (Real.sqrt gsr * |u_ex|) * Real.sqrt gsr ≤ Real.sqrt Q * (Real.sqrt Q * Real.sqrt rat) :=
            mul_le_mul hsqrt_uex hsqrt_gsr (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)) hdu_nn
          linarith only [hstep]
        have hd : gsr * du ^ 2 ≤ (Q * rat) * du ^ 2 := mul_le_mul_of_nonneg_right hgsr_divQ (sq_nonneg _)
        calc Dr * |u_fp ^ 2 - u_ex ^ 2|
            ≤ (1 + eps8) * gsr * (2 * |u_ex| * du + du ^ 2) := ha
          _ = (1 + eps8) * (gsr * (2 * |u_ex| * du) + gsr * du ^ 2) := by ring
          _ ≤ (1 + eps8) * (2 * (Real.sqrt Q * Real.sqrt rat) * Real.sqrt Q * du + (Q * rat) * du ^ 2) :=
              mul_le_mul_of_nonneg_left (add_le_add hc hd) (by positivity)
      have hsqrt_sq : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt hQ_pos.le
      calc |(Dr - gsr) * u_ex ^ 2 + Dr * (u_fp ^ 2 - u_ex ^ 2)|
          ≤ |(Dr - gsr) * u_ex ^ 2| + |Dr * (u_fp ^ 2 - u_ex ^ 2)| := abs_add_le _ _
        _ ≤ eps8 * Q + (1 + eps8) * (2 * (Real.sqrt Q * Real.sqrt rat) * Real.sqrt Q * du + (Q * rat) * du ^ 2) :=
            add_le_add h1 h2
        _ = eps8 * Q + (1 + eps8) * (2 * (Real.sqrt Q * Real.sqrt Q) * Real.sqrt rat * du + (Q * rat) * du ^ 2) := by ring
        _ = Q * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du + (1 + eps8) * rat * du ^ 2) := by
            rw [hsqrt_sq]; ring
    have hround : (Dr + 1) / (P2I : ℝ) ≤ Q * ((2 * (M_gs : ℝ) + 1) / ((P2I : ℝ) * (m_gs : ℝ))) := by
      have h1 : (Dr + 1) / (P2I : ℝ) ≤ (2 * (M_gs : ℝ) + 1) / (P2I : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) h2P_pos.le
      have h2 : (2 * (M_gs : ℝ) + 1) / (P2I : ℝ) =
          (m_gs : ℝ) * ((2 * (M_gs : ℝ) + 1) / ((P2I : ℝ) * (m_gs : ℝ))) := by
        field_simp [hm_R.ne', h2P_pos.ne']
      have h3 : (m_gs : ℝ) * ((2 * (M_gs : ℝ) + 1) / ((P2I : ℝ) * (m_gs : ℝ))) ≤
          Q * ((2 * (M_gs : ℝ) + 1) / ((P2I : ℝ) * (m_gs : ℝ))) :=
        mul_le_mul_of_nonneg_right hQ_ge_m (by positivity)
      linarith
    rw [abs_le]
    have hm_abs := abs_le.mp hmid
    constructor <;> linarith
  have habs_all : |(fpRho P MU D a q x : ℝ) / (P2I : ℝ) - Q| ≤ Q * η := by
    rw [hrho_diff]
    calc |∑ r ∈ Finset.range q, term r|
        ≤ ∑ r ∈ Finset.range q, |term r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range q, Q * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
            (1 + eps8) * rat * du ^ 2 + (2 * (M_gs : ℝ) + 1) / ((P2I : ℝ) * (m_gs : ℝ))) :=
          Finset.sum_le_sum hterm_bound
      _ = Q * ((q : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
            (1 + eps8) * rat * du ^ 2 + (2 * (M_gs : ℝ) + 1) / ((P2I : ℝ) * (m_gs : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ Q * ((DBKZ_K : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
            (1 + eps8) * rat * du ^ 2 + (2 * (M_gs : ℝ) + 1) / ((P2I : ℝ) * (m_gs : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hqK) (by positivity)) hQ_pos.le
      _ ≤ Q * η := mul_le_mul_of_nonneg_left hprec hQ_pos.le
  have hba := abs_le.mp habs_all
  constructor <;> linarith

set_option maxHeartbeats 800000 in
/-- **Universal Dual Relative-Error Bound (`dim-64..dim-1024`).** -/
theorem dual_fpRho_rel_bounds {k a : Nat} {R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {alpha M_gs m_gs : ℚ} {η : ℝ}
    (haK : a + DBKZ_K ≤ k)
    (inv : FPCholeskyInv R MU D k FP_P alpha)
    (hM_gs : ∀ r (hr : r < k), gsSqQ R r hr ≤ M_gs)
    (hm_gs : ∀ r (hr : r < k), m_gs ≤ gsSqQ R r hr)
    (hm_pos : 0 < m_gs)
    {z : Nat → Int} (hnz : ∃ t < DBKZ_K, z t ≠ 0)
    (hprec : let eps8 : ℝ := 125 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ FP_P)
             let rat : ℝ := (M_gs : ℝ) / (m_gs : ℝ)
             let C_d : ℝ := (20000000 : ℝ) * eps8
             (DBKZ_K : ℝ) * (4 * eps8 + 2 / (2 : ℝ) ^ FP_P +
               2 * (1 + 4 * eps8 + 2 / (2 : ℝ) ^ FP_P) * Real.sqrt rat * C_d +
               (1 + 4 * eps8 + 2 / (2 : ℝ) ^ FP_P) * rat * C_d ^ 2 +
               (200 : ℝ) * (2 * rat + 2) / (2 : ℝ) ^ FP_P) ≤ η) :
    let Q_d : ℝ := gsSq (rowToCol R) (a + (DBKZ_K - 1)) *
      ∑ c : Fin k, dualVecOfU R a DBKZ_K haK (fun r => (z (DBKZ_K - 1 - r) : ℝ)) c ^ 2
    (1 - η) * Q_d ≤ (fpRho FP_P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K z : ℝ) / (2 : ℝ) ^ FP_P ∧
    (fpRho FP_P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K z : ℝ) / (2 : ℝ) ^ FP_P ≤ (1 + η) * Q_d := by
  intro Q_d
  have hK16 : DBKZ_K = 16 := rfl
  obtain ⟨P2I, hP2I_eq⟩ : ∃ v : Int, v = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have h2pI : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide : (0 : Int) < 2) FP_P
  have hP_castR : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have hP_castQ : (2 : ℚ) ^ FP_P = (P2I : ℚ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have h2P_pos : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2pI
  have h2P_Q : (0 : ℚ) < (P2I : ℚ) := Int.cast_pos.mpr h2pI
  rw [hP_castR] at hprec ⊢
  have hP_bigQ : 125 * (78 / 25 : ℚ) ^ k * 10000 ≤ (P2I : ℚ) := by
    rw [← hP_castQ]
    calc 125 * (78 / 25 : ℚ) ^ k * 10000 = (78 / 25 : ℚ) ^ k * 1250000 := by ring
      _ ≤ (78 / 25 : ℚ) ^ k * 1000000000 :=
          mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ ≤ (2 : ℚ) ^ FP_P := inv.hP_big
  have hMU_errQ : ∀ i j (hi : i < k) (hj : j < i),
      |(MU i j : ℚ) / (P2I : ℚ) - gsMuQ R i j hi (by omega)| ≤
        189 * ((78 / 25 : ℚ) ^ j / (P2I : ℚ)) := by
    intro i j hi hj; have h := inv.hMU_err i j hi hj; rwa [hP_castQ] at h
  have hD_errQ : ∀ i (hi : i < k),
      |(D i : ℚ) / (P2I : ℚ) - gsSqQ R i hi| ≤
        125 * ((78 / 25 : ℚ) ^ i / (P2I : ℚ)) * gsSqQ R i hi := by
    intro i hi; have h := inv.hD_err i hi; rwa [hP_castQ] at h
  have hfpDualD_def : ∀ r, fpDualD D a r = (D (a + (DBKZ_K - 1)) * P2I) / D (a + (DBKZ_K - 1 - r)) := fun r => by
    unfold fpDualD; rw [← hP2I_eq]
  have hfpT_all : ∀ r, 0 < fpDualD D a r →
      (((z r : ℝ) + (fpSj (fpDualMU MU a) 0 r DBKZ_K z : ℝ) / (P2I : ℝ)) ^ 2 *
          ((fpDualD D a r : ℝ) / (P2I : ℝ)) -
        ((fpDualD D a r : ℝ) / (P2I : ℝ) + 1) / (P2I : ℝ) <
        (fpTerm FP_P (fpDualD D a r) (fpSj (fpDualMU MU a) 0 r DBKZ_K z) (z r) : ℝ) / (P2I : ℝ)) ∧
      ((fpTerm FP_P (fpDualD D a r) (fpSj (fpDualMU MU a) 0 r DBKZ_K z) (z r) : ℝ) / (P2I : ℝ) ≤
        ((z r : ℝ) + (fpSj (fpDualMU MU a) 0 r DBKZ_K z : ℝ) / (P2I : ℝ)) ^ 2 *
          ((fpDualD D a r : ℝ) / (P2I : ℝ))) := by
    intro r hpos
    have hfpT := fpTerm_div_bounds (P := FP_P) (D_r := fpDualD D a r)
      (sj := fpSj (fpDualMU MU a) 0 r DBKZ_K z) (xr := z r) hpos
    constructor
    · have hq := hfpT.1; rw [hP_castQ] at hq; exact_mod_cast hq
    · have hq := hfpT.2; rw [hP_castQ] at hq; exact_mod_cast hq
  have hm_R : (0 : ℝ) < (m_gs : ℝ) := by exact_mod_cast hm_pos
  have hM_ge_m : m_gs ≤ M_gs := (hm_gs a (by omega)).trans (hM_gs a (by omega))
  have hM_R : (0 : ℝ) < (M_gs : ℝ) := lt_of_lt_of_le hm_R (by exact_mod_cast hM_ge_m)
  set eps8 : ℝ := 125 * ((78 / 25 : ℝ) ^ k / (P2I : ℝ))
  set rat : ℝ := (M_gs : ℝ) / (m_gs : ℝ)
  set C_d : ℝ := (20000000 : ℝ) * eps8
  have heps_nn : 0 ≤ eps8 := by positivity
  have heps_le : eps8 ≤ 1 / 10000 := by
    have h1 : 125 * (78 / 25 : ℝ) ^ k * 10000 ≤ (P2I : ℝ) := by
      have hR := Rat.cast_le (K := ℝ).mpr hP_bigQ
      push_cast at hR
      exact hR
    dsimp only [eps8]; rw [mul_div_assoc', div_le_iff₀ h2P_pos]; linarith
  have h1_le_eps : 1 / (P2I : ℝ) ≤ eps8 := by
    have h8 : (1 : ℝ) ≤ 125 * (78 / 25 : ℝ) ^ k := by
      have hb : (1 : ℝ) ≤ (78 / 25 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      calc (1 : ℝ) ≤ (78 / 25 : ℝ) ^ k := hb
        _ ≤ 125 * (78 / 25 : ℝ) ^ k := by
            have h := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 125)
              (by positivity : (0 : ℝ) ≤ (78 / 25 : ℝ) ^ k)
            simpa using h
    calc (1 : ℝ) / (P2I : ℝ) ≤ (125 * (78 / 25 : ℝ) ^ k) / (P2I : ℝ) :=
          div_le_div_of_nonneg_right h8 h2P_pos.le
      _ = 125 * ((78 / 25 : ℝ) ^ k / (P2I : ℝ)) := by ring
      _ = eps8 := by dsimp only [eps8]
  have hrat_pos : 0 < rat := div_pos hM_R hm_R
  have hQ_ge : 1 / (200 : ℝ) ≤ Q_d := by
    have h1 := dualNormSq_scaled_ge_of_nonzero haK inv hnz
    have ha_le : (alpha : ℝ) ≤ 7 / 5 := by
      have h : (alpha : ℝ) ≤ ((13773 / 10000 : ℚ) : ℝ) := Rat.cast_le.mpr inv.halpha_le
      have h2 : ((13773 / 10000 : ℚ) : ℝ) ≤ 7 / 5 := by norm_num
      linarith
    have ha_pos : (0 : ℝ) < (alpha : ℝ) := by
      have h1 : (1 : ℝ) ≤ (alpha : ℝ) := by exact_mod_cast inv.halpha_ge
      linarith
    have ha15 : (alpha : ℝ) ^ (DBKZ_K - 1) ≤ (200 : ℝ) := by
      calc (alpha : ℝ) ^ (DBKZ_K - 1) ≤ (7 / 5 : ℝ) ^ 15 := by
            rw [hK16]; exact pow_le_pow_left₀ ha_pos.le ha_le 15
        _ ≤ 200 := by norm_num
    exact (div_le_div_of_nonneg_left zero_le_one (pow_pos ha_pos _) ha15).trans h1
  have hQ_pos : 0 < Q_d := lt_of_lt_of_le (by norm_num) hQ_ge
  let L : Nat → Nat → ℝ := fun i j =>
    if h : i < DBKZ_K ∧ j < DBKZ_K then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
  let Lhat : Nat → Nat → ℝ := fun i j => (fpDualLInv MU a i j : ℝ) / (P2I : ℝ)
  let u : Nat → ℝ := fun r => (z (DBKZ_K - 1 - r) : ℝ)
  let w := fwdSub L u
  have hgs_pos : ∀ s < DBKZ_K, 0 < gsSq (rowToCol R) (a + s) := fun s hs => by
    rw [gsSq_rowToCol_eq_gsSqQ R inv.hdet (by omega)]
    exact_mod_cast (bStar_props R inv.hdet (a + s) (by omega)).2.1
  have hQ_eq : Q_d = ∑ r ∈ Finset.range DBKZ_K,
      (gsSq (rowToCol R) (a + (DBKZ_K - 1)) / gsSq (rowToCol R) (a + (DBKZ_K - 1 - r))) *
        w (DBKZ_K - 1 - r) ^ 2 := by
    dsimp only [Q_d]
    rw [dualVecOfU_normSq haK inv.hdet u, Finset.mul_sum]
    have hrev := Finset.sum_range_reflect
      (fun s => gsSq (rowToCol R) (a + (DBKZ_K - 1)) * (w s ^ 2 / gsSq (rowToCol R) (a + s))) DBKZ_K
    rw [← hrev]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hMU_55 : ∀ i < DBKZ_K, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (11 / 20 : ℝ) * (P2I : ℝ) := by
    intro i hi j hj
    have h1 := inv.hmu (a + i) (a + j) (by omega) (by omega)
    have h2 := hMU_errQ (a + i) (a + j) (by omega) (by omega)
    have h8 : (78 / 25 : ℚ) ^ (a + j) ≤ (78 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 189 * ((78 / 25 : ℚ) ^ (a + j) / (P2I : ℚ)) ≤ 4 / 10000 := by
      have hratio : (78 / 25 : ℚ) ^ (a + j) / (P2I : ℚ) ≤ 1 / (125 * 10000) := by
        rw [div_le_div_iff₀ h2P_Q (by norm_num)]
        have h9 := mul_le_mul_of_nonneg_right h8 (by norm_num : (0 : ℚ) ≤ 125 * 10000)
        linarith [hP_bigQ]
      have hm := mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℚ) ≤ 189)
      have hc : 189 * (1 / (125 * 10000 : ℚ)) ≤ 4 / 10000 := by norm_num
      linarith
    have h4 : |(MU (a + i) (a + j) : ℚ) / (P2I : ℚ)| ≤ 11 / 20 := by
      have ht := abs_sub_abs_le_abs_sub ((MU (a + i) (a + j) : ℚ) / (P2I : ℚ))
        (gsMuQ R (a + i) (a + j) (by omega) (by omega))
      linarith
    have h5 : |(MU (a + i) (a + j) : ℝ)| / (P2I : ℝ) ≤ 11 / 20 := by
      have h4R := Rat.cast_le (K := ℝ).mpr h4
      push_cast at h4R
      rwa [abs_div, abs_of_pos h2P_pos] at h4R
    exact (div_le_iff₀ h2P_pos).mp h5
  have hPK : (20 * DBKZ_K : ℝ) ≤ (P2I : ℝ) := by
    have h1 : 125 * (78 / 25 : ℝ) ^ k * 10000 ≤ (P2I : ℝ) := by
      have hR := Rat.cast_le (K := ℝ).mpr hP_bigQ
      push_cast at hR
      exact hR
    have h8 : (1 : ℝ) ≤ (78 / 25 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h2 : (20 * (16 : Nat) : ℝ) ≤ 125 * (78 / 25 : ℝ) ^ k * 10000 := by
      have hpow : (1 : ℝ) ≤ (78 / 25 : ℝ) ^ k := h8
      norm_num
      linarith [hpow]
    rw [hK16]
    exact h2.trans h1
  have hLhat_abs : ∀ i < DBKZ_K, ∀ j < i,
      (|fpDualLInv MU a i j| : ℝ) ≤ ((8 / 5 : ℝ) ^ (i - j) - 1) * (P2I : ℝ) := by
    have h := fpDualLInv_abs_le (MU := MU) (a := a)
      (by intro i hi j hj; rw [hP_castR]; exact hMU_55 i hi j hj)
      (by rw [hP_castR]; exact hPK)
    intro i hi j hj; have := h i hi j hj; rwa [hP_castR] at this
  have hres_all : ∀ i < DBKZ_K, ∀ l < i,
      |Lhat i l + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
        ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ))| ≤
        (DBKZ_K : ℝ) / (P2I : ℝ) := by
    intro i hi l hl
    have h := fpDualLInv_residual (MU := MU) (a := a) hi hl
    rw [hP_castR] at h; exact h
  clear hP2I_eq hP_castR hP_castQ
  have hDelta : ∀ i < DBKZ_K, ∀ l < i,
      |Lhat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * L t l| ≤ (80000 : ℝ) * eps8 := by
    intro i hi l hl
    have hres := hres_all i hi l hl
    have hmu_err : ∀ t, l < t → t ≤ i →
        |(MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l| ≤ 4 * eps8 := fun t ht1 ht2 => by
      simp only [L, dif_pos (show t < DBKZ_K ∧ l < DBKZ_K by omega)]
      have h1 := hMU_errQ (a + t) (a + l) (by omega) (by omega)
      have h8 : (78 / 25 : ℚ) ^ (a + l) ≤ (78 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : |(MU (a + t) (a + l) : ℚ) / (P2I : ℚ) - gsMuQ R (a + t) (a + l) (by omega) (by omega)| ≤
          4 * (125 * ((78 / 25 : ℚ) ^ k / (P2I : ℚ))) := by
        have hdiv := div_le_div_of_nonneg_right h8 h2P_Q.le
        have h9 := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℚ) ≤ 189)
        have hnn : (0 : ℚ) ≤ (78 / 25 : ℚ) ^ k / (P2I : ℚ) := by positivity
        nlinarith [h9, hnn]
      have h2R := Rat.cast_le (K := ℝ).mpr h2
      push_cast at h2R
      dsimp only [eps8]; exact h2R
    have hdecomp : (Lhat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * L t l) =
        (Lhat i l + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
          ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ))) -
        ((MU (a + i) (a + l) : ℝ) / (P2I : ℝ) - L i l) -
        ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hdecomp]
    have hsum_err : |∑ t ∈ Finset.Ico (l + 1) i,
          Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l)| ≤
        (16 : ℝ) * (1200 : ℝ) * (4 * eps8) := by
      calc |∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l)|
          ≤ ∑ t ∈ Finset.Ico (l + 1) i, |Lhat i t| * |(MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun t _ => abs_mul _ _
        _ ≤ ∑ _t ∈ Finset.Ico (l + 1) i, (1200 : ℝ) * (4 * eps8) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hmem := Finset.mem_Ico.mp ht
            have hL1 : |Lhat i t| ≤ 1200 := by
              dsimp only [Lhat]
              rw [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos]
              have hb := hLhat_abs i hi t hmem.2
              have hp : (8 / 5 : ℝ) ^ (i - t) ≤ (8 / 5 : ℝ) ^ 15 :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have hnum : (8 / 5 : ℝ) ^ 15 - 1 ≤ 1200 := by norm_num
              calc |(fpDualLInv MU a i t : ℝ)| ≤ ((8 / 5 : ℝ) ^ (i - t) - 1) * (P2I : ℝ) := hb
                _ ≤ 1200 * (P2I : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hp, hnum]) h2P_pos.le
            exact mul_le_mul hL1 (hmu_err t hmem.1 hmem.2.le) (abs_nonneg _) (by norm_num)
        _ = ((Finset.Ico (l + 1) i).card : ℝ) * ((1200 : ℝ) * (4 * eps8)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (16 : ℝ) * (1200 : ℝ) * (4 * eps8) := by
            have hc : ((Finset.Ico (l + 1) i).card : ℝ) ≤ 16 := by
              rw [Nat.card_Ico]; exact_mod_cast (by omega : i - (l + 1) ≤ 16)
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hc (by positivity)
    have htri1 := abs_sub (Lhat i l + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
          ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ)) -
        ((MU (a + i) (a + l) : ℝ) / (P2I : ℝ) - L i l))
        (∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ) - L t l))
    have htri2 := abs_sub (Lhat i l + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
          ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ)))
        ((MU (a + i) (a + l) : ℝ) / (P2I : ℝ) - L i l)
    have hK_eps : (DBKZ_K : ℝ) / (P2I : ℝ) ≤ 16 * eps8 := by
      rw [hK16]
      calc ((16 : Nat) : ℝ) / (P2I : ℝ) = 16 * (1 / (P2I : ℝ)) := by push_cast; ring
        _ ≤ 16 * eps8 := mul_le_mul_of_nonneg_left h1_le_eps (by norm_num)
    have hm_il := hmu_err i hl le_rfl
    linarith
  have hw_le : ∀ l < DBKZ_K, |w l| ≤ 13 * Real.sqrt Q_d := by
    intro l hl
    have hterm_le : (gsSq (rowToCol R) (a + (DBKZ_K - 1)) / gsSq (rowToCol R) (a + l)) * w l ^ 2 ≤ Q_d := by
      rw [hQ_eq]
      have h := Finset.single_le_sum (s := Finset.range DBKZ_K)
        (f := fun r => (gsSq (rowToCol R) (a + (DBKZ_K - 1)) / gsSq (rowToCol R) (a + (DBKZ_K - 1 - r))) *
          w (DBKZ_K - 1 - r) ^ 2)
        (fun r hr => mul_nonneg (div_nonneg (hgs_pos (DBKZ_K - 1) (by decide)).le
          (hgs_pos (DBKZ_K - 1 - r) (by omega)).le) (sq_nonneg _))
        (Finset.mem_range.mpr (show DBKZ_K - 1 - l < DBKZ_K by omega))
      simpa only [show DBKZ_K - 1 - (DBKZ_K - 1 - l) = l by omega] using h
    have hrat_l : gsSq (rowToCol R) (a + l) ≤ (169 : ℝ) * gsSq (rowToCol R) (a + (DBKZ_K - 1)) := by
      rw [gsSq_rowToCol_eq_gsSqQ (j := a + l) R inv.hdet (by omega),
          gsSq_rowToCol_eq_gsSqQ (j := a + (DBKZ_K - 1)) R inv.hdet (by omega)]
      have h1 := fp_gsSqQ_ratio inv (l := a + l) (j := a + (DBKZ_K - 1)) (by omega) (by omega)
      have ha15 : alpha ^ (a + (DBKZ_K - 1) - (a + l)) ≤ (7 / 5 : ℚ) ^ 15 :=
        (pow_le_pow_right₀ inv.halpha_ge (by omega)).trans
          (pow_le_pow_left₀ (by linarith [inv.halpha_ge]) (inv.halpha_le.trans (by norm_num)) 15)
      have hnum : (7 / 5 : ℚ) ^ 15 ≤ 169 := by norm_num
      have h2 := h1.trans (mul_le_mul_of_nonneg_right (ha15.trans hnum)
        (bStar_props R inv.hdet (a + (DBKZ_K - 1)) (by omega)).2.1.le)
      exact_mod_cast h2
    have hw_sq : w l ^ 2 ≤ 169 * Q_d := by
      have hterm' : gsSq (rowToCol R) (a + (DBKZ_K - 1)) * w l ^ 2 ≤ Q_d * gsSq (rowToCol R) (a + l) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (hgs_pos l hl)] at hterm_le
        exact hterm_le
      have hstep : gsSq (rowToCol R) (a + (DBKZ_K - 1)) * w l ^ 2 ≤
          gsSq (rowToCol R) (a + (DBKZ_K - 1)) * (169 * Q_d) := by
        calc gsSq (rowToCol R) (a + (DBKZ_K - 1)) * w l ^ 2
            ≤ Q_d * gsSq (rowToCol R) (a + l) := hterm'
          _ ≤ Q_d * (169 * gsSq (rowToCol R) (a + (DBKZ_K - 1))) :=
              mul_le_mul_of_nonneg_left hrat_l hQ_pos.le
          _ = gsSq (rowToCol R) (a + (DBKZ_K - 1)) * (169 * Q_d) := by ring
      exact le_of_mul_le_mul_left hstep (hgs_pos (DBKZ_K - 1) (by decide))
    have hsq13 : (13 * Real.sqrt Q_d) ^ 2 = 169 * Q_d := by
      rw [mul_pow, Real.sq_sqrt hQ_pos.le]; ring
    nlinarith only [hw_sq, hsq13, sq_abs (w l), sq_nonneg (13 * Real.sqrt Q_d - |w l|), abs_nonneg (w l), Real.sqrt_nonneg Q_d]
  let dterm : Nat → ℝ := fun r =>
    (fpTerm FP_P (fpDualD D a r) (fpSj (fpDualMU MU a) 0 r DBKZ_K z) (z r) : ℝ) / (P2I : ℝ) -
      (gsSq (rowToCol R) (a + (DBKZ_K - 1)) / gsSq (rowToCol R) (a + (DBKZ_K - 1 - r))) *
        w (DBKZ_K - 1 - r) ^ 2
  have hrho_diff : (fpRho FP_P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K z : ℝ) / (P2I : ℝ) - Q_d =
      ∑ r ∈ Finset.range DBKZ_K, dterm r := by
    rw [hQ_eq]; unfold fpRho fpTailRho
    rw [Nat.Ico_zero_eq_range]
    push_cast; rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by dsimp only [dterm]; simp only [Nat.zero_add]
  have hterm_bound : ∀ r ∈ Finset.range DBKZ_K,
      |dterm r| ≤
      Q_d * (4 * eps8 + 2 / (P2I : ℝ) +
        2 * (1 + 4 * eps8 + 2 / (P2I : ℝ)) * Real.sqrt rat * C_d +
        (1 + 4 * eps8 + 2 / (P2I : ℝ)) * rat * C_d ^ 2 +
        (200 : ℝ) * (2 * rat + 2) / (P2I : ℝ)) := by
    intro r hr_mem
    have hr : r < DBKZ_K := Finset.mem_range.mp hr_mem
    dsimp only [dterm]
    set i := DBKZ_K - 1 - r
    have hiK : i < DBKZ_K := by omega
    set gsr : ℝ := gsSq (rowToCol R) (a + (DBKZ_K - 1)) / gsSq (rowToCol R) (a + i)
    set Dr : ℝ := (fpDualD D a r : ℝ) / (P2I : ℝ)
    set u_fp : ℝ := (z r : ℝ) + (fpSj (fpDualMU MU a) 0 r DBKZ_K z : ℝ) / (P2I : ℝ)
    have hgsr_pos : 0 < gsr := div_pos (hgs_pos (DBKZ_K - 1) (by decide)) (hgs_pos i hiK)
    have hgsr_le_rat : gsr ≤ rat := by
      dsimp only [gsr, rat]
      rw [gsSq_rowToCol_eq_gsSqQ (j := a + (DBKZ_K - 1)) R inv.hdet (by omega),
          gsSq_rowToCol_eq_gsSqQ (j := a + i) R inv.hdet (by omega)]
      have h1 : (gsSqQ R (a + (DBKZ_K - 1)) (by omega) : ℝ) ≤ (M_gs : ℝ) := by
        exact_mod_cast hM_gs (a + (DBKZ_K - 1)) (by omega)
      have h2 : (m_gs : ℝ) ≤ (gsSqQ R (a + i) (by omega) : ℝ) := by
        exact_mod_cast hm_gs (a + i) (by omega)
      exact div_le_div₀ hM_R.le h1 hm_R h2
    have hD_err : |Dr - gsr| ≤ (4 * eps8 + 2 / (P2I : ℝ)) * gsr ∧ 0 < fpDualD D a r := by
      have hDlast_pos := (fp_D_pos inv (by omega : a + (DBKZ_K - 1) < k)).2
      have hDi_pos := (fp_D_pos inv (by omega : a + i < k)).2
      have hDlast_R : (0 : ℝ) < (D (a + (DBKZ_K - 1)) : ℝ) := by exact_mod_cast hDlast_pos
      have hDi_R : (0 : ℝ) < (D (a + i) : ℝ) := by exact_mod_cast hDi_pos
      have herr_last : |(D (a + (DBKZ_K - 1)) : ℝ) / (P2I : ℝ) - gsSq (rowToCol R) (a + (DBKZ_K - 1))| ≤
          eps8 * gsSq (rowToCol R) (a + (DBKZ_K - 1)) := by
        rw [gsSq_rowToCol_eq_gsSqQ (j := a + (DBKZ_K - 1)) R inv.hdet (by omega)]
        have h1 := hD_errQ (a + (DBKZ_K - 1)) (by omega)
        have h8 : (78 / 25 : ℚ) ^ (a + (DBKZ_K - 1)) ≤ (78 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : |(D (a + (DBKZ_K - 1)) : ℚ) / (P2I : ℚ) - gsSqQ R (a + (DBKZ_K - 1)) (by omega)| ≤
            125 * ((78 / 25 : ℚ) ^ k / (P2I : ℚ)) * gsSqQ R (a + (DBKZ_K - 1)) (by omega) := by
          refine h1.trans (mul_le_mul_of_nonneg_right ?_ (bStar_props R inv.hdet (a + (DBKZ_K - 1)) (by omega)).2.1.le)
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h8 h2P_Q.le) (by norm_num)
        have h2R := Rat.cast_le (K := ℝ).mpr h2
        push_cast at h2R
        dsimp only [eps8]; exact h2R
      have herr_i : |(D (a + i) : ℝ) / (P2I : ℝ) - gsSq (rowToCol R) (a + i)| ≤
          eps8 * gsSq (rowToCol R) (a + i) := by
        rw [gsSq_rowToCol_eq_gsSqQ (j := a + i) R inv.hdet (by omega)]
        have h1 := hD_errQ (a + i) (by omega)
        have h8 : (78 / 25 : ℚ) ^ (a + i) ≤ (78 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : |(D (a + i) : ℚ) / (P2I : ℚ) - gsSqQ R (a + i) (by omega)| ≤
            125 * ((78 / 25 : ℚ) ^ k / (P2I : ℚ)) * gsSqQ R (a + i) (by omega) := by
          refine h1.trans (mul_le_mul_of_nonneg_right ?_ (bStar_props R inv.hdet (a + i) (by omega)).2.1.le)
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h8 h2P_Q.le) (by norm_num)
        have h2R := Rat.cast_le (K := ℝ).mpr h2
        push_cast at h2R
        dsimp only [eps8]; exact h2R
      have hgsr_ge : 1 / (169 : ℝ) ≤ gsr := by
        dsimp only [gsr]
        rw [gsSq_rowToCol_eq_gsSqQ (j := a + (DBKZ_K - 1)) R inv.hdet (by omega),
            gsSq_rowToCol_eq_gsSqQ (j := a + i) R inv.hdet (by omega)]
        have h1 := fp_gsSqQ_ratio inv (l := a + i) (j := a + (DBKZ_K - 1)) (by omega) (by omega)
        have ha15 : alpha ^ (a + (DBKZ_K - 1) - (a + i)) ≤ (7 / 5 : ℚ) ^ 15 :=
          (pow_le_pow_right₀ inv.halpha_ge (by omega)).trans
            (pow_le_pow_left₀ (by linarith [inv.halpha_ge]) (inv.halpha_le.trans (by norm_num)) 15)
        have hnum : (7 / 5 : ℚ) ^ 15 ≤ 169 := by norm_num
        have h2 : (gsSqQ R (a + i) (by omega) : ℝ) ≤ 169 * (gsSqQ R (a + (DBKZ_K - 1)) (by omega) : ℝ) := by
          exact_mod_cast h1.trans (mul_le_mul_of_nonneg_right (ha15.trans hnum)
            (bStar_props R inv.hdet (a + (DBKZ_K - 1)) (by omega)).2.1.le)
        rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast (bStar_props R inv.hdet (a + i) (by omega)).2.1)]
        linarith
      have hdm := Int.mul_ediv_add_emod (D (a + (DBKZ_K - 1)) * P2I) (D (a + i))
      have hrm0 := Int.emod_nonneg (D (a + (DBKZ_K - 1)) * P2I) hDi_pos.ne'
      have hrm1 := Int.emod_lt_of_pos (D (a + (DBKZ_K - 1)) * P2I) hDi_pos
      have hdiv_le : Dr ≤ (D (a + (DBKZ_K - 1)) : ℝ) / (D (a + i) : ℝ) := by
        have hI : fpDualD D a r * D (a + i) ≤ D (a + (DBKZ_K - 1)) * P2I := by
          rw [hfpDualD_def r]; linarith
        have hR : (fpDualD D a r : ℝ) * (D (a + i) : ℝ) ≤ (D (a + (DBKZ_K - 1)) : ℝ) * (P2I : ℝ) := by
          exact_mod_cast hI
        dsimp only [Dr]; rw [div_le_div_iff₀ h2P_pos hDi_R]; linarith
      have hdiv_gt : (D (a + (DBKZ_K - 1)) : ℝ) / (D (a + i) : ℝ) - 1 / (P2I : ℝ) < Dr := by
        have hI : D (a + (DBKZ_K - 1)) * P2I < (fpDualD D a r + 1) * D (a + i) := by
          rw [hfpDualD_def r, add_mul, one_mul, mul_comm ((D (a + (DBKZ_K - 1)) * P2I) / D (a + i))]
          linarith
        have hR : (D (a + (DBKZ_K - 1)) : ℝ) * (P2I : ℝ) < ((fpDualD D a r : ℝ) + 1) * (D (a + i) : ℝ) := by
          exact_mod_cast hI
        dsimp only [Dr]; rw [sub_lt_iff_lt_add, ← add_div, div_lt_div_iff₀ hDi_R h2P_pos]; linarith
      have hrat_D3 : |(D (a + (DBKZ_K - 1)) : ℝ) / (D (a + i) : ℝ) - gsr| ≤ 3 * eps8 * gsr := by
        have hEq : (D (a + (DBKZ_K - 1)) : ℝ) / (D (a + i) : ℝ) =
            ((D (a + (DBKZ_K - 1)) : ℝ) / (P2I : ℝ)) / ((D (a + i) : ℝ) / (P2I : ℝ)) := by
          field_simp [h2P_pos.ne']
        rw [hEq]
        have hlo_i : (1 - eps8) * gsSq (rowToCol R) (a + i) ≤ (D (a + i) : ℝ) / (P2I : ℝ) := by
          linarith [(abs_le.mp herr_i).1]
        have hhi_i : (D (a + i) : ℝ) / (P2I : ℝ) ≤ (1 + eps8) * gsSq (rowToCol R) (a + i) := by
          linarith [(abs_le.mp herr_i).2]
        have hlo_l : (1 - eps8) * gsSq (rowToCol R) (a + (DBKZ_K - 1)) ≤ (D (a + (DBKZ_K - 1)) : ℝ) / (P2I : ℝ) := by
          linarith [(abs_le.mp herr_last).1]
        have hhi_l : (D (a + (DBKZ_K - 1)) : ℝ) / (P2I : ℝ) ≤ (1 + eps8) * gsSq (rowToCol R) (a + (DBKZ_K - 1)) := by
          linarith [(abs_le.mp herr_last).2]
        have hdi_div_pos : 0 < (D (a + i) : ℝ) / (P2I : ℝ) := div_pos hDi_R h2P_pos
        rw [abs_le]; constructor
        · have h1 : ((1 - eps8) / (1 + eps8)) * gsr ≤
              ((D (a + (DBKZ_K - 1)) : ℝ) / (P2I : ℝ)) / ((D (a + i) : ℝ) / (P2I : ℝ)) := by
            dsimp only [gsr]
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith only [heps_nn]) (hgs_pos i hiK)) hdi_div_pos]
            exact mul_le_mul hlo_l hhi_i hdi_div_pos.le (div_nonneg hDlast_R.le h2P_pos.le)
          have h2 : 1 - 3 * eps8 ≤ (1 - eps8) / (1 + eps8) := by
            rw [le_div_iff₀ (by linarith only [heps_nn])]; nlinarith only [heps_nn, heps_le]
          have h3 := mul_le_mul_of_nonneg_right h2 hgsr_pos.le
          linarith only [h1, h3]
        · have h1 : ((D (a + (DBKZ_K - 1)) : ℝ) / (P2I : ℝ)) / ((D (a + i) : ℝ) / (P2I : ℝ)) ≤
              ((1 + eps8) / (1 - eps8)) * gsr := by
            dsimp only [gsr]
            rw [div_mul_div_comm, div_le_div_iff₀ hdi_div_pos (mul_pos (by linarith only [heps_le]) (hgs_pos i hiK))]
            exact mul_le_mul hhi_l hlo_i
              (mul_nonneg (by linarith only [heps_le]) (hgs_pos i hiK).le)
              (mul_nonneg (by linarith only [heps_nn]) (hgs_pos (DBKZ_K - 1) (by decide)).le)
          have h2 : (1 + eps8) / (1 - eps8) ≤ 1 + 3 * eps8 := by
            rw [div_le_iff₀ (by linarith only [heps_le])]; nlinarith only [heps_nn, heps_le]
          have h3 := mul_le_mul_of_nonneg_right h2 hgsr_pos.le
          linarith only [h1, h3]
      have h1_le_eps_gsr : 1 / (P2I : ℝ) ≤ eps8 * gsr := by
        have h8k : (169 : ℝ) ≤ 125 * (78 / 25 : ℝ) ^ k := by
          have hk2 : 2 ≤ k := by omega
          have hb : (78 / 25 : ℝ) ^ 2 ≤ (78 / 25 : ℝ) ^ k :=
            pow_le_pow_right₀ (by norm_num) hk2
          have h169 : (169 : ℝ) ≤ 125 * (78 / 25 : ℝ) ^ 2 := by norm_num
          have hm := mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 125)
          linarith
        have h2 : (169 : ℝ) / (P2I : ℝ) ≤ eps8 := by
          calc (169 : ℝ) / (P2I : ℝ) ≤ (125 * (78 / 25 : ℝ) ^ k) / (P2I : ℝ) :=
                div_le_div_of_nonneg_right h8k h2P_pos.le
            _ = 125 * ((78 / 25 : ℝ) ^ k / (P2I : ℝ)) := by ring
            _ = eps8 := by dsimp only [eps8]
        calc 1 / (P2I : ℝ) = ((169 : ℝ) / (P2I : ℝ)) * (1 / (169 : ℝ)) := by ring
          _ ≤ eps8 * gsr := mul_le_mul h2 hgsr_ge (by norm_num) heps_nn
      have hDr_pos : 0 < Dr := by
        have hlo := (abs_le.mp hrat_D3).1
        have h4e : 4 * eps8 * gsr ≤ (4 / 10000 : ℝ) * gsr :=
          mul_le_mul_of_nonneg_right (by linarith only [heps_le]) hgsr_pos.le
        linarith only [hlo, hgsr_pos, h4e, h1_le_eps_gsr, hdiv_gt]
      constructor
      · rw [abs_le]; have hba := abs_le.mp hrat_D3
        have h2p_gsr : 0 ≤ (2 / (P2I : ℝ)) * gsr := mul_nonneg (div_nonneg (by norm_num) h2P_pos.le) hgsr_pos.le
        have heps_gsr : 0 ≤ eps8 * gsr := mul_nonneg heps_nn hgsr_pos.le
        constructor <;> linarith only [hba.1, hba.2, hdiv_le, hdiv_gt, h1_le_eps_gsr, h2p_gsr, heps_gsr]
      · have : (0 : ℝ) < (fpDualD D a r : ℝ) := (div_pos_iff_of_pos_right h2P_pos).mp hDr_pos
        exact_mod_cast this
    have hu_fp_eq : u_fp = u i + ∑ j ∈ Finset.range i, Lhat i j * u j := by
      dsimp only [u_fp, fpSj, fpDualMU, Lhat, u]
      have hzr : z r = z (DBKZ_K - 1 - i) := by congr 1; omega
      rw [hzr]; congr 1
      push_cast; rw [Finset.sum_div]
      refine Finset.sum_bij (fun t _ => DBKZ_K - 1 - t) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega
      · intro t1 ht1 t2 ht2 heq; rw [Finset.mem_Ico] at ht1 ht2; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨DBKZ_K - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht
        rw [Finset.mem_Ico] at ht
        simp only [Nat.zero_add, show DBKZ_K - 1 - (DBKZ_K - 1 - t) = t by omega,
          show DBKZ_K - 1 - r = i by omega]
        ring
    have hdu_diff : |u_fp - w i| ≤ C_d * Real.sqrt Q_d := by
      rw [hu_fp_eq, dual_perturbation_identity Lhat L u i]
      calc |∑ l ∈ Finset.range i,
              (Lhat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * L t l) * w l|
          ≤ ∑ l ∈ Finset.range i, |Lhat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, Lhat i t * L t l| * |w l| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun l _ => abs_mul _ _
        _ ≤ ∑ _l ∈ Finset.range i, ((80000 : ℝ) * eps8) * (13 * Real.sqrt Q_d) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hli := Finset.mem_range.mp hl
            exact mul_le_mul (hDelta i hiK l hli) (hw_le l (by omega)) (abs_nonneg _) (by positivity)
        _ = (i : ℝ) * (((80000 : ℝ) * eps8) * (13 * Real.sqrt Q_d)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ C_d * Real.sqrt Q_d := by
            have hi16 : (i : ℝ) ≤ 16 := by exact_mod_cast (by omega : i ≤ 16)
            calc (i : ℝ) * (((80000 : ℝ) * eps8) * (13 * Real.sqrt Q_d))
                = ((i : ℝ) * 1040000) * (eps8 * Real.sqrt Q_d) := by ring
              _ ≤ (16 * 1040000) * (eps8 * Real.sqrt Q_d) :=
                  mul_le_mul_of_nonneg_right (by linarith only [hi16]) (by positivity)
              _ ≤ (20000000 : ℝ) * (eps8 * Real.sqrt Q_d) :=
                  mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              _ = C_d * Real.sqrt Q_d := by dsimp only [C_d]; ring
    have hterm_le_Q : gsr * w i ^ 2 ≤ Q_d := by
      rw [hQ_eq]
      exact Finset.single_le_sum (s := Finset.range DBKZ_K)
        (f := fun s => (gsSq (rowToCol R) (a + (DBKZ_K - 1)) / gsSq (rowToCol R) (a + (DBKZ_K - 1 - s))) *
          w (DBKZ_K - 1 - s) ^ 2)
        (fun s hs => mul_nonneg (div_nonneg (hgs_pos (DBKZ_K - 1) (by decide)).le
          (hgs_pos (DBKZ_K - 1 - s) (by omega)).le) (sq_nonneg _))
        hr_mem
    have hsqrt_wi : Real.sqrt gsr * |w i| ≤ Real.sqrt Q_d := by
      have hsq : (Real.sqrt gsr * |w i|) ^ 2 = gsr * w i ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hgsr_pos.le, sq_abs]
      nlinarith only [hsq, hterm_le_Q, Real.sq_sqrt hQ_pos.le, Real.sqrt_nonneg Q_d,
        mul_nonneg (Real.sqrt_nonneg gsr) (abs_nonneg (w i)),
        sq_nonneg (Real.sqrt Q_d - Real.sqrt gsr * |w i|)]
    have hsqrt_gsr : Real.sqrt gsr ≤ Real.sqrt rat := Real.sqrt_le_sqrt hgsr_le_rat
    set epsD : ℝ := 4 * eps8 + 2 / (P2I : ℝ)
    have hDr_le : Dr ≤ (1 + epsD) * gsr := by linarith [(abs_le.mp hD_err.1).2]
    have hDr_nn : 0 ≤ Dr := div_nonneg (by exact_mod_cast hD_err.2.le) h2P_pos.le
    have hDr_le2rat : Dr ≤ 2 * rat := by
      have h1 : epsD ≤ 1 := by
        have h2p : 2 / (P2I : ℝ) ≤ 2 * eps8 := by
          rw [show (2 : ℝ) / (P2I : ℝ) = 2 * (1 / (P2I : ℝ)) by ring]; linarith only [h1_le_eps]
        dsimp only [epsD]; linarith only [h2p, heps_le]
      calc Dr ≤ (1 + epsD) * gsr := hDr_le
        _ ≤ 2 * rat := mul_le_mul (by linarith only [h1]) hgsr_le_rat hgsr_pos.le (by norm_num)
    have hfpT := hfpT_all r hD_err.2
    have hfpT_lo : u_fp ^ 2 * Dr - (Dr + 1) / (P2I : ℝ) <
        (fpTerm FP_P (fpDualD D a r) (fpSj (fpDualMU MU a) 0 r DBKZ_K z) (z r) : ℝ) / (P2I : ℝ) := hfpT.1
    have hfpT_hi : (fpTerm FP_P (fpDualD D a r) (fpSj (fpDualMU MU a) 0 r DBKZ_K z) (z r) : ℝ) / (P2I : ℝ) ≤
        u_fp ^ 2 * Dr := hfpT.2
    have hu_sq_diff : |u_fp ^ 2 - w i ^ 2| ≤ 2 * |w i| * (C_d * Real.sqrt Q_d) + (C_d * Real.sqrt Q_d) ^ 2 := by
      have heq : u_fp ^ 2 - w i ^ 2 = 2 * w i * (u_fp - w i) + (u_fp - w i) ^ 2 := by ring
      rw [heq]
      calc |2 * w i * (u_fp - w i) + (u_fp - w i) ^ 2|
          ≤ |2 * w i * (u_fp - w i)| + |(u_fp - w i) ^ 2| := abs_add_le _ _
        _ = 2 * |w i| * |u_fp - w i| + |u_fp - w i| ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
        _ ≤ 2 * |w i| * (C_d * Real.sqrt Q_d) + (C_d * Real.sqrt Q_d) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hdu_diff (mul_nonneg (by norm_num) (abs_nonneg (w i))))
              (pow_le_pow_left₀ (abs_nonneg _) hdu_diff 2)
    have hmid : |u_fp ^ 2 * Dr - gsr * w i ^ 2| ≤
        Q_d * (epsD + 2 * (1 + epsD) * Real.sqrt rat * C_d + (1 + epsD) * rat * C_d ^ 2) := by
      have hdecomp : u_fp ^ 2 * Dr - gsr * w i ^ 2 = (Dr - gsr) * w i ^ 2 + Dr * (u_fp ^ 2 - w i ^ 2) := by ring
      rw [hdecomp]
      have h1 : |(Dr - gsr) * w i ^ 2| ≤ epsD * Q_d := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (w i))]
        calc |Dr - gsr| * w i ^ 2 ≤ (epsD * gsr) * w i ^ 2 := mul_le_mul_of_nonneg_right hD_err.1 (sq_nonneg _)
          _ = epsD * (gsr * w i ^ 2) := by ring
          _ ≤ epsD * Q_d := mul_le_mul_of_nonneg_left hterm_le_Q (by positivity)
      have h2 : |Dr * (u_fp ^ 2 - w i ^ 2)| ≤
          (1 + epsD) * (2 * Real.sqrt rat * Q_d * C_d + rat * Q_d * C_d ^ 2) := by
        rw [abs_mul, abs_of_nonneg hDr_nn]
        have ha := mul_le_mul hDr_le hu_sq_diff (abs_nonneg _) (by positivity)
        have hb : gsr * (2 * |w i| * (C_d * Real.sqrt Q_d)) =
            2 * Real.sqrt gsr * (Real.sqrt gsr * |w i|) * C_d * Real.sqrt Q_d := by
          have hsq : Real.sqrt gsr * Real.sqrt gsr = gsr := Real.mul_self_sqrt hgsr_pos.le
          calc gsr * (2 * |w i| * (C_d * Real.sqrt Q_d))
              = (Real.sqrt gsr * Real.sqrt gsr) * (2 * |w i| * (C_d * Real.sqrt Q_d)) := by rw [hsq]
            _ = 2 * Real.sqrt gsr * (Real.sqrt gsr * |w i|) * C_d * Real.sqrt Q_d := by ring
        have hc : gsr * (2 * |w i| * (C_d * Real.sqrt Q_d)) ≤ 2 * Real.sqrt rat * Q_d * C_d := by
          rw [hb]
          have hmul : Real.sqrt gsr * (Real.sqrt gsr * |w i|) ≤ Real.sqrt rat * Real.sqrt Q_d :=
            mul_le_mul hsqrt_gsr hsqrt_wi (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (Real.sqrt_nonneg _)
          have hsq : Real.sqrt Q_d * Real.sqrt Q_d = Q_d := Real.mul_self_sqrt hQ_pos.le
          have hCd_nn : 0 ≤ C_d := by positivity
          have : 2 * (Real.sqrt gsr * (Real.sqrt gsr * |w i|)) * C_d * Real.sqrt Q_d ≤
              2 * (Real.sqrt rat * Real.sqrt Q_d) * C_d * Real.sqrt Q_d := by
            have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2))
              (mul_nonneg hCd_nn (Real.sqrt_nonneg Q_d))
            linarith only [h1]
          have heq2 : 2 * (Real.sqrt rat * Real.sqrt Q_d) * C_d * Real.sqrt Q_d =
              2 * Real.sqrt rat * (Real.sqrt Q_d * Real.sqrt Q_d) * C_d := by ring
          rw [heq2, hsq] at this; linarith only [this]
        have hd : gsr * (C_d * Real.sqrt Q_d) ^ 2 ≤ rat * Q_d * C_d ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hQ_pos.le]
          have := mul_le_mul_of_nonneg_right hgsr_le_rat (mul_nonneg (sq_nonneg C_d) hQ_pos.le)
          linarith only [this]
        calc Dr * |u_fp ^ 2 - w i ^ 2|
            ≤ (1 + epsD) * gsr * (2 * |w i| * (C_d * Real.sqrt Q_d) + (C_d * Real.sqrt Q_d) ^ 2) := ha
          _ = (1 + epsD) * (gsr * (2 * |w i| * (C_d * Real.sqrt Q_d)) + gsr * (C_d * Real.sqrt Q_d) ^ 2) := by ring
          _ ≤ (1 + epsD) * (2 * Real.sqrt rat * Q_d * C_d + rat * Q_d * C_d ^ 2) :=
              mul_le_mul_of_nonneg_left (add_le_add hc hd) (by positivity)
      calc |(Dr - gsr) * w i ^ 2 + Dr * (u_fp ^ 2 - w i ^ 2)|
          ≤ |(Dr - gsr) * w i ^ 2| + |Dr * (u_fp ^ 2 - w i ^ 2)| := abs_add_le _ _
        _ ≤ epsD * Q_d + (1 + epsD) * (2 * Real.sqrt rat * Q_d * C_d + rat * Q_d * C_d ^ 2) := add_le_add h1 h2
        _ = Q_d * (epsD + 2 * (1 + epsD) * Real.sqrt rat * C_d + (1 + epsD) * rat * C_d ^ 2) := by ring
    have hround : (Dr + 1) / (P2I : ℝ) ≤ Q_d * ((200 : ℝ) * (2 * rat + 2) / (P2I : ℝ)) := by
      have h1 : (Dr + 1) / (P2I : ℝ) ≤ (2 * rat + 2) / (P2I : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) h2P_pos.le
      have h2 : (2 * rat + 2) / (P2I : ℝ) ≤ Q_d * ((200 : ℝ) * (2 * rat + 2) / (P2I : ℝ)) := by
        have : 1 ≤ Q_d * 200 := by linarith
        calc (2 * rat + 2) / (P2I : ℝ) = 1 * ((2 * rat + 2) / (P2I : ℝ)) := (one_mul _).symm
          _ ≤ (Q_d * 200) * ((2 * rat + 2) / (P2I : ℝ)) := mul_le_mul_of_nonneg_right this (by positivity)
          _ = Q_d * ((200 : ℝ) * (2 * rat + 2) / (P2I : ℝ)) := by ring
      linarith
    rw [abs_le]; have hba := abs_le.mp hmid
    constructor <;> linarith
  have habs_all : |(fpRho FP_P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K z : ℝ) / (P2I : ℝ) - Q_d| ≤
      Q_d * η := by
    rw [hrho_diff]
    calc |∑ r ∈ Finset.range DBKZ_K, dterm r|
        ≤ ∑ r ∈ Finset.range DBKZ_K, |dterm r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range DBKZ_K, Q_d * (4 * eps8 + 2 / (P2I : ℝ) +
            2 * (1 + 4 * eps8 + 2 / (P2I : ℝ)) * Real.sqrt rat * C_d +
            (1 + 4 * eps8 + 2 / (P2I : ℝ)) * rat * C_d ^ 2 +
            (200 : ℝ) * (2 * rat + 2) / (P2I : ℝ)) := Finset.sum_le_sum hterm_bound
      _ = Q_d * ((DBKZ_K : ℝ) * (4 * eps8 + 2 / (P2I : ℝ) +
            2 * (1 + 4 * eps8 + 2 / (P2I : ℝ)) * Real.sqrt rat * C_d +
            (1 + 4 * eps8 + 2 / (P2I : ℝ)) * rat * C_d ^ 2 +
            (200 : ℝ) * (2 * rat + 2) / (P2I : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ Q_d * η := mul_le_mul_of_nonneg_left hprec hQ_pos.le
  have hba := abs_le.mp habs_all
  constructor <;> linarith

-- =====================================================================
-- 5. Direct `BlockStep` Constructors (Primal & Dual) + Small-`k` Exact SVP
-- =====================================================================

theorem primal_blockStep_of_fp_enum_euclid {k a : Nat} {R R' : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {alpha : ℚ} {bestX : Nat → Int} {g : Int} {η : ℝ}
    (haK : a + DBKZ_K ≤ k) (inv : FPCholeskyInv R MU D k FP_P alpha)
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hblk : SameRowBlock a DBKZ_K R R') (hgnz : g ≠ 0)
    (hcomb : ∀ c : Fin k, g * R' ⟨a, by unfold DBKZ_K at haK; omega⟩ c =
      ∑ t ∈ Finset.range DBKZ_K, if ht : t < DBKZ_K then bestX t * R ⟨a + t, by omega⟩ c else 0)
    (hmin : ∀ y : Nat → Int, (∃ t < DBKZ_K, y t ≠ 0) →
      fpRho FP_P MU D a DBKZ_K bestX ≤ fpRho FP_P MU D a DBKZ_K y)
    (hrel_bx : (1 - η) * (fpProjQForm R a DBKZ_K haK bestX : ℝ) ≤
      (fpRho FP_P MU D a DBKZ_K bestX : ℝ) / (2 : ℝ) ^ FP_P)
    (hrel_y : ∀ y : Nat → Int, (∃ t < DBKZ_K, y t ≠ 0) →
      (fpProjQForm R a DBKZ_K haK y : ℝ) ≤ gsSq (rowToCol R) a →
      (fpRho FP_P MU D a DBKZ_K y : ℝ) / (2 : ℝ) ^ FP_P ≤
        (1 + η) * (fpProjQForm R a DBKZ_K haK y : ℝ)) :
    BlockStep (h16CE * Real.sqrt ((1 + η) / (1 - η))) (DBKZ_K - 1) a (a + 1) a (a + DBKZ_K)
      (rowToCol R) (rowToCol R') := by
  have hK16 : DBKZ_K = 16 := rfl
  have hR_det : (rowToCol R).det ≠ 0 := by
    unfold rowToCol; rw [Matrix.det_transpose]; exact inv.hdet
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  have h1p : 0 < 1 + η := by linarith
  have hrat_pos : 0 < (1 + η) / (1 - η) := div_pos h1p h1m
  have hheff_pos : 0 < h16CE * Real.sqrt ((1 + η) / (1 - η)) := mul_pos h16CE_pos (Real.sqrt_pos.mpr hrat_pos)
  obtain ⟨y, hy_nz, hy_le_a, hy_ce⟩ := exists_short_primal_cohnElkies16 haK inv.hdet
  generalize FP_P = P at *
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ P := pow_pos (by norm_num) P
  have hminR : (fpRho P MU D a DBKZ_K bestX : ℝ) / (2 : ℝ) ^ P ≤
      (fpRho P MU D a DBKZ_K y : ℝ) / (2 : ℝ) ^ P :=
    div_le_div_of_nonneg_right (by exact_mod_cast hmin y hy_nz) h2P_pos.le
  have hgs_le_bx := gsSq_le_fpProjQForm_of_primal_euclid (by decide) haK inv.hdet hblk hgnz hcomb
  have hgs_le_y : gsSq (rowToCol R') a ≤ ((1 + η) / (1 - η)) * (fpProjQForm R a DBKZ_K haK y : ℝ) := by
    have h1 : (1 - η) * gsSq (rowToCol R') a ≤ (1 + η) * (fpProjQForm R a DBKZ_K haK y : ℝ) := by
      have h0 : (1 - η) * gsSq (rowToCol R') a ≤ (1 - η) * (fpProjQForm R a DBKZ_K haK bestX : ℝ) :=
        mul_le_mul_of_nonneg_left hgs_le_bx h1m.le
      exact h0.trans (hrel_bx.trans (hminR.trans (hrel_y y hy_nz hy_le_a)))
    rw [div_mul_eq_mul_div, le_div_iff₀ h1m]; linarith
  obtain ⟨U, hU, hEq⟩ := hblk.exists_blockUnimodular hR_det
  have hR'_det : (rowToCol R').det ≠ 0 := by
    rw [hEq]; exact SameLattice.det_ne_zero ⟨U, hU.unimodular, rfl⟩ hR_det
  have hprod_eq : ∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j) =
      ∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R) (a + j) := by
    rw [← vol_div_eq_prod_gsSq hR'_det a DBKZ_K, ← vol_div_eq_prod_gsSq hR_det a DBKZ_K,
        hEq, hU.vol_eq_of_ge (rowToCol R) le_rfl, hU.vol_eq_of_le (rowToCol R) le_rfl]
  have hprod_pos : 0 < ∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j) :=
    Finset.prod_pos fun j _ => gsSq_pos hR'_det (a + j)
  have hcomb_ce : gsSq (rowToCol R') a ≤
      (h16CE * Real.sqrt ((1 + η) / (1 - η))) ^ 2 *
        (∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j)) ^ ((1 : ℝ) / (DBKZ_K : ℝ)) := by
    rw [hprod_eq, mul_pow, Real.sq_sqrt hrat_pos.le]
    have h1 := hgs_le_y.trans (mul_le_mul_of_nonneg_left hy_ce hrat_pos.le)
    linarith
  have hpow : gsSq (rowToCol R') a ^ DBKZ_K ≤
      (h16CE * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * DBKZ_K) *
        ∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j) := by
    have h1 := pow_le_pow_left₀ (gsSq_pos hR'_det a).le hcomb_ce DBKZ_K
    rw [mul_pow, ← pow_mul,
        ← Real.rpow_natCast ((∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j)) ^ ((1 : ℝ) / (DBKZ_K : ℝ))) DBKZ_K,
        ← Real.rpow_mul hprod_pos.le] at h1
    have hK_ne : (DBKZ_K : ℝ) ≠ 0 := by rw [hK16]; norm_num
    rw [one_div_mul_cancel hK_ne, Real.rpow_one] at h1
    exact h1
  have hstep := rowPrimalBlockStep_of_gsSq_prod (κ := DBKZ_K - 1) hR_det hheff_pos
    (by rwa [show DBKZ_K - 1 + 1 = DBKZ_K by rw [hK16]])
    (by simpa only [show DBKZ_K - 1 + 1 = DBKZ_K by rw [hK16]] using hpow)
  simpa only [show DBKZ_K - 1 + 1 = DBKZ_K by rw [hK16]] using hstep

theorem dual_blockStep_of_fp_enum_euclid {k i : Nat} {R R' : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {alpha : ℚ} {bestX : Nat → Int} {g : Int} {η : ℝ}
    (hi : i + DBKZ_K ≤ k) (inv : FPCholeskyInv R MU D k FP_P alpha)
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hblk : SameRowBlock (k - DBKZ_K - i) DBKZ_K R R') (hgnz : g ≠ 0)
    (hdot0 : ∀ r < DBKZ_K - 1,
      dualDot (dualVecOfU R (k - DBKZ_K - i) DBKZ_K (by omega) (fun t => (bestX (DBKZ_K - 1 - t) : ℝ)))
        (fun row c => if h : row < k ∧ c < k then R' ⟨row, h.1⟩ ⟨c, h.2⟩ else 0) (k - DBKZ_K - i + r) = 0)
    (hdotL : dualDot (dualVecOfU R (k - DBKZ_K - i) DBKZ_K (by omega) (fun t => (bestX (DBKZ_K - 1 - t) : ℝ)))
        (fun row c => if h : row < k ∧ c < k then R' ⟨row, h.1⟩ ⟨c, h.2⟩ else 0)
        (k - DBKZ_K - i + (DBKZ_K - 1)) = (g : ℝ))
    (hmin : ∀ z : Nat → Int, (∃ t < DBKZ_K, z t ≠ 0) →
      fpRho FP_P (fpDualMU MU (k - DBKZ_K - i)) (fpDualD D (k - DBKZ_K - i)) 0 DBKZ_K bestX ≤
        fpRho FP_P (fpDualMU MU (k - DBKZ_K - i)) (fpDualD D (k - DBKZ_K - i)) 0 DBKZ_K z)
    (hrel_bx : (1 - η) * (gsSq (rowToCol R) (k - DBKZ_K - i + (DBKZ_K - 1)) *
      ∑ c : Fin k, dualVecOfU R (k - DBKZ_K - i) DBKZ_K (by omega) (fun t => (bestX (DBKZ_K - 1 - t) : ℝ)) c ^ 2) ≤
      (fpRho FP_P (fpDualMU MU (k - DBKZ_K - i)) (fpDualD D (k - DBKZ_K - i)) 0 DBKZ_K bestX : ℝ) / (2 : ℝ) ^ FP_P)
    (hrel_z : ∀ z : Nat → Int, (∃ t < DBKZ_K, z t ≠ 0) →
      (fpRho FP_P (fpDualMU MU (k - DBKZ_K - i)) (fpDualD D (k - DBKZ_K - i)) 0 DBKZ_K z : ℝ) / (2 : ℝ) ^ FP_P ≤
        (1 + η) * (gsSq (rowToCol R) (k - DBKZ_K - i + (DBKZ_K - 1)) *
          ∑ c : Fin k, dualVecOfU R (k - DBKZ_K - i) DBKZ_K (by omega) (fun t => (z (DBKZ_K - 1 - t) : ℝ)) c ^ 2)) :
    BlockStep (h16CE * Real.sqrt ((1 + η) / (1 - η))) (DBKZ_K - 1)
      (k - DBKZ_K - i) (k - (i + 1)) (k - i) (k - (i + DBKZ_K)) (rowToCol R) (rowToCol R') := by
  have hK16 : DBKZ_K = 16 := rfl
  set a := k - DBKZ_K - i
  have haK : a + DBKZ_K ≤ k := by omega
  have hR_det : (rowToCol R).det ≠ 0 := by
    unfold rowToCol; rw [Matrix.det_transpose]; exact inv.hdet
  obtain ⟨U, hU, hEq⟩ := hblk.exists_blockUnimodular hR_det
  have hR'_det : (rowToCol R').det ≠ 0 := by
    rw [hEq]; exact SameLattice.det_ne_zero ⟨U, hU.unimodular, rfl⟩ hR_det
  have hR'_mat_det : (Matrix.of R').det ≠ 0 := by
    rw [← Matrix.det_transpose]; exact hR'_det
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  have h1p : 0 < 1 + η := by linarith
  have hrat_pos : 0 < (1 + η) / (1 - η) := div_pos h1p h1m
  have hheff_pos : 0 < h16CE * Real.sqrt ((1 + η) / (1 - η)) := mul_pos h16CE_pos (Real.sqrt_pos.mpr hrat_pos)
  set y := dualVecOfU R a DBKZ_K haK (fun t => (bestX (DBKZ_K - 1 - t) : ℝ))
  have hcs := one_le_dualNormSq_mul_gsSq_last (R' := R') (y := y) (g := g) haK (by decide) hR'_mat_det hgnz
    (fun j hj => by
      by_cases hja : j.val < a
      · rw [hblk.fixLeft j hja]
        exact (dualVecOfU_dot_row haK inv.hdet _).1 j hja
      · have hr : j.val - a < DBKZ_K - 1 := by omega
        have h := hdot0 (j.val - a) hr
        unfold dualDot at h
        rw [show a + (j.val - a) = j.val by omega] at h
        have hsum_eq : ∑ c : Fin k, y c * (R' j c : ℝ) =
            ∑ c : Fin k, y c * ((if hc : j.val < k ∧ c.val < k then R' ⟨j.val, hc.1⟩ ⟨c.val, hc.2⟩ else 0 : Int) : ℝ) := by
          refine Finset.sum_congr rfl fun c _ => by simp only [j.isLt, c.isLt, and_self, dite_true, Fin.eta]
        rw [hsum_eq]; exact h)
    (by
      have h := hdotL; unfold dualDot at h
      have hidx_eq : (⟨a + DBKZ_K - 1, by omega⟩ : Fin k) = ⟨a + (DBKZ_K - 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx_eq]
      have hsum_eq : ∑ c : Fin k, y c * (R' ⟨a + (DBKZ_K - 1), by omega⟩ c : ℝ) =
          ∑ c : Fin k, y c * ((if hc : a + (DBKZ_K - 1) < k ∧ c.val < k then
            R' ⟨a + (DBKZ_K - 1), hc.1⟩ ⟨c.val, hc.2⟩ else 0 : Int) : ℝ) := by
        refine Finset.sum_congr rfl fun c _ => by
          simp only [show a + (DBKZ_K - 1) < k by omega, c.isLt, and_self, dite_true, Fin.eta]
      rw [hsum_eq]; exact h)
  rw [show a + DBKZ_K - 1 = a + (DBKZ_K - 1) by omega] at hcs
  obtain ⟨z, hz_nz, _, hz_ce⟩ := exists_short_dual_cohnElkies16 haK inv.hdet
  generalize FP_P = P at *
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ P := pow_pos (by norm_num) P
  have hminR : (fpRho P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K bestX : ℝ) / (2 : ℝ) ^ P ≤
      (fpRho P (fpDualMU MU a) (fpDualD D a) 0 DBKZ_K z : ℝ) / (2 : ℝ) ^ P :=
    div_le_div_of_nonneg_right (by exact_mod_cast hmin z hz_nz) h2P_pos.le
  have hgs_last_pos : 0 < gsSq (rowToCol R) (a + (DBKZ_K - 1)) := gsSq_pos hR_det (a + (DBKZ_K - 1))
  have hy_le_z : ∑ c : Fin k, y c ^ 2 ≤
      ((1 + η) / (1 - η)) * ∑ c : Fin k, dualVecOfU R a DBKZ_K haK (fun t => (z (DBKZ_K - 1 - t) : ℝ)) c ^ 2 := by
    have h1 : (1 - η) * (gsSq (rowToCol R) (a + (DBKZ_K - 1)) * ∑ c : Fin k, y c ^ 2) ≤
        (1 + η) * (gsSq (rowToCol R) (a + (DBKZ_K - 1)) *
          ∑ c : Fin k, dualVecOfU R a DBKZ_K haK (fun t => (z (DBKZ_K - 1 - t) : ℝ)) c ^ 2) :=
      hrel_bx.trans (hminR.trans (hrel_z z hz_nz))
    have h2 : (1 - η) * ∑ c : Fin k, y c ^ 2 ≤
        (1 + η) * ∑ c : Fin k, dualVecOfU R a DBKZ_K haK (fun t => (z (DBKZ_K - 1 - t) : ℝ)) c ^ 2 :=
      le_of_mul_le_mul_left (by linarith) hgs_last_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ h1m]; linarith
  have hprod_eq : ∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j) =
      ∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R) (a + j) := by
    rw [← vol_div_eq_prod_gsSq hR'_det a DBKZ_K, ← vol_div_eq_prod_gsSq hR_det a DBKZ_K,
        hEq, hU.vol_eq_of_ge (rowToCol R) le_rfl, hU.vol_eq_of_le (rowToCol R) le_rfl]
  have hprod_pos : 0 < ∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j) :=
    Finset.prod_pos fun j _ => gsSq_pos hR'_det (a + j)
  have hgs'_last_pos : 0 < gsSq (rowToCol R') (a + (DBKZ_K - 1)) := gsSq_pos hR'_det (a + (DBKZ_K - 1))
  have hy_ce : ∑ c : Fin k, y c ^ 2 ≤
      (h16CE * Real.sqrt ((1 + η) / (1 - η))) ^ 2 *
        (∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j))⁻¹ ^ ((1 : ℝ) / (DBKZ_K : ℝ)) := by
    rw [hprod_eq, mul_pow, Real.sq_sqrt hrat_pos.le]
    have h1 := hy_le_z.trans (mul_le_mul_of_nonneg_left hz_ce hrat_pos.le)
    linarith
  have hone_le : 1 ≤
      ((h16CE * Real.sqrt ((1 + η) / (1 - η))) ^ 2 *
        (∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j))⁻¹ ^ ((1 : ℝ) / (DBKZ_K : ℝ))) *
      gsSq (rowToCol R') (a + (DBKZ_K - 1)) :=
    hcs.trans (mul_le_mul_of_nonneg_right hy_ce hgs'_last_pos.le)
  have hpow : 1 ≤
      (h16CE * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * DBKZ_K) *
        (∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j))⁻¹ *
        gsSq (rowToCol R') (a + (DBKZ_K - 1)) ^ DBKZ_K := by
    have h1 := pow_le_pow_left₀ zero_le_one hone_le DBKZ_K
    rw [one_pow, mul_pow, mul_pow, ← pow_mul,
        ← Real.rpow_natCast ((∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j))⁻¹ ^ ((1 : ℝ) / (DBKZ_K : ℝ))) DBKZ_K,
        ← Real.rpow_mul (inv_nonneg.mpr hprod_pos.le)] at h1
    have hK_ne : (DBKZ_K : ℝ) ≠ 0 := by rw [hK16]; norm_num
    rw [one_div_mul_cancel hK_ne, Real.rpow_one] at h1
    exact h1
  have hdual_prod : ∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j) ≤
      (h16CE * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * DBKZ_K) *
        gsSq (rowToCol R') (a + (DBKZ_K - 1)) ^ DBKZ_K := by
    have h1 := mul_le_mul_of_nonneg_left hpow hprod_pos.le
    have hsimp : (∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j)) *
        ((h16CE * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * DBKZ_K) *
          (∏ j ∈ Finset.range DBKZ_K, gsSq (rowToCol R') (a + j))⁻¹ *
          gsSq (rowToCol R') (a + (DBKZ_K - 1)) ^ DBKZ_K) =
        (h16CE * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * DBKZ_K) *
          gsSq (rowToCol R') (a + (DBKZ_K - 1)) ^ DBKZ_K := by
      field_simp [hprod_pos.ne']
    linarith
  have hstep := rowDualBlockStep_backward_of_gsSq_prod (κ := DBKZ_K - 1) (i := i)
    (by omega) hR_det hheff_pos
    (by simpa only [show DBKZ_K - 1 + 1 = DBKZ_K by rw [hK16]] using hblk)
    (by simpa only [show DBKZ_K - 1 + 1 = DBKZ_K by rw [hK16], show a + (DBKZ_K - 1) = k - (i + 1) by omega] using hdual_prod)
  simpa only [show DBKZ_K - 1 + 1 = DBKZ_K by rw [hK16]] using hstep

/-- Exact Hermite-SVP bound for small dimensions `2 ≤ k ≤ 16`. -/
theorem small_k_hermite_of_fp_enum_euclid {k gNum gDen : Nat} {basis : Matrix (Fin k) (Fin k) Int}
    {R R' : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {alpha : ℚ} {bestX : Nat → Int} {g : Int} {η : ℝ}
    (hk2 : 2 ≤ k) (hk16 : k ≤ DBKZ_K) (hdet : basis.det ≠ 0) (hgDen : 0 < gDen)
    (hlat0 : SameRowLat R (fun r c => basis c r))
    (inv : FPCholeskyInv R MU D k FP_P alpha)
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hblk : SameRowBlock 0 k R R') (hgnz : g ≠ 0)
    (hcomb : ∀ c : Fin k, g * R' ⟨0, by omega⟩ c =
      ∑ t ∈ Finset.range k, if ht : t < k then bestX t * R ⟨0 + t, by omega⟩ c else 0)
    (hmin : ∀ y : Nat → Int, (∃ t < k, y t ≠ 0) →
      fpRho FP_P MU D 0 k bestX ≤ fpRho FP_P MU D 0 k y)
    (hrel_bx : (1 - η) * (fpProjQForm R 0 k (by omega) bestX : ℝ) ≤
      (fpRho FP_P MU D 0 k bestX : ℝ) / (2 : ℝ) ^ FP_P)
    (hrel_y : ∀ y : Nat → Int, (∃ t < k, y t ≠ 0) →
      (fpProjQForm R 0 k (by omega) y : ℝ) ≤ (rowSqQ R 0 (by omega) : ℝ) →
      (fpRho FP_P MU D 0 k y : ℝ) / (2 : ℝ) ^ FP_P ≤
        (1 + η) * (fpProjQForm R 0 k (by omega) y : ℝ))
    (hblich_ok : ((1 + η) / (1 - η)) * (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      ((gNum : ℝ) / (gDen : ℝ)) ^ 2) :
    HermiteShortVector gNum gDen basis (R' ⟨0, by omega⟩) := by
  have hlat_all : SameRowLat R' (fun r c => basis c r) := sameRowLat_trans ⟨hblk.sameLat.2, hblk.sameLat.1⟩ hlat0
  have hdetR' : (Matrix.of R').det ≠ 0 := by
    have h := det_sq_eq_of_sameRowLat hblk.sameLat
    intro h0; rw [h0, zero_pow (by decide)] at h
    exact inv.hdet (sq_eq_zero_iff.mp h)
  have hgs0_eq : gsSq (rowToCol R') 0 = (squaredNorm (R' ⟨0, by omega⟩) : ℝ) := by
    rw [gsSq_rowToCol_eq_gsSqQ R' hdetR' (by omega)]
    have h1 : gsSqQ R' 0 (by omega) = (bD (gramMat R') 1 : ℚ) / (bD (gramMat R') 0 : ℚ) :=
      gsSqQ_eq_bD_div R' hdetR' (by omega)
    rw [h1, bD_zero, Int.cast_one, div_one]
    have hb1 : bD (gramMat R') 1 = squaredNorm (R' ⟨0, by omega⟩) := by
      unfold bD gramMat squaredNorm
      rw [dif_pos (by omega)]
      simp [sq]
    rw [hb1]; push_cast; rfl
  have hnz_v : R' ⟨0, by omega⟩ ≠ 0 := by
    intro h0
    have hpos : 0 < gsSq (rowToCol R') 0 := by
      rw [gsSq_rowToCol_eq_gsSqQ R' hdetR' (by omega)]
      exact_mod_cast (bStar_props R' hdetR' 0 (by omega)).2.1
    rw [hgs0_eq, h0] at hpos; simp [squaredNorm] at hpos
  have hin_lat : InLattice basis (R' ⟨0, by omega⟩) := by
    obtain ⟨c, hc⟩ := hlat_all.2 ⟨0, by omega⟩
    exact ⟨c, fun r => by rw [hc r]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _⟩
  refine ⟨hnz_v, hin_lat, ?_⟩
  have hdetR_real : (basis.map (Int.castRingHom ℝ)).det ≠ 0 := by
    change ((Int.castRingHom ℝ).mapMatrix basis).det ≠ 0
    rw [← RingHom.map_det]; simpa using (Int.cast_ne_zero (α := ℝ)).mpr hdet
  obtain ⟨cB, hcB_ne, hcB_blich⟩ :=
    HermiteSVP.Blichfeldt.blichfeldt_svp_sq (by omega : 1 ≤ k) (basis.map (Int.castRingHom ℝ)) hdetR_real
  choose U hU using hlat0.1
  let y : Nat → Int := fun t => if ht : t < k then ∑ j : Fin k, cB j * U j ⟨t, ht⟩ else 0
  have hy_vec : ∀ r : Fin k, ∑ t : Fin k, y t.val * R t r = ∑ j : Fin k, basis r j * cB j := by
    intro r
    have h1 : ∑ t : Fin k, y t.val * R t r = ∑ j : Fin k, cB j * ∑ t : Fin k, U j t * R t r := by
      simp only [y, Fin.isLt, dite_true, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => by rw [← hU j r]; ring
  have hy_nz : ∃ t < k, y t ≠ 0 := by
    by_contra h0; push_neg at h0
    have hv0 : (fun r => ∑ j : Fin k, basis r j * cB j) = 0 := by
      funext r; rw [← hy_vec r]; exact Finset.sum_eq_zero fun t _ => by rw [h0 t.val t.isLt, zero_mul]
    have hB_q : (basis.map (Int.castRingHom ℚ)).det ≠ 0 := by
      change ((Int.castRingHom ℚ).mapMatrix basis).det ≠ 0
      rw [← RingHom.map_det]; simpa using (Int.cast_ne_zero (α := ℚ)).mpr hdet
    have hmul_q : (basis.map (Int.castRingHom ℚ)).mulVec (fun j => (cB j : ℚ)) = 0 := by
      ext r; have := congrFun hv0 r; simp [Matrix.mulVec, dotProduct]; exact_mod_cast this
    have hc_q := congrArg ((basis.map (Int.castRingHom ℚ))⁻¹.mulVec) hmul_q
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB_q),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hc_q
    apply hcB_ne; funext j
    have hjq : (cB j : ℚ) = 0 := congrFun hc_q j
    exact_mod_cast hjq
  have hy_form : (fpProjQForm R 0 k (by omega) y : ℝ) =
      ∑ i : Fin k, ((basis.map (Int.castRingHom ℝ)).mulVec (fun j => (cB j : ℝ)) i) ^ 2 := by
    rw [fpProjQForm_full R inv.hdet y, qform_gramMat_eq_sqNorm]
    have : (fun r => ∑ t : Fin k, y t.val * R t r) = (fun r => ∑ j : Fin k, basis r j * cB j) := funext hy_vec
    rw [this]; unfold squaredNorm; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mulVec, dotProduct]
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  generalize FP_P = P at *
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ P := pow_pos (by norm_num) P
  have hgs_le_bx := gsSq_le_fpProjQForm_of_primal_euclid (by omega) (by omega) inv.hdet hblk hgnz hcomb
  have hsq_le : (squaredNorm (R' ⟨0, by omega⟩) : ℝ) ≤
      ((1 + η) / (1 - η)) * (fpProjQForm R 0 k (by omega) y : ℝ) := by
    rw [← hgs0_eq]
    by_cases hle : (fpProjQForm R 0 k (by omega) y : ℝ) ≤ (rowSqQ R 0 (by omega) : ℝ)
    · have hminR : (fpRho P MU D 0 k bestX : ℝ) / (2 : ℝ) ^ P ≤
          (fpRho P MU D 0 k y : ℝ) / (2 : ℝ) ^ P :=
        div_le_div_of_nonneg_right (by exact_mod_cast hmin y hy_nz) h2P_pos.le
      have h1 : (1 - η) * gsSq (rowToCol R') 0 ≤ (1 + η) * (fpProjQForm R 0 k (by omega) y : ℝ) :=
        (mul_le_mul_of_nonneg_left hgs_le_bx h1m.le).trans (hrel_bx.trans (hminR.trans (hrel_y y hy_nz hle)))
      rw [div_mul_eq_mul_div, le_div_iff₀ h1m]; linarith
    · let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
      have he0_form : fpProjQForm R 0 k (by omega) e0 = rowSqQ R 0 (by omega) := by
        rw [fpProjQForm_full R inv.hdet e0, qform_gramMat_eq_sqNorm, rowSqQ_eq_sum]
        unfold squaredNorm; push_cast
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [e0]
        · intro j _ hne; simp [e0, Fin.val_ne_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have he0_nz : ∃ t < k, e0 t ≠ 0 := ⟨0, by omega, by simp [e0]⟩
      have hminR : (fpRho P MU D 0 k bestX : ℝ) / (2 : ℝ) ^ P ≤
          (fpRho P MU D 0 k e0 : ℝ) / (2 : ℝ) ^ P :=
        div_le_div_of_nonneg_right (by exact_mod_cast hmin e0 he0_nz) h2P_pos.le
      have h1 : (1 - η) * gsSq (rowToCol R') 0 ≤ (1 + η) * (rowSqQ R 0 (by omega) : ℝ) := by
        have hrel := hrel_y e0 he0_nz (by rw [he0_form])
        rw [he0_form] at hrel
        exact (mul_le_mul_of_nonneg_left hgs_le_bx h1m.le).trans (hrel_bx.trans (hminR.trans hrel))
      have h2 : (1 + η) * (rowSqQ R 0 (by omega) : ℝ) ≤ (1 + η) * (fpProjQForm R 0 k (by omega) y : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [div_mul_eq_mul_div, le_div_iff₀ h1m]; linarith
  have hdet_eq : |(basis.map (Int.castRingHom ℝ)).det| = (|basis.det| : ℝ) := by
    change |((Int.castRingHom ℝ).mapMatrix basis).det| = _
    rw [← RingHom.map_det]; simp
  have hdet_nn : (0 : ℝ) ≤ (|basis.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by positivity
  have hsq_real : (squaredNorm (R' ⟨0, by omega⟩) : ℝ) ≤
      ((gNum : ℝ) / (gDen : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by
    have hrhs_sq : ((gNum : ℝ) / (gDen : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 =
        ((gNum : ℝ) / (gDen : ℝ)) ^ 2 * (|basis.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) 2,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (|basis.det| : ℝ))]
      congr 2; rw [Nat.cast_ofNat]; ring
    rw [hrhs_sq]
    rw [hdet_eq] at hcB_blich
    have h1 := hsq_le.trans (mul_le_mul_of_nonneg_left (hy_form.le.trans hcB_blich) (div_nonneg (by linarith) h1m.le))
    have h2 : ((1 + η) / (1 - η)) * ((2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) *
          (|basis.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ))) =
        (((1 + η) / (1 - η)) * (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ))) *
          (|basis.det| : ℝ) ^ ((2 : ℝ) / (k : ℝ)) := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hblich_ok hdet_nn)
  unfold HermiteLengthBound
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_real⟩

end HermiteSVP.Gen
end Submission_FPDBKZMathBridge
