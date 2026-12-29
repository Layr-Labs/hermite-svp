import Submission.Tower.FullStep0RawArith

/-!
# Wide Step 0 Primal & Dual SVP Raw, `LLL`, and `SizeRedRng` Wrappers (`FullStep0Raw`)

Unified wide-gap Step 0 RV64IM-to-math wrappers (`G k ≤ 2^80`, `G_sqrt = 2^40`, `M_sq = 2^207`,
`S1 = 2^107`, `gsSqQ ≥ 2^{-105}`, `η = 1/1001`, **0 RV64IM instr changes**):
1. `step0_primalSvpRaw_tight` & `step0_dualSvpRaw_tight` (also exporting `hmin_prim` / `hmin_dual`).
2. `fpLLLRange_s8_step0` & `step0_fpSizeRedRng_s8`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.AnthropicLattice.FPDBKZ HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0

-- =====================================================================
-- Section 3: Wide `primalSvpRaw` & `dualSvpRaw` Block Steps (`η = 1/1001`)
-- =====================================================================

/-- Certified `fpPrimalSvpRaw` block step (`G k ≤ 2^80`, `gsSqQ ≤ 2^207`, `gsSqQ ≥ 2^{-105}`),
also exporting `hmin_prim`. -/
theorem step0_primalSvpRaw_tight {regions : MemoryRegions} {image : Image}
    {myBase sb k a q ret M_exp : Nat} {S : S8SubBases} {s0 : State}
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {aBound : Nat → Nat} {G : Nat → ℚ} {H : ℝ}
    (hslice : SliceAt image myBase (fpPrimalSvpRawCode myBase S))
    (hS : S.SlicesOk image) (hmy : myBase + 41 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (haq : a + q ≤ k) (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    (hM_exp : M_exp ≤ 156)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 80)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213)
    (hgs_lb : ∀ r (hr : r < q), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ B (a + r) (by omega))
    (hgs_rat0 : ∀ r (hr : r < q), gsSqQ B a (by omega) ≤ (2 : ℚ) ^ 13 * gsSqQ B (a + r) (by omega))
    (hgs_rat_all : ∀ l r (hl : l ≤ r) (hr : r < q), gsSqQ B (a + l) (by omega) ≤ (2 : ℚ) ^ 50 * gsSqQ B (a + r) (by omega))
    (hrmax : ∀ t (ht : t < q), ∀ c : Fin k, (B ⟨a + t, by omega⟩ c).natAbs ≤ 2 ^ M_exp)
    (haBound_lt : ∀ r < q, aBound r < 10100)
    (hRtop_le : ∀ r < q, Real.sqrt (fpRTop 384 D a q / (D (a + r) : ℝ)) ≤ (aBound r : ℝ) / 1000)
    (hH_pos : 0 < H)
    (hex : ∃ y : Nat → Int, (∃ t < q, y t ≠ 0) ∧
      (fpProjQForm B a q haq y : ℝ) ≤ gsSq (rowToCol B) a ∧
      (fpProjQForm B a q haq y : ℝ) ≤ H ^ 2 * (∏ j ∈ Finset.range q, gsSq (rowToCol B) (a + j)) ^ ((1 : ℝ) / (q : ℝ)))
    (hD_mem : ∀ j < q, getS s0 (dEntryAddr sb (a + j)) 14 = D (a + j))
    (hMU_mem : ∀ i < q, ∀ j < i, getS s0 (muTriAddr sb (a + i) (a + j)) 7 = MU (a + i) (a + j))
    (hB_mem : ∀ row (hr : row < k) c (hc : c < k), getS s0 (bEntryAddr sb k row c) 4 = B ⟨row, hr⟩ ⟨c, hc⟩)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 q) :
    ∃ (sf : State) (B' : Fin k → Fin k → Int),
      GuardedRunsLe regions image s0 sf (cyEnBlock aBound q + cyEuclidPrimal k q 22 + 50)
        (cyEnBlock aBound q + cyEuclidPrimal k q 22 + 50) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (SvpRawMod sb k a q) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      SameRowBlock a q B B' ∧
      HermiteSVP.Gen.SameRowLat B B' ∧
      |(Matrix.of B').det| = |(Matrix.of B).det| ∧
      (∀ t (ht : t < q), ∀ c : Fin k, (B' ⟨a + t, by omega⟩ c).natAbs ≤ 2 ^ ((if q ≤ 16 then 14 else 22) + M_exp)) ∧
      (∀ row (hr : row < k) c (hc : c < k), getS sf (bEntryAddr sb k row c) 4 = B' ⟨row, hr⟩ ⟨c, hc⟩) ∧
      BlockStep (H * Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ))))
        (q - 1) a (a + 1) a (a + q) (rowToCol B) (rowToCol B') ∧
      (∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
        gsSq (rowToCol B') a ≤ (1002 / 1000 : ℝ) * (fpProjQForm B a q haq y : ℝ)) := by
  let Bmat : Nat → Nat → Int := fun r c => if h : r < k ∧ c < k then B ⟨r, h.1⟩ ⟨c, h.2⟩ else 0
  have htoFin : toFinRow k Bmat = B := funext fun r => funext fun c => by dsimp only [toFinRow, Bmat]; simp only [r.isLt, c.isLt, and_self, ↓reduceDIte]
  have hDb := step0_D_bounds_wide haq hk65 hchol hG_le hgs_le hgs_lb
  have hmu502 := step0_mu_le_502_1000_tight haq hchol
  have hrem0_div := (fsr_rem0_div (by omega : 1 ≤ q) (fun r hr => (hDb r hr).1) haBound_lt hRtop_le).2
  have hrm_Bmat : ∀ t < q, rowMax k Bmat (a + t) ≤ 2 ^ M_exp := fun t ht =>
    Finset.sup_le fun c hc => by dsimp only [Bmat]; simp only [show a + t < k by omega, Finset.mem_range.mp hc, and_self, ↓reduceDIte]; exact hrmax t ht ⟨c, Finset.mem_range.mp hc⟩
  set ex := if q ≤ 16 then 14 else 22
  have hex_le : ex ≤ 22 := by dsimp only [ex]; split_ifs <;> omega
  have hxb_all : ∀ x : Nat → Int, (∃ t < q, x t ≠ 0) → fpRho 384 MU D a q x ≤ D a →
      (∀ t < q, |x t| < (2 : Int) ^ ex) ∧ (∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ (2 : ℚ) ^ ex) ∧ primalPhi k a q x Bmat ≤ 2 ^ (ex + M_exp) :=
    fun x _ hrho => step0_primal_x_bound_tight (by omega) hq28 (fun r hr => (hDb r hr).1) hmu502 hrem0_div hrho hrm_Bmat
  have harith : FPEnumArithOk MU D a q aBound :=
    step0_fpEnumArithOk_wide (by omega) hq28 (fun r hr => (hDb r hr).1)
      (fun r hr => (Int.cast_lt (R := ℚ).mp (by rw [Int.cast_pow, Int.cast_ofNat]; exact (hDb r hr).2.1)).trans (pow_lt_pow_right₀ (by decide) (by decide)))
      (fun i hi j hj => (hmu502 i hi j hj).trans (mul_le_mul_of_nonneg_right (by have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1503 / 1000) (n := i - j - 1); linarith only [this]) (by positivity)))
      haBound_lt hRtop_le
  obtain ⟨sf, bestX, g, B', r, hpcf, hmf, hcsf, hnz, hrho_le, hmin, hblk, hlat, hdet', hg1, hcomb, hrm', hBm'⟩ :=
    fpPrimalSvpRaw_spec (Bu := ex) (Phi0 := 2 ^ (ex + M_exp)) hslice hS hmy mem hk1 hk65 haq hq2 hq28 harith
      (Nat.pow_lt_pow_right (by decide) (by omega : ex < 62))
      (by exact_mod_cast Nat.pow_lt_pow_right (by decide) (by omega : ex + M_exp < 255))
      (fun x hnzx hrx => ⟨fun t ht => by
          have h1 := (hxb_all x hnzx hrx).1 t ht
          exact_mod_cast (by rw [Int.natCast_natAbs]; exact h1 : ((x t).natAbs : Int) < (2 : Int) ^ ex),
        (hxb_all x hnzx hrx).2.2⟩)
      (fun t ht => (hrm_Bmat t ht).trans (Nat.pow_le_pow_right (by decide) (by omega : M_exp ≤ ex + M_exp)))
      hD_mem hMU_mem (fun row hrow c hc => by dsimp only [Bmat]; simp only [hrow, hc, and_self, ↓reduceDIte]; exact hB_mem row hrow c hc)
      hret hpc hra hx10 hx11 hx12 hx13
  rw [htoFin] at hblk hlat hdet'
  have hcy_mono : cyEnBlock aBound q + cyEuclidPrimal k q ex + 50 ≤ cyEnBlock aBound q + cyEuclidPrimal k q 22 + 50 := by
    unfold cyEuclidPrimal; gcongr
  have hrel_bx : (1 - (1 / 1001 : ℝ)) * (fpProjQForm B a q haq bestX : ℝ) ≤ (fpRho 384 MU D a q bestX : ℝ) / (2 : ℝ) ^ 384 := by
    have ⟨_, hxsum_ex, _⟩ := hxb_all bestX hnz hrho_le
    have hxsum : ∑ t ∈ Finset.range q, |(bestX t : ℚ)| ≤ (2 : ℚ) ^ 22 := hxsum_ex.trans (pow_le_pow_right₀ (by norm_num) hex_le)
    have hD_ge1 : ∀ r < q, (1 : ℝ) ≤ (D (a + r) : ℝ) := fun r hr => by exact_mod_cast (by have := (hDb r hr).1; omega : (1 : Int) ≤ D (a + r))
    have hu_le : ∀ r < q, |(bestX r : ℚ) + (fpSj MU a r q bestX : ℚ) / (2 : ℚ) ^ 384| ≤ 11 := fun r hr => by
      have h0 : 0 < D a := by simpa only [Nat.add_zero] using (hDb 0 (by omega)).1
      have hterm : fpTerm 384 (D (a + r)) (fpSj MU a r q bestX) (bestX r) ≤ fpRem0 (D a) :=
        (Finset.single_le_sum (f := fun j => fpTerm 384 (D (a + j)) (fpSj MU a j q bestX) (bestX j))
          (fun j hj => fpTerm_nonneg ((hDb j (Finset.mem_Ico.mp hj).2).1)) (Finset.mem_Ico.mpr ⟨Nat.zero_le r, hr⟩)).trans (hrho_le.trans (fpRem0_gt h0).le)
      have hR := fsr_u_abs_le_11 (hD_ge1 r hr) (hrem0_div r hr) hterm
      exact Rat.cast_le (K := ℝ).mp (by
        rw [Rat.cast_abs, Rat.cast_add, Rat.cast_intCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_ofNat, add_comm]
        exact hR)
    have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
    set eps8 : ℚ := G k * (37 / 10 : ℚ) ^ k / (2 : ℚ) ^ 384
    have heps_le : eps8 ≤ (1 : ℚ) / (2 : ℚ) ^ 170 := step0_eps8_wide_le hk65 hG_le
    have heps_nn : 0 ≤ eps8 := div_nonneg (mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by positivity)) hP_pos.le
    let S := (Finset.range q).filter (fun t => bestX t ≠ 0)
    obtain ⟨t0, ht0q, ht0nz⟩ := hnz
    have hSne : S.Nonempty := ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht0q, ht0nz⟩⟩
    set rmax := S.max' hSne
    have hrm_q : rmax < q := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hSne)).1
    have hrm_nz : bestX rmax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have hgt_z : ∀ t, rmax < t → t < q → bestX t = 0 := fun t h1 h2 => by
      by_contra hne; exact absurd (Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, hne⟩)) (by omega)
    have hQ_ge : gsSqQ B (a + rmax) (by omega) ≤ fpProjQForm B a q haq bestX := by
      have hsr : ∑ t ∈ Finset.Ico (rmax + 1) q, (if ht : t < q then (bestX t : ℚ) * gsMuQ B (a + t) (a + rmax) (by omega) (by omega) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by have ⟨_, h2⟩ := Finset.mem_Ico.mp ht; rw [dite_eq_left h2, hgt_z t (by omega) h2, Int.cast_zero, zero_mul]
      have hsq1 : (1 : ℚ) ≤ (bestX rmax : ℚ) ^ 2 := by exact_mod_cast (by have := Int.one_le_abs hrm_nz; nlinarith only [this, sq_abs (bestX rmax)] : (1 : Int) ≤ bestX rmax ^ 2)
      have hrm_val : gsSqQ B (a + rmax) (by omega) * ((bestX rmax : ℚ) + ∑ t ∈ Finset.Ico (rmax + 1) q,
          if ht : t < q then (bestX t : ℚ) * gsMuQ B (a + t) (a + rmax) (by omega) (by omega) else 0) ^ 2 ≤ fpProjQForm B a q haq bestX := by
        unfold fpProjQForm
        have h := Finset.single_le_sum (f := fun r => if hr : r < q then gsSqQ B (a + r) (by omega) * ((bestX r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
              if ht : t < q then (bestX t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 else 0)
          (fun r _ => by split_ifs with hr; exact mul_nonneg (bStar_props B hchol.hdet (a + r) (by omega)).2.1.le (sq_nonneg _); exact le_rfl) (Finset.mem_range.mpr hrm_q)
        rwa [dite_eq_left hrm_q] at h
      rw [hsr, add_zero] at hrm_val; exact (le_mul_of_one_le_right (bStar_props B hchol.hdet (a + rmax) (by omega)).2.1.le hsq1).trans hrm_val
    have hterm_lb : ∀ r (hr : r < q),
        gsSqQ B (a + r) (by omega) * ((bestX r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (bestX t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 -
        (fpTerm 384 (D (a + r)) (fpSj MU a r q bestX) (bestX r) : ℚ) / (2 : ℚ) ^ 384 ≤ (1 : ℚ) / (2 : ℚ) ^ 80 * gsSqQ B (a + rmax) (by omega) := fun r hr => by
      have hgp := (bStar_props B hchol.hdet (a + r) (by omega)).2.1
      by_cases hgt : rmax < r
      · have hsj : fpSj MU a r q bestX = 0 := Finset.sum_eq_zero fun t ht => by have ⟨_, h2⟩ := Finset.mem_Ico.mp ht; rw [hgt_z t (by omega) h2, zero_mul]
        have hmu0 : ∑ t ∈ Finset.Ico (r + 1) q, (if ht : t < q then (bestX t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by have ⟨_, h2⟩ := Finset.mem_Ico.mp ht; rw [dite_eq_left h2, hgt_z t (by omega) h2, Int.cast_zero, zero_mul]
        have ht0 : fpTerm 384 (D (a + r)) (fpSj MU a r q bestX) (bestX r) = 0 := by unfold fpTerm; rw [hsj, hgt_z r hgt hr]; norm_num
        rw [ht0, hgt_z r hgt hr, hmu0]; simp only [Int.cast_zero, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, sub_self]
        exact mul_nonneg (by norm_num) (bStar_props B hchol.hdet (a + rmax) (by omega)).2.1.le
      · set u_fp : ℚ := (bestX r : ℚ) + (fpSj MU a r q bestX : ℚ) / (2 : ℚ) ^ 384
        set u_ex : ℚ := (bestX r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q, if ht : t < q then (bestX t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0
        have hdu : |u_fp - u_ex| ≤ (1 : ℚ) / (2 : ℚ) ^ 146 :=
          (fsr_u_diff_le haq hk65 hchol hG_le hr).trans ((mul_le_mul_of_nonneg_right hxsum (by positivity)).trans (by norm_num))
        have huex2 : u_ex ^ 2 - u_fp ^ 2 ≤ (1 : ℚ) / (2 : ℚ) ^ 140 := by
          have hs : |u_fp + u_ex| ≤ 23 := by
            have hufp11 : |u_fp| ≤ 11 := hu_le r hr
            have := abs_sub (2 * u_fp) (u_fp - u_ex); rw [show 2 * u_fp - (u_fp - u_ex) = u_fp + u_ex by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 2)] at this
            linarith only [this, hufp11, hdu, (by norm_num : (1 : ℚ) / (2 : ℚ) ^ 146 ≤ 1)]
          exact (le_abs_self _).trans ((by rw [show u_ex ^ 2 - u_fp ^ 2 = -(u_fp - u_ex) * (u_fp + u_ex) by ring, abs_mul, abs_neg] : _ = _).le.trans ((mul_le_mul hdu hs (abs_nonneg _) (by positivity)).trans (by norm_num)))
        have hD_lo : (1 - eps8) * gsSqQ B (a + r) (by omega) ≤ (D (a + r) : ℚ) / (2 : ℚ) ^ 384 := by
          have h1 := hchol.hD_err (a + r) (by omega); rw [gsSqS_zero] at h1
          have hmul := mul_le_mul (hchol.hG_le (a + r) (by omega)) (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : a + r ≤ k)) (by positivity) (by linarith only [hchol.hG_ge1 k])
          have h2 : -(eps8 * gsSqQ B (a + r) (by omega)) ≤ (D (a + r) : ℚ) / (2 : ℚ) ^ 384 - gsSqQ B (a + r) (by omega) :=
            (abs_le.mp (h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmul hP_pos.le) hgp.le))).1
          linarith only [h2]
        have htb_lo : u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ 384) - ((D (a + r) : ℚ) / (2 : ℚ) ^ 384 + 1) / (2 : ℚ) ^ 384 ≤
            (fpTerm 384 (D (a + r)) (fpSj MU a r q bestX) (bestX r) : ℚ) / (2 : ℚ) ^ 384 :=
          (fpTerm_div_bounds (P := 384) (sj := fpSj MU a r q bestX) (xr := bestX r) (hDb r hr).1).1.le
        have hround : ((D (a + r) : ℚ) / (2 : ℚ) ^ 384 + 1) / (2 : ℚ) ^ 384 ≤ (1 : ℚ) / (2 : ℚ) ^ 200 * gsSqQ B (a + r) (by omega) := by
          have h1_gs : (1 : ℚ) ≤ (2 : ℚ) ^ 115 * gsSqQ B (a + r) (by omega) := by have := (div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ 115)).mp (hgs_lb r hr); linarith only [this]
          have hnum : (D (a + r) : ℚ) / (2 : ℚ) ^ 384 + 1 ≤ (2 : ℚ) ^ 116 * gsSqQ B (a + r) (by omega) := by
            have h115 : (10001 / 10000 : ℚ) + (2 : ℚ) ^ 115 ≤ (2 : ℚ) ^ 116 := by norm_num
            nlinarith only [(hDb r hr).2.2.2.2, h1_gs, h115, hgp]
          calc _ ≤ ((2 : ℚ) ^ 116 * gsSqQ B (a + r) (by omega)) / (2 : ℚ) ^ 384 := div_le_div_of_nonneg_right hnum hP_pos.le
            _ = ((2 : ℚ) ^ 116 / (2 : ℚ) ^ 384) * gsSqQ B (a + r) (by omega) := by ring
            _ ≤ (1 / (2 : ℚ) ^ 200) * gsSqQ B (a + r) (by omega) := by
                refine mul_le_mul_of_nonneg_right ?_ hgp.le
                rw [show (2 : ℚ) ^ 384 = (2 : ℚ) ^ 116 * (2 : ℚ) ^ 268 by rw [← pow_add], div_le_div_iff₀ (by positivity) (by positivity), one_mul]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by decide : 200 ≤ 268)) (by positivity)
        have hufp2 : u_fp ^ 2 ≤ 121 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hu_le r hr) 2).trans_eq (by norm_num)
        have hdiff : gsSqQ B (a + r) (by omega) * u_ex ^ 2 - (fpTerm 384 (D (a + r)) (fpSj MU a r q bestX) (bestX r) : ℚ) / (2 : ℚ) ^ 384 ≤
            (1 : ℚ) / (2 : ℚ) ^ 130 * gsSqQ B (a + r) (by omega) := by
          have h1 : u_fp ^ 2 * ((1 - eps8) * gsSqQ B (a + r) (by omega)) ≤ u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ 384) := mul_le_mul_of_nonneg_left hD_lo (sq_nonneg _)
          have hcoef : (1 : ℚ) / (2 : ℚ) ^ 140 + 121 * eps8 + 1 / (2 : ℚ) ^ 200 ≤ 1 / (2 : ℚ) ^ 130 := by
            linarith only [heps_le, (by norm_num : (1 : ℚ) / (2 : ℚ) ^ 140 + 121 * (1 / (2 : ℚ) ^ 170) + 1 / (2 : ℚ) ^ 200 ≤ 1 / (2 : ℚ) ^ 130)]
          nlinarith only [h1, htb_lo, hround, huex2, hufp2, heps_nn, hgp, mul_le_mul_of_nonneg_right hcoef hgp.le]
        calc _ ≤ (1 : ℚ) / (2 : ℚ) ^ 130 * gsSqQ B (a + r) (by omega) := hdiff
          _ ≤ (1 : ℚ) / (2 : ℚ) ^ 130 * ((2 : ℚ) ^ 50 * gsSqQ B (a + rmax) (by omega)) := mul_le_mul_of_nonneg_left (hgs_rat_all r rmax (Nat.le_of_not_lt hgt) hrm_q) (by positivity)
          _ = (1 : ℚ) / (2 : ℚ) ^ 80 * gsSqQ B (a + rmax) (by omega) := by rw [show (2 : ℚ) ^ 130 = (2 : ℚ) ^ 50 * (2 : ℚ) ^ 80 by rw [← pow_add]]; field_simp
    have hsum_err : fpProjQForm B a q haq bestX - (fpRho 384 MU D a q bestX : ℚ) / (2 : ℚ) ^ 384 ≤ (1 : ℚ) / (2 : ℚ) ^ 75 * gsSqQ B (a + rmax) (by omega) := by
      have heq_f : fpProjQForm B a q haq bestX - (fpRho 384 MU D a q bestX : ℚ) / (2 : ℚ) ^ 384 =
          ∑ r ∈ Finset.range q, (if hr : r < q then gsSqQ B (a + r) (by omega) * ((bestX r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then (bestX t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 -
            (fpTerm 384 (D (a + r)) (fpSj MU a r q bestX) (bestX r) : ℚ) / (2 : ℚ) ^ 384 else 0) := by
        unfold fpProjQForm fpRho fpTailRho; rw [Int.cast_sum, Finset.sum_div, Nat.Ico_zero_eq_range, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r hr => by rw [dite_eq_left (Finset.mem_range.mp hr), dite_eq_left (Finset.mem_range.mp hr)]
      rw [heq_f]
      have h1 : ∑ r ∈ Finset.range q, (if hr : r < q then gsSqQ B (a + r) (by omega) * ((bestX r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then (bestX t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 -
            (fpTerm 384 (D (a + r)) (fpSj MU a r q bestX) (bestX r) : ℚ) / (2 : ℚ) ^ 384 else 0) ≤
          (q : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ 80 * gsSqQ B (a + rmax) (by omega)) := by
        calc _ ≤ ∑ _r ∈ Finset.range q, ((1 : ℚ) / (2 : ℚ) ^ 80 * gsSqQ B (a + rmax) (by omega)) :=
              Finset.sum_le_sum fun r hr => by rw [dite_eq_left (Finset.mem_range.mp hr)]; exact hterm_lb r (Finset.mem_range.mp hr)
          _ = (q : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ 80 * gsSqQ B (a + rmax) (by omega)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc _ ≤ (32 : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ 80 * gsSqQ B (a + rmax) (by omega)) :=
            h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : q ≤ 32)) (mul_nonneg (by positivity) (bStar_props B hchol.hdet (a + rmax) (by omega)).2.1.le))
        _ = (1 : ℚ) / (2 : ℚ) ^ 75 * gsSqQ B (a + rmax) (by omega) := by rw [show (32 : ℚ) = (2 : ℚ) ^ 5 by norm_num, show (2 : ℚ) ^ 80 = (2 : ℚ) ^ 5 * (2 : ℚ) ^ 75 by rw [← pow_add]]; field_simp
    have hQ_lb : (1000 / 1001 : ℚ) * fpProjQForm B a q haq bestX ≤ (fpRho 384 MU D a q bestX : ℚ) / (2 : ℚ) ^ 384 := by
      have h1 : (1 : ℚ) / (2 : ℚ) ^ 75 * gsSqQ B (a + rmax) (by omega) ≤ (1 / 1001 : ℚ) * fpProjQForm B a q haq bestX :=
        (mul_le_mul_of_nonneg_left hQ_ge (by positivity)).trans (mul_le_mul_of_nonneg_right (by norm_num) ((bStar_props B hchol.hdet (a + rmax) (by omega)).2.1.le.trans hQ_ge))
      linarith only [hsum_err, h1]
    have hR := (Rat.cast_le (K := ℝ)).mpr hQ_lb; push_cast at hR; linarith only [hR]
  have hrel_y : ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) → (fpProjQForm B a q haq y : ℝ) ≤ gsSq (rowToCol B) a →
      (fpRho 384 MU D a q y : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + (1 / 1001 : ℝ)) * (fpProjQForm B a q haq y : ℝ) := fun y hnzy hyle =>
    (step0_primal_rho_rel_of_Q_le (by omega) hq28 haq hk65 hchol hG_le hgs_rat0 hgs_rat_all (fun r hr => (hDb r hr).1) hnzy hyle).trans_eq (by ring)
  have hcomb' : ∀ c : Fin k, g * toFinRow k B' ⟨a, by omega⟩ c = ∑ t ∈ Finset.range q, if ht : t < q then bestX t * B ⟨a + t, by omega⟩ c else 0 := fun c => by
    have h := hcomb c.val c.isLt
    have hsum : ∑ t ∈ Finset.range q, bestX t * Bmat (a + t) c.val = ∑ t ∈ Finset.range q, if ht : t < q then bestX t * B ⟨a + t, by omega⟩ c else 0 :=
      Finset.sum_congr rfl fun t ht => by
        have ht' := Finset.mem_range.mp ht
        rw [dite_eq_left ht']; dsimp only [Bmat]; simp only [show a + t < k by omega, c.isLt, and_self, ↓reduceDIte]
    exact h.trans hsum
  have hstep := primal_blockStep_gen (H := H) (η := 1 / 1001) hq2 haq hchol.hdet hH_pos (by norm_num) (by norm_num) hex hblk (by omega : g ≠ 0) hcomb' hmin hrel_bx hrel_y
  have hgs_le_bx := gsSq_le_fpProjQForm_of_primal_euclid_gen (by omega) haq hchol.hdet hblk (by omega : g ≠ 0) hcomb'
  have hmin_prim : ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) → gsSq (rowToCol (toFinRow k B')) a ≤ (1002 / 1000 : ℝ) * (fpProjQForm B a q haq y : ℝ) := by
    have hfor_le : ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) → (fpProjQForm B a q haq y : ℝ) ≤ gsSq (rowToCol B) a →
        gsSq (rowToCol (toFinRow k B')) a ≤ (1002 / 1000 : ℝ) * (fpProjQForm B a q haq y : ℝ) := fun y hnzy hyle => by
      have hminR : (fpRho 384 MU D a q bestX : ℝ) / (2 : ℝ) ^ 384 ≤ (fpRho 384 MU D a q y : ℝ) / (2 : ℝ) ^ 384 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hmin y hnzy) (by positivity)
      have h0 : (1 - (1 / 1001 : ℝ)) * gsSq (rowToCol (toFinRow k B')) a ≤ (1 + (1 / 1001 : ℝ)) * (fpProjQForm B a q haq y : ℝ) :=
        (mul_le_mul_of_nonneg_left hgs_le_bx (by norm_num)).trans (hrel_bx.trans (hminR.trans (hrel_y y hnzy hyle)))
      linarith only [h0]
    have hle_a : gsSq (rowToCol (toFinRow k B')) a ≤ (1002 / 1000 : ℝ) * gsSq (rowToCol B) a := by
      let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
      have he0Q : (fpProjQForm B a q haq e0 : ℝ) = gsSq (rowToCol B) a := by
        rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]
        have hq0 : fpProjQForm B a q haq e0 = gsSqQ B a (by omega) := by
          unfold fpProjQForm; rw [Finset.sum_eq_single 0]
          · simp only [show 0 < q by omega, ↓reduceDIte, Nat.add_zero, e0, ↓reduceIte, Int.cast_one]
            rw [Finset.sum_eq_zero (fun t ht => by
              have ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
              simp only [h2, ↓reduceDIte, show t ≠ 0 by omega, ↓reduceIte, Int.cast_zero, zero_mul])]
            ring
          · intro r hr hne; have hr' := Finset.mem_range.mp hr; rw [dite_eq_left hr']; dsimp only [e0]; rw [ite_eq_right hne, Int.cast_zero, zero_add]
            rw [Finset.sum_eq_zero (fun t ht => by
              have ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
              simp only [h2, ↓reduceDIte, show t ≠ 0 by omega, ↓reduceIte, Int.cast_zero, zero_mul])]
            ring
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        exact congrArg Rat.cast hq0
      simpa only [he0Q] using hfor_le e0 ⟨0, by omega, by decide⟩ he0Q.le
    intro y hnzy
    by_cases hyle : (fpProjQForm B a q haq y : ℝ) ≤ gsSq (rowToCol B) a
    · exact hfor_le y hnzy hyle
    · linarith only [hle_a, hyle]
  refine ⟨sf, toFinRow k B', r.mono hcy_mono hcy_mono, hpcf, hmf, hcsf, hblk, hlat, hdet', fun t ht c => ?_, fun row hrow c hc => hBm' row hrow c hc, hstep, hmin_prim⟩
  exact (Finset.le_sup (f := fun j => (B' (a + t) j).natAbs) (Finset.mem_range.mpr c.isLt)).trans (hrm' t ht)

/-- Certified `fpDualSvpRaw` block step (`G k ≤ 2^80`, `gsSqQ ≤ 2^207`, `gsSqQ ≥ 2^{-105}`),
also exporting `hmin_dual`. -/
theorem step0_dualSvpRaw_tight {regions : MemoryRegions} {image : Image}
    {myBase sb k a q ret M_exp : Nat} {S : S8SubBases} {s0 : State}
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {aBound : Nat → Nat} {G : Nat → ℚ} {H : ℝ}
    (hslice : SliceAt image myBase (fpDualSvpRawCode myBase S))
    (hS : S.SlicesOk image) (hmy : myBase + 50 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (haq : a + q ≤ k) (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    (hM_exp : M_exp ≤ 156)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 80)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213)
    (hgs_lb : ∀ r (hr : r < q), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ B (a + r) (by omega))
    (hgs_rat_last : ∀ l (hl : l < q), gsSqQ B (a + l) (by omega) ≤ (if q ≤ 16 then 101 else 1000 : ℚ) * gsSqQ B (a + (q - 1)) (by omega))
    (hgs_rat_all : ∀ l r (hl : l ≤ r) (hr : r < q), gsSqQ B (a + l) (by omega) ≤ (2 : ℚ) ^ 50 * gsSqQ B (a + r) (by omega))
    (hbmax : ∀ t (ht : t < q), ∀ c : Fin k, (B ⟨a + t, by omega⟩ c).natAbs ≤ 2 ^ M_exp)
    (haBound_lt : ∀ r < q, aBound r < 10100)
    (hRtop_le : ∀ r < q, Real.sqrt (fpRTop 384 (fpDualD 384 q D a) 0 q / (fpDualD 384 q D a r : ℝ)) ≤ (aBound r : ℝ) / 1000)
    (hH_pos : 0 < H)
    (hex : ∃ z : Nat → Int, (∃ t < q, z t ≠ 0) ∧
      ∑ c : Fin k, dualVecOfU B a q haq (fun r => (z (q - 1 - r) : ℝ)) c ^ 2 ≤
        H ^ 2 * (∏ j ∈ Finset.range q, gsSq (rowToCol B) (a + j))⁻¹ ^ ((1 : ℝ) / (q : ℝ)))
    (hD_mem : ∀ j < q, getS s0 (dEntryAddr sb (a + j)) 14 = D (a + j))
    (hMU_mem : ∀ i < q, ∀ j < i, getS s0 (muTriAddr sb (a + i) (a + j)) 7 = MU (a + i) (a + j))
    (hB_mem : ∀ row (hr : row < k) c (hc : c < k), getS s0 (bEntryAddr sb k row c) 4 = B ⟨row, hr⟩ ⟨c, hc⟩)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 q) :
    ∃ (sf : State) (B' : Fin k → Fin k → Int),
      GuardedRunsLe regions image s0 sf (cyDualSetup q + cyEnBlock aBound q + cyEuclidDual k q 7 + 60)
        (cyDualSetup q + cyEnBlock aBound q + cyEuclidDual k q 7 + 60) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (SvpRawMod sb k a q) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      SameRowBlock a q B B' ∧
      HermiteSVP.Gen.SameRowLat B B' ∧
      |(Matrix.of B').det| = |(Matrix.of B).det| ∧
      (∀ t (ht : t < q), ∀ c : Fin k, (B' ⟨a + t, by omega⟩ c).natAbs ≤ 2 ^ ((if q ≤ 16 then 13 else 18) + M_exp)) ∧
      (∀ row (hr : row < k) c (hc : c < k), getS sf (bEntryAddr sb k row c) 4 = B' ⟨row, hr⟩ ⟨c, hc⟩) ∧
      BlockStep (H * Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ))))
        (q - 1) a (a + q - 1) (a + q) a (rowToCol B) (rowToCol B') ∧
      (∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
        (1 : ℝ) ≤ (1002 / 1000 : ℝ) * (∑ c : Fin k, dualVecOfU B a q haq (fun r => (z (q - 1 - r) : ℝ)) c ^ 2) *
          gsSq (rowToCol B') (a + (q - 1))) := by
  let Bmat : Nat → Nat → Int := fun r c => if h : r < k ∧ c < k then B ⟨r, h.1⟩ ⟨c, h.2⟩ else 0
  let yOf : (Nat → Int) → Fin k → ℝ := fun x => dualVecOfU B a q haq (fun r => (x (q - 1 - r) : ℝ))
  have htoFin : toFinRow k Bmat = B := funext fun r => funext fun c => by dsimp only [toFinRow, Bmat]; simp only [r.isLt, c.isLt, and_self, ↓reduceDIte]
  have hDb := step0_D_bounds_wide haq hk65 hchol hG_le hgs_le hgs_lb
  have hmu502 := step0_mu_le_502_1000_tight haq hchol
  have hgs_rl13 : ∀ l (hl : l < q), gsSqQ B (a + l) (by omega) ≤ (2 : ℚ) ^ 13 * gsSqQ B (a + (q - 1)) (by omega) := fun l hl =>
    (hgs_rat_last l hl).trans (mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) (bStar_props B hchol.hdet (a + (q - 1)) (by omega)).2.1.le)
  have hdual_arith := step0_dualSetupArithOk_wide hq2 hq28 haq hk65 hchol hG_le hgs_le hgs_lb
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hP2_pos : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
  have hDD_bds : ∀ r < q, 0 < fpDualD 384 q D a r ∧ fpDualD 384 q D a r < (2 : Int) ^ 720 := fun r hr => by
    have hD1 := (hDb (q - 1) (by omega)).1; have hD2 := (hDb (q - 1 - r) (by omega)).1
    have hD_lo : 0 < fpDualD 384 q D a r := by
      unfold fpDualD
      have hqQ : (D (a + (q - 1 - r)) : ℚ) ≤ (2 : ℚ) ^ 14 * (D (a + (q - 1)) : ℚ) := by
        have h1' : (D (a + (q - 1 - r)) : ℚ) / (2 : ℚ) ^ 384 ≤ (2 : ℚ) ^ 14 * ((D (a + (q - 1)) : ℚ) / (2 : ℚ) ^ 384) := by
          calc _ ≤ (10001 / 10000 : ℚ) * gsSqQ B (a + (q - 1 - r)) (by omega) := (hDb (q - 1 - r) (by omega)).2.2.2.2
            _ ≤ (10001 / 10000 : ℚ) * ((2 : ℚ) ^ 13 * gsSqQ B (a + (q - 1)) (by omega)) := mul_le_mul_of_nonneg_left (hgs_rl13 (q - 1 - r) (by omega)) (by norm_num)
            _ ≤ (2 : ℚ) ^ 14 * ((9999 / 10000 : ℚ) * gsSqQ B (a + (q - 1)) (by omega)) := by have hgp := (bStar_props B hchol.hdet (a + (q - 1)) (by omega)).2.1; nlinarith only [hgp]
            _ ≤ (2 : ℚ) ^ 14 * ((D (a + (q - 1)) : ℚ) / (2 : ℚ) ^ 384) := mul_le_mul_of_nonneg_left (hDb (q - 1) (by omega)).2.2.2.1 (by positivity)
        have hpQ : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
        have hm := mul_le_mul_of_nonneg_right h1' hpQ.le; field_simp [hpQ.ne'] at hm; exact hm
      have h1Z : D (a + (q - 1 - r)) ≤ (2 : Int) ^ 14 * D (a + (q - 1)) := by exact_mod_cast hqQ
      have hmul : 1 * D (a + (q - 1 - r)) ≤ D (a + (q - 1)) * (2 : Int) ^ 384 := by
        rw [one_mul]; exact h1Z.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide) (by decide : 14 ≤ 384)) hD1.le)
      have hge := (Int.le_ediv_iff_mul_le hD2).mpr hmul; omega
    have hD_hi : fpDualD 384 q D a r < (2 : Int) ^ 720 := by
      unfold fpDualD; rw [Int.ediv_lt_iff_lt_mul hD2]
      have hub_Z : D (a + (q - 1)) < (2 : Int) ^ 598 := Int.cast_lt (R := ℚ).mp (by rw [Int.cast_pow, Int.cast_ofNat]; exact (hDb (q - 1) (by omega)).2.1)
      have hlb_Z : (2 : Int) ^ 268 ≤ D (a + (q - 1 - r)) := Int.cast_le (R := ℚ).mp (by rw [Int.cast_pow, Int.cast_ofNat]; exact (hDb (q - 1 - r) (by omega)).2.2.1)
      calc D (a + (q - 1)) * (2 : Int) ^ 384
          < (2 : Int) ^ 598 * (2 : Int) ^ 384 := mul_lt_mul_of_pos_right hub_Z hP2_pos
        _ = (2 : Int) ^ 982 := by rw [← pow_add]
        _ ≤ (2 : Int) ^ 720 * (2 : Int) ^ 268 := by rw [← pow_add]; exact pow_le_pow_right₀ (by decide) (by decide)
        _ ≤ (2 : Int) ^ 720 * D (a + (q - 1 - r)) := mul_le_mul_of_nonneg_left hlb_Z (pow_nonneg (by decide) 720)
    exact ⟨hD_lo, hD_hi⟩
  have hdmu_bd : ∀ i < q, ∀ j < i, (|fpDualMU 384 q MU a (0 + i) (0 + j)| : ℝ) ≤ (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (i - j - 1) * (2 : ℝ) ^ 384 := fun i hi j hj => by
    dsimp only [fpDualMU]; simp only [Nat.zero_add]
    have h1 := step0_dualLInv_le_503 hq28 hmu502 (q - 1 - j) (by omega) (q - 1 - i) (by omega)
    rw [show (q - 1 - j) - (q - 1 - i) - 1 = i - j - 1 by omega] at h1; simpa only [Int.cast_neg, abs_neg] using h1
  have henum_arith : FPEnumArithOk (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q aBound :=
    step0_fpEnumArithOk_wide (by omega) hq28 (fun r hr => by simpa only [Nat.zero_add] using (hDD_bds r hr).1)
      (fun r hr => by simpa only [Nat.zero_add] using (hDD_bds r hr).2) hdmu_bd haBound_lt (fun r hr => by simpa only [Nat.zero_add] using hRtop_le r hr)
  have hrel_all := fun (x : Nat → Int) (hnzx : ∃ t < q, x t ≠ 0) =>
    step0_dual_rho_rel_wide (by omega) hq28 haq hk65 hchol hG_le (hgs_le (a + (q - 1)) (by omega)) hgs_lb hgs_rl13 hgs_rat_all (fun r hr => (hDb r hr).1) hnzx
  set Uinit : Nat := if q ≤ 16 then 22 else 89
  set Bu : Nat := if q ≤ 16 then 5 else 7
  set ex : Nat := if q ≤ 16 then 13 else 18
  have hU_lt_Bu : Uinit < 2 ^ Bu := by dsimp only [Uinit, Bu]; split_ifs <;> decide
  have h3Bu : 3 ^ Bu * Uinit ≤ 2 ^ ex := by dsimp only [Uinit, Bu, ex]; split_ifs <;> decide
  have hbx_le : ∀ x : Nat → Int, (∃ t < q, x t ≠ 0) →
      fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q x ≤ fpDualD 384 q D a 0 →
      (∀ t < q, (x t).natAbs ≤ Uinit) ∧ (∀ r < q, dualDot (yOf x) Bmat (a + r) = (x (q - 1 - r) : ℝ)) := fun x hnzx hrx => by
    have hdot_all := dualVecOfU_dot_row haq hchol.hdet (fun r => (x (q - 1 - r) : ℝ))
    have hdot_B : ∀ r (hr : r < q), ∑ c : Fin k, yOf x c * (B ⟨a + r, by omega⟩ c : ℝ) = (x (q - 1 - r) : ℝ) := fun r hr => by
      simpa only [show q - 1 - (q - 1 - r) = r by omega] using hdot_all.2 r hr
    have hy_sq : ∑ c : Fin k, yOf x c ^ 2 ≤ (1005 / 1000 : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := by
      have hD0_hi : (fpDualD 384 q D a 0 : ℝ) / (2 : ℝ) ^ 384 ≤ (1001 / 1000 : ℝ) := by
        unfold fpDualD; simp only [Nat.sub_zero]; rw [Int.mul_ediv_cancel_left _ (hDb (q - 1) (by omega)).1.ne', Int.cast_pow, Int.cast_ofNat, div_self hP_pos.ne']; norm_num
      have hle : (1000 / 1001 : ℝ) * ((gsSqQ B (a + (q - 1)) (by omega) : ℝ) * ∑ c : Fin k, yOf x c ^ 2) ≤ (1001 / 1000 : ℝ) := by
        have h1 := (hrel_all x hnzx).1.trans ((div_le_div_of_nonneg_right (Int.cast_le.mpr hrx) hP_pos.le).trans hD0_hi)
        rwa [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)] at h1
      have hgp : (0 : ℝ) < (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + (q - 1)) (by omega)).2.1
      rw [le_div_iff₀ hgp]; nlinarith only [hle]
    refine ⟨step0_dual_x_natAbs_le_wide hchol.hdet (by omega) hq28 haq hgs_rat_last (fun r hr l hl => hchol.hmu (a + r) (a + l) (by omega) (by omega)) (fun j hj => hdot_all.1 ⟨j, by omega⟩ hj) hdot_B hy_sq,
      fun r hr => by unfold dualDot; rw [← hdot_B r hr]; exact Finset.sum_congr rfl fun c _ => by dsimp only [Bmat]; simp only [show a + r < k by omega, c.isLt, and_self, ↓reduceDIte]⟩
  have hM_le : blockMax k a q Bmat ≤ 2 ^ M_exp := Finset.sup_le fun t ht => Finset.sup_le fun c hc => by
    have ht' := Finset.mem_range.mp ht; have hc' := Finset.mem_range.mp hc
    dsimp only [Bmat]; simp only [show a + t < k by omega, hc', and_self, ↓reduceDIte]; exact hbmax t ht' ⟨c, hc'⟩
  obtain ⟨sf, bestX, g, B', r, hpcf, hmf, hcsf, hnz, _, hmin, hblk, hlat, hdet', hg1, hdot0, hdotL, hbm', hBm'⟩ :=
    fpDualSvpRaw_spec (Uinit := Uinit) (Minit := 2 ^ M_exp) (Bu := Bu) (yOf := yOf)
      hslice hS hmy mem hk1 hk65 haq hq2 hq28 hdual_arith henum_arith
      (lt_of_lt_of_le hU_lt_Bu (Nat.pow_le_pow_right (by decide) (by dsimp only [Bu]; split_ifs <;> decide))) hU_lt_Bu
      (by exact_mod_cast lt_of_le_of_lt ((Nat.mul_le_mul_right _ h3Bu).trans_eq (by rw [← Nat.pow_add])) (Nat.pow_lt_pow_right (by decide) (by dsimp only [ex]; split_ifs <;> omega)))
      hM_le hbx_le hD_mem hMU_mem (fun row hrow c hc => by dsimp only [Bmat]; simp only [hrow, hc, and_self, ↓reduceDIte]; exact hB_mem row hrow c hc)
      hret hpc hra hx10 hx11 hx12 hx13
  rw [htoFin] at hblk hlat hdet'
  have hcy_mono : cyDualSetup q + cyEnBlock aBound q + cyEuclidDual k q Bu + 60 ≤ cyDualSetup q + cyEnBlock aBound q + cyEuclidDual k q 7 + 60 := by
    unfold cyEuclidDual; have hBu7 : Bu ≤ 7 := by dsimp only [Bu]; split_ifs <;> omega
    gcongr
  have hdot0' : ∀ r < q - 1, dualDot (yOf bestX) (fun row c => if h : row < k ∧ c < k then toFinRow k B' ⟨row, h.1⟩ ⟨c, h.2⟩ else 0) (a + r) = 0 := fun r hr => by
    have h := hdot0 r hr; unfold dualDot at h ⊢; rw [← h]; exact Finset.sum_congr rfl fun c _ => by dsimp only [toFinRow, yOf]; simp only [show a + r < k by omega, c.isLt, and_self, ↓reduceDIte]
  have hdotL' : dualDot (yOf bestX) (fun row c => if h : row < k ∧ c < k then toFinRow k B' ⟨row, h.1⟩ ⟨c, h.2⟩ else 0) (a + (q - 1)) = (g : ℝ) := by
    have h := hdotL; unfold dualDot at h ⊢; rw [← h]; exact Finset.sum_congr rfl fun c _ => by dsimp only [toFinRow, yOf]; simp only [show a + (q - 1) < k by omega, c.isLt, and_self, ↓reduceDIte]
  have hstep := dual_blockStep_gen (H := H) (η := 1 / 1001) hq2 haq hchol.hdet hH_pos (by norm_num) (by norm_num)
    hex hblk (by omega : g ≠ 0) hdot0' hdotL' hmin ((hrel_all bestX hnz).1.trans_eq' (by ring)) (fun z hnzz => (hrel_all z hnzz).2.trans_eq (by ring))
  have hmin_dual : ∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
      (1 : ℝ) ≤ (1002 / 1000 : ℝ) * (∑ c : Fin k, yOf z c ^ 2) * gsSq (rowToCol (toFinRow k B')) (a + (q - 1)) := fun z hnzz => by
    have hdet'_nz : (Matrix.of (toFinRow k B')).det ≠ 0 := fun hz => by rw [hz, abs_zero] at hdet'; exact hchol.hdet (abs_eq_zero.mp hdet'.symm)
    have hcs := one_le_dualNormSq_mul_gsSq_last (R' := toFinRow k B') (y := yOf bestX) (g := g) haq (by omega) hdet'_nz (by omega)
      (fun j hj => by
        by_cases hja : j.val < a
        · rw [hblk.fixLeft j hja]; exact (dualVecOfU_dot_row haq hchol.hdet _).1 j hja
        · have h := hdot0' (j.val - a) (by omega); unfold dualDot at h; rw [show a + (j.val - a) = j.val by omega] at h
          have heq : ∑ c : Fin k, yOf bestX c * (toFinRow k B' j c : ℝ) =
              ∑ c : Fin k, yOf bestX c * ((if h : j.val < k ∧ c.val < k then toFinRow k B' ⟨j.val, h.1⟩ ⟨c.val, h.2⟩ else 0 : Int) : ℝ) :=
            Finset.sum_congr rfl fun c _ => by simp only [j.isLt, c.isLt, and_self, ↓reduceDIte, Fin.eta]
          rw [heq]; exact h)
      (by
        have h := hdotL'; unfold dualDot at h
        have hidx : (⟨a + q - 1, by omega⟩ : Fin k) = ⟨a + (q - 1), by omega⟩ := Fin.ext (by dsimp; omega)
        have heq : ∑ c : Fin k, yOf bestX c * (toFinRow k B' ⟨a + (q - 1), by omega⟩ c : ℝ) =
            ∑ c : Fin k, yOf bestX c * ((if h : a + (q - 1) < k ∧ c.val < k then toFinRow k B' ⟨a + (q - 1), h.1⟩ ⟨c.val, h.2⟩ else 0 : Int) : ℝ) :=
          Finset.sum_congr rfl fun c _ => by simp only [show a + (q - 1) < k by omega, c.isLt, and_self, ↓reduceDIte, Fin.eta]
        rw [hidx, heq]; exact h)
    rw [show a + q - 1 = a + (q - 1) by omega] at hcs
    have hminR : (fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q bestX : ℝ) / (2 : ℝ) ^ 384 ≤
        (fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q z : ℝ) / (2 : ℝ) ^ 384 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hmin z hnzz) hP_pos.le
    have hy_le : ∑ c : Fin k, yOf bestX c ^ 2 ≤ (1002 / 1000 : ℝ) * ∑ c : Fin k, yOf z c ^ 2 := by
      have h1 := (hrel_all bestX hnz).1.trans (hminR.trans (hrel_all z hnzz).2)
      have hgq : 0 < gsSq (rowToCol B) (a + (q - 1)) := by rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]; exact_mod_cast (bStar_props B hchol.hdet (a + (q - 1)) (by omega)).2.1
      have h2 := le_of_mul_le_mul_left (by linarith only [h1] : gsSq (rowToCol B) (a + (q - 1)) * ((1000 / 1001 : ℝ) * ∑ c : Fin k, yOf bestX c ^ 2) ≤ gsSq (rowToCol B) (a + (q - 1)) * ((1002 / 1001 : ℝ) * ∑ c : Fin k, yOf z c ^ 2)) hgq
      linarith only [h2]
    have hgs'_nn : 0 ≤ gsSq (rowToCol (toFinRow k B')) (a + (q - 1)) := by rw [gsSq_rowToCol_eq_gsSqQ _ hdet'_nz (by omega)]; exact_mod_cast (bStar_props _ hdet'_nz (a + (q - 1)) (by omega)).2.1.le
    exact hcs.trans (mul_le_mul_of_nonneg_right hy_le hgs'_nn)
  refine ⟨sf, toFinRow k B', r.mono hcy_mono hcy_mono, hpcf, hmf, hcsf, hblk, hlat, hdet', fun t ht c => ?_, fun row hrow c hc => hBm' row hrow c hc, hstep, hmin_dual⟩
  exact ((Finset.le_sup (f := fun j => (B' (a + t) j).natAbs) (Finset.mem_range.mpr c.isLt)).trans
    (Finset.le_sup (f := fun u => rowMax k B' (a + u)) (Finset.mem_range.mpr ht))).trans (hbm'.trans ((Nat.mul_le_mul_right _ h3Bu).trans_eq (by rw [← Nat.pow_add])))

-- =====================================================================
-- Section 4: Wide `fpLLLRange` & `fpSizeRedRng` (`G k ≤ 2^80, M_sq = 2^207, S1 = 2^107`)
-- =====================================================================

/-- Wide Step 0 `fpLLLRange` wrapper (`G k ≤ 2^80`, `G_sqrt = 2^40`, `M_sq = 2^207`, `S1 = 2^107`). -/
theorem fpLLLRange_s8_step0 {regions : MemoryRegions} {image : Image}
    {myBase sb k m lo hi ret : Nat} {L : Step0LLLBases} {s0 : State}
    {B_init : Fin k → Fin k → Int} {L_lo_sq : ℚ} {G : Nat → ℚ}
    (hslice : SliceAt image myBase (fpLLLRangeCode myBase L))
    (hL : L.SlicesOk image) (hmy : myBase + 89 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hlo_hi : lo ≤ hi) (hhi_m : hi ≤ m) (hm_k : m ≤ k)
    (hGk_le : G k ≤ (2 : ℚ) ^ 80)
    (hG_const : ∀ a, lo ≤ a → G a = G lo)
    (hL_min : 0 < lo → (hlohi : lo < hi) →
      ∀ B : Fin k → Fin k → Int, HermiteSVP.Gen.SameRowLat B B_init →
        (∀ r (hr : r < k), (r < lo ∨ hi ≤ r) → B ⟨r, hr⟩ = B_init ⟨r, hr⟩) → L_lo_sq ≤ gsSqQ B lo (by omega))
    (hL_gap : ∀ (hlo0 : 0 < lo) (hlohi : lo < hi),
      gsSqQ B_init (lo - 1) (by omega) * G (lo - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G lo)
    (hB0_eq : stateToMat sb m B_init s0 = B_init)
    (hchol0 : FPCholeskyInvTight B_init (fun a b => getS s0 (muTriAddr sb a b) 7) (fun a => getS s0 (dEntryAddr sb a) 14) lo 384 0 (136 / 100) G)
    (hgs0 : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ (2 : ℚ) ^ 213)
    (hrow0 : ∀ r (hr : r < hi) (hrk : r < k), rowSqS B_init r hrk 0 ≤ ((2 : ℚ) ^ 110) ^ 2)
    (hB156_0 : ∀ r (hr : r < hi) (hrk : r < k), ∀ c : Fin k, |(B_init ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 lo) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 hi)
    (hx14 : s0.getReg .x14 = 0#64) (hx15 : s0.getReg .x15 = 0#64) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (10 ^ 18) (10 ^ 18) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (LLLRangeMod sb k lo hi 0) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      sf.getReg .x10 = 0#64 ∧
      LLLMathInvTight sb m lo hi B_init ((2 : ℚ) ^ 213) ((2 : ℚ) ^ 110) G hi sf := by
  have hM_S1 : (65 : ℚ) * (2 : ℚ) ^ 213 ≤ ((2 : ℚ) ^ 110) ^ 2 := by
    calc (65 : ℚ) * (2 : ℚ) ^ 213 ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 213 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = ((2 : ℚ) ^ 110) ^ 2 := by rw [← pow_add, ← pow_mul]
  have h6000 : 6000 * (9 / 2 : ℚ) ^ k ≤ (2 : ℚ) ^ 154 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 9 / 2) hk65) (by norm_num)).trans step0_6000_pow_9_2_65_le
  have h48 : (48 / 25 : ℚ) ^ k ≤ (2 : ℚ) ^ 65 :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 48 / 25) hk65).trans (pow_le_pow_left₀ (by positivity) (by norm_num : (48 / 25 : ℚ) ≤ 2) 65)
  have P : LLLTightParams m lo hi B_init ((2 : ℚ) ^ 213) ((2 : ℚ) ^ 110) ((2 : ℚ) ^ 40) L_lo_sq G :=
    { hk1 := hk1, hk65 := hk65, hlo_hi := hlo_hi, hhi_m := hhi_m, hm_k := hm_k
      hM_nn := by positivity, hM_le := pow_le_pow_right₀ (by norm_num) (by decide : 213 ≤ 302)
      hM_S1 := hM_S1, hM_156 := hM_S1.trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide : 110 ≤ 156)) 2)
      hS1_ge := one_le_pow₀ (by norm_num), hS1_le := pow_le_pow_right₀ (by norm_num) (by decide : 110 ≤ 156)
      hGsq_ge := one_le_pow₀ (by norm_num), hGsq_sq := hGk_le.trans_eq (by rw [← pow_mul]), hG_const := hG_const
      hP_unred := by
        calc 6000 * G k * (2 : ℚ) ^ 40 * (9 / 2 : ℚ) ^ k * (2 : ℚ) ^ 110
            = (6000 * (9 / 2 : ℚ) ^ k) * G k * (2 : ℚ) ^ 40 * (2 : ℚ) ^ 110 := by ring
          _ ≤ (2 : ℚ) ^ 154 * (2 : ℚ) ^ 80 * (2 : ℚ) ^ 40 * (2 : ℚ) ^ 110 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul h6000 hGk_le (by linarith only [hchol0.hG_ge1 k]) (by positivity)) (by positivity)) (by positivity)
          _ = (2 : ℚ) ^ 384 := by rw [← pow_add, ← pow_add, ← pow_add]
      hS1_sr := by
        calc 3 * (48 / 25 : ℚ) ^ k * (2 : ℚ) ^ 40 * (2 : ℚ) ^ 110
            ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 65 * (2 : ℚ) ^ 40 * (2 : ℚ) ^ 110 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) h48 (by positivity) (by positivity)) (by positivity)) (by positivity)
          _ = (2 : ℚ) ^ 217 := by rw [← pow_add, ← pow_add, ← pow_add]
          _ ≤ (2 : ℚ) ^ 254 := pow_le_pow_right₀ (by norm_num) (by decide)
      hlo_gap := fun hlo0 hlohi => ⟨hL_min hlo0 hlohi, by simpa only [gsSqS_zero] using hL_gap hlo0 hlohi⟩ }
  have hpot := step0_lllPot_le_51M hchol0.hdet hk65 (fun l hl => (hgs0 l hl).trans (pow_le_pow_right₀ (by norm_num) (by decide : 213 ≤ 302)))
  obtain ⟨sf, r, hpc', hm', hcs', hx10', hInv⟩ :=
    fpLLLRange_tight_spec hslice hL hmy mem P hB0_eq hchol0 hgs0 hrow0 hB156_0 hpot hret hpc hra hx10 hx11 hx12 hx13 hx14 hx15
  have hcy := step0_lll_cyc_le_1e18 (d := hi - lo) (by omega)
  exact ⟨sf, r.mono hcy hcy, hpc', hm', hcs', hx10', hInv⟩

private theorem fsr_gram_zero {k : Nat} (B : Fin k → Fin k → Int) {i j : Nat}
    (hi : i < k) (hj : j < k) :
    (fun a b => if ha : a < k then if hb : b < k then gramMat B ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ 384 else 0 else 0) i j =
      gramMat B ⟨i, hi⟩ ⟨j, hj⟩ * (2 : Int) ^ 384 := by
  simp only [hi, hj, ↓reduceDIte]

private theorem fsr_tri_lt {a b i j : Nat} (ha : a < i) (hb : b < a) :
    a * (a - 1) / 2 + b < i * (i - 1) / 2 + j := by
  have h1 : a * (a + 1) ≤ (i - 1) * i := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_comm (i - 1) i] at h1
  have h2 : a * (a - 1) / 2 + a = a * (a + 1) / 2 := by
    rcases a with _ | a'
    · decide
    · obtain ⟨t, ht⟩ := (Nat.even_mul_pred_self (a' + 1)).two_dvd
      rw [show a' + 1 - 1 = a' by omega] at ht
      have h1' : (a' + 1) * (a' + 2) = 2 * (t + (a' + 1)) := by
        calc (a' + 1) * (a' + 2) = (a' + 1) * a' + (a' + 1) * 2 := by ring
          _ = 2 * t + (a' + 1) * 2 := by rw [ht]
          _ = 2 * (t + (a' + 1)) := by ring
      rw [show a' + 1 - 1 = a' by omega, show a' + 1 + 1 = a' + 2 by omega,
          ht, h1', Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  have h3 : a * (a + 1) / 2 ≤ i * (i - 1) / 2 := Nat.div_le_div_right h1
  omega

/-- Wide invariant for `fpSizeRedRng(sb, k, lo, hi)` (`G k ≤ 2^80`, `M_sq = 2^207`, `S1 = 2^107`). -/
def SizeRedRngInvS8 (sb k m lo hi : Nat) (hhi : hi ≤ m) (hmk : m ≤ k)
    (B_init : Fin k → Fin k → Int) (G : Nat → ℚ) (i : Nat) (s : State) : Prop :=
  let B := stateToMat sb m B_init s
  lo ≤ i ∧ i ≤ hi ∧ HermiteSVP.Gen.SameRowLat B B_init ∧ (Matrix.of B).det = (Matrix.of B_init).det ∧
  (∀ r (hr : r < k), (r < lo ∨ i ≤ r) → B ⟨r, hr⟩ = B_init ⟨r, hr⟩) ∧
  (∀ r (hr : r < m) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = B ⟨r, Nat.lt_of_lt_of_le hr hmk⟩ ⟨c, hc⟩) ∧
  (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213) ∧
  (∀ r (_hr : r < m) (hrk : r < k), rowSqS B r hrk 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
  (∀ r (_hr : r < m) (hrk : r < k), ∀ c : Fin k, |(B ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
  (∀ (_hhi0 : 0 < hi), (1 : ℚ) ≤ G 0 * gsSqS B 0 (by omega) 0) ∧
  (∀ a (ha : a + 1 < hi), gsSqS B a (by omega) 0 * G a ≤ (136 / 100 : ℚ) * gsSqS B (a + 1) (by omega) 0 * G (a + 1)) ∧
  (∀ r (hr : r < k), r < i → ∃ c : Fin k → Int, (∀ j : Fin k, r < j.val → c j = 0) ∧ ∀ col : Fin k, B ⟨r, hr⟩ col = ∑ j : Fin k, c j * B_init j col) ∧
  FPCholeskyInvTight B (fun a b => getS s (muTriAddr sb a b) 7) (fun a => getS s (dEntryAddr sb a) 14) i 384 0 (136 / 100) G

/-- Wide `fpSizeRedRng(sb, k, lo, hi)` wrapper (`G k ≤ 2^80`, `G_sqrt = 2^40`, `M_sq = 2^207`, `S1 = 2^107`). -/
theorem step0_fpSizeRedRng_s8 {regions : MemoryRegions} {image : Image}
    {myBase sb k m lo hi ret : Nat} {L : Step0LLLBases} {s0 : State}
    {B_init : Fin k → Fin k → Int} {G : Nat → ℚ}
    (hslice : SliceAt image myBase (fpSizeRedRngCode myBase L))
    (hL : L.SlicesOk image) (hmy : myBase + 46 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hlo_hi : lo ≤ hi) (hhi_m : hi ≤ m) (hm_k : m ≤ k)
    (hG_le : G k ≤ (2 : ℚ) ^ 80)
    (hInv0 : SizeRedRngInvS8 sb k m lo hi hhi_m hm_k B_init G lo s0)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 lo) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 hi) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf ((hi - lo) * SR_RNG_ROW_CYC + 50) ((hi - lo) * SR_RNG_ROW_CYC + 50) ∧
      sf.pc = pcAt ret ∧ MemExcept s0 sf (SizeRedRngMod sb k lo hi) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      SizeRedRngInvS8 sb k m lo hi hhi_m hm_k B_init G hi sf := by
  set S1 : ℚ := (2 : ℚ) ^ 110; set G_sqrt : ℚ := (2 : ℚ) ^ 40
  have hS1_ge : (1 : ℚ) ≤ S1 := one_le_pow₀ (by norm_num)
  have hS1_le : S1 ≤ (2 : ℚ) ^ 156 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hGsq_ge : (1 : ℚ) ≤ G_sqrt := one_le_pow₀ (by norm_num)
  have hGsq_G : G k ≤ G_sqrt ^ 2 := hG_le.trans_eq (by dsimp only [G_sqrt]; rw [← pow_mul])
  have hM_S1 : (65 : ℚ) * (2 : ℚ) ^ 213 ≤ S1 ^ 2 := by
    dsimp only [S1]; calc (65 : ℚ) * (2 : ℚ) ^ 213 ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 213 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = ((2 : ℚ) ^ 110) ^ 2 := by rw [← pow_add, ← pow_mul]
  have h6000 : 6000 * (9 / 2 : ℚ) ^ k ≤ (2 : ℚ) ^ 154 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 9 / 2) hk65) (by norm_num)).trans step0_6000_pow_9_2_65_le
  have hP_unred_G : 6000 * G k * G_sqrt * (9 / 2 : ℚ) ^ k * S1 ≤ (2 : ℚ) ^ 384 := by
    have hGk_nn : 0 ≤ G k := by have := hInv0.2.2.2.2.2.2.2.2.2.2.2.2.hG_ge1 k; linarith only [this]
    dsimp only [G_sqrt, S1]
    calc 6000 * G k * (2 : ℚ) ^ 40 * (9 / 2 : ℚ) ^ k * (2 : ℚ) ^ 110
        = (6000 * (9 / 2 : ℚ) ^ k) * G k * (2 : ℚ) ^ 40 * (2 : ℚ) ^ 110 := by ring
      _ ≤ (2 : ℚ) ^ 154 * (2 : ℚ) ^ 80 * (2 : ℚ) ^ 40 * (2 : ℚ) ^ 110 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul h6000 hG_le hGk_nn (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 384 := by rw [← pow_add, ← pow_add, ← pow_add]
  have hS1_sr : 3 * (48 / 25 : ℚ) ^ k * G_sqrt * S1 ≤ (2 : ℚ) ^ 254 := by
    have h48 : (48 / 25 : ℚ) ^ k ≤ (2 : ℚ) ^ 65 := (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 48 / 25) hk65).trans (pow_le_pow_left₀ (by positivity) (by norm_num : (48 / 25 : ℚ) ≤ 2) 65)
    dsimp only [G_sqrt, S1]
    calc 3 * (48 / 25 : ℚ) ^ k * (2 : ℚ) ^ 40 * (2 : ℚ) ^ 110 ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 65 * (2 : ℚ) ^ 40 * (2 : ℚ) ^ 110 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) h48 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 217 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 254 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  have hsb := mem.hsb_lt
  have hinv_mem : ∀ i s1 s2, s1.mem = s2.mem → SizeRedRngInvS8 sb k m lo hi hhi_m hm_k B_init G i s1 → SizeRedRngInvS8 sb k m lo hi hhi_m hm_k B_init G i s2 := fun _ s1 s2 hmem hI => by
    dsimp only [SizeRedRngInvS8] at hI ⊢
    have hB : stateToMat sb m B_init s2 = stateToMat sb m B_init s1 := by
      funext r c; dsimp only [stateToMat]; split_ifs
      · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
      · rfl
    have hM : (fun a b => getS s2 (muTriAddr sb a b) 7) = fun a b => getS s1 (muTriAddr sb a b) 7 := funext fun _ => funext fun _ => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    have hD : (fun a => getS s2 (dEntryAddr sb a) 14) = fun a => getS s1 (dEntryAddr sb a) 14 := funext fun _ => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    rw [hB, hM, hD]; exact ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, fun r hr c hc => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]).trans (hI.2.2.2.2.2.1 r hr c hc), hI.2.2.2.2.2.2⟩
  let C : SizeRedRngContract sb k lo hi := {
    Inv := SizeRedRngInvS8 sb k m lo hi hhi_m hm_k B_init G, inv_mem := hinv_mem
    step_row := fun i s hloi hihi hI => by
      have him : i < m := Nat.lt_of_lt_of_le hihi hhi_m; have hik : i < k := Nat.lt_of_lt_of_le him hm_k
      obtain ⟨_, _, hlat, hdet_eq, hfix, hB_mem, hgs_le, hrowS, hB156, hlow_all, hlov_all, hspan, hchol⟩ := hI
      set B0 := stateToMat sb m B_init s; set MU0 : Nat → Nat → Int := fun a b => getS s (muTriAddr sb a b) 7; set D0 : Nat → Int := fun a => getS s (dEntryAddr sb a) 14
      have hsm_G : ∀ j (hj : j < i), G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ 384 ≤ 1 / 10000 := fun j hj => by
        rw [div_le_div_iff₀ hP_pos (by norm_num)]
        have hmul := mul_le_mul (hchol.hG_le j (by omega)) (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : j ≤ k)) (by positivity) (by linarith only [hchol.hG_ge1 k])
        exact (mul_le_mul_of_nonneg_right hmul (by norm_num)).trans ((fpCholeskyInvTight_hG_big_80 hk65 hG_le).trans_eq (one_mul _).symm)
      have hD0_pos : ∀ j < i, 0 < D0 j := fun j hj => by
        have hgp := gsSqS_pos B0 hchol.hdet (by omega : j < k) 0
        have hlo : (9999 / 10000 : ℚ) * gsSqS B0 j (by omega) 0 ≤ (D0 j : ℚ) / (2 : ℚ) ^ 384 := by
          linarith only [(abs_le.mp (hchol.hD_err j hj)).1, mul_le_mul_of_nonneg_right (hsm_G j hj) hgp.le]
        exact_mod_cast (div_pos_iff_of_pos_right hP_pos).mp (lt_of_lt_of_le (by positivity) hlo)
      set G0 : Nat → Nat → Int := fun a b => if ha : a < k then if hb : b < k then gramMat B0 ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ 384 else 0 else 0
      have hG0_eq : ∀ j < i, G0 i j = rowGram4 s (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ 384 := fun j hj => by
        dsimp only [G0]; simp only [hik, show j < k by omega, ↓reduceDIte]; rw [stateToMat_gram_eq him (by omega) hm_k]
      have hunred := fp_cholesky_unreduced_err_tight hchol hik (by decide : 0 ≤ 384) hS1_ge hGsq_ge hGsq_G (hrowS i him hik)
        (fpCholRShift G0 MU0 D0 i) (fpCholMUShift G0 MU0 D0 i)
        (fun j hj => by
          rw [fpCholRShift_eq G0 MU0 D0 i j,
              show G0 i j = gramMat B0 ⟨i, hik⟩ ⟨j, by omega⟩ * (2 : Int) ^ 384 from fsr_gram_zero B0 hik (by omega)]
          simp only [hj, ↓reduceIte, FP_P]) (fun _ _ => rfl)
      have hG_prod_le : ∀ j (hj : j < i), G j * G_sqrt * (9 / 2 : ℚ) ^ j * S1 / (2 : ℚ) ^ 384 ≤ 1 / 6000 := fun j hj => by
        rw [div_le_div_iff₀ hP_pos (by norm_num)]
        have h1 : G j * G_sqrt * (9 / 2 : ℚ) ^ j * S1 ≤ G k * G_sqrt * (9 / 2 : ℚ) ^ k * S1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (hchol.hG_le j (by omega)) (by linarith only [hGsq_ge]))
            (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 9 / 2) (by omega : j ≤ k)) (by positivity) (mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by linarith only [hGsq_ge]))) (by linarith only [hS1_ge])
        linarith only [mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℚ) ≤ 6000), hP_unred_G]
      have hM0_255 : ∀ j (hj : j < i), |(fpCholMUShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ (2 : ℚ) ^ 255 := fun j hj => by
        have hmu_b : |gsMuQ B0 i j hik (by omega)| ≤ S1 * G_sqrt * (6 / 5 : ℚ) ^ i := by
          have hcs := t_gen_gsRS_abs_le hchol hik hj (by linarith only [hS1_ge]) (by linarith only [hGsq_ge]) ((hchol.hG_le j (by omega)).trans hGsq_G) (hrowS i him hik)
          have hgp := gsSqS_pos B0 hchol.hdet (by omega : j < k) 0
          rw [gsRS_eq_mu_mul_gsSqS B0 hchol.hdet hik (by omega) hj 0, abs_mul, abs_of_pos hgp] at hcs
          exact (le_of_mul_le_mul_right hcs hgp).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 6 / 5) (by omega : j ≤ i)) (by positivity))
        have htri := abs_add_le ((fpCholMUShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B0 i j hik (by omega)) (gsMuQ B0 i j hik (by omega)); rw [sub_add_cancel] at htri
        have h1 : S1 * G_sqrt * (6 / 5 : ℚ) ^ i ≤ (2 : ℚ) ^ 215 := by
          have h65 : (6 / 5 : ℚ) ^ i ≤ (2 : ℚ) ^ 65 := (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 6 / 5) (by omega : i ≤ 65)).trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (6 / 5 : ℚ) ≤ 2) 65)
          dsimp only [S1, G_sqrt]; exact (mul_le_mul_of_nonneg_left h65 (by positivity)).trans_eq (by rw [← pow_add, ← pow_add])
        linarith only [htri, (hunred j hj).2, hG_prod_le j hj, hmu_b, h1, (by norm_num : (3 : ℚ) * (1 / 6000) + (2 : ℚ) ^ 215 ≤ (2 : ℚ) ^ 255)]
      have hgsS_le : ∀ l (hl : l < i), gsSqS B0 l (by omega) 0 ≤ S1 ^ 2 := fun l hl => by
        unfold gsSqS; rw [pow_zero, div_one]; exact (hgs_le l (by omega)).trans (by dsimp only [S1]; rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide : 213 ≤ 220))
      obtain ⟨hG0_fit, hT0_fit, hP0_fit, hM0_fit⟩ := fpChol_all_fit_tight hchol hik hk65 (Nat.zero_le 1) (by decide : 0 ≤ 384) hS1_ge hS1_le
        (fun r hr => hrowS r (by omega) (by omega)) hgsS_le G0 (fun j hj => by simp only [Nat.sub_zero]; exact fsr_gram_zero B0 hik (by omega))
        (fun j hj => (hunred j hj).1.trans (mul_le_of_le_one_left (gsSqS_pos B0 hchol.hdet (by omega) 0).le ((hG_prod_le j hj).trans (by norm_num))))
        (fun j hj => (hunred j hj).2.trans (by linarith only [hG_prod_le j hj])) hM0_255
      let Bmat : Nat → Nat → Int := fun r c => if h : r < k ∧ c < k then B0 ⟨r, h.1⟩ ⟨c, h.2⟩ else 0
      let sr0 : SRState := { row := fun c => if hc : c < k then B0 ⟨i, hik⟩ ⟨c, hc⟩ else 0, muRow := fpCholMUShift G0 MU0 D0 i, psiI := 0 }
      have hsri0 : FPSizeRedInvTight B0 B0 MU0 sr0.muRow i i 384 hik S1 (G k) G_sqrt :=
        { hrem := le_rfl, hlat := sameRowLat_refl B0, hdet := rfl, hpref := fun _ _ => rfl, hred := fun _ ht1 ht2 => absurd (lt_of_le_of_lt ht1 ht2) (Nat.lt_irrefl _)
          hmag := fun l hl => by
            simp only [Nat.sub_self, pow_zero, one_mul]
            have hcs := t_gen_gsRS_abs_le hchol hik hl (by linarith only [hS1_ge]) (by linarith only [hGsq_ge]) ((hchol.hG_le l (by omega)).trans hGsq_G) (hrowS i him hik)
            have hgp := gsSqS_pos B0 hchol.hdet (by omega : l < k) 0
            rw [gsRS_eq_mu_mul_gsSqS B0 hchol.hdet hik (by omega) hl 0, abs_mul, abs_of_pos hgp] at hcs
            have h1 := (le_of_mul_le_mul_right hcs hgp).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 6 / 5) (by omega : l ≤ i)) (by positivity))
            linarith only [h1]
          herr := fun l hl => by
            simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, add_zero]
            exact (hunred l hl).2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hchol.hG_le l (by omega)) (by linarith only [hGsq_ge])) (by positivity)) (by linarith only [hS1_ge])) hP_pos.le) (by norm_num)) }
      have hM_fit_i : (1 + (i : ℚ)) * (2 : ℚ) ^ 213 ≤ ((2 : ℚ) ^ 156) ^ 2 :=
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 + i ≤ 65) : (1 + (i : ℚ)) ≤ 65) (by positivity)).trans hM_S1).trans (pow_le_pow_left₀ (by positivity) hS1_le 2)
      have hS1_fit_i : 3 * (48 / 25 : ℚ) ^ i * G_sqrt * S1 ≤ (2 : ℚ) ^ 254 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 48 / 25) (by omega : i ≤ k)) (by norm_num)) (by linarith only [hGsq_ge])) (by linarith only [hS1_ge])).trans hS1_sr
      obtain ⟨hsr_fit, B_sr, hlat_sr, hdet_sr, _, hoth_sr, hspan_sr, hrow_sr, hred_sr, hgs_sr, hrowSq_sr, h156_sr, hfin255_sr, _⟩ :=
        srLoopFn_sound_tight (B_init := B_init) (psi_init := fun _ => 0) (trackPsi := 0) (p := 0)
          hchol him hm_k hk65 hS1_ge hGsq_ge hP_unred_G (by positivity) hgs_le (fun a ha => hB156 a (by omega) (by omega)) hS1_fit_i (hB156 i him hik) hM_fit_i
          Bmat (fun r hr c hc => by dsimp only [Bmat]; simp only [show r < k by omega, hc, and_self, ↓reduceDIte]) (fun _ => 0) (fun h => absurd rfl h) sr0
          (fun c hc => by dsimp only [sr0]; simp only [hc, ↓reduceDIte]) (fun h => absurd rfl h) hsri0
      set G1 : Nat → Nat → Int := fun a b => if ha : a < k then if hb : b < k then gramMat B_sr ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ 384 else 0 else 0
      refine ⟨G0, MU0, D0, Bmat, sr0, G1,
        fun _ => ⟨hG0_eq, fun _ _ _ _ => rfl, fun _ _ => rfl, hD0_pos, hG0_fit, fun j hj l hl => by simpa only [hj, ↓reduceIte] using hT0_fit j hj l hl, hP0_fit, hM0_fit,
          fun r hr c hc => by dsimp only [Bmat]; simp only [show r < k by omega, hc, and_self, ↓reduceDIte]; exact hB_mem r (by omega) c hc,
          fun c hc => by dsimp only [sr0]; simp only [hc, ↓reduceDIte]; exact (hB_mem i him c hc).symm, fun _ _ => rfl, hsr_fit, hfin255_sr⟩,
        fun s_sr hs_i0 hs_i1 => ?_⟩
      have hB_sr_eq : stateToMat sb m B_init s_sr = B_sr := by
        funext r c; by_cases hi0 : i = 0
        · subst hi0; have hm_eq := hs_i0 rfl
          have hsr0_eq : ∀ c', (srLoopFn Bmat MU0 (fun _ => 0) 0 0 0 sr0).row c' = sr0.row c' := fun _ => rfl
          dsimp only [stateToMat]; split_ifs with hrm
          · have h1 : getS s_sr (bEntryAddr sb k r.val c.val) 4 = getS s (bEntryAddr sb k r.val c.val) 4 :=
              getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_eq]
            rw [h1, hB_mem r.val hrm c.val c.isLt]
            by_cases hr0 : r.val = 0
            · have := hrow_sr c.val c.isLt; rw [hsr0_eq] at this; dsimp only [sr0] at this; rw [dite_eq_left c.isLt] at this
              have hreq : r = ⟨0, hik⟩ := Fin.ext hr0; change B0 r c = B_sr r c; rw [hreq]; exact this
            · exact (congrFun (hoth_sr r.val r.isLt hr0) c).symm
          · have hb0 : B0 r c = B_init r c := by dsimp only [B0, stateToMat]; rw [ite_eq_right hrm]
            exact hb0.symm.trans (congrFun (hoth_sr r.val r.isLt (by omega)) c).symm
        · obtain ⟨hme_sr, hrow_m⟩ := hs_i1 hi0; dsimp only [stateToMat]; split_ifs with hrm
          · by_cases hri : r.val = i
            · have hreq : r = ⟨i, hik⟩ := Fin.ext hri; rw [hreq, hrow_m c.val c.isLt, hrow_sr c.val c.isLt]
            · have hmul : r.val * k + c.val < 65 * 65 := by have h1 := Nat.mul_le_mul (show r.val + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at h1; have := c.isLt; omega
              have h1 : getS s_sr (bEntryAddr sb k r.val c.val) 4 = getS s (bEntryAddr sb k r.val c.val) 4 :=
                getS_congr fun w hw => hme_sr.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
                  unfold CholMod SizeRedMod bEntryAddr fpSlotAddr psiEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP
                  rintro (h | h)
                  · rcases h with h | h <;> omega
                  · rcases h with h | h | h | h | h | ⟨h0, _⟩
                    · omega
                    · omega
                    · omega
                    · by_cases hlt : r.val < i
                      · have hm1 := Nat.mul_le_mul_right k (show r.val + 1 ≤ i by omega); rw [Nat.add_mul, Nat.one_mul] at hm1; have := c.isLt; omega
                      · have hm1 := Nat.mul_le_mul_right k (show i + 1 ≤ r.val by omega); rw [Nat.add_mul, Nat.one_mul] at hm1; omega
                    · omega
                    · exact absurd rfl h0)
              rw [h1, hB_mem r.val hrm c.val c.isLt]
              exact (congrFun (hoth_sr r.val r.isLt hri) c).symm
          · have hb0 : B0 r c = B_init r c := by dsimp only [B0, stateToMat]; rw [ite_eq_right hrm]
            exact hb0.symm.trans (congrFun (hoth_sr r.val r.isLt (by omega)) c).symm
      have hchol_sr : FPCholeskyInvTight B_sr MU0 D0 i 384 0 (136 / 100) G :=
        fsl_fpCholeskyInvTight_congr hchol (fun a ha => hoth_sr a (Nat.lt_trans ha hik) (Nat.ne_of_lt ha)) (by rw [hdet_sr]; exact hchol.hdet) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
      have hrowS_sr : ∀ r (hr : r ≤ i), rowSqS B_sr r (by omega) 0 ≤ S1 ^ 2 := fun r hr => by
        by_cases hri : r = i
        · subst hri; unfold rowSqS; rw [pow_zero, div_one]; exact hrowSq_sr.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 + r ≤ 65)) (by positivity)).trans hM_S1)
        · unfold rowSqS; rw [pow_zero, div_one, rowSqQ_eq_sum]
          have heq : ∑ c : Fin k, (B_sr ⟨r, by omega⟩ c : ℚ) ^ 2 = rowSqQ B0 r (by omega) := by rw [rowSqQ_eq_sum]; exact Finset.sum_congr rfl fun c _ => by rw [congrFun (hoth_sr r (by omega) hri) c]
          rw [heq]; have := hrowS r (by omega) (by omega); unfold rowSqS at this; rwa [pow_zero, div_one] at this
      have hG1_eq : ∀ j < i + 1, G1 i j = rowGram4 s_sr (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ 384 := fun j hj => by
        dsimp only [G1]; simp only [hik, show j < k by omega, ↓reduceDIte]; rw [stateToMat_gram_eq him (by omega) hm_k, hB_sr_eq]
      have hMU_sr : ∀ a < i, ∀ b < a, getS s_sr (muTriAddr sb a b) 7 = MU0 a b := fun a ha b hb => by
        by_cases hi0 : i = 0
        · subst hi0; exact absurd ha (Nat.not_lt_zero _)
        · obtain ⟨hme_sr, _⟩ := hs_i1 hi0; have ha_tri : a * (a - 1) / 2 + b < 2080 := by have := Nat.mul_le_mul (show a ≤ 64 by omega) (show a - 1 ≤ 63 by omega); omega
          exact getS_congr fun w hw => hme_sr.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
            unfold CholMod SizeRedMod muTriAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_MU OFF_R_ROW OFF_DIVTMP Step0.OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW
            rintro (h | h)
            · rcases h with h | h <;> omega
            · rcases h with h | h | h | h | h | ⟨h0, _⟩
              · omega
              · omega
              · omega
              · have : i * k < 65 * 65 := by have h1 := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at h1; omega
                omega
              · have := fsr_tri_lt (j := 0) ha hb; omega
              · exact absurd rfl h0)
      have hD_sr : ∀ a < i, getS s_sr (dEntryAddr sb a) 14 = D0 a := fun a ha => by
        by_cases hi0 : i = 0
        · subst hi0; exact absurd ha (Nat.not_lt_zero _)
        · obtain ⟨hme_sr, _⟩ := hs_i1 hi0
          exact getS_congr fun w hw => hme_sr.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
            unfold CholMod SizeRedMod dEntryAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_D OFF_R_ROW OFF_DIVTMP Step0.OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW
            rintro (h | h)
            · rcases h with h | h <;> omega
            · rcases h with h | h | h | h | h | ⟨h0, _⟩
              · omega
              · omega
              · omega
              · have : i * k < 65 * 65 := by have h1 := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at h1; omega
                omega
              · omega
              · exact absurd rfl h0)
      have hred1 := fp_cholesky_reduced_err_tight hchol_sr hik (by decide : 0 ≤ 384) (fun j hj => hred_sr j hj) (fpCholRShift G1 MU0 D0 i) (fpCholMUShift G1 MU0 D0 i)
        (fun j hj => by
          rw [fpCholRShift_eq G1 MU0 D0 i j,
              show G1 i j = gramMat B_sr ⟨i, hik⟩ ⟨j, by omega⟩ * (2 : Int) ^ 384 from fsr_gram_zero B_sr hik (by omega)]
          simp only [FP_P, Nat.sub_zero]) (fun _ _ => rfl)
      have hM1_one : ∀ j (hj : j < i), |(fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ 1 := fun j hj => by
        have htri := abs_add_le ((fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B_sr i j hik (by omega)) (gsMuQ B_sr i j hik (by omega)); rw [sub_add_cancel] at htri
        linarith only [htri, (hred1.1 j hj).2, hsm_G j hj, hred_sr j hj]
      have hM1_447 : ∀ j < i, -(2 ^ 447 : Int) ≤ fpCholMUShift G1 MU0 D0 i j ∧ fpCholMUShift G1 MU0 D0 i j < 2 ^ 447 := fun j hj => by
        have h1 := hM1_one j hj; rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at h1
        have h2 : |fpCholMUShift G1 MU0 D0 i j| ≤ (2 : Int) ^ 384 := by exact_mod_cast h1
        have h3 : (2 : Int) ^ 384 < (2 : Int) ^ 447 := pow_lt_pow_right₀ (by decide) (by decide)
        have := abs_le.mp h2; omega
      obtain ⟨hG1_fit, hT1_fit, hP1_fit, _⟩ := fpChol_all_fit_tight hchol_sr hik hk65 le_rfl (by decide : 0 ≤ 384) hS1_ge hS1_le hrowS_sr
        (fun l hl => by unfold gsSqS; rw [pow_zero, div_one]; exact (hgs_sr l (by omega) ▸ hgs_le l (by omega)).trans (by dsimp only [S1]; rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide : 213 ≤ 220)))
        G1 (fun j hj => by simp only [Nat.sub_zero]; exact fsr_gram_zero B_sr hik (by omega))
        (fun j hj => (hred1.1 j hj).1.trans (mul_le_of_le_one_left (gsSqS_pos B_sr hchol_sr.hdet (by omega) 0).le (by linarith only [hsm_G j hj])))
        (fun j hj => (hred1.1 j hj).2.trans (by linarith only [hsm_G j hj])) (fun j hj => (hM1_one j hj).trans (one_le_pow₀ (by norm_num)))
      refine ⟨hG1_eq, hMU_sr, hD_sr, hD0_pos, hG1_fit, hT1_fit, hP1_fit, hM1_447, fun s_end hme_end hMU_new hD_new => ?_⟩
      have hB_end_eq : stateToMat sb m B_init s_end = B_sr := by
        rw [← hB_sr_eq]; funext r c; dsimp only [stateToMat]; split_ifs with hrm
        · have hmul : r.val * k + c.val < 65 * 65 := by have h1 := Nat.mul_le_mul (show r.val + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at h1; have := c.isLt; omega
          exact getS_congr fun w hw => hme_end.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
            unfold CholMod StoreRowMod bEntryAddr muTriAddr dEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_D OFF_DIVTMP
            rintro (h | h)
            · rcases h with h | h <;> omega
            · rcases h with h | ⟨j, hj, h⟩ | h
              · omega
              · have : i * (i - 1) / 2 + j < 2080 := by have := Nat.mul_le_mul (show i ≤ 64 by omega) (show i - 1 ≤ 63 by omega); omega
                omega
              · omega)
        · rfl
      have hMU_old : ∀ a < i, ∀ b < a, getS s_end (muTriAddr sb a b) 7 = MU0 a b := fun a ha b hb => by
        have ha_tri : a * (a - 1) / 2 + b < 2080 := by have := Nat.mul_le_mul (show a ≤ 64 by omega) (show a - 1 ≤ 63 by omega); omega
        exact (getS_congr fun w hw => hme_end.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
          unfold CholMod StoreRowMod muTriAddr dEntryAddr OFF_MU OFF_R_ROW OFF_D OFF_DIVTMP
          rintro (h | h | ⟨j, _, h⟩ | h) <;> try omega
          · have := fsr_tri_lt (j := j) ha hb; omega)).trans (hMU_sr a ha b hb)
      have hD_old : ∀ a < i, getS s_end (dEntryAddr sb a) 14 = D0 a := fun a ha =>
        (getS_congr fun w hw => hme_end.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
          unfold CholMod StoreRowMod muTriAddr dEntryAddr OFF_R_ROW OFF_MU OFF_D OFF_DIVTMP
          rintro (h | h)
          · rcases h with h | h <;> omega
          · rcases h with h | ⟨j, hj, h⟩ | h
            · omega
            · have : i * (i - 1) / 2 + j < 2080 := by have := Nat.mul_le_mul (show i ≤ 64 by omega) (show i - 1 ≤ 63 by omega); omega
              omega
            · have : 112 * a + 8 * w < 112 * i := by have := Nat.mul_le_mul_left 112 (show a + 1 ≤ i by omega); omega
              omega)).trans (hD_sr a ha)
      have hD0_new : i = 0 → (getS s_end (dEntryAddr sb 0) 14 : ℚ) / (2 : ℚ) ^ 384 = gsSqS B_sr 0 (by omega) 0 := fun hi0 => by
        subst hi0; rw [hD_new, fpCholRShift_eq]; simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
        dsimp only [G1]; simp only [hik, ↓reduceDIte]
        have hgs0 : gsSqS B_sr 0 hik 0 = (gramMat B_sr ⟨0, hik⟩ ⟨0, hik⟩ : ℚ) := by
          unfold gsSqS; rw [pow_zero, div_one, ← gsR_self B_sr hchol_sr.hdet hik, gsR_eq_cholesky B_sr hik hik]; simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
        rw [hgs0, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_cancel_right₀ _ hP_pos.ne']
      have hDi_err : |(getS s_end (dEntryAddr sb i) 14 : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_sr i hik 0| ≤ (G i * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr i hik 0 := by
        by_cases hi0 : i = 0
        · subst hi0; rw [hD0_new rfl, sub_self, abs_zero]; exact mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hchol.hG_ge1 0]) (by positivity)) hP_pos.le) (gsSqS_pos B_sr hchol_sr.hdet hik 0).le
        · rw [hD_new]
          have hlov_i : gsSqS B_sr (i - 1) (by omega) 0 * G (i - 1) ≤ (136 / 100 : ℚ) * gsSqS B_sr i hik 0 * G i := by
            have h := hlov_all (i - 1) (by omega); unfold gsSqS at h ⊢; simp only [pow_zero, div_one] at h ⊢
            rw [hgs_sr (i - 1) (by omega), hgs_sr i (by omega)]; simpa only [show i - 1 + 1 = i by omega] using h
          calc _ ≤ (73 / 100 : ℚ) * (G (i - 1) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr (i - 1) (by omega) 0 := hred1.2.2 (by omega)
            _ = (73 / 100 : ℚ) * ((37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * (gsSqS B_sr (i - 1) (by omega) 0 * G (i - 1)) := by ring
            _ ≤ (73 / 100 : ℚ) * ((37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * ((136 / 100 : ℚ) * gsSqS B_sr i hik 0 * G i) := mul_le_mul_of_nonneg_left hlov_i (by positivity)
            _ = (73 / 100 * 136 / 100 : ℚ) * ((G i * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr i hik 0) := by ring
            _ ≤ 1 * ((G i * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr i hik 0) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hchol.hG_ge1 i]) (by positivity)) hP_pos.le) (gsSqS_pos B_sr hchol_sr.hdet hik 0).le)
            _ = _ := one_mul _
      have hchol_next : FPCholeskyInvTight B_sr (fun a b => getS s_end (muTriAddr sb a b) 7) (fun a => getS s_end (dEntryAddr sb a) 14) (i + 1) 384 0 (136 / 100) G :=
        { hi := by omega, hdet := hchol_sr.hdet, halpha_ge := by norm_num, halpha_le := by norm_num, hG_ge1 := hchol.hG_ge1, hG_le := hchol.hG_le, hG_big := hchol.hG_big
          hlow0 := fun _ => by unfold gsSqS; rw [pow_zero, div_one, hgs_sr 0 (by omega)]; have := hlow_all (by omega); unfold gsSqS at this; rwa [pow_zero, div_one] at this
          hD0_exact := fun _ => by
            by_cases hi0 : i = 0
            · exact hD0_new hi0
            · rw [hD_old 0 (by omega)]; exact hchol_sr.hD0_exact (by omega)
          hmu := fun a b ha hb => by
            by_cases hai : a < i
            · exact hchol_sr.hmu a b hai hb
            · have heq : a = i := by omega
              subst heq; exact hred_sr b hb
          hlov := fun a ha => by unfold gsSqS; simp only [pow_zero, div_one]; rw [hgs_sr a (by omega), hgs_sr (a + 1) (by omega)]; have := hlov_all a (by omega); unfold gsSqS at this; simpa only [pow_zero, div_one] using this
          hD_err := fun a ha => by
            by_cases hai : a < i
            · rw [hD_old a hai]; exact hchol_sr.hD_err a hai
            · have heq : a = i := by omega
              subst heq; exact hDi_err
          hMU_err := fun a b ha hb => by
            by_cases hai : a < i
            · rw [hMU_old a hai b hb]; exact hchol_sr.hMU_err a b hai hb
            · have heq : a = i := by omega
              subst heq; rw [hMU_new b hb]; exact (hred1.1 b hb).2
          hMU0_err := fun a ha ha0 => by
            by_cases hai : a < i
            · rw [hMU_old a hai 0 ha0]; exact hchol_sr.hMU0_err a hai ha0
            · have heq : a = i := by omega
              subst heq; rw [hMU_new 0 ha0]; exact hred1.2.1 ha0 }
      dsimp only [SizeRedRngInvS8]; rw [hB_end_eq]
      refine ⟨by omega, by omega, sameRowLat_trans hlat_sr hlat, hdet_sr.trans hdet_eq,
        fun r hr hoth => (hoth_sr r hr (by omega)).trans (hfix r hr (by omega)), fun r hr c hc => ?_,
        fun l hl => (hgs_sr l hl).symm ▸ hgs_le l hl,
        fun r hr hrk => by
          by_cases hri : r = i
          · subst hri; exact hrowS_sr r le_rfl
          · unfold rowSqS; rw [pow_zero, div_one, rowSqQ_eq_sum]
            have heq : ∑ c : Fin k, (B_sr ⟨r, hrk⟩ c : ℚ) ^ 2 = rowSqQ B0 r hrk := by rw [rowSqQ_eq_sum]; exact Finset.sum_congr rfl fun c _ => by rw [congrFun (hoth_sr r hrk hri) c]
            rw [heq]; have := hrowS r hr hrk; unfold rowSqS at this; rwa [pow_zero, div_one] at this,
        fun r hr hrk c => by
          by_cases hri : r = i
          · subst hri; exact h156_sr c
          · rw [congrFun (hoth_sr r hrk hri) c]; exact hB156 r hr hrk c,
        fun hhi0 => by unfold gsSqS; rw [pow_zero, div_one, hgs_sr 0 (by omega)]; have := hlow_all hhi0; unfold gsSqS at this; rwa [pow_zero, div_one] at this,
        fun a ha => by unfold gsSqS; simp only [pow_zero, div_one]; rw [hgs_sr a (by omega), hgs_sr (a + 1) (by omega)]; have := hlov_all a ha; unfold gsSqS at this; simpa only [pow_zero, div_one] using this,
        fun r hr hri1 => by
          by_cases hri : r < i
          · rw [hoth_sr r hr (Nat.ne_of_lt hri)]; exact hspan r hr hri
          · have heq : r = i := by omega
            subst heq; obtain ⟨c, hc0, hc⟩ := hspan_sr
            have hd_ex : ∀ j : Fin k, j.val ≤ r → ∃ d : Fin k → Int, (∀ t : Fin k, j.val < t.val → d t = 0) ∧ ∀ col : Fin k, B0 j col = ∑ t : Fin k, d t * B_init t col := fun j hj =>
              if hji : j.val < r then hspan j.val j.isLt hji
              else ⟨fun t => if t = j then 1 else 0, fun t ht => ite_eq_right (fun h => by subst h; omega), fun col => by
                rw [congrFun (hfix j.val j.isLt (Or.inr (by omega))) col, Finset.sum_eq_single j]
                · simp only [↓reduceIte, one_mul]
                · intro t _ hne; dsimp only; rw [ite_eq_right hne, zero_mul]
                · intro h; exact absurd (Finset.mem_univ j) h⟩
            let d : Fin k → Fin k → Int := fun j => if hj : j.val ≤ r then Classical.choose (hd_ex j hj) else fun _ => 0
            refine ⟨fun t => ∑ j : Fin k, c j * d j t, fun t ht => Finset.sum_eq_zero fun j _ => ?_, fun col => ?_⟩
            · by_cases hj : j.val ≤ r
              · rw [show d j t = 0 from by dsimp only [d]; rw [dite_eq_left hj]; exact (Classical.choose_spec (hd_ex j hj)).1 t (by omega), mul_zero]
              · rw [hc0 j (by omega), zero_mul]
            · rw [hc col]
              calc ∑ j : Fin k, c j * B0 j col = ∑ j : Fin k, c j * ∑ t : Fin k, d j t * B_init t col := Finset.sum_congr rfl fun j _ => by
                    by_cases hj : j.val ≤ r
                    · rw [show d j = Classical.choose (hd_ex j hj) from by dsimp only [d]; rw [dite_eq_left hj], ← (Classical.choose_spec (hd_ex j hj)).2 col]
                    · rw [hc0 j (by omega), zero_mul, zero_mul]
                _ = ∑ t : Fin k, (∑ j : Fin k, c j * d j t) * B_init t col := by simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm,
        hchol_next⟩
      have hmul : r * k + c < 65 * 65 := by have h1 := Nat.mul_le_mul (show r + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at h1; omega
      exact (getS_congr fun w hw => hme_end.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
        unfold CholMod StoreRowMod bEntryAddr muTriAddr dEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_D OFF_DIVTMP
        rintro (h | h)
        · rcases h with h | h <;> omega
        · rcases h with h | ⟨j, hj, h⟩ | h
          · omega
          · have : i * (i - 1) / 2 + j < 2080 := by have := Nat.mul_le_mul (show i ≤ 64 by omega) (show i - 1 ≤ 63 by omega); omega
            omega
          · omega)).trans (by have := congrFun (congrFun hB_sr_eq ⟨r, by omega⟩) ⟨c, hc⟩; dsimp only [stateToMat] at this; rw [ite_eq_left hr] at this; exact this) }
  have hInv0_st : ∀ s1, MemExcept s0 s1 (fun a => InRange a (sb + OFF_S0_STK + 256) (sb + OFF_S0_STK + 312)) → C.Inv lo s1 := fun s1 hme => by
    have hB : stateToMat sb m B_init s1 = stateToMat sb m B_init s0 := by
      funext r c; dsimp only [stateToMat]; split_ifs with hrm
      · have hmul : r.val * k + c.val < 65 * 65 := by have h1 := Nat.mul_le_mul (show r.val + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at h1; have := c.isLt; omega
        exact getS_congr fun w hw => hme.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by unfold InRange bEntryAddr Step0.OFF_PB0 OFF_S0_STK; omega)
      · rfl
    have hM : ∀ a < lo, ∀ b < a, getS s1 (muTriAddr sb a b) 7 = getS s0 (muTriAddr sb a b) 7 := fun a ha b hb => by
      have htri : a * (a - 1) / 2 + b < 2080 := by have := Nat.mul_le_mul (show a ≤ 64 by omega) (show a - 1 ≤ 63 by omega); omega
      exact getS_congr fun w hw => hme.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by unfold InRange muTriAddr OFF_MU OFF_S0_STK; omega)
    have hD : ∀ a < lo, getS s1 (dEntryAddr sb a) 14 = getS s0 (dEntryAddr sb a) 14 := fun a ha =>
      getS_congr fun w hw => hme.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by unfold InRange dEntryAddr OFF_D OFF_S0_STK; omega)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hInv0
    dsimp only [C, SizeRedRngInvS8]; rw [hB]
    exact ⟨h1, h2, h3, h4, h5, fun r hr c hc => by
        have hmul : r * k + c < 65 * 65 := by have h1' := Nat.mul_le_mul (show r + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at h1'; omega
        exact (getS_congr fun w hw => hme.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by unfold InRange bEntryAddr Step0.OFF_PB0 OFF_S0_STK; omega)).trans (h6 r hr c hc),
      h7, h8, h9, h10, h11, h12, fsl_fpCholeskyInvTight_congr h13 (fun _ _ => rfl) h13.hdet hM hD⟩
  exact fpSizeRedRng_spec hslice hL hmy mem hk1 hk65 hlo_hi (by omega) hret C hInv0_st hpc hra hx10 hx11 hx12 hx13

-- =====================================================================
-- Section 5: Wide `fpRTop` Bounds (`G k ≤ 2^80`, `gsSqQ ∈ [2^-100, 2^213]`)
-- =====================================================================

/-- Wide primal `√(fpRTop / D)` bound from a rational bound on `gsSqQ(a) / gsSqQ(a+r)`. -/
theorem step0_sqrt_rtop_wide {k a q r : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ} {bound : ℝ}
    (hq1 : 1 ≤ q) (hq28 : q ≤ 28) (hr : r < q) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 80)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213)
    (hgs_lb : ∀ j (hj : j < q), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ B (a + j) (by omega))
    (hbd_nn : 0 ≤ bound)
    (hrat : (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) *
      ((gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ)) ≤ bound ^ 2) :
    Real.sqrt (fpRTop 384 D a q / (D (a + r) : ℝ)) ≤ bound := by
  have hDb := step0_D_bounds_wide haq hk65 hchol hG_le hgs_le hgs_lb
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hPQ_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  have heps := step0_eps8_wide_le hk65 hG_le
  have hDerr : ∀ j (hj : j < q), |(D (a + j) : ℝ) / (2 : ℝ) ^ 384 - (gsSqQ B (a + j) (by omega) : ℝ)| ≤
      (1 / (2 : ℝ) ^ 170) * (gsSqQ B (a + j) (by omega) : ℝ) := fun j hj => by
    have h1 := hchol.hD_err (a + j) (by omega); simp only [gsSqS_zero] at h1
    have hmul := mul_le_mul (hchol.hG_le (a + j) (by omega))
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : a + j ≤ k))
      (by positivity) (by linarith only [hchol.hG_ge1 k])
    have hQ := h1.trans (mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hmul hPQ_pos.le).trans heps) (bStar_props B hchol.hdet (a + j) (by omega)).2.1.le)
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hQ
  have hDa_pos : (0 : ℝ) < (D a : ℝ) := by have := (hDb 0 (by omega)).1; rw [Nat.add_zero] at this; exact_mod_cast this
  have hDr_pos : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast (hDb r hr).1
  have hDa_268 : (2 : ℝ) ^ 268 ≤ (D a : ℝ) := by have := (hDb 0 (by omega)).2.2.1; rw [Nat.add_zero] at this; exact_mod_cast this
  have hDj_598 : ∀ j < q, (D (a + j) : ℝ) < (2 : ℝ) ^ 598 := fun j hj => by exact_mod_cast (hDb j hj).2.1
  have hrem0 : (fpRem0 (D a) : ℝ) ≤ (1001 / 1000 : ℝ) * (D a : ℝ) + 1 := by
    unfold fpRem0
    have h1 : (1001 * D a) / 1000 * 1000 ≤ 1001 * D a := by
      have := Int.ediv_mul_le (1001 * D a) (by decide : (1000 : Int) ≠ 0); omega
    have h1R : (((1001 * D a) / 1000 : Int) : ℝ) * 1000 ≤ 1001 * (D a : ℝ) := by exact_mod_cast h1
    push_cast; linarith only [h1R]
  have h1_da : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ 268) * (D a : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact hDa_268
  have hdj_da : ∀ j < q, (D (a + j) : ℝ) / (2 : ℝ) ^ 384 ≤ (1 / (2 : ℝ) ^ 54) * (D a : ℝ) := fun j hj => by
    rw [div_le_iff₀ hP_pos]
    calc (D (a + j) : ℝ) ≤ (2 : ℝ) ^ 598 := (hDj_598 j hj).le
      _ = (1 / (2 : ℝ) ^ 54) * (2 : ℝ) ^ 268 * (2 : ℝ) ^ 384 := by rw [show (2 : ℝ) ^ 384 = (2 : ℝ) ^ 54 * (2 : ℝ) ^ 330 by rw [← pow_add], show (2 : ℝ) ^ 598 = (2 : ℝ) ^ 268 * (2 : ℝ) ^ 330 by rw [← pow_add]]; field_simp
      _ ≤ (1 / (2 : ℝ) ^ 54) * (D a : ℝ) * (2 : ℝ) ^ 384 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDa_268 (by positivity)) hP_pos.le
  have hsum : ∑ j ∈ Finset.range q, fpDelta 384 (D (a + j)) ≤ (28 : ℝ) * ((1 / (2 : ℝ) ^ 54 + 1 / (2 : ℝ) ^ 268) * (D a : ℝ)) := by
    calc _ ≤ ∑ _j ∈ Finset.range q, ((1 / (2 : ℝ) ^ 54 + 1 / (2 : ℝ) ^ 268) * (D a : ℝ)) :=
          Finset.sum_le_sum fun j hj => by unfold fpDelta; linarith only [hdj_da j (Finset.mem_range.mp hj), h1_da]
      _ = (q : ℝ) * ((1 / (2 : ℝ) ^ 54 + 1 / (2 : ℝ) ^ 268) * (D a : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (28 : ℝ) * ((1 / (2 : ℝ) ^ 54 + 1 / (2 : ℝ) ^ 268) * (D a : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hq28) (by positivity)
  have hRtop : fpRTop 384 D a q ≤ (1001001 / 1000000 : ℝ) * (D a : ℝ) := by
    unfold fpRTop fpPadRem
    have htiny : (1 : ℝ) / (2 : ℝ) ^ 268 + 28 * (1 / (2 : ℝ) ^ 54 + 1 / (2 : ℝ) ^ 268) ≤ 1 / 1000000 := by
      have h268 : (1 : ℝ) / (2 : ℝ) ^ 268 ≤ 1 / (2 : ℝ) ^ 54 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
      have h54 : (57 : ℝ) * (1 / (2 : ℝ) ^ 54) ≤ 1 / 1000000 := by norm_num
      linarith only [h268, h54]
    linarith only [hrem0, h1_da, hsum, mul_le_mul_of_nonneg_right htiny hDa_pos.le]
  have hD_rat : (D a : ℝ) / (D (a + r) : ℝ) ≤ (1000001 / 1000000 : ℝ) * ((gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ)) := by
    have h0 := abs_le.mp (by simpa only [Nat.add_zero] using hDerr 0 (by omega))
    have hr' := abs_le.mp (hDerr r hr)
    have hgs0 : (0 : ℝ) < (gsSqQ B a (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet a (by omega)).2.1
    have hgsr : (0 : ℝ) < (gsSqQ B (a + r) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + r) (by omega)).2.1
    have hDa_le : (D a : ℝ) ≤ (1 + 1 / (2 : ℝ) ^ 170) * (gsSqQ B a (by omega) : ℝ) * (2 : ℝ) ^ 384 := by rw [← div_le_iff₀ hP_pos]; linarith only [h0.2]
    have hDr_ge : (1 - 1 / (2 : ℝ) ^ 170) * (gsSqQ B (a + r) (by omega) : ℝ) * (2 : ℝ) ^ 384 ≤ (D (a + r) : ℝ) := by rw [← le_div_iff₀ hP_pos]; linarith only [hr'.1]
    have hfac : (1 + 1 / (2 : ℝ) ^ 170 : ℝ) ≤ (1000001 / 1000000) * (1 - 1 / (2 : ℝ) ^ 170) := by norm_num
    rw [div_le_iff₀ hDr_pos]
    calc (D a : ℝ) ≤ (1 + 1 / (2 : ℝ) ^ 170) * (gsSqQ B a (by omega) : ℝ) * (2 : ℝ) ^ 384 := hDa_le
      _ ≤ (1000001 / 1000000) * (1 - 1 / (2 : ℝ) ^ 170) * (gsSqQ B a (by omega) : ℝ) * (2 : ℝ) ^ 384 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hgs0.le) hP_pos.le
      _ = (1000001 / 1000000) * ((gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ)) * ((1 - 1 / (2 : ℝ) ^ 170) * (gsSqQ B (a + r) (by omega) : ℝ) * (2 : ℝ) ^ 384) := by field_simp [hgsr.ne']
      _ ≤ (1000001 / 1000000) * ((gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ)) * (D (a + r) : ℝ) := mul_le_mul_of_nonneg_left hDr_ge (by positivity)
  have hsq : fpRTop 384 D a q / (D (a + r) : ℝ) ≤ bound ^ 2 :=
    ((div_le_div_of_nonneg_right hRtop hDr_pos.le).trans_eq (mul_div_assoc _ _ _)).trans
      ((mul_le_mul_of_nonneg_left hD_rat (by norm_num)).trans (by rw [← mul_assoc]; exact hrat))
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hbd_nn)

/-- Wide dual `√(fpRTop / fpDualD)` bound from a rational bound on `gsSqQ(a+q-1-r) / gsSqQ(a+q-1)`. -/
theorem step0_sqrt_dualRTop_wide {k a q r : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ} {bound : ℝ}
    (hq2 : 2 ≤ q) (hq28 : q ≤ 28) (hr : r < q) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 80)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213)
    (hgs_lb : ∀ j (hj : j < q), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ B (a + j) (by omega))
    (hgs_rl : gsSqQ B (a + (q - 1 - r)) (by omega) ≤ (2 : ℚ) ^ 13 * gsSqQ B (a + (q - 1)) (by omega))
    (hbd_nn : 0 ≤ bound)
    (hrat : (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) *
      ((gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ)) ≤ bound ^ 2) :
    Real.sqrt (fpRTop 384 (fpDualD 384 q D a) 0 q / (fpDualD 384 q D a r : ℝ)) ≤ bound := by
  have hDb := step0_D_bounds_wide haq hk65 hchol hG_le hgs_le hgs_lb
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hPQ_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  have hP2_pos : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
  have heps := step0_eps8_wide_le hk65 hG_le
  have hDerr : ∀ j (hj : j < q), |(D (a + j) : ℝ) / (2 : ℝ) ^ 384 - (gsSqQ B (a + j) (by omega) : ℝ)| ≤
      (1 / (2 : ℝ) ^ 170) * (gsSqQ B (a + j) (by omega) : ℝ) := fun j hj => by
    have h1 := hchol.hD_err (a + j) (by omega); simp only [gsSqS_zero] at h1
    have hmul := mul_le_mul (hchol.hG_le (a + j) (by omega))
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : a + j ≤ k))
      (by positivity) (by linarith only [hchol.hG_ge1 k])
    have hQ := h1.trans (mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hmul hPQ_pos.le).trans heps) (bStar_props B hchol.hdet (a + j) (by omega)).2.1.le)
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hQ
  have hD0_eq : (fpDualD 384 q D a 0 : ℝ) = (2 : ℝ) ^ 384 := by
    unfold fpDualD; simp only [Nat.sub_zero]
    rw [Int.mul_ediv_cancel_left _ (hDb (q - 1) (by omega)).1.ne', Int.cast_pow, Int.cast_ofNat]
  have hDD_ub : ∀ j < q, (fpDualD 384 q D a j : ℝ) < (2 : ℝ) ^ 714 := fun j hj => by
    unfold fpDualD
    have hden_p := (hDb (q - 1 - j) (by omega)).1
    have hq_le : (D (a + (q - 1)) * (2 : Int) ^ 384) / D (a + (q - 1 - j)) < (2 : Int) ^ 714 := by
      rw [Int.ediv_lt_iff_lt_mul hden_p]
      have hQ : ((D (a + (q - 1)) * (2 : Int) ^ 384 : Int) : ℚ) < (((2 : Int) ^ 714 * D (a + (q - 1 - j)) : Int) : ℚ) := by
        rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_ofNat]
        calc (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ 384
            < (2 : ℚ) ^ 598 * (2 : ℚ) ^ 384 := mul_lt_mul_of_pos_right (hDb (q - 1) (by omega)).2.1 (by positivity)
          _ = (2 : ℚ) ^ 714 * (2 : ℚ) ^ 268 := by rw [← pow_add, ← pow_add]
          _ ≤ (2 : ℚ) ^ 714 * (D (a + (q - 1 - j)) : ℚ) := mul_le_mul_of_nonneg_left (hDb (q - 1 - j) (by omega)).2.2.1 (by positivity)
      exact Int.cast_lt.mp hQ
    have hR := Int.cast_lt (R := ℝ).mpr hq_le; rwa [Int.cast_pow, Int.cast_ofNat] at hR
  have hrem0 : (fpRem0 (fpDualD 384 q D a 0) : ℝ) ≤ (1001 / 1000 : ℝ) * (2 : ℝ) ^ 384 + 1 := by
    unfold fpRem0
    have h1 : (1001 * fpDualD 384 q D a 0) / 1000 * 1000 ≤ 1001 * fpDualD 384 q D a 0 := by
      have := Int.ediv_mul_le (1001 * fpDualD 384 q D a 0) (by decide : (1000 : Int) ≠ 0); omega
    have h1R : (((1001 * fpDualD 384 q D a 0) / 1000 : Int) : ℝ) * 1000 ≤ 1001 * (fpDualD 384 q D a 0 : ℝ) := by exact_mod_cast h1
    rw [hD0_eq] at h1R; push_cast; linarith only [h1R]
  have h1_P : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ 384) * (2 : ℝ) ^ 384 := by rw [one_div_mul_cancel hP_pos.ne']
  have hsum : ∑ j ∈ Finset.range q, fpDelta 384 (fpDualD 384 q D a (0 + j)) ≤ (28 : ℝ) * ((1 / (2 : ℝ) ^ 54 + 1 / (2 : ℝ) ^ 384) * (2 : ℝ) ^ 384) := by
    calc _ ≤ ∑ _j ∈ Finset.range q, ((1 / (2 : ℝ) ^ 54 + 1 / (2 : ℝ) ^ 384) * (2 : ℝ) ^ 384) :=
          Finset.sum_le_sum fun j hj => by
            unfold fpDelta; rw [Nat.zero_add]
            have h1 : (fpDualD 384 q D a j : ℝ) / (2 : ℝ) ^ 384 ≤ (1 / (2 : ℝ) ^ 54) * (2 : ℝ) ^ 384 := by
              rw [div_le_iff₀ hP_pos]
              exact (hDD_ub j (Finset.mem_range.mp hj)).le.trans_eq (by
                rw [show (2 : ℝ) ^ 714 = (2 : ℝ) ^ 330 * (2 : ℝ) ^ 384 by rw [← pow_add],
                    show (2 : ℝ) ^ 384 = (2 : ℝ) ^ 54 * (2 : ℝ) ^ 330 by rw [← pow_add]]; field_simp)
            linarith only [h1, h1_P]
      _ = (q : ℝ) * ((1 / (2 : ℝ) ^ 54 + 1 / (2 : ℝ) ^ 384) * (2 : ℝ) ^ 384) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (28 : ℝ) * ((1 / (2 : ℝ) ^ 54 + 1 / (2 : ℝ) ^ 384) * (2 : ℝ) ^ 384) := mul_le_mul_of_nonneg_right (by exact_mod_cast hq28) (by positivity)
  have hRtop : fpRTop 384 (fpDualD 384 q D a) 0 q ≤ (1001001 / 1000000 : ℝ) * (2 : ℝ) ^ 384 := by
    unfold fpRTop fpPadRem
    have htiny : (1 : ℝ) / (2 : ℝ) ^ 384 + 28 * (1 / (2 : ℝ) ^ 54 + 1 / (2 : ℝ) ^ 384) ≤ 1 / 1000000 := by
      have h384 : (1 : ℝ) / (2 : ℝ) ^ 384 ≤ 1 / (2 : ℝ) ^ 54 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
      have h54 : (57 : ℝ) * (1 / (2 : ℝ) ^ 54) ≤ 1 / 1000000 := by norm_num
      linarith only [h384, h54]
    have hmul := mul_le_mul_of_nonneg_right htiny hP_pos.le
    calc (fpRem0 (fpDualD 384 q D a 0) : ℝ) + ∑ j ∈ Finset.range q, fpDelta 384 (fpDualD 384 q D a (0 + j))
        ≤ ((1001 / 1000 : ℝ) * (2 : ℝ) ^ 384 + (1 / (2 : ℝ) ^ 384) * (2 : ℝ) ^ 384) +
            (28 : ℝ) * ((1 / (2 : ℝ) ^ 54 + 1 / (2 : ℝ) ^ 384) * (2 : ℝ) ^ 384) :=
          add_le_add (hrem0.trans (add_le_add le_rfl h1_P)) hsum
      _ = (1001 / 1000 : ℝ) * (2 : ℝ) ^ 384 + (1 / (2 : ℝ) ^ 384 + 28 * (1 / (2 : ℝ) ^ 54 + 1 / (2 : ℝ) ^ 384)) * (2 : ℝ) ^ 384 := by ring
      _ ≤ (1001 / 1000 : ℝ) * (2 : ℝ) ^ 384 + (1 / 1000000 : ℝ) * (2 : ℝ) ^ 384 := add_le_add le_rfl hmul
      _ = (1001001 / 1000000 : ℝ) * (2 : ℝ) ^ 384 := by ring
  set r' := q - 1 - r
  have hgs_q : (0 : ℝ) < (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + (q - 1)) (by omega)).2.1
  have hgs_r' : (0 : ℝ) < (gsSqQ B (a + r') (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + r') (by omega)).2.1
  have hDq_p : (0 : ℝ) < (D (a + (q - 1)) : ℝ) := by exact_mod_cast (hDb (q - 1) (by omega)).1
  have hDr'_p : (0 : ℝ) < (D (a + r') : ℝ) := by exact_mod_cast (hDb r' (by omega)).1
  have hDq_ge : (1 - 1 / (2 : ℝ) ^ 170) * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) * (2 : ℝ) ^ 384 ≤ (D (a + (q - 1)) : ℝ) := by
    rw [← le_div_iff₀ hP_pos]; linarith only [(abs_le.mp (hDerr (q - 1) (by omega))).1]
  have hDr'_le : (D (a + r') : ℝ) ≤ (1 + 1 / (2 : ℝ) ^ 170) * (gsSqQ B (a + r') (by omega) : ℝ) * (2 : ℝ) ^ 384 := by
    rw [← div_le_iff₀ hP_pos]; linarith only [(abs_le.mp (hDerr r' (by omega))).2]
  have hfrac_ge : (2 : ℝ) ^ 370 ≤ (D (a + (q - 1)) : ℝ) * (2 : ℝ) ^ 384 / (D (a + r') : ℝ) := by
    have hrlR : (gsSqQ B (a + r') (by omega) : ℝ) ≤ (2 : ℝ) ^ 13 * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := by exact_mod_cast hgs_rl
    rw [le_div_iff₀ hDr'_p]
    have h1 : (2 : ℝ) ^ 370 * (1 + 1 / (2 : ℝ) ^ 170) * (2 : ℝ) ^ 13 ≤ (1 - 1 / (2 : ℝ) ^ 170) * (2 : ℝ) ^ 384 := by
      rw [show (2 : ℝ) ^ 384 = (2 : ℝ) ^ 370 * (2 : ℝ) ^ 14 by rw [← pow_add]]
      have h14 : (1 + 1 / (2 : ℝ) ^ 170 : ℝ) * (2 : ℝ) ^ 13 ≤ (1 - 1 / (2 : ℝ) ^ 170) * (2 : ℝ) ^ 14 := by norm_num
      have hm := mul_le_mul_of_nonneg_left h14 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 370)
      calc (2 : ℝ) ^ 370 * (1 + 1 / (2 : ℝ) ^ 170) * (2 : ℝ) ^ 13
          = (2 : ℝ) ^ 370 * ((1 + 1 / (2 : ℝ) ^ 170) * (2 : ℝ) ^ 13) := by ring
        _ ≤ (2 : ℝ) ^ 370 * ((1 - 1 / (2 : ℝ) ^ 170) * (2 : ℝ) ^ 14) := hm
        _ = (1 - 1 / (2 : ℝ) ^ 170) * ((2 : ℝ) ^ 370 * (2 : ℝ) ^ 14) := by ring
    calc (2 : ℝ) ^ 370 * (D (a + r') : ℝ)
        ≤ (2 : ℝ) ^ 370 * ((1 + 1 / (2 : ℝ) ^ 170) * ((2 : ℝ) ^ 13 * (gsSqQ B (a + (q - 1)) (by omega) : ℝ)) * (2 : ℝ) ^ 384) :=
          mul_le_mul_of_nonneg_left (hDr'_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrlR (by norm_num)) hP_pos.le)) (by positivity)
      _ = ((2 : ℝ) ^ 370 * (1 + 1 / (2 : ℝ) ^ 170) * (2 : ℝ) ^ 13) * ((gsSqQ B (a + (q - 1)) (by omega) : ℝ) * (2 : ℝ) ^ 384) := by ring
      _ ≤ ((1 - 1 / (2 : ℝ) ^ 170) * (2 : ℝ) ^ 384) * ((gsSqQ B (a + (q - 1)) (by omega) : ℝ) * (2 : ℝ) ^ 384) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((1 - 1 / (2 : ℝ) ^ 170) * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) * (2 : ℝ) ^ 384) * (2 : ℝ) ^ 384 := by ring
      _ ≤ (D (a + (q - 1)) : ℝ) * (2 : ℝ) ^ 384 := mul_le_mul_of_nonneg_right hDq_ge hP_pos.le
  have hDDr_ge : (1 - 1 / (2 : ℝ) ^ 170) * ((D (a + (q - 1)) : ℝ) * (2 : ℝ) ^ 384 / (D (a + r') : ℝ)) ≤ (fpDualD 384 q D a r : ℝ) := by
    unfold fpDualD
    set num := D (a + (q - 1)) * (2 : Int) ^ 384; set den := D (a + r')
    have hcast : (num : ℝ) = (den : ℝ) * ((num / den : Int) : ℝ) + ((num % den : Int) : ℝ) := by exact_mod_cast (Int.mul_ediv_add_emod num den).symm
    have hrem_lt : ((num % den : Int) : ℝ) < (den : ℝ) := by exact_mod_cast Int.emod_lt_of_pos num (hDb r' (by omega)).1
    have hge_m1 : (D (a + (q - 1)) : ℝ) * (2 : ℝ) ^ 384 / (D (a + r') : ℝ) - 1 < ((num / den : Int) : ℝ) := by
      have hnumR : (num : ℝ) = (D (a + (q - 1)) : ℝ) * (2 : ℝ) ^ 384 := by dsimp only [num]; rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      rw [← hnumR, sub_lt_iff_lt_add, div_lt_iff₀ hDr'_p]; linarith only [hcast, hrem_lt]
    have h1_le : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ 170) * ((D (a + (q - 1)) : ℝ) * (2 : ℝ) ^ 384 / (D (a + r') : ℝ)) := by
      have h170 : (2 : ℝ) ^ 170 ≤ (2 : ℝ) ^ 370 := pow_le_pow_right₀ (by norm_num) (by decide)
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact h170.trans hfrac_ge
    linarith only [hge_m1, h1_le]
  have hDDr_pos : (0 : ℝ) < (fpDualD 384 q D a r : ℝ) := lt_of_lt_of_le (by positivity) hDDr_ge
  have hrat_D : (2 : ℝ) ^ 384 / (fpDualD 384 q D a r : ℝ) ≤ (1000001 / 1000000 : ℝ) * ((gsSqQ B (a + r') (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ)) := by
    have hfac : (1 + 1 / (2 : ℝ) ^ 170 : ℝ) ≤ (1000001 / 1000000) * ((1 - 1 / (2 : ℝ) ^ 170) ^ 2) := by norm_num
    rw [div_le_iff₀ hDDr_pos]
    calc (2 : ℝ) ^ 384 = ((D (a + r') : ℝ) / (D (a + (q - 1)) : ℝ)) * ((D (a + (q - 1)) : ℝ) * (2 : ℝ) ^ 384 / (D (a + r') : ℝ)) := by field_simp [hDq_p.ne', hDr'_p.ne']
      _ ≤ (((1 + 1 / (2 : ℝ) ^ 170) * (gsSqQ B (a + r') (by omega) : ℝ)) / ((1 - 1 / (2 : ℝ) ^ 170) * (gsSqQ B (a + (q - 1)) (by omega) : ℝ))) * ((D (a + (q - 1)) : ℝ) * (2 : ℝ) ^ 384 / (D (a + r') : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_div_iff₀ hDq_p (by positivity)]
            have hm := mul_le_mul hDr'_le hDq_ge (by positivity) (by positivity)
            have hcancel : (D (a + r') : ℝ) * ((1 - 1 / (2 : ℝ) ^ 170) * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) * (2 : ℝ) ^ 384) ≤
                ((1 + 1 / (2 : ℝ) ^ 170) * (gsSqQ B (a + r') (by omega) : ℝ) * (2 : ℝ) ^ 384) * (D (a + (q - 1)) : ℝ) := by
              exact mul_le_mul hDr'_le hDq_ge (by positivity) (by positivity)
            exact le_of_mul_le_mul_right (by linarith only [hcancel]) hP_pos
      _ ≤ (1000001 / 1000000 : ℝ) * ((gsSqQ B (a + r') (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ)) *
            ((1 - 1 / (2 : ℝ) ^ 170) * ((D (a + (q - 1)) : ℝ) * (2 : ℝ) ^ 384 / (D (a + r') : ℝ))) := by
            have hfac_div : (1 + 1 / (2 : ℝ) ^ 170) / (1 - 1 / (2 : ℝ) ^ 170) ≤ (1000001 / 1000000 : ℝ) * (1 - 1 / (2 : ℝ) ^ 170) := by
              rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / (2 : ℝ) ^ 170)]; linarith only [hfac]
            have hstep : ((1 + 1 / (2 : ℝ) ^ 170) * (gsSqQ B (a + r') (by omega) : ℝ)) / ((1 - 1 / (2 : ℝ) ^ 170) * (gsSqQ B (a + (q - 1)) (by omega) : ℝ)) ≤
                (1000001 / 1000000 : ℝ) * (1 - 1 / (2 : ℝ) ^ 170) * ((gsSqQ B (a + r') (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ)) := by
              rw [show ((1 + 1 / (2 : ℝ) ^ 170) * (gsSqQ B (a + r') (by omega) : ℝ)) / ((1 - 1 / (2 : ℝ) ^ 170) * (gsSqQ B (a + (q - 1)) (by omega) : ℝ)) =
                  ((1 + 1 / (2 : ℝ) ^ 170) / (1 - 1 / (2 : ℝ) ^ 170)) * ((gsSqQ B (a + r') (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ)) by ring]
              exact mul_le_mul_of_nonneg_right hfac_div (div_nonneg hgs_r'.le hgs_q.le)
            exact (mul_le_mul_of_nonneg_right hstep (by positivity)).trans_eq (by ring)
      _ ≤ (1000001 / 1000000 : ℝ) * ((gsSqQ B (a + r') (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ)) * (fpDualD 384 q D a r : ℝ) :=
            mul_le_mul_of_nonneg_left hDDr_ge (by positivity)
  have hsq : fpRTop 384 (fpDualD 384 q D a) 0 q / (fpDualD 384 q D a r : ℝ) ≤ bound ^ 2 :=
    ((div_le_div_of_nonneg_right hRtop hDDr_pos.le).trans_eq (mul_div_assoc _ _ _)).trans
      ((mul_le_mul_of_nonneg_left hrat_D (by norm_num)).trans (by rw [← mul_assoc]; exact hrat))
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hbd_nn)

end Submission.Tower
