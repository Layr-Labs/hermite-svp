import Submission.Tower.FullStep0UVec16

/-!
# Tight Step 0 `UVec-DBKZ(16, T = 2)` Top-Level Engines (`FullStep0UVec16Top`)

Exports `step0_uvec16Dual_tight` (`eLast ≤ 155`) and `step0_uvec16Primal_tight` (`eLast ≤ 117`,
also exporting the `0.99-LLL` witness `B_lll` with `gsSqQ Bf a ≤ (1002/1000) * gsSqQ B_lll a`),
supporting arbitrary `G : Nat → ℚ` with `G k ≤ 2^73` and constant on `[a, k]`, `CY_UVEC16 = 2 * 10^20`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators
open Real
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.AnthropicLattice.FPDBKZ HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0 Submission.Step0.UVecDim65Cert

-- =====================================================================
-- Section 4: Top-Level `step0_uvec16Dual_tight` & `step0_uvec16Primal_tight`
-- =====================================================================

set_option maxRecDepth 65536 in
private theorem check_uvec16_dual_rev_all :
    (List.range 12).all (fun i =>
      let m := 17 + i
      let u0 := initLLL LOG_A_136_UB m
      let u1 := (List.range (m - 16)).foldl (fun acc j => stepPrimalOpt 16 LOG_H16_UB j acc) u0
      let u2 := (List.range (m - 16)).foldl (fun acc j => stepDualOpt 16 LOG_H16_UB (m - 16 - j) acc) u1
      let u3 := (List.range (m - 16)).foldl (fun acc j => stepPrimalOpt 16 LOG_H16_UB j acc) u2
      let u4 := (List.range (m - 16)).foldl (fun acc j => stepDualOpt 16 LOG_H16_UB (m - 16 - j) acc) u3
      getOpt (stepPrimalOpt 16 LOG_H16_UB 0 u4) 1 == some (uvec16LogBound_136 m)) = true := by
  decide

/-- Verified `fpUVec16Dual` (`T_pre = 2`, dual-mirror, `17 ≤ n ≤ 28`, `eLast ≤ 155`, `G k ≤ 2^73`). -/
theorem step0_uvec16Dual_tight {regions : MemoryRegions} {image : Image}
    {myBase sb k a n eLast ret : Nat} {M : S8MidBases} {s0 : State}
    {B_init : Fin k → Fin k → Int} {L_lo_sq : ℚ} {G : Nat → ℚ}
    (hslice : SliceAt image myBase (fpUVec16DualCode myBase M))
    (hM : M.SlicesOk image) (hmy : myBase + 69 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hn17 : 17 ≤ n) (hn28 : n ≤ 28) (han : a + n ≤ k)
    (heLast : eLast ≤ 155)
    (hGk_le : G k ≤ (2 : ℚ) ^ 73) (hG_const : ∀ r, a ≤ r → G r = G a)
    (hL_min : 0 < a → ∀ v, InBlockSpan B_init a (a + n) v → L_lo_sq ≤ gsSqProjQ B_init a (by omega) v)
    (hL_gap : 0 < a → gsSqQ B_init (a - 1) (by omega) * G (a - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G a)
    (hL_lb : 0 < a → (1 : ℚ) / (2 : ℚ) ^ 102 ≤ L_lo_sq)
    (hgs_last : ∀ B, (Matrix.of B).det ≠ 0 → SameRowBlock a n B_init B → gsSqQ B (a + n - 1) (by omega) ≤ (2 : ℚ) ^ eLast)
    (hgs_out : ∀ l (hl : l < k), (l < a ∨ a + n ≤ l) → gsSqQ B_init l hl ≤ (2 : ℚ) ^ (eLast + 12))
    (hB_mem0 : ∀ r (hr : r < k) c (hc : c < k), getS s0 (bEntryAddr sb k r c) 4 = B_init ⟨r, hr⟩ ⟨c, hc⟩)
    (hgs0 : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ (2 : ℚ) ^ 213)
    (hrow0 : ∀ r (hr : r < k), rowSqS B_init r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2)
    (hB156_0 : ∀ r (hr : r < k), ∀ c : Fin k, |(B_init ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156)
    (hchol0 : FPCholeskyInvTight B_init (fun i j => getS s0 (muTriAddr sb i j) 7)
      (fun i => getS s0 (dEntryAddr sb i) 14) a 384 0 (136 / 100) G)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 n) :
    ∃ (sf : State) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions image s0 sf CY_UVEC16 CY_UVEC16 ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (S8WorkMod sb 440) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      SameRowBlock a n B_init Bf ∧
      |(Matrix.of Bf).det| = |(Matrix.of B_init).det| ∧
      (∀ r (hr : r < k) c (hc : c < k), getS sf (bEntryAddr sb k r c) 4 = Bf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ l (hl : l < k), gsSqQ Bf l hl ≤ (2 : ℚ) ^ (eLast + 12)) ∧
      (∀ r (hr : r < k), rowSqS Bf r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
      (∀ r (hr : r < k), ∀ c : Fin k, |(Bf ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
      (∀ r (hr : r + 1 < n), gsSqQ Bf (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ Bf (a + r + 1) (by omega)) ∧
      FPCholeskyInvTight Bf (fun i j => getS sf (muTriAddr sb i j) 7)
        (fun i => getS sf (dEntryAddr sb i) 14) (a + n) 384 0 (136 / 100) G ∧
      (∏ i ∈ Finset.range n, gsSq (rowToCol Bf) (a + i)) ^ ((1 : ℝ) / (n : ℝ)) ≤
        ((hmCeil100k n : ℝ) / 100000) ^ 2 * gsSq (rowToCol Bf) (a + (n - 1)) ∧
      DMUPrefixEq sb a s0 sf := by
  let Uany : List (Option Nat) := List.replicate (n + 1) none
  let U0 := initLLL LOG_A_136_UB n
  let U1 := (List.range (n - 16)).foldl (fun acc i => stepPrimalOpt 16 LOG_H16_UB i acc) U0
  let U2 := (List.range (n - 16)).foldl (fun acc i => stepDualOpt 16 LOG_H16_UB (n - 16 - i) acc) U1
  let U3 := (List.range (n - 16)).foldl (fun acc i => stepPrimalOpt 16 LOG_H16_UB i acc) U2
  let U4 := (List.range (n - 16)).foldl (fun acc i => stepDualOpt 16 LOG_H16_UB (n - 16 - i) acc) U3
  let U5 := stepPrimalOpt 16 LOG_H16_UB 0 U4
  have hUany_ok : ∀ B : Fin k → Fin k → Int, UVecOptValid n (subHalfDevRev B a n) Uany := fun _ =>
    ⟨by dsimp only [Uany]; exact List.length_replicate, fun m hm v hv => by
      have : getOpt Uany m = none := by unfold getOpt Uany; rw [List.getElem?_replicate, ite_eq_left (by omega)]
      rw [this] at hv; cases hv⟩
  have hI0 : uvec16Inv sb k a n han B_init G Uany true s0 s0 := by
    have hB_eq : stateToMat sb k B_init s0 = B_init := funext fun r => funext fun c => by
      dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hB_mem0 r.val r.isLt c.val c.isLt
    dsimp only [uvec16Inv]; rw [hB_eq]
    exact ⟨step0_sameRowBlock_refl B_init, rfl, hB_mem0, hgs0, hrow0, hB156_0, hchol0, hUany_ok B_init, dmuPrefixEq_refl sb a s0⟩
  have hc0_raw := step0_uvec16_lll_step hM mem hk1 hk65 (by omega : 1 ≤ n) hn28 han heLast hGk_le hG_const
    hL_min hL_gap hL_lb hgs_last hgs_out (U := Uany) (isRev := true) (s_ref := s0) (by decide : 72 ≤ 384)
  have hc0 : CallStep regions image sb M.bLLL 384 (10 ^ 18)
      (uvec16Inv sb k a n han B_init G Uany true s0) (uvec16Inv sb k a n han B_init G U0 true s0)
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + n) ∧
        s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) :=
    ⟨fun _ _ hmem hI => uvec16Inv_mem hmem hI, fun s rt hrt hpc' hra' hargs hI => by
      obtain ⟨sf, rf, hpcf, hmf, hcsf, hQ⟩ := hc0_raw.run s rt hrt hpc' hra' hargs hI
      obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, _, h9⟩, hchol_f, _, _, hlov_f, _, _⟩ := hQ
      have hU0_ok : UVecOptValid n (subHalfDevRev (stateToMat sb k B_init sf) a n) U0 :=
        uvecOptValid_initLLL log_136_le (fun m hm => by
          unfold subHalfDevRev
          have h := subHalfDev_le_of_lll (by omega) han hchol_f.hdet hlov_f (n - m) (by omega)
          have hsym : ((n - m : Nat) : ℝ) * ((n - (n - m) : Nat) : ℝ) = (m : ℝ) * ((n - m : Nat) : ℝ) := by
            rw [show n - (n - m) = m by omega]; ring
          rwa [hsym] at h)
      exact ⟨sf, rf, hpcf, hmf, hcsf, ⟨h1, h2, h3, h4, h5, h6, h7, hU0_ok, h9⟩⟩⟩
  have hc1 : CallStep regions image sb M.bSweepD16 384 CY_SWEEP_D16
      (uvec16Inv sb k a n han B_init G U0 true s0) (uvec16Inv sb k a n han B_init G U1 true s0)
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (n - 16)) :=
    ⟨fun _ _ hmem hI => uvec16Inv_mem hmem hI, fun s rt hrt hpc' hra' hargs hI => by
      obtain ⟨sf, rf, hpcf, hmf, hcsf, hQ, _, _⟩ :=
        (step0_fpSweepDual16_tight hM mem hk1 hk65 hn17 hn28 han heLast hGk_le hG_const
          hL_min hL_gap hL_lb hgs_last hgs_out (U := U0) (isRev := true) (s_ref := s0)).run s rt hrt hpc' hra' hargs hI
      exact ⟨sf, rf, hpcf, hmf, hcsf, by simpa only [U1, ↓reduceIte] using hQ⟩⟩
  have hc2 : CallStep regions image sb M.bSweepP16 384 CY_SWEEP_P16
      (uvec16Inv sb k a n han B_init G U1 true s0) (uvec16Inv sb k a n han B_init G U2 true s0)
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (n - 16)) := by
    simpa only [U2, ↓reduceIte] using step0_fpSweepPrimal16_tight hM mem hk1 hk65 hn17 hn28 han heLast hGk_le hG_const
      hL_min hL_gap hL_lb hgs_last hgs_out (U := U1) (isRev := true) (s_ref := s0)
  have hc3 : CallStep regions image sb M.bSweepD16 384 CY_SWEEP_D16
      (uvec16Inv sb k a n han B_init G U2 true s0) (uvec16Inv sb k a n han B_init G U3 true s0)
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (n - 16)) :=
    ⟨fun _ _ hmem hI => uvec16Inv_mem hmem hI, fun s rt hrt hpc' hra' hargs hI => by
      obtain ⟨sf, rf, hpcf, hmf, hcsf, hQ, _, _⟩ :=
        (step0_fpSweepDual16_tight hM mem hk1 hk65 hn17 hn28 han heLast hGk_le hG_const
          hL_min hL_gap hL_lb hgs_last hgs_out (U := U2) (isRev := true) (s_ref := s0)).run s rt hrt hpc' hra' hargs hI
      exact ⟨sf, rf, hpcf, hmf, hcsf, by simpa only [U3, ↓reduceIte] using hQ⟩⟩
  have hc4 : CallStep regions image sb M.bSweepP16 384 CY_SWEEP_P16
      (uvec16Inv sb k a n han B_init G U3 true s0) (uvec16Inv sb k a n han B_init G U4 true s0)
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (n - 16)) := by
    simpa only [U4, ↓reduceIte] using step0_fpSweepPrimal16_tight hM mem hk1 hk65 hn17 hn28 han heLast hGk_le hG_const
      hL_min hL_gap hL_lb hgs_last hgs_out (U := U3) (isRev := true) (s_ref := s0)
  have hc5 := step0_uvec16_lll_step hM mem hk1 hk65 (by omega : 1 ≤ n) hn28 han heLast hGk_le hG_const
    hL_min hL_gap hL_lb hgs_last hgs_out (U := U4) (isRev := true) (s_ref := s0) (by decide : 72 ≤ 384)
  have hc6 : CallStep regions image sb M.bDualRaw 384 CY_U16_DUAL
      (uvec16LLLPost sb k a n eLast han B_init G U4 true s0) (uvec16Inv sb k a n han B_init G U5 true s0)
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 (a + (n - 16)) ∧ s.getReg .x13 = BitVec.ofNat 64 16) := by
    refine ⟨fun _ _ hmem hI => uvec16Inv_mem hmem hI,
      fun s1 ret1 hret1 hpc1 hra1 ⟨hx10', hx11', hx12', hx13'⟩ hQ1 => ?_⟩
    obtain ⟨⟨hblk1, hdet1_abs, hBm1, _, hrow1, hB156_1, hchol1_a, hU1, hdmu1⟩, hchol1, hgs1, hlb1, hlov1, hrm1, _⟩ := hQ1
    set B1 := stateToMat sb k B_init s1
    set pos := a + (n - 16)
    have hG80 : G k ≤ (2 : ℚ) ^ 80 := hGk_le.trans (pow_le_pow_right₀ (by norm_num) (by decide : 73 ≤ 80))
    have hgs213 : ∀ l (hl : l < k), gsSqQ B1 l hl ≤ (2 : ℚ) ^ 213 := fun l hl =>
      (hgs1 l hl).trans (pow_le_pow_right₀ (by norm_num) (by omega : eLast + 12 ≤ 213))
    have hchol_sub : FPCholeskyInvTight B1 (fun i j' => getS s1 (muTriAddr sb i j') 7)
        (fun i => getS s1 (dEntryAddr sb i) 14) (pos + 16) 384 0 (136 / 100) G := by
      have heq : pos + 16 = a + n := by omega
      rwa [heq]
    obtain ⟨h_ex, hex⟩ := exists_short_dual_blichfeldt (R := B1) (a := pos) (q := 16) (by decide) (by omega) hchol1.hdet
    let H16 : ℝ := Real.sqrt ((2 / Real.pi) * (Real.Gamma ((16 : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (16 : ℝ)))
    have hH16_pos : 0 < H16 := Real.sqrt_pos.mpr (by
      have hg : 0 < Real.Gamma ((16 : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by norm_num)
      have hpi : 0 < Real.pi := Real.pi_pos; positivity)
    have hH16_sq : H16 ^ 2 = (2 / Real.pi) * (Real.Gamma ((16 : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (16 : ℝ)) :=
      Real.sq_sqrt (by have hg : 0 < Real.Gamma ((16 : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by norm_num)
                       have hpi : 0 < Real.pi := Real.pi_pos; positivity)
    have hlov_pos : ∀ r (hr : r + 1 < 16), gsSqQ B1 (pos + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B1 (pos + r + 1) (by omega) := fun r hr => by
      have := hlov1 (n - 16 + r) (by omega)
      simpa only [show a + (n - 16 + r) = pos + r by omega, show pos + r + 1 = a + (n - 16 + r) + 1 by omega] using this
    have hrat_last : ∀ l (hl : l < 16), gsSqQ B1 (pos + l) (by omega) ≤ (if (16 : Nat) ≤ 16 then 101 else 1000 : ℚ) * gsSqQ B1 (pos + (16 - 1)) (by omega) := fun l hl => by
      simp only [le_rfl, ↓reduceIte]
      have hs := step0_siegel_ratio_le (B := B1) (a := pos) (b := pos + 16) (by omega) (fun i hi hai => by
        have := hlov_pos (i - pos) (by omega)
        simpa only [show pos + (i - pos) = i by omega, show i + 1 = pos + (i - pos) + 1 by omega] using this)
        (u := pos + l) (v := pos + 15) (by omega) (by omega) (by omega)
      exact hs.trans (mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : pos + 15 - (pos + l) ≤ 15)).trans step0_siegel_pow_15_le)
        (bStar_props B1 hchol1.hdet (pos + 15) (by omega)).2.1.le)
    have hrat_all : ∀ l r (hl : l ≤ r) (hr : r < 16), gsSqQ B1 (pos + l) (by omega) ≤ (2 : ℚ) ^ 50 * gsSqQ B1 (pos + r) (by omega) := fun l r hl hr => by
      have hs := step0_siegel_ratio_le (B := B1) (a := pos) (b := pos + 16) (by omega) (fun i hi hai => by
        have := hlov_pos (i - pos) (by omega)
        simpa only [show pos + (i - pos) = i by omega, show i + 1 = pos + (i - pos) + 1 by omega] using this)
        (u := pos + l) (v := pos + r) (by omega) (by omega) (by omega)
      exact hs.trans (mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : pos + r - (pos + l) ≤ 15)).trans (step0_siegel_pow_15_le.trans (by norm_num)))
        (bStar_props B1 hchol1.hdet (pos + r) (by omega)).2.1.le)
    obtain ⟨sf, Bf, rf, hpcf, hmf, hcsf, hblk_s, _, hdet_sf_abs, hrm_sf, hBm_sf, hbstep, _⟩ :=
      step0_dualSvpRaw_tight hM.hDualRaw hM.hS (by have := hM.hbDualRaw; omega) mem hk1 hk65
        (by omega : pos + 16 ≤ k) (by decide : 2 ≤ 16) (by decide : 16 ≤ 28) (by omega : (eLast + 18) / 2 ≤ 156)
        hchol_sub hG80 hgs213
        (fun r hr => by simpa only [pos, Nat.add_assoc] using hlb1 (n - 16 + r) (by omega))
        hrat_last hrat_all
        (fun t ht c => by simpa only [pos, Nat.add_assoc] using hrm1 (n - 16 + t) (by omega) c)
        step0_aBound16_lt_10100
        (step0_rtop_lll16_dual_wide (by decide : 2 ≤ 16) le_rfl (by omega) hk65 hchol_sub hG80 hgs213
          (fun r hr => by simpa only [pos, Nat.add_assoc] using hlb1 (n - 16 + r) (by omega)) hlov_pos)
        hH16_pos ⟨h_ex, hex.1, by rw [hH16_sq]; exact hex.2⟩
        (fun j' _ => rfl) (fun _ _ _ _ => rfl) hBm1 hret1 hpc1 hra1 hx10' hx11' hx12' hx13'
    have hBf_eq : stateToMat sb k B_init sf = Bf := funext fun r => funext fun c => by
      dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm_sf r.val r.isLt c.val c.isLt
    have hrm_sf_e : ∀ t (ht : t < 16), ∀ c : Fin k, (Bf ⟨pos + t, by omega⟩ c).natAbs ≤ 2 ^ (13 + (eLast + 18) / 2) := fun t ht c => by
      simpa only [le_rfl, ↓reduceIte] using hrm_sf t ht c
    obtain ⟨hblk_f, hgs_f, hrow_f, hB156_f⟩ :=
      step0_raw_post_inv_bounds hk65 han (by omega) (by omega) (by omega : 13 + (eLast + 18) / 2 ≤ 103)
        hchol1.hdet hdet_sf_abs hblk1 hblk_s hrm_sf_e hrow1 hB156_1 hgs213
    have hdet_fnz : (Matrix.of Bf).det ≠ 0 := fun hz => by
      rw [hz, abs_zero] at hdet_sf_abs; exact hchol1.hdet (abs_eq_zero.mp hdet_sf_abs.symm)
    have hdev_a := step0_dev_congr_block hchol1.hdet hdet_fnz hblk_s (by omega) (by omega : a ≤ k) (Or.inl (by omega))
    have hdev_an := step0_dev_congr_block hchol1.hdet hdet_fnz hblk_s (by omega) (by omega : a + n ≤ k) (Or.inr (by omega))
    have hU5 : UVecOptValid n (subHalfDevRev Bf a n) U5 := by
      simpa only [U5, show n - ((n - 16) + 16) = 0 by omega] using
        uvecOptValid_subRev_of_dual (by decide : 2 ≤ 16) (by omega : (n - 16) + 16 ≤ n) han
          hchol1.hdet hdet_fnz step0_log_h16_eff_le hdev_a hdev_an hU1 hbstep
    have hdmu_s : DMUPrefixEq sb a s1 sf :=
      dmuPrefixEq_mono (by omega : a ≤ pos) (dmuPrefixEq_of_svpRawMod (by have := mem.hsb_lt; omega) hk65 (by omega) hmf)
    have hchol_a : FPCholeskyInvTight Bf (fun i j' => getS sf (muTriAddr sb i j') 7)
        (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
      step0_chol_prefix_congr hchol1_a hdet_fnz
        (fun i hi hia => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega)) hdmu_s.1 hdmu_s.2
    refine ⟨sf, rf.mono (step0_cyU16Dual_le hk65 (by decide) le_rfl) (step0_cyU16Dual_le hk65 (by decide) le_rfl),
      hpcf, fun ad had hn' => hmf.rdW_eq had (fun hm' => hn' (step0_s8WorkMod_mono (by decide : 320 ≤ 384)
        (step0_svpRawMod_imp_s8WorkMod hk65 (by omega) (by decide) hm'))),
      hcsf, ?_⟩
    dsimp only [uvec16Inv]; rw [hBf_eq]
    exact ⟨hblk_f, hdet_sf_abs.trans hdet1_abs, hBm_sf, hgs_f, hrow_f, hB156_f, hchol_a, hU5, dmuPrefixEq_trans hdmu1 hdmu_s⟩
  have hc7 := step0_uvec16_lll_step hM mem hk1 hk65 (by omega : 1 ≤ n) hn28 han heLast hGk_le hG_const
    hL_min hL_gap hL_lb hgs_last hgs_out (U := U5) (isRev := true) (s_ref := s0) (by decide : 72 ≤ 384)
  obtain ⟨sf, rf, hpcf, hmf, hcsf, hQf⟩ :=
    fpUVec16Dual_spec hslice hM hmy mem hn17 (by omega : a + n ≤ 65) hret
      (fun _ _ hmem hI => uvec16Inv_mem hmem hI)
      (fun s1 hme => uvec16Inv_of_stk_memExcept mem.hsb_lt hk65 (by decide : 440 ≤ 504) hme hI0)
      hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hpc hra hx10 hx11 hx12 hx13
  obtain ⟨⟨hblk_f, hdet_f_abs, hBm_f, _, _, hB156_f, _, hU5_f, hdmu_f⟩, hchol_f, hgs_f, _, hlov_f, _, hrow_f⟩ := hQf
  have hget1 : getOpt U5 1 = some (uvec16LogBound_136 n) := by
    have h := List.all_eq_true.mp check_uvec16_dual_rev_all (n - 17) (List.mem_range.mpr (by omega))
    rw [show 17 + (n - 17) = n by omega] at h
    exact beq_iff_eq.mp h
  have hbound : (∏ i ∈ Finset.range n, gsSq (rowToCol (stateToMat sb k B_init sf)) (a + i)) ^ ((1 : ℝ) / (n : ℝ)) ≤
      ((hmCeil100k n : ℝ) / 100000) ^ 2 * gsSq (rowToCol (stateToMat sb k B_init sf)) (a + (n - 1)) := by
    have hv := hU5_f.2 1 (by omega) _ hget1
    simp only [↓reduceIte] at hv
    unfold subHalfDevRev at hv
    have hexp := Real.exp_le_exp.mpr hv
    rw [subHalfDev_last_exp (by omega) han hchol_f.hdet] at hexp
    have hgs_last' : 0 < gsSq (rowToCol (stateToMat sb k B_init sf)) (a + (n - 1)) := by
      rw [gsSq_rowToCol_eq_gsSqQ _ hchol_f.hdet (by omega)]
      exact_mod_cast (bStar_props _ hchol_f.hdet (a + (n - 1)) (by omega)).2.1
    have hprod_nn : 0 ≤ ∏ i ∈ Finset.range n, gsSq (rowToCol (stateToMat sb k B_init sf)) (a + i) :=
      Finset.prod_nonneg fun i hi => by
        have := Finset.mem_range.mp hi
        rw [gsSq_rowToCol_eq_gsSqQ _ hchol_f.hdet (by omega)]
        exact_mod_cast (bStar_props _ hchol_f.hdet (a + i) (by omega)).2.1.le
    have hle1 := (div_le_iff₀ (Real.sqrt_pos.mpr hgs_last')).mp hexp
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) hle1 2
    rw [mul_pow, Real.sq_sqrt hgs_last'.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hprod_nn,
      show (1 : ℝ) / (2 * (n : ℝ)) * (2 : Nat) = 1 / (n : ℝ) by push_cast; ring] at hsq
    have hexp_le := exp_u16_136_le hn17 hn28
    have hhm : ((expU16List_136[n - 17]?).getD 284085 : ℝ) / 100000 = (hmCeil100k n : ℝ) / 100000 := by
      unfold hmCeil100k; rw [ite_eq_right (by omega)]
    rw [hhm] at hexp_le
    exact hsq.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 2) hgs_last'.le)
  have hcy : 10 ^ 18 + CY_SWEEP_D16 + CY_SWEEP_P16 + CY_SWEEP_D16 + CY_SWEEP_P16 +
      10 ^ 18 + CY_U16_DUAL + 10 ^ 18 + 77 ≤ CY_UVEC16 := by
    unfold CY_SWEEP_D16 CY_SWEEP_P16 CY_U16_DUAL CY_UVEC16; decide
  exact ⟨sf, stateToMat sb k B_init sf, rf.mono hcy hcy, hpcf, hmf, hcsf, hblk_f, hdet_f_abs,
    hBm_f, hgs_f, hrow_f, hB156_f, hlov_f, hchol_f, hbound, hdmu_f⟩

set_option maxRecDepth 65536 in
private theorem check_uvec16_primal_all :
    (List.range 12).all (fun i =>
      let m := 17 + i
      let u0 := initLLL LOG_A_136_UB m
      let u1 := (List.range (m - 16)).foldl (fun acc j => stepPrimalOpt 16 LOG_H16_UB j acc) u0
      let u2 := (List.range (m - 16)).foldl (fun acc j => stepDualOpt 16 LOG_H16_UB (m - 16 - j) acc) u1
      let u3 := (List.range (m - 16)).foldl (fun acc j => stepPrimalOpt 16 LOG_H16_UB j acc) u2
      let u4 := (List.range (m - 16)).foldl (fun acc j => stepDualOpt 16 LOG_H16_UB (m - 16 - j) acc) u3
      getOpt (stepPrimalOpt 16 LOG_H16_UB 0 u4) 1 == some (uvec16LogBound_136 m)) = true :=
  check_uvec16_dual_rev_all

/-- Verified `fpUVec16Primal` (`T_pre = 2`, primal, `17 ≤ n ≤ 28`, `eLast ≤ 117`, `G k ≤ 2^73`).
Also exports the `0.99-LLL` witness `B_lll` with `gsSqQ Bf a ≤ (1002/1000) * gsSqQ B_lll a`. -/
theorem step0_uvec16Primal_tight {regions : MemoryRegions} {image : Image}
    {myBase sb k a n eLast ret : Nat} {M : S8MidBases} {s0 : State}
    {B_init : Fin k → Fin k → Int} {L_lo_sq : ℚ} {G : Nat → ℚ}
    (hslice : SliceAt image myBase (fpUVec16PrimalCode myBase M))
    (hM : M.SlicesOk image) (hmy : myBase + 62 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hn17 : 17 ≤ n) (hn28 : n ≤ 28) (han : a + n ≤ k)
    (heLast : eLast ≤ 117)
    (hGk_le : G k ≤ (2 : ℚ) ^ 73) (hG_const : ∀ r, a ≤ r → G r = G a)
    (hL_min : 0 < a → ∀ v, InBlockSpan B_init a (a + n) v → L_lo_sq ≤ gsSqProjQ B_init a (by omega) v)
    (hL_gap : 0 < a → gsSqQ B_init (a - 1) (by omega) * G (a - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G a)
    (hL_lb : 0 < a → (1 : ℚ) / (2 : ℚ) ^ 102 ≤ L_lo_sq)
    (hgs_last : ∀ B, (Matrix.of B).det ≠ 0 → SameRowBlock a n B_init B → gsSqQ B (a + n - 1) (by omega) ≤ (2 : ℚ) ^ eLast)
    (hgs_out : ∀ l (hl : l < k), (l < a ∨ a + n ≤ l) → gsSqQ B_init l hl ≤ (2 : ℚ) ^ (eLast + 12))
    (hB_mem0 : ∀ r (hr : r < k) c (hc : c < k), getS s0 (bEntryAddr sb k r c) 4 = B_init ⟨r, hr⟩ ⟨c, hc⟩)
    (hgs0 : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ (2 : ℚ) ^ 213)
    (hrow0 : ∀ r (hr : r < k), rowSqS B_init r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2)
    (hB156_0 : ∀ r (hr : r < k), ∀ c : Fin k, |(B_init ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156)
    (hchol0 : FPCholeskyInvTight B_init (fun i j => getS s0 (muTriAddr sb i j) 7)
      (fun i => getS s0 (dEntryAddr sb i) 14) a 384 0 (136 / 100) G)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 n) :
    ∃ (sf : State) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions image s0 sf CY_UVEC16 CY_UVEC16 ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (S8WorkMod sb 440) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      SameRowBlock a n B_init Bf ∧
      |(Matrix.of Bf).det| = |(Matrix.of B_init).det| ∧
      (∀ r (hr : r < k) c (hc : c < k), getS sf (bEntryAddr sb k r c) 4 = Bf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ l (hl : l < k), gsSqQ Bf l hl ≤ (2 : ℚ) ^ 213) ∧
      (∀ r (hr : r < k), rowSqS Bf r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
      (∀ r (hr : r < k), ∀ c : Fin k, |(Bf ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
      FPCholeskyInvTight Bf (fun i j => getS sf (muTriAddr sb i j) 7)
        (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G ∧
      gsSq (rowToCol Bf) a ≤
        ((hmCeil100k n : ℝ) / 100000) ^ 2 *
          (∏ i ∈ Finset.range n, gsSq (rowToCol Bf) (a + i)) ^ ((1 : ℝ) / (n : ℝ)) ∧
      (∃ B_lll : Fin k → Fin k → Int,
        (Matrix.of B_lll).det ≠ 0 ∧ SameRowBlock a n B_init B_lll ∧
        (∀ r (hr : r + 1 < n), gsSqQ B_lll (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + r + 1) (by omega)) ∧
        gsSqQ Bf a (by omega) ≤ (1002 / 1000 : ℚ) * gsSqQ B_lll a (by omega)) ∧
      DMUPrefixEq sb a s0 sf := by
  have heLast155 : eLast ≤ 155 := by omega
  let Uany : List (Option Nat) := List.replicate (n + 1) none
  let U0 := initLLL LOG_A_136_UB n
  let U1 := (List.range (n - 16)).foldl (fun acc i => stepPrimalOpt 16 LOG_H16_UB i acc) U0
  let U2 := (List.range (n - 16)).foldl (fun acc i => stepDualOpt 16 LOG_H16_UB (n - 16 - i) acc) U1
  let U3 := (List.range (n - 16)).foldl (fun acc i => stepPrimalOpt 16 LOG_H16_UB i acc) U2
  let U4 := (List.range (n - 16)).foldl (fun acc i => stepDualOpt 16 LOG_H16_UB (n - 16 - i) acc) U3
  let U5 := stepPrimalOpt 16 LOG_H16_UB 0 U4
  have hUany_ok : ∀ B : Fin k → Fin k → Int, UVecOptValid n (subHalfDev B a n) Uany := fun _ =>
    ⟨by dsimp only [Uany]; exact List.length_replicate, fun m hm v hv => by
      have : getOpt Uany m = none := by unfold getOpt Uany; rw [List.getElem?_replicate, ite_eq_left (by omega)]
      rw [this] at hv; cases hv⟩
  have hI0 : uvec16Inv sb k a n han B_init G Uany false s0 s0 := by
    have hB_eq : stateToMat sb k B_init s0 = B_init := funext fun r => funext fun c => by
      dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hB_mem0 r.val r.isLt c.val c.isLt
    dsimp only [uvec16Inv]; rw [hB_eq]
    exact ⟨step0_sameRowBlock_refl B_init, rfl, hB_mem0, hgs0, hrow0, hB156_0, hchol0, hUany_ok B_init, dmuPrefixEq_refl sb a s0⟩
  have hc0_raw := step0_uvec16_lll_step hM mem hk1 hk65 (by omega : 1 ≤ n) hn28 han heLast155 hGk_le hG_const
    hL_min hL_gap hL_lb hgs_last hgs_out (U := Uany) (isRev := false) (s_ref := s0) (by decide : 72 ≤ 384)
  have hc0 : CallStep regions image sb M.bLLL 384 (10 ^ 18)
      (uvec16Inv sb k a n han B_init G Uany false s0) (uvec16Inv sb k a n han B_init G U0 false s0)
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + n) ∧
        s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) :=
    ⟨fun _ _ hmem hI => uvec16Inv_mem hmem hI, fun s rt hrt hpc' hra' hargs hI => by
      obtain ⟨sf, rf, hpcf, hmf, hcsf, hQ⟩ := hc0_raw.run s rt hrt hpc' hra' hargs hI
      obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, _, h9⟩, hchol_f, _, _, hlov_f, _, _⟩ := hQ
      have hU0_ok : UVecOptValid n (subHalfDev (stateToMat sb k B_init sf) a n) U0 :=
        uvecOptValid_initLLL log_136_le (fun m hm => subHalfDev_le_of_lll (by omega) han hchol_f.hdet hlov_f m hm)
      exact ⟨sf, rf, hpcf, hmf, hcsf, ⟨h1, h2, h3, h4, h5, h6, h7, hU0_ok, h9⟩⟩⟩
  have hc1 : CallStep regions image sb M.bSweepP16 384 CY_SWEEP_P16
      (uvec16Inv sb k a n han B_init G U0 false s0) (uvec16Inv sb k a n han B_init G U1 false s0)
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (n - 16)) := by
    simpa only [U1, Bool.false_eq_true, ↓reduceIte] using step0_fpSweepPrimal16_tight hM mem hk1 hk65 hn17 hn28 han heLast155 hGk_le hG_const
      hL_min hL_gap hL_lb hgs_last hgs_out (U := U0) (isRev := false) (s_ref := s0)
  have hc2 : CallStep regions image sb M.bSweepD16 384 CY_SWEEP_D16
      (uvec16Inv sb k a n han B_init G U1 false s0) (uvec16Inv sb k a n han B_init G U2 false s0)
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (n - 16)) :=
    ⟨fun _ _ hmem hI => uvec16Inv_mem hmem hI, fun s rt hrt hpc' hra' hargs hI => by
      obtain ⟨sf, rf, hpcf, hmf, hcsf, hQ, _, _⟩ :=
        (step0_fpSweepDual16_tight hM mem hk1 hk65 hn17 hn28 han heLast155 hGk_le hG_const
          hL_min hL_gap hL_lb hgs_last hgs_out (U := U1) (isRev := false) (s_ref := s0)).run s rt hrt hpc' hra' hargs hI
      exact ⟨sf, rf, hpcf, hmf, hcsf, by simpa only [U2, Bool.false_eq_true, ↓reduceIte] using hQ⟩⟩
  have hc3 : CallStep regions image sb M.bSweepP16 384 CY_SWEEP_P16
      (uvec16Inv sb k a n han B_init G U2 false s0) (uvec16Inv sb k a n han B_init G U3 false s0)
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (n - 16)) := by
    simpa only [U3, Bool.false_eq_true, ↓reduceIte] using step0_fpSweepPrimal16_tight hM mem hk1 hk65 hn17 hn28 han heLast155 hGk_le hG_const
      hL_min hL_gap hL_lb hgs_last hgs_out (U := U2) (isRev := false) (s_ref := s0)
  let P4 : State → Prop := fun s =>
    uvec16Inv sb k a n han B_init G U4 false s0 s ∧
    (∀ r (hr : r < n), ∀ c : Fin k, (stateToMat sb k B_init s ⟨a + r, by omega⟩ c).natAbs ≤ 2 ^ (13 + (eLast + 18) / 2)) ∧
    (∃ B_lll : Fin k → Fin k → Int,
      (Matrix.of B_lll).det ≠ 0 ∧ SameRowBlock a n B_init B_lll ∧
      (∀ r (hr : r + 1 < n), gsSqQ B_lll (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + r + 1) (by omega)) ∧
      gsSqQ (stateToMat sb k B_init s) a (by omega) = gsSqQ B_lll a (by omega))
  have hc4 : CallStep regions image sb M.bSweepD16 384 CY_SWEEP_D16
      (uvec16Inv sb k a n han B_init G U3 false s0) P4
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (n - 16)) := by
    simpa only [P4, U4, Bool.false_eq_true, ↓reduceIte] using step0_fpSweepDual16_tight hM mem hk1 hk65 hn17 hn28 han heLast155 hGk_le hG_const
      hL_min hL_gap hL_lb hgs_last hgs_out (U := U3) (isRev := false) (s_ref := s0)
  let Q5 : State → Prop := fun s =>
    let B := stateToMat sb k B_init s
    uvec16Inv sb k a n han B_init G U4 false s0 s ∧
    FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
      (fun i => getS s (dEntryAddr sb i) 14) (a + 16) 384 0 (136 / 100) G ∧
    (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 173) ∧
    (∀ r (hr : r < 16), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ B (a + r) (by omega)) ∧
    (∀ r (hr : r + 1 < 16), gsSqQ B (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + r + 1) (by omega)) ∧
    (∀ r (hr : r < 16), ∀ c : Fin k, (B ⟨a + r, by omega⟩ c).natAbs ≤ 2 ^ 89) ∧
    (∃ B_lll : Fin k → Fin k → Int,
      (Matrix.of B_lll).det ≠ 0 ∧ SameRowBlock a n B_init B_lll ∧
      (∀ r (hr : r + 1 < n), gsSqQ B_lll (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + r + 1) (by omega)) ∧
      gsSqQ B a (by omega) ≤ gsSqQ B_lll a (by omega))
  have hQ5_mem : ∀ s1 s2, s1.mem = s2.mem → Q5 s1 → Q5 s2 := fun s1 s2 hmem hQ => by
    have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
      dsimp only [stateToMat]; split_ifs
      · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
      · rfl
    have hM' : (fun i j => getS s2 (muTriAddr sb i j) 7) = fun i j => getS s1 (muTriAddr sb i j) 7 :=
      funext fun i => funext fun j => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    have hD' : (fun i => getS s2 (dEntryAddr sb i) 14) = fun i => getS s1 (dEntryAddr sb i) 14 :=
      funext fun i => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    refine ⟨uvec16Inv_mem hmem hQ.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hB, hM', hD']; exact hQ.2.1
    · rw [hB]; exact hQ.2.2.1
    · rw [hB]; exact hQ.2.2.2.1
    · rw [hB]; exact hQ.2.2.2.2.1
    · rw [hB]; exact hQ.2.2.2.2.2.1
    · rw [hB]; exact hQ.2.2.2.2.2.2
  have hc5 : CallStep regions image sb M.bLLL 384 (10 ^ 18) P4 Q5
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + 16) ∧
        s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) := by
    refine ⟨hQ5_mem, fun s1 ret1 hret1 hpc1 hra1 ⟨hx10', hx11', hx12', hx13', hx14', hx15'⟩ ⟨hI, hrm80_raw, hlll_wit⟩ => ?_⟩
    obtain ⟨hblk1, hdet1_abs, hBm1, hgs1, hrow1, hB156_1, hchol1, hU1, hdmu1⟩ := hI
    set B1 := stateToMat sb k B_init s1
    have hB1_eq : stateToMat sb k B1 s1 = B1 := funext fun r => funext fun c => by
      dsimp only [stateToMat, B1]; rw [ite_eq_left r.isLt, ite_eq_left r.isLt]
    have hdet_init : (Matrix.of B_init).det ≠ 0 := fun hz => by
      rw [hz, abs_zero] at hdet1_abs; exact hchol1.hdet (abs_eq_zero.mp hdet1_abs)
    have hL_min1 : 0 < a → a < a + 16 → ∀ v, InBlockSpan B1 a (a + 16) v → L_lo_sq ≤ gsSqProjQ B1 a (by omega) v :=
      fun ha0 _ v hv => by
        rw [gsSqProjQ_eq_of_prefix (B1 := B_init) (by omega) (fun i hi hia => hblk1.fixLeft ⟨i, hi⟩ hia)]
        exact hL_min ha0 v (inBlockSpan_of_sameRowBlock hdet_init hchol1.hdet han (by omega) hblk1 hv)
    have hgs_prev1 : 0 < a → gsSqQ B1 (a - 1) (by omega) ≤ (2 : ℚ) ^ 211 := fun ha0 => by
      rw [step0_gsSq_congr_prefix (r := a - 1) hdet_init hchol1.hdet (by omega) fun i hi hir =>
        hblk1.fixLeft ⟨i, hi⟩ (by dsimp only; omega)]
      exact (hgs_out (a - 1) (by omega) (Or.inl (by omega))).trans (pow_le_pow_right₀ (by norm_num) (by omega : eLast + 12 ≤ 211))
    have hL_gap1 : ∀ (ha0 : 0 < a) (_ : a < a + 16),
        gsSqQ B1 (a - 1) (by omega) * G (a - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G a := fun ha0 _ => by
      rw [step0_gsSq_congr_prefix (r := a - 1) hdet_init hchol1.hdet (by omega) fun i hi hir =>
        hblk1.fixLeft ⟨i, hi⟩ (by dsimp only; omega)]
      exact hL_gap ha0
    obtain ⟨sf, Bf', r, hpcf, hmf, hcsf, _, hBf'_def, hblk_step_raw, hdet_f_abs, hBm_f', hgs_f213, hrow_f, hB156_f, hchol_f, hbD_f⟩ :=
      fpLLLRange_s8_step0_block hM.hLLL hM.hL (by have := hM.hbLLL; omega) mem hk1 hk65
        (by omega : a ≤ a + 16) (by omega : a + 16 ≤ k)
        (hGk_le.trans (pow_le_pow_right₀ (by norm_num) (by decide : 73 ≤ 80)))
        hG_const hL_min1 hgs_prev1 hL_gap1 hBm1 hchol1 hgs1 hrow1 hB156_1
        hret1 hpc1 hra1 hx10' hx11' hx12' hx13' hx14' hx15'
    set Bf := stateToMat sb k B_init sf
    have hBf_eq : Bf' = Bf := by
      rw [hBf'_def]; funext r c; dsimp only [stateToMat, Bf, B1]; rw [ite_eq_left r.isLt, ite_eq_left r.isLt]
    rw [hBf_eq] at hblk_step_raw hdet_f_abs hBm_f' hgs_f213 hrow_f hB156_f hchol_f hbD_f
    have hblk_step : SameRowBlock a 16 B1 Bf := by simpa only [Nat.add_sub_cancel_left] using hblk_step_raw
    have hblk_f : SameRowBlock a n B_init Bf :=
      step0_sameRowBlock_trans hblk1 (step0_sameRowBlock_of_sub le_rfl (by omega) hblk_step)
    have hdet_f_eq : |(Matrix.of Bf).det| = |(Matrix.of B_init).det| := hdet_f_abs.trans hdet1_abs
    have hlov_f : ∀ r (hr : r + 1 < 16), gsSqQ Bf (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ Bf (a + r + 1) (by omega) := fun r hr => by
      have h := hchol_f.hlov (a + r) (by omega); simp only [gsSqS_zero] at h
      rw [hG_const (a + r) (by omega), hG_const (a + r + 1) (by omega)] at h
      exact le_of_mul_le_mul_right (by linarith only [h]) (by linarith only [hchol_f.hG_ge1 a] : (0 : ℚ) < G a)
    have hgs_a_lb : ∀ r (hr : r < 16), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ Bf (a + r) (by omega) := fun r hr => by
      have hsieg := step0_siegel_ratio_le (a := a) (b := a + 16) (by omega : a + 16 ≤ k) (fun i hi hai => by
        have := hlov_f (i - a) (by omega)
        simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
        (u := a) (v := a + r) le_rfl (by omega) (by omega)
      have h136 : (136 / 100 : ℚ) ^ (a + r - a) ≤ (2 : ℚ) ^ 12 := by
        rw [show a + r - a = r by omega]
        exact (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : r ≤ 27)).trans step0_siegel_pow_27_le
      have hgp := (bStar_props Bf hchol_f.hdet (a + r) (by omega)).2.1.le
      have hga_le : gsSqQ Bf a (by omega) ≤ (2 : ℚ) ^ 12 * gsSqQ Bf (a + r) (by omega) :=
        hsieg.trans (mul_le_mul_of_nonneg_right h136 hgp)
      by_cases ha0 : a = 0
      · subst ha0
        have h0 : (1 : ℚ) ≤ gsSqQ Bf 0 (by omega) := step0_gsSq_ge_one_zero hchol_f.hdet hk1
        rw [div_le_iff₀ (by positivity), mul_comm]
        exact h0.trans (hga_le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 115)) hgp))
      · have hLa : L_lo_sq ≤ gsSqQ Bf a (by omega) :=
          gsSqQ_ge_of_inBlockSpan hdet_init hchol_f.hdet (by omega) han hblk_f (hL_min (by omega))
        have hlb := hL_lb (by omega)
        rw [div_le_iff₀ (by positivity), mul_comm]
        have h115 : (2 : ℚ) ^ 12 * (2 : ℚ) ^ 102 ≤ (2 : ℚ) ^ 115 := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 102 * ((2 : ℚ) ^ 12 * gsSqQ Bf (a + r) (by omega)) := by
          have h := mul_le_mul_of_nonneg_left (hlb.trans (hLa.trans hga_le)) (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 102)
          rwa [mul_one_div_cancel (by positivity : (2 : ℚ) ^ 102 ≠ 0)] at h
        calc (1 : ℚ) ≤ (2 : ℚ) ^ 102 * ((2 : ℚ) ^ 12 * gsSqQ Bf (a + r) (by omega)) := h1
          _ = ((2 : ℚ) ^ 12 * (2 : ℚ) ^ 102) * gsSqQ Bf (a + r) (by omega) := by ring
          _ ≤ (2 : ℚ) ^ 115 * gsSqQ Bf (a + r) (by omega) := mul_le_mul_of_nonneg_right h115 hgp
    have hU_f : UVecOptValid n (subHalfDev Bf a n) U4 := by
      have hsub_n := step0_sameRowBlock_of_sub le_rfl (by omega : a + 16 ≤ a + n) hblk_step
      have hbD_eq := step0_bD_congr_block hchol1.hdet hchol_f.hdet hsub_n han
      have hbD_all : ∀ t ≤ a + n, bD (gramMat Bf) t ≤ bD (gramMat B1) t := fun t ht => by
        by_cases h1 : t ≤ a + 16
        · by_cases h2 : a ≤ t
          · exact hbD_f t (by omega)
          · unfold bD; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
            refine le_of_eq (congrArg Matrix.det ?_); ext i1 i2
            simp only [gramMat, Matrix.of_apply]
            exact Finset.sum_congr rfl fun r' _ => by
              rw [congrFun (hblk_step.fixLeft ⟨i1.val, by omega⟩ (by dsimp only; omega)) r',
                  congrFun (hblk_step.fixLeft ⟨i2.val, by omega⟩ (by dsimp only; omega)) r']
        · have hsub := step0_sameRowBlock_of_sub (a1 := 0) (q1 := t) (Nat.zero_le a) (by omega) hblk_step
          exact (by simpa only [Nat.zero_add] using (step0_bD_congr_block hchol1.hdet hchol_f.hdet hsub (by omega)).2 : bD _ t = bD _ t).le
      exact ⟨hU1.1, fun m hm u hu => (subHalfDev_le_of_bD_le (by omega) han hchol1.hdet hchol_f.hdet hbD_eq.1 hbD_eq.2 hbD_all m hm).trans (hU1.2 m hm u hu)⟩
    have hchol_a : FPCholeskyInvTight Bf (fun i j => getS sf (muTriAddr sb i j) 7)
        (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
      step0_chol_prefix_congr hchol1 hchol_f.hdet (fun i hi hia => hblk_step.fixLeft ⟨i, hi⟩ (by dsimp only; omega))
        (fun i hi => getS_congr fun w hw => hmf.rdW_eq (by have hsb := mem.hsb_lt; unfold dEntryAddr OFF_D; omega)
          (step0_not_lllRangeMod_of_d hk65 (by omega) (by omega) hi hw))
        (fun i hi j hj => getS_congr fun w hw => hmf.rdW_eq (by
          have hsb := mem.hsb_lt
          have htri : i * (i - 1) / 2 + j < 2080 := by
            have := Nat.mul_le_mul (show i ≤ 64 by omega) (show i - 1 ≤ 63 by omega); omega
          unfold muTriAddr OFF_MU; omega)
          (step0_not_lllRangeMod_of_mu hk65 (by omega) (by omega) hi hj hw))
    have hBm_f : ∀ r (hr : r < k) c (hc : c < k), getS sf (bEntryAddr sb k r c) 4 = Bf ⟨r, hr⟩ ⟨c, hc⟩ := fun r hr c hc => by
      dsimp only [Bf, stateToMat]; rw [ite_eq_left hr]
    have hrow_fall : ∀ r (hr : r < k), rowSqS Bf r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2 := hrow_f
    have hB156_fall : ∀ r (hr : r < k), ∀ c : Fin k, |(Bf ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156 := hB156_f
    have hrow_65_160 : ∀ t (ht : t < n), rowSqQ B1 (a + t) (by omega) ≤ 65 * (2 : ℚ) ^ 160 := fun t ht => by
      rw [rowSqQ_eq_sum]
      calc ∑ c : Fin k, (B1 ⟨a + t, by omega⟩ c : ℚ) ^ 2
          ≤ ∑ _c : Fin k, ((2 : ℚ) ^ 80) ^ 2 := Finset.sum_le_sum fun c _ => by
            have h1 := (hrm80_raw t ht c).trans (Nat.pow_le_pow_right (by decide) (by omega : 13 + (eLast + 18) / 2 ≤ 80))
            have h2 : |(B1 ⟨a + t, by omega⟩ c : ℚ)| ≤ (2 : ℚ) ^ 80 := by
              have hna : ((B1 ⟨a + t, by omega⟩ c).natAbs : ℚ) = |(B1 ⟨a + t, by omega⟩ c : ℚ)| := by
                rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
              rw [← hna]; exact_mod_cast h1
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        _ = (k : ℚ) * ((2 : ℚ) ^ 80) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ 65 * (2 : ℚ) ^ 160 := by
            rw [← pow_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk65) (by positivity)
    have hgs_f173 : ∀ l (hl : l < k), gsSqQ Bf l hl ≤ (2 : ℚ) ^ 173 := fun l hl => by
      by_cases hin16 : a ≤ l ∧ l < a + 16
      · have h1 := step0_universal_quotient_bound hchol_f.hdet hchol1.hdet (by omega : a + 16 ≤ k)
          (step0_sameRowBlock_symm hchol1.hdet (by omega) hblk_step) hlov_f
          (fun t ht => hrow_65_160 t (by omega)) (l - a) (by omega)
        have hp : (136 / 100 : ℚ) ^ (16 - 1 - (l - a)) * 65 ≤ (2 : ℚ) ^ 13 :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : 16 - 1 - (l - a) ≤ 15)) (by norm_num)).trans
            step0_siegel_pow_15_mul_65_le
        have h2 : gsSqQ Bf (a + (l - a)) (by omega) ≤ (2 : ℚ) ^ 173 := by
          calc gsSqQ Bf (a + (l - a)) (by omega)
              ≤ (136 / 100 : ℚ) ^ (16 - 1 - (l - a)) * (65 * (2 : ℚ) ^ 160) := h1
            _ = ((136 / 100 : ℚ) ^ (16 - 1 - (l - a)) * 65) * (2 : ℚ) ^ 160 := by ring
            _ ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 160 := mul_le_mul_of_nonneg_right hp (by positivity)
            _ = (2 : ℚ) ^ 173 := by rw [← pow_add]
        have heq : gsSqQ Bf (a + (l - a)) (by omega) = gsSqQ Bf l hl := by congr 1; omega
        rwa [heq] at h2
      · by_cases hin_n : a + 16 ≤ l ∧ l < a + n
        · rw [step0_gsSq_eq_outside_block hchol1.hdet hchol_f.hdet hblk_step (by omega) hl (by omega)]
          have h1 := step0_gsSq_le_rowSqQ hchol1.hdet hl
          have h2 := hrow_65_160 (l - a) (by omega)
          have heq : rowSqQ B1 (a + (l - a)) (by omega) = rowSqQ B1 l hl := by congr 1; omega
          rw [heq] at h2
          exact h1.trans (h2.trans (by
            calc (65 : ℚ) * (2 : ℚ) ^ 160 ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 160 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              _ = (2 : ℚ) ^ 173 := by rw [← pow_add]))
        · rw [step0_gsSq_eq_outside_block hdet_init hchol_f.hdet hblk_f han hl (by omega)]
          exact (hgs_out l hl (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega : eLast + 12 ≤ 173))
    have hrm89 : ∀ r (hr : r < 16), ∀ c : Fin k, (Bf ⟨a + r, by omega⟩ c).natAbs ≤ 2 ^ 89 := fun r hr c => by
      have hrow_r := step0_rowSq_le_of_gsSq hchol_f.hdet hk65 (by omega : a + 16 ≤ k)
        (fun l hl => hgs_f173 l (by omega)) (fun i hi j hj => hchol_f.hmu i j hi hj) (a + r) (by omega)
      exact step0_rowMax_le_of_rowSq (by omega)
        (hrow_r.trans (pow_le_pow_right₀ (by norm_num) (by decide : 173 + 5 ≤ 2 * 89))) c
    have hgs_a_le : gsSqQ Bf a (by omega) ≤ gsSqQ B1 a (by omega) := by
      have hba : bD (gramMat Bf) a = bD (gramMat B1) a := (step0_bD_congr_block hchol1.hdet hchol_f.hdet hblk_step (by omega)).1
      have hba1 : bD (gramMat Bf) (a + 1) ≤ bD (gramMat B1) (a + 1) := hbD_f (a + 1) (by omega)
      have hsp : ∀ (M : Fin k → Fin k → Int), (Matrix.of M).det ≠ 0 →
          (bD (gramMat M) (a + 1) : ℚ) = (bD (gramMat M) a : ℚ) * gsSqQ M a (by omega) := fun M hM => by
        rw [bD_eq_prod_gsSqQ M hM (by omega : a + 1 ≤ k), bD_eq_prod_gsSqQ M hM (by omega : a ≤ k), Fin.prod_univ_castSucc]; rfl
      have hba_pos : (0 : ℚ) < (bD (gramMat B1) a : ℚ) := by
        rw [bD_eq_prod_gsSqQ B1 hchol1.hdet (by omega : a ≤ k)]
        exact Finset.prod_pos fun (j : Fin a) _ => (bStar_props B1 hchol1.hdet j.val (by omega)).2.1
      have hbaQ : (bD (gramMat Bf) a : ℚ) = (bD (gramMat B1) a : ℚ) := by exact_mod_cast hba
      have hba1Q : (bD (gramMat Bf) (a + 1) : ℚ) ≤ (bD (gramMat B1) (a + 1) : ℚ) := by exact_mod_cast hba1
      rw [hsp Bf hchol_f.hdet, hsp B1 hchol1.hdet, hbaQ] at hba1Q
      exact le_of_mul_le_mul_left hba1Q hba_pos
    obtain ⟨B_lll, hdet_lll, hblk_lll, hlov_lll, hgs_eq_lll⟩ := hlll_wit
    have hdmu_s : DMUPrefixEq sb a s1 sf :=
      dmuPrefixEq_of_lllRangeMod (by have := mem.hsb_lt; omega) hk65 (by omega) (by omega) hmf
    refine ⟨sf, r, hpcf, fun ad had hn' => hmf.rdW_eq had (fun hm => hn' (step0_lllRangeMod_imp_s8WorkMod hk65 (by omega) (by decide : 72 ≤ 384) hm)),
      hcsf, ⟨⟨hblk_f, hdet_f_eq, hBm_f, hgs_f213, hrow_fall, hB156_fall, hchol_a, hU_f, dmuPrefixEq_trans hdmu1 hdmu_s⟩,
        hchol_f, hgs_f173, hgs_a_lb, hlov_f, hrm89, ⟨B_lll, hdet_lll, hblk_lll, hlov_lll, hgs_a_le.trans_eq hgs_eq_lll⟩⟩⟩
  let Q6 : State → Prop := fun s =>
    uvec16Inv sb k a n han B_init G U5 false s0 s ∧
    (∃ B_lll : Fin k → Fin k → Int,
      (Matrix.of B_lll).det ≠ 0 ∧ SameRowBlock a n B_init B_lll ∧
      (∀ r (hr : r + 1 < n), gsSqQ B_lll (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + r + 1) (by omega)) ∧
      gsSqQ (stateToMat sb k B_init s) a (by omega) ≤ (1002 / 1000 : ℚ) * gsSqQ B_lll a (by omega))
  have hQ6_mem : ∀ s1 s2, s1.mem = s2.mem → Q6 s1 → Q6 s2 := fun s1 s2 hmem hQ => by
    have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
      dsimp only [stateToMat]; split_ifs
      · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
      · rfl
    exact ⟨uvec16Inv_mem hmem hQ.1, by rw [hB]; exact hQ.2⟩
  have hc6 : CallStep regions image sb M.bPrimRaw 384 CY_U16_PRIM Q5 Q6
      (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
        s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 16) := by
    refine ⟨hQ6_mem, fun s1 ret1 hret1 hpc1 hra1 ⟨hx10', hx11', hx12', hx13'⟩ hQ1 => ?_⟩
    obtain ⟨⟨hblk1, hdet1_abs, hBm1, _, hrow1, hB156_1, hchol1_a, hU1, hdmu1⟩, hchol1, hgs1, hlb1, hlov1, hrm1, hlll_wit⟩ := hQ1
    set B1 := stateToMat sb k B_init s1
    have hG80 : G k ≤ (2 : ℚ) ^ 80 := hGk_le.trans (pow_le_pow_right₀ (by norm_num) (by decide : 73 ≤ 80))
    have hgs213 : ∀ l (hl : l < k), gsSqQ B1 l hl ≤ (2 : ℚ) ^ 213 := fun l hl =>
      (hgs1 l hl).trans (pow_le_pow_right₀ (by norm_num) (by decide : 173 ≤ 213))
    have hrat0 : ∀ r (hr : r < 16), gsSqQ B1 a (by omega) ≤ (2 : ℚ) ^ 13 * gsSqQ B1 (a + r) (by omega) := fun r hr => by
      have hs := step0_siegel_ratio_le (B := B1) (a := a) (b := a + 16) (by omega) (fun i hi hai => by
        have := hlov1 (i - a) (by omega)
        simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
        (u := a) (v := a + r) le_rfl (by omega) (by omega)
      exact hs.trans (mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : a + r - a ≤ 15)).trans (step0_siegel_pow_15_le.trans (by norm_num)))
        (bStar_props B1 hchol1.hdet (a + r) (by omega)).2.1.le)
    have hrat_all : ∀ l r (hl : l ≤ r) (hr : r < 16), gsSqQ B1 (a + l) (by omega) ≤ (2 : ℚ) ^ 50 * gsSqQ B1 (a + r) (by omega) := fun l r hl hr => by
      have hs := step0_siegel_ratio_le (B := B1) (a := a) (b := a + 16) (by omega) (fun i hi hai => by
        have := hlov1 (i - a) (by omega)
        simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
        (u := a + l) (v := a + r) (by omega) (by omega) (by omega)
      exact hs.trans (mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : a + r - (a + l) ≤ 15)).trans (step0_siegel_pow_15_le.trans (by norm_num)))
        (bStar_props B1 hchol1.hdet (a + r) (by omega)).2.1.le)
    obtain ⟨y_ex, hy_nz, hy_le1, hy_le2⟩ := exists_short_primal_blichfeldt (R := B1) (a := a) (q := 16) (by decide) (by omega) hchol1.hdet
    let H16 : ℝ := Real.sqrt ((2 / Real.pi) * (Real.Gamma ((16 : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (16 : ℝ)))
    have hH16_pos : 0 < H16 := Real.sqrt_pos.mpr (by
      have hg : 0 < Real.Gamma ((16 : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by norm_num)
      have hpi : 0 < Real.pi := Real.pi_pos; positivity)
    have hH16_sq : H16 ^ 2 = (2 / Real.pi) * (Real.Gamma ((16 : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (16 : ℝ)) :=
      Real.sq_sqrt (by have hg : 0 < Real.Gamma ((16 : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by norm_num)
                       have hpi : 0 < Real.pi := Real.pi_pos; positivity)
    obtain ⟨sf, Bf, rf, hpcf, hmf, hcsf, hblk_s, _, hdet_sf_abs, hrm_sf, hBm_sf, hbstep, hmin_prim⟩ :=
      step0_primalSvpRaw_tight hM.hPrimRaw hM.hS (by have := hM.hbPrimRaw; omega) mem hk1 hk65
        (by omega : a + 16 ≤ k) (by decide : 2 ≤ 16) (by decide : 16 ≤ 28) (by decide : 89 ≤ 156)
        hchol1 hG80 hgs213 hlb1 hrat0 hrat_all hrm1 step0_aBound16_lt_10100
        (step0_rtop_lll16_primal_wide (by decide : 1 ≤ 16) le_rfl (by omega) hk65 hchol1 hG80 hgs213 hlb1 hlov1)
        hH16_pos ⟨y_ex, hy_nz, hy_le1, by rw [hH16_sq]; exact hy_le2⟩
        (fun j' _ => rfl) (fun _ _ _ _ => rfl) hBm1 hret1 hpc1 hra1 hx10' hx11' hx12' hx13'
    have hBf_eq : stateToMat sb k B_init sf = Bf := funext fun r => funext fun c => by
      dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm_sf r.val r.isLt c.val c.isLt
    have hdet_fnz : (Matrix.of Bf).det ≠ 0 := fun hz => by
      rw [hz, abs_zero] at hdet_sf_abs; exact hchol1.hdet (abs_eq_zero.mp hdet_sf_abs.symm)
    have hrm_sf103 : ∀ t (ht : t < 16), ∀ c : Fin k, (Bf ⟨a + t, by omega⟩ c).natAbs ≤ 2 ^ 103 := fun t ht c => by
      simpa only [le_rfl, ↓reduceIte] using hrm_sf t ht c
    obtain ⟨hblk_f, hgs_f, hrow_f, hB156_f⟩ :=
      step0_raw_post_inv_bounds hk65 han le_rfl (by omega) le_rfl
        hchol1.hdet hdet_sf_abs hblk1 hblk_s hrm_sf103 hrow1 hB156_1 hgs213
    have hdev_a := step0_dev_congr_block hchol1.hdet hdet_fnz hblk_s (by omega) (by omega : a ≤ k) (Or.inl (by omega))
    have hdev_an := step0_dev_congr_block hchol1.hdet hdet_fnz hblk_s (by omega) (by omega : a + n ≤ k) (Or.inr (by omega))
    have hU5 : UVecOptValid n (subHalfDev Bf a n) U5 := by
      simpa only [U5, Nat.add_zero] using
        uvecOptValid_sub_primal (by decide : 2 ≤ 16) (by omega : 0 + 16 ≤ n) han
          hchol1.hdet hdet_fnz step0_log_h16_eff_le hdev_a hdev_an hU1 hbstep
    have hdmu_s : DMUPrefixEq sb a s1 sf :=
      dmuPrefixEq_of_svpRawMod (by have := mem.hsb_lt; omega) hk65 (by omega) hmf
    have hchol_a : FPCholeskyInvTight Bf (fun i j' => getS sf (muTriAddr sb i j') 7)
        (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
      step0_chol_prefix_congr hchol1_a hdet_fnz
        (fun i hi hia => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega)) hdmu_s.1 hdmu_s.2
    have hgs_bf_le : gsSqQ Bf a (by omega) ≤ (1002 / 1000 : ℚ) * gsSqQ B1 a (by omega) := by
      let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
      have he0Q : fpProjQForm B1 a 16 (by omega) e0 = gsSqQ B1 a (by omega) := by
        unfold fpProjQForm; rw [Finset.sum_eq_single 0]
        · simp only [show 0 < 16 by decide, ↓reduceDIte, Nat.add_zero, e0, ↓reduceIte, Int.cast_one]
          rw [Finset.sum_eq_zero (fun t ht => by
            have ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
            simp only [h2, ↓reduceDIte, show t ≠ 0 by omega, ↓reduceIte, Int.cast_zero, zero_mul])]
          ring
        · intro r hr hne; have hr' := Finset.mem_range.mp hr; rw [dite_eq_left hr']; dsimp only [e0]; rw [ite_eq_right hne, Int.cast_zero, zero_add]
          rw [Finset.sum_eq_zero (fun t ht => by
            have ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
            simp only [h2, ↓reduceDIte, show t ≠ 0 by omega, ↓reduceIte, Int.cast_zero, zero_mul])]
          ring
        · intro h; exact absurd (Finset.mem_range.mpr (by decide)) h
      have hR := hmin_prim e0 ⟨0, by decide, by decide⟩
      rw [gsSq_rowToCol_eq_gsSqQ Bf hdet_fnz (by omega), he0Q] at hR
      have hR' : ((gsSqQ Bf a (by omega) : ℚ) : ℝ) ≤ (((1002 / 1000 : ℚ) * gsSqQ B1 a (by omega) : ℚ) : ℝ) := by
        simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hR
      exact Rat.cast_le.mp hR'
    obtain ⟨B_lll, hdet_lll, hblk_lll, hlov_lll, hgs_le_lll⟩ := hlll_wit
    refine ⟨sf, rf.mono (step0_cyU16Prim_le hk65 (by decide) le_rfl) (step0_cyU16Prim_le hk65 (by decide) le_rfl),
      hpcf, fun ad had hn' => hmf.rdW_eq had (fun hm' => hn' (step0_s8WorkMod_mono (by decide : 320 ≤ 384)
        (step0_svpRawMod_imp_s8WorkMod hk65 (by omega) (by decide) hm'))),
      hcsf, ?_⟩
    dsimp only [Q6, uvec16Inv]; rw [hBf_eq]
    exact ⟨⟨hblk_f, hdet_sf_abs.trans hdet1_abs, hBm_sf, hgs_f, hrow_f, hB156_f, hchol_a, hU5, dmuPrefixEq_trans hdmu1 hdmu_s⟩,
      ⟨B_lll, hdet_lll, hblk_lll, hlov_lll, hgs_bf_le.trans (mul_le_mul_of_nonneg_left hgs_le_lll (by norm_num))⟩⟩
  obtain ⟨sf, rf, hpcf, hmf, hcsf, hQf, hlll_f⟩ :=
    fpUVec16Primal_spec hslice hM hmy mem hn17 (by omega : a + n ≤ 65) hret
      (fun _ _ hmem hI => uvec16Inv_mem hmem hI)
      (fun s1 hme => uvec16Inv_of_stk_memExcept mem.hsb_lt hk65 (by decide : 440 ≤ 504) hme hI0)
      hc0 hc1 hc2 hc3 hc4 hc5 hc6 hpc hra hx10 hx11 hx12 hx13
  obtain ⟨hblk_f, hdet_f_abs, hBm_f, hgs_f, hrow_f, hB156_f, hchol_f, hU5_f, hdmu_f⟩ := hQf
  have hget1 : getOpt U5 1 = some (uvec16LogBound_136 n) := by
    have h := List.all_eq_true.mp check_uvec16_primal_all (n - 17) (List.mem_range.mpr (by omega))
    rw [show 17 + (n - 17) = n by omega] at h
    exact beq_iff_eq.mp h
  have hbound : gsSq (rowToCol (stateToMat sb k B_init sf)) a ≤
      ((hmCeil100k n : ℝ) / 100000) ^ 2 *
        (∏ i ∈ Finset.range n, gsSq (rowToCol (stateToMat sb k B_init sf)) (a + i)) ^ ((1 : ℝ) / (n : ℝ)) := by
    have hv := hU5_f.2 1 (by omega) _ hget1
    simp only [Bool.false_eq_true, ↓reduceIte] at hv
    have hexp := Real.exp_le_exp.mpr hv
    rw [subHalfDev_one_exp (by omega) han hchol_f.hdet] at hexp
    have hP_pos : 0 < (∏ i ∈ Finset.range n, gsSq (rowToCol (stateToMat sb k B_init sf)) (a + i)) ^ ((1 : ℝ) / (2 * (n : ℝ))) :=
      Real.rpow_pos_of_pos (Finset.prod_pos fun i hi => by
        have := Finset.mem_range.mp hi
        rw [gsSq_rowToCol_eq_gsSqQ _ hchol_f.hdet (by omega)]
        exact_mod_cast (bStar_props _ hchol_f.hdet (a + i) (by omega)).2.1) _
    have hle1 := (div_le_iff₀ hP_pos).mp hexp
    have hprod_nn : 0 ≤ ∏ i ∈ Finset.range n, gsSq (rowToCol (stateToMat sb k B_init sf)) (a + i) :=
      Finset.prod_nonneg fun i hi => by
        have := Finset.mem_range.mp hi
        rw [gsSq_rowToCol_eq_gsSqQ _ hchol_f.hdet (by omega)]
        exact_mod_cast (bStar_props _ hchol_f.hdet (a + i) (by omega)).2.1.le
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle1 2
    have hP_sq : ((∏ i ∈ Finset.range n, gsSq (rowToCol (stateToMat sb k B_init sf)) (a + i)) ^ ((1 : ℝ) / (2 * (n : ℝ)))) ^ 2 =
        (∏ i ∈ Finset.range n, gsSq (rowToCol (stateToMat sb k B_init sf)) (a + i)) ^ ((1 : ℝ) / (n : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hprod_nn,
          show (1 : ℝ) / (2 * (n : ℝ)) * (2 : Nat) = 1 / (n : ℝ) by push_cast; ring]
    rw [mul_pow, Real.sq_sqrt (by
          rw [gsSq_rowToCol_eq_gsSqQ _ hchol_f.hdet (by omega)]
          exact_mod_cast (bStar_props _ hchol_f.hdet a (by omega)).2.1.le), hP_sq] at hsq
    have hexp_le := exp_u16_136_le hn17 hn28
    have hhm : ((expU16List_136[n - 17]?).getD 284085 : ℝ) / 100000 = (hmCeil100k n : ℝ) / 100000 := by
      unfold hmCeil100k; rw [ite_eq_right (by omega)]
    rw [hhm] at hexp_le
    have hP2_nn : 0 ≤ (∏ i ∈ Finset.range n, gsSq (rowToCol (stateToMat sb k B_init sf)) (a + i)) ^ ((1 : ℝ) / (n : ℝ)) :=
      Real.rpow_nonneg (Finset.prod_nonneg fun i hi => by
        have := Finset.mem_range.mp hi
        rw [gsSq_rowToCol_eq_gsSqQ _ hchol_f.hdet (by omega)]
        exact_mod_cast (bStar_props _ hchol_f.hdet (a + i) (by omega)).2.1.le) _
    exact hsq.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 2) hP2_nn)
  have hcy : 10 ^ 18 + CY_SWEEP_P16 + CY_SWEEP_D16 + CY_SWEEP_P16 + CY_SWEEP_D16 +
      10 ^ 18 + CY_U16_PRIM + 70 ≤ CY_UVEC16 := by
    unfold CY_SWEEP_P16 CY_SWEEP_D16 CY_U16_PRIM CY_UVEC16; decide
  exact ⟨sf, stateToMat sb k B_init sf, rf.mono hcy hcy, hpcf, hmf, hcsf, hblk_f, hdet_f_abs,
    hBm_f, hgs_f, hrow_f, hB156_f, hchol_f, hbound, hlll_f, hdmu_f⟩

end Submission.Tower
