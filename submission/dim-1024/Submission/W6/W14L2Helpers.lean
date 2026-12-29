import Submission.W6.W13PLZDualPrimal
import Submission.W6.W14DPConsts

/-!
# Wave-14 Locked Precision Constants & Shifted `L2-W13` `DW5` Helpers (`W14L2Helpers`)

Clean, lightweight leaf module importing ONLY `W13PLZDualPrimal` (`0` edits to upstream files):
1. Locked Phase-1 Q24 precision constants shared by `W14L2Certs`, `W14DPTopCerts`, and `W14DualExec`:
   - `EPS_DUAL_W14_Q24 := 10807` (`EPS_FP_NAT = 4096` + `6711` for Mode B `η = 1e-4` squared distortion)
   - `EPS_TOP_172 := 73650` (`133 ≤ s ≤ 172`, `init = tol = 2^{47}`)
   - `EPS_TOP_175 := 268359` (`173 ≤ s ≤ 175`, `init = tol = 2^{49}`)
2. Exact `t`-shifted `L2-W13` `DW5` bin combiners (`s ∈ [97, 160]`, `b_prev = 96`, `m = s - 96`):
   Under `t0Q24 / D24 ≤ (∑_{j < s} z j) / s ≤ t1Q24 / D24` (`t1Q24 ≤ lnGbLoLit180 s`), shifting
   `z' j := z j - S / s` and `lgsR' := lgsR - S / s` gives:
   - `lgsR' - z' u = lgsR - z u` (exact `theta3` invariance),
   - `∑_{j < s} z' j = 0` (`pTotLo = pTotHi = 0`, eliminating `P_m` / `P_s` decoupling!),
   - `lnGbLoShifted s t1Q24 k := if k = s then lnGbLoLit180 s - t1Q24 else lnGbLoLit180 k`,
   - `lgsR' ≤ (lnGbHiLit180 s + EPS_TOP_Q24 - t0Q24) / D24` and identical `tailU16`.
   Calls `W13PLZDualPrimal.w13PLZInnerBinValid_of_split` verbatim!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000

namespace HermiteSVP.W14.L2Helpers

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs
open HermiteSVP.W6.MathBase HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase
open HermiteSVP.W8.BellmanCert HermiteSVP.W8.BellmanFast HermiteSVP.W8.Poly180
open HermiteSVP.W12.Helpers
open HermiteSVP.W13.PLZBellman
open HermiteSVP.W14.DualPrimal

/-! ## Section 1: Locked Phase-1 Q24 Precision Constants (re-exported from `W14DPConsts`) -/

/-! ## Section 2: Exact `t`-Shifted `L2` Polytope Reduction (`z' j := z j - S / s`) -/

/-- Shifted lower Cohn–Elkies lookup table for `t`-bin upper bound `t1Q24 ≤ lnGbLoLit180 s`. -/
def lnGbLoShifted (s t1Q24 : Nat) (k : Nat) : Nat :=
  if k = s then lnGbLoLit180 s - t1Q24 else lnGbLoLit180 k

/-- Exact `t`-shifted `W8Dm2HkzHyp` on `z' j := z j - (∑_{i < s} z i) / s` with `pTotLo = pTotHi = 0`! -/
theorem W8Dm2HkzHyp.ofL2Shifted {s t1Q24 : Nat}
    (hs97 : 97 ≤ s) (hs160 : s ≤ 160) (ht1_le : t1Q24 ≤ lnGbLoLit180 s)
    {z : Nat → ℝ}
    (hyp : W6BlockHyp s 96 (s - 96) false 0 none 25 z)
    (hpHi : ∑ j ∈ Finset.Ico 0 s, z j ≤ (((s : Int) * (t1Q24 : Int) : Int) : ℝ) / (D24 : ℝ)) :
    let avg : ℝ := (∑ j ∈ Finset.Ico 0 s, z j) / (s : ℝ)
    W8Dm2HkzHyp lnGbHiLit180 (lnGbLoShifted s t1Q24) s (s - 96) LN_LLL_Q24 LN_LOVASZ_Q24
      0 0 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) (fun j => z j - avg) := by
  intro avg
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD24 : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
  have havg_le : avg ≤ (t1Q24 : ℝ) / (D24 : ℝ) := by
    have h1 : ∑ j ∈ Finset.Ico 0 s, z j ≤ (s : ℝ) * ((t1Q24 : ℝ) / (D24 : ℝ)) := by
      simpa only [Int.cast_mul, Int.cast_natCast, mul_div_assoc] using hpHi
    exact (div_le_iff₀ hs_pos).mpr (by linarith)
  have hsum_zero : ∑ j ∈ Finset.Ico 0 s, (z j - avg) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
    dsimp only [avg]; field_simp [hs_pos.ne']; ring
  refine
    { hm_ge := by omega
      hm_lt := by omega
      hprefix := fun r hr1 hrs => by
        have h := hyp.hprefix r hr1 hrs
        have h1 : lnGbHiLit180 r = lnGbCENat160 r := by
          rw [lnGbHiLit180_eq_all r, lnGbCENat180_eq_160 (by omega)]
        have h2 : lnGbLoLit180 s = lnGbCENat160Lo s := lnGbCENat180Lo_eq_160 hs160
        rw [← h1, ← h2] at h
        have hsh_s : (lnGbLoShifted s t1Q24 s : Int) = (lnGbLoLit180 s : Int) - (t1Q24 : Int) := by
          unfold lnGbLoShifted; rw [if_pos rfl, Int.ofNat_sub ht1_le]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
        have hr_avg : (r : ℝ) * avg ≤ (r : ℝ) * ((t1Q24 : ℝ) / (D24 : ℝ)) :=
          mul_le_mul_of_nonneg_left havg_le (Nat.cast_nonneg r)
        have hrew : ((r : Int) * ((lnGbHiLit180 r : Int) + EPS_TOP_Q24 -
            ((lnGbLoShifted s t1Q24 s : Int) + EPS_TOP_LO_Q24)) : ℝ) / (D24 : ℝ) =
            ((r : Int) * ((lnGbHiLit180 r : Int) + EPS_TOP_Q24 -
              ((lnGbLoLit180 s : Int) + EPS_TOP_LO_Q24)) : ℝ) / (D24 : ℝ) +
            (r : ℝ) * ((t1Q24 : ℝ) / (D24 : ℝ)) := by
          rw [hsh_s]; push_cast; ring
        rw [hrew]; linarith
      hsplit_U := by
        have h := hyp.hsplit_U (by decide)
        have hL : ∑ j ∈ Finset.Ico 0 (s - 96), (z j - avg) =
            (∑ j ∈ Finset.Ico 0 (s - 96), z j) - ((s - 96 : Nat) : ℝ) * avg := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
        have hR : ∑ j ∈ Finset.Ico (s - 96) s, (z j - avg) =
            (∑ j ∈ Finset.Ico (s - 96) s, z j) - ((s - (s - 96) : Nat) : ℝ) * avg := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        rw [hL, hR]; linarith
      hlov_lo := fun i hi => by
        have h := hyp.hlovasz_lo (by decide) i hi; linarith
      hlov_hi := fun i hi1 hi2 => by
        have h := hyp.hlovasz_hi (by decide) i hi1 hi2; linarith
      hce_lo := fun i hi k hk1 hk2 => by
        have h := hyp.hce_lo (by decide) i hi k hk1 hk2
        have h1 : lnGbHiLit180 k = lnGbCENat160 k := by
          rw [lnGbHiLit180_eq_all k, lnGbCENat180_eq_160 (by omega)]
        rw [← h1] at h
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          show i + k - (i + 1) = k - 1 by omega]
        linarith
      hce_hi := fun i hi1 hi2 k hk1 hk2 => by
        have h := hyp.hce_hi (by decide) i hi1 hi2 k hk1 hk2
        have h1 : lnGbHiLit180 k = lnGbCENat160 k := by
          rw [lnGbHiLit180_eq_all k, lnGbCENat180_eq_160 (by omega)]
        rw [← h1] at h
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          show i + k - (i + 1) = k - 1 by omega]
        linarith
      hbdry := by have h := hyp.hbdry_lll (by decide); linarith
      htot_lo := by rw [hsum_zero]; simp
      htot_hi := by rw [hsum_zero]; simp }

private theorem l2_shifted_tail_bound {s t0Q24 : Nat} (hs97 : 97 ≤ s) (hs160 : s ≤ 160)
    {z : Nat → ℝ}
    (hyp : W6BlockHyp s 96 (s - 96) false 0 none 25 z)
    (hpLo : (((s : Int) * (t0Q24 : Int) : Int) : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 s, z j) :
    let avg : ℝ := (∑ j ∈ Finset.Ico 0 s, z j) / (s : ℝ)
    z (s - 1) - avg ≤
      (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int)) : ℝ) / (D16 : ℝ) := by
  intro avg
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have havg_ge : (t0Q24 : ℝ) / (D24 : ℝ) ≤ avg := by
    have h1 : (s : ℝ) * ((t0Q24 : ℝ) / (D24 : ℝ)) ≤ ∑ j ∈ Finset.Ico 0 s, z j := by
      simpa only [Int.cast_mul, Int.cast_natCast, mul_div_assoc] using hpLo
    exact (le_div_iff₀ hs_pos).mpr (by linarith)
  have htail := hyp.hinner_tail rfl
  rw [← lnGbCENat180_eq_160 hs160, ← lnGbHiLit180_eq_all s] at htail
  have hle : z (s - 1) - avg ≤ (((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int) : Int) : ℝ) / (D24 : ℝ) := by
    push_cast at htail ⊢; rw [sub_div]; linarith
  exact hle.trans (le_q24ToQ16Ceil _)

/-! ## Section 3: Per-Bin Shifted `L2-W13` `DW5` Combiners (`of_4`, `of_5`, `of_unif`, `merge`, `global`) -/

/-- Shifted `L2` `DW5` validity on `t ∈ [t0Q24, t1Q24]` and shifted prefix bin `pm' ∈ [pmLo16/D16, pmHi16/D16]`. -/
def W14L2ShiftedDW5BinValid (s t0Q24 t1Q24 cap : Nat) (pmLo16 pmHi16 : Int) : Prop :=
  ∀ (z : Nat → ℝ) (lgsR : ℝ),
    W6BlockHyp s 96 (s - 96) false 0 none 25 z →
    lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ) →
    (((s : Int) * (t0Q24 : Int) : Int) : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 s, z j →
    ∑ j ∈ Finset.Ico 0 s, z j ≤ (((s : Int) * (t1Q24 : Int) : Int) : ℝ) / (D24 : ℝ) →
    (pmLo16 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 (s - 96), (z j - (∑ i ∈ Finset.Ico 0 s, z i) / (s : ℝ)) →
    ∑ j ∈ Finset.Ico 0 (s - 96), (z j - (∑ i ∈ Finset.Ico 0 s, z i) / (s : ℝ)) ≤ (pmHi16 : ℝ) / (D16 : ℝ) →
    ∃ caps : DW5Caps,
      DW5LogBoundsCap s 18 z lgsR caps ∧
      w6EnumCyFn s caps.toFn + 7 * w6EnumCyFn s (caps.div 1000000).toFn ≤ cap

private theorem shifted_lgsR_le {s t0Q24 : Nat} (hs97 : 97 ≤ s) (hs160 : s ≤ 160)
    {z : Nat → ℝ} {lgsR : ℝ}
    (hlgs : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ))
    (hpLo : (((s : Int) * (t0Q24 : Int) : Int) : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 s, z j) :
    lgsR - (∑ i ∈ Finset.Ico 0 s, z i) / (s : ℝ) ≤
      (((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int) : Int) : ℝ) / (D24 : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have havg_ge : (t0Q24 : ℝ) / (D24 : ℝ) ≤ (∑ i ∈ Finset.Ico 0 s, z i) / (s : ℝ) := by
    have h1 : (s : ℝ) * ((t0Q24 : ℝ) / (D24 : ℝ)) ≤ ∑ i ∈ Finset.Ico 0 s, z i := by
      simpa only [Int.cast_mul, Int.cast_natCast, mul_div_assoc] using hpLo
    exact (le_div_iff₀ hs_pos).mpr (by linarith)
  have hlgs' : lgsR ≤ (((lnGbHiLit180 s : Int) + EPS_TOP_Q24 : Int) : ℝ) / (D24 : ℝ) := by
    rw [lnGbHiLit180_eq_all s, lnGbCENat180_eq_160 hs160]; unfold EPS_TOP_Q24; push_cast at hlgs ⊢; exact hlgs
  push_cast at hlgs' ⊢; rw [sub_div]; linarith

private theorem shifted_log_eq {jStart s c : Nat} {z : Nat → ℝ} {lgsR avg : ℝ} :
    (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-((lgsR - avg) - (z u - avg))))) =
    (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) :=
  congrArg (fun x => (c : ℝ) + x)
    (Finset.sum_congr rfl fun u _ => by rw [show -((lgsR - avg) - (z u - avg)) = -(lgsR - z u) by ring])

theorem w14L2ShiftedDW5Bin_of_4 {s t0Q24 t1Q24 b0 b24 b32 b44 n0 n24 n32 n44 cap : Nat}
    {pmLo16 pmHi16 : Int}
    (hs97 : 97 ≤ s) (hs160 : s ≤ 160) (ht1_le : t1Q24 ≤ lnGbLoLit180 s)
    (h0  : W12InnerBinValid lnGbHiLit180 (lnGbLoShifted s t1Q24) s (s - 96) 0  18 b0  LN_LLL_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int)) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int))) pmLo16 pmHi16)
    (h24 : W12InnerBinValid lnGbHiLit180 (lnGbLoShifted s t1Q24) s (s - 96) 24 18 b24 LN_LLL_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int)) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int))) pmLo16 pmHi16)
    (h32 : W12InnerBinValid lnGbHiLit180 (lnGbLoShifted s t1Q24) s (s - 96) 32 18 b32 LN_LLL_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int)) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int))) pmLo16 pmHi16)
    (h44 : W12InnerBinValid lnGbHiLit180 (lnGbLoShifted s t1Q24) s (s - 96) 44 18 b44 LN_LLL_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int)) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int))) pmLo16 pmHi16)
    (hexp : (expMulCheckNat 1 b0 D24 n0 1 && expMulCheckNat 1 b24 D24 n24 1 &&
             expMulCheckNat 1 b32 D24 n32 1 && expMulCheckNat 1 b44 D24 n44 1) = true)
    (hcy : w6EnumCyFn s (DW5Caps.mk n0 n0 n24 n32 n44).toFn +
           7 * w6EnumCyFn s ((DW5Caps.mk n0 n0 n24 n32 n44).div 1000000).toFn ≤ cap) :
    W14L2ShiftedDW5BinValid s t0Q24 t1Q24 cap pmLo16 pmHi16 := by
  intro z lgsR hyp hlgs hpLo hpHi hpmLo hpmHi
  set avg : ℝ := (∑ i ∈ Finset.Ico 0 s, z i) / (s : ℝ)
  have hypS := W8Dm2HkzHyp.ofL2Shifted hs97 hs160 ht1_le hyp hpHi
  have htail := l2_shifted_tail_bound hs97 hs160 hyp hpLo
  have hlgsS := shifted_lgsR_le hs97 hs160 hlgs hpLo
  exact w12_l2_dw5_of_4
    (by obtain ⟨c, hc, h18, hl⟩ := h0  (fun j => z j - avg) (lgsR - avg) hypS htail hlgsS hpmLo hpmHi
        rw [shifted_log_eq] at hl; exact ⟨c, hc, h18, hl⟩)
    (by obtain ⟨c, hc, h18, hl⟩ := h24 (fun j => z j - avg) (lgsR - avg) hypS htail hlgsS hpmLo hpmHi
        rw [shifted_log_eq] at hl; exact ⟨c, hc, h18, hl⟩)
    (by obtain ⟨c, hc, h18, hl⟩ := h32 (fun j => z j - avg) (lgsR - avg) hypS htail hlgsS hpmLo hpmHi
        rw [shifted_log_eq] at hl; exact ⟨c, hc, h18, hl⟩)
    (by obtain ⟨c, hc, h18, hl⟩ := h44 (fun j => z j - avg) (lgsR - avg) hypS htail hlgsS hpmLo hpmHi
        rw [shifted_log_eq] at hl; exact ⟨c, hc, h18, hl⟩)
    hexp hcy

theorem w14L2ShiftedDW5Bin_of_5 {s t0Q24 t1Q24 b0 b16 b24 b32 b44 n0 n16 n24 n32 n44 cap : Nat}
    {pmLo16 pmHi16 : Int}
    (hs97 : 97 ≤ s) (hs160 : s ≤ 160) (ht1_le : t1Q24 ≤ lnGbLoLit180 s)
    (h0  : W12InnerBinValid lnGbHiLit180 (lnGbLoShifted s t1Q24) s (s - 96) 0  18 b0  LN_LLL_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int)) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int))) pmLo16 pmHi16)
    (h16 : W12InnerBinValid lnGbHiLit180 (lnGbLoShifted s t1Q24) s (s - 96) 16 18 b16 LN_LLL_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int)) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int))) pmLo16 pmHi16)
    (h24 : W12InnerBinValid lnGbHiLit180 (lnGbLoShifted s t1Q24) s (s - 96) 24 18 b24 LN_LLL_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int)) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int))) pmLo16 pmHi16)
    (h32 : W12InnerBinValid lnGbHiLit180 (lnGbLoShifted s t1Q24) s (s - 96) 32 18 b32 LN_LLL_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int)) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int))) pmLo16 pmHi16)
    (h44 : W12InnerBinValid lnGbHiLit180 (lnGbLoShifted s t1Q24) s (s - 96) 44 18 b44 LN_LLL_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int)) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int))) pmLo16 pmHi16)
    (hexp : (expMulCheckNat 1 b0 D24 n0 1 && expMulCheckNat 1 b16 D24 n16 1 &&
             expMulCheckNat 1 b24 D24 n24 1 && expMulCheckNat 1 b32 D24 n32 1 &&
             expMulCheckNat 1 b44 D24 n44 1) = true)
    (hcy : w6EnumCyFn s (DW5Caps.mk n0 n16 n24 n32 n44).toFn +
           7 * w6EnumCyFn s ((DW5Caps.mk n0 n16 n24 n32 n44).div 1000000).toFn ≤ cap) :
    W14L2ShiftedDW5BinValid s t0Q24 t1Q24 cap pmLo16 pmHi16 := by
  intro z lgsR hyp hlgs hpLo hpHi hpmLo hpmHi
  set avg : ℝ := (∑ i ∈ Finset.Ico 0 s, z i) / (s : ℝ)
  have hypS := W8Dm2HkzHyp.ofL2Shifted hs97 hs160 ht1_le hyp hpHi
  have htail := l2_shifted_tail_bound hs97 hs160 hyp hpLo
  have hlgsS := shifted_lgsR_le hs97 hs160 hlgs hpLo
  exact w12_l2_dw5_of_5
    (by obtain ⟨c, hc, h18, hl⟩ := h0  (fun j => z j - avg) (lgsR - avg) hypS htail hlgsS hpmLo hpmHi
        rw [shifted_log_eq] at hl; exact ⟨c, hc, h18, hl⟩)
    (by obtain ⟨c, hc, h18, hl⟩ := h16 (fun j => z j - avg) (lgsR - avg) hypS htail hlgsS hpmLo hpmHi
        rw [shifted_log_eq] at hl; exact ⟨c, hc, h18, hl⟩)
    (by obtain ⟨c, hc, h18, hl⟩ := h24 (fun j => z j - avg) (lgsR - avg) hypS htail hlgsS hpmLo hpmHi
        rw [shifted_log_eq] at hl; exact ⟨c, hc, h18, hl⟩)
    (by obtain ⟨c, hc, h18, hl⟩ := h32 (fun j => z j - avg) (lgsR - avg) hypS htail hlgsS hpmLo hpmHi
        rw [shifted_log_eq] at hl; exact ⟨c, hc, h18, hl⟩)
    (by obtain ⟨c, hc, h18, hl⟩ := h44 (fun j => z j - avg) (lgsR - avg) hypS htail hlgsS hpmLo hpmHi
        rw [shifted_log_eq] at hl; exact ⟨c, hc, h18, hl⟩)
    hexp hcy

theorem w14L2ShiftedDW5Bin_of_unif {s t0Q24 t1Q24 boundQ24 N_cap cap : Nat}
    {pmLo16 pmHi16 : Int}
    (hs97 : 97 ≤ s) (hs160 : s ≤ 160) (ht1_le : t1Q24 ≤ lnGbLoLit180 s)
    (h0 : W12InnerBinValid lnGbHiLit180 (lnGbLoShifted s t1Q24) s (s - 96) 0 18 boundQ24 LN_LLL_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int)) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int))) pmLo16 pmHi16)
    (hexp : expMulCheckNat 1 boundQ24 D24 N_cap 1 = true)
    (hcy : w6EnumCyFn s (DW5Caps.unif N_cap).toFn +
           7 * w6EnumCyFn s ((DW5Caps.unif N_cap).div 1000000).toFn ≤ cap) :
    W14L2ShiftedDW5BinValid s t0Q24 t1Q24 cap pmLo16 pmHi16 := by
  intro z lgsR hyp hlgs hpLo hpHi hpmLo hpmHi
  set avg : ℝ := (∑ i ∈ Finset.Ico 0 s, z i) / (s : ℝ)
  have hypS := W8Dm2HkzHyp.ofL2Shifted hs97 hs160 ht1_le hyp hpHi
  have htail := l2_shifted_tail_bound hs97 hs160 hyp hpLo
  have hlgsS := shifted_lgsR_le hs97 hs160 hlgs hpLo
  exact w12_l2_dw5_of_unif
    (by obtain ⟨c, hc, h18, hl⟩ := h0 (fun j => z j - avg) (lgsR - avg) hypS htail hlgsS hpmLo hpmHi
        rw [shifted_log_eq] at hl; exact ⟨c, hc, h18, hl⟩)
    hexp hcy

theorem w14L2ShiftedDW5Bin_merge {s t0Q24 t1Q24 cap : Nat} {a b b' c : Int}
    (hb : b' ≤ b)
    (h1 : W14L2ShiftedDW5BinValid s t0Q24 t1Q24 cap a b)
    (h2 : W14L2ShiftedDW5BinValid s t0Q24 t1Q24 cap b' c) :
    W14L2ShiftedDW5BinValid s t0Q24 t1Q24 cap a c := by
  intro z lgsR hyp hlgs hpLo hpHi ha hc
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  by_cases hle : ∑ j ∈ Finset.Ico 0 (s - 96), (z j - (∑ i ∈ Finset.Ico 0 s, z i) / (s : ℝ)) ≤ (b : ℝ) / (D16 : ℝ)
  · exact h1 z lgsR hyp hlgs hpLo hpHi ha hle
  · have hbR : (b' : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    exact h2 z lgsR hyp hlgs hpLo hpHi ((div_le_div_of_nonneg_right hbR hD16.le).trans (by linarith)) hc

theorem w14L2ShiftedDW5Bin_global {s t0Q24 t1Q24 cap : Nat} {lo hi : Int}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hs97 : 97 ≤ s) (hs160 : s ≤ 160) (ht1_le : t1Q24 ≤ lnGbLoLit180 s)
    (hyp : W6BlockHyp s 96 (s - 96) false 0 none 25 z)
    (hlgs : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ))
    (hpLo : (((s : Int) * (t0Q24 : Int) : Int) : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 s, z j)
    (hpHi : ∑ j ∈ Finset.Ico 0 s, z j ≤ (((s : Int) * (t1Q24 : Int) : Int) : ℝ) / (D24 : ℝ))
    (hlo : lo ≤ prefLo16Of lnGbHiLit180 (lnGbLoShifted s t1Q24) s 0 (s - 96))
    (hhi : q24ToQ16Ceil ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ≤ hi)
    (hbin : W14L2ShiftedDW5BinValid s t0Q24 t1Q24 cap lo hi) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap s 18 z lgsR caps ∧
      w6EnumCyFn s caps.toFn + 7 * w6EnumCyFn s (caps.div 1000000).toFn ≤ cap := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  set avg : ℝ := (∑ i ∈ Finset.Ico 0 s, z i) / (s : ℝ)
  set z' : Nat → ℝ := fun j => z j - avg
  have hypS := W8Dm2HkzHyp.ofL2Shifted hs97 hs160 ht1_le hyp hpHi
  have hPmLo : (lo : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 (s - 96), z' j :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hlo) hD16.le).trans (prefLo16Of_le hypS (by omega))
  have hPmHi : ∑ j ∈ Finset.Ico 0 (s - 96), z' j ≤ (hi : ℝ) / (D16 : ℝ) := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsp : ∑ j ∈ Finset.Ico 0 (s - 96), z' j + ∑ j ∈ Finset.Ico (s - 96) s, z' j =
        ∑ j ∈ Finset.Ico 0 s, z' j := by
      have hu : Finset.Ico 0 (s - 96) ∪ Finset.Ico (s - 96) s = Finset.Ico 0 s := by
        ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.Ico 0 (s - 96)) (Finset.Ico (s - 96) s) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          have := (Finset.mem_Ico.mp h1).2; have := (Finset.mem_Ico.mp h2).1; omega
      rw [← Finset.sum_union hdisj, hu]
    have htot0 : ∑ j ∈ Finset.Ico 0 s, z' j = 0 := by
      simp only [z', Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
      dsimp only [avg]; field_simp [hs_pos.ne']; ring
    have hu := hypS.hsplit_U
    push_cast at hu; rw [mul_div_assoc] at hu
    have hcast : ((s - (s - 96) : Nat) : ℝ) = (s : ℝ) - ((s - 96 : Nat) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hcast] at hu
    have hrew : ((s : ℝ) - ((s - 96 : Nat) : ℝ)) * (∑ j ∈ Finset.Ico 0 (s - 96), z' j) -
        ((s - 96 : Nat) : ℝ) * (∑ j ∈ Finset.Ico (s - 96) s, z' j) =
        (s : ℝ) * (∑ j ∈ Finset.Ico 0 (s - 96), z' j) -
        ((s - 96 : Nat) : ℝ) * (∑ j ∈ Finset.Ico 0 (s - 96), z' j + ∑ j ∈ Finset.Ico (s - 96) s, z' j) := by ring
    have h1 : (s : ℝ) * (∑ j ∈ Finset.Ico 0 (s - 96), z' j) ≤
        (s : ℝ) * ((((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) : ℝ) / (D24 : ℝ)) := by
      rw [hsp, htot0, mul_zero, sub_zero] at hrew
      dsimp only [z', avg] at hrew ⊢
      push_cast at hu ⊢
      linarith [hrew, hu]
    have hdiv := div_le_div_of_nonneg_right h1 hs_pos.le
    rw [mul_div_cancel_left₀ _ hs_pos.ne', mul_div_cancel_left₀ _ hs_pos.ne'] at hdiv
    exact hdiv.trans ((le_q24ToQ16Ceil _).trans (div_le_div_of_nonneg_right (by exact_mod_cast hhi) hD16.le))
  exact hbin z lgsR hyp hlgs hpLo hpHi hPmLo hPmHi

/-- Convenience `t`-bin splitter in `Nat` Q24 `tMidQ24` (splits on `∑ z ≤ s * tMidQ24 / D24`). -/
theorem w14_l2_t_split_q24 {s : Nat} {z : Nat → ℝ} {tMidQ24 : Nat} {P : Prop}
    (h1 : ∑ j ∈ Finset.Ico 0 s, z j ≤ (((s : Int) * (tMidQ24 : Int) : Int) : ℝ) / (D24 : ℝ) → P)
    (h2 : (((s : Int) * (tMidQ24 : Int) : Int) : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 s, z j → P) : P := by
  by_cases hle : ∑ j ∈ Finset.Ico 0 s, z j ≤ (((s : Int) * (tMidQ24 : Int) : Int) : ℝ) / (D24 : ℝ)
  · exact h1 hle
  · exact h2 (le_of_not_ge hle)

/-! ## Section 4: Single-`h2` `of_4m` & `of_3m` Shifted `L2-W13` Combiners -/

private theorem sum_ico_le_ico_l2 {s j1 j2 c : Nat} (hj : j1 ≤ j2) (hc : 0 < c) {z : Nat → ℝ} {lgsR : ℝ} :
    ∑ u ∈ Finset.Ico j2 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
      ∑ u ∈ Finset.Ico j1 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) := by
  have hsub : Finset.Ico j2 s ⊆ Finset.Ico j1 s := fun u hu => by
    have h := Finset.mem_Ico.mp hu; exact Finset.mem_Ico.mpr ⟨by omega, h.2⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ =>
    Real.log_nonneg (W6.MathBase.theta3_ge_one (mul_pos (Nat.cast_pos.mpr hc) (Real.exp_pos _)))

private theorem dw5_l2_entry {s jStart boundQ24 N : Nat} {z : Nat → ℝ} {lgsR : ℝ}
    (hlog : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ))
    (hexp : expMulCheckNat 1 boundQ24 D24 N 1 = true) :
    ∃ c : Nat, ∃ b : ℝ, 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ b ∧
      Real.exp b ≤ (N : ℝ) := by
  obtain ⟨c, _, hc18, hle⟩ := hlog
  have hexpR : Real.exp ((boundQ24 : ℝ) / (D24 : ℝ)) ≤ (N : ℝ) := by
    have h := (expMulCheckNat_sound hexp).2.2; simpa using h
  exact ⟨c, (boundQ24 : ℝ) / (D24 : ℝ), hc18, hle, hexpR⟩

theorem w14L2ShiftedDW5Bin_of_4m {s t0Q24 t1Q24 b0 b24 b32 bm n0 n24 n32 nm cap : Nat}
    {pmLo16 pmHi16 : Int}
    (hs97 : 97 ≤ s) (hs140 : s ≤ 140) (ht1_le : t1Q24 ≤ lnGbLoLit180 s)
    (h0  : W12InnerBinValid lnGbHiLit180 (lnGbLoShifted s t1Q24) s (s - 96) 0        18 b0  LN_LLL_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int)) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int))) pmLo16 pmHi16)
    (h24 : W12InnerBinValid lnGbHiLit180 (lnGbLoShifted s t1Q24) s (s - 96) 24       18 b24 LN_LLL_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int)) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int))) pmLo16 pmHi16)
    (h32 : W12InnerBinValid lnGbHiLit180 (lnGbLoShifted s t1Q24) s (s - 96) 32       18 b32 LN_LLL_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int)) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int))) pmLo16 pmHi16)
    (hm  : W12InnerBinValid lnGbHiLit180 (lnGbLoShifted s t1Q24) s (s - 96) (s - 96) 18 bm  LN_LLL_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int)) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int))) pmLo16 pmHi16)
    (hexp : (expMulCheckNat 1 b0 D24 n0 1 && expMulCheckNat 1 b24 D24 n24 1 &&
             expMulCheckNat 1 b32 D24 n32 1 && expMulCheckNat 1 bm D24 nm 1) = true)
    (hcy : w6EnumCyFn s (DW5Caps.mk n0 n0 n24 n32 nm).toFn +
           7 * w6EnumCyFn s ((DW5Caps.mk n0 n0 n24 n32 nm).div 1000000).toFn ≤ cap) :
    W14L2ShiftedDW5BinValid s t0Q24 t1Q24 cap pmLo16 pmHi16 := by
  intro z lgsR hyp hlgs hpLo hpHi hpmLo hpmHi
  set avg : ℝ := (∑ i ∈ Finset.Ico 0 s, z i) / (s : ℝ)
  have hypS := W8Dm2HkzHyp.ofL2Shifted hs97 (by omega) ht1_le hyp hpHi
  have htail := l2_shifted_tail_bound hs97 (by omega) hyp hpLo
  have hlgsS := shifted_lgsR_le hs97 (by omega) hlgs hpLo
  simp only [Bool.and_eq_true] at hexp
  obtain ⟨⟨⟨e0, e24⟩, e32⟩, em⟩ := hexp
  have hl0 : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 0 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b0 : ℝ) / (D24 : ℝ) := by
    obtain ⟨c, hc, h18, hl⟩ := h0 (fun j => z j - avg) (lgsR - avg) hypS htail hlgsS hpmLo hpmHi
    rw [shifted_log_eq] at hl; exact ⟨c, hc, h18, hl⟩
  have hl16 : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 16 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b0 : ℝ) / (D24 : ℝ) := by
    obtain ⟨c, hc, h18, hl⟩ := hl0
    exact ⟨c, hc, h18, (add_le_add le_rfl (sum_ico_le_ico_l2 (by decide : 0 ≤ 16) hc)).trans hl⟩
  have hl24 : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 24 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b24 : ℝ) / (D24 : ℝ) := by
    obtain ⟨c, hc, h18, hl⟩ := h24 (fun j => z j - avg) (lgsR - avg) hypS htail hlgsS hpmLo hpmHi
    rw [shifted_log_eq] at hl; exact ⟨c, hc, h18, hl⟩
  have hl32 : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 32 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b32 : ℝ) / (D24 : ℝ) := by
    obtain ⟨c, hc, h18, hl⟩ := h32 (fun j => z j - avg) (lgsR - avg) hypS htail hlgsS hpmLo hpmHi
    rw [shifted_log_eq] at hl; exact ⟨c, hc, h18, hl⟩
  have hl44 : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 44 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (bm : ℝ) / (D24 : ℝ) := by
    obtain ⟨c, hc, h18, hl⟩ := hm (fun j => z j - avg) (lgsR - avg) hypS htail hlgsS hpmLo hpmHi
    rw [shifted_log_eq] at hl
    exact ⟨c, hc, h18, (add_le_add le_rfl (sum_ico_le_ico_l2 (by omega : s - 96 ≤ 44) hc)).trans hl⟩
  exact ⟨DW5Caps.mk n0 n0 n24 n32 nm,
    ⟨dw5_l2_entry hl0 e0, dw5_l2_entry hl16 e0, dw5_l2_entry hl24 e24,
     dw5_l2_entry hl32 e32, dw5_l2_entry hl44 em⟩, hcy⟩

theorem w14L2ShiftedDW5Bin_of_3m {s t0Q24 t1Q24 b0 b24 bm n0 n24 nm cap : Nat}
    {pmLo16 pmHi16 : Int}
    (hs97 : 97 ≤ s) (hs128 : s ≤ 128) (ht1_le : t1Q24 ≤ lnGbLoLit180 s)
    (h0  : W12InnerBinValid lnGbHiLit180 (lnGbLoShifted s t1Q24) s (s - 96) 0        18 b0  LN_LLL_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int)) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int))) pmLo16 pmHi16)
    (h24 : W12InnerBinValid lnGbHiLit180 (lnGbLoShifted s t1Q24) s (s - 96) 24       18 b24 LN_LLL_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int)) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int))) pmLo16 pmHi16)
    (hm  : W12InnerBinValid lnGbHiLit180 (lnGbLoShifted s t1Q24) s (s - 96) (s - 96) 18 bm  LN_LLL_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int)) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - (t0Q24 : Int))) pmLo16 pmHi16)
    (hexp : (expMulCheckNat 1 b0 D24 n0 1 && expMulCheckNat 1 b24 D24 n24 1 &&
             expMulCheckNat 1 bm D24 nm 1) = true)
    (hcy : w6EnumCyFn s (DW5Caps.mk n0 n0 n24 nm nm).toFn +
           7 * w6EnumCyFn s ((DW5Caps.mk n0 n0 n24 nm nm).div 1000000).toFn ≤ cap) :
    W14L2ShiftedDW5BinValid s t0Q24 t1Q24 cap pmLo16 pmHi16 := by
  intro z lgsR hyp hlgs hpLo hpHi hpmLo hpmHi
  set avg : ℝ := (∑ i ∈ Finset.Ico 0 s, z i) / (s : ℝ)
  have hypS := W8Dm2HkzHyp.ofL2Shifted hs97 (by omega) ht1_le hyp hpHi
  have htail := l2_shifted_tail_bound hs97 (by omega) hyp hpLo
  have hlgsS := shifted_lgsR_le hs97 (by omega) hlgs hpLo
  simp only [Bool.and_eq_true] at hexp
  obtain ⟨⟨e0, e24⟩, em⟩ := hexp
  have hl0 : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 0 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b0 : ℝ) / (D24 : ℝ) := by
    obtain ⟨c, hc, h18, hl⟩ := h0 (fun j => z j - avg) (lgsR - avg) hypS htail hlgsS hpmLo hpmHi
    rw [shifted_log_eq] at hl; exact ⟨c, hc, h18, hl⟩
  have hl16 : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 16 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b0 : ℝ) / (D24 : ℝ) := by
    obtain ⟨c, hc, h18, hl⟩ := hl0
    exact ⟨c, hc, h18, (add_le_add le_rfl (sum_ico_le_ico_l2 (by decide : 0 ≤ 16) hc)).trans hl⟩
  have hl24 : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 24 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b24 : ℝ) / (D24 : ℝ) := by
    obtain ⟨c, hc, h18, hl⟩ := h24 (fun j => z j - avg) (lgsR - avg) hypS htail hlgsS hpmLo hpmHi
    rw [shifted_log_eq] at hl; exact ⟨c, hc, h18, hl⟩
  have hl32 : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 32 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (bm : ℝ) / (D24 : ℝ) := by
    obtain ⟨c, hc, h18, hl⟩ := hm (fun j => z j - avg) (lgsR - avg) hypS htail hlgsS hpmLo hpmHi
    rw [shifted_log_eq] at hl
    exact ⟨c, hc, h18, (add_le_add le_rfl (sum_ico_le_ico_l2 (by omega : s - 96 ≤ 32) hc)).trans hl⟩
  have hl44 : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 44 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (bm : ℝ) / (D24 : ℝ) := by
    obtain ⟨c, hc, h18, hl⟩ := hm (fun j => z j - avg) (lgsR - avg) hypS htail hlgsS hpmLo hpmHi
    rw [shifted_log_eq] at hl
    exact ⟨c, hc, h18, (add_le_add le_rfl (sum_ico_le_ico_l2 (by omega : s - 96 ≤ 44) hc)).trans hl⟩
  exact ⟨DW5Caps.mk n0 n0 n24 nm nm,
    ⟨dw5_l2_entry hl0 e0, dw5_l2_entry hl16 e0, dw5_l2_entry hl24 e24,
     dw5_l2_entry hl32 em, dw5_l2_entry hl44 em⟩, hcy⟩

/-! ## Section 5: Signed-`lgsLoShQ24 : Int` Tail `W13PLZ` Combiners (`t > lnGbLo s`) -/

/-- Signed-integer shifted prefix lower bound for arbitrary `lgsLoShQ24 : Int`
    (e.g. `(lnGbLoLit180 s : Int) + EPS_TOP_LO_Q24 - t1Q24`, possibly negative for high-`t` tails!). -/
def prefLo16ShInt (s : Nat) (lgsLoShQ24 : Int) (r : Nat) : Int :=
  if r = 0 then 0
  else if r < s then
    q24ToQ16Floor ((r : Int) * (lgsLoShQ24 - ((lnGbHiLit180 r : Int) + EPS_TOP_Q24)))
  else 0

def mkPrefLoListShIntGo (s : Nat) (lgsLoShQ24 : Int) (base : Nat) :
    Nat → Nat → List Int → List Int
  | 0, _, acc => acc.reverse
  | rem + 1, k, acc =>
    mkPrefLoListShIntGo s lgsLoShQ24 base rem (k + 1) (prefLo16ShInt s lgsLoShQ24 (base + k) :: acc)

private theorem mkPrefLoListShIntGo_eq (s : Nat) (lgsLoShQ24 : Int) (base : Nat) :
    ∀ (rem k : Nat) (acc : List Int),
      mkPrefLoListShIntGo s lgsLoShQ24 base rem k acc =
        acc.reverse ++ (List.range rem).map (fun j => prefLo16ShInt s lgsLoShQ24 (base + (k + j)))
  | 0, _, acc => by simp [mkPrefLoListShIntGo]
  | rem + 1, k, acc => by
    unfold mkPrefLoListShIntGo
    rw [mkPrefLoListShIntGo_eq s lgsLoShQ24 base rem (k + 1)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.range_succ_eq_map,
      List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
    congr 2
    refine List.map_congr_left fun j _ => by congr 1; omega

def mkHalf1ShIntFast (s m jStart : Nat) (lgsLoShQ24 lnLovQ24 pmLo16 pmHi16 lamN lamD : Int) : HalfSpecFast :=
  let lov16 := q24ToQ16Ceil lnLovQ24
  let prefInit := mkPrefLoListShIntGo s lgsLoShQ24 0 m 0 []
  let prefM := max pmLo16 (prefLo16ShInt s lgsLoShQ24 m)
  let prefLo := prefInit ++ [prefM]
  let pref1 := match prefLo with | _ :: p1 :: _ => p1 | _ => 0
  let specs := mkHalf1SpecsGo lnGbHiLit180 m jStart pref1 lov16 pmHi16 lamN lamD 0 (hkzTailRhsList lnGbHiLit180 m)
  ⟨m, specs, prefLo, 0, 0, pmLo16, pmHi16⟩

def mkHalf2InnerShIntFast (s m jStart : Nat) (lgsLoShQ24 lnBdryQ24 lnLovQ24 pmLo16 pmHi16 lamN lamD tailU16 : Int) : HalfSpecFast :=
  let bp := s - m
  let lov16 := q24ToQ16Ceil lnLovQ24
  let bdry16 := q24ToQ16Ceil lnBdryQ24
  let tailM := hkzTailRhs16 lnGbHiLit180 m
  let pref0 := max pmLo16 (prefLo16ShInt s lgsLoShQ24 m)
  let prefTail := mkPrefLoListShIntGo s lgsLoShQ24 (m + 1) bp 0 []
  let prefLo := pref0 :: prefTail
  let specs := mkHalf2InnerSpecsGo lnGbHiLit180 bp m jStart bdry16 lov16 0 pmHi16 tailM lamN lamD tailU16 0 (hkzTailRhsList lnGbHiLit180 bp)
  ⟨bp, specs, prefLo, pmLo16, pmHi16, 0, 0⟩

private theorem mkHalf2InnerSpecsGo_jStart_eq_zero_l2 (lnGbHi : Nat → Nat) (bp m jStart : Nat) (hj : jStart ≤ m)
    (bdry16 lov16 pTotHi16 pmHi16 tailM lamN lamD tailU16 : Int) :
    ∀ (xs : List Int) (k : Nat),
      mkHalf2InnerSpecsGo lnGbHi bp m jStart bdry16 lov16 pTotHi16 pmHi16 tailM lamN lamD tailU16 k xs =
      mkHalf2InnerSpecsGo lnGbHi bp m 0 bdry16 lov16 pTotHi16 pmHi16 tailM lamN lamD tailU16 k xs
  | [], _ => rfl
  | _ :: rest, k => by
    unfold mkHalf2InnerSpecsGo
    have h1 : Nat.ble jStart (m + k) = true := Nat.ble_eq_true_of_le (by omega)
    have h2 : Nat.ble 0 (m + k) = true := Nat.ble_eq_true_of_le (Nat.zero_le _)
    rw [h1, h2, mkHalf2InnerSpecsGo_jStart_eq_zero_l2 lnGbHi bp m jStart hj bdry16 lov16 pTotHi16 pmHi16 tailM lamN lamD tailU16 rest (k + 1)]

theorem mkHalf2InnerShIntFast_jStart_eq_zero (s m jStart : Nat) (hj : jStart ≤ m)
    (lgsLoShQ24 lnBdryQ24 lnLovQ24 pmLo16 pmHi16 lamN lamD tailU16 : Int) :
    mkHalf2InnerShIntFast s m jStart lgsLoShQ24 lnBdryQ24 lnLovQ24 pmLo16 pmHi16 lamN lamD tailU16 =
    mkHalf2InnerShIntFast s m 0 lgsLoShQ24 lnBdryQ24 lnLovQ24 pmLo16 pmHi16 lamN lamD tailU16 := by
  unfold mkHalf2InnerShIntFast; dsimp only
  rw [mkHalf2InnerSpecsGo_jStart_eq_zero_l2 lnGbHiLit180 (s - m) m jStart hj]

private theorem hkzTailRhsList_spec_l2 (lnGbHi : Nat → Nat) (n : Nat) :
    (hkzTailRhsList lnGbHi n).length = n ∧
    ∀ j < n, (hkzTailRhsList lnGbHi n)[j]? = some (hkzTailRhs16 lnGbHi (j + 1)) := by
  unfold hkzTailRhsList
  have hmap : ∀ (r : Nat) (xs : List Int),
      hkzTailRhsListGo r xs = (List.range xs.length).map (fun j => q24ToQ16Ceil (((r + j : Nat) : Int) * xs.getD j 0)) := by
    intro r xs
    induction xs generalizing r with
    | nil => rfl
    | cons a rest ih =>
      unfold hkzTailRhsListGo
      rw [ih (r + 1), List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [List.getD_cons_zero, Nat.add_zero]
      congr 1
      apply List.map_congr_left; intro j _
      simp only [Function.comp_apply, List.getD_cons_succ, show r + (j + 1) = r + 1 + j by omega]
  have hloop : ∀ (rem r : Nat) (acc : List Int), 1 ≤ r →
      hkzTailListLoop lnGbHi rem r (hkzTailSumQ24 lnGbHi (r - 1)) acc =
      acc.reverse ++ (List.range rem).map (fun j => hkzTailSumQ24 lnGbHi (r + j)) := by
    intro rem
    induction rem with
    | zero => intro _ _ _; simp [hkzTailListLoop]
    | succ rem' ih =>
      intro r acc hr1
      unfold hkzTailListLoop; dsimp only
      have hsum_eq : hkzTailSumQ24 lnGbHi (r - 1) + hkzTailTermQ24 lnGbHi r =
          hkzTailSumQ24 lnGbHi r := by
        cases r with
        | zero => omega
        | succ r' =>
          cases r' with
          | zero => rfl
          | succ r'' => rfl
      rw [hsum_eq]
      have h1 := ih (r + 1) (hkzTailSumQ24 lnGbHi r :: acc) (by omega)
      simp only [Nat.add_sub_cancel] at h1
      rw [h1, List.reverse_cons, List.append_assoc, List.singleton_append,
          List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1; congr 1
      apply List.map_congr_left; intro j _; dsimp; congr 1; omega
  have hl := hloop n 1 [] (le_refl 1)
  have h0 : hkzTailSumQ24 lnGbHi 0 = 0 := rfl
  simp only [Nat.sub_self, h0, List.reverse_nil, List.nil_append] at hl
  rw [hmap, hl]
  refine ⟨by simp, fun j hj => ?_⟩
  rw [List.getElem?_map, List.getElem?_range (by simp [hj])]
  simp only [Option.map_some, Option.some.injEq]
  have hget : ((List.range n).map (fun j => hkzTailSumQ24 lnGbHi (1 + j))).getD j 0 = hkzTailSumQ24 lnGbHi (1 + j) := by
    simp [List.getD, List.getElem?_map, List.getElem?_range hj]
  rw [hget, show 1 + j = j + 1 by omega]; rfl

private theorem prefLo16ShInt_le {s : Nat} {t1Q24 : Int} {z : Nat → ℝ}
    (hs97 : 97 ≤ s) (hs160 : s ≤ 160)
    (hyp : W6BlockHyp s 96 (s - 96) false 0 none 25 z)
    (hpHi : ∑ j ∈ Finset.Ico 0 s, z j ≤ ((s : Int) * t1Q24 : ℝ) / (D24 : ℝ))
    (r : Nat) (hr : r ≤ s) :
    let avg : ℝ := (∑ i ∈ Finset.Ico 0 s, z i) / (s : ℝ)
    let lgsLoShQ24 : Int := (lnGbLoLit180 s : Int) + EPS_TOP_LO_Q24 - t1Q24
    (prefLo16ShInt s lgsLoShQ24 r : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 r, (z j - avg) := by
  intro avg lgsLoShQ24
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have havg_le : avg ≤ (t1Q24 : ℝ) / (D24 : ℝ) := by
    have h1 : ∑ j ∈ Finset.Ico 0 s, z j ≤ (s : ℝ) * ((t1Q24 : ℝ) / (D24 : ℝ)) := by
      simpa only [Int.cast_mul, Int.cast_natCast, mul_div_assoc] using hpHi
    exact (div_le_iff₀ hs_pos).mpr (by linarith)
  unfold prefLo16ShInt
  by_cases hr0 : r = 0
  · subst hr0; simp
  · rw [if_neg hr0]
    by_cases hrs : r < s
    · rw [if_pos hrs]
      have h := hyp.hprefix r (by omega) hrs
      have h1 : lnGbHiLit180 r = lnGbCENat160 r := by
        rw [lnGbHiLit180_eq_all r, lnGbCENat180_eq_160 (by omega)]
      have h2 : lnGbLoLit180 s = lnGbCENat160Lo s := lnGbCENat180Lo_eq_160 hs160
      rw [← h1, ← h2] at h
      have hfl := q24ToQ16Floor_le ((r : Int) * (lgsLoShQ24 - ((lnGbHiLit180 r : Int) + EPS_TOP_Q24)))
      have hr_avg : (r : ℝ) * avg ≤ (r : ℝ) * ((t1Q24 : ℝ) / (D24 : ℝ)) :=
        mul_le_mul_of_nonneg_left havg_le (Nat.cast_nonneg r)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
      dsimp only [lgsLoShQ24] at hfl
      push_cast at h hfl
      have hrew : ((r : ℝ) * ((lnGbLoLit180 s : ℝ) + (EPS_TOP_LO_Q24 : ℝ) - (t1Q24 : ℝ) -
          ((lnGbHiLit180 r : ℝ) + (EPS_TOP_Q24 : ℝ)))) / (D24 : ℝ) =
          -(((r : ℝ) * ((lnGbHiLit180 r : ℝ) + (EPS_TOP_Q24 : ℝ) -
            ((lnGbLoLit180 s : ℝ) + (EPS_TOP_LO_Q24 : ℝ)))) / (D24 : ℝ)) -
          (r : ℝ) * ((t1Q24 : ℝ) / (D24 : ℝ)) := by ring
      rw [hrew] at hfl; linarith
    · rw [if_neg hrs]
      have hreq : r = s := by omega
      subst hreq
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
      dsimp only [avg]; field_simp [hs_pos.ne']; simp

/-- Signed-`lgsLoShQ24` shifted `L2` bin validity on `t ∈ [t0Q24, t1Q24]` (works for ANY `t1Q24 : Int`!). -/
def W14L2ShIntBinValid (s jStart boundQ24 : Nat) (t0Q24 t1Q24 pmLo16 pmHi16 : Int) : Prop :=
  ∀ (z : Nat → ℝ) (lgsR : ℝ),
    W6BlockHyp s 96 (s - 96) false 0 none 25 z →
    lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ) →
    ((s : Int) * t0Q24 : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 s, z j →
    ∑ j ∈ Finset.Ico 0 s, z j ≤ ((s : Int) * t1Q24 : ℝ) / (D24 : ℝ) →
    (pmLo16 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 (s - 96), (z j - (∑ i ∈ Finset.Ico 0 s, z i) / (s : ℝ)) →
    ∑ j ∈ Finset.Ico 0 (s - 96), (z j - (∑ i ∈ Finset.Ico 0 s, z i) / (s : ℝ)) ≤ (pmHi16 : ℝ) / (D16 : ℝ) →
    ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ)

private theorem sum_ico_succ_l2 (f : Nat → ℝ) (a b : Nat) (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a (b + 1), f j = (∑ j ∈ Finset.Ico a b, f j) + f b := by
  have h : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [h, Finset.sum_insert (by simp), add_comm]

private theorem sum_ico_split_l2 (f : Nat → ℝ) (a m b : Nat) (ham : a ≤ m) (hmb : m ≤ b) :
    ∑ j ∈ Finset.Ico a b, f j = (∑ j ∈ Finset.Ico a m, f j) + ∑ j ∈ Finset.Ico m b, f j := by
  have hu : Finset.Ico a m ∪ Finset.Ico m b = Finset.Ico a b := by
    ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico a m) (Finset.Ico m b) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      have := (Finset.mem_Ico.mp h1).2; have := (Finset.mem_Ico.mp h2).1; omega
  rw [← hu, Finset.sum_union hdisj]

private theorem mkHalf1SpecsGo_spec_l2 (lnGbHi : Nat → Nat) (m jStart : Nat)
    (pref1 lov16 pmHi16 lamN lamD : Int) :
    ∀ (xs : List Int) (k : Nat),
      (mkHalf1SpecsGo lnGbHi m jStart pref1 lov16 pmHi16 lamN lamD k xs).length = xs.length ∧
      ∀ j < xs.length, ∀ tRhs, xs[j]? = some tRhs →
        (mkHalf1SpecsGo lnGbHi m jStart pref1 lov16 pmHi16 lamN lamD k xs)[j]? = some
          (let kk := k + j
           let rem := m - kk
           let lStep : AffLine := if Nat.beq kk 0 then ⟨0, 1, pref1⟩ else ⟨(kk + 1 : Int), (kk : Int), -tRhs⟩
           let uStep : AffLine := if Nat.ble rem 1 then ⟨0, 1, pmHi16⟩ else ⟨(rem : Int) - 1, (rem : Int), pmHi16 + (rem : Int) * q24ToQ16Ceil ((lnGbHi rem : Int) + EPS_FP_Q24)⟩
           let (lN, lD) := if Nat.beq (kk + 1) m then (-lamN, lamD) else (0, 1)
           ⟨lStep, uStep, Nat.blt 0 kk, lov16, Nat.ble jStart kk, lN, lD⟩) := by
  intro xs
  induction xs with
  | nil => intro k; exact ⟨rfl, fun j hj => by simp at hj⟩
  | cons a rest ih =>
    intro k
    have h := ih (k + 1)
    refine ⟨by simp [mkHalf1SpecsGo, h.1], fun j hj tRhs hget => ?_⟩
    cases j with
    | zero => simp at hget; subst hget; simp [mkHalf1SpecsGo]
    | succ j' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
      simp only [List.getElem?_cons_succ] at hget
      have hr := h.2 j' hj tRhs hget
      unfold mkHalf1SpecsGo; simp only [List.getElem?_cons_succ, hr, show k + 1 + j' = k + (j' + 1) by omega]

private theorem mkHalf2InnerSpecsGo_spec_l2 (lnGbHi : Nat → Nat) (bp m jStart : Nat)
    (bdry16 lov16 pTotHi16 pmHi16 tailM lamN lamD tailU16 : Int) :
    ∀ (xs : List Int) (k : Nat),
      (mkHalf2InnerSpecsGo lnGbHi bp m jStart bdry16 lov16 pTotHi16 pmHi16 tailM lamN lamD tailU16 k xs).length = xs.length ∧
      ∀ j < xs.length, ∀ tRhs, xs[j]? = some tRhs →
        (mkHalf2InnerSpecsGo lnGbHi bp m jStart bdry16 lov16 pTotHi16 pmHi16 tailM lamN lamD tailU16 k xs)[j]? = some
          (let kk := k + j
           let rem := bp - kk
           let lStep : AffLine := if Nat.beq kk 0 then ⟨(m + 1 : Int), (m : Int), -(tailM + (m : Int) * bdry16)⟩ else ⟨(kk + 1 : Int), (kk : Int), -(pmHi16 + tRhs)⟩
           let uStep : AffLine := if Nat.ble rem 1 then ⟨1, 1, tailU16⟩ else ⟨(rem : Int) - 1, (rem : Int), pTotHi16 + (rem : Int) * q24ToQ16Ceil ((lnGbHi rem : Int) + EPS_FP_Q24)⟩
           let (lN, lD) := if Nat.beq kk 0 then (lamN, lamD) else (0, 1)
           ⟨lStep, uStep, Nat.blt 0 kk, lov16, Nat.ble jStart (m + kk), lN, lD⟩) := by
  intro xs
  induction xs with
  | nil => intro k; exact ⟨rfl, fun j hj => by simp at hj⟩
  | cons a rest ih =>
    intro k
    have h := ih (k + 1)
    refine ⟨by simp [mkHalf2InnerSpecsGo, h.1], fun j hj tRhs hget => ?_⟩
    cases j with
    | zero => simp at hget; subst hget; simp [mkHalf2InnerSpecsGo]
    | succ j' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
      simp only [List.getElem?_cons_succ] at hget
      have hr := h.2 j' hj tRhs hget
      unfold mkHalf2InnerSpecsGo; simp only [List.getElem?_cons_succ, hr, show k + 1 + j' = k + (j' + 1) by omega]

/-- **Signed-`lgsLoShQ24` `L2-W13` `W13PLZ` Bin Constructor (`h1` standard + `h2` `W13PLZ`):**
    Closes ANY high-`t` tail bin (`t1Q24 > lnGbLoLit180 s`) using the EXACT same `checkHalfSplitHead`/`checkLayersSplit` + `checkHalfPLZSplitHead`/`checkLayersPLZSplit` verifier as `w13PLZInnerBinValid_of_split`! -/
theorem w14L2ShIntBinValid_of_split
    {s jStart boundQ24 cInt lnCLo lnCHi : Nat} {t0Q24 t1Q24 pmLo16 pmHi16 lamN lamD h1Val16 h2Val16 : Int}
    {lay10 : W8NatLayer} {t10 : List Nat} {rest1 : List (W8NatLayer × List Nat)}
    {lay20 : W13PLZLayer} {t20 : List Nat} {rest2 : List (W13PLZLayer × List Nat)}
    (hs97 : 97 ≤ s) (hs160 : s ≤ 160) (hcMin : 18 ≤ cInt)
    (hpre : (decide (0 ≤ lamN) && decide (0 < lamD) && decide (pmLo16 ≤ pmHi16) &&
             lnCDivPiFast cInt lnCLo lnCHi &&
             decide ((S24 : Int) * ((cInt : Int) * (D16 : Int) + ceilDiv (lamN * q24ToQ16Ceil LN_LLL_Q24) lamD + h1Val16 + h2Val16) ≤ (boundQ24 : Int))) = true)
    (h1Head : checkHalfSplitHead (mkHalf1ShIntFast s (s - 96) jStart ((lnGbLoLit180 s : Int) + EPS_TOP_LO_Q24 - t1Q24) LN_LOVASZ_Q24 pmLo16 pmHi16 lamN lamD) h1Val16 (lay10 :: rest1.map Prod.fst) = true)
    (h1Lay  : checkLayersSplit (q24ToQ16Ceil (((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - t0Q24) - (lnCLo : Int))) pmLo16 pmHi16
                (mkHalf1ShIntFast s (s - 96) jStart ((lnGbLoLit180 s : Int) + EPS_TOP_LO_Q24 - t1Q24) LN_LOVASZ_Q24 pmLo16 pmHi16 lamN lamD).specs lay10 t10 rest1 = true)
    (h2Head : checkHalfPLZSplitHead (mkHalf2InnerShIntFast s (s - 96) jStart ((lnGbLoLit180 s : Int) + EPS_TOP_LO_Q24 - t1Q24) LN_LLL_Q24 LN_LOVASZ_Q24 pmLo16 pmHi16 lamN lamD (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - t0Q24))) h2Val16 (lay20 :: rest2.map Prod.fst) = true)
    (h2Lay  : checkLayersPLZSplit (q24ToQ16Ceil (((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - t0Q24) - (lnCLo : Int))) 0 0
                (mkHalf2InnerShIntFast s (s - 96) jStart ((lnGbLoLit180 s : Int) + EPS_TOP_LO_Q24 - t1Q24) LN_LLL_Q24 LN_LOVASZ_Q24 pmLo16 pmHi16 lamN lamD (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - t0Q24))).specs lay20 t20 rest2 = true) :
    W14L2ShIntBinValid s jStart boundQ24 t0Q24 t1Q24 pmLo16 pmHi16 := by
  intro z lgsR hyp hlgs hpLo hpHi hpmLo hpmHi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre
  obtain ⟨⟨⟨⟨hlamN_nn, hlamD_pos⟩, _⟩, hlnCF⟩, hbd_t⟩ := hpre
  set sh16 : Int := q24ToQ16Ceil (((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - t0Q24) - (lnCLo : Int))
  set m : Nat := s - 96
  set bp : Nat := s - m
  have hm1 : 1 ≤ m := by omega
  have hms : m < s := by omega
  have hbp_eq : bp = 96 := by omega
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  set avg : ℝ := (∑ i ∈ Finset.Ico 0 s, z i) / (s : ℝ)
  set z' : Nat → ℝ := fun j => z j - avg
  set lgsR' : ℝ := lgsR - avg
  set lgsLoShQ24 : Int := (lnGbLoLit180 s : Int) + EPS_TOP_LO_Q24 - t1Q24
  set tailU16 : Int := q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - t0Q24)
  set lov16 : Int := q24ToQ16Ceil LN_LOVASZ_Q24
  set bdry16 : Int := q24ToQ16Ceil LN_LLL_Q24
  set tailM : Int := hkzTailRhs16 lnGbHiLit180 m
  have hsum_zero : ∑ j ∈ Finset.Ico 0 s, z' j = 0 := by
    simp only [z', Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
    dsimp only [avg]; field_simp [hs_pos.ne']; ring
  have hce_lo : ∀ i < m - 1, ∀ k, 2 ≤ k → i + k ≤ m →
      ((k - 1 : Nat) : ℝ) * z' i - ∑ j ∈ Finset.Ico (i + 1) (i + k), z' j ≤
        ((k : Int) * ((lnGbHiLit180 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ) := by
    intro i hi k hk1 hk2
    have h := hyp.hce_lo (by decide) i hi k hk1 hk2
    have h1 : lnGbHiLit180 k = lnGbCENat160 k := by rw [lnGbHiLit180_eq_all k, lnGbCENat180_eq_160 (by omega)]
    rw [← h1] at h
    simp only [z', Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      show i + k - (i + 1) = k - 1 by omega]
    linarith
  have hce_hi : ∀ i, m ≤ i → i < s - 1 → ∀ k, 2 ≤ k → i + k ≤ s →
      ((k - 1 : Nat) : ℝ) * z' i - ∑ j ∈ Finset.Ico (i + 1) (i + k), z' j ≤
        ((k : Int) * ((lnGbHiLit180 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ) := by
    intro i hi1 hi2 k hk1 hk2
    have h := hyp.hce_hi (by decide) i hi1 hi2 k hk1 hk2
    have h1 : lnGbHiLit180 k = lnGbCENat160 k := by rw [lnGbHiLit180_eq_all k, lnGbCENat180_eq_160 (by omega)]
    rw [← h1] at h
    simp only [z', Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      show i + k - (i + 1) = k - 1 by omega]
    linarith
  have hpref : ∀ r ≤ s, (prefLo16ShInt s lgsLoShQ24 r : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 r, z' j :=
    fun r hr => prefLo16ShInt_le hs97 hs160 hyp hpHi r hr
  have havg_ge : (t0Q24 : ℝ) / (D24 : ℝ) ≤ avg := by
    have h1 : (s : ℝ) * ((t0Q24 : ℝ) / (D24 : ℝ)) ≤ ∑ i ∈ Finset.Ico 0 s, z i := by
      simpa only [Int.cast_mul, Int.cast_natCast, mul_div_assoc] using hpLo
    exact (le_div_iff₀ hs_pos).mpr (by linarith)
  have hlgsS : lgsR' ≤ (((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - t0Q24 : Int) : ℝ) / (D24 : ℝ) := by
    have hlgs' : lgsR ≤ (((lnGbHiLit180 s : Int) + EPS_TOP_Q24 : Int) : ℝ) / (D24 : ℝ) := by
      rw [lnGbHiLit180_eq_all s, lnGbCENat180_eq_160 hs160]; unfold EPS_TOP_Q24; push_cast at hlgs ⊢; exact hlgs
    dsimp only [lgsR']; push_cast at hlgs' ⊢; rw [sub_div]; linarith
  have htailS : z' (s - 1) ≤ (tailU16 : ℝ) / (D16 : ℝ) := by
    have ht := hyp.hinner_tail rfl
    rw [← lnGbCENat180_eq_160 hs160, ← lnGbHiLit180_eq_all s] at ht
    have hle : z' (s - 1) ≤ (((lnGbHiLit180 s : Int) + EPS_TOP_Q24 - t0Q24 : Int) : ℝ) / (D24 : ℝ) := by
      dsimp only [z']; push_cast at ht ⊢; rw [sub_div]; linarith
    exact hle.trans (le_q24ToQ16Ceil _)
  -- Prove Half-1 validity
  set hf1 := mkHalf1ShIntFast s m jStart lgsLoShQ24 LN_LOVASZ_Q24 pmLo16 pmHi16 lamN lamD
  have htr1 := hkzTailRhsList_spec_l2 lnGbHiLit180 m
  have hpf1 := mkPrefLoListShIntGo_eq s lgsLoShQ24 0 m 0 []
  have hsp1 := mkHalf1SpecsGo_spec_l2 lnGbHiLit180 m jStart
    (match mkPrefLoListShIntGo s lgsLoShQ24 0 m 0 [] ++ [max pmLo16 (prefLo16ShInt s lgsLoShQ24 m)] with | _ :: p1 :: _ => p1 | _ => 0)
    lov16 pmHi16 lamN lamD (hkzTailRhsList lnGbHiLit180 m) 0
  have hpref1_val : (match mkPrefLoListShIntGo s lgsLoShQ24 0 m 0 [] ++ [max pmLo16 (prefLo16ShInt s lgsLoShQ24 m)] with | _ :: p1 :: _ => p1 | _ => 0) =
      if m = 1 then max pmLo16 (prefLo16ShInt s lgsLoShQ24 1) else prefLo16ShInt s lgsLoShQ24 1 := by
    rw [hpf1]; simp only [List.reverse_nil, List.nil_append]
    rcases m with _ | m'
    · omega
    · cases m' with
      | zero => simp [List.range_succ_eq_map]
      | succ m'' => simp [List.range_succ_eq_map]
  have h1V : HalfSpecFastValid hf1 (fun t => ∑ j ∈ Finset.Ico 0 t, z' j) := by
    unfold HalfSpecFastValid; dsimp only [hf1, mkHalf1ShIntFast]
    refine ⟨hm1, by rw [hsp1.1, htr1.1],
      by rw [List.length_append, hpf1]; simp,
      by simp, by simp,
      hpmLo, hpmHi, fun t ht pf hget => ?_, fun t ht sp hget => ?_⟩
    · rw [hpf1, List.reverse_nil, List.nil_append] at hget
      by_cases htm : t < m
      · rw [List.getElem?_append_left (by simp [htm]), List.getElem?_map, List.getElem?_range htm] at hget
        simp only [Option.map_some, Option.some.injEq] at hget; subst hget
        simpa only [Nat.zero_add] using hpref t (by omega)
      · have hteq : t = m := by omega
        rw [hteq] at hget ⊢
        rw [List.getElem?_append_right (by simp)] at hget
        simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        rcases le_total pmLo16 (prefLo16ShInt s lgsLoShQ24 m) with hle | hle
        · rw [max_eq_right hle]; exact hpref m (by omega)
        · rw [max_eq_left hle]; exact hpmLo
    · have ht_len : t < (hkzTailRhsList lnGbHiLit180 m).length := by rw [htr1.1]; exact ht
      have hsp_eq := hsp1.2 t ht_len (hkzTailRhs16 lnGbHiLit180 (t + 1)) (htr1.2 t ht)
      rw [hsp_eq, Option.some.injEq] at hget; subst hget
      simp only [Nat.zero_add]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases h0 : Nat.beq t 0 <;> simp [h0] <;> omega
      · cases h0 : Nat.beq t 0
        · have ht1 : 1 ≤ t := by cases t with | zero => simp [Nat.beq] at h0 | succ _ => omega
          simp only [h0, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [h0, ↓reduceIte]; decide
      · cases h0 : Nat.beq t 0
        · have ht1 : 1 ≤ t := by cases t with | zero => simp [Nat.beq] at h0 | succ _ => omega
          simp only [h0, Bool.false_eq_true, ↓reduceIte, AffLine.evalR]
          have htail := hkz_tail_ineq_gen lnGbHiLit180 (a := 0) (L := t + 1) (by omega)
            (fun i _ hi2 k hk1 hk2 => hce_lo i (by omega) k hk1 (by omega))
          have hsub : ∑ j ∈ Finset.Ico 0 (t + 1), z' j = (∑ j ∈ Finset.Ico 0 t, z' j) + z' t :=
            sum_ico_succ_l2 z' 0 t (Nat.zero_le t)
          have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [Nat.zero_add, Nat.add_sub_cancel] at htail
          rw [hsub] at htail ⊢
          push_cast at htail ⊢
          rw [div_le_iff₀ ht_pos, neg_div]
          linarith [htail]
        · simp only [h0, ↓reduceIte, AffLine.evalR, Int.cast_zero, zero_mul, zero_add, Int.cast_one, div_one]
          have ht0 : t = 0 := Nat.eq_of_beq_eq_true h0
          subst ht0; rw [hpref1_val]
          by_cases hm_eq : m = 1
          · rw [if_pos hm_eq]
            rcases le_total pmLo16 (prefLo16ShInt s lgsLoShQ24 1) with hle | hle
            · rw [max_eq_right hle]; exact hpref 1 (by omega)
            · rw [max_eq_left hle]; rw [← hm_eq, Nat.zero_add]; exact hpmLo
          · rw [if_neg hm_eq]; exact hpref 1 (by omega)
      · cases h1 : Nat.ble (m - t) 1
        · have hrem2 : 2 ≤ m - t := by by_contra hlt; exact absurd (Nat.ble_eq_true_of_le (show m - t ≤ 1 by omega)) (by rw [h1]; decide)
          simp only [h1, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [h1, ↓reduceIte]; decide
      · cases h1 : Nat.ble (m - t) 1
        · have hrem2 : 2 ≤ m - t := by by_contra hlt; exact absurd (Nat.ble_eq_true_of_le (show m - t ≤ 1 by omega)) (by rw [h1]; decide)
          simp only [h1, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [h1, ↓reduceIte]; decide
      · cases h1 : Nat.ble (m - t) 1
        · have hrem2 : 2 ≤ m - t := by by_contra hlt; exact absurd (Nat.ble_eq_true_of_le (show m - t ≤ 1 by omega)) (by rw [h1]; decide)
          simp only [h1, Bool.false_eq_true, ↓reduceIte, AffLine.evalR]
          have hce := hce_lo t (by omega) (m - t) hrem2 (by omega)
          have hsp := sum_ico_split_l2 z' 0 t m (Nat.zero_le t) (by omega)
          have hsub := sum_ico_succ_l2 z' 0 t (Nat.zero_le t)
          have hsp2 := sum_ico_split_l2 z' t (t + 1) m (by omega) (by omega)
          have hico1 : ∑ j ∈ Finset.Ico t (t + 1), z' j = z' t := by simp
          have hrem_pos : (0 : ℝ) < ((m - t : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hlg := le_q24ToQ16Ceil ((lnGbHiLit180 (m - t) : Int) + EPS_FP_Q24)
          rw [show t + (m - t) = m by omega] at hce
          push_cast at hce hlg ⊢
          rw [le_div_iff₀ hrem_pos]
          have hcast : ((m - t - 1 : Nat) : ℝ) = ((m - t : Nat) : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hcast] at hce
          have hmul_lg : ((m - t : Nat) : ℝ) * (((lnGbHiLit180 (m - t) : ℝ) + (EPS_FP_Q24 : ℝ)) / (D24 : ℝ)) ≤
              ((m - t : Nat) : ℝ) * ((q24ToQ16Ceil ((lnGbHiLit180 (m - t) : Int) + EPS_FP_Q24) : ℝ) / (D16 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlg hrem_pos.le
          have hrhs_eq : (((m - t : Nat) : ℝ) * ((lnGbHiLit180 (m - t) : ℝ) + (EPS_FP_Q24 : ℝ))) / (D24 : ℝ) =
              ((m - t : Nat) : ℝ) * (((lnGbHiLit180 (m - t) : ℝ) + (EPS_FP_Q24 : ℝ)) / (D24 : ℝ)) := by ring
          rw [hrhs_eq] at hce
          have hpm_r : (pmHi16 : ℝ) / (D16 : ℝ) + ((m - t : Nat) : ℝ) * ((q24ToQ16Ceil ((lnGbHiLit180 (m - t) : Int) + EPS_FP_Q24) : ℝ) / (D16 : ℝ)) =
              ((pmHi16 : ℝ) + ((m - t : Nat) : ℝ) * (q24ToQ16Ceil ((lnGbHiLit180 (m - t) : Int) + EPS_FP_Q24) : ℝ)) / (D16 : ℝ) := by ring
          have hexp1 : (∑ j ∈ Finset.Ico 0 (t + 1), z' j) * ((m - t : Nat) : ℝ) =
              ((m - t : Nat) : ℝ) * (∑ j ∈ Finset.Ico 0 t, z' j) + ((m - t : Nat) : ℝ) * z' t := by rw [hsub]; ring
          have hexp2 : (((m - t : Nat) : ℝ) - 1) * (∑ j ∈ Finset.Ico 0 t, z' j) =
              ((m - t : Nat) : ℝ) * (∑ j ∈ Finset.Ico 0 t, z' j) - ∑ j ∈ Finset.Ico 0 t, z' j := by ring
          have hexp3 : (((m - t : Nat) : ℝ) - 1) * z' t = ((m - t : Nat) : ℝ) * z' t - z' t := by ring
          linarith [hce, hsp, hsp2, hico1, hpmHi, hmul_lg, hpm_r, hexp1, hexp2, hexp3]
        · have htm : t + 1 = m := by have := Nat.le_of_ble_eq_true h1; omega
          simp only [h1, ↓reduceIte, AffLine.evalR, Int.cast_zero, zero_mul, zero_add, Int.cast_one, div_one, htm]
          exact hpmHi
      · cases h : Nat.beq (t + 1) m <;> simp [hlamD_pos]
      · intro ht0; subst ht0; rfl
      · intro ht0 _; have hlov := hyp.hlovasz_lo (by decide) (t - 1) (by omega)
        rw [show t - 1 + 1 = t by omega] at hlov
        have h1 : ∑ j ∈ Finset.Ico 0 (t + 1), z' j - ∑ j ∈ Finset.Ico 0 t, z' j = z' t := by
          rw [sum_ico_succ_l2 z' 0 t (Nat.zero_le t)]; ring
        have h2 : ∑ j ∈ Finset.Ico 0 t, z' j - ∑ j ∈ Finset.Ico 0 (t - 1), z' j = z' (t - 1) := by
          have hs := sum_ico_succ_l2 z' 0 (t - 1) (Nat.zero_le _)
          rw [show t - 1 + 1 = t by omega] at hs; linarith
        have hlov' : z' (t - 1) - z' t ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ) := by dsimp only [z']; linarith
        linarith [h1, h2, hlov'.trans (le_q24ToQ16Ceil LN_LOVASZ_Q24)]
  -- Prove Half-2 validity
  set hf2 := mkHalf2InnerShIntFast s m jStart lgsLoShQ24 LN_LLL_Q24 LN_LOVASZ_Q24 pmLo16 pmHi16 lamN lamD tailU16
  have htr2 := hkzTailRhsList_spec_l2 lnGbHiLit180 bp
  have hpf2 := mkPrefLoListShIntGo_eq s lgsLoShQ24 (m + 1) bp 0 []
  have hsp2 := mkHalf2InnerSpecsGo_spec_l2 lnGbHiLit180 bp m jStart bdry16 lov16 0 pmHi16 tailM lamN lamD tailU16 (hkzTailRhsList lnGbHiLit180 bp) 0
  have h2V : HalfSpecFastValid hf2 (fun t => ∑ j ∈ Finset.Ico 0 (m + t), z' j) := by
    unfold HalfSpecFastValid; dsimp only [hf2, mkHalf2InnerShIntFast]
    refine ⟨by omega, by rw [hsp2.1, htr2.1],
      by rw [List.length_cons, hpf2]; simp [bp],
      by simp only [Nat.add_zero]; exact hpmLo,
      by simp only [Nat.add_zero]; exact hpmHi,
      by rw [show m + bp = s by omega, hsum_zero]; simp,
      by rw [show m + bp = s by omega, hsum_zero]; simp,
      fun t ht pf hget => ?_, fun t ht sp hget => ?_⟩
    · cases t with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at hget ⊢
        subst hget
        rcases le_total pmLo16 (prefLo16ShInt s lgsLoShQ24 m) with hle | hle
        · rw [max_eq_right hle]; exact hpref m (by omega)
        · rw [max_eq_left hle]; exact hpmLo
      | succ t' =>
        rw [List.getElem?_cons_succ, hpf2, List.reverse_nil, List.nil_append,
          List.getElem?_map, List.getElem?_range (by omega)] at hget
        simp only [Option.map_some, Option.some.injEq] at hget; subst hget
        simpa only [Nat.zero_add, show m + 1 + t' = m + (t' + 1) by omega] using hpref (m + (t' + 1)) (by omega)
    · have ht_len : t < (hkzTailRhsList lnGbHiLit180 bp).length := by rw [htr2.1]; exact ht
      have hsp_eq := hsp2.2 t ht_len (hkzTailRhs16 lnGbHiLit180 (t + 1)) (htr2.2 t ht)
      rw [hsp_eq, Option.some.injEq] at hget; subst hget
      simp only [Nat.zero_add]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases h0 : Nat.beq t 0 <;> simp [h0] <;> omega <;> omega
      · cases h0 : Nat.beq t 0
        · have ht1 : 1 ≤ t := by cases t with | zero => simp [Nat.beq] at h0 | succ _ => omega
          simp only [h0, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [h0, ↓reduceIte]; omega
      · cases h0 : Nat.beq t 0
        · have ht1 : 1 ≤ t := by cases t with | zero => simp [Nat.beq] at h0 | succ _ => omega
          simp only [h0, Bool.false_eq_true, ↓reduceIte, AffLine.evalR]
          have htail := hkz_tail_ineq_gen lnGbHiLit180 (a := m) (L := t + 1) (by omega)
            (fun i hi1 hi2 k hk1 hk2 => hce_hi i hi1 (by omega) k hk1 (by omega))
          have hsp := sum_ico_split_l2 z' 0 m (m + t) (Nat.zero_le m) (by omega)
          have hsub := sum_ico_succ_l2 z' 0 (m + t) (Nat.zero_le _)
          have hsub_m := sum_ico_succ_l2 z' m (m + t) (by omega)
          have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [show m + (t + 1) = (m + t) + 1 by omega] at htail ⊢
          rw [Nat.add_sub_cancel, hsub_m] at htail
          rw [hsub]
          push_cast at htail ⊢
          rw [div_le_iff₀ ht_pos]
          have hneg : -(((pmHi16 : ℝ) + (hkzTailRhs16 lnGbHiLit180 (t + 1) : ℝ))) / (D16 : ℝ) =
              -((pmHi16 : ℝ) / (D16 : ℝ)) - (hkzTailRhs16 lnGbHiLit180 (t + 1) : ℝ) / (D16 : ℝ) := by ring
          linarith [htail, hsp, hpmHi, hneg]
        · have ht0 : t = 0 := Nat.eq_of_beq_eq_true h0
          subst ht0; simp only [h0, ↓reduceIte, AffLine.evalR, Nat.add_zero]
          have htail := hkz_tail_ineq_gen lnGbHiLit180 (a := 0) (L := m) hm1
            (fun i _ hi2 k hk1 hk2 => hce_lo i (by omega) k hk1 (by omega))
          have hbdry := hyp.hbdry_lll (by decide)
          have hbdry16 : z' (m - 1) - z' m ≤ (bdry16 : ℝ) / (D16 : ℝ) := by
            have h' : z' (m - 1) - z' m ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ) := by dsimp only [z']; linarith
            exact h'.trans (le_q24ToQ16Ceil LN_LLL_Q24)
          have hsub := sum_ico_succ_l2 z' 0 m (Nat.zero_le m)
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
          rw [hsub, show ((m + 1 : Int) : ℝ) = (m : ℝ) + 1 by push_cast; ring, Int.cast_neg, Int.cast_natCast]
          rw [div_le_iff₀ hm_pos]
          have hneg : -((tailM + (m : Int) * bdry16 : Int) : ℝ) / (D16 : ℝ) =
              -((tailM : ℝ) / (D16 : ℝ)) - (m : ℝ) * ((bdry16 : ℝ) / (D16 : ℝ)) := by push_cast; ring
          have hbm := mul_le_mul_of_nonneg_left hbdry16 hm_pos.le
          simp only [Nat.zero_add] at htail
          have hexp1 : (∑ j ∈ Finset.Ico 0 m, z' j + z' m) * (m : ℝ) =
              (m : ℝ) * (∑ j ∈ Finset.Ico 0 m, z' j) + (m : ℝ) * z' m := by ring
          have hexp2 : ((m : ℝ) + 1) * (∑ j ∈ Finset.Ico 0 m, z' j) =
              (m : ℝ) * (∑ j ∈ Finset.Ico 0 m, z' j) + ∑ j ∈ Finset.Ico 0 m, z' j := by ring
          have hexp3 : (m : ℝ) * (z' (m - 1) - z' m) = (m : ℝ) * z' (m - 1) - (m : ℝ) * z' m := by ring
          rw [hneg]; dsimp only [tailM] at htail ⊢; linarith [htail, hbm, hexp1, hexp2, hexp3]
      · cases h1 : Nat.ble (bp - t) 1
        · have hrem2 : 2 ≤ bp - t := by by_contra hlt; exact absurd (Nat.ble_eq_true_of_le (show bp - t ≤ 1 by omega)) (by rw [h1]; decide)
          simp only [h1, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [h1, ↓reduceIte]; decide
      · cases h1 : Nat.ble (bp - t) 1
        · have hrem2 : 2 ≤ bp - t := by by_contra hlt; exact absurd (Nat.ble_eq_true_of_le (show bp - t ≤ 1 by omega)) (by rw [h1]; decide)
          simp only [h1, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [h1, ↓reduceIte]; decide
      · cases h1 : Nat.ble (bp - t) 1
        · have hrem2 : 2 ≤ bp - t := by by_contra hlt; exact absurd (Nat.ble_eq_true_of_le (show bp - t ≤ 1 by omega)) (by rw [h1]; decide)
          simp only [h1, Bool.false_eq_true, ↓reduceIte, AffLine.evalR]
          have hce := hce_hi (m + t) (by omega) (by omega) (bp - t) hrem2 (by omega)
          have hsp := sum_ico_split_l2 z' 0 (m + t) s (Nat.zero_le _) (by omega)
          have hsub := sum_ico_succ_l2 z' 0 (m + t) (Nat.zero_le _)
          have hsp2 := sum_ico_split_l2 z' (m + t) (m + t + 1) s (by omega) (by omega)
          have hico1 : ∑ j ∈ Finset.Ico (m + t) (m + t + 1), z' j = z' (m + t) := by simp
          have hrem_pos : (0 : ℝ) < ((bp - t : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hlg := le_q24ToQ16Ceil ((lnGbHiLit180 (bp - t) : Int) + EPS_FP_Q24)
          rw [show m + t + (bp - t) = s by omega] at hce
          rw [show m + (t + 1) = (m + t) + 1 by omega]
          push_cast at hce hlg ⊢
          rw [le_div_iff₀ hrem_pos]
          have hcast : ((bp - t - 1 : Nat) : ℝ) = ((bp - t : Nat) : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hcast] at hce
          have hmul_lg : ((bp - t : Nat) : ℝ) * (((lnGbHiLit180 (bp - t) : ℝ) + (EPS_FP_Q24 : ℝ)) / (D24 : ℝ)) ≤
              ((bp - t : Nat) : ℝ) * ((q24ToQ16Ceil ((lnGbHiLit180 (bp - t) : Int) + EPS_FP_Q24) : ℝ) / (D16 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlg hrem_pos.le
          have hrhs_eq : (((bp - t : Nat) : ℝ) * ((lnGbHiLit180 (bp - t) : ℝ) + (EPS_FP_Q24 : ℝ))) / (D24 : ℝ) =
              ((bp - t : Nat) : ℝ) * (((lnGbHiLit180 (bp - t) : ℝ) + (EPS_FP_Q24 : ℝ)) / (D24 : ℝ)) := by ring
          rw [hrhs_eq] at hce
          have h0_r : ((0 : ℝ) + ((bp - t : Nat) : ℝ) * (q24ToQ16Ceil ((lnGbHiLit180 (bp - t) : Int) + EPS_FP_Q24) : ℝ)) / (D16 : ℝ) =
              ((bp - t : Nat) : ℝ) * ((q24ToQ16Ceil ((lnGbHiLit180 (bp - t) : Int) + EPS_FP_Q24) : ℝ) / (D16 : ℝ)) := by ring
          have hexp1 : (∑ j ∈ Finset.Ico 0 (m + t + 1), z' j) * ((bp - t : Nat) : ℝ) =
              ((bp - t : Nat) : ℝ) * (∑ j ∈ Finset.Ico 0 (m + t), z' j) + ((bp - t : Nat) : ℝ) * z' (m + t) := by rw [hsub]; ring
          have hexp2 : (((bp - t : Nat) : ℝ) - 1) * (∑ j ∈ Finset.Ico 0 (m + t), z' j) =
              ((bp - t : Nat) : ℝ) * (∑ j ∈ Finset.Ico 0 (m + t), z' j) - ∑ j ∈ Finset.Ico 0 (m + t), z' j := by ring
          have hexp3 : (((bp - t : Nat) : ℝ) - 1) * z' (m + t) = ((bp - t : Nat) : ℝ) * z' (m + t) - z' (m + t) := by ring
          linarith [hce, hsp, hsp2, hico1, hsum_zero, hmul_lg, h0_r, hexp1, hexp2, hexp3]
        · have ht_end : m + t = s - 1 := by have := Nat.le_of_ble_eq_true h1; omega
          simp only [h1, ↓reduceIte, AffLine.evalR, Int.cast_one, one_mul, div_one]
          rw [show m + (t + 1) = (m + t) + 1 by omega, sum_ico_succ_l2 z' 0 (m + t) (Nat.zero_le _), ht_end]
          linarith [htailS]
      · cases h : Nat.beq t 0 <;> simp [hlamD_pos]
      · intro ht0; subst ht0; rfl
      · intro ht0 _; have hlov := hyp.hlovasz_hi (by decide) (m + t - 1) (by omega) (by omega)
        rw [show m + t - 1 + 1 = m + t by omega] at hlov
        have h1 : ∑ j ∈ Finset.Ico 0 (m + (t + 1)), z' j - ∑ j ∈ Finset.Ico 0 (m + t), z' j = z' (m + t) := by
          rw [show m + (t + 1) = (m + t) + 1 by omega, sum_ico_succ_l2 z' 0 (m + t) (Nat.zero_le _)]; ring
        have h2 : ∑ j ∈ Finset.Ico 0 (m + t), z' j - ∑ j ∈ Finset.Ico 0 (m + (t - 1)), z' j = z' (m + t - 1) := by
          have hs := sum_ico_succ_l2 z' 0 (m + (t - 1)) (Nat.zero_le _)
          rw [show m + (t - 1) + 1 = m + t by omega] at hs
          rw [show m + t - 1 = m + (t - 1) by omega]; linarith
        have hlov' : z' (m + t - 1) - z' (m + t) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ) := by dsimp only [z']; linarith
        linarith [h1, h2, hlov'.trans (le_q24ToQ16Ceil LN_LOVASZ_Q24)]
  have hH1 := checkHalfSplit_sound h1V h1Head h1Lay
  have hH2 := checkHalfPLZSplit_sound h2V h2Head h2Lay
  have hH1_eq : ∑ t ∈ Finset.range m, stepTermFastR sh16 hf1 (fun k => ∑ j ∈ Finset.Ico 0 k, z' j) t =
      (∑ u ∈ Finset.Ico jStart m, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z' u)) -
      ((lamN : ℝ) / (lamD : ℝ)) * z' (m - 1) := by
    have hterm : ∀ t ∈ Finset.range m,
        stepTermFastR sh16 hf1 (fun k => ∑ j ∈ Finset.Ico 0 k, z' j) t =
        (if jStart ≤ t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z' t) else 0) +
        (if t + 1 = m then -((lamN : ℝ) / (lamD : ℝ)) * z' (m - 1) else 0) := by
      intro t ht
      have ht_lt : t < m := Finset.mem_range.mp ht
      have hsp_eq := hsp1.2 t (by rw [htr1.1]; exact ht_lt) (hkzTailRhs16 lnGbHiLit180 (t + 1)) (htr1.2 t ht_lt)
      unfold stepTermFastR; dsimp only [hf1, mkHalf1ShIntFast]
      rw [List.getD_eq_getElem?_getD, hsp_eq, Option.getD_some]
      simp only [Nat.zero_add]
      have hdiff : (∑ j ∈ Finset.Ico 0 (t + 1), z' j) - (∑ j ∈ Finset.Ico 0 t, z' j) = z' t := by
        rw [sum_ico_succ_l2 z' 0 t (Nat.zero_le t)]; ring
      have harg : (sh16 : ℝ) / (D16 : ℝ) + ∑ j ∈ Finset.Ico 0 t, z' j - ∑ j ∈ Finset.Ico 0 (t + 1), z' j =
          (sh16 : ℝ) / (D16 : ℝ) - z' t := by linarith
      rw [harg, hdiff]
      by_cases hj : jStart ≤ t <;> by_cases hm_eq : t + 1 = m
      · have htm : t = m - 1 := by omega
        have hbeq : Nat.beq (t + 1) m = true := by rw [hm_eq]; exact Nat.beq_refl m
        simp [hj, Nat.ble_eq_true_of_le hj, hbeq, hm_eq]; rw [htm]; push_cast; ring
      · have hbeq : Nat.beq (t + 1) m = false := by cases hb : Nat.beq (t + 1) m; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) hm_eq
        simp [hj, Nat.ble_eq_true_of_le hj, hbeq, hm_eq]
      · have htm : t = m - 1 := by omega
        have hnb : Nat.ble jStart t = false := by cases hb : Nat.ble jStart t; rfl; exact absurd (Nat.le_of_ble_eq_true hb) hj
        have hbeq : Nat.beq (t + 1) m = true := by rw [hm_eq]; exact Nat.beq_refl m
        simp [hj, hnb, hbeq, hm_eq]; rw [htm]; push_cast; ring
      · have hnb : Nat.ble jStart t = false := by cases hb : Nat.ble jStart t; rfl; exact absurd (Nat.le_of_ble_eq_true hb) hj
        have hbeq : Nat.beq (t + 1) m = false := by cases hb : Nat.beq (t + 1) m; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) hm_eq
        simp [hj, hnb, hbeq, hm_eq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hA : ∑ t ∈ Finset.range m, (if jStart ≤ t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z' t) else 0) =
        ∑ u ∈ Finset.Ico jStart m, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z' u) := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    have hB : ∑ t ∈ Finset.range m, (if t + 1 = m then -((lamN : ℝ) / (lamD : ℝ)) * z' (m - 1) else 0) =
        -((lamN : ℝ) / (lamD : ℝ)) * z' (m - 1) := by
      rw [show (fun t => if t + 1 = m then -((lamN : ℝ) / (lamD : ℝ)) * z' (m - 1) else 0) =
          (fun t => if t = m - 1 then -((lamN : ℝ) / (lamD : ℝ)) * z' (m - 1) else 0) by
        funext t; by_cases h : t + 1 = m <;> simp [h, show (t = m - 1) ↔ (t + 1 = m) by omega]]
      rw [Finset.sum_ite_eq' (Finset.range m) (m - 1)]; simp [Finset.mem_range, show m - 1 < m by omega]
    rw [hA, hB]; ring
  have hH2_eq : ∑ t ∈ Finset.range bp, stepTermFastR sh16 hf2 (fun k => ∑ j ∈ Finset.Ico 0 (m + k), z' j) t =
      (∑ u ∈ Finset.Ico (max jStart m) s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z' u)) +
      ((lamN : ℝ) / (lamD : ℝ)) * z' m := by
    have hterm : ∀ t ∈ Finset.range bp,
        stepTermFastR sh16 hf2 (fun k => ∑ j ∈ Finset.Ico 0 (m + k), z' j) t =
        (if jStart ≤ m + t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z' (m + t)) else 0) +
        (if t = 0 then ((lamN : ℝ) / (lamD : ℝ)) * z' m else 0) := by
      intro t ht
      have ht_lt : t < bp := Finset.mem_range.mp ht
      have hsp_eq := hsp2.2 t (by rw [htr2.1]; exact ht_lt) (hkzTailRhs16 lnGbHiLit180 (t + 1)) (htr2.2 t ht_lt)
      unfold stepTermFastR; dsimp only [hf2, mkHalf2InnerShIntFast]
      rw [List.getD_eq_getElem?_getD, hsp_eq, Option.getD_some]
      simp only [Nat.zero_add]
      have hdiff : (∑ j ∈ Finset.Ico 0 (m + (t + 1)), z' j) - (∑ j ∈ Finset.Ico 0 (m + t), z' j) = z' (m + t) := by
        rw [show m + (t + 1) = (m + t) + 1 by omega, sum_ico_succ_l2 z' 0 (m + t) (Nat.zero_le _)]; ring
      have harg : (sh16 : ℝ) / (D16 : ℝ) + ∑ j ∈ Finset.Ico 0 (m + t), z' j - ∑ j ∈ Finset.Ico 0 (m + (t + 1)), z' j =
          (sh16 : ℝ) / (D16 : ℝ) - z' (m + t) := by linarith
      rw [harg, hdiff]
      by_cases hj : jStart ≤ m + t <;> by_cases ht0 : t = 0
      · subst ht0; simp [hj, Nat.ble_eq_true_of_le hj]
      · have hbeq : Nat.beq t 0 = false := by cases hb : Nat.beq t 0; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) ht0
        simp [hj, Nat.ble_eq_true_of_le hj, hbeq, ht0]
      · subst ht0
        have hnb : Nat.ble jStart (m + 0) = false := by cases hb : Nat.ble jStart (m + 0); rfl; exact absurd (Nat.le_of_ble_eq_true hb) hj
        simp [hj, hnb]
      · have hnb : Nat.ble jStart (m + t) = false := by cases hb : Nat.ble jStart (m + t); rfl; exact absurd (Nat.le_of_ble_eq_true hb) hj
        have hbeq : Nat.beq t 0 = false := by cases hb : Nat.beq t 0; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) ht0
        simp [hj, hnb, hbeq, ht0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hA : ∑ t ∈ Finset.range bp, (if jStart ≤ m + t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z' (m + t)) else 0) =
        ∑ u ∈ Finset.Ico (max jStart m) s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z' u) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun t _ => m + t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht; simp only [Finset.mem_Ico]; omega
      · intro _ _ _ _ h; omega
      · intro u hu; simp only [Finset.mem_Ico] at hu; exact ⟨u - m, by simp; omega, by omega⟩
      · intro _ _; rfl
    have hB : ∑ t ∈ Finset.range bp, (if t = 0 then ((lamN : ℝ) / (lamD : ℝ)) * z' m else 0) =
        ((lamN : ℝ) / (lamD : ℝ)) * z' m := by
      rw [Finset.sum_ite_eq' (Finset.range bp) 0]; simp [Finset.mem_range, show 0 < bp by omega]
    rw [hA, hB]
  have hsum_all : ∑ u ∈ Finset.Ico jStart s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z' u) =
      (∑ u ∈ Finset.Ico jStart m, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z' u)) +
      (∑ u ∈ Finset.Ico (max jStart m) s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z' u)) := by
    by_cases hj : jStart ≤ m
    · rw [max_eq_right hj]; exact sum_ico_split_l2 _ jStart m s hj (by omega)
    · rw [max_eq_left (by omega), Finset.Ico_eq_empty_of_le (a := jStart) (b := m) (by omega), Finset.sum_empty, zero_add]
  have hlam_bdry : ((lamN : ℝ) / (lamD : ℝ)) * (z' (m - 1) - z' m) ≤
      (ceilDiv (lamN * bdry16) lamD : ℝ) / (D16 : ℝ) := by
    have h1 : z' (m - 1) - z' m ≤ (bdry16 : ℝ) / (D16 : ℝ) := by
      have h' : z' (m - 1) - z' m ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ) := by
        dsimp only [z']; have := hyp.hbdry_lll (by decide); linarith
      exact h'.trans (le_q24ToQ16Ceil LN_LLL_Q24)
    have hlam_nn : (0 : ℝ) ≤ (lamN : ℝ) / (lamD : ℝ) :=
      div_nonneg (by exact_mod_cast hlamN_nn) (by exact_mod_cast hlamD_pos.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hlam_nn
    have h3 := div_le_div_of_nonneg_right (real_le_ceilDiv (a := lamN * bdry16) hlamD_pos) hD16.le
    have h4 : ((lamN : ℝ) / (lamD : ℝ)) * ((bdry16 : ℝ) / (D16 : ℝ)) =
        ((lamN * bdry16 : Int) : ℝ) / (lamD : ℝ) / (D16 : ℝ) := by
      push_cast; field_simp [(by exact_mod_cast hlamD_pos : (0 : ℝ) < (lamD : ℝ)).ne', hD16.ne']
    linarith
  have hc_pos : 0 < cInt := (log_theta3_le_psiHatR_of_lnCDivPi (zu := 0) hlnCF hlgsS).1
  have htheta_sum : ∑ u ∈ Finset.Ico jStart s,
      Real.log (theta3 ((cInt : ℝ) * Real.exp (-(lgsR' - z' u)))) ≤
      ∑ u ∈ Finset.Ico jStart s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z' u) :=
    Finset.sum_le_sum fun u _ => (log_theta3_le_psiHatR_of_lnCDivPi (zu := z' u) hlnCF hlgsS).2
  set tot16 : Int := (cInt : Int) * (D16 : Int) + ceilDiv (lamN * bdry16) lamD + h1Val16 + h2Val16
  have htot_le : (tot16 : ℝ) / (D16 : ℝ) ≤ (boundQ24 : ℝ) / (D24 : ℝ) := by
    have hR : ((S24 : Int) : ℝ) * (tot16 : ℝ) ≤ (boundQ24 : ℝ) := by exact_mod_cast hbd_t
    unfold S24 at hR; unfold D16 D24; norm_num at hR ⊢; linarith
  have htot_eq : (tot16 : ℝ) / (D16 : ℝ) =
      (cInt : ℝ) + (ceilDiv (lamN * bdry16) lamD : ℝ) / (D16 : ℝ) +
      (h1Val16 : ℝ) / (D16 : ℝ) + (h2Val16 : ℝ) / (D16 : ℝ) := by
    dsimp only [tot16]; push_cast; field_simp [hD16.ne']
  rw [show hf1.len = m from rfl, hH1_eq] at hH1
  rw [show hf2.len = bp from rfl, hH2_eq] at hH2
  refine ⟨cInt, hc_pos, hcMin, ?_⟩
  rw [← shifted_log_eq (avg := avg)]
  change (cInt : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((cInt : ℝ) * Real.exp (-(lgsR' - z' u)))) ≤
      (boundQ24 : ℝ) / (D24 : ℝ)
  linarith [htheta_sum, hsum_all, hH1, hH2, hlam_bdry, htot_eq, htot_le]

/-- Signed-`lgsLoShQ24` `L2` `DW5` validity on `t ∈ [t0Q24, t1Q24]` and shifted prefix bin `pm' ∈ [pmLo16/D16, pmHi16/D16]`. -/
def W14L2ShIntDW5BinValid (s cap : Nat) (t0Q24 t1Q24 pmLo16 pmHi16 : Int) : Prop :=
  ∀ (z : Nat → ℝ) (lgsR : ℝ),
    W6BlockHyp s 96 (s - 96) false 0 none 25 z →
    lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ) →
    ((s : Int) * t0Q24 : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 s, z j →
    ∑ j ∈ Finset.Ico 0 s, z j ≤ ((s : Int) * t1Q24 : ℝ) / (D24 : ℝ) →
    (pmLo16 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 (s - 96), (z j - (∑ i ∈ Finset.Ico 0 s, z i) / (s : ℝ)) →
    ∑ j ∈ Finset.Ico 0 (s - 96), (z j - (∑ i ∈ Finset.Ico 0 s, z i) / (s : ℝ)) ≤ (pmHi16 : ℝ) / (D16 : ℝ) →
    ∃ caps : DW5Caps,
      DW5LogBoundsCap s 18 z lgsR caps ∧
      w6EnumCyFn s caps.toFn + 7 * w6EnumCyFn s (caps.div 1000000).toFn ≤ cap

theorem w14L2ShIntDW5Bin_of_unif {s boundQ24 N_cap cap : Nat} {t0Q24 t1Q24 pmLo16 pmHi16 : Int}
    (h0 : W14L2ShIntBinValid s 0 boundQ24 t0Q24 t1Q24 pmLo16 pmHi16)
    (hexp : expMulCheckNat 1 boundQ24 D24 N_cap 1 = true)
    (hcy : w6EnumCyFn s (DW5Caps.unif N_cap).toFn +
           7 * w6EnumCyFn s ((DW5Caps.unif N_cap).div 1000000).toFn ≤ cap) :
    W14L2ShIntDW5BinValid s cap t0Q24 t1Q24 pmLo16 pmHi16 := fun z lgsR hyp hlgs hpLo hpHi hpmLo hpmHi =>
  w12_l2_dw5_of_unif (h0 z lgsR hyp hlgs hpLo hpHi hpmLo hpmHi) hexp hcy

theorem w14L2ShIntDW5Bin_merge {s cap : Nat} {t0Q24 t1Q24 a b b' c : Int}
    (hb : b' ≤ b)
    (h1 : W14L2ShIntDW5BinValid s cap t0Q24 t1Q24 a b)
    (h2 : W14L2ShIntDW5BinValid s cap t0Q24 t1Q24 b' c) :
    W14L2ShIntDW5BinValid s cap t0Q24 t1Q24 a c := by
  intro z lgsR hyp hlgs hpLo hpHi ha hc
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  by_cases hle : ∑ j ∈ Finset.Ico 0 (s - 96), (z j - (∑ i ∈ Finset.Ico 0 s, z i) / (s : ℝ)) ≤ (b : ℝ) / (D16 : ℝ)
  · exact h1 z lgsR hyp hlgs hpLo hpHi ha hle
  · have hbR : (b' : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    exact h2 z lgsR hyp hlgs hpLo hpHi ((div_le_div_of_nonneg_right hbR hD16.le).trans (by linarith)) hc

theorem w14L2ShIntDW5Bin_global {s cap : Nat} {t0Q24 t1Q24 lo hi : Int}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hs97 : 97 ≤ s) (hs160 : s ≤ 160)
    (hyp : W6BlockHyp s 96 (s - 96) false 0 none 25 z)
    (hlgs : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ))
    (hpLo : ((s : Int) * t0Q24 : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 s, z j)
    (hpHi : ∑ j ∈ Finset.Ico 0 s, z j ≤ ((s : Int) * t1Q24 : ℝ) / (D24 : ℝ))
    (hlo : lo ≤ prefLo16ShInt s ((lnGbLoLit180 s : Int) + EPS_TOP_LO_Q24 - t1Q24) (s - 96))
    (hhi : q24ToQ16Ceil ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ≤ hi)
    (hbin : W14L2ShIntDW5BinValid s cap t0Q24 t1Q24 lo hi) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap s 18 z lgsR caps ∧
      w6EnumCyFn s caps.toFn + 7 * w6EnumCyFn s (caps.div 1000000).toFn ≤ cap := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  set avg : ℝ := (∑ i ∈ Finset.Ico 0 s, z i) / (s : ℝ)
  set z' : Nat → ℝ := fun j => z j - avg
  have hPmLo : (lo : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 (s - 96), z' j :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hlo) hD16.le).trans
      (prefLo16ShInt_le hs97 hs160 hyp hpHi (s - 96) (by omega))
  have hPmHi : ∑ j ∈ Finset.Ico 0 (s - 96), z' j ≤ (hi : ℝ) / (D16 : ℝ) := by
    have hsum0 : ∑ j ∈ Finset.Ico 0 s, z' j = 0 := by
      simp only [z', Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
      dsimp only [avg]; field_simp [hs_pos.ne']; ring
    have hsp := sum_ico_split_l2 z' 0 (s - 96) s (Nat.zero_le _) (by omega)
    have hu := hyp.hsplit_U (by decide)
    have hL : ∑ j ∈ Finset.Ico 0 (s - 96), z' j =
        (∑ j ∈ Finset.Ico 0 (s - 96), z j) - ((s - 96 : Nat) : ℝ) * avg := by
      simp only [z', Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
    have hR : ∑ j ∈ Finset.Ico (s - 96) s, z' j =
        (∑ j ∈ Finset.Ico (s - 96) s, z j) - ((s - (s - 96) : Nat) : ℝ) * avg := by
      simp only [z', Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hu' : ((s - (s - 96) : Nat) : ℝ) * (∑ j ∈ Finset.Ico 0 (s - 96), z' j) -
        ((s - 96 : Nat) : ℝ) * (∑ j ∈ Finset.Ico (s - 96) s, z' j) ≤
        ((s : Int) * ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) : ℝ) / (D24 : ℝ) := by
      rw [hL, hR]; linarith
    push_cast at hu'; rw [mul_div_assoc] at hu'
    have hcast : ((s - (s - 96) : Nat) : ℝ) = (s : ℝ) - ((s - 96 : Nat) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hcast] at hu'
    have hrew : ((s : ℝ) - ((s - 96 : Nat) : ℝ)) * (∑ j ∈ Finset.Ico 0 (s - 96), z' j) -
        ((s - 96 : Nat) : ℝ) * (∑ j ∈ Finset.Ico (s - 96) s, z' j) =
        (s : ℝ) * (∑ j ∈ Finset.Ico 0 (s - 96), z' j) -
        ((s - 96 : Nat) : ℝ) * (∑ j ∈ Finset.Ico 0 (s - 96), z' j + ∑ j ∈ Finset.Ico (s - 96) s, z' j) := by ring
    have h1 : (s : ℝ) * (∑ j ∈ Finset.Ico 0 (s - 96), z' j) ≤
        (s : ℝ) * ((((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) : ℝ) / (D24 : ℝ)) := by
      rw [← hsp, hsum0, mul_zero, sub_zero] at hrew; push_cast at hu' ⊢; linarith [hrew, hu']
    have hdiv := div_le_div_of_nonneg_right h1 hs_pos.le
    rw [mul_div_cancel_left₀ _ hs_pos.ne', mul_div_cancel_left₀ _ hs_pos.ne'] at hdiv
    exact hdiv.trans ((le_q24ToQ16Ceil _).trans (div_le_div_of_nonneg_right (by exact_mod_cast hhi) hD16.le))
  exact hbin z lgsR hyp hlgs hpLo hpHi hPmLo hPmHi

/-- Convenience `l2_sum_z_le_max` bridge to an integer `tMaxQ24 : Int` (`l2PTotMaxQ24 s ≤ s * tMaxQ24`). -/
theorem w14_l2_sum_z_le_tMax {s : Nat} {tMaxQ24 : Int} {z : Nat → ℝ}
    (hs97 : 97 ≤ s) (hs160 : s ≤ 160)
    (hyp : W6BlockHyp s 96 (s - 96) false 0 none 25 z)
    (hmax : l2PTotMaxQ24 s ≤ (s : Int) * tMaxQ24) :
    ∑ j ∈ Finset.Ico 0 s, z j ≤ ((s : Int) * tMaxQ24 : ℝ) / (D24 : ℝ) := by
  have hD24 : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
  exact (l2_sum_z_le_max hs97 hs160 hyp).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hmax) hD24.le)

#print axioms W8Dm2HkzHyp.ofL2Shifted
#print axioms w14L2ShiftedDW5Bin_of_4
#print axioms w14L2ShiftedDW5Bin_of_5
#print axioms w14L2ShiftedDW5Bin_of_4m
#print axioms w14L2ShiftedDW5Bin_of_3m
#print axioms w14L2ShiftedDW5Bin_of_unif
#print axioms w14L2ShiftedDW5Bin_merge
#print axioms w14L2ShiftedDW5Bin_global
#print axioms w14_l2_t_split_q24
#print axioms mkHalf2InnerShIntFast_jStart_eq_zero
#print axioms w14L2ShIntBinValid_of_split
#print axioms w14L2ShIntDW5Bin_of_unif
#print axioms w14L2ShIntDW5Bin_merge
#print axioms w14L2ShIntDW5Bin_global
#print axioms w14_l2_sum_z_le_tMax

end HermiteSVP.W14.L2Helpers
