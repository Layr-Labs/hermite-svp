import Submission.W6.W6CertsBase
import Submission.W6.W8Poly180

/-!
# Wave-12 Helpers (`(52, 96, 133, β = 169)`): `DW5` Combiners, `L2` `t`-Partitioning, & `gsIterUQ24_W12`

Provides zero-`sorry`, zero-`native_decide` bridge lemmas for:
1. `TOP` (`134 ≤ s ≤ 169`): `log_bound_of_w8_top34_180_bin_j`, `w12_top_dw5_of_unif`,
   `w12_top_dw5_of_4`, `w12_top_dw5_of_5` with `EPS_TOP_W12_LGS = 22500`.
2. `L2` (`126 ≤ s ≤ 133`): `W8Dm2HkzHyp.ofL2`, `l2_tail_bound`, `l2_sum_z_le_max`,
   `w12_l2_t_split`, `log_bound_of_w12_l2_bin_j`, `w12_l2_dw5_of_unif`, `w12_l2_dw5_of_5`.
3. `TopInner` (`126 ≤ s ≤ 133`): `log_bound_of_w12_topInner_bin`.
4. `gsIterUQ24_W12`: O(T*s) pure-`Nat` BKZ tour recurrence with `EPS_TOP_W12_EXIT = 36000`.
-/

set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 2000000

namespace HermiteSVP.W12.Helpers

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs
open HermiteSVP.W6.MathBase HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase
open HermiteSVP.W8.BellmanCert HermiteSVP.W8.BellmanFast HermiteSVP.W8.Poly180

/-- Wave-12 TOP enumeration ellipsoid slack (`enumEllipSlack ≤ 54 * 2^{-16}` at `β ≤ 169`). -/
def EPS_TOP_W12_LGS : Nat := 22500

/-- Wave-12 TOP exit `b_0` log-constant (`skipSlack ≤ 107 * 2^{-16}` at `β ≤ 169`). -/
def EPS_TOP_W12_EXIT : Nat := 36000

/-! ## Section 1: TOP `DW5` Combiners (`jStart = 0, 16, 24, 32, 44`) -/

theorem log_bound_of_w8_top34_180_bin_j {s b_prev m jStart epsTop boundQ24 : Nat}
    {lo hi : Int} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W8Top34BlockHyp180 s b_prev m 25 z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 s + epsTop : Nat) : ℝ) / (D24 : ℝ))
    (hlo : lo ≤ prefLo16Of lnGbHiLit180 lnGbLoLit180 s 0 m)
    (hhi : q24ToQ16Ceil (((gsIterUQ24 s b_prev 25).getD m 0 : Int) + ceilDiv ((m : Int) * 0) (s : Int)) ≤ hi)
    (hbin : W8BinValid lnGbHiLit180 lnGbLoLit180 s m jStart 1 boundQ24 LN_BDRY34_Q24 LN_LOVASZ_Q24 0 0
      ((gsIterUQ24 s b_prev 25).getD m 0 : Int) ((lnGbHiLit180 s + epsTop : Nat) : Int) lo hi) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ) := by
  have hlgs' : lgsR ≤ (((lnGbHiLit180 s + epsTop : Nat) : Int) : ℝ) / (D24 : ℝ) := by
    rw [lnGbHiLit180_eq_all s]; simpa using hlgsHi
  obtain ⟨c, hc, _, hle⟩ := w8BinValid_global hyp.hm_bounds.1 hyp.hm_bounds.2
    (W8Dm2HkzHyp.ofTop34_180 hyp) hlgs' hlo hhi hbin
  exact ⟨c, hc, hle⟩

private theorem sum_ico_le_ico_w12 {s j1 j2 c : Nat} (hj : j1 ≤ j2) (hc : 0 < c) {z : Nat → ℝ} {lgsR : ℝ} :
    ∑ u ∈ Finset.Ico j2 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
      ∑ u ∈ Finset.Ico j1 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) := by
  have hsub : Finset.Ico j2 s ⊆ Finset.Ico j1 s := fun u hu => by
    have h := Finset.mem_Ico.mp hu
    exact Finset.mem_Ico.mpr ⟨by omega, h.2⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ =>
    Real.log_nonneg (W6.MathBase.theta3_ge_one (mul_pos (Nat.cast_pos.mpr hc) (Real.exp_pos _)))

private theorem dw5_entry_of_bound {s cMin jStart boundQ24 N : Nat} {z : Nat → ℝ} {lgsR : ℝ}
    (hlog : ∃ c : Nat, 0 < c ∧ cMin ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ))
    (hexp : expMulCheckNat 1 boundQ24 D24 N 1 = true) :
    ∃ c : Nat, ∃ b : ℝ, cMin ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ b ∧
      Real.exp b ≤ (N : ℝ) := by
  obtain ⟨c, _, hcMin, hle⟩ := hlog
  have hexpR : Real.exp ((boundQ24 : ℝ) / (D24 : ℝ)) ≤ (N : ℝ) := by
    have h := (expMulCheckNat_sound hexp).2.2; simpa using h
  exact ⟨c, (boundQ24 : ℝ) / (D24 : ℝ), hcMin, hle, hexpR⟩

theorem w12_top_dw5_of_unif {s boundQ24 N_cap cap : Nat} {z : Nat → ℝ} {lgsR : ℝ}
    (hs1 : 1 ≤ s)
    (hlog : ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.Ico 0 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ))
    (hexp : expMulCheckNat 1 boundQ24 D24 N_cap 1 = true)
    (hcy : (25 * s * s + 350 * s + 1500) * (N_cap / 2 + 1) + 2000 ≤ cap) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap s 1 z lgsR caps ∧
      w6EnumCyFn s caps.toFn ≤ cap := by
  have hexpR : Real.exp ((boundQ24 : ℝ) / (D24 : ℝ)) ≤ (N_cap : ℝ) := by
    have h := (expMulCheckNat_sound hexp).2.2; simpa using h
  obtain ⟨c, hc, hle⟩ := hlog
  have hico : Finset.Ico 0 s = Finset.range s := by ext x; simp [Finset.mem_range]
  rw [hico] at hle
  refine ⟨DW5Caps.unif N_cap, dw5_of_uniform hc hc hle hexpR, ?_⟩
  have hfn : (DW5Caps.unif N_cap).toFn = fun _ => N_cap := by
    funext j; unfold DW5Caps.toFn DW5Caps.unif mkDW5Cap; split_ifs <;> rfl
  rw [hfn]
  exact (w6EnumCyFn_const_le hs1).trans hcy

theorem w12_top_dw5_of_5 {s b0 b16 b24 b32 b44 n0 n16 n24 n32 n44 cap : Nat} {z : Nat → ℝ} {lgsR : ℝ}
    (h0  : ∃ c : Nat, 0 < c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 0  s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b0  : ℝ) / (D24 : ℝ))
    (h16 : ∃ c : Nat, 0 < c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 16 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b16 : ℝ) / (D24 : ℝ))
    (h24 : ∃ c : Nat, 0 < c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 24 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b24 : ℝ) / (D24 : ℝ))
    (h32 : ∃ c : Nat, 0 < c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 32 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b32 : ℝ) / (D24 : ℝ))
    (h44 : ∃ c : Nat, 0 < c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 44 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b44 : ℝ) / (D24 : ℝ))
    (hexp : (expMulCheckNat 1 b0  D24 n0  1 && expMulCheckNat 1 b16 D24 n16 1 &&
             expMulCheckNat 1 b24 D24 n24 1 && expMulCheckNat 1 b32 D24 n32 1 &&
             expMulCheckNat 1 b44 D24 n44 1) = true)
    (hcy : w6EnumCyFn s (DW5Caps.mk n0 n16 n24 n32 n44).toFn ≤ cap) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap s 1 z lgsR caps ∧
      w6EnumCyFn s caps.toFn ≤ cap := by
  simp only [Bool.and_eq_true] at hexp
  obtain ⟨⟨⟨⟨e0, e16⟩, e24⟩, e32⟩, e44⟩ := hexp
  refine ⟨DW5Caps.mk n0 n16 n24 n32 n44, ⟨?_, ?_, ?_, ?_, ?_⟩, hcy⟩
  · exact dw5_entry_of_bound (by obtain ⟨c, hc, hl⟩ := h0;  exact ⟨c, hc, hc, hl⟩) e0
  · exact dw5_entry_of_bound (by obtain ⟨c, hc, hl⟩ := h16; exact ⟨c, hc, hc, hl⟩) e16
  · exact dw5_entry_of_bound (by obtain ⟨c, hc, hl⟩ := h24; exact ⟨c, hc, hc, hl⟩) e24
  · exact dw5_entry_of_bound (by obtain ⟨c, hc, hl⟩ := h32; exact ⟨c, hc, hc, hl⟩) e32
  · exact dw5_entry_of_bound (by obtain ⟨c, hc, hl⟩ := h44; exact ⟨c, hc, hc, hl⟩) e44

theorem w12_top_dw5_of_4 {s b0 b24 b32 b44 n0 n24 n32 n44 cap : Nat} {z : Nat → ℝ} {lgsR : ℝ}
    (h0  : ∃ c : Nat, 0 < c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 0  s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b0  : ℝ) / (D24 : ℝ))
    (h24 : ∃ c : Nat, 0 < c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 24 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b24 : ℝ) / (D24 : ℝ))
    (h32 : ∃ c : Nat, 0 < c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 32 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b32 : ℝ) / (D24 : ℝ))
    (h44 : ∃ c : Nat, 0 < c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 44 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b44 : ℝ) / (D24 : ℝ))
    (hexp : (expMulCheckNat 1 b0  D24 n0  1 && expMulCheckNat 1 b24 D24 n24 1 &&
             expMulCheckNat 1 b32 D24 n32 1 && expMulCheckNat 1 b44 D24 n44 1) = true)
    (hcy : w6EnumCyFn s (DW5Caps.mk n0 n0 n24 n32 n44).toFn ≤ cap) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap s 1 z lgsR caps ∧
      w6EnumCyFn s caps.toFn ≤ cap := by
  simp only [Bool.and_eq_true] at hexp
  obtain ⟨⟨⟨e0, e24⟩, e32⟩, e44⟩ := hexp
  have h16 : ∃ c : Nat, 0 < c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 16 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b0 : ℝ) / (D24 : ℝ) := by
    obtain ⟨c, hc, hl⟩ := h0
    exact ⟨c, hc, (add_le_add le_rfl (sum_ico_le_ico_w12 (by decide : 0 ≤ 16) hc)).trans hl⟩
  refine ⟨DW5Caps.mk n0 n0 n24 n32 n44, ⟨?_, ?_, ?_, ?_, ?_⟩, hcy⟩
  · exact dw5_entry_of_bound (by obtain ⟨c, hc, hl⟩ := h0;  exact ⟨c, hc, hc, hl⟩) e0
  · exact dw5_entry_of_bound (by obtain ⟨c, hc, hl⟩ := h16; exact ⟨c, hc, hc, hl⟩) e0
  · exact dw5_entry_of_bound (by obtain ⟨c, hc, hl⟩ := h24; exact ⟨c, hc, hc, hl⟩) e24
  · exact dw5_entry_of_bound (by obtain ⟨c, hc, hl⟩ := h32; exact ⟨c, hc, hc, hl⟩) e32
  · exact dw5_entry_of_bound (by obtain ⟨c, hc, hl⟩ := h44; exact ⟨c, hc, hc, hl⟩) e44

theorem w12_top_dw5_of_4m {s m b0 b24 b32 bm n0 n24 n32 nm cap : Nat} {z : Nat → ℝ} {lgsR : ℝ}
    (hm44 : m ≤ 44)
    (h0  : ∃ c : Nat, 0 < c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 0  s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b0  : ℝ) / (D24 : ℝ))
    (h24 : ∃ c : Nat, 0 < c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 24 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b24 : ℝ) / (D24 : ℝ))
    (h32 : ∃ c : Nat, 0 < c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 32 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b32 : ℝ) / (D24 : ℝ))
    (hm  : ∃ c : Nat, 0 < c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico m  s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (bm  : ℝ) / (D24 : ℝ))
    (hexp : (expMulCheckNat 1 b0  D24 n0  1 && expMulCheckNat 1 b24 D24 n24 1 &&
             expMulCheckNat 1 b32 D24 n32 1 && expMulCheckNat 1 bm  D24 nm  1) = true)
    (hcy : w6EnumCyFn s (DW5Caps.mk n0 n0 n24 n32 nm).toFn ≤ cap) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap s 1 z lgsR caps ∧
      w6EnumCyFn s caps.toFn ≤ cap := by
  have h44 : ∃ c : Nat, 0 < c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 44 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (bm : ℝ) / (D24 : ℝ) := by
    obtain ⟨c, hc, hl⟩ := hm
    exact ⟨c, hc, (add_le_add le_rfl (sum_ico_le_ico_w12 hm44 hc)).trans hl⟩
  exact w12_top_dw5_of_4 h0 h24 h32 h44 hexp hcy

/-! ## Section 2: `L2` (`126 ≤ s ≤ 133`) Sound `W6BlockHyp` → `W12InnerBinValid` & `t`-Partitioning -/

/-- Exact sound `pTotMaxQ24` upper bound on `∑_{j=0}^{s-1} z_j` for `L2` (`b_prev = 96`, `s ≤ 160`)! -/
def l2PTotMaxQ24 (s : Nat) : Int :=
  let m := s - 96
  let sgs := ((gsIterUQ24 s 96 25).getD m 0 : Int)
  let tailQ24 := (lnGbHiLit180 s : Int) + EPS_TOP_Q24
  (s : Int) * tailQ24 + ceilDiv ((s : Int) * ((S24 : Int) * hkzTailRhs16 lnGbHiLit180 96 + sgs)) 96

theorem l2_sum_z_le_max {s : Nat} (hs97 : 97 ≤ s) (hs160 : s ≤ 160) {z : Nat → ℝ}
    (hyp : W6BlockHyp s 96 (s - 96) false 0 none 25 z) :
    ∑ j ∈ Finset.Ico 0 s, z j ≤ (l2PTotMaxQ24 s : ℝ) / (D24 : ℝ) := by
  have hD24 : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  set m := s - 96
  have hce96 : ∀ i, m ≤ i → i < m + 96 - 1 → ∀ k, 2 ≤ k → i + k ≤ m + 96 →
      ((k - 1 : Nat) : ℝ) * z i - ∑ j ∈ Finset.Ico (i + 1) (i + k), z j ≤
        ((k : Int) * ((lnGbHiLit180 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ) := by
    intro i hi1 hi2 k hk1 hk2
    have h := hyp.hce_hi (by decide) i hi1 (by omega) k hk1 (by omega)
    rwa [lnGbHiLit180_eq_all k, lnGbCENat180_eq_160 (by omega)]
  have htail96 := hkz_tail_ineq_gen lnGbHiLit180 (a := m) (L := 96) (by decide) hce96
  rw [show m + 96 = s by omega] at htail96
  have hzlast : z (s - 1) ≤ (((lnGbHiLit180 s : Int) + EPS_TOP_Q24 : Int) : ℝ) / (D24 : ℝ) := by
    have h := hyp.hinner_tail rfl
    rwa [lnGbHiLit180_eq_all s, lnGbCENat180_eq_160 hs160]
  have htail_sum : ∑ j ∈ Finset.Ico m s, z j ≤
      (96 : ℝ) * ((((lnGbHiLit180 s : Int) + EPS_TOP_Q24 : Int) : ℝ) / (D24 : ℝ)) +
      (hkzTailRhs16 lnGbHiLit180 96 : ℝ) / (D16 : ℝ) := by
    linarith [htail96, mul_le_mul_of_nonneg_left hzlast (by norm_num : (0 : ℝ) ≤ 96)]
  have hsp := hyp.hsplit_U (by decide)
  have hsm : s - m = 96 := by omega
  rw [hsm] at hsp
  have hsplit := sum_ico_split z 0 m s (Nat.zero_le _) (by omega)
  have h96_sum : (96 : ℝ) * (∑ j ∈ Finset.Ico 0 s, z j) ≤
      (s : ℝ) * (∑ j ∈ Finset.Ico m s, z j) +
      ((s : Int) * ((gsIterUQ24 s 96 25).getD m 0 : Int) : ℝ) / (D24 : ℝ) := by
    have hs_cast : (s : ℝ) = (m : ℝ) + 96 := by exact_mod_cast (show s = m + 96 by omega)
    have h96_cast : ((96 : Nat) : ℝ) = (96 : ℝ) := by norm_num
    rw [h96_cast] at hsp
    have hlin : (96 : ℝ) * (∑ j ∈ Finset.Ico 0 s, z j) - (s : ℝ) * (∑ j ∈ Finset.Ico m s, z j) =
        (96 : ℝ) * (∑ j ∈ Finset.Ico 0 m, z j) - (m : ℝ) * (∑ j ∈ Finset.Ico m s, z j) := by
      rw [hsplit, hs_cast]; ring
    linarith [hsp, hlin]
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hcomb : (96 : ℝ) * (∑ j ∈ Finset.Ico 0 s, z j) ≤
      (96 : ℝ) * ((s : ℝ) * ((((lnGbHiLit180 s : Int) + EPS_TOP_Q24 : Int) : ℝ) / (D24 : ℝ))) +
      (s : ℝ) * ((hkzTailRhs16 lnGbHiLit180 96 : ℝ) / (D16 : ℝ)) +
      ((s : Int) * ((gsIterUQ24 s 96 25).getD m 0 : Int) : ℝ) / (D24 : ℝ) := by
    have hm1 := mul_le_mul_of_nonneg_left htail_sum hs_nn
    linarith [h96_sum, hm1]
  have hS24_eq : (hkzTailRhs16 lnGbHiLit180 96 : ℝ) / (D16 : ℝ) =
      (((S24 : Int) * hkzTailRhs16 lnGbHiLit180 96 : Int) : ℝ) / (D24 : ℝ) := by
    unfold S24 D16 D24; push_cast; ring
  rw [hS24_eq] at hcomb
  set tr : Int := hkzTailRhs16 lnGbHiLit180 96
  set sgs : Int := ((gsIterUQ24 s 96 25).getD m 0 : Int)
  set tq : Int := (lnGbHiLit180 s : Int) + EPS_TOP_Q24
  have hcomb' : (96 : ℝ) * (∑ j ∈ Finset.Ico 0 s, z j) ≤
      (96 : ℝ) * ((s : ℝ) * ((tq : ℝ) / (D24 : ℝ))) +
      (s : ℝ) * (((S24 : ℝ) * (tr : ℝ)) / (D24 : ℝ)) +
      ((s : ℝ) * (sgs : ℝ)) / (D24 : ℝ) := by
    simpa [tr, sgs, tq, Int.cast_add, Int.cast_mul] using hcomb
  have hdiv := div_le_div_of_nonneg_right hcomb' (by norm_num : (0 : ℝ) ≤ 96)
  have hceil := real_le_ceilDiv (a := (s : Int) * ((S24 : Int) * tr + sgs)) (b := 96) (by decide)
  have hceilD := div_le_div_of_nonneg_right hceil hD24.le
  change ∑ j ∈ Finset.Ico 0 s, z j ≤
      (((s : Int) * tq + ceilDiv ((s : Int) * ((S24 : Int) * tr + sgs)) 96 : Int) : ℝ) / (D24 : ℝ)
  rw [Int.cast_add, add_div, Int.cast_mul, Int.cast_natCast]
  have halg1 : ((96 : ℝ) * ((s : ℝ) * ((tq : ℝ) / (D24 : ℝ))) +
      (s : ℝ) * (((S24 : ℝ) * (tr : ℝ)) / (D24 : ℝ)) +
      (s : ℝ) * (sgs : ℝ) / (D24 : ℝ)) / 96 =
      (s : ℝ) * (tq : ℝ) / (D24 : ℝ) +
      (((s : Int) * ((S24 : Int) * tr + sgs) : Int) : ℝ) / (96 : ℝ) / (D24 : ℝ) := by
    push_cast; field_simp [hD24.ne']; ring
  have halg2 : (96 : ℝ) * (∑ j ∈ Finset.Ico 0 s, z j) / 96 = ∑ j ∈ Finset.Ico 0 s, z j := by ring
  rw [halg1, halg2] at hdiv
  linarith [hdiv, hceilD]

theorem l2_sum_z_ge_zero {s : Nat} {z : Nat → ℝ}
    (hyp : W6BlockHyp s 96 (s - 96) false 0 none 25 z) :
    ((0 : Int) : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 s, z j := by
  have h := hyp.hinner_t0 rfl
  simp only [mul_zero, Int.cast_zero, zero_div] at h ⊢
  linarith

theorem l2_tail_bound {s : Nat} (hs160 : s ≤ 160) {z : Nat → ℝ}
    (hyp : W6BlockHyp s 96 (s - 96) false 0 none 25 z) :
    z (s - 1) ≤ (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24) : ℝ) / (D16 : ℝ) := by
  have h := hyp.hinner_tail rfl
  rw [← lnGbCENat180_eq_160 hs160, ← lnGbHiLit180_eq_all s] at h
  exact h.trans (le_q24ToQ16Ceil _)

theorem W8Dm2HkzHyp.ofL2 {s : Nat} (hs97 : 97 ≤ s) (hs160 : s ≤ 160)
    {pTotLoQ24 pTotHiQ24 : Int} {z : Nat → ℝ}
    (hyp : W6BlockHyp s 96 (s - 96) false 0 none 25 z)
    (hlo : (pTotLoQ24 : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 s, z j)
    (hhi : ∑ j ∈ Finset.Ico 0 s, z j ≤ (pTotHiQ24 : ℝ) / (D24 : ℝ)) :
    W8Dm2HkzHyp lnGbHiLit180 lnGbLoLit180 s (s - 96) LN_LLL_Q24 LN_LOVASZ_Q24
      pTotLoQ24 pTotHiQ24 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) z where
  hm_ge := by omega
  hm_lt := by omega
  hprefix := fun r hr1 hrs => by
    have h := hyp.hprefix r hr1 hrs
    have h1 : lnGbHiLit180 r = lnGbCENat160 r := by rw [lnGbHiLit180_eq_all r, lnGbCENat180_eq_160 (by omega)]
    have h2 : lnGbLoLit180 s = lnGbCENat160Lo s := lnGbCENat180Lo_eq_160 hs160
    rwa [h1, h2]
  hsplit_U := hyp.hsplit_U (by decide)
  hlov_lo := hyp.hlovasz_lo (by decide)
  hlov_hi := hyp.hlovasz_hi (by decide)
  hce_lo := fun i hi k hk1 hk2 => by
    have h := hyp.hce_lo (by decide) i hi k hk1 hk2
    have h1 : lnGbHiLit180 k = lnGbCENat160 k := by rw [lnGbHiLit180_eq_all k, lnGbCENat180_eq_160 (by omega)]
    rwa [h1]
  hce_hi := fun i hi1 hi2 k hk1 hk2 => by
    have h := hyp.hce_hi (by decide) i hi1 hi2 k hk1 hk2
    have h1 : lnGbHiLit180 k = lnGbCENat160 k := by rw [lnGbHiLit180_eq_all k, lnGbCENat180_eq_160 (by omega)]
    rwa [h1]
  hbdry := hyp.hbdry_lll (by decide)
  htot_lo := hlo
  htot_hi := hhi

theorem log_bound_of_w12_l2_bin_j {s jStart boundQ24 : Nat}
    {pTotLoQ24 pTotHiQ24 lo hi : Int} {z : Nat → ℝ} {lgsR : ℝ}
    (hs97 : 97 ≤ s) (hs160 : s ≤ 160)
    (hyp : W6BlockHyp s 96 (s - 96) false 0 none 25 z)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ))
    (hpLo : (pTotLoQ24 : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 s, z j)
    (hpHi : ∑ j ∈ Finset.Ico 0 s, z j ≤ (pTotHiQ24 : ℝ) / (D24 : ℝ))
    (hlo : lo ≤ prefLo16Of lnGbHiLit180 lnGbLoLit180 s pTotLoQ24 (s - 96))
    (hhi : q24ToQ16Ceil (((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) + ceilDiv (((s - 96 : Nat) : Int) * pTotHiQ24) (s : Int)) ≤ hi)
    (hbin : W12InnerBinValid lnGbHiLit180 lnGbLoLit180 s (s - 96) jStart 18 boundQ24
      LN_LLL_Q24 LN_LOVASZ_Q24 pTotLoQ24 pTotHiQ24 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int)
      ((lnGbHiLit180 s + EPS_TOP_NAT : Nat) : Int) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24)) lo hi) :
    ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ) := by
  have hlgs' : lgsR ≤ (((lnGbHiLit180 s + EPS_TOP_NAT : Nat) : Int) : ℝ) / (D24 : ℝ) := by
    rw [lnGbHiLit180_eq_all s, lnGbCENat180_eq_160 hs160]; simpa using hlgsHi
  exact w12InnerBinValid_global (by omega) (by omega) (W8Dm2HkzHyp.ofL2 hs97 hs160 hyp hpLo hpHi)
    (l2_tail_bound hs160 hyp) hlgs' hlo hhi hbin

theorem w12_l2_t_split {s : Nat} {z : Nat → ℝ} {pLo pMid pHi : Int} {P : Prop}
    (h1 : (pLo : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 s, z j →
          ∑ j ∈ Finset.Ico 0 s, z j ≤ (pMid : ℝ) / (D24 : ℝ) → P)
    (h2 : (pMid : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 s, z j →
          ∑ j ∈ Finset.Ico 0 s, z j ≤ (pHi : ℝ) / (D24 : ℝ) → P)
    (hlo : (pLo : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 s, z j)
    (hhi : ∑ j ∈ Finset.Ico 0 s, z j ≤ (pHi : ℝ) / (D24 : ℝ)) : P := by
  by_cases hle : ∑ j ∈ Finset.Ico 0 s, z j ≤ (pMid : ℝ) / (D24 : ℝ)
  · exact h1 hlo hle
  · exact h2 (le_of_not_ge hle) hhi

theorem w12_l2_dw5_of_unif {s boundQ24 N_cap cap : Nat} {z : Nat → ℝ} {lgsR : ℝ}
    (hlog : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧
      (c : ℝ) + ∑ u ∈ Finset.Ico 0 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ))
    (hexp : expMulCheckNat 1 boundQ24 D24 N_cap 1 = true)
    (hcy : w6EnumCyFn s (DW5Caps.unif N_cap).toFn + 7 * w6EnumCyFn s ((DW5Caps.unif N_cap).div 1000000).toFn ≤ cap) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap s 18 z lgsR caps ∧
      w6EnumCyFn s caps.toFn + 7 * w6EnumCyFn s (caps.div 1000000).toFn ≤ cap := by
  have hexpR : Real.exp ((boundQ24 : ℝ) / (D24 : ℝ)) ≤ (N_cap : ℝ) := by
    have h := (expMulCheckNat_sound hexp).2.2; simpa using h
  obtain ⟨c, hc, hc18, hle⟩ := hlog
  have hico : Finset.Ico 0 s = Finset.range s := by ext x; simp [Finset.mem_range]
  rw [hico] at hle
  exact ⟨DW5Caps.unif N_cap, dw5_of_uniform hc hc18 hle hexpR, hcy⟩

theorem w12_l2_dw5_of_5 {s b0 b16 b24 b32 b44 n0 n16 n24 n32 n44 cap : Nat} {z : Nat → ℝ} {lgsR : ℝ}
    (h0  : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 0  s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b0  : ℝ) / (D24 : ℝ))
    (h16 : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 16 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b16 : ℝ) / (D24 : ℝ))
    (h24 : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 24 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b24 : ℝ) / (D24 : ℝ))
    (h32 : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 32 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b32 : ℝ) / (D24 : ℝ))
    (h44 : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 44 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b44 : ℝ) / (D24 : ℝ))
    (hexp : (expMulCheckNat 1 b0  D24 n0  1 && expMulCheckNat 1 b16 D24 n16 1 &&
             expMulCheckNat 1 b24 D24 n24 1 && expMulCheckNat 1 b32 D24 n32 1 &&
             expMulCheckNat 1 b44 D24 n44 1) = true)
    (hcy : w6EnumCyFn s (DW5Caps.mk n0 n16 n24 n32 n44).toFn +
           7 * w6EnumCyFn s ((DW5Caps.mk n0 n16 n24 n32 n44).div 1000000).toFn ≤ cap) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap s 18 z lgsR caps ∧
      w6EnumCyFn s caps.toFn + 7 * w6EnumCyFn s (caps.div 1000000).toFn ≤ cap := by
  simp only [Bool.and_eq_true] at hexp
  obtain ⟨⟨⟨⟨e0, e16⟩, e24⟩, e32⟩, e44⟩ := hexp
  refine ⟨DW5Caps.mk n0 n16 n24 n32 n44, ⟨?_, ?_, ?_, ?_, ?_⟩, hcy⟩
  · exact dw5_entry_of_bound h0  e0
  · exact dw5_entry_of_bound h16 e16
  · exact dw5_entry_of_bound h24 e24
  · exact dw5_entry_of_bound h32 e32
  · exact dw5_entry_of_bound h44 e44

theorem w12_l2_dw5_of_4 {s b0 b24 b32 b44 n0 n24 n32 n44 cap : Nat} {z : Nat → ℝ} {lgsR : ℝ}
    (h0  : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 0  s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b0  : ℝ) / (D24 : ℝ))
    (h24 : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 24 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b24 : ℝ) / (D24 : ℝ))
    (h32 : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 32 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b32 : ℝ) / (D24 : ℝ))
    (h44 : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 44 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b44 : ℝ) / (D24 : ℝ))
    (hexp : (expMulCheckNat 1 b0  D24 n0  1 && expMulCheckNat 1 b24 D24 n24 1 &&
             expMulCheckNat 1 b32 D24 n32 1 && expMulCheckNat 1 b44 D24 n44 1) = true)
    (hcy : w6EnumCyFn s (DW5Caps.mk n0 n0 n24 n32 n44).toFn +
           7 * w6EnumCyFn s ((DW5Caps.mk n0 n0 n24 n32 n44).div 1000000).toFn ≤ cap) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap s 18 z lgsR caps ∧
      w6EnumCyFn s caps.toFn + 7 * w6EnumCyFn s (caps.div 1000000).toFn ≤ cap := by
  simp only [Bool.and_eq_true] at hexp
  obtain ⟨⟨⟨e0, e24⟩, e32⟩, e44⟩ := hexp
  have h16 : ∃ c : Nat, 0 < c ∧ 18 ≤ c ∧ (c : ℝ) + ∑ u ∈ Finset.Ico 16 s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (b0 : ℝ) / (D24 : ℝ) := by
    obtain ⟨c, hc, hc18, hl⟩ := h0
    exact ⟨c, hc, hc18, (add_le_add le_rfl (sum_ico_le_ico_w12 (by decide : 0 ≤ 16) hc)).trans hl⟩
  exact ⟨DW5Caps.mk n0 n0 n24 n32 n44,
         ⟨dw5_entry_of_bound h0 e0, dw5_entry_of_bound h16 e0, dw5_entry_of_bound h24 e24,
          dw5_entry_of_bound h32 e32, dw5_entry_of_bound h44 e44⟩, hcy⟩

/-! ## Section 2.5: Per-Bin `DW5` Combiners (Each Bin Optimizes Its Own `DW5Caps`!) -/

def W12TopDW5BinValid (s b_prev m epsTop cap : Nat) (pmLo16 pmHi16 : Int) : Prop :=
  ∀ (z : Nat → ℝ) (lgsR : ℝ),
    W8Top34BlockHyp180 s b_prev m 25 z →
    lgsR ≤ ((lnGbCENat180 s + epsTop : Nat) : ℝ) / (D24 : ℝ) →
    (pmLo16 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 m, z j →
    ∑ j ∈ Finset.Ico 0 m, z j ≤ (pmHi16 : ℝ) / (D16 : ℝ) →
    ∃ caps : DW5Caps, DW5LogBoundsCap s 1 z lgsR caps ∧ w6EnumCyFn s caps.toFn ≤ cap

theorem w12TopDW5Bin_of_4 {s b_prev m epsTop b0 b24 b32 b44 n0 n24 n32 n44 cap : Nat}
    {pmLo16 pmHi16 : Int}
    (h0  : W8BinValid lnGbHiLit180 lnGbLoLit180 s m 0  1 b0  LN_BDRY34_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s b_prev 25).getD m 0 : Int) ((lnGbHiLit180 s + epsTop : Nat) : Int) pmLo16 pmHi16)
    (h24 : W8BinValid lnGbHiLit180 lnGbLoLit180 s m 24 1 b24 LN_BDRY34_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s b_prev 25).getD m 0 : Int) ((lnGbHiLit180 s + epsTop : Nat) : Int) pmLo16 pmHi16)
    (h32 : W8BinValid lnGbHiLit180 lnGbLoLit180 s m 32 1 b32 LN_BDRY34_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s b_prev 25).getD m 0 : Int) ((lnGbHiLit180 s + epsTop : Nat) : Int) pmLo16 pmHi16)
    (h44 : W8BinValid lnGbHiLit180 lnGbLoLit180 s m 44 1 b44 LN_BDRY34_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s b_prev 25).getD m 0 : Int) ((lnGbHiLit180 s + epsTop : Nat) : Int) pmLo16 pmHi16)
    (hexp : (expMulCheckNat 1 b0 D24 n0 1 && expMulCheckNat 1 b24 D24 n24 1 &&
             expMulCheckNat 1 b32 D24 n32 1 && expMulCheckNat 1 b44 D24 n44 1) = true)
    (hcy : w6EnumCyFn s (DW5Caps.mk n0 n0 n24 n32 n44).toFn ≤ cap) :
    W12TopDW5BinValid s b_prev m epsTop cap pmLo16 pmHi16 := by
  intro z lgsR hyp hlgs hlo hhi
  have hyp8 := W8Dm2HkzHyp.ofTop34_180 hyp
  have hlgs' : lgsR ≤ (((lnGbHiLit180 s + epsTop : Nat) : Int) : ℝ) / (D24 : ℝ) := by
    rw [lnGbHiLit180_eq_all s]; simpa using hlgs
  exact w12_top_dw5_of_4
    (by obtain ⟨c, hc, _, hl⟩ := h0  z lgsR hyp8 hlgs' hlo hhi; exact ⟨c, hc, hl⟩)
    (by obtain ⟨c, hc, _, hl⟩ := h24 z lgsR hyp8 hlgs' hlo hhi; exact ⟨c, hc, hl⟩)
    (by obtain ⟨c, hc, _, hl⟩ := h32 z lgsR hyp8 hlgs' hlo hhi; exact ⟨c, hc, hl⟩)
    (by obtain ⟨c, hc, _, hl⟩ := h44 z lgsR hyp8 hlgs' hlo hhi; exact ⟨c, hc, hl⟩)
    hexp hcy

theorem w12TopDW5Bin_of_4m {s b_prev m epsTop b0 b24 b32 bm n0 n24 n32 nm cap : Nat}
    {pmLo16 pmHi16 : Int}
    (hm44 : m ≤ 44)
    (h0  : W8BinValid lnGbHiLit180 lnGbLoLit180 s m 0  1 b0  LN_BDRY34_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s b_prev 25).getD m 0 : Int) ((lnGbHiLit180 s + epsTop : Nat) : Int) pmLo16 pmHi16)
    (h24 : W8BinValid lnGbHiLit180 lnGbLoLit180 s m 24 1 b24 LN_BDRY34_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s b_prev 25).getD m 0 : Int) ((lnGbHiLit180 s + epsTop : Nat) : Int) pmLo16 pmHi16)
    (h32 : W8BinValid lnGbHiLit180 lnGbLoLit180 s m 32 1 b32 LN_BDRY34_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s b_prev 25).getD m 0 : Int) ((lnGbHiLit180 s + epsTop : Nat) : Int) pmLo16 pmHi16)
    (hm  : W8BinValid lnGbHiLit180 lnGbLoLit180 s m m  1 bm  LN_BDRY34_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s b_prev 25).getD m 0 : Int) ((lnGbHiLit180 s + epsTop : Nat) : Int) pmLo16 pmHi16)
    (hexp : (expMulCheckNat 1 b0 D24 n0 1 && expMulCheckNat 1 b24 D24 n24 1 &&
             expMulCheckNat 1 b32 D24 n32 1 && expMulCheckNat 1 bm D24 nm 1) = true)
    (hcy : w6EnumCyFn s (DW5Caps.mk n0 n0 n24 n32 nm).toFn ≤ cap) :
    W12TopDW5BinValid s b_prev m epsTop cap pmLo16 pmHi16 := by
  intro z lgsR hyp hlgs hlo hhi
  have hyp8 := W8Dm2HkzHyp.ofTop34_180 hyp
  have hlgs' : lgsR ≤ (((lnGbHiLit180 s + epsTop : Nat) : Int) : ℝ) / (D24 : ℝ) := by
    rw [lnGbHiLit180_eq_all s]; simpa using hlgs
  exact w12_top_dw5_of_4m hm44
    (by obtain ⟨c, hc, _, hl⟩ := h0  z lgsR hyp8 hlgs' hlo hhi; exact ⟨c, hc, hl⟩)
    (by obtain ⟨c, hc, _, hl⟩ := h24 z lgsR hyp8 hlgs' hlo hhi; exact ⟨c, hc, hl⟩)
    (by obtain ⟨c, hc, _, hl⟩ := h32 z lgsR hyp8 hlgs' hlo hhi; exact ⟨c, hc, hl⟩)
    (by obtain ⟨c, hc, _, hl⟩ := hm  z lgsR hyp8 hlgs' hlo hhi; exact ⟨c, hc, hl⟩)
    hexp hcy

theorem w12TopDW5Bin_of_unif {s b_prev m epsTop boundQ24 N_cap cap : Nat}
    {pmLo16 pmHi16 : Int}
    (hs1 : 1 ≤ s)
    (h0  : W8BinValid lnGbHiLit180 lnGbLoLit180 s m 0 1 boundQ24 LN_BDRY34_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s b_prev 25).getD m 0 : Int) ((lnGbHiLit180 s + epsTop : Nat) : Int) pmLo16 pmHi16)
    (hexp : expMulCheckNat 1 boundQ24 D24 N_cap 1 = true)
    (hcy : (25 * s * s + 350 * s + 1500) * (N_cap / 2 + 1) + 2000 ≤ cap) :
    W12TopDW5BinValid s b_prev m epsTop cap pmLo16 pmHi16 := by
  intro z lgsR hyp hlgs hlo hhi
  have hyp8 := W8Dm2HkzHyp.ofTop34_180 hyp
  have hlgs' : lgsR ≤ (((lnGbHiLit180 s + epsTop : Nat) : Int) : ℝ) / (D24 : ℝ) := by
    rw [lnGbHiLit180_eq_all s]; simpa using hlgs
  exact w12_top_dw5_of_unif hs1
    (by obtain ⟨c, hc, _, hl⟩ := h0 z lgsR hyp8 hlgs' hlo hhi; exact ⟨c, hc, hl⟩)
    hexp hcy

theorem w12TopDW5Bin_merge {s b_prev m epsTop cap : Nat} {a b b' c : Int}
    (hb : b' ≤ b)
    (h1 : W12TopDW5BinValid s b_prev m epsTop cap a b)
    (h2 : W12TopDW5BinValid s b_prev m epsTop cap b' c) :
    W12TopDW5BinValid s b_prev m epsTop cap a c := by
  intro z lgsR hyp hlgs ha hc
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  by_cases hle : ∑ j ∈ Finset.Ico 0 m, z j ≤ (b : ℝ) / (D16 : ℝ)
  · exact h1 z lgsR hyp hlgs ha hle
  · have hbR : (b' : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    exact h2 z lgsR hyp hlgs ((div_le_div_of_nonneg_right hbR hD16.le).trans (by linarith)) hc

theorem w12TopDW5Bin_global {s b_prev m epsTop cap : Nat} {lo hi : Int} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W8Top34BlockHyp180 s b_prev m 25 z)
    (hlgs : lgsR ≤ ((lnGbCENat180 s + epsTop : Nat) : ℝ) / (D24 : ℝ))
    (hlo : lo ≤ prefLo16Of lnGbHiLit180 lnGbLoLit180 s 0 m)
    (hhi : q24ToQ16Ceil (((gsIterUQ24 s b_prev 25).getD m 0 : Int) + ceilDiv ((m : Int) * 0) (s : Int)) ≤ hi)
    (hbin : W12TopDW5BinValid s b_prev m epsTop cap lo hi) :
    ∃ caps : DW5Caps, DW5LogBoundsCap s 1 z lgsR caps ∧ w6EnumCyFn s caps.toFn ≤ cap := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  have hm_lt := hyp.hm_bounds.2
  have hyp8 := W8Dm2HkzHyp.ofTop34_180 hyp
  have hPmLo : (lo : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 m, z j :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hlo) hD16.le).trans (prefLo16Of_le hyp8 (by omega))
  have hPmHi : ∑ j ∈ Finset.Ico 0 m, z j ≤ (hi : ℝ) / (D16 : ℝ) := by
    have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hsp := sum_ico_split z 0 m s (Nat.zero_le _) (by omega)
    have hu := hyp.hsplit_U
    set sq : Int := ((gsIterUQ24 s b_prev 25).getD m 0 : Int)
    have hcast : ((s - m : Nat) : ℝ) = (s : ℝ) - (m : ℝ) := by
      have : (s - m : Nat) + m = s := by omega
      have : ((s - m : Nat) : ℝ) + (m : ℝ) = (s : ℝ) := by exact_mod_cast this
      linarith
    have h1 : (s : ℝ) * (∑ j ∈ Finset.Ico 0 m, z j) ≤ (s : ℝ) * ((sq : ℝ) / (D24 : ℝ)) := by
      push_cast at hu; rw [mul_div_assoc, hcast] at hu; nlinarith [hsp, hyp.htop_sum]
    have h2 : ∑ j ∈ Finset.Ico 0 m, z j ≤ (sq : ℝ) / (D24 : ℝ) := le_of_mul_le_mul_left h1 hspos
    have h3 : (sq : ℝ) / (D24 : ℝ) ≤ (q24ToQ16Ceil (sq + ceilDiv ((m : Int) * 0) (s : Int)) : ℝ) / (D16 : ℝ) := by
      have hc0 : ceilDiv ((m : Int) * 0) (s : Int) = 0 := by
        unfold ceilDiv; simp only [mul_zero, zero_add]
        exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
      rw [hc0, add_zero]; exact le_q24ToQ16Ceil sq
    exact h2.trans (h3.trans (div_le_div_of_nonneg_right (by exact_mod_cast hhi) hD16.le))
  exact hbin z lgsR hyp hlgs hPmLo hPmHi

def W12L2DW5BinValid (s : Nat) (pTotLoQ24 pTotHiQ24 : Int) (cap : Nat) (pmLo16 pmHi16 : Int) : Prop :=
  ∀ (z : Nat → ℝ) (lgsR : ℝ),
    W6BlockHyp s 96 (s - 96) false 0 none 25 z →
    lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ) →
    (pTotLoQ24 : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 s, z j →
    ∑ j ∈ Finset.Ico 0 s, z j ≤ (pTotHiQ24 : ℝ) / (D24 : ℝ) →
    (pmLo16 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 (s - 96), z j →
    ∑ j ∈ Finset.Ico 0 (s - 96), z j ≤ (pmHi16 : ℝ) / (D16 : ℝ) →
    ∃ caps : DW5Caps, DW5LogBoundsCap s 18 z lgsR caps ∧
      w6EnumCyFn s caps.toFn + 7 * w6EnumCyFn s (caps.div 1000000).toFn ≤ cap

theorem w12L2DW5Bin_of_4 {s b0 b24 b32 b44 n0 n24 n32 n44 cap : Nat}
    {pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 : Int}
    (hs97 : 97 ≤ s) (hs160 : s ≤ 160)
    (h0  : W12InnerBinValid lnGbHiLit180 lnGbLoLit180 s (s - 96) 0  18 b0  LN_LLL_Q24 LN_LOVASZ_Q24 pTotLoQ24 pTotHiQ24 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s + EPS_TOP_NAT : Nat) : Int) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24)) pmLo16 pmHi16)
    (h24 : W12InnerBinValid lnGbHiLit180 lnGbLoLit180 s (s - 96) 24 18 b24 LN_LLL_Q24 LN_LOVASZ_Q24 pTotLoQ24 pTotHiQ24 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s + EPS_TOP_NAT : Nat) : Int) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24)) pmLo16 pmHi16)
    (h32 : W12InnerBinValid lnGbHiLit180 lnGbLoLit180 s (s - 96) 32 18 b32 LN_LLL_Q24 LN_LOVASZ_Q24 pTotLoQ24 pTotHiQ24 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s + EPS_TOP_NAT : Nat) : Int) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24)) pmLo16 pmHi16)
    (h44 : W12InnerBinValid lnGbHiLit180 lnGbLoLit180 s (s - 96) 44 18 b44 LN_LLL_Q24 LN_LOVASZ_Q24 pTotLoQ24 pTotHiQ24 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s + EPS_TOP_NAT : Nat) : Int) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24)) pmLo16 pmHi16)
    (hexp : (expMulCheckNat 1 b0 D24 n0 1 && expMulCheckNat 1 b24 D24 n24 1 &&
             expMulCheckNat 1 b32 D24 n32 1 && expMulCheckNat 1 b44 D24 n44 1) = true)
    (hcy : w6EnumCyFn s (DW5Caps.mk n0 n0 n24 n32 n44).toFn +
           7 * w6EnumCyFn s ((DW5Caps.mk n0 n0 n24 n32 n44).div 1000000).toFn ≤ cap) :
    W12L2DW5BinValid s pTotLoQ24 pTotHiQ24 cap pmLo16 pmHi16 := by
  intro z lgsR hyp hlgs hpLo hpHi hlo hhi
  have hyp8 := W8Dm2HkzHyp.ofL2 hs97 hs160 hyp hpLo hpHi
  have htail := l2_tail_bound hs160 hyp
  have hlgs' : lgsR ≤ (((lnGbHiLit180 s + EPS_TOP_NAT : Nat) : Int) : ℝ) / (D24 : ℝ) := by
    rw [lnGbHiLit180_eq_all s, lnGbCENat180_eq_160 hs160]; simpa using hlgs
  exact w12_l2_dw5_of_4
    (h0  z lgsR hyp8 htail hlgs' hlo hhi)
    (h24 z lgsR hyp8 htail hlgs' hlo hhi)
    (h32 z lgsR hyp8 htail hlgs' hlo hhi)
    (h44 z lgsR hyp8 htail hlgs' hlo hhi)
    hexp hcy

theorem w12L2DW5Bin_of_unif {s boundQ24 N_cap cap : Nat}
    {pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 : Int}
    (hs97 : 97 ≤ s) (hs160 : s ≤ 160)
    (h0  : W12InnerBinValid lnGbHiLit180 lnGbLoLit180 s (s - 96) 0 18 boundQ24 LN_LLL_Q24 LN_LOVASZ_Q24 pTotLoQ24 pTotHiQ24 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) ((lnGbHiLit180 s + EPS_TOP_NAT : Nat) : Int) (q24ToQ16Ceil ((lnGbHiLit180 s : Int) + EPS_TOP_Q24)) pmLo16 pmHi16)
    (hexp : expMulCheckNat 1 boundQ24 D24 N_cap 1 = true)
    (hcy : w6EnumCyFn s (DW5Caps.unif N_cap).toFn + 7 * w6EnumCyFn s ((DW5Caps.unif N_cap).div 1000000).toFn ≤ cap) :
    W12L2DW5BinValid s pTotLoQ24 pTotHiQ24 cap pmLo16 pmHi16 := by
  intro z lgsR hyp hlgs hpLo hpHi hlo hhi
  have hyp8 := W8Dm2HkzHyp.ofL2 hs97 hs160 hyp hpLo hpHi
  have htail := l2_tail_bound hs160 hyp
  have hlgs' : lgsR ≤ (((lnGbHiLit180 s + EPS_TOP_NAT : Nat) : Int) : ℝ) / (D24 : ℝ) := by
    rw [lnGbHiLit180_eq_all s, lnGbCENat180_eq_160 hs160]; simpa using hlgs
  exact w12_l2_dw5_of_unif (h0 z lgsR hyp8 htail hlgs' hlo hhi) hexp hcy

theorem w12L2DW5Bin_merge {s cap : Nat} {pTotLoQ24 pTotHiQ24 a b b' c : Int}
    (hb : b' ≤ b)
    (h1 : W12L2DW5BinValid s pTotLoQ24 pTotHiQ24 cap a b)
    (h2 : W12L2DW5BinValid s pTotLoQ24 pTotHiQ24 cap b' c) :
    W12L2DW5BinValid s pTotLoQ24 pTotHiQ24 cap a c := by
  intro z lgsR hyp hlgs hpLo hpHi ha hc
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  by_cases hle : ∑ j ∈ Finset.Ico 0 (s - 96), z j ≤ (b : ℝ) / (D16 : ℝ)
  · exact h1 z lgsR hyp hlgs hpLo hpHi ha hle
  · have hbR : (b' : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    exact h2 z lgsR hyp hlgs hpLo hpHi ((div_le_div_of_nonneg_right hbR hD16.le).trans (by linarith)) hc

theorem w12L2DW5Bin_global {s cap : Nat} {pTotLoQ24 pTotHiQ24 lo hi : Int} {z : Nat → ℝ} {lgsR : ℝ}
    (hs97 : 97 ≤ s) (hs160 : s ≤ 160)
    (hyp : W6BlockHyp s 96 (s - 96) false 0 none 25 z)
    (hlgs : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ))
    (hpLo : (pTotLoQ24 : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 s, z j)
    (hpHi : ∑ j ∈ Finset.Ico 0 s, z j ≤ (pTotHiQ24 : ℝ) / (D24 : ℝ))
    (hlo : lo ≤ prefLo16Of lnGbHiLit180 lnGbLoLit180 s pTotLoQ24 (s - 96))
    (hhi : q24ToQ16Ceil (((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) + ceilDiv (((s - 96 : Nat) : Int) * pTotHiQ24) (s : Int)) ≤ hi)
    (hbin : W12L2DW5BinValid s pTotLoQ24 pTotHiQ24 cap lo hi) :
    ∃ caps : DW5Caps, DW5LogBoundsCap s 18 z lgsR caps ∧
      w6EnumCyFn s caps.toFn + 7 * w6EnumCyFn s (caps.div 1000000).toFn ≤ cap := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  have hD24 : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
  set m := s - 96
  have hyp8 := W8Dm2HkzHyp.ofL2 hs97 hs160 hyp hpLo hpHi
  have hPmLo : (lo : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 m, z j :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hlo) hD16.le).trans (prefLo16Of_le hyp8 (by omega))
  have hPmHi : ∑ j ∈ Finset.Ico 0 m, z j ≤ (hi : ℝ) / (D16 : ℝ) := by
    have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hsp := sum_ico_split z 0 m s (Nat.zero_le _) (by omega)
    set sq : Int := ((gsIterUQ24 s 96 25).getD m 0 : Int)
    have hu := hyp8.hsplit_U
    have hcast : ((s - m : Nat) : ℝ) = (s : ℝ) - (m : ℝ) := by
      have : (s - m : Nat) + m = s := by omega
      have : ((s - m : Nat) : ℝ) + (m : ℝ) = (s : ℝ) := by exact_mod_cast this
      linarith
    have h1 : (s : ℝ) * (∑ j ∈ Finset.Ico 0 m, z j) ≤
        (m : ℝ) * ((pTotHiQ24 : ℝ) / (D24 : ℝ)) + (s : ℝ) * ((sq : ℝ) / (D24 : ℝ)) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      push_cast at hu; rw [mul_div_assoc, hcast] at hu; nlinarith [hsp, hpHi]
    have hdiv := div_le_div_of_nonneg_right h1 hspos.le
    rw [mul_div_cancel_left₀ _ hspos.ne'] at hdiv
    have h3 : ((m : ℝ) * ((pTotHiQ24 : ℝ) / (D24 : ℝ)) + (s : ℝ) * ((sq : ℝ) / (D24 : ℝ))) / (s : ℝ) =
        (((m : Int) * pTotHiQ24 : Int) : ℝ) / ((s : Int) : ℝ) / (D24 : ℝ) + (sq : ℝ) / (D24 : ℝ) := by
      push_cast; field_simp [hspos.ne', hD24.ne']
    have hceil := div_le_div_of_nonneg_right (real_le_ceilDiv (a := (m : Int) * pTotHiQ24) (b := (s : Int)) (by omega)) hD24.le
    have h5 : (sq : ℝ) / (D24 : ℝ) + (ceilDiv ((m : Int) * pTotHiQ24) (s : Int) : ℝ) / (D24 : ℝ) ≤
        (q24ToQ16Ceil (sq + ceilDiv ((m : Int) * pTotHiQ24) (s : Int)) : ℝ) / (D16 : ℝ) := by
      have hq := le_q24ToQ16Ceil (sq + ceilDiv ((m : Int) * pTotHiQ24) (s : Int))
      push_cast at hq; rw [add_div] at hq; exact hq
    have h6 : (q24ToQ16Ceil (sq + ceilDiv ((m : Int) * pTotHiQ24) (s : Int)) : ℝ) / (D16 : ℝ) ≤ (hi : ℝ) / (D16 : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hhi) hD16.le
    linarith
  exact hbin z lgsR hyp hlgs hpLo hpHi hPmLo hPmHi

/-! ## Section 3: `TopInner` (`126 ≤ s ≤ 133`) Lift to `W6_TOP_INNER_BOUND_Q24` -/

theorem log_bound_of_w12_topInner_bin {s : Nat} (hs160 : s ≤ 160)
    {lo hi : Int} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp s 96 (s - 96) 25 z)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ))
    (hlo : lo ≤ prefLo16Of lnGbHiLit180 lnGbLoLit180 s 0 (s - 96))
    (hhi : q24ToQ16Ceil (((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) + ceilDiv (((s - 96 : Nat) : Int) * 0) (s : Int)) ≤ hi)
    (hbin : W8BinValid lnGbHiLit180 lnGbLoLit180 s (s - 96) 0 1 W6_TOP_INNER_BOUND_Q24
      LN_BDRY34_Q24 LN_LOVASZ_Q24 0 0 ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int)
      ((lnGbHiLit180 s + EPS_TOP_NAT : Nat) : Int) lo hi) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (W6_TOP_INNER_BOUND_Q24 : ℝ) / (D24 : ℝ) := by
  have hyp180 : W8Dm2HkzHyp lnGbHiLit180 lnGbLoLit180 s (s - 96) LN_BDRY34_Q24 LN_LOVASZ_Q24 0 0
      ((gsIterUQ24 s 96 25).getD (s - 96) 0 : Int) z := {
    hm_ge := hyp.hm_bounds.1
    hm_lt := hyp.hm_bounds.2
    hprefix := fun r hr1 hrs => by
      have h := hyp.hprefix r hr1 hrs
      have h1 : lnGbHiLit180 r = lnGbCENat160 r := by rw [lnGbHiLit180_eq_all r, lnGbCENat180_eq_160 (by omega)]
      have h2 : lnGbLoLit180 s = lnGbCENat160Lo s := lnGbCENat180Lo_eq_160 hs160
      rwa [h1, h2]
    hsplit_U := hyp.hsplit_U
    hlov_lo := hyp.hlovasz_lo
    hlov_hi := hyp.hlovasz_hi
    hce_lo := fun i hi k hk1 hk2 => by
      have h := hyp.hce_lo i hi k hk1 hk2
      have hms := hyp.hm_bounds.2
      have h1 : lnGbHiLit180 k = lnGbCENat160 k := by rw [lnGbHiLit180_eq_all k, lnGbCENat180_eq_160 (by omega)]
      rwa [h1]
    hce_hi := fun i hi1 hi2 k hk1 hk2 => by
      have h := hyp.hce_hi i hi1 hi2 k hk1 hk2
      have h1 : lnGbHiLit180 k = lnGbCENat160 k := by rw [lnGbHiLit180_eq_all k, lnGbCENat180_eq_160 (by omega)]
      rwa [h1]
    hbdry := hyp.hbdry34
    htot_lo := by rw [hyp.htop_sum]; simp
    htot_hi := by rw [hyp.htop_sum]; simp
  }
  have hlgs' : lgsR ≤ (((lnGbHiLit180 s + EPS_TOP_NAT : Nat) : Int) : ℝ) / (D24 : ℝ) := by
    rw [lnGbHiLit180_eq_all s, lnGbCENat180_eq_160 hs160]; simpa using hlgsHi
  obtain ⟨c, hc, _, hle⟩ := w8BinValid_global hyp.hm_bounds.1 hyp.hm_bounds.2 hyp180 hlgs' hlo hhi hbin
  have hico : Finset.Ico 0 s = Finset.range s := by ext x; simp [Finset.mem_range]
  rw [hico] at hle
  exact ⟨c, hc, hle⟩

/-! ## Section 4: `gsIterUQ24_W12` (`O(T * s)` Pure-`Nat` BKZ Tour Recurrence with `EPS_TOP_W12_EXIT`) -/

def gsTourFastAuxW12 (s b_prev : Nat) : Nat → Nat → Nat → List Nat → List Nat → List Nat
  | 0, _, _, _, acc => (0 :: acc).reverse
  | rem + 1, i, prev, tail, acc =>
    let L := fastMin b_prev (s - i)
    let sTail := match Nat.blt (i + b_prev) s with | true => tail.headD 0 | false => 0
    let val : Nat := ((L - 1) * prev + sTail + L - 1) / L + lnGbHiLit180 L + EPS_TOP_W12_EXIT
    let tail' := match Nat.blt (i + b_prev) s with | true => tail.drop 1 | false => tail
    gsTourFastAuxW12 s b_prev rem (i + 1) val tail' (val :: acc)

def gsIterUQ24AuxW12 (s b_prev : Nat) : Nat → List Nat → List Nat
  | 0, S => S
  | t + 1, S => gsIterUQ24AuxW12 s b_prev t (gsTourFastAuxW12 s b_prev (s - 1) 0 0 (S.drop b_prev) [0])

def gsIterUQ24_W12 (s b_prev T_inner : Nat) : List Nat :=
  gsIterUQ24AuxW12 s b_prev T_inner (gsInitList180 s)

private theorem gsTourFastAuxW12_length (s b_prev : Nat) :
    ∀ rem i prev tail acc, (gsTourFastAuxW12 s b_prev rem i prev tail acc).length = rem + acc.length + 1
  | 0, _, _, _, acc => by simp [gsTourFastAuxW12]
  | r + 1, i, prev, tail, acc => by
    unfold gsTourFastAuxW12; dsimp only
    rw [gsTourFastAuxW12_length s b_prev r]; simp; omega

theorem gsIterUQ24_W12_length {s b_prev T : Nat} (hs : 2 ≤ s) :
    (gsIterUQ24_W12 s b_prev T).length = s + 1 := by
  unfold gsIterUQ24_W12
  have haux : ∀ (t : Nat) (S : List Nat), S.length = s + 1 → (gsIterUQ24AuxW12 s b_prev t S).length = s + 1 := by
    intro t
    induction t with
    | zero => intro S hS; rw [gsIterUQ24AuxW12.eq_1]; exact hS
    | succ t' ih =>
      intro S _; rw [gsIterUQ24AuxW12.eq_2]; apply ih
      rw [gsTourFastAuxW12_length]; simp; omega
  exact haux T (gsInitList180 s) (by simp [gsInitList180])

private theorem gsTourFastAuxW12_spec (s b_prev : Nat) :
    ∀ (rem i prev : Nat) (tail acc : List Nat),
      i + rem + 1 = s →
      acc.length = i + 1 →
      acc.headD 0 = prev →
      let out := gsTourFastAuxW12 s b_prev rem i prev tail acc
      out.length = s + 1 ∧
      out.getD s 0 = 0 ∧
      (∀ r ≤ i, out.getD r 0 = acc.reverse.getD r 0) ∧
      (∀ k < rem,
        let j := i + k
        let L := min b_prev (s - j)
        let sTail := if j + b_prev < s then tail.getD k 0 else 0
        out.getD (j + 1) 0 = ((L - 1) * out.getD j 0 + sTail + L - 1) / L + lnGbCENat180 L + EPS_TOP_W12_EXIT)
  | 0, i, prev, tail, acc, hsum, hlen, _ => by
    unfold gsTourFastAuxW12; dsimp only
    have hi_eq : i + 1 = s := by omega
    have hrev_len : acc.reverse.length = s := by simp [hlen, hi_eq]
    refine ⟨by simp [hlen, hi_eq], ?_, ?_, fun k hk => by omega⟩
    · simp only [List.reverse_cons, List.getD, List.getElem?_append_right (by rw [hrev_len])]; simp [hrev_len]
    · intro r hr; simp only [List.reverse_cons, List.getD]; rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
  | r + 1, i, prev, tail, acc, hsum, hlen, hhead => by
    unfold gsTourFastAuxW12; dsimp only
    let L0 := fastMin b_prev (s - i)
    let sTail0 := match Nat.blt (i + b_prev) s with | true => tail.headD 0 | false => 0
    let val0 := ((L0 - 1) * prev + sTail0 + L0 - 1) / L0 + lnGbHiLit180 L0 + EPS_TOP_W12_EXIT
    let tail' := match Nat.blt (i + b_prev) s with | true => tail.drop 1 | false => tail
    have hih := gsTourFastAuxW12_spec s b_prev r (i + 1) val0 tail' (val0 :: acc)
      (by omega) (by simp [hlen]) rfl
    obtain ⟨hout_len, hout_s, hout_pre, hout_rec⟩ := hih
    have hacc_rev : (val0 :: acc).reverse = acc.reverse ++ [val0] := by simp
    have hrev_len : acc.reverse.length = i + 1 := by simp [hlen]
    have hprev_eq : acc.reverse.getD i 0 = prev := by
      cases acc with
      | nil => simp at hlen
      | cons hd tl =>
        simp only [List.headD] at hhead; subst hhead
        simp only [List.reverse_cons, List.length_cons] at hlen ⊢
        have htl : tl.reverse.length = i := by simp; omega
        simp only [List.getD, List.getElem?_append_right (by rw [htl])]; simp [htl]
    refine ⟨hout_len, hout_s, ?_, ?_⟩
    · intro idx hidx
      rw [hout_pre idx (by omega), hacc_rev]
      simp only [List.getD]; rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
    · intro k hk
      cases k with
      | zero =>
        simp only [Nat.add_zero]
        have h1 := hout_pre (i + 1) (le_refl _)
        have h2 := hout_pre i (by omega)
        rw [hacc_rev] at h1 h2
        have hget1 : (acc.reverse ++ [val0]).getD (i + 1) 0 = val0 := by
          simp only [List.getD, List.getElem?_append_right (by rw [hrev_len])]; simp [hrev_len]
        have hget2 : (acc.reverse ++ [val0]).getD i 0 = prev := by
          rw [← hprev_eq]; simp only [List.getD]; rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
        rw [h1, hget1, h2, hget2]
        dsimp only [val0, sTail0, L0]
        rw [fastMin_eq, lnGbHiLit180_eq_all]
        by_cases hlt : i + b_prev < s
        · have hb : Nat.blt (i + b_prev) s = true := Nat.ble_eq_true_of_le hlt
          simp only [hb, hlt, ↓reduceIte]
          have hhd : tail.headD 0 = tail.getD 0 0 := by cases tail <;> rfl
          rw [hhd]
        · have hb : Nat.blt (i + b_prev) s = false := by
            cases h : Nat.blt (i + b_prev) s
            · rfl
            · exact absurd (Nat.le_of_ble_eq_true h) hlt
          simp only [hb, hlt, ↓reduceIte]
      | succ k' =>
        have hrec := hout_rec k' (by omega)
        have hidx : i + 1 + k' = i + (k' + 1) := by omega
        rw [hidx] at hrec
        by_cases hlt : i + (k' + 1) + b_prev < s
        · have hlt0 : i + b_prev < s := by omega
          have hb0 : Nat.blt (i + b_prev) s = true := Nat.ble_eq_true_of_le hlt0
          have hdrop : tail'.getD k' 0 = tail.getD (k' + 1) 0 := by
            dsimp only [tail']; simp only [hb0]
            simp only [List.getD, List.getElem?_drop, Nat.add_comm 1 k']
          simp only [hlt, ↓reduceIte, hdrop] at hrec ⊢
          exact hrec
        · simp only [hlt, ↓reduceIte] at hrec ⊢
          exact hrec

private theorem gsTourFastW12_mono {k n β : Nat} (hk : 2 ≤ k) (hkn : k ≤ n) (hβ2 : 2 ≤ β) (hβ180 : β ≤ 180)
    {Sk Sn : List Nat} (hSk_len : Sk.length = k + 1) (hSn_len : Sn.length = n + 1)
    (hle : ∀ r ≤ k, Sk.getD r 0 ≤ Sn.getD r 0) :
    let Tk := gsTourFastAuxW12 k β (k - 1) 0 0 (Sk.drop β) [0]
    let Tn := gsTourFastAuxW12 n β (n - 1) 0 0 (Sn.drop β) [0]
    Tk.length = k + 1 ∧ Tn.length = n + 1 ∧ ∀ r ≤ k, Tk.getD r 0 ≤ Tn.getD r 0 := by
  have hsk := gsTourFastAuxW12_spec k β (k - 1) 0 0 (Sk.drop β) [0] (by omega) rfl rfl
  have hsn := gsTourFastAuxW12_spec n β (n - 1) 0 0 (Sn.drop β) [0] (by omega) rfl rfl
  obtain ⟨hlk, hsk_end, hsk_0, hsk_rec⟩ := hsk
  obtain ⟨hln, hsn_end, hsn_0, hsn_rec⟩ := hsn
  set Tk := gsTourFastAuxW12 k β (k - 1) 0 0 (Sk.drop β) [0]
  set Tn := gsTourFastAuxW12 n β (n - 1) 0 0 (Sn.drop β) [0]
  refine ⟨hlk, hln, ?_⟩
  intro r hr
  induction r with
  | zero => rw [hsk_0 0 (le_refl 0), hsn_0 0 (le_refl 0)]
  | succ i ih =>
    by_cases hik : i + 1 = k
    · subst hik; rw [hsk_end]; exact Nat.zero_le _
    · have hi_lt : i < k - 1 := by omega
      have htk := hsk_rec i hi_lt
      have htn := hsn_rec i (by omega)
      simp only [Nat.zero_add] at htk htn
      rw [htk, htn]
      set Lk := min β (k - i)
      set Ln := min β (n - i)
      have hLk2 : 2 ≤ Lk := by dsimp only [Lk]; omega
      have hLkLn : Lk ≤ Ln := by dsimp only [Lk, Ln]; omega
      have hLn180 : Ln ≤ 180 := by dsimp only [Ln]; omega
      have hce : lnGbCENat180 Lk ≤ lnGbCENat180 Ln := lnGbCENat180_mono hLk2 hLkLn hLn180
      have hprev : Tk.getD i 0 ≤ Tn.getD i 0 := ih (by omega)
      have hdiv : ((Lk - 1) * Tk.getD i 0 + (if i + β < k then (Sk.drop β).getD i 0 else 0) + Lk - 1) / Lk ≤
                  ((Ln - 1) * Tn.getD i 0 + (if i + β < n then (Sn.drop β).getD i 0 else 0) + Ln - 1) / Ln := by
        by_cases hlt_k : i + β < k
        · have hlt_n : i + β < n := by omega
          have hLeq : Lk = Ln := by dsimp only [Lk, Ln]; omega
          rw [hLeq]
          simp only [hlt_k, hlt_n, ↓reduceIte]
          have htail : (Sk.drop β).getD i 0 ≤ (Sn.drop β).getD i 0 := by
            have h1 : (Sk.drop β).getD i 0 = Sk.getD (β + i) 0 := by simp [List.getD, List.getElem?_drop]
            have h2 : (Sn.drop β).getD i 0 = Sn.getD (β + i) 0 := by simp [List.getD, List.getElem?_drop]
            rw [h1, h2]; exact hle (β + i) (by omega)
          exact Nat.div_le_div_right (by have := Nat.mul_le_mul_left (Ln - 1) hprev; omega)
        · simp only [hlt_k, ↓reduceIte, Nat.add_zero]
          have h1 : ((Lk - 1) * Tk.getD i 0 + Lk - 1) / Lk ≤ ((Ln - 1) * Tn.getD i 0 + Ln - 1) / Ln := by
            have hLk_pos : 0 < Lk := by omega
            have hLn_pos : 0 < Ln := by omega
            set A := Tk.getD i 0
            set B := Tn.getD i 0
            set q := ((Lk - 1) * A + Lk - 1) / Lk
            have hq_le : q * Lk ≤ (Lk - 1) * A + Lk - 1 := by
              rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
            have hqA : q ≤ A := by
              have h1 : 1 ≤ (Lk - 1) * A + Lk := by omega
              have hlt : (Lk - 1) * A + Lk - 1 < (A + 1) * Lk := by zify [h1, hLk_pos]; nlinarith
              have hlt' : (Lk - 1) * A + Lk - 1 < Lk * (A + 1) := by rw [Nat.mul_comm Lk (A + 1)]; exact hlt
              have : q < A + 1 := Nat.div_lt_of_lt_mul hlt'
              omega
            have hstep : q * Ln ≤ (Ln - 1) * B + Ln - 1 := by
              have hsplit : q * Ln = q * (Ln - Lk) + q * Lk := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hLkLn]
              have hm1 : q * (Ln - Lk) ≤ A * (Ln - Lk) := Nat.mul_le_mul_right _ hqA
              have hm2 : A * (Ln - Lk) + (Lk - 1) * A = (Ln - 1) * A := by
                zify [hLkLn, hLk_pos, hLn_pos]; ring
              have hm3 : (Ln - 1) * A ≤ (Ln - 1) * B := Nat.mul_le_mul_left _ hprev
              omega
            exact (Nat.le_div_iff_mul_le hLn_pos).mpr hstep
          have h2 : ((Ln - 1) * Tn.getD i 0 + Ln - 1) / Ln ≤
              ((Ln - 1) * Tn.getD i 0 + (if i + β < n then (Sn.drop β).getD i 0 else 0) + Ln - 1) / Ln :=
            Nat.div_le_div_right (by omega)
          exact le_trans h1 h2
      omega

private theorem gsInitListW12_mono (c : Nat) {k n : Nat} (hkn : k ≤ n) :
    let initK : List Nat := (List.range (k + 1)).map fun r => (r * (k - r) * c + 1) / 2
    let initN : List Nat := (List.range (n + 1)).map fun r => (r * (n - r) * c + 1) / 2
    ∀ r ≤ k, initK.getD r 0 ≤ initN.getD r 0 := by
  intro initK initN r hr
  have hk_get : initK.getD r 0 = (r * (k - r) * c + 1) / 2 := by
    dsimp only [initK]; rw [List.getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl
  have hn_get : initN.getD r 0 = (r * (n - r) * c + 1) / 2 := by
    dsimp only [initN]; rw [List.getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl
  rw [hk_get, hn_get]
  exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right c (Nat.mul_le_mul_left r (by omega))) 1)

theorem gsIterUQ24_W12_mono_k {k n β T : Nat} (hk : 2 ≤ k) (hkn : k ≤ n) (hβ2 : 2 ≤ β) (hβ180 : β ≤ 180) :
    ∀ r ≤ k, (gsIterUQ24_W12 k β T).getD r 0 ≤ (gsIterUQ24_W12 n β T).getD r 0 := by
  unfold gsIterUQ24_W12
  have haux : ∀ (t : Nat) (Sk Sn : List Nat),
      Sk.length = k + 1 → Sn.length = n + 1 → (∀ r ≤ k, Sk.getD r 0 ≤ Sn.getD r 0) →
      ∀ r ≤ k, (gsIterUQ24AuxW12 k β t Sk).getD r 0 ≤ (gsIterUQ24AuxW12 n β t Sn).getD r 0 := by
    intro t
    induction t with
    | zero => intro Sk Sn _ _ h r hr; exact h r hr
    | succ t' ih =>
      intro Sk Sn hlk hln hle r hr
      obtain ⟨hlk', hln', hle'⟩ := gsTourFastW12_mono hk hkn hβ2 hβ180 hlk hln hle
      exact ih _ _ hlk' hln' hle' r hr
  exact haux T (gsInitList180 k) (gsInitList180 n) (by simp [gsInitList180])
    (by simp [gsInitList180]) (gsInitListW12_mono LN_LLL_NAT hkn)

theorem gsTourFastW12_sound {s b_prev : Nat} (hs : 2 ≤ s) (hb2 : 2 ≤ b_prev)
    {S : List Nat} (hS_len : S.length = s + 1)
    {g g' : Nat → ℝ}
    (hg_le : ∀ r ≤ s, g r ≤ (S.getD r 0 : ℝ) / (D24 : ℝ))
    (hg'_0 : g' 0 = 0) (hg'_s : g' s = 0)
    (hstep : ∀ i < s - 1,
      let L := min b_prev (s - i)
      g' (i + 1) ≤ ((L - 1 : Nat) : ℝ) / (L : ℝ) * g' i + (1 : ℝ) / (L : ℝ) * g (i + L) +
        ((lnGbCENat180 L + EPS_TOP_W12_EXIT : Nat) : ℝ) / (D24 : ℝ))
    (hgs : g s = 0) :
    ∀ r ≤ s, g' r ≤ ((gsTourFastAuxW12 s b_prev (s - 1) 0 0 (S.drop b_prev) [0]).getD r 0 : ℝ) / (D24 : ℝ) := by
  have hspec := gsTourFastAuxW12_spec s b_prev (s - 1) 0 0 (S.drop b_prev) [0] (by omega) rfl rfl
  obtain ⟨_, hout_s, hout_0, hout_rec⟩ := hspec
  set out := gsTourFastAuxW12 s b_prev (s - 1) 0 0 (S.drop b_prev) [0]
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  intro r hr
  induction r with
  | zero => rw [hg'_0, hout_0 0 (le_refl 0)]; simp
  | succ i ih =>
    by_cases his : i + 1 = s
    · subst his; rw [hg'_s, hout_s]; simp
    · have hi_lt : i < s - 1 := by omega
      have hrec := hout_rec i hi_lt
      simp only [Nat.zero_add] at hrec
      have hst := hstep i hi_lt
      set L := min b_prev (s - i)
      have hL_pos : 0 < L := by dsimp only [L]; omega
      have hL_R : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
      have hgi : g' i ≤ (out.getD i 0 : ℝ) / (D24 : ℝ) := ih (by omega)
      have hgtail : g (i + L) ≤ ((if i + b_prev < s then (S.drop b_prev).getD i 0 else 0 : Nat) : ℝ) / (D24 : ℝ) := by
        by_cases hlt : i + b_prev < s
        · simp only [hlt, ↓reduceIte]
          have hLeq : L = b_prev := by dsimp only [L]; omega
          have hget : (S.drop b_prev).getD i 0 = S.getD (i + b_prev) 0 := by
            simp [List.getD, List.getElem?_drop, Nat.add_comm]
          rw [hLeq, hget]; exact hg_le (i + b_prev) (by omega)
        · simp only [hlt, ↓reduceIte, Nat.cast_zero, zero_div]
          have hLeq : i + L = s := by dsimp only [L]; omega
          rw [hLeq, hgs]
      set sTail := if i + b_prev < s then (S.drop b_prev).getD i 0 else 0
      have hceil : (((L - 1 : Nat) : ℝ) * (out.getD i 0 : ℝ) + (sTail : ℝ)) / (L : ℝ) ≤
          ((((L - 1) * out.getD i 0 + sTail + L - 1) / L : Nat) : ℝ) := by
        rw [div_le_iff₀ hL_R]
        have hnat : (L - 1) * out.getD i 0 + sTail ≤ (((L - 1) * out.getD i 0 + sTail + L - 1) / L) * L := by
          have hdm := Nat.div_add_mod ((L - 1) * out.getD i 0 + sTail + L - 1) L
          have hmod := Nat.mod_lt ((L - 1) * out.getD i 0 + sTail + L - 1) hL_pos
          rw [Nat.mul_comm] at hdm; omega
        exact_mod_cast hnat
      have hcomb : ((L - 1 : Nat) : ℝ) / (L : ℝ) * g' i + (1 : ℝ) / (L : ℝ) * g (i + L) ≤
          ((((L - 1) * out.getD i 0 + sTail + L - 1) / L : Nat) : ℝ) / (D24 : ℝ) := by
        have hm1 : ((L - 1 : Nat) : ℝ) / (L : ℝ) * g' i ≤ ((L - 1 : Nat) : ℝ) / (L : ℝ) * ((out.getD i 0 : ℝ) / (D24 : ℝ)) :=
          mul_le_mul_of_nonneg_left hgi (div_nonneg (Nat.cast_nonneg _) hL_R.le)
        have hm2 : (1 : ℝ) / (L : ℝ) * g (i + L) ≤ (1 : ℝ) / (L : ℝ) * ((sTail : ℝ) / (D24 : ℝ)) :=
          mul_le_mul_of_nonneg_left hgtail (div_nonneg zero_le_one hL_R.le)
        have hrew : ((L - 1 : Nat) : ℝ) / (L : ℝ) * ((out.getD i 0 : ℝ) / (D24 : ℝ)) +
            (1 : ℝ) / (L : ℝ) * ((sTail : ℝ) / (D24 : ℝ)) =
            ((((L - 1 : Nat) : ℝ) * (out.getD i 0 : ℝ) + (sTail : ℝ)) / (L : ℝ)) / (D24 : ℝ) := by ring
        have hdiv := div_le_div_of_nonneg_right hceil hd_pos.le
        linarith
      dsimp only at hst
      rw [hrec]; push_cast at hst ⊢
      rw [add_div] at hst
      rw [add_div, add_div]
      linarith

#print axioms log_bound_of_w8_top34_180_bin_j
#print axioms w12_top_dw5_of_5
#print axioms l2_sum_z_le_max
#print axioms log_bound_of_w12_l2_bin_j
#print axioms w12_l2_dw5_of_5
#print axioms log_bound_of_w12_topInner_bin
#print axioms gsIterUQ24_W12_mono_k
#print axioms gsTourFastW12_sound

end HermiteSVP.W12.Helpers
