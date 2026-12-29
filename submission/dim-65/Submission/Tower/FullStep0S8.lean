import Submission.Tower.FullStep0SRTight
import Submission.Tower.FullStep0Raw
import Submission.Tower.FullStep0Handoff
import Submission.Step0.S8Svp28
import Submission.Step0.Step0DBKZMath

/-!
# Tight Step 0 `S8` Cycle, Constant & Core-10 `fpRTop` Bounds (`FullStep0S8`)

Pure certified helper module for `FullStep0S8Top.lean` and `FullStep0Bridge.lean`:
1. Cycle constants (`CY_U16_PRIM`, `CY_U16_DUAL`, `CY_UVEC16`, `CY_S8_28`) and upper bounds.
2. Exact `Real.log` / `Real.sqrt` bounds for `LOG_H16_UB`, `LOG_H28_UB`, `blich(10..16)`, `exp(u16/SCALE)`.
3. `step0_sameRowBlock_of_sameRowLat_fix`, `step0_gsSq_ge_of_siegel_block`, `step0_fpD_tight_err`.
4. Exact `hRtop_le` bounds for `aBound16_136` (`q ≤ 16`) and `aBound28_136` (`17 ≤ q ≤ 28`, primal & dual).
5. `step0_halfDev_rev_lll_mono` & `step0_halfDev_lll_mono` (0.99-LLL preserves endpoint `halfDev`).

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
-- Section 1: Cycle Constants & Bounds
-- =====================================================================

def CY_U16_PRIM  : Nat := 36 * 10 ^ 15
def CY_U16_DUAL  : Nat := 36 * 10 ^ 15
def CY_SWEEP_P16 : Nat := 4 * 10 ^ 19
def CY_SWEEP_D16 : Nat := 3 * 10 ^ 19
def CY_UVEC16    : Nat := 2 * 10 ^ 20
def CY_S8_28     : Nat := 104 * 10 ^ 21

theorem step0_srRng_cyc_le_1e18 {d : Nat} (hd : d ≤ 65) :
    d * SR_RNG_ROW_CYC + 50 ≤ 10 ^ 18 := by
  unfold SR_RNG_ROW_CYC
  have h1 : d * 550000000 ≤ 65 * 550000000 := Nat.mul_le_mul_right _ hd
  exact (Nat.add_le_add_right h1 50).trans (by decide)

theorem step0_cyEuclidPrimal_le {k q : Nat} (hk : k ≤ 65) (hq : q ≤ 28) :
    cyEuclidPrimal k q 22 + 50 ≤ 6 * 10 ^ 15 := by
  unfold cyEuclidPrimal cyEuclidPrimalStep
  have h1 : cyRowAddMul k ≤ 10 ^ 12 := by
    unfold cyRowAddMul; have := Nat.mul_le_mul_right 256 hk; omega
  have h2 : cyRowSwap k ≤ 10 ^ 12 := by
    unfold cyRowSwap; have := Nat.mul_le_mul_right 256 hk; omega
  have h3 : cyRowNeg k ≤ 10 ^ 12 := by
    unfold cyRowNeg; have := Nat.mul_le_mul_right 256 hk; omega
  have hmax : max (cyRowAddMul k) (cyRowSwap k) ≤ 10 ^ 12 := max_le h1 h2
  have hst : 36 + max (cyRowAddMul k) (cyRowSwap k) ≤ 2 * 10 ^ 12 := by omega
  have hmul : (4 * 22 + 5) * (36 + max (cyRowAddMul k) (cyRowSwap k)) ≤ 93 * (2 * 10 ^ 12) :=
    Nat.mul_le_mul_left _ hst
  have hqmul : q * (10 + (4 * 22 + 5) * (36 + max (cyRowAddMul k) (cyRowSwap k))) ≤
      28 * (10 + 93 * (2 * 10 ^ 12)) := Nat.mul_le_mul hq (by omega)
  calc 60 + 7 * q + cyRowNeg k + q * (10 + (4 * 22 + 5) * (36 + max (cyRowAddMul k) (cyRowSwap k))) + 50
      ≤ 60 + 7 * 28 + 10 ^ 12 + 28 * (10 + 93 * (2 * 10 ^ 12)) + 50 := by omega
    _ ≤ 6 * 10 ^ 15 := by decide

theorem step0_cyDualSetup_le {q : Nat} (hq : q ≤ 28) :
    cyDualSetup q ≤ 10 ^ 15 := by
  unfold cyDualSetup
  have h1 : q * 1610 ≤ 28 * 1610 := Nat.mul_le_mul_right _ hq
  have h2 : q * (265 + q * 1610) ≤ 28 * (265 + 28 * 1610) := Nat.mul_le_mul hq (by omega)
  have h3 : q * (10 + q * (265 + q * 1610)) ≤ 28 * (10 + 28 * (265 + 28 * 1610)) := Nat.mul_le_mul hq (by omega)
  have h4 : q * 956800 ≤ 28 * 956800 := Nat.mul_le_mul_right _ hq
  calc 300 + q * (10 + q * (265 + q * 1610)) + q * 956800
      ≤ 300 + 28 * (10 + 28 * (265 + 28 * 1610)) + 28 * 956800 := by omega
    _ ≤ 10 ^ 15 := by decide

theorem step0_cyEuclidDual_le {k q : Nat} (hk : k ≤ 65) (hq : q ≤ 28) :
    cyEuclidDual k q 7 + 60 ≤ 4 * 10 ^ 15 := by
  unfold cyEuclidDual cyEuclidDualRound cyEuclidDualRedStep
  have h1 : cyRowAddMul k ≤ 10 ^ 12 := by unfold cyRowAddMul; omega
  have h2 : cyRowSwap k ≤ 10 ^ 12 := by unfold cyRowSwap; omega
  have h3 : cyRowNeg k ≤ 10 ^ 12 := by unfold cyRowNeg; omega
  have hq1 : q * (40 + cyRowAddMul k) ≤ 28 * (40 + 10 ^ 12) := Nat.mul_le_mul hq (by omega)
  have hq2 : 12 + 14 * q + q * (40 + cyRowAddMul k) ≤ 12 + 14 * 28 + 28 * (40 + 10 ^ 12) := by omega
  have hq3 : 7 * (12 + 14 * q + q * (40 + cyRowAddMul k)) ≤ 7 * (12 + 14 * 28 + 28 * (40 + 10 ^ 12)) :=
    Nat.mul_le_mul_left _ hq2
  calc 80 + 22 * q + cyRowSwap k + cyRowNeg k + 7 * (12 + 14 * q + q * (40 + cyRowAddMul k)) + 60
      ≤ 80 + 22 * 28 + 10 ^ 12 + 10 ^ 12 + 7 * (12 + 14 * 28 + 28 * (40 + 10 ^ 12)) + 60 := by omega
    _ ≤ 4 * 10 ^ 15 := by decide

theorem step0_cyU16Prim_le {k q : Nat} (hk : k ≤ 65) (hq2 : 2 ≤ q) (hq16 : q ≤ 16) :
    cyEnBlock aBound16_136 q + cyEuclidPrimal k q 22 + 50 ≤ CY_U16_PRIM := by
  have h1 := cyEnBlock_le_16_136_all q hq2 hq16
  have h2 := step0_cyEuclidPrimal_le hk (by omega : q ≤ 28)
  unfold CY_U16_PRIM; omega

theorem step0_cyU16Dual_le {k q : Nat} (hk : k ≤ 65) (hq2 : 2 ≤ q) (hq16 : q ≤ 16) :
    cyDualSetup q + cyEnBlock aBound16_136 q + cyEuclidDual k q 7 + 60 ≤ CY_U16_DUAL := by
  have h1 := step0_cyDualSetup_le (by omega : q ≤ 28)
  have h2 := cyEnBlock_le_16_136_all q hq2 hq16
  have h3 := step0_cyEuclidDual_le hk (by omega : q ≤ 28)
  unfold CY_U16_DUAL; omega

theorem step0_cy28Prim_le {k q : Nat} (hk : k ≤ 65) (hq17 : 17 ≤ q) (hq28 : q ≤ 28) :
    cyEnBlock aBound28_136 q + cyEuclidPrimal k q 22 + 50 ≤ 102006 * 10 ^ 18 := by
  have h1 := cyEnBlock_le_28_136_all q hq17 hq28
  have h2 := step0_cyEuclidPrimal_le hk hq28
  omega

theorem step0_cy28Dual_le {k q : Nat} (hk : k ≤ 65) (hq17 : 17 ≤ q) (hq28 : q ≤ 28) :
    cyDualSetup q + cyEnBlock aBound28_136 q + cyEuclidDual k q 7 + 60 ≤ 102006 * 10 ^ 18 := by
  have h1 := step0_cyDualSetup_le hq28
  have h2 := cyEnBlock_le_28_136_all q hq17 hq28
  have h3 := step0_cyEuclidDual_le hk hq28
  omega

-- =====================================================================
-- Section 2: Certified Hermite & Blichfeldt / `exp(u16)` Bounds
-- =====================================================================

theorem step0_sqrt_1002_1000_le :
    Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ))) ≤ (1001 : ℝ) / 1000 := by
  have h : (1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ)) ≤ ((1001 : ℝ) / 1000) ^ 2 := by norm_num
  calc Real.sqrt _ ≤ Real.sqrt (((1001 : ℝ) / 1000) ^ 2) := Real.sqrt_le_sqrt h
    _ = (1001 : ℝ) / 1000 := Real.sqrt_sq (by norm_num)

theorem step0_log_h16_eff_le :
    Real.log (Real.sqrt ((2 / Real.pi) * (Real.Gamma ((16 : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (16 : ℝ))) *
      Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ)))) ≤ (LOG_H16_UB : ℝ) / (SCALE : ℝ) := by
  have hpos : 0 < Real.sqrt ((2 / Real.pi) * (Real.Gamma ((16 : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (16 : ℝ))) *
      Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ))) :=
    mul_pos (Real.sqrt_pos.mpr (by
      have hg : 0 < Real.Gamma ((16 : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by norm_num)
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity)) (Real.sqrt_pos.mpr (by norm_num))
  have hle : Real.sqrt ((2 / Real.pi) * (Real.Gamma ((16 : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (16 : ℝ))) *
      Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ))) ≤ (177771 : ℝ) / 100000 :=
    (mul_le_mul_of_nonneg_left step0_sqrt_1002_1000_le (Real.sqrt_nonneg _)).trans blichfeldt_16_eff_le
  exact (Real.log_le_log hpos hle).trans log_h16_le

theorem step0_log_h28_eff_le :
    Real.log (Real.sqrt ((448924 : ℝ) / 100000) *
      Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ)))) ≤ (LOG_H28_UB : ℝ) / (SCALE : ℝ) := by
  have hpos : 0 < Real.sqrt ((448924 : ℝ) / 100000) *
      Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ))) :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
  have hle : Real.sqrt ((448924 : ℝ) / 100000) *
      Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ))) ≤ (212091 : ℝ) / 100000 :=
    (mul_le_mul_of_nonneg_left step0_sqrt_1002_1000_le (Real.sqrt_nonneg _)).trans ce28_eff_le
  exact (Real.log_le_log hpos hle).trans log_h28_le

/-- Certified ceiling bounds (in `1/100000` units) for `√blichfeldt(10..16)`. -/
def blich10To16List : List Nat :=
  [154055, 158273, 162359, 166325, 170179, 173933, 177593]

/-- Certified ceiling bounds (in `1/100000` units) for `exp(uvec16LogBound_136 m / SCALE)` (`m = 17..28`). -/
def expU16List_136 : List Nat :=
  [184722, 191946, 199457, 207271, 215409, 223896, 232762, 242040, 251767, 261985, 272741, 284085]

def hmCeil100k (m : Nat) : Nat :=
  if m ≤ 16 then ((blich10To16List[m - 10]?).getD 177593) * 1001 / 1000 + 1
  else (expU16List_136[m - 17]?).getD 284085

theorem blich_10_16_sqrt_le {m : Nat} (h1 : 10 ≤ m) (h2 : m ≤ 16) :
    Real.sqrt ((2 / Real.pi) * (Real.Gamma ((m : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (m : ℝ))) ≤
      (((blich10To16List[m - 10]?).getD 177593 : Nat) : ℝ) / 100000 := by
  have hchk : ∀ n ∈ [10, 11, 12, 13, 14, 15, 16],
      blichfeldtCheck n ((blich10To16List[n - 10]?).getD 177593) 100000 = true := by
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hm_mem : m ∈ [10, 11, 12, 13, 14, 15, 16] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hb := blichfeldt_bound_of_check (by omega) (by decide) (hchk m hm_mem)
  calc Real.sqrt _ ≤ Real.sqrt (((((blich10To16List[m - 10]?).getD 177593 : Nat) : ℝ) / 100000) ^ 2) :=
        Real.sqrt_le_sqrt hb
    _ = _ := Real.sqrt_sq (by positivity)

private theorem exp_u_half_le {u c : Nat} (hu : (u : ℚ) / (2 * SCALE : ℚ) ≤ 1)
    (hchk : (expUpperQ ((u : ℚ) / (2 * SCALE : ℚ)) 10) ^ 2 ≤ (c : ℚ) / 100000) :
    Real.exp ((u : ℝ) / (SCALE : ℝ)) ≤ (c : ℝ) / 100000 := by
  have hhalf := exp_le_expUpperQ (x := (u : ℚ) / (2 * SCALE : ℚ)) (by positivity) hu (n := 10) (by decide)
  have heq : (u : ℝ) / (SCALE : ℝ) = 2 * (((u : ℚ) / (2 * SCALE : ℚ) : ℚ) : ℝ) := by
    push_cast; ring
  rw [heq, show (2 : ℝ) * (((u : ℚ) / (2 * SCALE : ℚ) : ℚ) : ℝ) =
      ((2 : Nat) : ℝ) * (((u : ℚ) / (2 * SCALE : ℚ) : ℚ) : ℝ) by norm_num, Real.exp_nat_mul]
  calc (Real.exp (((u : ℚ) / (2 * SCALE : ℚ) : ℚ) : ℝ)) ^ 2
      ≤ (expUpperQ ((u : ℚ) / (2 * SCALE : ℚ)) 10 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hhalf 2
    _ = (((expUpperQ ((u : ℚ) / (2 * SCALE : ℚ)) 10) ^ 2 : ℚ) : ℝ) := by push_cast; rfl
    _ ≤ (c : ℝ) / 100000 := by
        rw [show (c : ℝ) / 100000 = (((c : ℚ) / 100000 : ℚ) : ℝ) by push_cast; rfl]
        exact Rat.cast_le.mpr hchk

theorem exp_u16_136_le {m : Nat} (h1 : 17 ≤ m) (h2 : m ≤ 28) :
    Real.exp ((uvec16LogBound_136 m : ℝ) / (SCALE : ℝ)) ≤
      (((expU16List_136[m - 17]?).getD 284085 : Nat) : ℝ) / 100000 := by
  have hcases : m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨
                m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27 ∨ m = 28 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact exp_u_half_le (by norm_num [uvec16LogBound_136, uvec16LogTable_136, SCALE])
      (by norm_num [expUpperQ, expLowerQ, Nat.factorial, uvec16LogBound_136, uvec16LogTable_136, expU16List_136, SCALE])

-- =====================================================================
-- Section 3: `SameRowBlock` & `fpRTop` Bounds
-- =====================================================================

theorem step0_sameRowBlock_of_sameRowLat_bounds {k a q : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hlat : FPBridge.SameRowLat B1 B2)
    (hfixL : ∀ i : Fin k, i.val < a → B2 i = B1 i)
    (hfixR : ∀ i : Fin k, a + q ≤ i.val → B2 i = B1 i)
    (hspan : ∀ i : Fin k, a ≤ i.val → i.val < a + q →
      ∃ c : Fin k → Int, (∀ j : Fin k, a + q ≤ j.val → c j = 0) ∧
        ∀ r : Fin k, B2 i r = ∑ j : Fin k, c j * B1 j r) :
    SameRowBlock a q B1 B2 :=
  ⟨hlat, hfixL, hfixR, hspan⟩

/-- Exact tight error on `D (a + r) / 2^384` from `FPCholeskyInvTight` with `G_hi ≤ 2^50`:
`|D (a + r) / 2^384 - gsSqQ B (a + r)| ≤ (1 / 2^200) * gsSqQ B (a + r)`. -/
theorem step0_fpD_err_200 {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ}
    (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 50) :
    ∀ r (hr : r < q),
      |(D (a + r) : ℚ) / (2 : ℚ) ^ 384 - gsSqQ B (a + r) (by omega)| ≤
        ((1 : ℚ) / (2 : ℚ) ^ 200) * gsSqQ B (a + r) (by omega) := fun r hr => by
  have h := hchol.hD_err (a + r) (by omega)
  simp only [gsSqS_zero] at h
  have hgp := (bStar_props B hchol.hdet (a + r) (by omega)).2.1.le
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hgp)
  have hG1 : G (a + r) ≤ (2 : ℚ) ^ 50 := (hchol.hG_le (a + r) (by omega)).trans hG_le
  have h37 : (37 / 10 : ℚ) ^ (a + r) ≤ (2 : ℚ) ^ 130 :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : a + r ≤ 65)).trans
      (by
        have h1 : (37 / 10 : ℚ) ≤ (2 : ℚ) ^ 2 := by norm_num
        exact (pow_le_pow_left₀ (by positivity) h1 65).trans_eq (by rw [← pow_mul]))
  have hnum : G (a + r) * (37 / 10 : ℚ) ^ (a + r) ≤ (2 : ℚ) ^ 180 := by
    calc G (a + r) * (37 / 10 : ℚ) ^ (a + r)
        ≤ (2 : ℚ) ^ 50 * (2 : ℚ) ^ 130 :=
          mul_le_mul hG1 h37 (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 180 := by rw [← pow_add]
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  rw [div_le_div_iff₀ hP_pos (by positivity)]
  calc G (a + r) * (37 / 10 : ℚ) ^ (a + r) * (2 : ℚ) ^ 200
      ≤ (2 : ℚ) ^ 180 * (2 : ℚ) ^ 200 := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = (2 : ℚ) ^ 380 := by rw [← pow_add]
    _ ≤ 1 * (2 : ℚ) ^ 384 := by rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)

/-- Real-valued exact upper bound for `fpRTop 384 D a q / D (a + r)` whenever
`D (a + j) ≤ 2^252 * D a` and `√(gsSq a / gsSq (a + r)) ≤ R_bound`. -/
theorem step0_sqrt_rtop_of_gsSq_ratio {k a q r : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ} {R_bound : ℝ}
    (hq1 : 1 ≤ q) (hq28 : q ≤ 28) (hr : r < q) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 50)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 200)
    (hgs_lb : ∀ j (hj : j < q), (1 : ℚ) / (2 : ℚ) ^ 50 ≤ gsSqQ B (a + j) (by omega))
    (hlow : ∀ j (hj : j < q), (1 : ℚ) ≤ G (a + j) * gsSqQ B (a + j) (by omega))
    (hR_nn : 0 ≤ R_bound)
    (hrat : (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) *
      ((gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ)) ≤ R_bound ^ 2) :
    Real.sqrt (fpRTop 384 D a q / (D (a + r) : ℝ)) ≤ R_bound := by
  have hgs_le302 : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 302 := fun l hl =>
    (hgs_le l hl).trans (pow_le_pow_right₀ (by norm_num) (by decide))
  have hDb := step0_D_bounds_tight haq hk65 hchol hG_le hgs_le302 hlow
  have hDerr := step0_fpD_err_200 haq hk65 hchol hG_le
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hD_le_252 : ∀ j < q, (D (a + j) : ℝ) ≤ (2 : ℝ) ^ 252 * (D a : ℝ) := fun j hj => by
    have h0 : |(D a : ℚ) / (2 : ℚ) ^ 384 - gsSqQ B a (by omega)| ≤ ((1 : ℚ) / (2 : ℚ) ^ 200) * gsSqQ B a (by omega) := by
      simpa only [Nat.add_zero] using hDerr 0 (by omega)
    have hj' := hDerr j hj
    have hgs0 : (0 : ℝ) < (gsSqQ B a (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet a (by omega)).2.1
    have hgsj : (0 : ℝ) < (gsSqQ B (a + j) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + j) (by omega)).2.1
    have hDa_lo : (1 / 2 : ℝ) * (gsSqQ B a (by omega) : ℝ) * (2 : ℝ) ^ 384 ≤ (D a : ℝ) := by
      have h0R : |(D a : ℝ) / (2 : ℝ) ^ 384 - (gsSqQ B a (by omega) : ℝ)| ≤
          (1 / (2 : ℝ) ^ 200) * (gsSqQ B a (by omega) : ℝ) := by
        have := Rat.cast_le (K := ℝ).mpr h0; push_cast at this; exact this
      have h1 := (abs_le.mp h0R).1
      have h2 : (1 : ℝ) / (2 : ℝ) ^ 200 ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 1 ≤ 200))
      rw [← le_div_iff₀ hP_pos]; linarith
    have hDj_hi : (D (a + j) : ℝ) ≤ 2 * (gsSqQ B (a + j) (by omega) : ℝ) * (2 : ℝ) ^ 384 := by
      have hjR : |(D (a + j) : ℝ) / (2 : ℝ) ^ 384 - (gsSqQ B (a + j) (by omega) : ℝ)| ≤
          (1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + j) (by omega) : ℝ) := by
        have := Rat.cast_le (K := ℝ).mpr hj'; push_cast at this; exact this
      have h1 := (abs_le.mp hjR).2
      have h2 : (1 : ℝ) / (2 : ℝ) ^ 200 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      rw [← div_le_iff₀ hP_pos]; linarith
    have hlb : (1 : ℝ) / (2 : ℝ) ^ 50 ≤ (gsSqQ B a (by omega) : ℝ) := by
      have : ((1 : ℚ) / (2 : ℚ) ^ 50 : ℚ) ≤ gsSqQ B a (by omega) := by simpa only [Nat.add_zero] using hgs_lb 0 (by omega)
      have hR := Rat.cast_le (K := ℝ).mpr this; push_cast at hR; exact hR
    have hub : (gsSqQ B (a + j) (by omega) : ℝ) ≤ (2 : ℝ) ^ 200 := by exact_mod_cast hgs_le (a + j) (by omega)
    have h250 : (gsSqQ B (a + j) (by omega) : ℝ) ≤ (2 : ℝ) ^ 250 * (gsSqQ B a (by omega) : ℝ) := by
      have h1 : (2 : ℝ) ^ 200 = (2 : ℝ) ^ 250 * (1 / (2 : ℝ) ^ 50) := by
        rw [show (2 : ℝ) ^ 250 = (2 : ℝ) ^ 200 * (2 : ℝ) ^ 50 by rw [← pow_add]]; field_simp
      calc _ ≤ (2 : ℝ) ^ 200 := hub
        _ = (2 : ℝ) ^ 250 * (1 / (2 : ℝ) ^ 50) := h1
        _ ≤ (2 : ℝ) ^ 250 * (gsSqQ B a (by omega) : ℝ) := mul_le_mul_of_nonneg_left hlb (by positivity)
    have h252 : (2 : ℝ) ^ 252 = 4 * (2 : ℝ) ^ 250 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]
    calc (D (a + j) : ℝ) ≤ 2 * (gsSqQ B (a + j) (by omega) : ℝ) * (2 : ℝ) ^ 384 := hDj_hi
      _ ≤ 2 * ((2 : ℝ) ^ 250 * (gsSqQ B a (by omega) : ℝ)) * (2 : ℝ) ^ 384 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h250 (by norm_num)) hP_pos.le
      _ = (2 : ℝ) ^ 252 * ((1 / 2 : ℝ) * (gsSqQ B a (by omega) : ℝ) * (2 : ℝ) ^ 384) := by rw [h252]; ring
      _ ≤ (2 : ℝ) ^ 252 * (D a : ℝ) := mul_le_mul_of_nonneg_left hDa_lo (by positivity)
  have hDa_pos : (0 : ℝ) < (D a : ℝ) := by
    have := (hDb 0 (by omega)).1; rw [Nat.add_zero] at this; exact_mod_cast this
  have hrem0 : (fpRem0 (D a) : ℝ) ≤ (1001 / 1000 : ℝ) * (D a : ℝ) + 1 := by
    unfold fpRem0
    have h1 : (1001 * D a) / 1000 * 1000 ≤ 1001 * D a := by
      have := Int.ediv_mul_le (1001 * D a) (by decide : (1000 : Int) ≠ 0); omega
    have h1R : (((1001 * D a) / 1000 : Int) : ℝ) * 1000 ≤ 1001 * (D a : ℝ) := by exact_mod_cast h1
    push_cast; linarith
  have hsum : ∑ j ∈ Finset.range q, fpDelta 384 (D (a + j)) ≤
      (28 : ℝ) * ((1 / (2 : ℝ) ^ 132) * (D a : ℝ) + 1) := by
    calc ∑ j ∈ Finset.range q, fpDelta 384 (D (a + j))
        ≤ ∑ _j ∈ Finset.range q, ((1 / (2 : ℝ) ^ 132) * (D a : ℝ) + 1) :=
          Finset.sum_le_sum fun j hj => by
            unfold fpDelta
            have hjq := Finset.mem_range.mp hj
            have h1 : (D (a + j) : ℝ) / (2 : ℝ) ^ 384 ≤ (1 / (2 : ℝ) ^ 132) * (D a : ℝ) := by
              rw [div_le_iff₀ hP_pos]
              have hpow : (2 : ℝ) ^ 384 = (2 : ℝ) ^ 132 * (2 : ℝ) ^ 252 := by rw [← pow_add]
              calc (D (a + j) : ℝ) ≤ (2 : ℝ) ^ 252 * (D a : ℝ) := hD_le_252 j hjq
                _ = (1 / (2 : ℝ) ^ 132) * (D a : ℝ) * (2 : ℝ) ^ 384 := by rw [hpow]; field_simp
            linarith
      _ = (q : ℝ) * ((1 / (2 : ℝ) ^ 132) * (D a : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (28 : ℝ) * ((1 / (2 : ℝ) ^ 132) * (D a : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hq28) (by positivity)
  have hone : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ 300) * (D a : ℝ) := by
    have h0 : (2 : ℝ) ^ 300 ≤ (D a : ℝ) := by
      have h333 : (2 : ℝ) ^ 333 ≤ (D a : ℝ) := by
        have h : (2 : ℝ) ^ 333 ≤ (D (a + 0) : ℝ) := by exact_mod_cast (hDb 0 (by omega)).2.2.1
        simpa only [Nat.add_zero] using h
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 300 ≤ 333)).trans h333
    have hp : (0 : ℝ) < (2 : ℝ) ^ 300 := by positivity
    rw [one_div_mul_eq_div, le_div_iff₀ hp, one_mul]; exact h0
  have htiny : (29 : ℝ) * (1 / (2 : ℝ) ^ 132) ≤ (1 / 1000000 : ℝ) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (29 : ℝ) * 1000000 ≤ (2 : ℝ) ^ 25 := by norm_num
    have h2 : (2 : ℝ) ^ 25 ≤ (2 : ℝ) ^ 132 := pow_le_pow_right₀ (by norm_num) (by decide)
    linarith
  have h132 : (1 / (2 : ℝ) ^ 300 : ℝ) ≤ 1 / (2 : ℝ) ^ 132 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
  have hRtop : fpRTop 384 D a q ≤ (1001001 / 1000000 : ℝ) * (D a : ℝ) := by
    unfold fpRTop fpPadRem
    have h29 := mul_le_mul_of_nonneg_right htiny hDa_pos.le
    linarith [mul_le_mul_of_nonneg_right h132 hDa_pos.le]
  have hD_rat_gs : (D a : ℝ) / (D (a + r) : ℝ) ≤
      (1000001 / 1000000 : ℝ) * ((gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ)) := by
    have h0 : |(D a : ℚ) / (2 : ℚ) ^ 384 - gsSqQ B a (by omega)| ≤ ((1 : ℚ) / (2 : ℚ) ^ 200) * gsSqQ B a (by omega) := by
      simpa only [Nat.add_zero] using hDerr 0 (by omega)
    have hr' := hDerr r hr
    have hgs0 : (0 : ℝ) < (gsSqQ B a (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet a (by omega)).2.1
    have hgsr : (0 : ℝ) < (gsSqQ B (a + r) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + r) (by omega)).2.1
    have hDa_le : (D a : ℝ) ≤ (1 + 1 / (2 : ℝ) ^ 200) * (gsSqQ B a (by omega) : ℝ) * (2 : ℝ) ^ 384 := by
      have h0R : |(D a : ℝ) / (2 : ℝ) ^ 384 - (gsSqQ B a (by omega) : ℝ)| ≤
          (1 / (2 : ℝ) ^ 200) * (gsSqQ B a (by omega) : ℝ) := by
        have := Rat.cast_le (K := ℝ).mpr h0; push_cast at this; exact this
      have := (abs_le.mp h0R).2; rw [← div_le_iff₀ hP_pos]; linarith
    have hDr_ge : (1 - 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + r) (by omega) : ℝ) * (2 : ℝ) ^ 384 ≤ (D (a + r) : ℝ) := by
      have hrR : |(D (a + r) : ℝ) / (2 : ℝ) ^ 384 - (gsSqQ B (a + r) (by omega) : ℝ)| ≤
          (1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + r) (by omega) : ℝ) := by
        have := Rat.cast_le (K := ℝ).mpr hr'; push_cast at this; exact this
      have := (abs_le.mp hrR).1; rw [← le_div_iff₀ hP_pos]; linarith
    have hDr_pos : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast (hDb r hr).1
    have h200 : (10 : ℝ) ^ 7 ≤ (2 : ℝ) ^ 200 :=
      (by norm_num : (10 : ℝ) ^ 7 ≤ (2 : ℝ) ^ 24).trans (pow_le_pow_right₀ (by norm_num) (by decide))
    have hsm : (1 : ℝ) / (2 : ℝ) ^ 200 ≤ 1 / 10 ^ 7 := one_div_le_one_div_of_le (by norm_num) h200
    have hmul_fac : (1 + 1 / (2 : ℝ) ^ 200 : ℝ) ≤ (1000001 / 1000000) * (1 - 1 / (2 : ℝ) ^ 200) := by linarith
    rw [div_le_iff₀ hDr_pos]
    calc (D a : ℝ) ≤ (1 + 1 / (2 : ℝ) ^ 200) * (gsSqQ B a (by omega) : ℝ) * (2 : ℝ) ^ 384 := hDa_le
      _ ≤ (1000001 / 1000000) * (1 - 1 / (2 : ℝ) ^ 200) * (gsSqQ B a (by omega) : ℝ) * (2 : ℝ) ^ 384 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul_fac hgs0.le) hP_pos.le
      _ = (1000001 / 1000000) * ((gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ)) *
          ((1 - 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + r) (by omega) : ℝ) * (2 : ℝ) ^ 384) := by field_simp [hgsr.ne']
      _ ≤ (1000001 / 1000000) * ((gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ)) * (D (a + r) : ℝ) :=
          mul_le_mul_of_nonneg_left hDr_ge (by positivity)
  have hDr_pos : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast (hDb r hr).1
  have hsq : fpRTop 384 D a q / (D (a + r) : ℝ) ≤ R_bound ^ 2 := by
    calc fpRTop 384 D a q / (D (a + r) : ℝ)
        ≤ (1001001 / 1000000 : ℝ) * ((D a : ℝ) / (D (a + r) : ℝ)) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hRtop hDr_pos.le
      _ ≤ (1001001 / 1000000 : ℝ) * ((1000001 / 1000000 : ℝ) * ((gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ))) :=
          mul_le_mul_of_nonneg_left hD_rat_gs (by norm_num)
      _ ≤ R_bound ^ 2 := by linarith
  calc Real.sqrt _ ≤ Real.sqrt (R_bound ^ 2) := Real.sqrt_le_sqrt hsq
    _ = R_bound := Real.sqrt_sq hR_nn

/-- Dual mirror of `step0_sqrt_rtop_of_gsSq_ratio` for `fpDualD 384 q D a`. -/
theorem step0_sqrt_dualRTop_of_gsSq_ratio {k a q r : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ} {R_bound : ℝ}
    (hq2 : 2 ≤ q) (hq28 : q ≤ 28) (hr : r < q) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 50)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 200)
    (hgs_lb : ∀ j (hj : j < q), (1 : ℚ) / (2 : ℚ) ^ 50 ≤ gsSqQ B (a + j) (by omega))
    (hlow : ∀ j (hj : j < q), (1 : ℚ) ≤ G (a + j) * gsSqQ B (a + j) (by omega))
    (hR_nn : 0 ≤ R_bound)
    (hrat : (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) *
      ((gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ)) ≤ R_bound ^ 2) :
    Real.sqrt (fpRTop 384 (fpDualD 384 q D a) 0 q / (fpDualD 384 q D a r : ℝ)) ≤ R_bound := by
  have hgs_le302 : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 302 := fun l hl =>
    (hgs_le l hl).trans (pow_le_pow_right₀ (by norm_num) (by decide))
  have hDb := step0_D_bounds_tight haq hk65 hchol hG_le hgs_le302 hlow
  have hDerr := step0_fpD_err_200 haq hk65 hchol hG_le
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hDD0 : fpDualD 384 q D a 0 = (2 : Int) ^ 384 := by
    unfold fpDualD; rw [Nat.sub_zero, Int.mul_ediv_cancel_left _ (by have := (hDb (q - 1) (by omega)).1; omega)]
  have hD_gs_bds : ∀ j (hj : j < q),
      (1 - 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + j) (by omega) : ℝ) * (2 : ℝ) ^ 384 ≤ (D (a + j) : ℝ) ∧
      (D (a + j) : ℝ) ≤ (1 + 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + j) (by omega) : ℝ) * (2 : ℝ) ^ 384 := fun j hj => by
    have h := hDerr j hj
    have hR : |(D (a + j) : ℝ) / (2 : ℝ) ^ 384 - (gsSqQ B (a + j) (by omega) : ℝ)| ≤
        (1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + j) (by omega) : ℝ) := by
      have := Rat.cast_le (K := ℝ).mpr h; push_cast at this; exact this
    have hab := abs_le.mp hR
    exact ⟨by rw [← le_div_iff₀ hP_pos]; linarith, by rw [← div_le_iff₀ hP_pos]; linarith⟩
  have hDD_bds : ∀ j (hj : j < q),
      (2 : ℝ) ^ 131 ≤ (fpDualD 384 q D a j : ℝ) ∧ (fpDualD 384 q D a j : ℝ) ≤ (2 : ℝ) ^ 252 * (2 : ℝ) ^ 384 := fun j hj => by
    have hD1 := (hDb (q - 1) (by omega)).1
    have hD2 := (hDb (q - 1 - j) (by omega)).1
    have hg1 := hD_gs_bds (q - 1) (by omega)
    have hg2 := hD_gs_bds (q - 1 - j) (by omega)
    have hlb1 : (1 : ℝ) / (2 : ℝ) ^ 50 ≤ (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := by
      have := Rat.cast_le (K := ℝ).mpr (hgs_lb (q - 1) (by omega)); push_cast at this; exact this
    have hub1 : (gsSqQ B (a + (q - 1)) (by omega) : ℝ) ≤ (2 : ℝ) ^ 200 := by exact_mod_cast hgs_le (a + (q - 1)) (by omega)
    have hlb2 : (1 : ℝ) / (2 : ℝ) ^ 50 ≤ (gsSqQ B (a + (q - 1 - j)) (by omega) : ℝ) := by
      have := Rat.cast_le (K := ℝ).mpr (hgs_lb (q - 1 - j) (by omega)); push_cast at this; exact this
    have hub2 : (gsSqQ B (a + (q - 1 - j)) (by omega) : ℝ) ≤ (2 : ℝ) ^ 200 := by exact_mod_cast hgs_le (a + (q - 1 - j)) (by omega)
    have hsm : (1 : ℝ) / (2 : ℝ) ^ 200 ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 1 ≤ 200))
    have hdm := Int.mul_ediv_add_emod (D (a + (q - 1)) * (2 : Int) ^ 384) (D (a + (q - 1 - j)))
    have hml := Int.emod_lt_of_pos (D (a + (q - 1)) * (2 : Int) ^ 384) hD2
    have hmn := Int.emod_nonneg (D (a + (q - 1)) * (2 : Int) ^ 384) hD2.ne'
    have hlo_int : D (a + (q - 1)) * (2 : Int) ^ 384 ≤ (fpDualD 384 q D a j + 1) * D (a + (q - 1 - j)) := by
      unfold fpDualD; nlinarith
    have hhi_int : fpDualD 384 q D a j * D (a + (q - 1 - j)) ≤ D (a + (q - 1)) * (2 : Int) ^ 384 := by
      unfold fpDualD; nlinarith
    have hlo_R : (D (a + (q - 1)) : ℝ) * (2 : ℝ) ^ 384 ≤ ((fpDualD 384 q D a j : ℝ) + 1) * (D (a + (q - 1 - j)) : ℝ) := by exact_mod_cast hlo_int
    have hhi_R : (fpDualD 384 q D a j : ℝ) * (D (a + (q - 1 - j)) : ℝ) ≤ (D (a + (q - 1)) : ℝ) * (2 : ℝ) ^ 384 := by exact_mod_cast hhi_int
    have hD2_pos : (0 : ℝ) < (D (a + (q - 1 - j)) : ℝ) := by exact_mod_cast hD2
    constructor
    · have h1 : (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ 50) * (2 : ℝ) ^ 384 ≤ (D (a + (q - 1)) : ℝ) := by
        have hgs1_nn : (0 : ℝ) ≤ (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + (q - 1)) (by omega)).2.1.le
        calc (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ 50) * (2 : ℝ) ^ 384
            ≤ (1 - 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) * (2 : ℝ) ^ 384 :=
              mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [hsm]) hlb1 (by positivity) (by linarith [hsm])) hP_pos.le
          _ ≤ (D (a + (q - 1)) : ℝ) := hg1.1
      have h2 : (D (a + (q - 1 - j)) : ℝ) ≤ 2 * (2 : ℝ) ^ 200 * (2 : ℝ) ^ 384 := by
        have hgs2_nn : (0 : ℝ) ≤ (gsSqQ B (a + (q - 1 - j)) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + (q - 1 - j)) (by omega)).2.1.le
        calc (D (a + (q - 1 - j)) : ℝ)
            ≤ (1 + 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + (q - 1 - j)) (by omega) : ℝ) * (2 : ℝ) ^ 384 := hg2.2
          _ ≤ 2 * (2 : ℝ) ^ 200 * (2 : ℝ) ^ 384 :=
              mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [hsm]) hub2 hgs2_nn (by norm_num)) hP_pos.le
      have h3 : ((2 : ℝ) ^ 131 + 1) * (2 * (2 : ℝ) ^ 200 * (2 : ℝ) ^ 384) ≤ (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ 50) * (2 : ℝ) ^ 384 * (2 : ℝ) ^ 384 := by
        have h132 : (2 : ℝ) ^ 131 + 1 ≤ (2 : ℝ) ^ 132 := by
          have hp : (1 : ℝ) ≤ (2 : ℝ) ^ 131 := one_le_pow₀ (by norm_num)
          have hs : (2 : ℝ) ^ 132 = 2 * (2 : ℝ) ^ 131 := by rw [pow_succ']
          linarith
        calc ((2 : ℝ) ^ 131 + 1) * (2 * (2 : ℝ) ^ 200 * (2 : ℝ) ^ 384)
            ≤ (2 : ℝ) ^ 132 * (2 * (2 : ℝ) ^ 200 * (2 : ℝ) ^ 384) :=
              mul_le_mul_of_nonneg_right h132 (by positivity)
          _ = (2 : ℝ) ^ 333 * (2 : ℝ) ^ 384 := by
              rw [show (2 : ℝ) ^ 132 * (2 * (2 : ℝ) ^ 200 * (2 : ℝ) ^ 384) = ((2 : ℝ) ^ 132 * (2 : ℝ) ^ 1 * (2 : ℝ) ^ 200) * (2 : ℝ) ^ 384 by ring,
                  ← pow_add, ← pow_add]
          _ = (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ 50) * (2 : ℝ) ^ 384 * (2 : ℝ) ^ 384 := by
              have h51 : (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ 50) = 1 / (2 : ℝ) ^ 51 := by
                rw [one_div_mul_one_div, ← pow_succ']
              rw [h51, one_div_mul_eq_div, div_mul_eq_mul_div, eq_div_iff (by positivity)]
              rw [mul_right_comm, ← pow_add]
      have h4 : ((2 : ℝ) ^ 131 + 1) * (D (a + (q - 1 - j)) : ℝ) ≤ ((fpDualD 384 q D a j : ℝ) + 1) * (D (a + (q - 1 - j)) : ℝ) :=
        calc ((2 : ℝ) ^ 131 + 1) * (D (a + (q - 1 - j)) : ℝ)
            ≤ ((2 : ℝ) ^ 131 + 1) * (2 * (2 : ℝ) ^ 200 * (2 : ℝ) ^ 384) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ 50) * (2 : ℝ) ^ 384 * (2 : ℝ) ^ 384 := h3
          _ ≤ (D (a + (q - 1)) : ℝ) * (2 : ℝ) ^ 384 := mul_le_mul_of_nonneg_right h1 hP_pos.le
          _ ≤ ((fpDualD 384 q D a j : ℝ) + 1) * (D (a + (q - 1 - j)) : ℝ) := hlo_R
      linarith [(mul_le_mul_iff_left₀ hD2_pos).mp h4]
    · have h1 : (D (a + (q - 1)) : ℝ) ≤ 2 * (2 : ℝ) ^ 200 * (2 : ℝ) ^ 384 := by
        have hgs1_nn : (0 : ℝ) ≤ (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + (q - 1)) (by omega)).2.1.le
        calc (D (a + (q - 1)) : ℝ)
            ≤ (1 + 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) * (2 : ℝ) ^ 384 := hg1.2
          _ ≤ 2 * (2 : ℝ) ^ 200 * (2 : ℝ) ^ 384 :=
              mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [hsm]) hub1 hgs1_nn (by norm_num)) hP_pos.le
      have h2 : (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ 50) * (2 : ℝ) ^ 384 ≤ (D (a + (q - 1 - j)) : ℝ) := by
        calc (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ 50) * (2 : ℝ) ^ 384
            ≤ (1 - 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + (q - 1 - j)) (by omega) : ℝ) * (2 : ℝ) ^ 384 :=
              mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [hsm]) hlb2 (by positivity) (by linarith [hsm])) hP_pos.le
          _ ≤ (D (a + (q - 1 - j)) : ℝ) := hg2.1
      have h3 : (fpDualD 384 q D a j : ℝ) * (D (a + (q - 1 - j)) : ℝ) ≤ ((2 : ℝ) ^ 252 * (2 : ℝ) ^ 384) * (D (a + (q - 1 - j)) : ℝ) := by
        calc (fpDualD 384 q D a j : ℝ) * (D (a + (q - 1 - j)) : ℝ)
            ≤ (D (a + (q - 1)) : ℝ) * (2 : ℝ) ^ 384 := hhi_R
          _ ≤ (2 * (2 : ℝ) ^ 200 * (2 : ℝ) ^ 384) * (2 : ℝ) ^ 384 := mul_le_mul_of_nonneg_right h1 hP_pos.le
          _ = ((2 : ℝ) ^ 252 * (2 : ℝ) ^ 384) * ((1 / 2 : ℝ) * (1 / (2 : ℝ) ^ 50) * (2 : ℝ) ^ 384) := by
              have h51 : (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ 50) = 1 / (2 : ℝ) ^ 51 := by
                rw [one_div_mul_one_div, ← pow_succ']
              rw [h51, one_div_mul_eq_div, ← mul_div_assoc, eq_div_iff (by positivity)]
              have h252 : (2 : ℝ) ^ 252 = 2 * (2 : ℝ) ^ 200 * (2 : ℝ) ^ 51 := by
                rw [show (2 : ℝ) * (2 : ℝ) ^ 200 * (2 : ℝ) ^ 51 = (2 : ℝ) ^ 1 * (2 : ℝ) ^ 200 * (2 : ℝ) ^ 51 by ring,
                    ← pow_add, ← pow_add]
              rw [h252]; ring
          _ ≤ ((2 : ℝ) ^ 252 * (2 : ℝ) ^ 384) * (D (a + (q - 1 - j)) : ℝ) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
      exact (mul_le_mul_iff_left₀ hD2_pos).mp h3
  have hDD_rat : ∀ j (hj : j < q),
      (fpDualD 384 q D a 0 : ℝ) / (fpDualD 384 q D a j : ℝ) ≤
        (1000001 / 1000000 : ℝ) * ((gsSqQ B (a + (q - 1 - j)) (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ)) := fun j hj => by
    have hD1 := (hDb (q - 1) (by omega)).1
    have hD2 := (hDb (q - 1 - j) (by omega)).1
    have hDDj_pos : (0 : ℝ) < (fpDualD 384 q D a j : ℝ) := lt_of_lt_of_le (by positivity) (hDD_bds j hj).1
    have hdm := Int.mul_ediv_add_emod (D (a + (q - 1)) * (2 : Int) ^ 384) (D (a + (q - 1 - j)))
    have hml := Int.emod_lt_of_pos (D (a + (q - 1)) * (2 : Int) ^ 384) hD2
    have hlo_int : D (a + (q - 1)) * (2 : Int) ^ 384 ≤ (fpDualD 384 q D a j + 1) * D (a + (q - 1 - j)) := by
      unfold fpDualD; nlinarith
    have hlo_R : (D (a + (q - 1)) : ℝ) * (2 : ℝ) ^ 384 ≤ ((fpDualD 384 q D a j : ℝ) + 1) * (D (a + (q - 1 - j)) : ℝ) := by exact_mod_cast hlo_int
    have h1 := hD_gs_bds (q - 1) (by omega)
    have h2 := hD_gs_bds (q - 1 - j) (by omega)
    have hgs1 : (0 : ℝ) < (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + (q - 1)) (by omega)).2.1
    have hgs2 : (0 : ℝ) < (gsSqQ B (a + (q - 1 - j)) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + (q - 1 - j)) (by omega)).2.1
    have h200 : (10 : ℝ) ^ 7 ≤ (2 : ℝ) ^ 200 :=
      (by norm_num : (10 : ℝ) ^ 7 ≤ (2 : ℝ) ^ 24).trans (pow_le_pow_right₀ (by norm_num) (by decide))
    have hsm : (1 : ℝ) / (2 : ℝ) ^ 200 ≤ 1 / 10 ^ 7 := one_div_le_one_div_of_le (by norm_num) h200
    have hsm132 : (1 : ℝ) / (2 : ℝ) ^ 131 ≤ 1 / 10 ^ 7 :=
      one_div_le_one_div_of_le (by norm_num)
        ((by norm_num : (10 : ℝ) ^ 7 ≤ (2 : ℝ) ^ 24).trans (pow_le_pow_right₀ (by norm_num) (by decide)))
    have hadd1 : (fpDualD 384 q D a j : ℝ) + 1 ≤ (1 + 1 / (2 : ℝ) ^ 131) * (fpDualD 384 q D a j : ℝ) := by
      have : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ 131) * (fpDualD 384 q D a j : ℝ) := by
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact (hDD_bds j hj).1
      linarith
    have hmul_fac : (1 + 1 / (2 : ℝ) ^ 131) * (1 + 1 / (2 : ℝ) ^ 200) ≤ (1000001 / 1000000) * (1 - 1 / (2 : ℝ) ^ 200) := by
      nlinarith [hsm, hsm132]
    rw [hDD0, Int.cast_pow, Int.cast_ofNat, div_le_iff₀ hDDj_pos]
    have hstep1 : (2 : ℝ) ^ 384 * (1 - 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) * (2 : ℝ) ^ 384 ≤
        (1 + 1 / (2 : ℝ) ^ 131) * (fpDualD 384 q D a j : ℝ) * ((1 + 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + (q - 1 - j)) (by omega) : ℝ) * (2 : ℝ) ^ 384) := by
      calc _ = ((1 - 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) * (2 : ℝ) ^ 384) * (2 : ℝ) ^ 384 := by ring
        _ ≤ (D (a + (q - 1)) : ℝ) * (2 : ℝ) ^ 384 := mul_le_mul_of_nonneg_right h1.1 hP_pos.le
        _ ≤ ((fpDualD 384 q D a j : ℝ) + 1) * (D (a + (q - 1 - j)) : ℝ) := hlo_R
        _ ≤ ((1 + 1 / (2 : ℝ) ^ 131) * (fpDualD 384 q D a j : ℝ)) * ((1 + 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + (q - 1 - j)) (by omega) : ℝ) * (2 : ℝ) ^ 384) :=
            mul_le_mul hadd1 h2.2 (by positivity) (by positivity)
    have hstep2 : (1 - 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) * (2 : ℝ) ^ 384 ≤
        (1 + 1 / (2 : ℝ) ^ 131) * (1 + 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + (q - 1 - j)) (by omega) : ℝ) * (fpDualD 384 q D a j : ℝ) := by
      refine (mul_le_mul_iff_left₀ hP_pos).mp ?_
      calc ((1 - 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) * (2 : ℝ) ^ 384) * (2 : ℝ) ^ 384
          = (2 : ℝ) ^ 384 * (1 - 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) * (2 : ℝ) ^ 384 := by ring
        _ ≤ (1 + 1 / (2 : ℝ) ^ 131) * (fpDualD 384 q D a j : ℝ) * ((1 + 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + (q - 1 - j)) (by omega) : ℝ) * (2 : ℝ) ^ 384) := hstep1
        _ = ((1 + 1 / (2 : ℝ) ^ 131) * (1 + 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + (q - 1 - j)) (by omega) : ℝ) * (fpDualD 384 q D a j : ℝ)) * (2 : ℝ) ^ 384 := by ring
    have hpos_m : (0 : ℝ) < 1 - 1 / (2 : ℝ) ^ 200 := by linarith [hsm]
    rw [show (1000001 / 1000000 : ℝ) * ((gsSqQ B (a + (q - 1 - j)) (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ)) * (fpDualD 384 q D a j : ℝ) =
        ((1000001 / 1000000 : ℝ) * (gsSqQ B (a + (q - 1 - j)) (by omega) : ℝ) * (fpDualD 384 q D a j : ℝ)) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ) by ring,
        le_div_iff₀ hgs1]
    have hstep3 : (1 - 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) * (2 : ℝ) ^ 384 ≤
        (1000001 / 1000000) * (1 - 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + (q - 1 - j)) (by omega) : ℝ) * (fpDualD 384 q D a j : ℝ) :=
      hstep2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul_fac hgs2.le) hDDj_pos.le)
    refine (mul_le_mul_iff_right₀ hpos_m).mp ?_
    calc (1 - 1 / (2 : ℝ) ^ 200) * ((2 : ℝ) ^ 384 * (gsSqQ B (a + (q - 1)) (by omega) : ℝ))
        = (1 - 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) * (2 : ℝ) ^ 384 := by ring
      _ ≤ (1000001 / 1000000) * (1 - 1 / (2 : ℝ) ^ 200) * (gsSqQ B (a + (q - 1 - j)) (by omega) : ℝ) * (fpDualD 384 q D a j : ℝ) := hstep3
      _ = (1 - 1 / (2 : ℝ) ^ 200) * (1000001 / 1000000 * (gsSqQ B (a + (q - 1 - j)) (by omega) : ℝ) * (fpDualD 384 q D a j : ℝ)) := by ring
  have hrem0 : (fpRem0 (fpDualD 384 q D a 0) : ℝ) ≤ (1001 / 1000 : ℝ) * (2 : ℝ) ^ 384 + 1 := by
    rw [hDD0]; unfold fpRem0
    have h1 : (1001 * (2 : Int) ^ 384) / 1000 * 1000 ≤ 1001 * (2 : Int) ^ 384 := by
      have := Int.ediv_mul_le (1001 * (2 : Int) ^ 384) (by decide : (1000 : Int) ≠ 0); omega
    have h1R : (((1001 * (2 : Int) ^ 384) / 1000 : Int) : ℝ) * 1000 ≤ 1001 * (2 : ℝ) ^ 384 := by exact_mod_cast h1
    push_cast; linarith
  have hsum : ∑ j ∈ Finset.range q, fpDelta 384 (fpDualD 384 q D a (0 + j)) ≤
      (28 : ℝ) * ((2 : ℝ) ^ 252 + 1) := by
    calc ∑ j ∈ Finset.range q, fpDelta 384 (fpDualD 384 q D a (0 + j))
        ≤ ∑ _j ∈ Finset.range q, ((2 : ℝ) ^ 252 + 1) :=
          Finset.sum_le_sum fun j hj => by
            unfold fpDelta; rw [Nat.zero_add]
            have h := (hDD_bds j (Finset.mem_range.mp hj)).2
            have h1 : (fpDualD 384 q D a j : ℝ) / (2 : ℝ) ^ 384 ≤ (2 : ℝ) ^ 252 := by
              rw [div_le_iff₀ hP_pos]; exact h
            linarith
      _ = (q : ℝ) * ((2 : ℝ) ^ 252 + 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (28 : ℝ) * ((2 : ℝ) ^ 252 + 1) := mul_le_mul_of_nonneg_right (by exact_mod_cast hq28) (by positivity)
  have hRtop : fpRTop 384 (fpDualD 384 q D a) 0 q ≤ (1001001 / 1000000 : ℝ) * (fpDualD 384 q D a 0 : ℝ) := by
    unfold fpRTop fpPadRem; rw [hDD0]
    have htiny : (28 : ℝ) * ((2 : ℝ) ^ 252 + 1) + 1 ≤ (1 / 1000000 : ℝ) * (2 : ℝ) ^ 384 := by
      set p252 : ℝ := (2 : ℝ) ^ 252
      have hp252 : 1 ≤ p252 := one_le_pow₀ (by norm_num)
      have h1 : (28 : ℝ) * (p252 + 1) + 1 ≤ (2 : ℝ) ^ 258 := by
        have h258 : (2 : ℝ) ^ 258 = 64 * p252 := by
          dsimp only [p252]; rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← pow_add]
        rw [h258]; linarith
      have h2 : (1000000 : ℝ) * (2 : ℝ) ^ 258 ≤ (2 : ℝ) ^ 384 := by
        calc (1000000 : ℝ) * (2 : ℝ) ^ 258
            ≤ (2 : ℝ) ^ 20 * (2 : ℝ) ^ 258 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (2 : ℝ) ^ 278 := by rw [← pow_add]
          _ ≤ (2 : ℝ) ^ 384 := pow_le_pow_right₀ (by norm_num) (by decide)
      exact h1.trans (by
        rw [one_div_mul_eq_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000), mul_comm]
        exact h2)
    rw [Int.cast_pow, Int.cast_ofNat]
    have hrem0' : (fpRem0 ((2 : Int) ^ 384) : ℝ) ≤ (1001 / 1000 : ℝ) * (2 : ℝ) ^ 384 + 1 := by rwa [hDD0] at hrem0
    calc (fpRem0 ((2 : Int) ^ 384) : ℝ) + ∑ j ∈ Finset.range q, fpDelta 384 (fpDualD 384 q D a (0 + j))
        ≤ ((1001 / 1000 : ℝ) * (2 : ℝ) ^ 384 + 1) + (28 : ℝ) * ((2 : ℝ) ^ 252 + 1) := add_le_add hrem0' hsum
      _ = (1001 / 1000 : ℝ) * (2 : ℝ) ^ 384 + ((28 : ℝ) * ((2 : ℝ) ^ 252 + 1) + 1) := by ring
      _ ≤ (1001 / 1000 : ℝ) * (2 : ℝ) ^ 384 + (1 / 1000000 : ℝ) * (2 : ℝ) ^ 384 := add_le_add le_rfl htiny
      _ = (1001001 / 1000000 : ℝ) * (2 : ℝ) ^ 384 := by ring
  have hDDj_pos : (0 : ℝ) < (fpDualD 384 q D a r : ℝ) := lt_of_lt_of_le (by positivity) (hDD_bds r hr).1
  have hsq : fpRTop 384 (fpDualD 384 q D a) 0 q / (fpDualD 384 q D a r : ℝ) ≤ R_bound ^ 2 := by
    calc fpRTop 384 (fpDualD 384 q D a) 0 q / (fpDualD 384 q D a r : ℝ)
        ≤ (1001001 / 1000000 : ℝ) * ((fpDualD 384 q D a 0 : ℝ) / (fpDualD 384 q D a r : ℝ)) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hRtop hDDj_pos.le
      _ ≤ (1001001 / 1000000 : ℝ) * ((1000001 / 1000000 : ℝ) *
          ((gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hDD_rat r hr) (by norm_num)
      _ ≤ R_bound ^ 2 := by linarith
  calc Real.sqrt _ ≤ Real.sqrt (R_bound ^ 2) := Real.sqrt_le_sqrt hsq
    _ = R_bound := Real.sqrt_sq hR_nn

/-- Exact `hRtop_le` for `aBound16_136` (primal, `q ≤ 16`)! -/
theorem step0_rtop_lll16_primal {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ}
    (hq1 : 1 ≤ q) (hq16 : q ≤ 16) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 50)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 200)
    (hgs_lb : ∀ j (hj : j < q), (1 : ℚ) / (2 : ℚ) ^ 50 ≤ gsSqQ B (a + j) (by omega))
    (hlow : ∀ r (hr : r < q), (1 : ℚ) ≤ G (a + r) * gsSqQ B (a + r) (by omega))
    (hlov : ∀ r (hr : r + 1 < q), gsSqQ B (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + r + 1) (by omega)) :
    ∀ r < q, Real.sqrt (fpRTop 384 D a q / (D (a + r) : ℝ)) ≤ (aBound16_136 r : ℝ) / 1000 := by
  have hchk : (List.range 16).all (fun r =>
      decide (1001001 * 1000001 * 136 ^ r ≤ (aBound16_136 r) ^ 2 * 10 ^ 6 * 100 ^ r)) = true := by decide
  intro r hr
  refine step0_sqrt_rtop_of_gsSq_ratio hq1 (by omega) hr haq hk65 hchol hG_le hgs_le hgs_lb hlow (by positivity) ?_
  have hsiegel : (gsSqQ B a (by omega) : ℝ) ≤ (136 / 100 : ℝ) ^ r * (gsSqQ B (a + r) (by omega) : ℝ) := by
    have h1 := step0_siegel_ratio_le (B := B) (a := a) (b := a + q) haq (fun i hi hai => by
      have := hlov (i - a) (by omega)
      simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
      (u := a) (v := a + r) le_rfl (by omega) (by omega)
    have h1R : ((gsSqQ B a (by omega) : ℚ) : ℝ) ≤ (((136 / 100 : ℚ) ^ (a + r - a) * gsSqQ B (a + r) (by omega) : ℚ) : ℝ) :=
      Rat.cast_le.mpr h1
    push_cast at h1R; simpa only [show a + r - a = r by omega] using h1R
  have hgsr : (0 : ℝ) < (gsSqQ B (a + r) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + r) (by omega)).2.1
  have hdiv : (gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ) ≤ (136 / 100 : ℝ) ^ r := by
    rwa [div_le_iff₀ hgsr]
  have hc : (1001001 * 1000001 : ℝ) * (136 : ℝ) ^ r ≤ ((aBound16_136 r : ℝ) ^ 2 * 10 ^ 6) * (100 : ℝ) ^ r := by
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hchk r (List.mem_range.mpr (by omega)))
  calc (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * ((gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + r) (by omega) : ℝ))
      ≤ (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * (136 / 100 : ℝ) ^ r := mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ ≤ ((aBound16_136 r : ℝ) / 1000) ^ 2 := by
        rw [div_pow, div_pow, show (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * ((136 : ℝ) ^ r / (100 : ℝ) ^ r) =
            ((1001001 * 1000001 : ℝ) * (136 : ℝ) ^ r) / (10 ^ 12 * (100 : ℝ) ^ r) by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
        linarith

/-- Exact `hRtop_le` for `aBound16_136` (dual, `q ≤ 16`)! -/
theorem step0_rtop_lll16_dual {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ}
    (hq2 : 2 ≤ q) (hq16 : q ≤ 16) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 50)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 200)
    (hgs_lb : ∀ j (hj : j < q), (1 : ℚ) / (2 : ℚ) ^ 50 ≤ gsSqQ B (a + j) (by omega))
    (hlow : ∀ r (hr : r < q), (1 : ℚ) ≤ G (a + r) * gsSqQ B (a + r) (by omega))
    (hlov : ∀ r (hr : r + 1 < q), gsSqQ B (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + r + 1) (by omega)) :
    ∀ r < q, Real.sqrt (fpRTop 384 (fpDualD 384 q D a) 0 q / (fpDualD 384 q D a r : ℝ)) ≤ (aBound16_136 r : ℝ) / 1000 := by
  have hchk : (List.range 16).all (fun r =>
      decide (1001001 * 1000001 * 136 ^ r ≤ (aBound16_136 r) ^ 2 * 10 ^ 6 * 100 ^ r)) = true := by decide
  intro r hr
  refine step0_sqrt_dualRTop_of_gsSq_ratio hq2 (by omega) hr haq hk65 hchol hG_le hgs_le hgs_lb hlow (by positivity) ?_
  have hsiegel : (gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) ≤ (136 / 100 : ℝ) ^ r * (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := by
    have h1 := step0_siegel_ratio_le (B := B) (a := a) (b := a + q) haq (fun i hi hai => by
      have := hlov (i - a) (by omega)
      simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
      (u := a + (q - 1 - r)) (v := a + (q - 1)) (by omega) (by omega) (by omega)
    have h1R : ((gsSqQ B (a + (q - 1 - r)) (by omega) : ℚ) : ℝ) ≤
        (((136 / 100 : ℚ) ^ (a + (q - 1) - (a + (q - 1 - r))) * gsSqQ B (a + (q - 1)) (by omega) : ℚ) : ℝ) :=
      Rat.cast_le.mpr h1
    push_cast at h1R; simpa only [show a + (q - 1) - (a + (q - 1 - r)) = r by omega] using h1R
  have hgsr : (0 : ℝ) < (gsSqQ B (a + (q - 1)) (by omega) : ℝ) := by exact_mod_cast (bStar_props B hchol.hdet (a + (q - 1)) (by omega)).2.1
  have hdiv : (gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ) ≤ (136 / 100 : ℝ) ^ r := by
    rwa [div_le_iff₀ hgsr]
  have hc : (1001001 * 1000001 : ℝ) * (136 : ℝ) ^ r ≤ ((aBound16_136 r : ℝ) ^ 2 * 10 ^ 6) * (100 : ℝ) ^ r := by
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp hchk r (List.mem_range.mpr (by omega)))
  calc (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) *
        ((gsSqQ B (a + (q - 1 - r)) (by omega) : ℝ) / (gsSqQ B (a + (q - 1)) (by omega) : ℝ))
      ≤ (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * (136 / 100 : ℝ) ^ r := mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ ≤ ((aBound16_136 r : ℝ) / 1000) ^ 2 := by
        rw [div_pow, div_pow, show (1001001 / 1000000 : ℝ) * (1000001 / 1000000 : ℝ) * ((136 : ℝ) ^ r / (100 : ℝ) ^ r) =
            ((1001001 * 1000001 : ℝ) * (136 : ℝ) ^ r) / (10 ^ 12 * (100 : ℝ) ^ r) by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
        linarith

/-- Note: `aBound28_136[r] = aBound16_136[r]` for `r < 10`. -/
theorem aBound28_eq_16_of_lt_10 {r : Nat} (hr : r < 10) : aBound28_136 r = aBound16_136 r := by
  have h := List.all_eq_true.mp (by decide : (List.range 10).all (fun i => decide (aBound28_136 i = aBound16_136 i)) = true)
    r (List.mem_range.mpr hr)
  exact of_decide_eq_true h

end Submission.Tower
