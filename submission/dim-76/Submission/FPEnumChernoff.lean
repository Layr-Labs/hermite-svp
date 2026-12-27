import Submission.GenFPEnumHelpers
import Submission.GenFPEnumInit
import Submission.Bkz.BkzChernoffPrecond
import Submission.Bkz.BkzChernoffFarkas

/-!
# Chernoff-Tight Cycle Bound for Fixed-Point `<< 128` Fincke-Pohst (`FPEnumChernoff`)

Bridges our verified fixed-point Fincke-Pohst enumeration engine (`GenFPEnumHelpers`,
`GenFPEnumInit`) directly to `HermiteSVP.Bkz.Chernoff.ChernoffProfile`:
1. `fp_card_Icc_le_pass_add_four`: proves `(Finset.Icc lo hi).card ≤ S_pass.card + 4`
   (at most 4 failing tries per DFS node).
2. `run_en_dfs_chernoff`: strong induction on level `r ∈ [0, q)` proving that with
   exponential weight `λ = ch.c * (fpRTop / D a)`, every internal/leaf node pays at most
   `cyEnNode q * exp(λ * u) * chernoffHR ch.fZ (r + 1)`, and every all-zero suffix node
   (symmetry breaking `t = 0` vs `t ≠ 0`) pays at most
   `2 * cyEnNode q * exp(λ * u) * chernoffSR ch.fZ ch.fP r`.
3. `run_fp_enum_block_chernoff`: proves `fp_enum_block` (`1321..1821`) runs in at most
   `cyEnChernoff (b - a) ch.nodeUB := cyEnInit (b - a) + (9 * cyEnNode (b - a) * ch.nodeUB + 3) / 4`
   cycles, and exposes BOTH `bestX` AND `getS sf elay.bestRemAddr FP_L_W = fpRho FP_P MU D a (b - a) bestX`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 800000

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas

/-! ## Section 1: Exact Per-Node Cycle Cost & Total Chernoff Cycle Bound -/

/-- Overhead paid on each passing child edge (`tryFail` + `tryInt`). -/
def cyEnEdgeStep : Nat := cyEnTryFailCost + cyEnTryInt

/-- Unified per-node cycle constant (`≈ 50.1M` cycles at `q = 96, FP_L_W = 94`). -/
def cyEnNode (q : Nat) : Nat :=
  max (cyEnFresh q + cyEnTailUp + 4 * cyEnTryFailCost + cyEnEdgeStep)
      (cyEnFresh q + cyEnTailUp + 7 * cyEnTryLeaf q + cyEnEdgeStep)

/-- Total Chernoff cycle bound for `fp_enum_block` (`≤ cyEnInit q + 2.25 * cyEnNode q * nodeUB`). -/
def cyEnChernoff (q nodeUB : Nat) : Nat :=
  cyEnInit q + (9 * cyEnNode q * nodeUB + 3) / 4

theorem cyEnNode_mono {q₁ q₂ : Nat} (h : q₁ ≤ q₂) : cyEnNode q₁ ≤ cyEnNode q₂ := by
  unfold cyEnNode cyEnFresh cyEnFreshSj cyEnTryLeaf cyEnLeaf
  have h1 : q₁ * cyEnSjStep ≤ q₂ * cyEnSjStep := Nat.mul_le_mul_right _ h
  omega

theorem cyEnInit_mono {q₁ q₂ : Nat} (h : q₁ ≤ q₂) : cyEnInit q₁ ≤ cyEnInit q₂ := by
  unfold cyEnInit; omega

theorem cyEnChernoff_mono {q₁ q₂ n₁ n₂ : Nat} (hq : q₁ ≤ q₂) (hn : n₁ ≤ n₂) :
    cyEnChernoff q₁ n₁ ≤ cyEnChernoff q₂ n₂ := by
  unfold cyEnChernoff
  have hi := cyEnInit_mono hq
  have hnode := cyEnNode_mono hq
  have hmul : 9 * cyEnNode q₁ * n₁ ≤ 9 * cyEnNode q₂ * n₂ :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 9 hnode) hn
  have hdiv : (9 * cyEnNode q₁ * n₁ + 3) / 4 ≤ (9 * cyEnNode q₂ * n₂ + 3) / 4 :=
    Nat.div_le_div_right (by omega)
  omega

/-! ## Section 2: `exp(1/10) ≤ 9/8` & Failing-Try Cardinality Bound (`≤ 4`) -/

private theorem exp_eleven_hundredths_le : Real.exp ((11 : ℝ) / 100) ≤ (9 : ℝ) / 8 := by
  have h1 := exp_le_expUpperRat (by norm_num : (0 : Rat) ≤ (11 : Rat) / 100) 6 0 (by omega) (by norm_num)
  have h2 : expUpperRat 6 0 ((11 : Rat) / 100) ≤ (9 : Rat) / 8 := by
    norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have h2R : (expUpperRat 6 0 ((11 : Rat) / 100) : ℝ) ≤ ((9 : Rat) / 8 : Rat) := by exact_mod_cast h2
  have h1' : Real.exp ((11 : ℝ) / 100) ≤ (expUpperRat 6 0 ((11 : Rat) / 100) : ℝ) := by
    simpa [Rat.cast_div, Rat.cast_ofNat] using h1
  have h98 : (((9 : Rat) / 8 : Rat) : ℝ) = (9 : ℝ) / 8 := by norm_num
  linarith

private theorem fpTerm_le_real {P : Nat} {D_r sj xr : Int} (hD : 0 < D_r) :
    (fpTerm P D_r sj xr : ℝ) ≤ ((xr : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P) ^ 2 * (D_r : ℝ) := by
  have h2P_I : (0 : Int) < (2 : Int) ^ P := by positivity
  have h2P_R : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hDR : (0 : ℝ) < (D_r : ℝ) := by exact_mod_cast hD
  let u : Int := sj + xr * (2 : Int) ^ P
  let u2 : Int := (u * u) / (2 : Int) ^ P
  have hu2_le : (u2 : ℝ) ≤ (u : ℝ) ^ 2 / (2 : ℝ) ^ P := by
    have hm := Int.mul_ediv_add_emod (u * u) ((2 : Int) ^ P)
    have hnn := Int.emod_nonneg (u * u) h2P_I.ne'
    have hI : (2 : Int) ^ P * u2 ≤ u * u := by dsimp only [u2] at hm ⊢; linarith
    have hR : ((2 : Int) ^ P * u2 : Int) ≤ (u * u : Int) := hI
    have hR' : ((2 : ℝ) ^ P) * (u2 : ℝ) ≤ (u : ℝ) ^ 2 := by
      have := (Int.cast_le (R := ℝ)).mpr hR
      push_cast at this; linarith [sq (u : ℝ)]
    rw [le_div_iff₀ h2P_R]; linarith
  have hterm_le : (fpTerm P D_r sj xr : ℝ) ≤ (u2 : ℝ) * (D_r : ℝ) / (2 : ℝ) ^ P := by
    have hm := Int.mul_ediv_add_emod (u2 * D_r) ((2 : Int) ^ P)
    have hnn := Int.emod_nonneg (u2 * D_r) h2P_I.ne'
    have hI : (2 : Int) ^ P * fpTerm P D_r sj xr ≤ u2 * D_r := by
      unfold fpTerm; dsimp only [u2, u] at hm ⊢; linarith
    have hR' : ((2 : ℝ) ^ P) * (fpTerm P D_r sj xr : ℝ) ≤ (u2 : ℝ) * (D_r : ℝ) := by
      have := (Int.cast_le (R := ℝ)).mpr hI
      push_cast at this; linarith
    rw [le_div_iff₀ h2P_R]; linarith
  have hu_eq : ((xr : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P) ^ 2 = (u : ℝ) ^ 2 / ((2 : ℝ) ^ P * (2 : ℝ) ^ P) := by
    have huR : (u : ℝ) = (sj : ℝ) + (xr : ℝ) * (2 : ℝ) ^ P := by dsimp only [u]; push_cast; ring
    rw [huR]; field_simp; ring
  rw [hu_eq]
  have h1 : (u2 : ℝ) * (D_r : ℝ) / (2 : ℝ) ^ P ≤ ((u : ℝ) ^ 2 / (2 : ℝ) ^ P) * (D_r : ℝ) / (2 : ℝ) ^ P :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu2_le hDR.le) h2P_R.le
  have h2 : ((u : ℝ) ^ 2 / (2 : ℝ) ^ P) * (D_r : ℝ) / (2 : ℝ) ^ P =
      (u : ℝ) ^ 2 / ((2 : ℝ) ^ P * (2 : ℝ) ^ P) * (D_r : ℝ) := by field_simp
  linarith

private theorem fp_lo_hi_real_bounds {P : Nat} {D_r rem sj : Int}
    (hP : 128 ≤ P) (hD : 0 < D_r) (hrem : 0 < rem) :
    -((sj : ℝ) / (2 : ℝ) ^ P) - Real.sqrt ((rem : ℝ) / (D_r : ℝ)) - 2 < (fpLo P D_r rem sj : ℝ) ∧
    (fpHi P D_r rem sj : ℝ) < -((sj : ℝ) / (2 : ℝ) ^ P) + Real.sqrt ((rem : ℝ) / (D_r : ℝ)) + 1 := by
  have hDR : (0 : ℝ) < (D_r : ℝ) := by exact_mod_cast hD
  have hremR : (0 : ℝ) < (rem : ℝ) := by exact_mod_cast hrem
  have h264_I : (0 : Int) < (2 : Int) ^ 64 := by positivity
  have h264_R : (0 : ℝ) < (2 : ℝ) ^ 64 := by positivity
  have h2Pm64_I : (0 : Int) < (2 : Int) ^ (P - 64) := by positivity
  have h2Pm64_R : (0 : ℝ) < (2 : ℝ) ^ (P - 64) := by positivity
  have h2P_R : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have h2P_split : (2 : ℝ) ^ P = (2 : ℝ) ^ 64 * (2 : ℝ) ^ (P - 64) := by
    rw [← pow_add, show 64 + (P - 64) = P by omega]
  set sj64 : Int := fpSj64 P sj
  set rad64 : Int := fpRad64 rem D_r
  -- sj64 / 2^64 ≤ sj / 2^P < sj64 / 2^64 + 1 / 2^64
  have hsj_mod := Int.mul_ediv_add_emod sj ((2 : Int) ^ (P - 64))
  have hrsj_nn : 0 ≤ sj % (2 : Int) ^ (P - 64) := Int.emod_nonneg _ h2Pm64_I.ne'
  have hrsj_lt : sj % (2 : Int) ^ (P - 64) < (2 : Int) ^ (P - 64) := Int.emod_lt_of_pos _ h2Pm64_I
  have hsj_eqR : (sj : ℝ) = (sj64 : ℝ) * (2 : ℝ) ^ (P - 64) + ((sj % (2 : Int) ^ (P - 64) : Int) : ℝ) := by
    have hI : sj = sj64 * (2 : Int) ^ (P - 64) + sj % (2 : Int) ^ (P - 64) := by
      dsimp only [sj64, fpSj64]; linarith
    exact_mod_cast hI
  have hrsj_nnR : (0 : ℝ) ≤ ((sj % (2 : Int) ^ (P - 64) : Int) : ℝ) := by exact_mod_cast hrsj_nn
  have hrsj_ltR : ((sj % (2 : Int) ^ (P - 64) : Int) : ℝ) < (2 : ℝ) ^ (P - 64) := by exact_mod_cast hrsj_lt
  have hsj_div_lo : (sj64 : ℝ) / (2 : ℝ) ^ 64 ≤ (sj : ℝ) / (2 : ℝ) ^ P := by
    rw [h2P_split, hsj_eqR, add_div]
    have h1 : (sj64 : ℝ) * (2 : ℝ) ^ (P - 64) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ (P - 64)) = (sj64 : ℝ) / (2 : ℝ) ^ 64 := by
      field_simp
    have h2 : 0 ≤ ((sj % (2 : Int) ^ (P - 64) : Int) : ℝ) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ (P - 64)) := by positivity
    linarith
  have hsj_div_hi : (sj : ℝ) / (2 : ℝ) ^ P < (sj64 : ℝ) / (2 : ℝ) ^ 64 + 1 / (2 : ℝ) ^ 64 := by
    rw [h2P_split, hsj_eqR, add_div]
    have h1 : (sj64 : ℝ) * (2 : ℝ) ^ (P - 64) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ (P - 64)) = (sj64 : ℝ) / (2 : ℝ) ^ 64 := by
      field_simp
    have h2 : ((sj % (2 : Int) ^ (P - 64) : Int) : ℝ) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ (P - 64)) < 1 / (2 : ℝ) ^ 64 := by
      rw [div_lt_div_iff₀ (by positivity) h264_R]; nlinarith
    linarith
  -- rad64 / 2^64 ≤ √(rem / D_r) + 2 / 2^64
  have hq_nn : 0 ≤ (rem * (2 : Int) ^ 128) / D_r := Int.ediv_nonneg (by positivity) hD.le
  have hq128_le : (fpQ128 rem D_r : ℝ) ≤ (rem : ℝ) * ((2 : ℝ) ^ 64) ^ 2 / (D_r : ℝ) + 1 := by
    have hm := Int.mul_ediv_add_emod (rem * (2 : Int) ^ 128) D_r
    have hnn := Int.emod_nonneg (rem * (2 : Int) ^ 128) hD.ne'
    have hI : D_r * ((rem * (2 : Int) ^ 128) / D_r) ≤ rem * (2 : Int) ^ 128 := by linarith
    have hR : (((rem * (2 : Int) ^ 128) / D_r : Int) : ℝ) * (D_r : ℝ) ≤ (rem : ℝ) * ((2 : ℝ) ^ 64) ^ 2 := by
      have := (Int.cast_le (R := ℝ)).mpr hI
      push_cast at this
      have h128 : ((2 : ℝ) ^ 64) ^ 2 = (2 : ℝ) ^ 128 := by norm_num
      linarith
    have hdiv := (le_div_iff₀ hDR).mpr hR
    have hcast : (fpQ128 rem D_r : ℝ) = (((rem * (2 : Int) ^ 128) / D_r : Int) : ℝ) + 1 := by
      have hZ : (fpQ128 rem D_r : Int) = (rem * (2 : Int) ^ 128) / D_r + 1 := by unfold fpQ128; omega
      exact_mod_cast hZ
    linarith
  have hrad_le : (rad64 : ℝ) ≤ Real.sqrt ((rem : ℝ) / (D_r : ℝ)) * (2 : ℝ) ^ 64 + 2 := by
    set S : ℝ := (Nat.sqrt (fpQ128 rem D_r) : ℝ)
    set B : ℝ := Real.sqrt ((rem : ℝ) / (D_r : ℝ)) * (2 : ℝ) ^ 64
    have hS_nn : 0 ≤ S := Nat.cast_nonneg _
    have hB_nn : 0 ≤ B := by positivity
    have hS2 : S ^ 2 ≤ (fpQ128 rem D_r : ℝ) := by
      have hnat := Nat.sqrt_le (fpQ128 rem D_r)
      have hcast : ((Nat.sqrt (fpQ128 rem D_r) * Nat.sqrt (fpQ128 rem D_r) : Nat) : ℝ) ≤ (fpQ128 rem D_r : ℝ) := by
        exact_mod_cast hnat
      dsimp only [S]; rw [sq]; simpa [Nat.cast_mul] using hcast
    have hB2 : B ^ 2 = (rem : ℝ) * ((2 : ℝ) ^ 64) ^ 2 / (D_r : ℝ) := by
      dsimp only [B]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hS_le : S ≤ B + 1 := by nlinarith
    have hr : (rad64 : ℝ) = S + 1 := by unfold rad64 fpRad64; push_cast; rfl
    linarith
  have hhi_le : (fpHi P D_r rem sj : ℝ) ≤ (-(sj64 : ℝ) + (rad64 : ℝ)) / (2 : ℝ) ^ 64 := by
    have hm := Int.mul_ediv_add_emod (-sj64 + rad64) ((2 : Int) ^ 64)
    have hnn := Int.emod_nonneg (-sj64 + rad64) h264_I.ne'
    have hI : (2 : Int) ^ 64 * fpHi P D_r rem sj ≤ -sj64 + rad64 := by
      unfold fpHi; dsimp only [sj64, rad64] at hm ⊢; linarith
    have hR : (2 : ℝ) ^ 64 * (fpHi P D_r rem sj : ℝ) ≤ -(sj64 : ℝ) + (rad64 : ℝ) := by
      have := (Int.cast_le (R := ℝ)).mpr hI; push_cast at this; linarith
    rw [le_div_iff₀ h264_R]; linarith
  have hlo_gt : (-(sj64 : ℝ) - (rad64 : ℝ) - 1) / (2 : ℝ) ^ 64 - 1 < (fpLo P D_r rem sj : ℝ) := by
    have hm := Int.mul_ediv_add_emod (-sj64 - rad64 - 1) ((2 : Int) ^ 64)
    have hlt := Int.emod_lt_of_pos (-sj64 - rad64 - 1) h264_I
    have hI : -sj64 - rad64 - 1 < (2 : Int) ^ 64 * (fpLo P D_r rem sj + 1) := by
      unfold fpLo; dsimp only [sj64, rad64] at hm ⊢; nlinarith
    have hR : -(sj64 : ℝ) - (rad64 : ℝ) - 1 < (2 : ℝ) ^ 64 * ((fpLo P D_r rem sj : ℝ) + 1) := by
      have := (Int.cast_lt (R := ℝ)).mpr hI; push_cast at this; linarith
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h264_R]; linarith
  have hrad_div : (rad64 : ℝ) / (2 : ℝ) ^ 64 ≤ Real.sqrt ((rem : ℝ) / (D_r : ℝ)) + 2 / (2 : ℝ) ^ 64 := by
    rw [div_le_iff₀ h264_R]; field_simp; linarith
  have hsmall : (4 : ℝ) / (2 : ℝ) ^ 64 < 1 := by norm_num
  constructor
  · have h1 : (-(sj64 : ℝ) - (rad64 : ℝ) - 1) / (2 : ℝ) ^ 64 =
        -(sj64 : ℝ) / (2 : ℝ) ^ 64 - (rad64 : ℝ) / (2 : ℝ) ^ 64 - 1 / (2 : ℝ) ^ 64 := by ring
    linarith
  · have h1 : (-(sj64 : ℝ) + (rad64 : ℝ)) / (2 : ℝ) ^ 64 =
        -(sj64 : ℝ) / (2 : ℝ) ^ 64 + (rad64 : ℝ) / (2 : ℝ) ^ 64 := by ring
    linarith

/-- At most 4 candidate integers in `[fpLo, fpHi]` can fail the `1 ≤ rem - fpTerm` check. -/
theorem fp_card_Icc_le_pass_add_four {P : Nat} {D_r rem sj : Int}
    (hP : 128 ≤ P) (hD : 0 < D_r) (hrem : 0 < rem) :
    let lo := fpLo P D_r rem sj
    let hi := fpHi P D_r rem sj
    let S_pass := (Finset.Icc lo hi).filter (fun t => 1 ≤ rem - fpTerm P D_r sj t)
    (Finset.Icc lo hi).card ≤ S_pass.card + 4 := by
  intro lo hi S_pass
  have hDR : (0 : ℝ) < (D_r : ℝ) := by exact_mod_cast hD
  have hremR : (0 : ℝ) < (rem : ℝ) := by exact_mod_cast hrem
  set S_fail : Finset ℤ := (Finset.Icc lo hi).filter (fun t => ¬(1 ≤ rem - fpTerm P D_r sj t))
  have hsplit : (Finset.Icc lo hi).card = S_pass.card + S_fail.card := by
    simpa [S_pass, S_fail] using (Finset.card_filter_add_card_filter_not
      (s := Finset.Icc lo hi) (p := fun t => 1 ≤ rem - fpTerm P D_r sj t)).symm
  rw [hsplit]
  apply Nat.add_le_add_left
  set cR : ℝ := -((sj : ℝ) / (2 : ℝ) ^ P)
  set R : ℝ := Real.sqrt ((rem : ℝ) / (D_r : ℝ))
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = (rem : ℝ) / (D_r : ℝ) := Real.sq_sqrt (by positivity)
  have hbd := fp_lo_hi_real_bounds (P := P) (D_r := D_r) (rem := rem) (sj := sj) hP hD hrem
  set A : ℝ := cR - R
  set B : ℝ := cR + R
  set W : Finset ℤ := Finset.Icc (⌊A⌋ - 1) ⌊A⌋ ∪ Finset.Icc ⌊B⌋ (⌊B⌋ + 1)
  have hsub : S_fail ⊆ W := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    have hrem_le_term : rem ≤ fpTerm P D_r sj t := by omega
    have hrem_le_sq : (rem : ℝ) ≤ ((t : ℝ) - cR) ^ 2 * (D_r : ℝ) := by
      have h1 : (rem : ℝ) ≤ (fpTerm P D_r sj t : ℝ) := by exact_mod_cast hrem_le_term
      have h2 := fpTerm_le_real (P := P) (D_r := D_r) (sj := sj) (xr := t) hD
      have h3 : (t : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P = (t : ℝ) - cR := by dsimp only [cR]; ring
      rw [h3] at h2; linarith
    have hR2_le : R ^ 2 ≤ ((t : ℝ) - cR) ^ 2 := by
      rw [hR_sq, div_le_iff₀ hDR]; exact hrem_le_sq
    have hlo_t : A - 2 < (t : ℝ) := by
      have ht_lo : (lo : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1.1
      dsimp only [A, cR, R] at hbd ⊢; linarith
    have hhi_t : (t : ℝ) < B + 1 := by
      have ht_hi : (t : ℝ) ≤ (hi : ℝ) := by exact_mod_cast ht.1.2
      dsimp only [B, cR, R] at hbd ⊢; linarith
    have hcase : (t : ℝ) ≤ A ∨ B ≤ (t : ℝ) := by
      by_contra hnot
      push_neg at hnot
      dsimp only [A, B] at hnot
      have hlt1 : -R < (t : ℝ) - cR := by linarith
      have hlt2 : (t : ℝ) - cR < R := by linarith
      have hsq : ((t : ℝ) - cR) ^ 2 < R ^ 2 := by nlinarith
      linarith
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    rcases hcase with hA | hB
    · left
      refine ⟨?_, Int.le_floor.mpr hA⟩
      have hfl : (⌊A⌋ : ℝ) ≤ A := Int.floor_le A
      by_contra hlt
      push_neg at hlt
      have hI : t ≤ ⌊A⌋ - 2 := by omega
      have hR' : (t : ℝ) ≤ (⌊A⌋ : ℝ) - 2 := by exact_mod_cast hI
      linarith
    · right
      refine ⟨?_, ?_⟩
      · exact Int.le_floor.mpr (le_trans (Int.floor_le B) hB) |> fun _ => by
          have hfl : (⌊B⌋ : ℝ) ≤ B := Int.floor_le B
          exact_mod_cast (by linarith : (⌊B⌋ : ℝ) ≤ (t : ℝ))
      · have hlt_fl : B < (⌊B⌋ : ℝ) + 1 := Int.lt_floor_add_one B
        have hlt2 : (t : ℝ) < ((⌊B⌋ + 2 : Int) : ℝ) := by push_cast; linarith
        have hI : t < ⌊B⌋ + 2 := by exact_mod_cast hlt2
        omega
  have hW_card : W.card ≤ 4 := by
    have h1 : W.card ≤ (Finset.Icc (⌊A⌋ - 1) ⌊A⌋).card + (Finset.Icc ⌊B⌋ (⌊B⌋ + 1)).card :=
      Finset.card_union_le (Finset.Icc (⌊A⌋ - 1) ⌊A⌋) (Finset.Icc ⌊B⌋ (⌊B⌋ + 1))
    have hc1 : (Finset.Icc (⌊A⌋ - 1) ⌊A⌋).card = 2 := by rw [Int.card_Icc]; omega
    have hc2 : (Finset.Icc ⌊B⌋ (⌊B⌋ + 1)).card = 2 := by rw [Int.card_Icc]; omega
    omega
  exact (Finset.card_le_card hsub).trans hW_card

/-! ## Section 3: Nonzero Integer Symmetry-Breaking Gaussian Sum -/

private theorem finset_sum_ne_zero_exp_neg_sq_le_two_fP {a : ℝ} (ha : 0 < a) (S : Finset ℤ) :
    ∑ t ∈ S.erase 0, Real.exp (-a * (t : ℝ) ^ 2) ≤ theta3 a - 1 := by
  let Spos : Finset ℤ := (S.erase 0).filter (fun t => 0 < t)
  let Sneg : Finset ℤ := (S.erase 0).filter (fun t => t < 0)
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]; intro t h1 h2
    simp only [Spos, Sneg, Finset.mem_filter] at h1 h2; omega
  have hunion : S.erase 0 = Spos ∪ Sneg := by
    ext t; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · intro ⟨hne, hm⟩
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · exact Or.inr ⟨⟨hne, hm⟩, hlt⟩
      · exact absurd rfl hne
      · exact Or.inl ⟨⟨hne, hm⟩, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  rw [hunion, Finset.sum_union hdisj]
  have hpos_le : ∑ t ∈ Spos, Real.exp (-a * (t : ℝ) ^ 2) ≤ (theta3 a - 1) / 2 := by
    let Npos : Finset ℕ := Spos.image Int.toNat
    have heq : ∑ t ∈ Spos, Real.exp (-a * (t : ℝ) ^ 2) =
        ∑ k ∈ Npos, Real.exp (-a * (k : ℝ) ^ 2) := by
      symm
      rw [Finset.sum_image (fun x hx y hy hxy => by
        simp only [Finset.mem_coe, Spos, Finset.mem_filter] at hx hy
        have hx1 : (x.toNat : Int) = x := Int.toNat_of_nonneg (by omega)
        have hy1 : (y.toNat : Int) = y := Int.toNat_of_nonneg (by omega)
        omega)]
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [Spos, Finset.mem_filter] at ht
      have hcast : ((t.toNat : ℕ) : ℝ) = (t : ℝ) := by
        have hI : (t.toNat : Int) = t := Int.toNat_of_nonneg (by omega)
        exact_mod_cast hI
      rw [hcast]
    rw [heq]
    exact finset_sum_pos_exp_neg_sq_le_theta3 ha Npos fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
      simp only [Spos, Finset.mem_filter] at ht; omega
  have hneg_le : ∑ t ∈ Sneg, Real.exp (-a * (t : ℝ) ^ 2) ≤ (theta3 a - 1) / 2 := by
    let Nneg : Finset ℕ := Sneg.image (fun t => (-t).toNat)
    have heq : ∑ t ∈ Sneg, Real.exp (-a * (t : ℝ) ^ 2) =
        ∑ k ∈ Nneg, Real.exp (-a * (k : ℝ) ^ 2) := by
      symm
      rw [Finset.sum_image (fun x hx y hy hxy => by
        simp only [Finset.mem_coe, Sneg, Finset.mem_filter] at hx hy
        have hx1 : ((-x).toNat : Int) = -x := Int.toNat_of_nonneg (by omega)
        have hy1 : ((-y).toNat : Int) = -y := Int.toNat_of_nonneg (by omega)
        omega)]
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [Sneg, Finset.mem_filter] at ht
      have hcast : (((-t).toNat : ℕ) : ℝ) = -(t : ℝ) := by
        have hI : ((-t).toNat : Int) = -t := Int.toNat_of_nonneg (by omega)
        exact_mod_cast hI
      rw [hcast, neg_sq]
    rw [heq]
    exact finset_sum_pos_exp_neg_sq_le_theta3 ha Nneg fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
      simp only [Sneg, Finset.mem_filter] at ht; omega
  linarith

/-! ## Section 4: Master Chernoff-Weighted DFS & Block Enumeration Theorems -/

private noncomputable def fpChernoffWeight (D : Nat → Int) (a q : Nat)
    (ch : ChernoffProfile q (fun j => (D (a + j) : ℝ) / (D a : ℝ)))
    (r : Nat) (x_suf : Nat → Int) (rem : Int) : ℝ :=
  let lam := ch.c * (fpRTop FP_P D a q / (D a : ℝ))
  let u := fpPadRem FP_P D a (r + 1) rem / fpRTop FP_P D a q
  if ∀ t, r < t → t < q → x_suf t = 0 then
    2 * (cyEnNode q : ℝ) * Real.exp (lam * u) * chernoffSR ch.fZ ch.fP r
  else
    (cyEnNode q : ℝ) * Real.exp (lam * u) * chernoffHR ch.fZ (r + 1)

private noncomputable def fpChernoffCost (D : Nat → Int) (a q : Nat)
    (ch : ChernoffProfile q (fun j => (D (a + j) : ℝ) / (D a : ℝ)))
    (r : Nat) (x_suf : Nat → Int) (rem : Int) : Nat :=
  Nat.floor (fpChernoffWeight D a q ch r x_suf rem) - cyEnEdgeStep

private theorem fpChernoffWeight_ge_node {D : Nat → Int} {a q r : Nat}
    {ch : ChernoffProfile q (fun j => (D (a + j) : ℝ) / (D a : ℝ))}
    {x_suf : Nat → Int} {rem : Int}
    (hD : ∀ j < q, 0 < D (a + j)) (hRtop : 0 < fpRTop FP_P D a q) (hrq : r < q) (hrem : 0 < rem) :
    (cyEnNode q : ℝ) ≤ fpChernoffWeight D a q ch r x_suf rem := by
  have hDa : (0 : ℝ) < (D a : ℝ) := by exact_mod_cast (by simpa using hD 0 (by omega))
  have hpad : (0 : ℝ) < fpPadRem FP_P D a (r + 1) rem :=
    lt_of_lt_of_le (Int.cast_pos.mpr hrem) (fpPadRem_ge_rem (fun j hj => hD j (by omega)))
  have hlam : 0 ≤ ch.c * (fpRTop FP_P D a q / (D a : ℝ)) :=
    mul_nonneg ch.hc_pos.le (div_nonneg hRtop.le hDa.le)
  have hu : 0 ≤ fpPadRem FP_P D a (r + 1) rem / fpRTop FP_P D a q :=
    div_nonneg hpad.le hRtop.le
  have hexp : 1 ≤ Real.exp (ch.c * (fpRTop FP_P D a q / (D a : ℝ)) *
      (fpPadRem FP_P D a (r + 1) rem / fpRTop FP_P D a q)) :=
    Real.one_le_exp (mul_nonneg hlam hu)
  have hN : (0 : ℝ) ≤ (cyEnNode q : ℝ) := Nat.cast_nonneg _
  unfold fpChernoffWeight
  split_ifs
  · have hS := chernoffSR_ge_one ch.fZ ch.fP ch.hfZ_nn ch.hfP_nn r
    nlinarith [mul_nonneg hN (le_trans zero_le_one hexp)]
  · have hH := chernoffHR_ge_one ch.fZ ch.hfZ_nn (r + 1)
    nlinarith [mul_nonneg hN (le_trans zero_le_one hexp)]

private theorem fpChernoffCost_add_edge_le {D : Nat → Int} {a q r : Nat}
    {ch : ChernoffProfile q (fun j => (D (a + j) : ℝ) / (D a : ℝ))}
    {x_suf : Nat → Int} {rem : Int}
    (hD : ∀ j < q, 0 < D (a + j)) (hRtop : 0 < fpRTop FP_P D a q) (hrq : r < q) (hrem : 0 < rem) :
    ((cyEnEdgeStep + fpChernoffCost D a q ch r x_suf rem : Nat) : ℝ) ≤
      fpChernoffWeight D a q ch r x_suf rem := by
  have hge := fpChernoffWeight_ge_node (ch := ch) (x_suf := x_suf) hD hRtop hrq hrem
  have hEdge_le : cyEnEdgeStep ≤ cyEnNode q := by unfold cyEnNode; omega
  have hEdge_le_fl : cyEnEdgeStep ≤ Nat.floor (fpChernoffWeight D a q ch r x_suf rem) :=
    le_trans hEdge_le (Nat.le_floor hge)
  unfold fpChernoffCost
  rw [Nat.add_sub_of_le hEdge_le_fl]
  exact Nat.floor_le (le_trans (Nat.cast_nonneg _) hge)

private theorem run_en_dfs_chernoff {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (MU : Nat → Nat → Int) (D : Nat → Int)
    {a b ret : Nat} {aBound : Nat → Nat}
    (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (harith : FPEnumArithOk MU D a b aBound)
    (ch : ChernoffProfile (b - a) (fun j => (D (a + j) : ℝ) / (D a : ℝ)))
    (hfZ0 : ch.fZ 0 ≤ 3) :
    ∀ (r : Nat), r < b - a →
      ∀ (x_suf bestX0 : Nat → Int) (rem bestRem0 : Int) (s : State),
        0 < rem →
        rem = fpRem0 (D a) - fpTailRho FP_P MU D a (r + 1) (b - a) x_suf →
        BestInv MU D a (b - a) bestRem0 bestX0 →
        s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_fresh) →
        FPRegs elay.toFPLayout s →
        EnumStatic elay MU D a b ret s →
        rdW s (elay.eb + 24) = BitVec.ofNat 64 r →
        rdW s (elay.nzAddr r) = BitVec.ofNat 64 (if ∃ t, r < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) →
        getS s (elay.remAddr (r + 1)) FP_L_W = rem →
        (∀ u, r < u → u < b - a → rdW s (elay.xAddr u) = BitVec.ofInt 64 (x_suf u)) →
        getS s elay.bestRemAddr FP_L_W = bestRem0 →
        (∀ t < b - a, rdW s (elay.bestXAddr t) = BitVec.ofInt 64 (bestX0 t)) →
        ∃ (sf : State) (bestRem1 : Int) (bestX1 : Nat → Int),
          GuardedRunsLe regions s sf
            (fpChernoffCost D a (b - a) ch r x_suf rem)
            (fpChernoffCost D a (b - a) ch r x_suf rem) ∧
          FPRegs elay.toFPLayout sf ∧
          MemExcept s sf (EnumDfsMod elay r) ∧
          (r + 1 < b - a →
            sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧
            rdW sf (elay.eb + 24) = BitVec.ofNat 64 (r + 1)) ∧
          (r + 1 = b - a →
            sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
          getS sf elay.bestRemAddr FP_L_W = bestRem1 ∧
          (∀ t < b - a, rdW sf (elay.bestXAddr t) = BitVec.ofInt 64 (bestX1 t)) ∧
          BestInv MU D a (b - a) bestRem1 bestX1 ∧
          bestRem1 ≤ bestRem0 ∧
          (∀ y : Nat → Int,
            (∀ u, r < u → u < b - a → y u = x_suf u) →
            (∃ t < b - a, y t ≠ 0) →
            fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
            bestRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
  classical
  have hP_ge128 : 128 ≤ FP_P := by decide
  obtain ⟨P2R, hP2R_eq⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ FP_P := ⟨_, rfl⟩
  have hRtop := harith.hRtop_pos
  have hDa_pos : 0 < D a := by simpa using harith.hD_pos 0 harith.hq_pos
  have hDa_R : (0 : ℝ) < (D a : ℝ) := Int.cast_pos.mpr hDa_pos
  obtain ⟨Rtop, hRtop_eq⟩ : ∃ x : ℝ, x = fpRTop FP_P D a (b - a) := ⟨_, rfl⟩
  have hRtop_pos' : 0 < Rtop := hRtop_eq.symm ▸ hRtop
  obtain ⟨lam, hlam_eq⟩ : ∃ x : ℝ, x = ch.c * (Rtop / (D a : ℝ)) := ⟨_, rfl⟩
  have hlam_pos : 0 < lam := by rw [hlam_eq]; exact mul_pos ch.hc_pos (div_pos hRtop_pos' hDa_R)
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih_dfs =>
  by_cases hr0 : r = 0
  · subst hr0
    intro hrq x_suf bestX0 rem bestRem0 s hrem_pos hrem_eq hbest0 hpc hregs hst hcur hnz hrem_mem hx_mem hbr_mem hbx_mem
    have hDr_pos : 0 < D (a + 0) := harith.hD_pos 0 hrq
    have hDr_R : (0 : ℝ) < (D (a + 0) : ℝ) := Int.cast_pos.mpr hDr_pos
    let sj := fpSj MU a 0 (b - a) x_suf
    obtain ⟨sh, hsh_eq⟩ : ∃ x : ℝ, x = (sj : ℝ) / (2 : ℝ) ^ FP_P := ⟨_, rfl⟩
    let lo := fpLo FP_P (D (a + 0)) rem sj
    let hi := fpHi FP_P (D (a + 0)) rem sj
    obtain ⟨s2, r_fr, hpc2, hregs2, hmem2, hst2, hcur2, hlo2, hhi2, hnz2, hsj2, hrem2, hxu2, hbr2, hbx2⟩ :=
      run_en_fresh_pair elay hrq hab harith hrem_pos hrem_eq hpc hregs hst hcur hnz hrem_mem hx_mem hbr_mem hbx_mem
    have hlo_le_hi : lo ≤ hi := fpLo_le_fpHi (P := FP_P) (D_r := D (a + 0)) (rem := rem) (sj := sj)
    have hcard_eq : (hi + 1 - lo).toNat = (Finset.Icc lo hi).card := by rw [Int.card_Icc]
    obtain ⟨sf, bRem1, bX1, r_lp, hregsf, hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, hmin_lp⟩ :=
      run_en_leaf_loop elay hrq hab hret harith hrem_pos hrem_eq rfl
        (Finset.Icc lo hi).card lo s2 bestRem0 bestX0 le_rfl (Int.le_add_one hlo_le_hi) hcard_eq
        hbest0 hpc2 hregs2 hst2 hcur2 hlo2 hhi2 hnz2 hsj2 hrem2 hxu2 hbr2 hbx2
    -- Bound (Icc lo hi).card ≤ S_pass.card + 4 ≤ exp(lam * u0) * 3 + 4
    let S_pass : Finset ℤ := (Finset.Icc lo hi).filter (fun t => 1 ≤ rem - fpTerm FP_P (D (a + 0)) sj t)
    have hcard4 : (Finset.Icc lo hi).card ≤ S_pass.card + 4 :=
      fp_card_Icc_le_pass_add_four hP_ge128 hDr_pos hrem_pos
    obtain ⟨u0, hu0_eq⟩ : ∃ x : ℝ, x = fpPadRem FP_P D a 1 rem / Rtop := ⟨_, rfl⟩
    have hu0_pos : 0 < u0 := by
      rw [hu0_eq]
      exact div_pos (lt_of_lt_of_le (Int.cast_pos.mpr hrem_pos) (fpPadRem_ge_rem (fun j hj => harith.hD_pos j (by omega)))) hRtop_pos'
    have hexp_ge1 : 1 ≤ Real.exp (lam * u0) := Real.one_le_exp (mul_nonneg hlam_pos.le hu0_pos.le)
    have hSpass_le : (S_pass.card : ℝ) ≤ Real.exp (lam * u0) * 3 := by
      have hstep : ∀ t ∈ S_pass,
          ((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop) ≤ u0 := by
        intro t ht
        have h1 : 0 < rem - fpTerm FP_P (D (a + 0)) sj t :=
          lt_of_lt_of_le Int.zero_lt_one (Finset.mem_filter.mp ht).2
        have htm := fp_term_lower_real (P := FP_P) (D_r := D (a + 0)) (sj := sj) (xr := t) hDr_pos
        rw [← hsh_eq, ← hP2R_eq] at htm
        have hpad : fpPadRem FP_P D a 1 rem = (rem : ℝ) + ((D (a + 0) : ℝ) / P2R + 1) := by
          unfold fpPadRem fpDelta; rw [Finset.sum_range_one, ← hP2R_eq]
        have hlt_pad : ((t : ℝ) + sh) ^ 2 * (D (a + 0) : ℝ) < fpPadRem FP_P D a 1 rem := by
          have hrem_gt : (fpTerm FP_P (D (a + 0)) sj t : ℝ) < (rem : ℝ) :=
            Int.cast_lt.mpr (sub_pos.mp h1)
          linarith only [htm, hpad, hrem_gt]
        rw [hu0_eq, mul_div_assoc', div_le_div_iff_of_pos_right hRtop_pos']; exact hlt_pad.le
      have hsum1 : (S_pass.card : ℝ) ≤ ∑ t ∈ S_pass,
          Real.exp (lam * (u0 - ((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop))) := by
        have hcard_sum : (S_pass.card : ℝ) = ∑ _t ∈ S_pass, (1 : ℝ) := by simp
        rw [hcard_sum]
        exact Finset.sum_le_sum fun t ht => Real.one_le_exp (mul_nonneg hlam_pos.le (sub_nonneg.mpr (hstep t ht)))
      have hsum2 : ∑ t ∈ S_pass,
            Real.exp (lam * (u0 - ((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop))) =
          Real.exp (lam * u0) * ∑ t ∈ S_pass,
            Real.exp (-(ch.c * ((D (a + 0) : ℝ) / (D a : ℝ))) * ((t : ℝ) + sh) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Real.exp_add]
        apply congrArg Real.exp
        have hlam_mul : lam * (((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop)) =
            ch.c * ((D (a + 0) : ℝ) / (D a : ℝ)) * ((t : ℝ) + sh) ^ 2 := by
          rw [hlam_eq]; field_simp [hRtop_pos'.ne', hDa_R.ne']
        linarith only [show lam * (u0 - ((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop)) =
          lam * u0 - lam * (((t : ℝ) + sh) ^ 2 * ((D (a + 0) : ℝ) / Rtop)) by ring, hlam_mul]
      have hth := finset_sum_exp_neg_sq_le_theta3 (a := ch.c * ((D (a + 0) : ℝ) / (D a : ℝ)))
        (mul_pos ch.hc_pos (div_pos hDr_R hDa_R)) sh S_pass
      have hth3 : theta3 (ch.c * ((D (a + 0) : ℝ) / (D a : ℝ))) ≤ 3 :=
        (ch.hfZ 0 hrq).trans hfZ0
      have hmul := mul_le_mul_of_nonneg_left (hth.trans hth3) (Real.exp_pos (lam * u0)).le
      linarith only [hsum1, hsum2, hmul]
    have htot_le : ((cyEnFresh (b - a) + ((Finset.Icc lo hi).card * cyEnTryLeaf (b - a) + cyEnTailUp) + cyEnEdgeStep : Nat) : ℝ) ≤
        fpChernoffWeight D a (b - a) ch 0 x_suf rem := by
      have hnode_ge : (cyEnFresh (b - a) + cyEnTailUp + 7 * cyEnTryLeaf (b - a) + cyEnEdgeStep : Nat) ≤ cyEnNode (b - a) :=
        le_max_right _ _
      have hnode_geR : ((cyEnFresh (b - a) + cyEnTailUp + 7 * cyEnTryLeaf (b - a) + cyEnEdgeStep : Nat) : ℝ) ≤ (cyEnNode (b - a) : ℝ) := by
        exact_mod_cast hnode_ge
      have hcard_R : ((Finset.Icc lo hi).card : ℝ) ≤ (S_pass.card : ℝ) + 4 := by exact_mod_cast hcard4
      have hleaf_nn : (0 : ℝ) ≤ (cyEnTryLeaf (b - a) : ℝ) := Nat.cast_nonneg _
      have h1 : ((cyEnFresh (b - a) + ((Finset.Icc lo hi).card * cyEnTryLeaf (b - a) + cyEnTailUp) + cyEnEdgeStep : Nat) : ℝ) ≤
          ((cyEnFresh (b - a) + cyEnTailUp + 7 * cyEnTryLeaf (b - a) + cyEnEdgeStep : Nat) : ℝ) * Real.exp (lam * u0) := by
        push_cast
        have hm1 : ((Finset.Icc lo hi).card : ℝ) * (cyEnTryLeaf (b - a) : ℝ) ≤ ((S_pass.card : ℝ) + 4) * (cyEnTryLeaf (b - a) : ℝ) :=
          mul_le_mul_of_nonneg_right hcard_R hleaf_nn
        have hm2 : (S_pass.card : ℝ) * (cyEnTryLeaf (b - a) : ℝ) ≤ (Real.exp (lam * u0) * 3) * (cyEnTryLeaf (b - a) : ℝ) :=
          mul_le_mul_of_nonneg_right hSpass_le hleaf_nn
        have hbase_nn : (0 : ℝ) ≤ (cyEnFresh (b - a) : ℝ) + (cyEnTailUp : ℝ) + 4 * (cyEnTryLeaf (b - a) : ℝ) + (cyEnEdgeStep : ℝ) := by positivity
        have hm3 : ((cyEnFresh (b - a) : ℝ) + (cyEnTailUp : ℝ) + 4 * (cyEnTryLeaf (b - a) : ℝ) + (cyEnEdgeStep : ℝ)) * 1 ≤
            ((cyEnFresh (b - a) : ℝ) + (cyEnTailUp : ℝ) + 4 * (cyEnTryLeaf (b - a) : ℝ) + (cyEnEdgeStep : ℝ)) * Real.exp (lam * u0) :=
          mul_le_mul_of_nonneg_left hexp_ge1 hbase_nn
        linarith only [hm1, hm2, hm3]
      have h2 : (cyEnNode (b - a) : ℝ) * Real.exp (lam * u0) ≤ fpChernoffWeight D a (b - a) ch 0 x_suf rem := by
        unfold fpChernoffWeight
        rw [← hRtop_eq, ← hlam_eq, ← hu0_eq]
        split_ifs
        · simp only [chernoffSR, mul_one]
          have hpos : 0 ≤ (cyEnNode (b - a) : ℝ) * Real.exp (lam * u0) :=
            mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
          linarith only [hpos]
        · simp only [chernoffHR, mul_one]; exact le_rfl
      have h3 : ((cyEnFresh (b - a) + cyEnTailUp + 7 * cyEnTryLeaf (b - a) + cyEnEdgeStep : Nat) : ℝ) * Real.exp (lam * u0) ≤
          (cyEnNode (b - a) : ℝ) * Real.exp (lam * u0) :=
        mul_le_mul_of_nonneg_right hnode_geR (Real.exp_pos _).le
      exact h1.trans (h3.trans h2)
    have hcy_le : cyEnFresh (b - a) + ((Finset.Icc lo hi).card * cyEnTryLeaf (b - a) + cyEnTailUp) ≤
        fpChernoffCost D a (b - a) ch 0 x_suf rem := by
      unfold fpChernoffCost
      exact Nat.le_sub_of_add_le (Nat.le_floor htot_le)
    refine ⟨sf, bRem1, bX1, (r_fr.thenDo r_lp).mono hcy_le hcy_le,
      hregsf, hmem2.trans hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, ?_⟩
    intro y hy_u hy_nz hy_tree
    have hterm_lt : fpTerm FP_P (D (a + 0)) sj (y 0) < rem := by
      have hrho_y : fpRho FP_P MU D a (b - a) y =
          fpTerm FP_P (D (a + 0)) sj (y 0) + fpTailRho FP_P MU D a 1 (b - a) x_suf := by
        unfold fpRho
        rw [fpTailRho_succ hrq, fpSj_congr_tail (fun u hu1 hu2 => hy_u u hu1 hu2),
            fpTailRho_congr (fun u hu1 hu2 => hy_u u (by omega) hu2)]
      linarith only [hrem_eq, hy_tree, hrho_y]
    have hiv := fp_interval_sound hP_ge128 hDr_pos hrem_pos hterm_lt
    exact hmin_lp y hy_u hiv.1 hiv.2 hy_nz hy_tree
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    intro hrq x_suf bestX0 rem bestRem0 s hrem_pos hrem_eq hbest0 hpc hregs hst hcur hnz hrem_mem hx_mem hbr_mem hbx_mem
    have hDr_pos : 0 < D (a + (j + 1)) := harith.hD_pos (j + 1) hrq
    have hDr_R : (0 : ℝ) < (D (a + (j + 1)) : ℝ) := Int.cast_pos.mpr hDr_pos
    let sj := fpSj MU a (j + 1) (b - a) x_suf
    obtain ⟨sh, hsh_eq⟩ : ∃ x : ℝ, x = (sj : ℝ) / (2 : ℝ) ^ FP_P := ⟨_, rfl⟩
    let lo := fpLo FP_P (D (a + (j + 1))) rem sj
    let hi := fpHi FP_P (D (a + (j + 1))) rem sj
    obtain ⟨s2, r_fr, hpc2, hregs2, hmem2, hst2, hcur2, hlo2, hhi2, hnz2, hsj2, hrem2, hxu2, hbr2, hbx2⟩ :=
      run_en_fresh_pair elay hrq hab harith hrem_pos hrem_eq hpc hregs hst hcur hnz hrem_mem hx_mem hbr_mem hbx_mem
    have hlo_le_hi : lo ≤ hi := fpLo_le_fpHi (P := FP_P) (D_r := D (a + (j + 1))) (rem := rem) (sj := sj)
    have hcard_eq : (hi + 1 - lo).toNat = (Finset.Icc lo hi).card := by rw [Int.card_Icc]
    let childCost : (Nat → Int) → Int → Nat := fun x_c remc => fpChernoffCost D a (b - a) ch j x_c remc
    obtain ⟨sf, bRem1, bX1, r_lp, hregsf, hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, hmin_lp⟩ :=
      run_en_int_loop_gen elay childCost hrq hab hret harith hrem_pos hrem_eq rfl
        (ih_dfs j (Nat.lt_succ_self j) (by omega))
        (Finset.Icc lo hi).card lo s2 bestRem0 bestX0 le_rfl (Int.le_add_one hlo_le_hi) hcard_eq
        hbest0 hpc2 hregs2 hst2 hcur2 hlo2 hhi2 hnz2 hsj2 hrem2 hxu2 hbr2 hbx2
    let S_pass : Finset ℤ := (Finset.Icc lo hi).filter (fun t => 1 ≤ rem - fpTerm FP_P (D (a + (j + 1))) sj t)
    have hcard4 : (Finset.Icc lo hi).card ≤ S_pass.card + 4 :=
      fp_card_Icc_le_pass_add_four hP_ge128 hDr_pos hrem_pos
    obtain ⟨u_hi, huhi_eq⟩ : ∃ x : ℝ, x = fpPadRem FP_P D a (j + 2) rem / Rtop := ⟨_, rfl⟩
    have hu_pos : 0 < u_hi := by
      rw [huhi_eq]
      exact div_pos (lt_of_lt_of_le (Int.cast_pos.mpr hrem_pos) (fpPadRem_ge_rem (fun l hl => harith.hD_pos l (by omega)))) hRtop_pos'
    have hexp_ge1 : 1 ≤ Real.exp (lam * u_hi) := Real.one_le_exp (mul_nonneg hlam_pos.le hu_pos.le)
    -- Split sum of intIterCostGen into failing tries (≤ 4) + passing edges (cyEnEdgeStep + childCost)
    have hsum_split : ∑ t ∈ Finset.Icc lo hi, intIterCostGen D a j childCost x_suf sj rem t =
        (Finset.Icc lo hi).card * cyEnTryFailCost +
          ∑ t ∈ S_pass, (cyEnTryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
            (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) := by
      unfold intIterCostGen
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_filter]
    have hsum_le_edge :
        cyEnFresh (b - a) + ((∑ t ∈ Finset.Icc lo hi, intIterCostGen D a j childCost x_suf sj rem t) + cyEnTailUp) + cyEnEdgeStep ≤
        cyEnNode (b - a) + ∑ t ∈ S_pass, (cyEnEdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
          (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) := by
      rw [hsum_split]
      have hcard_mul : (Finset.Icc lo hi).card * cyEnTryFailCost ≤ S_pass.card * cyEnTryFailCost + 4 * cyEnTryFailCost := by
        have := Nat.mul_le_mul_right cyEnTryFailCost hcard4; rwa [Nat.add_mul] at this
      have hsum_edge : ∑ t ∈ S_pass, (cyEnEdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
            (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) =
          S_pass.card * cyEnTryFailCost +
            ∑ t ∈ S_pass, (cyEnTryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) := by
        unfold cyEnEdgeStep
        have hrew : ∀ t ∈ S_pass, cyEnTryFailCost + cyEnTryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
            (rem - fpTerm FP_P (D (a + (j + 1))) sj t) =
            cyEnTryFailCost + (cyEnTryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) := fun _ _ => Nat.add_assoc _ _ _
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have hnode_ge : cyEnFresh (b - a) + cyEnTailUp + 4 * cyEnTryFailCost + cyEnEdgeStep ≤ cyEnNode (b - a) := le_max_left _ _
      have hsum_all := Nat.add_le_add_right hcard_mul (∑ t ∈ S_pass, (cyEnTryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
        (rem - fpTerm FP_P (D (a + (j + 1))) sj t)))
      calc cyEnFresh (b - a) + ((Finset.Icc lo hi).card * cyEnTryFailCost +
              ∑ t ∈ S_pass, (cyEnTryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
                (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) + cyEnTailUp) + cyEnEdgeStep
          ≤ cyEnFresh (b - a) + (S_pass.card * cyEnTryFailCost + 4 * cyEnTryFailCost +
              ∑ t ∈ S_pass, (cyEnTryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
                (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) + cyEnTailUp) + cyEnEdgeStep := by
            have := Nat.add_le_add_right hsum_all cyEnTailUp
            have := Nat.add_le_add_left this (cyEnFresh (b - a))
            exact Nat.add_le_add_right this cyEnEdgeStep
        _ = (cyEnFresh (b - a) + cyEnTailUp + 4 * cyEnTryFailCost + cyEnEdgeStep) +
              (S_pass.card * cyEnTryFailCost +
                ∑ t ∈ S_pass, (cyEnTryInt + childCost (fun u => if u = j + 1 then t else x_suf u)
                  (rem - fpTerm FP_P (D (a + (j + 1))) sj t))) := by ring
        _ ≤ cyEnNode (b - a) + ∑ t ∈ S_pass, (cyEnEdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) := by
            rw [← hsum_edge]; exact Nat.add_le_add_right hnode_ge _
    -- Step bound for each t ∈ S_pass
    have hchild_u : ∀ t ∈ S_pass,
        let rem' := rem - fpTerm FP_P (D (a + (j + 1))) sj t
        0 < rem' ∧
        lam * (fpPadRem FP_P D a (j + 1) rem' / Rtop) ≤
          lam * u_hi - (ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * ((t : ℝ) + sh) ^ 2 := by
      intro t ht
      have hrem'_pos : 0 < rem - fpTerm FP_P (D (a + (j + 1))) sj t :=
        lt_of_lt_of_le Int.zero_lt_one (Finset.mem_filter.mp ht).2
      have hst := fpPadRem_u_step (P := FP_P) (D := D) (a := a) (r := j + 1) (q := b - a)
        (rem := rem) (sj := sj) (xr := t) hRtop hDr_pos (fun l hl => harith.hD_pos l (by omega)) hrem'_pos
      refine ⟨hrem'_pos, ?_⟩
      have hst2 := hst.2.2
      rw [← hsh_eq, ← hRtop_eq, ← huhi_eq] at hst2
      have hmul := mul_le_mul_of_nonneg_left hst2 hlam_pos.le
      have halg : lam * (u_hi - ((t : ℝ) - -sh) ^ 2 /
            (Real.sqrt (Rtop / (D (a + (j + 1)) : ℝ))) ^ 2) =
          lam * u_hi - (ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * ((t : ℝ) + sh) ^ 2 := by
        rw [Real.sq_sqrt (div_nonneg hRtop_pos'.le hDr_R.le)]
        have hlam_term : lam * (((t : ℝ) - -sh) ^ 2 / (Rtop / (D (a + (j + 1)) : ℝ))) =
            ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ)) * ((t : ℝ) + sh) ^ 2 := by
          rw [hlam_eq]; field_simp [hRtop_pos'.ne', hDr_R.ne', hDa_R.ne']; ring
        linarith only [show lam * (u_hi - ((t : ℝ) - -sh) ^ 2 / (Rtop / (D (a + (j + 1)) : ℝ))) =
          lam * u_hi - lam * (((t : ℝ) - -sh) ^ 2 / (Rtop / (D (a + (j + 1)) : ℝ))) by ring, hlam_term]
      linarith only [hmul, halg]
    have hweight_tot : ((cyEnNode (b - a) + ∑ t ∈ S_pass, (cyEnEdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
          (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) : Nat) : ℝ) ≤
        fpChernoffWeight D a (b - a) ch (j + 1) x_suf rem := by
      have hsum_real : ((∑ t ∈ S_pass, (cyEnEdgeStep + childCost (fun u => if u = j + 1 then t else x_suf u)
            (rem - fpTerm FP_P (D (a + (j + 1))) sj t)) : Nat) : ℝ) ≤
          ∑ t ∈ S_pass, fpChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
            (rem - fpTerm FP_P (D (a + (j + 1))) sj t) := by
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun t ht => ?_
        dsimp only [childCost]
        exact fpChernoffCost_add_edge_le (ch := ch) harith.hD_pos hRtop (by omega) (hchild_u t ht).1
      rw [Nat.cast_add]
      by_cases hzero : ∀ u, j + 1 < u → u < b - a → x_suf u = 0
      · -- All-zero suffix above j + 1: sj = 0! Split t = 0 (stays all-zero -> 2*S(j)) vs t ≠ 0 (-> H(j+1))!
        have hsj0 : sj = 0 := by
          dsimp only [sj]; unfold fpSj
          exact Finset.sum_eq_zero fun t ht => by
            rw [Finset.mem_Ico] at ht; rw [hzero t (by omega) ht.2, zero_mul]
        have hsh0 : sh = 0 := by rw [hsh_eq, hsj0]; simp
        have hsum_split0 :
            ∑ t ∈ S_pass, fpChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_P (D (a + (j + 1))) sj t) ≤
            2 * (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffSR ch.fZ ch.fP j +
            (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) * (2 * ch.fP (j + 1)) := by
          have h0_term : ∀ t ∈ S_pass, t = 0 →
              fpChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
                (rem - fpTerm FP_P (D (a + (j + 1))) sj t) ≤
              2 * (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffSR ch.fZ ch.fP j := by
            intro t ht ht0; subst ht0
            have hall0 : ∀ u, j < u → u < b - a → (if u = j + 1 then (0 : Int) else x_suf u) = 0 := fun u hu1 hu2 => by
              split_ifs with heq
              · rfl
              · exact hzero u (by omega) hu2
            unfold fpChernoffWeight; rw [ite_eq_left hall0, ← hRtop_eq, ← hlam_eq]
            have hu_le : lam * (fpPadRem FP_P D a (j + 1) (rem - fpTerm FP_P (D (a + (j + 1))) sj 0) / Rtop) ≤ lam * u_hi := by
              have h1 := (hchild_u 0 ht).2
              rw [hsh0, Int.cast_zero, zero_add, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at h1
              exact h1
            have hexp_le := Real.exp_le_exp.mpr hu_le
            have hS_nn : 0 ≤ chernoffSR ch.fZ ch.fP j := le_trans zero_le_one (chernoffSR_ge_one ch.fZ ch.fP ch.hfZ_nn ch.hfP_nn j)
            have hN_nn : (0 : ℝ) ≤ (cyEnNode (b - a) : ℝ) := Nat.cast_nonneg _
            have hm1 := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hN_nn)
            exact mul_le_mul_of_nonneg_right hm1 hS_nn
          have hnz_term : ∀ t ∈ S_pass.erase 0,
              fpChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
                (rem - fpTerm FP_P (D (a + (j + 1))) sj t) ≤
              (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) *
                Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * (t : ℝ) ^ 2) := by
            intro t ht
            have ht_ne : t ≠ 0 := (Finset.mem_erase.mp ht).1
            have ht_in : t ∈ S_pass := (Finset.mem_erase.mp ht).2
            have hnot0 : ¬∀ u, j < u → u < b - a → (if u = j + 1 then t else x_suf u) = 0 := fun h => by
              have := h (j + 1) (Nat.lt_succ_self j) hrq; simp [ht_ne] at this
            unfold fpChernoffWeight; rw [ite_eq_right hnot0, ← hRtop_eq, ← hlam_eq]
            have h1 := (hchild_u t ht_in).2
            rw [hsh0, add_zero] at h1
            have hexp_le := Real.exp_le_exp.mpr h1
            rw [Real.exp_sub, div_eq_mul_inv (Real.exp (lam * u_hi)), ← Real.exp_neg] at hexp_le
            have hH_nn : 0 ≤ chernoffHR ch.fZ (j + 1) := le_trans zero_le_one (chernoffHR_ge_one ch.fZ ch.hfZ_nn (j + 1))
            have hN_nn : (0 : ℝ) ≤ (cyEnNode (b - a) : ℝ) := Nat.cast_nonneg _
            have hmul := mul_le_mul_of_nonneg_left hexp_le hN_nn
            have hmul2 := mul_le_mul_of_nonneg_right hmul hH_nn
            have hrew : (cyEnNode (b - a) : ℝ) * (Real.exp (lam * u_hi) *
                  Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ)) * (t : ℝ) ^ 2))) *
                  chernoffHR ch.fZ (j + 1) =
                (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) *
                  Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * (t : ℝ) ^ 2) := by
              rw [show -(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ)) * (t : ℝ) ^ 2) =
                    -(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * (t : ℝ) ^ 2 by ring]
              ring
            linarith only [hmul2, hrew]
          have hnz_sum : ∑ t ∈ S_pass.erase 0,
              fpChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
                (rem - fpTerm FP_P (D (a + (j + 1))) sj t) ≤
              (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) * (2 * ch.fP (j + 1)) := by
            have h1 := Finset.sum_le_sum hnz_term
            rw [← Finset.mul_sum] at h1
            have h2 := finset_sum_ne_zero_exp_neg_sq_le_two_fP (mul_pos ch.hc_pos (div_pos hDr_R hDa_R)) S_pass
            have h3 : theta3 (ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) - 1 ≤ 2 * ch.fP (j + 1) := by
              have := ch.hfP (j + 1) hrq; linarith only [this]
            have hfac_nn : 0 ≤ (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
                (le_trans zero_le_one (chernoffHR_ge_one ch.fZ ch.hfZ_nn (j + 1)))
            exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hfac_nn)
          by_cases h0m : (0 : ℤ) ∈ S_pass
          · rw [← Finset.add_sum_erase _ _ h0m]
            linarith only [h0_term 0 h0m rfl, hnz_sum]
          · rw [← Finset.erase_eq_of_notMem h0m]
            have hS_nn : 0 ≤ 2 * (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffSR ch.fZ ch.fP j :=
              mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.exp_pos _).le)
                (le_trans zero_le_one (chernoffSR_ge_one ch.fZ ch.fP ch.hfZ_nn ch.hfP_nn j))
            linarith only [hnz_sum, hS_nn]
        unfold fpChernoffWeight; rw [ite_eq_left hzero, ← hRtop_eq, ← hlam_eq, ← huhi_eq]
        simp only [chernoffSR]
        have hN_nn : (0 : ℝ) ≤ (cyEnNode (b - a) : ℝ) := Nat.cast_nonneg _
        have hm1 : (cyEnNode (b - a) : ℝ) * 1 ≤ (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) :=
          mul_le_mul_of_nonneg_left hexp_ge1 hN_nn
        have hrew : 2 * (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) *
              (1 + chernoffSR ch.fZ ch.fP j + ch.fP (j + 1) * chernoffHR ch.fZ (j + 1)) =
            2 * ((cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi)) +
            2 * (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffSR ch.fZ ch.fP j +
            (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) * (2 * ch.fP (j + 1)) := by ring
        linarith only [hsum_real, hsum_split0, hm1, hN_nn, hrew]
      · -- Nonzero suffix above j + 1: every child stays nonzero -> H(j + 1) -> H(j + 2)!
        have hnz_all : ∀ t ∈ S_pass,
            fpChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_P (D (a + (j + 1))) sj t) ≤
            (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) *
              Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * ((t : ℝ) + sh) ^ 2) := by
          intro t ht
          have hnot0 : ¬∀ u, j < u → u < b - a → (if u = j + 1 then t else x_suf u) = 0 := fun h => by
            apply hzero; intro u hu1 hu2
            have := h u (by omega) hu2; simp [show u ≠ j + 1 by omega] at this; exact this
          unfold fpChernoffWeight; rw [ite_eq_right hnot0, ← hRtop_eq, ← hlam_eq]
          have h1 := (hchild_u t ht).2
          have hexp_le := Real.exp_le_exp.mpr h1
          rw [Real.exp_sub, div_eq_mul_inv (Real.exp (lam * u_hi)), ← Real.exp_neg] at hexp_le
          have hH_nn : 0 ≤ chernoffHR ch.fZ (j + 1) := le_trans zero_le_one (chernoffHR_ge_one ch.fZ ch.hfZ_nn (j + 1))
          have hN_nn : (0 : ℝ) ≤ (cyEnNode (b - a) : ℝ) := Nat.cast_nonneg _
          have hmul := mul_le_mul_of_nonneg_left hexp_le hN_nn
          have hmul2 := mul_le_mul_of_nonneg_right hmul hH_nn
          have hrew : (cyEnNode (b - a) : ℝ) * (Real.exp (lam * u_hi) *
                Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ)) * ((t : ℝ) + sh) ^ 2))) *
                chernoffHR ch.fZ (j + 1) =
              (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) *
                Real.exp (-(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * ((t : ℝ) + sh) ^ 2) := by
            rw [show -(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ)) * ((t : ℝ) + sh) ^ 2) =
                  -(ch.c * ((D (a + (j + 1)) : ℝ) / (D a : ℝ))) * ((t : ℝ) + sh) ^ 2 by ring]
            ring
          linarith only [hmul2, hrew]
        have hsum_nz : ∑ t ∈ S_pass,
            fpChernoffWeight D a (b - a) ch j (fun u => if u = j + 1 then t else x_suf u)
              (rem - fpTerm FP_P (D (a + (j + 1))) sj t) ≤
            (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) * ch.fZ (j + 1) := by
          have h1 := Finset.sum_le_sum hnz_all
          rw [← Finset.mul_sum] at h1
          have h2 := finset_sum_exp_neg_sq_le_theta3 (mul_pos ch.hc_pos (div_pos hDr_R hDa_R))
            sh S_pass
          have h3 := ch.hfZ (j + 1) hrq
          have hfac_nn : 0 ≤ (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
              (le_trans zero_le_one (chernoffHR_ge_one ch.fZ ch.hfZ_nn (j + 1)))
          exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hfac_nn)
        unfold fpChernoffWeight; rw [ite_eq_right hzero, ← hRtop_eq, ← hlam_eq, ← huhi_eq]
        simp only [chernoffHR]
        have hN_nn : (0 : ℝ) ≤ (cyEnNode (b - a) : ℝ) := Nat.cast_nonneg _
        have hm1 : (cyEnNode (b - a) : ℝ) * 1 ≤ (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) :=
          mul_le_mul_of_nonneg_left hexp_ge1 hN_nn
        have hrew : (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) * (1 + ch.fZ (j + 1) * chernoffHR ch.fZ (j + 1)) =
            (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) +
            (cyEnNode (b - a) : ℝ) * Real.exp (lam * u_hi) * chernoffHR ch.fZ (j + 1) * ch.fZ (j + 1) := by ring
        linarith only [hsum_real, hsum_nz, hm1, hrew]
    have hcy_le : cyEnFresh (b - a) + ((∑ t ∈ Finset.Icc lo hi, intIterCostGen D a j childCost x_suf sj rem t) + cyEnTailUp) ≤
        fpChernoffCost D a (b - a) ch (j + 1) x_suf rem := by
      unfold fpChernoffCost
      exact Nat.le_sub_of_add_le (le_trans hsum_le_edge (Nat.le_floor hweight_tot))
    refine ⟨sf, bRem1, bX1, (r_fr.thenDo r_lp).mono hcy_le hcy_le,
      hregsf, hmem2.trans hmem_lp, hlt_f, heq_f, hbrf, hbxf, hbInv1, hble1, ?_⟩
    intro y hy_u hy_nz hy_tree
    have hterm_lt : fpTerm FP_P (D (a + (j + 1))) sj (y (j + 1)) < rem := by
      have htail_le := fpTailRho_le_fpRho (P := FP_P) (MU := MU) (D := D) (a := a) (s := j + 1) (q := b - a) (x := y) harith.hD_pos
      have htail_y : fpTailRho FP_P MU D a (j + 1) (b - a) y =
          fpTerm FP_P (D (a + (j + 1))) sj (y (j + 1)) + fpTailRho FP_P MU D a (j + 2) (b - a) x_suf := by
        rw [fpTailRho_succ hrq, fpSj_congr_tail (fun u hu1 hu2 => hy_u u hu1 hu2),
            fpTailRho_congr (fun u hu1 hu2 => hy_u u (by omega) hu2)]
      linarith only [hrem_eq, hy_tree, htail_le, htail_y]
    have hiv := fp_interval_sound hP_ge128 hDr_pos hrem_pos hterm_lt
    exact hmin_lp y hy_u hiv.1 hiv.2 hy_nz hy_tree

/-- **Master Chernoff-Bounded `fp_enum_block` Theorem (`1321..1821`):**
Runs `fp_enum_block` in at most `cyEnChernoff (b - a) ch.nodeUB` cycles (saving `~10^15×`
over naive ellipsoid bounds at `q = 96`), returning the exact global fixed-point minimizer `bestX`
AND certifying `getS sf elay.bestRemAddr FP_L_W = fpRho FP_P MU D a (b - a) bestX` live! -/
theorem run_fp_enum_block_chernoff {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (MU : Nat → Nat → Int) (D : Nat → Int)
    {a b ret : Nat} {aBound : Nat → Nat} {s : State}
    (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (harith : FPEnumArithOk MU D a b aBound)
    (ch : ChernoffProfile (b - a) (fun j => (D (a + j) : ℝ) / (D a : ℝ)))
    (hc55 : ch.c ≤ 55) (hfZ0 : ch.fZ 0 ≤ 3)
    (hRtop_le : fpRTop FP_P D a (b - a) ≤ (1002 / 1000 : ℝ) * (D a : ℝ))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_block))
    (hregs : FPRegs elay.toFPLayout s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hD_mem : ∀ j < b - a, getS s (elay.dAddr (a + j)) FP_L_W = D (a + j))
    (hMU_mem : ∀ i j, i < b - a → j < i → getS s (elay.muAddr (a + i) (a + j)) FP_L_MU = MU (a + i) (a + j)) :
    ∃ (sf : State) (bestX : Nat → Int),
      GuardedRunsLe regions s sf (cyEnChernoff (b - a) ch.nodeUB) (cyEnChernoff (b - a) ch.nodeUB) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (EnumAllMod elay) ∧
      EnumPtrs elay a b sf ∧
      getS sf elay.bestRemAddr FP_L_W = fpRho FP_P MU D a (b - a) bestX ∧
      (∀ t < b - a, rdW sf (elay.bestXAddr t) = BitVec.ofInt 64 (bestX t)) ∧
      (∃ t < b - a, bestX t ≠ 0) ∧
      (∀ y : Nat → Int, (∃ t < b - a, y t ≠ 0) →
        fpRho FP_P MU D a (b - a) bestX ≤ fpRho FP_P MU D a (b - a) y) := by
  have hq_pos := harith.hq_pos
  have hq_le := harith.hq_le
  have hDa_pos : 0 < D a := by simpa using harith.hD_pos 0 hq_pos
  have hDa_R : (0 : ℝ) < (D a : ℝ) := Int.cast_pos.mpr hDa_pos
  have hrem0_pos : 0 < fpRem0 (D a) := lt_trans hDa_pos (fpRem0_gt hDa_pos)
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, hptrs1, hra1, hrem0_1, hbr_1, hremq_1, hcur_1, hnz_1, hbx_1⟩ :=
    run_en_init elay hq_pos hab hq_le harith.hmax_lt harith.hLW4 harith.hLW_lt hret
      hDa_pos harith.hDa_mul1001_lt harith.hrem0_lt hpc hregs hra hx10 hx11 htone (by simpa using hD_mem 0 hq_pos)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hst1 : EnumStatic elay MU D a b ret s1 := {
    hptrs := hptrs1
    hra := hra1
    htone := by
      have hok : BufOk regions (elay.slot 20) FP_L_W true := by simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
      rw [hmem1.getS_eq hok.lt_pow64 (fun w hw h => by
        unfold EnumAllMod EnumScratchMod InRange at h
        simp only [FPLayout.slot, FPLayout.tb] at h hge_eb
        rcases h with (h|h|h|h)|h|h <;> omega), htone]
    hrem0 := hrem0_1
    hD := fun j hj => by
      have hok := elay.dAddr_ok (j := a + j) (by omega)
      have hge_d : elay.slot 20 + 8 * FP_L_W ≤ elay.dBase := by
        simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
      have hlt_eb : elay.dAddr (a + j) + 8 * FP_L_W ≤ elay.eb := by
        have h1 : (a + j) * (8 * FP_L_W) + 8 * FP_L_W ≤ k * (8 * FP_L_W) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
          FPLayout.dAddr]; omega
      rw [hmem1.getS_eq hok.lt_pow64 (fun w hw h => by
        unfold EnumAllMod EnumScratchMod InRange at h
        simp only [FPLayout.dAddr, FPLayout.slot, FPLayout.tb] at h hge_d hlt_eb
        rcases h with (h|h|h|h)|h|h <;> omega), hD_mem j hj]
    hMU := fun i j hi hij => by
      have hok := elay.muAddr_ok (a := a + i) (b := a + j) (by omega) (by omega)
      have hge_mu : elay.slot 20 + 8 * FP_L_W ≤ elay.muBase := by
        simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
          FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
      have hlt_eb : ∀ w < FP_L_MU, elay.muAddr (a + i) (a + j) + 8 * w < elay.eb := fun w hw => by
        have hm_lt := elay.muTriIdx_lt (a := a + i) (b := a + j) (by omega) (by omega)
        have h1 : elay.muTriIdx (a + i) (a + j) * FP_L_MU + w < (k * (k - 1) / 2) * FP_L_MU := by
          have := Nat.mul_le_mul_right FP_L_MU hm_lt; rw [Nat.succ_mul] at this; omega
        have h2 : elay.muTriIdx (a + i) (a + j) * (8 * FP_L_MU) + 8 * w < (k * (k - 1) / 2) * (8 * FP_L_MU) := by
          have := Nat.mul_le_mul_left 8 h1; linarith
        simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muAddr]; linarith
      rw [hmem1.getS_eq hok.lt_pow64 (fun w hw h => by
        have hlt := hlt_eb w hw
        unfold EnumAllMod EnumScratchMod InRange at h
        simp only [FPLayout.muAddr, FPLayout.slot, FPLayout.tb] at h hge_mu hlt
        rcases h with (h|h|h|h)|h|h <;> omega), hMU_mem i j hi hij]
  }
  have hsub1 : b - a - 1 + 1 = b - a := by omega
  obtain ⟨sf, bestRem1, bestX1, r2, hregsf, hmem2, _, heq_f, hbrf, hbxf, hbInv1, _, hmin1⟩ :=
    run_en_dfs_chernoff elay MU D hab hret harith ch hfZ0 (b - a - 1) (by omega)
      (fun _ => 0) (fun t => if t = 0 then 1 else 0) (fpRem0 (D a)) (fpRem0 (D a)) s1
      hrem0_pos (by rw [hsub1, fpTailRho_self, sub_zero])
      ⟨hrem0_pos.le, le_rfl, fun hlt => (lt_irrefl _ hlt).elim⟩
      hpc1 hregs1 hst1 hcur_1
      (by simpa only [show ¬∃ t, b - a - 1 < t ∧ t < b - a ∧ (0 : Int) ≠ 0 by intro ⟨t, h1, h2, _⟩; omega, ↓reduceIte] using hnz_1)
      (by simpa only [hsub1] using hremq_1)
      (fun u hu1 hu2 => by omega) hbr_1 hbx_1
  have he0_tree : fpRho FP_P MU D a (b - a) (fun t => if t = 0 then 1 else 0) < fpRem0 (D a) :=
    (fp_e0_in_tree (P := FP_P) (MU := MU) (D := D) (a := a) (q := b - a) hq_pos hDa_pos).2
  have hbest_lt : bestRem1 < fpRem0 (D a) :=
    lt_of_le_of_lt (hmin1 (fun t => if t = 0 then 1 else 0) (fun u hu1 hu2 => by omega)
      ⟨0, hq_pos, by simp⟩ he0_tree) he0_tree
  obtain ⟨hbest_nz, hbest_eq⟩ := hbInv1.2.2 hbest_lt
  have hmem_all : MemExcept s sf (EnumAllMod elay) :=
    hmem1.trans (hmem2.mono fun _ h => enumDfsMod_to_all elay (by omega) h)
  have hptrs_f : EnumPtrs elay a b sf := enumPtrs_of_dfsMod (by omega) hptrs1 hmem2
  -- Bound fpChernoffCost at root (r = q - 1, x_suf = 0, rem = fpRem0 (D a)) by (9 * cyEnNode q * ch.nodeUB + 3) / 4
  have hroot_le : fpChernoffCost D a (b - a) ch (b - a - 1) (fun _ => 0) (fpRem0 (D a)) ≤
      (9 * cyEnNode (b - a) * ch.nodeUB + 3) / 4 := by
    unfold fpChernoffCost
    have hu_eq : fpPadRem FP_P D a (b - a - 1 + 1) (fpRem0 (D a)) / fpRTop FP_P D a (b - a) = 1 := by
      rw [hsub1]; unfold fpRTop; exact div_self harith.hRtop_pos.ne'
    have hlam_le : ch.c * (fpRTop FP_P D a (b - a) / (D a : ℝ)) ≤ ch.c + 11 / 100 := by
      have hrat : fpRTop FP_P D a (b - a) / (D a : ℝ) ≤ 1002 / 1000 := (div_le_iff₀ hDa_R).mpr hRtop_le
      have hmul := mul_le_mul_of_nonneg_left hrat ch.hc_pos.le
      linarith only [hmul, hc55]
    have hexp_le : Real.exp (ch.c * (fpRTop FP_P D a (b - a) / (D a : ℝ)) * 1) ≤ (9 / 8 : ℝ) * Real.exp ch.c := by
      rw [mul_one]
      calc Real.exp (ch.c * (fpRTop FP_P D a (b - a) / (D a : ℝ)))
          ≤ Real.exp (ch.c + 11 / 100) := Real.exp_le_exp.mpr hlam_le
        _ = Real.exp ch.c * Real.exp (11 / 100) := Real.exp_add _ _
        _ ≤ Real.exp ch.c * (9 / 8) := mul_le_mul_of_nonneg_left exp_eleven_hundredths_le (Real.exp_pos _).le
        _ = (9 / 8) * Real.exp ch.c := mul_comm _ _
    have hw_le : fpChernoffWeight D a (b - a) ch (b - a - 1) (fun _ => 0) (fpRem0 (D a)) ≤
        ((9 * cyEnNode (b - a) * ch.nodeUB : Nat) : ℝ) / 4 := by
      unfold fpChernoffWeight
      rw [ite_eq_left (fun _ _ _ => rfl), hu_eq]
      have hS_nn : 0 ≤ chernoffSR ch.fZ ch.fP (b - a - 1) :=
        le_trans zero_le_one (chernoffSR_ge_one ch.fZ ch.fP ch.hfZ_nn ch.hfP_nn _)
      have hN_nn : (0 : ℝ) ≤ (cyEnNode (b - a) : ℝ) := Nat.cast_nonneg _
      have h1 : 2 * (cyEnNode (b - a) : ℝ) * Real.exp (ch.c * (fpRTop FP_P D a (b - a) / (D a : ℝ)) * 1) *
            chernoffSR ch.fZ ch.fP (b - a - 1) ≤
          2 * (cyEnNode (b - a) : ℝ) * ((9 / 8 : ℝ) * Real.exp ch.c) * chernoffSR ch.fZ ch.fP (b - a - 1) := by
        have hm1 := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hN_nn)
        exact mul_le_mul_of_nonneg_right hm1 hS_nn
      have h2 : 2 * (cyEnNode (b - a) : ℝ) * ((9 / 8 : ℝ) * Real.exp ch.c) * chernoffSR ch.fZ ch.fP (b - a - 1) =
          (9 / 4 : ℝ) * (cyEnNode (b - a) : ℝ) * (Real.exp ch.c * chernoffSR ch.fZ ch.fP (b - a - 1)) := by ring
      have h3 : (9 / 4 : ℝ) * (cyEnNode (b - a) : ℝ) * (Real.exp ch.c * chernoffSR ch.fZ ch.fP (b - a - 1)) ≤
          (9 / 4 : ℝ) * (cyEnNode (b - a) : ℝ) * (ch.nodeUB : ℝ) :=
        mul_le_mul_of_nonneg_left ch.hnodeUB (by positivity)
      have h4 : (9 / 4 : ℝ) * (cyEnNode (b - a) : ℝ) * (ch.nodeUB : ℝ) =
          ((9 * cyEnNode (b - a) * ch.nodeUB : Nat) : ℝ) / 4 := by push_cast; ring
      linarith only [h1, h2, h3, h4]
    have hfl_le : Nat.floor (fpChernoffWeight D a (b - a) ch (b - a - 1) (fun _ => 0) (fpRem0 (D a))) ≤
        (9 * cyEnNode (b - a) * ch.nodeUB + 3) / 4 := by
      have hdiv : ((9 * cyEnNode (b - a) * ch.nodeUB : Nat) : ℝ) / 4 ≤
          (((9 * cyEnNode (b - a) * ch.nodeUB + 3) / 4 : Nat) : ℝ) := by
        have hN : 9 * cyEnNode (b - a) * ch.nodeUB ≤ 4 * ((9 * cyEnNode (b - a) * ch.nodeUB + 3) / 4) := by omega
        have hR : ((9 * cyEnNode (b - a) * ch.nodeUB : Nat) : ℝ) ≤
            4 * (((9 * cyEnNode (b - a) * ch.nodeUB + 3) / 4 : Nat) : ℝ) := by exact_mod_cast hN
        linarith only [hR]
      exact Nat.floor_le_of_le (hw_le.trans hdiv)
    exact Nat.sub_le_of_le_add (le_trans hfl_le (Nat.le_add_right _ _))
  have hcy_all : cyEnInit (b - a) + fpChernoffCost D a (b - a) ch (b - a - 1) (fun _ => 0) (fpRem0 (D a)) ≤
      cyEnChernoff (b - a) ch.nodeUB := by
    unfold cyEnChernoff; exact Nat.add_le_add_left hroot_le _
  refine ⟨sf, bestX1, (r1.thenDo r2).mono hcy_all hcy_all, heq_f hsub1, hregsf, hmem_all, hptrs_f,
    hbrf.trans hbest_eq.symm, hbxf, hbest_nz, ?_⟩
  intro y hy_nz
  rw [hbest_eq]
  by_cases hlt : fpRho FP_P MU D a (b - a) y < fpRem0 (D a)
  · exact hmin1 y (fun u hu1 hu2 => by omega) hy_nz hlt
  · exact le_trans hbInv1.2.1 (not_lt.mp hlt)

end HermiteSVP.Gen
