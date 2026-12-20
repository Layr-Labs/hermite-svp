import Submission.BkzMath.Blichfeldt
import Submission.BkzMath.CohnElkiesData1
import Submission.BkzMath.CohnElkiesData2
import Submission.BkzMath.CohnElkiesData3
import Submission.BkzMath.CohnElkiesData4

/-!
# Cohn–Elkies (2003) Exact Finite-Tour Gauss–Seidel BKZ Approximation Bounds

Combines the 48 formally verified pure-integer SOS Cohn–Elkies certificates (`d = 2..49`)
with the exact `2^24`-scaled finite-tour Gauss–Seidel vector recurrence (`gsIterList`),
yielding `bkzRunRel_hermiteShortVector_ce_gs_vec` for `β ≤ 49`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

namespace HermiteSVP.Bkz

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesData

def gammaBarCENum : Nat → Nat
  | 1 => 100000
  | 2 => 115758 | 3 => 130605 | 4 => 145078 | 5 => 159228 | 6 => 173085 | 7 => 186721
  | 8 => 200155 | 9 => 213423 | 10 => 226548 | 11 => 239456 | 12 => 252314 | 13 => 265073
  | 14 => 277750 | 15 => 290346 | 16 => 302870 | 17 => 315335 | 18 => 327745 | 19 => 339822
  | 20 => 352077 | 21 => 364288 | 22 => 376472 | 23 => 388609 | 24 => 400727 | 25 => 412810
  | 26 => 424867 | 27 => 436905 | 28 => 448924 | 29 => 460259 | 30 => 472236 | 31 => 484057
  | 32 => 495926 | 33 => 507789 | 34 => 519640 | 35 => 531594 | 36 => 543419 | 37 => 555121
  | 38 => 566944 | 39 => 578702 | 40 => 590095 | 41 => 602837 | 42 => 613538 | 43 => 626106
  | 44 => 637035 | 45 => 649504 | 46 => 661118 | 47 => 672248 | 48 => 685538 | 49 => 696731
  | _ => 0

def gammaBarRatCE (d : Nat) : Rat :=
  (gammaBarCENum d : Rat) / 100000

def lnGbCENat : Nat → Nat
  | 2 => 2455038 | 3 => 4479640 | 4 => 6242825 | 5 => 7804207
  | 6 => 9204193 | 7 => 10476455 | 8 => 11642078 | 9 => 12718907
  | 10 => 13720184 | 11 => 14649857 | 12 => 15527384 | 13 => 16355020
  | 14 => 17138787 | 15 => 17882889 | 16 => 18591397 | 17 => 19268054
  | 18 => 19915660 | 19 => 20522762 | 20 => 21117145 | 21 => 21689163
  | 22 => 22241115 | 23 => 22773458 | 24 => 23288631 | 25 => 23787034
  | 26 => 24270030 | 27 => 24738779 | 28 => 25194078 | 29 => 25612432
  | 30 => 26043431 | 31 => 26458229 | 32 => 26864643 | 33 => 27261246
  | 34 => 27648302 | 35 => 28029881 | 36 => 28398992 | 37 => 28756440
  | 38 => 29110012 | 39 => 29454403 | 40 => 29781491 | 41 => 30139911
  | 42 => 30435114 | 43 => 30775316 | 44 => 31065647 | 45 => 31390866
  | 46 => 31688217 | 47 => 31968315 | 48 => 32296760 | 49 => 32568478
  | _ => 0

private def gammaBarCENumStepCheck (s : Nat) : Bool :=
  if 1 ≤ s ∧ s < 49 then decide (gammaBarCENum s ≤ gammaBarCENum (s + 1)) else true

private theorem gammaBarCENum_step_all : (List.range 50).all gammaBarCENumStepCheck = true := by decide

theorem gammaBarRatCE_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 49) :
    gammaBarRatCE a ≤ gammaBarRatCE b := by
  have hnat : ∀ k, a + k ≤ 49 → gammaBarCENum a ≤ gammaBarCENum (a + k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hle
      have h1 := ih (by omega)
      have hchk := List.all_eq_true.mp gammaBarCENum_step_all (a + k) (List.mem_range.mpr (by omega))
      unfold gammaBarCENumStepCheck at hchk
      have hcond : 1 ≤ a + k ∧ a + k < 49 := ⟨by omega, by omega⟩
      simp only [hcond, and_self, ↓reduceIte] at hchk
      exact h1.trans (of_decide_eq_true hchk)
  have hle_nat : gammaBarCENum a ≤ gammaBarCENum b := by
    simpa [Nat.add_sub_of_le hab] using hnat (b - a) (by omega)
  unfold gammaBarRatCE
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) (by norm_num)

theorem gammaBarRatCE_pos_real {d : Nat} (h1 : 1 ≤ d) (h49 : d ≤ 49) :
    (0 : ℝ) < (gammaBarRatCE d : ℝ) := by
  have h1le : gammaBarRatCE 1 ≤ gammaBarRatCE d := gammaBarRatCE_mono le_rfl h1 h49
  have h1pos : (0 : Rat) < gammaBarRatCE 1 := by unfold gammaBarRatCE gammaBarCENum; norm_num
  exact_mod_cast lt_of_lt_of_le h1pos h1le

private def expLower6NumCE (n : Nat) : Nat :=
  let d := 67108864
  720 * d ^ 6 + 720 * n * d ^ 5 + 360 * n ^ 2 * d ^ 4 + 120 * n ^ 3 * d ^ 3 +
    30 * n ^ 4 * d ^ 2 + 6 * n ^ 5 * d + n ^ 6

private def expLower6DenCE : Nat := 720 * 67108864 ^ 6

private theorem expLower6CE_eq (n : Nat) :
    ((expLower6NumCE n : Rat) / (expLower6DenCE : Rat)) = expLowerRat 7 ((n : Rat) / 67108864) := by
  unfold expLower6NumCE expLower6DenCE expLowerRat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast
  ring

private def lnGbCECheck (s : Nat) : Bool :=
  if 2 ≤ s ∧ s ≤ 49 then
    decide (gammaBarCENum s * expLower6DenCE ^ 4 ≤ 100000 * expLower6NumCE (lnGbCENat s) ^ 4)
  else true

private theorem lnGbCECheck_all : (List.range 50).all lnGbCECheck = true := by decide

theorem lnGbCENat_spec {s : Nat} (hs2 : 2 ≤ s) (hs49 : s ≤ 49) :
    Real.log (gammaBarRatCE s : ℝ) ≤ (lnGbCENat s : ℝ) / 16777216 := by
  have hchk := List.all_eq_true.mp lnGbCECheck_all s (List.mem_range.mpr (by omega))
  unfold lnGbCECheck at hchk
  have hcond : 2 ≤ s ∧ s ≤ 49 := ⟨hs2, hs49⟩
  simp only [hcond, and_self, ↓reduceIte] at hchk
  have hNat : gammaBarCENum s * expLower6DenCE ^ 4 ≤ 100000 * expLower6NumCE (lnGbCENat s) ^ 4 :=
    of_decide_eq_true hchk
  have hQ : gammaBarRatCE s ≤ (expLowerRat 7 ((lnGbCENat s : Rat) / 67108864)) ^ 4 := by
    unfold gammaBarRatCE
    rw [← expLower6CE_eq, div_pow]
    have hden_e : (0 : Rat) < ((expLower6DenCE : Rat) ^ 4) := by
      have : 0 < expLower6DenCE := by unfold expLower6DenCE; positivity
      positivity
    rw [div_le_div_iff₀ (by norm_num) hden_e]
    have hQ' : ((gammaBarCENum s * expLower6DenCE ^ 4 : Nat) : Rat) ≤
        ((100000 * expLower6NumCE (lnGbCENat s) ^ 4 : Nat) : Rat) := by
      exact_mod_cast hNat
    push_cast at hQ' ⊢
    linarith
  have hy_nn : (0 : Rat) ≤ (lnGbCENat s : Rat) / 67108864 := by positivity
  have hlow := expLowerRat_le_exp hy_nn 7
  have hlow_nn : (0 : ℝ) ≤ (expLowerRat 7 ((lnGbCENat s : Rat) / 67108864) : ℝ) := by
    rw [← expLower6CE_eq]; positivity
  have hpow : ((expLowerRat 7 ((lnGbCENat s : Rat) / 67108864) : ℝ)) ^ 4 ≤
      (Real.exp (((lnGbCENat s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hlow_nn hlow 4
  have hexp4 : (Real.exp (((lnGbCENat s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 =
      Real.exp ((lnGbCENat s : ℝ) / 16777216) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast; ring
  have hQR : (gammaBarRatCE s : ℝ) ≤ ((expLowerRat 7 ((lnGbCENat s : Rat) / 67108864) : ℝ)) ^ 4 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hQ
    simpa only [Rat.cast_pow] using hc
  have hle : (gammaBarRatCE s : ℝ) ≤ Real.exp ((lnGbCENat s : ℝ) / 16777216) :=
    (hQR.trans hpow).trans_eq hexp4
  exact (Real.log_le_iff_le_exp (gammaBarRatCE_pos_real (by omega) hs49)).mpr hle

/-- Upper-triangular short-vector theorem certified via Cohn–Elkies (2003) for all `1 ≤ d ≤ 49`. -/
theorem ce_upperTriangular {d : Nat} (h1 : 1 ≤ d) (h49 : d ≤ 49)
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (gammaBarRatCE d : ℝ) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  have hce : ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((gammaBarCENum d : ℝ) / 100000) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
    match d with
    | 0 => omega
    | 1 =>
      refine ⟨fun _ => 1, fun h => by have := congrFun h 0; simp at this, ?_⟩
      simp [gammaBarCENum, Fin.sum_univ_one, Fin.prod_univ_one]
    | 2 => exact ceBound_2 R hupper hdiag
    | 3 => exact ceBound_3 R hupper hdiag
    | 4 => exact ceBound_4 R hupper hdiag
    | 5 => exact ceBound_5 R hupper hdiag
    | 6 => exact ceBound_6 R hupper hdiag
    | 7 => exact ceBound_7 R hupper hdiag
    | 8 => exact ceBound_8 R hupper hdiag
    | 9 => exact ceBound_9 R hupper hdiag
    | 10 => exact ceBound_10 R hupper hdiag
    | 11 => exact ceBound_11 R hupper hdiag
    | 12 => exact ceBound_12 R hupper hdiag
    | 13 => exact ceBound_13 R hupper hdiag
    | 14 => exact ceBound_14 R hupper hdiag
    | 15 => exact ceBound_15 R hupper hdiag
    | 16 => exact ceBound_16 R hupper hdiag
    | 17 => exact ceBound_17 R hupper hdiag
    | 18 => exact ceBound_18 R hupper hdiag
    | 19 => exact ceBound_19 R hupper hdiag
    | 20 => exact ceBound_20 R hupper hdiag
    | 21 => exact ceBound_21 R hupper hdiag
    | 22 => exact ceBound_22 R hupper hdiag
    | 23 => exact ceBound_23 R hupper hdiag
    | 24 => exact ceBound_24 R hupper hdiag
    | 25 => exact ceBound_25 R hupper hdiag
    | 26 => exact ceBound_26 R hupper hdiag
    | 27 => exact ceBound_27 R hupper hdiag
    | 28 => exact ceBound_28 R hupper hdiag
    | 29 => exact ceBound_29 R hupper hdiag
    | 30 => exact ceBound_30 R hupper hdiag
    | 31 => exact ceBound_31 R hupper hdiag
    | 32 => exact ceBound_32 R hupper hdiag
    | 33 => exact ceBound_33 R hupper hdiag
    | 34 => exact ceBound_34 R hupper hdiag
    | 35 => exact ceBound_35 R hupper hdiag
    | 36 => exact ceBound_36 R hupper hdiag
    | 37 => exact ceBound_37 R hupper hdiag
    | 38 => exact ceBound_38 R hupper hdiag
    | 39 => exact ceBound_39 R hupper hdiag
    | 40 => exact ceBound_40 R hupper hdiag
    | 41 => exact ceBound_41 R hupper hdiag
    | 42 => exact ceBound_42 R hupper hdiag
    | 43 => exact ceBound_43 R hupper hdiag
    | 44 => exact ceBound_44 R hupper hdiag
    | 45 => exact ceBound_45 R hupper hdiag
    | 46 => exact ceBound_46 R hupper hdiag
    | 47 => exact ceBound_47 R hupper hdiag
    | 48 => exact ceBound_48 R hupper hdiag
    | 49 => exact ceBound_49 R hupper hdiag
    | d + 50 => omega
  have hcast : (gammaBarRatCE d : ℝ) = (gammaBarCENum d : ℝ) / 100000 := by unfold gammaBarRatCE; push_cast; rfl
  rwa [hcast]

/-- Projected-block short-vector existence using Cohn–Elkies (2003) bounds for `stop - start ≤ 49`. -/
theorem exists_short_block_vector_ce {n m : Nat} (b : Hex.Matrix Int n m)
    (hind : b.independent) (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ n)
    (hs49 : stop - start ≤ 49) :
    ∃ z : Fin (stop - start) → ℤ, z ≠ 0 ∧
      ((projBlockNormSq b start stop hstop z : ℝ)) ^ (stop - start) ≤
        ((gammaBarRatCE (stop - start) : ℝ)) ^ (stop - start) *
          ((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) := by
  let s : Nat := stop - start
  have hs_pos : 0 < s := by omega
  have hadd : start + s = stop := by omega
  let σ : Fin s → ℝ := fun u =>
    Real.sqrt ((((Hex.GramSchmidt.Int.basis b).row ⟨start + u.val, by omega⟩).normSq : Rat) : ℝ)
  have hσ_pos : ∀ u : Fin s, 0 < σ u := fun u => by
    apply Real.sqrt_pos.mpr
    exact_mod_cast basis_normSq_pos b hind (start + u.val) (by omega)
  have hσ_sq : ∀ u : Fin s, (σ u) ^ 2 =
      ((((Hex.GramSchmidt.Int.basis b).row ⟨start + u.val, by omega⟩).normSq : Rat) : ℝ) := fun u => by
    apply Real.sq_sqrt
    exact_mod_cast (basis_normSq_pos b hind (start + u.val) (by omega)).le
  let R : _root_.Matrix (Fin s) (Fin s) ℝ := fun u t =>
    if u ≤ t then
      σ u * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
        ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ : Rat) : ℝ)
    else 0
  have hupper : R.IsUpperTriangular := by
    intro u t htu
    have hnot : ¬ (u ≤ t) := not_le.mpr htu
    simp [R, hnot]
  have hdiag : ∀ u : Fin s, 0 < R u u := by
    intro u
    have hμ := Hex.GramSchmidt.Int.coeffs_diag b (start + u.val) (by omega)
    simp [R, hμ, hσ_pos u]
  obtain ⟨z, hz_ne, hz_bound⟩ := ce_upperTriangular hs_pos hs49 R hupper hdiag
  have hlhs_eq :
      ∑ u : Fin s, (∑ t ∈ Finset.Ici u, R u t * (z t : ℝ)) ^ 2 =
        (projBlockNormSq b start stop hstop z : ℝ) := by
    unfold projBlockNormSq; push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsplit : Finset.Ici u = insert u (Finset.Ioi u) := by ext t; simp [le_iff_eq_or_lt]
    have hu_not_mem : u ∉ Finset.Ioi u := by simp
    have hμ_diag := Hex.GramSchmidt.Int.coeffs_diag b (start + u.val) (by omega)
    have hinner :
        ∑ t ∈ Finset.Ici u, R u t * (z t : ℝ) =
          σ u * ((z u : ℝ) +
            ∑ t ∈ Finset.Ioi u,
              ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
                ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ : Rat) : ℝ) * (z t : ℝ)) := by
      rw [hsplit, Finset.sum_insert hu_not_mem]
      have hdiag_term : R u u * (z u : ℝ) = σ u * (z u : ℝ) := by simp [R, hμ_diag]
      have htail :
          ∑ t ∈ Finset.Ioi u, R u t * (z t : ℝ) =
            σ u * ∑ t ∈ Finset.Ioi u,
              ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
                ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ : Rat) : ℝ) * (z t : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hut : u ≤ t := le_of_lt (Finset.mem_Ioi.mp ht)
        simp [R, hut, mul_assoc]
      rw [hdiag_term, htail, mul_add]
    rw [hinner, mul_pow, hσ_sq u, mul_comm]
  have hprod_eq :
      (∏ u : Fin s, R u u ^ 2) =
        (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    have hprod_rat := prod_basis_normSq_block b hind start s (by omega)
    have hstop_eq := Hex.GramSchmidt.Int.gramDet_subst_val b (start + s) stop (by omega) hstop hadd
    rw [hstop_eq] at hprod_rat
    have hprod_real :
        (∏ u : Fin s,
            ((((Hex.GramSchmidt.Int.basis b).row ⟨start + u.val, by omega⟩).normSq : Rat) : ℝ)) =
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
      have hcast := congrArg (fun q : Rat => (q : ℝ)) hprod_rat
      simpa using hcast
    rw [← hprod_real]
    refine Finset.prod_congr rfl fun u _ => ?_
    have hμ_diag := Hex.GramSchmidt.Int.coeffs_diag b (start + u.val) (by omega)
    simp [R, hμ_diag, hσ_sq u]
  have hlhs_nn : 0 ≤ (projBlockNormSq b start stop hstop z : ℝ) := by
    rw [← hlhs_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hratio_nn :
      0 ≤ (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by positivity
  rw [hlhs_eq, hprod_eq] at hz_bound
  have hpow_le := pow_le_pow_left₀ hlhs_nn hz_bound s
  have hratio_pow :
      (((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) ^ ((1 : ℝ) / (s : ℝ))) ^ s =
        (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_nn]
    have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
    have hexp : ((1 : ℝ) / (s : ℝ)) * (s : ℝ) = 1 := by field_simp [hsR]
    rw [hexp, Real.rpow_one]
  rw [mul_pow, hratio_pow] at hpow_le
  exact ⟨z, hz_ne, hpow_le⟩

private theorem blockClearedNorm_optimal_projected_pow_le_ce {k : Nat}
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hs49 : stop - start ≤ 49)
    (z : Fin (stop - start) → Int)
    (hopt : ∀ w : Fin (stop - start) → Int, w ≠ 0 →
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop z ≤
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop w) :
    (projectedNormSq b start stop z : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ≤
    (gammaBarRatCE (stop - start) : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
  let sState := Hex.Internal.LLLState.ofBasis b
  have hvalid : sState.Valid := HexLLLTheory.LLLState.ofBasis_valid b
  obtain ⟨zM, hzM_ne, hzM_bound⟩ := exists_short_block_vector_ce b hind start stop hstart hstop hs49
  have hopt_rat :
      ((blockClearedNorm sState start stop hstop z : Int) : Rat) ≤
        ((blockClearedNorm sState start stop hstop zM : Int) : Rat) := by
    exact_mod_cast hopt zM hzM_ne
  rw [bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind start stop hstop,
    bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind start stop hstop] at hopt_rat
  have hP_pos : (0 : Rat) < (blockProd sState start stop hstop : Rat) := by
    exact_mod_cast blockProd_pos sState hvalid hind start stop hstop
  have hproj_rat : projBlockNormSq b start stop hstop z ≤ projBlockNormSq b start stop hstop zM :=
    (mul_le_mul_iff_right₀ hP_pos).mp hopt_rat
  have hproj_real : (projBlockNormSq b start stop hstop z : ℝ) ≤
      (projBlockNormSq b start stop hstop zM : ℝ) := by exact_mod_cast hproj_rat
  have hproj_nn : (0 : ℝ) ≤ (projBlockNormSq b start stop hstop z : ℝ) := by
    rw [← projectedNormSq_eq_projBlockNormSq b start stop hstart hstop z]
    exact_mod_cast projectedNormSq_nonneg b start stop z
  have hpow := (pow_le_pow_left₀ hproj_nn hproj_real (stop - start)).trans hzM_bound
  have hd_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind start (by omega)
  rw [projectedNormSq_eq_projBlockNormSq b start stop hstart hstop z]
  have hmul := mul_le_mul_of_nonneg_right hpow hd_pos.le
  have hrhs :
      (gammaBarRatCE (stop - start) : ℝ) ^ (stop - start) *
          ((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) =
        (gammaBarRatCE (stop - start) : ℝ) ^ (stop - start) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
    field_simp [hd_pos.ne']
  exact hmul.trans_eq hrhs

private theorem no_improve_gramDet_pow_le_ce {k : Nat}
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hs49 : stop - start ≤ 49)
    (hopt0 : ∀ w : Fin (stop - start) → Int, w ≠ 0 →
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop (blockUnit0 start stop) ≤
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop w) :
    (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) ^ (stop - start) ≤
      (gammaBarRatCE (stop - start) : ℝ) ^ (stop - start) *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (stop - start - 1) *
        (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
  let s := stop - start
  have hs : 1 ≤ s := by omega
  have hproj := blockClearedNorm_optimal_projected_pow_le_ce b hind start stop hstart hstop hs49
    (blockUnit0 start stop) hopt0
  rw [projectedNormSq_eq_projBlockNormSq b start stop hstart hstop,
    projBlockNormSq_unit0 b start stop hstart hstop] at hproj
  have hnorm_rat := Hex.GramSchmidt.Int.basis_normSq b hind start (by omega)
  have hnorm_real :
      ((((Hex.GramSchmidt.Int.basis b).row ⟨start, by omega⟩).normSq : Rat) : ℝ) =
        (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    have hcast := congrArg (fun q : Rat => (q : ℝ)) hnorm_rat
    simpa using hcast
  rw [hnorm_real] at hproj
  have hd_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind start (by omega)
  have hmul := mul_le_mul_of_nonneg_right hproj (pow_nonneg hd_pos.le (s - 1))
  have hlhs :
      ((Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) ^ s *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) =
      (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) ^ s := by
    have hd_pow :
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) =
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ s := by
      rw [← pow_succ', Nat.sub_add_cancel hs]
    rw [div_pow, mul_assoc, hd_pow]
    field_simp [pow_ne_zero s hd_pos.ne']
  calc
    (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) ^ s
        = ((Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) ^ s *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) := hlhs.symm
    _ ≤ (gammaBarRatCE s : ℝ) ^ s * (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) := hmul
    _ = (gammaBarRatCE s : ℝ) ^ s * (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by ring

private theorem bkzStepRel_gramDet_pow_le_ce {k β : Nat}
    {hk : 1 ≤ k} {hβ : 2 ≤ β} (hβ49 : β ≤ 49) {start : Nat} {hstart : start + 1 < k}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRel hk hβ start hstart δ hδ hδ' b b' improved)
    (hind : b.independent) :
    let stop := min (start + β) k
    let s := blockLen k β (start + 1)
    (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) ^ s ≤
      (gammaBarRatCE s : ℝ) ^ s *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) *
        (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ) := by
  intro stop s
  have hstart_lt : start < stop := by dsimp [stop]; omega
  have hstop_le : stop ≤ k := Nat.min_le_right _ _
  have hs49 : stop - start ≤ 49 := by dsimp [stop]; omega
  have hs_eq : stop - start = s := rfl
  cases hstep with
  | improve z hz_ne _ hopt =>
    let bIns := euclideanInsert b start stop z
    have hins_ind : bIns.independent := euclideanInsert_independent b start stop z hind
    have hshort := blockClearedNorm_optimal_projected_pow_le_ce b hind start stop hstart_lt
      hstop_le hs49 z hopt
    have hpow_ins := euclideanInsert_gramDet_pow_le gammaBarRatCE b start stop hstart_lt hstop_le
      hind z hz_ne hshort
    have hlll_le :
        (Hex.GramSchmidt.Int.gramDet (Hex.lllNative bIns δ hδ hδ' hk) (start + 1) (by omega) : ℝ) ≤
          (Hex.GramSchmidt.Int.gramDet bIns (start + 1) (by omega) : ℝ) := by
      exact_mod_cast lllNative_gramDet_le bIns δ hδ hδ' hk hins_ind
        (start + 1) (by omega)
    have h1 := (pow_le_pow_left₀ (Nat.cast_nonneg _) hlll_le (stop - start)).trans hpow_ins
    simpa only [hs_eq] using h1
  | no_improve hopt0 =>
    simpa only [hs_eq] using no_improve_gramDet_pow_le_ce b hind start stop hstart_lt hstop_le hs49 hopt0

private theorem bkzStepRel_gTilde_le_ce {k β : Nat}
    {hk : 1 ≤ k} {hβ : 2 ≤ β} (hβ49 : β ≤ 49) {start : Nat} {hstart : start + 1 < k}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRel hk hβ start hstart δ hδ hδ' b b' improved)
    (hind : b.independent) :
    let stop := min (start + β) k
    let s := blockLen k β (start + 1)
    gTilde b' (start + 1) (by omega) ≤
      Real.log (gammaBarRatCE s : ℝ) +
        (1 - 1 / (s : ℝ)) * gTilde b start (by omega) +
        (1 / (s : ℝ)) * gTilde b stop (Nat.min_le_right _ _) := by
  intro stop s
  have hstop_le : stop ≤ k := Nat.min_le_right _ _
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by dsimp [s, blockLen]; omega)
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb'_ind : b'.independent := bkzStepRel_independent hstep hind
  have hpow_b' := bkzStepRel_gramDet_pow_le_ce hβ49 hstep hind
  have hgb_pos : (0 : ℝ) < (gammaBarRatCE s : ℝ) :=
    gammaBarRatCE_pos_real (by dsimp [s, blockLen]; omega) (by dsimp [s, blockLen]; omega)
  have hd'_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b' hb'_ind (start + 1) (by omega)
  have hd_start_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind start (by omega)
  have hd_stop_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind stop hstop_le
  have hlog_le := Real.log_le_log (pow_pos hd'_pos s) hpow_b'
  rw [Real.log_pow,
    Real.log_mul (mul_ne_zero (pow_ne_zero s (ne_of_gt hgb_pos))
      (pow_ne_zero (s - 1) (ne_of_gt hd_start_pos))) (ne_of_gt hd_stop_pos),
    Real.log_mul (pow_ne_zero s (ne_of_gt hgb_pos))
      (pow_ne_zero (s - 1) (ne_of_gt hd_start_pos)),
    Real.log_pow, Real.log_pow] at hlog_le
  have hdiv := (le_div_iff₀' hs_pos).mpr (by
    calc
      (s : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ)
          ≤ (s : ℝ) * Real.log (gammaBarRatCE s : ℝ) +
              ((s - 1 : Nat) : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
              Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) := hlog_le
      _ = (s : ℝ) * (Real.log (gammaBarRatCE s : ℝ) +
            (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
            (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ)) := by
            rw [Nat.cast_sub (by dsimp [s, blockLen]; omega : 1 ≤ s)]
            push_cast; field_simp [hs_ne])
  have hlog_step :
      Real.log (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) ≤
        Real.log (gammaBarRatCE s : ℝ) +
          (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
          (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) := by
    rwa [mul_div_cancel_left₀ _ hs_ne] at hdiv
  have hfull := bkzStepRel_fullDet hstep hind
  have hstop_eq : (stop : ℝ) = (start : ℝ) + (s : ℝ) := by
    have hnat : stop = start + s := by dsimp [stop, s, blockLen]; omega
    exact_mod_cast hnat
  have hzero_drift :
      (1 - 1 / (s : ℝ)) * ((start : ℝ) / (k : ℝ)) + (1 / (s : ℝ)) * ((stop : ℝ) / (k : ℝ)) =
        ((start + 1 : Nat) : ℝ) / (k : ℝ) := by
    rw [hstop_eq]; push_cast; field_simp [hs_ne, hk_ne]; ring
  have hdrift_mul :
      ((start + 1 : Nat) : ℝ) / (k : ℝ) *
        Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ) =
      (1 - 1 / (s : ℝ)) *
        ((start : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) +
      (1 / (s : ℝ)) *
        ((stop : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) := by
    rw [← hzero_drift]; ring
  unfold gTilde
  rw [hfull]
  have hrhs_expand :
      Real.log (gammaBarRatCE s : ℝ) +
        (1 - 1 / (s : ℝ)) *
          (Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) -
            (start : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) +
        (1 / (s : ℝ)) *
          (Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) -
            (stop : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) =
      (Real.log (gammaBarRatCE s : ℝ) +
        (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
        (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ)) -
      ((1 - 1 / (s : ℝ)) *
        ((start : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) +
       (1 / (s : ℝ)) *
        ((stop : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ))) := by
    ring
  rw [hrhs_expand, ← hdrift_mul]
  linarith

private theorem bkzTourRel_gramDet_one_pow_le_small_ce {k β : Nat}
    {hk : 2 ≤ k} {hkβ : k ≤ β} {hβ : 2 ≤ β} (hβ49 : β ≤ 49)
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourRel (by omega : 1 ≤ k) hβ δ hδ hδ' b b' changed)
    (hind : b.independent) :
    (Hex.GramSchmidt.Int.gramDet b' 1 (by omega) : ℝ) ^ k ≤
      (gammaBarRatCE k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet b' k le_rfl : ℝ) := by
  have hprefix : ∀ (m : Nat) (hm : m ≤ k - 1) (b0 b_m : Hex.Matrix Int k k) (ch : Bool),
      BkzTourPrefixRel (by omega : 1 ≤ k) hβ δ hδ hδ' m hm b0 b_m ch →
      b0.independent → 1 ≤ m →
      (Hex.GramSchmidt.Int.gramDet b_m 1 (by omega) : ℝ) ^ k ≤
        (gammaBarRatCE k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet b_m k le_rfl : ℝ) := by
    intro m hm b0 b_m ch hp hind0 hm1
    induction hp with
    | zero _ => omega
    | @succ m' hm' b0 bMid bNext cPrev cStep hprev hstep ih =>
      rcases Nat.eq_zero_or_pos m' with rfl | hm'pos
      · cases hprev
        have hlen_eq : blockLen k β 1 = k := by unfold blockLen; omega
        have hmin_eq : min (0 + β) k = k := by omega
        have hpow := bkzStepRel_gramDet_pow_le_ce hβ49 hstep hind0
        dsimp only at hpow
        have hfull := bkzStepRel_fullDet hstep hind0
        have hstop_det :
            Hex.GramSchmidt.Int.gramDet b0 (min (0 + β) k) (Nat.min_le_right _ _) =
              Hex.GramSchmidt.Int.gramDet bNext k le_rfl := by
          rw [Hex.GramSchmidt.Int.gramDet_subst_val b0 (min (0 + β) k) k
            (Nat.min_le_right _ _) le_rfl hmin_eq, hfull]
        rw [hlen_eq, Hex.GramSchmidt.Int.gramDet_zero, hstop_det] at hpow
        simpa only [Nat.cast_one, one_pow, mul_one] using hpow
      · have hprev_pow := ih hind0 hm'pos
        have hmid_ind := bkzTourPrefixRel_independent hprev hind0
        have hfull := bkzStepRel_fullDet hstep hmid_ind
        have hd1_le :
            (Hex.GramSchmidt.Int.gramDet bNext 1 (by omega) : ℝ) ≤
              (Hex.GramSchmidt.Int.gramDet bMid 1 (by omega) : ℝ) := by
          exact_mod_cast bkzStepRel_gramDet_le_outside hstep hmid_ind 1 (by omega) (Or.inl hm'pos)
        rw [hfull]
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hd1_le k).trans hprev_pow
  exact hprefix (k - 1) le_rfl b b' changed htour hind (by omega)

private theorem gsTourBuildCE_len (k β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) :
    ∀ n, (gsTourBuild k β lnGbNat u n).length = n + 1
  | 0 => rfl
  | n + 1 => by simp [gsTourBuild, gsTourBuildCE_len k β lnGbNat u n]

private theorem gsTourBuildCE_head (k β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) :
    ∀ n, (gsTourBuild k β lnGbNat u n).headD 0 = gsTourVal k β lnGbNat u n
  | 0 => rfl
  | n + 1 => by
    unfold gsTourBuild
    have hprev := gsTourBuildCE_head k β lnGbNat u n
    cases h : gsTourBuild k β lnGbNat u n with
    | nil => have := gsTourBuildCE_len k β lnGbNat u n; rw [h] at this; simp at this
    | cons prev rest =>
      rw [h] at hprev; simp only [List.headD_cons] at hprev ⊢
      subst hprev
      rfl

private theorem gsTourBuildCE_reverse_getD (k β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) :
    ∀ n r, r ≤ n → (gsTourBuild k β lnGbNat u n).reverse.getD r 0 = gsTourVal k β lnGbNat u r
  | 0, r, hr => by have : r = 0 := Nat.le_zero.mp hr; subst this; rfl
  | n + 1, r, hr => by
    have hstep : gsTourBuild k β lnGbNat u (n + 1) =
        gsTourVal k β lnGbNat u (n + 1) :: gsTourBuild k β lnGbNat u n := by
      have hhead := gsTourBuildCE_head k β lnGbNat u (n + 1)
      have hcons : gsTourBuild k β lnGbNat u (n + 1) =
          (gsTourBuild k β lnGbNat u (n + 1)).headD 0 :: gsTourBuild k β lnGbNat u n := rfl
      rw [hcons, hhead]
    rw [hstep, List.reverse_cons]
    have hlen : (gsTourBuild k β lnGbNat u n).reverse.length = n + 1 := by
      rw [List.length_reverse, gsTourBuildCE_len]
    rcases Nat.eq_or_lt_of_le hr with rfl | hlt
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : hlen ▸ le_rfl), hlen]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : r < (gsTourBuild k β lnGbNat u n).reverse.length)]
      simpa [List.getD_eq_getElem?_getD] using gsTourBuildCE_reverse_getD k β lnGbNat u n r (by omega)

private theorem gsTourListCE_getD (k β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) {r : Nat} (hr : r ≤ k) :
    (gsTourList k β lnGbNat u).getD r 0 = gsTourVal k β lnGbNat u r :=
  gsTourBuildCE_reverse_getD k β lnGbNat u k r hr

private theorem gsInitListCE_getD (k c0Nat : Nat) {r : Nat} (hr : r ≤ k) :
    (gsInitList k c0Nat).getD r 0 = c0Nat * (r * (k - r)) := by
  unfold gsInitList
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : r < k + 1)]

private theorem bkzTourPrefixRel_ce_gsVec_le {k β : Nat}
    {hk : 2 ≤ k} {hβ : 2 ≤ β} (hβ49 : β ≤ 49)
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b0 b1 : Hex.Matrix Int k k} {m : Nat} {hm : m ≤ k - 1} {changed : Bool}
    (hpref : BkzTourPrefixRel (by omega : 1 ≤ k) hβ δ hδ hδ' m hm b0 b1 changed)
    (hind : b0.independent) (u : List Nat)
    (hinit : ∀ r (hr : r ≤ k), gTilde b0 r hr ≤ (u.getD r 0 : ℝ) / 16777216) :
    (∀ r (hr : r ≤ m), gTilde b1 r (by omega) ≤ (gsTourVal k β lnGbCENat u r : ℝ) / 16777216) ∧
    (∀ r (hr : r ≤ k), min (m + β) k ≤ r →
      Hex.GramSchmidt.Int.gramDet b1 r hr ≤ Hex.GramSchmidt.Int.gramDet b0 r hr) := by
  induction hpref with
  | zero b0 =>
    refine ⟨fun r hr => ?_, fun r hr _ => le_rfl⟩
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0
    simp [gTilde_zero, gsTourVal]
  | @succ m hm b0 b_m b_next chPrev chStep hprev hstep ih =>
    have hrec := ih hind hinit
    have hb_m_ind := bkzTourPrefixRel_independent hprev hind
    have hb_next_ind := bkzStepRel_independent hstep hb_m_ind
    have hb_m_full := bkzTourPrefixRel_fullDet hprev hind
    have hb_next_full := bkzStepRel_fullDet hstep hb_m_ind
    refine ⟨fun r hr => ?_, fun r hr hmin => ?_⟩
    · rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · let stop := min (m + β) k
        let s := stop - m
        have hs_eq : s = blockLen k β (m + 1) := by dsimp only [s, stop, blockLen]; omega
        have hs2 : 2 ≤ s := by dsimp only [s, stop]; omega
        have hsβ : s ≤ β := by dsimp only [s, stop]; omega
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hw1_nn : (0 : ℝ) ≤ 1 - 1 / (s : ℝ) := by
          have h1s : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
          have := (div_le_one hs_pos).mpr h1s
          linarith
        have hw2_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
        have hstep_gt := bkzStepRel_gTilde_le_ce hβ49 hstep hb_m_ind
        rw [← hs_eq] at hstep_gt
        have hleft : gTilde b_m m (by omega) ≤ (gsTourVal k β lnGbCENat u m : ℝ) / 16777216 :=
          hrec.1 m le_rfl
        have hright : gTilde b_m stop (Nat.min_le_right _ _) ≤ (u.getD stop 0 : ℝ) / 16777216 := by
          have hdet_le := hrec.2 stop (Nat.min_le_right _ _) le_rfl
          exact (gTilde_mono hb_m_ind hb_m_full (Nat.min_le_right _ _) hdet_le).trans
            (hinit stop (Nat.min_le_right _ _))
        have hln : Real.log (gammaBarRatCE s : ℝ) ≤ (lnGbCENat s : ℝ) / 16777216 :=
          lnGbCENat_spec hs2 (hsβ.trans hβ49)
        have hcomb1 := mul_le_mul_of_nonneg_left hleft hw1_nn
        have hcomb2 := mul_le_mul_of_nonneg_left hright hw2_nn
        have hdiv_nat : (s - 1) * gsTourVal k β lnGbCENat u m + u.getD stop 0 ≤
            s * (((s - 1) * gsTourVal k β lnGbCENat u m + u.getD stop 0 + (s - 1)) / s) := by
          set N := (s - 1) * gsTourVal k β lnGbCENat u m + u.getD stop 0
          have hdm := Nat.div_add_mod (N + (s - 1)) s
          have hmod : (N + (s - 1)) % s ≤ s - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))
          omega
        have hdiv_real :
            ((s - 1 : Nat) : ℝ) * (gsTourVal k β lnGbCENat u m : ℝ) + (u.getD stop 0 : ℝ) ≤
              (s : ℝ) * ((((s - 1) * gsTourVal k β lnGbCENat u m + u.getD stop 0 + (s - 1)) / s : Nat) : ℝ) := by
          exact_mod_cast hdiv_nat
        have hsm1 : ((s - 1 : Nat) : ℝ) = (s : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ s)]; simp
        rw [hsm1] at hdiv_real
        have hfrac :
            (1 - 1 / (s : ℝ)) * ((gsTourVal k β lnGbCENat u m : ℝ) / 16777216) +
              (1 / (s : ℝ)) * ((u.getD stop 0 : ℝ) / 16777216) ≤
            ((((s - 1) * gsTourVal k β lnGbCENat u m + u.getD stop 0 + (s - 1)) / s : Nat) : ℝ) / 16777216 := by
          have hdiv_s : (((s : ℝ) - 1) * (gsTourVal k β lnGbCENat u m : ℝ) + (u.getD stop 0 : ℝ)) / (s : ℝ) ≤
              ((((s - 1) * gsTourVal k β lnGbCENat u m + u.getD stop 0 + (s - 1)) / s : Nat) : ℝ) :=
            (div_le_iff₀ hs_pos).mpr (by linarith)
          have heq :
              (1 - 1 / (s : ℝ)) * ((gsTourVal k β lnGbCENat u m : ℝ) / 16777216) +
                (1 / (s : ℝ)) * ((u.getD stop 0 : ℝ) / 16777216) =
              ((((s : ℝ) - 1) * (gsTourVal k β lnGbCENat u m : ℝ) + (u.getD stop 0 : ℝ)) / (s : ℝ)) / 16777216 := by
            field_simp [hs_pos.ne']
          rw [heq]
          exact div_le_div_of_nonneg_right hdiv_s (by norm_num)
        have hval : gsTourVal k β lnGbCENat u (m + 1) =
            lnGbCENat s + ((s - 1) * gsTourVal k β lnGbCENat u m + u.getD stop 0 + (s - 1)) / s := by
          simp only [gsTourVal, show m + 1 < k by omega, ↓reduceIte, stop, s]
        rw [hval, Nat.cast_add, add_div]
        linarith
      · have hr_le_m : r ≤ m := Nat.le_of_lt_succ hlt
        have hdet_le := bkzStepRel_gramDet_le_outside hstep hb_m_ind r (by omega) (Or.inl hr_le_m)
        exact (gTilde_mono hb_next_ind hb_next_full (by omega) hdet_le).trans (hrec.1 r hr_le_m)
    · have hmin_prev : min (m + β) k ≤ r := le_trans (by omega) hmin
      exact (bkzStepRel_gramDet_le_outside hstep hb_m_ind r hr (Or.inr hmin_prev)).trans
        (hrec.2 r hr hmin_prev)

private theorem bkzTourRel_ce_gsVec_le {k β : Nat}
    {hk : 2 ≤ k} {hβ : 2 ≤ β} (hβ49 : β ≤ 49)
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourRel (by omega : 1 ≤ k) hβ δ hδ hδ' b b' changed)
    (hind : b.independent) (u : List Nat)
    (hinit : ∀ r (hr : r ≤ k), gTilde b r hr ≤ (u.getD r 0 : ℝ) / 16777216) :
    ∀ r (hr : r ≤ k), gTilde b' r hr ≤ ((gsTourList k β lnGbCENat u).getD r 0 : ℝ) / 16777216 := by
  intro r hr
  rw [gsTourListCE_getD k β lnGbCENat u hr]
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · rw [gTilde_full _ (by omega)]; positivity
  · exact (bkzTourPrefixRel_ce_gsVec_le (hk := hk) hβ49 htour hind u hinit).1 r (by omega)

private theorem bkzRunRel_ce_gsVec_le {k β : Nat}
    {hk : 2 ≤ k} {hβ : 2 ≤ β} (hβ49 : β ≤ 49)
    {b0 bOut : Hex.Matrix Int k k} {T : Nat}
    (hrun : BkzRunRel (by omega : 1 ≤ k) hβ (99 / 100) (by norm_num) (by norm_num) b0 bOut T)
    (hind : b0.independent) :
    ∀ r (hr : r ≤ k), gTilde bOut r hr ≤
      ((gsIterList k β 2525888 lnGbCENat T).getD r 0 : ℝ) / 16777216 := by
  induction hrun with
  | zero b0 =>
    intro r hr
    rw [gsIterList, gsInitListCE_getD k 2525888 hr]
    have hind0 := Hex.lllNative_independent b0 (99 / 100) (by norm_num) (by norm_num) (by omega) hind
    have hred0 := Hex.lllNative_isLLLReduced b0 (99 / 100) (by norm_num) (by norm_num) (by omega) hind
    have hdef := initial_lll_defect_bound _ (by omega) hind0 (by norm_num) (by norm_num) hred0 r hr
    have hslope : lllLogSlope (99 / 100) ≤ (2525888 : ℝ) / 16777216 := by
      have h := lllLogSlope_99_100_le
      have hcast : ((39467 / 131072 : Rat) : ℝ) / 2 = (2525888 : ℝ) / 16777216 := by norm_num
      linarith
    have hmw : martingaleWeight k r = ((r * (k - r) : Nat) : ℝ) := by
      unfold martingaleWeight; push_cast; rfl
    have hmul := mul_le_mul_of_nonneg_right hslope (martingaleWeight_nonneg k r)
    have hrhs : ((2525888 : ℝ) / 16777216) * martingaleWeight k r =
        (((2525888 * (r * (k - r)) : Nat) : ℝ) / 16777216) := by
      rw [hmw]; push_cast; ring
    linarith
  | @step T b0 bPrev bOut _ hprev htour ih =>
    have hindT := bkzRunRel_independent hprev hind
    exact bkzTourRel_ce_gsVec_le (hk := hk) hβ49 htour hindT _ (ih hind)
  | @earlyExit t T b0 bOut hprev hlt hfix ih =>
    have hindOut := bkzRunRel_independent hprev hind
    have hiter : ∀ d, ∀ r (hr : r ≤ k),
        gTilde bOut r hr ≤ ((gsIterList k β 2525888 lnGbCENat (t + d)).getD r 0 : ℝ) / 16777216 := by
      intro d
      induction d with
      | zero => simpa using ih hind
      | succ d ihd =>
        intro r hr
        rw [Nat.add_succ, gsIterList]
        exact bkzTourRel_ce_gsVec_le (hk := hk) hβ49 hfix hindOut _ ihd r hr
    simpa [Nat.add_sub_cancel' (Nat.le_of_lt hlt)] using hiter (T - t)

/-- **Cohn–Elkies (2003) Exact Finite-Tour Gauss–Seidel Vector `HermiteShortVector` Theorem**
(`δ = 99/100`, `β ≤ 49`): combines all 48 verified Cohn–Elkies Hermite bounds with `gsIterList`. -/
theorem bkzRunRel_hermiteShortVector_ce_gs_vec
    {n k β : Nat} {hk : 1 ≤ k} (hkn : k ≤ n) {hβ : 2 ≤ β} (hβ49 : β ≤ 49)
    {T : Nat} (hT : 1 ≤ T) (gammaNum gammaDen : Nat) (hden : 0 < gammaDen)
    (hdim1 : gammaDen ≤ gammaNum)
    (hsmall : gammaBarRatCE β ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (m p : Nat) (hm : 0 < m) (xHiNum : Nat)
    (hvec : (List.range (n + 1)).all (fun j =>
      if β < j then decide ((gsIterList j β 2525888 lnGbCENat T).getD 1 0 ≤ 512 * xHiNum)
      else true) = true)
    (hx_le : (xHiNum : Rat) / 65536 ≤ ((2 ^ p : Nat) : Rat))
    (hexp_le : expUpperRat m p ((xHiNum : Rat) / 65536) ≤ (gammaNum : Rat) / (gammaDen : Rat))
    (basis : Basis k) (hdet : basis.det ≠ 0)
    (bOut : Hex.Matrix Int k k)
    (hrun : BkzRunRel hk hβ (99 / 100) (by norm_num) (by norm_num) (bkzFromBasis basis) bOut T) :
    HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk⟩)[i]) := by
  have hind0 := bkzFromBasis_independent basis hdet
  have hindOut : bOut.independent := bkzRunRel_independent hrun hind0
  have hfullOut : Hex.GramSchmidt.Int.gramDet bOut k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
    bkzRunRel_fullDet hrun hind0
  refine ⟨bkzFirst_nonzero bOut hk hindOut, ?_, ?_⟩
  · apply bkzMemLattice_to_input basis
    apply (bkzRunRel_memLattice_iff hrun _).mp
    exact Hex.Matrix.row_memLattice bOut ⟨0, hk⟩
  · by_cases hk1 : k = 1
    · have h1 : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        have hdenR : (0 : ℝ) < (gammaDen : ℝ) := by exact_mod_cast hden
        rw [le_div_iff₀ hdenR, one_mul]; exact_mod_cast hdim1
      have hd1 : (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) =
          (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        subst hk1; simp
      exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
        (by norm_num) (by rw [one_pow, one_mul]; exact hd1.le) h1
    · have hk2 : 2 ≤ k := by omega
      by_cases hkβ : k ≤ β
      · have hsq := (gammaBarRatCE_mono hk hkβ hβ49).trans hsmall
        have hsq_real : (gammaBarRatCE k : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
          have hc := (Rat.cast_le (K := ℝ)).mpr hsq
          simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast] using hc
        have hsmall_real : Real.sqrt (gammaBarRatCE k : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
          calc
            Real.sqrt (gammaBarRatCE k : ℝ) ≤ Real.sqrt (((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2) :=
              Real.sqrt_le_sqrt hsq_real
            _ = (gammaNum : ℝ) / (gammaDen : ℝ) := Real.sqrt_sq (by positivity)
        have hgb_k_pos : (0 : ℝ) < (gammaBarRatCE k : ℝ) :=
          gammaBarRatCE_pos_real hk (hkβ.trans hβ49)
        have hdet_pow :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k ≤
              (gammaBarRatCE k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          cases hrun with
          | zero => omega
          | step hprev htour =>
            exact bkzTourRel_gramDet_one_pow_le_small_ce (hk := hk2) (hkβ := hkβ) hβ49
              htour (bkzRunRel_independent hprev hind0)
          | earlyExit hprev _ hfix =>
            exact bkzTourRel_gramDet_one_pow_le_small_ce (hk := hk2) (hkβ := hkβ) hβ49
              hfix (bkzRunRel_independent hprev hind0)
        have hdk_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := Nat.cast_nonneg _
        have hpow_rhs :
            ((gammaBarRatCE k : ℝ) *
              (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k =
            (gammaBarRatCE k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hdk_nn]
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [one_div_mul_cancel hk_ne, Real.rpow_one]
        have hd1_le :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              (Real.sqrt (gammaBarRatCE k : ℝ)) ^ 2 *
                (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [Real.sq_sqrt hgb_k_pos.le]
          by_contra hgt; push Not at hgt
          have hpow := pow_lt_pow_left₀ hgt (by positivity) (by omega : k ≠ 0)
          linarith
        exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
          (Real.sqrt_nonneg _) hd1_le hsmall_real
      · have hgt : β < k := Nat.lt_of_not_ge hkβ
        have hchk := List.all_eq_true.mp hvec k (List.mem_range.mpr (by omega))
        simp only [hgt, ↓reduceIte] at hchk
        have hle_nat : (gsIterList k β 2525888 lnGbCENat T).getD 1 0 ≤ 512 * xHiNum :=
          of_decide_eq_true hchk
        have hg1 := bkzRunRel_ce_gsVec_le (hk := hk2) hβ49 hrun hind0 1 hk
        have hB_le : (((gsIterList k β 2525888 lnGbCENat T).getD 1 0 : ℝ) / 16777216) / 2 ≤
            (((xHiNum : Rat) / 65536 : Rat) : ℝ) := by
          have hle_r : ((gsIterList k β 2525888 lnGbCENat T).getD 1 0 : ℝ) ≤ 512 * (xHiNum : ℝ) := by
            exact_mod_cast hle_nat
          push_cast; linarith
        set B : ℝ := ((gsIterList k β 2525888 lnGbCENat T).getD 1 0 : ℝ) / 16777216
        have hd1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) := by
          exact_mod_cast gramDet_pos_all bOut hindOut 1 hk
        have hdk_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          exact_mod_cast gramDet_pos_all bOut hindOut k le_rfl
        have hlog_le :
            Real.log (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              B + ((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          unfold gTilde at hg1
          simp only [Nat.cast_one] at hg1
          linarith
        have hexp_le' := Real.exp_le_exp.mpr hlog_le
        rw [Real.exp_log hd1_pos, Real.exp_add] at hexp_le'
        have hexp_B : Real.exp B = (Real.exp (B / 2)) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hexp_dk :
            Real.exp (((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ)) =
              (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [mul_comm, Real.rpow_def_of_pos hdk_pos]
        rw [hexp_B, hexp_dk] at hexp_le'
        have hx_nn : (0 : Rat) ≤ (xHiNum : Rat) / 65536 := by positivity
        have hexp_real : (expUpperRat m p ((xHiNum : Rat) / 65536) : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
          have hc := (Rat.cast_le (K := ℝ)).mpr hexp_le
          simpa only [Rat.cast_div, Rat.cast_natCast] using hc
        have hgamma_le : Real.exp (B / 2) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) :=
          (Real.exp_le_exp.mpr hB_le).trans ((exp_le_expUpperRat hx_nn m p hm hx_le).trans hexp_real)
        exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
          (Real.exp_pos _).le hexp_le' hgamma_le

private def lnGbCENatStepCheck (s : Nat) : Bool :=
  if 2 ≤ s ∧ s < 49 then decide (lnGbCENat s ≤ lnGbCENat (s + 1)) else true

private theorem lnGbCENat_step_all : (List.range 50).all lnGbCENatStepCheck = true := by decide

private theorem lnGbCENat_mono {a b : Nat} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 49) :
    lnGbCENat a ≤ lnGbCENat b := by
  have hnat : ∀ k, a + k ≤ 49 → lnGbCENat a ≤ lnGbCENat (a + k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hle
      have h1 := ih (by omega)
      have hchk := List.all_eq_true.mp lnGbCENat_step_all (a + k) (List.mem_range.mpr (by omega))
      unfold lnGbCENatStepCheck at hchk
      have hcond : 2 ≤ a + k ∧ a + k < 49 := by omega
      simp only [hcond, and_self, ↓reduceIte] at hchk
      exact h1.trans (of_decide_eq_true hchk)
  have heq : a + (b - a) = b := by omega
  rw [← heq]
  exact hnat (b - a) (by omega)

private theorem gsTourBuild_length_ce (k β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) :
    ∀ m, (gsTourBuild k β lnGbNat u m).length = m + 1
  | 0 => rfl
  | m + 1 => by simp [gsTourBuild, gsTourBuild_length_ce k β lnGbNat u m]

private theorem gsTourBuild_headD_ce (k β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) :
    ∀ m, (gsTourBuild k β lnGbNat u m).headD 0 = gsTourVal k β lnGbNat u m
  | 0 => rfl
  | m + 1 => by
      simp only [gsTourBuild, List.headD_cons, gsTourBuild_headD_ce k β lnGbNat u m, gsTourVal]

private theorem gsTourBuild_reverse_getD_ce (k β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) :
    ∀ m r, r ≤ m → (gsTourBuild k β lnGbNat u m).reverse.getD r 0 = gsTourVal k β lnGbNat u r
  | 0, r, hr => by
      have : r = 0 := by omega
      subst this; rfl
  | m + 1, r, hr => by
      have hlen : (gsTourBuild k β lnGbNat u m).reverse.length = m + 1 := by
        rw [List.length_reverse, gsTourBuild_length_ce]
      have hrev : (gsTourBuild k β lnGbNat u (m + 1)).reverse =
          (gsTourBuild k β lnGbNat u m).reverse ++ [gsTourVal k β lnGbNat u (m + 1)] := by
        simp only [gsTourBuild, List.reverse_cons, gsTourBuild_headD_ce, gsTourVal]
      rw [hrev]
      rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · simp [List.getD_eq_getElem?_getD, hlen]
      · simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : r < (gsTourBuild k β lnGbNat u m).reverse.length)]
        simpa [List.getD_eq_getElem?_getD] using gsTourBuild_reverse_getD_ce k β lnGbNat u m r (by omega)

private theorem gsTourList_getD_ce (k β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) {r : Nat} (hr : r ≤ k) :
    (gsTourList k β lnGbNat u).getD r 0 = gsTourVal k β lnGbNat u r :=
  gsTourBuild_reverse_getD_ce k β lnGbNat u k r hr

private theorem gsInitList_getD_ce (k c0Nat : Nat) {r : Nat} (hr : r ≤ k) :
    (gsInitList k c0Nat).getD r 0 = c0Nat * (r * (k - r)) := by
  unfold gsInitList
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : r < k + 1)]

private theorem div_pred_mul_mono {s₁ s₂ a : Nat} (hs₁ : 1 ≤ s₁) (hle : s₁ ≤ s₂) :
    ((s₁ - 1) * a) / s₁ ≤ ((s₂ - 1) * a) / s₂ := by
  have hs₁_pos : 0 < s₁ := by omega
  have hs₂_pos : 0 < s₂ := by omega
  rw [Nat.le_div_iff_mul_le hs₂_pos]
  have h1 : (((s₁ - 1) * a) / s₁) * s₁ ≤ (s₁ - 1) * a := Nat.div_mul_le_self _ _
  have h2 : (((s₁ - 1) * a) / s₁) * s₂ * s₁ ≤ (s₂ - 1) * a * s₁ := by
    have hmul : (((s₁ - 1) * a) / s₁) * s₁ * s₂ ≤ (s₁ - 1) * a * s₂ :=
      Nat.mul_le_mul_right s₂ h1
    have hsub : (s₁ - 1) * s₂ ≤ (s₂ - 1) * s₁ := by
      have ha : s₁ * s₂ = (s₁ - 1) * s₂ + s₂ := by
        calc s₁ * s₂ = ((s₁ - 1) + 1) * s₂ := by rw [Nat.sub_add_cancel hs₁]
          _ = (s₁ - 1) * s₂ + s₂ := by rw [Nat.add_mul, Nat.one_mul]
      have hb : s₁ * s₂ = (s₂ - 1) * s₁ + s₁ := by
        calc s₁ * s₂ = s₂ * s₁ := Nat.mul_comm s₁ s₂
          _ = ((s₂ - 1) + 1) * s₁ := by rw [Nat.sub_add_cancel (by omega)]
          _ = (s₂ - 1) * s₁ + s₁ := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have h3 : (s₁ - 1) * a * s₂ ≤ (s₂ - 1) * a * s₁ := by
      calc (s₁ - 1) * a * s₂ = (s₁ - 1) * s₂ * a := by ring
        _ ≤ (s₂ - 1) * s₁ * a := Nat.mul_le_mul_right a hsub
        _ = (s₂ - 1) * a * s₁ := by ring
    calc (((s₁ - 1) * a) / s₁) * s₂ * s₁ = (((s₁ - 1) * a) / s₁) * s₁ * s₂ := by ring
      _ ≤ (s₁ - 1) * a * s₂ := hmul
      _ ≤ (s₂ - 1) * a * s₁ := h3
  exact Nat.le_of_mul_le_mul_right h2 hs₁_pos

private theorem gsTourVal_mono_k {k₁ k₂ β : Nat} (hk₁ : 2 ≤ k₁) (hk : k₁ ≤ k₂) (hβ : 2 ≤ β)
    (lnGbNat : Nat → Nat) (hmono : ∀ s₁ s₂, 2 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ β → lnGbNat s₁ ≤ lnGbNat s₂)
    (u₁ u₂ : List Nat) (hu₁k : u₁.getD k₁ 0 = 0)
    (hu : ∀ r ≤ k₁, u₁.getD r 0 ≤ u₂.getD r 0) :
    ∀ r ≤ k₁, gsTourVal k₁ β lnGbNat u₁ r ≤ gsTourVal k₂ β lnGbNat u₂ r
  | 0, _ => by simp [gsTourVal]
  | m + 1, hr => by
      rcases Nat.eq_or_lt_of_le hr with heq | hlt
      · simp [gsTourVal, heq]
      · have hlt2 : m + 1 < k₂ := by omega
        have hprev := gsTourVal_mono_k hk₁ hk hβ lnGbNat hmono u₁ u₂ hu₁k hu m (by omega)
        simp only [gsTourVal, hlt, hlt2, ↓reduceIte]
        set stop₁ := min (m + β) k₁
        set stop₂ := min (m + β) k₂
        set s₁ := stop₁ - m
        set s₂ := stop₂ - m
        have hs₁_ge2 : 2 ≤ s₁ := by omega
        have hs₁_le_s₂ : s₁ ≤ s₂ := by omega
        have hs₂_le_β : s₂ ≤ β := by omega
        have hln : lnGbNat s₁ ≤ lnGbNat s₂ := hmono s₁ s₂ hs₁_ge2 hs₁_le_s₂ hs₂_le_β
        have hfrac :
            ((s₁ - 1) * gsTourVal k₁ β lnGbNat u₁ m + u₁.getD stop₁ 0 + (s₁ - 1)) / s₁ ≤
            ((s₂ - 1) * gsTourVal k₂ β lnGbNat u₂ m + u₂.getD stop₂ 0 + (s₂ - 1)) / s₂ := by
          by_cases hmb : m + β ≤ k₁
          · have hst1 : stop₁ = m + β := by omega
            have hst2 : stop₂ = m + β := by omega
            have hs_eq : s₁ = s₂ := by omega
            have hu_st : u₁.getD stop₁ 0 ≤ u₂.getD stop₂ 0 := by
              rw [hst1, hst2]; exact hu (m + β) hmb
            rw [← hs_eq]
            exact Nat.div_le_div_right (by
              have hpm : (s₁ - 1) * gsTourVal k₁ β lnGbNat u₁ m ≤ (s₁ - 1) * gsTourVal k₂ β lnGbNat u₂ m :=
                Nat.mul_le_mul_left _ hprev
              omega)
          · have hst1 : stop₁ = k₁ := by omega
            have hu0 : u₁.getD stop₁ 0 = 0 := by rw [hst1]; exact hu₁k
            rw [hu0, Nat.add_zero]
            have hlhs : (s₁ - 1) * gsTourVal k₁ β lnGbNat u₁ m + (s₁ - 1) =
                (s₁ - 1) * (gsTourVal k₁ β lnGbNat u₁ m + 1) := by ring
            rw [hlhs]
            have hstep1 := div_pred_mul_mono (a := gsTourVal k₁ β lnGbNat u₁ m + 1) (by omega) hs₁_le_s₂
            have hstep2 : ((s₂ - 1) * (gsTourVal k₁ β lnGbNat u₁ m + 1)) / s₂ ≤
                ((s₂ - 1) * gsTourVal k₂ β lnGbNat u₂ m + u₂.getD stop₂ 0 + (s₂ - 1)) / s₂ := by
              apply Nat.div_le_div_right
              have hpm : (s₂ - 1) * gsTourVal k₁ β lnGbNat u₁ m ≤ (s₂ - 1) * gsTourVal k₂ β lnGbNat u₂ m :=
                Nat.mul_le_mul_left _ hprev
              have hring : (s₂ - 1) * (gsTourVal k₁ β lnGbNat u₁ m + 1) =
                  (s₂ - 1) * gsTourVal k₁ β lnGbNat u₁ m + (s₂ - 1) := by ring
              omega
            exact hstep1.trans hstep2
        omega

/-- Monotonicity of `gsIterList` in the lattice dimension `k`: checking a single dimension `n`
upper-bounds every smaller prefix dimension `k ≤ n`. -/
theorem gsIterList_mono_k {k₁ k₂ β c0Nat : Nat} (hk₁ : 2 ≤ k₁) (hk : k₁ ≤ k₂) (hβ : 2 ≤ β)
    (lnGbNat : Nat → Nat) (hmono : ∀ s₁ s₂, 2 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ β → lnGbNat s₁ ≤ lnGbNat s₂) :
    ∀ t, (gsIterList k₁ β c0Nat lnGbNat t).getD k₁ 0 = 0 ∧
      ∀ r ≤ k₁, (gsIterList k₁ β c0Nat lnGbNat t).getD r 0 ≤ (gsIterList k₂ β c0Nat lnGbNat t).getD r 0
  | 0 => by
      refine ⟨?_, fun r hr => ?_⟩
      · simp only [gsIterList, gsInitList_getD_ce k₁ c0Nat le_rfl, Nat.sub_self, Nat.mul_zero]
      · simp only [gsIterList, gsInitList_getD_ce k₁ c0Nat hr, gsInitList_getD_ce k₂ c0Nat (hr.trans hk)]
        exact Nat.mul_le_mul_left c0Nat (Nat.mul_le_mul_left r (by omega))
  | t + 1 => by
      rcases gsIterList_mono_k hk₁ hk hβ lnGbNat hmono t with ⟨hu₁k, hu⟩
      refine ⟨?_, fun r hr => ?_⟩
      · simp only [gsIterList, gsTourList_getD_ce k₁ β lnGbNat _ le_rfl]
        cases hk1' : k₁ with
        | zero => omega
        | succ m => simp [gsTourVal]
      · simp only [gsIterList, gsTourList_getD_ce k₁ β lnGbNat _ hr,
          gsTourList_getD_ce k₂ β lnGbNat _ (hr.trans hk)]
        exact gsTourVal_mono_k hk₁ hk hβ lnGbNat hmono _ _ hu₁k hu r hr

/-- Fast single-dimension Cohn–Elkies Gauss–Seidel vector theorem: only evaluates `gsIterList`
at the top dimension `n`, using `gsIterList_mono_k` to cover all `β < k ≤ n`. -/
theorem bkzRunRel_hermiteShortVector_ce_gs_vec_mono
    {n k β : Nat} {hk : 1 ≤ k} (hkn : k ≤ n) {hβ : 2 ≤ β} (hβ49 : β ≤ 49)
    {T : Nat} (hT : 1 ≤ T) (gammaNum gammaDen : Nat) (hden : 0 < gammaDen)
    (hdim1 : gammaDen ≤ gammaNum)
    (hsmall : gammaBarRatCE β ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (m p : Nat) (hm : 0 < m) (xHiNum : Nat)
    (hvecN : (gsIterList n β 2525888 lnGbCENat T).getD 1 0 ≤ 512 * xHiNum)
    (hx_le : (xHiNum : Rat) / 65536 ≤ ((2 ^ p : Nat) : Rat))
    (hexp_le : expUpperRat m p ((xHiNum : Rat) / 65536) ≤ (gammaNum : Rat) / (gammaDen : Rat))
    (basis : Basis k) (hdet : basis.det ≠ 0)
    (bOut : Hex.Matrix Int k k)
    (hrun : BkzRunRel hk hβ (99 / 100) (by norm_num) (by norm_num) (bkzFromBasis basis) bOut T) :
    HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk⟩)[i]) := by
  have hvec : (List.range (n + 1)).all (fun j =>
      if β < j then decide ((gsIterList j β 2525888 lnGbCENat T).getD 1 0 ≤ 512 * xHiNum)
      else true) = true := by
    rw [List.all_eq_true]
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
    split_ifs with hβj
    · refine decide_eq_true ?_
      have hmono_k := (gsIterList_mono_k (k₁ := j) (k₂ := n) (β := β) (c0Nat := 2525888)
        (by omega) hjn hβ lnGbCENat (fun s₁ s₂ h1 h12 h2 => lnGbCENat_mono h1 h12 (h2.trans hβ49)) T).2 1 (by omega)
      exact hmono_k.trans hvecN
    · rfl
  exact bkzRunRel_hermiteShortVector_ce_gs_vec hkn hβ49 hT gammaNum gammaDen hden hdim1
    hsmall m p hm xHiNum hvec hx_le hexp_le basis hdet bOut hrun

#print axioms bkzRunRel_hermiteShortVector_ce_gs_vec
#print axioms bkzRunRel_hermiteShortVector_ce_gs_vec_mono

end HermiteSVP.Bkz
