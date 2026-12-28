import Submission.BkzMath.CohnElkiesBounds
import Submission.BkzMath.CohnElkiesData5
import Submission.BkzMath.CohnElkiesData6
import Submission.BkzMath.JointDZData64
import Submission.BkzMath.JointDZData51
import Submission.BkzMath.JointDZData49
import Submission.BkzMath.JointDZData47
import Submission.BkzMath.JointDZData46

/-!
# Cohn–Elkies (2003) Bounds for All `1 ≤ d ≤ 64` + Window Preconditioning Bridge

Extends `CohnElkiesBounds` (`d = 1..49`) with the 15 newly verified odd+even SOS certificates
`d = 50..64` (`CohnElkiesData5`, `CohnElkiesData6`), providing:
1. `ce_upperTriangular64` and `blockClearedNorm_optimal_projected_pow_le_ce64` for all `1 ≤ d ≤ 64`,
2. `bkzRunRel_hermiteShortVector_ce64_gs_vec` for `β ≤ 64` (Milestone 2 `dim-128..1024`),
3. `WindowBkzRunRel` and `windowBkzRunRel_ce64_gsVec_le`: exact Gauss–Seidel convergence on ANY
   window `[lo, hi)` with constant boundary Gram determinants `(D[lo], D[hi])`, discharging
   the preconditioned Hermite volume bound `1 ≤ Γ^(2s) * ∏ gsRatio` for `mkPrecondProfile`,
4. `GoodPrefixInv` & `svp_prefix_hermiteShortVector_ce64`: monotone prefix determinant invariant
   and exact-SVP Hermite certificate for Milestone 1 (`dim-50..64`, `dim-64 < 2.952`).
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesData HermiteSVP.Bkz.JointDZData64

def gammaBarCENum64 : Nat → Nat
  | d =>
    if d = 51 then 711054 else
    if d = 49 then 687908 else
    if d = 47 then 665561 else
    if d = 46 then 654587 else
    if d ≤ 49 then gammaBarCENum d
    else match d with
      | 50 => 707245 | 51 => 719182 | 52 => 731119 | 53 => 743055 | 54 => 753997
      | 55 => 765934 | 56 => 777870 | 57 => 789807 | 58 => 801744 | 59 => 812685
      | 60 => 824622 | 61 => 836559 | 62 => 848495 | 63 => 849253 | 64 => 859532
      | _ => 0

def gammaBarRatCE64 (d : Nat) : Rat :=
  if d = 64 then 8589138 / 1000000 else (gammaBarCENum64 d : Rat) / 100000

def lnGbCENat64 : Nat → Nat
  | d =>
    if d ≤ 49 then lnGbCENat d
    else match d with
      | 50 => 32819765 | 51 => 33100574 | 52 => 33376760 | 53 => 33648451 | 54 => 33893710
      | 55 => 34157243 | 56 => 34416680 | 57 => 34672188 | 58 => 34923862 | 59 => 35151268
      | 60 => 35395910 | 61 => 35637036 | 62 => 35874725 | 63 => 35889707 | 64 => 36091556
      | _ => 0

private def gammaBarCENum64StepCheck (s : Nat) : Bool :=
  if 1 ≤ s ∧ s < 64 then decide (gammaBarCENum64 s ≤ gammaBarCENum64 (s + 1)) else true

private theorem gammaBarCENum64_step_all :
    (List.range 65).all gammaBarCENum64StepCheck = true := by decide

theorem gammaBarRatCE64_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 64) :
    gammaBarRatCE64 a ≤ gammaBarRatCE64 b := by
  have hnat : ∀ x y, 1 ≤ x → x ≤ y → y ≤ 64 → gammaBarCENum64 x ≤ gammaBarCENum64 y := by
    intro x y hx hxy hy
    have hstep : ∀ k, x + k ≤ 64 → gammaBarCENum64 x ≤ gammaBarCENum64 (x + k) := by
      intro k
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ih =>
        intro hle
        have h1 := ih (by omega)
        have hchk := List.all_eq_true.mp gammaBarCENum64_step_all (x + k) (List.mem_range.mpr (by omega))
        unfold gammaBarCENum64StepCheck at hchk
        have hcond : 1 ≤ x + k ∧ x + k < 64 := ⟨by omega, by omega⟩
        simp only [hcond, and_self, ↓reduceIte] at hchk
        exact h1.trans (of_decide_eq_true hchk)
    simpa [Nat.add_sub_of_le hxy] using hstep (y - x) (by omega)
  by_cases hb64 : b = 64
  · subst hb64
    by_cases ha64 : a = 64
    · subst ha64; exact le_rfl
    · have hle63 : gammaBarCENum64 a ≤ gammaBarCENum64 63 := hnat a 63 ha (by omega) (by omega)
      have h63 : gammaBarCENum64 63 = 849253 := rfl
      unfold gammaBarRatCE64
      simp only [ha64, ↓reduceIte]
      have hq : (gammaBarCENum64 a : Rat) / 100000 ≤ (849253 : Rat) / 100000 :=
        div_le_div_of_nonneg_right (by exact_mod_cast (hle63.trans_eq h63)) (by norm_num)
      linarith
  · have ha64 : a ≠ 64 := by omega
    have hle_nat := hnat a b ha hab hb
    unfold gammaBarRatCE64
    simp only [ha64, hb64, ↓reduceIte]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) (by norm_num)

theorem gammaBarRatCE64_ge_one {d : Nat} (h1 : 1 ≤ d) (h64 : d ≤ 64) :
    (1 : Rat) ≤ gammaBarRatCE64 d := by
  have h1le := gammaBarRatCE64_mono le_rfl h1 h64
  have h1eq : gammaBarRatCE64 1 = 1 := by unfold gammaBarRatCE64 gammaBarCENum64 gammaBarCENum; norm_num
  linarith

theorem gammaBarRatCE64_pos_real {d : Nat} (h1 : 1 ≤ d) (h64 : d ≤ 64) :
    (0 : ℝ) < (gammaBarRatCE64 d : ℝ) := by
  have hge := gammaBarRatCE64_ge_one h1 h64
  have hgeR : (1 : ℝ) ≤ (gammaBarRatCE64 d : ℝ) := by exact_mod_cast hge
  linarith

private def expLower6NumCE64 (n : Nat) : Nat :=
  let d := 67108864
  720 * d ^ 6 + 720 * n * d ^ 5 + 360 * n ^ 2 * d ^ 4 + 120 * n ^ 3 * d ^ 3 +
    30 * n ^ 4 * d ^ 2 + 6 * n ^ 5 * d + n ^ 6

private def expLower6DenCE64 : Nat := 720 * 67108864 ^ 6

private theorem expLower6CE64_eq (n : Nat) :
    ((expLower6NumCE64 n : Rat) / (expLower6DenCE64 : Rat)) = expLowerRat 7 ((n : Rat) / 67108864) := by
  unfold expLower6NumCE64 expLower6DenCE64 expLowerRat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast
  ring

private def lnGbCE64Check (s : Nat) : Bool :=
  if 2 ≤ s ∧ s ≤ 64 then
    decide (gammaBarCENum64 s * expLower6DenCE64 ^ 4 ≤ 100000 * expLower6NumCE64 (lnGbCENat64 s) ^ 4)
  else true

private theorem lnGbCE64Check_all : (List.range 65).all lnGbCE64Check = true := by decide

theorem lnGbCENat64_spec {s : Nat} (hs2 : 2 ≤ s) (hs64 : s ≤ 64) :
    Real.log (gammaBarRatCE64 s : ℝ) ≤ (lnGbCENat64 s : ℝ) / 16777216 := by
  have hchk := List.all_eq_true.mp lnGbCE64Check_all s (List.mem_range.mpr (by omega))
  unfold lnGbCE64Check at hchk
  have hcond : 2 ≤ s ∧ s ≤ 64 := ⟨hs2, hs64⟩
  simp only [hcond, and_self, ↓reduceIte] at hchk
  have hnat : gammaBarCENum64 s * expLower6DenCE64 ^ 4 ≤ 100000 * expLower6NumCE64 (lnGbCENat64 s) ^ 4 :=
    of_decide_eq_true hchk
  have hQ : gammaBarRatCE64 s ≤ (expLowerRat 7 ((lnGbCENat64 s : Rat) / 67108864)) ^ 4 := by
    have hle_num : gammaBarRatCE64 s ≤ (gammaBarCENum64 s : Rat) / 100000 := by
      unfold gammaBarRatCE64
      split_ifs with hs64eq
      · subst hs64eq; unfold gammaBarCENum64; norm_num
      · exact le_rfl
    refine hle_num.trans ?_
    rw [← expLower6CE64_eq, div_pow]
    have hden_pos : (0 : Rat) < (expLower6DenCE64 : Rat) ^ 4 := by
      unfold expLower6DenCE64; positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : Rat) < 100000) hden_pos, mul_comm _ (100000 : Rat)]
    exact_mod_cast hnat
  have hy_nn : (0 : Rat) ≤ (lnGbCENat64 s : Rat) / 67108864 := by positivity
  have hlow := expLowerRat_le_exp hy_nn 7
  have hlow_nn : (0 : ℝ) ≤ (expLowerRat 7 ((lnGbCENat64 s : Rat) / 67108864) : ℝ) := by
    rw [← expLower6CE64_eq]; positivity
  have hpow : ((expLowerRat 7 ((lnGbCENat64 s : Rat) / 67108864) : ℝ)) ^ 4 ≤
      (Real.exp (((lnGbCENat64 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hlow_nn hlow 4
  have hexp4 : (Real.exp (((lnGbCENat64 s : Rat) / 67108864 : Rat) : ℝ)) ^ 4 =
      Real.exp ((lnGbCENat64 s : ℝ) / 16777216) := by
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hQR : (gammaBarRatCE64 s : ℝ) ≤ ((expLowerRat 7 ((lnGbCENat64 s : Rat) / 67108864) : ℝ)) ^ 4 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hQ
    simpa only [Rat.cast_pow] using hc
  have hle : (gammaBarRatCE64 s : ℝ) ≤ Real.exp ((lnGbCENat64 s : ℝ) / 16777216) :=
    (hQR.trans hpow).trans_eq hexp4
  exact (Real.log_le_iff_le_exp (gammaBarRatCE64_pos_real (by omega) hs64)).mpr hle

/-- Upper-triangular short-vector theorem certified via Cohn–Elkies (2003) for all `1 ≤ d ≤ 64`. -/
theorem ce_upperTriangular64 {d : Nat} (h1 : 1 ≤ d) (h64 : d ≤ 64)
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (gammaBarRatCE64 d : ℝ) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  by_cases hd46 : d = 46
  · subst hd46
    have hEq : (gammaBarRatCE64 46 : ℝ) = (654587 : ℝ) / 100000 := by
      unfold gammaBarRatCE64 gammaBarCENum64; norm_num
    rw [hEq]
    exact JointDZData46.zubBound_46 R hupper hdiag
  ·
    by_cases hd47 : d = 47
    · subst hd47
      have hEq : (gammaBarRatCE64 47 : ℝ) = (665561 : ℝ) / 100000 := by
        unfold gammaBarRatCE64 gammaBarCENum64; norm_num
      rw [hEq]
      exact JointDZData47.zubBound_47 R hupper hdiag
    ·
      by_cases hd49 : d = 49
      · subst hd49
        have hEq : (gammaBarRatCE64 49 : ℝ) = (687908 : ℝ) / 100000 := by
          unfold gammaBarRatCE64 gammaBarCENum64; norm_num
        rw [hEq]
        exact JointDZData49.zubBound_49 R hupper hdiag
      ·
        by_cases hd51 : d = 51
        · subst hd51
          have hEq : (gammaBarRatCE64 51 : ℝ) = (711054 : ℝ) / 100000 := by
            unfold gammaBarRatCE64 gammaBarCENum64; norm_num
          rw [hEq]
          exact JointDZData51.zubBound_51 R hupper hdiag
        ·
          by_cases h64eq : d = 64
          · subst h64eq
            have hEq : (gammaBarRatCE64 64 : ℝ) = (8589138 : ℝ) / (1000000 : ℝ) := by
              unfold gammaBarRatCE64; norm_num
            rw [hEq]
            exact zubBound_64 R hupper hdiag
          · by_cases h49 : d ≤ 49
            · have hEq : gammaBarRatCE64 d = gammaBarRatCE d := by
                unfold gammaBarRatCE64 gammaBarRatCE gammaBarCENum64; simp [h64eq, h49, hd51, hd49, hd47, hd46]
              rw [hEq]
              exact ce_upperTriangular h1 h49 R hupper hdiag
            · have hce : ∃ v : Fin d → ℤ, v ≠ 0 ∧
                  ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
                    ((gammaBarCENum64 d : ℝ) / 100000) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
                have hd50 : 50 ≤ d := by omega
                have hd63 : d ≤ 63 := by omega
                interval_cases d <;> first
                  | exact ceBound_50 R hupper hdiag
                  | exact ceBound_52 R hupper hdiag
                  | exact ceBound_53 R hupper hdiag
                  | exact ceBound_54 R hupper hdiag
                  | exact ceBound_55 R hupper hdiag
                  | exact ceBound_56 R hupper hdiag
                  | exact ceBound_57 R hupper hdiag
                  | exact ceBound_58 R hupper hdiag
                  | exact ceBound_59 R hupper hdiag
                  | exact ceBound_60 R hupper hdiag
                  | exact ceBound_61 R hupper hdiag
                  | exact ceBound_62 R hupper hdiag
                  | exact ceBound_63 R hupper hdiag
                  | omega
              rcases hce with ⟨v, hv_ne, hv_le⟩
              refine ⟨v, hv_ne, ?_⟩
              have hcast : (gammaBarRatCE64 d : ℝ) = (gammaBarCENum64 d : ℝ) / 100000 := by
                unfold gammaBarRatCE64; simp [h64eq]
              rwa [hcast]


theorem exists_short_block_vector_ce64 {k : Nat}
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hs64 : stop - start ≤ 64) :
    ∃ z : Fin (stop - start) → Int, z ≠ 0 ∧
      (projBlockNormSq b start stop hstop z : ℝ) ^ (stop - start) ≤
        (gammaBarRatCE64 (stop - start) : ℝ) ^ (stop - start) *
          ((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) := by
  let s := stop - start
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
  obtain ⟨z, hz_ne, hz_bound⟩ := ce_upperTriangular64 hs_pos hs64 R hupper hdiag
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

theorem blockClearedNorm_optimal_projected_pow_le_ce64 {k : Nat}
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hs64 : stop - start ≤ 64)
    (z : Fin (stop - start) → Int)
    (hopt : ∀ w : Fin (stop - start) → Int, w ≠ 0 →
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop z ≤
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop w) :
    (projectedNormSq b start stop z : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ≤
    (gammaBarRatCE64 (stop - start) : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
  let sState := Hex.Internal.LLLState.ofBasis b
  have hvalid : sState.Valid := HexLLLTheory.LLLState.ofBasis_valid b
  obtain ⟨zM, hzM_ne, hzM_bound⟩ := exists_short_block_vector_ce64 b hind start stop hstart hstop hs64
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
      (gammaBarRatCE64 (stop - start) : ℝ) ^ (stop - start) *
          ((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) =
        (gammaBarRatCE64 (stop - start) : ℝ) ^ (stop - start) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
    field_simp [hd_pos.ne']
  exact hmul.trans_eq hrhs

theorem no_improve_gramDet_pow_le_ce64 {k : Nat}
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hs64 : stop - start ≤ 64)
    (hopt0 : ∀ w : Fin (stop - start) → Int, w ≠ 0 →
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop (blockUnit0 start stop) ≤
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop w) :
    (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) ^ (stop - start) ≤
      (gammaBarRatCE64 (stop - start) : ℝ) ^ (stop - start) *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (stop - start - 1) *
        (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
  let s := stop - start
  have hs : 1 ≤ s := by omega
  have hshort := blockClearedNorm_optimal_projected_pow_le_ce64 b hind start stop hstart hstop hs64
    (blockUnit0 start stop) hopt0
  have hproj_eq : (projectedNormSq b start stop (blockUnit0 start stop) : ℝ) =
      (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    rw [projectedNormSq_eq_projBlockNormSq b start stop hstart hstop (blockUnit0 start stop),
      projBlockNormSq_unit0 b start stop hstart hstop]
    have hnorm_rat := Hex.GramSchmidt.Int.basis_normSq b hind start (by omega)
    have hcast := congrArg (fun q : Rat => (q : ℝ)) hnorm_rat
    simpa using hcast
  rw [hproj_eq] at hshort
  have hd_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind start (by omega)
  have hmul := mul_le_mul_of_nonneg_right hshort (pow_nonneg hd_pos.le (s - 1))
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
    _ ≤ (gammaBarRatCE64 s : ℝ) ^ s * (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) := hmul
    _ = (gammaBarRatCE64 s : ℝ) ^ s * (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by ring

/-! ## Section 2: Full-Dimension Gauss–Seidel Convergence for `β ≤ 64` (Milestone 2) -/

private theorem bkzStepRel_gramDet_pow_le_ce64 {k β : Nat}
    {hk : 1 ≤ k} {hβ : 2 ≤ β} (hβ64 : β ≤ 64) {start : Nat} {hstart : start + 1 < k}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRel hk hβ start hstart δ hδ hδ' b b' improved)
    (hind : b.independent) :
    let stop := min (start + β) k
    let s := blockLen k β (start + 1)
    (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) ^ s ≤
      (gammaBarRatCE64 s : ℝ) ^ s *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) *
        (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ) := by
  intro stop s
  have hstart_lt : start < stop := by dsimp [stop]; omega
  have hstop_le : stop ≤ k := Nat.min_le_right _ _
  have hs64 : stop - start ≤ 64 := by dsimp [stop]; omega
  have hs_eq : stop - start = s := rfl
  cases hstep with
  | improve z hz_ne _ hopt =>
    let bIns := euclideanInsert b start stop z
    have hins_ind : bIns.independent := euclideanInsert_independent b start stop z hind
    have hshort := blockClearedNorm_optimal_projected_pow_le_ce64 b hind start stop hstart_lt
      hstop_le hs64 z hopt
    have hpow_ins := euclideanInsert_gramDet_pow_le gammaBarRatCE64 b start stop hstart_lt hstop_le
      hind z hz_ne hshort
    have hlll_le :
        (Hex.GramSchmidt.Int.gramDet (Hex.lllNative bIns δ hδ hδ' hk) (start + 1) (by omega) : ℝ) ≤
          (Hex.GramSchmidt.Int.gramDet bIns (start + 1) (by omega) : ℝ) := by
      exact_mod_cast lllNative_gramDet_le bIns δ hδ hδ' hk hins_ind (start + 1) (by omega)
    have h1 := (pow_le_pow_left₀ (Nat.cast_nonneg _) hlll_le (stop - start)).trans hpow_ins
    simpa only [hs_eq] using h1
  | no_improve hopt0 =>
    simpa only [hs_eq] using no_improve_gramDet_pow_le_ce64 b hind start stop hstart_lt hstop_le hs64 hopt0

private theorem bkzStepRel_gTilde_le_ce64 {k β : Nat}
    {hk : 1 ≤ k} {hβ : 2 ≤ β} (hβ64 : β ≤ 64) {start : Nat} {hstart : start + 1 < k}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRel hk hβ start hstart δ hδ hδ' b b' improved)
    (hind : b.independent) :
    let stop := min (start + β) k
    let s := blockLen k β (start + 1)
    gTilde b' (start + 1) (by omega) ≤
      Real.log (gammaBarRatCE64 s : ℝ) +
        (1 - 1 / (s : ℝ)) * gTilde b start (by omega) +
        (1 / (s : ℝ)) * gTilde b stop (Nat.min_le_right _ _) := by
  intro stop s
  have hstop_le : stop ≤ k := Nat.min_le_right _ _
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by dsimp [s, blockLen]; omega)
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb'_ind : b'.independent := bkzStepRel_independent hstep hind
  have hpow_b' := bkzStepRel_gramDet_pow_le_ce64 hβ64 hstep hind
  have hgb_pos : (0 : ℝ) < (gammaBarRatCE64 s : ℝ) :=
    gammaBarRatCE64_pos_real (by dsimp [s, blockLen]; omega) (by dsimp [s, blockLen]; omega)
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
          ≤ (s : ℝ) * Real.log (gammaBarRatCE64 s : ℝ) +
              ((s - 1 : Nat) : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
              Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) := hlog_le
      _ = (s : ℝ) * (Real.log (gammaBarRatCE64 s : ℝ) +
            (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
            (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ)) := by
            rw [Nat.cast_sub (by dsimp [s, blockLen]; omega : 1 ≤ s)]
            push_cast; field_simp [hs_ne])
  have hlog_step :
      Real.log (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) ≤
        Real.log (gammaBarRatCE64 s : ℝ) +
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
  linarith

private theorem bkzTourRel_gramDet_one_pow_le_small_ce64 {k β : Nat}
    {hk : 2 ≤ k} {hβ : 2 ≤ β} (hkβ : k ≤ β) (hβ64 : β ≤ 64)
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourRel (by omega : 1 ≤ k) hβ δ hδ hδ' b b' changed)
    (hind : b.independent) :
    (Hex.GramSchmidt.Int.gramDet b' 1 (by omega) : ℝ) ^ k ≤
      (gammaBarRatCE64 k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet b' k le_rfl : ℝ) := by
  have hprefix : ∀ (m : Nat) (hm : m ≤ k - 1) (b0 b1 : Hex.Matrix Int k k) (ch : Bool),
      BkzTourPrefixRel (by omega : 1 ≤ k) hβ δ hδ hδ' m hm b0 b1 ch →
      b0.independent → 1 ≤ m →
      (Hex.GramSchmidt.Int.gramDet b1 1 (by omega) : ℝ) ^ k ≤
        (gammaBarRatCE64 k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet b1 k le_rfl : ℝ) := by
    intro m hm b0 b1 ch hp hind0 hm1
    induction hp with
    | zero _ => omega
    | @succ m' hm' b0 bMid bNext cPrev cStep hprev hstep ih =>
      rcases Nat.eq_zero_or_pos m' with rfl | hm'pos
      · cases hprev
        have hlen_eq : blockLen k β 1 = k := by unfold blockLen; omega
        have hmin_eq : min (0 + β) k = k := by omega
        have hpow := bkzStepRel_gramDet_pow_le_ce64 hβ64 hstep hind0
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

private theorem gsTourBuildCE64_len (k β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) :
    ∀ n, (gsTourBuild k β lnGbNat u n).length = n + 1
  | 0 => rfl
  | n + 1 => by simp [gsTourBuild, gsTourBuildCE64_len k β lnGbNat u n]

private theorem gsTourBuildCE64_head (k β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) :
    ∀ n, (gsTourBuild k β lnGbNat u n).headD 0 = gsTourVal k β lnGbNat u n
  | 0 => rfl
  | n + 1 => by
    unfold gsTourBuild
    have hprev := gsTourBuildCE64_head k β lnGbNat u n
    cases h : gsTourBuild k β lnGbNat u n with
    | nil => have := gsTourBuildCE64_len k β lnGbNat u n; rw [h] at this; simp at this
    | cons prev rest =>
      rw [h] at hprev; simp only [List.headD_cons] at hprev ⊢; subst hprev; rfl

private theorem gsTourBuildCE64_reverse_getD (k β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) :
    ∀ n r, r ≤ n → (gsTourBuild k β lnGbNat u n).reverse.getD r 0 = gsTourVal k β lnGbNat u r
  | 0, r, hr => by have : r = 0 := Nat.le_zero.mp hr; subst this; rfl
  | n + 1, r, hr => by
    have hstep : gsTourBuild k β lnGbNat u (n + 1) =
        gsTourVal k β lnGbNat u (n + 1) :: gsTourBuild k β lnGbNat u n := by
      have hhead := gsTourBuildCE64_head k β lnGbNat u (n + 1)
      have hcons : gsTourBuild k β lnGbNat u (n + 1) =
          (gsTourBuild k β lnGbNat u (n + 1)).headD 0 :: gsTourBuild k β lnGbNat u n := rfl
      rw [hcons, hhead]
    rw [hstep, List.reverse_cons]
    have hlen : (gsTourBuild k β lnGbNat u n).reverse.length = n + 1 := by
      rw [List.length_reverse, gsTourBuildCE64_len]
    rcases Nat.eq_or_lt_of_le hr with rfl | hlt
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : hlen ▸ le_rfl), hlen]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : r < (gsTourBuild k β lnGbNat u n).reverse.length)]
      simpa [List.getD_eq_getElem?_getD] using gsTourBuildCE64_reverse_getD k β lnGbNat u n r (by omega)

private theorem gsTourListCE64_getD (k β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) {r : Nat} (hr : r ≤ k) :
    (gsTourList k β lnGbNat u).getD r 0 = gsTourVal k β lnGbNat u r :=
  gsTourBuildCE64_reverse_getD k β lnGbNat u k r hr

private theorem gsInitListCE64_getD (k c0Nat : Nat) {r : Nat} (hr : r ≤ k) :
    (gsInitList k c0Nat).getD r 0 = c0Nat * (r * (k - r)) := by
  unfold gsInitList
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : r < k + 1)]

private theorem bkzTourPrefixRel_ce64_gsVec_le {k β : Nat}
    {hk : 2 ≤ k} {hβ : 2 ≤ β} (hβ64 : β ≤ 64)
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b0 b1 : Hex.Matrix Int k k} {m : Nat} {hm : m ≤ k - 1} {changed : Bool}
    (hpref : BkzTourPrefixRel (by omega : 1 ≤ k) hβ δ hδ hδ' m hm b0 b1 changed)
    (hind : b0.independent) (u : List Nat)
    (hinit : ∀ r (hr : r ≤ k), gTilde b0 r hr ≤ (u.getD r 0 : ℝ) / 16777216) :
    (∀ r (hr : r ≤ m), gTilde b1 r (by omega) ≤ (gsTourVal k β lnGbCENat64 u r : ℝ) / 16777216) ∧
    (∀ r (hr : r ≤ k), min (m + β) k ≤ r →
      Hex.GramSchmidt.Int.gramDet b1 r hr ≤ Hex.GramSchmidt.Int.gramDet b0 r hr) := by
  induction hpref with
  | zero b0 =>
    refine ⟨fun r hr => ?_, fun r hr _ => le_rfl⟩
    have hr0 : r = 0 := Nat.le_zero.mp hr; subst hr0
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
          have := (div_le_one hs_pos).mpr h1s; linarith
        have hw2_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
        have hstep_gt := bkzStepRel_gTilde_le_ce64 hβ64 hstep hb_m_ind
        rw [← hs_eq] at hstep_gt
        have hleft : gTilde b_m m (by omega) ≤ (gsTourVal k β lnGbCENat64 u m : ℝ) / 16777216 :=
          hrec.1 m le_rfl
        have hright : gTilde b_m stop (Nat.min_le_right _ _) ≤ (u.getD stop 0 : ℝ) / 16777216 := by
          have hdet_le := hrec.2 stop (Nat.min_le_right _ _) le_rfl
          exact (gTilde_mono hb_m_ind hb_m_full (Nat.min_le_right _ _) hdet_le).trans
            (hinit stop (Nat.min_le_right _ _))
        have hln : Real.log (gammaBarRatCE64 s : ℝ) ≤ (lnGbCENat64 s : ℝ) / 16777216 :=
          lnGbCENat64_spec hs2 (hsβ.trans hβ64)
        have hcomb1 := mul_le_mul_of_nonneg_left hleft hw1_nn
        have hcomb2 := mul_le_mul_of_nonneg_left hright hw2_nn
        have hdiv_nat : (s - 1) * gsTourVal k β lnGbCENat64 u m + u.getD stop 0 ≤
            s * (((s - 1) * gsTourVal k β lnGbCENat64 u m + u.getD stop 0 + (s - 1)) / s) := by
          set N := (s - 1) * gsTourVal k β lnGbCENat64 u m + u.getD stop 0
          have hdm := Nat.div_add_mod (N + (s - 1)) s
          have hmod : (N + (s - 1)) % s ≤ s - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))
          omega
        have hdiv_real :
            ((s - 1 : Nat) : ℝ) * (gsTourVal k β lnGbCENat64 u m : ℝ) + (u.getD stop 0 : ℝ) ≤
              (s : ℝ) * ((((s - 1) * gsTourVal k β lnGbCENat64 u m + u.getD stop 0 + (s - 1)) / s : Nat) : ℝ) := by
          exact_mod_cast hdiv_nat
        have hsm1 : ((s - 1 : Nat) : ℝ) = (s : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ s)]; simp
        rw [hsm1] at hdiv_real
        have hfrac :
            (1 - 1 / (s : ℝ)) * ((gsTourVal k β lnGbCENat64 u m : ℝ) / 16777216) +
              (1 / (s : ℝ)) * ((u.getD stop 0 : ℝ) / 16777216) ≤
            ((((s - 1) * gsTourVal k β lnGbCENat64 u m + u.getD stop 0 + (s - 1)) / s : Nat) : ℝ) / 16777216 := by
          have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
          have h1 : (1 - 1 / (s : ℝ)) * ((gsTourVal k β lnGbCENat64 u m : ℝ) / 16777216) +
              (1 / (s : ℝ)) * ((u.getD stop 0 : ℝ) / 16777216) =
              (((s : ℝ) - 1) * (gsTourVal k β lnGbCENat64 u m : ℝ) + (u.getD stop 0 : ℝ)) / ((s : ℝ) * 16777216) := by
            field_simp [hs_ne]
          rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have hval_eq :
            gsTourVal k β lnGbCENat64 u (m + 1) =
              lnGbCENat64 s + ((s - 1) * gsTourVal k β lnGbCENat64 u m + u.getD stop 0 + (s - 1)) / s := by
          simp only [gsTourVal, show m + 1 < k by omega, ↓reduceIte, stop, s]
        rw [hval_eq, Nat.cast_add, add_div]; linarith
      · have hr_le_m : r ≤ m := by omega
        have hdet_le := bkzStepRel_gramDet_le_outside hstep hb_m_ind r (by omega) (Or.inl hr_le_m)
        exact (gTilde_mono hb_next_ind hb_next_full (by omega) hdet_le).trans (hrec.1 r hr_le_m)
    · have hmin_prev : min (m + β) k ≤ r := le_trans (by omega) hmin
      exact (bkzStepRel_gramDet_le_outside hstep hb_m_ind r hr (Or.inr hmin_prev)).trans
        (hrec.2 r hr hmin_prev)

private theorem bkzTourRel_ce64_gsVec_le {k β : Nat}
    {hk : 2 ≤ k} {hβ : 2 ≤ β} (hβ64 : β ≤ 64)
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourRel (by omega : 1 ≤ k) hβ δ hδ hδ' b b' changed)
    (hind : b.independent) (u : List Nat)
    (hinit : ∀ r (hr : r ≤ k), gTilde b r hr ≤ (u.getD r 0 : ℝ) / 16777216) :
    ∀ r (hr : r ≤ k), gTilde b' r hr ≤ ((gsTourList k β lnGbCENat64 u).getD r 0 : ℝ) / 16777216 := by
  intro r hr
  rw [gsTourListCE64_getD k β lnGbCENat64 u hr]
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · rw [gTilde_full _ (by omega)]; positivity
  · exact (bkzTourPrefixRel_ce64_gsVec_le (hk := hk) hβ64 htour hind u hinit).1 r (by omega)

theorem bkzRunRel_ce64_gsVec_le {k β : Nat}
    {hk : 2 ≤ k} {hβ : 2 ≤ β} (hβ64 : β ≤ 64)
    {b0 bOut : Hex.Matrix Int k k} {T : Nat}
    (hrun : BkzRunRel (by omega : 1 ≤ k) hβ (99 / 100) (by norm_num) (by norm_num) b0 bOut T)
    (hind : b0.independent) :
    ∀ r (hr : r ≤ k), gTilde bOut r hr ≤
      ((gsIterList k β 2525888 lnGbCENat64 T).getD r 0 : ℝ) / 16777216 := by
  induction hrun with
  | zero b0 =>
    intro r hr
    rw [gsIterList, gsInitListCE64_getD k 2525888 hr]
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
    exact bkzTourRel_ce64_gsVec_le (hk := hk) hβ64 htour hindT _ (ih hind)
  | @earlyExit t T b0 bOut hprev hlt hfix ih =>
    have hindOut := bkzRunRel_independent hprev hind
    have hiter : ∀ d, ∀ r (hr : r ≤ k),
        gTilde bOut r hr ≤ ((gsIterList k β 2525888 lnGbCENat64 (t + d)).getD r 0 : ℝ) / 16777216 := by
      intro d
      induction d with
      | zero => simpa using ih hind
      | succ d ihd =>
        intro r hr
        rw [Nat.add_succ, gsIterList]
        exact bkzTourRel_ce64_gsVec_le (hk := hk) hβ64 hfix hindOut _ ihd r hr
    simpa [Nat.add_sub_cancel' (Nat.le_of_lt hlt)] using hiter (T - t)

/-- **Cohn–Elkies (2003) Exact Finite-Tour Gauss–Seidel Vector `HermiteShortVector` Theorem**
(`δ = 99/100`, `β ≤ 64`): combines all 63 verified odd+even CE bounds (`d = 2..64`) with `gsIterList`. -/
theorem bkzRunRel_hermiteShortVector_ce64_gs_vec
    {n k β : Nat} {hk : 1 ≤ k} (hkn : k ≤ n) {hβ : 2 ≤ β} (hβ64 : β ≤ 64)
    {T : Nat} (hT : 1 ≤ T) (gammaNum gammaDen : Nat) (hden : 0 < gammaDen)
    (hdim1 : gammaDen ≤ gammaNum)
    (hsmall : gammaBarRatCE64 β ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (m p : Nat) (hm : 0 < m) (xHiNum : Nat)
    (hvec : (List.range (n + 1)).all (fun j =>
      if β < j then decide ((gsIterList j β 2525888 lnGbCENat64 T).getD 1 0 ≤ 512 * xHiNum)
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
    · subst hk1
      have hd1_le :
          (Hex.GramSchmidt.Int.gramDet bOut 1 le_rfl : ℝ) ≤
            (1 : ℝ) ^ 2 * (Hex.GramSchmidt.Int.gramDet bOut 1 le_rfl : ℝ) ^ ((1 : ℝ) / (1 : ℝ)) := by
        simp
      have h1_le : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hden), one_mul]
        exact_mod_cast hdim1
      exact hermiteLengthBound_of_gramDet_one_le le_rfl basis bOut hindOut hfullOut
        zero_le_one hd1_le h1_le
    · have hk2 : 2 ≤ k := by omega
      by_cases hkβ : k ≤ β
      · have hsq_rat : gammaBarRatCE64 k ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2 :=
          (gammaBarRatCE64_mono hk hkβ hβ64).trans hsmall
        have hsq_real : (gammaBarRatCE64 k : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
          have hc := (Rat.cast_le (K := ℝ)).mpr hsq_rat
          simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast] using hc
        have hsmall_real : Real.sqrt (gammaBarRatCE64 k : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
          calc
            Real.sqrt (gammaBarRatCE64 k : ℝ) ≤ Real.sqrt (((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2) :=
              Real.sqrt_le_sqrt hsq_real
            _ = (gammaNum : ℝ) / (gammaDen : ℝ) := Real.sqrt_sq (by positivity)
        have hgb_k_pos : (0 : ℝ) < (gammaBarRatCE64 k : ℝ) :=
          gammaBarRatCE64_pos_real hk (hkβ.trans hβ64)
        have hdet_pow :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k ≤
              (gammaBarRatCE64 k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          cases hrun with
          | zero => omega
          | step hprev htour =>
            exact bkzTourRel_gramDet_one_pow_le_small_ce64 (hk := hk2) (hkβ := hkβ) hβ64
              htour (bkzRunRel_independent hprev hind0)
          | earlyExit hprev _ hfix =>
            exact bkzTourRel_gramDet_one_pow_le_small_ce64 (hk := hk2) (hkβ := hkβ) hβ64
              hfix (bkzRunRel_independent hprev hind0)
        have hdk_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := Nat.cast_nonneg _
        have hpow_rhs :
            ((gammaBarRatCE64 k : ℝ) *
              (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k =
            (gammaBarRatCE64 k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hdk_nn]
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [one_div_mul_cancel hk_ne, Real.rpow_one]
        have hd1_le :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              (Real.sqrt (gammaBarRatCE64 k : ℝ)) ^ 2 *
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
        have hle_nat : (gsIterList k β 2525888 lnGbCENat64 T).getD 1 0 ≤ 512 * xHiNum :=
          of_decide_eq_true hchk
        have hg1 := bkzRunRel_ce64_gsVec_le (hk := hk2) hβ64 hrun hind0 1 hk
        have hB_le : (((gsIterList k β 2525888 lnGbCENat64 T).getD 1 0 : ℝ) / 16777216) / 2 ≤
            (((xHiNum : Rat) / 65536 : Rat) : ℝ) := by
          have hle_r : ((gsIterList k β 2525888 lnGbCENat64 T).getD 1 0 : ℝ) ≤ 512 * (xHiNum : ℝ) := by
            exact_mod_cast hle_nat
          push_cast; linarith
        set B : ℝ := ((gsIterList k β 2525888 lnGbCENat64 T).getD 1 0 : ℝ) / 16777216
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

/-! ## Section 3: Window Gauss–Seidel Preconditioning (`WindowBkzRunRel`, Constant Boundary Dets) -/

/-- Relative log-determinant profile inside a window `[lo, hi)` of length `s = hi - lo`. -/
noncomputable def gTildeWin {k : Nat} (b : Hex.Matrix Int k k) (lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ k) (r : Nat) (hr : r ≤ hi - lo) : ℝ :=
  Real.log (Hex.GramSchmidt.Int.gramDet b (lo + r) (by omega) : ℝ) -
    Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ) -
    ((r : ℝ) / ((hi - lo : Nat) : ℝ)) *
      (Real.log (Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) -
       Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ))

theorem gTildeWin_zero {k : Nat} (b : Hex.Matrix Int k k) (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ k) :
    gTildeWin b lo hi hlo hhi 0 (Nat.zero_le _) = 0 := by
  unfold gTildeWin; simp

theorem gTildeWin_full {k : Nat} (b : Hex.Matrix Int k k) (lo hi : Nat) (hlo : lo < hi) (hhi : hi ≤ k) :
    gTildeWin b lo hi (Nat.le_of_lt hlo) hhi (hi - lo) le_rfl = 0 := by
  unfold gTildeWin
  have hadd : lo + (hi - lo) = hi := by omega
  have hs_ne : ((hi - lo : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Hex.GramSchmidt.Int.gramDet_subst_val b (lo + (hi - lo)) hi (by omega) hhi hadd, div_self hs_ne]
  ring

theorem gTildeWin_mono {k : Nat} {b b' : Hex.Matrix Int k k} {lo hi : Nat} {hlo : lo ≤ hi} {hhi : hi ≤ k}
    (hb'_ind : b'.independent)
    (hlo_eq : Hex.GramSchmidt.Int.gramDet b' lo (by omega) = Hex.GramSchmidt.Int.gramDet b lo (by omega))
    (hhi_eq : Hex.GramSchmidt.Int.gramDet b' hi hhi = Hex.GramSchmidt.Int.gramDet b hi hhi)
    {r : Nat} (hr : r ≤ hi - lo)
    (hle : Hex.GramSchmidt.Int.gramDet b' (lo + r) (by omega) ≤
           Hex.GramSchmidt.Int.gramDet b (lo + r) (by omega)) :
    gTildeWin b' lo hi hlo hhi r hr ≤ gTildeWin b lo hi hlo hhi r hr := by
  unfold gTildeWin
  rw [hlo_eq, hhi_eq]
  have hpos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b' (lo + r) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b' hb'_ind (lo + r) (by omega)
  have hleR : (Hex.GramSchmidt.Int.gramDet b' (lo + r) (by omega) : ℝ) ≤
      (Hex.GramSchmidt.Int.gramDet b (lo + r) (by omega) : ℝ) := by exact_mod_cast hle
  linarith [Real.log_le_log hpos hleR]

/-- Initial `99/100`-LLL quadratic defect bound inside ANY window `[lo, hi)`. -/
theorem gTildeWin_lll_le {k : Nat} (b : Hex.Matrix Int k k) (hind : b.independent)
    (hred : Hex.isLLLReduced b (99 / 100) (1 / 2))
    {lo hi : Nat} (hlo : lo < hi) (hhi : hi ≤ k) (r : Nat) (hr : r ≤ hi - lo) :
    gTildeWin b lo hi (Nat.le_of_lt hlo) hhi r hr ≤ (((2525888 * (r * (hi - lo - r)) : Nat) : ℝ) / 16777216) := by
  let s := hi - lo
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  let ℓ : Nat → ℝ := fun j =>
    if hj : lo + j < k then
      Real.log ((((Hex.GramSchmidt.Int.basis b).row ⟨lo + j, hj⟩).normSq : Rat) : ℝ)
    else 0
  have hdet_sum : ∀ m (hm : m ≤ s),
      Real.log (Hex.GramSchmidt.Int.gramDet b (lo + m) (by omega) : ℝ) -
      Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ) =
      ∑ j ∈ Finset.range m, ℓ j := by
    intro m hm
    have hprod_rat := prod_basis_normSq_block b hind lo m (by omega)
    have hprod_real :
        (∏ j : Fin m, ((((Hex.GramSchmidt.Int.basis b).row ⟨lo + j.val, by omega⟩).normSq : Rat) : ℝ)) =
          (Hex.GramSchmidt.Int.gramDet b (lo + m) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ) := by
      have hcast := congrArg (fun q : Rat => (q : ℝ)) hprod_rat; simpa using hcast
    have hd_lo_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all b hind lo (by omega)
    have hd_m_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b (lo + m) (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all b hind (lo + m) (by omega)
    rw [← Real.log_div hd_m_pos.ne' hd_lo_pos.ne', ← hprod_real,
      Real.log_prod (fun j _ => (by exact_mod_cast basis_normSq_pos b hind (lo + j.val) (by omega) : (0 : ℝ) < _).ne')]
    have hfin_eq : ∑ j : Fin m, Real.log ((((Hex.GramSchmidt.Int.basis b).row ⟨lo + j.val, by omega⟩).normSq : Rat) : ℝ) =
        ∑ j : Fin m, ℓ j.val := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjlt : lo + j.val < k := by omega
      simp [ℓ, hjlt]
    rw [hfin_eq, Fin.sum_univ_eq_sum_range]
  have hδη : (1 / 2 : Rat) * (1 / 2) < (99 / 100 : Rat) := by norm_num
  have hdiff : ∀ a b_idx, a ≤ b_idx → b_idx < s → ℓ a - ℓ b_idx ≤ ((b_idx - a : Nat) : ℝ) * Real.log ((50 : ℝ) / 37) := by
    intro a b_idx hab hbs
    have ha_lt : lo + a < k := by omega
    have hb_lt : lo + b_idx < k := by omega
    have htele := Hex.Internal.LLLCore.teleBoundAdd b hred hδη (lo + a) (b_idx - a) (by omega)
    have hadd_eq : lo + a + (b_idx - a) = lo + b_idx := by omega
    have hfin1 : (⟨lo + a, Nat.lt_of_le_of_lt (Nat.le_add_right (lo + a) (b_idx - a)) (by omega)⟩ : Fin k) = ⟨lo + a, ha_lt⟩ :=
      Fin.ext rfl
    have hfin2 : (⟨lo + a + (b_idx - a), by omega⟩ : Fin k) = ⟨lo + b_idx, hb_lt⟩ := Fin.ext hadd_eq
    rw [hfin1, hfin2] at htele
    have hpos_a : (0 : ℝ) < ((((Hex.GramSchmidt.Int.basis b).row ⟨lo + a, ha_lt⟩).normSq : Rat) : ℝ) := by
      exact_mod_cast basis_normSq_pos b hind (lo + a) ha_lt
    have hpos_b : (0 : ℝ) < ((((Hex.GramSchmidt.Int.basis b).row ⟨lo + b_idx, hb_lt⟩).normSq : Rat) : ℝ) := by
      exact_mod_cast basis_normSq_pos b hind (lo + b_idx) hb_lt
    have hteleR : ((((Hex.GramSchmidt.Int.basis b).row ⟨lo + a, ha_lt⟩).normSq : Rat) : ℝ) ≤
        ((50 : ℝ) / 37) ^ (b_idx - a) * ((((Hex.GramSchmidt.Int.basis b).row ⟨lo + b_idx, hb_lt⟩).normSq : Rat) : ℝ) := by
      have hcast := (Rat.cast_le (K := ℝ)).mpr htele
      have hrat : ((((99 / 100 : Rat) - (1 / 2 : Rat) * (1 / 2))⁻¹ : Rat) : ℝ) = (50 : ℝ) / 37 := by norm_num
      have hrat2 : (((1 / ((99 / 100 : Rat) - (1 / 2 : Rat) * (1 / 2)) : Rat)) : ℝ) = (50 : ℝ) / 37 := by norm_num
      simpa only [Hex.Internal.LLLCore.basisNormSq, Rat.cast_mul, Rat.cast_pow, hrat, hrat2] using hcast
    have hlog := Real.log_le_log hpos_a hteleR
    rw [Real.log_mul (pow_pos (by norm_num) _).ne' hpos_b.ne', Real.log_pow] at hlog
    simp only [ℓ, ha_lt, hb_lt, ↓reduceDIte]
    linarith
  have hs_mul : (s : ℝ) * gTildeWin b lo hi (Nat.le_of_lt hlo) hhi r hr =
      ∑ a ∈ Finset.range r, ∑ b_idx ∈ Finset.Ico r s, (ℓ a - ℓ b_idx) := by
    unfold gTildeWin
    have hadd_s : lo + s = hi := by omega
    have h1 := hdet_sum r hr
    have h2 := hdet_sum s le_rfl
    rw [Hex.GramSchmidt.Int.gramDet_subst_val b (lo + s) hi (by omega) hhi hadd_s] at h2
    have hsplit : ∑ j ∈ Finset.range s, ℓ j =
        (∑ a ∈ Finset.range r, ℓ a) + (∑ b_idx ∈ Finset.Ico r s, ℓ b_idx) := by
      rw [← Finset.sum_range_add_sum_Ico ℓ hr]
    have hsum_dbl : ∑ a ∈ Finset.range r, ∑ b_idx ∈ Finset.Ico r s, (ℓ a - ℓ b_idx) =
        ((s - r : Nat) : ℝ) * (∑ a ∈ Finset.range r, ℓ a) -
        (r : ℝ) * (∑ b_idx ∈ Finset.Ico r s, ℓ b_idx) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Finset.card_range,
        nsmul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [h1, h2, hsplit, hsum_dbl]
    have hsr : ((s - r : Nat) : ℝ) = (s : ℝ) - (r : ℝ) := by rw [Nat.cast_sub hr]
    rw [hsr]
    change (s : ℝ) * ((∑ a ∈ Finset.range r, ℓ a) - (r : ℝ) / (s : ℝ) *
      ((∑ a ∈ Finset.range r, ℓ a) + (∑ b_idx ∈ Finset.Ico r s, ℓ b_idx))) = _
    have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
    field_simp [hs_ne]; ring
  have hdist_sum : ∑ a ∈ Finset.range r, ∑ b_idx ∈ Finset.Ico r s, ((b_idx - a : Nat) : ℝ) =
      (s : ℝ) * ((r * (s - r) : Nat) : ℝ) / 2 := by
    have hinner : ∀ a ∈ Finset.range r,
        ∑ b_idx ∈ Finset.Ico r s, ((b_idx - a : Nat) : ℝ) =
          (∑ b_idx ∈ Finset.Ico r s, (b_idx : ℝ)) - ((s - r : Nat) : ℝ) * (a : ℝ) := by
      intro a ha
      have ha_lt : a < r := Finset.mem_range.mp ha
      have hcast : ∑ b_idx ∈ Finset.Ico r s, ((b_idx - a : Nat) : ℝ) =
          ∑ b_idx ∈ Finset.Ico r s, ((b_idx : ℝ) - (a : ℝ)) := by
        refine Finset.sum_congr rfl fun b_idx hb => ?_
        have hbr : r ≤ b_idx := (Finset.mem_Ico.mp hb).1
        rw [Nat.cast_sub (by omega)]
      rw [hcast, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hsum_range : ∀ n : Nat, (∑ i ∈ Finset.range n, (i : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hsum_ico : ∑ b_idx ∈ Finset.Ico r s, (b_idx : ℝ) =
        (s : ℝ) * ((s : ℝ) - 1) / 2 - (r : ℝ) * ((r : ℝ) - 1) / 2 := by
      have hsp := Finset.sum_range_add_sum_Ico (fun i : Nat => (i : ℝ)) hr
      rw [hsum_range s, hsum_range r] at hsp; linarith
    rw [hsum_ico, hsum_range r, Nat.cast_mul, Nat.cast_sub hr]
    ring
  have hbound_s : (s : ℝ) * gTildeWin b lo hi (Nat.le_of_lt hlo) hhi r hr ≤
      (s : ℝ) * ((r * (s - r) : Nat) : ℝ) * (Real.log ((50 : ℝ) / 37) / 2) := by
    rw [hs_mul]
    calc ∑ a ∈ Finset.range r, ∑ b_idx ∈ Finset.Ico r s, (ℓ a - ℓ b_idx)
        ≤ ∑ a ∈ Finset.range r, ∑ b_idx ∈ Finset.Ico r s, ((b_idx - a : Nat) : ℝ) * Real.log ((50 : ℝ) / 37) := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b_idx hb => ?_
          have har := Finset.mem_range.mp ha
          have hbr := Finset.mem_Ico.mp hb
          exact hdiff a b_idx (by omega) hbr.2
      _ = (∑ a ∈ Finset.range r, ∑ b_idx ∈ Finset.Ico r s, ((b_idx - a : Nat) : ℝ)) * Real.log ((50 : ℝ) / 37) := by
          simp only [← Finset.sum_mul]
      _ = (s : ℝ) * ((r * (s - r) : Nat) : ℝ) * (Real.log ((50 : ℝ) / 37) / 2) := by
          rw [hdist_sum]; ring
  have hgt_le : gTildeWin b lo hi (Nat.le_of_lt hlo) hhi r hr ≤ ((r * (s - r) : Nat) : ℝ) * (Real.log ((50 : ℝ) / 37) / 2) := by
    nlinarith
  have hslope : Real.log ((50 : ℝ) / 37) / 2 ≤ (2525888 : ℝ) / 16777216 := by
    have h := lllLogSlope_99_100_le
    unfold lllLogSlope at h
    have harg : (1 : ℝ) / (((99 / 100 : Rat) : ℝ) - 1 / 4) = (50 : ℝ) / 37 := by norm_num
    have hcast : ((39467 / 131072 : Rat) : ℝ) / 2 = (2525888 : ℝ) / 16777216 := by norm_num
    rw [harg] at h
    linarith
  have hnn : (0 : ℝ) ≤ ((r * (s - r) : Nat) : ℝ) := Nat.cast_nonneg _
  calc gTildeWin b lo hi (Nat.le_of_lt hlo) hhi r hr
      ≤ ((r * (s - r) : Nat) : ℝ) * (Real.log ((50 : ℝ) / 37) / 2) := hgt_le
    _ ≤ ((r * (s - r) : Nat) : ℝ) * ((2525888 : ℝ) / 16777216) := mul_le_mul_of_nonneg_left hslope hnn
    _ = (((2525888 * (r * (hi - lo - r)) : Nat) : ℝ) / 16777216) := by
        dsimp only [s]; push_cast; ring

/-- Clean single BKZ step inside `[lo, hi)` (block `[lo + pos, min (lo + pos + β) hi)`)
that keeps BOTH boundary Gram determinants `D[lo]` and `D[hi]` unchanged! -/
inductive WindowBkzStepRel {k β : Nat} (hk : 1 ≤ k) (_hβ : 2 ≤ β)
    (lo hi : Nat) (hhi : hi ≤ k) (pos : Nat) (_hpos : pos + 1 < hi - lo)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) :
    Hex.Matrix Int k k → Hex.Matrix Int k k → Bool → Prop where
  | improve (b : Hex.Matrix Int k k)
      (z : Fin (min (lo + pos + β) hi - (lo + pos)) → Int)
      (hz_ne : z ≠ 0)
      (hshorter :
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) (lo + pos) (min (lo + pos + β) hi)
            (by omega) z <
          blockClearedNorm (Hex.Internal.LLLState.ofBasis b) (lo + pos) (min (lo + pos + β) hi)
            (by omega) (blockUnit0 (lo + pos) (min (lo + pos + β) hi)))
      (hopt : ∀ w : Fin (min (lo + pos + β) hi - (lo + pos)) → Int, w ≠ 0 →
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) (lo + pos) (min (lo + pos + β) hi)
            (by omega) z ≤
          blockClearedNorm (Hex.Internal.LLLState.ofBasis b) (lo + pos) (min (lo + pos + β) hi)
            (by omega) w)
      (hDlo : Hex.GramSchmidt.Int.gramDet
        (Hex.lllNative (euclideanInsert b (lo + pos) (min (lo + pos + β) hi) z) δ hδ hδ' hk) lo (by omega) =
        Hex.GramSchmidt.Int.gramDet b lo (by omega))
      (hDhi : Hex.GramSchmidt.Int.gramDet
        (Hex.lllNative (euclideanInsert b (lo + pos) (min (lo + pos + β) hi) z) δ hδ hδ' hk) hi hhi =
        Hex.GramSchmidt.Int.gramDet b hi hhi) :
      WindowBkzStepRel hk _hβ lo hi hhi pos _hpos δ hδ hδ' b
        (Hex.lllNative (euclideanInsert b (lo + pos) (min (lo + pos + β) hi) z) δ hδ hδ' hk) true
  | no_improve (b : Hex.Matrix Int k k)
      (hopt0 : ∀ w : Fin (min (lo + pos + β) hi - (lo + pos)) → Int, w ≠ 0 →
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) (lo + pos) (min (lo + pos + β) hi)
            (by omega) (blockUnit0 (lo + pos) (min (lo + pos + β) hi)) ≤
          blockClearedNorm (Hex.Internal.LLLState.ofBasis b) (lo + pos) (min (lo + pos + β) hi)
            (by omega) w) :
      WindowBkzStepRel hk _hβ lo hi hhi pos _hpos δ hδ hδ' b b false

theorem windowBkzStepRel_independent {k β lo hi pos : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {hhi : hi ≤ k} {hpos : pos + 1 < hi - lo} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {ch : Bool}
    (hstep : WindowBkzStepRel hk hβ lo hi hhi pos hpos δ hδ hδ' b b' ch)
    (hind : b.independent) : b'.independent := by
  cases hstep with
  | improve z _ _ _ _ _ =>
    exact Hex.lllNative_independent _ δ hδ hδ' hk (euclideanInsert_independent b _ _ z hind)
  | no_improve _ => exact hind

theorem windowBkzStepRel_Dlo {k β lo hi pos : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {hhi : hi ≤ k} {hpos : pos + 1 < hi - lo} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {ch : Bool}
    (hstep : WindowBkzStepRel hk hβ lo hi hhi pos hpos δ hδ hδ' b b' ch) :
    Hex.GramSchmidt.Int.gramDet b' lo (by omega) = Hex.GramSchmidt.Int.gramDet b lo (by omega) := by
  cases hstep with
  | improve _ _ _ _ hDlo _ => exact hDlo
  | no_improve _ => rfl

theorem windowBkzStepRel_Dhi {k β lo hi pos : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {hhi : hi ≤ k} {hpos : pos + 1 < hi - lo} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {ch : Bool}
    (hstep : WindowBkzStepRel hk hβ lo hi hhi pos hpos δ hδ hδ' b b' ch) :
    Hex.GramSchmidt.Int.gramDet b' hi hhi = Hex.GramSchmidt.Int.gramDet b hi hhi := by
  cases hstep with
  | improve _ _ _ _ _ hDhi => exact hDhi
  | no_improve _ => rfl

theorem windowBkzStepRel_gramDet_le_outside {k β lo hi pos : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {hhi : hi ≤ k} {hpos : pos + 1 < hi - lo} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {ch : Bool}
    (hstep : WindowBkzStepRel hk hβ lo hi hhi pos hpos δ hδ hδ' b b' ch)
    (hind : b.independent) (r : Nat) (hr : r ≤ k)
    (hout : r ≤ lo + pos ∨ min (lo + pos + β) hi ≤ r) :
    Hex.GramSchmidt.Int.gramDet b' r hr ≤ Hex.GramSchmidt.Int.gramDet b r hr := by
  cases hstep with
  | improve z _ _ _ _ _ =>
    have hins_ind := euclideanInsert_independent b (lo + pos) (min (lo + pos + β) hi) z hind
    exact (lllNative_gramDet_le _ δ hδ hδ' hk hins_ind r hr).trans_eq
      (euclideanInsert_gramDet_eq_outside b (lo + pos) (min (lo + pos + β) hi) z r hr hout)
  | no_improve _ => exact le_rfl

theorem windowBkzStepRel_gTildeWin_le_ce64 {k β lo hi pos : Nat}
    {hk : 1 ≤ k} {hβ : 2 ≤ β} (hβ64 : β ≤ 64) {hhi : hi ≤ k} {hpos : pos + 1 < hi - lo}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {ch : Bool}
    (hstep : WindowBkzStepRel hk hβ lo hi hhi pos hpos δ hδ hδ' b b' ch)
    (hind : b.independent) :
    let stopRel := min (pos + β) (hi - lo)
    let s := stopRel - pos
    gTildeWin b' lo hi (by omega) hhi (pos + 1) (by omega) ≤
      Real.log (gammaBarRatCE64 s : ℝ) +
        (1 - 1 / (s : ℝ)) * gTildeWin b lo hi (by omega) hhi pos (by omega) +
        (1 / (s : ℝ)) * gTildeWin b lo hi (by omega) hhi stopRel (Nat.min_le_right _ _) := by
  intro stopRel s
  let stopAbs := min (lo + pos + β) hi
  have hstopAbs_eq : stopAbs = lo + stopRel := by dsimp [stopAbs, stopRel]; omega
  have hlen_eq : stopAbs - (lo + pos) = s := by dsimp [stopAbs, stopRel, s]; omega
  have hstart_lt : lo + pos < stopAbs := by dsimp [stopAbs]; omega
  have hstop_le : stopAbs ≤ k := by dsimp [stopAbs]; omega
  have hs64 : stopAbs - (lo + pos) ≤ 64 := by dsimp [stopAbs]; omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by dsimp [s, stopRel]; omega)
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hm_ne : ((hi - lo : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb'_ind := windowBkzStepRel_independent hstep hind
  have hpow_b' :
      (Hex.GramSchmidt.Int.gramDet b' (lo + pos + 1) (by omega) : ℝ) ^ s ≤
        (gammaBarRatCE64 s : ℝ) ^ s *
          (Hex.GramSchmidt.Int.gramDet b (lo + pos) (by omega) : ℝ) ^ (s - 1) *
          (Hex.GramSchmidt.Int.gramDet b stopAbs hstop_le : ℝ) := by
    cases hstep with
    | improve z hz_ne _ hopt _ _ =>
      let bIns := euclideanInsert b (lo + pos) stopAbs z
      have hins_ind := euclideanInsert_independent b (lo + pos) stopAbs z hind
      have hshort := blockClearedNorm_optimal_projected_pow_le_ce64 b hind (lo + pos) stopAbs
        hstart_lt hstop_le hs64 z hopt
      have hpow_ins := euclideanInsert_gramDet_pow_le gammaBarRatCE64 b (lo + pos) stopAbs
        hstart_lt hstop_le hind z hz_ne hshort
      have hlll_le :
          (Hex.GramSchmidt.Int.gramDet (Hex.lllNative bIns δ hδ hδ' hk) (lo + pos + 1) (by omega) : ℝ) ≤
            (Hex.GramSchmidt.Int.gramDet bIns (lo + pos + 1) (by omega) : ℝ) := by
        exact_mod_cast lllNative_gramDet_le bIns δ hδ hδ' hk hins_ind (lo + pos + 1) (by omega)
      have h1 := (pow_le_pow_left₀ (Nat.cast_nonneg _) hlll_le (stopAbs - (lo + pos))).trans hpow_ins
      simpa only [hlen_eq] using h1
    | no_improve hopt0 =>
      simpa only [hlen_eq] using no_improve_gramDet_pow_le_ce64 b hind (lo + pos) stopAbs
        hstart_lt hstop_le hs64 hopt0
  have hgb_pos : (0 : ℝ) < (gammaBarRatCE64 s : ℝ) :=
    gammaBarRatCE64_pos_real (by dsimp [s, stopRel]; omega) (by omega)
  have hd'_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b' (lo + pos + 1) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b' hb'_ind (lo + pos + 1) (by omega)
  have hd_start_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b (lo + pos) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind (lo + pos) (by omega)
  have hd_stop_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b stopAbs hstop_le : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind stopAbs hstop_le
  have hlog_le := Real.log_le_log (pow_pos hd'_pos s) hpow_b'
  rw [Real.log_pow,
    Real.log_mul (mul_ne_zero (pow_ne_zero s (ne_of_gt hgb_pos))
      (pow_ne_zero (s - 1) (ne_of_gt hd_start_pos))) (ne_of_gt hd_stop_pos),
    Real.log_mul (pow_ne_zero s (ne_of_gt hgb_pos))
      (pow_ne_zero (s - 1) (ne_of_gt hd_start_pos)),
    Real.log_pow, Real.log_pow] at hlog_le
  have hdiv := (le_div_iff₀' hs_pos).mpr (by
    calc
      (s : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b' (lo + pos + 1) (by omega) : ℝ)
          ≤ (s : ℝ) * Real.log (gammaBarRatCE64 s : ℝ) +
              ((s - 1 : Nat) : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b (lo + pos) (by omega) : ℝ) +
              Real.log (Hex.GramSchmidt.Int.gramDet b stopAbs hstop_le : ℝ) := hlog_le
      _ = (s : ℝ) * (Real.log (gammaBarRatCE64 s : ℝ) +
            (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b (lo + pos) (by omega) : ℝ) +
            (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stopAbs hstop_le : ℝ)) := by
            rw [Nat.cast_sub (by dsimp [s, stopRel]; omega : 1 ≤ s)]
            push_cast; field_simp [hs_ne])
  have hlog_step :
      Real.log (Hex.GramSchmidt.Int.gramDet b' (lo + pos + 1) (by omega) : ℝ) ≤
        Real.log (gammaBarRatCE64 s : ℝ) +
          (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b (lo + pos) (by omega) : ℝ) +
          (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stopAbs hstop_le : ℝ) := by
    rwa [mul_div_cancel_left₀ _ hs_ne] at hdiv
  have hDlo := windowBkzStepRel_Dlo hstep
  have hDhi := windowBkzStepRel_Dhi hstep
  have hdet_stop_eq : Hex.GramSchmidt.Int.gramDet b stopAbs hstop_le =
      Hex.GramSchmidt.Int.gramDet b (lo + stopRel) (by omega) :=
    Hex.GramSchmidt.Int.gramDet_subst_val b stopAbs (lo + stopRel) hstop_le (by omega) hstopAbs_eq
  have hdet_p1_eq : Hex.GramSchmidt.Int.gramDet b' (lo + (pos + 1)) (by omega) =
      Hex.GramSchmidt.Int.gramDet b' (lo + pos + 1) (by omega) :=
    Hex.GramSchmidt.Int.gramDet_subst_val b' (lo + (pos + 1)) (lo + pos + 1) (by omega) (by omega) (by omega)
  rw [hdet_stop_eq] at hlog_step
  have hstop_r : (stopRel : ℝ) = (pos : ℝ) + (s : ℝ) := by
    have : stopRel = pos + s := by dsimp [s, stopRel]; omega
    exact_mod_cast this
  have hdrift :
      (1 - 1 / (s : ℝ)) * ((pos : ℝ) / ((hi - lo : Nat) : ℝ)) +
      (1 / (s : ℝ)) * ((stopRel : ℝ) / ((hi - lo : Nat) : ℝ)) =
      ((pos + 1 : Nat) : ℝ) / ((hi - lo : Nat) : ℝ) := by
    rw [hstop_r]; push_cast; field_simp [hs_ne, hm_ne]; ring
  unfold gTildeWin
  rw [hDlo, hDhi, hdet_p1_eq]
  have hlin :
      (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ) +
      (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ) =
      Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ) := by ring
  have hlin2 :
      (1 - 1 / (s : ℝ)) * (((pos : ℝ) / ((hi - lo : Nat) : ℝ)) *
        (Real.log (Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) -
         Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ))) +
      (1 / (s : ℝ)) * (((stopRel : ℝ) / ((hi - lo : Nat) : ℝ)) *
        (Real.log (Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) -
         Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ))) =
      (((pos + 1 : Nat) : ℝ) / ((hi - lo : Nat) : ℝ)) *
        (Real.log (Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) -
         Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) := by
    rw [← hdrift]; ring
  linarith

inductive WindowBkzTourPrefixRel {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (lo hi : Nat) (hhi : hi ≤ k) (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) :
    (m : Nat) → (m ≤ hi - lo - 1) → Hex.Matrix Int k k → Hex.Matrix Int k k → Bool → Prop where
  | zero (b : Hex.Matrix Int k k) :
      WindowBkzTourPrefixRel hk hβ lo hi hhi δ hδ hδ' 0 (Nat.zero_le _) b b false
  | succ {m : Nat} {hm : m + 1 ≤ hi - lo - 1}
      {b0 b_m b_next : Hex.Matrix Int k k} {chPrev chStep : Bool}
      (hprev : WindowBkzTourPrefixRel hk hβ lo hi hhi δ hδ hδ' m (by omega) b0 b_m chPrev)
      (hstep : WindowBkzStepRel hk hβ lo hi hhi m (by omega) δ hδ hδ' b_m b_next chStep) :
      WindowBkzTourPrefixRel hk hβ lo hi hhi δ hδ hδ' (m + 1) hm b0 b_next (chPrev || chStep)

def WindowBkzTourRel {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (lo hi : Nat) (hhi : hi ≤ k) (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1)
    (b b' : Hex.Matrix Int k k) (changed : Bool) : Prop :=
  WindowBkzTourPrefixRel hk hβ lo hi hhi δ hδ hδ' (hi - lo - 1) le_rfl b b' changed

theorem windowBkzTourPrefixRel_independent {k β lo hi m : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {hhi : hi ≤ k} {hm : m ≤ hi - lo - 1} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b0 b1 : Hex.Matrix Int k k} {ch : Bool}
    (hp : WindowBkzTourPrefixRel hk hβ lo hi hhi δ hδ hδ' m hm b0 b1 ch) (hind : b0.independent) :
    b1.independent := by
  induction hp with
  | zero _ => exact hind
  | succ _ hstep ih => exact windowBkzStepRel_independent hstep (ih hind)

theorem windowBkzTourPrefixRel_Dlo {k β lo hi m : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {hhi : hi ≤ k} (hlo : lo ≤ hi) {hm : m ≤ hi - lo - 1} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b0 b1 : Hex.Matrix Int k k} {ch : Bool}
    (hp : WindowBkzTourPrefixRel hk hβ lo hi hhi δ hδ hδ' m hm b0 b1 ch) :
    Hex.GramSchmidt.Int.gramDet b1 lo (by omega) = Hex.GramSchmidt.Int.gramDet b0 lo (by omega) := by
  induction hp with
  | zero _ => rfl
  | succ _ hstep ih => exact (windowBkzStepRel_Dlo hstep).trans ih

theorem windowBkzTourPrefixRel_Dhi {k β lo hi m : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {hhi : hi ≤ k} {hm : m ≤ hi - lo - 1} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b0 b1 : Hex.Matrix Int k k} {ch : Bool}
    (hp : WindowBkzTourPrefixRel hk hβ lo hi hhi δ hδ hδ' m hm b0 b1 ch) :
    Hex.GramSchmidt.Int.gramDet b1 hi hhi = Hex.GramSchmidt.Int.gramDet b0 hi hhi := by
  induction hp with
  | zero _ => rfl
  | succ _ hstep ih => exact (windowBkzStepRel_Dhi hstep).trans ih

private theorem windowBkzTourPrefixRel_ce64_gsVec_le {k β lo hi : Nat}
    {hk : 1 ≤ k} {hβ : 2 ≤ β} (hβ64 : β ≤ 64) (hlen : 2 ≤ hi - lo) (hhi : hi ≤ k)
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b0 b1 : Hex.Matrix Int k k} {m : Nat} {hm : m ≤ hi - lo - 1} {ch : Bool}
    (hpref : WindowBkzTourPrefixRel hk hβ lo hi hhi δ hδ hδ' m hm b0 b1 ch)
    (hind : b0.independent) (u : List Nat)
    (hinit : ∀ r (hr : r ≤ hi - lo), gTildeWin b0 lo hi (by omega) hhi r hr ≤ (u.getD r 0 : ℝ) / 16777216) :
    (∀ r (hr : r ≤ m), gTildeWin b1 lo hi (by omega) hhi r (by omega) ≤
      (gsTourVal (hi - lo) β lnGbCENat64 u r : ℝ) / 16777216) ∧
    (∀ r (hr : r ≤ hi - lo), min (m + β) (hi - lo) ≤ r →
      Hex.GramSchmidt.Int.gramDet b1 (lo + r) (by omega) ≤
      Hex.GramSchmidt.Int.gramDet b0 (lo + r) (by omega)) := by
  induction hpref with
  | zero b0 =>
    refine ⟨fun r hr => ?_, fun r hr _ => le_rfl⟩
    have hr0 : r = 0 := Nat.le_zero.mp hr; subst hr0
    simp [gTildeWin_zero, gsTourVal]
  | @succ m hm b0 b_m b_next chPrev chStep hprev hstep ih =>
    have hrec := ih hind hinit
    have hb_m_ind := windowBkzTourPrefixRel_independent hprev hind
    have hb_next_ind := windowBkzStepRel_independent hstep hb_m_ind
    have hb_m_lo := windowBkzTourPrefixRel_Dlo (by omega) hprev
    have hb_m_hi := windowBkzTourPrefixRel_Dhi hprev
    have hb_next_lo := windowBkzStepRel_Dlo hstep
    have hb_next_hi := windowBkzStepRel_Dhi hstep
    refine ⟨fun r hr => ?_, fun r hr hmin => ?_⟩
    · rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · let stopRel := min (m + β) (hi - lo)
        let s := stopRel - m
        have hs2 : 2 ≤ s := by dsimp [s, stopRel]; omega
        have hsβ : s ≤ β := by dsimp [s, stopRel]; omega
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hw1_nn : (0 : ℝ) ≤ 1 - 1 / (s : ℝ) := by
          have h1s : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
          have := (div_le_one hs_pos).mpr h1s; linarith
        have hw2_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
        have hstep_gt := windowBkzStepRel_gTildeWin_le_ce64 hβ64 hstep hb_m_ind
        have hleft : gTildeWin b_m lo hi (by omega) hhi m (by omega) ≤
            (gsTourVal (hi - lo) β lnGbCENat64 u m : ℝ) / 16777216 := hrec.1 m le_rfl
        have hright : gTildeWin b_m lo hi (by omega) hhi stopRel (Nat.min_le_right _ _) ≤
            (u.getD stopRel 0 : ℝ) / 16777216 := by
          have hdet_le := hrec.2 stopRel (Nat.min_le_right _ _) le_rfl
          exact (gTildeWin_mono hb_m_ind hb_m_lo hb_m_hi (Nat.min_le_right _ _) hdet_le).trans
            (hinit stopRel (Nat.min_le_right _ _))
        have hln : Real.log (gammaBarRatCE64 s : ℝ) ≤ (lnGbCENat64 s : ℝ) / 16777216 :=
          lnGbCENat64_spec hs2 (hsβ.trans hβ64)
        have hcomb1 := mul_le_mul_of_nonneg_left hleft hw1_nn
        have hcomb2 := mul_le_mul_of_nonneg_left hright hw2_nn
        have hdiv_nat : (s - 1) * gsTourVal (hi - lo) β lnGbCENat64 u m + u.getD stopRel 0 ≤
            s * (((s - 1) * gsTourVal (hi - lo) β lnGbCENat64 u m + u.getD stopRel 0 + (s - 1)) / s) := by
          set N := (s - 1) * gsTourVal (hi - lo) β lnGbCENat64 u m + u.getD stopRel 0
          have hdm := Nat.div_add_mod (N + (s - 1)) s
          have hmod : (N + (s - 1)) % s ≤ s - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))
          omega
        have hdiv_real :
            ((s - 1 : Nat) : ℝ) * (gsTourVal (hi - lo) β lnGbCENat64 u m : ℝ) + (u.getD stopRel 0 : ℝ) ≤
              (s : ℝ) * ((((s - 1) * gsTourVal (hi - lo) β lnGbCENat64 u m + u.getD stopRel 0 + (s - 1)) / s : Nat) : ℝ) := by
          exact_mod_cast hdiv_nat
        have hsm1 : ((s - 1 : Nat) : ℝ) = (s : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ s)]; simp
        rw [hsm1] at hdiv_real
        have hfrac :
            (1 - 1 / (s : ℝ)) * ((gsTourVal (hi - lo) β lnGbCENat64 u m : ℝ) / 16777216) +
              (1 / (s : ℝ)) * ((u.getD stopRel 0 : ℝ) / 16777216) ≤
            ((((s - 1) * gsTourVal (hi - lo) β lnGbCENat64 u m + u.getD stopRel 0 + (s - 1)) / s : Nat) : ℝ) / 16777216 := by
          have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
          have h1 : (1 - 1 / (s : ℝ)) * ((gsTourVal (hi - lo) β lnGbCENat64 u m : ℝ) / 16777216) +
              (1 / (s : ℝ)) * ((u.getD stopRel 0 : ℝ) / 16777216) =
              (((s : ℝ) - 1) * (gsTourVal (hi - lo) β lnGbCENat64 u m : ℝ) + (u.getD stopRel 0 : ℝ)) / ((s : ℝ) * 16777216) := by
            field_simp [hs_ne]
          rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have hval_eq :
            gsTourVal (hi - lo) β lnGbCENat64 u (m + 1) =
              lnGbCENat64 s + ((s - 1) * gsTourVal (hi - lo) β lnGbCENat64 u m + u.getD stopRel 0 + (s - 1)) / s := by
          simp only [gsTourVal, show m + 1 < hi - lo by omega, ↓reduceIte, stopRel, s]
        rw [hval_eq, Nat.cast_add, add_div]; linarith
      · have hr_le_m : r ≤ m := by omega
        have hdet_le := windowBkzStepRel_gramDet_le_outside hstep hb_m_ind (lo + r) (by omega)
          (Or.inl (by omega))
        exact (gTildeWin_mono hb_next_ind hb_next_lo hb_next_hi (by omega) hdet_le).trans
          (hrec.1 r hr_le_m)
    · have hmin_prev : min (m + β) (hi - lo) ≤ r := le_trans (by omega) hmin
      exact (windowBkzStepRel_gramDet_le_outside hstep hb_m_ind (lo + r) (by omega)
        (Or.inr (by omega))).trans (hrec.2 r hr hmin_prev)

theorem windowBkzTourRel_ce64_gsVec_le {k β lo hi : Nat}
    {hk : 1 ≤ k} {hβ : 2 ≤ β} (hβ64 : β ≤ 64) (hlen : 2 ≤ hi - lo) (hhi : hi ≤ k)
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {ch : Bool}
    (htour : WindowBkzTourRel hk hβ lo hi hhi δ hδ hδ' b b' ch)
    (hind : b.independent) (u : List Nat)
    (hinit : ∀ r (hr : r ≤ hi - lo), gTildeWin b lo hi (by omega) hhi r hr ≤ (u.getD r 0 : ℝ) / 16777216) :
    ∀ r (hr : r ≤ hi - lo), gTildeWin b' lo hi (by omega) hhi r hr ≤
      ((gsTourList (hi - lo) β lnGbCENat64 u).getD r 0 : ℝ) / 16777216 := by
  intro r hr
  rw [gsTourListCE64_getD (hi - lo) β lnGbCENat64 u hr]
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · rw [gTildeWin_full _ lo hi (by omega) hhi]; positivity
  · exact (windowBkzTourPrefixRel_ce64_gsVec_le hβ64 hlen hhi htour hind u hinit).1 r (by omega)

/-- Clean `T`-tour window BKZ run starting from an already `99/100`-LLL-reduced basis `b0`,
keeping `(D[lo], D[hi])` constant throughout all tours (or exiting early on a fixed-point tour). -/
inductive WindowBkzRunRel {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (lo hi : Nat) (hhi : hi ≤ k) (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) :
    Hex.Matrix Int k k → Hex.Matrix Int k k → Nat → Prop where
  | zero (b0 : Hex.Matrix Int k k) (hred : Hex.isLLLReduced b0 δ (1 / 2)) :
      WindowBkzRunRel hk hβ lo hi hhi δ hδ hδ' b0 b0 0
  | step {T : Nat} {b0 bPrev bOut : Hex.Matrix Int k k} {ch : Bool}
      (hprev : WindowBkzRunRel hk hβ lo hi hhi δ hδ hδ' b0 bPrev T)
      (htour : WindowBkzTourRel hk hβ lo hi hhi δ hδ hδ' bPrev bOut ch) :
      WindowBkzRunRel hk hβ lo hi hhi δ hδ hδ' b0 bOut (T + 1)
  | earlyExit {t T : Nat} {b0 bOut : Hex.Matrix Int k k}
      (hprev : WindowBkzRunRel hk hβ lo hi hhi δ hδ hδ' b0 bOut t)
      (hlt : t < T)
      (hfix : WindowBkzTourRel hk hβ lo hi hhi δ hδ hδ' bOut bOut false) :
      WindowBkzRunRel hk hβ lo hi hhi δ hδ hδ' b0 bOut T

theorem windowBkzRunRel_independent {k β lo hi T : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {hhi : hi ≤ k} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b0 bOut : Hex.Matrix Int k k}
    (hrun : WindowBkzRunRel hk hβ lo hi hhi δ hδ hδ' b0 bOut T) (hind : b0.independent) :
    bOut.independent := by
  induction hrun with
  | zero _ _ => exact hind
  | step _ htour ih => exact windowBkzTourPrefixRel_independent htour (ih hind)
  | earlyExit _ _ _ ih => exact ih hind

theorem windowBkzRunRel_ce64_gsVec_le {k β lo hi T : Nat}
    {hk : 1 ≤ k} {hβ : 2 ≤ β} (hβ64 : β ≤ 64) (hlen : 2 ≤ hi - lo) (hhi : hi ≤ k)
    {b0 bOut : Hex.Matrix Int k k}
    (hrun : WindowBkzRunRel hk hβ lo hi hhi (99 / 100) (by norm_num) (by norm_num) b0 bOut T)
    (hind : b0.independent) :
    ∀ r (hr : r ≤ hi - lo), gTildeWin bOut lo hi (by omega) hhi r hr ≤
      ((gsIterList (hi - lo) β 2525888 lnGbCENat64 T).getD r 0 : ℝ) / 16777216 := by
  induction hrun with
  | zero b0 hred =>
    intro r hr
    rw [gsIterList, gsInitListCE64_getD (hi - lo) 2525888 hr]
    exact gTildeWin_lll_le b0 hind hred (by omega) hhi r hr
  | @step T b0 bPrev bOut _ hprev htour ih =>
    have hindT := windowBkzRunRel_independent hprev hind
    exact windowBkzTourRel_ce64_gsVec_le hβ64 hlen hhi htour hindT _ (ih hind)
  | @earlyExit t T b0 bOut hprev hlt hfix ih =>
    have hindOut := windowBkzRunRel_independent hprev hind
    have hiter : ∀ d, ∀ r (hr : r ≤ hi - lo),
        gTildeWin bOut lo hi (by omega) hhi r hr ≤
          ((gsIterList (hi - lo) β 2525888 lnGbCENat64 (t + d)).getD r 0 : ℝ) / 16777216 := by
      intro d
      induction d with
      | zero => simpa using ih hind
      | succ d ihd =>
        intro r hr
        rw [Nat.add_succ, gsIterList]
        exact windowBkzTourRel_ce64_gsVec_le hβ64 hlen hhi hfix hindOut _ ihd r hr
    simpa [Nat.add_sub_cancel' (Nat.le_of_lt hlt)] using hiter (T - t)

/-- Converts a `gTildeWin` bound at `r = 1` into the exact multiplicative Hermite volume
inequality `1 ≤ Γ^(2s) * ((D[hi] / D[lo]) / (D[lo+1] / D[lo])^s)` consumed by `mkPrecondProfile`! -/
theorem hermite_vol_of_gTildeWin_le {k lo hi : Nat} (b : Hex.Matrix Int k k) (hind : b.independent)
    (hlen : 2 ≤ hi - lo) (hhi : hi ≤ k) {Gamma : Rat} (hGamma_pos : 0 < Gamma)
    {B : ℝ} (hg1 : gTildeWin b lo hi (by omega) hhi 1 (by omega) ≤ B)
    (hB : Real.exp (B / 2) ≤ (Gamma : ℝ)) :
    (1 : ℝ) ≤ (Gamma : ℝ) ^ (2 * (hi - lo)) *
      (((Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) /
        (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) /
       ((Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) ^ (hi - lo)) := by
  let s := hi - lo
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hd_lo_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind lo (by omega)
  have hd_p1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind (lo + 1) (by omega)
  have hd_hi_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind hi hhi
  have hGammaR : (0 : ℝ) < (Gamma : ℝ) := by exact_mod_cast hGamma_pos
  unfold gTildeWin at hg1
  simp only [Nat.cast_one] at hg1
  have hlog_mul : (s : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) -
      Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) -
      (Real.log (Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) -
      Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) ≤ (s : ℝ) * B := by
    have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
    have hmul := mul_le_mul_of_nonneg_left hg1 hs_pos.le
    have hsimp : (s : ℝ) * (1 / (s : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) -
        Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ))) =
        Real.log (Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) -
        Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ) := by field_simp [hs_ne]
    linarith
  have hB2 : Real.exp B ≤ (Gamma : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.exp_pos _).le hB 2
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (B / 2) = B by push_cast; ring] at hsq
    exact hsq
  have hexp_sB : Real.exp ((s : ℝ) * B) ≤ (Gamma : ℝ) ^ (2 * s) := by
    rw [Real.exp_nat_mul, pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hB2 s
  have hdiv_pos1 : 0 < (Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) /
      (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ) := div_pos hd_p1_pos hd_lo_pos
  have hdiv_pos2 : 0 < (Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) /
      (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ) := div_pos hd_hi_pos hd_lo_pos
  have hlog_lhs :
      (s : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) -
        Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) -
      (Real.log (Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) -
        Real.log (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) =
      Real.log (((Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) ^ s /
        ((Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ))) := by
    rw [Real.log_div (pow_pos hdiv_pos1 s).ne' hdiv_pos2.ne', Real.log_pow,
      Real.log_div hd_p1_pos.ne' hd_lo_pos.ne', Real.log_div hd_hi_pos.ne' hd_lo_pos.ne']
  rw [hlog_lhs] at hlog_mul
  have hexp_le := (Real.exp_le_exp.mpr hlog_mul).trans hexp_sB
  rw [Real.exp_log (div_pos (pow_pos hdiv_pos1 s) hdiv_pos2)] at hexp_le
  have hmul_pos := div_pos hdiv_pos2 (pow_pos hdiv_pos1 s)
  have hfinal := mul_le_mul_of_nonneg_right hexp_le hmul_pos.le
  have hcancel :
      (((Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) ^ s /
        ((Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ))) *
      (((Hex.GramSchmidt.Int.gramDet b hi hhi : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) /
        ((Hex.GramSchmidt.Int.gramDet b (lo + 1) (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b lo (by omega) : ℝ)) ^ s) = 1 := by
    field_simp [(pow_pos hdiv_pos1 s).ne', hdiv_pos2.ne']
  linarith

/-! ## Section 4: Milestone-1 Monotone Prefix Invariant & Exact SVP Certificate (`d ≤ 64`) -/

/-- **Monotone Prefix Determinant Invariant** for Milestone-1 exact SVP with tail trimming:
either `‖b_0‖² ≤ D[k]^{1/k}` already, OR `D[m]^{1/m} ≤ D[k]^{1/k}`. -/
def GoodPrefixInv {k : Nat} (hk : 1 ≤ k) (m : Nat) (hm : m ≤ k) (b : Hex.Matrix Int k k) : Prop :=
  (Hex.GramSchmidt.Int.gramDet b 1 hk) ^ k ≤ Hex.GramSchmidt.Int.gramDet b k le_rfl ∨
  (Hex.GramSchmidt.Int.gramDet b m hm) ^ k ≤ (Hex.GramSchmidt.Int.gramDet b k le_rfl) ^ m

theorem goodPrefixInv_init {k : Nat} (hk : 1 ≤ k) (b : Hex.Matrix Int k k) :
    GoodPrefixInv hk k le_rfl b := Or.inr le_rfl

theorem goodPrefixInv_of_det_le {k m : Nat} {hk : 1 ≤ k} {hm : m ≤ k}
    {b b' : Hex.Matrix Int k k}
    (hinv : GoodPrefixInv hk m hm b)
    (hfull : Hex.GramSchmidt.Int.gramDet b' k le_rfl = Hex.GramSchmidt.Int.gramDet b k le_rfl)
    (hd1 : Hex.GramSchmidt.Int.gramDet b' 1 hk ≤ Hex.GramSchmidt.Int.gramDet b 1 hk)
    (hdm : Hex.GramSchmidt.Int.gramDet b' m hm ≤ Hex.GramSchmidt.Int.gramDet b m hm) :
    GoodPrefixInv hk m hm b' := by
  rcases hinv with h1 | h2
  · left; rw [hfull]; exact (Nat.pow_le_pow_left hd1 k).trans h1
  · right; rw [hfull]; exact (Nat.pow_le_pow_left hdm k).trans h2

/-- **1-Line Tail-Trim Preservation**: whenever `D[m] > D[m - 1] * D[1]` (`‖b*_{m-1}‖² > ‖b*_0‖²`),
dropping `m → m - 1` preserves `GoodPrefixInv`! -/
theorem goodPrefixInv_tail_trim {k m : Nat} {hk : 1 ≤ k} (hm2 : 2 ≤ m) (hm : m ≤ k)
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (hinv : GoodPrefixInv hk m hm b)
    (htrim : Hex.GramSchmidt.Int.gramDet b (m - 1) (by omega) * Hex.GramSchmidt.Int.gramDet b 1 hk <
             Hex.GramSchmidt.Int.gramDet b m hm) :
    GoodPrefixInv hk (m - 1) (by omega) b := by
  rcases hinv with h1 | h2
  · exact Or.inl h1
  · by_cases hshort : (Hex.GramSchmidt.Int.gramDet b 1 hk) ^ m ≤ Hex.GramSchmidt.Int.gramDet b m hm
    · left
      have hpow : ((Hex.GramSchmidt.Int.gramDet b 1 hk) ^ k) ^ m ≤
          (Hex.GramSchmidt.Int.gramDet b k le_rfl) ^ m := by
        calc ((Hex.GramSchmidt.Int.gramDet b 1 hk) ^ k) ^ m
            = ((Hex.GramSchmidt.Int.gramDet b 1 hk) ^ m) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (Hex.GramSchmidt.Int.gramDet b m hm) ^ k := Nat.pow_le_pow_left hshort k
          _ ≤ (Hex.GramSchmidt.Int.gramDet b k le_rfl) ^ m := h2
      exact (Nat.pow_le_pow_iff_left (by omega : m ≠ 0)).mp hpow
    · right
      have hlt : Hex.GramSchmidt.Int.gramDet b m hm < (Hex.GramSchmidt.Int.gramDet b 1 hk) ^ m :=
        Nat.lt_of_not_ge hshort
      have hdm_pos : 0 < Hex.GramSchmidt.Int.gramDet b m hm := gramDet_pos_all b hind m hm
      have hpow1 : (Hex.GramSchmidt.Int.gramDet b (m - 1) (by omega)) ^ m *
          Hex.GramSchmidt.Int.gramDet b m hm <
          (Hex.GramSchmidt.Int.gramDet b m hm) ^ m := by
        calc (Hex.GramSchmidt.Int.gramDet b (m - 1) (by omega)) ^ m * Hex.GramSchmidt.Int.gramDet b m hm
            ≤ (Hex.GramSchmidt.Int.gramDet b (m - 1) (by omega)) ^ m * (Hex.GramSchmidt.Int.gramDet b 1 hk) ^ m :=
              Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
          _ = (Hex.GramSchmidt.Int.gramDet b (m - 1) (by omega) * Hex.GramSchmidt.Int.gramDet b 1 hk) ^ m := by
              rw [mul_pow]
          _ < (Hex.GramSchmidt.Int.gramDet b m hm) ^ m := Nat.pow_lt_pow_left htrim (by omega)
      have hsplit : (Hex.GramSchmidt.Int.gramDet b m hm) ^ m =
          (Hex.GramSchmidt.Int.gramDet b m hm) ^ (m - 1) * Hex.GramSchmidt.Int.gramDet b m hm := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
      rw [hsplit] at hpow1
      have hcancel : (Hex.GramSchmidt.Int.gramDet b (m - 1) (by omega)) ^ m ≤
          (Hex.GramSchmidt.Int.gramDet b m hm) ^ (m - 1) :=
        Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hpow1)
      have hpowk : ((Hex.GramSchmidt.Int.gramDet b (m - 1) (by omega)) ^ k) ^ m ≤
          ((Hex.GramSchmidt.Int.gramDet b k le_rfl) ^ (m - 1)) ^ m := by
        calc ((Hex.GramSchmidt.Int.gramDet b (m - 1) (by omega)) ^ k) ^ m
            = ((Hex.GramSchmidt.Int.gramDet b (m - 1) (by omega)) ^ m) ^ k := by
                rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ ((Hex.GramSchmidt.Int.gramDet b m hm) ^ (m - 1)) ^ k := Nat.pow_le_pow_left hcancel k
          _ = ((Hex.GramSchmidt.Int.gramDet b m hm) ^ k) ^ (m - 1) := by
                rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ ((Hex.GramSchmidt.Int.gramDet b k le_rfl) ^ m) ^ (m - 1) := Nat.pow_le_pow_left h2 (m - 1)
          _ = ((Hex.GramSchmidt.Int.gramDet b k le_rfl) ^ (m - 1)) ^ m := by
                rw [← pow_mul, ← pow_mul, mul_comm]
      exact (Nat.pow_le_pow_iff_left (by omega : m ≠ 0)).mp hpowk

/-- **Exact-SVP Prefix Completion Theorem (`d ≤ 64`)**:
Given `GoodPrefixInv hk m hm bPre` (`1 ≤ m ≤ maxDim ≤ 64`), an output basis `bOut` with the same
lattice & full determinant, `D_{bOut}[1] ≤ D_{bPre}[1]`, and `D_{bOut}[1]^m ≤ γ_m^m * D_{bPre}[m]`,
the first row of `bOut` satisfies `HermiteShortVector gammaNum gammaDen basis`! -/
theorem svp_prefix_hermiteShortVector_ce64 {maxDim k m : Nat}
    {hk : 1 ≤ k} (hkm : m ≤ k) (hm1 : 1 ≤ m) (hkn : k ≤ maxDim) (hmax64 : maxDim ≤ 64)
    (gammaNum gammaDen : Nat) (hden : 0 < gammaDen)
    (hce : gammaBarRatCE64 maxDim ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (basis : Basis k) (hdet : basis.det ≠ 0)
    (bPre bOut : Hex.Matrix Int k k)
    (hindOut : bOut.independent)
    (hlatt : ∀ v : _root_.Vector Int k,
      Hex.Matrix.memLattice bOut v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
    (hfullPre : Hex.GramSchmidt.Int.gramDet bPre k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl)
    (hfullOut : Hex.GramSchmidt.Int.gramDet bOut k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl)
    (hinv : GoodPrefixInv hk m hkm bPre)
    (hd1_le : Hex.GramSchmidt.Int.gramDet bOut 1 hk ≤ Hex.GramSchmidt.Int.gramDet bPre 1 hk)
    (hsvp : (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ m ≤
      (gammaBarRatCE64 m : ℝ) ^ m * (Hex.GramSchmidt.Int.gramDet bPre m hkm : ℝ)) :
    HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk⟩)[i]) := by
  refine ⟨bkzFirst_nonzero bOut hk hindOut, ?_, ?_⟩
  · apply bkzMemLattice_to_input basis
    exact (hlatt _).mp (Hex.Matrix.row_memLattice bOut ⟨0, hk⟩)
  · have hgb_mono : (gammaBarRatCE64 m : ℝ) ≤ (gammaBarRatCE64 maxDim : ℝ) := by
      exact_mod_cast gammaBarRatCE64_mono hm1 (hkm.trans hkn) hmax64
    have hgb_ge1 : (1 : ℝ) ≤ (gammaBarRatCE64 maxDim : ℝ) := by
      exact_mod_cast gammaBarRatCE64_ge_one (by omega) hmax64
    have hgb_pos : (0 : ℝ) < (gammaBarRatCE64 maxDim : ℝ) := by linarith
    have hsq_real : (gammaBarRatCE64 maxDim : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
      have hc := (Rat.cast_le (K := ℝ)).mpr hce
      simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast] using hc
    have hsmall_real : Real.sqrt (gammaBarRatCE64 maxDim : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
      calc Real.sqrt (gammaBarRatCE64 maxDim : ℝ)
          ≤ Real.sqrt (((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq_real
        _ = (gammaNum : ℝ) / (gammaDen : ℝ) := Real.sqrt_sq (by positivity)
    have hdet_pow :
        (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k ≤
          (gammaBarRatCE64 maxDim : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
      rw [hfullOut, ← hfullPre]
      rcases hinv with h1 | h2
      · have h1R : (Hex.GramSchmidt.Int.gramDet bPre 1 hk : ℝ) ^ k ≤
            (Hex.GramSchmidt.Int.gramDet bPre k le_rfl : ℝ) := by exact_mod_cast h1
        have hd1R : (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
            (Hex.GramSchmidt.Int.gramDet bPre 1 hk : ℝ) := by exact_mod_cast hd1_le
        have hpow1 : (1 : ℝ) ≤ (gammaBarRatCE64 maxDim : ℝ) ^ k := one_le_pow₀ hgb_ge1
        calc (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k
            ≤ (Hex.GramSchmidt.Int.gramDet bPre 1 hk : ℝ) ^ k :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hd1R k
          _ ≤ (Hex.GramSchmidt.Int.gramDet bPre k le_rfl : ℝ) := h1R
          _ = 1 * (Hex.GramSchmidt.Int.gramDet bPre k le_rfl : ℝ) := (one_mul _).symm
          _ ≤ (gammaBarRatCE64 maxDim : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bPre k le_rfl : ℝ) :=
              mul_le_mul_of_nonneg_right hpow1 (Nat.cast_nonneg _)
      · have h2R : (Hex.GramSchmidt.Int.gramDet bPre m hkm : ℝ) ^ k ≤
            (Hex.GramSchmidt.Int.gramDet bPre k le_rfl : ℝ) ^ m := by exact_mod_cast h2
        have hsvp' : (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ m ≤
            (gammaBarRatCE64 maxDim : ℝ) ^ m * (Hex.GramSchmidt.Int.gramDet bPre m hkm : ℝ) :=
          hsvp.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (gammaBarRatCE64_pos_real hm1 (by omega)).le hgb_mono m)
            (Nat.cast_nonneg _))
        have hpow_mk : ((Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k) ^ m ≤
            ((gammaBarRatCE64 maxDim : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bPre k le_rfl : ℝ)) ^ m := by
          calc ((Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k) ^ m
              = ((Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ m) ^ k := by
                  rw [← pow_mul, ← pow_mul, mul_comm]
            _ ≤ ((gammaBarRatCE64 maxDim : ℝ) ^ m * (Hex.GramSchmidt.Int.gramDet bPre m hkm : ℝ)) ^ k :=
                pow_le_pow_left₀ (by positivity) hsvp' k
            _ = ((gammaBarRatCE64 maxDim : ℝ) ^ k) ^ m * (Hex.GramSchmidt.Int.gramDet bPre m hkm : ℝ) ^ k := by
                rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m k]
            _ ≤ ((gammaBarRatCE64 maxDim : ℝ) ^ k) ^ m * (Hex.GramSchmidt.Int.gramDet bPre k le_rfl : ℝ) ^ m :=
                mul_le_mul_of_nonneg_left h2R (by positivity)
            _ = ((gammaBarRatCE64 maxDim : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bPre k le_rfl : ℝ)) ^ m := by
                rw [mul_pow]
        by_contra hgt; push Not at hgt
        have hlt := pow_lt_pow_left₀ hgt (by positivity) (by omega : m ≠ 0)
        linarith
    have hdk_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := Nat.cast_nonneg _
    have hpow_rhs :
        ((gammaBarRatCE64 maxDim : ℝ) *
          (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k =
        (gammaBarRatCE64 maxDim : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hdk_nn]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [one_div_mul_cancel hk_ne, Real.rpow_one]
    have hd1_le_final :
        (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
          (Real.sqrt (gammaBarRatCE64 maxDim : ℝ)) ^ 2 *
            (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      rw [Real.sq_sqrt hgb_pos.le]
      by_contra hgt; push Not at hgt
      have hpow := pow_lt_pow_left₀ hgt (by positivity) (by omega : k ≠ 0)
      linarith
    exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
      (Real.sqrt_nonneg _) hd1_le_final hsmall_real

#print axioms ce_upperTriangular64
#print axioms bkzRunRel_hermiteShortVector_ce64_gs_vec
#print axioms windowBkzRunRel_ce64_gsVec_le
#print axioms svp_prefix_hermiteShortVector_ce64

end HermiteSVP.Bkz
