import Submission.BkzMath.CohnElkiesBounds64
import Submission.BkzMath.CohnElkiesData7

/-!
# Cohn–Elkies (2003) Bounds for All `1 ≤ d ≤ 72` (Airy-Zero Odd+Even SOS Certificates)

Extends `CohnElkiesBounds64` (`d = 1..64`) with `CohnElkiesData7` (`d = 65..72`), giving
`gammaBarRatCE72 72 = 961893 / 100000 ≤ (310144 / 100000)^2`, `no_improve_gramDet_pow_le_ce72`,
and `svp_prefix_hermiteShortVector_ce72`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesData

def gammaBarCENum72 : Nat → Nat
  | d =>
    if d ≤ 64 then gammaBarCENum64 d
    else match d with
      | 65 => 880326 | 66 => 892263 | 67 => 903205 | 68 => 915141
      | 69 => 927078 | 70 => 938020 | 71 => 949957 | 72 => 961893
      | _ => 0

def gammaBarRatCE72 (d : Nat) : Rat :=
  (gammaBarCENum72 d : Rat) / 100000

private def gammaBarCENum72StepCheck (s : Nat) : Bool :=
  if 1 ≤ s ∧ s < 72 then decide (gammaBarCENum72 s ≤ gammaBarCENum72 (s + 1)) else true

private theorem gammaBarCENum72_step_all :
    (List.range 73).all gammaBarCENum72StepCheck = true := by decide

theorem gammaBarRatCE72_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 72) :
    gammaBarRatCE72 a ≤ gammaBarRatCE72 b := by
  have hnat : ∀ k, a + k ≤ 72 → gammaBarCENum72 a ≤ gammaBarCENum72 (a + k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hle
      have h1 := ih (by omega)
      have hchk := List.all_eq_true.mp gammaBarCENum72_step_all (a + k) (List.mem_range.mpr (by omega))
      unfold gammaBarCENum72StepCheck at hchk
      have hcond : 1 ≤ a + k ∧ a + k < 72 := ⟨by omega, by omega⟩
      simp only [hcond, and_self, ↓reduceIte] at hchk
      exact h1.trans (of_decide_eq_true hchk)
  have hle_nat : gammaBarCENum72 a ≤ gammaBarCENum72 b := by
    simpa [Nat.add_sub_of_le hab] using hnat (b - a) (by omega)
  unfold gammaBarRatCE72
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) (by norm_num)

theorem gammaBarRatCE72_ge_one {d : Nat} (h1 : 1 ≤ d) (h72 : d ≤ 72) :
    (1 : Rat) ≤ gammaBarRatCE72 d := by
  have h1le := gammaBarRatCE72_mono le_rfl h1 h72
  have h1eq : gammaBarRatCE72 1 = 1 := by
    unfold gammaBarRatCE72 gammaBarCENum72 gammaBarCENum64 gammaBarCENum; norm_num
  linarith

theorem gammaBarRatCE72_pos_real {d : Nat} (h1 : 1 ≤ d) (h72 : d ≤ 72) :
    (0 : ℝ) < (gammaBarRatCE72 d : ℝ) := by
  have hge := gammaBarRatCE72_ge_one h1 h72
  have hgeR : (1 : ℝ) ≤ (gammaBarRatCE72 d : ℝ) := by exact_mod_cast hge
  linarith

theorem ce_upperTriangular72 {d : Nat} (h1 : 1 ≤ d) (h72 : d ≤ 72)
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (gammaBarRatCE72 d : ℝ) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  by_cases h64 : d ≤ 64
  · have hEq : gammaBarRatCE72 d = gammaBarRatCE64 d := by
      unfold gammaBarRatCE72 gammaBarRatCE64 gammaBarCENum72; simp [h64]
    rw [hEq]
    exact ce_upperTriangular64 h1 h64 R hupper hdiag
  · have hce : ∃ v : Fin d → ℤ, v ≠ 0 ∧
        ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
          ((gammaBarCENum72 d : ℝ) / 100000) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
      have hd65 : 65 ≤ d := by omega
      interval_cases d
      · exact ce_upperTriangular_65 R hupper hdiag
      · exact ce_upperTriangular_66 R hupper hdiag
      · exact ce_upperTriangular_67 R hupper hdiag
      · exact ce_upperTriangular_68 R hupper hdiag
      · exact ce_upperTriangular_69 R hupper hdiag
      · exact ce_upperTriangular_70 R hupper hdiag
      · exact ce_upperTriangular_71 R hupper hdiag
      · exact ce_upperTriangular_72 R hupper hdiag
    rcases hce with ⟨v, hv_ne, hv_le⟩
    refine ⟨v, hv_ne, ?_⟩
    have hcast : (gammaBarRatCE72 d : ℝ) = (gammaBarCENum72 d : ℝ) / 100000 := by
      unfold gammaBarRatCE72; push_cast; rfl
    rwa [hcast]

theorem exists_short_block_vector_ce72 {k : Nat}
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hs72 : stop - start ≤ 72) :
    ∃ z : Fin (stop - start) → Int, z ≠ 0 ∧
      (projBlockNormSq b start stop hstop z : ℝ) ^ (stop - start) ≤
        (gammaBarRatCE72 (stop - start) : ℝ) ^ (stop - start) *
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
  obtain ⟨z, hz_ne, hz_bound⟩ := ce_upperTriangular72 hs_pos hs72 R hupper hdiag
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

theorem blockClearedNorm_optimal_projected_pow_le_ce72 {k : Nat}
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hs72 : stop - start ≤ 72)
    (z : Fin (stop - start) → Int)
    (hopt : ∀ w : Fin (stop - start) → Int, w ≠ 0 →
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop z ≤
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop w) :
    (projectedNormSq b start stop z : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ≤
    (gammaBarRatCE72 (stop - start) : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
  let sState := Hex.Internal.LLLState.ofBasis b
  have hvalid : sState.Valid := HexLLLTheory.LLLState.ofBasis_valid b
  obtain ⟨zM, hzM_ne, hzM_bound⟩ := exists_short_block_vector_ce72 b hind start stop hstart hstop hs72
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
      (gammaBarRatCE72 (stop - start) : ℝ) ^ (stop - start) *
          ((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) =
        (gammaBarRatCE72 (stop - start) : ℝ) ^ (stop - start) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
    field_simp [hd_pos.ne']
  exact hmul.trans_eq hrhs

theorem no_improve_gramDet_pow_le_ce72 {k : Nat}
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hs72 : stop - start ≤ 72)
    (hopt0 : ∀ w : Fin (stop - start) → Int, w ≠ 0 →
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop (blockUnit0 start stop) ≤
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop w) :
    (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) ^ (stop - start) ≤
      (gammaBarRatCE72 (stop - start) : ℝ) ^ (stop - start) *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (stop - start - 1) *
        (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
  let s := stop - start
  have hs : 1 ≤ s := by omega
  have hshort := blockClearedNorm_optimal_projected_pow_le_ce72 b hind start stop hstart hstop hs72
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
    _ ≤ (gammaBarRatCE72 s : ℝ) ^ s * (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) := hmul
    _ = (gammaBarRatCE72 s : ℝ) ^ s * (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by ring

theorem svp_prefix_hermiteShortVector_ce72 {maxDim k m : Nat}
    {hk : 1 ≤ k} (hkm : m ≤ k) (hm1 : 1 ≤ m) (hkn : k ≤ maxDim) (hmax72 : maxDim ≤ 72)
    (gammaNum gammaDen : Nat) (hden : 0 < gammaDen)
    (hce : gammaBarRatCE72 maxDim ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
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
      (gammaBarRatCE72 m : ℝ) ^ m * (Hex.GramSchmidt.Int.gramDet bPre m hkm : ℝ)) :
    HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk⟩)[i]) := by
  refine ⟨bkzFirst_nonzero bOut hk hindOut, ?_, ?_⟩
  · apply bkzMemLattice_to_input basis
    exact (hlatt _).mp (Hex.Matrix.row_memLattice bOut ⟨0, hk⟩)
  · have hgb_mono : (gammaBarRatCE72 m : ℝ) ≤ (gammaBarRatCE72 maxDim : ℝ) := by
      exact_mod_cast gammaBarRatCE72_mono hm1 (hkm.trans hkn) hmax72
    have hgb_ge1 : (1 : ℝ) ≤ (gammaBarRatCE72 maxDim : ℝ) := by
      exact_mod_cast gammaBarRatCE72_ge_one (by omega) hmax72
    have hgb_pos : (0 : ℝ) < (gammaBarRatCE72 maxDim : ℝ) := by linarith
    have hsq_real : (gammaBarRatCE72 maxDim : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
      have hc := (Rat.cast_le (K := ℝ)).mpr hce
      simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast] using hc
    have hsmall_real : Real.sqrt (gammaBarRatCE72 maxDim : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
      calc Real.sqrt (gammaBarRatCE72 maxDim : ℝ)
          ≤ Real.sqrt (((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq_real
        _ = (gammaNum : ℝ) / (gammaDen : ℝ) := Real.sqrt_sq (by positivity)
    have hdet_pow :
        (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k ≤
          (gammaBarRatCE72 maxDim : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
      rw [hfullOut, ← hfullPre]
      rcases hinv with h1 | h2
      · have h1R : (Hex.GramSchmidt.Int.gramDet bPre 1 hk : ℝ) ^ k ≤
            (Hex.GramSchmidt.Int.gramDet bPre k le_rfl : ℝ) := by exact_mod_cast h1
        have hd1R : (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
            (Hex.GramSchmidt.Int.gramDet bPre 1 hk : ℝ) := by exact_mod_cast hd1_le
        have hpow1 : (1 : ℝ) ≤ (gammaBarRatCE72 maxDim : ℝ) ^ k := one_le_pow₀ hgb_ge1
        calc (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k
            ≤ (Hex.GramSchmidt.Int.gramDet bPre 1 hk : ℝ) ^ k :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hd1R k
          _ ≤ (Hex.GramSchmidt.Int.gramDet bPre k le_rfl : ℝ) := h1R
          _ = 1 * (Hex.GramSchmidt.Int.gramDet bPre k le_rfl : ℝ) := (one_mul _).symm
          _ ≤ (gammaBarRatCE72 maxDim : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bPre k le_rfl : ℝ) :=
              mul_le_mul_of_nonneg_right hpow1 (Nat.cast_nonneg _)
      · have h2R : (Hex.GramSchmidt.Int.gramDet bPre m hkm : ℝ) ^ k ≤
            (Hex.GramSchmidt.Int.gramDet bPre k le_rfl : ℝ) ^ m := by exact_mod_cast h2
        have hsvp' : (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ m ≤
            (gammaBarRatCE72 maxDim : ℝ) ^ m * (Hex.GramSchmidt.Int.gramDet bPre m hkm : ℝ) :=
          hsvp.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (gammaBarRatCE72_pos_real hm1 (by omega)).le hgb_mono m)
            (Nat.cast_nonneg _))
        have hpow_mk : ((Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k) ^ m ≤
            ((gammaBarRatCE72 maxDim : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bPre k le_rfl : ℝ)) ^ m := by
          calc ((Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k) ^ m
              = ((Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ m) ^ k := by
                  rw [← pow_mul, ← pow_mul, mul_comm]
            _ ≤ ((gammaBarRatCE72 maxDim : ℝ) ^ m * (Hex.GramSchmidt.Int.gramDet bPre m hkm : ℝ)) ^ k :=
                pow_le_pow_left₀ (by positivity) hsvp' k
            _ = ((gammaBarRatCE72 maxDim : ℝ) ^ k) ^ m * (Hex.GramSchmidt.Int.gramDet bPre m hkm : ℝ) ^ k := by
                rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m k]
            _ ≤ ((gammaBarRatCE72 maxDim : ℝ) ^ k) ^ m * (Hex.GramSchmidt.Int.gramDet bPre k le_rfl : ℝ) ^ m :=
                mul_le_mul_of_nonneg_left h2R (by positivity)
            _ = ((gammaBarRatCE72 maxDim : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bPre k le_rfl : ℝ)) ^ m := by
                rw [mul_pow]
        by_contra hgt; push Not at hgt
        have hlt := pow_lt_pow_left₀ hgt (by positivity) (by omega : m ≠ 0)
        linarith
    have hdk_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := Nat.cast_nonneg _
    have hpow_rhs :
        ((gammaBarRatCE72 maxDim : ℝ) *
          (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k =
        (gammaBarRatCE72 maxDim : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hdk_nn]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [one_div_mul_cancel hk_ne, Real.rpow_one]
    have hd1_le_final :
        (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
          (Real.sqrt (gammaBarRatCE72 maxDim : ℝ)) ^ 2 *
            (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      rw [Real.sq_sqrt hgb_pos.le]
      by_contra hgt; push Not at hgt
      have hpow := pow_lt_pow_left₀ hgt (by positivity) (by omega : k ≠ 0)
      linarith
    exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
      (Real.sqrt_nonneg _) hd1_le_final hsmall_real

#print axioms gammaBarRatCE72_mono
#print axioms ce_upperTriangular72
#print axioms no_improve_gramDet_pow_le_ce72
#print axioms svp_prefix_hermiteShortVector_ce72

end HermiteSVP.Bkz
