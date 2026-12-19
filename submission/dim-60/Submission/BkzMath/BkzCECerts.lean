import Submission.BkzMath.CohnElkiesCerts

/-!
# Cohn–Elkies + Gauss–Seidel Primal-BKZ Bridge & Certified Targets (`1 ≤ d ≤ 48`)

Lifts `gammaBarRatCE` (self-contained Cohn–Elkies Laguerre–Gaussian integer-SOS bounds
for all even `4 ≤ d ≤ 48`, Blichfeldt elsewhere) through the Gauss–Seidel `O(k²/β²)`
primal BKZ martingale bridge (`BkzRunRel`, `bkzHermiteBoundGS`), leaving `Blichfeldt.lean`
completely unmodified.
Zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz

open scoped BigOperators Nat

/-- Upper-triangular short-vector bound `γ_s ≤ (gRat s : ℝ)`. -/
def ShortVecUT (gRat : Nat → Rat) (s : Nat) : Prop :=
  ∀ (R : _root_.Matrix (Fin s) (Fin s) ℝ), R.IsUpperTriangular → (∀ u : Fin s, 0 < R u u) →
    ∃ z : Fin s → ℤ, z ≠ 0 ∧
      ∑ u : Fin s, (∑ t ∈ Finset.Ici u, R u t * (z t : ℝ)) ^ 2 ≤
        (gRat s : ℝ) * (∏ u : Fin s, R u u ^ 2) ^ ((1 : ℝ) / (s : ℝ))

theorem gammaBarRatCE_ge_one (d : Nat) (h1 : 1 ≤ d) (h48 : d ≤ 48) :
    (1 : Rat) ≤ gammaBarRatCE d := by
  interval_cases d <;> norm_num [gammaBarRatCE]

theorem gammaBarRatCE_pos (d : Nat) (h1 : 1 ≤ d) (h48 : d ≤ 48) :
    (0 : Rat) < gammaBarRatCE d :=
  lt_of_lt_of_le (by norm_num) (gammaBarRatCE_ge_one d h1 h48)

theorem gammaBarRatCE_pos_real (d : Nat) (h1 : 1 ≤ d) (h48 : d ≤ 48) :
    (0 : ℝ) < (gammaBarRatCE d : ℝ) := by
  exact_mod_cast gammaBarRatCE_pos d h1 h48

theorem gammaBarRatCE_ge_one_real (d : Nat) (h1 : 1 ≤ d) (h48 : d ≤ 48) :
    (1 : ℝ) ≤ (gammaBarRatCE d : ℝ) := by
  exact_mod_cast gammaBarRatCE_ge_one d h1 h48

private theorem shortVecUT_of_blich (d : Nat) (hd : 1 ≤ d) (hd48 : d ≤ 48)
    (heq : gammaBarRatCE d = gammaBarRatBlich d) : ShortVecUT gammaBarRatCE d := by
  intro R hupper hdiag
  obtain ⟨z, hz, hb⟩ := min_blichfeldt_minkowski_upperTriangular (by omega) R hupper hdiag
  refine ⟨z, hz, hb.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) _))⟩
  rw [heq]
  exact min_gammaBar_blich_le_rat d hd hd48

theorem shortVecUT_ce (d : Nat) (h1 : 2 ≤ d) (h48 : d ≤ 48) : ShortVecUT gammaBarRatCE d := by
  interval_cases d
  · exact shortVecUT_of_blich 2 (by omega) (by omega) rfl
  · exact shortVecUT_of_blich 3 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_4 R hdiag
  · exact shortVecUT_of_blich 5 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_6 R hdiag
  · exact shortVecUT_of_blich 7 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_8 R hdiag
  · exact shortVecUT_of_blich 9 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_10 R hdiag
  · exact shortVecUT_of_blich 11 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_12 R hdiag
  · exact shortVecUT_of_blich 13 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_14 R hdiag
  · exact shortVecUT_of_blich 15 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_16 R hdiag
  · exact shortVecUT_of_blich 17 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_18 R hdiag
  · exact shortVecUT_of_blich 19 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_20 R hdiag
  · exact shortVecUT_of_blich 21 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_22 R hdiag
  · exact shortVecUT_of_blich 23 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_24 R hdiag
  · exact shortVecUT_of_blich 25 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_26 R hdiag
  · exact shortVecUT_of_blich 27 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_28 R hdiag
  · exact shortVecUT_of_blich 29 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_30 R hdiag
  · exact shortVecUT_of_blich 31 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_32 R hdiag
  · exact shortVecUT_of_blich 33 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_34 R hdiag
  · exact shortVecUT_of_blich 35 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_36 R hdiag
  · exact shortVecUT_of_blich 37 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_38 R hdiag
  · exact shortVecUT_of_blich 39 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_40 R hdiag
  · exact shortVecUT_of_blich 41 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_42 R hdiag
  · exact shortVecUT_of_blich 43 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_44 R hdiag
  · exact shortVecUT_of_blich 45 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_46 R hdiag
  · exact shortVecUT_of_blich 47 (by omega) (by omega) rfl
  · intro R _ hdiag; exact ce_upperTriangular_48 R hdiag

/-- Projected-block short-vector existence using `min (gammaBar s) (gammaBarBlich s)`. -/
theorem exists_short_block_vector_ce {n m : Nat} (gRat : Nat → Rat) (b : Hex.Matrix Int n m)
    (hind : b.independent) (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ n)
    (hg : ShortVecUT gRat (stop - start)) :
    ∃ z : Fin (stop - start) → ℤ, z ≠ 0 ∧
      ((projBlockNormSq b start stop hstop z : ℝ)) ^ (stop - start) ≤
        (gRat (stop - start) : ℝ) ^ (stop - start) *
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
  obtain ⟨z, hz_ne, hz_bound⟩ := hg R hupper hdiag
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



private theorem blockClearedNorm_optimal_projected_pow_le_ce {k : Nat} (gRat : Nat → Rat)
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k)
    (hg : ShortVecUT gRat (stop - start))
    (z : Fin (stop - start) → Int)
    (hopt : ∀ w : Fin (stop - start) → Int, w ≠ 0 →
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop z ≤
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop w) :
    (projectedNormSq b start stop z : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ≤
    (gRat (stop - start) : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
  let sState := Hex.Internal.LLLState.ofBasis b
  have hvalid : sState.Valid := HexLLLTheory.LLLState.ofBasis_valid b
  obtain ⟨zM, hzM_ne, hzM_bound⟩ :=
    exists_short_block_vector_ce gRat b hind start stop hstart hstop hg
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
      (gRat (stop - start) : ℝ) ^ (stop - start) *
          ((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) =
        (gRat (stop - start) : ℝ) ^ (stop - start) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
    field_simp [hd_pos.ne']
  exact hmul.trans_eq hrhs

private theorem no_improve_gramDet_pow_le_ce {k : Nat} (gRat : Nat → Rat)
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k)
    (hg : ShortVecUT gRat (stop - start))
    (hopt0 : ∀ w : Fin (stop - start) → Int, w ≠ 0 →
      blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop (blockUnit0 start stop) ≤
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop w) :
    (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) ^ (stop - start) ≤
      (gRat (stop - start) : ℝ) ^ (stop - start) *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (stop - start - 1) *
        (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
  let s := stop - start
  have hs : 1 ≤ s := by omega
  have hproj := blockClearedNorm_optimal_projected_pow_le_ce gRat b hind start stop hstart hstop hg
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
    _ ≤ (gRat s : ℝ) ^ s * (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) := hmul
    _ = (gRat s : ℝ) ^ s * (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by ring

private theorem bkzStepRel_gramDet_pow_le_ce {k β : Nat} (gRat : Nat → Rat)
    {hk : 1 ≤ k} {hβ : 2 ≤ β} {start : Nat} {hstart : start + 1 < k}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRel hk hβ start hstart δ hδ hδ' b b' improved)
    (hind : b.independent)
    (hg : ShortVecUT gRat (blockLen k β (start + 1))) :
    let stop := min (start + β) k
    let s := blockLen k β (start + 1)
    (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) ^ s ≤
      (gRat s : ℝ) ^ s *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) *
        (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ) := by
  intro stop s
  have hstart_lt : start < stop := by dsimp [stop]; omega
  have hstop_le : stop ≤ k := Nat.min_le_right _ _
  have hs_eq : stop - start = s := rfl
  have hg' : ShortVecUT gRat (stop - start) := by rwa [hs_eq]
  cases hstep with
  | improve z hz_ne _ hopt =>
    let bIns := euclideanInsert b start stop z
    have hins_ind : bIns.independent := euclideanInsert_independent b start stop z hind
    have hshort := blockClearedNorm_optimal_projected_pow_le_ce gRat b hind start stop hstart_lt
      hstop_le hg' z hopt
    have hpow_ins := euclideanInsert_gramDet_pow_le gRat b start stop hstart_lt hstop_le
      hind z hz_ne hshort
    have hlll :
        (Hex.GramSchmidt.Int.gramDet (Hex.lllNative bIns δ hδ hδ' hk) (start + 1) (by omega) : ℝ) ≤
          (Hex.GramSchmidt.Int.gramDet bIns (start + 1) (by omega) : ℝ) := by
      exact_mod_cast lllNative_gramDet_le bIns δ hδ hδ' hk hins_ind (start + 1) (by omega)
    have h1 := (pow_le_pow_left₀ (Nat.cast_nonneg _) hlll (stop - start)).trans hpow_ins
    simpa only [hs_eq] using h1
  | no_improve hopt0 =>
    simpa only [hs_eq] using no_improve_gramDet_pow_le_ce gRat b hind start stop hstart_lt hstop_le hg' hopt0

private theorem bkzStepRel_gTilde_le_ce {k β : Nat} (gRat : Nat → Rat)
    {hk : 1 ≤ k} {hβ : 2 ≤ β} {start : Nat} {hstart : start + 1 < k}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRel hk hβ start hstart δ hδ hδ' b b' improved)
    (hind : b.independent)
    (hg : ShortVecUT gRat (blockLen k β (start + 1)))
    (hgb_pos : (0 : ℝ) < (gRat (blockLen k β (start + 1)) : ℝ)) :
    let stop := min (start + β) k
    let s := blockLen k β (start + 1)
    gTilde b' (start + 1) (by omega) ≤
      Real.log (gRat s : ℝ) +
        (1 - 1 / (s : ℝ)) * gTilde b start (by omega) +
        (1 / (s : ℝ)) * gTilde b stop (Nat.min_le_right _ _) := by
  intro stop s
  have hstop_le : stop ≤ k := Nat.min_le_right _ _
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by dsimp [s, blockLen]; omega)
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb'_ind : b'.independent := bkzStepRel_independent hstep hind
  have hpow_b' := bkzStepRel_gramDet_pow_le_ce gRat hstep hind hg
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
          ≤ (s : ℝ) * Real.log (gRat s : ℝ) +
              ((s - 1 : Nat) : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
              Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) := hlog_le
      _ = (s : ℝ) * (Real.log (gRat s : ℝ) +
            (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
            (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ)) := by
            rw [Nat.cast_sub (by dsimp [s, blockLen]; omega : 1 ≤ s)]
            push_cast; field_simp [hs_ne])
  have hlog_step :
      Real.log (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) ≤
        Real.log (gRat s : ℝ) +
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
      Real.log (gRat s : ℝ) +
        (1 - 1 / (s : ℝ)) *
          (Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) -
            (start : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) +
        (1 / (s : ℝ)) *
          (Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) -
            (stop : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) =
      (Real.log (gRat s : ℝ) +
        (1 - 1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
        (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ)) -
      ((1 - 1 / (s : ℝ)) *
        ((start : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) +
       (1 / (s : ℝ)) *
        ((stop : ℝ) / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ))) := by
    ring
  rw [hrhs_expand, ← hdrift_mul]
  linarith

private theorem bkzTourPrefixRel_inv_ce {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → ShortVecUT gRat s)
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    {m : Nat} {hm : m ≤ k - 1} {b b_m : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourPrefixRel (by omega : 1 ≤ k) hβ δ hδ hδ' m hm b b_m changed)
    (hind : b.independent) (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b r hr ≤ gBar gRat k β r + c * martingaleWeight k r) :
    let c' := (1 - 1 / (bkzN k β : ℝ)) * c
    (∀ r (hr : r ≤ m),
      gTilde b_m r (by omega) ≤ gBar gRat k β r + c' * martingaleWeight k r) ∧
    (∀ r (hr : r ≤ k), min (m + β) k ≤ r →
      Hex.GramSchmidt.Int.gramDet b_m r hr ≤ Hex.GramSchmidt.Int.gramDet b r hr) := by
  let c' := (1 - 1 / (bkzN k β : ℝ)) * c
  have hc'_le : c' ≤ c := by
    dsimp only [c']
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (contractionFactor_le_one (k := k) (β := β) hk) hc
  induction htour with
  | zero b =>
    refine ⟨fun r hr => ?_, fun _ _ _ => le_rfl⟩
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0
    simp [gTilde_zero, gBar_zero, martingaleWeight_zero]
  | @succ m hm b b_m b_next cPrev cStep hprev hstep ih =>
    have hrec := ih hind hinit
    have hb_m_ind : b_m.independent := bkzTourPrefixRel_independent hprev hind
    have hb_next_ind : b_next.independent := bkzStepRel_independent hstep hb_m_ind
    have hb_m_full := bkzTourPrefixRel_fullDet hprev hind
    have hb_next_full := bkzStepRel_fullDet hstep hb_m_ind
    refine ⟨fun r hr => ?_, fun r hr hmin => ?_⟩
    · rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · let stop := min (m + β) k
        let s := blockLen k β (m + 1)
        have hs2 : 2 ≤ s := by dsimp only [s, blockLen]; omega
        have hsβ : s ≤ β := by dsimp only [s, blockLen]; omega
        have hstep_gt := bkzStepRel_gTilde_le_ce gRat hstep hb_m_ind (hg s hs2 hsβ) (hgb_pos s hs2 hsβ)
        have hstop_eq' : m + blockLen k β (m + 1) = stop := by dsimp only [stop, blockLen]; omega
        have hleft : gTilde b_m m (by omega) ≤ gBar gRat k β m + c * martingaleWeight k m := by
          have h1 := hrec.1 m le_rfl
          have hcw := mul_le_mul_of_nonneg_right hc'_le (martingaleWeight_nonneg k m)
          linarith
        have hright : gTilde b_m stop (Nat.min_le_right _ _) ≤
            gBar gRat k β stop + c * martingaleWeight k stop := by
          have hdet_le := hrec.2 stop (Nat.min_le_right _ _) le_rfl
          exact (gTilde_mono hb_m_ind hb_m_full (Nat.min_le_right _ _) hdet_le).trans
            (hinit stop (Nat.min_le_right _ _))
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hw1_nn : (0 : ℝ) ≤ 1 - 1 / (s : ℝ) := by
          have h1s : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
          have := (div_le_one hs_pos).mpr h1s
          linarith
        have hw2_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
        have hsup' :
            Real.log (gRat s : ℝ) +
              (1 - 1 / (s : ℝ)) * gBar gRat k β m +
              (1 / (s : ℝ)) * gBar gRat k β stop ≤
              gBar gRat k β (m + 1) := by
          simpa only [Nat.add_sub_cancel, hstop_eq'] using
            gBar_supersolution gRat (k := k) (β := β) (i := m + 1) hβ (Nat.succ_pos m) (by omega)
        have hmart' :
            (1 - 1 / (s : ℝ)) * martingaleWeight k m +
              (1 / (s : ℝ)) * martingaleWeight k stop ≤
              (1 - 1 / (bkzN k β : ℝ)) * martingaleWeight k (m + 1) := by
          simpa only [Nat.add_sub_cancel, hstop_eq'] using
            martingaleWeight_step_le (k := k) (β := β) (i := m + 1) hβ (Nat.succ_pos m) (by omega)
        have hcomb1 := mul_le_mul_of_nonneg_left hleft hw1_nn
        have hcomb2 := mul_le_mul_of_nonneg_left hright hw2_nn
        have hcomb_c := mul_le_mul_of_nonneg_left hmart' hc
        show gTilde b_next (m + 1) (by omega) ≤
          gBar gRat k β (m + 1) + c' * martingaleWeight k (m + 1)
        dsimp only [c']
        calc
          gTilde b_next (m + 1) (by omega)
              ≤ Real.log (gRat s : ℝ) +
                  (1 - 1 / (s : ℝ)) * gTilde b_m m (by omega) +
                  (1 / (s : ℝ)) * gTilde b_m stop (Nat.min_le_right _ _) := hstep_gt
          _ ≤ Real.log (gRat s : ℝ) +
                (1 - 1 / (s : ℝ)) * (gBar gRat k β m + c * martingaleWeight k m) +
                (1 / (s : ℝ)) * (gBar gRat k β stop + c * martingaleWeight k stop) := by linarith
          _ = (Real.log (gRat s : ℝ) +
                (1 - 1 / (s : ℝ)) * gBar gRat k β m +
                (1 / (s : ℝ)) * gBar gRat k β stop) +
              c * ((1 - 1 / (s : ℝ)) * martingaleWeight k m +
                (1 / (s : ℝ)) * martingaleWeight k stop) := by ring
          _ ≤ gBar gRat k β (m + 1) +
                c * ((1 - 1 / (bkzN k β : ℝ)) * martingaleWeight k (m + 1)) := by linarith
          _ = gBar gRat k β (m + 1) +
                (1 - 1 / (bkzN k β : ℝ)) * c * martingaleWeight k (m + 1) := by ring
      · have hr_le_m : r ≤ m := Nat.le_of_lt_succ hlt
        have hdet_le := bkzStepRel_gramDet_le_outside hstep hb_m_ind r (by omega) (Or.inl hr_le_m)
        exact (gTilde_mono hb_next_ind hb_next_full (by omega) hdet_le).trans (hrec.1 r hr_le_m)
    · have hmin_prev : min (m + β) k ≤ r := le_trans (by omega) hmin
      exact (bkzStepRel_gramDet_le_outside hstep hb_m_ind r hr (Or.inr hmin_prev)).trans
        (hrec.2 r hr hmin_prev)

private theorem bkzTourRel_contraction_ce {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → ShortVecUT gRat s)
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourRel (by omega : 1 ≤ k) hβ δ hδ hδ' b b' changed)
    (hind : b.independent) (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b r hr ≤ gBar gRat k β r + c * martingaleWeight k r) :
    ∀ r (hr : r ≤ k),
      gTilde b' r hr ≤
        gBar gRat k β r + ((1 - 1 / (bkzN k β : ℝ)) * c) * martingaleWeight k r := by
  intro r hr
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · rw [gTilde_full _ (by omega), gBar_full, martingaleWeight_full]; simp
  · exact (bkzTourPrefixRel_inv_ce gRat (hk := hk) hg hgb_pos htour hind c hc hinit).1 r (by omega)

private theorem bkzTourRel_fixedPoint_gTilde_le_ce {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → ShortVecUT gRat s)
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    {b b' : Hex.Matrix Int k k}
    (htour : BkzTourRel (by omega : 1 ≤ k) hβ δ hδ hδ' b b' false)
    (hind : b.independent) :
    b' = b ∧ ∀ r (hr : r ≤ k), gTilde b r hr ≤ gBar gRat k β r := by
  have heq : b' = b := bkzTourRel_eq_of_false htour
  refine ⟨heq, ?_⟩
  rw [heq] at htour
  let ratio : Fin (k + 1) → ℝ := fun r =>
    if _ : 0 < r.val ∧ r.val < k then
      (gTilde b r.val (by omega) - gBar gRat k β r.val) / martingaleWeight k r.val
    else 0
  let C : ℝ := max 0 (Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ k⟩, Finset.mem_univ _⟩ ratio)
  have hC_nn : 0 ≤ C := le_max_left _ _
  have hw_pos : ∀ r : Nat, 0 < r → r < k → 0 < martingaleWeight k r := by
    intro r hr0 hrk
    unfold martingaleWeight
    exact mul_pos (by exact_mod_cast hr0) (by exact_mod_cast (show 0 < k - r by omega))
  have hinit : ∀ r (hr : r ≤ k), gTilde b r hr ≤ gBar gRat k β r + C * martingaleWeight k r := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · rw [gTilde_zero, gBar_zero, martingaleWeight_zero]; simp
    · rcases Nat.eq_or_lt_of_le hr with rfl | hrk
      · rw [gTilde_full _ (by omega), gBar_full, martingaleWeight_full]; simp
      · have hle : ratio ⟨r, by omega⟩ ≤ C :=
          (Finset.le_sup' ratio (Finset.mem_univ (⟨r, by omega⟩ : Fin (k + 1)))).trans (le_max_right _ _)
        have hrat_eq : ratio ⟨r, by omega⟩ =
            (gTilde b r hr - gBar gRat k β r) / martingaleWeight k r := by
          dsimp only [ratio]; rw [dite_eq_left ⟨hr0, hrk⟩]
        rw [hrat_eq, div_le_iff₀ (hw_pos r hr0 hrk)] at hle
        linarith
  have hcont := bkzTourRel_contraction_ce gRat (hk := hk) hg hgb_pos htour hind C hC_nn hinit
  have hC_le : C ≤ (1 - 1 / (bkzN k β : ℝ)) * C := by
    have hfac_nn : 0 ≤ (1 - 1 / (bkzN k β : ℝ)) * C :=
      mul_nonneg (contractionFactor_nonneg hk) hC_nn
    refine max_le hfac_nn ?_
    refine Finset.sup'_le _ _ fun r _ => ?_
    dsimp only [ratio]
    by_cases hmid : 0 < r.val ∧ r.val < k
    · rw [dite_eq_left hmid, div_le_iff₀ (hw_pos r.val hmid.1 hmid.2)]
      linarith [hcont r.val (by omega)]
    · rw [dite_eq_right hmid]; exact hfac_nn
  have hN_pos : (0 : ℝ) < (bkzN k β : ℝ) := by exact_mod_cast bkzN_pos (β := β) hk
  have hC_zero : C ≤ 0 := by
    have hdiv : C / (bkzN k β : ℝ) ≤ 0 := by
      have : (1 - 1 / (bkzN k β : ℝ)) * C = C - C / (bkzN k β : ℝ) := by ring
      linarith
    exact (div_nonpos_iff.mp hdiv).elim (fun h => absurd h.2 (not_le.mpr hN_pos)) (fun h => h.1)
  have hC_eq : C = 0 := le_antisymm hC_zero hC_nn
  intro r hr
  simpa [hC_eq] using hinit r hr

private theorem bkzTourRel_gramDet_one_pow_le_small_ce {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hkβ : k ≤ β} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ShortVecUT gRat k)
    {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourRel (by omega : 1 ≤ k) hβ δ hδ hδ' b b' changed)
    (hind : b.independent) :
    (Hex.GramSchmidt.Int.gramDet b' 1 (by omega) : ℝ) ^ k ≤
      (gRat k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet b' k le_rfl : ℝ) := by
  have hprefix : ∀ (m : Nat) (hm : m ≤ k - 1) (b0 b_m : Hex.Matrix Int k k) (ch : Bool),
      BkzTourPrefixRel (by omega : 1 ≤ k) hβ δ hδ hδ' m hm b0 b_m ch →
      b0.independent → 1 ≤ m →
      (Hex.GramSchmidt.Int.gramDet b_m 1 (by omega) : ℝ) ^ k ≤
        (gRat k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet b_m k le_rfl : ℝ) := by
    intro m hm b0 b_m ch hp hind0 hm1
    induction hp with
    | zero _ => omega
    | @succ m' hm' b0 bMid bNext cPrev cStep hprev hstep ih =>
      rcases Nat.eq_zero_or_pos m' with rfl | hm'pos
      · cases hprev
        have hlen_eq : blockLen k β 1 = k := by unfold blockLen; omega
        have hmin_eq : min (0 + β) k = k := by omega
        have hg' : ShortVecUT gRat (blockLen k β 1) := by rwa [hlen_eq]
        have hpow := bkzStepRel_gramDet_pow_le_ce gRat hstep hind0 hg'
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


structure BetaCertCE (β : Nat) (muHi dHi : Rat) : Prop where
  hβ : 2 ≤ β
  hmuHi_nn : 0 ≤ muHi
  hdHi_nn : 0 ≤ dHi
  hmuHi : muBeta gammaBarRatCE β ≤ (muHi : ℝ)
  hdHi : dBeta gammaBarRatCE β ≤ (dHi : ℝ)


private theorem bkzTourPrefixRel_inv_ce_gs {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → ShortVecUT gRat s)
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    {m : Nat} {hm : m ≤ k - 1} {b b_m : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourPrefixRel (by omega : 1 ≤ k) hβ δ hδ hδ' m hm b b_m changed)
    (hind : b.independent) (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b r hr ≤ gBar gRat k β r + c * martingaleWeight k r) :
    let c' := (1 - 1 / (bkzNGS k β : ℝ)) * c
    (∀ r (hr : r ≤ m),
      gTilde b_m r (by omega) ≤ gBar gRat k β r + c' * martingaleWeight k r) ∧
    (∀ r (hr : r ≤ k), min (m + β) k ≤ r →
      Hex.GramSchmidt.Int.gramDet b_m r hr ≤ Hex.GramSchmidt.Int.gramDet b r hr) := by
  let c' := (1 - 1 / (bkzNGS k β : ℝ)) * c
  induction htour with
  | zero b =>
    refine ⟨fun r hr => ?_, fun _ _ _ => le_rfl⟩
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0
    simp [gTilde_zero, gBar_zero, martingaleWeight_zero]
  | @succ m hm b b_m b_next cPrev cStep hprev hstep ih =>
    have hrec := ih hind hinit
    have hb_m_ind : b_m.independent := bkzTourPrefixRel_independent hprev hind
    have hb_next_ind : b_next.independent := bkzStepRel_independent hstep hb_m_ind
    have hb_m_full := bkzTourPrefixRel_fullDet hprev hind
    have hb_next_full := bkzStepRel_fullDet hstep hb_m_ind
    refine ⟨fun r hr => ?_, fun r hr hmin => ?_⟩
    · rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · let stop := min (m + β) k
        let s := blockLen k β (m + 1)
        have hs2 : 2 ≤ s := by dsimp only [s, blockLen]; omega
        have hsβ : s ≤ β := by dsimp only [s, blockLen]; omega
        have hstep_gt := bkzStepRel_gTilde_le_ce gRat hstep hb_m_ind (hg s hs2 hsβ) (hgb_pos s hs2 hsβ)
        have hstop_eq' : m + blockLen k β (m + 1) = stop := by dsimp only [stop, blockLen]; omega
        -- Keep the ALREADY-CONTRACTED left endpoint `c'` (Gauss–Seidel)!
        have hleft : gTilde b_m m (by omega) ≤ gBar gRat k β m + c' * martingaleWeight k m :=
          hrec.1 m le_rfl
        have hright : gTilde b_m stop (Nat.min_le_right _ _) ≤
            gBar gRat k β stop + c * martingaleWeight k stop := by
          have hdet_le := hrec.2 stop (Nat.min_le_right _ _) le_rfl
          exact (gTilde_mono hb_m_ind hb_m_full (Nat.min_le_right _ _) hdet_le).trans
            (hinit stop (Nat.min_le_right _ _))
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hw1_nn : (0 : ℝ) ≤ 1 - 1 / (s : ℝ) := by
          have h1s : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
          have := (div_le_one hs_pos).mpr h1s
          linarith
        have hw2_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
        have hsup' :
            Real.log (gRat s : ℝ) +
              (1 - 1 / (s : ℝ)) * gBar gRat k β m +
              (1 / (s : ℝ)) * gBar gRat k β stop ≤
              gBar gRat k β (m + 1) := by
          simpa only [Nat.add_sub_cancel, hstop_eq'] using
            gBar_supersolution gRat (k := k) (β := β) (i := m + 1) hβ (Nat.succ_pos m) (by omega)
        have hmart' :
            (1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k m +
              (1 / (s : ℝ)) * martingaleWeight k stop ≤
              (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k (m + 1) := by
          simpa only [Nat.add_sub_cancel, hstop_eq'] using
            martingaleWeight_gs_step_le (k := k) (β := β) (i := m + 1) hβ (Nat.succ_pos m) (by omega)
        have hcomb1 := mul_le_mul_of_nonneg_left hleft hw1_nn
        have hcomb2 := mul_le_mul_of_nonneg_left hright hw2_nn
        have hcomb_c := mul_le_mul_of_nonneg_left hmart' hc
        show gTilde b_next (m + 1) (by omega) ≤
          gBar gRat k β (m + 1) + c' * martingaleWeight k (m + 1)
        dsimp only [c'] at hcomb1 ⊢
        calc
          gTilde b_next (m + 1) (by omega)
              ≤ Real.log (gRat s : ℝ) +
                  (1 - 1 / (s : ℝ)) * gTilde b_m m (by omega) +
                  (1 / (s : ℝ)) * gTilde b_m stop (Nat.min_le_right _ _) := hstep_gt
          _ ≤ Real.log (gRat s : ℝ) +
                (1 - 1 / (s : ℝ)) * (gBar gRat k β m +
                  (1 - 1 / (bkzNGS k β : ℝ)) * c * martingaleWeight k m) +
                (1 / (s : ℝ)) * (gBar gRat k β stop + c * martingaleWeight k stop) := by linarith
          _ = (Real.log (gRat s : ℝ) +
                (1 - 1 / (s : ℝ)) * gBar gRat k β m +
                (1 / (s : ℝ)) * gBar gRat k β stop) +
              c * ((1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k m +
                (1 / (s : ℝ)) * martingaleWeight k stop) := by ring
          _ ≤ gBar gRat k β (m + 1) +
                c * ((1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k (m + 1)) := by linarith
          _ = gBar gRat k β (m + 1) +
                (1 - 1 / (bkzNGS k β : ℝ)) * c * martingaleWeight k (m + 1) := by ring
      · have hr_le_m : r ≤ m := Nat.le_of_lt_succ hlt
        have hdet_le := bkzStepRel_gramDet_le_outside hstep hb_m_ind r (by omega) (Or.inl hr_le_m)
        exact (gTilde_mono hb_next_ind hb_next_full (by omega) hdet_le).trans (hrec.1 r hr_le_m)
    · have hmin_prev : min (m + β) k ≤ r := le_trans (by omega) hmin
      exact (bkzStepRel_gramDet_le_outside hstep hb_m_ind r hr (Or.inr hmin_prev)).trans
        (hrec.2 r hr hmin_prev)

private theorem bkzTourRel_contraction_ce_gs {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → ShortVecUT gRat s)
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    {b b' : Hex.Matrix Int k k} {changed : Bool}
    (htour : BkzTourRel (by omega : 1 ≤ k) hβ δ hδ hδ' b b' changed)
    (hind : b.independent) (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b r hr ≤ gBar gRat k β r + c * martingaleWeight k r) :
    ∀ r (hr : r ≤ k),
      gTilde b' r hr ≤
        gBar gRat k β r + ((1 - 1 / (bkzNGS k β : ℝ)) * c) * martingaleWeight k r := by
  intro r hr
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  · rw [gTilde_full _ (by omega), gBar_full, martingaleWeight_full]; simp
  · exact (bkzTourPrefixRel_inv_ce_gs gRat (hk := hk) hg hgb_pos htour hind c hc hinit).1 r (by omega)

private theorem bkzRunRel_gTilde_le_ce_gs {k β : Nat} (gRat : Nat → Rat)
    {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → ShortVecUT gRat s)
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gRat s : ℝ))
    (hgb_beta : (1 : ℝ) ≤ (gRat β : ℝ))
    {b0 bOut : Hex.Matrix Int k k} {T : Nat}
    (hrun : BkzRunRel (by omega : 1 ≤ k) hβ δ hδ hδ' b0 bOut T)
    (hind : b0.independent) :
    ∀ r (hr : r ≤ k),
      gTilde bOut r hr ≤
        gBar gRat k β r +
          ((1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) * martingaleWeight k r := by
  induction hrun with
  | zero b0 =>
    intro r hr
    simp only [pow_zero, one_mul]
    have hind0 := Hex.lllNative_independent b0 δ hδ hδ' (by omega) hind
    have hred0 := Hex.lllNative_isLLLReduced b0 δ hδ hδ' (by omega) hind
    have hdef := initial_lll_defect_bound _ (by omega) hind0 hδ hδ' hred0 r hr
    have hgbar := gBar_nonneg (gammaBarRat := gRat) (k := k) hβ hgb_beta r
    linarith
  | @step T b0 bPrev bOut _ hprev htour ih =>
    intro r hr
    have hc_nn : 0 ≤ (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ :=
      mul_nonneg (pow_nonneg (gsContractionFactor_nonneg hk hβ) T) (lllLogSlope_nonneg hδ hδ')
    have hindT := bkzRunRel_independent hprev hind
    have hstep := bkzTourRel_contraction_ce_gs gRat (hk := hk) hg hgb_pos htour hindT _ hc_nn (ih hind) r hr
    have hpow :
        (1 - 1 / (bkzNGS k β : ℝ)) * ((1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) =
          (1 - 1 / (bkzNGS k β : ℝ)) ^ (T + 1) * lllLogSlope δ := by
      rw [pow_succ]; ring
    rwa [hpow] at hstep
  | @earlyExit t T b0 bOut hprev _ hfix _ =>
    intro r hr
    have hindOut := bkzRunRel_independent hprev hind
    have hfp := (bkzTourRel_fixedPoint_gTilde_le_ce gRat (hk := hk) hg hgb_pos hfix hindOut).2 r hr
    have hextra_nn :
        0 ≤ ((1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) * martingaleWeight k r :=
      mul_nonneg
        (mul_nonneg (pow_nonneg (gsContractionFactor_nonneg hk hβ) T) (lllLogSlope_nonneg hδ hδ'))
        (martingaleWeight_nonneg k r)
    linarith

/-- **Gauss–Seidel Blichfeldt `HermiteShortVector` Theorem** (`β ≤ 45`):
achieves `O(k² / β²)` tour convergence (`~44×` fewer tours than Jacobi `bkzN`) with ZERO binary changes. -/
theorem bkzRunRel_hermiteShortVector_ce_gs
    {n k β : Nat} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {hk : 1 ≤ k} (hkn : k ≤ n) {hβ : 2 ≤ β} (hβ48 : β ≤ 48)
    {T : Nat} (hT : 1 ≤ T)
    (gammaNum gammaDen : Nat)
    (hgamma : ∀ j, 1 ≤ j → j ≤ n →
      bkzHermiteBoundGS gammaBarRatCE δ j β T ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (basis : Basis k) (hdet : basis.det ≠ 0)
    (bOut : Hex.Matrix Int k k)
    (hrun : BkzRunRel hk hβ δ hδ hδ' (bkzFromBasis basis) bOut T) :
    HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk⟩)[i]) := by
  have hg : ∀ s, 2 ≤ s → s ≤ β → ShortVecUT gammaBarRatCE s :=
    fun s hs2 hsβ => shortVecUT_ce s hs2 (hsβ.trans hβ48)
  have hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (gammaBarRatCE s : ℝ) :=
    fun s hs2 hsβ => gammaBarRatCE_pos_real s (by omega) (hsβ.trans hβ48)
  have hgb_beta : (1 : ℝ) ≤ (gammaBarRatCE β : ℝ) :=
    gammaBarRatCE_ge_one_real β (by omega) hβ48
  have hind0 := bkzFromBasis_independent basis hdet
  have hindOut : bOut.independent := bkzRunRel_independent hrun hind0
  have hfullOut : Hex.GramSchmidt.Int.gramDet bOut k le_rfl =
      Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
    bkzRunRel_fullDet hrun hind0
  refine ⟨bkzFirst_nonzero bOut hk hindOut, ?_, ?_⟩
  · apply bkzMemLattice_to_input basis
    apply (bkzRunRel_memLattice_iff hrun _).mp
    exact Hex.Matrix.row_memLattice bOut ⟨0, hk⟩
  · have hgk := hgamma k hk hkn
    by_cases hk1 : k = 1
    · subst hk1
      have h1 : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        simpa [bkzHermiteBoundGS] using hgk
      apply hermiteLengthBound_of_gramDet_one_le (le_refl 1) basis bOut hindOut hfullOut
        (C := 1) zero_le_one _ h1
      simp only [one_pow, one_mul, Nat.cast_one, div_one, Real.rpow_one, le_refl]
    · have hk2 : 2 ≤ k := by omega
      by_cases hkβ : k ≤ β
      · have hsmall : Real.sqrt (gammaBarRatCE k : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
          simpa [bkzHermiteBoundGS, hk1, hkβ] using hgk
        have hpow_out :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k ≤
              (gammaBarRatCE k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          cases hrun with
          | zero _ => omega
          | step hprev htour =>
            exact bkzTourRel_gramDet_one_pow_le_small_ce gammaBarRatCE (hk := hk2) (hkβ := hkβ)
              (hg k hk2 hkβ) htour (bkzRunRel_independent hprev hind0)
          | earlyExit hprev _ hfix =>
            exact bkzTourRel_gramDet_one_pow_le_small_ce gammaBarRatCE (hk := hk2) (hkβ := hkβ)
              (hg k hk2 hkβ) hfix (bkzRunRel_independent hprev hind0)
        have hgb_nn : (0 : ℝ) ≤ (gammaBarRatCE k : ℝ) := le_of_lt (hgb_pos k hk2 hkβ)
        have hdk_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := Nat.cast_nonneg _
        have hrhs_pow :
            ((gammaBarRatCE k : ℝ) *
              (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k =
            (gammaBarRatCE k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hdk_nn (by omega)]
        have hd1_le :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              (Real.sqrt (gammaBarRatCE k : ℝ)) ^ 2 *
                (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [Real.sq_sqrt hgb_nn]
          apply le_of_pow_le_pow_left₀ (n := k) (by omega)
            (mul_nonneg hgb_nn (Real.rpow_nonneg hdk_nn _))
          rw [hrhs_pow]
          exact hpow_out
        exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
          (Real.sqrt_nonneg _) hd1_le hsmall
      · have hlarge :
            Real.exp
              ((((k : ℝ) - 1) * muBeta gammaBarRatCE β +
                dBeta gammaBarRatCE β / (k : ℝ) +
                ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) / 2) ≤
            (gammaNum : ℝ) / (gammaDen : ℝ) := by
          simpa [bkzHermiteBoundGS, hk1, hkβ] using hgk
        let B : ℝ :=
          ((k : ℝ) - 1) * muBeta gammaBarRatCE β +
          dBeta gammaBarRatCE β / (k : ℝ) +
          ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ
        have hgt : gTilde bOut 1 hk ≤ B := by
          have h := bkzRunRel_gTilde_le_ce_gs gammaBarRatCE (hk := hk2) hg hgb_pos hgb_beta hrun hind0 1 hk
          have h1lt : 1 < k := by omega
          have hw1 : martingaleWeight k 1 = (k : ℝ) - 1 := martingaleWeight_one hk
          have hgbar1 :
              gBar gammaBarRatCE k β 1 =
                muBeta gammaBarRatCE β * ((k : ℝ) - 1) + (1 / (k : ℝ)) * dBeta gammaBarRatCE β := by
            simp [gBar, h1lt, hw1]
          rw [hgbar1, hw1] at h
          exact h.trans_eq (by dsimp [B]; ring)
        have hd1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) := by
          exact_mod_cast gramDet_pos_all bOut hindOut 1 hk
        have hdk_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          exact_mod_cast gramDet_pos_all bOut hindOut k le_rfl
        have hlog_le :
            Real.log (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              B + ((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          unfold gTilde at hgt
          simpa only [Nat.cast_one] using (sub_le_iff_le_add.mp hgt)
        have hexp_le := Real.exp_le_exp.mpr hlog_le
        rw [Real.exp_log hd1_pos, Real.exp_add] at hexp_le
        have hexp_B : Real.exp B = (Real.exp (B / 2)) ^ 2 := by
          rw [sq, ← Real.exp_add, add_halves]
        have hexp_dk :
            Real.exp (((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ)) =
              (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [Real.rpow_def_of_pos hdk_pos, mul_comm]
        rw [hexp_B, hexp_dk] at hexp_le
        exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
          (Real.exp_nonneg _) hexp_le hlarge

theorem bkzHermiteBoundGS_ce_le_rat_uniform
    {δ : Rat} (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1)
    {n β T gammaNum gammaDen : Nat}
    (hβ48 : β ≤ 48) (_hβn : β < n) (hden : 0 < gammaDen)
    {muHi dHi : Rat} (hbc : BetaCertCE β muHi dHi)
    {lnAlphaHi : Rat} (hln_nn : 0 ≤ lnAlphaHi)
    (hslope_le : lllLogSlope δ ≤ (lnAlphaHi : ℝ) / 2)
    {cT_hi : Rat} (hcT_nn : 0 ≤ cT_hi)
    (hcT : (1 - 1 / (bkzNGS n β : ℝ)) ^ T ≤ (cT_hi : ℝ))
    (m p : Nat) (hm : 0 < m) (xHi : Rat)
    (hdim1 : gammaDen ≤ gammaNum)
    (hsmall : ∀ k, 1 ≤ k → k ≤ β → gammaBarRatCE k ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (hmono : dHi ≤ (((β + 1) * n : Nat) : Rat) * muHi)
    (hx_ge : (((n - 1 : Nat) : Rat) * muHi + dHi / (n : Rat) +
      ((n - 1 : Nat) : Rat) * cT_hi * (lnAlphaHi / 2)) / 2 ≤ xHi)
    (hx_le : xHi ≤ ((2 ^ p : Nat) : Rat))
    (hexp_le : expUpperRat m p xHi ≤ (gammaNum : Rat) / (gammaDen : Rat)) :
    ∀ k, 1 ≤ k → k ≤ n →
      bkzHermiteBoundGS gammaBarRatCE δ k β T ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
  have hβ := hbc.hβ
  intro k hk1 hkn
  unfold bkzHermiteBoundGS
  by_cases h1 : k = 1
  · rw [ite_eq_left h1]
    have hdenR : (0 : ℝ) < (gammaDen : ℝ) := by exact_mod_cast hden
    rw [le_div_iff₀ hdenR, one_mul]
    exact_mod_cast hdim1
  · rw [ite_eq_right h1]
    have hk2 : 2 ≤ k := by omega
    by_cases hkβ : k ≤ β
    · rw [ite_eq_left hkβ]
      have hsq := hsmall k hk1 hkβ
      have hsq_real : (gammaBarRatCE k : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
        have hc := (Rat.cast_le (K := ℝ)).mpr hsq
        simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast] using hc
      have hrhs_nn : (0 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by positivity
      calc
        Real.sqrt (gammaBarRatCE k : ℝ) ≤ Real.sqrt (((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt hsq_real
        _ = (gammaNum : ℝ) / (gammaDen : ℝ) := Real.sqrt_sq hrhs_nn
    · rw [ite_eq_right hkβ]
      have hgt : β < k := Nat.lt_of_not_ge hkβ
      have hN_le : (bkzNGS k β : ℝ) ≤ (bkzNGS n β : ℝ) := by exact_mod_cast bkzNGS_mono_left hβ hkn
      have hNk_pos : (0 : ℝ) < (bkzNGS k β : ℝ) := by exact_mod_cast bkzNGS_pos hk2 hβ
      have hcf_k_le_n : 1 - 1 / (bkzNGS k β : ℝ) ≤ 1 - 1 / (bkzNGS n β : ℝ) := by
        have hdiv := one_div_le_one_div_of_le hNk_pos hN_le
        linarith
      have hcf_pow_le : (1 - 1 / (bkzNGS k β : ℝ)) ^ T ≤ (cT_hi : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg hk2 hβ) hcf_k_le_n T).trans hcT
      have hkm1_cast : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      have hkm1_nn : (0 : ℝ) ≤ ((k - 1 : Nat) : ℝ) := Nat.cast_nonneg _
      have hprod_le :
          (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ ≤ (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) :=
        mul_le_mul hcf_pow_le hslope_le (lllLogSlope_nonneg hδ hδ') (by exact_mod_cast hcT_nn)
      have hstep1 :
          (((k : ℝ) - 1) * muBeta gammaBarRatCE β +
            dBeta gammaBarRatCE β / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) ≤
          (((k - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (k : ℝ) +
            ((k - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) := by
        have h1_le : ((k : ℝ) - 1) * muBeta gammaBarRatCE β ≤ ((k - 1 : Nat) : ℝ) * (muHi : ℝ) := by
          rw [← hkm1_cast]; exact mul_le_mul_of_nonneg_left hbc.hmuHi hkm1_nn
        have h2_le : dBeta gammaBarRatCE β / (k : ℝ) ≤ (dHi : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right hbc.hdHi (Nat.cast_nonneg _)
        have h3_le :
            ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ ≤
              ((k - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) := by
          rw [← hkm1_cast, mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left hprod_le hkm1_nn
        linarith
      have hstep2 :
          (((k - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (k : ℝ) +
            ((k - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) ≤
          (((n - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (n : ℝ) +
            ((n - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hkn_pos : (0 : ℝ) < (k : ℝ) * (n : ℝ) := mul_pos hk_pos hn_pos
        have hnm1_cast : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        rw [hkm1_cast, hnm1_cast]
        have hdiff_eq :
            (((n : ℝ) - 1) * (muHi : ℝ) + (dHi : ℝ) / (n : ℝ) +
              ((n : ℝ) - 1) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) -
            (((k : ℝ) - 1) * (muHi : ℝ) + (dHi : ℝ) / (k : ℝ) +
              ((k : ℝ) - 1) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) =
            ((n : ℝ) - (k : ℝ)) *
              (((muHi : ℝ) - (dHi : ℝ) / ((k : ℝ) * (n : ℝ))) +
                (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) := by
          field_simp [hk_pos.ne', hn_pos.ne']; ring
        have hnk_nn : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
          have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
          linarith
        have hd_le : (dHi : ℝ) ≤ ((k : ℝ) * (n : ℝ)) * (muHi : ℝ) := by
          have hmono_real : (dHi : ℝ) ≤ ((((β + 1) * n : Nat) : ℝ)) * (muHi : ℝ) := by
            have hc := (Rat.cast_le (K := ℝ)).mpr hmono
            simpa only [Rat.cast_mul, Rat.cast_natCast] using hc
          have hkn_ge : ((((β + 1) * n : Nat) : ℝ)) ≤ (k : ℝ) * (n : ℝ) := by
            have hnat : (β + 1) * n ≤ k * n := Nat.mul_le_mul_right n (by omega)
            have hc : ((((β + 1) * n : Nat) : ℝ)) ≤ ((k * n : Nat) : ℝ) := by exact_mod_cast hnat
            simpa only [Nat.cast_mul] using hc
          have hmu_nn : (0 : ℝ) ≤ (muHi : ℝ) := by exact_mod_cast hbc.hmuHi_nn
          exact hmono_real.trans (mul_le_mul_of_nonneg_right hkn_ge hmu_nn)
        have hd_div : (dHi : ℝ) / ((k : ℝ) * (n : ℝ)) ≤ (muHi : ℝ) :=
          (div_le_iff₀ hkn_pos).mpr (by linarith)
        have hextra_nn : (0 : ℝ) ≤ (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) := by
          have hc1 : (0 : ℝ) ≤ (cT_hi : ℝ) := by exact_mod_cast hcT_nn
          have hc2 : (0 : ℝ) ≤ (lnAlphaHi : ℝ) := by exact_mod_cast hln_nn
          positivity
        have hprod_nn :
            (0 : ℝ) ≤ ((n : ℝ) - (k : ℝ)) *
              (((muHi : ℝ) - (dHi : ℝ) / ((k : ℝ) * (n : ℝ))) +
                (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) :=
          mul_nonneg hnk_nn (by linarith)
        linarith
      have harg_le_xHi :
          ((((k : ℝ) - 1) * muBeta gammaBarRatCE β +
            dBeta gammaBarRatCE β / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) / 2) ≤ (xHi : ℝ) := by
        have hx_real :
            ((((n - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (n : ℝ) +
              ((n - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) / 2) ≤ (xHi : ℝ) := by
          have hc := (Rat.cast_le (K := ℝ)).mpr hx_ge
          simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using hc
        linarith
      have hx_nn : (0 : Rat) ≤ xHi := by
        have h1 : (0 : Rat) ≤ (((n - 1 : Nat) : Rat) * muHi + dHi / (n : Rat) +
            ((n - 1 : Nat) : Rat) * cT_hi * (lnAlphaHi / 2)) / 2 := by
          have hmu := hbc.hmuHi_nn
          have hd := hbc.hdHi_nn
          positivity
        exact h1.trans hx_ge
      have hexp_real : (expUpperRat m p xHi : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        have hc := (Rat.cast_le (K := ℝ)).mpr hexp_le
        simpa only [Rat.cast_div, Rat.cast_natCast] using hc
      calc
        Real.exp
            ((((k : ℝ) - 1) * muBeta gammaBarRatCE β +
              dBeta gammaBarRatCE β / (k : ℝ) +
              ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) / 2)
            ≤ Real.exp (xHi : ℝ) := Real.exp_le_exp.mpr harg_le_xHi
        _ ≤ (expUpperRat m p xHi : ℝ) := exp_le_expUpperRat hx_nn m p hm hx_le
        _ ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := hexp_real


theorem betaCertCE_16 : BetaCertCE 16 (309877 / 4194304) (64705 / 32768) := by
  have hmuLo : ((19367 / 262144 : Rat) : ℝ) ≤ muBeta gammaBarRatCE 16 :=
    le_muBeta_of_cert gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 16 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 16 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatCE (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatCE_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by interval_cases s <;> norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE_18 : BetaCertCE 18 (292889 / 4194304) (158615 / 65536) := by
  have hmuLo : ((18305 / 262144 : Rat) : ℝ) ≤ muBeta gammaBarRatCE 18 :=
    le_muBeta_of_cert gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 18 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 18 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatCE (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatCE_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by interval_cases s <;> norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE_20 : BetaCertCE 20 (277891 / 4194304) (189557 / 65536) := by
  have hmuLo : ((2171 / 32768 : Rat) : ℝ) ≤ muBeta gammaBarRatCE 20 :=
    le_muBeta_of_cert gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 20 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 20 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatCE (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatCE_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by interval_cases s <;> norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE_22 : BetaCertCE 22 (132659 / 2097152) (220211 / 65536) := by
  have hmuLo : ((8291 / 131072 : Rat) : ℝ) ≤ muBeta gammaBarRatCE 22 :=
    le_muBeta_of_cert gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 22 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 22 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatCE (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatCE_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by interval_cases s <;> norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE_24 : BetaCertCE 24 (31707 / 524288) (63985 / 16384) := by
  have hmuLo : ((15853 / 262144 : Rat) : ℝ) ≤ muBeta gammaBarRatCE 24 :=
    le_muBeta_of_cert gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 24 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 24 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatCE (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatCE_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by interval_cases s <;> norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE_28 : BetaCertCE 28 (233517 / 4194304) (165861 / 32768) := by
  have hmuLo : ((7297 / 131072 : Rat) : ℝ) ≤ muBeta gammaBarRatCE 28 :=
    le_muBeta_of_cert gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 28 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 28 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatCE (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatCE_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by interval_cases s <;> norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE_32 : BetaCertCE 32 (216635 / 4194304) (103885 / 16384) := by
  have hmuLo : ((13539 / 262144 : Rat) : ℝ) ≤ muBeta gammaBarRatCE 32 :=
    le_muBeta_of_cert gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 32 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 32 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatCE (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatCE_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by interval_cases s <;> norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE_36 : BetaCertCE 36 (101337 / 2097152) (504023 / 65536) := by
  have hmuLo : ((12667 / 262144 : Rat) : ℝ) ≤ muBeta gammaBarRatCE 36 :=
    le_muBeta_of_cert gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 36 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 36 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatCE (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatCE_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by interval_cases s <;> norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE_46 : BetaCertCE 46 (87803 / 2097152) (753073 / 65536) := by
  have hmuLo : ((10975 / 262144 : Rat) : ℝ) ≤ muBeta gammaBarRatCE 46 :=
    le_muBeta_of_cert gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 46 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 46 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatCE (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatCE_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by interval_cases s <;> norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE_47 : BetaCertCE 47 (11101 / 262144) (357 / 32) := by
  have hmuLo : ((2775 / 65536 : Rat) : ℝ) ≤ muBeta gammaBarRatCE 47 :=
    le_muBeta_of_cert gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 47 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 47 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatCE (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatCE_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by interval_cases s <;> norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])

theorem betaCertCE_48 : BetaCertCE 48 (85657 / 2097152) (402861 / 32768) := by
  have hmuLo : ((10707 / 262144 : Rat) : ℝ) ≤ muBeta gammaBarRatCE 48 :=
    le_muBeta_of_cert gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 48 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatCE (by omega)
      (gammaBarRatCE_pos 48 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatCE (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatCE_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by interval_cases s <;> norm_num [expLowerScaled, expLowerRat, gammaBarRatCE, Finset.sum_range_succ, Nat.factorial])

theorem target_ce_gs_dim50_beta48_t14 :
    ∀ k, 1 ≤ k → k ≤ 50 →
      bkzHermiteBoundGS gammaBarRatCE (99 / 100) k 48 14 ≤ (3077 : ℝ) / 1000 := by
  have hN : bkzNGS 50 48 = 2 := by decide
  have hcT : (1 - 1 / (bkzNGS 50 48 : ℝ)) ^ 14 ≤ ((1 / 16384 : Rat) : ℝ) := by
    rw [hN]; norm_num
  have h := bkzHermiteBoundGS_ce_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 50) (β := 48) (T := 14) (gammaNum := 3077) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCertCE_48
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 1 / 16384) (by norm_num) hcT
    7 2 (by omega) (9207 / 8192)
    (by omega) (fun k hk1 hkβ => by interval_cases k <;> norm_num [gammaBarRatCE])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_ce_gs_dim56_beta48_t14 :
    ∀ k, 1 ≤ k → k ≤ 56 →
      bkzHermiteBoundGS gammaBarRatCE (99 / 100) k 48 14 ≤ (3433 : ℝ) / 1000 := by
  have hN : bkzNGS 56 48 = 2 := by decide
  have hcT : (1 - 1 / (bkzNGS 56 48 : ℝ)) ^ 14 ≤ ((1 / 16384 : Rat) : ℝ) := by
    rw [hN]; norm_num
  have h := bkzHermiteBoundGS_ce_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 56) (β := 48) (T := 14) (gammaNum := 3433) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCertCE_48
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 1 / 16384) (by norm_num) hcT
    7 2 (by omega) (10103 / 8192)
    (by omega) (fun k hk1 hkβ => by interval_cases k <;> norm_num [gammaBarRatCE])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_ce_gs_dim60_beta48_t14 :
    ∀ k, 1 ≤ k → k ≤ 60 →
      bkzHermiteBoundGS gammaBarRatCE (99 / 100) k 48 14 ≤ (1849 : ℝ) / 500 := by
  have hN : bkzNGS 60 48 = 2 := by decide
  have hcT : (1 - 1 / (bkzNGS 60 48 : ℝ)) ^ 14 ≤ ((1 / 16384 : Rat) : ℝ) := by
    rw [hN]; norm_num
  have h := bkzHermiteBoundGS_ce_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 60) (β := 48) (T := 14) (gammaNum := 1849) (gammaDen := 500)
    (by omega) (by omega) (by omega) betaCertCE_48
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 1 / 16384) (by norm_num) hcT
    7 2 (by omega) (21425 / 16384)
    (by omega) (fun k hk1 hkβ => by interval_cases k <;> norm_num [gammaBarRatCE])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_ce_gs_dim64_beta48_t14 :
    ∀ k, 1 ≤ k → k ≤ 64 →
      bkzHermiteBoundGS gammaBarRatCE (99 / 100) k 48 14 ≤ (3987 : ℝ) / 1000 := by
  have hN : bkzNGS 64 48 = 2 := by decide
  have hcT : (1 - 1 / (bkzNGS 64 48 : ℝ)) ^ 14 ≤ ((1 / 16384 : Rat) : ℝ) := by
    rw [hN]; norm_num
  have h := bkzHermiteBoundGS_ce_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 64) (β := 48) (T := 14) (gammaNum := 3987) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCertCE_48
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 1 / 16384) (by norm_num) hcT
    7 2 (by omega) (22659 / 16384)
    (by omega) (fun k hk1 hkβ => by interval_cases k <;> norm_num [gammaBarRatCE])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_ce_gs_dim64_beta46_t18 :
    ∀ k, 1 ≤ k → k ≤ 64 →
      bkzHermiteBoundGS gammaBarRatCE (99 / 100) k 46 18 ≤ (4091 : ℝ) / 1000 := by
  have hN : bkzNGS 64 46 = 2 := by decide
  have hcT : (1 - 1 / (bkzNGS 64 46 : ℝ)) ^ 18 ≤ ((1 / 262144 : Rat) : ℝ) := by
    rw [hN]; norm_num
  have h := bkzHermiteBoundGS_ce_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 64) (β := 46) (T := 18) (gammaNum := 4091) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCertCE_46
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 1 / 262144) (by norm_num) hcT
    7 2 (by omega) (23079 / 16384)
    (by omega) (fun k hk1 hkβ => by interval_cases k <;> norm_num [gammaBarRatCE])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_ce_gs_dim64_beta24_t29 :
    ∀ k, 1 ≤ k → k ≤ 64 →
      bkzHermiteBoundGS gammaBarRatCE (99 / 100) k 24 29 ≤ (6929 : ℝ) / 1000 := by
  have hN : bkzNGS 64 24 = 3 := by decide
  have hcT : (1 - 1 / (bkzNGS 64 24 : ℝ)) ^ 29 ≤ ((3 / 262144 : Rat) : ℝ) := by
    rw [hN]; norm_num
  have h := bkzHermiteBoundGS_ce_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 64) (β := 24) (T := 29) (gammaNum := 6929) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCertCE_24
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 3 / 262144) (by norm_num) hcT
    7 2 (by omega) (31713 / 16384)
    (by omega) (fun k hk1 hkβ => by interval_cases k <;> norm_num [gammaBarRatCE])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_ce_gs_dim64_beta32_t30 :
    ∀ k, 1 ≤ k → k ≤ 64 →
      bkzHermiteBoundGS gammaBarRatCE (99 / 100) k 32 30 ≤ (1337 : ℝ) / 250 := by
  have hN : bkzNGS 64 32 = 3 := by decide
  have hcT : (1 - 1 / (bkzNGS 64 32 : ℝ)) ^ 30 ≤ ((1 / 131072 : Rat) : ℝ) := by
    rw [hN]; norm_num
  have h := bkzHermiteBoundGS_ce_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 64) (β := 32) (T := 30) (gammaNum := 1337) (gammaDen := 250)
    (by omega) (by omega) (by omega) betaCertCE_32
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 1 / 131072) (by norm_num) hcT
    7 2 (by omega) (27469 / 16384)
    (by omega) (fun k hk1 hkβ => by interval_cases k <;> norm_num [gammaBarRatCE])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_ce_gs_dim64_beta36_t16 :
    ∀ k, 1 ≤ k → k ≤ 64 →
      bkzHermiteBoundGS gammaBarRatCE (99 / 100) k 36 16 ≤ (4867 : ℝ) / 1000 := by
  have hN : bkzNGS 64 36 = 2 := by decide
  have hcT : (1 - 1 / (bkzNGS 64 36 : ℝ)) ^ 16 ≤ ((1 / 65536 : Rat) : ℝ) := by
    rw [hN]; norm_num
  have h := bkzHermiteBoundGS_ce_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 64) (β := 36) (T := 16) (gammaNum := 4867) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCertCE_36
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 1 / 65536) (by norm_num) hcT
    7 2 (by omega) (25925 / 16384)
    (by omega) (fun k hk1 hkβ => by interval_cases k <;> norm_num [gammaBarRatCE])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_ce_gs_dim72_beta32_t30 :
    ∀ k, 1 ≤ k → k ≤ 72 →
      bkzHermiteBoundGS gammaBarRatCE (99 / 100) k 32 30 ≤ (6539 : ℝ) / 1000 := by
  have hN : bkzNGS 72 32 = 3 := by decide
  have hcT : (1 - 1 / (bkzNGS 72 32 : ℝ)) ^ 30 ≤ ((1 / 131072 : Rat) : ℝ) := by
    rw [hN]; norm_num
  have h := bkzHermiteBoundGS_ce_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 72) (β := 32) (T := 30) (gammaNum := 6539) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCertCE_32
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 1 / 131072) (by norm_num) hcT
    7 2 (by omega) (7691 / 4096)
    (by omega) (fun k hk1 hkβ => by interval_cases k <;> norm_num [gammaBarRatCE])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_ce_gs_dim80_beta28_t40 :
    ∀ k, 1 ≤ k → k ≤ 80 →
      bkzHermiteBoundGS gammaBarRatCE (99 / 100) k 28 40 ≤ (9309 : ℝ) / 1000 := by
  have hN : bkzNGS 80 28 = 4 := by decide
  have hcT : (1 - 1 / (bkzNGS 80 28 : ℝ)) ^ 40 ≤ ((3 / 262144 : Rat) : ℝ) := by
    rw [hN]; norm_num
  have h := bkzHermiteBoundGS_ce_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 80) (β := 28) (T := 40) (gammaNum := 9309) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCertCE_28
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 3 / 262144) (by norm_num) hcT
    7 2 (by omega) (36551 / 16384)
    (by omega) (fun k hk1 hkβ => by interval_cases k <;> norm_num [gammaBarRatCE])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_ce_gs_dim88_beta22_t65 :
    ∀ k, 1 ≤ k → k ≤ 88 →
      bkzHermiteBoundGS gammaBarRatCE (99 / 100) k 22 65 ≤ (799 : ℝ) / 50 := by
  have hN : bkzNGS 88 22 = 6 := by decide
  have hcT : (1 - 1 / (bkzNGS 88 22 : ℝ)) ^ 65 ≤ ((1 / 65536 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 6) (T := 65) (by omega)
      (rLog := 382355 / 2097152) (cT_hi := 1 / 65536) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4 (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBoundGS_ce_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 88) (β := 22) (T := 65) (gammaNum := 799) (gammaDen := 50)
    (by omega) (by omega) (by omega) betaCertCE_22
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 1 / 65536) (by norm_num) hcT
    7 2 (by omega) (22699 / 8192)
    (by omega) (fun k hk1 hkβ => by interval_cases k <;> norm_num [gammaBarRatCE])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_ce_gs_dim96_beta18_t100 :
    ∀ k, 1 ≤ k → k ≤ 96 →
      bkzHermiteBoundGS gammaBarRatCE (99 / 100) k 18 100 ≤ (2793 : ℝ) / 100 := by
  have hN : bkzNGS 96 18 = 9 := by decide
  have hcT : (1 - 1 / (bkzNGS 96 18 : ℝ)) ^ 100 ≤ ((1 / 65536 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 9) (T := 100) (by omega)
      (rLog := 7719 / 65536) (cT_hi := 1 / 65536) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4 (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBoundGS_ce_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 96) (β := 18) (T := 100) (gammaNum := 2793) (gammaDen := 100)
    (by omega) (by omega) (by omega) betaCertCE_18
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 1 / 65536) (by norm_num) hcT
    7 2 (by omega) (54553 / 16384)
    (by omega) (fun k hk1 hkβ => by interval_cases k <;> norm_num [gammaBarRatCE])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

theorem target_ce_gs_dim100_beta16_t135 :
    ∀ k, 1 ≤ k → k ≤ 100 →
      bkzHermiteBoundGS gammaBarRatCE (99 / 100) k 16 135 ≤ (1957 : ℝ) / 50 := by
  have hN : bkzNGS 100 16 = 12 := by decide
  have hcT : (1 - 1 / (bkzNGS 100 16 : ℝ)) ^ 135 ≤ ((1 / 65536 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 12) (T := 135) (by omega)
      (rLog := 45619 / 524288) (cT_hi := 1 / 65536) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4 (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBoundGS_ce_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 100) (β := 16) (T := 135) (gammaNum := 1957) (gammaDen := 50)
    (by omega) (by omega) (by omega) betaCertCE_16
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 1 / 65536) (by norm_num) hcT
    7 2 (by omega) (30041 / 8192)
    (by omega) (fun k hk1 hkβ => by interval_cases k <;> norm_num [gammaBarRatCE])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h


#print axioms bkzRunRel_hermiteShortVector_ce_gs
#print axioms target_ce_gs_dim64_beta48_t14
#print axioms target_ce_gs_dim50_beta48_t14
#print axioms target_ce_gs_dim72_beta32_t30
#print axioms target_ce_gs_dim100_beta16_t135

end HermiteSVP.Bkz
