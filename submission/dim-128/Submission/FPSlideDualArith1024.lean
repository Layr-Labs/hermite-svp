import Submission.FPSlideDualMathBridge

/-!
# Concrete `dim-1024` Fixed-Point `FP-SlideDual-104` Arithmetic & `SDCtrlArith` (`FPSlideDualArith1024`)

Instantiates all track-level numeric bounds for `dim-1024` (`FP_N = 1024`, `FP_MAX_Q = 104`,
`DBKZ_K = 104`, `SD_TOURS1 = 3600`, `SD_TOURS2 = 260`, `FP_P = 4096`, `FP_L_B = 10`,
`FP_L_BTMP = 34`, `FP_L_MU = 65`, `FP_L_W = 94`, `FP_DELTA = 1983/2000`, `alpha = 50/37`,
`M_sq_0 = 2^1160`, `S1 = 2^586`):
1. `fpParams1024 : FPParams` (`d_swap = 2479/2500`, `e_half = 83`),
2. Shared `c = 13` pure-LLL `ChernoffSpec` certificates (`nodeCapLLL31 = 1.04e28`, `nodeCapLLL32 = 5.42e29`)
   verified via pure `Nat` integer `decide` checks,
3. `hadamard_lllPhi_bound1024`, `lll_bounds1024`, `hfuel1_1024` (`56162304`), `hfuel3_1024` (`168486912`),
4. Runtime-`q` (`2 ≤ q ≤ 104`) primal & dual `FPEnum128ArithOk`, `DualSetupArithOk`, and exact
   forward-substitution dual suffix + shift bounds (`|z u| ≤ 4500`, `|fpSj| ≤ 4500 * 2^P`) via
   `dual_perturbation_identity`,
5. Complete `mkSDCtrlArith1024 : SDCtrlArith fpParams1024 B0 ...`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

namespace HermiteSVP.Gen

open scoped BigOperators Classical Matrix
open HermiteSVP.FP HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPDBKZ HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Gen.FPSlideDualBarrier

-- =====================================================================
-- 1b. Global `[0, k)` Sublattice-Volume Fuel Bound (`bD_rel_bound_of_lll`)
-- =====================================================================

private theorem finset_prod_le_prod_q' {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℚ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a t))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      ((h0 a (Finset.mem_insert_self a t)).trans (h1 a (Finset.mem_insert_self a t)))

-- =====================================================================
-- 1b. Global `[0, k)` Sublattice-Volume Fuel Bound (`bD_rel_bound_of_lll`)
-- =====================================================================

private def gramQ {n k : Nat} (A : Fin n → Fin k → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => ∑ c : Fin k, A i c * A j c

private theorem gramQ_eq_mul_transpose {n k : Nat} (A : Fin n → Fin k → ℚ) :
    gramQ A = Matrix.of A * (Matrix.of A)ᵀ := by
  ext i j; simp [gramQ, Matrix.mul_apply]

private theorem gramQ_det_mul_left {n k : Nat} (E : Matrix (Fin n) (Fin n) ℚ) (A : Fin n → Fin k → ℚ) :
    (gramQ (fun i c => ∑ j : Fin n, E i j * A j c)).det = E.det ^ 2 * (gramQ A).det := by
  have hB : Matrix.of (fun i c => ∑ j : Fin n, E i j * A j c) = E * Matrix.of A := by
    ext i c; simp [Matrix.mul_apply]
  rw [gramQ_eq_mul_transpose, hB, Matrix.transpose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc E (Matrix.of A), ← gramQ_eq_mul_transpose,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring

private theorem gramQ_det_nonneg : ∀ {n k : Nat} (A : Fin n → Fin k → ℚ), 0 ≤ (gramQ A).det
  | 0, _, _ => by simp [gramQ]
  | m + 1, k, A => by
    let d0 : ℚ := ∑ c : Fin k, A 0 c * A 0 c
    have hd0_nn : 0 ≤ d0 := Finset.sum_nonneg fun c _ => mul_self_nonneg (A 0 c)
    by_cases hd0 : d0 = 0
    · have hA0 : ∀ c : Fin k, A 0 c = 0 := fun c => by
        have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (A 0 j))).mp hd0 c (Finset.mem_univ c)
        exact mul_self_eq_zero.mp h
      have hrow0 : ∀ j : Fin (m + 1), gramQ A 0 j = 0 := fun j => by
        simp [gramQ, hA0]
      rw [Matrix.det_eq_zero_of_row_eq_zero 0 hrow0]
    · have hd0_pos : 0 < d0 := lt_of_le_of_ne hd0_nn (Ne.symm hd0)
      let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
        Matrix.of fun i j => if i = j then 1 else if j = 0 then -(∑ c : Fin k, A i c * A 0 c) / d0 else 0
      have hET_ut : Eᵀ.BlockTriangular id := by
        intro i j hij
        simp only [Matrix.transpose_apply, E, Matrix.of_apply, id_eq] at hij ⊢
        have hne : j ≠ i := ne_of_lt hij
        have hi0 : i ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero j.val hij
        simp [hne, hi0]
      have hE_det : E.det = 1 := by
        rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular hET_ut]
        exact Finset.prod_eq_one fun i _ => by simp [E]
      let B : Fin (m + 1) → Fin k → ℚ := fun i c => ∑ j : Fin (m + 1), E i j * A j c
      have hB0 : ∀ c : Fin k, B 0 c = A 0 c := fun c => by
        dsimp only [B]
        rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp [E]
        · intro j _ hj; simp [E, hj, Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hBsucc : ∀ (t : Fin m) (c : Fin k),
          B t.succ c = A t.succ c - ((∑ c' : Fin k, A t.succ c' * A 0 c') / d0) * A 0 c := fun t c => by
        dsimp only [B]
        rw [Fin.sum_univ_succ, Finset.sum_eq_single t]
        · simp only [E, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte]; ring
        · intro j _ hjt
          have hne : t.succ ≠ j.succ := fun h => hjt (Fin.succ_inj.mp h).symm
          simp [E, hne, Fin.succ_ne_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have horth : ∀ t : Fin m, gramQ B 0 t.succ = 0 := fun t => by
        simp only [gramQ, Matrix.of_apply, hB0, hBsucc]
        have h1 : ∑ c : Fin k, A 0 c * (A t.succ c - ((∑ c' : Fin k, A t.succ c' * A 0 c') / d0) * A 0 c) =
            (∑ c : Fin k, A t.succ c * A 0 c) - ((∑ c' : Fin k, A t.succ c' * A 0 c') / d0) * d0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          congr 1
          · exact Finset.sum_congr rfl fun c _ => mul_comm _ _
          · dsimp only [d0]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [h1, div_mul_cancel₀ _ hd0_pos.ne', sub_self]
      have hG00 : gramQ B 0 0 = d0 := by simp [gramQ, hB0, d0]
      have hdetB : (gramQ B).det = d0 * (gramQ (fun t : Fin m => B t.succ)).det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have hsum0 : ∑ j : Fin m, (-1 : ℚ) ^ (j.succ : Nat) * gramQ B 0 j.succ *
            ((gramQ B).submatrix Fin.succ j.succ.succAbove).det = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [horth j]; ring
        rw [hsum0, add_zero, hG00]
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
        rfl
      have hdet_eq : (gramQ B).det = (gramQ A).det := by
        rw [gramQ_det_mul_left E A, hE_det]; ring
      rw [← hdet_eq, hdetB]
      exact mul_nonneg hd0_pos.le (gramQ_det_nonneg (fun t : Fin m => B t.succ))

private theorem gramQ_det_pos_of_succ_pos {m k : Nat} (A : Fin (m + 1) → Fin k → ℚ)
    (hpos : 0 < (gramQ A).det) :
    0 < (gramQ (fun i : Fin m => A i.castSucc)).det := by
  let A0 : Fin m → Fin k → ℚ := fun i => A i.castSucc
  have hnn : 0 ≤ (gramQ A0).det := gramQ_det_nonneg A0
  refine lt_of_le_of_ne hnn fun heq => ?_
  obtain ⟨v, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr heq.symm
  have hsq_sum : ∑ c : Fin k, (∑ i : Fin m, v i * A0 i c) ^ 2 = 0 := by
    have heq1 : ∑ c : Fin k, (∑ i : Fin m, v i * A0 i c) ^ 2 =
        ∑ i : Fin m, v i * ((gramQ A0).mulVec v i) := by
      simp only [sq, Matrix.mulVec, dotProduct, gramQ, Matrix.of_apply]
      calc ∑ c : Fin k, (∑ i : Fin m, v i * A0 i c) * (∑ j : Fin m, v j * A0 j c)
          = ∑ c : Fin k, ∑ i : Fin m, ∑ j : Fin m, v i * (A0 i c * A0 j c) * v j := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin m, ∑ c : Fin k, ∑ j : Fin m, v i * (A0 i c * A0 j c) * v j := Finset.sum_comm
        _ = ∑ i : Fin m, ∑ j : Fin m, ∑ c : Fin k, v i * (A0 i c * A0 j c) * v j :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin m, v i * ∑ j : Fin m, (∑ c : Fin k, A0 i c * A0 j c) * v j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
    rw [heq1]; exact Finset.sum_eq_zero fun i _ => by rw [congrFun hMv i, Pi.zero_apply, mul_zero]
  have hlin : ∀ c : Fin k, ∑ i : Fin m, v i * A0 i c = 0 := fun c => by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun c' _ => sq_nonneg _)).mp hsq_sum c (Finset.mem_univ c)
    exact sq_eq_zero_iff.mp h
  let v' : Fin (m + 1) → ℚ := Fin.snoc v 0
  have hv'_ne : v' ≠ 0 := fun h0 => hv_ne (funext fun i => by
    have := congrFun h0 i.castSucc; simpa [v'] using this)
  have hMv' : (gramQ A).mulVec v' = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, gramQ, Matrix.of_apply, Pi.zero_apply]
    have hswap : ∑ j : Fin (m + 1), (∑ c : Fin k, A i c * A j c) * v' j =
        ∑ c : Fin k, A i c * ∑ j : Fin (m + 1), v' j * A j c := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hswap]
    refine Finset.sum_eq_zero fun c _ => ?_
    have h0 : ∑ j : Fin (m + 1), v' j * A j c = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [v', Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
      exact hlin c
    rw [h0, mul_zero]
  have hdet0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v', hv'_ne, hMv'⟩
  linarith

private theorem det_update_last_diag {m : Nat} (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) (α : ℚ) :
    (Matrix.of fun i j => G i j + if i = Fin.last m ∧ j = Fin.last m then α else 0).det =
      G.det + α * (G.submatrix Fin.castSucc Fin.castSucc).det := by
  let eLast : Fin (m + 1) → ℚ := fun j => if j = Fin.last m then α else 0
  have hmat : (Matrix.of fun i j => G i j + if i = Fin.last m ∧ j = Fin.last m then α else 0) =
      G.updateRow (Fin.last m) (G (Fin.last m) + eLast) := by
    ext i j
    by_cases hi : i = Fin.last m
    · subst hi; simp [Matrix.updateRow_self, eLast]
    · simp [Matrix.updateRow_ne hi, hi]
  rw [hmat, Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
  congr 1
  rw [Matrix.det_succ_row _ (Fin.last m), Finset.sum_eq_single (Fin.last m)]
  · have hsign : (-1 : ℚ) ^ ((Fin.last m : Nat) + (Fin.last m : Nat)) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    have hsub : (G.updateRow (Fin.last m) eLast).submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
        G.submatrix Fin.castSucc Fin.castSucc := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last]
      rw [Matrix.updateRow_ne (Fin.castSucc_ne_last i)]
    simp only [Matrix.updateRow_self, eLast, ↓reduceIte, hsign, one_mul, hsub]
  · intro j _ hj; simp [Matrix.updateRow_self, eLast, hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private def gramRowsI {m k : Nat} (M : Fin m → Fin k → ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => ∑ c : Fin k, M i c * M j c

private theorem gramRowsI_cast_eq_gramQ {m k : Nat} (M : Fin m → Fin k → ℤ) :
    ((gramRowsI M).det : ℚ) = (gramQ (fun i c => (M i c : ℚ))).det := by
  change (Int.castRingHom ℚ) (gramRowsI M).det = (gramQ (fun i c => (M i c : ℚ))).det
  rw [RingHom.map_det]
  congr 1; ext i j; simp [gramRowsI, gramQ]

private theorem elim_col_p {m k : Nat} (R_init : Fin k → Fin k → ℤ) (p : Fin k) :
    ∀ (S : Nat) (M : Fin (m + 1) → Fin k → ℤ) (U : Fin (m + 1) → Fin k → ℤ),
      (∑ i : Fin (m + 1), (U i p).natAbs) = S →
      0 < S →
      (∀ i c, M i c = ∑ j : Fin k, U i j * R_init j c) →
      (∀ i (j : Fin k), p.val < j.val → U i j = 0) →
      ∃ (M' : Fin (m + 1) → Fin k → ℤ) (U' : Fin (m + 1) → Fin k → ℤ),
        (gramRowsI M').det = (gramRowsI M).det ∧
        (∀ i c, M' i c = ∑ j : Fin k, U' i j * R_init j c) ∧
        (∀ i (j : Fin k), p.val < j.val → U' i j = 0) ∧
        U' (Fin.last m) p ≠ 0 ∧
        (∀ i : Fin m, U' i.castSucc p = 0) := by
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ih =>
    intro M U hS hSpos hMU hhi
    by_cases htwo : ∃ i j : Fin (m + 1), i ≠ j ∧ U i p ≠ 0 ∧ U j p ≠ 0
    · obtain ⟨i0, j0, hne0, hi0, hj0⟩ := htwo
      have ⟨i, j, hij, hi_nz, hj_nz, hle⟩ :
          ∃ i j : Fin (m + 1), i ≠ j ∧ U i p ≠ 0 ∧ U j p ≠ 0 ∧ (U i p).natAbs ≤ (U j p).natAbs := by
        by_cases h : (U i0 p).natAbs ≤ (U j0 p).natAbs
        · exact ⟨i0, j0, hne0, hi0, hj0, h⟩
        · exact ⟨j0, i0, hne0.symm, hj0, hi0, by omega⟩
      let sgn : ℤ := if 0 < U i p * U j p then -1 else 1
      let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ).updateRow j
          ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) j + sgn • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i)
      have hE_det : E.det = 1 := by
        dsimp only [E]
        rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_one,
            Matrix.det_updateRow_smul,
            Matrix.det_zero_of_row_eq hij.symm (by simp [Matrix.updateRow_self, Matrix.updateRow_ne hij])]
        ring
      let U1 : Fin (m + 1) → Fin k → ℤ := fun a col => if a = j then U j col + sgn * U i col else U a col
      let M1 : Fin (m + 1) → Fin k → ℤ := fun a c => if a = j then M j c + sgn * M i c else M a c
      have hM1_eq : Matrix.of M1 = E * Matrix.of M := by
        ext a c
        simp only [M1, E, Matrix.mul_apply, Matrix.of_apply]
        by_cases haj : a = j
        · subst haj
          simp only [↓reduceIte, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_assoc]
          rw [Finset.sum_ite_eq, ← Finset.mul_sum, Finset.sum_ite_eq]; simp
        · simp only [haj, ↓reduceIte, Matrix.updateRow_ne haj, Matrix.one_apply, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_ite_eq]; simp
      have hdet1 : (gramRowsI M1).det = (gramRowsI M).det := by
        have hG1 : gramRowsI M1 = E * gramRowsI M * Eᵀ := by
          have h1 : gramRowsI M1 = Matrix.of M1 * (Matrix.of M1)ᵀ := by ext a b; simp [gramRowsI, Matrix.mul_apply]
          have h2 : gramRowsI M = Matrix.of M * (Matrix.of M)ᵀ := by ext a b; simp [gramRowsI, Matrix.mul_apply]
          rw [h1, hM1_eq, Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc E (Matrix.of M), ← h2]
        rw [hG1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hE_det]; ring
      have hdec : (U1 j p).natAbs < (U j p).natAbs := by
        simp only [U1, ↓reduceIte, sgn]
        have hi_pos_abs : 0 < (U i p).natAbs := Int.natAbs_pos.mpr hi_nz
        split_ifs with hmul
        · have hsame : (0 < U i p ∧ 0 < U j p) ∨ (U i p < 0 ∧ U j p < 0) := by
            rcases lt_or_gt_of_ne hi_nz with h1 | h1 <;> rcases lt_or_gt_of_ne hj_nz with h2 | h2
            · exact Or.inr ⟨h1, h2⟩
            · nlinarith
            · nlinarith
            · exact Or.inl ⟨h1, h2⟩
          rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · have hopp : (0 < U i p ∧ U j p < 0) ∨ (U i p < 0 ∧ 0 < U j p) := by
            rcases lt_or_gt_of_ne hi_nz with h1 | h1 <;> rcases lt_or_gt_of_ne hj_nz with h2 | h2
            · nlinarith
            · exact Or.inr ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · nlinarith
          rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hS1_lt : ∑ a : Fin (m + 1), (U1 a p).natAbs < S := by
        rw [← hS]
        refine Finset.sum_lt_sum (fun a _ => ?_) ⟨j, Finset.mem_univ j, hdec⟩
        by_cases haj : a = j
        · subst haj; exact hdec.le
        · simp [U1, haj]
      have hS1_pos : 0 < ∑ a : Fin (m + 1), (U1 a p).natAbs := by
        have h1 : 0 < (U1 i p).natAbs := by simp [U1, hij, Int.natAbs_pos.mpr hi_nz]
        have h2 := Finset.single_le_sum (f := fun a : Fin (m + 1) => (U1 a p).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hMU1 : ∀ a c, M1 a c = ∑ col : Fin k, U1 a col * R_init col c := fun a c => by
        dsimp only [M1, U1]; split_ifs
        · rw [hMU j c, hMU i c, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun col _ => by ring
        · exact hMU a c
      have hhi1 : ∀ a (col : Fin k), p.val < col.val → U1 a col = 0 := fun a col hcol => by
        dsimp only [U1]; split_ifs
        · rw [hhi j col hcol, hhi i col hcol]; ring
        · exact hhi a col hcol
      obtain ⟨M', U', hd', hMU', hhi', hlast', hzero'⟩ := ih _ hS1_lt M1 U1 rfl hS1_pos hMU1 hhi1
      exact ⟨M', U', hd'.trans hdet1, hMU', hhi', hlast', hzero'⟩
    · push_neg at htwo
      have hex : ∃ i0 : Fin (m + 1), U i0 p ≠ 0 := by
        by_contra hall; push_neg at hall
        have h0 : ∑ i : Fin (m + 1), (U i p).natAbs = 0 := Finset.sum_eq_zero fun i _ => by simp [hall i]
        omega
      obtain ⟨i0, hi0⟩ := hex
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i0 (Fin.last m)
      let M' : Fin (m + 1) → Fin k → ℤ := fun a => M (σ a)
      let U' : Fin (m + 1) → Fin k → ℤ := fun a => U (σ a)
      have hdet' : (gramRowsI M').det = (gramRowsI M).det := by
        have hsub : gramRowsI M' = (gramRowsI M).submatrix σ σ := by ext a b; rfl
        rw [hsub, Matrix.det_submatrix_equiv_self σ]
      refine ⟨M', U', hdet', fun a c => hMU (σ a) c, fun a col hcol => hhi (σ a) col hcol, ?_, fun i => ?_⟩
      · simp [U', σ, hi0]
      · have hne : σ i.castSucc ≠ i0 := fun heq => by
          have := σ.injective (heq.trans (by simp [σ] : i0 = σ (Fin.last m)))
          exact Fin.castSucc_ne_last i this
        exact htwo i0 (σ i.castSucc) hne.symm hi0

private theorem gsDot_row_bStar_eq_zero {k : Nat} {R_init : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R_init).det ≠ 0) {p j : Nat} (hp : p < k) (hjp : j < p) :
    gsDot (fun c => (R_init ⟨j, by omega⟩ c : ℚ)) (bStar R_init p hp) = 0 := by
  have hdecomp : (fun c => (R_init ⟨j, by omega⟩ c : ℚ)) = fun c =>
      bStar R_init j (by omega) c +
      ∑ l : Fin j, gsMuQ R_init j l.val (by omega) (by omega) * bStar R_init l.val (by omega) c := by
    funext c
    conv_lhs => rw [show (R_init ⟨j, by omega⟩ c : ℚ) = bStar R_init j (by omega) c +
      ∑ l : Fin j, (gsDot (fun r => (R_init ⟨j, by omega⟩ r : ℚ)) (bStar R_init l.val (by omega)) /
        gsDot (bStar R_init l.val (by omega)) (bStar R_init l.val (by omega))) * bStar R_init l.val (by omega) c
      by rw [bStar]; ring]
    rfl
  rw [hdecomp]; unfold gsDot
  simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  have h1 : ∑ c : Fin k, bStar R_init j (by omega) c * bStar R_init p hp c = 0 := by
    rw [show (∑ c : Fin k, bStar R_init j (by omega) c * bStar R_init p hp c) =
          gsDot (bStar R_init p hp) (bStar R_init j (by omega)) by
            unfold gsDot; exact Finset.sum_congr rfl fun c _ => mul_comm _ _]
    exact (bStar_props R_init hdet p hp).1 j hjp
  have h2 : ∑ c : Fin k, ∑ l : Fin j,
      gsMuQ R_init j l.val (by omega) (by omega) * bStar R_init l.val (by omega) c * bStar R_init p hp c = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hfac : ∑ c : Fin k, gsMuQ R_init j l.val (by omega) (by omega) *
        bStar R_init l.val (by omega) c * bStar R_init p hp c =
        gsMuQ R_init j l.val (by omega) (by omega) * gsDot (bStar R_init p hp) (bStar R_init l.val (by omega)) := by
      unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [hfac, (bStar_props R_init hdet p hp).1 l.val (by omega), mul_zero]
  rw [h1, h2, add_zero]

private theorem gramRowsI_det_ge_prod {k : Nat} (R_init : Fin k → Fin k → ℤ)
    (hdet0 : (Matrix.of R_init).det ≠ 0) :
    ∀ (m N : Nat) (hNk : N ≤ k) (M : Fin m → Fin k → ℤ) (U : Fin m → Fin k → ℤ),
      (∀ i c, M i c = ∑ j : Fin k, U i j * R_init j c) →
      (∀ i (j : Fin k), N ≤ j.val → U i j = 0) →
      0 < (gramRowsI M).det →
      ∃ r : Fin m → Fin N,
        (∀ a b : Fin m, a < b → (r a).val < (r b).val) ∧
        ∏ t : Fin m, gsSqQ R_init (r t).val (by omega) ≤ ((gramRowsI M).det : ℚ) := by
  intro m
  induction m with
  | zero =>
    intro N _ M _ _ _ _
    exact ⟨Fin.elim0, fun a => Fin.elim0 a, by simp [gramRowsI]⟩
  | succ m ih =>
    intro N hNk M U hMU hhi hpos
    let S := (Finset.range N).filter (fun col => ∃ i : Fin (m + 1), ∃ hc : col < k, U i ⟨col, hc⟩ ≠ 0)
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hU0 : ∀ i (j : Fin k), U i j = 0 := fun i j => by
        by_cases hj : j.val < N
        · by_contra hne
          have hmem : j.val ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, i, j.isLt, hne⟩
          rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
        · exact hhi i j (by omega)
      have hrow0 : ∀ j : Fin (m + 1), gramRowsI M 0 j = 0 := fun j => by
        simp [gramRowsI, hMU, hU0]
      rw [Matrix.det_eq_zero_of_row_eq_zero 0 hrow0] at hpos
      omega
    set pVal := S.max' hSne
    have hp_mem : pVal ∈ S := Finset.max'_mem S hSne
    have hpN : pVal < N := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1
    have hpk : pVal < k := by omega
    let p : Fin k := ⟨pVal, hpk⟩
    have hhi_p : ∀ i (j : Fin k), p.val < j.val → U i j = 0 := fun i j hjp => by
      by_cases hjN : j.val < N
      · by_contra hne
        have hle := Finset.le_max' S j.val (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, i, j.isLt, hne⟩)
        dsimp only [p] at hjp; omega
      · exact hhi i j (by omega)
    have hSpos : 0 < ∑ i : Fin (m + 1), (U i p).natAbs := by
      obtain ⟨i0, _, hi0⟩ := (Finset.mem_filter.mp hp_mem).2
      have h1 : 0 < (U i0 p).natAbs := Int.natAbs_pos.mpr hi0
      have h2 := Finset.single_le_sum (f := fun i : Fin (m + 1) => (U i p).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
      omega
    obtain ⟨M', U', hdet', hMU', hhi', hlast_nz, hprev_p0⟩ := elim_col_p R_init p _ M U rfl hSpos hMU hhi_p
    let M_prev : Fin m → Fin k → ℤ := fun i => M' i.castSucc
    let U_prev : Fin m → Fin k → ℤ := fun i => U' i.castSucc
    have hpos' : 0 < ((gramRowsI M').det : ℚ) := by rw [hdet']; exact_mod_cast hpos
    rw [gramRowsI_cast_eq_gramQ] at hpos'
    have hprev_posQ : 0 < (gramQ (fun i c => (M_prev i c : ℚ))).det := gramQ_det_pos_of_succ_pos _ hpos'
    have hprev_posI : 0 < (gramRowsI M_prev).det := by
      have : (0 : ℚ) < ((gramRowsI M_prev).det : ℚ) := by rw [gramRowsI_cast_eq_gramQ]; exact hprev_posQ
      exact_mod_cast this
    have hprev_hi : ∀ i (j : Fin k), pVal ≤ j.val → U_prev i j = 0 := fun i j hjp => by
      rcases Nat.eq_or_lt_of_le hjp with heq | hlt
      · have hj : j = p := Fin.ext heq.symm
        rw [hj]; exact hprev_p0 i
      · exact hhi' i.castSucc j hlt
    let u_p : ℚ := (U' (Fin.last m) p : ℚ)
    let w : Fin k → ℚ := fun c =>
      (∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val < pVal), (U' (Fin.last m) j : ℚ) * (R_init j c : ℚ)) +
      u_p * (∑ l : Fin pVal, gsMuQ R_init pVal l.val hpk (by omega) * bStar R_init l.val (by omega) c)
    have hlast_decomp : ∀ c : Fin k, (M' (Fin.last m) c : ℚ) = w c + u_p * bStar R_init pVal hpk c := fun c => by
      have h1 : (M' (Fin.last m) c : ℚ) = ∑ j : Fin k, (U' (Fin.last m) j : ℚ) * (R_init j c : ℚ) := by
        have := hMU' (Fin.last m) c; exact_mod_cast this
      rw [h1]
      have hsplit : ∑ j : Fin k, (U' (Fin.last m) j : ℚ) * (R_init j c : ℚ) =
          (∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val < pVal), (U' (Fin.last m) j : ℚ) * (R_init j c : ℚ)) +
          u_p * (R_init p c : ℚ) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k)) (fun j => j.val < pVal)]
        congr 1
        rw [Finset.sum_eq_single p]
        · intro j hj hne
          have hge : pVal ≤ j.val := by have := (Finset.mem_filter.mp hj).2; omega
          have hgt : p.val < j.val := by
            have : j.val ≠ pVal := fun h => hne (Fin.ext h)
            dsimp only [p]; omega
          rw [hhi' (Fin.last m) j hgt]; simp
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p, by dsimp only [p]; omega⟩) h
      have hbStar_eq : (R_init p c : ℚ) = bStar R_init pVal hpk c +
          ∑ l : Fin pVal, gsMuQ R_init pVal l.val hpk (by omega) * bStar R_init l.val (by omega) c := by
        dsimp only [p]
        conv_lhs => rw [show (R_init ⟨pVal, hpk⟩ c : ℚ) = bStar R_init pVal hpk c +
          ∑ l : Fin pVal, (gsDot (fun r => (R_init ⟨pVal, hpk⟩ r : ℚ)) (bStar R_init l.val (by omega)) /
            gsDot (bStar R_init l.val (by omega)) (bStar R_init l.val (by omega))) * bStar R_init l.val (by omega) c
          by rw [bStar]; ring]
        rfl
      rw [hsplit, hbStar_eq]; dsimp only [w]; ring
    have hw_orth : gsDot w (bStar R_init pVal hpk) = 0 := by
      unfold gsDot; dsimp only [w]
      simp_rw [add_mul, Finset.sum_add_distrib]
      have h1 : ∑ c : Fin k, (∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val < pVal),
          (U' (Fin.last m) j : ℚ) * (R_init j c : ℚ)) * bStar R_init pVal hpk c = 0 := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjp : j.val < pVal := (Finset.mem_filter.mp hj).2
        have hfac : ∑ c : Fin k, (U' (Fin.last m) j : ℚ) * (R_init j c : ℚ) * bStar R_init pVal hpk c =
            (U' (Fin.last m) j : ℚ) * gsDot (fun c => (R_init j c : ℚ)) (bStar R_init pVal hpk) := by
          unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [hfac, gsDot_row_bStar_eq_zero hdet0 hpk hjp, mul_zero]
      have h2 : ∑ c : Fin k, u_p * (∑ l : Fin pVal, gsMuQ R_init pVal l.val hpk (by omega) * bStar R_init l.val (by omega) c) *
          bStar R_init pVal hpk c = 0 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun l _ => ?_
        have hfac : ∑ c : Fin k, gsMuQ R_init pVal l.val hpk (by omega) * bStar R_init l.val (by omega) c * bStar R_init pVal hpk c =
            gsMuQ R_init pVal l.val hpk (by omega) * gsDot (bStar R_init pVal hpk) (bStar R_init l.val (by omega)) := by
          unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [hfac, (bStar_props R_init hdet0 pVal hpk).1 l.val l.isLt, mul_zero]
      rw [h1, h2, add_zero]
    have hprev_orth : ∀ i : Fin m, gsDot (fun c => (M_prev i c : ℚ)) (bStar R_init pVal hpk) = 0 := fun i => by
      unfold gsDot
      have hrow : ∀ c : Fin k, (M_prev i c : ℚ) = ∑ j : Fin k, (U_prev i j : ℚ) * (R_init j c : ℚ) := fun c => by
        have := hMU' i.castSucc c; exact_mod_cast this
      simp_rw [hrow, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hjp : j.val < pVal
      · have hfac : ∑ c : Fin k, (U_prev i j : ℚ) * (R_init j c : ℚ) * bStar R_init pVal hpk c =
            (U_prev i j : ℚ) * gsDot (fun c => (R_init j c : ℚ)) (bStar R_init pVal hpk) := by
          unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        rw [hfac, gsDot_row_bStar_eq_zero hdet0 hpk hjp, mul_zero]
      · rw [hprev_hi i j (by omega)]; simp
    let A_w : Fin (m + 1) → Fin k → ℚ := Fin.snoc (fun i : Fin m => fun c => (M_prev i c : ℚ)) w
    have hG_eq : gramQ (fun i c => (M' i c : ℚ)) =
        Matrix.of fun i j => gramQ A_w i j + if i = Fin.last m ∧ j = Fin.last m then u_p ^ 2 * gsSqQ R_init pVal hpk else 0 := by
      ext i j
      simp only [gramQ, Matrix.of_apply]
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [A_w, Fin.snoc_last, and_self, ↓reduceIte, hlast_decomp]
        have heq : ∑ c : Fin k, (w c + u_p * bStar R_init pVal hpk c) * (w c + u_p * bStar R_init pVal hpk c) =
            (∑ c : Fin k, w c * w c) + 2 * u_p * gsDot w (bStar R_init pVal hpk) +
            u_p ^ 2 * gsSqQ R_init pVal hpk := by
          unfold gsSqQ gsDot
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [heq, hw_orth]; ring
      · simp only [A_w, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last, and_false, ↓reduceIte, add_zero, hlast_decomp]
        have heq : ∑ c : Fin k, (w c + u_p * bStar R_init pVal hpk c) * (M' j'.castSucc c : ℚ) =
            (∑ c : Fin k, w c * (M_prev j' c : ℚ)) + u_p * gsDot (fun c => (M_prev j' c : ℚ)) (bStar R_init pVal hpk) := by
          unfold gsDot; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => by dsimp only [M_prev]; ring
        rw [heq, hprev_orth j']; ring
      · simp only [A_w, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last, false_and, ↓reduceIte, add_zero, hlast_decomp]
        have heq : ∑ c : Fin k, (M' i'.castSucc c : ℚ) * (w c + u_p * bStar R_init pVal hpk c) =
            (∑ c : Fin k, (M_prev i' c : ℚ) * w c) + u_p * gsDot (fun c => (M_prev i' c : ℚ)) (bStar R_init pVal hpk) := by
          unfold gsDot; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => by dsimp only [M_prev]; ring
        rw [heq, hprev_orth i']; ring
      · simp [A_w, M_prev, Fin.castSucc_ne_last]
    have hdet_split : ((gramRowsI M').det : ℚ) =
        (gramQ A_w).det + u_p ^ 2 * gsSqQ R_init pVal hpk * ((gramRowsI M_prev).det : ℚ) := by
      rw [gramRowsI_cast_eq_gramQ, hG_eq, det_update_last_diag, gramRowsI_cast_eq_gramQ]
      congr 3; ext i j; simp [gramQ, A_w]
    have hup_ge1 : (1 : ℚ) ≤ u_p ^ 2 := by
      have : (1 : ℤ) ≤ U' (Fin.last m) p ^ 2 := by rcases lt_or_gt_of_ne hlast_nz with h | h <;> nlinarith
      dsimp only [u_p]; exact_mod_cast this
    have hgs_pos : 0 < gsSqQ R_init pVal hpk := (bStar_props R_init hdet0 pVal hpk).2.1
    have hstep_ge : gsSqQ R_init pVal hpk * ((gramRowsI M_prev).det : ℚ) ≤ ((gramRowsI M).det : ℚ) := by
      rw [← hdet', hdet_split]
      have h1 : 0 ≤ (gramQ A_w).det := gramQ_det_nonneg A_w
      have h2 : gsSqQ R_init pVal hpk * ((gramRowsI M_prev).det : ℚ) ≤
          u_p ^ 2 * gsSqQ R_init pVal hpk * ((gramRowsI M_prev).det : ℚ) := by
        have hpos_p : (0 : ℚ) < ((gramRowsI M_prev).det : ℚ) := by exact_mod_cast hprev_posI
        nlinarith [mul_pos hgs_pos hpos_p]
      linarith
    obtain ⟨r_prev, hr_mono, hr_prod⟩ := ih pVal (by omega) M_prev U_prev (fun i c => hMU' i.castSucc c) hprev_hi hprev_posI
    let r : Fin (m + 1) → Fin N := Fin.snoc (fun i : Fin m => ⟨(r_prev i).val, by have := (r_prev i).isLt; omega⟩) ⟨pVal, hpN⟩
    refine ⟨r, ?_, ?_⟩
    · intro a b hab
      revert hab
      refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
      · exact absurd hab (lt_irrefl _)
      · exfalso; exact not_lt_of_ge (Fin.le_last _) hab
      · simp only [r, Fin.snoc_castSucc, Fin.snoc_last]; exact (r_prev a').isLt
      · simp only [r, Fin.snoc_castSucc]; exact hr_mono a' b' (Fin.castSucc_lt_castSucc_iff.mp hab)
    · rw [Fin.prod_univ_castSucc]
      have h1 : ∏ i : Fin m, gsSqQ R_init (r i.castSucc).val (by omega) =
          ∏ i : Fin m, gsSqQ R_init (r_prev i).val (by omega) :=
        Finset.prod_congr rfl fun i _ => by simp only [r, Fin.snoc_castSucc]
      have h2 : gsSqQ R_init (r (Fin.last m)).val (by omega) = gsSqQ R_init pVal hpk := by
        simp only [r, Fin.snoc_last]
      rw [h1, h2, mul_comm]
      exact (mul_le_mul_of_nonneg_left hr_prod hgs_pos.le).trans hstep_ge

/-- **Global `[0, k)` Sublattice-Volume Fuel Bound**:
For ANY lattice basis `R` of `L(R_init)` and ANY `alpha`-LLL basis `R_init` (`FPCholeskyInv`),
every prefix Gram determinant satisfies `(bD R_init m) ≤ alpha ^ (m * (k - m)) * (bD R m)`! -/
theorem bD_rel_bound_of_lll {k : Nat} {R_init R : Fin k → Fin k → ℤ}
    {MU : Nat → Nat → ℤ} {D : Nat → ℤ} {P : Nat} {alpha : ℚ}
    (hlat : SameRowLat R R_init)
    (inv : FPCholeskyInv R_init MU D k P alpha)
    (m : Nat) (hm : m ≤ k) :
    (bD (gramMat R_init) m : ℚ) ≤ alpha ^ (m * (k - m)) * (bD (gramMat R) m : ℚ) := by
  have hdet0 := inv.hdet
  have hdetR : (Matrix.of R).det ≠ 0 := det_ne_zero_of_sameRowLat hlat hdet0
  have ha1 : 1 ≤ alpha := inv.halpha_ge
  have ha0 : 0 ≤ alpha := by linarith
  choose Uall hUall using hlat.2
  let M : Fin m → Fin k → ℤ := fun i => R ⟨i.val, by omega⟩
  let U : Fin m → Fin k → ℤ := fun i => Uall ⟨i.val, by omega⟩
  have hbD_eq : bD (gramMat R) m = (gramRowsI M).det := by
    unfold bD gramMat gramRowsI; rw [dite_eq_left hm]; rfl
  have hpos : 0 < (gramRowsI M).det := by rw [← hbD_eq]; exact bD_gram_pos R hdetR hm
  obtain ⟨r, hr_mono, hr_prod⟩ := gramRowsI_det_ge_prod R_init hdet0 m k le_rfl M U
    (fun i c => hUall ⟨i.val, by omega⟩ c) (fun _ j hj => absurd j.isLt (by omega)) hpos
  have hr_ge : ∀ t : Fin m, t.val ≤ (r t).val := by
    intro ⟨tv, htm⟩
    dsimp only
    induction tv with
    | zero => exact Nat.zero_le _
    | succ tv ih =>
      have hprev := ih (by omega)
      have hlt : (r ⟨tv, by omega⟩).val < (r ⟨tv + 1, htm⟩).val :=
        hr_mono ⟨tv, by omega⟩ ⟨tv + 1, htm⟩ (by simp [Fin.lt_def])
      omega
  have hr_le : ∀ t : Fin m, (r t).val ≤ k - m + t.val := by
    intro ⟨tv, htm⟩
    dsimp only
    have hrev : ∀ d (hd : d ≤ m - 1 - tv), (r ⟨m - 1 - d, by omega⟩).val ≤ k - 1 - d := by
      intro d
      induction d with
      | zero => intro _; have := (r ⟨m - 1, by omega⟩).isLt; omega
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hlt : (r ⟨m - 1 - (d + 1), by omega⟩).val < (r ⟨m - 1 - d, by omega⟩).val :=
          hr_mono ⟨m - 1 - (d + 1), by omega⟩ ⟨m - 1 - d, by omega⟩ (by simp [Fin.lt_def]; omega)
        omega
    have hlast := hrev (m - 1 - tv) le_rfl
    have hidx : (⟨m - 1 - (m - 1 - tv), by omega⟩ : Fin m) = ⟨tv, htm⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx] at hlast; omega
  rw [bD_eq_prod_gsSqQ R_init hdet0 hm, hbD_eq]
  calc ∏ t : Fin m, gsSqQ R_init t.val (by omega)
      ≤ ∏ t : Fin m, (alpha ^ (k - m) * gsSqQ R_init (r t).val (r t).isLt) := by
        refine finset_prod_le_prod_q' Finset.univ _ _ (fun t _ => (bStar_props R_init hdet0 t.val (by omega)).2.1.le) (fun t _ => ?_)
        have hrat := fp_gsSqQ_ratio inv (l := t.val) (j := (r t).val) (hr_ge t) (r t).isLt
        have hpow : alpha ^ ((r t).val - t.val) ≤ alpha ^ (k - m) :=
          pow_le_pow_right₀ ha1 (by have := hr_le t; omega)
        exact hrat.trans (mul_le_mul_of_nonneg_right hpow (bStar_props R_init hdet0 (r t).val (r t).isLt).2.1.le)
    _ = alpha ^ (m * (k - m)) * ∏ t : Fin m, gsSqQ R_init (r t).val (r t).isLt := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
    _ ≤ alpha ^ (m * (k - m)) * ((gramRowsI M).det : ℚ) :=
        mul_le_mul_of_nonneg_left hr_prod (pow_nonneg ha0 _)



-- =====================================================================
-- 1. Elementary Power Bounds & Concrete `dim-1024` LLL Parameters (`fpParams1024`)
-- =====================================================================

private theorem q_pow2_lt {a b : Nat} (h : a < b) : (2 : ℚ) ^ a < (2 : ℚ) ^ b :=
  pow_lt_pow_right₀ (by norm_num) h

private theorem q_pow2_le {a b : Nat} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

private theorem int_pow2_lt {a b : Nat} (h : a < b) : (2 : Int) ^ a < (2 : Int) ^ b :=
  pow_lt_pow_right₀ (by decide) h

private theorem nat_pow2_lt {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

private theorem rat_cast_pow2 (n : Nat) : (((2 : ℚ) ^ n : ℚ) : ℝ) = (2 : ℝ) ^ n := by
  push_cast; rfl

private theorem int_lt_pow2_of_rat_lt {x : Int} {e : Nat} (h : (x : ℚ) < (2 : ℚ) ^ e) : x < (2 : Int) ^ e := by
  have : (x : ℚ) < (((2 : Int) ^ e : Int) : ℚ) := by rwa [Int.cast_pow, Int.cast_ofNat]
  exact Int.cast_lt.mp this

private theorem int_abs_lt_pow2_of_rat_lt {x : Int} {e : Nat} (h : |(x : ℚ)| < (2 : ℚ) ^ e) : |x| < (2 : Int) ^ e := by
  have : ((|x| : Int) : ℚ) < (((2 : Int) ^ e : Int) : ℚ) := by rwa [Int.cast_abs, Int.cast_pow, Int.cast_ofNat]
  exact Int.cast_lt.mp this

private theorem mul_self_lt_of_abs_lt {u b : Int} (h : |u| < b) : u * u < b * b := by
  have hab := abs_lt.mp h; nlinarith only [hab.1, hab.2]

private theorem pow_48_25_64 : (48 / 25 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 61 := by
  have h16 : (48 / 25 : ℚ) ^ 16 ≤ 34172 := by norm_num
  have h64 : (48 / 25 : ℚ) ^ 64 ≤ (34172 : ℚ) ^ 4 := by
    rw [show (64 : Nat) = 16 * 4 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h16 4
  exact h64.trans (by norm_num)

private theorem pow_48_25_N : (48 / 25 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 976 := by
  rw [show (1024 : Nat) = 64 * 16 by decide, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) pow_48_25_64 16).trans_eq (by rw [← pow_mul])

private theorem pow_10_64 : (10 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 213 := by
  have h16 : (10 : ℚ) ^ 16 ≤ (2 : ℚ) ^ 53 * (11103 / 10000) := by norm_num
  have h64 : (10 : ℚ) ^ 64 ≤ ((2 : ℚ) ^ 53 * (11103 / 10000)) ^ 4 := by
    rw [show (64 : Nat) = 16 * 4 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h16 4
  have hmul : ((2 : ℚ) ^ 53 * (11103 / 10000)) ^ 4 ≤ (2 : ℚ) ^ 213 := by
    rw [mul_pow, ← pow_mul, show 53 * 4 = 212 by decide, show (213 : Nat) = 212 + 1 by decide, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  exact h64.trans hmul

private theorem pow_10_N : (10 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 3408 := by
  rw [show (1024 : Nat) = 64 * 16 by decide, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) pow_10_64 16).trans_eq (by rw [← pow_mul])

private theorem pow_50_37_le_pow2_N {r : Nat} (hr : r ≤ 1024) : (50 / 37 : ℚ) ^ r ≤ (2 : ℚ) ^ 445 := by
  have h16 : (50 / 37 : ℚ) ^ 16 ≤ 12368 / 100 := by norm_num
  have h64 : (50 / 37 : ℚ) ^ 64 ≤ (2 : ℚ) ^ 28 * (874 / 1000) := by
    rw [show (64 : Nat) = 16 * 4 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h16 4).trans (by norm_num)
  have hN : (50 / 37 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 445 := by
    rw [show (1024 : Nat) = 64 * 16 by decide, pow_mul]
    have h1 := pow_le_pow_left₀ (by positivity) h64 16
    have h2 : ((2 : ℚ) ^ 28 * (874 / 1000)) ^ 16 ≤ (2 : ℚ) ^ 445 := by
      rw [mul_pow, ← pow_mul, show 28 * 16 = 445 + 3 by decide, pow_add, mul_assoc]
      have h874 : (2 : ℚ) ^ 3 * (874 / 1000 : ℚ) ^ 16 ≤ 1 := by
        have h4 : (874 / 1000 : ℚ) ^ 4 ≤ 58352 / 100000 := by norm_num
        have h16' : (874 / 1000 : ℚ) ^ 16 ≤ (58352 / 100000 : ℚ) ^ 4 := by
          rw [show (16 : Nat) = 4 * 4 by decide, pow_mul]
          exact pow_le_pow_left₀ (by positivity) h4 4
        exact (mul_le_mul_of_nonneg_left h16' (by positivity)).trans (by norm_num)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h874 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 445)
    exact h1.trans h2
  exact (pow_le_pow_right₀ (by norm_num) hr).trans hN

private theorem pow_50_37_le_pow2_128 {r : Nat} (hr : r ≤ 128) :
    (50 / 37 : ℚ) ^ r ≤ (2 : ℚ) ^ 56 := by
  have h16 : (50 / 37 : ℚ) ^ 16 ≤ 12368 / 100 := by norm_num
  have h128 : (50 / 37 : ℚ) ^ 128 ≤ (2 : ℚ) ^ 56 := by
    rw [show (128 : Nat) = 16 * 8 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h16 8).trans (by norm_num)
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h128

private theorem pow_1502_31_le : ∀ {r : Nat}, r ≤ 31 → (1502 / 1000 : ℚ) ^ r ≤ 300000 := by
  intro r hr
  have h10 : (1502 / 1000 : ℚ) ^ 10 ≤ 5845 / 100 := by norm_num
  have h31 : (1502 / 1000 : ℚ) ^ 31 ≤ 300000 := by
    rw [show (31 : Nat) = 10 * 3 + 1 by decide, pow_add, pow_mul, pow_one]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h10 3) (by positivity)).trans (by norm_num)
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h31

private theorem pow_1502_103_le : ∀ {r : Nat}, r ≤ 103 → (1502 / 1000 : ℚ) ^ r ≤ 1580000000000000000 := by
  intro r hr
  have h13 : (1502 / 1000 : ℚ) ^ 13 ≤ 19803 / 100 := by norm_num
  have h12 : (1502 / 1000 : ℚ) ^ 12 ≤ 13184 / 100 := by norm_num
  have h103 : (1502 / 1000 : ℚ) ^ 103 ≤ 1580000000000000000 := by
    rw [show (103 : Nat) = 13 * 7 + 12 by decide, pow_add, pow_mul]
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) h13 7) h12 (by positivity) (by positivity)).trans (by norm_num)
  exact (pow_le_pow_right₀ (by norm_num) hr).trans h103

private theorem pow_301_200_103_lt_R {r : Nat} (hr : r ≤ 103) : (301 / 200 : ℝ) ^ r < (2 : ℝ) ^ 61 := by
  have hQ : (301 / 200 : ℚ) ^ r < (2 : ℚ) ^ 61 := by
    have h13 : (301 / 200 : ℚ) ^ 13 ≤ 204 := by norm_num
    have h12 : (301 / 200 : ℚ) ^ 12 ≤ 136 := by norm_num
    have h103 : (301 / 200 : ℚ) ^ 103 < (2 : ℚ) ^ 61 := by
      rw [show (103 : Nat) = 13 * 7 + 12 by decide, pow_add, pow_mul]
      exact (mul_le_mul (pow_le_pow_left₀ (by positivity) h13 7) h12 (by positivity) (by positivity)).trans_lt (by norm_num)
    exact (pow_le_pow_right₀ (by norm_num) hr).trans_lt h103
  have h' := Rat.cast_lt (K := ℝ).mpr hQ
  simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h'

private theorem pow_half_2479_83 : 2 * 2479 ^ 83 < 2500 ^ 83 := by
  have h11 : (2479 / 2500 : ℚ) ^ 11 ≤ 91145 / 100000 := by norm_num
  have h77 : (2479 / 2500 : ℚ) ^ 77 ≤ (91145 / 100000 : ℚ) ^ 7 := by
    rw [show (77 : Nat) = 11 * 7 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h11 7
  have h6 : (2479 / 2500 : ℚ) ^ 6 ≤ 95065 / 100000 := by norm_num
  have h83 : (2 : ℚ) * (2479 / 2500 : ℚ) ^ 83 < 1 := by
    rw [show (83 : Nat) = 77 + 6 by decide, pow_add]
    have hmul := mul_le_mul h77 h6 (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_left hmul (by norm_num)).trans_lt (by norm_num)
  rw [div_pow] at h83
  have hden : (0 : ℚ) < (2500 : ℚ) ^ 83 := by positivity
  have h5 : (2 : ℚ) * (2479 : ℚ) ^ 83 < (2500 : ℚ) ^ 83 := by
    rwa [mul_div_assoc', div_lt_one hden] at h83
  exact_mod_cast h5

private theorem pow_half_993_99 : 2 * 993 ^ 99 < 1000 ^ 99 := by
  have h33 : (993 / 1000 : ℚ) ^ 33 ≤ 79313 / 100000 := by norm_num
  have h99 : (2 : ℚ) * (993 / 1000 : ℚ) ^ 99 < 1 := by
    rw [show (99 : Nat) = 33 * 3 by decide, pow_mul]
    have h3 := pow_le_pow_left₀ (by positivity) h33 3
    exact (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans_lt (by norm_num)
  rw [div_pow] at h99
  have hden : (0 : ℚ) < (1000 : ℚ) ^ 99 := by positivity
  have h5 : (2 : ℚ) * (993 : ℚ) ^ 99 < (1000 : ℚ) ^ 99 := by
    rwa [mul_div_assoc', div_lt_one hden] at h99
  exact_mod_cast h5

private theorem pow_tight_mul_50_37_8_lt_one :
    (99205 / 100000 : ℚ) ^ 302 * (50 / 37 : ℚ) ^ 8 < 1 := by
  have h7 : (99205 / 100000 : ℚ) ^ 7 ≤ 94566 / 100000 := by norm_num
  have h49 : (99205 / 100000 : ℚ) ^ 49 ≤ 6764 / 10000 := by
    rw [show (49 : Nat) = 7 * 7 by decide, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) h7 7).trans (by norm_num)
  have h4 : (99205 / 100000 : ℚ) ^ 4 ≤ 9686 / 10000 := by norm_num
  have h151 : (99205 / 100000 : ℚ) ^ 151 ≤ 29975 / 100000 := by
    rw [show (151 : Nat) = 49 * 3 + 4 by decide, pow_add, pow_mul]
    have h1 := pow_le_pow_left₀ (by positivity) h49 3
    have hmul := mul_le_mul h1 h4 (by positivity) (by positivity)
    norm_num at hmul ⊢
  have h302 : (99205 / 100000 : ℚ) ^ 302 ≤ (29975 / 100000 : ℚ) ^ 2 := by
    rw [show (302 : Nat) = 151 * 2 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h151 2
  exact (mul_le_mul_of_nonneg_right h302 (by positivity)).trans_lt (by norm_num)

def fpParams1024 : FPParams where
  alpha := 50 / 37
  M_sq_0 := (2 : ℚ) ^ 1160
  S1_nat := 2 ^ 586
  d_swap_num := 2479
  d_swap_den := 2500
  e_half := 83
  hP_eq := by decide
  hP_words_pos := by decide
  hLB_pos := by decide
  hLB_lt_Btmp := by decide
  hLBtmp_le_W := by decide
  h11Btmp_le_4W := by decide
  hLMU_le_W := by decide
  hP_lt_LMU := by decide
  hP_lt_W := by decide
  h2LB1_le_W := by decide
  hN_lt := by decide
  hW_lt := by decide
  hdelta_den_pos := by decide
  hdelta_le := by decide
  halpha_ge := by norm_num
  halpha_le := by norm_num
  hM_pos := by positivity
  hS1_pos := Nat.one_le_pow _ _ (by decide)
  hM_S1 := by
    change (1 + (1024 : ℚ)) * (2 : ℚ) ^ 1160 ≤ ((2 ^ 586 : Nat) : ℚ) ^ 2
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc (1 + (1024 : ℚ)) * (2 : ℚ) ^ 1160
        ≤ (2 : ℚ) ^ 11 * (2 : ℚ) ^ 1160 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 1171 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 1172 := q_pow2_le (by decide)
      _ = ((2 : ℚ) ^ 586) ^ 2 := by rw [← pow_mul]
  hP_big := by
    change (8 : ℚ) ^ 1024 * 1000000 ≤ (2 : ℚ) ^ 4096
    calc (8 : ℚ) ^ 1024 * 1000000
        = ((2 : ℚ) ^ 3) ^ 1024 * 1000000 := by rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num]
      _ = (2 : ℚ) ^ 3072 * 1000000 := by rw [← pow_mul]
      _ ≤ (2 : ℚ) ^ 3072 * (2 : ℚ) ^ 20 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 3092 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 4096 := q_pow2_le (by decide)
  hP_unred := by
    change 7000 * (10 : ℚ) ^ 1024 * ((2 ^ 586 : Nat) : ℚ) ≤ (2 : ℚ) ^ 4096
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 7000 * (10 : ℚ) ^ 1024 * (2 : ℚ) ^ 586
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 3408 * (2 : ℚ) ^ 586 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_10_N (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 4007 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 4096 := q_pow2_le (by decide)
  halpha_def := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  hd_swap_den_pos := by decide
  hd_swap_lt := by decide
  hd_swap_ge := by unfold FP_DELTA_NUM FP_DELTA_DEN; norm_num
  he_half_pos := by decide
  hpow_half := pow_half_2479_83
  hS1_fit_B := by
    have he : 64 * FP_L_B - 1 = 639 := by decide
    change ((2 ^ 586 : Nat) : Int) < (2 : Int) ^ (64 * FP_L_B - 1)
    rw [he, Nat.cast_pow, Nat.cast_ofNat]
    exact int_pow2_lt (by decide)
  hGram_fit_sum := by
    have hnat : 1024 * (2 ^ 586) ^ 2 < 2 ^ 1343 := by
      rw [show (1024 : Nat) = 2 ^ 10 by decide, ← pow_mul, ← pow_add]
      exact nat_pow2_lt (by decide)
    have h := Int.ofNat_lt.mpr hnat
    have hN : (FP_N : Int) = 1024 := rfl
    have he : 64 * (2 * FP_L_B + 1) - 1 = 1343 := by decide
    rw [hN, he]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  hGram_fit_shift := by
    have hnat : 1024 * (2 ^ 586) ^ 2 < 2 ^ 1919 := by
      rw [show (1024 : Nat) = 2 ^ 10 by decide, ← pow_mul, ← pow_add]
      exact nat_pow2_lt (by decide)
    have h := Int.ofNat_lt.mpr hnat
    have hN : (FP_N : Int) = 1024 := rfl
    have he : 64 * (FP_L_W - FP_P_WORDS) - 1 = 1919 := by decide
    rw [hN, he]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  hChol_R_fit := by
    change (4 * (1024 : ℚ) + 2) * ((2 ^ 586 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 4096 < (2 : ℚ) ^ 6015
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 586) ^ 2 * (2 : ℚ) ^ 4096
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 1172 * (2 : ℚ) ^ 4096 := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 5281 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 6015 := q_pow2_lt (by decide)
  hSR_q_fit := by
    change 3 * (48 / 25 : ℚ) ^ 1024 * ((2 ^ 586 : Nat) : ℚ) < (2 : ℚ) ^ 2175
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 3 * (48 / 25 : ℚ) ^ 1024 * (2 : ℚ) ^ 586
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 976 * (2 : ℚ) ^ 586 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_N (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 1564 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2175 := q_pow2_lt (by decide)
  hSR_Btmp_fit := by
    change 6 * (48 / 25 : ℚ) ^ 1024 * ((2 ^ 586 : Nat) : ℚ) ^ 2 < (2 : ℚ) ^ 2175
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 6 * (48 / 25 : ℚ) ^ 1024 * ((2 : ℚ) ^ 586) ^ 2
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 976 * (2 : ℚ) ^ 1172 := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_N (by positivity) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 2151 := by rw [← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 2175 := q_pow2_lt (by decide)
  hSR_MU_fit := by
    change 3 * (48 / 25 : ℚ) ^ 1024 * ((2 ^ 586 : Nat) : ℚ) * (2 : ℚ) ^ 4096 < (2 : ℚ) ^ 6015
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 3 * (48 / 25 : ℚ) ^ 1024 * (2 : ℚ) ^ 586 * (2 : ℚ) ^ 4096
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 976 * (2 : ℚ) ^ 586 * (2 : ℚ) ^ 4096 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_N (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 5660 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 6015 := q_pow2_lt (by decide)
  hSR_prod_fit := by
    change 6 * (48 / 25 : ℚ) ^ 1024 * ((2 ^ 586 : Nat) : ℚ) * (2 : ℚ) ^ 4096 < (2 : ℚ) ^ 6015
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc 6 * (48 / 25 : ℚ) ^ 1024 * (2 : ℚ) ^ 586 * (2 : ℚ) ^ 4096
        ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 976 * (2 : ℚ) ^ 586 * (2 : ℚ) ^ 4096 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) pow_48_25_N (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 5661 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 6015 := q_pow2_lt (by decide)
  hMU_store_fit := by
    change 2 * (2 : ℚ) ^ 4096 < (2 : ℚ) ^ 4159
    rw [← pow_succ']; exact q_pow2_lt (by decide)
  hLov_fit := by
    change (4 * (1024 : ℚ) + 2) * ((2 ^ 586 : Nat) : ℚ) ^ 2 * (2 : ℚ) ^ 4096 * (2000 : ℚ) < (2 : ℚ) ^ 6015
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc (4 * (1024 : ℚ) + 2) * ((2 : ℚ) ^ 586) ^ 2 * (2 : ℚ) ^ 4096 * (2000 : ℚ)
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 1172 * (2 : ℚ) ^ 4096 * (2 : ℚ) ^ 11 := by
          rw [← pow_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
            (by norm_num) (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 5292 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < (2 : ℚ) ^ 6015 := q_pow2_lt (by decide)

-- =====================================================================
-- 2. Shared `c = 13` Pure-LLL `ChernoffSpec` Table (Pure `Nat` `decide`!)
-- =====================================================================

def nodeCapLLL31 : Nat := 10400000000000000000000000000
def nodeCapLLL32 : Nat := 542000000000000000000000000000

private theorem taylor5_pow4_le_exp' {x : ℝ} (hx : 0 ≤ x) :
    (1 + (x / 4) + (x / 4) ^ 2 / 2 + (x / 4) ^ 3 / 6 + (x / 4) ^ 4 / 24 + (x / 4) ^ 5 / 120) ^ 4 ≤
      Real.exp x := by
  have hy : 0 ≤ x / 4 := by linarith
  have hsum : 1 + (x / 4) + (x / 4) ^ 2 / 2 + (x / 4) ^ 3 / 6 + (x / 4) ^ 4 / 24 + (x / 4) ^ 5 / 120 ≤
      Real.exp (x / 4) := by
    have h6 := Real.sum_le_exp_of_nonneg hy 6
    simp [Finset.sum_range_succ, Nat.factorial] at h6
    linarith
  have hpow := pow_le_pow_left₀ (by positivity) hsum 4
  rw [← Real.exp_nat_mul] at hpow
  simpa [show (4 : ℝ) * (x / 4) = x by ring] using hpow

private theorem two_mul_sq_div_cube_sub_one_le' {E : ℝ} (hE_gt1 : 1 < E) :
    2 * E ^ 2 / (E ^ 3 - 1) ≤ 2 / (E - 1) := by
  have hE1 : 0 < E - 1 := by linarith
  have hE3 : 0 < E ^ 3 - 1 := by nlinarith [sq_nonneg E]
  rw [div_le_div_iff₀ hE3 hE1]
  nlinarith [sq_nonneg E]

private theorem taylor5_nat_bridge {p D Tnum : Nat} (hD : 0 < D)
    (hT : Tnum * 120 * (4 * D) ^ 5 ≤
      10000 * (120 * (4 * D) ^ 5 + 120 * p * (4 * D) ^ 4 + 60 * p ^ 2 * (4 * D) ^ 3 +
        20 * p ^ 3 * (4 * D) ^ 2 + 5 * p ^ 4 * (4 * D) + p ^ 5)) :
    ((Tnum : ℝ) / 10000) ^ 4 ≤ Real.exp ((p : ℝ) / (D : ℝ)) := by
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hTR : (Tnum : ℝ) / 10000 ≤
      1 + ((p : ℝ) / (D : ℝ) / 4) + ((p : ℝ) / (D : ℝ) / 4) ^ 2 / 2 +
        ((p : ℝ) / (D : ℝ) / 4) ^ 3 / 6 + ((p : ℝ) / (D : ℝ) / 4) ^ 4 / 24 +
        ((p : ℝ) / (D : ℝ) / 4) ^ 5 / 120 := by
    have hR : (Tnum : ℝ) * 120 * (4 * (D : ℝ)) ^ 5 ≤
        10000 * (120 * (4 * (D : ℝ)) ^ 5 + 120 * (p : ℝ) * (4 * (D : ℝ)) ^ 4 +
          60 * (p : ℝ) ^ 2 * (4 * (D : ℝ)) ^ 3 + 20 * (p : ℝ) ^ 3 * (4 * (D : ℝ)) ^ 2 +
          5 * (p : ℝ) ^ 4 * (4 * (D : ℝ)) + (p : ℝ) ^ 5) := by exact_mod_cast hT
    have hden : (0 : ℝ) < 10000 * (120 * (4 * (D : ℝ)) ^ 5) := by positivity
    have hdiv := div_le_div_of_nonneg_right hR hden.le
    have hL : (Tnum : ℝ) * 120 * (4 * (D : ℝ)) ^ 5 / (10000 * (120 * (4 * (D : ℝ)) ^ 5)) = (Tnum : ℝ) / 10000 := by
      field_simp [hDR.ne']
    have hR2 : 10000 * (120 * (4 * (D : ℝ)) ^ 5 + 120 * (p : ℝ) * (4 * (D : ℝ)) ^ 4 +
          60 * (p : ℝ) ^ 2 * (4 * (D : ℝ)) ^ 3 + 20 * (p : ℝ) ^ 3 * (4 * (D : ℝ)) ^ 2 +
          5 * (p : ℝ) ^ 4 * (4 * (D : ℝ)) + (p : ℝ) ^ 5) / (10000 * (120 * (4 * (D : ℝ)) ^ 5)) =
        1 + ((p : ℝ) / (D : ℝ) / 4) + ((p : ℝ) / (D : ℝ) / 4) ^ 2 / 2 +
          ((p : ℝ) / (D : ℝ) / 4) ^ 3 / 6 + ((p : ℝ) / (D : ℝ) / 4) ^ 4 / 24 +
          ((p : ℝ) / (D : ℝ) / 4) ^ 5 / 120 := by
      field_simp [hDR.ne']; ring
    rwa [hL, hR2] at hdiv
  exact (pow_le_pow_left₀ (by positivity) hTR 4).trans (taylor5_pow4_le_exp' (by positivity))

private structure ThetaRow13 where
  isLarge : Bool
  u : Nat
  pNum : Nat
  tNum : Nat
  qNum : Nat
  rNum : Nat

private def c13Rows : List ThetaRow13 := [
  ⟨true ,  0, 1300000,  229227,       0,   10001⟩,
  ⟨true ,  1,  961999,  106798,       0,   10002⟩,
  ⟨true ,  2,  711880,   58696,       0,   10017⟩,
  ⟨true ,  3,  526791,   37232,       0,   10105⟩,
  ⟨true ,  4,  389825,   26486,       0,   10415⟩,
  ⟨false,  5,    3421,   23513,   10436,   11142⟩,
  ⟨false,  6,    4623,   31724,   12132,   12374⟩,
  ⟨false,  7,    6247,   47414,   14103,   14159⟩,
  ⟨false,  8,    8443,   80819,   16394,   16402⟩,
  ⟨false,  9,   11409,  161179,   19058,   19059⟩,
  ⟨false, 10,   15418,  381151,   22154,   22155⟩,
  ⟨false, 11,   16000,  428666,   25754,   25755⟩,
  ⟨false, 12,   16000,  428666,   29938,   29939⟩,
  ⟨false, 13,   16000,  428666,   34802,   34803⟩,
  ⟨false, 14,   16000,  428666,   40456,   40457⟩,
  ⟨false, 15,   16000,  428666,   47029,   47030⟩,
  ⟨false, 16,   16000,  428666,   54671,   54672⟩,
  ⟨false, 17,   16000,  428666,   63553,   63554⟩,
  ⟨false, 18,   16000,  428666,   73879,   73880⟩,
  ⟨false, 19,   16000,  428666,   85882,   85883⟩,
  ⟨false, 20,   16000,  428666,   99836,   99837⟩,
  ⟨false, 21,   16000,  428666,  116057,  116058⟩,
  ⟨false, 22,   16000,  428666,  134914,  134915⟩,
  ⟨false, 23,   16000,  428666,  156834,  156835⟩,
  ⟨false, 24,   16000,  428666,  182316,  182317⟩,
  ⟨false, 25,   16000,  428666,  211938,  211939⟩,
  ⟨false, 26,   16000,  428666,  246372,  246373⟩,
  ⟨false, 27,   16000,  428666,  286402,  286403⟩,
  ⟨false, 28,   16000,  428666,  332935,  332936⟩,
  ⟨false, 29,   16000,  428666,  387029,  387030⟩,
  ⟨false, 30,   16000,  428666,  449912,  449913⟩,
  ⟨false, 31,   16000,  428666,  523012,  523013⟩,
  ⟨false, 32,   16000,  428666,  607990,  607991⟩,
  ⟨false, 33,   16000,  428666,  706773,  706774⟩,
  ⟨false, 34,   16000,  428666,  821607,  821608⟩,
  ⟨false, 35,   16000,  428666,  955099,  955100⟩,
  ⟨false, 36,   16000,  428666, 1110280, 1110281⟩
]

private def c13RNum (u : Nat) : Nat := (c13Rows.getD u ⟨true, 0, 1, 20000, 0, 10001⟩).rNum
private def c13FZ (u : Nat) : Rat := (c13RNum u : Rat) / 10000
private def c13FP (u : Nat) : Rat := (c13FZ u - 1) / 2

private def checkTaylorNat (p D Tnum : Nat) : Bool :=
  decide (10000 < Tnum) &&
  decide (Tnum * 120 * (4 * D) ^ 5 ≤
    10000 * (120 * (4 * D) ^ 5 + 120 * p * (4 * D) ^ 4 + 60 * p ^ 2 * (4 * D) ^ 3 +
      20 * p ^ 3 * (4 * D) ^ 2 + 5 * p ^ 4 * (4 * D) + p ^ 5))

private def checkRow13Nat (u : Nat) : Bool :=
  let row := c13Rows.getD u ⟨true, 0, 0, 0, 0, 0⟩
  if row.u != u then false
  else if row.isLarge then
    decide (10000 ≤ row.rNum) &&
    decide (row.pNum * 50 ^ u ≤ 13 * 100000 * 37 ^ u) &&
    checkTaylorNat row.pNum 100000 row.tNum &&
    decide (2 * 10000 ^ 5 ≤ (row.rNum - 10000) * (row.tNum ^ 4 - 10000 ^ 4))
  else
    decide (10000 ≤ row.rNum) &&
    decide (3141593 * 10000 ^ 2 * 50 ^ u ≤ row.qNum ^ 2 * 13 * 1000000 * 37 ^ u) &&
    decide (row.pNum * 13 * 10000 * 37 ^ u ≤ 98696 * 1000 * 50 ^ u) &&
    checkTaylorNat row.pNum 1000 row.tNum &&
    decide (row.qNum * (row.tNum ^ 4 + 10000 ^ 4) ≤ row.rNum * (row.tNum ^ 4 - 10000 ^ 4))

private theorem c13_rows_ok : (List.range 37).all checkRow13Nat = true := by decide

private theorem c13_rNum_ge : ∀ u, 10000 ≤ c13RNum u := by
  intro u
  by_cases hu : u < 37
  · have hchk := List.all_eq_true.mp c13_rows_ok u (List.mem_range.mpr hu)
    unfold checkRow13Nat at hchk
    set row := c13Rows.getD u ⟨true, 0, 0, 0, 0, 0⟩
    have hlen : u < c13Rows.length := by simpa [c13Rows] using hu
    have hreq : c13RNum u = row.rNum := by
      unfold c13RNum; dsimp only [row]
      rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hlen]
    rw [hreq]
    by_cases hne : row.u != u
    · simp [hne] at hchk
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hlg : row.isLarge <;> simp only [hlg, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      · exact hchk.1.1.1.1
      · exact hchk.1.1.1
  · have hlen : c13Rows.length ≤ u := by simp [c13Rows]; omega
    unfold c13RNum; rw [List.getD_eq_default _ _ hlen]; decide

private theorem c13_fZ_ge1 (u : Nat) : (1 : Rat) ≤ c13FZ u := by
  unfold c13FZ
  have h : (10000 : Rat) ≤ (c13RNum u : Rat) := by exact_mod_cast c13_rNum_ge u
  linarith

private theorem c13_theta3_le {u : Nat} (hu : u < 37) :
    theta3 ((13 : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (c13FZ u : ℝ) := by
  have hchk := List.all_eq_true.mp c13_rows_ok u (List.mem_range.mpr hu)
  unfold checkRow13Nat checkTaylorNat at hchk
  set row := c13Rows.getD u ⟨true, 0, 0, 0, 0, 0⟩
  have hlen : u < c13Rows.length := by simpa [c13Rows] using hu
  have hreq : c13RNum u = row.rNum := by
    unfold c13RNum; dsimp only [row]
    rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hlen]
  have hfz : (c13FZ u : ℝ) = (row.rNum : ℝ) / 10000 := by unfold c13FZ; rw [hreq]; push_cast; rfl
  rw [hfz]
  have ha : 0 < (13 : ℝ) * (((37 : ℝ) / 50) ^ u) := by positivity
  by_cases hne : row.u != u
  · simp [hne] at hchk
  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hchk
    cases hlg : row.isLarge
    · -- Small branch (`isLarge = false`): dual Poisson bound
      simp only [hlg, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨_, hsqN⟩, hyN⟩, ⟨hTgt, hTtay⟩⟩, hdualN⟩ := hchk
      have hsqQ : (3141593 / 1000000 : Rat) * (50 : Rat) ^ u ≤
          ((row.qNum : Rat) / 10000) ^ 2 * 13 * (37 : Rat) ^ u := by
        have hR : (3141593 : Rat) * 10000 ^ 2 * (50 : Rat) ^ u ≤
            (row.qNum : Rat) ^ 2 * 13 * 1000000 * (37 : Rat) ^ u := by exact_mod_cast hsqN
        rw [div_pow]; linarith only [hR]
      have hpi_eq : Real.pi / ((13 : ℝ) * (((37 : ℝ) / 50) ^ u)) =
          Real.pi / (13 : ℝ) * (((50 : ℝ) / 37) ^ u) := by rw [div_pow, div_pow]; field_simp
      have hsqrt_le : Real.sqrt (Real.pi / ((13 : ℝ) * (((37 : ℝ) / 50) ^ u))) ≤ (row.qNum : ℝ) / 10000 := by
        rw [hpi_eq]
        have h := sqrt_pi_div_c_alpha_le (c := 13) (q := (row.qNum : Rat) / 10000) (by norm_num) (by positivity) u hsqQ
        simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h
      have hpi_sq_gt : (98696 / 10000 : ℝ) ≤ Real.pi ^ 2 := by
        have hlo : (3141592 / 1000000 : ℝ) < Real.pi := by have := Real.pi_gt_d6; linarith
        calc (98696 / 10000 : ℝ) ≤ (3141592 / 1000000 : ℝ) ^ 2 := by norm_num
          _ ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) hlo.le 2
      have hy_le : (row.pNum : ℝ) / 1000 ≤ Real.pi ^ 2 / ((13 : ℝ) * (((37 : ℝ) / 50) ^ u)) := by
        have hR : (row.pNum : ℝ) * 13 * 10000 * (37 : ℝ) ^ u ≤ 98696 * 1000 * (50 : ℝ) ^ u := by exact_mod_cast hyN
        rw [le_div_iff₀ ha, div_pow]
        have h1 : (row.pNum : ℝ) / 1000 * (13 * ((37 : ℝ) ^ u / (50 : ℝ) ^ u)) ≤ 98696 / 10000 := by
          rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < (50 : ℝ) ^ u)]
          linarith only [hR]
        exact h1.trans hpi_sq_gt
      set E : ℝ := ((row.tNum : ℝ) / 10000) ^ 4
      have hTgtR : (1 : ℝ) < (row.tNum : ℝ) / 10000 := by
        have : (10000 : ℝ) < (row.tNum : ℝ) := by exact_mod_cast hTgt
        linarith
      have hE_gt1 : 1 < E := one_lt_pow₀ hTgtR (by decide)
      have hexp : E ≤ Real.exp (Real.pi ^ 2 / ((13 : ℝ) * (((37 : ℝ) / 50) ^ u))) :=
        (taylor5_nat_bridge (by decide : 0 < 1000) hTtay).trans (Real.exp_le_exp.mpr hy_le)
      have hE_sub : (0 : ℝ) < (row.tNum : ℝ) ^ 4 - 10000 ^ 4 := by
        have : (10000 : ℝ) ^ 4 < (row.tNum : ℝ) ^ 4 := pow_lt_pow_left₀ (by exact_mod_cast hTgt) (by norm_num) (by decide)
        linarith
      have hdualR : ((row.qNum : ℝ) / 10000) * (1 + 2 / (E - 1)) ≤ (row.rNum : ℝ) / 10000 := by
        have h1 : 10000 ^ 4 ≤ row.tNum ^ 4 := Nat.pow_le_pow_left (by omega) 4
        have hR : (row.qNum : ℝ) * ((row.tNum : ℝ) ^ 4 + 10000 ^ 4) ≤
            (row.rNum : ℝ) * ((row.tNum : ℝ) ^ 4 - 10000 ^ 4) := by
          have hcast : ((row.qNum * (row.tNum ^ 4 + 10000 ^ 4) : Nat) : ℝ) ≤
              ((row.rNum * (row.tNum ^ 4 - 10000 ^ 4) : Nat) : ℝ) := by exact_mod_cast hdualN
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul,
              Nat.cast_sub h1, Nat.cast_pow, Nat.cast_pow] at hcast
          simpa using hcast
        have hE_eq : 1 + 2 / (E - 1) = ((row.tNum : ℝ) ^ 4 + 10000 ^ 4) / ((row.tNum : ℝ) ^ 4 - 10000 ^ 4) := by
          dsimp only [E]; rw [div_pow]; field_simp [hE_sub.ne']; ring
        rw [hE_eq, mul_div_assoc', div_le_iff₀ hE_sub]
        linarith only [hR]
      have hE_cub := two_mul_sq_div_cube_sub_one_le' hE_gt1
      have hstep : ((row.qNum : ℝ) / 10000) * (1 + 2 * E ^ 2 / (E ^ 3 - 1)) ≤
          ((row.qNum : ℝ) / 10000) * (1 + 2 / (E - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact ((theta3_le_dual_of_exp_lower ha hsqrt_le hE_gt1 hexp).trans hstep).trans hdualR
    · -- Large branch (`isLarge = true`): direct geometric tail bound
      simp only [hlg, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨hr10k, hloN⟩, ⟨hTgt, hTtay⟩⟩, hgeoN⟩ := hchk
      have hloR : (row.pNum : ℝ) / 100000 ≤ (13 : ℝ) * (((37 : ℝ) / 50) ^ u) := by
        have hR : (row.pNum : ℝ) * (50 : ℝ) ^ u ≤ 13 * 100000 * (37 : ℝ) ^ u := by exact_mod_cast hloN
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < (50 : ℝ) ^ u)]
        linarith only [hR]
      set E : ℝ := ((row.tNum : ℝ) / 10000) ^ 4
      have hTgtR : (1 : ℝ) < (row.tNum : ℝ) / 10000 := by
        have : (10000 : ℝ) < (row.tNum : ℝ) := by exact_mod_cast hTgt
        linarith
      have hE_gt1 : 1 < E := one_lt_pow₀ hTgtR (by decide)
      have hexp : E ≤ Real.exp ((13 : ℝ) * (((37 : ℝ) / 50) ^ u)) :=
        (taylor5_nat_bridge (by decide : 0 < 100000) hTtay).trans (Real.exp_le_exp.mpr hloR)
      have hE_sub : (0 : ℝ) < (row.tNum : ℝ) ^ 4 - 10000 ^ 4 := by
        have : (10000 : ℝ) ^ 4 < (row.tNum : ℝ) ^ 4 := pow_lt_pow_left₀ (by exact_mod_cast hTgt) (by norm_num) (by decide)
        linarith
      have hgeoR : 2 / (E - 1) ≤ (row.rNum : ℝ) / 10000 - 1 := by
        have h1 : 10000 ^ 4 ≤ row.tNum ^ 4 := Nat.pow_le_pow_left (by omega) 4
        have hR : 2 * (10000 : ℝ) ^ 5 ≤ ((row.rNum : ℝ) - 10000) * ((row.tNum : ℝ) ^ 4 - 10000 ^ 4) := by
          have hcast : ((2 * 10000 ^ 5 : Nat) : ℝ) ≤
              (((row.rNum - 10000) * (row.tNum ^ 4 - 10000 ^ 4) : Nat) : ℝ) := by exact_mod_cast hgeoN
          simp only [Nat.cast_mul, Nat.cast_sub hr10k, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat] at hcast
          exact hcast
        have hE_eq : 2 / (E - 1) = (2 * (10000 : ℝ) ^ 4) / ((row.tNum : ℝ) ^ 4 - 10000 ^ 4) := by
          dsimp only [E]; rw [div_pow]; field_simp [hE_sub.ne']
        rw [hE_eq, div_le_iff₀ hE_sub]
        linarith only [hR]
      have hE_cub := two_mul_sq_div_cube_sub_one_le' hE_gt1
      linarith [theta3_le_of_exp_lower ha hE_gt1 hexp]

/-- Pure-`Nat` scaled ceiling upper bound for `chernoffH c13FZ` (`scale = 10000`). -/
private def c13HNat : Nat → Nat
  | 0 => 10000
  | 1 => 10000
  | u + 2 => 10000 + (c13RNum (u + 1) * c13HNat (u + 1) + 9999) / 10000

/-- Pure-`Nat` scaled ceiling upper bound for `chernoffS c13FZ c13FP` (`scale = 10000`). -/
private def c13SNat : Nat → Nat
  | 0 => 10000
  | u + 1 => 10000 + c13SNat u + ((c13RNum (u + 1) - 10000) * c13HNat (u + 1) + 19999) / 20000

private theorem chernoffH_le_c13HNat : ∀ u, chernoffH c13FZ u ≤ (c13HNat u : Rat) / 10000
  | 0 => by simp [chernoffH, c13HNat]
  | 1 => by simp [chernoffH, c13HNat]
  | u + 2 => by
    simp only [chernoffH, c13HNat]
    have ih := chernoffH_le_c13HNat (u + 1)
    have hfz : c13FZ (u + 1) = (c13RNum (u + 1) : Rat) / 10000 := rfl
    have hmul : c13FZ (u + 1) * chernoffH c13FZ (u + 1) ≤
        ((c13RNum (u + 1) * c13HNat (u + 1) : Nat) : Rat) / 100000000 := by
      rw [hfz, Nat.cast_mul]
      have := mul_le_mul_of_nonneg_left ih (by positivity : (0 : Rat) ≤ (c13RNum (u + 1) : Rat) / 10000)
      linarith only [this]
    have hceil : (c13RNum (u + 1) * c13HNat (u + 1) : Nat) ≤
        ((c13RNum (u + 1) * c13HNat (u + 1) + 9999) / 10000) * 10000 := by omega
    have hceilQ : ((c13RNum (u + 1) * c13HNat (u + 1) : Nat) : Rat) / 100000000 ≤
        (((c13RNum (u + 1) * c13HNat (u + 1) + 9999) / 10000 : Nat) : Rat) / 10000 := by
      have h' : ((c13RNum (u + 1) * c13HNat (u + 1) : Nat) : Rat) ≤
          (((c13RNum (u + 1) * c13HNat (u + 1) + 9999) / 10000 : Nat) : Rat) * 10000 := by exact_mod_cast hceil
      linarith only [h']
    push_cast; linarith only [hmul, hceilQ]

private theorem chernoffS_le_c13SNat : ∀ u, chernoffS c13FZ c13FP u ≤ (c13SNat u : Rat) / 10000
  | 0 => by simp [chernoffS, c13SNat]
  | u + 1 => by
    simp only [chernoffS, c13SNat]
    have ihS := chernoffS_le_c13SNat u
    have ihH := chernoffH_le_c13HNat (u + 1)
    have hr := c13_rNum_ge (u + 1)
    have hfp : c13FP (u + 1) = ((c13RNum (u + 1) - 10000 : Nat) : Rat) / 20000 := by
      unfold c13FP c13FZ; rw [Nat.cast_sub hr]; push_cast; ring
    have hmul : c13FP (u + 1) * chernoffH c13FZ (u + 1) ≤
        (((c13RNum (u + 1) - 10000) * c13HNat (u + 1) : Nat) : Rat) / 200000000 := by
      rw [hfp, Nat.cast_mul]
      have := mul_le_mul_of_nonneg_left ihH (by positivity : (0 : Rat) ≤ ((c13RNum (u + 1) - 10000 : Nat) : Rat) / 20000)
      linarith only [this]
    have hceil : ((c13RNum (u + 1) - 10000) * c13HNat (u + 1) : Nat) ≤
        (((c13RNum (u + 1) - 10000) * c13HNat (u + 1) + 19999) / 20000) * 20000 := by omega
    have hceilQ : (((c13RNum (u + 1) - 10000) * c13HNat (u + 1) : Nat) : Rat) / 200000000 ≤
        ((((c13RNum (u + 1) - 10000) * c13HNat (u + 1) + 19999) / 20000 : Nat) : Rat) / 10000 := by
      have h' : (((c13RNum (u + 1) - 10000) * c13HNat (u + 1) : Nat) : Rat) ≤
          ((((c13RNum (u + 1) - 10000) * c13HNat (u + 1) + 19999) / 20000 : Nat) : Rat) * 20000 := by exact_mod_cast hceil
      linarith only [h']
    push_cast; linarith only [ihS, hmul, hceilQ]

private theorem exp_13_le_442414 : Real.exp (13 : ℝ) ≤ (442414 : ℝ) := by
  have h1 : Real.exp ((13 : Rat) : ℝ) ≤ (expUpperRat 8 4 13 : ℝ) :=
    exp_le_expUpperRat (by norm_num) 8 4 (by decide) (by norm_num)
  have h2 : expUpperRat 8 4 13 ≤ (442414 : Rat) := by
    norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have h2R : (expUpperRat 8 4 13 : ℝ) ≤ (442414 : ℝ) := by exact_mod_cast h2
  simpa using h1.trans h2R

private theorem c13_S30_nat : 442414 * c13SNat 30 ≤ nodeCapLLL31 * 10000 := by decide
private theorem c13_S31_nat : 442414 * c13SNat 31 ≤ nodeCapLLL32 * 10000 := by decide

private theorem chernoffS_c13_nn (u : Nat) : (0 : ℝ) ≤ (chernoffS c13FZ c13FP u : ℝ) := by
  have h : (1 : ℝ) ≤ chernoffSR (fun k => (c13FZ k : ℝ)) (fun k => (c13FP k : ℝ)) u :=
    chernoffSR_ge_one _ _ (fun j => by have := c13_fZ_ge1 j; have h' := Rat.cast_le (K := ℝ).mpr this; simp at h'; linarith)
      (fun j => by unfold c13FP; have := c13_fZ_ge1 j; have h' := Rat.cast_le (K := ℝ).mpr this; simp at h' ⊢; linarith) u
  rw [chernoffSR_of_rat] at h; linarith

private def chernoffSpecC13_31 : ChernoffSpec 31 where
  c := 13
  hc_pos := by norm_num
  fZ := c13FZ
  fP := c13FP
  hfZ_nn := fun u => le_trans zero_le_one (c13_fZ_ge1 u)
  hfP_nn := fun u => by unfold c13FP; linarith [c13_fZ_ge1 u]
  hfZ := fun u hu => by simpa using c13_theta3_le (by omega)
  hfP := fun u hu => by
    have h1 := c13_theta3_le (u := u) (by omega)
    have h2 : (c13FP u : ℝ) = ((c13FZ u : ℝ) - 1) / 2 := by unfold c13FP; push_cast; rfl
    rw [h2]; simp at h1 ⊢; linarith
  nodeUB := nodeCapLLL31
  hnodeUB := by
    have h1 : Real.exp (13 : ℝ) * (chernoffS c13FZ c13FP 30 : ℝ) ≤
        (442414 : ℝ) * (chernoffS c13FZ c13FP 30 : ℝ) :=
      mul_le_mul_of_nonneg_right exp_13_le_442414 (chernoffS_c13_nn 30)
    have hS : (chernoffS c13FZ c13FP 30 : ℝ) ≤ (c13SNat 30 : ℝ) / 10000 := by
      have h' := Rat.cast_le (K := ℝ).mpr (chernoffS_le_c13SNat 30)
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h'
    have hN : (442414 : ℝ) * (c13SNat 30 : ℝ) ≤ (nodeCapLLL31 : ℝ) * 10000 := by exact_mod_cast c13_S30_nat
    have h2 : (442414 : ℝ) * (chernoffS c13FZ c13FP 30 : ℝ) ≤ (nodeCapLLL31 : ℝ) := by linarith only [hS, hN]
    simpa using h1.trans h2

private def chernoffSpecC13_32 : ChernoffSpec 32 where
  c := 13
  hc_pos := by norm_num
  fZ := c13FZ
  fP := c13FP
  hfZ_nn := fun u => le_trans zero_le_one (c13_fZ_ge1 u)
  hfP_nn := fun u => by unfold c13FP; linarith [c13_fZ_ge1 u]
  hfZ := fun u hu => by simpa using c13_theta3_le (by omega)
  hfP := fun u hu => by
    have h1 := c13_theta3_le (u := u) (by omega)
    have h2 : (c13FP u : ℝ) = ((c13FZ u : ℝ) - 1) / 2 := by unfold c13FP; push_cast; rfl
    rw [h2]; simp at h1 ⊢; linarith
  nodeUB := nodeCapLLL32
  hnodeUB := by
    have h1 : Real.exp (13 : ℝ) * (chernoffS c13FZ c13FP 31 : ℝ) ≤
        (442414 : ℝ) * (chernoffS c13FZ c13FP 31 : ℝ) :=
      mul_le_mul_of_nonneg_right exp_13_le_442414 (chernoffS_c13_nn 31)
    have hS : (chernoffS c13FZ c13FP 31 : ℝ) ≤ (c13SNat 31 : ℝ) / 10000 := by
      have h' := Rat.cast_le (K := ℝ).mpr (chernoffS_le_c13SNat 31)
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h'
    have hN : (442414 : ℝ) * (c13SNat 31 : ℝ) ≤ (nodeCapLLL32 : ℝ) * 10000 := by exact_mod_cast c13_S31_nat
    have h2 : (442414 : ℝ) * (chernoffS c13FZ c13FP 31 : ℝ) ≤ (nodeCapLLL32 : ℝ) := by linarith only [hS, hN]
    simpa using h1.trans h2

private theorem gsLoBound_le_of_lll32 {q : Nat} {gsRatio : Nat → ℝ}
    (hq32 : q ≤ 32) (hlll : ∀ j < q, ((37 : ℝ) / 50) ^ j ≤ gsRatio j) :
    ∀ j < q, gsLoBound q ≤ gsRatio j := fun j hj => by
  unfold gsLoBound; rw [ite_eq_left hq32]
  have h1 : (1 / 107 ^ 2 : ℝ) ≤ ((37 : ℝ) / 50) ^ 31 := by
    have hnat : (50 : Nat) ^ 31 ≤ 107 ^ 2 * 37 ^ 31 := by decide
    have hR : (50 : ℝ) ^ 31 ≤ (107 : ℝ) ^ 2 * (37 : ℝ) ^ 31 := by exact_mod_cast hnat
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h2 : ((37 : ℝ) / 50) ^ 31 ≤ ((37 : ℝ) / 50) ^ j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact (h1.trans h2).trans (hlll j hj)

-- =====================================================================
-- 3. Universal Hadamard Potential & LLL GS/Row Bounds (`dim-1024`)
-- =====================================================================

private theorem finset_prod_le_prod_q {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℚ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a t))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      ((h0 a (Finset.mem_insert_self a t)).trans (h1 a (Finset.mem_insert_self a t)))

theorem hadamard_lllPhi_bound1024 {k : Nat} (R : Fin k → Fin k → Int)
    (hdet : (Matrix.of R).det ≠ 0) (hk2 : 2 ≤ k)
    (hrows : ∀ r (hr : r < k), rowSqQ R r hr ≤ fpParams1024.M_sq_0) :
    (fpParams1024.d_swap_num : Int) ^ (fpParams1024.e_half * (1160 * (k * (k - 1) / 2))) * lllPhi (gramMat R) <
      (fpParams1024.d_swap_den : Int) ^ (fpParams1024.e_half * (1160 * (k * (k - 1) / 2))) := by
  have hbD_le : ∀ m (hm : m ≤ k), (bD (gramMat R) m : ℚ) ≤ ((2 : ℚ) ^ 1160) ^ m := by
    intro m hm
    rw [bD_eq_prod_gsSqQ R hdet hm]
    have hprod : ∏ j : Fin m, gsSqQ R j.val (by omega) ≤ ∏ _j : Fin m, (2 : ℚ) ^ 1160 := by
      refine finset_prod_le_prod_q Finset.univ _ _ (fun j _ => (bStar_props R hdet j.val (by omega)).2.1.le) (fun j _ => ?_)
      have h1 := rowSqQ_eq_gsSqQ_add_sum R hdet (show j.val < k by omega)
      have hsum : 0 ≤ ∑ l : Fin j.val, (gsMuQ R j.val l.val (by omega) (by omega)) ^ 2 * gsSqQ R l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props R hdet l.val (by omega)).2.1.le
      exact (by linarith : gsSqQ R j.val (by omega) ≤ rowSqQ R j.val (by omega)).trans (hrows j.val (by omega))
    simpa [Finset.prod_const, Fintype.card_fin] using hprod
  have hphi_le : (lllPhi (gramMat R) : ℚ) ≤ (2 : ℚ) ^ (1160 * (k * (k - 1) / 2)) := by
    unfold lllPhi; push_cast
    have h1 : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat R) m : ℚ) ≤
        ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 1160) ^ m :=
      finset_prod_le_prod_q (Finset.Ico 1 k) _ _
        (fun m hm => by exact_mod_cast (bD_gram_pos R hdet (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
        (fun m hm => hbD_le m (by have := (Finset.mem_Ico.mp hm).2; omega))
    have hsum : ∑ m ∈ Finset.Ico 1 k, m = k * (k - 1) / 2 := by
      have h0 : ∑ m ∈ Finset.range k, m = k * (k - 1) / 2 := Finset.sum_range_id k
      rw [← h0, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]; simp
    rw [Finset.prod_pow_eq_pow_sum, hsum, ← pow_mul] at h1
    exact h1
  have hphiI : lllPhi (gramMat R) ≤ (2 : Int) ^ (1160 * (k * (k - 1) / 2)) := by exact_mod_cast hphi_le
  set E := 1160 * (k * (k - 1) / 2)
  have hE_pos : 1 ≤ E := by
    have htri : 1 ≤ k * (k - 1) / 2 := by
      have : 2 * 1 ≤ k * (k - 1) := Nat.mul_le_mul hk2 (by omega : 1 ≤ k - 1)
      omega
    dsimp only [E]; omega
  have hstep : (2 : Int) * (fpParams1024.d_swap_num : Int) ^ fpParams1024.e_half <
      (fpParams1024.d_swap_den : Int) ^ fpParams1024.e_half := by exact_mod_cast fpParams1024.hpow_half
  have hpow_lt : ((2 : Int) * (fpParams1024.d_swap_num : Int) ^ fpParams1024.e_half) ^ E <
      ((fpParams1024.d_swap_den : Int) ^ fpParams1024.e_half) ^ E :=
    pow_lt_pow_left₀ hstep (by positivity) (by omega)
  have hL : (fpParams1024.d_swap_num : Int) ^ (fpParams1024.e_half * E) * (2 : Int) ^ E =
      ((2 : Int) * (fpParams1024.d_swap_num : Int) ^ fpParams1024.e_half) ^ E := by
    rw [mul_pow, ← pow_mul, mul_comm]
  have hR : (fpParams1024.d_swap_den : Int) ^ (fpParams1024.e_half * E) =
      ((fpParams1024.d_swap_den : Int) ^ fpParams1024.e_half) ^ E := by rw [← pow_mul]
  have hmul : (fpParams1024.d_swap_num : Int) ^ (fpParams1024.e_half * E) * lllPhi (gramMat R) ≤
      (fpParams1024.d_swap_num : Int) ^ (fpParams1024.e_half * E) * (2 : Int) ^ E :=
    mul_le_mul_of_nonneg_left hphiI (by positivity)
  rw [hR]; linarith

private theorem lll_bounds1024 {k : Nat} {R B0 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk1 : 1 ≤ k) (hkN : k ≤ 1024) (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 103)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha) :
    (∀ r (hr : r < k), gsSqQ R r hr ≤ (2 : ℚ) ^ 999) ∧
    (∀ r (hr : r < k), (1 : ℚ) / (2 : ℚ) ^ 445 ≤ gsSqQ R r hr) ∧
    (∀ r (hr : r < k), rowSqQ R r hr ≤ (2 : ℚ) ^ 1010) ∧
    (∀ r < k, rowMax k (fromFinRow k R) r ≤ 2 ^ 505) ∧
    (∀ r (hr : r < k), (9999999 / 10000000 : ℚ) * gsSqQ R r hr ≤ (D r : ℚ) / (2 : ℚ) ^ FP_P ∧
      (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (10000001 / 10000000 : ℚ) * gsSqQ R r hr) ∧
    (∀ r < k, 0 < D r ∧ (2 : ℚ) ^ 3650 < (D r : ℚ) ∧ (D r : ℚ) < (2 : ℚ) ^ 5096) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hlll := lll_gsSqQ_and_rowSqQ_le_init (by omega) hdet0 hlat hrows0 (by positivity) inv
  have ha_pow : fpParams1024.alpha ^ (k - 1) ≤ (2 : ℚ) ^ 445 := pow_50_37_le_pow2_N (by omega)
  have hM_gs : ∀ r (hr : r < k), gsSqQ R r hr ≤ (2 : ℚ) ^ 999 := fun r hr =>
    (hlll.2.1 r hr).trans ((mul_le_mul_of_nonneg_right ha_pow (by positivity)).trans
      (by rw [← pow_add]; exact q_pow2_le (by decide : 548 ≤ 999)))
  have hm_gs : ∀ r (hr : r < k), (1 : ℚ) / (2 : ℚ) ^ 445 ≤ gsSqQ R r hr := fun r hr => by
    have hlow := fp_gsSqQ_lower inv hr
    have hpow : fpParams1024.alpha ^ r ≤ (2 : ℚ) ^ 445 := pow_50_37_le_pow2_N (by omega)
    have hgs_pos := (bStar_props R inv.hdet r hr).2.1
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℚ) ≤ fpParams1024.alpha ^ r * gsSqQ R r hr := hlow
      _ ≤ (2 : ℚ) ^ 445 * gsSqQ R r hr := mul_le_mul_of_nonneg_right hpow hgs_pos.le
      _ = gsSqQ R r hr * (2 : ℚ) ^ 445 := mul_comm _ _
  have hrow_le : ∀ r (hr : r < k), rowSqQ R r hr ≤ (2 : ℚ) ^ 1010 := fun r hr => by
    have h1 := hlll.2.2 r hr
    have hk_le : (1 + (k : ℚ)) ≤ (2 : ℚ) ^ 11 := by
      have : (k : ℚ) ≤ 1024 := by exact_mod_cast hkN
      linarith [show (1025 : ℚ) ≤ (2 : ℚ) ^ 11 by norm_num]
    calc rowSqQ R r hr ≤ (1 + (k : ℚ)) * (fpParams1024.alpha ^ (k - 1) * (2 : ℚ) ^ 103) := h1
      _ ≤ (2 : ℚ) ^ 11 * ((2 : ℚ) ^ 445 * (2 : ℚ) ^ 103) :=
          mul_le_mul hk_le (mul_le_mul_of_nonneg_right ha_pow (by positivity))
            (mul_nonneg (pow_nonneg (by unfold fpParams1024; norm_num) _) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ 559 := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 1010 := q_pow2_le (by decide)
  have hrmax : ∀ r (hr : r < k), rowMax k (fromFinRow k R) r ≤ 2 ^ 505 := fun r hr => by
    unfold rowMax
    refine Finset.sup_le fun c hc => ?_
    have hck := Finset.mem_range.mp hc
    simp only [fromFinRow, hr, hck, and_self, dite_true]
    have hsq : (R ⟨r, hr⟩ ⟨c, hck⟩ : ℚ) ^ 2 ≤ rowSqQ R r hr := by
      rw [rowSqQ_eq_sum]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (R ⟨r, hr⟩ j : ℚ)) (Finset.mem_univ (⟨c, hck⟩ : Fin k))
    have hle : ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) ^ 2 ≤ ((2 ^ 505 : Nat) : ℚ) ^ 2 := by
      have h1 : ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) ^ 2 = (R ⟨r, hr⟩ ⟨c, hck⟩ : ℚ) ^ 2 := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
      rw [h1]
      have hrhs : (2 : ℚ) ^ 1010 = ((2 ^ 505 : Nat) : ℚ) ^ 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      exact (hsq.trans (hrow_le r hr)).trans_eq hrhs
    have hq : ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) ≤ ((2 ^ 505 : Nat) : ℚ) := by
      nlinarith only [hle, show (0 : ℚ) ≤ ((R ⟨r, hr⟩ ⟨c, hck⟩).natAbs : ℚ) by positivity,
                      show (0 : ℚ) ≤ ((2 ^ 505 : Nat) : ℚ) by positivity]
    exact Nat.cast_le.mp hq
  have hD_err : ∀ r (hr : r < k), (9999999 / 10000000 : ℚ) * gsSqQ R r hr ≤ (D r : ℚ) / (2 : ℚ) ^ FP_P ∧
      (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (10000001 / 10000000 : ℚ) * gsSqQ R r hr := fun r hr => by
    have he := inv.hD_err r hr
    have hgs_pos := (bStar_props R inv.hdet r hr).2.1
    have h8 : (8 : ℚ) ^ r / (2 : ℚ) ^ FP_P ≤ 1 / 10000000 := by
      rw [div_le_div_iff₀ h2P_pos (by norm_num)]
      calc (8 : ℚ) ^ r * 10000000 ≤ (8 : ℚ) ^ 1024 * (2 : ℚ) ^ 24 :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num) (by positivity) (by positivity)
        _ = (2 : ℚ) ^ 3096 := by rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_mul, ← pow_add]
        _ ≤ (2 : ℚ) ^ 4096 := q_pow2_le (by decide)
        _ = 1 * (2 : ℚ) ^ FP_P := by rw [one_mul]; rfl
    have hab := abs_le.mp (he.trans (mul_le_mul_of_nonneg_right h8 hgs_pos.le))
    exact ⟨by linarith only [hab.1], by linarith only [hab.2]⟩
  have hD_rng : ∀ r < k, 0 < D r ∧ (2 : ℚ) ^ 3650 < (D r : ℚ) ∧ (D r : ℚ) < (2 : ℚ) ^ 5096 := fun r hr => by
    have hpos := (fp_D_pos inv hr).2
    have hlo1 := (hD_err r hr).1
    have hhi1 := (hD_err r hr).2
    have hlo : (2 : ℚ) ^ 3650 < (D r : ℚ) := by
      have h1 : (9999999 / 10000000 : ℚ) * (1 / (2 : ℚ) ^ 445) ≤ (D r : ℚ) / (2 : ℚ) ^ FP_P :=
        (mul_le_mul_of_nonneg_left (hm_gs r hr) (by norm_num)).trans hlo1
      have h2 := mul_le_mul_of_nonneg_right h1 h2P_pos.le
      rw [div_mul_cancel₀ _ h2P_pos.ne'] at h2
      have h3 : (2 : ℚ) ^ 3650 < (9999999 / 10000000 : ℚ) * (1 / (2 : ℚ) ^ 445) * (2 : ℚ) ^ FP_P := by
        change (2 : ℚ) ^ 3650 < (9999999 / 10000000 : ℚ) * (1 / (2 : ℚ) ^ 445) * (2 : ℚ) ^ 4096
        rw [show (4096 : Nat) = 445 + 1 + 3650 by decide, pow_add, pow_add, pow_one]
        have ha_pos : (0 : ℚ) < (2 : ℚ) ^ 445 := by positivity
        have hlo_pos : (0 : ℚ) < (2 : ℚ) ^ 3650 := by positivity
        have hcancel : (1 / (2 : ℚ) ^ 445) * ((2 : ℚ) ^ 445 * 2 * (2 : ℚ) ^ 3650) = 2 * (2 : ℚ) ^ 3650 := by
          field_simp [ha_pos.ne']
        rw [mul_assoc, hcancel]
        calc (2 : ℚ) ^ 3650 = 1 * (2 : ℚ) ^ 3650 := (one_mul _).symm
          _ < ((9999999 / 10000000 : ℚ) * 2) * (2 : ℚ) ^ 3650 :=
              mul_lt_mul_of_pos_right (by norm_num) hlo_pos
          _ = (9999999 / 10000000 : ℚ) * (2 * (2 : ℚ) ^ 3650) := mul_assoc _ _ _
      exact h3.trans_le h2
    have hhi : (D r : ℚ) < (2 : ℚ) ^ 5096 := by
      have h1 : (D r : ℚ) / (2 : ℚ) ^ FP_P ≤ (10000001 / 10000000 : ℚ) * (2 : ℚ) ^ 999 :=
        hhi1.trans (mul_le_mul_of_nonneg_left (hM_gs r hr) (by norm_num))
      have h2 := mul_le_mul_of_nonneg_right h1 h2P_pos.le
      rw [div_mul_cancel₀ _ h2P_pos.ne'] at h2
      have h3 : (10000001 / 10000000 : ℚ) * (2 : ℚ) ^ 999 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ 5096 := by
        change (10000001 / 10000000 : ℚ) * (2 : ℚ) ^ 999 * (2 : ℚ) ^ 4096 < (2 : ℚ) ^ 5096
        rw [show (5096 : Nat) = 1 + 999 + 4096 by decide, pow_add, pow_add, pow_one]
        have hpos : (0 : ℚ) < (2 : ℚ) ^ 999 * (2 : ℚ) ^ 4096 := by positivity
        calc (10000001 / 10000000 : ℚ) * (2 : ℚ) ^ 999 * (2 : ℚ) ^ 4096
            = (10000001 / 10000000 : ℚ) * ((2 : ℚ) ^ 999 * (2 : ℚ) ^ 4096) := mul_assoc _ _ _
          _ < 2 * ((2 : ℚ) ^ 999 * (2 : ℚ) ^ 4096) := mul_lt_mul_of_pos_right (by norm_num) hpos
          _ = 2 * (2 : ℚ) ^ 999 * (2 : ℚ) ^ 4096 := (mul_assoc _ _ _).symm
      exact h2.trans_lt h3
    exact ⟨hpos, hlo, hhi⟩
  exact ⟨hM_gs, hm_gs, hrow_le, hrmax, hD_err, hD_rng⟩

-- =====================================================================
-- 4. Unified Runtime-`q` (`2 ≤ q ≤ 104`) `fpRTop`, Ratio, & `Try128ArithBounds`
-- =====================================================================

private theorem mk_fpRTop_pos {P : Nat} {D : Nat → Int} {a q : Nat} (hq1 : 1 ≤ q)
    (hD_pos : ∀ j < q, 0 < D (a + j)) : 0 < fpRTop P D a q := by
  unfold fpRTop fpPadRem
  have hDa_pos : 0 < D a := by simpa using hD_pos 0 hq1
  have h1 : (0 : ℝ) < (fpRem0 (D a) : ℝ) := (Int.cast_pos (R := ℝ)).mpr (lt_trans hDa_pos (fpRem0_gt hDa_pos))
  have h2 : 0 ≤ ∑ j ∈ Finset.range q, fpDelta P (D (a + j)) := Finset.sum_nonneg fun j hj => by
    unfold fpDelta
    have hDj : (0 : ℝ) < (D (a + j) : ℝ) := by exact_mod_cast hD_pos j (Finset.mem_range.mp hj)
    exact add_nonneg (div_nonneg hDj.le (pow_nonneg (by norm_num) P)) zero_le_one
  linarith only [h1, h2]

private theorem block104_rtop_and_ratio {D : Nat → Int} {a q : Nat} {R_cap : Nat}
    (hq1 : 1 ≤ q) (hq104 : q ≤ 104) (hR_cap : R_cap = 107 ∨ R_cap = 60)
    (hD_pos : ∀ j < q, 0 < D (a + j))
    (hDa_lo : (2 : ℚ) ^ 3650 < (D a : ℚ))
    (hD_up : ∀ j < q, (D (a + j) : ℚ) < (2 : ℚ) ^ 5548)
    (hratio : ∀ j < q, (D a : ℚ) / (D (a + j) : ℚ) ≤ (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2) :
    0 < fpRTop FP_P D a q ∧
    fpRTop FP_P D a q ≤ (1001002 / 1000000 : ℝ) * (D a : ℝ) ∧
    (∀ r < q, fpRem0 (D a) < (2 : Int) ^ 14 * D (a + r)) ∧
    (∀ r < q, ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ FP_P + 1) / (D (a + r) : ℚ) ≤ ((R_cap + 1 : Nat) : ℚ) ^ 2) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hDa_pos : 0 < D a := by simpa using hD_pos 0 hq1
  have hrem0_Q : (fpRem0 (D a) : ℚ) ≤ (1001001 / 1000000 : ℚ) * (D a : ℚ) := by
    have h1 : (fpRem0 (D a) : ℚ) ≤ (1001 / 1000 : ℚ) * (D a : ℚ) + 1 := by
      unfold fpRem0
      have hdiv : (((1001 * D a) / 1000 : Int) : ℚ) * 1000 ≤ (1001 * D a : Int) := by
        exact_mod_cast Int.ediv_mul_le (1001 * D a) (by norm_num : (1000 : Int) ≠ 0)
      push_cast at hdiv ⊢; linarith only [hdiv]
    have hDbig : (1000000 : ℚ) ≤ (D a : ℚ) := by
      have h20 : (1000000 : ℚ) ≤ (2 : ℚ) ^ 20 := by norm_num
      exact (h20.trans (q_pow2_le (by decide : 20 ≤ 3650))).trans hDa_lo.le
    have hm : (1 : ℚ) ≤ (1 / 1000000 : ℚ) * (D a : ℚ) := by
      have hr := mul_le_mul_of_nonneg_left hDbig (by norm_num : (0 : ℚ) ≤ (1 / 1000000 : ℚ))
      norm_num at hr
      exact hr
    have hcoe : (1001001 / 1000000 : ℚ) * (D a : ℚ) =
        (1001 / 1000 : ℚ) * (D a : ℚ) + (1 / 1000000 : ℚ) * (D a : ℚ) := by ring
    rw [hcoe]; linarith only [h1, hm]
  have hRtop_pos : 0 < fpRTop FP_P D a q := by
    generalize FP_P = P; exact mk_fpRTop_pos hq1 hD_pos
  have hRtop_le : fpRTop FP_P D a q ≤ (1001002 / 1000000 : ℝ) * (D a : ℝ) := by
    unfold fpRTop fpPadRem
    have hsum_le : ∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j)) ≤ (((2 : ℚ) ^ 1460 : ℚ) : ℝ) := by
      have hterm : ∀ j ∈ Finset.range q, fpDelta FP_P (D (a + j)) ≤ (((2 : ℚ) ^ 1453 : ℚ) : ℝ) := fun j hj => by
        unfold fpDelta
        have hdivQ : (D (a + j) : ℚ) / (2 : ℚ) ^ FP_P + 1 ≤ (2 : ℚ) ^ 1453 := by
          have hdiv : (D (a + j) : ℚ) / (2 : ℚ) ^ FP_P < (2 : ℚ) ^ 1452 := by
            rw [div_lt_iff₀ h2P_pos]
            have hpow : (2 : ℚ) ^ 1452 * (2 : ℚ) ^ FP_P = (2 : ℚ) ^ 5548 := by
              change (2 : ℚ) ^ 1452 * (2 : ℚ) ^ 4096 = (2 : ℚ) ^ 5548; rw [← pow_add]
            rw [hpow]; exact hD_up j (Finset.mem_range.mp hj)
          have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 1452 := one_le_pow₀ (by norm_num)
          have h129 : (2 : ℚ) ^ 1452 + (2 : ℚ) ^ 1452 = (2 : ℚ) ^ 1453 := by rw [← two_mul, ← pow_succ']
          rw [← h129]; exact add_le_add hdiv.le h1
        have h' := Rat.cast_le (K := ℝ).mpr hdivQ
        rwa [Rat.cast_add, Rat.cast_div, Rat.cast_intCast, rat_cast_pow2 FP_P, Rat.cast_one] at h'
      have hq104_Q : (q : ℚ) * (2 : ℚ) ^ 1453 ≤ (2 : ℚ) ^ 1460 := by
        have hqQ : (q : ℚ) ≤ (2 : ℚ) ^ 7 := by exact_mod_cast (show q ≤ 2 ^ 7 by omega)
        calc (q : ℚ) * (2 : ℚ) ^ 1453 ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 1453 :=
              mul_le_mul_of_nonneg_right hqQ (by positivity)
          _ = (2 : ℚ) ^ 1460 := by rw [← pow_add]
      calc ∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j))
          ≤ ∑ _j ∈ Finset.range q, (((2 : ℚ) ^ 1453 : ℚ) : ℝ) := Finset.sum_le_sum hterm
        _ = (q : ℝ) * (((2 : ℚ) ^ 1453 : ℚ) : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (((2 : ℚ) ^ 1460 : ℚ) : ℝ) := by
            have h' := Rat.cast_le (K := ℝ).mpr hq104_Q
            rwa [Rat.cast_mul, Rat.cast_natCast] at h'
    have hrem0_R : (fpRem0 (D a) : ℝ) ≤ (1001001 / 1000000 : ℝ) * (D a : ℝ) := by
      have h' := Rat.cast_le (K := ℝ).mpr hrem0_Q
      rwa [Rat.cast_intCast, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_intCast] at h'
    have hpad_Q : (2 : ℚ) ^ 1460 ≤ (1 / 1000000 : ℚ) * (D a : ℚ) := by
      have h1 : (2 : ℚ) ^ 1460 * 1000000 ≤ (2 : ℚ) ^ 3650 :=
        calc (2 : ℚ) ^ 1460 * 1000000 ≤ (2 : ℚ) ^ 1460 * (2 : ℚ) ^ 20 :=
              mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
          _ = (2 : ℚ) ^ 1480 := by rw [← pow_add]
          _ ≤ (2 : ℚ) ^ 3650 := q_pow2_le (by decide)
      have h2 : (2 : ℚ) ^ 1460 * 1000000 < (D a : ℚ) := h1.trans_lt hDa_lo
      have h3 := mul_lt_mul_of_pos_left h2 (by norm_num : (0 : ℚ) < 1 / 1000000)
      have hl : (1 / 1000000 : ℚ) * ((2 : ℚ) ^ 1460 * 1000000) = (2 : ℚ) ^ 1460 := by
        rw [mul_comm ((2 : ℚ) ^ 1460), ← mul_assoc, show (1 / 1000000 : ℚ) * 1000000 = 1 by norm_num, one_mul]
      rw [hl] at h3; exact h3.le
    have hpad_R : (((2 : ℚ) ^ 1460 : ℚ) : ℝ) ≤ (1 / 1000000 : ℝ) * (D a : ℝ) := by
      have h' := Rat.cast_le (K := ℝ).mpr hpad_Q
      rwa [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at h'
    calc (fpRem0 (D a) : ℝ) + ∑ j ∈ Finset.range q, fpDelta FP_P (D (a + j))
        ≤ (1001001 / 1000000 : ℝ) * (D a : ℝ) + (1 / 1000000 : ℝ) * (D a : ℝ) :=
          add_le_add hrem0_R (hsum_le.trans hpad_R)
      _ = (1001002 / 1000000 : ℝ) * (D a : ℝ) := by ring
  have hrem_rat : ∀ r < q, (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ) ≤ (10012 / 10000 : ℚ) * (R_cap : ℚ) ^ 2 := fun r hr => by
    have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hD_pos r hr
    calc (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ)
        ≤ ((1001001 / 1000000 : ℚ) * (D a : ℚ)) / (D (a + r) : ℚ) := div_le_div_of_nonneg_right hrem0_Q hDr_Q.le
      _ = (1001001 / 1000000 : ℚ) * ((D a : ℚ) / (D (a + r) : ℚ)) := by ring
      _ ≤ (1001001 / 1000000 : ℚ) * ((1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hratio r hr) (by norm_num)
      _ ≤ (10012 / 10000 : ℚ) * (R_cap : ℚ) ^ 2 := by
          have : (0 : ℚ) ≤ (R_cap : ℚ) ^ 2 := by positivity
          nlinarith only [this]
  have hrem0_ratio : ∀ r < q, fpRem0 (D a) < (2 : Int) ^ 14 * D (a + r) := fun r hr => by
    have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hD_pos r hr
    have hlt14 : (10012 / 10000 : ℚ) * (R_cap : ℚ) ^ 2 < (2 : ℚ) ^ 14 := by
      rcases hR_cap with rfl | rfl <;> norm_num
    have hdiv : (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ) < (2 : ℚ) ^ 14 := (hrem_rat r hr).trans_lt hlt14
    have hQ : (fpRem0 (D a) : ℚ) < (2 : ℚ) ^ 14 * (D (a + r) : ℚ) := (div_lt_iff₀ hDr_Q).mp hdiv
    exact_mod_cast hQ
  have hU_sq : ∀ r < q, ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ FP_P + 1) / (D (a + r) : ℚ) ≤
      ((R_cap + 1 : Nat) : ℚ) ^ 2 := fun r hr => by
    have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hD_pos r hr
    have hDr_ge1 : (1 : ℚ) ≤ (D (a + r) : ℚ) := by exact_mod_cast hD_pos r hr
    have hsplit : ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ FP_P + 1) / (D (a + r) : ℚ) =
        (fpRem0 (D a) : ℚ) / (D (a + r) : ℚ) + 1 / (2 : ℚ) ^ FP_P + 1 / (D (a + r) : ℚ) := by
      field_simp [hDr_Q.ne', h2P_pos.ne']
    rw [hsplit]
    have h1 := hrem_rat r hr
    have h2 : 1 / (2 : ℚ) ^ FP_P ≤ 1 := (div_le_one h2P_pos).mpr (one_le_pow₀ (by norm_num))
    have h3 : 1 / (D (a + r) : ℚ) ≤ 1 := (div_le_one hDr_Q).mpr hDr_ge1
    have h4 : (10012 / 10000 : ℚ) * (R_cap : ℚ) ^ 2 + 2 ≤ ((R_cap + 1 : Nat) : ℚ) ^ 2 := by
      rcases hR_cap with rfl | rfl <;> norm_num
    linarith only [h1, h2, h3, h4]
  exact ⟨hRtop_pos, hRtop_le, hrem0_ratio, hU_sq⟩

private theorem block104_tail_try_ok {MU : Nat → Nat → Int} {D : Nat → Int} {a q r : Nat}
    {x : Nat → Int} {rem : Int} {B_sj : Int}
    (hr : r < q)
    (_hB_sj_nn : 0 ≤ B_sj) (hB_sj_le : B_sj ≤ (2 : Int) ^ 68)
    (hD_ge : ∀ j < q, (2 : Int) ^ 64 ≤ D (a + j))
    (hD_up_I : ∀ j < q, D (a + j) < (2 : Int) ^ 5548)
    (hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 5549)
    (hrem0_ratio : fpRem0 (D a) < (2 : Int) ^ 14 * D (a + r))
    (hrem_p : 0 < rem) (hrem_le : rem ≤ fpRem0 (D a))
    (hx_fit : ∀ t, r < t → t < q → -(2 ^ 125 : Int) ≤ x t ∧ x t < 2 ^ 125)
    (hsum_prod_fit : ∀ t, r < t → t < q →
      |∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r)| +
        |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1))
    (hsj_le : |fpSj MU a r q x| ≤ B_sj * (2 : Int) ^ FP_P) :
    (∀ t, r < t → t < q → -(2 ^ 125 : Int) ≤ x t ∧ x t < 2 ^ 125) ∧
    (∀ t, r < t → t < q →
      |∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r)| +
        |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1)) ∧
    |fpSj64 FP_P (fpSj MU a r q x)| < 2 ^ 189 ∧
    (-(2 ^ 125 : Int) ≤ fpLoFast FP_P (D (a + r)) rem (fpSj MU a r q x) ∧
      fpHiFast FP_P (D (a + r)) rem (fpSj MU a r q x) + 1 < 2 ^ 125) ∧
    (∀ xr : Int, fpLoFast FP_P (D (a + r)) rem (fpSj MU a r q x) ≤ xr →
      xr ≤ fpHiFast FP_P (D (a + r)) rem (fpSj MU a r q x) →
      Try128ArithBounds (fpSj MU a r q x) xr (D (a + r)) rem) := by
  have hP_split : (2 : Int) ^ FP_P = (2 : Int) ^ 64 * (2 : Int) ^ (FP_P - 64) := by
    rw [← pow_add, show 64 + (FP_P - 64) = FP_P by decide]
  have h2sh_pos : (0 : Int) < (2 : Int) ^ (FP_P - 64) := pow_pos (by decide) _
  have h264_pos : (0 : Int) < (2 : Int) ^ 64 := by decide
  have hDr_pos : 0 < D (a + r) := by have := hD_ge r hr; omega
  have hrad_lt : fpRad64Fast rem (D (a + r)) < (2 : Int) ^ 73 :=
    (fpFast_range_bounds (hD_ge r hr) hrem_p (lt_of_le_of_lt hrem_le hrem0_ratio)).2.2.2.2
  have hsj64_le : |fpSj64 FP_P (fpSj MU a r q x)| ≤ B_sj * (2 : Int) ^ 64 + 1 := by
    unfold fpSj64
    have hmul : |fpSj MU a r q x| ≤ (B_sj * (2 : Int) ^ 64) * (2 : Int) ^ (FP_P - 64) := by
      rw [mul_assoc, ← hP_split]; exact hsj_le
    have hab := abs_le.mp hmul
    have hhi : fpSj MU a r q x / (2 : Int) ^ (FP_P - 64) ≤ B_sj * (2 : Int) ^ 64 := by
      have := Int.ediv_le_ediv h2sh_pos hab.2
      rwa [Int.mul_ediv_cancel _ h2sh_pos.ne'] at this
    have hlo : -(B_sj * (2 : Int) ^ 64 + 1) ≤ fpSj MU a r q x / (2 : Int) ^ (FP_P - 64) := by
      have h1 : (-(B_sj * (2 : Int) ^ 64)) * (2 : Int) ^ (FP_P - 64) ≤ fpSj MU a r q x := by
        simpa [neg_mul] using hab.1
      have h2 := Int.ediv_le_ediv h2sh_pos h1
      rw [Int.mul_ediv_cancel _ h2sh_pos.ne'] at h2
      omega
    exact abs_le.mpr ⟨hlo, by omega⟩
  have hsj64_lt : |fpSj64 FP_P (fpSj MU a r q x)| < 2 ^ 189 := by
    have hbound : B_sj * (2 : Int) ^ 64 + 1 < 2 ^ 189 := by
      have h1 : ((2 : Int) ^ 68) * (2 : Int) ^ 64 + 1 < 2 ^ 189 := by decide
      have h2 : B_sj * (2 : Int) ^ 64 ≤ ((2 : Int) ^ 68) * (2 : Int) ^ 64 :=
        mul_le_mul_of_nonneg_right hB_sj_le h264_pos.le
      omega
    exact lt_of_le_of_lt hsj64_le hbound
  have hiv_bnd : -(2 ^ 69 - 1 : Int) ≤ fpLoFast FP_P (D (a + r)) rem (fpSj MU a r q x) ∧
      fpHiFast FP_P (D (a + r)) rem (fpSj MU a r q x) + 1 < 2 ^ 69 := by
    have hrad_512 : fpRad64Fast rem (D (a + r)) < 512 * (2 : Int) ^ 64 := by
      simpa only [show (512 : Int) * (2 : Int) ^ 64 = (2 : Int) ^ 73 by decide] using hrad_lt
    have htot : (B_sj + 514) * (2 : Int) ^ 64 < (2 ^ 69 - 2 : Int) * (2 : Int) ^ 64 := by
      have h1 : B_sj + 514 < 2 ^ 69 - 2 := by omega
      exact mul_lt_mul_of_pos_right h1 h264_pos
    have h2_64 : (2 : Int) ≤ (2 : Int) ^ 64 := by decide
    have hab64 := abs_le.mp hsj64_le
    unfold fpLoFast fpHiFast
    constructor
    · have hlo_num : (-(2 ^ 69 - 1 : Int)) * (2 : Int) ^ 64 ≤
          -fpSj64 FP_P (fpSj MU a r q x) - fpRad64Fast rem (D (a + r)) - 1 := by
        linarith only [hab64.2, hrad_512, htot, h2_64]
      have h := Int.ediv_le_ediv h264_pos hlo_num
      rwa [Int.mul_ediv_cancel _ h264_pos.ne'] at h
    · have hhi_num : -fpSj64 FP_P (fpSj MU a r q x) + fpRad64Fast rem (D (a + r)) <
          (2 ^ 69 - 1 : Int) * (2 : Int) ^ 64 := by
        linarith only [hab64.1, hrad_512, htot, h2_64]
      have h := (Int.ediv_lt_iff_lt_mul h264_pos).mpr hhi_num
      omega
  refine ⟨hx_fit, hsum_prod_fit, hsj64_lt,
    ⟨by have : (2 : Int) ^ 69 ≤ (2 : Int) ^ 125 := by decide
        omega,
     by have : (2 : Int) ^ 69 ≤ (2 : Int) ^ 125 := by decide
        omega⟩, fun xr hxr1 hxr2 => ?_⟩
  have hxr_abs : |xr| < (2 : Int) ^ 69 := abs_lt.mpr ⟨by linarith only [hiv_bnd.1, hxr1], by linarith only [hiv_bnd.2, hxr2]⟩
  have hsj_lt4165 : |fpSj MU a r q x| < (2 : Int) ^ 4165 := by
    have hB_lt : B_sj < (2 : Int) ^ 69 := by omega
    calc |fpSj MU a r q x| ≤ B_sj * (2 : Int) ^ FP_P := hsj_le
      _ < (2 : Int) ^ 69 * (2 : Int) ^ 4096 := mul_lt_mul_of_pos_right hB_lt (pow_pos (by decide) 4096)
      _ = (2 : Int) ^ 4165 := by rw [← pow_add]
  have hu_lt : |fpSj MU a r q x + xr * (2 : Int) ^ FP_P| < (2 : Int) ^ 4166 := by
    have h1 : |xr * (2 : Int) ^ FP_P| < (2 : Int) ^ 4165 := by
      rw [abs_mul, abs_of_pos (pow_pos (by decide : (0 : Int) < 2) FP_P)]
      calc |xr| * (2 : Int) ^ FP_P < (2 : Int) ^ 69 * (2 : Int) ^ 4096 :=
            mul_lt_mul_of_pos_right hxr_abs (pow_pos (by decide) 4096)
        _ = (2 : Int) ^ 4165 := by rw [← pow_add]
    have hsum : (2 : Int) ^ 4165 + (2 : Int) ^ 4165 = (2 : Int) ^ 4166 := by rw [← two_mul, ← pow_succ']
    exact (abs_add_le _ _).trans_lt ((add_lt_add hsj_lt4165 h1).trans_eq hsum)
  have hu2_lt : ((fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P <
      (2 : Int) ^ 4236 := by
    have hsq_lt : (fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P) <
        (2 : Int) ^ 8332 := by
      have hpow : ((2 : Int) ^ 4166) * ((2 : Int) ^ 4166) = (2 : Int) ^ 8332 := by rw [← pow_add]
      rw [← hpow]; exact mul_self_lt_of_abs_lt hu_lt
    have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
    exact (Int.ediv_lt_iff_lt_mul hdiv_pos).mpr (by
      have hpow : (2 : Int) ^ 4236 * (2 : Int) ^ FP_P = (2 : Int) ^ 8332 := by
        rw [← pow_add, show 4236 + FP_P = 8332 by decide]
      rw [hpow]; exact hsq_lt)
  have hterm_lt : fpTerm FP_P (D (a + r)) (fpSj MU a r q x) xr < (2 : Int) ^ 5688 := by
    unfold fpTerm
    have hDr_lt := hD_up_I r hr
    have hnn : 0 ≤ ((fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P :=
      Int.ediv_nonneg (mul_self_nonneg _) (pow_nonneg (by decide : (0 : Int) ≤ 2) _)
    have hprod_lt : (((fpSj MU a r q x + xr * (2 : Int) ^ FP_P) * (fpSj MU a r q x + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P) *
        D (a + r) < (2 : Int) ^ 9784 := by
      calc _ < (2 : Int) ^ 4236 * (2 : Int) ^ 5548 := mul_lt_mul'' hu2_lt hDr_lt hnn hDr_pos.le
        _ = (2 : Int) ^ 9784 := by rw [← pow_add]
    have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
    exact (Int.ediv_lt_iff_lt_mul hdiv_pos).mpr (by
      have hpow : (2 : Int) ^ 5688 * (2 : Int) ^ FP_P = (2 : Int) ^ 9784 := by
        rw [← pow_add, show 5688 + FP_P = 9784 by decide]
      rw [hpow]; exact hprod_lt)
  have hterm_nn : 0 ≤ fpTerm FP_P (D (a + r)) (fpSj MU a r q x) xr := fpTerm_nonneg hDr_pos
  have htb : fpTerm FP_P (D (a + r)) (fpSj MU a r q x) xr < (2 : Int) ^ (64 * FP_L_W - 1) :=
    lt_trans hterm_lt (int_pow2_lt (by decide))
  have hrb : rem < (2 : Int) ^ (64 * FP_L_W - 1) :=
    lt_trans (lt_of_le_of_lt hrem_le hrem0_lt) (int_pow2_lt (by decide))
  exact {
    hu_bnd := lt_trans hu_lt (int_pow2_lt (by decide))
    hu2_bnd := lt_trans hu2_lt (int_pow2_lt (by decide))
    hterm_bnd := htb
    hrem_lo := by linarith only [hrem_p, htb]
    hrem_hi := by linarith only [hrb, hterm_nn]
  }

-- =====================================================================
-- 5. Exact 20-Line Dual Suffix & Shift Bound via `dual_perturbation_identity`
-- =====================================================================

private theorem fwdSub_congr_prefix (L : Nat → Nat → ℝ) {u v : Nat → ℝ} {i : Nat}
    (h : ∀ j < i, u j = v j) : ∀ j < i, fwdSub L u j = fwdSub L v j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rw [fwdSub, fwdSub, h j hj]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    have hlj : l.val < j := Finset.mem_range.mp l.property
    rw [ih l.val hlj (by omega)]

private theorem dual_suffix_and_sj_bounds {MU : Nat → Nat → Int} {a q s : Nat} {z : Nat → Int} {R_cap : Nat}
    (hq2 : 2 ≤ q) (hq104 : q ≤ 104) (hsq : s ≤ q)
    (hR_cap : (q ≤ 32 ∧ R_cap = 107) ∨ (32 < q ∧ R_cap = 60))
    (hmu : ∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (502 / 1000 : ℝ) * (2 : ℝ) ^ FP_P)
    (hw : ∀ u, s ≤ u → u < q →
      |(z u : ℝ) + (fpSj (fpDualMUQ q MU a) 0 u q z : ℝ) / (2 : ℝ) ^ FP_P| ≤ ((R_cap + 1 : Nat) : ℝ)) :
    (∀ u, s ≤ u → u < q → (z u).natAbs ≤ 4500) ∧
    (0 < s → |(fpSj (fpDualMUQ q MU a) 0 (s - 1) q z : ℝ)| ≤ (4500 : ℝ) * (2 : ℝ) ^ FP_P) := by
  obtain ⟨P2I, hP2I_eq⟩ : ∃ v : Int, v = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have h2pI : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide) FP_P
  have hP_castR : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have h2P_pos : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2pI
  have hP_big : (104 : ℝ) * ((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1) ≤ 1 := by
    have hq_le : (q : ℝ) ≤ 104 := by exact_mod_cast hq104
    have hR_le : (((R_cap + 1 : Nat) : ℝ) + 1) ≤ 109 := by
      rcases hR_cap with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
    have hP_ge : (2 : ℝ) ^ 30 ≤ (P2I : ℝ) := by
      have hI : (2 : Int) ^ 30 ≤ P2I := by rw [hP2I_eq]; exact pow_le_pow_right₀ (by decide) (by decide)
      exact_mod_cast hI
    have heq : (104 : ℝ) * ((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1) =
        ((104 : ℝ) * (q : ℝ) * (((R_cap + 1 : Nat) : ℝ) + 1)) / (P2I : ℝ) := by ring
    rw [heq, div_le_one h2P_pos]
    have h1 : (104 : ℝ) * (q : ℝ) * (((R_cap + 1 : Nat) : ℝ) + 1) ≤ 104 * 104 * 109 := by nlinarith
    have h2 : (104 : ℝ) * 104 * 109 ≤ (2 : ℝ) ^ 30 := by norm_num
    linarith only [h1, h2, hP_ge]
  have hres0 : ∀ i < q, ∀ l < i,
      |(fpDualLInv MU a i l : ℝ) / (P2I : ℝ) + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
        ∑ t ∈ Finset.Ico (l + 1) i,
          ((fpDualLInv MU a i t : ℝ) / (P2I : ℝ)) * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ))| ≤
      (q : ℝ) / (P2I : ℝ) := fun i hi l hl => by
    rw [← hP_castR]; exact fpDualLInv_residual_q hi hl
  rw [hP_castR] at hmu hw
  let m : Nat := q - s
  let L_hat : Nat → Nat → ℝ := fun i j => if j < i then (fpDualLInv MU a i j : ℝ) / (P2I : ℝ) else 0
  let L : Nat → Nat → ℝ := fun i j => if j < i then (MU (a + i) (a + j) : ℝ) / (P2I : ℝ) else 0
  let u_vec : Nat → ℝ := fun i => (z (q - 1 - i) : ℝ)
  have hL_le : ∀ i < q, ∀ j < i, |L i j| ≤ 502 / 1000 := fun i hi j hj => by
    simp only [L, hj, ite_true, abs_div, abs_of_pos h2P_pos]
    rw [div_le_iff₀ h2P_pos]; simpa only [Int.cast_abs] using hmu i hi j hj
  have hres : ∀ i < q, ∀ l < i,
      |L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l| ≤ (q : ℝ) / (P2I : ℝ) := fun i hi l hl => by
    have heq : L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l =
        (fpDualLInv MU a i l : ℝ) / (P2I : ℝ) + (MU (a + i) (a + l) : ℝ) / (P2I : ℝ) +
        ∑ t ∈ Finset.Ico (l + 1) i, ((fpDualLInv MU a i t : ℝ) / (P2I : ℝ)) * ((MU (a + t) (a + l) : ℝ) / (P2I : ℝ)) := by
      simp only [L_hat, L, hl, ite_true]
      congr 1; refine Finset.sum_congr rfl fun t ht => ?_
      have h1 := (Finset.mem_Ico.mp ht).1; have h2 := (Finset.mem_Ico.mp ht).2
      simp only [h2, show l < t by omega, ite_true]
    rw [heq]; exact hres0 i hi l hl
  have hsj_eq_sum : ∀ i < q,
      (fpSj (fpDualMUQ q MU a) 0 (q - 1 - i) q z : ℝ) / (P2I : ℝ) =
      ∑ j ∈ Finset.range i, L_hat i j * u_vec j := fun i hi => by
    unfold fpSj; rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_bij (fun t _ => q - 1 - t) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Ico] at ht; exact Finset.mem_range.mpr (by omega)
    · intro t1 ht1 t2 ht2 h; rw [Finset.mem_Ico] at ht1 ht2; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨q - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; rw [Finset.mem_Ico] at ht
      simp only [L_hat, u_vec, fpDualMUQ, zero_add, show q - 1 - t < i by omega, ite_true,
        show q - 1 - (q - 1 - i) = i by omega, show q - 1 - (q - 1 - t) = t by omega, Int.cast_mul]
      ring
  have hfwd_le : ∀ i < m, |fwdSub L u_vec i| ≤ ((R_cap + 1 : Nat) : ℝ) + 1 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro him
      have hiq : i < q := by omega
      have hpid := dual_perturbation_identity L_hat L u_vec i
      have hwap : |u_vec i + ∑ j ∈ Finset.range i, L_hat i j * u_vec j| ≤ ((R_cap + 1 : Nat) : ℝ) := by
        rw [← hsj_eq_sum i hiq]; exact hw (q - 1 - i) (by omega) (by omega)
      have herr : |∑ l ∈ Finset.range i,
          (L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l) * fwdSub L u_vec l| ≤ 1 := by
        calc _ ≤ ∑ l ∈ Finset.range i,
              |L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l| * |fwdSub L u_vec l| := by
              exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => abs_mul _ _))
          _ ≤ ∑ _l ∈ Finset.range i, (((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun l hl => ?_
              have hli := Finset.mem_range.mp hl
              exact mul_le_mul (hres i hiq l hli) (ih l hli (by omega)) (abs_nonneg _) (by positivity)
          _ = (i : ℝ) * (((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ 104 * ((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1) := by
              have hi104 : (i : ℝ) ≤ 104 := by exact_mod_cast (by omega : i ≤ 104)
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hi104 (by positivity)
          _ ≤ 1 := hP_big
      have hdiff : |fwdSub L u_vec i| ≤ |u_vec i + ∑ j ∈ Finset.range i, L_hat i j * u_vec j| +
          |(u_vec i + ∑ j ∈ Finset.range i, L_hat i j * u_vec j) - fwdSub L u_vec i| := by
        have hrew : fwdSub L u_vec i = (u_vec i + ∑ j ∈ Finset.range i, L_hat i j * u_vec j) +
            (-((u_vec i + ∑ j ∈ Finset.range i, L_hat i j * u_vec j) - fwdSub L u_vec i)) := by ring
        conv_lhs => rw [hrew]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      rw [hpid] at hdiff; linarith only [hdiff, hwap, herr]
  have hsum_L_le : ∀ i < q, i ≤ m →
      |∑ l ∈ Finset.range i, L i l * fwdSub L u_vec l| ≤
        (502 / 1000 : ℝ) * (i : ℝ) * (((R_cap + 1 : Nat) : ℝ) + 1) := fun i hiq him => by
    calc _ ≤ ∑ l ∈ Finset.range i, |L i l| * |fwdSub L u_vec l| := by
          exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => abs_mul _ _))
      _ ≤ ∑ _l ∈ Finset.range i, ((502 / 1000 : ℝ) * (((R_cap + 1 : Nat) : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hli := Finset.mem_range.mp hl
          exact mul_le_mul (hL_le i hiq l hli) (hfwd_le l (by omega)) (abs_nonneg _) (by norm_num)
      _ = (i : ℝ) * ((502 / 1000 : ℝ) * (((R_cap + 1 : Nat) : ℝ) + 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (502 / 1000 : ℝ) * (i : ℝ) * (((R_cap + 1 : Nat) : ℝ) + 1) := by ring
  have hcap_4500 : ∀ i : Nat, i ≤ q - 1 →
      (((R_cap + 1 : Nat) : ℝ) + 1) + (502 / 1000 : ℝ) * (i : ℝ) * (((R_cap + 1 : Nat) : ℝ) + 1) ≤ 4500 := fun i hi => by
    rcases hR_cap with ⟨hq32, rfl⟩ | ⟨_, rfl⟩
    · have hi31 : (i : ℝ) ≤ 31 := by exact_mod_cast (by omega : i ≤ 31)
      norm_num; nlinarith only [hi31]
    · have hi103 : (i : ℝ) ≤ 103 := by exact_mod_cast (by omega : i ≤ 103)
      norm_num; nlinarith only [hi103]
  constructor
  · intro u hu1 hu2
    set i := q - 1 - u
    have him : i < m := by omega
    have hu_eq : u_vec i = fwdSub L u_vec i + ∑ l ∈ Finset.range i, L i l * fwdSub L u_vec l :=
      (fwdSub_spec L u_vec i).symm
    have habs : |u_vec i| ≤ 4500 := by
      rw [hu_eq]
      exact (abs_add_le _ _).trans ((add_le_add (hfwd_le i him) (hsum_L_le i (by omega) (by omega))).trans (hcap_4500 i (by omega)))
    have hzu : |(z u : ℝ)| ≤ 4500 := by simpa only [u_vec, show q - 1 - i = u by omega] using habs
    have hI : ((z u).natAbs : ℝ) ≤ (4500 : Nat) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; simpa using hzu
    exact Nat.cast_le.mp hI
  · intro hs_pos
    set i := q - 1 - (s - 1)
    have him : i = m := by omega
    have hiq : i < q := by omega
    let u' : Nat → ℝ := fun j => if j < i then u_vec j else 0
    have hfwd' : ∀ j < i, fwdSub L u' j = fwdSub L u_vec j :=
      fwdSub_congr_prefix L (fun j hj => by simp [u', hj])
    have hfwd_i : fwdSub L u' i = -(∑ l ∈ Finset.range i, L i l * fwdSub L u_vec l) := by
      rw [fwdSub, Finset.sum_attach (Finset.range i) (fun l => L i l * fwdSub L u' l)]
      simp only [u', lt_irrefl, ite_false, zero_sub]
      congr 1; refine Finset.sum_congr rfl fun l hl => by rw [hfwd' l (Finset.mem_range.mp hl)]
    have hpid := dual_perturbation_identity L_hat L u' i
    have hsum_u' : u' i + ∑ j ∈ Finset.range i, L_hat i j * u' j =
        (fpSj (fpDualMUQ q MU a) 0 (s - 1) q z : ℝ) / (P2I : ℝ) := by
      have h1 : q - 1 - i = s - 1 := by omega
      rw [← h1, hsj_eq_sum i hiq]
      simp only [u', lt_irrefl, ite_false, zero_add]
      refine Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
    rw [hsum_u', hfwd_i] at hpid
    have herr' : |∑ l ∈ Finset.range i,
        (L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l) * fwdSub L u' l| ≤ 1 := by
      calc _ ≤ ∑ l ∈ Finset.range i,
            |L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l| * |fwdSub L u' l| := by
            exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => abs_mul _ _))
        _ ≤ ∑ _l ∈ Finset.range i, (((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hli := Finset.mem_range.mp hl
            rw [hfwd' l hli]
            exact mul_le_mul (hres i hiq l hli) (hfwd_le l (by omega)) (abs_nonneg _) (by positivity)
        _ = (i : ℝ) * (((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ 104 * ((q : ℝ) / (P2I : ℝ)) * (((R_cap + 1 : Nat) : ℝ) + 1) := by
            have hi104 : (i : ℝ) ≤ 104 := by exact_mod_cast (by omega : i ≤ 104)
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hi104 (by positivity)
        _ ≤ 1 := hP_big
    have hdiv_le : |(fpSj (fpDualMUQ q MU a) 0 (s - 1) q z : ℝ) / (P2I : ℝ)| ≤ 4500 := by
      have heq : (fpSj (fpDualMUQ q MU a) 0 (s - 1) q z : ℝ) / (P2I : ℝ) =
          -(∑ l ∈ Finset.range i, L i l * fwdSub L u_vec l) +
          ∑ l ∈ Finset.range i, (L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l) * fwdSub L u' l := by
        linarith only [hpid]
      rw [heq]
      have htri := abs_add_le (-(∑ l ∈ Finset.range i, L i l * fwdSub L u_vec l))
        (∑ l ∈ Finset.range i, (L_hat i l + L i l + ∑ t ∈ Finset.Ico (l + 1) i, L_hat i t * L t l) * fwdSub L u' l)
      rw [abs_neg] at htri
      have hL := hsum_L_le i hiq (by omega)
      have hcap := hcap_4500 i (by omega)
      have hRnn : (0 : ℝ) ≤ ((R_cap + 1 : Nat) : ℝ) := Nat.cast_nonneg _
      linarith only [htri, hL, herr', hcap, hRnn]
    rw [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos] at hdiv_le
    rwa [hP_castR]

-- =====================================================================
-- 6. Runtime-`q` Primal & Dual `FPEnumArithOk`, `DualSetupArithOk`, & Precision
-- =====================================================================

private theorem fpRho_e0_eq {MU : Nat → Nat → Int} {D : Nat → Int} {a q : Nat} (hq1 : 1 ≤ q) :
    fpRho FP_P MU D a q (fun t => if t = 0 then 1 else 0) = D a := by
  let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
  have h2P_ne : (2 : Int) ^ FP_P ≠ 0 := (pow_pos (by decide : (0 : Int) < 2) FP_P).ne'
  unfold fpRho fpTailRho
  rw [Nat.Ico_zero_eq_range, Finset.sum_eq_single 0]
  · have hsj0 : fpSj MU a 0 q e0 = 0 := by
      unfold fpSj
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht1 := (Finset.mem_Ico.mp ht).1
      simp only [e0, show t ≠ 0 by omega, ite_false, zero_mul]
    simp only [Nat.add_zero, hsj0, fpTerm, e0, ite_true, one_mul, zero_add]
    rw [Int.mul_ediv_cancel_left _ h2P_ne, Int.mul_ediv_cancel_left _ h2P_ne]
  · intro r _ hne
    have hsjr : fpSj MU a r q e0 = 0 := by
      unfold fpSj
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht1 := (Finset.mem_Ico.mp ht).1
      simp only [e0, show t ≠ 0 by omega, ite_false, zero_mul]
    simp [fpTerm, hsjr, e0, hne]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private theorem rowSqQ_le_of_rowMax {k : Nat} {R : Fin k → Fin k → Int} {M : Nat}
    (hkN : k ≤ 1024) {r : Nat} (hr : r < k) (hm : rowMax k (fromFinRow k R) r ≤ M) :
    rowSqQ R r hr ≤ (1024 : ℚ) * (M : ℚ) ^ 2 := by
  rw [rowSqQ_eq_sum]
  have hsum : ∑ c : Fin k, (R ⟨r, hr⟩ c : ℚ) ^ 2 ≤ ∑ _c : Fin k, (M : ℚ) ^ 2 := by
    refine Finset.sum_le_sum fun c _ => ?_
    have h1 : (fromFinRow k R r c.val).natAbs ≤ M := (natAbs_le_rowMax c.isLt).trans hm
    simp only [fromFinRow, hr, c.isLt, and_self, dite_true] at h1
    have h2 : |(R ⟨r, hr⟩ c : ℚ)| ≤ (M : ℚ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h1
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hkQ : (k : ℚ) ≤ 1024 := by exact_mod_cast hkN
  exact hsum.trans (mul_le_mul_of_nonneg_right hkQ (by positivity))

private theorem gsRatio_to_gsSqQ_le {k i j R_cap : Nat} {R : Fin k → Fin k → Int}
    (hi : i < k) (hj : j < k) (hdet : (Matrix.of R).det ≠ 0) (hRpos : 0 < R_cap)
    (hg : (1 / ((R_cap : ℝ) ^ 2)) ≤ gsSqR R j / gsSqR R i) :
    gsSqQ R i hi ≤ (R_cap : ℚ) ^ 2 * gsSqQ R j hj := by
  have hgR : (((1 : ℚ) / (R_cap : ℚ) ^ 2 : ℚ) : ℝ) ≤ ((gsSqQ R j hj / gsSqQ R i hi : ℚ) : ℝ) := by
    rw [gsSqR_eq R hj, gsSqR_eq R hi] at hg
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast] using hg
  have hgQ : (1 : ℚ) / (R_cap : ℚ) ^ 2 ≤ gsSqQ R j hj / gsSqQ R i hi := Rat.cast_le.mp hgR
  have hgi := (bStar_props R hdet i hi).2.1
  have hR_posQ : (0 : ℚ) < (R_cap : ℚ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hR_posQ hgi] at hgQ
  linarith only [hgQ]

private theorem mkPrimalEnumArith1024 {k a q : Nat} {R B0 : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q) (haq : a + q ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 103)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + j) / gsSqR R a) :
    FPEnum128ArithOk MU D a (a + q) ∧
    fpRTop FP_P D a q ≤ (1001002 / 1000000 : ℝ) * (D a : ℝ) ∧
    1000 * fpRem0 (D a) < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    (∀ (x : Nat → Int), fpRho FP_P MU D a q x < fpRem0 (D a) →
      (∀ t < q, |(x t : ℚ)| < (2 : ℚ) ^ 67) ∧ ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 68) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hq104 : q ≤ 104 := by have h := hqK; unfold FP_MAX_Q at h; omega
  have hsub : a + q - a = q := by omega
  have hb := lll_bounds1024 (by omega) hkN hdet0 hrows0 hlat inv
  have hD_pos : ∀ j < q, 0 < D (a + j) := fun j hj => (hb.2.2.2.2.2 (a + j) (by omega)).1
  have hD_ge : ∀ j < q, (2 : Int) ^ 64 ≤ D (a + j) := fun j hj => by
    have hlo := (hb.2.2.2.2.2 (a + j) (by omega)).2.1
    have h64 : ((2 : Int) ^ 64 : ℚ) < (D (a + j) : ℚ) := by
      simpa only [Int.cast_pow, Int.cast_ofNat] using (q_pow2_lt (by decide : 64 < 3650)).trans hlo
    exact (Int.cast_lt.mp h64).le
  have hDa_lo : (2 : ℚ) ^ 3650 < (D a : ℚ) := (hb.2.2.2.2.2 a (by omega)).2.1
  have hD_up : ∀ j < q, (D (a + j) : ℚ) < (2 : ℚ) ^ 5548 := fun j hj =>
    (hb.2.2.2.2.2 (a + j) (by omega)).2.2.trans (q_pow2_lt (by decide : 5096 < 5548))
  have hD_up_I : ∀ j < q, D (a + j) < (2 : Int) ^ 5548 := fun j hj => int_lt_pow2_of_rat_lt (hD_up j hj)
  let R_cap : Nat := if q ≤ 32 then 107 else 60
  have hR_cap : R_cap = 107 ∨ R_cap = 60 := by dsimp only [R_cap]; split_ifs <;> simp
  have hgs_ratioQ : ∀ j (hj : j < q), gsSqQ R a (by omega) ≤ (R_cap : ℚ) ^ 2 * gsSqQ R (a + j) (by omega) := fun j hj => by
    refine gsRatio_to_gsSqQ_le (by omega) (by omega) inv.hdet (by rcases hR_cap with h | h <;> omega) ?_
    have hg := hgslo j hj
    dsimp only [R_cap]; unfold gsLoBound at hg
    split_ifs at hg ⊢ <;> simpa only [Nat.cast_ofNat] using hg
  have hratio : ∀ j < q, (D a : ℚ) / (D (a + j) : ℚ) ≤ (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2 := fun j hj => by
    have hDj_Q : (0 : ℚ) < (D (a + j) : ℚ) := by exact_mod_cast hD_pos j hj
    rw [div_le_iff₀ hDj_Q]
    have h0 := (hb.2.2.2.2.1 a (by omega)).2
    have hj_lo := (hb.2.2.2.2.1 (a + j) (by omega)).1
    have h0' : (D a : ℚ) ≤ (10000001 / 10000000 : ℚ) * gsSqQ R a (by omega) * (2 : ℚ) ^ FP_P := by
      have := mul_le_mul_of_nonneg_right h0 h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
    have hj' : (9999999 / 10000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P ≤ (D (a + j) : ℚ) := by
      have := mul_le_mul_of_nonneg_right hj_lo h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
    have hgs := hgs_ratioQ j hj
    have hcoef : (10000001 / 10000000 : ℚ) ≤ (1000001 / 999999 : ℚ) * (9999999 / 10000000 : ℚ) := by norm_num
    have hmul : (10000001 / 10000000 : ℚ) * gsSqQ R a (by omega) ≤
        ((1000001 / 999999 : ℚ) * (9999999 / 10000000 : ℚ)) * ((R_cap : ℚ) ^ 2 * gsSqQ R (a + j) (by omega)) :=
      mul_le_mul hcoef hgs (bStar_props R inv.hdet a (by omega)).2.1.le (by positivity)
    calc (D a : ℚ) ≤ (10000001 / 10000000 : ℚ) * gsSqQ R a (by omega) * (2 : ℚ) ^ FP_P := h0'
      _ ≤ ((1000001 / 999999 : ℚ) * (9999999 / 10000000 : ℚ)) * ((R_cap : ℚ) ^ 2 * gsSqQ R (a + j) (by omega)) * (2 : ℚ) ^ FP_P :=
          mul_le_mul_of_nonneg_right hmul h2P_pos.le
      _ = (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2 * ((9999999 / 10000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P) := by ring
      _ ≤ (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2 * (D (a + j) : ℚ) :=
          mul_le_mul_of_nonneg_left hj' (by positivity)
  have hrt := block104_rtop_and_ratio (R_cap := R_cap) (by omega) hq104 hR_cap hD_pos hDa_lo hD_up hratio
  have hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 5549 := by
    have h1 : (fpRem0 (D a) : ℚ) ≤ (1001 / 1000 : ℚ) * (D a : ℚ) + 1 := by
      unfold fpRem0
      have hdiv : (((1001 * D a) / 1000 : Int) : ℚ) * 1000 ≤ (1001 * D a : Int) := by
        exact_mod_cast Int.ediv_mul_le (1001 * D a) (by norm_num : (1000 : Int) ≠ 0)
      push_cast at hdiv ⊢; linarith only [hdiv]
    have h2 : (D a : ℚ) < (2 : ℚ) ^ 5548 := by simpa only [Nat.add_zero] using hD_up 0 (by omega)
    have h3 : (1001 / 1000 : ℚ) * (D a : ℚ) + 1 < (2 : ℚ) ^ 5549 := by
      have h1_lt : (1 : ℚ) < (1 / 2 : ℚ) * (2 : ℚ) ^ 5548 := by
        have h2lt : (2 : ℚ) < (2 : ℚ) ^ 5548 := by simpa only [pow_one] using q_pow2_lt (by decide : 1 < 5548)
        simpa only [show (1 / 2 : ℚ) * 2 = 1 by norm_num] using mul_lt_mul_of_pos_left h2lt (by norm_num : (0 : ℚ) < 1 / 2)
      have h2' := mul_lt_mul_of_pos_left h2 (by norm_num : (0 : ℚ) < 1001 / 1000)
      have h3' : (1001 / 1000 : ℚ) * (2 : ℚ) ^ 5548 + (1 / 2 : ℚ) * (2 : ℚ) ^ 5548 < 2 * (2 : ℚ) ^ 5548 := by
        rw [← add_mul]; exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      rw [show (5549 : Nat) = 1 + 5548 by decide, pow_add, pow_one]
      exact (add_lt_add h2' h1_lt).trans h3'
    exact int_lt_pow2_of_rat_lt (h1.trans_lt h3)
  have hsuf_bnd : ∀ (s : Nat) (x : Nat → Int), s ≤ q → fpTailRho FP_P MU D a s q x < fpRem0 (D a) →
      (∀ t, s ≤ t → t < q → |(x t : ℚ)| < (2 : ℚ) ^ 67) ∧
      (∑ t ∈ Finset.Ico s q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 68) ∧
      ((502 / 1000 : ℚ) * ∑ t ∈ Finset.Ico s q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 68 ∨ s = 0) := by
    intro s x hsq htail
    have hu_suf : ∀ u, s ≤ u → u < q → |(x u : ℚ) + (fpSj MU a u q x : ℚ) / (2 : ℚ) ^ FP_P| ≤ ((R_cap + 1 : Nat) : ℚ) := fun u hu1 hu2 => by
      have hDu_pos := hD_pos u hu2
      have hDu_Q : (0 : ℚ) < (D (a + u) : ℚ) := by exact_mod_cast hDu_pos
      have hterm_le : fpTerm FP_P (D (a + u)) (fpSj MU a u q x) (x u) ≤ fpTailRho FP_P MU D a s q x :=
        Finset.single_le_sum (fun j hj => fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2)) (Finset.mem_Ico.mpr ⟨hu1, hu2⟩)
      have hterm_lt : (fpTerm FP_P (D (a + u)) (fpSj MU a u q x) (x u) : ℚ) < (fpRem0 (D a) : ℚ) := by
        exact_mod_cast lt_of_le_of_lt hterm_le htail
      have htb := (fpTerm_div_bounds (P := FP_P) (sj := fpSj MU a u q x) (xr := x u) hDu_pos).1
      set P2 : ℚ := (2 : ℚ) ^ FP_P
      have h1 : ((x u : ℚ) + (fpSj MU a u q x : ℚ) / P2) ^ 2 * ((D (a + u) : ℚ) / P2) <
          ((fpRem0 (D a) : ℚ) + (D (a + u) : ℚ) / P2 + 1) / P2 := by
        have hlt := div_lt_div_of_pos_right hterm_lt h2P_pos
        have hsp : ((fpRem0 (D a) : ℚ) + (D (a + u) : ℚ) / P2 + 1) / P2 =
            (fpRem0 (D a) : ℚ) / P2 + ((D (a + u) : ℚ) / P2 + 1) / P2 := by ring
        linarith only [htb, hlt, hsp]
      have h2 : ((x u : ℚ) + (fpSj MU a u q x : ℚ) / P2) ^ 2 * (D (a + u) : ℚ) <
          (fpRem0 (D a) : ℚ) + (D (a + u) : ℚ) / P2 + 1 := by
        have hmul := mul_lt_mul_of_pos_right h1 h2P_pos
        rw [mul_assoc, div_mul_cancel₀ _ h2P_pos.ne', div_mul_cancel₀ _ h2P_pos.ne'] at hmul; exact hmul
      have hsq' : |(x u : ℚ) + (fpSj MU a u q x : ℚ) / P2| ^ 2 ≤ ((R_cap + 1 : Nat) : ℚ) ^ 2 := by
        rw [sq_abs]; exact ((le_div_iff₀ hDu_Q).mpr h2.le).trans (hrt.2.2.2 u hu2)
      nlinarith only [hsq', abs_nonneg ((x u : ℚ) + (fpSj MU a u q x : ℚ) / P2),
        show (0 : ℚ) ≤ ((R_cap + 1 : Nat) : ℚ) by positivity]
    let q' := q - s
    let x' : Nat → Int := fun i => x (s + i)
    let m' : Nat → Nat → ℚ := fun t i => (MU (a + (s + t)) (a + (s + i)) : ℚ) / (2 : ℚ) ^ FP_P
    have htri := fp_tri_x_bound (q := q') (x := x') (m := m') (U := ((R_cap + 1 : Nat) : ℚ)) (by positivity)
      (fun t i hti htq => fp_mu_abs_le inv (by omega) (by omega))
      (fun i hi => by
        have hu := hu_suf (s + i) (by omega) (by omega)
        have hsum_eq : (fpSj MU a (s + i) q x : ℚ) / (2 : ℚ) ^ FP_P =
            ∑ t ∈ Finset.Ico (i + 1) q', (x' t : ℚ) * m' t i := by
          unfold fpSj; rw [Int.cast_sum, Finset.sum_div]
          refine Finset.sum_bij (fun u _ => u - s) ?_ ?_ ?_ ?_
          · intro u hu; rw [Finset.mem_Ico] at hu ⊢; omega
          · intro u1 hu1 u2 hu2 heq; rw [Finset.mem_Ico] at hu1 hu2; omega
          · intro t ht; rw [Finset.mem_Ico] at ht
            exact ⟨s + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro u hu; rw [Finset.mem_Ico] at hu
            simp only [x', m', show s + (u - s) = u by omega, Int.cast_mul, mul_div_assoc]
        simpa only [x', hsum_eq] using hu)
    have hsum_eq' : ∑ t ∈ Finset.Ico s q, |(x t : ℚ)| = ∑ i ∈ Finset.Ico 0 q', |(x' i : ℚ)| := by
      refine Finset.sum_bij (fun u _ => u - s) ?_ ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_Ico] at hu ⊢; omega
      · intro u1 hu1 u2 hu2 heq; rw [Finset.mem_Ico] at hu1 hu2; omega
      · intro i hi; rw [Finset.mem_Ico] at hi; exact ⟨s + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u hu; rw [Finset.mem_Ico] at hu; simp only [x', show s + (u - s) = u by omega]
    have hgeom := htri.2 0 (Nat.zero_le _)
    rw [Nat.sub_zero, ← hsum_eq'] at hgeom
    refine ⟨fun t ht1 ht2 => ?_, ?_, ?_⟩
    · have h1 := htri.1 (t - s) (by omega)
      simp only [x', show s + (t - s) = t by omega] at h1
      by_cases hq32 : q ≤ 32
      · have hRc : R_cap = 107 := by dsimp only [R_cap]; rw [ite_eq_left hq32]
        rw [hRc] at h1
        have h2 := pow_1502_31_le (r := q' - 1 - (t - s)) (by omega)
        exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans_lt (by norm_num)
      · have hRc : R_cap = 60 := by dsimp only [R_cap]; rw [ite_eq_right hq32]
        rw [hRc] at h1
        have h2 := pow_1502_103_le (r := q' - 1 - (t - s)) (by omega)
        exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans_lt (by norm_num)
    · by_cases hq32 : q ≤ 32
      · have hRc : R_cap = 107 := by dsimp only [R_cap]; rw [ite_eq_left hq32]
        rw [hRc] at hgeom
        have h2 : (1502 / 1000 : ℚ) ^ q' ≤ (1502 / 1000 : ℚ) * 300000 := by
          cases hq' : q' with
          | zero => norm_num
          | succ m => rw [pow_succ']; exact mul_le_mul_of_nonneg_left (pow_1502_31_le (by omega)) (by norm_num)
        exact hgeom.trans (by linarith only [h2])
      · have hRc : R_cap = 60 := by dsimp only [R_cap]; rw [ite_eq_right hq32]
        rw [hRc] at hgeom
        have h2 : (1502 / 1000 : ℚ) ^ q' ≤ (1502 / 1000 : ℚ) * 1580000000000000000 := by
          cases hq' : q' with
          | zero => norm_num
          | succ m => rw [pow_succ']; exact mul_le_mul_of_nonneg_left (pow_1502_103_le (by omega)) (by norm_num)
        exact hgeom.trans (by linarith only [h2])
    · by_cases hs0 : s = 0
      · exact Or.inr hs0
      · left
        have hmul : (502 / 1000 : ℚ) * ∑ t ∈ Finset.Ico s q, |(x t : ℚ)| ≤
            ((R_cap + 1 : Nat) : ℚ) * ((1502 / 1000 : ℚ) ^ q' - 1) := by
          have h := mul_le_mul_of_nonneg_left hgeom (by norm_num : (0 : ℚ) ≤ 502 / 1000)
          rwa [mul_div_cancel₀ _ (by norm_num : (502 / 1000 : ℚ) ≠ 0)] at h
        by_cases hq32 : q ≤ 32
        · have hRc : R_cap = 107 := by dsimp only [R_cap]; rw [ite_eq_left hq32]
          rw [hRc] at hmul
          have h2 := pow_1502_31_le (r := q') (by omega)
          linarith only [hmul, h2]
        · have hRc : R_cap = 60 := by dsimp only [R_cap]; rw [ite_eq_right hq32]
          rw [hRc] at hmul
          have h2 := pow_1502_103_le (r := q') (by omega)
          linarith only [hmul, h2]
  have h1000_rem0 : 1000 * fpRem0 (D a) < (2 : Int) ^ (64 * FP_L_W - 1) := by
    calc 1000 * fpRem0 (D a) < 1024 * (2 : Int) ^ 5549 := by
          have hpos : 0 < fpRem0 (D a) := lt_trans (hD_pos 0 (by omega)) (fpRem0_gt (hD_pos 0 (by omega)))
          exact lt_trans (by linarith only [hpos]) (mul_lt_mul_of_pos_left hrem0_lt (by decide))
      _ = (2 : Int) ^ 5559 := by rw [show (1024 : Int) = (2 : Int) ^ 10 by decide, ← pow_add]
      _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
  refine ⟨{
    hq_pos := by omega
    hq_le := by unfold FP_MAX_Q at hqK ⊢; omega
    hD_ge := fun r hr => hD_ge r (by omega)
    hD_lt := fun r hr => lt_trans (hD_up_I r (by omega)) (int_pow2_lt (by decide))
    hDa_mul1001_lt := by
      have h1 : D a < (2 : Int) ^ 5548 := by simpa only [Nat.add_zero] using hD_up_I 0 (by omega)
      have h0 : 0 < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
      calc 1001 * D a < 1024 * D a := by linarith only [h0]
        _ < 1024 * (2 : Int) ^ 5548 := mul_lt_mul_of_pos_left h1 (by decide)
        _ = (2 : Int) ^ 5558 := by rw [show (1024 : Int) = (2 : Int) ^ 10 by decide, ← pow_add]
        _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
    hrem0_lt := lt_trans hrem0_lt (int_pow2_lt (by decide))
    hrem0_ratio := fun r hr => hrt.2.2.1 r (by omega)
    htail_ok := fun r hr x rem hrem_p hrem_eq => by
      rw [hsub] at hrem_eq ⊢
      have htail_nn : 0 ≤ fpTailRho FP_P MU D a (r + 1) q x :=
        Finset.sum_nonneg fun j hj => fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2)
      have hrem_le_rem0 : rem ≤ fpRem0 (D a) := by linarith only [hrem_eq, htail_nn]
      have htail_lt : fpTailRho FP_P MU D a (r + 1) q x < fpRem0 (D a) := by linarith only [hrem_p, hrem_eq]
      have hs := hsuf_bnd (r + 1) x (by omega) htail_lt
      have hsj_Q : (502 / 1000 : ℚ) * ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 68 :=
        hs.2.2.resolve_right (by omega)
      have hmu_le : ∀ u, r < u → u < q → |(MU (a + u) (a + r) : ℚ)| ≤ (502 / 1000 : ℚ) * (2 : ℚ) ^ FP_P := fun u hu1 hu2 => by
        have h1 := fp_mu_abs_le inv (show a + u < k by omega) (show a + r < a + u by omega)
        rwa [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos] at h1
      have hmu_le1 : ∀ u, r < u → u < q → |(MU (a + u) (a + r) : ℚ)| ≤ (2 : ℚ) ^ FP_P := fun u hu1 hu2 =>
        (hmu_le u hu1 hu2).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (by norm_num : (502 / 1000 : ℚ) ≤ 1) h2P_pos.le)
      have hsj_le : |fpSj MU a r q x| ≤ (2 : Int) ^ 68 * (2 : Int) ^ FP_P := by
        have hQ : |(fpSj MU a r q x : ℚ)| ≤ (2 : ℚ) ^ 68 * (2 : ℚ) ^ FP_P := by
          unfold fpSj; push_cast
          calc |∑ t ∈ Finset.Ico (r + 1) q, (x t : ℚ) * (MU (a + t) (a + r) : ℚ)|
              ≤ ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| * |(MU (a + t) (a + r) : ℚ)| :=
                (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun t _ => abs_mul _ _))
            _ ≤ ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| * ((502 / 1000 : ℚ) * (2 : ℚ) ^ FP_P) :=
                Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
                  (hmu_le t (by have := (Finset.mem_Ico.mp ht).1; omega) (Finset.mem_Ico.mp ht).2) (abs_nonneg _)
            _ = ((502 / 1000 : ℚ) * ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)|) * (2 : ℚ) ^ FP_P := by
                rw [← Finset.sum_mul]; ring
            _ ≤ (2 : ℚ) ^ 68 * (2 : ℚ) ^ FP_P := mul_le_mul_of_nonneg_right hsj_Q h2P_pos.le
        exact_mod_cast hQ
      have hx_fit : ∀ t, r < t → t < q → -(2 ^ 125 : Int) ≤ x t ∧ x t < 2 ^ 125 := fun t ht1 ht2 => by
        have hlt := int_abs_lt_pow2_of_rat_lt (hs.1 t (by omega) ht2)
        have h67 : (2 : Int) ^ 67 ≤ (2 : Int) ^ 125 := by decide
        have hab := abs_lt.mp (lt_of_lt_of_le hlt h67)
        exact ⟨hab.1.le, hab.2⟩
      have hterm_le4163 : ∀ u, r < u → u < q → |(x u : ℚ)| * |(MU (a + u) (a + r) : ℚ)| ≤ (2 : ℚ) ^ 4163 := fun u hu1 hu2 => by
        calc |(x u : ℚ)| * |(MU (a + u) (a + r) : ℚ)|
            ≤ (2 : ℚ) ^ 67 * (2 : ℚ) ^ FP_P := mul_le_mul (hs.1 u (by omega) hu2).le (hmu_le1 u hu1 hu2) (abs_nonneg _) (by positivity)
          _ = (2 : ℚ) ^ 4163 := by rw [← pow_add]; rfl
      have hsum_prod_fit : ∀ t, r < t → t < q →
          |∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r)| +
            |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1) := fun t ht1 ht2 => by
        have hQ : |((∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r) : Int) : ℚ)| +
            |(x t : ℚ)| * |(MU (a + t) (a + r) : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
          have hsumQ : |((∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r) : Int) : ℚ)| ≤ (2 : ℚ) ^ 4170 := by
            rw [Int.cast_sum]
            calc |∑ u ∈ Finset.Ico (r + 1) t, ((x u * MU (a + u) (a + r) : Int) : ℚ)|
                ≤ ∑ u ∈ Finset.Ico (r + 1) t, |(x u : ℚ)| * |(MU (a + u) (a + r) : ℚ)| :=
                  (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun u _ => by rw [Int.cast_mul, abs_mul]))
              _ ≤ ∑ _u ∈ Finset.Ico (r + 1) t, (2 : ℚ) ^ 4163 :=
                  Finset.sum_le_sum fun u hu => hterm_le4163 u (by have := (Finset.mem_Ico.mp hu).1; omega) (by have := (Finset.mem_Ico.mp hu).2; omega)
              _ = ((Finset.Ico (r + 1) t).card : ℚ) * (2 : ℚ) ^ 4163 := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 4163 :=
                  mul_le_mul_of_nonneg_right (by rw [Nat.card_Ico]; exact_mod_cast (by omega : t - (r + 1) ≤ 2 ^ 7)) (by positivity)
              _ = (2 : ℚ) ^ 4170 := by rw [← pow_add]
          have htQ : |(x t : ℚ)| * |(MU (a + t) (a + r) : ℚ)| ≤ (2 : ℚ) ^ 4170 :=
            (hterm_le4163 t ht1 ht2).trans (q_pow2_le (by decide))
          have hadd : (2 : ℚ) ^ 4170 + (2 : ℚ) ^ 4170 = (2 : ℚ) ^ 4171 := by rw [← two_mul, ← pow_succ']
          exact ((add_le_add hsumQ htQ).trans_eq hadd).trans_lt (q_pow2_lt (by decide))
        have hI : (((|∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r)| + |x t| * |MU (a + t) (a + r)| : Int) : ℚ)) <
            (((2 : Int) ^ (64 * FP_L_W - 1) : Int) : ℚ) := by
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_abs, Int.cast_pow, Int.cast_ofNat] using hQ
        exact Int.cast_lt.mp hI
      exact block104_tail_try_ok (B_sj := (2 : Int) ^ 68) (by omega)
        (by decide) le_rfl hD_ge hD_up_I hrem0_lt (hrt.2.2.1 r (by omega)) hrem_p hrem_le_rem0
        hx_fit hsum_prod_fit hsj_le
  }, hrt.2.1, h1000_rem0, fun x hrho => by
    have htail : fpTailRho FP_P MU D a 0 q x < fpRem0 (D a) := by simpa [fpRho] using hrho
    have hs := hsuf_bnd 0 x (Nat.zero_le q) htail
    exact ⟨fun t ht => hs.1 t (Nat.zero_le t) ht, by simpa only [Nat.Ico_zero_eq_range] using hs.2.1⟩⟩

private theorem mkDualSetupOnly1024 {k a q : Nat} {R B0 : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q) (haq : a + q ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 103)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j))) :
    DualSetupArithOk MU D a q ∧
    (∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (502 / 1000 : ℝ) * (2 : ℝ) ^ FP_P) ∧
    (∀ i < q, ∀ j < i, |fpDualLInv MU a i j| < (2 : Int) ^ 61 * (2 : Int) ^ FP_P) ∧
    fpDualDQ q D a 0 = (2 : Int) ^ FP_P ∧
    (∀ r < q, 0 < fpDualDQ q D a r ∧
      (2 : Int) ^ 64 ≤ fpDualDQ q D a r ∧
      (fpDualDQ q D a r : ℚ) < (2 : ℚ) ^ 5548 ∧
      (fpDualDQ q D a 0 : ℚ) / (fpDualDQ q D a r : ℚ) ≤
        (1000001 / 999999 : ℚ) * ((if q ≤ 32 then 107 else 60 : Nat) : ℚ) ^ 2) := by
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hq104 : q ≤ 104 := by have h := hqK; unfold FP_MAX_Q at h; omega
  obtain ⟨P2I, hP2I_eq⟩ : ∃ v : Int, v = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have h2pI : (0 : Int) < P2I := by rw [hP2I_eq]; exact pow_pos (by decide) FP_P
  have hP_castR : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have hP_castQ : (2 : ℚ) ^ FP_P = (P2I : ℚ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have h2P_R : (0 : ℝ) < (P2I : ℝ) := Int.cast_pos.mpr h2pI
  have hb := lll_bounds1024 (by omega) hkN hdet0 hrows0 hlat inv
  have hD_pos : ∀ j < q, 0 < D (a + j) := fun j hj => (hb.2.2.2.2.2 (a + j) (by omega)).1
  have hmu_I : ∀ i < q, ∀ j < i, |MU (a + i) (a + j)| ≤ (2 : Int) ^ FP_P := fun i hi j hj => by
    have h1 := fp_mu_abs_le inv (show a + i < k by omega) (show a + j < a + i by omega)
    have h2 : |(MU (a + i) (a + j) : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
      rw [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos] at h1
      exact h1.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (by norm_num : (502 / 1000 : ℚ) ≤ 1) h2P_pos.le)
    have h3 : ((|MU (a + i) (a + j)| : Int) : ℚ) ≤ (((2 : Int) ^ FP_P : Int) : ℚ) := by
      rwa [Int.cast_abs, Int.cast_pow, Int.cast_ofNat]
    exact Int.cast_le.mp h3
  have hmu_R : ∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (502 / 1000 : ℝ) * (2 : ℝ) ^ FP_P := fun i hi j hj => by
    have h1 := fp_mu_abs_le inv (show a + i < k by omega) (show a + j < a + i by omega)
    have h2 : ((|MU (a + i) (a + j)| : Int) : ℚ) ≤ (502 / 1000 : ℚ) * (P2I : ℚ) := by
      rw [abs_div, abs_of_pos h2P_pos, div_le_iff₀ h2P_pos] at h1
      rwa [Int.cast_abs, ← hP_castQ]
    rw [hP_castR]
    have h' := Rat.cast_le (K := ℝ).mpr h2
    rwa [Rat.cast_intCast, Int.cast_abs, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_intCast] at h'
  have hPq_R : (1000 * q : ℝ) ≤ (2 : ℝ) ^ FP_P := by
    rw [hP_castR]
    have hI : (1000 * (q : Int)) ≤ P2I := by
      rw [hP2I_eq]
      exact (by omega : (1000 * (q : Int)) ≤ (2 : Int) ^ 20).trans (pow_le_pow_right₀ (by decide) (by decide))
    have hR := Int.cast_le (R := ℝ).mpr hI
    rwa [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hR
  have hLinv_R := fpDualLInv_abs_le_q hmu_R hPq_R
  have hLinv_le : ∀ i < q, ∀ j < i, |fpDualLInv MU a i j| < (2 : Int) ^ 61 * (2 : Int) ^ FP_P := fun i hi j hj => by
    have h1 := hLinv_R i hi j hj
    rw [hP_castR] at h1
    have hsub_lt : (301 / 200 : ℝ) ^ (i - j) - 1 < (2 : ℝ) ^ 61 := by
      have h301 := pow_301_200_103_lt_R (r := i - j) (by omega)
      linarith only [h301]
    have h2 : ((301 / 200 : ℝ) ^ (i - j) - 1) * (P2I : ℝ) < (2 : ℝ) ^ 61 * (P2I : ℝ) :=
      mul_lt_mul_of_pos_right hsub_lt h2P_R
    have h3 : ((|fpDualLInv MU a i j| : Int) : ℝ) < (((2 : Int) ^ 61 * P2I : Int) : ℝ) := by
      rw [Int.cast_abs, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; exact h1.trans_lt h2
    rw [← hP2I_eq]; exact Int.cast_lt.mp h3
  have hDD0 : fpDualDQ q D a 0 = (2 : Int) ^ FP_P := by
    unfold fpDualDQ
    have hpos := hD_pos (q - 1) (by omega)
    rw [Nat.sub_zero, Int.mul_ediv_cancel_left _ hpos.ne']
  let R_cap : Nat := if q ≤ 32 then 107 else 60
  have hR_cap : R_cap = 107 ∨ R_cap = 60 := by dsimp only [R_cap]; split_ifs <;> simp
  have hDD_lo_hi : ∀ r < q, 0 < fpDualDQ q D a r ∧
      (2 : Int) ^ 64 ≤ fpDualDQ q D a r ∧
      (fpDualDQ q D a r : ℚ) < (2 : ℚ) ^ 5548 ∧
      (fpDualDQ q D a 0 : ℚ) / (fpDualDQ q D a r : ℚ) ≤ (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2 := fun r hr => by
    set j := q - 1 - r
    have hj : j < q := by omega
    have hDj_pos := hD_pos j hj
    have hDlast_pos := hD_pos (q - 1) (by omega)
    have hDj_Q : (0 : ℚ) < (D (a + j) : ℚ) := by exact_mod_cast hDj_pos
    have hDlast_Q : (0 : ℚ) < (D (a + (q - 1)) : ℚ) := by exact_mod_cast hDlast_pos
    have hgs_rat : gsSqQ R (a + j) (by omega) ≤ (R_cap : ℚ) ^ 2 * gsSqQ R (a + (q - 1)) (by omega) := by
      refine gsRatio_to_gsSqQ_le (by omega) (by omega) inv.hdet (by rcases hR_cap with h | h <;> omega) ?_
      have hg := hgslo r hr
      dsimp only [R_cap]; unfold gsLoBound at hg
      split_ifs at hg ⊢ <;> simpa only [j, Nat.cast_ofNat] using hg
    have hrat_D : (D (a + j) : ℚ) / (D (a + (q - 1)) : ℚ) ≤ (10000001 / 9999999 : ℚ) * (R_cap : ℚ) ^ 2 := by
      rw [div_le_iff₀ hDlast_Q]
      have h1 := (hb.2.2.2.2.1 (a + j) (by omega)).2
      have h2 := (hb.2.2.2.2.1 (a + (q - 1)) (by omega)).1
      have h1' : (D (a + j) : ℚ) ≤ (10000001 / 10000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P := by
        have := mul_le_mul_of_nonneg_right h1 h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
      have h2' : (9999999 / 10000000 : ℚ) * gsSqQ R (a + (q - 1)) (by omega) * (2 : ℚ) ^ FP_P ≤ (D (a + (q - 1)) : ℚ) := by
        have := mul_le_mul_of_nonneg_right h2 h2P_pos.le; rwa [div_mul_cancel₀ _ h2P_pos.ne'] at this
      calc (D (a + j) : ℚ)
          ≤ (10000001 / 10000000 : ℚ) * gsSqQ R (a + j) (by omega) * (2 : ℚ) ^ FP_P := h1'
        _ ≤ (10000001 / 10000000 : ℚ) * ((R_cap : ℚ) ^ 2 * gsSqQ R (a + (q - 1)) (by omega)) * (2 : ℚ) ^ FP_P :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgs_rat (by norm_num)) h2P_pos.le
        _ = (10000001 / 9999999 : ℚ) * (R_cap : ℚ) ^ 2 * ((9999999 / 10000000 : ℚ) * gsSqQ R (a + (q - 1)) (by omega) * (2 : ℚ) ^ FP_P) := by ring
        _ ≤ (10000001 / 9999999 : ℚ) * (R_cap : ℚ) ^ 2 * (D (a + (q - 1)) : ℚ) :=
            mul_le_mul_of_nonneg_left h2' (by positivity)
    have hD_div_up : (D (a + (q - 1)) : ℚ) / (D (a + j) : ℚ) < (2 : ℚ) ^ 1452 := by
      rw [div_lt_iff₀ hDj_Q]
      have h1 := (hb.2.2.2.2.2 (a + (q - 1)) (by omega)).2.2
      have h2 := (hb.2.2.2.2.2 (a + j) (by omega)).2.1
      calc (D (a + (q - 1)) : ℚ) < (2 : ℚ) ^ 5096 := h1
        _ ≤ (2 : ℚ) ^ 5102 := q_pow2_le (by decide)
        _ = (2 : ℚ) ^ 1452 * (2 : ℚ) ^ 3650 := by rw [← pow_add]
        _ < (2 : ℚ) ^ 1452 * (D (a + j) : ℚ) := mul_lt_mul_of_pos_left h2 (by positivity)
    have hdd_eq : fpDualDQ q D a r = (D (a + (q - 1)) * (2 : Int) ^ FP_P) / D (a + j) := rfl
    have hdd_le : (fpDualDQ q D a r : ℚ) ≤ (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) := by
      rw [hdd_eq, le_div_iff₀ hDj_Q]
      have hI := Int.ediv_mul_le (D (a + (q - 1)) * (2 : Int) ^ FP_P) hDj_pos.ne'
      have hQ := Int.cast_le (R := ℚ).mpr hI
      rwa [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hQ
    have hdd_ge : (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) - 1 < (fpDualDQ q D a r : ℚ) := by
      rw [hdd_eq, sub_lt_iff_lt_add, div_lt_iff₀ hDj_Q]
      have hlt := Int.lt_ediv_add_one_mul_self (D (a + (q - 1)) * (2 : Int) ^ FP_P) hDj_pos
      have hQ := Int.cast_lt (R := ℚ).mpr hlt
      rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_mul, Int.cast_add, Int.cast_one] at hQ
      exact hQ
    have hdd_up : (fpDualDQ q D a r : ℚ) < (2 : ℚ) ^ 5548 := by
      calc (fpDualDQ q D a r : ℚ)
          ≤ ((D (a + (q - 1)) : ℚ) / (D (a + j) : ℚ)) * (2 : ℚ) ^ FP_P := by rwa [div_mul_eq_mul_div]
        _ < (2 : ℚ) ^ 1452 * (2 : ℚ) ^ 4096 := mul_lt_mul_of_pos_right hD_div_up h2P_pos
        _ = (2 : ℚ) ^ 5548 := by rw [← pow_add]
    have hdd_lo : (2 : ℚ) ^ 4076 < (fpDualDQ q D a r : ℚ) := by
      have h1 : (D (a + j) : ℚ) / (D (a + (q - 1)) : ℚ) < (2 : ℚ) ^ 19 :=
        hrat_D.trans_lt (by rcases hR_cap with h | h <;> rw [h] <;> norm_num)
      have h2 : (2 : ℚ) ^ 4077 < (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) := by
        rw [lt_div_iff₀ hDj_Q]
        have h3 := mul_lt_mul_of_pos_left h1 hDlast_Q
        rw [mul_div_cancel₀ _ hDlast_Q.ne'] at h3
        have h4 : (2 : ℚ) ^ 4077 * (D (a + j) : ℚ) < (2 : ℚ) ^ 4077 * ((2 : ℚ) ^ 19 * (D (a + (q - 1)) : ℚ)) :=
          mul_lt_mul_of_pos_left (by linarith only [h3]) (by positivity)
        have h5 : (2 : ℚ) ^ 4077 * ((2 : ℚ) ^ 19 * (D (a + (q - 1)) : ℚ)) = (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ 4096 := by
          rw [← mul_assoc, ← pow_add, mul_comm]
        exact h4.trans_eq h5
      have h6 : (2 : ℚ) ^ 4076 + 1 ≤ (2 : ℚ) ^ 4077 := by
        rw [show (4077 : Nat) = 1 + 4076 by decide, pow_add, pow_one, two_mul]
        exact add_le_add le_rfl (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2))
      exact (lt_sub_iff_add_lt.mpr (h6.trans_lt h2)).trans hdd_ge
    have hdd_pos : 0 < fpDualDQ q D a r := Int.cast_pos.mp (lt_trans (by positivity) hdd_lo)
    have hdd_ge64 : (2 : Int) ^ 64 ≤ fpDualDQ q D a r := by
      have h64 : ((2 : Int) ^ 64 : ℚ) < (fpDualDQ q D a r : ℚ) := by
        simpa only [Int.cast_pow, Int.cast_ofNat] using (q_pow2_lt (by decide : 64 < 4076)).trans hdd_lo
      exact (Int.cast_lt.mp h64).le
    have hdd_rat : (fpDualDQ q D a 0 : ℚ) / (fpDualDQ q D a r : ℚ) ≤ (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2 := by
      have hdd_Q : (0 : ℚ) < (fpDualDQ q D a r : ℚ) := by exact_mod_cast hdd_pos
      rw [div_le_iff₀ hdd_Q, hDD0]
      have h1_tiny : (1 : ℚ) ≤ (1 / 10000000 : ℚ) * ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) := by
        have h1 : (10000000 : ℚ) ≤ (2 : ℚ) ^ 4076 :=
          (by norm_num : (10000000 : ℚ) ≤ (2 : ℚ) ^ 24).trans (q_pow2_le (by decide))
        have hquot_gt : (10000000 : ℚ) < (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ) :=
          h1.trans_lt (hdd_lo.trans_le hdd_le)
        linarith only [hquot_gt]
      have hdd_lo2 : (9999999 / 10000000 : ℚ) * ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) ≤ (fpDualDQ q D a r : ℚ) := by
        linarith only [hdd_ge, h1_tiny]
      have hinv_rat : (2 : ℚ) ^ FP_P ≤ (10000001 / 9999999 : ℚ) * (R_cap : ℚ) ^ 2 *
          ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) := by
        have hstep := mul_le_mul_of_nonneg_right hrat_D (div_nonneg (mul_nonneg hDlast_Q.le h2P_pos.le) hDj_Q.le)
        have hcancel : (D (a + j) : ℚ) / (D (a + (q - 1)) : ℚ) * ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) =
            (2 : ℚ) ^ FP_P := by field_simp [hDj_Q.ne', hDlast_Q.ne']
        rwa [hcancel] at hstep
      have hcoef : (10000001 / 9999999 : ℚ) ≤ (1000001 / 999999 : ℚ) * (9999999 / 10000000 : ℚ) := by norm_num
      have hmul : (10000001 / 9999999 : ℚ) * (R_cap : ℚ) ^ 2 * ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) ≤
          (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2 * (fpDualDQ q D a r : ℚ) := by
        calc _ ≤ ((1000001 / 999999 : ℚ) * (9999999 / 10000000 : ℚ)) * (R_cap : ℚ) ^ 2 *
                ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity)
          _ = (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2 *
                ((9999999 / 10000000 : ℚ) * ((D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ FP_P / (D (a + j) : ℚ))) := by ring
          _ ≤ (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2 * (fpDualDQ q D a r : ℚ) :=
              mul_le_mul_of_nonneg_left hdd_lo2 (by positivity)
      rw [Int.cast_pow, Int.cast_ofNat]
      exact hinv_rat.trans hmul
    exact ⟨hdd_pos, hdd_ge64, hdd_up, hdd_rat⟩
  have hFP_P_eq : FP_P = 4096 := rfl
  have hprod_div_le : ∀ i < q, ∀ j < i, ∀ t, j < t → t < i →
      |(fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P| ≤ (2 : Int) ^ 4157 := fun i hi j hj t ht1 ht2 => by
    have hdiv_pos : (0 : Int) < (2 : Int) ^ FP_P := pow_pos (by decide) FP_P
    have h1 := hLinv_le i hi t ht2
    have h2 := hmu_I t (by omega) j ht1
    have hmul : |fpDualLInv MU a i t * MU (a + t) (a + j)| < (2 : Int) ^ 4157 * (2 : Int) ^ FP_P := by
      rw [abs_mul]
      calc |fpDualLInv MU a i t| * |MU (a + t) (a + j)|
          ≤ |fpDualLInv MU a i t| * (2 : Int) ^ FP_P := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ < (2 : Int) ^ 61 * (2 : Int) ^ FP_P * (2 : Int) ^ FP_P := mul_lt_mul_of_pos_right h1 hdiv_pos
        _ = (2 : Int) ^ 4157 * (2 : Int) ^ FP_P := by rw [← pow_add, show 61 + FP_P = 4157 by decide]
    have hab := abs_lt.mp hmul
    have hhi : (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P < (2 : Int) ^ 4157 :=
      (Int.ediv_lt_iff_lt_mul hdiv_pos).mpr hab.2
    have hlo : -((2 : Int) ^ 4157) ≤ (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P := by
      have hge : (-((2 : Int) ^ 4157)) * (2 : Int) ^ FP_P ≤ fpDualLInv MU a i t * MU (a + t) (a + j) := by
        rw [neg_mul]; exact hab.1.le
      have hd := Int.ediv_le_ediv hdiv_pos hge
      rwa [Int.mul_ediv_cancel _ hdiv_pos.ne'] at hd
    exact abs_le.mpr ⟨hlo, hhi.le⟩
  have hds_ok : DualSetupArithOk MU D a q := {
    hq2 := hq2
    hqK := hqK
    hPW_pos := by decide
    hPW_gap := by decide
    hP_eq := by decide
    hLMU_pos := by decide
    hLMU_le_W := by decide
    hLmu_lt := by decide
    hPW_lt := by decide
    hLW_lt := by decide
    hMult_lt := by decide
    hConst_lt := by decide
    hK_lt := by decide
    hD_pos := hD_pos
    hD_last_sh := by
      have h1 : D (a + (q - 1)) < (2 : Int) ^ 5096 := int_lt_pow2_of_rat_lt (hb.2.2.2.2.2 (a + (q - 1)) (by omega)).2.2
      rw [hFP_P_eq]
      calc D (a + (q - 1)) * (2 : Int) ^ 4096 < (2 : Int) ^ 5096 * (2 : Int) ^ 4096 :=
            mul_lt_mul_of_pos_right h1 (pow_pos (by decide) 4096)
        _ = (2 : Int) ^ 9192 := by rw [← pow_add]
        _ < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := int_pow2_lt (by decide)
    hDualD_fit := fun r hr => lt_trans (int_lt_pow2_of_rat_lt (hDD_lo_hi r hr).2.2.1) (int_pow2_lt (by decide))
    hLInv_fit_MU := fun i hi j hj =>
      lt_trans (hLinv_le i hi j hj) (by
        calc (2 : Int) ^ 61 * (2 : Int) ^ FP_P = (2 : Int) ^ 4157 := by rw [← pow_add, show 61 + FP_P = 4157 by decide]
          _ < (2 : Int) ^ (64 * FP_L_MU - 1) := int_pow2_lt (by decide))
    hProd_fit := fun i hi j hj t ht1 ht2 =>
      (hprod_div_le i hi j hj t ht1 ht2).trans_lt (int_pow2_lt (by decide))
    hAcc_fit := fun i hi j hj m hm1 hm2 => by
      calc |MU (a + i) (a + j) + ∑ t ∈ Finset.Ico (j + 1) m, (fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P|
          ≤ |MU (a + i) (a + j)| + ∑ t ∈ Finset.Ico (j + 1) m, |(fpDualLInv MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ FP_P| :=
            (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
        _ ≤ (2 : Int) ^ FP_P + ∑ _t ∈ Finset.Ico (j + 1) m, (2 : Int) ^ 4157 :=
            add_le_add (hmu_I i hi j hj) (Finset.sum_le_sum fun t ht =>
              hprod_div_le i hi j hj t (Finset.mem_Ico.mp ht).1 (by have := (Finset.mem_Ico.mp ht).2; omega))
        _ ≤ (2 : Int) ^ 4157 + 104 * (2 : Int) ^ 4157 := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hFP_P_eq]
            exact add_le_add (pow_le_pow_right₀ (by decide) (by decide))
              (mul_le_mul_of_nonneg_right (by exact_mod_cast (show m - (j + 1) ≤ 104 by omega)) (by positivity))
        _ = 105 * (2 : Int) ^ 4157 := by generalize (2 : Int) ^ 4157 = v; ring
        _ < (2 : Int) ^ 7 * (2 : Int) ^ 4157 := mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) 4157)
        _ = (2 : Int) ^ 4164 := by rw [← pow_add]
        _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
  }
  exact ⟨hds_ok, hmu_R, hLinv_le, hDD0, hDD_lo_hi⟩

private theorem mkDualEnumOfOpaque {q R_cap : Nat} {DMU : Nat → Nat → Int} {DD : Nat → Int}
    (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q) (hR_cap : R_cap = 107 ∨ R_cap = 60)
    (hDD_pos : ∀ j < q, 0 < DD j)
    (hDD_ge : ∀ j < q, (2 : Int) ^ 64 ≤ DD j)
    (hDD_up : ∀ j < q, (DD j : ℚ) < (2 : ℚ) ^ 5548)
    (hDD_rat : ∀ j < q, (DD 0 : ℚ) / (DD j : ℚ) ≤ (1000001 / 999999 : ℚ) * (R_cap : ℚ) ^ 2)
    (hDD0_lo : (2 : ℚ) ^ 3650 < (DD 0 : ℚ))
    (hDMU_abs : ∀ t r, r < t → t < q → |DMU t r| < (2 : Int) ^ 61 * (2 : Int) ^ FP_P)
    (hdsuf_fn : ∀ (s : Nat) (z : Nat → Int), s ≤ q →
      (∀ u, s ≤ u → u < q → |(z u : ℝ) + (fpSj DMU 0 u q z : ℝ) / (2 : ℝ) ^ FP_P| ≤ ((R_cap + 1 : Nat) : ℝ)) →
      (∀ u, s ≤ u → u < q → (z u).natAbs ≤ 4500) ∧
      (0 < s → |(fpSj DMU 0 (s - 1) q z : ℝ)| ≤ 4500 * (2 : ℝ) ^ FP_P)) :
    FPEnum128ArithOk DMU DD 0 q ∧
    fpRTop FP_P DD 0 q ≤ (1001002 / 1000000 : ℝ) * (DD 0 : ℝ) ∧
    1000 * fpRem0 (DD 0) < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    (∀ z : Nat → Int, fpRho FP_P DMU DD 0 q z < fpRem0 (DD 0) →
      ∀ t < q, (z t).natAbs ≤ 4500) := by
  have hFP_P_eq : FP_P = 4096 := rfl
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hq104 : q ≤ 104 := by have h := hqK; unfold FP_MAX_Q at h; omega
  obtain ⟨P2I, hP2I_eq⟩ : ∃ v : Int, v = (2 : Int) ^ FP_P := ⟨_, rfl⟩
  have hP_castR : (2 : ℝ) ^ FP_P = (P2I : ℝ) := by rw [hP2I_eq, Int.cast_pow, Int.cast_ofNat]
  have hDD_up_I : ∀ j < q, DD j < (2 : Int) ^ 5548 := fun j hj => int_lt_pow2_of_rat_lt (hDD_up j hj)
  have hrt := block104_rtop_and_ratio (D := DD) (a := 0) (q := q) (R_cap := R_cap) (by omega) hq104 hR_cap
    (fun j hj => by simpa only [zero_add] using hDD_pos j hj) hDD0_lo
    (fun j hj => by simpa only [zero_add] using hDD_up j hj)
    (fun j hj => by simpa only [zero_add] using hDD_rat j hj)
  have hrem0_lt : fpRem0 (DD 0) < (2 : Int) ^ 5549 := by
    have h1 : (fpRem0 (DD 0) : ℚ) ≤ (1001 / 1000 : ℚ) * (DD 0 : ℚ) + 1 := by
      unfold fpRem0
      have hdiv : (((1001 * DD 0) / 1000 : Int) : ℚ) * 1000 ≤ (1001 * DD 0 : Int) := by
        exact_mod_cast Int.ediv_mul_le (1001 * DD 0) (by norm_num : (1000 : Int) ≠ 0)
      push_cast at hdiv ⊢; linarith only [hdiv]
    have h2 : (DD 0 : ℚ) < (2 : ℚ) ^ 5548 := hDD_up 0 (by omega)
    have h3 : (1001 / 1000 : ℚ) * (DD 0 : ℚ) + 1 < (2 : ℚ) ^ 5549 := by
      have h1_lt : (1 : ℚ) < (1 / 2 : ℚ) * (2 : ℚ) ^ 5548 := by
        have h2lt : (2 : ℚ) < (2 : ℚ) ^ 5548 := by simpa only [pow_one] using q_pow2_lt (by decide : 1 < 5548)
        simpa only [show (1 / 2 : ℚ) * 2 = 1 by norm_num] using mul_lt_mul_of_pos_left h2lt (by norm_num : (0 : ℚ) < 1 / 2)
      have h2' := mul_lt_mul_of_pos_left h2 (by norm_num : (0 : ℚ) < 1001 / 1000)
      have h3' : (1001 / 1000 : ℚ) * (2 : ℚ) ^ 5548 + (1 / 2 : ℚ) * (2 : ℚ) ^ 5548 < 2 * (2 : ℚ) ^ 5548 := by
        rw [← add_mul]; exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      rw [show (5549 : Nat) = 1 + 5548 by decide, pow_add, pow_one]
      exact (add_lt_add h2' h1_lt).trans h3'
    exact int_lt_pow2_of_rat_lt (h1.trans_lt h3)
  have h1000_rem0 : 1000 * fpRem0 (DD 0) < (2 : Int) ^ (64 * FP_L_W - 1) := by
    calc 1000 * fpRem0 (DD 0) < 1024 * (2 : Int) ^ 5549 := by
          have hpos : 0 < fpRem0 (DD 0) := lt_trans (hDD_pos 0 (by omega)) (fpRem0_gt (hDD_pos 0 (by omega)))
          exact lt_trans (by linarith only [hpos]) (mul_lt_mul_of_pos_left hrem0_lt (by decide))
      _ = (2 : Int) ^ 5559 := by rw [show (1024 : Int) = (2 : Int) ^ 10 by decide, ← pow_add]
      _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
  have hsuf_w : ∀ (s : Nat) (z : Nat → Int), s ≤ q →
      fpTailRho FP_P DMU DD 0 s q z < fpRem0 (DD 0) →
      ∀ u, s ≤ u → u < q →
        |(z u : ℝ) + (fpSj DMU 0 u q z : ℝ) / (2 : ℝ) ^ FP_P| ≤ ((R_cap + 1 : Nat) : ℝ) := fun s z hsq htail u hu1 hu2 => by
    have hDu_pos := hDD_pos u hu2
    have hDu_Q : (0 : ℚ) < (DD u : ℚ) := by exact_mod_cast hDu_pos
    have hterm_le : fpTerm FP_P (DD u) (fpSj DMU 0 u q z) (z u) ≤ fpTailRho FP_P DMU DD 0 s q z := by
      unfold fpTailRho
      have h := Finset.single_le_sum (s := Finset.Ico s q)
        (f := fun j => fpTerm FP_P (DD (0 + j)) (fpSj DMU 0 j q z) (z j))
        (fun j hj => fpTerm_nonneg (by simpa only [zero_add] using hDD_pos j (Finset.mem_Ico.mp hj).2))
        (Finset.mem_Ico.mpr ⟨hu1, hu2⟩)
      simpa only [zero_add] using h
    have hterm_lt : (fpTerm FP_P (DD u) (fpSj DMU 0 u q z) (z u) : ℚ) < (fpRem0 (DD 0) : ℚ) := by
      exact_mod_cast lt_of_le_of_lt hterm_le htail
    have htb := (fpTerm_div_bounds (P := FP_P) (sj := fpSj DMU 0 u q z) (xr := z u) hDu_pos).1
    set P2 : ℚ := (2 : ℚ) ^ FP_P
    have h1 : ((z u : ℚ) + (fpSj DMU 0 u q z : ℚ) / P2) ^ 2 * ((DD u : ℚ) / P2) <
        ((fpRem0 (DD 0) : ℚ) + (DD u : ℚ) / P2 + 1) / P2 := by
      have hlt := div_lt_div_of_pos_right hterm_lt h2P_pos
      have hsp : ((fpRem0 (DD 0) : ℚ) + (DD u : ℚ) / P2 + 1) / P2 =
          (fpRem0 (DD 0) : ℚ) / P2 + ((DD u : ℚ) / P2 + 1) / P2 := by ring
      linarith only [htb, hlt, hsp]
    have h2 : ((z u : ℚ) + (fpSj DMU 0 u q z : ℚ) / P2) ^ 2 * (DD u : ℚ) <
        (fpRem0 (DD 0) : ℚ) + (DD u : ℚ) / P2 + 1 := by
      have hmul := mul_lt_mul_of_pos_right h1 h2P_pos
      rw [mul_assoc, div_mul_cancel₀ _ h2P_pos.ne', div_mul_cancel₀ _ h2P_pos.ne'] at hmul; exact hmul
    have hsq' : |(z u : ℚ) + (fpSj DMU 0 u q z : ℚ) / P2| ^ 2 ≤ ((R_cap + 1 : Nat) : ℚ) ^ 2 := by
      rw [sq_abs]
      exact ((le_div_iff₀ hDu_Q).mpr h2.le).trans (by simpa only [zero_add] using hrt.2.2.2 u hu2)
    have hQ : |(z u : ℚ) + (fpSj DMU 0 u q z : ℚ) / P2| ≤ ((R_cap + 1 : Nat) : ℚ) := by
      nlinarith only [hsq', abs_nonneg ((z u : ℚ) + (fpSj DMU 0 u q z : ℚ) / P2),
        show (0 : ℚ) ≤ ((R_cap + 1 : Nat) : ℚ) by positivity]
    have hR := Rat.cast_le (K := ℝ).mpr hQ
    simpa only [P2, Rat.cast_abs, Rat.cast_add, Rat.cast_div, Rat.cast_intCast, rat_cast_pow2 FP_P,
      Rat.cast_natCast] using hR
  refine ⟨{
    hq_pos := by omega
    hq_le := by unfold FP_MAX_Q at hqK ⊢; omega
    hD_ge := fun r hr => by simpa only [zero_add] using hDD_ge r (by omega)
    hD_lt := fun r hr => by simpa only [zero_add] using lt_trans (hDD_up_I r (by omega)) (int_pow2_lt (by decide))
    hDa_mul1001_lt := by
      have h1 : DD 0 < (2 : Int) ^ 5548 := hDD_up_I 0 (by omega)
      have h0 : 0 < DD 0 := hDD_pos 0 (by omega)
      calc 1001 * DD 0 < 1024 * DD 0 := by linarith only [h0]
        _ < 1024 * (2 : Int) ^ 5548 := mul_lt_mul_of_pos_left h1 (by decide)
        _ = (2 : Int) ^ 5558 := by rw [show (1024 : Int) = (2 : Int) ^ 10 by decide, ← pow_add]
        _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
    hrem0_lt := lt_trans hrem0_lt (int_pow2_lt (by decide))
    hrem0_ratio := fun r hr => hrt.2.2.1 r (by omega)
    htail_ok := fun r hr z rem hrem_p hrem_eq => by
      simp only [Nat.sub_zero] at hrem_eq ⊢
      have htail_nn : 0 ≤ fpTailRho FP_P DMU DD 0 (r + 1) q z :=
        Finset.sum_nonneg fun j hj => fpTerm_nonneg (by simpa only [zero_add] using hDD_pos j (Finset.mem_Ico.mp hj).2)
      have hrem_le_rem0 : rem ≤ fpRem0 (DD 0) := by linarith only [hrem_eq, htail_nn]
      have htail_lt : fpTailRho FP_P DMU DD 0 (r + 1) q z < fpRem0 (DD 0) := by
        linarith only [hrem_p, hrem_eq]
      have hdsuf := hdsuf_fn (r + 1) z (by omega) (hsuf_w (r + 1) z (by omega) htail_lt)
      have hz_abs : ∀ t, r < t → t < q → |z t| ≤ 4500 := fun t ht1 ht2 => by
        have h1 := hdsuf.1 t (by omega) ht2
        rw [← Int.natCast_natAbs]; exact_mod_cast h1
      have hterm_le4170 : ∀ u, r < u → u < q → |z u| * |DMU u r| ≤ (2 : Int) ^ 4170 := fun u hu1 hu2 => by
        calc |z u| * |DMU u r|
            ≤ 4500 * ((2 : Int) ^ 61 * (2 : Int) ^ FP_P) :=
              mul_le_mul (hz_abs u hu1 hu2) (hDMU_abs u r hu1 hu2).le (abs_nonneg _) (by decide)
          _ ≤ (2 : Int) ^ 13 * ((2 : Int) ^ 61 * (2 : Int) ^ FP_P) :=
              mul_le_mul_of_nonneg_right (by decide) (by positivity)
          _ = (2 : Int) ^ 4170 := by rw [hFP_P_eq, ← mul_assoc, ← pow_add, ← pow_add]
      have hsum_prod_fit : ∀ t, r < t → t < q →
          |∑ u ∈ Finset.Ico (r + 1) t, z u * DMU u r| +
            |z t| * |DMU t r| < 2 ^ (64 * FP_L_W - 1) := fun t ht1 ht2 => by
        have hsum : |∑ u ∈ Finset.Ico (r + 1) t, z u * DMU u r| ≤ (2 : Int) ^ 4177 := by
          calc |∑ u ∈ Finset.Ico (r + 1) t, z u * DMU u r|
              ≤ ∑ u ∈ Finset.Ico (r + 1) t, |z u| * |DMU u r| :=
                (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun u _ => abs_mul _ _))
            _ ≤ ∑ _u ∈ Finset.Ico (r + 1) t, (2 : Int) ^ 4170 :=
                Finset.sum_le_sum fun u hu => hterm_le4170 u (by have := (Finset.mem_Ico.mp hu).1; omega) (by have := (Finset.mem_Ico.mp hu).2; omega)
            _ = ((Finset.Ico (r + 1) t).card : Int) * (2 : Int) ^ 4170 := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 : Int) ^ 7 * (2 : Int) ^ 4170 :=
                mul_le_mul_of_nonneg_right (by rw [Nat.card_Ico]; exact_mod_cast (by omega : t - (r + 1) ≤ 2 ^ 7)) (by positivity)
            _ = (2 : Int) ^ 4177 := by rw [← pow_add]
        have ht_le : |z t| * |DMU t r| ≤ (2 : Int) ^ 4177 :=
          (hterm_le4170 t ht1 ht2).trans (pow_le_pow_right₀ (by decide) (by decide))
        have hadd : (2 : Int) ^ 4177 + (2 : Int) ^ 4177 = (2 : Int) ^ 4178 := by rw [← two_mul, ← pow_succ']
        exact ((add_le_add hsum ht_le).trans_eq hadd).trans_lt (int_pow2_lt (by decide))
      have hsj_le : |fpSj DMU 0 r q z| ≤ 4500 * (2 : Int) ^ FP_P := by
        have hR := hdsuf.2 (by omega)
        simp only [Nat.add_sub_cancel] at hR
        rw [hP_castR] at hR
        have hI : ((|fpSj DMU 0 r q z| : Int) : ℝ) ≤ (((4500 : Int) * P2I : Int) : ℝ) := by
          simpa only [Int.cast_abs, Int.cast_mul, Int.cast_ofNat] using hR
        rw [← hP2I_eq]; exact Int.cast_le.mp hI
      exact block104_tail_try_ok (MU := DMU) (D := DD) (a := 0) (q := q) (r := r)
        (B_sj := 4500) (by omega) (by decide) (by decide)
        (fun j hj => by simpa only [zero_add] using hDD_ge j hj)
        (fun j hj => by simpa only [zero_add] using hDD_up_I j hj) hrem0_lt
        (hrt.2.2.1 r (by omega)) hrem_p hrem_le_rem0
        (fun t ht1 ht2 => by
          have h := abs_le.mp (hz_abs t ht1 ht2)
          have h4500 : (4500 : Int) < (2 : Int) ^ 125 := by decide
          exact ⟨by linarith, by linarith⟩)
        (fun t ht1 ht2 => by simpa only [zero_add] using hsum_prod_fit t ht1 ht2)
        hsj_le
  }, hrt.2.1, h1000_rem0, fun z hrho => by
    have htail : fpTailRho FP_P DMU DD 0 0 q z < fpRem0 (DD 0) := by simpa [fpRho] using hrho
    have hdsuf := hdsuf_fn 0 z (Nat.zero_le q) (hsuf_w 0 z (Nat.zero_le q) htail)
    exact fun t ht => hdsuf.1 t (Nat.zero_le t) ht⟩

private theorem mkDualSetupAndEnumArith1024 {k a q : Nat} {R B0 : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q) (haq : a + q ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 103)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j))) :
    DualSetupArithOk MU D a q ∧
    FPEnum128ArithOk (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q ∧
    fpRTop FP_P (fpDualDQ q D a) 0 q ≤ (1001002 / 1000000 : ℝ) * (fpDualDQ q D a 0 : ℝ) ∧
    1000 * fpRem0 (fpDualDQ q D a 0) < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    1000 * fpDualDQ q D a 0 < (2 : Int) ^ (64 * FP_L_W - 1) ∧
    (∀ z : Nat → Int, fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z < fpRem0 (fpDualDQ q D a 0) →
      ∀ t < q, (z t).natAbs ≤ 4500) := by
  have hFP_P_eq : FP_P = 4096 := rfl
  have hq104 : q ≤ 104 := by have h := hqK; unfold FP_MAX_Q at h; omega
  obtain ⟨hds_ok, hmu_R, hLinv_le, hDD0, hDD_lo_hi⟩ :=
    mkDualSetupOnly1024 hk2 hkN hq2 hqK haq hdet0 hrows0 hlat inv hgslo
  let R_cap : Nat := if q ≤ 32 then 107 else 60
  have hR_cap : R_cap = 107 ∨ R_cap = 60 := by dsimp only [R_cap]; split_ifs <;> simp
  have hR_cap_q : (q ≤ 32 ∧ R_cap = 107) ∨ (32 < q ∧ R_cap = 60) := by
    by_cases h : q ≤ 32
    · exact Or.inl ⟨h, by dsimp only [R_cap]; rw [ite_eq_left h]⟩
    · exact Or.inr ⟨by omega, by dsimp only [R_cap]; rw [ite_eq_right h]⟩
  have hDD0_lo : (2 : ℚ) ^ 3650 < (fpDualDQ q D a 0 : ℚ) := by
    rw [hDD0, Int.cast_pow, Int.cast_ofNat]; exact q_pow2_lt (by decide)
  have h1000_dd0 : 1000 * fpDualDQ q D a 0 < (2 : Int) ^ (64 * FP_L_W - 1) := by
    rw [hDD0, hFP_P_eq]
    calc 1000 * (2 : Int) ^ 4096 < (2 : Int) ^ 10 * (2 : Int) ^ 4096 := mul_lt_mul_of_pos_right (by decide) (pow_pos (by decide) 4096)
      _ = (2 : Int) ^ 4106 := by rw [← pow_add]
      _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
  have he := mkDualEnumOfOpaque (DMU := fpDualMUQ q MU a) (DD := fpDualDQ q D a) (R_cap := R_cap)
    hq2 hqK hR_cap (fun j hj => (hDD_lo_hi j hj).1) (fun j hj => (hDD_lo_hi j hj).2.1)
    (fun j hj => (hDD_lo_hi j hj).2.2.1) (fun j hj => (hDD_lo_hi j hj).2.2.2) hDD0_lo
    (fun t r ht1 ht2 => by unfold fpDualMUQ; exact hLinv_le (q - 1 - r) (by omega) (q - 1 - t) (by omega))
    (fun s z hsq hw => dual_suffix_and_sj_bounds hq2 hq104 hsq hR_cap_q hmu_R hw)
  exact ⟨hds_ok, he.1, he.2.1, he.2.2.1, h1000_dd0, he.2.2.2⟩

private theorem primal_hprec1024 {k : Nat} (hkN : k ≤ 1024) :
    let eps8 : ℝ := (8 : ℝ) ^ k / (2 : ℝ) ^ FP_P
    let du : ℝ := 4 * (((2 : ℚ) ^ 68 : ℚ) : ℝ) * eps8
    let rat : ℝ := (((2 : ℚ) ^ 999 : ℚ) : ℝ) / (((1 : ℚ) / (2 : ℚ) ^ 445 : ℚ) : ℝ)
    (FP_MAX_Q : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
      (1 + eps8) * rat * du ^ 2 +
      (2 * (((2 : ℚ) ^ 999 : ℚ) : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (((1 : ℚ) / (2 : ℚ) ^ 445 : ℚ) : ℝ))) ≤
      (1 / 20000 : ℝ) := by
  intro eps8 du rat
  let eps8Q : ℚ := (8 : ℚ) ^ k / (2 : ℚ) ^ FP_P
  let duQ : ℚ := 4 * (2 : ℚ) ^ 68 * eps8Q
  let ratQ : ℚ := (2 : ℚ) ^ 999 / (1 / (2 : ℚ) ^ 445)
  have hP_val : FP_P = 4096 := rfl
  have hQ104 : FP_MAX_Q = 64 := rfl
  have hratQ : ratQ = (2 : ℚ) ^ 1444 := by
    dsimp only [ratQ]; rw [div_div_eq_mul_div, div_one, ← pow_add]
  have heps_le : eps8Q ≤ 1 / (2 : ℚ) ^ 1024 := by
    dsimp only [eps8Q]; rw [hP_val]
    have h8 : (8 : ℚ) ^ k ≤ (2 : ℚ) ^ 3072 := by
      calc (8 : ℚ) ^ k ≤ (8 : ℚ) ^ 1024 := pow_le_pow_right₀ (by norm_num) hkN
        _ = ((2 : ℚ) ^ 3) ^ 1024 := by rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num]
        _ = (2 : ℚ) ^ 3072 := by rw [← pow_mul]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (8 : ℚ) ^ k * (2 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 3072 * (2 : ℚ) ^ 1024 :=
          mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = 1 * (2 : ℚ) ^ 4096 := by rw [one_mul, ← pow_add]
  have heps_1 : eps8Q ≤ 1 := heps_le.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have hdu_nn : 0 ≤ duQ := by positivity
  have hdu_le : duQ ≤ 1 / (2 : ℚ) ^ 954 := by
    dsimp only [duQ]
    calc 4 * (2 : ℚ) ^ 68 * eps8Q
        ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 68 * (1 / (2 : ℚ) ^ 1024) := by
          rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num]
          exact mul_le_mul_of_nonneg_left heps_le (by positivity)
      _ = (2 : ℚ) ^ 70 / (2 : ℚ) ^ 1024 := by rw [← pow_add, mul_one_div]
      _ = 1 / (2 : ℚ) ^ 954 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
  have ht1 : eps8Q ≤ 1 / (2 : ℚ) ^ 30 :=
    heps_le.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide)))
  have ht2 : 2 * (1 + eps8Q) * (2 : ℚ) ^ 722 * duQ ≤ 1 / (2 : ℚ) ^ 30 := by
    calc 2 * (1 + eps8Q) * (2 : ℚ) ^ 722 * duQ
        ≤ 2 * 2 * (2 : ℚ) ^ 722 * (1 / (2 : ℚ) ^ 954) := by
          apply mul_le_mul _ hdu_le hdu_nn (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [heps_1]) (by positivity)
      _ = (2 : ℚ) ^ 724 / (2 : ℚ) ^ 954 := by
          rw [show (2 : ℚ) * 2 = (2 : ℚ) ^ 2 by norm_num, ← pow_add, mul_one_div]
      _ = 1 / (2 : ℚ) ^ 230 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht3 : (1 + eps8Q) * ratQ * duQ ^ 2 ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hratQ]
    calc (1 + eps8Q) * (2 : ℚ) ^ 1444 * duQ ^ 2
        ≤ 2 * (2 : ℚ) ^ 1444 * (1 / (2 : ℚ) ^ 954) ^ 2 := by
          apply mul_le_mul _ (pow_le_pow_left₀ hdu_nn hdu_le 2) (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [heps_1]) (by positivity)
      _ = (2 : ℚ) ^ 1445 / (2 : ℚ) ^ 1908 := by
          rw [div_pow, one_pow, ← pow_mul, show (2 : ℚ) * (2 : ℚ) ^ 1444 = (2 : ℚ) ^ 1445 by rw [← pow_succ'], mul_one_div]
      _ = 1 / (2 : ℚ) ^ 463 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht4 : (2 * (2 : ℚ) ^ 999 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 445)) ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hP_val]
    have hden : (2 : ℚ) ^ 4096 * (1 / (2 : ℚ) ^ 445) = (2 : ℚ) ^ 3651 := by
      rw [show (4096 : Nat) = 3651 + 445 by decide, pow_add, mul_assoc, mul_one_div_cancel (by positivity), mul_one]
    rw [hden]
    have hnum : 2 * (2 : ℚ) ^ 999 + 1 ≤ (2 : ℚ) ^ 1001 := by
      have h2a : (2 : ℚ) * (2 : ℚ) ^ 999 = (2 : ℚ) ^ 1000 := by rw [← pow_succ']
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 1000 := one_le_pow₀ (by norm_num)
      rw [h2a, show (1001 : Nat) = 1 + 1000 by decide, pow_add, pow_one, two_mul]
      exact add_le_add le_rfl h1
    calc (2 * (2 : ℚ) ^ 999 + 1) / (2 : ℚ) ^ 3651
        ≤ (2 : ℚ) ^ 1001 / (2 : ℚ) ^ 3651 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / (2 : ℚ) ^ 2650 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have hQ : (FP_MAX_Q : ℚ) * (eps8Q + 2 * (1 + eps8Q) * (2 : ℚ) ^ 722 * duQ +
      (1 + eps8Q) * ratQ * duQ ^ 2 +
      (2 * (2 : ℚ) ^ 999 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 445))) ≤ (1 / 20000 : ℚ) := by
    rw [hQ104]
    have hsum : eps8Q + 2 * (1 + eps8Q) * (2 : ℚ) ^ 722 * duQ + (1 + eps8Q) * ratQ * duQ ^ 2 +
        (2 * (2 : ℚ) ^ 999 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 445)) ≤ 4 / (2 : ℚ) ^ 30 :=
      (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq (by norm_num)
    calc (64 : ℚ) * _ ≤ (64 : ℚ) * (4 / (2 : ℚ) ^ 30) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 1 / 20000 := by norm_num
  have hrat_R : (ratQ : ℝ) = rat := by dsimp only [ratQ, rat]; rw [Rat.cast_div]
  have hsqrt_rat : Real.sqrt rat = (((2 : ℚ) ^ 722 : ℚ) : ℝ) := by
    rw [← hrat_R, hratQ, show (2 : ℚ) ^ 1444 = ((2 : ℚ) ^ 722) ^ 2 by rw [← pow_mul], Rat.cast_pow,
        Real.sqrt_sq (Rat.cast_nonneg.mpr (by positivity))]
  have heps_R : (eps8Q : ℝ) = eps8 := by
    dsimp only [eps8Q, eps8]; rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, rat_cast_pow2]
  have hdu_R : (duQ : ℝ) = du := by
    dsimp only [duQ, du]; rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, heps_R]
  have hR := Rat.cast_le (K := ℝ).mpr hQ
  have hdu2_R : (((duQ ^ 2 : ℚ) : ℝ)) = du ^ 2 := by rw [Rat.cast_pow, hdu_R]
  have hterm2_R : (((2 * (1 + eps8Q) * (2 : ℚ) ^ 722 * duQ : ℚ) : ℝ)) =
      2 * (1 + eps8) * Real.sqrt rat * du := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one,
        heps_R, hdu_R, ← hsqrt_rat]
  have hterm3_R : ((((1 + eps8Q) * ratQ * duQ ^ 2 : ℚ) : ℝ)) = (1 + eps8) * rat * du ^ 2 := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_add, Rat.cast_one, heps_R, hrat_R, hdu2_R]
  have hterm4_R : ((((2 * (2 : ℚ) ^ 999 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 445)) : ℚ) : ℝ)) =
      (2 * (((2 : ℚ) ^ 999 : ℚ) : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (((1 : ℚ) / (2 : ℚ) ^ 445 : ℚ) : ℝ)) := by
    rw [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one, Rat.cast_mul, rat_cast_pow2 FP_P]
  have hrhs_R : (((1 / 20000 : ℚ) : ℝ)) = (1 / 20000 : ℝ) := by norm_num
  have hlhs_R : ((((FP_MAX_Q : ℚ) * (eps8Q + 2 * (1 + eps8Q) * (2 : ℚ) ^ 722 * duQ +
      (1 + eps8Q) * ratQ * duQ ^ 2 +
      (2 * (2 : ℚ) ^ 999 + 1) / ((2 : ℚ) ^ FP_P * (1 / (2 : ℚ) ^ 445))) : ℚ) : ℝ)) =
      (FP_MAX_Q : ℝ) * (eps8 + 2 * (1 + eps8) * Real.sqrt rat * du +
        (1 + eps8) * rat * du ^ 2 +
        (2 * (((2 : ℚ) ^ 999 : ℚ) : ℝ) + 1) / ((2 : ℝ) ^ FP_P * (((1 : ℚ) / (2 : ℚ) ^ 445 : ℚ) : ℝ))) := by
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_add, Rat.cast_add,
        heps_R, hterm2_R, hterm3_R, hterm4_R]
  rwa [hlhs_R, hrhs_R] at hR

private theorem dual_hprec1024 {k : Nat} (hkN : k ≤ 1024) :
    let eps8 : ℝ := (8 : ℝ) ^ k / (2 : ℝ) ^ FP_P
    let epsD : ℝ := 3 * eps8 + (51529 : ℝ) / (2 : ℝ) ^ FP_P
    let rat : ℝ := (((2 : ℚ) ^ 999 : ℚ) : ℝ) / (((1 : ℚ) / (2 : ℚ) ^ 445 : ℚ) : ℝ)
    let C_d : ℝ := (2 : ℝ) ^ 86 * eps8
    (FP_MAX_Q : ℝ) * (epsD +
      2 * (1 + epsD) * Real.sqrt rat * C_d +
      (1 + epsD) * rat * C_d ^ 2 +
      (51529 : ℝ) * (2 * rat + 1) / (2 : ℝ) ^ FP_P) ≤ (1 / 20000 : ℝ) := by
  intro eps8 epsD rat C_d
  let eps8Q : ℚ := (8 : ℚ) ^ k / (2 : ℚ) ^ FP_P
  let epsDQ : ℚ := 3 * eps8Q + (51529 : ℚ) / (2 : ℚ) ^ FP_P
  let ratQ : ℚ := (2 : ℚ) ^ 999 / (1 / (2 : ℚ) ^ 445)
  let C_dQ : ℚ := (2 : ℚ) ^ 86 * eps8Q
  have hP_val : FP_P = 4096 := rfl
  have hQ104 : FP_MAX_Q = 64 := rfl
  have hratQ : ratQ = (2 : ℚ) ^ 1444 := by
    dsimp only [ratQ]; rw [div_div_eq_mul_div, div_one, ← pow_add]
  have heps_le : eps8Q ≤ 1 / (2 : ℚ) ^ 1024 := by
    dsimp only [eps8Q]; rw [hP_val]
    have h8 : (8 : ℚ) ^ k ≤ (2 : ℚ) ^ 3072 := by
      calc (8 : ℚ) ^ k ≤ (8 : ℚ) ^ 1024 := pow_le_pow_right₀ (by norm_num) hkN
        _ = ((2 : ℚ) ^ 3) ^ 1024 := by rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num]
        _ = (2 : ℚ) ^ 3072 := by rw [← pow_mul]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (8 : ℚ) ^ k * (2 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 3072 * (2 : ℚ) ^ 1024 :=
          mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = 1 * (2 : ℚ) ^ 4096 := by rw [one_mul, ← pow_add]
  have h51_le : (51529 : ℚ) / (2 : ℚ) ^ FP_P ≤ 1 / (2 : ℚ) ^ 1024 := by
    rw [hP_val, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (51529 : ℚ) * (2 : ℚ) ^ 1024 ≤ (2 : ℚ) ^ 16 * (2 : ℚ) ^ 1024 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 1040 := by rw [← pow_add]
      _ ≤ 1 * (2 : ℚ) ^ 4096 := by rw [one_mul]; exact q_pow2_le (by decide)
  have hepsD_le : epsDQ ≤ 1 / (2 : ℚ) ^ 1022 := by
    dsimp only [epsDQ]
    have h1 : 3 * eps8Q + (51529 : ℚ) / (2 : ℚ) ^ FP_P ≤ 4 / (2 : ℚ) ^ 1024 := by
      have h3 : 3 * eps8Q ≤ 3 / (2 : ℚ) ^ 1024 := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left heps_le (by norm_num : (0 : ℚ) ≤ 3)
      calc 3 * eps8Q + (51529 : ℚ) / (2 : ℚ) ^ FP_P
          ≤ 3 / (2 : ℚ) ^ 1024 + 1 / (2 : ℚ) ^ 1024 := add_le_add h3 h51_le
        _ = 4 / (2 : ℚ) ^ 1024 := by rw [← add_div]; norm_num
    have h2 : (4 : ℚ) / (2 : ℚ) ^ 1024 = 1 / (2 : ℚ) ^ 1022 := by
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul, show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_add]
    exact h1.trans_eq h2
  have hepsD_1 : epsDQ ≤ 1 := hepsD_le.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have hCd_nn : 0 ≤ C_dQ := by positivity
  have hCd_le : C_dQ ≤ 1 / (2 : ℚ) ^ 938 := by
    dsimp only [C_dQ]
    calc (2 : ℚ) ^ 86 * eps8Q ≤ (2 : ℚ) ^ 86 * (1 / (2 : ℚ) ^ 1024) := mul_le_mul_of_nonneg_left heps_le (by positivity)
      _ = (2 : ℚ) ^ 86 / (2 : ℚ) ^ 1024 := by rw [mul_one_div]
      _ = 1 / (2 : ℚ) ^ 938 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
  have ht1 : epsDQ ≤ 1 / (2 : ℚ) ^ 30 :=
    hepsD_le.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide)))
  have ht2 : 2 * (1 + epsDQ) * (2 : ℚ) ^ 722 * C_dQ ≤ 1 / (2 : ℚ) ^ 30 := by
    calc 2 * (1 + epsDQ) * (2 : ℚ) ^ 722 * C_dQ
        ≤ 2 * 2 * (2 : ℚ) ^ 722 * (1 / (2 : ℚ) ^ 938) := by
          apply mul_le_mul _ hCd_le hCd_nn (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [hepsD_1]) (by positivity)
      _ = (2 : ℚ) ^ 724 / (2 : ℚ) ^ 938 := by
          rw [show (2 : ℚ) * 2 = (2 : ℚ) ^ 2 by norm_num, ← pow_add, mul_one_div]
      _ = 1 / (2 : ℚ) ^ 214 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht3 : (1 + epsDQ) * ratQ * C_dQ ^ 2 ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hratQ]
    calc (1 + epsDQ) * (2 : ℚ) ^ 1444 * C_dQ ^ 2
        ≤ 2 * (2 : ℚ) ^ 1444 * (1 / (2 : ℚ) ^ 938) ^ 2 := by
          apply mul_le_mul _ (pow_le_pow_left₀ hCd_nn hCd_le 2) (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith only [hepsD_1]) (by positivity)
      _ = (2 : ℚ) ^ 1445 / (2 : ℚ) ^ 1876 := by
          rw [div_pow, one_pow, ← pow_mul, show (2 : ℚ) * (2 : ℚ) ^ 1444 = (2 : ℚ) ^ 1445 by rw [← pow_succ'], mul_one_div]
      _ = 1 / (2 : ℚ) ^ 431 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have ht4 : (51529 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P ≤ 1 / (2 : ℚ) ^ 30 := by
    rw [hratQ, hP_val]
    have hnum : (51529 : ℚ) * (2 * (2 : ℚ) ^ 1444 + 1) ≤ (2 : ℚ) ^ 1462 := by
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 1445 := one_le_pow₀ (by norm_num)
      have h2 : 2 * (2 : ℚ) ^ 1444 + 1 ≤ (2 : ℚ) ^ 1446 := by
        have h2a : (2 : ℚ) * (2 : ℚ) ^ 1444 = (2 : ℚ) ^ 1445 := by rw [← pow_succ']
        rw [h2a, show (1446 : Nat) = 1 + 1445 by decide, pow_add, pow_one, two_mul]
        exact add_le_add le_rfl h1
      calc (51529 : ℚ) * (2 * (2 : ℚ) ^ 1444 + 1)
          ≤ (2 : ℚ) ^ 16 * (2 : ℚ) ^ 1446 := mul_le_mul (by norm_num) h2 (by positivity) (by positivity)
        _ = (2 : ℚ) ^ 1462 := by rw [← pow_add]
    calc (51529 : ℚ) * (2 * (2 : ℚ) ^ 1444 + 1) / (2 : ℚ) ^ 4096
        ≤ (2 : ℚ) ^ 1462 / (2 : ℚ) ^ 4096 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / (2 : ℚ) ^ 2634 := by rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      _ ≤ 1 / (2 : ℚ) ^ 30 := div_le_div_of_nonneg_left zero_le_one (by positivity) (q_pow2_le (by decide))
  have hQ : (FP_MAX_Q : ℚ) * (epsDQ + 2 * (1 + epsDQ) * (2 : ℚ) ^ 722 * C_dQ +
      (1 + epsDQ) * ratQ * C_dQ ^ 2 +
      (51529 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P) ≤ (1 / 20000 : ℚ) := by
    rw [hQ104]
    have hsum : epsDQ + 2 * (1 + epsDQ) * (2 : ℚ) ^ 722 * C_dQ +
        (1 + epsDQ) * ratQ * C_dQ ^ 2 +
        (51529 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P ≤ 4 / (2 : ℚ) ^ 30 :=
      (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq (by norm_num)
    calc (64 : ℚ) * _ ≤ (64 : ℚ) * (4 / (2 : ℚ) ^ 30) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 1 / 20000 := by norm_num
  have hrat_R : (ratQ : ℝ) = rat := by dsimp only [ratQ, rat]; rw [Rat.cast_div]
  have hsqrt_rat : Real.sqrt rat = (((2 : ℚ) ^ 722 : ℚ) : ℝ) := by
    rw [← hrat_R, hratQ, show (2 : ℚ) ^ 1444 = ((2 : ℚ) ^ 722) ^ 2 by rw [← pow_mul], Rat.cast_pow,
        Real.sqrt_sq (Rat.cast_nonneg.mpr (by positivity))]
  have heps_R : (eps8Q : ℝ) = eps8 := by
    dsimp only [eps8Q, eps8]; rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, rat_cast_pow2]
  have hepsD_R : (epsDQ : ℝ) = epsD := by
    dsimp only [epsDQ, epsD]; rw [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, heps_R, Rat.cast_div, Rat.cast_ofNat, rat_cast_pow2]
  have hCd_R : (C_dQ : ℝ) = C_d := by
    dsimp only [C_dQ, C_d]; rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, heps_R]
  have hR := Rat.cast_le (K := ℝ).mpr hQ
  have hCd2_R : (((C_dQ ^ 2 : ℚ) : ℝ)) = C_d ^ 2 := by rw [Rat.cast_pow, hCd_R]
  have hterm2_R : (((2 * (1 + epsDQ) * (2 : ℚ) ^ 722 * C_dQ : ℚ) : ℝ)) =
      2 * (1 + epsD) * Real.sqrt rat * C_d := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one,
        hepsD_R, hCd_R, ← hsqrt_rat]
  have hterm3_R : ((((1 + epsDQ) * ratQ * C_dQ ^ 2 : ℚ) : ℝ)) = (1 + epsD) * rat * C_d ^ 2 := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_add, Rat.cast_one, hepsD_R, hrat_R, hCd2_R]
  have hterm4_R : ((((51529 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P : ℚ) : ℝ)) =
      (51529 : ℝ) * (2 * rat + 1) / (2 : ℝ) ^ FP_P := by
    rw [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
        Rat.cast_one, hrat_R, rat_cast_pow2 FP_P]
  have hrhs_R : (((1 / 20000 : ℚ) : ℝ)) = (1 / 20000 : ℝ) := by norm_num
  have hlhs_R : ((((FP_MAX_Q : ℚ) * (epsDQ + 2 * (1 + epsDQ) * (2 : ℚ) ^ 722 * C_dQ +
      (1 + epsDQ) * ratQ * C_dQ ^ 2 +
      (51529 : ℚ) * (2 * ratQ + 1) / (2 : ℚ) ^ FP_P) : ℚ) : ℝ)) =
      (FP_MAX_Q : ℝ) * (epsD + 2 * (1 + epsD) * Real.sqrt rat * C_d +
        (1 + epsD) * rat * C_d ^ 2 + (51529 : ℝ) * (2 * rat + 1) / (2 : ℝ) ^ FP_P) := by
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_add, Rat.cast_add,
        hepsD_R, hterm2_R, hterm3_R, hterm4_R]
  rwa [hlhs_R, hrhs_R] at hR

-- =====================================================================
-- 7. Factored `SDCtrlArith` Helpers & Final Instance (`mkSDCtrlArith1024`)
-- =====================================================================

def sdFuel1 : Nat := 154624
def sdFuel3 : Nat := 463872
def sdPhiP  : Nat := 2 ^ 574
def sdMinitD : Nat := 2 ^ 505

private theorem sd_primal_euclid1024 {k a q : Nat} {B0 R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {bestX : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (haq : a + q ≤ k) (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 103)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + j) / gsSqR R a)
    (hnz_bx : ∃ t < q, bestX t ≠ 0)
    (hmin_bx : ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) → fpRho FP_P MU D a q bestX ≤ fpRho FP_P MU D a q y) :
    (∀ t < q, (bestX t).natAbs < 2 ^ 67) ∧
    primalPhi k a q bestX (fromFinRow k R) ≤ sdPhiP ∧
    (∀ t < q, rowMax k (fromFinRow k R) (a + t) ≤ sdPhiP) ∧
    (1 - (1 / 20000 : ℝ)) * (fpProjQForm R a q haq bestX : ℝ) ≤ (fpRho FP_P MU D a q bestX : ℝ) / (2 : ℝ) ^ FP_P ∧
    (∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
      (fpProjQForm R a q haq y : ℝ) ≤ (gsSqQ R a (by omega) : ℝ) →
      (fpRho FP_P MU D a q y : ℝ) / (2 : ℝ) ^ FP_P ≤ (1 + (1 / 20000 : ℝ)) * (fpProjQForm R a q haq y : ℝ)) := by
  have hq104 : q ≤ 104 := by have h := hqK; unfold FP_MAX_Q at h; omega
  have hb := lll_bounds1024 (by omega) hkN hdet0 hrows0 hlat inv
  have hpe := mkPrimalEnumArith1024 hk2 hkN hq2 hqK haq hdet0 hrows0 hlat inv hgslo
  let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
  have he0_nz : ∃ t < q, e0 t ≠ 0 := ⟨0, by omega, by simp [e0]⟩
  have hrho_lt : fpRho FP_P MU D a q bestX < fpRem0 (D a) := by
    have h1 := hmin_bx e0 he0_nz
    have h2 : fpRho FP_P MU D a q e0 = D a := fpRho_e0_eq (by omega)
    have h3 : D a < fpRem0 (D a) := fpRem0_gt (hb.2.2.2.2.2 a (by omega)).1
    linarith only [h1, h2, h3]
  have hbx_bnd := hpe.2.2.2 bestX hrho_lt
  have hbx_lt : ∀ t < q, (bestX t).natAbs < 2 ^ 67 := fun t ht => by
    have h1 := hbx_bnd.1 t ht
    have h2 : ((bestX t).natAbs : ℚ) < ((2 ^ 67 : Nat) : ℚ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; exact h1
    exact Nat.cast_lt.mp h2
  have hbx_sum_nat : ∑ t ∈ Finset.range q, (bestX t).natAbs ≤ 2 ^ 68 := by
    have h1 : ((∑ t ∈ Finset.range q, (bestX t).natAbs : Nat) : ℚ) ≤ ((2 ^ 68 : Nat) : ℚ) := by
      push_cast
      have hcongr : ∑ t ∈ Finset.range q, ((bestX t).natAbs : ℚ) = ∑ t ∈ Finset.range q, |(bestX t : ℚ)| :=
        Finset.sum_congr rfl fun t _ => by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
      rw [hcongr]; exact hbx_bnd.2
    exact Nat.cast_le.mp h1
  have hphiP : primalPhi k a q bestX (fromFinRow k R) ≤ sdPhiP := by
    unfold primalPhi sdPhiP
    calc ∑ t ∈ Finset.range q, (bestX t).natAbs * rowMax k (fromFinRow k R) (a + t)
        ≤ ∑ t ∈ Finset.range q, (bestX t).natAbs * 2 ^ 505 :=
          Finset.sum_le_sum fun t ht => Nat.mul_le_mul_left _ (hb.2.2.2.1 (a + t) (by have := Finset.mem_range.mp ht; omega))
      _ = (∑ t ∈ Finset.range q, (bestX t).natAbs) * 2 ^ 505 := (Finset.sum_mul ..).symm
      _ ≤ 2 ^ 68 * 2 ^ 505 := Nat.mul_le_mul_right _ hbx_sum_nat
      _ = 2 ^ 573 := by rw [← pow_add]
      _ ≤ 2 ^ 574 := Nat.pow_le_pow_right (by decide) (by decide)
  have hrm_le : ∀ t < q, rowMax k (fromFinRow k R) (a + t) ≤ sdPhiP := fun t ht =>
    (hb.2.2.2.1 (a + t) (by omega)).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hrel_bx := (primal_fpRho_rel_bounds_q haq hqK inv hb.1 hb.2.1 (by positivity) hnz_bx hbx_bnd.2 (by positivity)
    (primal_hprec1024 hkN)).1
  refine ⟨hbx_lt, hphiP, hrm_le, hrel_bx, fun y hy_nz hy_le => ?_⟩
  have hy_leQ : fpProjQForm R a q haq y ≤ gsSqQ R a (by omega) := Rat.cast_le.mp hy_le
  let R_cap : Nat := if q ≤ 32 then 107 else 60
  have hR_cap : R_cap = 107 ∨ R_cap = 60 := by dsimp only [R_cap]; split_ifs <;> simp
  have hy_u : ∀ r < q, |(y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
      (y t : ℚ) * (if ht : t < q ∧ r < t then gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0)| ≤
      ((R_cap + 1 : Nat) : ℚ) := fun r hr => by
    have hterm : gsSqQ R (a + r) (by omega) * ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
        if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 ≤
        fpProjQForm R a q haq y := by
      unfold fpProjQForm
      have h := Finset.single_le_sum (s := Finset.range q)
        (f := fun j => if hj : j < q then gsSqQ R (a + j) (by omega) *
          ((y j : ℚ) + ∑ t ∈ Finset.Ico (j + 1) q,
            if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + j) (by omega) (by omega) else 0) ^ 2 else 0)
        (fun j _ => by
          by_cases hj : j < q
          · simp only [hj, dite_true]; exact mul_nonneg (bStar_props R inv.hdet (a + j) (by omega)).2.1.le (sq_nonneg _)
          · simp only [hj, dite_false]; exact le_rfl)
        (Finset.mem_range.mpr hr)
      simpa only [hr, dite_true] using h
    have hgs_pos := (bStar_props R inv.hdet (a + r) (by omega)).2.1
    have hrat : gsSqQ R a (by omega) ≤ (R_cap : ℚ) ^ 2 * gsSqQ R (a + r) (by omega) := by
      refine gsRatio_to_gsSqQ_le (by omega) (by omega) inv.hdet (by rcases hR_cap with h | h <;> omega) ?_
      have hg := hgslo r hr
      dsimp only [R_cap]; unfold gsLoBound at hg
      split_ifs at hg ⊢ <;> simpa using hg
    have hRc_sq : (R_cap : ℚ) ^ 2 ≤ ((R_cap + 1 : Nat) : ℚ) ^ 2 := by
      rcases hR_cap with h | h <;> rw [h] <;> norm_num
    have hsq_le : ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
        if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 ≤
        ((R_cap + 1 : Nat) : ℚ) ^ 2 := by
      have hmul : gsSqQ R (a + r) (by omega) * ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2 ≤
          gsSqQ R (a + r) (by omega) * ((R_cap + 1 : Nat) : ℚ) ^ 2 := by
        calc _ ≤ gsSqQ R a (by omega) := hterm.trans hy_leQ
          _ ≤ (R_cap : ℚ) ^ 2 * gsSqQ R (a + r) (by omega) := hrat
          _ ≤ ((R_cap + 1 : Nat) : ℚ) ^ 2 * gsSqQ R (a + r) (by omega) := mul_le_mul_of_nonneg_right hRc_sq hgs_pos.le
          _ = gsSqQ R (a + r) (by omega) * ((R_cap + 1 : Nat) : ℚ) ^ 2 := mul_comm _ _
      exact le_of_mul_le_mul_left hmul hgs_pos
    have hcongr : ∑ t ∈ Finset.Ico (r + 1) q,
          (y t : ℚ) * (if ht : t < q ∧ r < t then gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) =
        ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hmem := Finset.mem_Ico.mp ht
      simp only [hmem.2, show r < t by omega, and_self, dite_true]
    rw [hcongr]; rw [← sq_abs] at hsq_le
    nlinarith only [hsq_le, abs_nonneg ((y r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
      if ht : t < q then (y t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0),
      show (0 : ℚ) ≤ ((R_cap + 1 : Nat) : ℚ) by positivity]
  let mY : Nat → Nat → ℚ := fun t r =>
    if h : t < q ∧ r < t then gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0
  have htri := fp_tri_x_bound (q := q) (x := y) (m := mY) (U := ((R_cap + 1 : Nat) : ℚ)) (by positivity)
    (fun t r hrt htq => by
      simp only [mY, htq, hrt, and_self, dite_true]
      exact (inv.hmu (a + t) (a + r) (by omega) (by omega)).trans (by norm_num))
    hy_u
  have hsumY : ∑ t ∈ Finset.range q, |(y t : ℚ)| ≤ (2 : ℚ) ^ 68 := by
    have hgeom := htri.2 0 (Nat.zero_le q)
    rw [Nat.sub_zero, Nat.Ico_zero_eq_range] at hgeom
    by_cases hq32 : q ≤ 32
    · have hRc : R_cap = 107 := by dsimp only [R_cap]; rw [ite_eq_left hq32]
      rw [hRc] at hgeom
      have h2 : (1502 / 1000 : ℚ) ^ q ≤ (1502 / 1000 : ℚ) * 300000 := by
        rw [show q = (q - 1) + 1 by omega, pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_1502_31_le (by omega)) (by norm_num)
      exact hgeom.trans (by linarith only [h2])
    · have hRc : R_cap = 60 := by dsimp only [R_cap]; rw [ite_eq_right hq32]
      rw [hRc] at hgeom
      have h2 : (1502 / 1000 : ℚ) ^ q ≤ (1502 / 1000 : ℚ) * 1580000000000000000 := by
        rw [show q = (q - 1) + 1 by omega, pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_1502_103_le (by omega)) (by norm_num)
      exact hgeom.trans (by linarith only [h2])
  exact (primal_fpRho_rel_bounds_q haq hqK inv hb.1 hb.2.1 (by positivity) hy_nz hsumY (by positivity)
    (primal_hprec1024 hkN)).2

private theorem sd_dual_euclid1024 {k a q : Nat} {B0 R : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {bestX : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (haq : a + q ≤ k) (hq2 : 2 ≤ q) (hqK : q ≤ FP_MAX_Q)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 103)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha)
    (hgslo : ∀ j < q, gsLoBound q ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)))
    (hnz_bx : ∃ t < q, bestX t ≠ 0)
    (hmin_bx : ∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
      fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q bestX ≤
        fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z) :
    (∀ t < q, (bestX t).natAbs ≤ 4500) ∧
    (1 - (1 / 20000 : ℝ)) * ((gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
      ∑ c : Fin k, dualVecOfU R a q haq (fun t => (bestX (q - 1 - t) : ℝ)) c ^ 2) ≤
      (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q bestX : ℝ) / (2 : ℝ) ^ FP_P ∧
    (∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
      (gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
        ∑ c : Fin k, dualVecOfU R a q haq (fun t => (z (q - 1 - t) : ℝ)) c ^ 2 ≤ 1 →
      (fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q z : ℝ) / (2 : ℝ) ^ FP_P ≤
        (1 + (1 / 20000 : ℝ)) * ((gsSqQ R (a + (q - 1)) (by omega) : ℝ) *
          ∑ c : Fin k, dualVecOfU R a q haq (fun t => (z (q - 1 - t) : ℝ)) c ^ 2)) := by
  have hb := lll_bounds1024 (by omega) hkN hdet0 hrows0 hlat inv
  have hds := mkDualSetupAndEnumArith1024 hk2 hkN hq2 hqK haq hdet0 hrows0 hlat inv hgslo
  let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
  have he0_nz : ∃ t < q, e0 t ≠ 0 := ⟨0, by omega, by simp [e0]⟩
  have hDD0_pos : 0 < fpDualDQ q D a 0 := by
    unfold fpDualDQ
    have hpos := (hb.2.2.2.2.2 (a + (q - 1)) (by omega)).1
    rw [Nat.sub_zero, Int.mul_ediv_cancel_left _ hpos.ne']; positivity
  have hrho_lt : fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q bestX < fpRem0 (fpDualDQ q D a 0) := by
    have h1 := hmin_bx e0 he0_nz
    have h2 : fpRho FP_P (fpDualMUQ q MU a) (fpDualDQ q D a) 0 q e0 = fpDualDQ q D a 0 := fpRho_e0_eq (by omega)
    have h3 : fpDualDQ q D a 0 < fpRem0 (fpDualDQ q D a 0) := fpRem0_gt hDD0_pos
    linarith only [h1, h2, h3]
  have hbx_le := hds.2.2.2.2.2 bestX hrho_lt
  have hgslo_227 : ∀ j < q, (1 / 227 ^ 2 : ℝ) ≤ gsSqR R (a + (q - 1)) / gsSqR R (a + (q - 1 - j)) := fun j hj => by
    have h := hgslo j hj
    have hge : (1 / 227 ^ 2 : ℝ) ≤ gsLoBound q := by unfold gsLoBound; split_ifs <;> norm_num
    exact hge.trans h
  have hgs_eq : gsSq (rowToCol R) (a + (q - 1)) = (gsSqQ R (a + (q - 1)) (by omega) : ℝ) :=
    gsSq_rowToCol_eq_gsSqQ R inv.hdet (by omega)
  have hrel_bx := (dual_fpRho_rel_bounds_q hq2 hqK haq inv hb.1 hb.2.1 (by positivity) hgslo_227 hnz_bx
    (dual_hprec1024 hkN)).1
  rw [hgs_eq] at hrel_bx
  exact ⟨hbx_le, hrel_bx, fun z hz_nz _ => by
    have h := (dual_fpRho_rel_bounds_q hq2 hqK haq inv hb.1 hb.2.1 (by positivity) hgslo_227 hz_nz
      (dual_hprec1024 hkN)).2
    rwa [hgs_eq] at h⟩

private theorem m_mul_sub_le_4096 {k m : Nat} (hkN : k ≤ 128) (hm : m ≤ k) : m * (k - m) ≤ 4096 := by
  have h1 : 4 * (m * (k - m)) ≤ k * k := by
    have hz : (k : Int) - 2 * (m : Int) ≥ 0 ∨ (k : Int) - 2 * (m : Int) ≤ 0 := le_total 0 _
    have hsq : (0 : Int) ≤ ((k : Int) - 2 * (m : Int)) ^ 2 := sq_nonneg _
    have hI : 4 * ((m : Int) * ((k : Int) - (m : Int))) ≤ (k : Int) * (k : Int) := by nlinarith only [hsq]
    have hcast : ((k - m : Nat) : Int) = (k : Int) - (m : Int) := Int.ofNat_sub hm
    rw [← hcast] at hI; exact_mod_cast hI
  have h2 : k * k ≤ 128 * 128 := Nat.mul_le_mul hkN hkN
  omega

private theorem sd_fuel1_1024 {k : Nat} {B0 R_init R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hkN : k ≤ 128) (hlatInit : SameRowLat R_init B0) (hlatR : SameRowLat R B0)
    (inv : FPCholeskyInv R_init MU D k FP_P fpParams1024.alpha) {m : Nat} (hm : m ≤ k) :
    (99205 : Int) ^ sdFuel1 * bD (gramMat R_init) m < (100000 : Int) ^ sdFuel1 * bD (gramMat R) m := by
  have hlat_RR0 : SameRowLat R R_init := sameRowLat_trans hlatR (sameRowLat_symm hlatInit)
  have hdetR : (Matrix.of R).det ≠ 0 := by
    have h := det_sq_eq_of_sameRowLat hlat_RR0
    intro h0; rw [h0, zero_pow (by decide)] at h; exact inv.hdet (sq_eq_zero_iff.mp h.symm)
  have hbR_pos : (0 : ℚ) < (bD (gramMat R) m : ℚ) := by exact_mod_cast bD_gram_pos R hdetR hm
  have hrel := bD_rel_bound_of_lll hlat_RR0 inv m hm
  have hexp : m * (k - m) ≤ 4096 := m_mul_sub_le_4096 hkN hm
  have h50_le : fpParams1024.alpha ^ (m * (k - m)) ≤ (50 / 37 : ℚ) ^ 4096 :=
    pow_le_pow_right₀ (by unfold fpParams1024; norm_num) hexp
  have hprod_lt1 : (99205 / 100000 : ℚ) ^ sdFuel1 * (50 / 37 : ℚ) ^ 4096 < 1 := by
    have h1 : (99205 / 100000 : ℚ) ^ sdFuel1 * (50 / 37 : ℚ) ^ 4096 =
        ((99205 / 100000 : ℚ) ^ 302 * (50 / 37 : ℚ) ^ 8) ^ 512 := by
      unfold sdFuel1
      rw [show (154624 : Nat) = 302 * 512 by decide,
        show (4096 : Nat) = 8 * 512 by decide, pow_mul, pow_mul, ← mul_pow]
    rw [h1]
    exact pow_lt_one₀ (by positivity) pow_tight_mul_50_37_8_lt_one (by decide)
  have hQ : (99205 / 100000 : ℚ) ^ sdFuel1 * (bD (gramMat R_init) m : ℚ) < (bD (gramMat R) m : ℚ) := by
    calc (99205 / 100000 : ℚ) ^ sdFuel1 * (bD (gramMat R_init) m : ℚ)
        ≤ (99205 / 100000 : ℚ) ^ sdFuel1 * (fpParams1024.alpha ^ (m * (k - m)) * (bD (gramMat R) m : ℚ)) :=
          mul_le_mul_of_nonneg_left hrel (by positivity)
      _ ≤ (99205 / 100000 : ℚ) ^ sdFuel1 * ((50 / 37 : ℚ) ^ 4096 * (bD (gramMat R) m : ℚ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h50_le hbR_pos.le) (by positivity)
      _ = ((99205 / 100000 : ℚ) ^ sdFuel1 * (50 / 37 : ℚ) ^ 4096) * (bD (gramMat R) m : ℚ) := by ring
      _ < 1 * (bD (gramMat R) m : ℚ) := mul_lt_mul_of_pos_right hprod_lt1 hbR_pos
      _ = (bD (gramMat R) m : ℚ) := one_mul _
  rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℚ) < (100000 : ℚ) ^ sdFuel1),
      mul_comm (bD (gramMat R) m : ℚ)] at hQ
  exact_mod_cast hQ

private theorem sd_fuel3_1024 {k : Nat} {B0 R_init R : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hkN : k ≤ 128) (hlatInit : SameRowLat R_init B0) (hlatR : SameRowLat R B0)
    (inv : FPCholeskyInv R_init MU D k FP_P fpParams1024.alpha)
    {b1 b2 b3 : Nat} (hb1 : b1 ≤ k) (hb2 : b2 ≤ k) (hb3 : b3 ≤ k) :
    (99205 : Int) ^ sdFuel3 * (bD (gramMat R_init) b1 * bD (gramMat R_init) b2 * bD (gramMat R_init) b3) <
      (100000 : Int) ^ sdFuel3 * (bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3) := by
  have h1 := sd_fuel1_1024 hkN hlatInit hlatR inv hb1
  have h2 := sd_fuel1_1024 hkN hlatInit hlatR inv hb2
  have h3 := sd_fuel1_1024 hkN hlatInit hlatR inv hb3
  have hnn : ∀ m ≤ k, 0 ≤ (99205 : Int) ^ sdFuel1 * bD (gramMat R_init) m := fun m hm =>
    mul_nonneg (by positivity) (bD_gram_pos R_init inv.hdet hm).le
  have h12 := mul_lt_mul'' h1 h2 (hnn b1 hb1) (hnn b2 hb2)
  have h123 := mul_lt_mul'' h12 h3 (mul_nonneg (hnn b1 hb1) (hnn b2 hb2)) (hnn b3 hb3)
  have hL : ((99205 : Int) ^ sdFuel1 * bD (gramMat R_init) b1) *
        ((99205 : Int) ^ sdFuel1 * bD (gramMat R_init) b2) *
        ((99205 : Int) ^ sdFuel1 * bD (gramMat R_init) b3) =
      (99205 : Int) ^ sdFuel3 * (bD (gramMat R_init) b1 * bD (gramMat R_init) b2 * bD (gramMat R_init) b3) := by
    have hp : (99205 : Int) ^ sdFuel3 = (99205 : Int) ^ sdFuel1 * (99205 : Int) ^ sdFuel1 * (99205 : Int) ^ sdFuel1 := by
      unfold sdFuel3 sdFuel1; rw [← pow_add, ← pow_add]
    rw [hp]; ring
  have hR : ((100000 : Int) ^ sdFuel1 * bD (gramMat R) b1) *
        ((100000 : Int) ^ sdFuel1 * bD (gramMat R) b2) *
        ((100000 : Int) ^ sdFuel1 * bD (gramMat R) b3) =
      (100000 : Int) ^ sdFuel3 * (bD (gramMat R) b1 * bD (gramMat R) b2 * bD (gramMat R) b3) := by
    have hp : (100000 : Int) ^ sdFuel3 = (100000 : Int) ^ sdFuel1 * (100000 : Int) ^ sdFuel1 * (100000 : Int) ^ sdFuel1 := by
      unfold sdFuel3 sdFuel1; rw [← pow_add, ← pow_add]
    rw [hp]; ring
  rwa [hL, hR] at h123

private theorem sd_post_primal_lll1024 {k a q : Nat} {B0 R R' : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (_hq2 : 2 ≤ q) (_hqK : q ≤ FP_MAX_Q) (_haq : a + q ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 103)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha)
    (hblk : SameRowBlockSpan a q R R')
    (hrm' : ∀ t < q, rowMax k (fromFinRow k R') (a + t) ≤ sdPhiP) :
    (∀ r (hr : r < k), rowSqQ R' r hr ≤ fpParams1024.M_sq_0) ∧
    (fpParams1024.d_swap_num : Int) ^ (83 * (1160 * (k * (k - 1) / 2))) * lllPhi (gramMat R') <
      (fpParams1024.d_swap_den : Int) ^ (83 * (1160 * (k * (k - 1) / 2))) := by
  have hb := lll_bounds1024 (by omega) hkN hdet0 hrows0 hlat inv
  have hdetR' : (Matrix.of R').det ≠ 0 := by
    have h := det_sq_eq_of_sameRowLat hblk.1.sameLat
    intro h0; rw [h0, zero_pow (by decide)] at h
    exact inv.hdet (sq_eq_zero_iff.mp h)
  have hrows' : ∀ r (hr : r < k), rowSqQ R' r hr ≤ fpParams1024.M_sq_0 := fun r hr => by
    by_cases hin : a ≤ r ∧ r < a + q
    · have hrm : rowMax k (fromFinRow k R') r ≤ 2 ^ 574 := by
        have h := hrm' (r - a) (by omega); rwa [show a + (r - a) = r by omega] at h
      have h1 := rowSqQ_le_of_rowMax hkN hr hrm
      calc rowSqQ R' r hr ≤ (1024 : ℚ) * ((2 ^ 574 : Nat) : ℚ) ^ 2 := h1
        _ = (2 : ℚ) ^ 1158 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, show (1024 : ℚ) = (2 : ℚ) ^ 10 by norm_num, ← pow_mul, ← pow_add]
        _ ≤ (2 : ℚ) ^ 1160 := q_pow2_le (by decide)
    · have hrow_eq : rowSqQ R' r hr = rowSqQ R r hr := by
        rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hlt : r < a
        · rw [hblk.1.fixLeft ⟨r, hr⟩ hlt]
        · rw [hblk.1.fixRight ⟨r, hr⟩ (by dsimp; omega)]
      rw [hrow_eq]; exact (hb.2.2.1 r hr).trans (q_pow2_le (by decide))
  exact ⟨hrows', hadamard_lllPhi_bound1024 R' hdetR' hk2 hrows'⟩

private theorem sd_post_dual_lll1024 {k a q : Nat} {B0 R R' : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (_hq2 : 2 ≤ q) (_hqK : q ≤ FP_MAX_Q) (_haq : a + q ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 103)
    (hlat : SameRowLat R B0) (inv : FPCholeskyInv R MU D k FP_P fpParams1024.alpha)
    (hblk : SameRowBlockSpan a q R R')
    (hbm' : blockMax k a q (fromFinRow k R') ≤ 3 ^ 13 * 4500 * sdMinitD) :
    (∀ r (hr : r < k), rowSqQ R' r hr ≤ fpParams1024.M_sq_0) ∧
    (fpParams1024.d_swap_num : Int) ^ (83 * (1160 * (k * (k - 1) / 2))) * lllPhi (gramMat R') <
      (fpParams1024.d_swap_den : Int) ^ (83 * (1160 * (k * (k - 1) / 2))) := by
  have hb := lll_bounds1024 (by omega) hkN hdet0 hrows0 hlat inv
  have hdetR' : (Matrix.of R').det ≠ 0 := by
    have h := det_sq_eq_of_sameRowLat hblk.1.sameLat
    intro h0; rw [h0, zero_pow (by decide)] at h
    exact inv.hdet (sq_eq_zero_iff.mp h)
  have hbm_le : blockMax k a q (fromFinRow k R') ≤ 2 ^ 570 := by
    calc blockMax k a q (fromFinRow k R') ≤ 3 ^ 13 * 4500 * 2 ^ 505 := hbm'
      _ ≤ 2 ^ 33 * 2 ^ 505 := Nat.mul_le_mul_right _ (by decide : 3 ^ 13 * 4500 ≤ 2 ^ 33)
      _ = 2 ^ 538 := by rw [← pow_add]
      _ ≤ 2 ^ 570 := Nat.pow_le_pow_right (by decide) (by decide)
  have hrows' : ∀ r (hr : r < k), rowSqQ R' r hr ≤ fpParams1024.M_sq_0 := fun r hr => by
    by_cases hin : a ≤ r ∧ r < a + q
    · have hrm : rowMax k (fromFinRow k R') r ≤ 2 ^ 570 := by
        have h1 := rowMax_le_blockMax (k := k) (a := a) (q := q) (t := r - a) (B := fromFinRow k R') (by omega)
        rw [show a + (r - a) = r by omega] at h1
        exact h1.trans hbm_le
      have h2 := rowSqQ_le_of_rowMax hkN hr hrm
      calc rowSqQ R' r hr ≤ (1024 : ℚ) * ((2 ^ 570 : Nat) : ℚ) ^ 2 := h2
        _ = (2 : ℚ) ^ 1150 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, show (1024 : ℚ) = (2 : ℚ) ^ 10 by norm_num, ← pow_mul, ← pow_add]
        _ ≤ (2 : ℚ) ^ 1160 := q_pow2_le (by decide)
    · have hrow_eq : rowSqQ R' r hr = rowSqQ R r hr := by
        rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hlt : r < a
        · rw [hblk.1.fixLeft ⟨r, hr⟩ hlt]
        · rw [hblk.1.fixRight ⟨r, hr⟩ (by dsimp; omega)]
      rw [hrow_eq]; exact (hb.2.2.1 r hr).trans (q_pow2_le (by decide))
  exact ⟨hrows', hadamard_lllPhi_bound1024 R' hdetR' hk2 hrows'⟩

theorem mkSDCtrlArith1024 {k : Nat} (B0 : Fin k → Fin k → Int)
    (hk2 : 2 ≤ k) (hkN : k ≤ 1024) (hk128 : k ≤ 128)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ (2 : ℚ) ^ 103) :
    SDCtrlArith fpParams1024 B0
      (83 * (1160 * (k * (k - 1) / 2))) 67 13 sdPhiP 4500 sdMinitD
      sdFuel1 sdFuel3 nodeCapLLL31 nodeCapLLL32 where
  hk2 := hk2
  hLB_pos := by decide
  hLB_le_W := by decide
  hLB_lt := by decide
  hLmu_lt := by decide
  hLW_lt := by decide
  hLW_pos := by decide
  hMult_lt := by decide
  hConst_lt := by decide
  hBuP_lt := by decide
  hPhiP_fit := by
    have he : 64 * FP_L_B - 1 = 639 := by decide
    unfold sdPhiP
    rw [he, Nat.cast_pow, Nat.cast_ofNat]; exact int_pow2_lt (by decide)
  hUD_lt := by decide
  hUD_Bu := by decide
  hPhiD_fit := by
    have he : 64 * FP_L_B - 1 = 639 := by decide
    unfold sdMinitD
    have hnat : 3 ^ 13 * 4500 * 2 ^ 505 < 2 ^ 639 := by
      have h1 : 3 ^ 13 * 4500 * 2 ^ 505 < 2 ^ 33 * 2 ^ 505 :=
        Nat.mul_lt_mul_of_pos_right (by decide : 3 ^ 13 * 4500 < 2 ^ 33) (Nat.pow_pos (by decide))
      rw [← pow_add] at h1
      exact Nat.lt_trans h1 (nat_pow2_lt (by decide))
    rw [he]
    have h := Int.ofNat_lt.mpr hnat
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  hd_swap_993 := by unfold fpParams1024; decide
  hd_swap_9916 := by unfold fpParams1024; decide
  halpha_50_37 := by unfold fpParams1024; norm_num
  hdet0 := hdet0
  hD_err := fun R MU D hlat inv r hr => by
    have hb := lll_bounds1024 (by omega) hkN hdet0 hrows0 hlat inv
    have hD_pos := (hb.2.2.2.2.2 r hr).1
    have hD_hi := int_lt_pow2_of_rat_lt (hb.2.2.2.2.2 r hr).2.2
    have h1000 : 1000 * D r < (2 : Int) ^ (64 * FP_L_W - 1) := by
      calc 1000 * D r < 1024 * (2 : Int) ^ 5096 :=
            lt_trans (by linarith only [hD_pos]) (mul_lt_mul_of_pos_left hD_hi (by decide))
        _ = (2 : Int) ^ 5106 := by rw [show (1024 : Int) = (2 : Int) ^ 10 by decide, ← pow_add]
        _ < (2 : Int) ^ (64 * FP_L_W - 1) := int_pow2_lt (by decide)
    have herr := hb.2.2.2.2.1 r hr
    have hlo : (9999999 / 10000000 : ℝ) * (gsSqQ R r hr : ℝ) ≤ (D r : ℝ) / (2 : ℝ) ^ FP_P := by
      have h' := Rat.cast_le (K := ℝ).mpr herr.1
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast, rat_cast_pow2 FP_P] using h'
    have hhi : (D r : ℝ) / (2 : ℝ) ^ FP_P ≤ (10000001 / 10000000 : ℝ) * (gsSqQ R r hr : ℝ) := by
      have h' := Rat.cast_le (K := ℝ).mpr herr.2
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast, rat_cast_pow2 FP_P] using h'
    exact ⟨hD_pos, h1000, hlo, hhi⟩
  hprimal_enum := fun R MU D a q hq2 hqK haq hlat inv hgslo => by
    have hpe := mkPrimalEnumArith1024 hk2 hkN hq2 hqK haq hdet0 hrows0 hlat inv hgslo
    exact ⟨hpe.1, hpe.2.1, hpe.2.2.1⟩
  hprimal_euclid := fun R MU D bestX a q haq hq2 hqK hlat inv hgslo hnz_bx hmin_bx =>
    sd_primal_euclid1024 hk2 hkN haq hq2 hqK hdet0 hrows0 hlat inv hgslo hnz_bx hmin_bx
  hpost_primal_lll := fun R R' MU D a q hq2 hqK haq hlat inv hblk hrm' =>
    sd_post_primal_lll1024 hk2 hkN hq2 hqK haq hdet0 hrows0 hlat inv hblk hrm'
  hdual_setup := fun R MU D a q hq2 hqK haq hlat inv hgslo => by
    have hb := lll_bounds1024 (by omega) hkN hdet0 hrows0 hlat inv
    have hds := mkDualSetupAndEnumArith1024 hk2 hkN hq2 hqK haq hdet0 hrows0 hlat inv hgslo
    have hbm : blockMax k a q (fromFinRow k R) ≤ sdMinitD := by
      unfold blockMax sdMinitD
      exact Finset.sup_le fun t ht => hb.2.2.2.1 (a + t) (by have := Finset.mem_range.mp ht; omega)
    exact ⟨hds.1, hds.2.1, hds.2.2.1, hds.2.2.2.1, hds.2.2.2.2.1, hbm⟩
  hdual_euclid := fun R MU D bestX a q haq hq2 hqK hlat inv hgslo hnz_bx hmin_bx =>
    sd_dual_euclid1024 hk2 hkN haq hq2 hqK hdet0 hrows0 hlat inv hgslo hnz_bx hmin_bx
  hpost_dual_lll := fun R R' MU D a q hq2 hqK haq hlat inv hblk hbm' =>
    sd_post_dual_lll1024 hk2 hkN hq2 hqK haq hdet0 hrows0 hlat inv hblk hbm'
  hlll_prof31 := fun q gsRatio hq2 hq31 _ hlll =>
    ⟨⟨chernoffSpecC13_31.toProfile (by omega) hq31 hlll, le_rfl,
      by dsimp [ChernoffSpec.toProfile, chernoffSpecC13_31]; norm_num,
      by dsimp [ChernoffSpec.toProfile, chernoffSpecC13_31, c13FZ, c13RNum, c13Rows]; norm_num⟩,
     gsLoBound_le_of_lll32 (by omega) hlll⟩
  hlll_prof32 := fun q gsRatio hq2 hq32 _ hlll =>
    ⟨⟨chernoffSpecC13_32.toProfile (by omega) hq32 hlll, le_rfl,
      by dsimp [ChernoffSpec.toProfile, chernoffSpecC13_32]; norm_num,
      by dsimp [ChernoffSpec.toProfile, chernoffSpecC13_32, c13FZ, c13RNum, c13Rows]; norm_num⟩,
     gsLoBound_le_of_lll32 hq32 hlll⟩
  hfuel1 := fun R_init R MU D hlatInit hlatR inv m hm =>
    sd_fuel1_1024 hk128 hlatInit hlatR inv hm
  hfuel3 := fun R_init R MU D hlatInit hlatR inv b1 b2 b3 hb1 hb2 hb3 =>
    sd_fuel3_1024 hk128 hlatInit hlatR inv hb1 hb2 hb3

end HermiteSVP.Gen
