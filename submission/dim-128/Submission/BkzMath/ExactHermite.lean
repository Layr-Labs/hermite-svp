import Submission.BkzMath.CohnElkies

/-!
# Exact Classical Hermite Constant Upper Bounds for `d = 2, 3, 4`

This module provides 100% clean-room formal proofs of the exact classical Hermite constants:
- `γ_2² = 4/3` (`γ_2 = 2 / √3`, rational `115471 / 100000`) via Lagrange/Gauss 2D reduction,
- `γ_3³ = 2` (`γ_3 = 2^{1/3}`, rational `125993 / 100000`) via 3D Korkine–Zolotareff reduction
  and an elementary 4-vector polynomial inequality,
- `γ_4² = 2` (`γ_4 = √2`, rational `141422 / 100000`) via Mordell's self-duality inequality
  `γ_4² ≤ γ_3³` applied to `B` and `B⁻ᵀ` using 3×3 Cholesky factorization on `u^⊥`.

Every theorem is also exported with the exact upper-triangular matrix signature of
`CohnElkiesCert.checkCeCertI_sound`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz.ExactHermite

open scoped BigOperators Nat
open Matrix

/-! ## Section 1: Euclidean Vector, Matrix, and Gram-Determinant Helpers -/

private def vecNormSq {d : Nat} (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (x i) ^ 2

private def vecDot {d : Nat} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

private def matVec {d : Nat} (B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℤ) : Fin d → ℝ :=
  fun i => ∑ j : Fin d, B i j * (v j : ℝ)

private theorem vecNormSq_nonneg {d : Nat} (x : Fin d → ℝ) : 0 ≤ vecNormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem vecNormSq_eq_zero {d : Nat} {x : Fin d → ℝ} :
    vecNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp h0
  · rintro rfl; simp [vecNormSq]

private theorem vecDot_comm {d : Nat} (x y : Fin d → ℝ) : vecDot x y = vecDot y x := by
  dsimp only [vecDot]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem det_map_intCast {d : Nat} (U : Matrix (Fin d) (Fin d) ℤ) :
    (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) := by
  have h := RingHom.map_det (Int.castRingHom ℝ) U
  exact h.symm

private theorem det_inv_real {d : Nat} (B : Matrix (Fin d) (Fin d) ℝ) :
    B⁻¹.det = B.det⁻¹ := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

private theorem int_dvd_gcd_cast {k a b : ℤ} (ha : k ∣ a) (hb : k ∣ b) :
    k ∣ (Int.gcd a b : ℤ) := by
  rw [Int.gcd_eq_gcd_ab a b]
  exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)

private theorem gram3_det_block12 (v0 v1 v2 : Fin 3 → ℝ)
    (h01 : vecDot v0 v1 = 0) (h02 : vecDot v0 v2 = 0) :
    (Matrix.of (fun (i j : Fin 3) => match j.val with | 0 => v0 i | 1 => v1 i | _ => v2 i)).det ^ 2 =
      vecNormSq v0 * (vecNormSq v1 * vecNormSq v2 - (vecDot v1 v2) ^ 2) := by
  set M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of (fun (i j : Fin 3) => match j.val with | 0 => v0 i | 1 => v1 i | _ => v2 i)
  have hgram : (M.transpose * M).det = M.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  rw [← hgram, Matrix.det_fin_three]
  have h00 : (M.transpose * M) 0 0 = vecNormSq v0 := by
    simp [M, Matrix.mul_apply, Function.swap, vecNormSq, sq, Fin.sum_univ_three]
  have h11 : (M.transpose * M) 1 1 = vecNormSq v1 := by
    simp [M, Matrix.mul_apply, Function.swap, vecNormSq, sq, Fin.sum_univ_three]
  have h22 : (M.transpose * M) 2 2 = vecNormSq v2 := by
    simp [M, Matrix.mul_apply, Function.swap, vecNormSq, sq, Fin.sum_univ_three]
  have h01' : (M.transpose * M) 0 1 = 0 := by
    have : (M.transpose * M) 0 1 = vecDot v0 v1 := by
      simp [M, Matrix.mul_apply, Function.swap, vecDot, Fin.sum_univ_three]
    rw [this, h01]
  have h10' : (M.transpose * M) 1 0 = 0 := by
    have : (M.transpose * M) 1 0 = vecDot v1 v0 := by
      simp [M, Matrix.mul_apply, Function.swap, vecDot, Fin.sum_univ_three]
    rw [this, vecDot_comm, h01]
  have h02' : (M.transpose * M) 0 2 = 0 := by
    have : (M.transpose * M) 0 2 = vecDot v0 v2 := by
      simp [M, Matrix.mul_apply, Function.swap, vecDot, Fin.sum_univ_three]
    rw [this, h02]
  have h20' : (M.transpose * M) 2 0 = 0 := by
    have : (M.transpose * M) 2 0 = vecDot v2 v0 := by
      simp [M, Matrix.mul_apply, Function.swap, vecDot, Fin.sum_univ_three]
    rw [this, vecDot_comm, h02]
  have h12' : (M.transpose * M) 1 2 = vecDot v1 v2 := by
    simp [M, Matrix.mul_apply, Function.swap, vecDot, Fin.sum_univ_three]
  have h21' : (M.transpose * M) 2 1 = vecDot v1 v2 := by
    have : (M.transpose * M) 2 1 = vecDot v2 v1 := by
      simp [M, Matrix.mul_apply, Function.swap, vecDot, Fin.sum_univ_three]
    rw [this, vecDot_comm]
  rw [h00, h11, h22, h01', h10', h02', h20', h12', h21']
  ring

private theorem gram3_det_diag (v0 v1 v2 : Fin 3 → ℝ)
    (h01 : vecDot v0 v1 = 0) (h02 : vecDot v0 v2 = 0) (h12 : vecDot v1 v2 = 0) :
    (Matrix.of (fun (i j : Fin 3) => match j.val with | 0 => v0 i | 1 => v1 i | _ => v2 i)).det ^ 2 =
      vecNormSq v0 * vecNormSq v1 * vecNormSq v2 := by
  rw [gram3_det_block12 v0 v1 v2 h01 h02, h12]; ring

private theorem gram4_det_block13 (u0 : Fin 4 → ℝ) (c : Fin 3 → Fin 4 → ℝ)
    (hu : vecNormSq u0 = 1) (ho : ∀ a : Fin 3, vecDot (c a) u0 = 0) :
    (Matrix.of (fun (i j : Fin 4) => Fin.cases (u0 i) (fun a => c a i) j)).det ^ 2 =
      (Matrix.of (fun a b : Fin 3 => vecDot (c a) (c b))).det := by
  set M : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of (fun (i j : Fin 4) => Fin.cases (u0 i) (fun a => c a i) j)
  have hgram : (M.transpose * M).det = M.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  rw [← hgram]
  have hM00 : (M.transpose * M) 0 0 = 1 := by
    have : (M.transpose * M) 0 0 = vecNormSq u0 := by
      simp [M, Matrix.mul_apply, Function.swap, vecNormSq, sq]
    rw [this, hu]
  have hM0s : ∀ a : Fin 3, (M.transpose * M) 0 a.succ = 0 := fun a => by
    have : (M.transpose * M) 0 a.succ = vecDot u0 (c a) := by
      simp [M, Matrix.mul_apply, Function.swap, vecDot]
    rw [this, vecDot_comm, ho a]
  have hMss : ∀ a b : Fin 3, (M.transpose * M) a.succ b.succ = vecDot (c a) (c b) := fun a b => by
    simp [M, Matrix.mul_apply, Function.swap, vecDot]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h01 : (M.transpose * M) 0 1 = 0 := hM0s 0
  have h02 : (M.transpose * M) 0 2 = 0 := hM0s 1
  have h03 : (M.transpose * M) 0 3 = 0 := hM0s 2
  rw [hM00, h01, h02, h03]
  simp only [Fin.val_zero, pow_zero, one_mul, zero_mul, mul_zero, add_zero]
  have hsub : (M.transpose * M).submatrix Fin.succ (Fin.succAbove 0) =
      Matrix.of (fun a b : Fin 3 => vecDot (c a) (c b)) := by
    ext a b
    simpa [Matrix.submatrix, Fin.succAbove] using hMss a b
  rw [hsub]

private theorem cauchy_schwarz_fin {d : Nat} (a b : Fin d → ℝ) :
    (∑ i : Fin d, a i * b i) ^ 2 ≤ (∑ i : Fin d, (a i) ^ 2) * (∑ i : Fin d, (b i) ^ 2) := by
  have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      (∑ i : Fin d, ∑ j : Fin d, (a i * b j - a j * b i) ^ 2) =
        2 * (∑ i : Fin d, (a i) ^ 2) * (∑ j : Fin d, (b j) ^ 2) -
          2 * (∑ i : Fin d, a i * b i) ^ 2 := by
    have h1 : ∀ i : Fin d,
        (∑ j : Fin d, (a i * b j - a j * b i) ^ 2) =
          (a i) ^ 2 * (∑ j : Fin d, (b j) ^ 2) -
            (2 * a i * b i) * (∑ j : Fin d, a j * b j) +
            (b i) ^ 2 * (∑ j : Fin d, (a j) ^ 2) := by
      intro i
      have hpt : ∀ j : Fin d,
          (a i * b j - a j * b i) ^ 2 =
            (a i) ^ 2 * (b j) ^ 2 - (2 * a i * b i) * (a j * b j) + (b i) ^ 2 * (a j) ^ 2 :=
        fun j => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have h2 : (∑ i : Fin d, 2 * a i * b i) = 2 * ∑ i : Fin d, a i * b i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h2]; ring
  linarith

private theorem matVec_ne_zero {d : Nat} {B : Matrix (Fin d) (Fin d) ℝ} (hdet : B.det ≠ 0)
    {v : Fin d → ℤ} (hv : v ≠ 0) : matVec B v ≠ 0 := by
  intro h0
  apply hv
  have hmul : B.mulVec (fun j => (v j : ℝ)) = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct, matVec] using congrFun h0 i
  have hinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hdet)
  have hvR : (fun j : Fin d => (v j : ℝ)) = 0 := by
    calc
      (fun j : Fin d => (v j : ℝ)) = (1 : Matrix (Fin d) (Fin d) ℝ).mulVec (fun j => (v j : ℝ)) := by simp
      _ = (B⁻¹ * B).mulVec (fun j => (v j : ℝ)) := by rw [hinv]
      _ = B⁻¹.mulVec (B.mulVec (fun j => (v j : ℝ))) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  ext j
  have hj : (v j : ℝ) = 0 := congrFun hvR j
  exact_mod_cast hj

private theorem matVec_normSq_pos {d : Nat} {B : Matrix (Fin d) (Fin d) ℝ} (hdet : B.det ≠ 0)
    {v : Fin d → ℤ} (hv : v ≠ 0) : 0 < vecNormSq (matVec B v) := by
  have hnn := vecNormSq_nonneg (matVec B v)
  have hne : vecNormSq (matVec B v) ≠ 0 := fun h => matVec_ne_zero hdet hv (vecNormSq_eq_zero.mp h)
  exact lt_of_le_of_ne hnn hne.symm

private theorem exists_shortest_mat {d : Nat} (hd : 0 < d) (B : Matrix (Fin d) (Fin d) ℝ)
    (hdet : B.det ≠ 0) :
    ∃ v0 : Fin d → ℤ, v0 ≠ 0 ∧ ∀ v : Fin d → ℤ, v ≠ 0 →
      vecNormSq (matVec B v0) ≤ vecNormSq (matVec B v) := by
  have hinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hdet)
  let e0 : Fin d → ℤ := fun i => if i.val = 0 then 1 else 0
  have he0_ne : e0 ≠ 0 := by
    intro h; have := congrFun h ⟨0, hd⟩; simp [e0] at this
  let C : ℝ := vecNormSq (matVec B e0)
  let K : ℝ := ∑ i : Fin d, ∑ j : Fin d, (B⁻¹ i j) ^ 2
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC_nn : 0 ≤ C := vecNormSq_nonneg _
  let M : ℤ := (Nat.ceil (Real.sqrt (K * C)) : ℤ) + 1
  let box : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => Finset.Icc (-M) M)
  have hsub : ∀ v : Fin d → ℤ, vecNormSq (matVec B v) ≤ C → v ∈ box := by
    intro v hv
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hvi : (v i : ℝ) = ∑ j : Fin d, B⁻¹ i j * matVec B v j := by
      have hmul : B⁻¹.mulVec (B.mulVec (fun j => (v j : ℝ))) = fun j => (v j : ℝ) := by
        calc
          B⁻¹.mulVec (B.mulVec (fun j => (v j : ℝ)))
              = (B⁻¹ * B).mulVec (fun j => (v j : ℝ)) := Matrix.mulVec_mulVec _ _ _
          _ = fun j => (v j : ℝ) := by rw [hinv, Matrix.one_mulVec]
      have hi := congrFun hmul i
      simpa [Matrix.mulVec, dotProduct, matVec] using hi.symm
    have hcs := cauchy_schwarz_fin (fun j => B⁻¹ i j) (matVec B v)
    rw [← hvi] at hcs
    have hrow_le : (∑ j : Fin d, (B⁻¹ i j) ^ 2) ≤ K :=
      Finset.single_le_sum (f := fun r : Fin d => ∑ j : Fin d, (B⁻¹ r j) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hsq : ((v i : ℝ)) ^ 2 ≤ K * C :=
      hcs.trans (mul_le_mul hrow_le hv (vecNormSq_nonneg _) hK_nn)
    have habs : |(v i : ℝ)| ≤ Real.sqrt (K * C) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    have hM_ge : Real.sqrt (K * C) ≤ (M : ℝ) := by
      dsimp only [M]; push_cast; linarith [Nat.le_ceil (Real.sqrt (K * C))]
    have h1 : -(M : ℝ) ≤ (v i : ℝ) ∧ (v i : ℝ) ≤ (M : ℝ) := abs_le.mp (habs.trans hM_ge)
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  let S : Finset (Fin d → ℤ) := box.erase 0
  have hSne : S.Nonempty := ⟨e0, Finset.mem_erase.mpr ⟨he0_ne, hsub e0 le_rfl⟩⟩
  obtain ⟨v0, hv0S, hv0_min⟩ := S.exists_min_image (fun v => vecNormSq (matVec B v)) hSne
  have hv0_ne : v0 ≠ 0 := (Finset.mem_erase.mp hv0S).1
  refine ⟨v0, hv0_ne, fun v hv => ?_⟩
  by_cases hle : vecNormSq (matVec B v) ≤ C
  · exact hv0_min v (Finset.mem_erase.mpr ⟨hv, hsub v hle⟩)
  · have hv0_le : vecNormSq (matVec B v0) ≤ C :=
      hv0_min e0 (Finset.mem_erase.mpr ⟨he0_ne, hsub e0 le_rfl⟩)
    linarith

private theorem shortest_primitive {d : Nat} {B : Matrix (Fin d) (Fin d) ℝ} (hdet : B.det ≠ 0)
    {v0 : Fin d → ℤ} (hv0 : v0 ≠ 0)
    (hmin : ∀ v : Fin d → ℤ, v ≠ 0 → vecNormSq (matVec B v0) ≤ vecNormSq (matVec B v)) :
    ∀ k : ℤ, k ≠ 0 → (∀ i : Fin d, k ∣ v0 i) → k = 1 ∨ k = -1 := by
  intro k hk hdiv
  let w : Fin d → ℤ := fun i => v0 i / k
  have hv0_eq : ∀ i : Fin d, v0 i = k * w i := fun i => by
    dsimp only [w]; exact (Int.mul_ediv_cancel' (hdiv i)).symm
  have hw_ne : w ≠ 0 := by
    intro h0; apply hv0; ext i; rw [hv0_eq i, h0]; simp
  have hnorm_eq : vecNormSq (matVec B v0) = (k : ℝ) ^ 2 * vecNormSq (matVec B w) := by
    dsimp only [vecNormSq, matVec]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrow : (∑ j : Fin d, B i j * (v0 j : ℝ)) = (k : ℝ) * ∑ j : Fin d, B i j * (w j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [hv0_eq j, Int.cast_mul]; ring
    rw [hrow, mul_pow]
  have hw_pos : 0 < vecNormSq (matVec B w) := matVec_normSq_pos hdet hw_ne
  have hle := hmin w hw_ne
  rw [hnorm_eq] at hle
  have hk2 : (k : ℝ) ^ 2 ≤ 1 := by nlinarith
  have hk2Z : k * k ≤ 1 := by
    have : ((k * k : ℤ) : ℝ) ≤ (1 : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  by_contra hnot
  push Not at hnot
  have hk_cases : k ≥ 2 ∨ k ≤ -2 := by omega
  rcases hk_cases with hge | hle' <;> nlinarith

private theorem exists_round_int (r : ℝ) : ∃ k : ℤ, |r - (k : ℝ)| ≤ 1 / 2 := by
  refine ⟨⌊r + 1 / 2⌋, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := Int.floor_le (r + 1 / 2); linarith
  · have h := Int.lt_floor_add_one (r + 1 / 2); linarith

/-! ## Section 2: Unimodular Extension of Primitive Vectors (`d = 2, 3, 4`) -/

private theorem unimodular_extend_2 (v : Fin 2 → ℤ)
    (hprim : ∀ k : ℤ, k ≠ 0 → (∀ i : Fin 2, k ∣ v i) → k = 1 ∨ k = -1) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, (∀ i : Fin 2, U i 0 = v i) ∧ U.det = 1 := by
  have hgcd : (Int.gcd (v 0) (v 1) : ℤ) = 1 := by
    set g : Nat := Int.gcd (v 0) (v 1)
    have hg_ne : (g : ℤ) ≠ 0 := by
      intro h0
      have hg0 : g = 0 := by exact_mod_cast h0
      have hv0 : v 0 = 0 := (Int.gcd_eq_zero_iff.mp hg0).1
      have hv1 : v 1 = 0 := (Int.gcd_eq_zero_iff.mp hg0).2
      have h2 := hprim 2 (by omega) (fun i => by fin_cases i <;> simp [hv0, hv1])
      omega
    have hdiv : ∀ i : Fin 2, (g : ℤ) ∣ v i := fun i => by
      fin_cases i
      · exact Int.gcd_dvd_left (v 0) (v 1)
      · exact Int.gcd_dvd_right (v 0) (v 1)
    rcases hprim (g : ℤ) hg_ne hdiv with h1 | hm1
    · exact h1
    · omega
  let a : ℤ := Int.gcdA (v 0) (v 1)
  let b : ℤ := Int.gcdB (v 0) (v 1)
  have hbez : v 0 * a + v 1 * b = 1 := by
    have := Int.gcd_eq_gcd_ab (v 0) (v 1)
    linarith
  refine ⟨!![v 0, -b; v 1, a], ?_, ?_⟩
  · intro i; fin_cases i <;> rfl
  · rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]; linarith

private theorem unimodular_extend_3 (v : Fin 3 → ℤ)
    (hprim : ∀ k : ℤ, k ≠ 0 → (∀ i : Fin 3, k ∣ v i) → k = 1 ∨ k = -1) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℤ, (∀ i : Fin 3, U i 0 = v i) ∧ U.det = 1 := by
  set g : Nat := Int.gcd (v 0) (v 1)
  by_cases hg0 : g = 0
  · have hv0 : v 0 = 0 := (Int.gcd_eq_zero_iff.mp hg0).1
    have hv1 : v 1 = 0 := (Int.gcd_eq_zero_iff.mp hg0).2
    have hv2_ne : v 2 ≠ 0 := by
      intro h0
      have := hprim 2 (by omega) (fun i => by fin_cases i <;> simp [hv0, hv1, h0])
      omega
    have hv2_pm : v 2 = 1 ∨ v 2 = -1 :=
      hprim (v 2) hv2_ne (fun i => by fin_cases i <;> simp [hv0, hv1])
    refine ⟨!![0, 1, 0; 0, 0, v 2; v 2, 0, 0], ?_, ?_⟩
    · intro i; fin_cases i <;> simp [hv0, hv1]
    · rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hv2_pm with h | h <;> simp [h]
  · have hg_pos : (g : ℤ) ≠ 0 := by exact_mod_cast hg0
    let q0 : ℤ := v 0 / (g : ℤ)
    let q1 : ℤ := v 1 / (g : ℤ)
    have hq0 : v 0 = (g : ℤ) * q0 := (Int.mul_ediv_cancel' (Int.gcd_dvd_left (v 0) (v 1))).symm
    have hq1 : v 1 = (g : ℤ) * q1 := (Int.mul_ediv_cancel' (Int.gcd_dvd_right (v 0) (v 1))).symm
    have hq_prim : ∀ k : ℤ, k ≠ 0 → (∀ i : Fin 2, k ∣ ![q0, q1] i) → k = 1 ∨ k = -1 := by
      intro k hk hdiv
      have hdiv0 : k * (g : ℤ) ∣ v 0 := by
        rcases hdiv 0 with ⟨c, hc⟩; exact ⟨c, by simp at hc; rw [hq0, hc]; ring⟩
      have hdiv1 : k * (g : ℤ) ∣ v 1 := by
        rcases hdiv 1 with ⟨c, hc⟩; exact ⟨c, by simp at hc; rw [hq1, hc]; ring⟩
      have hdvd_g : k * (g : ℤ) ∣ (g : ℤ) := int_dvd_gcd_cast hdiv0 hdiv1
      rcases hdvd_g with ⟨c, hc⟩
      have hkc : k * c = 1 := by
        have : (g : ℤ) * (k * c) = (g : ℤ) * 1 := by linarith
        exact mul_left_cancel₀ hg_pos this
      have habs : Int.natAbs k * Int.natAbs c = 1 := by
        have := congrArg Int.natAbs hkc; simpa [Int.natAbs_mul] using this
      have hk1 : Int.natAbs k = 1 := Nat.eq_one_of_mul_eq_one_right habs
      omega
    obtain ⟨M, hMcol, hMdet⟩ := unimodular_extend_2 ![q0, q1] hq_prim
    have hgv2_gcd : (Int.gcd (g : ℤ) (v 2) : ℤ) = 1 := by
      set g2 : Nat := Int.gcd (g : ℤ) (v 2)
      have hg2_ne : (g2 : ℤ) ≠ 0 := by
        intro h0
        have := (Int.gcd_eq_zero_iff.mp (by exact_mod_cast h0 : g2 = 0)).1
        exact hg_pos this
      have hdiv : ∀ i : Fin 3, (g2 : ℤ) ∣ v i := fun i => by
        fin_cases i
        · exact (Int.gcd_dvd_left (g : ℤ) (v 2)).trans (Int.gcd_dvd_left (v 0) (v 1))
        · exact (Int.gcd_dvd_left (g : ℤ) (v 2)).trans (Int.gcd_dvd_right (v 0) (v 1))
        · exact Int.gcd_dvd_right (g : ℤ) (v 2)
      rcases hprim (g2 : ℤ) hg2_ne hdiv with h1 | hm1
      · exact h1
      · omega
    let c : ℤ := Int.gcdA (g : ℤ) (v 2)
    let e : ℤ := Int.gcdB (g : ℤ) (v 2)
    have hbez2 : (g : ℤ) * c + v 2 * e = 1 := by
      have := Int.gcd_eq_gcd_ab (g : ℤ) (v 2)
      linarith
    have hM00 : M 0 0 = q0 := by simpa using hMcol 0
    have hM10 : M 1 0 = q1 := by simpa using hMcol 1
    have hMdet_exp : q0 * M 1 1 - M 0 1 * q1 = 1 := by
      rw [Matrix.det_fin_two, hM00, hM10] at hMdet; exact hMdet
    refine ⟨!![v 0, M 0 1, -e * q0; v 1, M 1 1, -e * q1; v 2, 0, c], ?_, ?_⟩
    · intro i; fin_cases i <;> rfl
    · rw [Matrix.det_fin_three]
      simp [Fin.isValue]
      rw [hq0, hq1]
      linear_combination ((g : ℤ) * c + v 2 * e) * hMdet_exp + hbez2

private theorem unimodular_extend_4 (v : Fin 4 → ℤ)
    (hprim : ∀ k : ℤ, k ≠ 0 → (∀ i : Fin 4, k ∣ v i) → k = 1 ∨ k = -1) :
    ∃ U : Matrix (Fin 4) (Fin 4) ℤ, (∀ i : Fin 4, U i 0 = v i) ∧ U.det = 1 := by
  set g01 : Nat := Int.gcd (v 0) (v 1)
  set g : Nat := Int.gcd (g01 : ℤ) (v 2)
  by_cases hg0 : g = 0
  · have hg01_0 : g01 = 0 := by
      have := (Int.gcd_eq_zero_iff.mp hg0).1; exact_mod_cast this
    have hv0 : v 0 = 0 := (Int.gcd_eq_zero_iff.mp hg01_0).1
    have hv1 : v 1 = 0 := (Int.gcd_eq_zero_iff.mp hg01_0).2
    have hv2 : v 2 = 0 := (Int.gcd_eq_zero_iff.mp hg0).2
    have hv3_ne : v 3 ≠ 0 := by
      intro h0
      have := hprim 2 (by omega) (fun i => by fin_cases i <;> simp [hv0, hv1, hv2, h0])
      omega
    have hv3_pm : v 3 = 1 ∨ v 3 = -1 :=
      hprim (v 3) hv3_ne (fun i => by fin_cases i <;> simp [hv0, hv1, hv2])
    refine ⟨!![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -v 3; v 3, 0, 0, 0], ?_, ?_⟩
    · intro i; fin_cases i <;> simp [hv0, hv1, hv2]
    · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      rcases hv3_pm with h | h <;> (rw [h]; decide)
  · have hg_pos : (g : ℤ) ≠ 0 := by exact_mod_cast hg0
    have hd0 : (g : ℤ) ∣ v 0 :=
      (Int.gcd_dvd_left (g01 : ℤ) (v 2)).trans (Int.gcd_dvd_left (v 0) (v 1))
    have hd1 : (g : ℤ) ∣ v 1 :=
      (Int.gcd_dvd_left (g01 : ℤ) (v 2)).trans (Int.gcd_dvd_right (v 0) (v 1))
    have hd2 : (g : ℤ) ∣ v 2 := Int.gcd_dvd_right (g01 : ℤ) (v 2)
    let q : Fin 3 → ℤ := fun i => v i.castSucc / (g : ℤ)
    have hq0 : v 0 = (g : ℤ) * q 0 := (Int.mul_ediv_cancel' hd0).symm
    have hq1 : v 1 = (g : ℤ) * q 1 := (Int.mul_ediv_cancel' hd1).symm
    have hq2 : v 2 = (g : ℤ) * q 2 := (Int.mul_ediv_cancel' hd2).symm
    have hq_prim : ∀ k : ℤ, k ≠ 0 → (∀ i : Fin 3, k ∣ q i) → k = 1 ∨ k = -1 := by
      intro k hk hdiv
      have hdiv0 : k * (g : ℤ) ∣ v 0 := by
        rcases hdiv 0 with ⟨c, hc⟩; exact ⟨c, by rw [hq0, hc]; ring⟩
      have hdiv1 : k * (g : ℤ) ∣ v 1 := by
        rcases hdiv 1 with ⟨c, hc⟩; exact ⟨c, by rw [hq1, hc]; ring⟩
      have hdiv2 : k * (g : ℤ) ∣ v 2 := by
        rcases hdiv 2 with ⟨c, hc⟩; exact ⟨c, by rw [hq2, hc]; ring⟩
      have hdvd_g01 : k * (g : ℤ) ∣ (g01 : ℤ) := int_dvd_gcd_cast hdiv0 hdiv1
      have hdvd_g : k * (g : ℤ) ∣ (g : ℤ) := int_dvd_gcd_cast hdvd_g01 hdiv2
      rcases hdvd_g with ⟨c, hc⟩
      have hkc : k * c = 1 := by
        have : (g : ℤ) * (k * c) = (g : ℤ) * 1 := by linarith
        exact mul_left_cancel₀ hg_pos this
      have habs : Int.natAbs k * Int.natAbs c = 1 := by
        have := congrArg Int.natAbs hkc; simpa [Int.natAbs_mul] using this
      have hk1 : Int.natAbs k = 1 := Nat.eq_one_of_mul_eq_one_right habs
      omega
    obtain ⟨M, hMcol, hMdet⟩ := unimodular_extend_3 q hq_prim
    have hgv3_gcd : (Int.gcd (g : ℤ) (v 3) : ℤ) = 1 := by
      set g3 : Nat := Int.gcd (g : ℤ) (v 3)
      have hg3_ne : (g3 : ℤ) ≠ 0 := by
        intro h0
        have := (Int.gcd_eq_zero_iff.mp (by exact_mod_cast h0 : g3 = 0)).1
        exact hg_pos this
      have hdiv : ∀ i : Fin 4, (g3 : ℤ) ∣ v i := fun i => by
        fin_cases i
        · exact (Int.gcd_dvd_left (g : ℤ) (v 3)).trans hd0
        · exact (Int.gcd_dvd_left (g : ℤ) (v 3)).trans hd1
        · exact (Int.gcd_dvd_left (g : ℤ) (v 3)).trans hd2
        · exact Int.gcd_dvd_right (g : ℤ) (v 3)
      rcases hprim (g3 : ℤ) hg3_ne hdiv with h1 | hm1
      · exact h1
      · omega
    let c : ℤ := Int.gcdA (g : ℤ) (v 3)
    let e : ℤ := Int.gcdB (g : ℤ) (v 3)
    have hbez3 : (g : ℤ) * c + v 3 * e = 1 := by
      have := Int.gcd_eq_gcd_ab (g : ℤ) (v 3)
      linarith
    have hM00 : M 0 0 = q 0 := hMcol 0
    have hM10 : M 1 0 = q 1 := hMcol 1
    have hM20 : M 2 0 = q 2 := hMcol 2
    rw [Matrix.det_fin_three, hM00, hM10, hM20] at hMdet
    let U : Matrix (Fin 4) (Fin 4) ℤ :=
      !![v 0, M 0 1, M 0 2, -e * q 0;
         v 1, M 1 1, M 1 2, -e * q 1;
         v 2, M 2 1, M 2 2, -e * q 2;
         v 3, 0,     0,     c]
    refine ⟨U, ?_, ?_⟩
    · intro i; fin_cases i <;> rfl
    · rw [Matrix.det_succ_row U 3, Fin.sum_univ_four]
      simp [U, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, Fin.isValue]
      rw [hq0, hq1, hq2]
      linear_combination ((g : ℤ) * c + v 3 * e) * hMdet + hbez3

/-! ## Section 3: Exact `d = 2` Bound (`γ_2² = 4/3`) -/

/-- Exact 2D Hermite bound `λ₁(B)² ≤ (2 / √3) * |det B|` for any invertible 2×2 matrix `B`. -/
theorem exactHermite_2_mat (B : Matrix (Fin 2) (Fin 2) ℝ) (hdet : B.det ≠ 0) :
    ∃ v : Fin 2 → ℤ, v ≠ 0 ∧
      vecNormSq (matVec B v) ≤ (2 / Real.sqrt 3) * (B.det ^ 2) ^ ((1 : ℝ) / (2 : ℝ)) := by
  obtain ⟨v0, hv0_ne, hv0_min⟩ := exists_shortest_mat (by norm_num : 0 < 2) B hdet
  have hprim := shortest_primitive hdet hv0_ne hv0_min
  obtain ⟨U, hUcol, hUdet⟩ := unimodular_extend_2 v0 hprim
  let b1 : Fin 2 → ℝ := matVec B v0
  let u2 : Fin 2 → ℤ := fun i => U i 1
  let b2 : Fin 2 → ℝ := matVec B u2
  have hb1_pos : 0 < vecNormSq b1 := matVec_normSq_pos hdet hv0_ne
  let μ : ℝ := vecDot b1 b2 / vecNormSq b1
  obtain ⟨k, hk⟩ := exists_round_int μ
  let w : Fin 2 → ℤ := fun i => u2 i - k * v0 i
  have hw_ne : w ≠ 0 := by
    intro h0
    have hcol : ∀ i : Fin 2, U i 1 = k * U i 0 := fun i => by
      have hi := congrFun h0 i
      simp only [w, u2, Pi.zero_apply] at hi
      rw [hUcol i]; linarith
    have hdet0 : U.det = 0 := by
      rw [Matrix.det_fin_two, hcol 0, hcol 1]; ring
    rw [hUdet] at hdet0; omega
  have hbw : ∀ i : Fin 2, matVec B w i = b2 i - (k : ℝ) * b1 i := fun i => by
    dsimp only [matVec, b1, b2, w, u2]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  have hdet_eq : b1 0 * b2 1 - b1 1 * b2 0 = B.det := by
    have hBU : (B * U.map (Int.cast : ℤ → ℝ)).det = B.det := by
      rw [Matrix.det_mul, det_map_intCast, hUdet, Int.cast_one, mul_one]
    rw [Matrix.det_fin_two] at hBU
    have hc00 : (B * U.map (Int.cast : ℤ → ℝ)) 0 0 = b1 0 := by
      simp [Matrix.mul_apply, b1, matVec, hUcol, Fin.sum_univ_two]
    have hc10 : (B * U.map (Int.cast : ℤ → ℝ)) 1 0 = b1 1 := by
      simp [Matrix.mul_apply, b1, matVec, hUcol, Fin.sum_univ_two]
    have hc01 : (B * U.map (Int.cast : ℤ → ℝ)) 0 1 = b2 0 := by
      simp [Matrix.mul_apply, b2, matVec, u2, Fin.sum_univ_two]
    have hc11 : (B * U.map (Int.cast : ℤ → ℝ)) 1 1 = b2 1 := by
      simp [Matrix.mul_apply, b2, matVec, u2, Fin.sum_univ_two]
    rw [hc00, hc10, hc01, hc11] at hBU
    linarith
  -- 2D Lagrange identity: `‖b1‖² ‖b2 - k b1‖² = (μ - k)² ‖b1‖⁴ + (det B)²`
  have hlag : vecNormSq b1 * vecNormSq (matVec B w) =
      (μ - (k : ℝ)) ^ 2 * (vecNormSq b1) ^ 2 + B.det ^ 2 := by
    have hμ : vecDot b1 b2 = μ * vecNormSq b1 := (div_mul_cancel₀ _ hb1_pos.ne').symm
    have hbw0 := hbw 0
    have hbw1 := hbw 1
    rw [← hdet_eq]
    have hpure :
        vecNormSq b1 * vecNormSq (matVec B w) =
          (vecDot b1 b2 - (k : ℝ) * vecNormSq b1) ^ 2 + (b1 0 * b2 1 - b1 1 * b2 0) ^ 2 := by
      dsimp only [vecNormSq, vecDot]
      simp only [Fin.sum_univ_two, hbw0, hbw1]
      ring
    rw [hpure, hμ]
    ring
  have hmin_w : vecNormSq b1 ≤ vecNormSq (matVec B w) := hv0_min w hw_ne
  have hμk_sq : (μ - (k : ℝ)) ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs (μ - (k : ℝ))]; nlinarith [abs_nonneg (μ - (k : ℝ))]
  have hsq_le : (3 / 4 : ℝ) * (vecNormSq b1) ^ 2 ≤ B.det ^ 2 := by
    have h1 : (vecNormSq b1) ^ 2 ≤ vecNormSq b1 * vecNormSq (matVec B w) := by nlinarith
    rw [hlag] at h1
    nlinarith [sq_nonneg (vecNormSq b1)]
  refine ⟨v0, hv0_ne, ?_⟩
  have hrt3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpow : (B.det ^ 2) ^ ((1 : ℝ) / (2 : ℝ)) = Real.sqrt (B.det ^ 2) := by
    rw [Real.sqrt_eq_rpow]
  rw [hpow]
  have hsq_rhs : (vecNormSq b1) ^ 2 ≤ ((2 / Real.sqrt 3) * Real.sqrt (B.det ^ 2)) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt (sq_nonneg _)]
    linarith
  have hrhs_nn : 0 ≤ (2 / Real.sqrt 3) * Real.sqrt (B.det ^ 2) := by positivity
  nlinarith [vecNormSq_nonneg b1]

/-! ## Section 4: Exact `d = 3` Bound (`γ_3³ = 2`) -/

/-- Pure-algebraic 3D Korkine–Zolotareff core inequality: `Y * Z ≥ 1 / 2`. -/
private theorem kz3_core_ineq {x Y u t Z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hB2 : 1 ≤ x ^ 2 + Y)
    (hu0 : -1 / 2 ≤ u) (hu1 : u ≤ 1 / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (hB : (1 - t ^ 2) * Y ≤ Z)
    (hC : 1 ≤ u ^ 2 + t ^ 2 * Y + Z)
    (hD : 1 ≤ (u - x) ^ 2 + (1 - t) ^ 2 * Y + Z)
    (hE : 1 ≤ (u - x + 1) ^ 2 + (1 - t) ^ 2 * Y + Z) :
    1 / 2 ≤ Y * Z := by
  have hY34 : 3 / 4 ≤ Y := by nlinarith
  by_cases hY67 : 6 / 7 ≤ Y
  · have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
    have hZ34 : (3 / 4 : ℝ) * Y ≤ Z := by nlinarith
    nlinarith
  by_cases ht13 : t ≤ 1 / 3
  · have ht2 : t ^ 2 ≤ 1 / 9 := by nlinarith
    have hZ89 : (8 / 9 : ℝ) * Y ≤ Z := by nlinarith
    nlinarith
  have hCD : 3 / 4 + x / 2 - x ^ 2 / 2 - (1 / 2) * (1 - 2 * t + 2 * t ^ 2) * Y ≤ Z := by
    by_cases hu_split : x - 1 / 2 ≤ u
    · have hu_id : u ^ 2 + (u - x) ^ 2 ≤ 1 / 2 - x + x ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ 1 / 2 - u by linarith) (show 0 ≤ u - (x - 1 / 2) by linarith)]
      linarith
    · have hu_id : u ^ 2 + (u - x + 1) ^ 2 ≤ 1 / 2 - x + x ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ u + 1 / 2 by linarith) (show 0 ≤ (x - 1 / 2) - u by linarith)]
      linarith
  have ht_quad : 1 - 2 * t + 2 * t ^ 2 ≤ 5 / 9 := by
    nlinarith [mul_nonneg (show 0 ≤ t - 1 / 3 by linarith) (show 0 ≤ 2 / 3 - t by linarith)]
  have hx_quad : (1 - Y) / 2 ≤ x / 2 - x ^ 2 / 2 := by
    nlinarith [mul_nonneg hx0 (show 0 ≤ 1 / 2 - x by linarith)]
  have hZ_lin : 5 / 4 - (7 / 9) * Y ≤ Z := by nlinarith
  have hfact : 0 ≤ (4 * Y - 3) * (6 - 7 * Y) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Exact 3D Hermite bound `λ₁(B)² ≤ 2^{1/3} * (det B²)^{1/3}` for any invertible 3×3 matrix `B`. -/
theorem exactHermite_3_mat (B : Matrix (Fin 3) (Fin 3) ℝ) (hdet : B.det ≠ 0) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧
      vecNormSq (matVec B v) ≤ (2 : ℝ) ^ ((1 : ℝ) / (3 : ℝ)) * (B.det ^ 2) ^ ((1 : ℝ) / (3 : ℝ)) := by
  -- Step 1: Extract shortest vector `v1` and unimodularly extend to `B1 = B * U1`
  obtain ⟨v1, hv1_ne, hv1_min⟩ := exists_shortest_mat (by norm_num : 0 < 3) B hdet
  obtain ⟨U1, hU1col, hU1det⟩ := unimodular_extend_3 v1 (shortest_primitive hdet hv1_ne hv1_min)
  let B1 : Matrix (Fin 3) (Fin 3) ℝ := B * U1.map (Int.cast : ℤ → ℝ)
  have hB1_det : B1.det = B.det := by
    dsimp only [B1]; rw [Matrix.det_mul, det_map_intCast, hU1det, Int.cast_one, mul_one]
  have hB1_det_ne : B1.det ≠ 0 := hB1_det ▸ hdet
  have hB1_vec : ∀ z : Fin 3 → ℤ, matVec B1 z = matVec B (fun i => ∑ j : Fin 3, U1 i j * z j) := by
    intro z; ext i
    dsimp only [matVec, B1]
    simp only [Matrix.mul_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hU1_inj : ∀ z : Fin 3 → ℤ, (fun i => ∑ j : Fin 3, U1 i j * z j) = 0 → z = 0 := by
    intro z hz
    have hdetU1R : (U1.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      rw [det_map_intCast, hU1det]; norm_num
    by_contra hzne
    apply matVec_ne_zero hdetU1R hzne
    ext i
    have hi := congrFun hz i
    have : ((∑ j : Fin 3, U1 i j * z j : ℤ) : ℝ) = 0 := by exact_mod_cast hi
    simpa [matVec] using this
  let b1 : Fin 3 → ℝ := fun i => B1 i 0
  have hb1_eq : b1 = matVec B v1 := by
    ext i; dsimp only [b1, B1, matVec]; simp [Matrix.mul_apply, hU1col]
  have hb1_min : ∀ z : Fin 3 → ℤ, z ≠ 0 → vecNormSq b1 ≤ vecNormSq (matVec B1 z) := by
    intro z hz
    rw [hb1_eq, hB1_vec]
    exact hv1_min _ fun h0 => hz (hU1_inj z h0)
  have hb1_pos : 0 < vecNormSq b1 := hb1_eq ▸ matVec_normSq_pos hdet hv1_ne
  -- Step 2: Project columns 1, 2 of `B1` onto `b1^⊥` and find shortest nonzero vector in 2D projection
  let proj : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w i => w i - (vecDot b1 w / vecNormSq b1) * b1 i
  have hproj_ortho : ∀ w : Fin 3 → ℝ, vecDot b1 (proj w) = 0 := by
    intro w
    set coeff : ℝ := vecDot b1 w / vecNormSq b1
    have h1 : vecDot b1 (proj w) = ∑ i : Fin 3, (b1 i * w i - coeff * (b1 i) ^ 2) := by
      dsimp only [vecDot, proj]
      refine Finset.sum_congr rfl fun i _ => by dsimp only [coeff, vecDot]; ring
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change vecDot b1 w - coeff * vecNormSq b1 = 0
    dsimp only [coeff]; rw [div_mul_cancel₀ _ hb1_pos.ne', sub_self]
  let p1 : Fin 3 → ℝ := proj (fun i => B1 i 1)
  let p2 : Fin 3 → ℝ := proj (fun i => B1 i 2)
  let Pmat : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of (fun (i j : Fin 3) => match j.val with | 0 => b1 i | 1 => p1 i | _ => p2 i)
  have hPmat_det : Pmat.det = B1.det := by
    let T : Matrix (Fin 3) (Fin 3) ℝ :=
      !![1, -(vecDot b1 (fun i => B1 i 1) / vecNormSq b1), -(vecDot b1 (fun i => B1 i 2) / vecNormSq b1);
         0, 1, 0;
         0, 0, 1]
    have hP_eq : Pmat = B1 * T := by
      ext i j; fin_cases j
      · change Pmat i 0 = (B1 * T) i 0
        simp [Pmat, T, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, b1]
      · change Pmat i 1 = (B1 * T) i 1
        simp [Pmat, T, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, b1, p1, proj]; ring
      · change Pmat i 2 = (B1 * T) i 2
        simp [Pmat, T, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, b1, p2, proj]; ring
    have hTdet : T.det = 1 := by
      rw [Matrix.det_fin_three]
      simp [T, Fin.isValue]
    rw [hP_eq, Matrix.det_mul, hTdet, mul_one]
  have hG2_eq : vecNormSq b1 * (vecNormSq p1 * vecNormSq p2 - (vecDot p1 p2) ^ 2) = B1.det ^ 2 := by
    rw [← hPmat_det, ← gram3_det_block12 b1 p1 p2 (hproj_ortho _) (hproj_ortho _)]
  have hG2_pos : 0 < vecNormSq p1 * vecNormSq p2 - (vecDot p1 p2) ^ 2 := by
    have hsq_pos : 0 < B1.det ^ 2 := sq_pos_of_ne_zero hB1_det_ne
    nlinarith [hG2_eq, hb1_pos]
  have hp1_pos : 0 < vecNormSq p1 := by
    by_contra hle; push Not at hle
    have hp1_0 : vecNormSq p1 = 0 := le_antisymm hle (vecNormSq_nonneg p1)
    rw [hp1_0, zero_mul, zero_sub] at hG2_pos
    linarith [sq_nonneg (vecDot p1 p2)]
  -- 2×2 Cholesky square root of Gram matrix `G2`
  let r11 : ℝ := Real.sqrt (vecNormSq p1)
  let r12 : ℝ := vecDot p1 p2 / r11
  let r22 : ℝ := Real.sqrt (vecNormSq p2 - r12 ^ 2)
  have hr11_pos : 0 < r11 := Real.sqrt_pos.mpr hp1_pos
  have hr11_sq : r11 ^ 2 = vecNormSq p1 := Real.sq_sqrt hp1_pos.le
  have hr22_inner : 0 < vecNormSq p2 - r12 ^ 2 := by
    dsimp only [r12]; rw [div_pow, hr11_sq]
    have h1 : vecNormSq p2 - vecDot p1 p2 ^ 2 / vecNormSq p1 =
        (vecNormSq p1 * vecNormSq p2 - vecDot p1 p2 ^ 2) / vecNormSq p1 := by
      field_simp [hp1_pos.ne']
    rw [h1]; exact div_pos hG2_pos hp1_pos
  have hr22_pos : 0 < r22 := Real.sqrt_pos.mpr hr22_inner
  have hr22_sq : r22 ^ 2 = vecNormSq p2 - r12 ^ 2 := Real.sq_sqrt hr22_inner.le
  let R2 : Matrix (Fin 2) (Fin 2) ℝ := !![r11, r12; 0, r22]
  have hR2_det : R2.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [R2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, sub_zero]
    exact mul_ne_zero hr11_pos.ne' hr22_pos.ne'
  have hR2_norm : ∀ ab : Fin 2 → ℤ,
      vecNormSq (matVec R2 ab) =
        vecNormSq (fun i => (ab 0 : ℝ) * p1 i + (ab 1 : ℝ) * p2 i) := by
    intro ab
    dsimp only [vecNormSq, matVec, R2]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, zero_add]
    have hexp : (∑ i : Fin 3, ((ab 0 : ℝ) * p1 i + (ab 1 : ℝ) * p2 i) ^ 2) =
        (ab 0 : ℝ) ^ 2 * vecNormSq p1 + 2 * (ab 0 : ℝ) * (ab 1 : ℝ) * vecDot p1 p2 +
          (ab 1 : ℝ) ^ 2 * vecNormSq p2 := by
      have hpt : ∀ i : Fin 3, ((ab 0 : ℝ) * p1 i + (ab 1 : ℝ) * p2 i) ^ 2 =
          (ab 0 : ℝ) ^ 2 * (p1 i) ^ 2 + (2 * (ab 0 : ℝ) * (ab 1 : ℝ)) * (p1 i * p2 i) +
            (ab 1 : ℝ) ^ 2 * (p2 i) ^ 2 := fun i => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    rw [hexp]
    have hr11r12 : r11 * r12 = vecDot p1 p2 := mul_div_cancel₀ _ hr11_pos.ne'
    have h12 : r12 ^ 2 + r22 ^ 2 = vecNormSq p2 := by linarith
    linear_combination (ab 0 : ℝ) ^ 2 * hr11_sq + (2 * (ab 0 : ℝ) * (ab 1 : ℝ)) * hr11r12 +
      (ab 1 : ℝ) ^ 2 * h12
  obtain ⟨ab0, hab0_ne, hab0_min⟩ := exists_shortest_mat (by norm_num : 0 < 2) R2 hR2_det
  obtain ⟨V2, hV2col, hV2det⟩ := unimodular_extend_2 ab0 (shortest_primitive hR2_det hab0_ne hab0_min)
  let U2 : Matrix (Fin 3) (Fin 3) ℤ :=
    !![1, 0, 0; 0, V2 0 0, V2 0 1; 0, V2 1 0, V2 1 1]
  have hU2det : U2.det = 1 := by
    rw [Matrix.det_fin_three]
    simp [U2, Fin.isValue]
    rw [Matrix.det_fin_two] at hV2det
    linarith
  let B2 : Matrix (Fin 3) (Fin 3) ℝ := B1 * U2.map (Int.cast : ℤ → ℝ)
  have hB2_det : B2.det = B.det := by
    dsimp only [B2]; rw [Matrix.det_mul, det_map_intCast, hU2det, Int.cast_one, mul_one, hB1_det]
  have hB2_col0 : (fun i => B2 i 0) = b1 := by
    ext i; simp [B2, U2, b1, Matrix.mul_apply, Fin.sum_univ_three]
  have hB2_min : ∀ z : Fin 3 → ℤ, z ≠ 0 → vecNormSq b1 ≤ vecNormSq (matVec B2 z) := by
    intro z hz
    have hB2z : matVec B2 z = matVec B1 (fun i => ∑ j : Fin 3, U2 i j * z j) := by
      ext i; dsimp only [matVec, B2]
      simp only [Matrix.mul_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hB2z]
    refine hb1_min _ fun h0 => hz ?_
    have hdetU2R : (U2.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      rw [det_map_intCast, hU2det]; norm_num
    by_contra hzne
    apply matVec_ne_zero hdetU2R hzne
    ext i
    have hi := congrFun h0 i
    have : ((∑ j : Fin 3, U2 i j * z j : ℤ) : ℝ) = 0 := by exact_mod_cast hi
    simpa [matVec] using this
  -- Step 3: Size-reduce columns 1 and 2 of `B2` with integer unimodular operations
  let c2raw : Fin 3 → ℝ := fun i => B2 i 1
  let c3raw : Fin 3 → ℝ := fun i => B2 i 2
  obtain ⟨k12, hk12⟩ := exists_round_int (vecDot b1 c2raw / vecNormSq b1)
  let c2a : Fin 3 → ℝ := fun i => c2raw i - (k12 : ℝ) * b1 i
  let s2 : ℤ := if 0 ≤ vecDot b1 c2a then 1 else -1
  let b2 : Fin 3 → ℝ := fun i => (s2 : ℝ) * c2a i
  have hs2_sq : (s2 : ℝ) ^ 2 = 1 := by dsimp only [s2]; split_ifs <;> norm_num
  have hs2_ne : s2 ≠ 0 := by dsimp only [s2]; split_ifs <;> omega
  let x : ℝ := vecDot b1 b2 / vecNormSq b1
  have hx0 : 0 ≤ x := by
    dsimp only [x]
    have h1 : vecDot b1 b2 = (s2 : ℝ) * vecDot b1 c2a := by
      dsimp only [vecDot, b2]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    refine div_nonneg ?_ hb1_pos.le
    dsimp only [s2]; split_ifs with h <;> push_cast <;> nlinarith
  have hx1 : x ≤ 1 / 2 := by
    dsimp only [x]
    have h1 : vecDot b1 b2 = (s2 : ℝ) * (vecDot b1 c2raw - (k12 : ℝ) * vecNormSq b1) := by
      dsimp only [vecDot, vecNormSq, b2, c2a]
      have hpt : ∀ i : Fin 3, b1 i * ((s2 : ℝ) * (c2raw i - (k12 : ℝ) * b1 i)) =
          (s2 : ℝ) * (b1 i * c2raw i) - ((s2 : ℝ) * (k12 : ℝ)) * (b1 i) ^ 2 := fun i => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [h1]
    have hdiv : (s2 : ℝ) * (vecDot b1 c2raw - (k12 : ℝ) * vecNormSq b1) / vecNormSq b1 =
        (s2 : ℝ) * (vecDot b1 c2raw / vecNormSq b1 - (k12 : ℝ)) := by
      field_simp [hb1_pos.ne']
    rw [hdiv]
    have habs : |(s2 : ℝ) * (vecDot b1 c2raw / vecNormSq b1 - (k12 : ℝ))| ≤ 1 / 2 := by
      rw [abs_mul]
      have hs2a : |(s2 : ℝ)| = 1 := by dsimp only [s2]; split_ifs <;> norm_num
      rw [hs2a, one_mul]; exact hk12
    exact (abs_le.mp habs).2
  let q2 : Fin 3 → ℝ := proj b2
  have hq2_eq : q2 = fun i => (s2 : ℝ) * proj c2raw i := by
    ext i; dsimp only [q2, proj, b2, c2a]
    have hdot : vecDot b1 (fun j => (s2 : ℝ) * (c2raw j - (k12 : ℝ) * b1 j)) =
        (s2 : ℝ) * (vecDot b1 c2raw - (k12 : ℝ) * vecNormSq b1) := by
      dsimp only [vecDot, vecNormSq]
      have hpt : ∀ j : Fin 3, b1 j * ((s2 : ℝ) * (c2raw j - (k12 : ℝ) * b1 j)) =
          (s2 : ℝ) * (b1 j * c2raw j) - ((s2 : ℝ) * (k12 : ℝ)) * (b1 j) ^ 2 := fun j => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [hdot]; field_simp [hb1_pos.ne']; ring
  have hq2_eq_p : ∀ i : Fin 3, proj c2raw i = (ab0 0 : ℝ) * p1 i + (ab0 1 : ℝ) * p2 i := by
    intro i
    have hc2_lin : ∀ l : Fin 3, c2raw l = (ab0 0 : ℝ) * B1 l 1 + (ab0 1 : ℝ) * B1 l 2 := fun l => by
      dsimp only [c2raw, B2, U2]
      simp [Matrix.mul_apply, Fin.sum_univ_three, hV2col 0, hV2col 1]; ring
    dsimp only [proj, p1, p2]
    have hdot : vecDot b1 c2raw = (ab0 0 : ℝ) * vecDot b1 (fun l => B1 l 1) +
        (ab0 1 : ℝ) * vecDot b1 (fun l => B1 l 2) := by
      dsimp only [vecDot]
      simp_rw [hc2_lin]
      have hpt : ∀ l : Fin 3, b1 l * ((ab0 0 : ℝ) * B1 l 1 + (ab0 1 : ℝ) * B1 l 2) =
          (ab0 0 : ℝ) * (b1 l * B1 l 1) + (ab0 1 : ℝ) * (b1 l * B1 l 2) := fun l => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hc2_lin i, hdot]; field_simp [hb1_pos.ne']; ring
  have hq2_pos : 0 < vecNormSq q2 := by
    have h1 : vecNormSq q2 = vecNormSq (proj c2raw) := by
      dsimp only [vecNormSq]; rw [hq2_eq]
      refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, hs2_sq, one_mul]
    rw [h1]
    have h2 : vecNormSq (proj c2raw) = vecNormSq (matVec R2 ab0) := by
      rw [hR2_norm]; dsimp only [vecNormSq]; refine Finset.sum_congr rfl fun i _ => by rw [hq2_eq_p i]
    rw [h2]
    exact matVec_normSq_pos hR2_det hab0_ne
  obtain ⟨k23, hk23⟩ := exists_round_int (vecDot q2 (proj c3raw) / vecNormSq q2)
  let c3a : Fin 3 → ℝ := fun i => c3raw i - (k23 : ℝ) * b2 i
  let s3 : ℤ := if 0 ≤ vecDot q2 (proj c3a) then 1 else -1
  have hs3_sq : (s3 : ℝ) ^ 2 = 1 := by dsimp only [s3]; split_ifs <;> norm_num
  have hs3_ne : s3 ≠ 0 := by dsimp only [s3]; split_ifs <;> omega
  let c3b : Fin 3 → ℝ := fun i => (s3 : ℝ) * c3a i
  obtain ⟨k13, hk13⟩ := exists_round_int (vecDot b1 c3b / vecNormSq b1)
  let b3 : Fin 3 → ℝ := fun i => c3b i - (k13 : ℝ) * b1 i
  let u : ℝ := vecDot b1 b3 / vecNormSq b1
  have hu_abs : |u| ≤ 1 / 2 := by
    dsimp only [u, b3]
    have hdot : vecDot b1 (fun i => c3b i - (k13 : ℝ) * b1 i) =
        vecDot b1 c3b - (k13 : ℝ) * vecNormSq b1 := by
      dsimp only [vecDot, vecNormSq]
      have hpt : ∀ i : Fin 3, b1 i * (c3b i - (k13 : ℝ) * b1 i) =
          b1 i * c3b i - (k13 : ℝ) * (b1 i) ^ 2 := fun i => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hdot]
    have : (vecDot b1 c3b - (k13 : ℝ) * vecNormSq b1) / vecNormSq b1 =
        vecDot b1 c3b / vecNormSq b1 - (k13 : ℝ) := by field_simp [hb1_pos.ne']
    rw [this]; exact hk13
  have hu0 : -1 / 2 ≤ u := by linarith [(abs_le.mp hu_abs).1]
  have hu1 : u ≤ 1 / 2 := (abs_le.mp hu_abs).2
  have hproj_c3a : ∀ i : Fin 3, proj c3a i = proj c3raw i - (k23 : ℝ) * q2 i := by
    intro i; dsimp only [proj, c3a, q2]
    have hdot : vecDot b1 (fun j => c3raw j - (k23 : ℝ) * b2 j) =
        vecDot b1 c3raw - (k23 : ℝ) * vecDot b1 b2 := by
      dsimp only [vecDot]
      have hpt : ∀ j : Fin 3, b1 j * (c3raw j - (k23 : ℝ) * b2 j) =
          b1 j * c3raw j - (k23 : ℝ) * (b1 j * b2 j) := fun j => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hdot]; field_simp [hb1_pos.ne']; ring
  have hproj_b3 : ∀ i : Fin 3, proj b3 i = (s3 : ℝ) * proj c3a i := by
    intro i; dsimp only [proj, b3, c3b]
    have hdot : vecDot b1 (fun j => (s3 : ℝ) * c3a j - (k13 : ℝ) * b1 j) =
        (s3 : ℝ) * vecDot b1 c3a - (k13 : ℝ) * vecNormSq b1 := by
      dsimp only [vecDot, vecNormSq]
      have hpt : ∀ j : Fin 3, b1 j * ((s3 : ℝ) * c3a j - (k13 : ℝ) * b1 j) =
          (s3 : ℝ) * (b1 j * c3a j) - (k13 : ℝ) * (b1 j) ^ 2 := fun j => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hdot]; field_simp [hb1_pos.ne']; ring
  let t : ℝ := vecDot q2 (proj b3) / vecNormSq q2
  have ht0 : 0 ≤ t := by
    dsimp only [t]
    have h1 : vecDot q2 (proj b3) = (s3 : ℝ) * vecDot q2 (proj c3a) := by
      dsimp only [vecDot]; simp_rw [hproj_b3]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    refine div_nonneg ?_ hq2_pos.le
    dsimp only [s3]; split_ifs with h <;> push_cast <;> nlinarith
  have ht1 : t ≤ 1 / 2 := by
    dsimp only [t]
    have h1 : vecDot q2 (proj b3) = (s3 : ℝ) * (vecDot q2 (proj c3raw) - (k23 : ℝ) * vecNormSq q2) := by
      dsimp only [vecDot, vecNormSq]
      simp_rw [hproj_b3, hproj_c3a]
      have hpt : ∀ i : Fin 3, q2 i * ((s3 : ℝ) * (proj c3raw i - (k23 : ℝ) * q2 i)) =
          (s3 : ℝ) * (q2 i * proj c3raw i) - ((s3 : ℝ) * (k23 : ℝ)) * (q2 i) ^ 2 := fun i => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [h1]
    have hdiv : (s3 : ℝ) * (vecDot q2 (proj c3raw) - (k23 : ℝ) * vecNormSq q2) / vecNormSq q2 =
        (s3 : ℝ) * (vecDot q2 (proj c3raw) / vecNormSq q2 - (k23 : ℝ)) := by
      field_simp [hq2_pos.ne']
    rw [hdiv]
    have habs : |(s3 : ℝ) * (vecDot q2 (proj c3raw) / vecNormSq q2 - (k23 : ℝ))| ≤ 1 / 2 := by
      rw [abs_mul]
      have hs3a : |(s3 : ℝ)| = 1 := by dsimp only [s3]; split_ifs <;> norm_num
      rw [hs3a, one_mul]; exact hk23
    exact (abs_le.mp habs).2
  let q3 : Fin 3 → ℝ := fun i => proj b3 i - t * q2 i
  have hq3_ortho_b1 : vecDot b1 q3 = 0 := by
    dsimp only [vecDot, q3]
    have hpt : ∀ i : Fin 3, b1 i * (proj b3 i - t * q2 i) =
        b1 i * proj b3 i - t * (b1 i * q2 i) := fun i => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change vecDot b1 (proj b3) - t * vecDot b1 q2 = 0
    rw [hproj_ortho b3, hproj_ortho b2]; ring
  have hq3_ortho_q2 : vecDot q2 q3 = 0 := by
    dsimp only [vecDot, q3]
    have hpt : ∀ i : Fin 3, q2 i * (proj b3 i - t * q2 i) =
        q2 i * proj b3 i - t * (q2 i) ^ 2 := fun i => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change vecDot q2 (proj b3) - t * vecNormSq q2 = 0
    dsimp only [t]; rw [div_mul_cancel₀ _ hq2_pos.ne', sub_self]
  have hb2_decomp : ∀ i : Fin 3, b2 i = x * b1 i + q2 i := fun i => by
    dsimp only [q2, proj, x]; ring
  have hb3_decomp : ∀ i : Fin 3, b3 i = u * b1 i + t * q2 i + q3 i := fun i => by
    dsimp only [q3, proj, u]; ring
  have hnorm_ortho : ∀ α β γ : ℝ,
      vecNormSq (fun i => α * b1 i + β * q2 i + γ * q3 i) =
        α ^ 2 * vecNormSq b1 + β ^ 2 * vecNormSq q2 + γ ^ 2 * vecNormSq q3 := by
    intro α β γ
    dsimp only [vecNormSq]
    have hpt : ∀ i : Fin 3, (α * b1 i + β * q2 i + γ * q3 i) ^ 2 =
        α ^ 2 * (b1 i) ^ 2 + β ^ 2 * (q2 i) ^ 2 + γ ^ 2 * (q3 i) ^ 2 +
        (2 * α * β) * (b1 i * q2 i) + (2 * α * γ) * (b1 i * q3 i) +
        (2 * β * γ) * (q2 i * q3 i) := fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    change α ^ 2 * vecNormSq b1 + β ^ 2 * vecNormSq q2 + γ ^ 2 * vecNormSq q3 +
      (2 * α * β) * vecDot b1 q2 + (2 * α * γ) * vecDot b1 q3 + (2 * β * γ) * vecDot q2 q3 =
      α ^ 2 * vecNormSq b1 + β ^ 2 * vecNormSq q2 + γ ^ 2 * vecNormSq q3
    rw [hproj_ortho b2, hq3_ortho_b1, hq3_ortho_q2]; ring
  -- Unimodular transition `W` from `B2` to `[b1, b2, b3]`
  let W : Matrix (Fin 3) (Fin 3) ℤ :=
    !![1, -s2 * k12, s3 * k23 * s2 * k12 - k13;
       0, s2,        -s3 * k23 * s2;
       0, 0,         s3]
  have hW_det : W.det = s2 * s3 := by
    rw [Matrix.det_fin_three]
    simp [W, Fin.isValue]
  have hW_cols : ∀ i : Fin 3,
      (B2 * W.map (Int.cast : ℤ → ℝ)) i 0 = b1 i ∧
      (B2 * W.map (Int.cast : ℤ → ℝ)) i 1 = b2 i ∧
      (B2 * W.map (Int.cast : ℤ → ℝ)) i 2 = b3 i := by
    intro i
    have h0 : B2 i 0 = b1 i := congrFun hB2_col0 i
    refine ⟨?_, ?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_three, W, Fin.isValue, h0]
    · dsimp only [b2, c2a, c2raw]
      simp [Matrix.mul_apply, Fin.sum_univ_three, W, Fin.isValue, h0]; ring
    · dsimp only [b3, c3b, c3a, b2, c2a, c2raw, c3raw]
      simp [Matrix.mul_apply, Fin.sum_univ_three, W, Fin.isValue, h0]; ring
  have hB3_min : ∀ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      vecNormSq b1 ≤ vecNormSq (fun i => (a : ℝ) * b1 i + (b : ℝ) * b2 i + (c : ℝ) * b3 i) := by
    intro a b c hne
    let z : Fin 3 → ℤ := ![a, b, c]
    let w : Fin 3 → ℤ := fun r => ∑ j : Fin 3, W r j * z j
    have hw_ne : w ≠ 0 := by
      intro h0
      have hdetWR : (W.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
        rw [det_map_intCast, hW_det, Int.cast_mul]
        exact mul_ne_zero (by exact_mod_cast hs2_ne) (by exact_mod_cast hs3_ne)
      have hz_ne : z ≠ 0 := by
        intro hz0; rcases hne with h | h | h
        · exact h (congrFun hz0 0)
        · exact h (congrFun hz0 1)
        · exact h (congrFun hz0 2)
      apply matVec_ne_zero hdetWR hz_ne
      ext r
      have hr := congrFun h0 r
      have : ((∑ j : Fin 3, W r j * z j : ℤ) : ℝ) = 0 := by exact_mod_cast hr
      simpa [matVec] using this
    have hvec : matVec B2 w = fun i => (a : ℝ) * b1 i + (b : ℝ) * b2 i + (c : ℝ) * b3 i := by
      ext i
      have h1 : matVec B2 w i = ∑ j : Fin 3, (B2 * W.map (Int.cast : ℤ → ℝ)) i j * (z j : ℝ) := by
        dsimp only [matVec, w]
        simp only [Matrix.mul_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [h1, Fin.sum_univ_three, (hW_cols i).1, (hW_cols i).2.1, (hW_cols i).2.2]
      simp [z]; ring
    rw [← hvec]
    exact hB2_min w hw_ne
  -- Step 4: Gram determinant identity via `gram3_det_diag`
  let Qmat : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of (fun (i j : Fin 3) => match j.val with | 0 => b1 i | 1 => q2 i | _ => q3 i)
  have hQmat_det : Qmat.det ^ 2 = B.det ^ 2 := by
    let Utri : Matrix (Fin 3) (Fin 3) ℝ := !![1, x, u; 0, 1, t; 0, 0, 1]
    have hBW : B2 * W.map (Int.cast : ℤ → ℝ) = Qmat * Utri := by
      ext i j; fin_cases j
      · change (B2 * W.map (Int.cast : ℤ → ℝ)) i 0 = (Qmat * Utri) i 0
        rw [(hW_cols i).1]
        simp [Matrix.mul_apply, Fin.sum_univ_three, Qmat, Utri, Fin.isValue]
      · change (B2 * W.map (Int.cast : ℤ → ℝ)) i 1 = (Qmat * Utri) i 1
        rw [(hW_cols i).2.1, hb2_decomp i]
        simp [Matrix.mul_apply, Fin.sum_univ_three, Qmat, Utri, Fin.isValue]; ring
      · change (B2 * W.map (Int.cast : ℤ → ℝ)) i 2 = (Qmat * Utri) i 2
        rw [(hW_cols i).2.2, hb3_decomp i]
        simp [Matrix.mul_apply, Fin.sum_univ_three, Qmat, Utri, Fin.isValue]; ring
    have hUdet : Utri.det = 1 := by
      rw [Matrix.det_fin_three]
      simp [Utri, Fin.isValue]
    have hdet_eq := congrArg Matrix.det hBW
    rw [Matrix.det_mul B2, Matrix.det_mul Qmat, hUdet, mul_one, det_map_intCast, hW_det, hB2_det] at hdet_eq
    have hsq := congrArg (fun r : ℝ => r ^ 2) hdet_eq
    simp only [Int.cast_mul, mul_pow, hs2_sq, hs3_sq, mul_one] at hsq
    exact hsq.symm
  have hdet_prod : vecNormSq b1 * vecNormSq q2 * vecNormSq q3 = B.det ^ 2 := by
    rw [← hQmat_det]
    exact (gram3_det_diag b1 q2 q3 (hproj_ortho b2) hq3_ortho_b1 hq3_ortho_q2).symm
  -- Step 5: Verify the 4 KZ inequalities
  let Y : ℝ := vecNormSq q2 / vecNormSq b1
  let Z : ℝ := vecNormSq q3 / vecNormSq b1
  have hB2_ineq : 1 ≤ x ^ 2 + Y := by
    have h := hB3_min 0 1 0 (Or.inr (Or.inl one_ne_zero))
    push_cast at h
    have heq : (fun i => (0 : ℝ) * b1 i + (1 : ℝ) * b2 i + (0 : ℝ) * b3 i) =
        fun i => x * b1 i + 1 * q2 i + 0 * q3 i := by ext i; rw [hb2_decomp i]; ring
    rw [heq, hnorm_ortho] at h
    have hdiv : 1 ≤ (x ^ 2 * vecNormSq b1 + 1 ^ 2 * vecNormSq q2 + 0 ^ 2 * vecNormSq q3) / vecNormSq b1 :=
      (one_le_div hb1_pos).mpr h
    dsimp only [Y]
    have : (x ^ 2 * vecNormSq b1 + 1 ^ 2 * vecNormSq q2 + 0 ^ 2 * vecNormSq q3) / vecNormSq b1 =
        x ^ 2 + vecNormSq q2 / vecNormSq b1 := by field_simp [hb1_pos.ne']; ring
    linarith
  have hB_ineq : (1 - t ^ 2) * Y ≤ Z := by
    let ab3 : Fin 2 → ℤ := fun r => s3 * (V2 r 1 - k23 * s2 * V2 r 0)
    have hab3_ne : ab3 ≠ 0 := by
      intro h0
      have h00 : V2 0 1 = k23 * s2 * V2 0 0 := by
        have := congrFun h0 0; dsimp only [ab3] at this
        have : V2 0 1 - k23 * s2 * V2 0 0 = 0 := (mul_eq_zero.mp this).resolve_left hs3_ne
        omega
      have h10 : V2 1 1 = k23 * s2 * V2 1 0 := by
        have := congrFun h0 1; dsimp only [ab3] at this
        have : V2 1 1 - k23 * s2 * V2 1 0 = 0 := (mul_eq_zero.mp this).resolve_left hs3_ne
        omega
      have hdet0 : V2.det = 0 := by rw [Matrix.det_fin_two, h00, h10]; ring
      rw [hV2det] at hdet0; omega
    have hproj_b3_ab : ∀ i : Fin 3, proj b3 i = (ab3 0 : ℝ) * p1 i + (ab3 1 : ℝ) * p2 i := by
      intro i
      rw [hproj_b3 i, hproj_c3a i, hq2_eq]
      have hc3_lin : ∀ l : Fin 3, c3raw l = (V2 0 1 : ℝ) * B1 l 1 + (V2 1 1 : ℝ) * B1 l 2 := fun l => by
        dsimp only [c3raw, B2, U2]; simp [Matrix.mul_apply, Fin.sum_univ_three]; ring
      have hp_c3raw : proj c3raw i = (V2 0 1 : ℝ) * p1 i + (V2 1 1 : ℝ) * p2 i := by
        dsimp only [proj, p1, p2]
        have hdot : vecDot b1 c3raw = (V2 0 1 : ℝ) * vecDot b1 (fun l => B1 l 1) +
            (V2 1 1 : ℝ) * vecDot b1 (fun l => B1 l 2) := by
          dsimp only [vecDot]; simp_rw [hc3_lin]
          have hpt : ∀ l : Fin 3, b1 l * ((V2 0 1 : ℝ) * B1 l 1 + (V2 1 1 : ℝ) * B1 l 2) =
              (V2 0 1 : ℝ) * (b1 l * B1 l 1) + (V2 1 1 : ℝ) * (b1 l * B1 l 2) := fun l => by ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hc3_lin i, hdot]; field_simp [hb1_pos.ne']; ring
      rw [hp_c3raw]
      dsimp only
      rw [hq2_eq_p i]
      dsimp only [ab3]
      rw [hV2col 0, hV2col 1]
      push_cast; ring
    have hmin_proj : vecNormSq q2 ≤ vecNormSq (proj b3) := by
      have h1 : vecNormSq q2 = vecNormSq (matVec R2 ab0) := by
        have hq : vecNormSq q2 = vecNormSq (proj c2raw) := by
          dsimp only [vecNormSq]; rw [hq2_eq]
          refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, hs2_sq, one_mul]
        rw [hq, hR2_norm]; dsimp only [vecNormSq]
        refine Finset.sum_congr rfl fun i _ => by rw [hq2_eq_p i]
      have h2 : vecNormSq (proj b3) = vecNormSq (matVec R2 ab3) := by
        rw [hR2_norm]; dsimp only [vecNormSq]
        refine Finset.sum_congr rfl fun i _ => by rw [hproj_b3_ab i]
      rw [h1, h2]; exact hab0_min ab3 hab3_ne
    have hpb3_norm : vecNormSq (proj b3) = t ^ 2 * vecNormSq q2 + vecNormSq q3 := by
      have heq : proj b3 = fun i => 0 * b1 i + t * q2 i + 1 * q3 i := by
        ext i; dsimp only [q3]; ring
      rw [heq, hnorm_ortho]; ring
    rw [hpb3_norm] at hmin_proj
    dsimp only [Y, Z]
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hb1_pos]
    linarith
  have hC_ineq : 1 ≤ u ^ 2 + t ^ 2 * Y + Z := by
    have h := hB3_min 0 0 1 (Or.inr (Or.inr one_ne_zero))
    push_cast at h
    have heq : (fun i => (0 : ℝ) * b1 i + (0 : ℝ) * b2 i + (1 : ℝ) * b3 i) =
        fun i => u * b1 i + t * q2 i + 1 * q3 i := by ext i; rw [hb3_decomp i]; ring
    rw [heq, hnorm_ortho] at h
    have hdiv : 1 ≤ (u ^ 2 * vecNormSq b1 + t ^ 2 * vecNormSq q2 + 1 ^ 2 * vecNormSq q3) / vecNormSq b1 :=
      (one_le_div hb1_pos).mpr h
    dsimp only [Y, Z]
    have : (u ^ 2 * vecNormSq b1 + t ^ 2 * vecNormSq q2 + 1 ^ 2 * vecNormSq q3) / vecNormSq b1 =
        u ^ 2 + t ^ 2 * (vecNormSq q2 / vecNormSq b1) + vecNormSq q3 / vecNormSq b1 := by
      field_simp [hb1_pos.ne']
    linarith
  have hD_ineq : 1 ≤ (u - x) ^ 2 + (1 - t) ^ 2 * Y + Z := by
    have h := hB3_min 0 (-1) 1 (Or.inr (Or.inr one_ne_zero))
    push_cast at h
    have heq : (fun i => (0 : ℝ) * b1 i + (-1 : ℝ) * b2 i + (1 : ℝ) * b3 i) =
        fun i => (u - x) * b1 i + (t - 1) * q2 i + 1 * q3 i := by
      ext i; rw [hb2_decomp i, hb3_decomp i]; ring
    rw [heq, hnorm_ortho] at h
    have hdiv : 1 ≤ ((u - x) ^ 2 * vecNormSq b1 + (t - 1) ^ 2 * vecNormSq q2 + 1 ^ 2 * vecNormSq q3) / vecNormSq b1 :=
      (one_le_div hb1_pos).mpr h
    dsimp only [Y, Z]
    have : ((u - x) ^ 2 * vecNormSq b1 + (t - 1) ^ 2 * vecNormSq q2 + 1 ^ 2 * vecNormSq q3) / vecNormSq b1 =
        (u - x) ^ 2 + (1 - t) ^ 2 * (vecNormSq q2 / vecNormSq b1) + vecNormSq q3 / vecNormSq b1 := by
      field_simp [hb1_pos.ne']; ring
    linarith
  have hE_ineq : 1 ≤ (u - x + 1) ^ 2 + (1 - t) ^ 2 * Y + Z := by
    have h := hB3_min 1 (-1) 1 (Or.inl one_ne_zero)
    push_cast at h
    have heq : (fun i => (1 : ℝ) * b1 i + (-1 : ℝ) * b2 i + (1 : ℝ) * b3 i) =
        fun i => (u - x + 1) * b1 i + (t - 1) * q2 i + 1 * q3 i := by
      ext i; rw [hb2_decomp i, hb3_decomp i]; ring
    rw [heq, hnorm_ortho] at h
    have hdiv : 1 ≤ ((u - x + 1) ^ 2 * vecNormSq b1 + (t - 1) ^ 2 * vecNormSq q2 + 1 ^ 2 * vecNormSq q3) / vecNormSq b1 :=
      (one_le_div hb1_pos).mpr h
    dsimp only [Y, Z]
    have : ((u - x + 1) ^ 2 * vecNormSq b1 + (t - 1) ^ 2 * vecNormSq q2 + 1 ^ 2 * vecNormSq q3) / vecNormSq b1 =
        (u - x + 1) ^ 2 + (1 - t) ^ 2 * (vecNormSq q2 / vecNormSq b1) + vecNormSq q3 / vecNormSq b1 := by
      field_simp [hb1_pos.ne']; ring
    linarith
  have hYZ : 1 / 2 ≤ Y * Z :=
    kz3_core_ineq hx0 hx1 hB2_ineq hu0 hu1 ht0 ht1 hB_ineq hC_ineq hD_ineq hE_ineq
  have hcube : (vecNormSq b1) ^ 3 ≤ 2 * B.det ^ 2 := by
    rw [← hdet_prod]
    have hYZ_eq : Y * Z = (vecNormSq q2 * vecNormSq q3) / (vecNormSq b1) ^ 2 := by
      dsimp only [Y, Z]; ring
    rw [hYZ_eq, le_div_iff₀ (sq_pos_of_pos hb1_pos)] at hYZ
    nlinarith [hb1_pos]
  refine ⟨v1, hv1_ne, ?_⟩
  rw [← hb1_eq]
  have hpow_le : ((vecNormSq b1) ^ 3) ^ ((1 : ℝ) / (3 : ℝ)) ≤
      (2 * B.det ^ 2) ^ ((1 : ℝ) / (3 : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hb1_pos.le 3) hcube (by norm_num)
  rw [← Real.rpow_natCast (vecNormSq b1) 3, ← Real.rpow_mul hb1_pos.le] at hpow_le
  have hexp : ((3 : Nat) : ℝ) * ((1 : ℝ) / (3 : ℝ)) = 1 := by norm_num
  rw [hexp, Real.rpow_one, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg _)] at hpow_le
  exact hpow_le

/-! ## Section 5: Exact `d = 4` Bound (`γ_4² = 2`) via Mordell Self-Duality -/

/-- One-step Mordell inequality in `d = 4`: for any invertible 4×4 matrix `B`,
`λ₁(B)² ≤ 2^{1/3} * ((det B)² * λ₁(B⁻ᵀ)²)^{1/3}`. -/
private theorem mordell_step_4 (B : Matrix (Fin 4) (Fin 4) ℝ) (hdet : B.det ≠ 0)
    (w : Fin 4 → ℤ) (hw_ne : w ≠ 0)
    (hw_min : ∀ z : Fin 4 → ℤ, z ≠ 0 →
      vecNormSq (matVec B⁻¹.transpose w) ≤ vecNormSq (matVec B⁻¹.transpose z)) :
    ∃ v : Fin 4 → ℤ, v ≠ 0 ∧
      vecNormSq (matVec B v) ≤
        (2 : ℝ) ^ ((1 : ℝ) / (3 : ℝ)) *
          (B.det ^ 2 * vecNormSq (matVec B⁻¹.transpose w)) ^ ((1 : ℝ) / (3 : ℝ)) := by
  have hdet_invT : B⁻¹.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose, det_inv_real]
    exact inv_ne_zero hdet
  obtain ⟨U, hUcol, hUdet⟩ := unimodular_extend_4 w (shortest_primitive hdet_invT hw_ne hw_min)
  let V : Matrix (Fin 4) (Fin 4) ℤ := U.adjugate.transpose
  have hVtU : V.transpose * U = 1 := by
    dsimp only [V]
    rw [Matrix.transpose_transpose, Matrix.adjugate_mul, hUdet, one_smul]
  have hVdet : V.det = 1 := by
    have h := congrArg Matrix.det hVtU
    rw [Matrix.det_mul, Matrix.det_transpose, hUdet, mul_one, Matrix.det_one] at h
    exact h
  have hprod_VU : (V.map (Int.cast : ℤ → ℝ)).transpose * U.map (Int.cast : ℤ → ℝ) = 1 := by
    ext i j
    have h1 := congrFun (congrFun hVtU i) j
    have hcast : (((V.transpose * U) i j : ℤ) : ℝ) = ((1 : Matrix (Fin 4) (Fin 4) ℤ) i j : ℝ) :=
      by exact_mod_cast h1
    simpa [Matrix.mul_apply, Matrix.one_apply] using hcast
  have hB_inv : B.transpose * B⁻¹.transpose = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hdet),
      Matrix.transpose_one]
  let BV : Matrix (Fin 4) (Fin 4) ℝ := B * V.map (Int.cast : ℤ → ℝ)
  have hBV_mat : BV.transpose * (B⁻¹.transpose * U.map (Int.cast : ℤ → ℝ)) = 1 := by
    dsimp only [BV]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B.transpose, hB_inv,
      Matrix.one_mul, hprod_VU]
  let u : Fin 4 → ℝ := matVec B⁻¹.transpose w
  have hu_pos : 0 < vecNormSq u := matVec_normSq_pos hdet_invT hw_ne
  let unorm : ℝ := Real.sqrt (vecNormSq u)
  have hunorm_pos : 0 < unorm := Real.sqrt_pos.mpr hu_pos
  have hunorm_sq : unorm ^ 2 = vecNormSq u := Real.sq_sqrt hu_pos.le
  let u0 : Fin 4 → ℝ := fun i => u i / unorm
  have hu0_norm : vecNormSq u0 = 1 := by
    dsimp only [vecNormSq, u0]
    simp only [div_pow, ← Finset.sum_div, hunorm_sq]
    exact div_self hu_pos.ne'
  let c : Fin 3 → Fin 4 → ℝ := fun a i => BV i a.succ
  have hcol0 : ∀ k : Fin 4, (B⁻¹.transpose * U.map (Int.cast : ℤ → ℝ)) k 0 = u k := fun k => by
    simp [Matrix.mul_apply, u, matVec, hUcol]
  have hc_ortho_u : ∀ a : Fin 3, vecDot (c a) u = 0 := by
    intro a
    have hentry := congrFun (congrFun hBV_mat a.succ) 0
    have h0ne : (a.succ : Fin 4) ≠ 0 := Fin.succ_ne_zero a
    rw [Matrix.one_apply_ne h0ne] at hentry
    simpa [Matrix.mul_apply, c, vecDot, hcol0] using hentry
  have hc_ortho : ∀ a : Fin 3, vecDot (c a) u0 = 0 := by
    intro a
    have : vecDot (c a) u0 = vecDot (c a) u / unorm := by
      dsimp only [vecDot, u0]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [this, hc_ortho_u a, zero_div]
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of (fun (i j : Fin 4) => Fin.cases (u0 i) (fun a => c a i) j)
  have hM_det_sq : M.det ^ 2 = B.det ^ 2 * vecNormSq u := by
    let A : Matrix (Fin 4) (Fin 4) ℝ := M.transpose * (B⁻¹.transpose * U.map (Int.cast : ℤ → ℝ))
    have hA00 : A 0 0 = unorm := by
      have h1 : A 0 0 = vecDot u0 u := by
        dsimp only [A]; simp [Matrix.mul_apply, Function.swap, M, hcol0, vecDot]
      have h2 : vecDot u0 u = vecNormSq u / unorm := by
        dsimp only [vecDot, vecNormSq, u0]; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, h2, ← hunorm_sq, sq, mul_div_cancel_right₀ _ hunorm_pos.ne']
    have hA_succ : ∀ (a : Fin 3) (b : Fin 4), A a.succ b = if a.succ = b then 1 else 0 := by
      intro a b
      have h1 : A a.succ b = (BV.transpose * (B⁻¹.transpose * U.map (Int.cast : ℤ → ℝ))) a.succ b := by
        dsimp only [A]; simp [Matrix.mul_apply, Function.swap, M, c]
      rw [h1, hBV_mat, Matrix.one_apply]
    have hA_upper : A.IsUpperTriangular := by
      intro i j hij
      dsimp only [id] at hij
      revert hij
      refine Fin.cases ?_ (fun a => ?_) i
      · intro hij; change j.val < 0 at hij; omega
      · intro hij
        have hne : a.succ ≠ j := ne_of_gt hij
        rw [hA_succ a j]; simp only [hne, ↓reduceIte]
    have hAdet : A.det = unorm := by
      rw [Matrix.det_of_isUpperTriangular hA_upper, Fin.prod_univ_four, hA00]
      have h11 : A 1 1 = 1 := by simpa using hA_succ 0 1
      have h22 : A 2 2 = 1 := by simpa using hA_succ 1 2
      have h33 : A 3 3 = 1 := by simpa using hA_succ 2 3
      rw [h11, h22, h33]; ring
    have hdetA_mul : A.det = M.det * B.det⁻¹ := by
      dsimp only [A]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose,
        det_inv_real, det_map_intCast, hUdet, Int.cast_one, mul_one]
    have hMdet : M.det = B.det * unorm := by
      have : M.det * B.det⁻¹ = unorm := hdetA_mul.symm.trans hAdet
      calc M.det = (M.det * B.det⁻¹) * B.det := by field_simp [hdet]
        _ = B.det * unorm := by rw [this, mul_comm]
    rw [hMdet, mul_pow, hunorm_sq]
  -- 3×3 Gram matrix `G3` of `(c 0, c 1, c 2)`
  let G3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun a b : Fin 3 => vecDot (c a) (c b))
  have hG3_det : G3.det = B.det ^ 2 * vecNormSq u := by
    rw [← hM_det_sq]
    exact (gram4_det_block13 u0 c hu0_norm hc_ortho).symm
  have hG3_pos : 0 < G3.det := by rw [hG3_det]; exact mul_pos (sq_pos_of_ne_zero hdet) hu_pos
  have hc_linindep : ∀ y : Fin 3 → ℝ, (fun i => ∑ a : Fin 3, y a * c a i) = 0 → y = 0 := by
    intro y hy
    let y4 : Fin 4 → ℝ := Fin.cases 0 y
    have hMy : M.mulVec y4 = 0 := by
      ext i
      have hi := congrFun hy i
      dsimp only [Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_succ]
      simp only [M, y4, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
      have : (∑ a : Fin 3, c a i * y a) = ∑ a : Fin 3, y a * c a i :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [this]; exact hi
    have hMdet_ne : M.det ≠ 0 := by
      intro h0; have : M.det ^ 2 = 0 := by rw [h0]; norm_num
      rw [hM_det_sq] at this
      exact (mul_pos (sq_pos_of_ne_zero hdet) hu_pos).ne' this
    have hinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet_ne)
    have hy40 : y4 = 0 := by
      calc y4 = (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec y4 := by simp
        _ = (M⁻¹ * M).mulVec y4 := by rw [hinvM]
        _ = M⁻¹.mulVec (M.mulVec y4) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hMy, Matrix.mulVec_zero]
    ext a; exact congrFun hy40 a.succ
  have hg00_pos : 0 < G3 0 0 := by
    have hne : c 0 ≠ 0 := fun h0 => by
      have := hc_linindep ![1, 0, 0] (by ext i; simp [Fin.sum_univ_three, h0])
      exact one_ne_zero (congrFun this 0)
    have hnn : 0 ≤ vecNormSq (c 0) := vecNormSq_nonneg _
    have hne0 : vecNormSq (c 0) ≠ 0 := fun h => hne (vecNormSq_eq_zero.mp h)
    simpa [G3, vecDot, vecNormSq, sq] using lt_of_le_of_ne hnn hne0.symm
  -- 3×3 Cholesky factorization `R3` of `G3`
  let r00 : ℝ := Real.sqrt (G3 0 0)
  have hr00_pos : 0 < r00 := Real.sqrt_pos.mpr hg00_pos
  have hr00_sq : r00 ^ 2 = G3 0 0 := Real.sq_sqrt hg00_pos.le
  let r01 : ℝ := G3 0 1 / r00
  let r02 : ℝ := G3 0 2 / r00
  have hd11_pos : 0 < G3 1 1 - r01 ^ 2 := by
    let y : Fin 3 → ℝ := ![-(r01 / r00), 1, 0]
    have hy_ne : y ≠ 0 := fun h => one_ne_zero (congrFun h 1)
    have hvec_ne : (fun i => ∑ a : Fin 3, y a * c a i) ≠ 0 := fun h => hy_ne (hc_linindep y h)
    have hne0 : vecNormSq (fun i => ∑ a : Fin 3, y a * c a i) ≠ 0 :=
      fun h => hvec_ne (vecNormSq_eq_zero.mp h)
    have hpos : 0 < vecNormSq (fun i => ∑ a : Fin 3, y a * c a i) :=
      lt_of_le_of_ne (vecNormSq_nonneg _) hne0.symm
    have heq : vecNormSq (fun i => ∑ a : Fin 3, y a * c a i) = G3 1 1 - r01 ^ 2 := by
      have hexp : vecNormSq (fun i => -(r01 / r00) * c 0 i + c 1 i) =
          (r01 / r00) ^ 2 * G3 0 0 - 2 * (r01 / r00) * G3 0 1 + G3 1 1 := by
        dsimp only [vecNormSq, G3, Matrix.of_apply, vecDot]
        have hpt : ∀ i : Fin 4, (-(r01 / r00) * c 0 i + c 1 i) ^ 2 =
            (r01 / r00) ^ 2 * (c 0 i * c 0 i) - (2 * (r01 / r00)) * (c 0 i * c 1 i) + c 1 i * c 1 i :=
          fun i => by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : (fun i => ∑ a : Fin 3, y a * c a i) = fun i => -(r01 / r00) * c 0 i + c 1 i := by
        ext i; simp [y, Fin.sum_univ_three]
      rw [h1, hexp]
      have hr01_eq : r01 * r00 = G3 0 1 := div_mul_cancel₀ _ hr00_pos.ne'
      rw [← hr00_sq, ← hr01_eq]; field_simp [hr00_pos.ne']; ring
    linarith
  let r11 : ℝ := Real.sqrt (G3 1 1 - r01 ^ 2)
  have hr11_pos : 0 < r11 := Real.sqrt_pos.mpr hd11_pos
  have hr11_sq : r11 ^ 2 = G3 1 1 - r01 ^ 2 := Real.sq_sqrt hd11_pos.le
  let r12 : ℝ := (G3 1 2 - r01 * r02) / r11
  have hG3_sym01 : G3 1 0 = G3 0 1 := vecDot_comm _ _
  have hG3_sym02 : G3 2 0 = G3 0 2 := vecDot_comm _ _
  have hG3_sym12 : G3 2 1 = G3 1 2 := vecDot_comm _ _
  have hg01 : G3 0 1 = r00 * r01 := (mul_div_cancel₀ _ hr00_pos.ne').symm
  have hg02 : G3 0 2 = r00 * r02 := (mul_div_cancel₀ _ hr00_pos.ne').symm
  have hg11 : G3 1 1 = r01 ^ 2 + r11 ^ 2 := by linarith
  have hg12 : G3 1 2 = r01 * r02 + r11 * r12 := by
    have := mul_div_cancel₀ (G3 1 2 - r01 * r02) hr11_pos.ne'
    dsimp only [r12]; linarith
  have hd22_pos : 0 < G3 2 2 - r02 ^ 2 - r12 ^ 2 := by
    have hdet_alg : G3.det = r00 ^ 2 * r11 ^ 2 * (G3 2 2 - r02 ^ 2 - r12 ^ 2) := by
      rw [Matrix.det_fin_three, hG3_sym01, hG3_sym02, hG3_sym12, ← hr00_sq, hg01, hg02, hg11, hg12]
      ring
    rw [hdet_alg] at hG3_pos
    exact pos_of_mul_pos_right hG3_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  let r22 : ℝ := Real.sqrt (G3 2 2 - r02 ^ 2 - r12 ^ 2)
  have hr22_pos : 0 < r22 := Real.sqrt_pos.mpr hd22_pos
  have hr22_sq : r22 ^ 2 = G3 2 2 - r02 ^ 2 - r12 ^ 2 := Real.sq_sqrt hd22_pos.le
  let R3 : Matrix (Fin 3) (Fin 3) ℝ := !![r00, r01, r02; 0, r11, r12; 0, 0, r22]
  have hR3_det_val : R3.det = r00 * r11 * r22 := by
    rw [Matrix.det_fin_three]
    simp [R3, Fin.isValue]
  have hR3_det_sq : R3.det ^ 2 = B.det ^ 2 * vecNormSq u := by
    rw [← hG3_det, hR3_det_val]
    have hg22 : G3 2 2 = r02 ^ 2 + r12 ^ 2 + r22 ^ 2 := by linarith
    rw [Matrix.det_fin_three, hG3_sym01, hG3_sym02, hG3_sym12, ← hr00_sq, hg01, hg02, hg11, hg12, hg22]
    ring
  have hR3_det_ne : R3.det ≠ 0 := by
    rw [hR3_det_val]
    exact mul_ne_zero (mul_ne_zero hr00_pos.ne' hr11_pos.ne') hr22_pos.ne'
  have hR3_norm : ∀ x : Fin 3 → ℤ,
      vecNormSq (matVec R3 x) = vecNormSq (fun i => ∑ a : Fin 3, (x a : ℝ) * c a i) := by
    intro x
    have hg22 : G3 2 2 = r02 ^ 2 + r12 ^ 2 + r22 ^ 2 := by linarith
    have hRHS : vecNormSq (fun i => ∑ a : Fin 3, (x a : ℝ) * c a i) =
        (x 0 : ℝ) ^ 2 * G3 0 0 + (x 1 : ℝ) ^ 2 * G3 1 1 + (x 2 : ℝ) ^ 2 * G3 2 2 +
        2 * (x 0 : ℝ) * (x 1 : ℝ) * G3 0 1 + 2 * (x 0 : ℝ) * (x 2 : ℝ) * G3 0 2 +
        2 * (x 1 : ℝ) * (x 2 : ℝ) * G3 1 2 := by
      dsimp only [vecNormSq, G3, Matrix.of_apply, vecDot]
      simp only [Fin.sum_univ_three]
      have hpt : ∀ i : Fin 4,
          ((x 0 : ℝ) * c 0 i + (x 1 : ℝ) * c 1 i + (x 2 : ℝ) * c 2 i) ^ 2 =
            (x 0 : ℝ) ^ 2 * (c 0 i * c 0 i) + (x 1 : ℝ) ^ 2 * (c 1 i * c 1 i) +
            (x 2 : ℝ) ^ 2 * (c 2 i * c 2 i) + (2 * (x 0 : ℝ) * (x 1 : ℝ)) * (c 0 i * c 1 i) +
            (2 * (x 0 : ℝ) * (x 2 : ℝ)) * (c 0 i * c 2 i) +
            (2 * (x 1 : ℝ) * (x 2 : ℝ)) * (c 1 i * c 2 i) := fun i => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hRHS, ← hr00_sq, hg01, hg02, hg11, hg12, hg22]
    dsimp only [vecNormSq, matVec, R3]
    simp [Fin.sum_univ_three, Fin.isValue]
    ring
  obtain ⟨x, hx_ne, hx_le⟩ := exactHermite_3_mat R3 hR3_det_ne
  let v : Fin 4 → ℤ := fun i => ∑ a : Fin 3, V i a.succ * x a
  have hv_ne : v ≠ 0 := by
    intro h0
    let x4 : Fin 4 → ℤ := Fin.cases 0 x
    have hx4_ne : x4 ≠ 0 := by
      intro h; apply hx_ne; ext a; exact congrFun h a.succ
    have hdetVR : (V.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      rw [det_map_intCast, hVdet]; norm_num
    apply matVec_ne_zero hdetVR hx4_ne
    ext i
    have hi := congrFun h0 i
    have : ((∑ a : Fin 3, V i a.succ * x a : ℤ) : ℝ) = 0 := by exact_mod_cast hi
    simpa [matVec, Fin.sum_univ_succ, x4] using this
  have hBv_eq : matVec B v = fun i => ∑ a : Fin 3, (x a : ℝ) * c a i := by
    ext i
    have hc_entry : ∀ a : Fin 3, c a i = ∑ k : Fin 4, B i k * (V k a.succ : ℝ) := fun a => by
      dsimp only [c, BV]; simp [Matrix.mul_apply]
    simp_rw [hc_entry]
    dsimp only [matVec, v]
    simp only [Int.cast_sum, Int.cast_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
  refine ⟨v, hv_ne, ?_⟩
  rw [hBv_eq, ← hR3_norm x, ← hR3_det_sq]
  exact hx_le

/-- Exact 4D Hermite bound `λ₁(B)² ≤ √2 * (det B²)^{1/4}` for any invertible 4×4 matrix `B`. -/
theorem exactHermite_4_mat (B : Matrix (Fin 4) (Fin 4) ℝ) (hdet : B.det ≠ 0) :
    ∃ v : Fin 4 → ℤ, v ≠ 0 ∧
      vecNormSq (matVec B v) ≤ Real.sqrt 2 * (B.det ^ 2) ^ ((1 : ℝ) / (4 : ℝ)) := by
  have hdet_invT : B⁻¹.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose, det_inv_real]; exact inv_ne_zero hdet
  obtain ⟨v0, hv0_ne, hv0_min⟩ := exists_shortest_mat (by norm_num : 0 < 4) B hdet
  obtain ⟨w0, hw0_ne, hw0_min⟩ := exists_shortest_mat (by norm_num : 0 < 4) B⁻¹.transpose hdet_invT
  let lamP : ℝ := vecNormSq (matVec B v0)
  let lamD : ℝ := vecNormSq (matVec B⁻¹.transpose w0)
  have hlamP_pos : 0 < lamP := matVec_normSq_pos hdet hv0_ne
  have hlamD_pos : 0 < lamD := matVec_normSq_pos hdet_invT hw0_ne
  obtain ⟨v1, hv1_ne, hv1_le⟩ := mordell_step_4 B hdet w0 hw0_ne hw0_min
  have hstepP : lamP ≤ (2 : ℝ) ^ ((1 : ℝ) / (3 : ℝ)) * (B.det ^ 2 * lamD) ^ ((1 : ℝ) / (3 : ℝ)) :=
    (hv0_min v1 hv1_ne).trans hv1_le
  have hdual_dual : (B⁻¹.transpose)⁻¹.transpose = B := by
    rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.nonsing_inv_nonsing_inv B (isUnit_iff_ne_zero.mpr hdet)]
  obtain ⟨w1, hw1_ne, hw1_le⟩ := mordell_step_4 B⁻¹.transpose hdet_invT v0 hv0_ne (by
    rw [hdual_dual]; exact hv0_min)
  rw [hdual_dual] at hw1_le
  have hstepD : lamD ≤ (2 : ℝ) ^ ((1 : ℝ) / (3 : ℝ)) *
      ((B⁻¹.transpose).det ^ 2 * lamP) ^ ((1 : ℝ) / (3 : ℝ)) :=
    (hw0_min w1 hw1_ne).trans hw1_le
  have hP3 : lamP ^ 3 ≤ 2 * B.det ^ 2 * lamD := by
    have h := pow_le_pow_left₀ hlamP_pos.le hstepP 3
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)] at h
    have hexp : ((1 : ℝ) / (3 : ℝ)) * ((3 : Nat) : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one, Real.rpow_one] at h
    linarith
  have hD3 : lamD ^ 3 ≤ 2 * (B.det ^ 2)⁻¹ * lamP := by
    have h := pow_le_pow_left₀ hlamD_pos.le hstepD 3
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)] at h
    have hexp : ((1 : ℝ) / (3 : ℝ)) * ((3 : Nat) : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one, Real.rpow_one, Matrix.det_transpose, det_inv_real, inv_pow] at h
    linarith
  have hP9 : lamP ^ 9 ≤ 16 * (B.det ^ 2) ^ 2 * lamP := by
    have h1 : (lamP ^ 3) ^ 3 ≤ (2 * B.det ^ 2 * lamD) ^ 3 :=
      pow_le_pow_left₀ (pow_nonneg hlamP_pos.le 3) hP3 3
    have h2 : (2 * B.det ^ 2 * lamD) ^ 3 = 8 * (B.det ^ 2) ^ 3 * lamD ^ 3 := by ring
    rw [h2] at h1
    have h3 : 8 * (B.det ^ 2) ^ 3 * lamD ^ 3 ≤ 8 * (B.det ^ 2) ^ 3 * (2 * (B.det ^ 2)⁻¹ * lamP) :=
      mul_le_mul_of_nonneg_left hD3 (by positivity)
    have h4 : 8 * (B.det ^ 2) ^ 3 * (2 * (B.det ^ 2)⁻¹ * lamP) = 16 * (B.det ^ 2) ^ 2 * lamP := by
      have hB2 : B.det ^ 2 ≠ 0 := pow_ne_zero 2 hdet
      field_simp [hB2]; ring
    have h9 : (lamP ^ 3) ^ 3 = lamP ^ 9 := by ring
    linarith
  have hP8 : lamP ^ 8 ≤ 16 * (B.det ^ 2) ^ 2 := by
    have h : lamP * lamP ^ 8 ≤ lamP * (16 * (B.det ^ 2) ^ 2) := by
      have : lamP * lamP ^ 8 = lamP ^ 9 := by ring
      linarith
    exact le_of_mul_le_mul_left h hlamP_pos
  have hP4 : lamP ^ 4 ≤ 4 * B.det ^ 2 := by
    have hsq : (lamP ^ 4) ^ 2 ≤ (4 * B.det ^ 2) ^ 2 := by
      have hL : (lamP ^ 4) ^ 2 = lamP ^ 8 := by ring
      have hR : (4 * B.det ^ 2) ^ 2 = 16 * (B.det ^ 2) ^ 2 := by ring
      linarith
    nlinarith [pow_nonneg hlamP_pos.le 4, sq_nonneg B.det]
  refine ⟨v0, hv0_ne, ?_⟩
  change lamP ≤ Real.sqrt 2 * (B.det ^ 2) ^ ((1 : ℝ) / (4 : ℝ))
  have hpow : (lamP ^ 4) ^ ((1 : ℝ) / (4 : ℝ)) ≤ (4 * B.det ^ 2) ^ ((1 : ℝ) / (4 : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hlamP_pos.le 4) hP4 (by norm_num)
  rw [← Real.rpow_natCast lamP 4, ← Real.rpow_mul hlamP_pos.le] at hpow
  have hexp : ((4 : Nat) : ℝ) * ((1 : ℝ) / (4 : ℝ)) = 1 := by norm_num
  rw [hexp, Real.rpow_one, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg _)] at hpow
  have h4rt : (4 : ℝ) ^ ((1 : ℝ) / (4 : ℝ)) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h4rt] at hpow
  exact hpow

/-! ## Section 6: Upper-Triangular Exports (Matching `checkCeCertI_sound` Signature) -/

private theorem upperTri_primal_eq {d : Nat} (R : Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (v : Fin d → ℤ) :
    vecNormSq (matVec R v) = ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 := by
  dsimp only [vecNormSq, matVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact (Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) fun j _ hj => by
    have hij : j < i := not_le.mp (by simpa [Finset.mem_Ici] using hj)
    rw [hupper hij, zero_mul]).symm

private theorem upperTri_det_sq {d : Nat} (R : Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) :
    R.det ^ 2 = ∏ i : Fin d, R i i ^ 2 := by
  rw [Matrix.det_of_isUpperTriangular hupper, Finset.prod_pow]

private theorem upperTri_det_ne_zero {d : Nat} (R : Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    R.det ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular hupper]
  exact (Finset.prod_pos fun i _ => hdiag i).ne'

/-- Exact Hermite bound in `d = 2`: `γ_2 = 2 / √3`. -/
theorem exactHermite_2
    (R : _root_.Matrix (Fin 2) (Fin 2) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 2, 0 < R i i) :
    ∃ v : Fin 2 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 2, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (2 / Real.sqrt 3) * (∏ i : Fin 2, R i i ^ 2) ^ ((1 : ℝ) / (2 : ℝ)) := by
  obtain ⟨v, hv_ne, hv_le⟩ := exactHermite_2_mat R (upperTri_det_ne_zero R hupper hdiag)
  rw [upperTri_primal_eq R hupper v, upperTri_det_sq R hupper] at hv_le
  exact ⟨v, hv_ne, hv_le⟩

/-- Rational Hermite bound in `d = 2`: `γ_2 ≤ 115471 / 100000`. -/
theorem exactHermite_2_rat
    (R : _root_.Matrix (Fin 2) (Fin 2) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 2, 0 < R i i) :
    ∃ v : Fin 2 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 2, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((115471 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 2, R i i ^ 2) ^ ((1 : ℝ) / (2 : ℝ)) := by
  obtain ⟨v, hv_ne, hv_le⟩ := exactHermite_2 R hupper hdiag
  have hconst : 2 / Real.sqrt 3 ≤ (115471 : ℝ) / 100000 := by
    have hrt3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_le_div_iff₀ hrt3 (by norm_num : (0 : ℝ) < 100000)]
    have hsq : (2 * (100000 : ℝ)) ^ 2 ≤ (115471 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith
  have hdet_nn : 0 ≤ (∏ i : Fin 2, R i i ^ 2) ^ ((1 : ℝ) / (2 : ℝ)) :=
    Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) _
  exact ⟨v, hv_ne, hv_le.trans (mul_le_mul_of_nonneg_right hconst hdet_nn)⟩

/-- Exact Hermite bound in `d = 3`: `γ_3 = 2^{1/3}`. -/
theorem exactHermite_3
    (R : _root_.Matrix (Fin 3) (Fin 3) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 3, 0 < R i i) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 3, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (2 : ℝ) ^ ((1 : ℝ) / (3 : ℝ)) * (∏ i : Fin 3, R i i ^ 2) ^ ((1 : ℝ) / (3 : ℝ)) := by
  obtain ⟨v, hv_ne, hv_le⟩ := exactHermite_3_mat R (upperTri_det_ne_zero R hupper hdiag)
  rw [upperTri_primal_eq R hupper v, upperTri_det_sq R hupper] at hv_le
  exact ⟨v, hv_ne, hv_le⟩

/-- Rational Hermite bound in `d = 3`: `γ_3 ≤ 125993 / 100000`. -/
theorem exactHermite_3_rat
    (R : _root_.Matrix (Fin 3) (Fin 3) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 3, 0 < R i i) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 3, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((125993 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 3, R i i ^ 2) ^ ((1 : ℝ) / (3 : ℝ)) := by
  obtain ⟨v, hv_ne, hv_le⟩ := exactHermite_3 R hupper hdiag
  have hconst : (2 : ℝ) ^ ((1 : ℝ) / (3 : ℝ)) ≤ (125993 : ℝ) / 100000 := by
    have hcube : (2 : ℝ) ≤ ((125993 : ℝ) / 100000) ^ 3 := by norm_num
    have hpow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast ((125993 : ℝ) / 100000) 3, ← Real.rpow_mul (by norm_num)] at hpow
    have hexp : ((3 : Nat) : ℝ) * ((1 : ℝ) / (3 : ℝ)) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at hpow
    exact hpow
  have hdet_nn : 0 ≤ (∏ i : Fin 3, R i i ^ 2) ^ ((1 : ℝ) / (3 : ℝ)) :=
    Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) _
  exact ⟨v, hv_ne, hv_le.trans (mul_le_mul_of_nonneg_right hconst hdet_nn)⟩

/-- Exact Hermite bound in `d = 4`: `γ_4 = √2`. -/
theorem exactHermite_4
    (R : _root_.Matrix (Fin 4) (Fin 4) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 4, 0 < R i i) :
    ∃ v : Fin 4 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 4, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        Real.sqrt 2 * (∏ i : Fin 4, R i i ^ 2) ^ ((1 : ℝ) / (4 : ℝ)) := by
  obtain ⟨v, hv_ne, hv_le⟩ := exactHermite_4_mat R (upperTri_det_ne_zero R hupper hdiag)
  rw [upperTri_primal_eq R hupper v, upperTri_det_sq R hupper] at hv_le
  exact ⟨v, hv_ne, hv_le⟩

/-- Rational Hermite bound in `d = 4`: `γ_4 ≤ 141422 / 100000`. -/
theorem exactHermite_4_rat
    (R : _root_.Matrix (Fin 4) (Fin 4) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 4, 0 < R i i) :
    ∃ v : Fin 4 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 4, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((141422 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 4, R i i ^ 2) ^ ((1 : ℝ) / (4 : ℝ)) := by
  obtain ⟨v, hv_ne, hv_le⟩ := exactHermite_4 R hupper hdiag
  have hconst : Real.sqrt 2 ≤ (141422 : ℝ) / 100000 := by
    have hsq : (Real.sqrt 2) ^ 2 ≤ ((141422 : ℝ) / 100000) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hdet_nn : 0 ≤ (∏ i : Fin 4, R i i ^ 2) ^ ((1 : ℝ) / (4 : ℝ)) :=
    Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) _
  exact ⟨v, hv_ne, hv_le.trans (mul_le_mul_of_nonneg_right hconst hdet_nn)⟩


end HermiteSVP.Bkz.ExactHermite
