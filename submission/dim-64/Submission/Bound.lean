import Submission.LLLMathGen2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Progressive LLL Potential-Ratio Theorem (`ProgLLLMath.lean`)

Proves the exact potential-ratio bound for 2-stage Progressive LLL (inspired by
Noah Stephens-Davidowitz's Progressive LLL observation):
If `B1` is `alpha`-Lovász reduced (`1 ≤ alpha`, `∀ a, a + 1 < k → gsSqQ B1 a ≤ alpha * gsSqQ B1 (a + 1)`),
then for ANY basis `Bt` spanning the same lattice (`SameRowLat Bt B1`, `det Bt ≠ 0`):
1. `bD_le_alpha_pow_mul_bD_of_lovasz`: for all `m ≤ k`,
   `(bD (gramMat B1) m : ℚ) ≤ alpha ^ (m * (k - m)) * (bD (gramMat Bt) m : ℚ)`.
2. `lllPhi_le_alpha_pow_mul_lllPhi_of_lovasz`:
   `(lllPhi (gramMat B1) : ℚ) ≤ alpha ^ (k * (k * k - 1) / 6) * (lllPhi (gramMat Bt) : ℚ)`.

Proof is completely elementary (unimodular GCD reduction on the rightmost nonzero column +
Schur-complement Gram determinant factorization), requiring zero Cauchy-Binet or exterior algebra.
-/

namespace HermiteSVP.Gen

open scoped BigOperators

/-- Gram matrix of `m` integer rows in `ℤ^k`. -/
def gramSub {m k : Nat} (A : Fin m → Fin k → Int) : Matrix (Fin m) (Fin m) Int :=
  Matrix.of fun a b => ∑ c : Fin k, A a c * A b c

/-- Gram matrix of `m` rational rows in `ℚ^k`. -/
noncomputable def gramMatQ {m k : Nat} (A : Fin m → Fin k → ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun a b => gsDot (A a) (A b)

private theorem gramSub_cast {m k : Nat} (A : Fin m → Fin k → Int) :
    ((gramSub A).det : ℚ) = (gramMatQ (fun a c => (A a c : ℚ))).det := by
  rw [Int.cast_det]
  congr 1; ext a b
  simp [gramSub, gramMatQ, gsDot]

private theorem bD_eq_gramSub_det {k m : Nat} (B : Fin k → Fin k → Int) (hm : m ≤ k) :
    bD (gramMat B) m = (gramSub (fun a : Fin m => B ⟨a.val, by omega⟩)).det := by
  simp only [bD, hm, dite_true, gramMat, gramSub, Matrix.of_apply]

/-- Swapping two rows of `A : Fin m → Fin k → Int` preserves `(gramSub A).det`. -/
private theorem gramSub_det_swap {m k : Nat} (A : Fin m → Fin k → Int) (i j : Fin m) :
    (gramSub (fun a => A (Equiv.swap i j a))).det = (gramSub A).det := by
  have hsub : gramSub (fun a => A (Equiv.swap i j a)) =
      (gramSub A).submatrix (Equiv.swap i j) (Equiv.swap i j) := by
    ext a b; simp [gramSub]
  rw [hsub]
  have hsplit : (gramSub A).submatrix (Equiv.swap i j) (Equiv.swap i j) =
      ((gramSub A).submatrix id (Equiv.swap i j)).submatrix (Equiv.swap i j) id := rfl
  rw [hsplit, Matrix.det_permute, Matrix.det_permute']
  by_cases hij : i = j
  · subst hij; simp
  · have hs : (Equiv.Perm.sign (Equiv.swap i j) : Int) * (Equiv.Perm.sign (Equiv.swap i j) : Int) = 1 := by
      rw [Equiv.Perm.sign_swap hij]; norm_num
    change (Equiv.Perm.sign (Equiv.swap i j) : Int) *
      ((Equiv.Perm.sign (Equiv.swap i j) : Int) * (gramSub A).det) = (gramSub A).det
    rw [← mul_assoc, hs, one_mul]

/-- Subtracting `q` times row `j` from row `i` (`i ≠ j`) preserves `(gramSub A).det`. -/
private theorem gramSub_det_rowUpdate {m k : Nat} (A : Fin m → Fin k → Int)
    {i j : Fin m} (hij : i ≠ j) (q : Int) :
    (gramSub (fun a c => if a = i then A i c - q * A j c else A a c)).det = (gramSub A).det := by
  let A' : Fin m → Fin k → Int := fun a c => if a = i then A i c - q * A j c else A a c
  let U : Matrix (Fin m) (Fin m) Int :=
    (1 : Matrix (Fin m) (Fin m) Int).updateRow i
      ((1 : Matrix (Fin m) (Fin m) Int) i + (-q) • (1 : Matrix (Fin m) (Fin m) Int) j)
  have hM : Matrix.of A' = U * Matrix.of A := by
    ext a c
    simp only [Matrix.of_apply, Matrix.mul_apply, A', U]
    by_cases ha : a = i
    · subst ha
      simp only [ite_true, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.one_apply, add_mul, Finset.sum_add_distrib]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    · simp only [ha, ite_false, Matrix.updateRow_ne ha, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hG : gramSub A' = U * gramSub A * U.transpose := by
    have h1 : gramSub A' = Matrix.of A' * (Matrix.of A').transpose := by
      ext a b; simp [gramSub, Matrix.mul_apply]
    have h2 : gramSub A = Matrix.of A * (Matrix.of A).transpose := by
      ext a b; simp [gramSub, Matrix.mul_apply]
    rw [h1, h2, hM, Matrix.transpose_mul]; simp [Matrix.mul_assoc]
  have hUdet : U.det = 1 := by
    dsimp only [U]
    rw [Matrix.det_updateRow_add_smul_self _ hij, Matrix.det_one]
  rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hUdet]; ring

/-- Block Schur-complement Gram determinant factorization:
if the top `m × m` Gram matrix `G_top` is nonsingular, then `det G = det G_top * ‖v_perp‖^2`,
where `v_perp = A (Fin.last m) - ∑ r, c r * A r.castSucc` is orthogonal to all `A r.castSucc`. -/
private theorem gramMatQ_det_eq_mul_perp {m k : Nat} (A : Fin (m + 1) → Fin k → ℚ)
    (hdet_top : (gramMatQ (fun r : Fin m => A r.castSucc)).det ≠ 0) :
    ∃ (c : Fin m → ℚ),
      let v_perp : Fin k → ℚ := fun col => A (Fin.last m) col - ∑ r : Fin m, c r * A r.castSucc col
      (∀ r : Fin m, gsDot v_perp (A r.castSucc) = 0) ∧
      (gramMatQ A).det = (gramMatQ (fun r : Fin m => A r.castSucc)).det * gsDot v_perp v_perp := by
  let A_top : Fin m → Fin k → ℚ := fun r => A r.castSucc
  let G_top : Matrix (Fin m) (Fin m) ℚ := gramMatQ A_top
  let w : Fin m → ℚ := fun r => gsDot (A (Fin.last m)) (A_top r)
  let c : Fin m → ℚ := G_top⁻¹.mulVec w
  let v_perp : Fin k → ℚ := fun col => A (Fin.last m) col - ∑ r : Fin m, c r * A_top r col
  have hGtop_symm : G_top.transpose = G_top := by
    ext a b; simp [G_top, gramMatQ, gsDot_comm]
  have hGc : G_top.mulVec c = w := by
    have hunit : IsUnit G_top.det := isUnit_iff_ne_zero.mpr hdet_top
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G_top hunit, Matrix.one_mulVec]
  have horth : ∀ r : Fin m, gsDot v_perp (A_top r) = 0 := by
    intro r
    have h1 : gsDot v_perp (A_top r) = w r - ∑ s : Fin m, c s * G_top r s := by
      dsimp only [v_perp, w, G_top, gramMatQ, Matrix.of_apply]
      rw [gsDot_sub_left, gsDot_sum_left]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [gsDot_smul_left, gsDot_comm]
    have h2 : ∑ s : Fin m, c s * G_top r s = w r := by
      have hr := congrFun hGc r
      simp only [Matrix.mulVec, dotProduct] at hr
      simpa [mul_comm] using hr
    linarith
  refine ⟨c, horth, ?_⟩
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := Matrix.of fun a b =>
    if a = b then 1
    else if a = Fin.last m then
      if hb : b.val < m then -c ⟨b.val, hb⟩ else 0
    else 0
  have hL_tri : L.transpose.BlockTriangular id := fun a b hab => by
    have hlt : b.val < a.val := hab
    have hne : b ≠ a := fun h => by subst h; omega
    have hb_ne_last : b ≠ Fin.last m := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    simp [Matrix.transpose_apply, L, hne, hb_ne_last]
  have hL_det : L.det = 1 := by
    rw [← Matrix.det_transpose L, Matrix.det_of_upperTriangular hL_tri]
    exact Finset.prod_eq_one fun a _ => by simp [Matrix.transpose_apply, L]
  let B : Fin (m + 1) → Fin k → ℚ := fun a =>
    if ha : a.val < m then A_top ⟨a.val, ha⟩ else v_perp
  have hLA : ∀ a col, ∑ b : Fin (m + 1), L a b * A b col = B a col := by
    intro a col
    by_cases ha : a.val < m
    · have ha_ne : a ≠ Fin.last m := fun h => by have := congrArg Fin.val h; simp at this; omega
      have hsum : ∑ b : Fin (m + 1), L a b * A b col = A a col := by
        rw [Finset.sum_eq_single a]
        · simp [L]
        · intro b _ hba; simp [L, Ne.symm hba, ha_ne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum]
      simp only [B, ha, dite_true, A_top]
      exact congrFun (congrArg A (Fin.ext rfl)) col
    · have ha_last : a = Fin.last m := Fin.ext (by simp; omega)
      subst ha_last
      have hne_last : ∀ x : Fin m, Fin.last m ≠ x.castSucc := fun x => (Fin.castSucc_ne_last x).symm
      rw [Fin.sum_univ_castSucc]
      simp only [L, Matrix.of_apply, ite_true, one_mul, hne_last, ite_false,
        Fin.val_castSucc, Fin.is_lt, dite_true, Fin.eta, B, Fin.val_last, lt_irrefl, dite_false,
        v_perp, neg_mul, Finset.sum_neg_distrib]
      ring
  have hLGL : L * gramMatQ A * L.transpose = gramMatQ B := by
    ext a b
    have h1 : (L * gramMatQ A * L.transpose) a b =
        gsDot (fun col => ∑ x : Fin (m + 1), L a x * A x col)
              (fun col => ∑ y : Fin (m + 1), L b y * A y col) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, gramMatQ, Matrix.of_apply, gsDot]
      calc ∑ y : Fin (m + 1), (∑ x : Fin (m + 1), L a x * ∑ col : Fin k, A x col * A y col) * L b y
          = ∑ y : Fin (m + 1), ∑ x : Fin (m + 1), ∑ col : Fin k, L a x * (A x col * A y col) * L b y :=
            Finset.sum_congr rfl fun _ _ => by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ y : Fin (m + 1), ∑ col : Fin k, ∑ x : Fin (m + 1), L a x * (A x col * A y col) * L b y :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ col : Fin k, ∑ y : Fin (m + 1), ∑ x : Fin (m + 1), L a x * (A x col * A y col) * L b y :=
            Finset.sum_comm
        _ = ∑ col : Fin k, (∑ x : Fin (m + 1), L a x * A x col) * (∑ y : Fin (m + 1), L b y * A y col) :=
            Finset.sum_congr rfl fun _ _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    simp_rw [hLA]
    rfl
  have hB_block : (gramMatQ B).det = G_top.det * gsDot v_perp v_perp := by
    rw [Matrix.det_succ_row (gramMatQ B) (Fin.last m)]
    rw [Finset.sum_eq_single (Fin.last m)]
    · have hsign : (-1 : ℚ) ^ ((Fin.last m : Fin (m + 1)).val + (Fin.last m : Fin (m + 1)).val) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      have hent : gramMatQ B (Fin.last m) (Fin.last m) = gsDot v_perp v_perp := by
        simp [gramMatQ, B]
      have hsub : (gramMatQ B).submatrix (Fin.last m).succAbove (Fin.last m).succAbove = G_top := by
        ext r s
        simp [Matrix.submatrix_apply, Fin.succAbove_last, gramMatQ, B, G_top]
      rw [hsign, one_mul, hent, hsub]; ring
    · intro j _ hne
      have hj : j.val < m := by
        have hlt := j.isLt
        have hne' : j.val ≠ m := fun h => hne (Fin.ext h)
        omega
      have hzero : gramMatQ B (Fin.last m) j = 0 := by
        simp only [gramMatQ, Matrix.of_apply, B, Fin.val_last, lt_irrefl, dite_false, hj, dite_true]
        exact horth ⟨j.val, hj⟩
      rw [hzero, mul_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdet_eq : (gramMatQ B).det = (gramMatQ A).det := by
    rw [← hLGL, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det]; ring
  rw [← hdet_eq, hB_block]

/-- Gram matrix of linearly independent rows over `ℚ` has strictly positive determinant. -/
private theorem gramMatQ_det_pos_of_linIndep : ∀ {m k : Nat} (A : Fin m → Fin k → ℚ),
    (∀ d : Fin m → ℚ, (∀ col : Fin k, ∑ a : Fin m, d a * A a col = 0) → d = 0) →
    0 < (gramMatQ A).det := by
  intro m
  induction m with
  | zero => intro k A _; simp [gramMatQ]
  | succ m ih =>
    intro k A hli
    have hli_top : ∀ d : Fin m → ℚ, (∀ col : Fin k, ∑ r : Fin m, d r * A r.castSucc col = 0) → d = 0 := by
      intro d hd
      let d' : Fin (m + 1) → ℚ := Fin.snoc d 0
      have hd' : ∀ col, ∑ a : Fin (m + 1), d' a * A a col = 0 := fun col => by
        rw [Fin.sum_univ_castSucc]
        simp [d', hd col]
      have h0 := hli d' hd'
      funext r
      have := congrFun h0 r.castSucc
      simpa [d'] using this
    have hpos_top : 0 < (gramMatQ (fun r : Fin m => A r.castSucc)).det := ih _ hli_top
    obtain ⟨c, _, hfac⟩ := gramMatQ_det_eq_mul_perp A hpos_top.ne'
    let v_perp : Fin k → ℚ := fun col => A (Fin.last m) col - ∑ r : Fin m, c r * A r.castSucc col
    have hne : v_perp ≠ 0 := by
      intro hz
      let d : Fin (m + 1) → ℚ := Fin.snoc (fun r => -c r) 1
      have hd : ∀ col, ∑ a : Fin (m + 1), d a * A a col = 0 := fun col => by
        rw [Fin.sum_univ_castSucc]
        simp only [d, Fin.snoc_castSucc, Fin.snoc_last, one_mul, neg_mul, Finset.sum_neg_distrib]
        have hcol := congrFun hz col
        dsimp only [v_perp, Pi.zero_apply] at hcol
        linarith
      have h0 := hli d hd
      have := congrFun h0 (Fin.last m)
      simp [d] at this
    have hvp_pos : 0 < gsDot v_perp v_perp := gsDot_self_pos_of_ne hne
    rw [hfac]
    exact mul_pos hpos_top hvp_pos

/-- Positive Gram determinant implies linear independence of the rows over `ℚ`. -/
private theorem linIndep_of_gramSub_det_pos {m k : Nat} (A : Fin m → Fin k → Int)
    (hpos : 0 < (gramSub A).det) :
    ∀ d : Fin m → ℚ, (∀ col : Fin k, ∑ a : Fin m, d a * (A a col : ℚ) = 0) → d = 0 := by
  intro d hd
  let G := gramMatQ (fun a c => (A a c : ℚ))
  have hGne : G.det ≠ 0 := by
    have h1 : (0 : ℚ) < ((gramSub A).det : ℚ) := by exact_mod_cast hpos
    rw [gramSub_cast] at h1
    exact h1.ne'
  have hmul : G.mulVec d = 0 := funext fun b => by
    simp only [G, Matrix.mulVec, dotProduct, gramMatQ, Matrix.of_apply, gsDot, Pi.zero_apply]
    calc ∑ a : Fin m, (∑ col : Fin k, (A b col : ℚ) * (A a col : ℚ)) * d a
        = ∑ a : Fin m, ∑ col : Fin k, (A b col : ℚ) * (d a * (A a col : ℚ)) :=
          Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ col : Fin k, ∑ a : Fin m, (A b col : ℚ) * (d a * (A a col : ℚ)) := Finset.sum_comm
      _ = ∑ col : Fin k, (A b col : ℚ) * ∑ a : Fin m, d a * (A a col : ℚ) :=
          Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
      _ = 0 := Finset.sum_eq_zero fun col _ => by rw [hd col, mul_zero]
  have hadj := congrArg (G.adjugate.mulVec) hmul
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hadj
  exact funext fun a => (mul_eq_zero.mp (congrFun hadj a)).resolve_left hGne

/-- Unimodular Euclidean reduction of a nonzero column `jmax` in `(A, U)` so that ONLY the last row
has a nonzero entry in column `jmax`, while preserving `(gramSub A).det`, `hAU`, and all zero columns `> jmax`. -/
private theorem reduce_col_to_last {m k : Nat} (B1 : Fin k → Fin k → Int) (jmax : Fin k) :
    ∀ (N : Nat) (A : Fin (m + 1) → Fin k → Int) (U : Fin (m + 1) → Fin k → Int),
      (∑ a : Fin (m + 1), (U a jmax).natAbs) = N →
      (∃ a : Fin (m + 1), U a jmax ≠ 0) →
      (∀ a c, A a c = ∑ j : Fin k, U a j * B1 j c) →
      (∀ a (j : Fin k), jmax.val < j.val → U a j = 0) →
      ∃ (A' : Fin (m + 1) → Fin k → Int) (U' : Fin (m + 1) → Fin k → Int),
        (gramSub A').det = (gramSub A).det ∧
        (∀ a c, A' a c = ∑ j : Fin k, U' a j * B1 j c) ∧
        (∀ a (j : Fin k), jmax.val < j.val → U' a j = 0) ∧
        (∀ r : Fin m, U' r.castSucc jmax = 0) ∧
        U' (Fin.last m) jmax ≠ 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro A U hN hne hAU hzero
    by_cases htwo : ∃ a b : Fin (m + 1), a ≠ b ∧ U a jmax ≠ 0 ∧ U b jmax ≠ 0
    · obtain ⟨a0, b0, hab0, ha0, hb0⟩ := htwo
      -- Order (a, b) so (U b jmax).natAbs ≤ (U a jmax).natAbs
      have hpair : ∃ a b : Fin (m + 1), a ≠ b ∧ U a jmax ≠ 0 ∧ U b jmax ≠ 0 ∧
          (U b jmax).natAbs ≤ (U a jmax).natAbs := by
        by_cases hle : (U b0 jmax).natAbs ≤ (U a0 jmax).natAbs
        · exact ⟨a0, b0, hab0, ha0, hb0, hle⟩
        · exact ⟨b0, a0, hab0.symm, hb0, ha0, by omega⟩
      obtain ⟨a, b, hab, ha_nz, hb_nz, hle⟩ := hpair
      let q : Int := U a jmax / U b jmax
      let A1 : Fin (m + 1) → Fin k → Int := fun r c => if r = a then A a c - q * A b c else A r c
      let U1 : Fin (m + 1) → Fin k → Int := fun r j => if r = a then U a j - q * U b j else U r j
      have hdet1 : (gramSub A1).det = (gramSub A).det := gramSub_det_rowUpdate A hab q
      have hAU1 : ∀ r c, A1 r c = ∑ j : Fin k, U1 r j * B1 j c := by
        intro r c
        by_cases hr : r = a
        · subst hr
          simp only [A1, U1, ite_true]
          rw [hAU r c, hAU b c, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        · simp only [A1, U1, hr, ite_false]; exact hAU r c
      have hzero1 : ∀ r (j : Fin k), jmax.val < j.val → U1 r j = 0 := by
        intro r j hj
        by_cases hr : r = a
        · subst hr; simp only [U1, ite_true, hzero r j hj, hzero b j hj]; ring
        · simp only [U1, hr, ite_false]; exact hzero r j hj
      have hne1 : ∃ r : Fin (m + 1), U1 r jmax ≠ 0 := ⟨b, by simp [U1, hab.symm, hb_nz]⟩
      have hrem_eq : U1 a jmax = U a jmax % U b jmax := by
        simp only [U1, ite_true]
        have hdiv := Int.mul_ediv_add_emod (U a jmax) (U b jmax)
        dsimp only [q]; linarith
      have hrem_lt : (U1 a jmax).natAbs < (U a jmax).natAbs := by
        rw [hrem_eq]
        have h1 : (U a jmax % U b jmax).natAbs < (U b jmax).natAbs := by
          have hnn := Int.emod_nonneg (U a jmax) hb_nz
          have hlt := Int.emod_lt (U a jmax) hb_nz
          omega
        omega
      have hN1_lt : (∑ r : Fin (m + 1), (U1 r jmax).natAbs) < N := by
        rw [← hN]
        have hsplit1 := (Finset.add_sum_erase Finset.univ (fun r => (U1 r jmax).natAbs) (Finset.mem_univ a)).symm
        have hsplit0 := (Finset.add_sum_erase Finset.univ (fun r => (U r jmax).natAbs) (Finset.mem_univ a)).symm
        rw [hsplit1, hsplit0]
        have hrest : ∑ r ∈ Finset.univ.erase a, (U1 r jmax).natAbs =
            ∑ r ∈ Finset.univ.erase a, (U r jmax).natAbs :=
          Finset.sum_congr rfl fun r hr => by simp [U1, (Finset.mem_erase.mp hr).1]
        rw [hrest]; omega
      obtain ⟨A', U', hd', hAU', hz', htop', hlast'⟩ :=
        ih (∑ r : Fin (m + 1), (U1 r jmax).natAbs) hN1_lt A1 U1 rfl hne1 hAU1 hzero1
      exact ⟨A', U', hd'.trans hdet1, hAU', hz', htop', hlast'⟩
    · -- Unique nonzero row `a0`: swap with `Fin.last m`
      obtain ⟨a0, ha0⟩ := hne
      have huniq : ∀ r : Fin (m + 1), r ≠ a0 → U r jmax = 0 := by
        intro r hr
        by_contra hrz
        exact htwo ⟨r, a0, hr, hrz, ha0⟩
      let σ := Equiv.swap a0 (Fin.last m)
      let A' : Fin (m + 1) → Fin k → Int := fun r => A (σ r)
      let U' : Fin (m + 1) → Fin k → Int := fun r => U (σ r)
      refine ⟨A', U', gramSub_det_swap A a0 (Fin.last m),
        fun r c => hAU (σ r) c, fun r j hj => hzero (σ r) j hj, ?_, ?_⟩
      · intro r
        have hne_a0 : σ r.castSucc ≠ a0 := by
          intro h
          have h1 : r.castSucc = Fin.last m := by
            have := congrArg σ h
            simp only [σ, Equiv.swap_apply_self, Equiv.swap_apply_left] at this
            exact this
          exact Fin.castSucc_ne_last r h1
        exact huniq (σ r.castSucc) hne_a0
      · dsimp only [U', σ]; simp [ha0]

/-- Any integer linear combination of `B1[0..j-1]` is orthogonal to `bStar B1 j`. -/
private theorem gsDot_row_bStar_eq_zero_of_lt {k : Nat} (B1 : Fin k → Fin k → Int)
    (hdet1 : (Matrix.of B1).det ≠ 0) {l j : Nat} (hlj : l < j) (hj : j < k) :
    gsDot (fun c => (B1 ⟨l, by omega⟩ c : ℚ)) (bStar B1 j hj) = 0 := by
  have hrow : (fun c => (B1 ⟨l, by omega⟩ c : ℚ)) =
      fun c => bStar B1 l (by omega) c +
        ∑ t : Fin l, gsMuQ B1 l t.val (by omega) (by omega) * bStar B1 t.val (by omega) c := by
    funext c; exact row_eq_bStar_sum B1 (by omega) c
  rw [hrow]
  have hadd : gsDot (fun c => bStar B1 l (by omega) c +
        ∑ t : Fin l, gsMuQ B1 l t.val (by omega) (by omega) * bStar B1 t.val (by omega) c)
        (bStar B1 j hj) =
      gsDot (bStar B1 l (by omega)) (bStar B1 j hj) +
        ∑ t : Fin l, gsMuQ B1 l t.val (by omega) (by omega) *
          gsDot (bStar B1 t.val (by omega)) (bStar B1 j hj) := by
    simp only [gsDot, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => by ring
  rw [hadd, gsDot_comm, (bStar_props B1 hdet1 j hj).1 l hlj, zero_add]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [gsDot_comm, (bStar_props B1 hdet1 j hj).1 t.val (by omega), mul_zero]

/-- Elementary Gram-submatrix lower bound: for any `m` linearly independent integer rows in the span of
`B1[0..L-1]`, there exist `m` strictly increasing indices `s 0 < ... < s (m-1) < L` with
`∏ r, gsSqQ B1 (s r) ≤ (gramSub A).det`. -/
private theorem gramSub_det_ge_prod_gsSqQ {k : Nat} (B1 : Fin k → Fin k → Int)
    (hdet1 : (Matrix.of B1).det ≠ 0) :
    ∀ (m L : Nat) (hLk : L ≤ k),
      ∀ (A : Fin m → Fin k → Int) (U : Fin m → Fin k → Int),
        (∀ a c, A a c = ∑ j : Fin k, U a j * B1 j c) →
        0 < (gramSub A).det →
        (∀ a (j : Fin k), L ≤ j.val → U a j = 0) →
        ∃ (s : Fin m → Nat) (hs : ∀ r, s r < L),
          StrictMono s ∧
          ∏ r : Fin m, gsSqQ B1 (s r) (lt_of_lt_of_le (hs r) hLk) ≤ ((gramSub A).det : ℚ) := by
  intro m
  induction m with
  | zero =>
    intro L hLk A U _ _ _
    exact ⟨Fin.elim0, fun r => r.elim0, fun a b => a.elim0, by simp [gramSub]⟩
  | succ m ih =>
    intro L hLk A U hAU hpos hbound
    -- Find rightmost nonzero column `jmax < L`
    let S : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => ∃ a : Fin (m + 1), U a j ≠ 0)
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hU0 : ∀ a j, U a j = 0 := by
        intro a j; by_contra hne
        have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨a, hne⟩⟩
        rw [hempty] at hmem; exact Finset.notMem_empty j hmem
      have hG0 : (gramSub A).det = 0 :=
        Matrix.det_eq_zero_of_row_eq_zero (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) fun b => by
          simp only [gramSub, Matrix.of_apply]
          exact Finset.sum_eq_zero fun c _ => by rw [hAU _ c]; simp [hU0]
      omega
    let jmax : Fin k := S.max' hS_ne
    have hjmax_mem : jmax ∈ S := Finset.max'_mem S hS_ne
    have hjmax_ne : ∃ a : Fin (m + 1), U a jmax ≠ 0 := (Finset.mem_filter.mp hjmax_mem).2
    have hjmax_lt_L : jmax.val < L := by
      by_contra hge
      obtain ⟨a, ha⟩ := hjmax_ne
      exact ha (hbound a jmax (by omega))
    have hzero_gt : ∀ a (j : Fin k), jmax.val < j.val → U a j = 0 := by
      intro a j hj
      by_contra hne
      have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨a, hne⟩⟩
      have hle : j ≤ jmax := Finset.le_max' S j hmem
      have : j.val ≤ jmax.val := hle
      omega
    -- Unimodularly reduce column `jmax` to have a single nonzero entry at `Fin.last m`
    obtain ⟨A', U', hdet_eq, hAU', hzero', htop_jmax, hg_ne⟩ :=
      reduce_col_to_last B1 jmax (∑ a : Fin (m + 1), (U a jmax).natAbs) A U rfl hjmax_ne hAU hzero_gt
    have hpos' : 0 < (gramSub A').det := by rw [hdet_eq]; exact hpos
    let A_top : Fin m → Fin k → Int := fun r => A' r.castSucc
    let U_top : Fin m → Fin k → Int := fun r => U' r.castSucc
    have hAU_top : ∀ r c, A_top r c = ∑ j : Fin k, U_top r j * B1 j c := fun r c => hAU' r.castSucc c
    have hbound_top : ∀ r (j : Fin k), jmax.val ≤ j.val → U_top r j = 0 := by
      intro r j hj
      by_cases heq : j.val = jmax.val
      · have : j = jmax := Fin.ext heq; subst this; exact htop_jmax r
      · exact hzero' r.castSucc j (by omega)
    -- Show `0 < (gramSub A_top).det` via linear independence
    have hli' := linIndep_of_gramSub_det_pos A' hpos'
    have hli_top : ∀ d : Fin m → ℚ, (∀ col, ∑ r : Fin m, d r * (A_top r col : ℚ) = 0) → d = 0 := by
      intro d hd
      let d' : Fin (m + 1) → ℚ := Fin.snoc d 0
      have hd' : ∀ col, ∑ a : Fin (m + 1), d' a * (A' a col : ℚ) = 0 := fun col => by
        rw [Fin.sum_univ_castSucc]; simp [d', A_top, hd col]
      have h0 := hli' d' hd'
      funext r; have := congrFun h0 r.castSucc; simpa [d'] using this
    have hpos_topQ : 0 < (gramMatQ (fun r c => (A_top r c : ℚ))).det :=
      gramMatQ_det_pos_of_linIndep _ hli_top
    have hpos_top : 0 < (gramSub A_top).det := by
      rw [← gramSub_cast] at hpos_topQ; exact_mod_cast hpos_topQ
    -- Apply Schur-complement factorization to `A'`
    obtain ⟨c, _, hfac⟩ := gramMatQ_det_eq_mul_perp (fun a col => (A' a col : ℚ)) hpos_topQ.ne'
    let g : Int := U' (Fin.last m) jmax
    let u : Fin k → ℚ := bStar B1 jmax.val jmax.isLt
    let v_perp : Fin k → ℚ := fun col =>
      (A' (Fin.last m) col : ℚ) - ∑ r : Fin m, c r * (A_top r col : ℚ)
    -- Compute `gsDot v_perp u = g * gsSqQ B1 jmax`
    have hdot_top : ∀ r : Fin m, gsDot (fun col => (A_top r col : ℚ)) u = 0 := by
      intro r
      have hvec : (fun col => (A_top r col : ℚ)) = fun col => ∑ j : Fin k, (U_top r j : ℚ) * (B1 j col : ℚ) := by
        funext col; rw [hAU_top r col]; push_cast; rfl
      rw [hvec, gsDot_sum_left]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [gsDot_smul_left]
      by_cases hlt : j.val < jmax.val
      · rw [gsDot_row_bStar_eq_zero_of_lt B1 hdet1 hlt jmax.isLt, mul_zero]
      · rw [hbound_top r j (by omega)]; simp
    have hdot_last : gsDot (fun col => (A' (Fin.last m) col : ℚ)) u = (g : ℚ) * gsSqQ B1 jmax.val jmax.isLt := by
      have hvec : (fun col => (A' (Fin.last m) col : ℚ)) =
          fun col => ∑ j : Fin k, (U' (Fin.last m) j : ℚ) * (B1 j col : ℚ) := by
        funext col; rw [hAU' (Fin.last m) col]; push_cast; rfl
      rw [hvec, gsDot_sum_left, Finset.sum_eq_single jmax]
      · rw [gsDot_smul_left]
        have hself : gsDot (fun col => (B1 jmax col : ℚ)) u = gsSqQ B1 jmax.val jmax.isLt := by
          have hrow : (fun col => (B1 jmax col : ℚ)) =
              fun col => bStar B1 jmax.val jmax.isLt col +
                ∑ t : Fin jmax.val, gsMuQ B1 jmax.val t.val jmax.isLt (by omega) *
                  bStar B1 t.val (by omega) col := by
            funext col; exact row_eq_bStar_sum B1 jmax.isLt col
          rw [hrow]
          have hadd : gsDot (fun col => bStar B1 jmax.val jmax.isLt col +
                ∑ t : Fin jmax.val, gsMuQ B1 jmax.val t.val jmax.isLt (by omega) *
                  bStar B1 t.val (by omega) col) u =
              gsDot u u +
                ∑ t : Fin jmax.val, gsMuQ B1 jmax.val t.val jmax.isLt (by omega) *
                  gsDot (bStar B1 t.val (by omega)) u := by
            simp only [u, gsDot, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun col _ => by ring
          rw [hadd]
          have hz : ∑ t : Fin jmax.val, gsMuQ B1 jmax.val t.val jmax.isLt (by omega) *
              gsDot (bStar B1 t.val (by omega)) u = 0 :=
            Finset.sum_eq_zero fun t _ => by
              rw [gsDot_comm, (bStar_props B1 hdet1 jmax.val jmax.isLt).1 t.val t.isLt, mul_zero]
          rw [hz, add_zero]; rfl
        rw [hself]
      · intro j _ hne
        rw [gsDot_smul_left]
        by_cases hlt : j.val < jmax.val
        · rw [gsDot_row_bStar_eq_zero_of_lt B1 hdet1 hlt jmax.isLt, mul_zero]
        · have hgt : jmax.val < j.val := by
            have : j.val ≠ jmax.val := fun h => hne (Fin.ext h); omega
          rw [hzero' (Fin.last m) j hgt]; simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hdot_vp : gsDot v_perp u = (g : ℚ) * gsSqQ B1 jmax.val jmax.isLt := by
      dsimp only [v_perp]
      rw [gsDot_sub_left, gsDot_sum_left, hdot_last]
      have hz : ∑ r : Fin m, gsDot (fun col => c r * (A_top r col : ℚ)) u = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [gsDot_smul_left, hdot_top r, mul_zero]
      rw [hz, sub_zero]
    -- Pythagorean inequality: `gsDot v_perp v_perp ≥ g^2 * gsSqQ B1 jmax ≥ gsSqQ B1 jmax`
    have hvp_ge : gsSqQ B1 jmax.val jmax.isLt ≤ gsDot v_perp v_perp := by
      let w_rem : Fin k → ℚ := fun col => v_perp col - (g : ℚ) * u col
      have hw_nn : 0 ≤ gsDot w_rem w_rem := gsDot_self_nonneg w_rem
      have hexpand : gsDot w_rem w_rem = gsDot v_perp v_perp - (g : ℚ) ^ 2 * gsSqQ B1 jmax.val jmax.isLt := by
        have h1 : gsDot w_rem w_rem = gsDot v_perp v_perp - 2 * (g : ℚ) * gsDot v_perp u +
            (g : ℚ) ^ 2 * gsDot u u := by
          simp only [w_rem, gsDot]
          simp_rw [show ∀ x y : ℚ, (x - (g : ℚ) * y) * (x - (g : ℚ) * y) =
            x * x - 2 * (g : ℚ) * (x * y) + (g : ℚ) ^ 2 * (y * y) by intros; ring]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [h1, hdot_vp]
        change gsDot v_perp v_perp - 2 * (g : ℚ) * ((g : ℚ) * gsSqQ B1 jmax.val jmax.isLt) +
            (g : ℚ) ^ 2 * gsSqQ B1 jmax.val jmax.isLt = _
        ring
      have hg_sq : (1 : ℚ) ≤ (g : ℚ) ^ 2 := by
        have hg_ne' : g ≠ 0 := hg_ne
        have hg1 : (1 : Int) ≤ g ^ 2 := by
          have h1 : (1 : Int) ≤ |g| := Int.one_le_abs hg_ne'
          nlinarith [sq_abs g]
        exact_mod_cast hg1
      have hgs_nn : 0 ≤ gsSqQ B1 jmax.val jmax.isLt := (bStar_props B1 hdet1 jmax.val jmax.isLt).2.1.le
      nlinarith
    -- Induction hypothesis on `(A_top, U_top)` with column bound `jmax.val < L`
    obtain ⟨s_top, hs_top, hmono_top, hprod_top⟩ :=
      ih jmax.val (by omega) A_top U_top hAU_top hpos_top hbound_top
    let s : Fin (m + 1) → Nat := Fin.snoc s_top jmax.val
    have hs : ∀ r : Fin (m + 1), s r < L := fun r => by
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · simpa [s] using hjmax_lt_L
      · simp only [s, Fin.snoc_castSucc]; exact lt_trans (hs_top r') hjmax_lt_L
    have hmono : StrictMono s := by
      intro a b
      refine Fin.lastCases (fun hab => ?_) (fun b' hab => ?_) b
      · -- b = Fin.last m, so a < Fin.last m, hence a = a'.castSucc
        have ha_lt : a.val < m := hab
        have ha_eq : a = (⟨a.val, ha_lt⟩ : Fin m).castSucc := Fin.ext rfl
        rw [ha_eq]; simp only [s, Fin.snoc_castSucc, Fin.snoc_last]; exact hs_top ⟨a.val, ha_lt⟩
      · -- b = b'.castSucc, so a = a'.castSucc with a' < b'
        have ha_lt : a.val < m := lt_trans hab b'.isLt
        have ha_eq : a = (⟨a.val, ha_lt⟩ : Fin m).castSucc := Fin.ext rfl
        rw [ha_eq]; simp only [s, Fin.snoc_castSucc]
        exact hmono_top (show (⟨a.val, ha_lt⟩ : Fin m) < b' from hab)
    refine ⟨s, hs, hmono, ?_⟩
    rw [Fin.prod_univ_castSucc]
    have hprod_eq : (∏ r : Fin m, gsSqQ B1 (s r.castSucc) (lt_of_lt_of_le (hs r.castSucc) hLk)) *
          gsSqQ B1 (s (Fin.last m)) (lt_of_lt_of_le (hs (Fin.last m)) hLk) =
        (∏ r : Fin m, gsSqQ B1 (s_top r) (lt_of_lt_of_le (hs_top r) (by omega))) *
          gsSqQ B1 jmax.val jmax.isLt := by
      congr 1
      · refine Finset.prod_congr rfl fun r _ => ?_
        simp only [s, Fin.snoc_castSucc]
      · simp only [s, Fin.snoc_last]
    rw [hprod_eq, ← hdet_eq, gramSub_cast, hfac, ← gramSub_cast]
    have hgs_nn : 0 ≤ gsSqQ B1 jmax.val jmax.isLt := (bStar_props B1 hdet1 jmax.val jmax.isLt).2.1.le
    exact mul_le_mul hprod_top hvp_ge hgs_nn (by exact_mod_cast hpos_top.le)

/-- Any strictly increasing sequence `s : Fin m → Nat` bounded by `< k` satisfies
`r.val ≤ s r ≤ r.val + (k - m)`. -/
private theorem strictMono_fin_bounds {m k : Nat} (s : Fin m → Nat)
    (hmono : StrictMono s) (hlt : ∀ r : Fin m, s r < k) :
    ∀ r : Fin m, r.val ≤ s r ∧ s r ≤ r.val + (k - m) := by
  have hlo : ∀ i (hi : i < m), i ≤ s ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hmono (show (⟨i, by omega⟩ : Fin m) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
      omega
  have hhi : ∀ d (hd : d < m), s ⟨m - 1 - d, by omega⟩ + d < k := by
    intro d
    induction d with
    | zero => intro hd; simpa using hlt ⟨m - 1, by omega⟩
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hmono (show (⟨m - 1 - (d + 1), by omega⟩ : Fin m) < ⟨m - 1 - d, by omega⟩ by
        change m - 1 - (d + 1) < m - 1 - d; omega)
      omega
  intro r
  refine ⟨hlo r.val r.isLt, ?_⟩
  have h1 := hhi (m - 1 - r.val) (by omega)
  have heq : (⟨m - 1 - (m - 1 - r.val), by omega⟩ : Fin m) = r := Fin.ext (by dsimp; omega)
  rw [heq] at h1
  omega

/-- Exact principal-minor ratio bound for Progressive LLL:
if `B1` is `alpha`-Lovász reduced (`1 ≤ alpha`), then for any same-lattice basis `Bt` and any `m ≤ k`,
`(bD (gramMat B1) m : ℚ) ≤ alpha ^ (m * (k - m)) * (bD (gramMat Bt) m : ℚ)`. -/
theorem bD_le_alpha_pow_mul_bD_of_lovasz {k : Nat} (B1 Bt : Fin k → Fin k → Int)
    (hdet1 : (Matrix.of B1).det ≠ 0) (hdetT : (Matrix.of Bt).det ≠ 0)
    (hlat : SameRowLat Bt B1) {alpha : ℚ} (halpha : 1 ≤ alpha)
    (hlov : ∀ a (ha : a + 1 < k), gsSqQ B1 a (by omega) ≤ alpha * gsSqQ B1 (a + 1) (by omega))
    {m : Nat} (hm : m ≤ k) :
    (bD (gramMat B1) m : ℚ) ≤ alpha ^ (m * (k - m)) * (bD (gramMat Bt) m : ℚ) := by
  -- Express rows of Bt as integer combinations of B1
  choose Ufull hUfull using hlat.2
  let A : Fin m → Fin k → Int := fun a => Bt ⟨a.val, by omega⟩
  let U : Fin m → Fin k → Int := fun a => Ufull ⟨a.val, by omega⟩
  have hAU : ∀ a c, A a c = ∑ j : Fin k, U a j * B1 j c := fun a c => hUfull ⟨a.val, by omega⟩ c
  have hposA : 0 < (gramSub A).det := by
    rw [← bD_eq_gramSub_det Bt hm]; exact bD_gram_pos Bt hdetT hm
  obtain ⟨s, hs, hmono, hprod_le⟩ :=
    gramSub_det_ge_prod_gsSqQ B1 hdet1 m k le_rfl A U hAU hposA (fun _ j hj => by omega)
  -- Lovász ratio chain: gsSqQ B1 a ≤ alpha^(b - a) * gsSqQ B1 b for a ≤ b < k
  have hchain : ∀ a b (hab : a ≤ b) (hb : b < k),
      gsSqQ B1 a (by omega) ≤ alpha ^ (b - a) * gsSqQ B1 b hb := by
    intro a b hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hlov (a + d) (by omega)
      have ha_nn : (0 : ℚ) ≤ alpha ^ d := pow_nonneg (by linarith) d
      have heq_gs : gsSqQ B1 (a + d + 1) (by omega) = gsSqQ B1 (a + (d + 1)) (by omega) := rfl
      calc gsSqQ B1 a (by omega) ≤ alpha ^ d * gsSqQ B1 (a + d) (by omega) := h1
        _ ≤ alpha ^ d * (alpha * gsSqQ B1 (a + d + 1) (by omega)) := mul_le_mul_of_nonneg_left h2 ha_nn
        _ = alpha ^ (d + 1) * gsSqQ B1 (a + (d + 1)) (by omega) := by rw [heq_gs, pow_succ]; ring
  have hsb := strictMono_fin_bounds s hmono hs
  have hterm : ∀ r : Fin m,
      gsSqQ B1 r.val (by omega) ≤ alpha ^ (k - m) * gsSqQ B1 (s r) (hs r) := by
    intro r
    have ⟨hlo, hhi⟩ := hsb r
    have h1 := hchain r.val (s r) hlo (hs r)
    have hpow : alpha ^ (s r - r.val) ≤ alpha ^ (k - m) :=
      pow_le_pow_right₀ halpha (by omega)
    exact h1.trans (mul_le_mul_of_nonneg_right hpow (bStar_props B1 hdet1 (s r) (hs r)).2.1.le)
  have hprod_mul : ∏ r : Fin m, gsSqQ B1 r.val (by omega) ≤
      ∏ r : Fin m, (alpha ^ (k - m) * gsSqQ B1 (s r) (hs r)) := by
    refine Finset.prod_le_prod₀ (fun r _ => (bStar_props B1 hdet1 r.val (by omega)).2.1.le)
      (fun r _ => hterm r)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm (k - m) m] at hprod_mul
  rw [bD_eq_prod_gsSqQ B1 hdet1 hm, bD_eq_gramSub_det Bt hm]
  exact hprod_mul.trans (mul_le_mul_of_nonneg_left hprod_le (pow_nonneg (by linarith) _))

/-- Exact combinatorial identity `∑_{m=1}^{k-1} m * (k - m) = k * (k * k - 1) / 6`. -/
private theorem sum_Ico_mul_sub (k : Nat) :
    ∑ m ∈ Finset.Ico 1 k, m * (k - m) = k * (k * k - 1) / 6 := by
  have h6 : ∀ n : Nat, 6 * (∑ m ∈ Finset.range n, m * (n - m)) = n * (n * n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, show n + 1 - n = 1 by omega, mul_one]
      have hsplit : ∑ m ∈ Finset.range n, m * (n + 1 - m) =
          (∑ m ∈ Finset.range n, m * (n - m)) + ∑ m ∈ Finset.range n, m := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmn : m < n := Finset.mem_range.mp hm
        rw [show n + 1 - m = (n - m) + 1 by omega, mul_add, mul_one]
      rw [hsplit, mul_add, mul_add, ih, Finset.sum_range_id]
      have heven : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
        have h : Even (n * (n - 1)) := by
          rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨t * (t + t - 1), by ring⟩
          · exact ⟨(2 * t + 1) * t, by simp; ring⟩
        exact Nat.mul_div_cancel' h.two_dvd
      have h3 : 6 * (n * (n - 1) / 2) = 3 * (n * (n - 1)) := by omega
      rw [h3]
      cases n with
      | zero => simp
      | succ n' =>
        have h0 : n' + 1 ≥ 1 := by omega
        have h1 : (n' + 1) * (n' + 1) ≥ 1 := by nlinarith
        have h2 : (n' + 1 + 1) * (n' + 1 + 1) ≥ 1 := by nlinarith
        zify [h0, h1, h2]
        ring
  have hrange : ∑ m ∈ Finset.Ico 1 k, m * (k - m) = ∑ m ∈ Finset.range k, m * (k - m) := by
    cases k with
    | zero => simp
    | succ k' =>
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k')]
      simp
  rw [hrange]
  have hk6 := h6 k
  omega

/-- Complete Progressive LLL potential-ratio bound:
if `B1` is `alpha`-Lovász reduced (`1 ≤ alpha`), then for ANY same-lattice basis `Bt`,
`(lllPhi (gramMat B1) : ℚ) ≤ alpha ^ (k * (k * k - 1) / 6) * (lllPhi (gramMat Bt) : ℚ)`. -/
theorem lllPhi_le_alpha_pow_mul_lllPhi_of_lovasz {k : Nat} (B1 Bt : Fin k → Fin k → Int)
    (hdet1 : (Matrix.of B1).det ≠ 0) (hdetT : (Matrix.of Bt).det ≠ 0)
    (hlat : SameRowLat Bt B1) {alpha : ℚ} (halpha : 1 ≤ alpha)
    (hlov : ∀ a (ha : a + 1 < k), gsSqQ B1 a (by omega) ≤ alpha * gsSqQ B1 (a + 1) (by omega)) :
    (lllPhi (gramMat B1) : ℚ) ≤ alpha ^ (k * (k * k - 1) / 6) * (lllPhi (gramMat Bt) : ℚ) := by
  unfold lllPhi
  push_cast
  have hprod : ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B1) m : ℚ) ≤
      ∏ m ∈ Finset.Ico 1 k, (alpha ^ (m * (k - m)) * (bD (gramMat Bt) m : ℚ)) :=
    Finset.prod_le_prod₀
      (fun m hm => by exact_mod_cast (bD_gram_pos B1 hdet1 (by have := (Finset.mem_Ico.mp hm).2; omega)).le)
      (fun m hm => bD_le_alpha_pow_mul_bD_of_lovasz B1 Bt hdet1 hdetT hlat halpha hlov
        (by have := (Finset.mem_Ico.mp hm).2; omega))
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_Ico_mul_sub] at hprod
  exact hprod

end HermiteSVP.Gen
