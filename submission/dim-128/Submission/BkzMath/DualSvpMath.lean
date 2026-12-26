import Submission.BkzMath.CohnElkiesBounds96

/-!
# Exact Integer Dual Gram–Schmidt, Bareiss-Free Back-Substitution, and Dual Cohn–Elkies SVP (`1 ≤ L ≤ 96`)

Pure-math formalization for Wave-3 Phase 3.3 Self-Dual BKZ (`Local-SD-BKZ-40/64`):
1. `gsoInv B`: exact unit lower-triangular inverse `U = M⁻¹` of `M = Hex.GramSchmidt.Int.coeffs B`,
   proved to satisfy `U * M = 1` and `M * U = 1`.
2. `dualNuInt`: exact Bareiss-free integer back-substitution
   - `W[i, i] = D[i]`
   - `W[i, j] = -(∑_{s=j+1}^i W[i, s] * ν[s, j]) / D[j + 1]`
   proved via Cramer's rule (`Matrix.adjugate_mul`) to divide **exactly** with zero remainder and
   satisfy `(W[i, j] : ℚ) = D[i] * U[i, j]` on EVERY sub-block `[a, b)`.
3. `dualVec`, `dualNormSq`, and integer `dualClearedNorm`: reversed dual basis on `[a, b)` with
   exact cleared-denominator weights `W̃[r] = ∏_{j ∈ [a,b] \ {b-1-r, b-r}} D[j]` (exact mirror of
   primal weights `W_primal[L - 1 - r]`).
4. `dual_svp_no_improve_ce96`: connects a `(99/100)`-no-improve Dual-SVP check on `[a, b)`
   (`1 ≤ b - a ≤ 96`) via `ce_upperTriangular96` directly to the exact inequality required by
   `LocalBkzProfile.hdual` in `BkzChernoffFarkas.lean`!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz.DualSvp

open scoped BigOperators Nat Matrix

/-! ## Section 1: Basic Vector/Gram–Schmidt Helpers -/

private theorem fold_sum_dual {R : Type*} [AddCommMonoid R] {n : Nat} (f : Fin n → R) :
    Fin.foldl n (fun total i => total + f i) 0 = ∑ i, f i := by
  have h := List.sum_ofFn (f := f)
  rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
  simpa only [Fin.foldl_eq_finRange_foldl] using h

private theorem dotProduct_eq_sum_dual {R : Type*} [Semiring R] {n : Nat} (u v : _root_.Vector R n) :
    u.dotProduct v = ∑ i : Fin n, u[i] * v[i] := by
  rw [_root_.Vector.dotProduct, ← Fin.foldl_eq_finRange_foldl]
  exact fold_sum_dual (fun i : Fin n => u[i] * v[i])

private theorem vecMul_entry_dual {R : Type*} [CommSemiring R] {n m : Nat}
    (w : _root_.Vector R n) (M : Hex.Matrix R n m) (col : Fin m) :
    (Hex.Matrix.vecMul w M)[col] = ∑ i : Fin n, w[i] * (M.row i)[col] := by
  change (M.transpose * w)[col] = _
  rw [Hex.Matrix.getElem_mulVec, dotProduct_eq_sum_dual]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_transpose, Hex.Matrix.getElem_row, mul_comm]

theorem gso_normSq_pos {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent) (j : Fin k) :
    0 < ((Hex.GramSchmidt.Int.basis B).row j).normSq := by
  have hdj : 0 < Hex.GramSchmidt.Int.gramDet B j.val (Nat.le_of_lt j.isLt) :=
    gramDet_pos_all B hind j.val (Nat.le_of_lt j.isLt)
  have hdj1 : 0 < Hex.GramSchmidt.Int.gramDet B (j.val + 1) j.isLt :=
    gramDet_pos_all B hind (j.val + 1) j.isLt
  have hprod := Hex.GramSchmidt.Int.gramDet_eq_prod_normSq_uncond B (j.val + 1) j.isLt
  have hprev := Hex.GramSchmidt.Int.gramDet_eq_prod_normSq_uncond B j.val (Nat.le_of_lt j.isLt)
  rw [Hex.GramSchmidt.Int.gramSchmidtNormProduct_succ B j.val j.isLt, ← hprev] at hprod
  have hdjQ : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B j.val (Nat.le_of_lt j.isLt) : ℚ) := by
    exact_mod_cast hdj
  have hdj1Q : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B (j.val + 1) j.isLt : ℚ) := by
    exact_mod_cast hdj1
  nlinarith

theorem gso_normSq_eq_div_gramDet {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent) (j : Fin k) :
    ((Hex.GramSchmidt.Int.basis B).row j).normSq =
      (Hex.GramSchmidt.Int.gramDet B (j.val + 1) j.isLt : ℚ) /
        (Hex.GramSchmidt.Int.gramDet B j.val (Nat.le_of_lt j.isLt) : ℚ) := by
  have hdj : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B j.val (Nat.le_of_lt j.isLt) : ℚ) := by
    exact_mod_cast gramDet_pos_all B hind j.val (Nat.le_of_lt j.isLt)
  have hprod := Hex.GramSchmidt.Int.gramDet_eq_prod_normSq_uncond B (j.val + 1) j.isLt
  have hprev := Hex.GramSchmidt.Int.gramDet_eq_prod_normSq_uncond B j.val (Nat.le_of_lt j.isLt)
  rw [Hex.GramSchmidt.Int.gramSchmidtNormProduct_succ B j.val j.isLt, ← hprev] at hprod
  rw [eq_div_iff hdj.ne']
  linarith

/-! ## Section 2: Exact Unit Lower-Triangular Inverse `U = M⁻¹` of `coeffs B` -/

noncomputable def gsoCoeffMat {k : Nat} (B : Hex.Matrix Int k k) : _root_.Matrix (Fin k) (Fin k) ℚ :=
  fun i j => Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i j

theorem gsoCoeffMat_diag {k : Nat} (B : Hex.Matrix Int k k) (i : Fin k) :
    gsoCoeffMat B i i = 1 :=
  Hex.GramSchmidt.Int.coeffs_diag B i.val i.isLt

theorem gsoCoeffMat_upper {k : Nat} (B : Hex.Matrix Int k k) {i j : Fin k} (h : i.val < j.val) :
    gsoCoeffMat B i j = 0 :=
  Hex.GramSchmidt.Int.coeffs_upper B i.val j.val i.isLt j.isLt h

/-- Recursive entry `U[i, i - d]` of the exact lower-triangular inverse of `M = gsoCoeffMat B`. -/
def gsoInvRec {k : Nat} (M : _root_.Matrix (Fin k) (Fin k) ℚ) (i : Fin k) :
    (d : Nat) → d ≤ i.val → ℚ
  | 0, _ => 1
  | d + 1, hd =>
      -(∑ t : Fin (d + 1),
        gsoInvRec M i t.val (by omega) *
          M ⟨i.val - t.val, by omega⟩ ⟨i.val - (d + 1), by omega⟩)

/-- Exact lower-triangular inverse `U = (gsoCoeffMat B)⁻¹`. -/
noncomputable def gsoInv {k : Nat} (B : Hex.Matrix Int k k) : _root_.Matrix (Fin k) (Fin k) ℚ :=
  fun i j => if h : j.val ≤ i.val then gsoInvRec (gsoCoeffMat B) i (i.val - j.val) (by omega) else 0

theorem gsoInv_upper {k : Nat} (B : Hex.Matrix Int k k) {i j : Fin k} (h : i.val < j.val) :
    gsoInv B i j = 0 := by
  unfold gsoInv; rw [dif_neg (by omega)]

theorem gsoInv_diag {k : Nat} (B : Hex.Matrix Int k k) (i : Fin k) :
    gsoInv B i i = 1 := by
  unfold gsoInv; rw [dif_pos le_rfl]
  simp [gsoInvRec]

theorem gsoInv_sub_eq {k : Nat} (B : Hex.Matrix Int k k) {i j : Fin k} (h : j.val < i.val) :
    gsoInv B i j =
      -(∑ s ∈ Finset.Ioc j.val i.val,
        if hs : s < k then gsoInv B i ⟨s, hs⟩ * gsoCoeffMat B ⟨s, hs⟩ j else 0) := by
  let d := i.val - j.val - 1
  have hd_eq : i.val - j.val = d + 1 := by dsimp [d]; omega
  unfold gsoInv
  rw [dite_eq_left (show j.val ≤ i.val by omega)]
  have hrec : ∀ (a b : Nat) (ha : a ≤ i.val) (hb : b ≤ i.val), a = b →
      gsoInvRec (gsoCoeffMat B) i a ha = gsoInvRec (gsoCoeffMat B) i b hb := by
    intro a b _ _ hab; subst hab; rfl
  rw [hrec (i.val - j.val) (d + 1) (by omega) (by omega) hd_eq, gsoInvRec]
  congr 1
  refine Finset.sum_bij (fun (t : Fin (d + 1)) _ => i.val - t.val)
    (fun t _ => Finset.mem_Ioc.mpr ⟨by dsimp [d]; omega, by omega⟩)
    (fun a _ b _ heq => Fin.ext (by omega))
    (fun s hs => by
      have ⟨h1, h2⟩ := Finset.mem_Ioc.mp hs
      exact ⟨⟨i.val - s, by dsimp [d]; omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
    (fun t _ => ?_)
  have hs_lt : i.val - t.val < k := by omega
  rw [dite_eq_left hs_lt, dite_eq_left (show i.val - t.val ≤ i.val by omega)]
  have hsub2 : (⟨i.val - (d + 1), by omega⟩ : Fin k) = j := Fin.ext (by dsimp [d]; omega)
  rw [hsub2]
  congr 1
  exact (hrec (i.val - (i.val - t.val)) t.val (by omega) (by omega) (by omega)).symm

theorem gsoInv_mul_gsoCoeffMat {k : Nat} (B : Hex.Matrix Int k k) :
    gsoInv B * gsoCoeffMat B = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hlt : i.val < j.val
  · have hne : i ≠ j := fun h => by subst h; omega
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hsi : i.val < s.val
    · rw [gsoInv_upper B hsi, zero_mul]
    · rw [gsoCoeffMat_upper B (by omega), mul_zero]
  · by_cases heq : i = j
    · subst heq; rw [if_pos rfl]
      rw [Finset.sum_eq_single i]
      · rw [gsoInv_diag, gsoCoeffMat_diag, mul_one]
      · intro s _ hs
        by_cases hsi : i.val < s.val
        · rw [gsoInv_upper B hsi, zero_mul]
        · rw [gsoCoeffMat_upper B (by have : s.val ≠ i.val := fun h => hs (Fin.ext h); omega), mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · have hji : j.val < i.val := by have : i.val ≠ j.val := fun h => heq (Fin.ext h); omega
      rw [if_neg heq]
      -- Split `s = j` from `s ∈ (j, i]`, and drop `s < j` or `s > i`.
      have hsub :
          (∑ s : Fin k, gsoInv B i s * gsoCoeffMat B s j) =
            gsoInv B i j * gsoCoeffMat B j j +
              ∑ s ∈ Finset.univ.filter (fun s : Fin k => j.val < s.val ∧ s.val ≤ i.val),
                gsoInv B i s * gsoCoeffMat B s j := by
        have hfilt :
            (∑ s : Fin k, gsoInv B i s * gsoCoeffMat B s j) =
              ∑ s ∈ Finset.univ.filter (fun s : Fin k => j.val ≤ s.val ∧ s.val ≤ i.val),
                gsoInv B i s * gsoCoeffMat B s j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hs
          rcases hs with h1 | h2
          · rw [gsoCoeffMat_upper B h1, mul_zero]
          · rw [gsoInv_upper B h2, zero_mul]
        have hsplit :
            Finset.univ.filter (fun s : Fin k => j.val ≤ s.val ∧ s.val ≤ i.val) =
              insert j (Finset.univ.filter (fun s : Fin k => j.val < s.val ∧ s.val ≤ i.val)) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        rw [hfilt, hsplit, Finset.sum_insert (by simp)]
      rw [hsub, gsoCoeffMat_diag, mul_one, gsoInv_sub_eq B hji]
      have hbij :
          (∑ s ∈ Finset.univ.filter (fun s : Fin k => j.val < s.val ∧ s.val ≤ i.val),
              gsoInv B i s * gsoCoeffMat B s j) =
            ∑ s ∈ Finset.Ioc j.val i.val,
              if hs : s < k then gsoInv B i ⟨s, hs⟩ * gsoCoeffMat B ⟨s, hs⟩ j else 0 := by
        refine Finset.sum_bij (fun s _ => s.val)
          (fun s hs => Finset.mem_Ioc.mpr (Finset.mem_filter.mp hs).2)
          (fun a _ b _ h => Fin.ext h)
          (fun s hs => by
            have ⟨h1, h2⟩ := Finset.mem_Ioc.mp hs
            exact ⟨⟨s, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩)
          (fun s _ => by rw [dif_pos s.isLt])
      rw [hbij]; ring

theorem gsoCoeffMat_mul_gsoInv {k : Nat} (B : Hex.Matrix Int k k) :
    gsoCoeffMat B * gsoInv B = 1 := by
  have htri : (gsoCoeffMat B).IsLowerTriangular := fun i j hij => gsoCoeffMat_upper B hij
  have hdet : (gsoCoeffMat B).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ htri]
    exact Finset.prod_eq_one fun i _ => gsoCoeffMat_diag B i
  have hu : IsUnit (gsoCoeffMat B).det := by rw [hdet]; exact isUnit_one
  have hright : gsoCoeffMat B * (gsoCoeffMat B)⁻¹ = 1 := Matrix.mul_nonsing_inv (gsoCoeffMat B) hu
  have heq : gsoInv B = (gsoCoeffMat B)⁻¹ := by
    calc
      gsoInv B = gsoInv B * 1 := (Matrix.mul_one _).symm
      _ = gsoInv B * (gsoCoeffMat B * (gsoCoeffMat B)⁻¹) := by rw [hright]
      _ = (gsoInv B * gsoCoeffMat B) * (gsoCoeffMat B)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (gsoCoeffMat B)⁻¹ := by rw [gsoInv_mul_gsoCoeffMat B]
      _ = (gsoCoeffMat B)⁻¹ := Matrix.one_mul _
  rw [heq, hright]

/-! ## Section 3: Cramer's Rule Integrality & Exact Bareiss-Free Dual Recurrence -/

/-- `b*_i = ∑_{s ≤ i} U[i, s] * b_s` (exact rational reconstruction of orthogonalized row `i`). -/
theorem basis_row_eq_gsoInv_mul_rows {k : Nat} (B : Hex.Matrix Int k k) (i col : Fin k) :
    ((Hex.GramSchmidt.Int.basis B).row i)[col] =
      ∑ s : Fin k, gsoInv B i s * ((B.row s)[col] : ℚ) := by
  -- Express each row `B.row s = ∑_t M[s, t] * b*_t` and use `U * M = 1`.
  have hrow : ∀ s : Fin k, ((B.row s)[col] : ℚ) =
      ∑ t : Fin k, gsoCoeffMat B s t * ((Hex.GramSchmidt.Int.basis B).row t)[col] := by
    intro s
    let es : _root_.Vector Int k := _root_.Vector.ofFn (fun x : Fin k => if x = s then 1 else 0)
    have hes : Hex.Matrix.vecMul es B = B.row s := by
      apply _root_.Vector.ext; intro c hc
      change (Hex.Matrix.vecMul es B)[(⟨c, hc⟩ : Fin k)] = (B.row s)[(⟨c, hc⟩ : Fin k)]
      rw [vecMul_entry_dual, Finset.sum_eq_single s]
      · simp [es]
      · intro x _ hx; simp [es, hx]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hrec := congrArg (fun v : _root_.Vector ℚ k => v[col])
      (Hex.GramSchmidt.Int.vecMul_basis_coeffs_reconstruction B es)
    rw [hes] at hrec
    have hlhs : (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row s))[col] = ((B.row s)[col] : ℚ) := by
      change (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row s))[col.val] = _
      rw [_root_.Vector.getElem_map _ col.isLt]; rfl
    rw [hlhs, vecMul_entry_dual] at hrec
    rw [hrec]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    rw [vecMul_entry_dual, Finset.sum_eq_single s]
    · have h1 : (_root_.Vector.map (fun x : Int => (x : ℚ)) es)[s] = 1 := by
        change (_root_.Vector.map (fun x : Int => (x : ℚ)) es)[s.val] = 1
        rw [_root_.Vector.getElem_map _ s.isLt]; simp [es]
      rw [h1, one_mul]; rfl
    · intro x _ hx
      have h0 : (_root_.Vector.map (fun x : Int => (x : ℚ)) es)[x] = 0 := by
        change (_root_.Vector.map (fun x : Int => (x : ℚ)) es)[x.val] = 0
        rw [_root_.Vector.getElem_map _ x.isLt]; simp [es, hx]
      rw [h0, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  symm
  calc
    ∑ s : Fin k, gsoInv B i s * ((B.row s)[col] : ℚ)
        = ∑ s : Fin k, gsoInv B i s * (∑ t : Fin k, gsoCoeffMat B s t * ((Hex.GramSchmidt.Int.basis B).row t)[col]) :=
          Finset.sum_congr rfl fun s _ => by rw [hrow s]
    _ = ∑ t : Fin k, (∑ s : Fin k, gsoInv B i s * gsoCoeffMat B s t) * ((Hex.GramSchmidt.Int.basis B).row t)[col] := by
          simp_rw [Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ t : Fin k, (if i = t then (1 : ℚ) else 0) * ((Hex.GramSchmidt.Int.basis B).row t)[col] := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have h1 := congrFun (congrFun (gsoInv_mul_gsoCoeffMat B) i) t
          rw [Matrix.mul_apply, Matrix.one_apply] at h1
          rw [h1]
    _ = ((Hex.GramSchmidt.Int.basis B).row i)[col] := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro t _ ht; simp [Ne.symm ht]
          · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Leading `m × m` integer Gram matrix of `B` has determinant equal to `gramDet B m`. -/
theorem leadingGram_det_eq_gramDet {k : Nat} (B : Hex.Matrix Int k k) (m : Nat) (hm : m ≤ k) :
    (_root_.Matrix.of (fun a b : Fin m =>
      (B.row ⟨a.val, by omega⟩).dotProduct (B.row ⟨b.val, by omega⟩))).det =
      Hex.GramSchmidt.Int.gramDet B m hm := by
  let Gint : _root_.Matrix (Fin m) (Fin m) Int :=
    _root_.Matrix.of (fun a b => (B.row ⟨a.val, by omega⟩).dotProduct (B.row ⟨b.val, by omega⟩))
  let GQ : _root_.Matrix (Fin m) (Fin m) ℚ := Gint.map (Int.cast : Int → ℚ)
  let Cm : _root_.Matrix (Fin m) (Fin m) ℚ := fun a b =>
    gsoCoeffMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
  let Bsm : _root_.Matrix (Fin m) (Fin k) ℚ := fun a col =>
    ((Hex.GramSchmidt.Int.basis B).row ⟨a.val, by omega⟩)[col]
  let d : Fin m → ℚ := fun a => ((Hex.GramSchmidt.Int.basis B).row ⟨a.val, by omega⟩).normSq
  have hCm_tri : Cm.IsLowerTriangular := fun a b hab =>
    gsoCoeffMat_upper B (by have : a.val < b.val := hab; exact this)
  have hCm_det : Cm.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular Cm hCm_tri]
    exact Finset.prod_eq_one fun a _ => gsoCoeffMat_diag B ⟨a.val, by omega⟩
  have hBsm_gram : Bsm * Bsmᵀ = Matrix.diagonal d := by
    ext a b
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have hdot : (∑ col : Fin k, Bsm a col * Bsmᵀ col b) =
        ((Hex.GramSchmidt.Int.basis B).row ⟨a.val, by omega⟩).dotProduct
          ((Hex.GramSchmidt.Int.basis B).row ⟨b.val, by omega⟩) := by
      rw [dotProduct_eq_sum_dual]; rfl
    rw [hdot]
    by_cases hab : a = b
    · subst hab; simp [d, _root_.Vector.normSq]
    · simp only [hab, ↓reduceIte]
      exact Hex.GramSchmidt.Int.basis_orthogonal B a.val b.val (by omega) (by omega)
        (fun h => hab (Fin.ext h))
  have hBm_eq : ∀ (a : Fin m) (col : Fin k),
      ((B.row ⟨a.val, by omega⟩)[col] : ℚ) = (Cm * Bsm) a col := by
    intro a col
    rw [Matrix.mul_apply]
    let ea : _root_.Vector Int k := _root_.Vector.ofFn (fun x : Fin k => if x.val = a.val then 1 else 0)
    have hea : Hex.Matrix.vecMul ea B = B.row ⟨a.val, by omega⟩ := by
      apply _root_.Vector.ext; intro c hc
      change (Hex.Matrix.vecMul ea B)[(⟨c, hc⟩ : Fin k)] = (B.row ⟨a.val, by omega⟩)[(⟨c, hc⟩ : Fin k)]
      rw [vecMul_entry_dual, Finset.sum_eq_single (⟨a.val, by omega⟩ : Fin k)]
      · simp [ea]
      · intro x _ hx; simp [ea, show x.val ≠ a.val from fun h => hx (Fin.ext h)]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hrec := congrArg (fun v : _root_.Vector ℚ k => v[col])
      (Hex.GramSchmidt.Int.vecMul_basis_coeffs_reconstruction B ea)
    rw [hea] at hrec
    have hlhs : (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row ⟨a.val, by omega⟩))[col] =
        ((B.row ⟨a.val, by omega⟩)[col] : ℚ) := by
      change (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row ⟨a.val, by omega⟩))[col.val] = _
      rw [_root_.Vector.getElem_map _ col.isLt]; rfl
    rw [hlhs, vecMul_entry_dual] at hrec
    rw [hrec]
    have hcoeff : ∀ t : Fin k,
        (Hex.Matrix.vecMul (_root_.Vector.map (fun x : Int => (x : ℚ)) ea) (Hex.GramSchmidt.Int.coeffs B))[t] =
          gsoCoeffMat B ⟨a.val, by omega⟩ t := by
      intro t; rw [vecMul_entry_dual, Finset.sum_eq_single (⟨a.val, by omega⟩ : Fin k)]
      · have h1 : (_root_.Vector.map (fun x : Int => (x : ℚ)) ea)[(⟨a.val, by omega⟩ : Fin k)] = 1 := by
          change (_root_.Vector.map (fun x : Int => (x : ℚ)) ea)[a.val] = 1
          rw [_root_.Vector.getElem_map _ (by omega)]; simp [ea]
        rw [h1, one_mul]; rfl
      · intro x _ hx
        have h0 : (_root_.Vector.map (fun x : Int => (x : ℚ)) ea)[x] = 0 := by
          change (_root_.Vector.map (fun x : Int => (x : ℚ)) ea)[x.val] = 0
          rw [_root_.Vector.getElem_map _ x.isLt]; simp [ea, show x.val ≠ a.val from fun h => hx (Fin.ext h)]
        rw [h0, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hfilt :
        (∑ t : Fin k, gsoCoeffMat B ⟨a.val, by omega⟩ t * ((Hex.GramSchmidt.Int.basis B).row t)[col]) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m),
            gsoCoeffMat B ⟨a.val, by omega⟩ t * ((Hex.GramSchmidt.Int.basis B).row t)[col] := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ht
      rw [gsoCoeffMat_upper B (by have := a.isLt; dsimp; omega), zero_mul]
    calc
      ∑ t : Fin k,
          (Hex.Matrix.vecMul (_root_.Vector.map (fun x : Int => (x : ℚ)) ea) (Hex.GramSchmidt.Int.coeffs B))[t] *
            ((Hex.GramSchmidt.Int.basis B).row t)[col]
          = ∑ t : Fin k, gsoCoeffMat B ⟨a.val, by omega⟩ t * ((Hex.GramSchmidt.Int.basis B).row t)[col] :=
            Finset.sum_congr rfl fun t _ => by rw [hcoeff t]
      _ = ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < m),
            gsoCoeffMat B ⟨a.val, by omega⟩ t * ((Hex.GramSchmidt.Int.basis B).row t)[col] := hfilt
      _ = ∑ t : Fin m, Cm a t * Bsm t col := by
            refine Finset.sum_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun x _ y _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; exact hv))
              (fun t _ => ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩)
              (fun _ _ => rfl)
  have hGQ : GQ = Cm * Matrix.diagonal d * Cmᵀ := by
    have h1 : GQ = (Cm * Bsm) * (Cm * Bsm)ᵀ := by
      ext a b
      change (Gint a b : ℚ) = _
      simp only [Gint, Matrix.of_apply, dotProduct_eq_sum_dual, Int.cast_sum, Int.cast_mul]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun col _ => by
        rw [Matrix.transpose_apply, ← hBm_eq a col, ← hBm_eq b col]
    rw [h1]
    calc
      (Cm * Bsm) * (Cm * Bsm)ᵀ = (Cm * Bsm) * (Bsmᵀ * Cmᵀ) := by rw [Matrix.transpose_mul]
      _ = Cm * (Bsm * Bsmᵀ) * Cmᵀ := by simp only [Matrix.mul_assoc]
      _ = Cm * Matrix.diagonal d * Cmᵀ := by rw [hBsm_gram]
  have hdetQ : (Gint.det : ℚ) = (Hex.GramSchmidt.Int.gramDet B m hm : ℚ) := by
    have hmap : (Gint.det : ℚ) = GQ.det := by
      simpa [GQ] using RingHom.map_det (Int.castRingHom ℚ) Gint
    rw [hmap, hGQ, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hCm_det, one_mul, mul_one,
      Matrix.det_diagonal, Hex.GramSchmidt.Int.gramDet_eq_prod_normSq_uncond B m hm]
    -- Show `∏ a : Fin m, d a = gramSchmidtNormProduct B m hm` by induction on `m`.
    clear hmap hGQ hBm_eq hBsm_gram hCm_det hCm_tri Bsm Cm GQ Gint
    induction m with
    | zero => simp [Hex.GramSchmidt.Int.gramSchmidtNormProduct]
    | succ m ih =>
      rw [Fin.prod_univ_castSucc, Hex.GramSchmidt.Int.gramSchmidtNormProduct_succ B m hm]
      congr 1
      exact ih (Nat.le_of_lt hm)
  exact_mod_cast hdetQ

/-- **Cramer's Rule Integrality Theorem**: for EVERY integer basis `B` and `j ≤ i`,
`gramDet B i * gsoInv B i j` is an **exact integer**! -/
theorem gramDet_mul_gsoInv_int {k : Nat} (B : Hex.Matrix Int k k) (i j : Fin k) (hji : j.val ≤ i.val) :
    ∃ w : Int, (w : ℚ) = (Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : ℚ) * gsoInv B i j := by
  by_cases heq : j = i
  · subst heq
    refine ⟨(Hex.GramSchmidt.Int.gramDet B j.val (Nat.le_of_lt j.isLt) : Int), ?_⟩
    rw [gsoInv_diag, mul_one, Int.cast_natCast]
  · have hlt : j.val < i.val := by have : j.val ≠ i.val := fun h => heq (Fin.ext h); omega
    let m := i.val
    let Gint : _root_.Matrix (Fin m) (Fin m) Int :=
      _root_.Matrix.of (fun a b => (B.row ⟨a.val, by omega⟩).dotProduct (B.row ⟨b.val, by omega⟩))
    let rhs : Fin m → Int := fun a => -((B.row ⟨a.val, by omega⟩).dotProduct (B.row i))
    let c : Fin m → ℚ := fun b => gsoInv B i ⟨b.val, by omega⟩
    -- Show `Gint_Q *ᵥ c = rhs_Q` because `b*_i ⊥ b_a` for all `a < i`.
    have hsys : (Gint.map (Int.cast : Int → ℚ)).mulVec c = fun a => (rhs a : ℚ) := by
      ext a
      rw [Matrix.mulVec, dotProduct]
      -- Use `b*_i ⊥ b_a`: `0 = ⟨b_a, b*_i⟩ = ∑_col B[a,col] * (∑_s U[i,s] * B[s,col])`.
      have horth_a : (∑ col : Fin k, ((B.row ⟨a.val, by omega⟩)[col] : ℚ) *
          ((Hex.GramSchmidt.Int.basis B).row i)[col]) = 0 := by
        -- Write `b_a = ∑_{t ≤ a} M[a,t] * b*_t` and use `⟨b*_t, b*_i⟩ = 0` for `t ≤ a < i`.
        have hba : ∀ col : Fin k, ((B.row ⟨a.val, by omega⟩)[col] : ℚ) =
            ∑ t : Fin k, gsoCoeffMat B ⟨a.val, by omega⟩ t * ((Hex.GramSchmidt.Int.basis B).row t)[col] := by
          intro col
          let ea : _root_.Vector Int k := _root_.Vector.ofFn (fun x : Fin k => if x.val = a.val then 1 else 0)
          have hea : Hex.Matrix.vecMul ea B = B.row ⟨a.val, by omega⟩ := by
            apply _root_.Vector.ext; intro cc hcc
            change (Hex.Matrix.vecMul ea B)[(⟨cc, hcc⟩ : Fin k)] = (B.row ⟨a.val, by omega⟩)[(⟨cc, hcc⟩ : Fin k)]
            rw [vecMul_entry_dual, Finset.sum_eq_single (⟨a.val, by omega⟩ : Fin k)]
            · simp [ea]
            · intro x _ hx; simp [ea, show x.val ≠ a.val from fun h => hx (Fin.ext h)]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          have hrec := congrArg (fun v : _root_.Vector ℚ k => v[col])
            (Hex.GramSchmidt.Int.vecMul_basis_coeffs_reconstruction B ea)
          rw [hea] at hrec
          have hlhs : (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row ⟨a.val, by omega⟩))[col] =
              ((B.row ⟨a.val, by omega⟩)[col] : ℚ) := by
            change (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row ⟨a.val, by omega⟩))[col.val] = _
            rw [_root_.Vector.getElem_map _ col.isLt]; rfl
          rw [hlhs, vecMul_entry_dual] at hrec
          rw [hrec]
          refine Finset.sum_congr rfl fun t _ => ?_
          congr 1
          rw [vecMul_entry_dual, Finset.sum_eq_single (⟨a.val, by omega⟩ : Fin k)]
          · have h1 : (_root_.Vector.map (fun x : Int => (x : ℚ)) ea)[(⟨a.val, by omega⟩ : Fin k)] = 1 := by
              change (_root_.Vector.map (fun x : Int => (x : ℚ)) ea)[a.val] = 1
              rw [_root_.Vector.getElem_map _ (by omega)]; simp [ea]
            rw [h1, one_mul]; rfl
          · intro x _ hx
            have h0 : (_root_.Vector.map (fun x : Int => (x : ℚ)) ea)[x] = 0 := by
              change (_root_.Vector.map (fun x : Int => (x : ℚ)) ea)[x.val] = 0
              rw [_root_.Vector.getElem_map _ x.isLt]; simp [ea, show x.val ≠ a.val from fun h => hx (Fin.ext h)]
            rw [h0, zero_mul]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        calc
          ∑ col : Fin k, ((B.row ⟨a.val, by omega⟩)[col] : ℚ) * ((Hex.GramSchmidt.Int.basis B).row i)[col]
              = ∑ col : Fin k, (∑ t : Fin k, gsoCoeffMat B ⟨a.val, by omega⟩ t *
                  ((Hex.GramSchmidt.Int.basis B).row t)[col]) * ((Hex.GramSchmidt.Int.basis B).row i)[col] :=
                Finset.sum_congr rfl fun col _ => by rw [hba col]
          _ = ∑ t : Fin k, gsoCoeffMat B ⟨a.val, by omega⟩ t *
                (((Hex.GramSchmidt.Int.basis B).row t).dotProduct ((Hex.GramSchmidt.Int.basis B).row i)) := by
                simp_rw [Finset.sum_mul, mul_assoc]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ => by
                  rw [← Finset.mul_sum, dotProduct_eq_sum_dual]
          _ = 0 := Finset.sum_eq_zero fun t _ => by
                by_cases hti : t.val = i.val
                · rw [gsoCoeffMat_upper B (by have := a.isLt; dsimp; omega), zero_mul]
                · rw [Hex.GramSchmidt.Int.basis_orthogonal B t.val i.val t.isLt i.isLt hti, mul_zero]
      -- Expand `basis_row_eq_gsoInv_mul_rows` inside `horth_a` and split `s = i` from `s < i`.
      have hexp :
          (∑ s : Fin k, gsoInv B i s *
            (((B.row ⟨a.val, by omega⟩).dotProduct (B.row s) : Int) : ℚ)) = 0 := by
        calc
          ∑ s : Fin k, gsoInv B i s * (((B.row ⟨a.val, by omega⟩).dotProduct (B.row s) : Int) : ℚ)
              = ∑ s : Fin k, gsoInv B i s * (∑ col : Fin k, ((B.row ⟨a.val, by omega⟩)[col] : ℚ) * ((B.row s)[col] : ℚ)) := by
                refine Finset.sum_congr rfl fun s _ => by
                  rw [dotProduct_eq_sum_dual, Int.cast_sum]; congr 1
                  exact Finset.sum_congr rfl fun col _ => Int.cast_mul _ _
          _ = ∑ col : Fin k, ((B.row ⟨a.val, by omega⟩)[col] : ℚ) *
                (∑ s : Fin k, gsoInv B i s * ((B.row s)[col] : ℚ)) := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun col _ => ?_
                refine Finset.sum_congr rfl fun s _ => by ring
          _ = ∑ col : Fin k, ((B.row ⟨a.val, by omega⟩)[col] : ℚ) *
                ((Hex.GramSchmidt.Int.basis B).row i)[col] :=
                Finset.sum_congr rfl fun col _ => by rw [basis_row_eq_gsoInv_mul_rows B i col]
          _ = 0 := horth_a
      -- Filter `s ≤ i` and peel off `s = i` (where `gsoInv B i i = 1`).
      have hsplit :
          (∑ s : Fin k, gsoInv B i s * (((B.row ⟨a.val, by omega⟩).dotProduct (B.row s) : Int) : ℚ)) =
            (((B.row ⟨a.val, by omega⟩).dotProduct (B.row i) : Int) : ℚ) +
              ∑ b : Fin m, (Gint.map (Int.cast : Int → ℚ)) a b * c b := by
        have hfilt :
            (∑ s : Fin k, gsoInv B i s * (((B.row ⟨a.val, by omega⟩).dotProduct (B.row s) : Int) : ℚ)) =
              ∑ s ∈ Finset.univ.filter (fun s : Fin k => s.val ≤ i.val),
                gsoInv B i s * (((B.row ⟨a.val, by omega⟩).dotProduct (B.row s) : Int) : ℚ) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hs
          rw [gsoInv_upper B hs, zero_mul]
        have hins :
            Finset.univ.filter (fun s : Fin k => s.val ≤ i.val) =
              insert i (Finset.univ.filter (fun s : Fin k => s.val < i.val)) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        rw [hfilt, hins, Finset.sum_insert (by simp), gsoInv_diag, one_mul]
        congr 1
        refine Finset.sum_bij (fun s hs => ⟨s.val, (Finset.mem_filter.mp hs).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun x _ y _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; exact hv))
          (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩)
          (fun s _ => ?_)
        simp only [Gint, c, Matrix.map_apply, Matrix.of_apply]
        ring
      rw [hsplit] at hexp
      simp only [rhs, Int.cast_neg]
      linarith
    -- Multiply `hsys` by `Gint.adjugate`: `Gint.det • c = Gint.adjugate *ᵥ rhs`.
    let wVec : Fin m → Int := Gint.adjugate.mulVec rhs
    refine ⟨wVec ⟨j.val, hlt⟩, ?_⟩
    have hadj_map : (Gint.map (Int.cast : Int → ℚ)).adjugate = Gint.adjugate.map (Int.cast : Int → ℚ) := by
      simpa using (RingHom.map_adjugate (Int.castRingHom ℚ) Gint).symm
    have hdet_map : (Gint.map (Int.cast : Int → ℚ)).det = (Gint.det : ℚ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℚ) Gint).symm
    have hmulVec := congrArg (fun v => (Gint.map (Int.cast : Int → ℚ)).adjugate.mulVec v) hsys
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, hdet_map] at hmulVec
    have hpt := congrFun hmulVec ⟨j.val, hlt⟩
    simp only [Pi.smul_apply, smul_eq_mul, c] at hpt
    have hw_eq : (wVec ⟨j.val, hlt⟩ : ℚ) =
        ((Gint.map (Int.cast : Int → ℚ)).adjugate.mulVec (fun a => (rhs a : ℚ))) ⟨j.val, hlt⟩ := by
      rw [hadj_map]
      simp only [wVec, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
    have hdet_g : (Gint.det : ℚ) = (Hex.GramSchmidt.Int.gramDet B m (Nat.le_of_lt i.isLt) : ℚ) := by
      exact_mod_cast leadingGram_det_eq_gramDet B m (Nat.le_of_lt i.isLt)
    rw [hw_eq, ← hpt, hdet_g]

/-- **Exact Bareiss-Free Integer Dual GSO Recurrence** (`W[i, i - d] = D[i] * U[i, i - d]`):
- `d = 0`: `D[i]`
- `d + 1`: `(-(∑_{t=0}^d W[i, i - t] * ν[i - t, i - d - 1])) / D[i - d]` (exact integer division!). -/
def dualNuInt {k : Nat} (B : Hex.Matrix Int k k) (i : Fin k) :
    (d : Nat) → d ≤ i.val → Int
  | 0, _ => (Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : Int)
  | d + 1, hd =>
      (-(∑ t : Fin (d + 1),
        dualNuInt B i t.val (by omega) *
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs B)
            ⟨i.val - t.val, by omega⟩ ⟨i.val - (d + 1), by omega⟩)) /
        (Hex.GramSchmidt.Int.gramDet B (i.val - d) (by omega) : Int)

/-- Exactness & zero-remainder divisibility of `dualNuInt`:
for every independent integer basis `B`, `dualNuInt B i d = D[i] * U[i, i - d]`! -/
theorem dualNuInt_eq_gramDet_mul_gsoInv {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (i : Fin k) :
    ∀ (d : Nat) (hd : d ≤ i.val),
      (dualNuInt B i d hd : ℚ) =
        (Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : ℚ) *
          gsoInv B i ⟨i.val - d, by omega⟩
  | 0, _ => by
      simp only [dualNuInt, Nat.sub_zero, Int.cast_natCast]
      rw [gsoInv_diag, mul_one]
  | d + 1, hd => by
      let j : Fin k := ⟨i.val - (d + 1), by omega⟩
      have hj_lt : j.val < i.val := by dsimp [j]; omega
      let Dj1 : Int := (Hex.GramSchmidt.Int.gramDet B (i.val - d) (by omega) : Int)
      have hDj1_pos : (0 : Int) < Dj1 := by
        dsimp only [Dj1]; exact_mod_cast gramDet_pos_all B hind (i.val - d) (by omega)
      have hDj1Q_pos : (0 : ℚ) < (Dj1 : ℚ) := by exact_mod_cast hDj1_pos
      obtain ⟨w, hw⟩ := gramDet_mul_gsoInv_int B i j (by omega)
      -- Show the numerator equals `w * Dj1` exactly!
      let num : Int := -(∑ t : Fin (d + 1),
        dualNuInt B i t.val (by omega) *
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs B)
            ⟨i.val - t.val, by omega⟩ j)
      have hnumQ : (num : ℚ) = (w : ℚ) * (Dj1 : ℚ) := by
        have hih : ∀ t : Fin (d + 1),
            (dualNuInt B i t.val (by omega) : ℚ) =
              (Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : ℚ) *
                gsoInv B i ⟨i.val - t.val, by omega⟩ :=
          fun t => dualNuInt_eq_gramDet_mul_gsoInv B hind i t.val (by omega)
        have hsc : ∀ t : Fin (d + 1),
            ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs B)
              ⟨i.val - t.val, by omega⟩ j : Int) : ℚ) =
              (Dj1 : ℚ) * gsoCoeffMat B ⟨i.val - t.val, by omega⟩ j := by
          intro t
          have h1 := Hex.GramSchmidt.Int.scaledCoeffs_eq B (i.val - t.val) j.val (by omega) (by dsimp [j]; omega)
          have hdet_eq : Hex.GramSchmidt.Int.gramDet B (j.val + 1) (by omega) =
              Hex.GramSchmidt.Int.gramDet B (i.val - d) (by omega) :=
            Hex.GramSchmidt.Int.gramDet_subst_val B _ _ _ _ (by dsimp [j]; omega)
          have hDj1_cast : (Dj1 : ℚ) = (Hex.GramSchmidt.Int.gramDet B (j.val + 1) (by omega) : ℚ) := by
            simp only [Dj1, Int.cast_natCast, hdet_eq]
          rw [hDj1_cast]
          exact h1
        -- Connect to `gsoInvRec` at `d + 1`!
        have hinv_rec : gsoInv B i j =
            -(∑ t : Fin (d + 1), gsoInv B i ⟨i.val - t.val, by omega⟩ * gsoCoeffMat B ⟨i.val - t.val, by omega⟩ j) := by
          have hrec_eq : ∀ (a b : Nat) (ha : a ≤ i.val) (hb : b ≤ i.val), a = b →
              gsoInvRec (gsoCoeffMat B) i a ha = gsoInvRec (gsoCoeffMat B) i b hb := by
            intro a b _ _ hab; subst hab; rfl
          unfold gsoInv
          rw [dite_eq_left (show j.val ≤ i.val by dsimp [j]; omega)]
          rw [hrec_eq (i.val - j.val) (d + 1) (by omega) (by omega) (by dsimp [j]; omega), gsoInvRec]
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [dite_eq_left (show i.val - t.val ≤ i.val by omega)]
          have h2 : (⟨i.val - (d + 1), by omega⟩ : Fin k) = j := rfl
          rw [h2]; congr 1
          exact (hrec_eq (i.val - (i.val - t.val)) t.val (by omega) (by omega) (by omega)).symm
        rw [hw, hinv_rec]
        simp only [num, Int.cast_neg, Int.cast_sum, Int.cast_mul]
        calc
          -(∑ t : Fin (d + 1), (dualNuInt B i t.val (by omega) : ℚ) *
              ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs B) ⟨i.val - t.val, by omega⟩ j : Int) : ℚ))
              = -(∑ t : Fin (d + 1),
                  ((Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : ℚ) * gsoInv B i ⟨i.val - t.val, by omega⟩) *
                  ((Dj1 : ℚ) * gsoCoeffMat B ⟨i.val - t.val, by omega⟩ j)) :=
                congrArg Neg.neg (Finset.sum_congr rfl fun t _ => by rw [hih t, hsc t])
          _ = ((Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : ℚ) *
                -(∑ t : Fin (d + 1), gsoInv B i ⟨i.val - t.val, by omega⟩ * gsoCoeffMat B ⟨i.val - t.val, by omega⟩ j)) *
                (Dj1 : ℚ) := by
                rw [mul_neg, neg_mul, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun t _ => by ring
      have hnumInt : num = w * Dj1 := by exact_mod_cast hnumQ
      have hdiv : dualNuInt B i (d + 1) hd = w := by
        simp only [dualNuInt]
        change num / Dj1 = w
        rw [hnumInt, Int.mul_ediv_cancel _ (ne_of_gt hDj1_pos)]
      rw [hdiv, hw]

/-! ## Section 4: Reversed Dual Basis, Exact Cleared Dual Norm, and Dual Cohn–Elkies Theorem -/

/-- Exact rational squared norm of the reversed dual vector `w = ∑_{t=0}^{L-1} z_t v_t` on `[a, b)`. -/
noncomputable def dualNormSq {k : Nat} (B : Hex.Matrix Int k k) (a b : Nat) (hb : b ≤ k)
    (z : Fin (b - a) → Int) : ℚ :=
  ∑ r : Fin (b - a),
    (∑ t ∈ Finset.Ici r,
      gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ)) ^ 2 *
      ((Hex.GramSchmidt.Int.gramDet B (b - 1 - r.val) (by omega) : ℚ) /
        (Hex.GramSchmidt.Int.gramDet B (b - r.val) (by omega) : ℚ))

/-- Exact reversed dual vector `w ∈ span(b*_a, ..., b*_{b-1})` satisfying
`⟨b_{a+u}, w⟩ = z[b - a - 1 - u]` for all `u < b - a` and `⟨b_m, w⟩ = 0` for all `m < a`. -/
noncomputable def dualVec {k : Nat} (B : Hex.Matrix Int k k) (a b : Nat) (hb : b ≤ k)
    (z : Fin (b - a) → Int) : _root_.Vector ℚ k :=
  _root_.Vector.ofFn fun col : Fin k =>
    ∑ r : Fin (b - a),
      ((∑ t ∈ Finset.Ici r,
        gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ)) /
          ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩).normSq) *
        ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩)[col]

theorem dualVec_normSq_eq {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (a b : Nat) (hb : b ≤ k) (z : Fin (b - a) → Int) :
    (dualVec B a b hb z).normSq = dualNormSq B a b hb z := by
  let coeff : Fin (b - a) → ℚ := fun r =>
    (∑ t ∈ Finset.Ici r,
      gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ)) /
        ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩).normSq
  rw [_root_.Vector.normSq, dotProduct_eq_sum_dual]
  calc
    ∑ col : Fin k, (dualVec B a b hb z)[col] * (dualVec B a b hb z)[col]
        = ∑ col : Fin k,
            (∑ r : Fin (b - a), coeff r * ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩)[col]) *
            (∑ s : Fin (b - a), coeff s * ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - s.val, by omega⟩)[col]) := by
          refine Finset.sum_congr rfl fun col _ => by simp [dualVec, coeff]
    _ = ∑ r : Fin (b - a), ∑ s : Fin (b - a),
          coeff r * coeff s *
            (((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩).dotProduct
              ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - s.val, by omega⟩)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [dotProduct_eq_sum_dual, Finset.mul_sum]
          refine Finset.sum_congr rfl fun col _ => by ring
    _ = ∑ r : Fin (b - a), coeff r * coeff r *
          ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩).normSq := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single r]
          · rfl
          · intro s _ hs
            rw [Hex.GramSchmidt.Int.basis_orthogonal B (b - 1 - r.val) (b - 1 - s.val)
              (by omega) (by omega) (by intro h; exact hs (Fin.ext (by omega))), mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ _))
    _ = dualNormSq B a b hb z := by
          unfold dualNormSq
          refine Finset.sum_congr rfl fun r _ => ?_
          have hpos := gso_normSq_pos B hind ⟨b - 1 - r.val, by omega⟩
          have hdiv := gso_normSq_eq_div_gramDet B hind ⟨b - 1 - r.val, by omega⟩
          have hsub1 : b - 1 - r.val + 1 = b - r.val := by omega
          have hdet_eq : Hex.GramSchmidt.Int.gramDet B (b - 1 - r.val + 1) (by omega) =
              Hex.GramSchmidt.Int.gramDet B (b - r.val) (by omega) :=
            Hex.GramSchmidt.Int.gramDet_subst_val B _ _ _ _ hsub1
          rw [hdet_eq] at hdiv
          dsimp only [coeff]
          have hinv : (1 : ℚ) / ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩).normSq =
              (Hex.GramSchmidt.Int.gramDet B (b - 1 - r.val) (by omega) : ℚ) /
                (Hex.GramSchmidt.Int.gramDet B (b - r.val) (by omega) : ℚ) := by
            rw [hdiv, one_div_div]
          have h1 :
              ((∑ t ∈ Finset.Ici r, gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ)) /
                ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩).normSq) *
              ((∑ t ∈ Finset.Ici r, gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ)) /
                ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩).normSq) *
              ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩).normSq =
              (∑ t ∈ Finset.Ici r, gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ)) ^ 2 *
                ((1 : ℚ) / ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩).normSq) := by
            field_simp [hpos.ne']
          rw [h1, hinv]

/-- Inner product of any basis row `B.row m` (`m < b`) with `dualVec B a b hb z`:
`0` for `m < a`, and `z[b - 1 - m]` for `a ≤ m < b`! -/
theorem row_dot_dualVec {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (a b : Nat) (hb : b ≤ k) (z : Fin (b - a) → Int) (m : Fin k) (hm : m.val < b) :
    (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row m)).dotProduct (dualVec B a b hb z) =
      if h : a ≤ m.val then (z ⟨b - 1 - m.val, by omega⟩ : ℚ) else 0 := by
  let coeff : Fin (b - a) → ℚ := fun r =>
    (∑ t ∈ Finset.Ici r,
      gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ)) /
        ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩).normSq
  -- Express `B.row m = ∑_s M[m, s] * b*_s`.
  have hbm : ∀ col : Fin k, ((B.row m)[col] : ℚ) =
      ∑ s : Fin k, gsoCoeffMat B m s * ((Hex.GramSchmidt.Int.basis B).row s)[col] := by
    intro col
    let em : _root_.Vector Int k := _root_.Vector.ofFn (fun x : Fin k => if x = m then 1 else 0)
    have hem : Hex.Matrix.vecMul em B = B.row m := by
      apply _root_.Vector.ext; intro c hc
      change (Hex.Matrix.vecMul em B)[(⟨c, hc⟩ : Fin k)] = (B.row m)[(⟨c, hc⟩ : Fin k)]
      rw [vecMul_entry_dual, Finset.sum_eq_single m]
      · simp [em]
      · intro x _ hx; simp [em, hx]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hrec := congrArg (fun v : _root_.Vector ℚ k => v[col])
      (Hex.GramSchmidt.Int.vecMul_basis_coeffs_reconstruction B em)
    rw [hem] at hrec
    have hlhs : (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row m))[col] = ((B.row m)[col] : ℚ) := by
      change (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row m))[col.val] = _
      rw [_root_.Vector.getElem_map _ col.isLt]; rfl
    rw [hlhs, vecMul_entry_dual] at hrec
    rw [hrec]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [vecMul_entry_dual, Finset.sum_eq_single m]
    · have h1 : (_root_.Vector.map (fun x : Int => (x : ℚ)) em)[m] = 1 := by
        change (_root_.Vector.map (fun x : Int => (x : ℚ)) em)[m.val] = 1
        rw [_root_.Vector.getElem_map _ m.isLt]; simp [em]
      rw [h1, one_mul]; rfl
    · intro x _ hx
      have h0 : (_root_.Vector.map (fun x : Int => (x : ℚ)) em)[x] = 0 := by
        change (_root_.Vector.map (fun x : Int => (x : ℚ)) em)[x.val] = 0
        rw [_root_.Vector.getElem_map _ x.isLt]; simp [em, hx]
      rw [h0, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hdot_expand :
      (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row m)).dotProduct (dualVec B a b hb z) =
        ∑ r : Fin (b - a),
          gsoCoeffMat B m ⟨b - 1 - r.val, by omega⟩ *
            (∑ t ∈ Finset.Ici r,
              gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ)) := by
    rw [dotProduct_eq_sum_dual]
    calc
      ∑ col : Fin k, (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row m))[col] * (dualVec B a b hb z)[col]
          = ∑ col : Fin k,
              (∑ s : Fin k, gsoCoeffMat B m s * ((Hex.GramSchmidt.Int.basis B).row s)[col]) *
              (∑ r : Fin (b - a), coeff r * ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩)[col]) := by
            refine Finset.sum_congr rfl fun col _ => ?_
            have hl : (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row m))[col] = ((B.row m)[col] : ℚ) := by
              change (_root_.Vector.map (fun x : Int => (x : ℚ)) (B.row m))[col.val] = _
              rw [_root_.Vector.getElem_map _ col.isLt]; rfl
            rw [hl, hbm col]; simp [dualVec, coeff]
      _ = ∑ r : Fin (b - a), coeff r *
            (∑ s : Fin k, gsoCoeffMat B m s *
              (((Hex.GramSchmidt.Int.basis B).row s).dotProduct
                ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩))) := by
            calc
              ∑ col : Fin k,
                  (∑ s : Fin k, gsoCoeffMat B m s * ((Hex.GramSchmidt.Int.basis B).row s)[col]) *
                  (∑ r : Fin (b - a), coeff r * ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩)[col])
                  = ∑ col : Fin k, ∑ s : Fin k, ∑ r : Fin (b - a),
                      gsoCoeffMat B m s * ((Hex.GramSchmidt.Int.basis B).row s)[col] *
                        (coeff r * ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩)[col]) := by
                    refine Finset.sum_congr rfl fun col _ => ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
              _ = ∑ col : Fin k, ∑ r : Fin (b - a), ∑ s : Fin k,
                      gsoCoeffMat B m s * ((Hex.GramSchmidt.Int.basis B).row s)[col] *
                        (coeff r * ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩)[col]) := by
                    refine Finset.sum_congr rfl fun col _ => Finset.sum_comm
              _ = ∑ r : Fin (b - a), ∑ col : Fin k, ∑ s : Fin k,
                      gsoCoeffMat B m s * ((Hex.GramSchmidt.Int.basis B).row s)[col] *
                        (coeff r * ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩)[col]) :=
                    Finset.sum_comm
              _ = ∑ r : Fin (b - a), coeff r *
                    (∑ s : Fin k, gsoCoeffMat B m s *
                      (((Hex.GramSchmidt.Int.basis B).row s).dotProduct
                        ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩))) := by
                    refine Finset.sum_congr rfl fun r _ => ?_
                    rw [Finset.sum_comm, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun s _ => ?_
                    rw [dotProduct_eq_sum_dual, Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun col _ => by ring
      _ = ∑ r : Fin (b - a), coeff r *
            (gsoCoeffMat B m ⟨b - 1 - r.val, by omega⟩ *
              ((Hex.GramSchmidt.Int.basis B).row ⟨b - 1 - r.val, by omega⟩).normSq) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            congr 1
            rw [Finset.sum_eq_single (⟨b - 1 - r.val, by omega⟩ : Fin k)]
            · rfl
            · intro s _ hs
              rw [Hex.GramSchmidt.Int.basis_orthogonal B s.val (b - 1 - r.val) s.isLt (by omega)
                (fun h => hs (Fin.ext h)), mul_zero]
            · intro h; exact False.elim (h (Finset.mem_univ _))
      _ = ∑ r : Fin (b - a),
            gsoCoeffMat B m ⟨b - 1 - r.val, by omega⟩ *
              (∑ t ∈ Finset.Ici r,
                gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have hpos := gso_normSq_pos B hind ⟨b - 1 - r.val, by omega⟩
            dsimp only [coeff]; field_simp [hpos.ne']
  rw [hdot_expand]
  by_cases ha : a ≤ m.val
  · rw [dif_pos ha]
    -- Re-index double sum: for `r ≤ t`, `b - 1 - t ≤ b - 1 - r`, and `M * U = 1`!
    have hswap :
        (∑ r : Fin (b - a), gsoCoeffMat B m ⟨b - 1 - r.val, by omega⟩ *
            (∑ t ∈ Finset.Ici r, gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ))) =
        ∑ t : Fin (b - a),
          (∑ r : Fin (b - a), gsoCoeffMat B m ⟨b - 1 - r.val, by omega⟩ *
            gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩) * (z t : ℚ) := by
      have hfull : ∀ r : Fin (b - a),
          (∑ t ∈ Finset.Ici r, gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ)) =
            ∑ t : Fin (b - a), gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ) := by
        intro r
        refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
        simp only [Finset.mem_Ici, not_le] at ht
        rw [gsoInv_upper B (by have : t.val < r.val := ht; dsimp; omega), zero_mul]
      simp_rw [hfull, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
    rw [hswap]
    let t0 : Fin (b - a) := ⟨b - 1 - m.val, by omega⟩
    rw [Finset.sum_eq_single t0]
    · have hdiag_one :
          (∑ r : Fin (b - a), gsoCoeffMat B m ⟨b - 1 - r.val, by omega⟩ *
            gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t0.val, by omega⟩) = 1 := by
        have ht0_eq : (⟨b - 1 - t0.val, by omega⟩ : Fin k) = m := Fin.ext (by dsimp [t0]; omega)
        rw [ht0_eq]
        have h1 := congrFun (congrFun (gsoCoeffMat_mul_gsoInv B) m) m
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
        rw [← h1]
        symm
        calc
          ∑ s : Fin k, gsoCoeffMat B m s * gsoInv B s m
              = ∑ s ∈ Finset.univ.filter (fun s : Fin k => a ≤ s.val ∧ s.val < b),
                  gsoCoeffMat B m s * gsoInv B s m := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le, not_lt] at hs
                rcases hs with h1 | h2
                · rw [gsoInv_upper B (by omega), mul_zero]
                · rw [gsoCoeffMat_upper B (by omega), zero_mul]
          _ = ∑ r : Fin (b - a), gsoCoeffMat B m ⟨b - 1 - r.val, by omega⟩ *
                gsoInv B ⟨b - 1 - r.val, by omega⟩ m := by
                refine Finset.sum_bij (fun s hs => ⟨b - 1 - s.val, by have := (Finset.mem_filter.mp hs).2; omega⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun x hx y hy h => Fin.ext (by
                    have h1 := (Finset.mem_filter.mp hx).2
                    have h2 := (Finset.mem_filter.mp hy).2
                    have hv := congrArg Fin.val h; dsimp at hv; omega))
                  (fun r _ => ⟨⟨b - 1 - r.val, by omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
                    Fin.ext (by dsimp; omega)⟩)
                  (fun s hs => by
                    have h1 := (Finset.mem_filter.mp hs).2
                    have heq : (⟨b - 1 - (b - 1 - s.val), by omega⟩ : Fin k) = s := Fin.ext (by dsimp; omega)
                    rw [heq])
      rw [hdiag_one, one_mul]
    · intro t _ ht
      have hne : m ≠ (⟨b - 1 - t.val, by omega⟩ : Fin k) := by
        intro heq; apply ht; apply Fin.ext
        have hv := congrArg Fin.val heq; dsimp [t0] at hv ⊢; omega
      have hzero :
          (∑ r : Fin (b - a), gsoCoeffMat B m ⟨b - 1 - r.val, by omega⟩ *
            gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩) = 0 := by
        have h0 := congrFun (congrFun (gsoCoeffMat_mul_gsoInv B) m) ⟨b - 1 - t.val, by omega⟩
        rw [Matrix.mul_apply, Matrix.one_apply, if_neg hne] at h0
        rw [← h0]
        symm
        calc
          ∑ s : Fin k, gsoCoeffMat B m s * gsoInv B s ⟨b - 1 - t.val, by omega⟩
              = ∑ s ∈ Finset.univ.filter (fun s : Fin k => a ≤ s.val ∧ s.val < b),
                  gsoCoeffMat B m s * gsoInv B s ⟨b - 1 - t.val, by omega⟩ := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le, not_lt] at hs
                rcases hs with h1 | h2
                · rw [gsoInv_upper B (by dsimp; omega), mul_zero]
                · rw [gsoCoeffMat_upper B (by omega), zero_mul]
          _ = ∑ r : Fin (b - a), gsoCoeffMat B m ⟨b - 1 - r.val, by omega⟩ *
                gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ := by
                refine Finset.sum_bij (fun s hs => ⟨b - 1 - s.val, by have := (Finset.mem_filter.mp hs).2; omega⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun x hx y hy h => Fin.ext (by
                    have h1 := (Finset.mem_filter.mp hx).2
                    have h2 := (Finset.mem_filter.mp hy).2
                    have hv := congrArg Fin.val h; dsimp at hv; omega))
                  (fun r _ => ⟨⟨b - 1 - r.val, by omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
                    Fin.ext (by dsimp; omega)⟩)
                  (fun s hs => by
                    have h1 := (Finset.mem_filter.mp hs).2
                    have heq : (⟨b - 1 - (b - 1 - s.val), by omega⟩ : Fin k) = s := Fin.ext (by dsimp; omega)
                    rw [heq])
      rw [hzero, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · rw [dif_neg ha]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [gsoCoeffMat_upper B (by dsimp; omega), zero_mul]

/-- Exact cleared-denominator weight for dual level `r` (`0 ≤ r < b - a`), matching
`W_primal[L - 1 - r] = ∏_{j ∈ [a, b] \ {b-1-r, b-r}} D[j]`. -/
def dualWeight {k : Nat} (B : Hex.Matrix Int k k) (a b : Nat) (hb : b ≤ k) (r : Fin (b - a)) : Int :=
  (∏ j ∈ Finset.Icc a b with j ≠ b - 1 - r.val ∧ j ≠ b - r.val,
    if hj : j ≤ k then Hex.GramSchmidt.Int.gramDet B j hj else 1)

/-- Exact integer cleared dual norm (`dualClearedNorm = (∏_{j=a}^b D[j]) * dualNormSq`). -/
def dualClearedNorm {k : Nat} (B : Hex.Matrix Int k k) (a b : Nat) (hb : b ≤ k)
    (z : Fin (b - a) → Int) : Int :=
  ∑ r : Fin (b - a),
    dualWeight B a b hb r *
      (∑ t ∈ Finset.Ici r,
        dualNuInt B ⟨b - 1 - r.val, by omega⟩ (t.val - r.val) (by dsimp; omega) * z t) ^ 2

theorem dualClearedNorm_eq_prod_mul_dualNormSq {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (a b : Nat) (hb : b ≤ k) (z : Fin (b - a) → Int) :
    (dualClearedNorm B a b hb z : ℚ) =
      (∏ j ∈ Finset.Icc a b,
        if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet B j hj : ℚ) else 1) *
        dualNormSq B a b hb z := by
  let P : ℚ := ∏ j ∈ Finset.Icc a b, if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet B j hj : ℚ) else 1
  unfold dualClearedNorm dualNormSq
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  let j0 := b - 1 - r.val
  let j1 := b - r.val
  have hj0_mem : j0 ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hj1_mem : j1 ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hj_ne : j0 ≠ j1 := by omega
  have hDj0_pos : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B j0 (by omega) : ℚ) := by
    exact_mod_cast gramDet_pos_all B hind j0 (by omega)
  have hDj1_pos : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B j1 (by omega) : ℚ) := by
    exact_mod_cast gramDet_pos_all B hind j1 (by omega)
  -- Factor `P = D[j0] * D[j1] * dualWeight r`.
  have hP_eq : P = (Hex.GramSchmidt.Int.gramDet B j0 (by omega) : ℚ) *
      (Hex.GramSchmidt.Int.gramDet B j1 (by omega) : ℚ) * (dualWeight B a b hb r : ℚ) := by
    let f : Nat → ℚ := fun j => if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet B j hj : ℚ) else 1
    have hset : Finset.Icc a b =
        insert j0 (insert j1 (Finset.filter (fun j => j ≠ j0 ∧ j ≠ j1) (Finset.Icc a b))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_filter]; omega
    have hnot0 : j0 ∉ insert j1 (Finset.filter (fun j => j ≠ j0 ∧ j ≠ j1) (Finset.Icc a b)) := by
      simp [hj_ne]
    have hnot1 : j1 ∉ Finset.filter (fun j => j ≠ j0 ∧ j ≠ j1) (Finset.Icc a b) := by simp
    have hW_cast : (dualWeight B a b hb r : ℚ) =
        ∏ j ∈ Finset.filter (fun j => j ≠ j0 ∧ j ≠ j1) (Finset.Icc a b), f j := by
      unfold dualWeight
      rw [Int.cast_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [f]; split_ifs <;> simp
    change (∏ j ∈ Finset.Icc a b, f j) = _
    rw [hset, Finset.prod_insert hnot0, Finset.prod_insert hnot1, ← hW_cast]
    simp only [f, dif_pos (show j0 ≤ k by omega), dif_pos (show j1 ≤ k by omega)]
    ring
  -- Factor `D[j0]` out of the inner sum using `dualNuInt_eq_gramDet_mul_gsoInv`.
  have hinner :
      ((∑ t ∈ Finset.Ici r,
          dualNuInt B ⟨j0, by omega⟩ (t.val - r.val) (by dsimp [j0]; omega) * z t : Int) : ℚ) =
        (Hex.GramSchmidt.Int.gramDet B j0 (by omega) : ℚ) *
          (∑ t ∈ Finset.Ici r, gsoInv B ⟨j0, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ)) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hrt : r.val ≤ t.val := Fin.le_def.mp (Finset.mem_Ici.mp ht)
    rw [Int.cast_mul, dualNuInt_eq_gramDet_mul_gsoInv B hind ⟨j0, by omega⟩ (t.val - r.val) (by dsimp [j0]; omega)]
    have hidx : (⟨j0 - (t.val - r.val), by omega⟩ : Fin k) = ⟨b - 1 - t.val, by omega⟩ :=
      Fin.ext (by dsimp [j0]; omega)
    rw [hidx]; ring
  rw [Int.cast_mul, Int.cast_pow, hinner]
  change (dualWeight B a b hb r : ℚ) * _ = P * _
  rw [hP_eq]
  dsimp only [j0, j1] at hDj0_pos hDj1_pos ⊢
  field_simp [hDj0_pos.ne', hDj1_pos.ne']

/-- Standard basis vector `e_0 : Fin L → ℤ` (corresponding to `v_0 = (b_{b-1})^\vee`). -/
def dualUnit0 (L : Nat) : Fin L → Int := fun r => if r.val = 0 then 1 else 0

theorem dualNormSq_unit0 {k : Nat} (B : Hex.Matrix Int k k) (a b : Nat) (hab : a < b) (hb : b ≤ k) :
    dualNormSq B a b hb (dualUnit0 (b - a)) =
      (Hex.GramSchmidt.Int.gramDet B (b - 1) (by omega) : ℚ) /
        (Hex.GramSchmidt.Int.gramDet B b hb : ℚ) := by
  unfold dualNormSq
  let r0 : Fin (b - a) := ⟨0, by omega⟩
  rw [Finset.sum_eq_single r0]
  · have hsum :
        (∑ t ∈ Finset.Ici r0, gsoInv B ⟨b - 1 - r0.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ *
          (dualUnit0 (b - a) t : ℚ)) = 1 := by
      rw [Finset.sum_eq_single r0]
      · simp [r0, dualUnit0, gsoInv_diag]
      · intro t _ ht
        have hne : t.val ≠ 0 := fun h => ht (Fin.ext h)
        simp [dualUnit0, hne]
      · intro h; exact False.elim (h (Finset.mem_Ici.mpr le_rfl))
    rw [hsum, one_pow, one_mul]
    simp [r0]
  · intro r _ hr
    have h0 : (∑ t ∈ Finset.Ici r, gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ *
        (dualUnit0 (b - a) t : ℚ)) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hrt : r.val ≤ t.val := Fin.le_def.mp (Finset.mem_Ici.mp ht)
      have hr_pos : 0 < r.val := by
        have : r.val ≠ 0 := fun h => hr (Fin.ext h); omega
      simp [dualUnit0, show t.val ≠ 0 by omega]
    rw [h0, zero_pow (by decide), zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- **Dual Cohn–Elkies Short-Vector Existence (`1 ≤ b - a ≤ 96`)**:
on any independent integer basis `B` and block `[a, b)` of length `L = b - a ∈ [1, 96]`,
there exists a nonzero dual coordinate vector `z : Fin L → ℤ` with
`dualNormSq B a b z ≤ γ̄_CE(L) * (D[a] / D[b])^(1/L)`. -/
theorem dual_svp_exists_short_ce96 {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (a b : Nat) (hab : a < b) (hb : b ≤ k) (hL96 : b - a ≤ 96) :
    let L := b - a
    ∃ z : Fin L → Int, z ≠ 0 ∧
      (dualNormSq B a b hb z : ℝ) ≤
        (gammaBarRatCE96 L : ℝ) *
          ((Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet B b hb : ℝ)) ^ ((1 : ℝ) / (L : ℝ)) := by
  intro L
  have hL1 : 1 ≤ L := by dsimp [L]; omega
  let sqD : Fin L → ℝ := fun r =>
    Real.sqrt ((Hex.GramSchmidt.Int.gramDet B (b - 1 - r.val) (by omega) : ℝ) /
      (Hex.GramSchmidt.Int.gramDet B (b - r.val) (by omega) : ℝ))
  let R : _root_.Matrix (Fin L) (Fin L) ℝ := fun r t =>
    if r.val ≤ t.val then
      sqD r * (gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ : ℝ)
    else 0
  have hupper : R.IsUpperTriangular := by
    intro r t hrt
    have hgt : t.val < r.val := hrt
    dsimp only [R]; rw [if_neg (by omega)]
  have hratio_pos : ∀ r : Fin L,
      0 < (Hex.GramSchmidt.Int.gramDet B (b - 1 - r.val) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet B (b - r.val) (by omega) : ℝ) := by
    intro r
    exact div_pos (by exact_mod_cast gramDet_pos_all B hind (b - 1 - r.val) (by omega))
      (by exact_mod_cast gramDet_pos_all B hind (b - r.val) (by omega))
  have hdiag : ∀ r : Fin L, 0 < R r r := by
    intro r
    simp only [R, le_refl, ↓reduceIte, gsoInv_diag, Rat.cast_one, mul_one, sqD]
    exact Real.sqrt_pos.mpr (hratio_pos r)
  obtain ⟨z, hz_ne, hz_le⟩ := ce_upperTriangular96 hL1 hL96 R hupper hdiag
  refine ⟨z, hz_ne, ?_⟩
  -- Identify LHS = `(dualNormSq B a b hb z : ℝ)`.
  have hlhs :
      (∑ r : Fin L, (∑ t ∈ Finset.Ici r, R r t * (z t : ℝ)) ^ 2) = (dualNormSq B a b hb z : ℝ) := by
    unfold dualNormSq
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hinner :
        (∑ t ∈ Finset.Ici r, R r t * (z t : ℝ)) =
          sqD r * ∑ t ∈ Finset.Ici r,
            (gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ : ℝ) * (z t : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hrt : r.val ≤ t.val := Fin.le_def.mp (Finset.mem_Ici.mp ht)
      simp only [R, hrt, ↓reduceIte, mul_assoc]
    rw [hinner, mul_pow, Real.sq_sqrt (hratio_pos r).le]
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_sum, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    ring
  -- Telescope RHS product `∏ r : Fin L, R r r ^ 2 = D[a] / D[b]`.
  have hprod :
      (∏ r : Fin L, R r r ^ 2) =
        (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet B b hb : ℝ) := by
    have hterm : ∀ r : Fin L,
        R r r ^ 2 =
          (Hex.GramSchmidt.Int.gramDet B (b - 1 - r.val) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet B (b - r.val) (by omega) : ℝ) := by
      intro r
      simp only [R, le_refl, ↓reduceIte, gsoInv_diag, Rat.cast_one, mul_one, sqD]
      exact Real.sq_sqrt (hratio_pos r).le
    simp_rw [hterm]
    -- Telescope by induction on `n ≤ b - a`.
    have htele : ∀ (n : Nat) (hn : n ≤ L),
        (∏ r : Fin n,
          (Hex.GramSchmidt.Int.gramDet B (b - 1 - r.val) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet B (b - r.val) (by omega) : ℝ)) =
          (Hex.GramSchmidt.Int.gramDet B (b - n) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet B b hb : ℝ) := by
      intro n
      induction n with
      | zero =>
        intro _
        simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.sub_zero]
        have hDb_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B b hb : ℝ) := by
          exact_mod_cast gramDet_pos_all B hind b hb
        exact (div_self hDb_pos.ne').symm
      | succ n ih =>
        intro hn
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        have hDn_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B (b - n) (by omega) : ℝ) := by
          exact_mod_cast gramDet_pos_all B hind (b - n) (by omega)
        have hsub : b - 1 - n = b - (n + 1) := by omega
        have hdet_eq : Hex.GramSchmidt.Int.gramDet B (b - 1 - n) (by omega) =
            Hex.GramSchmidt.Int.gramDet B (b - (n + 1)) (by omega) :=
          Hex.GramSchmidt.Int.gramDet_subst_val B _ _ _ _ hsub
        rw [hdet_eq]
        field_simp [hDn_pos.ne']
    have hL_eq : b - L = a := by dsimp [L]; omega
    have hdet_a : Hex.GramSchmidt.Int.gramDet B (b - L) (by omega) =
        Hex.GramSchmidt.Int.gramDet B a (by omega) :=
      Hex.GramSchmidt.Int.gramDet_subst_val B _ _ _ _ hL_eq
    rw [htele L le_rfl, hdet_a]
  rwa [hlhs, hprod] at hz_le

/-- **Dual `(99/100)`-No-Improve Determinant Bound (`1 ≤ b - a ≤ 96`)**:
if no nonzero dual vector `z : Fin L → ℤ` beats `(99/100)` of `v_0 = (b_{b-1})^\vee`
(`99 * dualClearedNorm e_0 ≤ 100 * dualClearedNorm z`), then
`(D[b - 1] / D[b])^L ≤ ((100 / 99) * γ̄_CE(L))^L * (D[a] / D[b])` —
directly discharging `LocalBkzProfile.hdual` in `BkzChernoffFarkas.lean`! -/
theorem dual_svp_no_improve_ce96 {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (a b : Nat) (hab : a < b) (hb : b ≤ k) (hL96 : b - a ≤ 96)
    (hnoimp : ∀ z : Fin (b - a) → Int, z ≠ 0 →
      99 * dualClearedNorm B a b hb (dualUnit0 (b - a)) ≤ 100 * dualClearedNorm B a b hb z) :
    let L := b - a
    ((Hex.GramSchmidt.Int.gramDet B (b - 1) (by omega) : ℝ) /
      (Hex.GramSchmidt.Int.gramDet B b hb : ℝ)) ^ L ≤
      ((100 / 99 : ℝ) * (gammaBarRatCE96 L : ℝ)) ^ L *
        ((Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet B b hb : ℝ)) := by
  intro L
  have hL1 : 1 ≤ L := by dsimp [L]; omega
  obtain ⟨z, hz_ne, hz_le⟩ := dual_svp_exists_short_ce96 B hind a b hab hb hL96
  have hP_pos : (0 : ℚ) <
      ∏ j ∈ Finset.Icc a b, if hj : j ≤ k then (Hex.GramSchmidt.Int.gramDet B j hj : ℚ) else 1 := by
    refine Finset.prod_pos fun j hj => ?_
    have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2.trans hb
    rw [dite_eq_left hj_le]
    exact_mod_cast gramDet_pos_all B hind j hj_le
  have hniQ : (99 : ℚ) * dualNormSq B a b hb (dualUnit0 L) ≤ 100 * dualNormSq B a b hb z := by
    have h1 : ((99 * dualClearedNorm B a b hb (dualUnit0 L) : Int) : ℚ) ≤
        ((100 * dualClearedNorm B a b hb z : Int) : ℚ) := by exact_mod_cast hnoimp z hz_ne
    rw [Int.cast_mul, Int.cast_mul, dualClearedNorm_eq_prod_mul_dualNormSq B hind,
      dualClearedNorm_eq_prod_mul_dualNormSq B hind] at h1
    push_cast at h1
    nlinarith
  rw [dualNormSq_unit0 B a b hab hb] at hniQ
  have hniR :
      (Hex.GramSchmidt.Int.gramDet B (b - 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet B b hb : ℝ) ≤
      (100 / 99 : ℝ) * (dualNormSq B a b hb z : ℝ) := by
    have h1 := (Rat.cast_le (K := ℝ)).mpr hniQ
    push_cast at h1
    linarith
  have hDa_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all B hind a (by omega)
  have hDb_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B b hb : ℝ) := by
    exact_mod_cast gramDet_pos_all B hind b hb
  have hDb1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet B (b - 1) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all B hind (b - 1) (by omega)
  have hcomb :
      (Hex.GramSchmidt.Int.gramDet B (b - 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet B b hb : ℝ) ≤
      ((100 / 99 : ℝ) * (gammaBarRatCE96 L : ℝ)) *
        ((Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ) /
          (Hex.GramSchmidt.Int.gramDet B b hb : ℝ)) ^ ((1 : ℝ) / (L : ℝ)) := by
    calc
      _ ≤ (100 / 99 : ℝ) * (dualNormSq B a b hb z : ℝ) := hniR
      _ ≤ (100 / 99 : ℝ) * ((gammaBarRatCE96 L : ℝ) *
            ((Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ) /
              (Hex.GramSchmidt.Int.gramDet B b hb : ℝ)) ^ ((1 : ℝ) / (L : ℝ))) :=
          mul_le_mul_of_nonneg_left hz_le (by norm_num)
      _ = _ := by ring
  have hpow := pow_le_pow_left₀ (div_pos hDb1_pos hDb_pos).le hcomb L
  rw [mul_pow] at hpow
  have hrpow :
      (((Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet B b hb : ℝ)) ^ ((1 : ℝ) / (L : ℝ))) ^ L =
      (Hex.GramSchmidt.Int.gramDet B a (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet B b hb : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hDa_pos hDb_pos).le,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  rwa [hrpow] at hpow

#print axioms dualNuInt_eq_gramDet_mul_gsoInv
#print axioms dualClearedNorm_eq_prod_mul_dualNormSq
#print axioms dual_svp_no_improve_ce96

end HermiteSVP.Bkz.DualSvp
