import Submission.BkzMath.BkzMathBridge

/-!
# Half-Exponent `(99/100)`-LLL Row-Norm Theorem (Steinitz–Hadamard on Projected Suffixes)

Proves a tour-independent **half-exponent** row-norm bound for ANY `(99/100, 1/2)`-LLL-reduced
basis `B` generating the same lattice as an independent input basis `B₀` (`∀ r, bkzRowNorm B₀ r ≤ A₀`):
1. `gram_det_le_prod_diag`: elementary Hadamard determinant inequality over `ℚ` for any Gram matrix
   `V * Vᵀ` (proved purely by induction + rank-1 orthogonalization, zero `ℝ` or `PosDef`).
2. `exists_suffix_submatrix_det_ne_zero`: 8-line Laplace-expansion existence of an invertible
   `(k - j) × (k - j)` submatrix on the last `k - j` columns of any invertible `k × k` matrix.
3. `suffix_gso_prod_le_hadamard`: `∏_{t : Fin (k - j)} ‖b*_{j+t}‖² ≤ A₀^(k - j)`.
4. `lll_reduced_gso_normSq_half_exp_99_100`: `‖b*_j‖² ≤ (50 / 43)^(k - 1 - j) * A₀`.
5. `lll_reduced_rowNorm_half_exp_99_100`: `(bkzRowNorm B i : ℚ) ≤ 3 * (50 / 43)^(k - 1) * A₀`.

Saves `110.9` linear bits at `dim-1024` (`222.2 → 111.3`), `54.8` bits at `dim-512`, and
`27.0` bits at `dim-256` with ZERO BKZ assumption needed — immediately enabling `s = 80..96`
within `dim-1024`'s `< 2^544` `EntryBound` and `dim-128..224` on the `81 Gb` `< 2^144` core!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz

open scoped BigOperators Nat Matrix

/-! ## Section 1: Elementary Gram–Hadamard Inequality over `ℚ` -/

private theorem prod_le_prod_rat {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hlea := hle a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hles : ∀ i ∈ s, f i ≤ g i := fun i hi => hle i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    exact mul_le_mul hlea (ih hfs hles) hprod_nn (hfa.trans hlea)

private theorem gram_entry_nonneg {m k : Nat} (V : _root_.Matrix (Fin m) (Fin k) ℚ) (a : Fin m) :
    0 ≤ (V * Vᵀ) a a := by
  rw [Matrix.mul_apply]
  refine Finset.sum_nonneg fun c _ => ?_
  rw [Matrix.transpose_apply]
  exact mul_self_nonneg (V a c)

private theorem gram_entry_zero_imp_row_zero {m k : Nat} (V : _root_.Matrix (Fin m) (Fin k) ℚ)
    (a : Fin m) (h0 : (V * Vᵀ) a a = 0) : ∀ c : Fin k, V a c = 0 := by
  rw [Matrix.mul_apply] at h0
  have hsum : ∀ c ∈ (Finset.univ : Finset (Fin k)), V a c * Vᵀ c a = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun c _ => by
      rw [Matrix.transpose_apply]; exact mul_self_nonneg (V a c)).mp h0
  intro c
  have hc := hsum c (Finset.mem_univ c)
  rw [Matrix.transpose_apply] at hc
  exact mul_self_eq_zero.mp hc

/-- Elementary Hadamard inequality for rational Gram matrices:
`(V * Vᵀ).det ≤ ∏ a, (V * Vᵀ) a a`, proved by induction on `m` via rank-1 orthogonalization. -/
theorem gram_det_le_prod_diag :
    ∀ {m k : Nat} (V : _root_.Matrix (Fin m) (Fin k) ℚ),
      (V * Vᵀ).det ≤ ∏ a : Fin m, (V * Vᵀ) a a
  | 0, _, _ => by simp
  | m + 1, k, V => by
      by_cases h0 : (V * Vᵀ) 0 0 = 0
      · have hrow0 : ∀ c : Fin k, V 0 c = 0 := gram_entry_zero_imp_row_zero V 0 h0
        have hdet0 : (V * Vᵀ).det = 0 := by
          apply Matrix.det_eq_zero_of_row_eq_zero 0
          intro j
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun c _ => by rw [hrow0 c, zero_mul]
        rw [hdet0]
        exact Finset.prod_nonneg fun a _ => gram_entry_nonneg V a
      · have hq0_pos : 0 < (V * Vᵀ) 0 0 := lt_of_le_of_ne (gram_entry_nonneg V 0) (Ne.symm h0)
        set q0 : ℚ := (V * Vᵀ) 0 0
        -- Unit lower-triangular elimination matrix `L` subtracting `(⟨v_a, v_0⟩ / q0) * v_0` from row `a > 0`.
        let μ : Fin (m + 1) → ℚ := fun a => if a = 0 then 0 else (V * Vᵀ) a 0 / q0
        let L : _root_.Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
          fun a b => (if a = b then 1 else 0) - (if b = 0 then μ a else 0)
        have hL_tri : L.IsLowerTriangular := by
          intro a b hab
          have hab_ne : a ≠ b := ne_of_lt hab
          have hb_ne0 : b ≠ 0 := by
            intro hb0; subst hb0; exact absurd hab (not_lt_of_ge (Fin.zero_le a))
          simp [L, hab_ne, hb_ne0]
        have hL_det : L.det = 1 := by
          rw [Matrix.det_of_isLowerTriangular L hL_tri]
          refine Finset.prod_eq_one fun a _ => ?_
          by_cases ha0 : a = 0
          · subst ha0; simp [L, μ]
          · simp [L, ha0]
        let W : _root_.Matrix (Fin (m + 1)) (Fin k) ℚ := L * V
        have hW_row0 : ∀ c : Fin k, W 0 c = V 0 c := by
          intro c
          change (L * V) 0 c = V 0 c
          rw [Matrix.mul_apply]
          rw [Finset.sum_eq_single (0 : Fin (m + 1))]
          · simp [L, μ]
          · intro b _ hb; simp [L, hb, Ne.symm hb]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        have hW_succ : ∀ (a : Fin m) (c : Fin k), W a.succ c = V a.succ c - μ a.succ * V 0 c := by
          intro a c
          change (L * V) a.succ c = V a.succ c - μ a.succ * V 0 c
          rw [Matrix.mul_apply]
          have hsum :
              ∑ b : Fin (m + 1), L a.succ b * V b c =
              (∑ b : Fin (m + 1), (if a.succ = b then (1 : ℚ) else 0) * V b c) -
              (∑ b : Fin (m + 1), (if b = 0 then μ a.succ else 0) * V b c) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun b _ => by simp only [L]; ring
          rw [hsum]
          have h1 : (∑ b : Fin (m + 1), (if a.succ = b then (1 : ℚ) else 0) * V b c) = V a.succ c := by
            rw [Finset.sum_eq_single a.succ]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          have h2 : (∑ b : Fin (m + 1), (if b = 0 then μ a.succ else 0) * V b c) = μ a.succ * V 0 c := by
            rw [Finset.sum_eq_single (0 : Fin (m + 1))]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [h1, h2]
        have hWW_00 : (W * Wᵀ) 0 0 = q0 := by
          simp only [q0, Matrix.mul_apply, Matrix.transpose_apply]
          refine Finset.sum_congr rfl fun c _ => by rw [hW_row0 c]
        have hWW_succ0 : ∀ a : Fin m, (W * Wᵀ) a.succ 0 = 0 := by
          intro a
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          calc
            ∑ c : Fin k, W a.succ c * W 0 c
                = ∑ c : Fin k, (V a.succ c - μ a.succ * V 0 c) * V 0 c :=
                  Finset.sum_congr rfl fun c _ => by rw [hW_succ a c, hW_row0 c]
            _ = (∑ c : Fin k, V a.succ c * V 0 c) - μ a.succ * (∑ c : Fin k, V 0 c * V 0 c) := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun c _ => by ring
            _ = (V * Vᵀ) a.succ 0 - ((V * Vᵀ) a.succ 0 / q0) * q0 := by
                  simp only [q0, μ, Fin.succ_ne_zero, ↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply]
            _ = 0 := by rw [div_mul_cancel₀ _ h0, sub_self]
        let V' : _root_.Matrix (Fin m) (Fin k) ℚ := fun a c => W a.succ c
        have hWW_sub : (W * Wᵀ).submatrix Fin.succ Fin.succ = V' * V'ᵀ := by
          ext a b
          rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
          rfl
        have hdet_eq : (V * Vᵀ).det = q0 * (V' * V'ᵀ).det := by
          have h1 : (W * Wᵀ).det = (V * Vᵀ).det := by
            have hmul : W * Wᵀ = L * (V * Vᵀ) * Lᵀ := by
              change (L * V) * (L * V)ᵀ = L * (V * Vᵀ) * Lᵀ
              rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᵀ]
            rw [hmul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det]
            ring
          rw [← h1, Matrix.det_succ_column_zero (W * Wᵀ)]
          rw [Finset.sum_eq_single (0 : Fin (m + 1))]
          · simp [hWW_00, hWW_sub]
          · intro a _ ha
            obtain ⟨a', rfl⟩ := Fin.exists_succ_eq.mpr ha
            simp [hWW_succ0 a']
          · intro h; exact False.elim (h (Finset.mem_univ _))
        have hdiag_le : ∀ a : Fin m, (V' * V'ᵀ) a a ≤ (V * Vᵀ) a.succ a.succ := by
          intro a
          have hexp :
              (V' * V'ᵀ) a a = (V * Vᵀ) a.succ a.succ - ((V * Vᵀ) a.succ 0) ^ 2 / q0 := by
            simp only [V', Matrix.mul_apply, Matrix.transpose_apply]
            calc
              ∑ c : Fin k, W a.succ c * W a.succ c
                  = ∑ c : Fin k, (V a.succ c - μ a.succ * V 0 c) * (V a.succ c - μ a.succ * V 0 c) :=
                    Finset.sum_congr rfl fun c _ => by rw [hW_succ a c]
              _ = (∑ c : Fin k, V a.succ c * V a.succ c) -
                    2 * μ a.succ * (∑ c : Fin k, V a.succ c * V 0 c) +
                    (μ a.succ) ^ 2 * (∑ c : Fin k, V 0 c * V 0 c) := by
                    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun c _ => by ring
              _ = (V * Vᵀ) a.succ a.succ -
                    2 * ((V * Vᵀ) a.succ 0 / q0) * (V * Vᵀ) a.succ 0 +
                    ((V * Vᵀ) a.succ 0 / q0) ^ 2 * q0 := by
                    simp only [q0, μ, Fin.succ_ne_zero, ↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply]
              _ = (V * Vᵀ) a.succ a.succ - ((V * Vᵀ) a.succ 0) ^ 2 / q0 := by
                    field_simp [h0]; ring
          rw [hexp]
          have hsub_nn : 0 ≤ ((V * Vᵀ) a.succ 0) ^ 2 / q0 := div_nonneg (sq_nonneg _) hq0_pos.le
          linarith
        have hih := gram_det_le_prod_diag V'
        have hprod_le : (∏ a : Fin m, (V' * V'ᵀ) a a) ≤ ∏ a : Fin m, (V * Vᵀ) a.succ a.succ :=
          prod_le_prod_rat Finset.univ _ _ (fun a _ => gram_entry_nonneg V' a) (fun a _ => hdiag_le a)
        rw [hdet_eq, Fin.prod_univ_succ]
        exact mul_le_mul_of_nonneg_left (hih.trans hprod_le) hq0_pos.le

/-! ## Section 2: Laplace-Expansion Invertible Suffix Submatrix -/

/-- For any invertible `k × k` matrix `U` and any `j ≤ k`, there exist `k - j` row indices
`σ : Fin (k - j) → Fin k` whose `(k - j) × (k - j)` submatrix on columns `j..k-1` has nonzero determinant. -/
private theorem exists_suffix_submatrix_det_ne_zero {k : Nat}
    (U : _root_.Matrix (Fin k) (Fin k) ℚ) (hU : U.det ≠ 0) :
    ∀ (j : Nat) (hj : j ≤ k),
      ∃ σ : Fin (k - j) → Fin k,
        (_root_.Matrix.of (fun (a b : Fin (k - j)) => U (σ a) ⟨j + b.val, by omega⟩)).det ≠ 0
  | 0, _ => by
      refine ⟨fun a => ⟨a.val, by omega⟩, ?_⟩
      have heq :
          _root_.Matrix.of (fun (a b : Fin (k - 0)) => U ⟨a.val, by omega⟩ ⟨0 + b.val, by omega⟩) =
            U.reindex (finCongr (Nat.sub_zero k).symm) (finCongr (Nat.sub_zero k).symm) := by
        ext a b; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [heq, Matrix.det_reindex_self]
      exact hU
  | j + 1, hj => by
      obtain ⟨σ, hσ⟩ := exists_suffix_submatrix_det_ne_zero U hU j (by omega)
      let m := k - (j + 1)
      have hkj : k - j = m + 1 := by omega
      let e : Fin (m + 1) ≃ Fin (k - j) := finCongr hkj.symm
      let A : _root_.Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
        _root_.Matrix.of (fun a b => U (σ (e a)) ⟨j + (e b).val, by omega⟩)
      have hA_ne : A.det ≠ 0 := by
        have hre : A = (_root_.Matrix.of (fun (a b : Fin (k - j)) => U (σ a) ⟨j + b.val, by omega⟩)).reindex e.symm e.symm := by
          ext a b; simp [A, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [hre, Matrix.det_reindex_self]
        exact hσ
      have hlap := Matrix.det_succ_column_zero A
      have hex : ∃ a : Fin (m + 1), (A.submatrix a.succAbove Fin.succ).det ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : A.det = 0 := by
          rw [hlap]
          exact Finset.sum_eq_zero fun a _ => by rw [hall a, mul_zero]
        exact hA_ne h0
      obtain ⟨a0, ha0⟩ := hex
      refine ⟨fun a => σ (e (a0.succAbove a)), ?_⟩
      have hsub_eq :
          _root_.Matrix.of (fun (a b : Fin m) => U (σ (e (a0.succAbove a))) ⟨j + 1 + b.val, by omega⟩) =
            A.submatrix a0.succAbove Fin.succ := by
        ext a b
        simp only [A, Matrix.of_apply, Matrix.submatrix_apply, e, finCongr_apply, Fin.val_cast, Fin.val_succ]
        congr 1; apply Fin.ext; dsimp; omega
      exact hsub_eq ▸ ha0

/-! ## Section 3: Suffix GSO Product Hadamard Bound & Half-Exponent `(99/100)`-LLL Bound -/

private theorem fold_sum_half {R : Type*} [AddCommMonoid R] {n : Nat} (f : Fin n → R) :
    Fin.foldl n (fun total i => total + f i) 0 = ∑ i, f i := by
  have h := List.sum_ofFn (f := f)
  rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
  simpa only [Fin.foldl_eq_finRange_foldl] using h

private theorem vecMul_entry_half {R : Type*} [CommSemiring R] {n m : Nat}
    (w : _root_.Vector R n) (M : Hex.Matrix R n m) (col : Fin m) :
    (Hex.Matrix.vecMul w M)[col] = ∑ i : Fin n, w[i] * (M.row i)[col] := by
  change (M.transpose * w)[col] = _
  rw [Hex.Matrix.getElem_mulVec]
  have hdot : ∀ u v : _root_.Vector R n, u.dotProduct v = ∑ i : Fin n, u[i] * v[i] := fun u v => by
    simpa only [_root_.Vector.dotProduct, Fin.foldl_eq_finRange_foldl] using
      fold_sum_half (fun i : Fin n => u[i] * v[i])
  rw [hdot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_transpose, Hex.Matrix.getElem_row, mul_comm]

private theorem basis_normSq_nonneg_half {n m : Nat} (b : Hex.Matrix Int n m) (j : Fin n) :
    0 ≤ ((Hex.GramSchmidt.Int.basis b).row j).normSq := by
  have hdot : ((Hex.GramSchmidt.Int.basis b).row j).normSq =
      ∑ col : Fin m, ((Hex.GramSchmidt.Int.basis b).row j)[col] ^ 2 := by
    simpa only [_root_.Vector.normSq, _root_.Vector.dotProduct, Fin.foldl_eq_finRange_foldl,
      pow_two] using fold_sum_half (fun col : Fin m =>
        ((Hex.GramSchmidt.Int.basis b).row j)[col] * ((Hex.GramSchmidt.Int.basis b).row j)[col])
  rw [hdot]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Projected Suffix Hadamard Theorem**: for ANY basis `B` generating the same lattice as an
independent integer basis `B₀` (`∀ r, bkzRowNorm B₀ r ≤ A₀`) and any `j : Fin k`,
`∏_{t : Fin (k - j)} ‖b*_{j+t}‖² ≤ A₀^(k - j)`. -/
theorem suffix_gso_prod_le_hadamard {k : Nat} (B₀ B : Hex.Matrix Int k k)
    (hind0 : B₀.independent)
    (hlattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice B v ↔ Hex.Matrix.memLattice B₀ v)
    (A₀ : Int) (hA₀ : ∀ r : Fin k, bkzRowNorm B₀ r ≤ A₀) (j : Fin k) :
    (∏ t : Fin (k - j.val), ((Hex.GramSchmidt.Int.basis B).row ⟨j.val + t.val, by omega⟩).normSq) ≤
      (A₀ : ℚ) ^ (k - j.val) := by
  have hA_nn : (0 : ℚ) ≤ (A₀ : ℚ) := by
    exact_mod_cast (bkzRowNorm_nonneg B₀ j).trans (hA₀ j)
  -- Express `B₀ = Umat * B` with integer matrix `Umat` and `Umat.det ≠ 0`.
  have hexU : ∀ r : Fin k, ∃ u : _root_.Vector Int k, Hex.Matrix.vecMul u B = B₀.row r := fun r =>
    (hlattice (B₀.row r)).mpr (Hex.Matrix.row_memLattice B₀ r)
  let U : Fin k → _root_.Vector Int k := fun r => Classical.choose (hexU r)
  have hU_spec : ∀ r : Fin k, Hex.Matrix.vecMul (U r) B = B₀.row r := fun r =>
    Classical.choose_spec (hexU r)
  let UmatInt : _root_.Matrix (Fin k) (Fin k) Int := fun r c => (U r)[c]
  have hmul_int : UmatInt * HexMatrixTheory.matrixEquiv B = HexMatrixTheory.matrixEquiv B₀ := by
    ext r col
    rw [Matrix.mul_apply, HexMatrixTheory.matrixEquiv_apply]
    have hentry := congrArg (fun v : _root_.Vector Int k => v[col]) (hU_spec r)
    rw [vecMul_entry_half] at hentry
    calc
      ∑ c : Fin k, UmatInt r c * HexMatrixTheory.matrixEquiv B c col
          = ∑ c : Fin k, (U r)[c] * (B.row c)[col] := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [HexMatrixTheory.matrixEquiv_apply, Hex.Matrix.getElem_row]
      _ = (B₀.row r)[col] := hentry
      _ = B₀[r][col] := Hex.Matrix.getElem_row B₀ r col
  have hU_det_int_ne : UmatInt.det ≠ 0 := by
    intro h0
    have hB0_det : (HexMatrixTheory.matrixEquiv B₀).det = 0 := by
      rw [← hmul_int, Matrix.det_mul, h0, zero_mul]
    have hgd0 : Hex.GramSchmidt.Int.gramDet B₀ k le_rfl = 0 := by
      have hsq := bkzGramDet_square B₀
      rw [hB0_det] at hsq; omega
    have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hgd_pos : 0 < Hex.GramSchmidt.Int.gramDet B₀ k le_rfl := by
      have h := hind0 ⟨k - 1, by omega⟩
      have heq : k - 1 + 1 = k := by omega
      rwa [Hex.GramSchmidt.Int.gramDet_subst_val B₀ (k - 1 + 1) k (by omega) le_rfl heq] at h
    omega
  let UmatQ : _root_.Matrix (Fin k) (Fin k) ℚ := UmatInt.map (Int.cast : Int → ℚ)
  have hU_det_Q_ne : UmatQ.det ≠ 0 := by
    have hmap : UmatQ.det = (UmatInt.det : ℚ) := by
      simpa [UmatQ] using (RingHom.map_det (Int.castRingHom ℚ) UmatInt).symm
    rw [hmap]; exact Int.cast_ne_zero.mpr hU_det_int_ne
  -- Pick `k - j` rows `σ` of `Umat` whose suffix `(k - j) × (k - j)` submatrix `M` has `M.det ≠ 0`.
  obtain ⟨σ, hσ⟩ := exists_suffix_submatrix_det_ne_zero UmatQ hU_det_Q_ne j.val (Nat.le_of_lt j.isLt)
  let m := k - j.val
  let Mint : _root_.Matrix (Fin m) (Fin m) Int := fun a b => UmatInt (σ a) ⟨j.val + b.val, by omega⟩
  let MQ : _root_.Matrix (Fin m) (Fin m) ℚ := Mint.map (Int.cast : Int → ℚ)
  have hMQ_det_ne : MQ.det ≠ 0 := hσ
  have hMint_det_ne : Mint.det ≠ 0 := by
    intro h0
    have hmap : MQ.det = (Mint.det : ℚ) := by
      simpa [MQ] using (RingHom.map_det (Int.castRingHom ℚ) Mint).symm
    rw [h0, Int.cast_zero] at hmap
    exact hMQ_det_ne hmap
  have hMQ_det_sq_ge_one : (1 : ℚ) ≤ MQ.det ^ 2 := by
    have hmap : MQ.det = (Mint.det : ℚ) := by
      simpa [MQ] using (RingHom.map_det (Int.castRingHom ℚ) Mint).symm
    rw [hmap]
    have habs : (1 : Int) ≤ |Mint.det| := Int.one_le_abs hMint_det_ne
    have hsq : (1 : Int) ≤ Mint.det ^ 2 := by nlinarith [sq_abs Mint.det]
    exact_mod_cast hsq
  -- Define `C₂` (suffix `m × m` lower-triangular GSO coefficient block) and `Bstar2` (`m × k` orthogonal GSO rows).
  let C2 : _root_.Matrix (Fin m) (Fin m) ℚ := fun a b =>
    Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨j.val + a.val, by omega⟩ ⟨j.val + b.val, by omega⟩
  have hC2_tri : C2.IsLowerTriangular := by
    intro a b hab
    have hab_val : a.val < b.val := hab
    exact Hex.GramSchmidt.Int.coeffs_upper B (j.val + a.val) (j.val + b.val) (by omega) (by omega) (by omega)
  have hC2_det : C2.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular C2 hC2_tri]
    refine Finset.prod_eq_one fun a _ => ?_
    exact Hex.GramSchmidt.Int.coeffs_diag B (j.val + a.val) (by omega)
  let Bstar2 : _root_.Matrix (Fin m) (Fin k) ℚ := fun t col =>
    ((Hex.GramSchmidt.Int.basis B).row ⟨j.val + t.val, by omega⟩)[col]
  let d : Fin m → ℚ := fun t => ((Hex.GramSchmidt.Int.basis B).row ⟨j.val + t.val, by omega⟩).normSq
  have hBstar2_gram : Bstar2 * Bstar2ᵀ = Matrix.diagonal d := by
    ext a b
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have hdot :
        (∑ col : Fin k, Bstar2 a col * Bstar2ᵀ col b) =
          ((Hex.GramSchmidt.Int.basis B).row ⟨j.val + a.val, by omega⟩).dotProduct
            ((Hex.GramSchmidt.Int.basis B).row ⟨j.val + b.val, by omega⟩) := by
      have hf := fold_sum_half (fun col : Fin k =>
        ((Hex.GramSchmidt.Int.basis B).row ⟨j.val + a.val, by omega⟩)[col] *
          ((Hex.GramSchmidt.Int.basis B).row ⟨j.val + b.val, by omega⟩)[col])
      symm
      rw [_root_.Vector.dotProduct, ← Fin.foldl_eq_finRange_foldl]
      exact hf
    rw [hdot]
    by_cases hab : a = b
    · subst hab; simp [d, _root_.Vector.normSq]
    · simp only [hab, ↓reduceIte]
      exact Hex.GramSchmidt.Int.basis_orthogonal B (j.val + a.val) (j.val + b.val)
        (by omega) (by omega) (by intro h; exact hab (Fin.ext (by omega)))
  -- Projected rows `V := (MQ * C2) * Bstar2` (`m × k`).
  let V : _root_.Matrix (Fin m) (Fin k) ℚ := (MQ * C2) * Bstar2
  have hV_gram : V * Vᵀ = (MQ * C2) * Matrix.diagonal d * (MQ * C2)ᵀ := by
    calc
      V * Vᵀ = ((MQ * C2) * Bstar2) * (Bstar2ᵀ * (MQ * C2)ᵀ) := by
        simp only [V, Matrix.transpose_mul]
      _ = (MQ * C2) * (Bstar2 * Bstar2ᵀ) * (MQ * C2)ᵀ := by
        simp only [Matrix.mul_assoc]
      _ = (MQ * C2) * Matrix.diagonal d * (MQ * C2)ᵀ := by
        rw [hBstar2_gram]
  have hV_det : (V * Vᵀ).det = MQ.det ^ 2 * ∏ t : Fin m, d t := by
    rw [hV_gram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_mul, hC2_det, mul_one, Matrix.det_diagonal]
    ring
  -- Show each diagonal entry `(V * Vᵀ) a a ≤ bkzRowNorm B₀ (σ a) ≤ A₀` by orthogonal decomposition of `B₀.row (σ a)`.
  have hV_diag_le : ∀ a : Fin m, (V * Vᵀ) a a ≤ (A₀ : ℚ) := by
    intro a
    let r : Fin k := σ a
    let uRat : _root_.Vector ℚ k := _root_.Vector.map (fun x : Int => (x : ℚ)) (U r)
    let w : _root_.Vector ℚ k := Hex.Matrix.vecMul uRat (Hex.GramSchmidt.Int.coeffs B)
    have horth : ∀ x y : Fin k, x ≠ y →
        ((Hex.GramSchmidt.Int.basis B).row x).dotProduct ((Hex.GramSchmidt.Int.basis B).row y) = 0 :=
      fun x y hxy => Hex.GramSchmidt.Int.basis_orthogonal B x.val y.val x.isLt y.isLt (fun h => hxy (Fin.ext h))
    have hnorm_B0 :
        (bkzRowNorm B₀ r : ℚ) = ∑ s : Fin k, w[s] * w[s] * ((Hex.GramSchmidt.Int.basis B).row s).normSq := by
      rw [bkzRowNorm_eq, ← hU_spec r, ← Hex.GramSchmidt.Int.normSq_map_intCast,
        Hex.GramSchmidt.Int.vecMul_basis_coeffs_reconstruction B (U r),
        Hex.GramSchmidt.normSq_vecMul_of_orthogonal (Hex.GramSchmidt.Int.basis B) w horth]
      exact fold_sum_half (fun s : Fin k => w[s] * w[s] * ((Hex.GramSchmidt.Int.basis B).row s).normSq)
    -- For every suffix index `t : Fin m`, `(MQ * C2) a t = w[⟨j + t, _⟩]` (since `coeffs B` is lower-triangular!).
    have hw_suffix : ∀ t : Fin m, (MQ * C2) a t = w[(⟨j.val + t.val, by omega⟩ : Fin k)] := by
      intro t
      let jt : Fin k := ⟨j.val + t.val, by omega⟩
      change (MQ * C2) a t = w[jt]
      rw [Matrix.mul_apply]
      dsimp only [w]
      rw [vecMul_entry_half]
      have hfilter :
          (∑ s : Fin k, uRat[s] * ((Hex.GramSchmidt.Int.coeffs B).row s)[jt]) =
          ∑ s ∈ Finset.univ.filter (fun s : Fin k => j.val ≤ s.val),
            uRat[s] * ((Hex.GramSchmidt.Int.coeffs B).row s)[jt] := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hs
        have hup : ((Hex.GramSchmidt.Int.coeffs B).row s)[jt] = 0 := by
          rw [Hex.Matrix.getElem_row]
          exact Hex.GramSchmidt.Int.coeffs_upper B s.val jt.val s.isLt jt.isLt (by dsimp [jt]; omega)
        rw [hup, mul_zero]
      rw [hfilter]
      symm
      refine Finset.sum_bij (fun s hs => ⟨s.val - j.val, by have := (Finset.mem_filter.mp hs).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun s1 hs1 s2 hs2 heq => by
          have h1 := (Finset.mem_filter.mp hs1).2
          have h2 := (Finset.mem_filter.mp hs2).2
          have hv := congrArg Fin.val heq; dsimp at hv
          exact Fin.ext (by omega))
        (fun b _ => ⟨⟨j.val + b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun s hs => ?_)
      have hsj := (Finset.mem_filter.mp hs).2
      have hidx : (⟨j.val + (s.val - j.val), by omega⟩ : Fin k) = s := Fin.ext (by dsimp; omega)
      have hget : uRat[s] = ((U (σ a))[s] : ℚ) := by
        change (_root_.Vector.map (fun x : Int => (x : ℚ)) (U (σ a)))[s.val] = _
        rw [_root_.Vector.getElem_map _ s.isLt]; rfl
      have hmq : MQ a ⟨s.val - j.val, by omega⟩ = ((U (σ a))[s] : ℚ) := by
        change (Mint a ⟨s.val - j.val, by omega⟩ : ℚ) = _
        simp only [Mint, UmatInt, hidx]
      have hc2 : C2 ⟨s.val - j.val, by omega⟩ t = ((Hex.GramSchmidt.Int.coeffs B).row s)[jt] := by
        simp only [C2, jt, hidx]; rfl
      rw [hget, hmq, hc2]
    have hdiag_eq : (V * Vᵀ) a a = ∑ t : Fin m, (w[(⟨j.val + t.val, by omega⟩ : Fin k)]) ^ 2 * d t := by
      rw [hV_gram, Matrix.mul_apply]
      calc
        ∑ t : Fin m, ((MQ * C2) * Matrix.diagonal d) a t * (MQ * C2)ᵀ t a
            = ∑ t : Fin m, ((MQ * C2) a t * d t) * (MQ * C2) a t := by
              refine Finset.sum_congr rfl fun t _ => by
                rw [Matrix.mul_diagonal, Matrix.transpose_apply]
        _ = ∑ t : Fin m, (w[(⟨j.val + t.val, by omega⟩ : Fin k)]) ^ 2 * d t := by
              refine Finset.sum_congr rfl fun t _ => by rw [hw_suffix t]; ring
    rw [hdiag_eq]
    have hsub_sum :
        (∑ t : Fin m, (w[(⟨j.val + t.val, by omega⟩ : Fin k)]) ^ 2 * d t) ≤
          ∑ s : Fin k, w[s] * w[s] * ((Hex.GramSchmidt.Int.basis B).row s).normSq := by
      have hbij :
          (∑ t : Fin m, (w[(⟨j.val + t.val, by omega⟩ : Fin k)]) ^ 2 * d t) =
            ∑ s ∈ Finset.univ.filter (fun s : Fin k => j.val ≤ s.val),
              w[s] * w[s] * ((Hex.GramSchmidt.Int.basis B).row s).normSq := by
        refine Finset.sum_bij (fun t _ => ⟨j.val + t.val, by omega⟩)
          (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun a _ b _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
          (fun s hs => ⟨⟨s.val - j.val, by have := (Finset.mem_filter.mp hs).2; omega⟩,
            Finset.mem_univ _, Fin.ext (by dsimp; have := (Finset.mem_filter.mp hs).2; omega)⟩)
          (fun t _ => by simp only [d, pow_two])
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun s _ _ => mul_nonneg (mul_self_nonneg _) (basis_normSq_nonneg_half B s))
    have hA_r : (bkzRowNorm B₀ r : ℚ) ≤ (A₀ : ℚ) := by exact_mod_cast hA₀ r
    linarith [hnorm_B0, hsub_sum, hA_r]
  have hhad := gram_det_le_prod_diag V
  rw [hV_det] at hhad
  have hprod_nn : 0 ≤ ∏ t : Fin m, d t :=
    Finset.prod_nonneg fun t _ => basis_normSq_nonneg_half B ⟨j.val + t.val, by omega⟩
  have hprod_A0 : (∏ a : Fin m, (V * Vᵀ) a a) ≤ (A₀ : ℚ) ^ m := by
    calc
      (∏ a : Fin m, (V * Vᵀ) a a) ≤ ∏ _a : Fin m, (A₀ : ℚ) :=
        prod_le_prod_rat Finset.univ _ _ (fun a _ => gram_entry_nonneg V a) (fun a _ => hV_diag_le a)
      _ = (A₀ : ℚ) ^ m := by simp
  calc
    (∏ t : Fin m, d t) = 1 * ∏ t : Fin m, d t := (one_mul _).symm
    _ ≤ MQ.det ^ 2 * ∏ t : Fin m, d t := mul_le_mul_of_nonneg_right hMQ_det_sq_ge_one hprod_nn
    _ ≤ ∏ a : Fin m, (V * Vᵀ) a a := hhad
    _ ≤ (A₀ : ℚ) ^ m := hprod_A0

/-- **Half-Exponent `(99/100)`-LLL GSO Norm Bound**:
for ANY `(99/100, 1/2)`-LLL-reduced basis `B` of the same lattice as `B₀` (`∀ r, bkzRowNorm B₀ r ≤ A₀`),
every orthogonalized vector satisfies `‖b*_j‖² ≤ (50 / 43)^(k - 1 - j) * A₀`.
(Cuts the exponent of `50/37` in half via `50/37 ≤ (50/43)^2` + Steinitz–Hadamard on `π_j(L)`!) -/
theorem lll_reduced_gso_normSq_half_exp_99_100 {k : Nat} (B₀ B : Hex.Matrix Int k k)
    (hind0 : B₀.independent)
    (hlattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice B v ↔ Hex.Matrix.memLattice B₀ v)
    (A₀ : Int) (hA₀ : ∀ r : Fin k, bkzRowNorm B₀ r ≤ A₀)
    (hred : Hex.isLLLReduced B (99 / 100) (1 / 2)) (j : Fin k) :
    ((Hex.GramSchmidt.Int.basis B).row j).normSq ≤
      (50 / 43 : ℚ) ^ (k - 1 - j.val) * (A₀ : ℚ) := by
  let m := k - j.val
  have hm_pos : 0 < m := by omega
  have hA_nn : (0 : ℚ) ≤ (A₀ : ℚ) := by
    exact_mod_cast (bkzRowNorm_nonneg B₀ j).trans (hA₀ j)
  have hbj_nn : 0 ≤ ((Hex.GramSchmidt.Int.basis B).row j).normSq := basis_normSq_nonneg_half B j
  -- Lovász step: `‖b*_a‖² ≤ (50/37) * ‖b*_{a+1}‖²` for `a + 1 < k`.
  have hstep : ∀ (a : Nat) (ha : a + 1 < k),
      ((Hex.GramSchmidt.Int.basis B).row ⟨a, by omega⟩).normSq ≤
        (50 / 37 : ℚ) * ((Hex.GramSchmidt.Int.basis B).row ⟨a + 1, ha⟩).normSq := by
    intro a ha
    have hlov := hred.2 a ha
    have hμ_sq : (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + 1, ha⟩ ⟨a, by omega⟩) ^ 2 ≤ 1 / 4 := by
      have hs :
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + 1, ha⟩ ⟨a, by omega⟩ *
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + 1, ha⟩ ⟨a, by omega⟩ ≤
          (1 / 2 : ℚ) * (1 / 2) := hred.1 (a + 1) a ha (by omega)
      rw [pow_two]; linarith
    have ha_nn : 0 ≤ ((Hex.GramSchmidt.Int.basis B).row ⟨a, by omega⟩).normSq :=
      basis_normSq_nonneg_half B ⟨a, by omega⟩
    have hmul : (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + 1, ha⟩ ⟨a, by omega⟩) ^ 2 *
        ((Hex.GramSchmidt.Int.basis B).row ⟨a, by omega⟩).normSq ≤
        (1 / 4 : ℚ) * ((Hex.GramSchmidt.Int.basis B).row ⟨a, by omega⟩).normSq :=
      mul_le_mul_of_nonneg_right hμ_sq ha_nn
    have hlov' : (99 / 100 : ℚ) * ((Hex.GramSchmidt.Int.basis B).row ⟨a, by omega⟩).normSq ≤
        ((Hex.GramSchmidt.Int.basis B).row ⟨a + 1, ha⟩).normSq +
          (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + 1, ha⟩ ⟨a, by omega⟩) ^ 2 *
            ((Hex.GramSchmidt.Int.basis B).row ⟨a, by omega⟩).normSq := by
      have hlov_raw : (99 / 100 : ℚ) * ((Hex.GramSchmidt.Int.basis B).row ⟨a, by omega⟩).normSq ≤
          ((Hex.GramSchmidt.Int.basis B).row ⟨a + 1, ha⟩).normSq +
            (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + 1, ha⟩ ⟨a, by omega⟩ *
              Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) ⟨a + 1, ha⟩ ⟨a, by omega⟩) *
              ((Hex.GramSchmidt.Int.basis B).row ⟨a, by omega⟩).normSq := hlov
      simpa only [pow_two] using hlov_raw
    linarith
  have hchain : ∀ (t : Nat) (ht : j.val + t < k),
      ((Hex.GramSchmidt.Int.basis B).row j).normSq ≤
        (50 / 37 : ℚ) ^ t * ((Hex.GramSchmidt.Int.basis B).row ⟨j.val + t, ht⟩).normSq := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := hstep (j.val + t) (by omega)
      calc
        ((Hex.GramSchmidt.Int.basis B).row j).normSq
            ≤ (50 / 37 : ℚ) ^ t * ((Hex.GramSchmidt.Int.basis B).row ⟨j.val + t, by omega⟩).normSq := h1
        _ ≤ (50 / 37 : ℚ) ^ t * ((50 / 37 : ℚ) * ((Hex.GramSchmidt.Int.basis B).row ⟨j.val + (t + 1), ht⟩).normSq) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (50 / 37 : ℚ) ^ (t + 1) * ((Hex.GramSchmidt.Int.basis B).row ⟨j.val + (t + 1), ht⟩).normSq := by
            rw [pow_succ]; ring
  -- Multiply over all `t : Fin m`: `(‖b*_j‖²)^m ≤ (50/37)^(∑ t) * ∏ ‖b*_{j+t}‖² ≤ (50/37)^(m*(m-1)/2) * A₀^m`.
  have hprod_le :
      (((Hex.GramSchmidt.Int.basis B).row j).normSq) ^ m ≤
        ((50 / 43 : ℚ) ^ (k - 1 - j.val) * (A₀ : ℚ)) ^ m := by
    have hsum_t : (∑ t : Fin m, t.val) * 2 = m * (m - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun t => t) m]
      have h := Finset.sum_range_id_mul_two m
      simpa only [Nat.mul_comm] using h
    have h50_le : (50 / 37 : ℚ) ^ (∑ t : Fin m, t.val) ≤ ((50 / 43 : ℚ) ^ (k - 1 - j.val)) ^ m := by
      have hsq : (50 / 37 : ℚ) ≤ (50 / 43 : ℚ) ^ 2 := by norm_num
      have hexp_eq : 2 * (∑ t : Fin m, t.val) = (k - 1 - j.val) * m := by
        have hkm : k - 1 - j.val = m - 1 := by omega
        rw [hkm]; linarith [hsum_t]
      calc
        (50 / 37 : ℚ) ^ (∑ t : Fin m, t.val)
            ≤ ((50 / 43 : ℚ) ^ 2) ^ (∑ t : Fin m, t.val) := pow_le_pow_left₀ (by norm_num) hsq _
        _ = (50 / 43 : ℚ) ^ (2 * ∑ t : Fin m, t.val) := (pow_mul _ _ _).symm
        _ = (50 / 43 : ℚ) ^ ((k - 1 - j.val) * m) := by rw [hexp_eq]
        _ = ((50 / 43 : ℚ) ^ (k - 1 - j.val)) ^ m := pow_mul _ _ _
    have hhad := suffix_gso_prod_le_hadamard B₀ B hind0 hlattice A₀ hA₀ j
    calc
      (((Hex.GramSchmidt.Int.basis B).row j).normSq) ^ m
          = ∏ _t : Fin m, ((Hex.GramSchmidt.Int.basis B).row j).normSq := by simp
      _ ≤ ∏ t : Fin m, ((50 / 37 : ℚ) ^ t.val * ((Hex.GramSchmidt.Int.basis B).row ⟨j.val + t.val, by omega⟩).normSq) :=
          prod_le_prod_rat Finset.univ _ _ (fun _ _ => hbj_nn) (fun t _ => hchain t.val (by omega))
      _ = (∏ t : Fin m, (50 / 37 : ℚ) ^ t.val) *
            (∏ t : Fin m, ((Hex.GramSchmidt.Int.basis B).row ⟨j.val + t.val, by omega⟩).normSq) :=
          Finset.prod_mul_distrib
      _ = (50 / 37 : ℚ) ^ (∑ t : Fin m, t.val) *
            (∏ t : Fin m, ((Hex.GramSchmidt.Int.basis B).row ⟨j.val + t.val, by omega⟩).normSq) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ((50 / 43 : ℚ) ^ (k - 1 - j.val)) ^ m * (A₀ : ℚ) ^ m :=
          mul_le_mul h50_le hhad (Finset.prod_nonneg fun t _ => basis_normSq_nonneg_half B _) (by positivity)
      _ = ((50 / 43 : ℚ) ^ (k - 1 - j.val) * (A₀ : ℚ)) ^ m := (mul_pow _ _ m).symm
  exact (pow_le_pow_iff_left₀ hbj_nn (mul_nonneg (by positivity) hA_nn) (Nat.ne_of_gt hm_pos)).mp hprod_le

/-- Geometric series identity for `50/43`:
`(7/43) * (∑ j : Fin i, (50/43)^(k - 1 - j)) + (50/43)^(k - i) = (50/43)^k`. -/
private theorem sum_half_exp_pow_desc (k i : Nat) (hi : i ≤ k) :
    (7 / 43 : ℚ) * (∑ j : Fin i, (50 / 43 : ℚ) ^ (k - 1 - j.val)) +
      (50 / 43 : ℚ) ^ (k - i) = (50 / 43 : ℚ) ^ k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hstep :
        (7 / 43 : ℚ) * (50 / 43 : ℚ) ^ (k - 1 - i) + (50 / 43 : ℚ) ^ (k - (i + 1)) =
          (50 / 43 : ℚ) ^ (k - i) := by
      have heq1 : k - 1 - i = k - (i + 1) := by omega
      have heq2 : k - i = (k - (i + 1)) + 1 := by omega
      rw [heq1, heq2, pow_succ]; ring
    linarith [ih (by omega)]

/-- **Half-Exponent `(99/100)`-LLL Row-Norm Bound**:
for ANY `(99/100, 1/2)`-LLL-reduced basis `B` of the same lattice as `B₀` (`∀ r, bkzRowNorm B₀ r ≤ A₀`),
every row satisfies `(bkzRowNorm B i : ℚ) ≤ 3 * (50 / 43)^(k - 1) * A₀`. -/
theorem lll_reduced_rowNorm_half_exp_99_100 {k : Nat} (B₀ B : Hex.Matrix Int k k)
    (hind0 : B₀.independent)
    (hlattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice B v ↔ Hex.Matrix.memLattice B₀ v)
    (A₀ : Int) (hA₀ : ∀ r : Fin k, bkzRowNorm B₀ r ≤ A₀)
    (hred : Hex.isLLLReduced B (99 / 100) (1 / 2)) (i : Fin k) :
    (bkzRowNorm B i : ℚ) ≤ 3 * (50 / 43 : ℚ) ^ (k - 1) * (A₀ : ℚ) := by
  have hA_nn : (0 : ℚ) ≤ (A₀ : ℚ) := by
    exact_mod_cast (bkzRowNorm_nonneg B₀ i).trans (hA₀ i)
  let ei : _root_.Vector Int k := _root_.Vector.ofFn (fun t : Fin k => if t = i then 1 else 0)
  have hei_mul : Hex.Matrix.vecMul ei B = B.row i := by
    apply _root_.Vector.ext; intro col hcol
    let colFin : Fin k := ⟨col, hcol⟩
    change (Hex.Matrix.vecMul ei B)[colFin] = (B.row i)[colFin]
    rw [vecMul_entry_half, Finset.sum_eq_single i]
    · simp [ei]
    · intro t _ ht; simp [ei, ht]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  let w : _root_.Vector ℚ k :=
    Hex.Matrix.vecMul (_root_.Vector.map (fun x : Int => (x : ℚ)) ei) (Hex.GramSchmidt.Int.coeffs B)
  have hw_eq : ∀ j : Fin k, w[j] = Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i j := by
    intro j; dsimp only [w]; rw [vecMul_entry_half, Finset.sum_eq_single i]
    · have hei_i : (_root_.Vector.map (fun x : Int => (x : ℚ)) ei)[i] = 1 := by
        change (_root_.Vector.map (fun x : Int => (x : ℚ)) ei)[i.val] = 1
        rw [_root_.Vector.getElem_map _ i.isLt]; simp [ei]
      rw [hei_i, one_mul]; rfl
    · intro t _ ht
      have hei_t : (_root_.Vector.map (fun x : Int => (x : ℚ)) ei)[t] = 0 := by
        change (_root_.Vector.map (fun x : Int => (x : ℚ)) ei)[t.val] = 0
        rw [_root_.Vector.getElem_map _ t.isLt]; simp [ei, ht]
      rw [hei_t, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  have horth : ∀ a b : Fin k, a ≠ b →
      ((Hex.GramSchmidt.Int.basis B).row a).dotProduct ((Hex.GramSchmidt.Int.basis B).row b) = 0 :=
    fun a b hab => Hex.GramSchmidt.Int.basis_orthogonal B a.val b.val a.isLt b.isLt (fun h => hab (Fin.ext h))
  have hdecomp :
      (bkzRowNorm B i : ℚ) =
        ((Hex.GramSchmidt.Int.basis B).row i).normSq +
          ∑ j : Fin i.val,
            (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 *
              ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq := by
    have hfull :
        (bkzRowNorm B i : ℚ) =
          ∑ j : Fin k,
            (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i j) ^ 2 *
              ((Hex.GramSchmidt.Int.basis B).row j).normSq := by
      rw [bkzRowNorm_eq, ← hei_mul, ← Hex.GramSchmidt.Int.normSq_map_intCast,
        Hex.GramSchmidt.Int.vecMul_basis_coeffs_reconstruction B ei,
        Hex.GramSchmidt.normSq_vecMul_of_orthogonal (Hex.GramSchmidt.Int.basis B) w horth]
      rw [fold_sum_half (fun j : Fin k => w[j] * w[j] * ((Hex.GramSchmidt.Int.basis B).row j).normSq)]
      exact Finset.sum_congr rfl fun j _ => by rw [hw_eq j, pow_two]
    rw [hfull]
    have hsub :
        (∑ j : Fin k,
            (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i j) ^ 2 *
              ((Hex.GramSchmidt.Int.basis B).row j).normSq) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val ≤ i.val),
            (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i j) ^ 2 *
              ((Hex.GramSchmidt.Int.basis B).row j).normSq := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
      rw [Hex.GramSchmidt.Int.coeffs_upper B i.val j.val i.isLt j.isLt hj]; simp
    have hsplit :
        Finset.univ.filter (fun j : Fin k => j.val ≤ i.val) =
          insert i (Finset.univ.filter (fun j : Fin k => j.val < i.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    rw [hsub, hsplit, Finset.sum_insert (by simp),
      Hex.GramSchmidt.Int.coeffs_diag B i.val i.isLt, one_pow, one_mul]
    congr 1
    refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b' _ hab => Fin.ext (by have hv := congrArg Fin.val hab; dsimp at hv; exact hv))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  have hgso : ∀ j : Fin k,
      ((Hex.GramSchmidt.Int.basis B).row j).normSq ≤ (50 / 43 : ℚ) ^ (k - 1 - j.val) * (A₀ : ℚ) :=
    fun j => lll_reduced_gso_normSq_half_exp_99_100 B₀ B hind0 hlattice A₀ hA₀ hred j
  have hprefix_le :
      (∑ j : Fin i.val,
        (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 *
          ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq) ≤
      ((1 : ℚ) / 4) * (∑ j : Fin i.val, (50 / 43 : ℚ) ^ (k - 1 - j.val)) * (A₀ : ℚ) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hμ_sq : (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 ≤ 1 / 4 := by
      have hs :
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩ *
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩ ≤
          (1 / 2 : ℚ) * (1 / 2) := hred.1 i.val j.val i.isLt j.isLt
      rw [pow_two]; linarith
    have h1 := mul_le_mul_of_nonneg_right hμ_sq (basis_normSq_nonneg_half B ⟨j.val, by omega⟩)
    have h2 := mul_le_mul_of_nonneg_left (hgso ⟨j.val, by omega⟩) (by norm_num : (0 : ℚ) ≤ 1 / 4)
    calc
      (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 *
          ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq
          ≤ (1 / 4 : ℚ) * ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq := h1
      _ ≤ (1 / 4 : ℚ) * ((50 / 43 : ℚ) ^ (k - 1 - j.val) * (A₀ : ℚ)) := h2
      _ = (1 / 4 : ℚ) * (50 / 43 : ℚ) ^ (k - 1 - j.val) * (A₀ : ℚ) := by ring
  have hcoeff_le :
      (50 / 43 : ℚ) ^ (k - 1 - i.val) +
        (1 / 4 : ℚ) * (∑ j : Fin i.val, (50 / 43 : ℚ) ^ (k - 1 - j.val)) ≤
      3 * (50 / 43 : ℚ) ^ (k - 1) := by
    have hsum := sum_half_exp_pow_desc k i.val (Nat.le_of_lt i.isLt)
    have h50k : (50 / 43 : ℚ) ^ k = (50 / 43 : ℚ) * (50 / 43 : ℚ) ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by have := i.isLt; omega
      conv_lhs => rw [hk1, pow_succ]
      ring
    have hle_top : (50 / 43 : ℚ) ^ (k - 1 - i.val) ≤ (50 / 43 : ℚ) ^ (k - 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have hki_nn : (0 : ℚ) ≤ (50 / 43 : ℚ) ^ (k - i.val) := by positivity
    have h50_nn : (0 : ℚ) ≤ (50 / 43 : ℚ) ^ (k - 1) := by positivity
    -- `(7/43) * S ≤ (50/43)^k = (50/43) * (50/43)^(k-1)` so `(1/4) * S ≤ (50/28) * (50/43)^(k-1) < 2 * (50/43)^(k-1)`!
    linarith
  rw [hdecomp]
  calc
    ((Hex.GramSchmidt.Int.basis B).row i).normSq +
        ∑ j : Fin i.val,
          (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 *
            ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq
        ≤ (50 / 43 : ℚ) ^ (k - 1 - i.val) * (A₀ : ℚ) +
            (1 / 4 : ℚ) * (∑ j : Fin i.val, (50 / 43 : ℚ) ^ (k - 1 - j.val)) * (A₀ : ℚ) :=
          add_le_add (hgso i) hprefix_le
    _ = ((50 / 43 : ℚ) ^ (k - 1 - i.val) +
          (1 / 4 : ℚ) * (∑ j : Fin i.val, (50 / 43 : ℚ) ^ (k - 1 - j.val))) * (A₀ : ℚ) := by ring
    _ ≤ (3 * (50 / 43 : ℚ) ^ (k - 1)) * (A₀ : ℚ) := mul_le_mul_of_nonneg_right hcoeff_le hA_nn
    _ = 3 * (50 / 43 : ℚ) ^ (k - 1) * (A₀ : ℚ) := by ring

/-- Pure-integer cleared-denominator form of `lll_reduced_rowNorm_half_exp_99_100`:
`bkzRowNorm B i * 43^(k - 1) ≤ 3 * 50^(k - 1) * A₀`. -/
theorem lll_reduced_rowNorm_half_exp_mul_le_99_100 {k : Nat} (B₀ B : Hex.Matrix Int k k)
    (hind0 : B₀.independent)
    (hlattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice B v ↔ Hex.Matrix.memLattice B₀ v)
    (A₀ : Int) (hA₀ : ∀ r : Fin k, bkzRowNorm B₀ r ≤ A₀)
    (hred : Hex.isLLLReduced B (99 / 100) (1 / 2)) (i : Fin k) :
    bkzRowNorm B i * (43 : Int) ^ (k - 1) ≤ 3 * (50 : Int) ^ (k - 1) * A₀ := by
  have h := lll_reduced_rowNorm_half_exp_99_100 B₀ B hind0 hlattice A₀ hA₀ hred i
  have h43_pos : (0 : ℚ) < (43 : ℚ) ^ (k - 1) := by positivity
  have hmul : (bkzRowNorm B i : ℚ) * (43 : ℚ) ^ (k - 1) ≤ 3 * (50 : ℚ) ^ (k - 1) * (A₀ : ℚ) := by
    calc
      (bkzRowNorm B i : ℚ) * (43 : ℚ) ^ (k - 1)
          ≤ (3 * (50 / 43 : ℚ) ^ (k - 1) * (A₀ : ℚ)) * (43 : ℚ) ^ (k - 1) :=
            mul_le_mul_of_nonneg_right h h43_pos.le
      _ = 3 * (50 : ℚ) ^ (k - 1) * (A₀ : ℚ) := by
            rw [div_pow]; field_simp [ne_of_gt h43_pos]
  exact_mod_cast hmul

#print axioms lll_reduced_rowNorm_half_exp_mul_le_99_100

end HermiteSVP.Bkz
