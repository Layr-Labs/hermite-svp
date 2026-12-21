import Submission.BkzMath.BkzMathBridge

/-!
# Native `δ = 99/100` Bounds and Pre-Certified BKZ Target Table (Wave-1A, Wave-1B, Wave-2)

This module extends `BkzMathBridge` with zero `sorry`, zero `native_decide`, and standard axioms
only (`[propext, Classical.choice, Quot.sound]`), preserving the lightweight 8,091-target Lake DAG:

1. **Native `δ = 99/100` (`α = 50/37`) Sharp Row-Norm & Post-Insertion `EntryBound`**:
   - `lll_reduced_rowNorm_le_99_100`: sharp constant-`1` geometric-series bound
     `bkzRowNorm B i ≤ (50 / 37)^(k - 1) * A₀` for any `(99/100, 1/2)`-LLL-reduced basis.
   - `postInsertBoundCheck99` & `postInsert_entryBound_99_100`: discharges `< 2^80` for
     `dim-20..64` (`β ≤ 24`) and `< 2^144` for `dim-128` (`β ≤ 24`).
   - Monotonicity lemmas `postInsertBoundCheck_mono_k` and `postInsertBoundCheck99_mono_k`,
     reducing `∀ k, 1 ≤ k → k ≤ n → ...` to a single `decide` check at `k = n`.
2. **General-`δ` Uniform `O(1)` Rational Quality Certificate Machinery**:
   - `expLowerScaled`, `cT_cert_log`, `gammaBarRatFine_mono`, `bkzN_mono_left`,
     `bkzHermiteBound_le_rat_small`, and `bkzHermiteBound_le_rat_uniform` (supporting both
     `δ = 3/4` and `δ = 99/100` without per-dimension case splits).
   - Shared per-`β` certificates `betaCert_3` .. `betaCert_24` proved once each.
3. **Pre-Certified Wave-1A, Wave-1B, and Wave-2 Targets + Node-Count Cycle Budget Bounds**:
   - All 33 pre-certified `(n, β, T, δ, γ)` Hermite quality + `postInsertBoundCheck[99]`
     certificates across Wave-1A (`< 2^48`), Wave-1B (`< 2^80`), and Wave-2 (`dim-64 < 2^80`,
     `dim-128 < 2^144`, including `BKZ-8, 16, 20, 24` at `δ = 99/100`).
   - Computable `maxEnumNodes` monotonicity and concrete `2^140` cycle-headroom bounds.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

namespace HermiteSVP.Bkz

open scoped BigOperators Nat

/-! ## Section 1: Native `δ = 99/100` (`α = 50/37`) Row-Norm & Post-Insertion `EntryBound` -/

private theorem fold_sum_cert {R : Type*} [AddCommMonoid R] {n : Nat} (f : Fin n → R) :
    Fin.foldl n (fun total i => total + f i) 0 = ∑ i, f i := by
  have h := List.sum_ofFn (f := f)
  rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
  simpa only [Fin.foldl_eq_finRange_foldl] using h

private theorem vecMul_entry_cert {R : Type*} [CommSemiring R] {n m : Nat}
    (w : _root_.Vector R n) (M : Hex.Matrix R n m) (col : Fin m) :
    (Hex.Matrix.vecMul w M)[col] = ∑ i : Fin n, w[i] * (M.row i)[col] := by
  change (M.transpose * w)[col] = _
  rw [Hex.Matrix.getElem_mulVec]
  have hdot : ∀ u v : _root_.Vector R n, u.dotProduct v = ∑ i : Fin n, u[i] * v[i] := fun u v => by
    simpa only [_root_.Vector.dotProduct, Fin.foldl_eq_finRange_foldl] using
      fold_sum_cert (fun i : Fin n => u[i] * v[i])
  rw [hdot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Hex.Matrix.getElem_row, Hex.Matrix.getElem_transpose, Hex.Matrix.getElem_row, mul_comm]

private theorem basis_normSq_nonneg_cert {n m : Nat} (b : Hex.Matrix Int n m) (j : Fin n) :
    0 ≤ ((Hex.GramSchmidt.Int.basis b).row j).normSq := by
  have hdot : ((Hex.GramSchmidt.Int.basis b).row j).normSq =
      ∑ col : Fin m, ((Hex.GramSchmidt.Int.basis b).row j)[col] ^ 2 := by
    simpa only [_root_.Vector.normSq, _root_.Vector.dotProduct, Fin.foldl_eq_finRange_foldl,
      pow_two] using fold_sum_cert (fun col : Fin m =>
        ((Hex.GramSchmidt.Int.basis b).row j)[col] * ((Hex.GramSchmidt.Int.basis b).row j)[col])
  rw [hdot]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Exact geometric-series identity for descending powers of `α = 50 / 37`:
`(13 / 37) * (∑ j : Fin i, (50 / 37)^(k - 1 - j)) + (50 / 37)^(k - i) = (50 / 37)^k`. -/
private theorem sum_alpha99_pow_desc (k i : Nat) (hi : i ≤ k) :
    (13 / 37 : Rat) * (∑ j : Fin i, (50 / 37 : Rat) ^ (k - 1 - j.val)) +
      (50 / 37 : Rat) ^ (k - i) = (50 / 37 : Rat) ^ k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hstep :
        (13 / 37 : Rat) * (50 / 37 : Rat) ^ (k - 1 - i) + (50 / 37 : Rat) ^ (k - (i + 1)) =
          (50 / 37 : Rat) ^ (k - i) := by
      have heq1 : k - 1 - i = k - (i + 1) := by omega
      have heq2 : k - i = (k - (i + 1)) + 1 := by omega
      rw [heq1, heq2, pow_succ]
      ring
    linarith [ih (by omega)]

/-- **Sharp tour-independent `(99/100)`-LLL row-norm bound**:
for ANY `(99/100, 1/2)`-LLL-reduced basis `B` of the same lattice as `B₀` (with input row norms
`≤ A₀`), EVERY row of `B` satisfies `(bkzRowNorm B i : Rat) ≤ (50 / 37)^(k - 1) * A₀`
(constant `1`, sharpening `(k/4 + 1)` via the exact `(25/26, 1/26)` geometric-series identity). -/
theorem lll_reduced_rowNorm_le_99_100 {k : Nat} (B₀ B : Hex.Matrix Int k k)
    (hind0 : B₀.independent)
    (hlattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice B v ↔ Hex.Matrix.memLattice B₀ v)
    (A₀ : Int) (hA₀ : ∀ r : Fin k, bkzRowNorm B₀ r ≤ A₀)
    (hred : Hex.isLLLReduced B (99 / 100) (1 / 2)) (i : Fin k) :
    (bkzRowNorm B i : Rat) ≤ (50 / 37 : Rat) ^ (k - 1) * (A₀ : Rat) := by
  have hA_nn : (0 : Rat) ≤ (A₀ : Rat) := by
    exact_mod_cast (bkzRowNorm_nonneg B₀ i).trans (hA₀ i)
  let ei : _root_.Vector Int k := _root_.Vector.ofFn (fun t : Fin k => if t = i then 1 else 0)
  have hei_mul : Hex.Matrix.vecMul ei B = B.row i := by
    apply _root_.Vector.ext
    intro col hcol
    let colFin : Fin k := ⟨col, hcol⟩
    change (Hex.Matrix.vecMul ei B)[colFin] = (B.row i)[colFin]
    rw [vecMul_entry_cert, Finset.sum_eq_single i]
    · simp [ei]
    · intro t _ ht; simp [ei, ht]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  let w : _root_.Vector Rat k :=
    Hex.Matrix.vecMul (_root_.Vector.map (fun x : Int => (x : Rat)) ei)
      (Hex.GramSchmidt.Int.coeffs B)
  have hw_eq : ∀ j : Fin k,
      w[j] = Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i j := by
    intro j
    dsimp only [w]
    rw [vecMul_entry_cert, Finset.sum_eq_single i]
    · have hei_i : (_root_.Vector.map (fun x : Int => (x : Rat)) ei)[i] = 1 := by
        change (_root_.Vector.map (fun x : Int => (x : Rat)) ei)[i.val] = 1
        rw [_root_.Vector.getElem_map _ i.isLt]
        simp [ei]
      rw [hei_i, one_mul]
      rfl
    · intro t _ ht
      have hei_t : (_root_.Vector.map (fun x : Int => (x : Rat)) ei)[t] = 0 := by
        change (_root_.Vector.map (fun x : Int => (x : Rat)) ei)[t.val] = 0
        rw [_root_.Vector.getElem_map _ t.isLt]
        simp [ei, ht]
      rw [hei_t, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  have horth : ∀ a b : Fin k, a ≠ b →
      ((Hex.GramSchmidt.Int.basis B).row a).dotProduct ((Hex.GramSchmidt.Int.basis B).row b) = 0 :=
    fun a b hab =>
      Hex.GramSchmidt.Int.basis_orthogonal B a.val b.val a.isLt b.isLt (fun h => hab (Fin.ext h))
  have hdecomp :
      (bkzRowNorm B i : Rat) =
        ((Hex.GramSchmidt.Int.basis B).row i).normSq +
          ∑ j : Fin i.val,
            (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 *
              ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq := by
    have hfull :
        (bkzRowNorm B i : Rat) =
          ∑ j : Fin k,
            (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i j) ^ 2 *
              ((Hex.GramSchmidt.Int.basis B).row j).normSq := by
      rw [bkzRowNorm_eq, ← hei_mul, ← Hex.GramSchmidt.Int.normSq_map_intCast,
        Hex.GramSchmidt.Int.vecMul_basis_coeffs_reconstruction B ei,
        Hex.GramSchmidt.normSq_vecMul_of_orthogonal (Hex.GramSchmidt.Int.basis B) w horth]
      have hfold := fold_sum_cert (fun j : Fin k =>
        w[j] * w[j] * ((Hex.GramSchmidt.Int.basis B).row j).normSq)
      rw [hfold]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw_eq j, pow_two]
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
      rw [Hex.GramSchmidt.Int.coeffs_upper B i.val j.val i.isLt j.isLt hj]
      simp
    have hsplit :
        Finset.univ.filter (fun j : Fin k => j.val ≤ i.val) =
          insert i (Finset.univ.filter (fun j : Fin k => j.val < i.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hi_not : i ∉ Finset.univ.filter (fun j : Fin k => j.val < i.val) := by simp
    rw [hsub, hsplit, Finset.sum_insert hi_not,
      Hex.GramSchmidt.Int.coeffs_diag B i.val i.isLt, one_pow, one_mul]
    congr 1
    refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b' _ hab => Fin.ext (by have hv := congrArg Fin.val hab; dsimp at hv; exact hv))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
        Fin.ext rfl⟩)
      (fun _ _ => rfl)
  have hgso : ∀ j : Fin k,
      ((Hex.GramSchmidt.Int.basis B).row j).normSq ≤
        (50 / 37 : Rat) ^ (k - 1 - j.val) * (A₀ : Rat) := by
    intro j
    have h := lll_reduced_gso_normSq_le B₀ B hind0 hlattice A₀ hA₀ (δ := 99 / 100)
      (by norm_num) (by norm_num) hred j
    norm_num only [show (1 : Rat) / ((99 : Rat) / 100 - 1 / 4) = 50 / 37 by norm_num] at h
    exact h
  have hprefix_le :
      (∑ j : Fin i.val,
        (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 *
          ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq) ≤
      ((1 : Rat) / 4) * (∑ j : Fin i.val, (50 / 37 : Rat) ^ (k - 1 - j.val)) * (A₀ : Rat) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hμ_sq :
        (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 ≤
          (1 : Rat) / 4 := by
      have hs := hred.1 i.val j.val i.isLt j.isLt
      have hsq :
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩ *
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩ ≤
          (1 / 2 : Rat) * (1 / 2) := hs
      rw [pow_two]
      linarith
    have hterm1 := mul_le_mul_of_nonneg_right hμ_sq (basis_normSq_nonneg_cert B ⟨j.val, by omega⟩)
    have hterm2 := mul_le_mul_of_nonneg_left (hgso ⟨j.val, by omega⟩) (by norm_num : (0 : Rat) ≤ 1 / 4)
    calc
      (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 *
          ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq
          ≤ (1 / 4 : Rat) * ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq := hterm1
      _ ≤ (1 / 4 : Rat) * ((50 / 37 : Rat) ^ (k - 1 - j.val) * (A₀ : Rat)) := hterm2
      _ = (1 / 4 : Rat) * (50 / 37 : Rat) ^ (k - 1 - j.val) * (A₀ : Rat) := by ring
  have hcoeff_le :
      (50 / 37 : Rat) ^ (k - 1 - i.val) +
        (1 / 4 : Rat) * (∑ j : Fin i.val, (50 / 37 : Rat) ^ (k - 1 - j.val)) ≤
      (50 / 37 : Rat) ^ (k - 1) := by
    have hsum := sum_alpha99_pow_desc k i.val (Nat.le_of_lt i.isLt)
    have hki_eq : (50 / 37 : Rat) ^ (k - i.val) = (50 / 37 : Rat) * (50 / 37 : Rat) ^ (k - 1 - i.val) := by
      have h1 : k - i.val = (k - 1 - i.val) + 1 := by omega
      rw [h1, pow_succ]; ring
    have h50k_eq : (50 / 37 : Rat) ^ k = (50 / 37 : Rat) * (50 / 37 : Rat) ^ (k - 1) := by
      have h1 : k = (k - 1) + 1 := by have := i.isLt; omega
      conv_lhs => rw [h1]
      rw [pow_succ]; ring
    have hle_top : (50 / 37 : Rat) ^ (k - 1 - i.val) ≤ (50 / 37 : Rat) ^ (k - 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    linarith
  rw [hdecomp]
  calc
    ((Hex.GramSchmidt.Int.basis B).row i).normSq +
        ∑ j : Fin i.val,
          (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs B) i ⟨j.val, by omega⟩) ^ 2 *
            ((Hex.GramSchmidt.Int.basis B).row ⟨j.val, by omega⟩).normSq
        ≤ (50 / 37 : Rat) ^ (k - 1 - i.val) * (A₀ : Rat) +
            (1 / 4 : Rat) * (∑ j : Fin i.val, (50 / 37 : Rat) ^ (k - 1 - j.val)) * (A₀ : Rat) :=
          add_le_add (hgso i) hprefix_le
    _ = ((50 / 37 : Rat) ^ (k - 1 - i.val) +
          (1 / 4 : Rat) * (∑ j : Fin i.val, (50 / 37 : Rat) ^ (k - 1 - j.val))) * (A₀ : Rat) := by
          ring
    _ ≤ (50 / 37 : Rat) ^ (k - 1) * (A₀ : Rat) := mul_le_mul_of_nonneg_right hcoeff_le hA_nn

/-- Cleared-denominator integer form of `lll_reduced_rowNorm_le_99_100`. -/
theorem lll_reduced_rowNorm_mul_le_99_100 {k : Nat} (B₀ B : Hex.Matrix Int k k)
    (hind0 : B₀.independent)
    (hlattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice B v ↔ Hex.Matrix.memLattice B₀ v)
    (A₀ : Int) (hA₀ : ∀ r : Fin k, bkzRowNorm B₀ r ≤ A₀)
    (hred : Hex.isLLLReduced B (99 / 100) (1 / 2)) (i : Fin k) :
    bkzRowNorm B i * (37 : Int) ^ (k - 1) ≤ (50 : Int) ^ (k - 1) * A₀ := by
  have hrat := lll_reduced_rowNorm_le_99_100 B₀ B hind0 hlattice A₀ hA₀ hred i
  have h37_pos : (0 : Rat) < (37 : Rat) ^ (k - 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hrat h37_pos.le
  rw [div_pow, mul_right_comm, div_mul_cancel₀ _ h37_pos.ne'] at hmul
  exact_mod_cast hmul

/-- Exact decidable `Nat` predicate checking whether every entry of `euclideanInsert` after
enumeration on a `(99/100)`-LLL-reduced basis of a `RiscvDimensionInput p` lattice fits strictly
below `entryLimit` (using `α = 50/37` and `(enumCoordBound s α)^2 = (225/74)^(s - 1)`). -/
def postInsertBoundCheck99 (p k beta entryLimit : Nat) : Bool :=
  let s := min k beta
  let bits := riscvDimensionEntryBits p
  decide (s * s * 225 ^ (s - 1) * 50 ^ (k - 1) * k * (2 ^ bits) ^ 2 <
    74 ^ (s - 1) * 37 ^ (k - 1) * entryLimit ^ 2)

/-- Tight geometric-series L1 post-insertion entry bound check for `δ = 99/100`:
uses `∑_{u < s} (3/2)^{s - 1 - u} ≤ 3 · (3/2)^{s - 1}`, replacing `s^2` by `9`. -/
def postInsertBoundCheck99Geom (p k beta entryLimit : Nat) : Bool :=
  let s := min k beta
  let bits := riscvDimensionEntryBits p
  decide (9 * 225 ^ (s - 1) * 50 ^ (k - 1) * k * (2 ^ bits) ^ 2 <
    74 ^ (s - 1) * 37 ^ (k - 1) * entryLimit ^ 2)

theorem postInsertBoundCheck99Geom_mono_k {p k₁ k₂ beta entryLimit : Nat}
    (hk : k₁ ≤ k₂) (h : postInsertBoundCheck99Geom p k₂ beta entryLimit = true) :
    postInsertBoundCheck99Geom p k₁ beta entryLimit = true := by
  unfold postInsertBoundCheck99Geom at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  have hs : min k₁ beta ≤ min k₂ beta := by omega
  have hs1 : min k₁ beta - 1 ≤ min k₂ beta - 1 := Nat.sub_le_sub_right hs 1
  have hk1 : k₁ - 1 ≤ k₂ - 1 := Nat.sub_le_sub_right hk 1
  have h1 : 225 ^ (min k₁ beta - 1) * 74 ^ (min k₂ beta - 1) ≤
      225 ^ (min k₂ beta - 1) * 74 ^ (min k₁ beta - 1) := by
    have hdiff := Nat.add_sub_of_le hs1
    rw [← hdiff, pow_add, pow_add]
    have hle : 74 ^ (min k₂ beta - 1 - (min k₁ beta - 1)) ≤
        225 ^ (min k₂ beta - 1 - (min k₁ beta - 1)) := Nat.pow_le_pow_left (by omega) _
    calc 225 ^ (min k₁ beta - 1) * (74 ^ (min k₁ beta - 1) * 74 ^ (min k₂ beta - 1 - (min k₁ beta - 1)))
        = (225 ^ (min k₁ beta - 1) * 74 ^ (min k₁ beta - 1)) * 74 ^ (min k₂ beta - 1 - (min k₁ beta - 1)) := by ring
      _ ≤ (225 ^ (min k₁ beta - 1) * 74 ^ (min k₁ beta - 1)) * 225 ^ (min k₂ beta - 1 - (min k₁ beta - 1)) :=
          Nat.mul_le_mul_left _ hle
      _ = (225 ^ (min k₁ beta - 1) * 225 ^ (min k₂ beta - 1 - (min k₁ beta - 1))) * 74 ^ (min k₁ beta - 1) := by ring
  have h2 : 50 ^ (k₁ - 1) * 37 ^ (k₂ - 1) ≤ 50 ^ (k₂ - 1) * 37 ^ (k₁ - 1) := by
    have hdiff := Nat.add_sub_of_le hk1
    rw [← hdiff, pow_add, pow_add]
    have hle : 37 ^ (k₂ - 1 - (k₁ - 1)) ≤ 50 ^ (k₂ - 1 - (k₁ - 1)) := Nat.pow_le_pow_left (by omega) _
    calc 50 ^ (k₁ - 1) * (37 ^ (k₁ - 1) * 37 ^ (k₂ - 1 - (k₁ - 1)))
        = (50 ^ (k₁ - 1) * 37 ^ (k₁ - 1)) * 37 ^ (k₂ - 1 - (k₁ - 1)) := by ring
      _ ≤ (50 ^ (k₁ - 1) * 37 ^ (k₁ - 1)) * 50 ^ (k₂ - 1 - (k₁ - 1)) := Nat.mul_le_mul_left _ hle
      _ = (50 ^ (k₁ - 1) * 50 ^ (k₂ - 1 - (k₁ - 1))) * 37 ^ (k₁ - 1) := by ring
  have hmul : (9 * 225 ^ (min k₁ beta - 1) * 50 ^ (k₁ - 1) * k₁ * (2 ^ riscvDimensionEntryBits p) ^ 2) *
      (74 ^ (min k₂ beta - 1) * 37 ^ (k₂ - 1)) <
      (74 ^ (min k₁ beta - 1) * 37 ^ (k₁ - 1) * entryLimit ^ 2) *
      (74 ^ (min k₂ beta - 1) * 37 ^ (k₂ - 1)) := by
    calc (9 * 225 ^ (min k₁ beta - 1) * 50 ^ (k₁ - 1) * k₁ * (2 ^ riscvDimensionEntryBits p) ^ 2) *
            (74 ^ (min k₂ beta - 1) * 37 ^ (k₂ - 1))
        = 9 * (225 ^ (min k₁ beta - 1) * 74 ^ (min k₂ beta - 1)) *
            (50 ^ (k₁ - 1) * 37 ^ (k₂ - 1)) * k₁ * (2 ^ riscvDimensionEntryBits p) ^ 2 := by ring
      _ ≤ 9 * (225 ^ (min k₂ beta - 1) * 74 ^ (min k₁ beta - 1)) *
            (50 ^ (k₂ - 1) * 37 ^ (k₁ - 1)) * k₂ * (2 ^ riscvDimensionEntryBits p) ^ 2 := by gcongr
      _ = (9 * 225 ^ (min k₂ beta - 1) * 50 ^ (k₂ - 1) * k₂ * (2 ^ riscvDimensionEntryBits p) ^ 2) *
            (74 ^ (min k₁ beta - 1) * 37 ^ (k₁ - 1)) := by ring
      _ < (74 ^ (min k₂ beta - 1) * 37 ^ (k₂ - 1) * entryLimit ^ 2) *
            (74 ^ (min k₁ beta - 1) * 37 ^ (k₁ - 1)) :=
          Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _))
      _ = (74 ^ (min k₁ beta - 1) * 37 ^ (k₁ - 1) * entryLimit ^ 2) *
            (74 ^ (min k₂ beta - 1) * 37 ^ (k₂ - 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- **Parametric post-insertion `EntryBound` theorem for `δ = 99/100`**:
for ANY `(99/100, 1/2)`-LLL-reduced valid independent state `sState` of the same lattice as a
`RiscvDimensionInput p basis`, if `postInsertBoundCheck99 p k beta entryLimit = true`, then
every entry of `euclideanInsert sState.b start stop (enumBlock ...).bestZ` satisfies
`natAbs < entryLimit` (discharging `< 2^80` for `dim-20..64` and `< 2^144` for `dim-128`). -/
theorem postInsert_entryBound_99_100 {p k beta entryLimit : Nat}
    (basis : Basis k) (hinput : RiscvDimensionInput p basis)
    (sState : Hex.Internal.LLLState k k) (hvalid : sState.Valid) (hind : sState.b.independent)
    (hlattice : ∀ v : _root_.Vector Int k,
      Hex.Matrix.memLattice sState.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
    (hred : Hex.isLLLReduced sState.b (99 / 100) (1 / 2))
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k) (hlen : stop - start ≤ beta)
    (cap? : Option Int := none)
    (hcheck : postInsertBoundCheck99 p k beta entryLimit = true) :
    let res := enumBlock sState start stop hstart hstop cap?
    ∀ i j : Fin k,
      ((euclideanInsert sState.b start stop res.bestZ).row i)[j].natAbs < entryLimit := by
  intro res i j
  let sMax : Nat := min k beta
  have hs_le : stop - start ≤ sMax := Nat.le_min.mpr ⟨by omega, hlen⟩
  have hcheck_lt :
      sMax * sMax * 225 ^ (sMax - 1) * 50 ^ (k - 1) * k * (2 ^ riscvDimensionEntryBits p) ^ 2 <
        74 ^ (sMax - 1) * 37 ^ (k - 1) * entryLimit ^ 2 := by
    simpa [postInsertBoundCheck99, sMax] using hcheck
  -- Coordinate bound `|bestZ u| ≤ Z := ⌊√((225/74)^(sMax - 1))⌋` from `enumBlock_coord_bound`.
  let Z : Nat := Nat.sqrt (225 ^ (sMax - 1) / 74 ^ (sMax - 1))
  have hZ_sq : Z ^ 2 * 74 ^ (sMax - 1) ≤ 225 ^ (sMax - 1) := by
    have h1 : Z * Z ≤ 225 ^ (sMax - 1) / 74 ^ (sMax - 1) := Nat.sqrt_le _
    rw [pow_two]
    exact (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < 74) _)).mp h1
  have hZ_bound : ∀ u : Fin (stop - start), (res.bestZ u).natAbs ≤ Z := by
    intro u
    have hcb := (enumBlock_coord_bound sState hvalid hind (δ := 99 / 100) (by norm_num) (by norm_num)
      hred start stop hstart hstop cap?).2 u
    have hα_eq : (((1 : Rat) / ((99 : Rat) / 100 - 1 / 4) : Rat) : ℝ) = 50 / 37 := by norm_num
    rw [hα_eq] at hcb
    have hsq_real :
        (((res.bestZ u).natAbs : Nat) : ℝ) ^ 2 ≤ (225 / 74 : ℝ) ^ (sMax - 1) := by
      have habs_cast : (((res.bestZ u).natAbs : Nat) : ℝ) = |(res.bestZ u : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [habs_cast]
      have h1 : |(res.bestZ u : ℝ)| ^ 2 ≤ (enumCoordBound (stop - start) (50 / 37 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcb 2
      have h2 :
          (enumCoordBound (stop - start) (50 / 37 : ℝ)) ^ 2 =
            (225 / 74 : ℝ) ^ (stop - start - 1) := by
        unfold enumCoordBound
        rw [← pow_mul, mul_comm (stop - start - 1) 2, pow_mul, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 50 / 37)]
        norm_num
      have h3 : (225 / 74 : ℝ) ^ (stop - start - 1) ≤ (225 / 74 : ℝ) ^ (sMax - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact (h1.trans_eq h2).trans h3
    have hmul_real :
        (((res.bestZ u).natAbs ^ 2 * 74 ^ (sMax - 1) : Nat) : ℝ) ≤
          ((225 ^ (sMax - 1) : Nat) : ℝ) := by
      push_cast
      have hden : (0 : ℝ) < (74 : ℝ) ^ (sMax - 1) := by positivity
      have h := mul_le_mul_of_nonneg_right hsq_real hden.le
      rw [div_pow, div_mul_cancel₀ _ hden.ne'] at h
      exact h
    have hmul_nat : (res.bestZ u).natAbs ^ 2 * 74 ^ (sMax - 1) ≤ 225 ^ (sMax - 1) := by
      exact_mod_cast hmul_real
    have hdiv_nat : (res.bestZ u).natAbs * (res.bestZ u).natAbs ≤
        225 ^ (sMax - 1) / 74 ^ (sMax - 1) := by
      rw [← pow_two]
      exact (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < 74) _)).mpr hmul_nat
    exact Nat.le_sqrt.mpr hdiv_nat
  -- Combine with tour-independent `(99/100)`-LLL row-norm bound and Zero-Cascade insertion bound.
  have hind0 := bkzFromBasis_independent basis hinput.1
  have hA₀_raw := inputBasis_rowNorm_le basis hinput
  generalize riscvDimensionEntryBits p = bits at hcheck_lt hA₀_raw
  let A₀ : Int := (k : Int) * ((2 : Int) ^ bits) ^ 2
  have hA₀ : ∀ r : Fin k, bkzRowNorm (bkzFromBasis basis) r ≤ A₀ := hA₀_raw
  let M : Int := ((50 : Int) ^ (k - 1) * A₀) / (37 : Int) ^ (k - 1)
  have h37_pos : (0 : Int) < (37 : Int) ^ (k - 1) := by positivity
  have hM : ∀ r : Fin k, bkzRowNorm sState.b r ≤ M := fun r =>
    Int.le_ediv_of_mul_le h37_pos
      (lll_reduced_rowNorm_mul_le_99_100 (bkzFromBasis basis) sState.b hind0 hlattice A₀ hA₀ hred r)
  have hM_mul : M * (37 : Int) ^ (k - 1) ≤ (50 : Int) ^ (k - 1) * A₀ :=
    Int.ediv_mul_le _ h37_pos.ne'
  have hz_ne : res.bestZ ≠ 0 := enumBlock_nonzero sState start stop hstart hstop cap?
  generalize res.bestZ = z at hZ_bound hz_ne ⊢
  have hins_norm := euclideanInsert_rowNorm_bound sState.b start stop hstart hstop
    z hz_ne Z hZ_bound M hM i
  generalize euclideanInsert sState.b start stop z = bIns at hins_norm ⊢
  have hentry_sq_int :
      (bIns.row i)[j] ^ 2 ≤ bkzRowNorm bIns i :=
    Finset.single_le_sum
      (f := fun col : Fin k => (bIns.row i)[col] ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have he_le :
      (bIns.row i)[j] ^ 2 ≤ (((stop - start) * Z : Nat) : Int) ^ 2 * M :=
    hentry_sq_int.trans hins_norm
  generalize (bIns.row i)[j] = e at he_le ⊢
  have he_mul_int :
      e ^ 2 * (37 : Int) ^ (k - 1) ≤
        (((stop - start) * Z : Nat) : Int) ^ 2 * ((50 : Int) ^ (k - 1) * A₀) := by
    calc
      e ^ 2 * (37 : Int) ^ (k - 1)
          ≤ (((stop - start) * Z : Nat) : Int) ^ 2 * M * (37 : Int) ^ (k - 1) :=
            mul_le_mul_of_nonneg_right he_le h37_pos.le
      _ = (((stop - start) * Z : Nat) : Int) ^ 2 * (M * (37 : Int) ^ (k - 1)) := by ring
      _ ≤ (((stop - start) * Z : Nat) : Int) ^ 2 * ((50 : Int) ^ (k - 1) * A₀) :=
            mul_le_mul_of_nonneg_left hM_mul (sq_nonneg _)
  have hentry_le_nat :
      e.natAbs ^ 2 * 37 ^ (k - 1) ≤
        ((stop - start) * Z) ^ 2 * (50 ^ (k - 1) * (k * (2 ^ bits) ^ 2)) := by
    have hcast :
        ((e.natAbs ^ 2 * 37 ^ (k - 1) : Nat) : Int) ≤
          ((((stop - start) * Z) ^ 2 * (50 ^ (k - 1) * (k * (2 ^ bits) ^ 2)) : Nat) : Int) := by
      push_cast
      rw [sq_abs]
      simpa only [Nat.cast_mul, A₀] using he_mul_int
    exact_mod_cast hcast
  have hmul_lt :
      e.natAbs ^ 2 * (74 ^ (sMax - 1) * 37 ^ (k - 1)) <
        entryLimit ^ 2 * (74 ^ (sMax - 1) * 37 ^ (k - 1)) := by
    have hs_sq : (stop - start) * (stop - start) ≤ sMax * sMax := Nat.mul_le_mul hs_le hs_le
    calc
      e.natAbs ^ 2 * (74 ^ (sMax - 1) * 37 ^ (k - 1))
          = (e.natAbs ^ 2 * 37 ^ (k - 1)) * 74 ^ (sMax - 1) := by ring
      _ ≤ (((stop - start) * Z) ^ 2 * (50 ^ (k - 1) * (k * (2 ^ bits) ^ 2))) * 74 ^ (sMax - 1) :=
            Nat.mul_le_mul_right _ hentry_le_nat
      _ = ((stop - start) * (stop - start)) * (Z ^ 2 * 74 ^ (sMax - 1)) *
            50 ^ (k - 1) * k * (2 ^ bits) ^ 2 := by ring
      _ ≤ (sMax * sMax) * 225 ^ (sMax - 1) *
            50 ^ (k - 1) * k * (2 ^ bits) ^ 2 := by gcongr
      _ < 74 ^ (sMax - 1) * 37 ^ (k - 1) * entryLimit ^ 2 := hcheck_lt
      _ = entryLimit ^ 2 * (74 ^ (sMax - 1) * 37 ^ (k - 1)) := by ring
  have hsq_lt : e.natAbs ^ 2 < entryLimit ^ 2 := Nat.lt_of_mul_lt_mul_right hmul_lt
  by_contra hnot
  have hge : entryLimit ≤ e.natAbs := Nat.le_of_not_lt hnot
  have hsq_ge : entryLimit ^ 2 ≤ e.natAbs ^ 2 := Nat.pow_le_pow_left hge 2
  omega

private theorem pow_cross_le {a b m n : Nat} (hab : a ≤ b) (hmn : m ≤ n) :
    b ^ m * a ^ n ≤ b ^ n * a ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  calc
    b ^ m * a ^ (m + d) = b ^ m * a ^ m * a ^ d := by rw [pow_add]; ring
    _ ≤ b ^ m * a ^ m * b ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab d)
    _ = b ^ (m + d) * a ^ m := by rw [pow_add]; ring

/-- Monotonicity of `postInsertBoundCheck` in dimension `k`: checking at `k = p` suffices for
all `1 ≤ k ≤ p`. -/
theorem postInsertBoundCheck_mono_k {p k₁ k₂ beta entryLimit : Nat}
    (hk : k₁ ≤ k₂) (h : postInsertBoundCheck p k₂ beta entryLimit = true) :
    postInsertBoundCheck p k₁ beta entryLimit = true := by
  let s₁ := min k₁ beta
  let s₂ := min k₂ beta
  let bits := riscvDimensionEntryBits p
  have hs : s₁ ≤ s₂ := min_le_min_right beta hk
  have hs1 : s₁ - 1 ≤ s₂ - 1 := Nat.sub_le_sub_right hs 1
  have hk1 : k₁ - 1 ≤ k₂ - 1 := Nat.sub_le_sub_right hk 1
  have h2_lt :
      s₂ * s₂ * 9 ^ (s₂ - 1) * 2 ^ (k₂ - 1) * k₂ * (2 ^ bits) ^ 2 <
        2 ^ (s₂ - 1) * entryLimit ^ 2 := by
    simpa [postInsertBoundCheck, s₂, bits] using h
  have hpos : 0 < 2 ^ (s₁ - 1) := pow_pos (by omega) _
  have hcross_s : 9 ^ (s₁ - 1) * 2 ^ (s₂ - 1) ≤ 9 ^ (s₂ - 1) * 2 ^ (s₁ - 1) :=
    pow_cross_le (by omega) hs1
  have hpow_k : 2 ^ (k₁ - 1) ≤ 2 ^ (k₂ - 1) := Nat.pow_le_pow_right (by omega) hk1
  have hmul_lt :
      (s₁ * s₁ * 9 ^ (s₁ - 1) * 2 ^ (k₁ - 1) * k₁ * (2 ^ bits) ^ 2) * 2 ^ (s₂ - 1) <
        (2 ^ (s₁ - 1) * entryLimit ^ 2) * 2 ^ (s₂ - 1) := by
    calc
      (s₁ * s₁ * 9 ^ (s₁ - 1) * 2 ^ (k₁ - 1) * k₁ * (2 ^ bits) ^ 2) * 2 ^ (s₂ - 1)
          = (s₁ * s₁) * (9 ^ (s₁ - 1) * 2 ^ (s₂ - 1)) * 2 ^ (k₁ - 1) * k₁ * (2 ^ bits) ^ 2 := by
            ring
      _ ≤ (s₂ * s₂) * (9 ^ (s₂ - 1) * 2 ^ (s₁ - 1)) * 2 ^ (k₂ - 1) * k₂ * (2 ^ bits) ^ 2 := by
            gcongr
      _ = (s₂ * s₂ * 9 ^ (s₂ - 1) * 2 ^ (k₂ - 1) * k₂ * (2 ^ bits) ^ 2) * 2 ^ (s₁ - 1) := by
            ring
      _ < (2 ^ (s₂ - 1) * entryLimit ^ 2) * 2 ^ (s₁ - 1) :=
            Nat.mul_lt_mul_of_pos_right h2_lt hpos
      _ = (2 ^ (s₁ - 1) * entryLimit ^ 2) * 2 ^ (s₂ - 1) := by ring
  have h1_lt :
      s₁ * s₁ * 9 ^ (s₁ - 1) * 2 ^ (k₁ - 1) * k₁ * (2 ^ bits) ^ 2 <
        2 ^ (s₁ - 1) * entryLimit ^ 2 := Nat.lt_of_mul_lt_mul_right hmul_lt
  simpa [postInsertBoundCheck, s₁, bits] using h1_lt

/-- Monotonicity of `postInsertBoundCheck99` in dimension `k`: checking at `k = p` suffices for
all `1 ≤ k ≤ p`. -/
theorem postInsertBoundCheck99_mono_k {p k₁ k₂ beta entryLimit : Nat}
    (hk : k₁ ≤ k₂) (h : postInsertBoundCheck99 p k₂ beta entryLimit = true) :
    postInsertBoundCheck99 p k₁ beta entryLimit = true := by
  let s₁ := min k₁ beta
  let s₂ := min k₂ beta
  let bits := riscvDimensionEntryBits p
  have hs : s₁ ≤ s₂ := min_le_min_right beta hk
  have hs1 : s₁ - 1 ≤ s₂ - 1 := Nat.sub_le_sub_right hs 1
  have hk1 : k₁ - 1 ≤ k₂ - 1 := Nat.sub_le_sub_right hk 1
  have h2_lt :
      s₂ * s₂ * 225 ^ (s₂ - 1) * 50 ^ (k₂ - 1) * k₂ * (2 ^ bits) ^ 2 <
        74 ^ (s₂ - 1) * 37 ^ (k₂ - 1) * entryLimit ^ 2 := by
    simpa [postInsertBoundCheck99, s₂, bits] using h
  have hpos : 0 < 74 ^ (s₁ - 1) * 37 ^ (k₁ - 1) :=
    Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hcross_s : 225 ^ (s₁ - 1) * 74 ^ (s₂ - 1) ≤ 225 ^ (s₂ - 1) * 74 ^ (s₁ - 1) :=
    pow_cross_le (by omega) hs1
  have hcross_k : 50 ^ (k₁ - 1) * 37 ^ (k₂ - 1) ≤ 50 ^ (k₂ - 1) * 37 ^ (k₁ - 1) :=
    pow_cross_le (by omega) hk1
  have hmul_lt :
      (s₁ * s₁ * 225 ^ (s₁ - 1) * 50 ^ (k₁ - 1) * k₁ * (2 ^ bits) ^ 2) *
          (74 ^ (s₂ - 1) * 37 ^ (k₂ - 1)) <
        (74 ^ (s₁ - 1) * 37 ^ (k₁ - 1) * entryLimit ^ 2) *
          (74 ^ (s₂ - 1) * 37 ^ (k₂ - 1)) := by
    calc
      (s₁ * s₁ * 225 ^ (s₁ - 1) * 50 ^ (k₁ - 1) * k₁ * (2 ^ bits) ^ 2) *
          (74 ^ (s₂ - 1) * 37 ^ (k₂ - 1))
          = (s₁ * s₁) * (225 ^ (s₁ - 1) * 74 ^ (s₂ - 1)) * (50 ^ (k₁ - 1) * 37 ^ (k₂ - 1)) *
              k₁ * (2 ^ bits) ^ 2 := by ring
      _ ≤ (s₂ * s₂) * (225 ^ (s₂ - 1) * 74 ^ (s₁ - 1)) * (50 ^ (k₂ - 1) * 37 ^ (k₁ - 1)) *
              k₂ * (2 ^ bits) ^ 2 := by gcongr
      _ = (s₂ * s₂ * 225 ^ (s₂ - 1) * 50 ^ (k₂ - 1) * k₂ * (2 ^ bits) ^ 2) *
            (74 ^ (s₁ - 1) * 37 ^ (k₁ - 1)) := by ring
      _ < (74 ^ (s₂ - 1) * 37 ^ (k₂ - 1) * entryLimit ^ 2) *
            (74 ^ (s₁ - 1) * 37 ^ (k₁ - 1)) := Nat.mul_lt_mul_of_pos_right h2_lt hpos
      _ = (74 ^ (s₁ - 1) * 37 ^ (k₁ - 1) * entryLimit ^ 2) *
            (74 ^ (s₂ - 1) * 37 ^ (k₂ - 1)) := by ring
  have h1_lt :
      s₁ * s₁ * 225 ^ (s₁ - 1) * 50 ^ (k₁ - 1) * k₁ * (2 ^ bits) ^ 2 <
        74 ^ (s₁ - 1) * 37 ^ (k₁ - 1) * entryLimit ^ 2 := Nat.lt_of_mul_lt_mul_right hmul_lt
  simpa [postInsertBoundCheck99, s₁, bits] using h1_lt

/-! ## Section 2: General-`δ` Uniform `O(1)` Hermite Certificate Machinery -/

theorem lllLogSlope_99_100 :
    lllLogSlope (99 / 100) = Real.log (((50 / 37 : Rat) : ℝ)) / 2 := by
  unfold lllLogSlope
  norm_num

theorem alpha_threeQuarters : (1 : Rat) / ((3 : Rat) / 4 - 1 / 4) = 2 := by norm_num

theorem alpha_99_100 : (1 : Rat) / ((99 : Rat) / 100 - 1 / 4) = 50 / 37 := by norm_num

private theorem gammaBarRatFine_step (d : Nat) (h1 : 1 ≤ d) (h35 : d < 36) :
    gammaBarRatFine d ≤ gammaBarRatFine (d + 1) := by
  interval_cases d <;> norm_num [gammaBarRatFine]

theorem gammaBarRatFine_mono {d₁ d₂ : Nat} (h1 : 1 ≤ d₁) (hle : d₁ ≤ d₂) (h36 : d₂ ≤ 36) :
    gammaBarRatFine d₁ ≤ gammaBarRatFine d₂ := by
  induction d₂ with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (gammaBarRatFine_step d (by omega) (by omega))

theorem bkzN_mono_left {k₁ k₂ β : Nat} (hβ : 2 ≤ β) (hk : k₁ ≤ k₂) :
    bkzN k₁ β ≤ bkzN k₂ β := by
  unfold bkzN
  have h4pos : 0 < 4 * (β - 1) := by omega
  refine max_le_max ?_ (by omega)
  exact (ceilDiv_le_iff_le_mul h4pos).mpr
    ((Nat.mul_le_mul hk hk).trans ((ceilDiv_le_iff_le_mul h4pos).mp le_rfl))

/-- Scaled rational Taylor lower bound `(expLowerRat m (x / 2^q))^(2^q) ≤ exp(x)` for `x ≥ 0`. -/
def expLowerScaled (m q : Nat) (x : Rat) : Rat :=
  (expLowerRat m (x / ((2 ^ q : Nat) : Rat))) ^ (2 ^ q)

theorem expLowerRat_nonneg {x : Rat} (hx : 0 ≤ x) (m : Nat) :
    0 ≤ expLowerRat m x := by
  unfold expLowerRat
  exact Finset.sum_nonneg fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)

theorem expLowerScaled_le_exp {x : Rat} (hx : 0 ≤ x) (m q : Nat) :
    (expLowerScaled m q x : ℝ) ≤ Real.exp (x : ℝ) := by
  let y : Rat := x / ((2 ^ q : Nat) : Rat)
  have hy_nn : (0 : Rat) ≤ y := div_nonneg hx (by positivity)
  have hbase : (expLowerRat m y : ℝ) ≤ Real.exp (y : ℝ) := expLowerRat_le_exp hy_nn m
  have hbase_nn : (0 : ℝ) ≤ (expLowerRat m y : ℝ) := by
    exact_mod_cast expLowerRat_nonneg hy_nn m
  have hpow := pow_le_pow_left₀ hbase_nn hbase (2 ^ q)
  have hexp_eq : (Real.exp (y : ℝ)) ^ (2 ^ q) = Real.exp (x : ℝ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [y]
    push_cast
    have h2q_ne : ((2 : ℝ) ^ q) ≠ 0 := by positivity
    field_simp [h2q_ne]
  rw [hexp_eq] at hpow
  simpa only [expLowerScaled, Rat.cast_pow] using hpow

theorem log_le_of_expLowerScaled {q r : Rat} (hq : 0 < q) (hr : 0 ≤ r) (m s : Nat)
    (h : q ≤ expLowerScaled m s r) :
    Real.log (q : ℝ) ≤ (r : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hle : (q : ℝ) ≤ Real.exp (r : ℝ) :=
    (show (q : ℝ) ≤ (expLowerScaled m s r : ℝ) by exact_mod_cast h).trans
      (expLowerScaled_le_exp hr m s)
  exact (Real.log_le_iff_le_exp hqR).mpr hle

theorem muBeta_le_of_cert_scaled (gRat : Nat → Rat) {β : Nat} (hβ : 2 ≤ β)
    (hg_pos : 0 < gRat β) {muHi : Rat} (hmuHi_nn : 0 ≤ muHi) (m q : Nat)
    (h : gRat β ≤ expLowerScaled m q (((β - 1 : Nat) : Rat) * muHi)) :
    muBeta gRat β ≤ (muHi : ℝ) := by
  have hden_pos : (0 : ℝ) < ((β - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < β - 1 by omega)
  unfold muBeta
  rw [div_le_iff₀ hden_pos]
  have hlog := log_le_of_expLowerScaled hg_pos (mul_nonneg (Nat.cast_nonneg _) hmuHi_nn) m q h
  simpa only [Rat.cast_mul, Rat.cast_natCast, mul_comm] using hlog

theorem dBeta_le_of_cert_scaled (gRat : Nat → Rat) {β : Nat} (_hβ : 2 ≤ β)
    {muLo dHi : Rat} (hmuLo_nn : 0 ≤ muLo) (hdHi_nn : 0 ≤ dHi)
    (hmuLo : (muLo : ℝ) ≤ muBeta gRat β) (m q : Nat)
    (hg_pos : ∀ s, 2 ≤ s → s ≤ β → 0 < gRat s)
    (hdef : ∀ s, 2 ≤ s → s ≤ β →
      gRat s ≤ expLowerScaled m q (((s - 1 : Nat) : Rat) * muLo + dHi / (s : Rat))) :
    dBeta gRat β ≤ (dHi : ℝ) := by
  have haux : ∀ t, t ≤ β → dBetaAux gRat β t ≤ (dHi : ℝ) := by
    intro t
    induction t with
    | zero => intro _; simp only [dBetaAux]; exact_mod_cast hdHi_nn
    | succ t ih =>
      cases t with
      | zero => intro _; simp only [dBetaAux]; exact_mod_cast hdHi_nn
      | succ t' =>
        intro ht
        simp only [dBetaAux]
        refine max_le (ih (by omega)) ?_
        unfold blockDefect
        refine max_le (by exact_mod_cast hdHi_nn) ?_
        let s : Nat := t' + 2
        have hs2 : 2 ≤ s := by omega
        have hsβ : s ≤ β := ht
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
        have hr_nn : 0 ≤ ((s - 1 : Nat) : Rat) * muLo + dHi / (s : Rat) :=
          add_nonneg (mul_nonneg (Nat.cast_nonneg _) hmuLo_nn) (div_nonneg hdHi_nn (Nat.cast_nonneg _))
        have hlog := log_le_of_expLowerScaled (hg_pos s hs2 hsβ) hr_nn m q (hdef s hs2 hsβ)
        have hlog' :
            Real.log (gRat s : ℝ) ≤
              ((s - 1 : Nat) : ℝ) * (muLo : ℝ) + (dHi : ℝ) / (s : ℝ) := by
          simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] using hlog
        have hmu_term :
            ((s - 1 : Nat) : ℝ) * (muLo : ℝ) ≤ ((s - 1 : Nat) : ℝ) * muBeta gRat β :=
          mul_le_mul_of_nonneg_left hmuLo (Nat.cast_nonneg _)
        have hdiff : Real.log (gRat s : ℝ) - ((s - 1 : Nat) : ℝ) * muBeta gRat β ≤
            (dHi : ℝ) / (s : ℝ) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hdiff hs_pos.le
        rwa [mul_div_cancel₀ _ hs_pos.ne'] at hmul
  exact haux β le_rfl

/-- Reusable per-`β` certificate bundling upper bounds on `muBeta` and `dBeta`. -/
structure BetaCert (β : Nat) (muHi dHi : Rat) : Prop where
  hβ : 2 ≤ β
  hmuHi_nn : 0 ≤ muHi
  hdHi_nn : 0 ≤ dHi
  hmuHi : muBeta gammaBarRatFine β ≤ (muHi : ℝ)
  hdHi : dBeta gammaBarRatFine β ≤ (dHi : ℝ)

/-- Fast O(1)-cost contraction-power certificate valid for arbitrarily large tour count `T`:
bounds `(1 - 1 / N)^T ≤ cT_hi` via `exp(rLog) ≤ N / (N - 1)` and `1 ≤ cT_hi * expLowerScaled(T * rLog)`. -/
theorem cT_cert_log {N T : Nat} (hN : 2 ≤ N)
    {rLog cT_hi : Rat} (hr_nn : 0 ≤ rLog) (hcT_nn : 0 ≤ cT_hi)
    (m_r p_r : Nat) (hm_r : 0 < m_r) (hr_le : rLog ≤ ((2 ^ p_r : Nat) : Rat))
    (hr_cert : expUpperRat m_r p_r rLog ≤ (N : Rat) / ((N - 1 : Nat) : Rat))
    (m_cT q_cT : Nat)
    (hcT_cert : 1 ≤ cT_hi * expLowerScaled m_cT q_cT ((T : Rat) * rLog)) :
    (1 - 1 / (N : ℝ)) ^ T ≤ (cT_hi : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNm1_pos : (0 : ℝ) < ((N - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  have hexp_r : Real.exp (rLog : ℝ) ≤ (N : ℝ) / ((N - 1 : Nat) : ℝ) := by
    have h1 := exp_le_expUpperRat hr_nn m_r p_r hm_r hr_le
    have h2 : (expUpperRat m_r p_r rLog : ℝ) ≤ (N : ℝ) / ((N - 1 : Nat) : ℝ) := by
      have hc := (Rat.cast_le (K := ℝ)).mpr hr_cert
      simpa only [Rat.cast_div, Rat.cast_natCast] using hc
    exact h1.trans h2
  have hbase_eq : 1 - 1 / (N : ℝ) = ((N - 1 : Nat) : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    field_simp [hN_pos.ne']
  have hbase_nn : (0 : ℝ) ≤ 1 - 1 / (N : ℝ) := by
    rw [hbase_eq]
    exact div_nonneg hNm1_pos.le hN_pos.le
  have hbase_le : 1 - 1 / (N : ℝ) ≤ (Real.exp (rLog : ℝ))⁻¹ := by
    rw [hbase_eq, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    have hmul := mul_le_mul_of_nonneg_left hexp_r (div_nonneg hNm1_pos.le hN_pos.le)
    have hcancel : ((N - 1 : Nat) : ℝ) / (N : ℝ) * ((N : ℝ) / ((N - 1 : Nat) : ℝ)) = 1 := by
      field_simp [hN_pos.ne', hNm1_pos.ne']
    linarith
  have hpow : (1 - 1 / (N : ℝ)) ^ T ≤ (Real.exp ((T : ℝ) * (rLog : ℝ)))⁻¹ := by
    have h1 := pow_le_pow_left₀ hbase_nn hbase_le T
    rw [inv_pow, ← Real.exp_nat_mul] at h1
    exact h1
  have hTr_nn : (0 : Rat) ≤ (T : Rat) * rLog := mul_nonneg (Nat.cast_nonneg _) hr_nn
  have he_lo : (expLowerScaled m_cT q_cT ((T : Rat) * rLog) : ℝ) ≤
      Real.exp ((T : ℝ) * (rLog : ℝ)) := by
    simpa only [Rat.cast_mul, Rat.cast_natCast] using expLowerScaled_le_exp hTr_nn m_cT q_cT
  have hcT_real : (1 : ℝ) ≤ (cT_hi : ℝ) * (expLowerScaled m_cT q_cT ((T : Rat) * rLog) : ℝ) := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hcT_cert
    simpa only [Rat.cast_one, Rat.cast_mul] using hc
  have h1_le : (1 : ℝ) ≤ (cT_hi : ℝ) * Real.exp ((T : ℝ) * (rLog : ℝ)) :=
    hcT_real.trans (mul_le_mul_of_nonneg_left he_lo (by exact_mod_cast hcT_nn))
  have hinv_le : (Real.exp ((T : ℝ) * (rLog : ℝ)))⁻¹ ≤ (cT_hi : ℝ) := by
    rw [inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
    linarith
  exact hpow.trans hinv_le

/-- Uniform small-regime (`n ≤ β`) rational quality certificate valid for ANY LLL parameter `δ`. -/
theorem bkzHermiteBound_le_rat_small
    {δ : Rat} {n β T gammaNum gammaDen : Nat}
    (hnβ : n ≤ β) (hn36 : n ≤ 36) (hden : 0 < gammaDen)
    (hdim1 : gammaDen ≤ gammaNum)
    (hsmall : gammaBarRatFine n ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2) :
    ∀ k, 1 ≤ k → k ≤ n →
      bkzHermiteBound gammaBarRatFine δ k β T ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
  intro k hk1 hkn
  unfold bkzHermiteBound
  by_cases h1 : k = 1
  · rw [ite_eq_left h1]
    have hdenR : (0 : ℝ) < (gammaDen : ℝ) := by exact_mod_cast hden
    rw [le_div_iff₀ hdenR, one_mul]
    exact_mod_cast hdim1
  · rw [ite_eq_right h1]
    have hkβ : k ≤ β := hkn.trans hnβ
    rw [ite_eq_left hkβ]
    have hmono : gammaBarRatFine k ≤ gammaBarRatFine n := gammaBarRatFine_mono hk1 hkn hn36
    have hsq : gammaBarRatFine k ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2 := hmono.trans hsmall
    have hsq_real : (gammaBarRatFine k : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
      have hc := (Rat.cast_le (K := ℝ)).mpr hsq
      simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast] using hc
    have hrhs_nn : (0 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by positivity
    calc
      Real.sqrt (gammaBarRatFine k : ℝ) ≤ Real.sqrt (((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt hsq_real
      _ = (gammaNum : ℝ) / (gammaDen : ℝ) := Real.sqrt_sq hrhs_nn

/-- **General-`δ` uniform `O(1)` rational quality certificate** (zero per-`k` case splits):
certifies `∀ k, 1 ≤ k → k ≤ n → bkzHermiteBound gammaBarRatFine δ k β T ≤ a / b` for any
`1/4 < δ ≤ 1` (both `δ = 3/4` and `δ = 99/100`) and arbitrarily large `n` and `T`. -/
theorem bkzHermiteBound_le_rat_uniform
    {δ : Rat} (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1)
    {n β T gammaNum gammaDen : Nat}
    (hβ36 : β ≤ 36) (_hβn : β < n) (hden : 0 < gammaDen)
    {muHi dHi : Rat} (hbc : BetaCert β muHi dHi)
    {lnAlphaHi : Rat} (hln_nn : 0 ≤ lnAlphaHi)
    (hslope_le : lllLogSlope δ ≤ (lnAlphaHi : ℝ) / 2)
    {cT_hi : Rat} (hcT_nn : 0 ≤ cT_hi)
    (hcT : (1 - 1 / (bkzN n β : ℝ)) ^ T ≤ (cT_hi : ℝ))
    (m p : Nat) (hm : 0 < m) (xHi : Rat)
    (hdim1 : gammaDen ≤ gammaNum)
    (hsmall : gammaBarRatFine β ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (hmono : dHi ≤ (((β + 1) * n : Nat) : Rat) * muHi)
    (hx_ge : (((n - 1 : Nat) : Rat) * muHi + dHi / (n : Rat) +
      ((n - 1 : Nat) : Rat) * cT_hi * (lnAlphaHi / 2)) / 2 ≤ xHi)
    (hx_le : xHi ≤ ((2 ^ p : Nat) : Rat))
    (hexp_le : expUpperRat m p xHi ≤ (gammaNum : Rat) / (gammaDen : Rat)) :
    ∀ k, 1 ≤ k → k ≤ n →
      bkzHermiteBound gammaBarRatFine δ k β T ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
  have hβ := hbc.hβ
  intro k hk1 hkn
  unfold bkzHermiteBound
  by_cases h1 : k = 1
  · rw [ite_eq_left h1]
    have hdenR : (0 : ℝ) < (gammaDen : ℝ) := by exact_mod_cast hden
    rw [le_div_iff₀ hdenR, one_mul]
    exact_mod_cast hdim1
  · rw [ite_eq_right h1]
    have hk2 : 2 ≤ k := by omega
    by_cases hkβ : k ≤ β
    · rw [ite_eq_left hkβ]
      have hsq : gammaBarRatFine k ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2 :=
        (gammaBarRatFine_mono hk1 hkβ hβ36).trans hsmall
      have hsq_real : (gammaBarRatFine k : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
        have hc := (Rat.cast_le (K := ℝ)).mpr hsq
        simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast] using hc
      have hrhs_nn : (0 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by positivity
      calc
        Real.sqrt (gammaBarRatFine k : ℝ) ≤ Real.sqrt (((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt hsq_real
        _ = (gammaNum : ℝ) / (gammaDen : ℝ) := Real.sqrt_sq hrhs_nn
    · rw [ite_eq_right hkβ]
      have hgt : β < k := Nat.lt_of_not_ge hkβ
      have hN_le : (bkzN k β : ℝ) ≤ (bkzN n β : ℝ) := by
        exact_mod_cast bkzN_mono_left hβ hkn
      have hNk_pos : (0 : ℝ) < (bkzN k β : ℝ) := by exact_mod_cast bkzN_pos (β := β) hk2
      have hcf_k_le_n : 1 - 1 / (bkzN k β : ℝ) ≤ 1 - 1 / (bkzN n β : ℝ) := by
        have hdiv := one_div_le_one_div_of_le hNk_pos hN_le
        linarith
      have hcf_pow_le : (1 - 1 / (bkzN k β : ℝ)) ^ T ≤ (cT_hi : ℝ) :=
        (pow_le_pow_left₀ (contractionFactor_nonneg hk2) hcf_k_le_n T).trans hcT
      have hkm1_cast : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      have hkm1_nn : (0 : ℝ) ≤ ((k - 1 : Nat) : ℝ) := Nat.cast_nonneg _
      have hprod_le :
          (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ ≤ (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) :=
        mul_le_mul hcf_pow_le hslope_le (lllLogSlope_nonneg hδ hδ') (by exact_mod_cast hcT_nn)
      have hstep1 :
          (((k : ℝ) - 1) * muBeta gammaBarRatFine β +
            dBeta gammaBarRatFine β / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ) ≤
          (((k - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (k : ℝ) +
            ((k - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) := by
        have h1_le : ((k : ℝ) - 1) * muBeta gammaBarRatFine β ≤ ((k - 1 : Nat) : ℝ) * (muHi : ℝ) := by
          rw [← hkm1_cast]
          exact mul_le_mul_of_nonneg_left hbc.hmuHi hkm1_nn
        have h2_le : dBeta gammaBarRatFine β / (k : ℝ) ≤ (dHi : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right hbc.hdHi (Nat.cast_nonneg _)
        have h3_le :
            ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ ≤
              ((k - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) := by
          rw [← hkm1_cast, mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left hprod_le hkm1_nn
        linarith
      have hstep2 :
          (((k - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (k : ℝ) +
            ((k - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) ≤
          (((n - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (n : ℝ) +
            ((n - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) := by
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hkn_pos : (0 : ℝ) < (k : ℝ) * (n : ℝ) := by positivity
        have hdiff_eq :
            (((n - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (n : ℝ) +
              ((n - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) -
            (((k - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (k : ℝ) +
              ((k - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) =
            ((n : ℝ) - (k : ℝ)) *
              (((muHi : ℝ) - (dHi : ℝ) / ((k : ℝ) * (n : ℝ))) +
                (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ k)]
          push_cast
          field_simp [hk_ne, hn_ne]
          ring
        have hmono_real : (dHi : ℝ) ≤ ((((β + 1) * n : Nat) : ℝ)) * (muHi : ℝ) := by
          have hc := (Rat.cast_le (K := ℝ)).mpr hmono
          simpa only [Rat.cast_mul, Rat.cast_natCast] using hc
        have hβn_le : ((((β + 1) * n : Nat) : ℝ)) ≤ (k : ℝ) * (n : ℝ) := by
          have hnat : (β + 1) * n ≤ k * n := Nat.mul_le_mul_right n (by omega)
          exact_mod_cast hnat
        have hd_div_le : (dHi : ℝ) / ((k : ℝ) * (n : ℝ)) ≤ (muHi : ℝ) := by
          rw [div_le_iff₀ hkn_pos]
          have hmu_nn : (0 : ℝ) ≤ (muHi : ℝ) := by exact_mod_cast hbc.hmuHi_nn
          calc
            (dHi : ℝ) ≤ ((((β + 1) * n : Nat) : ℝ)) * (muHi : ℝ) := hmono_real
            _ ≤ ((k : ℝ) * (n : ℝ)) * (muHi : ℝ) := mul_le_mul_of_nonneg_right hβn_le hmu_nn
            _ = (muHi : ℝ) * ((k : ℝ) * (n : ℝ)) := by ring
        have hnk_nn : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
          have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
          linarith
        have hbrack_nn :
            0 ≤ ((muHi : ℝ) - (dHi : ℝ) / ((k : ℝ) * (n : ℝ))) +
              (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) := by
          have hprod_nn : (0 : ℝ) ≤ (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) := by
            have hcT' : (0 : ℝ) ≤ (cT_hi : ℝ) := by exact_mod_cast hcT_nn
            have hln' : (0 : ℝ) ≤ (lnAlphaHi : ℝ) := by exact_mod_cast hln_nn
            positivity
          linarith
        have hprod := mul_nonneg hnk_nn hbrack_nn
        linarith
      have hrat_real :
          ((((n - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (n : ℝ) +
            ((n - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) / 2) ≤ (xHi : ℝ) := by
        have hc := (Rat.cast_le (K := ℝ)).mpr hx_ge
        simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using hc
      have harg_le :
          (((k : ℝ) - 1) * muBeta gammaBarRatFine β +
            dBeta gammaBarRatFine β / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ) / 2 ≤ (xHi : ℝ) := by
        linarith
      have hx_nn : (0 : Rat) ≤ xHi := by
        have hterm_nn :
            0 ≤ (((n - 1 : Nat) : Rat) * muHi + dHi / (n : Rat) +
              ((n - 1 : Nat) : Rat) * cT_hi * (lnAlphaHi / 2)) / 2 :=
          div_nonneg
            (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hbc.hmuHi_nn)
              (div_nonneg hbc.hdHi_nn (Nat.cast_nonneg _)))
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hcT_nn)
                (div_nonneg hln_nn (by norm_num))))
            (by norm_num)
        exact hterm_nn.trans hx_ge
      calc
        Real.exp
            ((((k : ℝ) - 1) * muBeta gammaBarRatFine β +
              dBeta gammaBarRatFine β / (k : ℝ) +
              ((k : ℝ) - 1) * (1 - 1 / (bkzN k β : ℝ)) ^ T * lllLogSlope δ) / 2)
            ≤ Real.exp (xHi : ℝ) := Real.exp_le_exp.mpr harg_le
        _ ≤ (expUpperRat m p xHi : ℝ) := exp_le_expUpperRat hx_nn m p hm hx_le
        _ ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
            have hc := (Rat.cast_le (K := ℝ)).mpr hexp_le
            simpa only [Rat.cast_div, Rat.cast_natCast] using hc

/-! ### Shared LLL-Slope & Per-`β` Certificates -/

theorem lllLogSlope_3_4_le :
    lllLogSlope (3 / 4) ≤ (((90853 / 131072 : Rat) : ℝ)) / 2 := by
  rw [lllLogSlope_threeQuarters]
  have h : Real.log (2 : ℝ) ≤ ((90853 / 131072 : Rat) : ℝ) := by
    simpa only [Rat.cast_ofNat] using
      log_le_of_expLowerScaled (by norm_num : (0 : Rat) < 2) (by norm_num) 7 1
        (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  linarith

theorem lllLogSlope_99_100_le :
    lllLogSlope (99 / 100) ≤ (((39467 / 131072 : Rat) : ℝ)) / 2 := by
  rw [lllLogSlope_99_100]
  have h : Real.log (((50 / 37 : Rat) : ℝ)) ≤ ((39467 / 131072 : Rat) : ℝ) :=
    log_le_of_expLowerScaled (by norm_num : (0 : Rat) < 50 / 37) (by norm_num) 7 1
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  linarith

theorem betaCert_3 : BetaCert 3 (904615 / 4194304) (13573 / 262144) := by
  have hmuLo : ((452307 / 2097152 : Rat) : ℝ) ≤ muBeta gammaBarRatFine 3 :=
    le_muBeta_of_cert gammaBarRatFine (by omega)
      (gammaBarRatFine_pos 3 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatFine (by omega)
      (gammaBarRatFine_pos 3 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatFine (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatFine_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])

theorem betaCert_4 : BetaCert 4 (822283 / 4194304) (123499 / 1048576) := by
  have hmuLo : ((411141 / 2097152 : Rat) : ℝ) ≤ muBeta gammaBarRatFine 4 :=
    le_muBeta_of_cert gammaBarRatFine (by omega)
      (gammaBarRatFine_pos 4 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatFine (by omega)
      (gammaBarRatFine_pos 4 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatFine (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatFine_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])

theorem betaCert_6 : BetaCert 6 (175913 / 1048576) (355895 / 1048576) := by
  have hmuLo : ((703651 / 4194304 : Rat) : ℝ) ≤ muBeta gammaBarRatFine 6 :=
    le_muBeta_of_cert gammaBarRatFine (by omega)
      (gammaBarRatFine_pos 6 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatFine (by omega)
      (gammaBarRatFine_pos 6 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatFine (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatFine_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])

theorem betaCert_8 : BetaCert 8 (310403 / 2097152) (681115 / 1048576) := by
  have hmuLo : ((620805 / 4194304 : Rat) : ℝ) ≤ muBeta gammaBarRatFine 8 :=
    le_muBeta_of_cert gammaBarRatFine (by omega)
      (gammaBarRatFine_pos 8 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatFine (by omega)
      (gammaBarRatFine_pos 8 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatFine (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatFine_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])

theorem betaCert_12 : BetaCert 12 (510221 / 4194304) (1561645 / 1048576) := by
  have hmuLo : ((127555 / 1048576 : Rat) : ℝ) ≤ muBeta gammaBarRatFine 12 :=
    le_muBeta_of_cert gammaBarRatFine (by omega)
      (gammaBarRatFine_pos 12 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatFine (by omega)
      (gammaBarRatFine_pos 12 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatFine (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatFine_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])

theorem betaCert_16 : BetaCert 16 (438205 / 4194304) (1356753 / 524288) := by
  have hmuLo : ((109551 / 1048576 : Rat) : ℝ) ≤ muBeta gammaBarRatFine 16 :=
    le_muBeta_of_cert gammaBarRatFine (by omega)
      (gammaBarRatFine_pos 16 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatFine (by omega)
      (gammaBarRatFine_pos 16 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatFine (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatFine_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])

theorem betaCert_20 : BetaCert 20 (386761 / 4194304) (509275 / 131072) := by
  have hmuLo : ((48345 / 524288 : Rat) : ℝ) ≤ muBeta gammaBarRatFine 20 :=
    le_muBeta_of_cert gammaBarRatFine (by omega)
      (gammaBarRatFine_pos 20 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatFine (by omega)
      (gammaBarRatFine_pos 20 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatFine (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatFine_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])

theorem betaCert_24 : BetaCert 24 (347793 / 4194304) (2800105 / 524288) := by
  have hmuLo : ((21737 / 262144 : Rat) : ℝ) ≤ muBeta gammaBarRatFine 24 :=
    le_muBeta_of_cert gammaBarRatFine (by omega)
      (gammaBarRatFine_pos 24 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatFine (by omega)
      (gammaBarRatFine_pos 24 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatFine (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatFine_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatFine, Finset.sum_range_succ, Nat.factorial])

/-! ## Section 3: Pre-Certified Wave-1A, Wave-1B, and Wave-2 Targets -/

/-- [wave1A] Pre-certified Hermite bound & `< 2^48` entry bound for `dim-4`, `β = 3`, `δ = 3/4`, `T = 10`, `γ = 351 / 250` (`1.4040`). -/
theorem target_dim4_beta3_T10 :
    (∀ k, 1 ≤ k → k ≤ 4 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 3 10 ≤ (351 : ℝ) / 250) ∧
    (∀ k, 1 ≤ k → k ≤ 4 → postInsertBoundCheck 4 k 3 (2 ^ 48) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have hN : bkzN 4 3 = 3 := by decide
  have hcT : (1 - 1 / (bkzN 4 3 : ℝ)) ^ 10 ≤ ((4559 / 262144 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 3) (T := 10) (by omega)
      (rLog := 106289 / 262144) (cT_hi := 4559 / 262144) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 2
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (3 / 4)) (by norm_num) (by norm_num)
    (n := 4) (β := 3) (T := 10) (gammaNum := 351) (gammaDen := 250)
    (by omega) (by omega) (by omega) betaCert_3
    (lnAlphaHi := 90853 / 131072) (by norm_num) lllLogSlope_3_4_le
    (cT_hi := 4559 / 262144) (by norm_num) hcT
    6 1 (by omega) (5555 / 16384)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1A] Pre-certified Hermite bound & `< 2^48` entry bound for `dim-4`, `β = 4`, `δ = 3/4`, `T = 1`, `γ = 671 / 500` (`1.3420`). -/
theorem target_dim4_beta4_T1 :
    (∀ k, 1 ≤ k → k ≤ 4 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 4 1 ≤ (671 : ℝ) / 500) ∧
    (∀ k, 1 ≤ k → k ≤ 4 → postInsertBoundCheck 4 k 4 (2 ^ 48) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have h := bkzHermiteBound_le_rat_small (δ := (3 / 4))
    (n := 4) (β := 4) (T := 1) (gammaNum := 671) (gammaDen := 500)
    (by omega) (by omega) (by omega) (by omega)
    (by norm_num [gammaBarRatFine])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1A] Pre-certified Hermite bound & `< 2^48` entry bound for `dim-8`, `β = 4`, `δ = 3/4`, `T = 32`, `γ = 2019 / 1000` (`2.0190`). -/
theorem target_dim8_beta4_T32 :
    (∀ k, 1 ≤ k → k ≤ 8 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 4 32 ≤ (2019 : ℝ) / 1000) ∧
    (∀ k, 1 ≤ k → k ≤ 8 → postInsertBoundCheck 8 k 4 (2 ^ 48) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have hN : bkzN 8 4 = 7 := by decide
  have hcT : (1 - 1 / (bkzN 8 4 : ℝ)) ^ 32 ≤ ((119 / 16384 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 7) (T := 32) (by omega)
      (rLog := 5051 / 32768) (cT_hi := 119 / 16384) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 2
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (3 / 4)) (by norm_num) (by norm_num)
    (n := 8) (β := 4) (T := 32) (gammaNum := 2019) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCert_4
    (lnAlphaHi := 90853 / 131072) (by norm_num) lllLogSlope_3_4_le
    (cT_hi := 119 / 16384) (by norm_num) hcT
    6 1 (by omega) (2877 / 4096)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1A] Pre-certified Hermite bound & `< 2^48` entry bound for `dim-8`, `β = 8`, `δ = 3/4`, `T = 1`, `γ = 1679 / 1000` (`1.6790`). -/
theorem target_dim8_beta8_T1 :
    (∀ k, 1 ≤ k → k ≤ 8 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 8 1 ≤ (1679 : ℝ) / 1000) ∧
    (∀ k, 1 ≤ k → k ≤ 8 → postInsertBoundCheck 8 k 8 (2 ^ 48) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have h := bkzHermiteBound_le_rat_small (δ := (3 / 4))
    (n := 8) (β := 8) (T := 1) (gammaNum := 1679) (gammaDen := 1000)
    (by omega) (by omega) (by omega) (by omega)
    (by norm_num [gammaBarRatFine])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1A] Pre-certified Hermite bound & `< 2^48` entry bound for `dim-12`, `β = 6`, `δ = 3/4`, `T = 56`, `γ = 322 / 125` (`2.5760`). -/
theorem target_dim12_beta6_T56 :
    (∀ k, 1 ≤ k → k ≤ 12 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 6 56 ≤ (322 : ℝ) / 125) ∧
    (∀ k, 1 ≤ k → k ≤ 12 → postInsertBoundCheck 12 k 6 (2 ^ 48) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have hN : bkzN 12 6 = 11 := by decide
  have hcT : (1 - 1 / (bkzN 12 6 : ℝ)) ^ 56 ≤ ((1275 / 262144 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 11) (T := 56) (by omega)
      (rLog := 24983 / 262144) (cT_hi := 1275 / 262144) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 2
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (3 / 4)) (by norm_num) (by norm_num)
    (n := 12) (β := 6) (T := 56) (gammaNum := 322) (gammaDen := 125)
    (by omega) (by omega) (by omega) betaCert_6
    (lnAlphaHi := 90853 / 131072) (by norm_num) lllLogSlope_3_4_le
    (cT_hi := 1275 / 262144) (by norm_num) hcT
    6 1 (by omega) (7751 / 8192)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1A] Pre-certified Hermite bound & `< 2^48` entry bound for `dim-12`, `β = 12`, `δ = 3/4`, `T = 1`, `γ = 1953 / 1000` (`1.9530`). -/
theorem target_dim12_beta12_T1 :
    (∀ k, 1 ≤ k → k ≤ 12 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 12 1 ≤ (1953 : ℝ) / 1000) ∧
    (∀ k, 1 ≤ k → k ≤ 12 → postInsertBoundCheck 12 k 12 (2 ^ 48) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have h := bkzHermiteBound_le_rat_small (δ := (3 / 4))
    (n := 12) (β := 12) (T := 1) (gammaNum := 1953) (gammaDen := 1000)
    (by omega) (by omega) (by omega) (by omega)
    (by norm_num [gammaBarRatFine])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1A] Pre-certified Hermite bound & `< 2^48` entry bound for `dim-16`, `β = 8`, `δ = 3/4`, `T = 81`, `γ = 391 / 125` (`3.1280`). -/
theorem target_dim16_beta8_T81 :
    (∀ k, 1 ≤ k → k ≤ 16 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 8 81 ≤ (391 : ℝ) / 125) ∧
    (∀ k, 1 ≤ k → k ≤ 16 → postInsertBoundCheck 16 k 8 (2 ^ 48) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have hN : bkzN 16 8 = 15 := by decide
  have hcT : (1 - 1 / (bkzN 16 8 : ℝ)) ^ 81 ≤ ((995 / 262144 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 15) (T := 81) (by omega)
      (rLog := 18085 / 262144) (cT_hi := 995 / 262144) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 2
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (3 / 4)) (by norm_num) (by norm_num)
    (n := 16) (β := 8) (T := 81) (gammaNum := 391) (gammaDen := 125)
    (by omega) (by omega) (by omega) betaCert_8
    (lnAlphaHi := 90853 / 131072) (by norm_num) lllLogSlope_3_4_le
    (cT_hi := 995 / 262144) (by norm_num) hcT
    6 1 (by omega) (9341 / 8192)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1A] Pre-certified Hermite bound & `< 2^48` entry bound for `dim-20`, `β = 4`, `δ = 3/4`, `T = 195`, `γ = 6523 / 1000` (`6.5230`). -/
theorem target_dim20_beta4_T195 :
    (∀ k, 1 ≤ k → k ≤ 20 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 4 195 ≤ (6523 : ℝ) / 1000) ∧
    (∀ k, 1 ≤ k → k ≤ 20 → postInsertBoundCheck 20 k 4 (2 ^ 48) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have hN : bkzN 20 4 = 34 := by decide
  have hcT : (1 - 1 / (bkzN 20 4 : ℝ)) ^ 195 ≤ ((3123 / 1048576 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 34) (T := 195) (by omega)
      (rLog := 489 / 16384) (cT_hi := 3123 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      7 2
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (3 / 4)) (by norm_num) (by norm_num)
    (n := 20) (β := 4) (T := 195) (gammaNum := 6523) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCert_4
    (lnAlphaHi := 90853 / 131072) (by norm_num) lllLogSlope_3_4_le
    (cT_hi := 3123 / 1048576) (by norm_num) hcT
    8 2 (by omega) (1966293 / 1048576)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1A] Pre-certified Hermite bound & `< 2^48` entry bound for `dim-20`, `β = 8`, `δ = 3/4`, `T = 108`, `γ = 4187 / 1000` (`4.1870`). -/
theorem target_dim20_beta8_T108 :
    (∀ k, 1 ≤ k → k ≤ 20 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 8 108 ≤ (4187 : ℝ) / 1000) ∧
    (∀ k, 1 ≤ k → k ≤ 20 → postInsertBoundCheck 20 k 8 (2 ^ 48) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have hN : bkzN 20 8 = 19 := by decide
  have hcT : (1 - 1 / (bkzN 20 8 : ℝ)) ^ 108 ≤ ((3065 / 1048576 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 19) (T := 108) (by omega)
      (rLog := 3543 / 65536) (cT_hi := 3065 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      7 2
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (3 / 4)) (by norm_num) (by norm_num)
    (n := 20) (β := 8) (T := 108) (gammaNum := 4187) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCert_8
    (lnAlphaHi := 90853 / 131072) (by norm_num) lllLogSlope_3_4_le
    (cT_hi := 3065 / 1048576) (by norm_num) hcT
    8 2 (by omega) (750767 / 524288)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1B] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-16`, `β = 16`, `δ = 3/4`, `T = 1`, `γ = 219 / 100` (`2.1900`). -/
theorem target_dim16_beta16_T1 :
    (∀ k, 1 ≤ k → k ≤ 16 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 16 1 ≤ (219 : ℝ) / 100) ∧
    (∀ k, 1 ≤ k → k ≤ 16 → postInsertBoundCheck 16 k 16 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have h := bkzHermiteBound_le_rat_small (δ := (3 / 4))
    (n := 16) (β := 16) (T := 1) (gammaNum := 219) (gammaDen := 100)
    (by omega) (by omega) (by omega) (by omega)
    (by norm_num [gammaBarRatFine])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1B] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-20`, `β = 12`, `δ = 3/4`, `T = 108`, `γ = 3329 / 1000` (`3.3290`). -/
theorem target_dim20_beta12_T108 :
    (∀ k, 1 ≤ k → k ≤ 20 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 12 108 ≤ (3329 : ℝ) / 1000) ∧
    (∀ k, 1 ≤ k → k ≤ 20 → postInsertBoundCheck 20 k 12 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have hN : bkzN 20 12 = 19 := by decide
  have hcT : (1 - 1 / (bkzN 20 12 : ℝ)) ^ 108 ≤ ((777 / 262144 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 19) (T := 108) (by omega)
      (rLog := 3543 / 65536) (cT_hi := 777 / 262144) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 2
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (3 / 4)) (by norm_num) (by norm_num)
    (n := 20) (β := 12) (T := 108) (gammaNum := 3329) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCert_12
    (lnAlphaHi := 90853 / 131072) (by norm_num) lllLogSlope_3_4_le
    (cT_hi := 777 / 262144) (by norm_num) hcT
    6 1 (by omega) (2463 / 2048)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1B] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-20`, `β = 16`, `δ = 3/4`, `T = 108`, `γ = 2907 / 1000` (`2.9070`). -/
theorem target_dim20_beta16_T108 :
    (∀ k, 1 ≤ k → k ≤ 20 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 16 108 ≤ (2907 : ℝ) / 1000) ∧
    (∀ k, 1 ≤ k → k ≤ 20 → postInsertBoundCheck 20 k 16 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have hN : bkzN 20 16 = 19 := by decide
  have hcT : (1 - 1 / (bkzN 20 16 : ℝ)) ^ 108 ≤ ((777 / 262144 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 19) (T := 108) (by omega)
      (rLog := 3543 / 65536) (cT_hi := 777 / 262144) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 2
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (3 / 4)) (by norm_num) (by norm_num)
    (n := 20) (β := 16) (T := 108) (gammaNum := 2907) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCert_16
    (lnAlphaHi := 90853 / 131072) (by norm_num) lllLogSlope_3_4_le
    (cT_hi := 777 / 262144) (by norm_num) hcT
    6 1 (by omega) (8741 / 8192)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1B] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-20`, `β = 20`, `δ = 3/4`, `T = 1`, `γ = 1201 / 500` (`2.4020`). -/
theorem target_dim20_beta20_T1 :
    (∀ k, 1 ≤ k → k ≤ 20 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 20 1 ≤ (1201 : ℝ) / 500) ∧
    (∀ k, 1 ≤ k → k ≤ 20 → postInsertBoundCheck 20 k 20 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have h := bkzHermiteBound_le_rat_small (δ := (3 / 4))
    (n := 20) (β := 20) (T := 1) (gammaNum := 1201) (gammaDen := 500)
    (by omega) (by omega) (by omega) (by omega)
    (by norm_num [gammaBarRatFine])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1B] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-20`, `β = 20`, `δ = 99/100`, `T = 1`, `γ = 1201 / 500` (`2.4020`). -/
theorem target_dim20_beta20_99 :
    (∀ k, 1 ≤ k → k ≤ 20 →
      bkzHermiteBound gammaBarRatFine (99 / 100) k 20 1 ≤ (1201 : ℝ) / 500) ∧
    (∀ k, 1 ≤ k → k ≤ 20 → postInsertBoundCheck99 20 k 20 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck99_mono_k hkn (by decide)⟩
  have h := bkzHermiteBound_le_rat_small (δ := (99 / 100))
    (n := 20) (β := 20) (T := 1) (gammaNum := 1201) (gammaDen := 500)
    (by omega) (by omega) (by omega) (by omega)
    (by norm_num [gammaBarRatFine])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1B] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-24`, `β = 8`, `δ = 3/4`, `T = 135`, `γ = 702 / 125` (`5.6160`). -/
theorem target_dim24_beta8_T135 :
    (∀ k, 1 ≤ k → k ≤ 24 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 8 135 ≤ (702 : ℝ) / 125) ∧
    (∀ k, 1 ≤ k → k ≤ 24 → postInsertBoundCheck 24 k 8 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have hN : bkzN 24 8 = 23 := by decide
  have hcT : (1 - 1 / (bkzN 24 8 : ℝ)) ^ 135 ≤ ((163 / 65536 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 23) (T := 135) (by omega)
      (rLog := 11651 / 262144) (cT_hi := 163 / 65536) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (3 / 4)) (by norm_num) (by norm_num)
    (n := 24) (β := 8) (T := 135) (gammaNum := 702) (gammaDen := 125)
    (by omega) (by omega) (by omega) betaCert_8
    (lnAlphaHi := 90853 / 131072) (by norm_num) lllLogSlope_3_4_le
    (cT_hi := 163 / 65536) (by norm_num) hcT
    6 1 (by omega) (1767 / 1024)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1B] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-24`, `β = 16`, `δ = 3/4`, `T = 135`, `γ = 709 / 200` (`3.5450`). -/
theorem target_dim24_beta16_T135 :
    (∀ k, 1 ≤ k → k ≤ 24 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 16 135 ≤ (709 : ℝ) / 200) ∧
    (∀ k, 1 ≤ k → k ≤ 24 → postInsertBoundCheck 24 k 16 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have hN : bkzN 24 16 = 23 := by decide
  have hcT : (1 - 1 / (bkzN 24 16 : ℝ)) ^ 135 ≤ ((163 / 65536 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 23) (T := 135) (by omega)
      (rLog := 11651 / 262144) (cT_hi := 163 / 65536) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (3 / 4)) (by norm_num) (by norm_num)
    (n := 24) (β := 16) (T := 135) (gammaNum := 709) (gammaDen := 200)
    (by omega) (by omega) (by omega) betaCert_16
    (lnAlphaHi := 90853 / 131072) (by norm_num) lllLogSlope_3_4_le
    (cT_hi := 163 / 65536) (by norm_num) hcT
    6 1 (by omega) (20731 / 16384)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1B] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-28`, `β = 8`, `δ = 3/4`, `T = 170`, `γ = 1507 / 200` (`7.5350`). -/
theorem target_dim28_beta8_T170 :
    (∀ k, 1 ≤ k → k ≤ 28 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 8 170 ≤ (1507 : ℝ) / 200) ∧
    (∀ k, 1 ≤ k → k ≤ 28 → postInsertBoundCheck 28 k 8 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have hN : bkzN 28 8 = 28 := by decide
  have hcT : (1 - 1 / (bkzN 28 8 : ℝ)) ^ 170 ≤ ((17 / 8192 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 28) (T := 170) (by omega)
      (rLog := 2383 / 65536) (cT_hi := 17 / 8192) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (3 / 4)) (by norm_num) (by norm_num)
    (n := 28) (β := 8) (T := 170) (gammaNum := 1507) (gammaDen := 200)
    (by omega) (by omega) (by omega) betaCert_8
    (lnAlphaHi := 90853 / 131072) (by norm_num) lllLogSlope_3_4_le
    (cT_hi := 17 / 8192) (by norm_num) hcT
    6 2 (by omega) (33087 / 16384)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1B] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-28`, `β = 16`, `δ = 3/4`, `T = 164`, `γ = 4333 / 1000` (`4.3330`). -/
theorem target_dim28_beta16_T164 :
    (∀ k, 1 ≤ k → k ≤ 28 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 16 164 ≤ (4333 : ℝ) / 1000) ∧
    (∀ k, 1 ≤ k → k ≤ 28 → postInsertBoundCheck 28 k 16 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have hN : bkzN 28 16 = 27 := by decide
  have hcT : (1 - 1 / (bkzN 28 16 : ℝ)) ^ 164 ≤ ((1077 / 524288 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 27) (T := 164) (by omega)
      (rLog := 2473 / 65536) (cT_hi := 1077 / 524288) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      7 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (3 / 4)) (by norm_num) (by norm_num)
    (n := 28) (β := 16) (T := 164) (gammaNum := 4333) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCert_16
    (lnAlphaHi := 90853 / 131072) (by norm_num) lllLogSlope_3_4_le
    (cT_hi := 1077 / 524288) (by norm_num) hcT
    8 2 (by omega) (384369 / 262144)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1B] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-32`, `β = 4`, `δ = 3/4`, `T = 538`, `γ = 2113 / 100` (`21.1300`). -/
theorem target_dim32_beta4_T538 :
    (∀ k, 1 ≤ k → k ≤ 32 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 4 538 ≤ (2113 : ℝ) / 100) ∧
    (∀ k, 1 ≤ k → k ≤ 32 → postInsertBoundCheck 32 k 4 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have hN : bkzN 32 4 = 86 := by decide
  have hcT : (1 - 1 / (bkzN 32 4 : ℝ)) ^ 538 ≤ ((61 / 32768 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 86) (T := 538) (by omega)
      (rLog := 3065 / 262144) (cT_hi := 61 / 32768) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (3 / 4)) (by norm_num) (by norm_num)
    (n := 32) (β := 4) (T := 538) (gammaNum := 2113) (gammaDen := 100)
    (by omega) (by omega) (by omega) betaCert_4
    (lnAlphaHi := 90853 / 131072) (by norm_num) lllLogSlope_3_4_le
    (cT_hi := 61 / 32768) (by norm_num) hcT
    6 2 (by omega) (49981 / 16384)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1B] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-32`, `β = 8`, `δ = 3/4`, `T = 230`, `γ = 253 / 25` (`10.1200`). -/
theorem target_dim32_beta8_T230 :
    (∀ k, 1 ≤ k → k ≤ 32 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 8 230 ≤ (253 : ℝ) / 25) ∧
    (∀ k, 1 ≤ k → k ≤ 32 → postInsertBoundCheck 32 k 8 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have hN : bkzN 32 8 = 37 := by decide
  have hcT : (1 - 1 / (bkzN 32 8 : ℝ)) ^ 230 ≤ ((483 / 262144 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 37) (T := 230) (by omega)
      (rLog := 7181 / 262144) (cT_hi := 483 / 262144) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (3 / 4)) (by norm_num) (by norm_num)
    (n := 32) (β := 8) (T := 230) (gammaNum := 253) (gammaDen := 25)
    (by omega) (by omega) (by omega) betaCert_8
    (lnAlphaHi := 90853 / 131072) (by norm_num) lllLogSlope_3_4_le
    (cT_hi := 483 / 262144) (by norm_num) hcT
    6 2 (by omega) (37917 / 16384)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1B] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-32`, `β = 12`, `δ = 3/4`, `T = 192`, `γ = 6813 / 1000` (`6.8130`). -/
theorem target_dim32_beta12_T192 :
    (∀ k, 1 ≤ k → k ≤ 32 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 12 192 ≤ (6813 : ℝ) / 1000) ∧
    (∀ k, 1 ≤ k → k ≤ 32 → postInsertBoundCheck 32 k 12 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have hN : bkzN 32 12 = 31 := by decide
  have hcT : (1 - 1 / (bkzN 32 12 : ℝ)) ^ 192 ≤ ((243 / 131072 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 31) (T := 192) (by omega)
      (rLog := 4297 / 131072) (cT_hi := 243 / 131072) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (3 / 4)) (by norm_num) (by norm_num)
    (n := 32) (β := 12) (T := 192) (gammaNum := 6813) (gammaDen := 1000)
    (by omega) (by omega) (by omega) betaCert_12
    (lnAlphaHi := 90853 / 131072) (by norm_num) lllLogSlope_3_4_le
    (cT_hi := 243 / 131072) (by norm_num) hcT
    6 1 (by omega) (31437 / 16384)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1B] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-36`, `β = 4`, `δ = 3/4`, `T = 690`, `γ = 3127 / 100` (`31.2700`). -/
theorem target_dim36_beta4_T690 :
    (∀ k, 1 ≤ k → k ≤ 36 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 4 690 ≤ (3127 : ℝ) / 100) ∧
    (∀ k, 1 ≤ k → k ≤ 36 → postInsertBoundCheck 36 k 4 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have hN : bkzN 36 4 = 108 := by decide
  have hcT : (1 - 1 / (bkzN 36 4 : ℝ)) ^ 690 ≤ ((215 / 131072 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 108) (T := 690) (by omega)
      (rLog := 19507 / 2097152) (cT_hi := 215 / 131072) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (3 / 4)) (by norm_num) (by norm_num)
    (n := 36) (β := 4) (T := 690) (gammaNum := 3127) (gammaDen := 100)
    (by omega) (by omega) (by omega) betaCert_4
    (lnAlphaHi := 90853 / 131072) (by norm_num) lllLogSlope_3_4_le
    (cT_hi := 215 / 131072) (by norm_num) hcT
    6 2 (by omega) (56401 / 16384)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1B] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-36`, `β = 8`, `δ = 3/4`, `T = 299`, `γ = 1359 / 100` (`13.5900`). -/
theorem target_dim36_beta8_T299 :
    (∀ k, 1 ≤ k → k ≤ 36 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 8 299 ≤ (1359 : ℝ) / 100) ∧
    (∀ k, 1 ≤ k → k ≤ 36 → postInsertBoundCheck 36 k 8 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have hN : bkzN 36 8 = 47 := by decide
  have hcT : (1 - 1 / (bkzN 36 8 : ℝ)) ^ 299 ≤ ((213 / 131072 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 47) (T := 299) (by omega)
      (rLog := 1409 / 65536) (cT_hi := 213 / 131072) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (3 / 4)) (by norm_num) (by norm_num)
    (n := 36) (β := 8) (T := 299) (gammaNum := 1359) (gammaDen := 100)
    (by omega) (by omega) (by omega) betaCert_8
    (lnAlphaHi := 90853 / 131072) (by norm_num) lllLogSlope_3_4_le
    (cT_hi := 213 / 131072) (by norm_num) hcT
    6 2 (by omega) (10687 / 4096)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1B] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-36`, `β = 20`, `δ = 3/4`, `T = 222`, `γ = 669 / 125` (`5.3520`). -/
theorem target_dim36_beta20_T222 :
    (∀ k, 1 ≤ k → k ≤ 36 →
      bkzHermiteBound gammaBarRatFine (3 / 4) k 20 222 ≤ (669 : ℝ) / 125) ∧
    (∀ k, 1 ≤ k → k ≤ 36 → postInsertBoundCheck 36 k 20 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck_mono_k hkn (by decide)⟩
  have hN : bkzN 36 20 = 35 := by decide
  have hcT : (1 - 1 / (bkzN 36 20 : ℝ)) ^ 222 ≤ ((423 / 262144 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 35) (T := 222) (by omega)
      (rLog := 7597 / 262144) (cT_hi := 423 / 262144) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (3 / 4)) (by norm_num) (by norm_num)
    (n := 36) (β := 20) (T := 222) (gammaNum := 669) (gammaDen := 125)
    (by omega) (by omega) (by omega) betaCert_20
    (lnAlphaHi := 90853 / 131072) (by norm_num) lllLogSlope_3_4_le
    (cT_hi := 423 / 262144) (by norm_num) hcT
    6 1 (by omega) (109933 / 65536)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave1B] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-36`, `β = 20`, `δ = 99/100`, `T = 194`, `γ = 669 / 125` (`5.3520`). -/
theorem target_dim36_beta20_99 :
    (∀ k, 1 ≤ k → k ≤ 36 →
      bkzHermiteBound gammaBarRatFine (99 / 100) k 20 194 ≤ (669 : ℝ) / 125) ∧
    (∀ k, 1 ≤ k → k ≤ 36 → postInsertBoundCheck99 36 k 20 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck99_mono_k hkn (by decide)⟩
  have hN : bkzN 36 20 = 35 := by decide
  have hcT : (1 - 1 / (bkzN 36 20 : ℝ)) ^ 194 ≤ ((481 / 131072 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 35) (T := 194) (by omega)
      (rLog := 7597 / 262144) (cT_hi := 481 / 131072) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 2
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 36) (β := 20) (T := 194) (gammaNum := 669) (gammaDen := 125)
    (by omega) (by omega) (by omega) betaCert_20
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 481 / 131072) (by norm_num) hcT
    6 1 (by omega) (13741 / 8192)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave2] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-64`, `β = 8`, `δ = 99/100`, `T = 905`, `γ = 215 / 2` (`107.5000`). -/
theorem target_dim64_beta8_99 :
    (∀ k, 1 ≤ k → k ≤ 64 →
      bkzHermiteBound gammaBarRatFine (99 / 100) k 8 905 ≤ (215 : ℝ) / 2) ∧
    (∀ k, 1 ≤ k → k ≤ 64 → postInsertBoundCheck99 64 k 8 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck99_mono_k hkn (by decide)⟩
  have hN : bkzN 64 8 = 147 := by decide
  have hcT : (1 - 1 / (bkzN 64 8 : ℝ)) ^ 905 ≤ ((547 / 262144 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 147) (T := 905) (by omega)
      (rLog := 7157 / 1048576) (cT_hi := 547 / 262144) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 64) (β := 8) (T := 905) (gammaNum := 215) (gammaDen := 2)
    (by omega) (by omega) (by omega) betaCert_8
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 547 / 262144) (by norm_num) hcT
    6 3 (by omega) (38317 / 8192)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave2] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-64`, `β = 16`, `δ = 99/100`, `T = 628`, `γ = 686 / 25` (`27.4400`). -/
theorem target_dim64_beta16_99 :
    (∀ k, 1 ≤ k → k ≤ 64 →
      bkzHermiteBound gammaBarRatFine (99 / 100) k 16 628 ≤ (686 : ℝ) / 25) ∧
    (∀ k, 1 ≤ k → k ≤ 64 → postInsertBoundCheck99 64 k 16 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck99_mono_k hkn (by decide)⟩
  have hN : bkzN 64 16 = 69 := by decide
  have hcT : (1 - 1 / (bkzN 64 16 : ℝ)) ^ 628 ≤ ((29 / 262144 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 69) (T := 628) (by omega)
      (rLog := 3825 / 262144) (cT_hi := 29 / 262144) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 64) (β := 16) (T := 628) (gammaNum := 686) (gammaDen := 25)
    (by omega) (by omega) (by omega) betaCert_16
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 29 / 262144) (by norm_num) hcT
    6 2 (by omega) (13565 / 4096)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave2] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-64`, `β = 20`, `δ = 99/100`, `T = 387`, `γ = 1901 / 100` (`19.0100`). -/
theorem target_dim64_beta20_99 :
    (∀ k, 1 ≤ k → k ≤ 64 →
      bkzHermiteBound gammaBarRatFine (99 / 100) k 20 387 ≤ (1901 : ℝ) / 100) ∧
    (∀ k, 1 ≤ k → k ≤ 64 → postInsertBoundCheck99 64 k 20 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck99_mono_k hkn (by decide)⟩
  have hN : bkzN 64 20 = 63 := by decide
  have hcT : (1 - 1 / (bkzN 64 20 : ℝ)) ^ 387 ≤ ((539 / 262144 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 63) (T := 387) (by omega)
      (rLog := 4193 / 262144) (cT_hi := 539 / 262144) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 64) (β := 20) (T := 387) (gammaNum := 1901) (gammaDen := 100)
    (by omega) (by omega) (by omega) betaCert_20
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 539 / 262144) (by norm_num) hcT
    6 2 (by omega) (48247 / 16384)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave2] Pre-certified Hermite bound & `< 2^80` entry bound for `dim-64`, `β = 24`, `δ = 99/100`, `T = 573`, `γ = 711 / 50` (`14.2200`). -/
theorem target_dim64_beta24_99 :
    (∀ k, 1 ≤ k → k ≤ 64 →
      bkzHermiteBound gammaBarRatFine (99 / 100) k 24 573 ≤ (711 : ℝ) / 50) ∧
    (∀ k, 1 ≤ k → k ≤ 64 → postInsertBoundCheck99 64 k 24 (2 ^ 80) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck99_mono_k hkn (by decide)⟩
  have hN : bkzN 64 24 = 63 := by decide
  have hcT : (1 - 1 / (bkzN 64 24 : ℝ)) ^ 573 ≤ ((29 / 262144 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 63) (T := 573) (by omega)
      (rLog := 4193 / 262144) (cT_hi := 29 / 262144) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 64) (β := 24) (T := 573) (gammaNum := 711) (gammaDen := 50)
    (by omega) (by omega) (by omega) betaCert_24
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 29 / 262144) (by norm_num) hcT
    6 2 (by omega) (1359 / 512)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave2] Pre-certified Hermite bound & `< 2^144` entry bound for `dim-128`, `β = 8`, `δ = 99/100`, `T = 4023`, `γ = 12227 / 1` (`12227.0000`). -/
theorem target_dim128_beta8_99 :
    (∀ k, 1 ≤ k → k ≤ 128 →
      bkzHermiteBound gammaBarRatFine (99 / 100) k 8 4023 ≤ (12227 : ℝ) / 1) ∧
    (∀ k, 1 ≤ k → k ≤ 128 → postInsertBoundCheck99 128 k 8 (2 ^ 144) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck99_mono_k hkn (by decide)⟩
  have hN : bkzN 128 8 = 586 := by decide
  have hcT : (1 - 1 / (bkzN 128 8 : ℝ)) ^ 4023 ≤ ((275 / 262144 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 586) (T := 4023) (by omega)
      (rLog := 895 / 524288) (cT_hi := 275 / 262144) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 128) (β := 8) (T := 4023) (gammaNum := 12227) (gammaDen := 1)
    (by omega) (by omega) (by omega) betaCert_8
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 275 / 262144) (by norm_num) hcT
    6 4 (by omega) (154195 / 16384)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave2] Pre-certified Hermite bound & `< 2^144` entry bound for `dim-128`, `β = 16`, `δ = 99/100`, `T = 2672`, `γ = 769 / 1` (`769.0000`). -/
theorem target_dim128_beta16_99 :
    (∀ k, 1 ≤ k → k ≤ 128 →
      bkzHermiteBound gammaBarRatFine (99 / 100) k 16 2672 ≤ (769 : ℝ) / 1) ∧
    (∀ k, 1 ≤ k → k ≤ 128 → postInsertBoundCheck99 128 k 16 (2 ^ 144) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck99_mono_k hkn (by decide)⟩
  have hN : bkzN 128 16 = 274 := by decide
  have hcT : (1 - 1 / (bkzN 128 16 : ℝ)) ^ 2672 ≤ ((17 / 262144 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 274) (T := 2672) (by omega)
      (rLog := 3833 / 1048576) (cT_hi := 17 / 262144) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 128) (β := 16) (T := 2672) (gammaNum := 769) (gammaDen := 1)
    (by omega) (by omega) (by omega) betaCert_16
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 17 / 262144) (by norm_num) hcT
    6 3 (by omega) (13609 / 2048)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave2] Pre-certified Hermite bound & `< 2^144` entry bound for `dim-128`, `β = 20`, `δ = 99/100`, `T = 1485`, `γ = 358 / 1` (`358.0000`). -/
theorem target_dim128_beta20_99 :
    (∀ k, 1 ≤ k → k ≤ 128 →
      bkzHermiteBound gammaBarRatFine (99 / 100) k 20 1485 ≤ (358 : ℝ) / 1) ∧
    (∀ k, 1 ≤ k → k ≤ 128 → postInsertBoundCheck99 128 k 20 (2 ^ 144) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck99_mono_k hkn (by decide)⟩
  have hN : bkzN 128 20 = 216 := by decide
  have hcT : (1 - 1 / (bkzN 128 20 : ℝ)) ^ 1485 ≤ ((269 / 262144 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 216) (T := 1485) (by omega)
      (rLog := 4865 / 1048576) (cT_hi := 269 / 262144) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 128) (β := 20) (T := 1485) (gammaNum := 358) (gammaDen := 1)
    (by omega) (by omega) (by omega) betaCert_20
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 269 / 262144) (by norm_num) hcT
    6 3 (by omega) (96345 / 16384)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-- [wave2] Pre-certified Hermite bound & `< 2^144` entry bound for `dim-128`, `β = 24`, `δ = 99/100`, `T = 1760`, `γ = 989 / 5` (`197.8000`). -/
theorem target_dim128_beta24_99 :
    (∀ k, 1 ≤ k → k ≤ 128 →
      bkzHermiteBound gammaBarRatFine (99 / 100) k 24 1760 ≤ (989 : ℝ) / 5) ∧
    (∀ k, 1 ≤ k → k ≤ 128 → postInsertBoundCheck99 128 k 24 (2 ^ 144) = true) := by
  refine ⟨?_, fun k _ hkn => postInsertBoundCheck99_mono_k hkn (by decide)⟩
  have hN : bkzN 128 24 = 179 := by decide
  have hcT : (1 - 1 / (bkzN 128 24 : ℝ)) ^ 1760 ≤ ((15 / 262144 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 179) (T := 1760) (by omega)
      (rLog := 11747 / 2097152) (cT_hi := 15 / 262144) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 3
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBound_le_rat_uniform (δ := (99 / 100)) (by norm_num) (by norm_num)
    (n := 128) (β := 24) (T := 1760) (gammaNum := 989) (gammaDen := 5)
    (by omega) (by omega) (by omega) betaCert_24
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 15 / 262144) (by norm_num) hcT
    6 3 (by omega) (21655 / 4096)
    (by omega)
    (by norm_num [gammaBarRatFine])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-! ## Section 4: `maxEnumNodes` Monotonicity & `2^140` Cycle-Budget Headroom Bounds -/

/-- `maxEnumNodes α s` is monotone in block size `s`. -/
theorem maxEnumNodes_mono {α : Rat} {s₁ s₂ : Nat} (hs : s₁ ≤ s₂) :
    maxEnumNodes α s₁ ≤ maxEnumNodes α s₂ := by
  induction s₂ with
  | zero =>
    have h0 : s₁ = 0 := Nat.le_zero.mp hs
    subst h0; exact le_rfl
  | succ u ih =>
    rcases Nat.eq_or_lt_of_le hs with rfl | hlt
    · exact le_rfl
    · have h1 := ih (Nat.le_of_lt_succ hlt)
      have hb : 1 ≤ levelBranchBound α u := Nat.succ_le_succ (Nat.zero_le _)
      have hstep : maxEnumNodes α u ≤ maxEnumNodes α (u + 1) := by
        rw [show maxEnumNodes α (u + 1) = 1 + levelBranchBound α u * maxEnumNodes α u from rfl]
        calc
          maxEnumNodes α u = 1 * maxEnumNodes α u := (Nat.one_mul _).symm
          _ ≤ levelBranchBound α u * maxEnumNodes α u := Nat.mul_le_mul_right _ hb
          _ ≤ 1 + levelBranchBound α u * maxEnumNodes α u := Nat.le_add_left _ _
      exact h1.trans hstep

private theorem levelBranchBound_le_of_lt_sq {α : Rat} {a b u k : Nat}
    (hnum : α.num.toNat = a) (hden : α.den = b)
    (h : 4 * a ^ u < (k + 1) ^ 2 * b ^ u) :
    levelBranchBound α u ≤ k + 1 := by
  unfold levelBranchBound
  rw [hnum, hden]
  have hlt : 4 * a ^ u / b ^ u < (k + 1) * (k + 1) := by
    rcases Nat.eq_zero_or_pos (b ^ u) with h0 | hpos
    · rw [h0] at h; omega
    · exact (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [pow_two] using h)
  have hsq : Nat.sqrt (4 * a ^ u / b ^ u) < k + 1 := Nat.sqrt_lt.mpr hlt
  omega

private def maxEnumNodesUpper (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | u + 1 => 1 + f u * maxEnumNodesUpper f u

private theorem maxEnumNodes_le_upper (α : Rat) (f : Nat → Nat) (s : Nat)
    (hf : ∀ u < s, levelBranchBound α u ≤ f u) :
    maxEnumNodes α s ≤ maxEnumNodesUpper f s := by
  induction s with
  | zero => exact le_rfl
  | succ u ih =>
    rw [show maxEnumNodes α (u + 1) = 1 + levelBranchBound α u * maxEnumNodes α u from rfl,
      show maxEnumNodesUpper f (u + 1) = 1 + f u * maxEnumNodesUpper f u from rfl]
    have h1 := hf u (Nat.lt_succ_self u)
    have h2 := ih (fun v hv => hf v (Nat.lt_trans hv (Nat.lt_succ_self u)))
    exact Nat.add_le_add_left (Nat.mul_le_mul h1 h2) 1

private theorem two_rat_num_toNat : ((2 : Rat).num).toNat = 2 := by norm_num
private theorem two_rat_den : (2 : Rat).den = 1 := by norm_num
private theorem alpha99_rat_num_toNat : (((50 / 37 : Rat)).num).toNat = 50 := by norm_num
private theorem alpha99_rat_den : ((50 / 37 : Rat)).den = 37 := by norm_num

private def branchUpper2 : Nat → Nat
  | 0 => 3 | 1 => 3 | 2 => 5 | 3 => 6 | 4 => 9 | 5 => 12 | 6 => 17 | 7 => 23 | 8 => 33 | 9 => 46
  | 10 => 65 | 11 => 91 | 12 => 129 | 13 => 182 | 14 => 257 | 15 => 363 | 16 => 513 | 17 => 725
  | 18 => 1025 | 19 => 1449 | _ => 0

private def branchUpper99 : Nat → Nat
  | 0 => 3 | 1 => 3 | 2 => 3 | 3 => 4 | 4 => 4 | 5 => 5 | 6 => 5 | 7 => 6 | 8 => 7 | 9 => 8
  | 10 => 10 | 11 => 11 | 12 => 13 | 13 => 15 | 14 => 17 | 15 => 20 | 16 => 23 | 17 => 26
  | 18 => 31 | 19 => 35 | 20 => 41 | 21 => 48 | 22 => 55 | 23 => 64 | _ => 0

private theorem levelBranchBound_two_le (u : Nat) (hu : u < 20) :
    levelBranchBound 2 u ≤ branchUpper2 u := by
  interval_cases u <;>
    exact levelBranchBound_le_of_lt_sq two_rat_num_toNat two_rat_den (by decide)

private theorem levelBranchBound_99_le (u : Nat) (hu : u < 24) :
    levelBranchBound (50 / 37) u ≤ branchUpper99 u := by
  interval_cases u <;>
    exact levelBranchBound_le_of_lt_sq alpha99_rat_num_toNat alpha99_rat_den (by decide)

private theorem maxEnumNodes_two_le (s : Nat) (hs : s ≤ 20) :
    maxEnumNodes 2 s ≤ maxEnumNodesUpper branchUpper2 s :=
  maxEnumNodes_le_upper 2 branchUpper2 s (fun u hu => levelBranchBound_two_le u (by omega))

private theorem maxEnumNodes_99_le (s : Nat) (hs : s ≤ 24) :
    maxEnumNodes (50 / 37) s ≤ maxEnumNodesUpper branchUpper99 s :=
  maxEnumNodes_le_upper (50 / 37) branchUpper99 s (fun u hu => levelBranchBound_99_le u (by omega))

/-- Verified per-block node bounds at `δ = 3/4` (`α = 2`) for `β ∈ {3, 4, 6, 8, 12, 16, 20}`. -/
theorem maxEnumNodes_threeQuarters_bounds :
    maxEnumNodes 2 3 < 2 ^ 7 ∧
    maxEnumNodes 2 4 < 2 ^ 9 ∧
    maxEnumNodes 2 6 < 2 ^ 16 ∧
    maxEnumNodes 2 8 < 2 ^ 25 ∧
    maxEnumNodes 2 12 < 2 ^ 48 ∧
    maxEnumNodes 2 16 < 2 ^ 79 ∧
    maxEnumNodes 2 20 < 2 ^ 118 := by
  refine ⟨
    Nat.lt_of_le_of_lt (maxEnumNodes_two_le 3 (by omega)) (by decide),
    Nat.lt_of_le_of_lt (maxEnumNodes_two_le 4 (by omega)) (by decide),
    Nat.lt_of_le_of_lt (maxEnumNodes_two_le 6 (by omega)) (by decide),
    Nat.lt_of_le_of_lt (maxEnumNodes_two_le 8 (by omega)) (by decide),
    Nat.lt_of_le_of_lt (maxEnumNodes_two_le 12 (by omega)) (by decide),
    Nat.lt_of_le_of_lt (maxEnumNodes_two_le 16 (by omega)) (by decide),
    Nat.lt_of_le_of_lt (maxEnumNodes_two_le 20 (by omega)) (by decide)⟩

/-- Verified per-block node bounds at `δ = 99/100` (`α = 50/37`) for `β ∈ {8, 16, 20, 24}`:
even `BKZ-24` visits `< 2^88` nodes per block, giving `> 34` bits of cycle headroom under `2^140`
across all `dim-64` and `dim-128` tours! -/
theorem maxEnumNodes_99_100_bounds :
    maxEnumNodes (50 / 37) 8 < 2 ^ 17 ∧
    maxEnumNodes (50 / 37) 16 < 2 ^ 46 ∧
    maxEnumNodes (50 / 37) 20 < 2 ^ 65 ∧
    maxEnumNodes (50 / 37) 24 < 2 ^ 88 := by
  refine ⟨
    Nat.lt_of_le_of_lt (maxEnumNodes_99_le 8 (by omega)) (by decide),
    Nat.lt_of_le_of_lt (maxEnumNodes_99_le 16 (by omega)) (by decide),
    Nat.lt_of_le_of_lt (maxEnumNodes_99_le 20 (by omega)) (by decide),
    Nat.lt_of_le_of_lt (maxEnumNodes_99_le 24 (by omega)) (by decide)⟩

/-- Verified worst-case total enumeration node count `T * (n - 1) * maxEnumNodes α β` across
all heavy Wave-1B and Wave-2 targets, leaving `> 18` bits (for `3/4` `β=20` `T=1`) to `> 35` bits
(for `99/100` `BKZ-24` on `dim-128`) of per-node cycle headroom strictly below `2^140`. -/
theorem totalEnumNodes_headroom_2_pow_140 :
    1 * 19 * maxEnumNodes 2 20 < 2 ^ 122 ∧
    1 * 19 * maxEnumNodes (50 / 37) 20 < 2 ^ 69 ∧
    194 * 35 * maxEnumNodes (50 / 37) 20 < 2 ^ 78 ∧
    905 * 63 * maxEnumNodes (50 / 37) 8 < 2 ^ 33 ∧
    628 * 63 * maxEnumNodes (50 / 37) 16 < 2 ^ 61 ∧
    387 * 63 * maxEnumNodes (50 / 37) 20 < 2 ^ 80 ∧
    573 * 63 * maxEnumNodes (50 / 37) 24 < 2 ^ 103 ∧
    4023 * 127 * maxEnumNodes (50 / 37) 8 < 2 ^ 36 ∧
    2672 * 127 * maxEnumNodes (50 / 37) 16 < 2 ^ 64 ∧
    1485 * 127 * maxEnumNodes (50 / 37) 20 < 2 ^ 83 ∧
    1760 * 127 * maxEnumNodes (50 / 37) 24 < 2 ^ 105 := by
  refine ⟨
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (maxEnumNodes_two_le 20 (by omega))) (by decide),
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (maxEnumNodes_99_le 20 (by omega))) (by decide),
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (maxEnumNodes_99_le 20 (by omega))) (by decide),
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (maxEnumNodes_99_le 8 (by omega))) (by decide),
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (maxEnumNodes_99_le 16 (by omega))) (by decide),
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (maxEnumNodes_99_le 20 (by omega))) (by decide),
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (maxEnumNodes_99_le 24 (by omega))) (by decide),
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (maxEnumNodes_99_le 8 (by omega))) (by decide),
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (maxEnumNodes_99_le 16 (by omega))) (by decide),
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (maxEnumNodes_99_le 20 (by omega))) (by decide),
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (maxEnumNodes_99_le 24 (by omega))) (by decide)⟩

/-- Leading Gram determinant expressed as a product of GSO squared norms over `Finset.range j`. -/
private theorem gramDet_eq_prod_range {k : Nat} (B : Hex.Matrix Int k k) :
    ∀ (j : Nat) (hj : j ≤ k),
      (Hex.GramSchmidt.Int.gramDet B j hj : Rat) =
        ∏ i ∈ Finset.range j,
          if h : i < k then ((Hex.GramSchmidt.Int.basis B).row ⟨i, h⟩).normSq else 1
  | 0, _ => by simp [Hex.GramSchmidt.Int.gramDet_zero]
  | j + 1, hj => by
    rw [Hex.GramSchmidt.Int.gramDet_succ_rat B j hj,
      ← Hex.GramSchmidt.Int.gramDet_eq_prod_normSq_uncond B j (Nat.le_of_succ_le hj),
      gramDet_eq_prod_range B j (Nat.le_of_succ_le hj),
      Finset.prod_range_succ]
    simp only [Nat.lt_of_succ_le hj, ↓reduceDIte]

/-- Hadamard inequality on an input basis: every GSO squared norm is at most the corresponding
row squared norm `bkzRowNorm B₀ i`. -/
private theorem gso_normSq_le_rowNorm {k : Nat} (B₀ : Hex.Matrix Int k k) (i : Fin k) :
    ((Hex.GramSchmidt.Int.basis B₀).row i).normSq ≤ (bkzRowNorm B₀ i : Rat) := by
  let ei : _root_.Vector Int k := _root_.Vector.ofFn (fun t : Fin k => if t = i then 1 else 0)
  have hei_mul : Hex.Matrix.vecMul ei B₀ = B₀.row i := by
    apply _root_.Vector.ext
    intro col hcol
    let c : Fin k := ⟨col, hcol⟩
    change (Hex.Matrix.vecMul ei B₀)[c] = (B₀.row i)[c]
    rw [vecMul_entry_cert]
    rw [Finset.sum_eq_single i]
    · have h1 : ei[i] = 1 := by simp [ei]
      rw [h1, one_mul]
    · intro j _ hj
      have h0 : ei[j] = 0 := by simp [ei, hj]
      rw [h0, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  let uRat : _root_.Vector Rat k := _root_.Vector.map (fun x : Int => (x : Rat)) ei
  let w : _root_.Vector Rat k := Hex.Matrix.vecMul uRat (Hex.GramSchmidt.Int.coeffs B₀)
  have hrecon :
      _root_.Vector.map (fun x : Int => (x : Rat)) (B₀.row i) =
        Hex.Matrix.vecMul w (Hex.GramSchmidt.Int.basis B₀) := by
    rw [← hei_mul]
    exact Hex.GramSchmidt.Int.vecMul_basis_coeffs_reconstruction B₀ ei
  have horth : ∀ a b : Fin k, a ≠ b →
      ((Hex.GramSchmidt.Int.basis B₀).row a).dotProduct ((Hex.GramSchmidt.Int.basis B₀).row b) = 0 :=
    fun a b hab =>
      Hex.GramSchmidt.Int.basis_orthogonal B₀ a.val b.val a.isLt b.isLt (fun h => hab (Fin.ext h))
  have hnorm_eq :
      (bkzRowNorm B₀ i : Rat) =
        ∑ t : Fin k, w[t] ^ 2 * ((Hex.GramSchmidt.Int.basis B₀).row t).normSq := by
    rw [bkzRowNorm_eq, ← Hex.GramSchmidt.Int.normSq_map_intCast, hrecon,
      Hex.GramSchmidt.normSq_vecMul_of_orthogonal (Hex.GramSchmidt.Int.basis B₀) w horth]
    simpa only [pow_two] using fold_sum_cert (fun t : Fin k =>
      w[t] * w[t] * ((Hex.GramSchmidt.Int.basis B₀).row t).normSq)
  have hw_i : w[i] = 1 := by
    dsimp only [w]
    rw [vecMul_entry_cert, Finset.sum_eq_single i]
    · have hu : uRat[i] = 1 := by
        change (_root_.Vector.map (fun x : Int => (x : Rat)) ei)[i.val] = 1
        rw [_root_.Vector.getElem_map _ i.isLt]; simp [ei]
      have hdiag : ((Hex.GramSchmidt.Int.coeffs B₀).row i)[i] = 1 :=
        Hex.GramSchmidt.Int.coeffs_diag B₀ i.val i.isLt
      rw [hu, hdiag, one_mul]
    · intro t _ ht
      have hu : uRat[t] = 0 := by
        change (_root_.Vector.map (fun x : Int => (x : Rat)) ei)[t.val] = 0
        rw [_root_.Vector.getElem_map _ t.isLt]; simp [ei, ht]
      rw [hu, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  have hsingle :
      w[i] ^ 2 * ((Hex.GramSchmidt.Int.basis B₀).row i).normSq ≤ (bkzRowNorm B₀ i : Rat) := by
    rw [hnorm_eq]
    exact Finset.single_le_sum
      (fun t _ => mul_nonneg (sq_nonneg _) (basis_normSq_nonneg_cert B₀ t))
      (Finset.mem_univ i)
  simpa only [hw_i, one_pow, one_mul] using hsingle

/-- **Sharp Hadamard–LLL Leading Determinant Bound (`dim ≤ 64`, `entryBits ≤ 17`)**:
for ANY `(99/100, 1/2)`-LLL-reduced basis `B` of the same lattice as an input basis `B₀` with
`k ≤ 64` and `bkzRowNorm B₀ r ≤ 2^40`, every leading Gram determinant satisfies
`gramDet B j ≤ 2^(40 * k) ≤ 2^2560` (`81` 32-bit limbs instead of `369`!). -/
theorem lll_reduced_gramDet_le_two_pow_40 {k : Nat} (B₀ B : Hex.Matrix Int k k)
    (hk1 : 1 ≤ k) (hk64 : k ≤ 64)
    (hfull : Hex.GramSchmidt.Int.gramDet B k le_rfl = Hex.GramSchmidt.Int.gramDet B₀ k le_rfl)
    (hA₀ : ∀ r : Fin k, bkzRowNorm B₀ r ≤ (2 : Int) ^ 40)
    (hred : Hex.isLLLReduced B (99 / 100) (1 / 2))
    (j : Nat) (hj : j ≤ k) :
    Hex.GramSchmidt.Int.gramDet B j hj ≤ (2 : Int) ^ (40 * k) := by
  let g : Nat → Rat := fun i =>
    if h : i < k then ((Hex.GramSchmidt.Int.basis B).row ⟨i, h⟩).normSq else 1
  have hg_nn : ∀ i, 0 ≤ g i := fun i => by
    dsimp [g]; split_ifs with h
    · exact basis_normSq_nonneg_cert B ⟨i, h⟩
    · norm_num
  -- Step 1: Full determinant `gramDet B k = gramDet B₀ k ≤ (2^40)^k`.
  have hdk_le : (Hex.GramSchmidt.Int.gramDet B k le_rfl : Rat) ≤ ((2 : Rat) ^ 40) ^ k := by
    rw [hfull, gramDet_eq_prod_range B₀ k le_rfl]
    calc ∏ i ∈ Finset.range k,
            (if h : i < k then ((Hex.GramSchmidt.Int.basis B₀).row ⟨i, h⟩).normSq else 1)
        ≤ ∏ _i ∈ Finset.range k, ((2 : Rat) ^ 40) := by
          refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i hi => ?_)
          · split_ifs with h
            · exact basis_normSq_nonneg_cert B₀ ⟨i, h⟩
            · norm_num
          · have hik : i < k := Finset.mem_range.mp hi
            simp only [hik, ↓reduceDIte]
            exact (gso_normSq_le_rowNorm B₀ ⟨i, hik⟩).trans (by exact_mod_cast hA₀ ⟨i, hik⟩)
      _ = ((2 : Rat) ^ 40) ^ k := by simp
  -- Step 2: Split `gramDet B k = P₁ * P₂` at `j`.
  let P₁ : Rat := ∏ i ∈ Finset.range j, g i
  let P₂ : Rat := ∏ m ∈ Finset.Ico j k, g m
  have hP₁_eq : (Hex.GramSchmidt.Int.gramDet B j hj : Rat) = P₁ := gramDet_eq_prod_range B j hj
  have hP₁_nn : 0 ≤ P₁ := Finset.prod_nonneg fun i _ => hg_nn i
  have hP₂_nn : 0 ≤ P₂ := Finset.prod_nonneg fun i _ => hg_nn i
  have hsplit : P₁ * P₂ = (Hex.GramSchmidt.Int.gramDet B k le_rfl : Rat) := by
    rw [gramDet_eq_prod_range B k le_rfl]
    exact Finset.prod_range_mul_prod_Ico g hj
  -- Step 3: For every `i < j ≤ m < k`, Lovász telescoping gives `g i ≤ 2^40 * g m`.
  have h50_le : (50 / 37 : Rat) ^ 63 ≤ (2 : Rat) ^ 40 := by norm_num
  have hpair : ∀ i ∈ Finset.range j, ∀ m ∈ Finset.Ico j k, g i ≤ (2 : Rat) ^ 40 * g m := by
    intro i hi m hm
    have hij : i < j := Finset.mem_range.mp hi
    have hjm : j ≤ m := (Finset.mem_Ico.mp hm).1
    have hmk : m < k := (Finset.mem_Ico.mp hm).2
    have hδη : (1 / 2 : Rat) * (1 / 2) < 99 / 100 := by norm_num
    have htele := Hex.Internal.LLLCore.teleBoundAdd B hred hδη i (m - i) (by omega)
    have hα_eq : (1 : Rat) / ((99 : Rat) / 100 - (1 / 2) * (1 / 2)) = 50 / 37 := by norm_num
    rw [hα_eq] at htele
    have hfin1 : (⟨i, by omega⟩ : Fin k) = ⟨i, by omega⟩ := rfl
    have hfin2 : (⟨i + (m - i), by omega⟩ : Fin k) = ⟨m, hmk⟩ := Fin.ext (by dsimp; omega)
    rw [hfin2] at htele
    have hpow : (50 / 37 : Rat) ^ (m - i) ≤ (2 : Rat) ^ 40 :=
      (pow_le_pow_right₀ (by norm_num) (by omega : m - i ≤ 63)).trans h50_le
    dsimp only [g]
    have hik : i < k := by omega
    simp only [hik, hmk, ↓reduceDIte]
    exact htele.trans (mul_le_mul_of_nonneg_right hpow (basis_normSq_nonneg_cert B ⟨m, hmk⟩))
  -- Step 4: Multiply over `i < j` and `j ≤ m < k`: `P₁^(k - j) ≤ (2^40)^(j * (k - j)) * P₂^j`.
  have hP₁_for_m : ∀ m ∈ Finset.Ico j k, P₁ ≤ ((2 : Rat) ^ 40) ^ j * (g m) ^ j := by
    intro m hm
    calc P₁ = ∏ i ∈ Finset.range j, g i := rfl
      _ ≤ ∏ _i ∈ Finset.range j, ((2 : Rat) ^ 40 * g m) :=
          Finset.prod_le_prod₀ (fun i _ => hg_nn i) (fun i hi => hpair i hi m hm)
      _ = ((2 : Rat) ^ 40 * g m) ^ j := by simp
      _ = ((2 : Rat) ^ 40) ^ j * (g m) ^ j := mul_pow _ _ _
  have hP₁_pow_kj : P₁ ^ (k - j) ≤ ((2 : Rat) ^ 40) ^ (j * (k - j)) * P₂ ^ j := by
    calc P₁ ^ (k - j)
        = ∏ _m ∈ Finset.Ico j k, P₁ := by rw [Finset.prod_const, Nat.card_Ico]
      _ ≤ ∏ m ∈ Finset.Ico j k, (((2 : Rat) ^ 40) ^ j * (g m) ^ j) :=
          Finset.prod_le_prod₀ (fun _ _ => hP₁_nn) hP₁_for_m
      _ = (∏ _m ∈ Finset.Ico j k, ((2 : Rat) ^ 40) ^ j) * (∏ m ∈ Finset.Ico j k, (g m) ^ j) :=
          Finset.prod_mul_distrib
      _ = (((2 : Rat) ^ 40) ^ j) ^ (k - j) * (∏ m ∈ Finset.Ico j k, g m) ^ j := by
          rw [Finset.prod_const, Nat.card_Ico, Finset.prod_pow]
      _ = ((2 : Rat) ^ 40) ^ (j * (k - j)) * P₂ ^ j := by rw [← pow_mul]
  -- Step 5: Multiply by `P₁^j` to obtain `P₁^k ≤ ((2^40)^k)^k`, hence `P₁ ≤ 2^(40 * k)`.
  have hP₁_pow_k : P₁ ^ k ≤ (((2 : Rat) ^ 40) ^ k) ^ k := by
    have hk_eq : k = (k - j) + j := by omega
    have hexp_le : j * (k - j) + k * j ≤ k * k := by
      have : j * (k - j) + k * j + (k - j) * (k - j) = k * k := by
        zify [hj]; ring
      omega
    calc P₁ ^ k = P₁ ^ (k - j) * P₁ ^ j := by conv_lhs => rw [hk_eq, pow_add]
      _ ≤ (((2 : Rat) ^ 40) ^ (j * (k - j)) * P₂ ^ j) * P₁ ^ j :=
          mul_le_mul_of_nonneg_right hP₁_pow_kj (pow_nonneg hP₁_nn j)
      _ = ((2 : Rat) ^ 40) ^ (j * (k - j)) * (P₁ * P₂) ^ j := by
          rw [mul_assoc, ← mul_pow, mul_comm P₂ P₁]
      _ ≤ ((2 : Rat) ^ 40) ^ (j * (k - j)) * (((2 : Rat) ^ 40) ^ k) ^ j := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by rw [← hsplit]; exact mul_nonneg hP₁_nn hP₂_nn) hdk_le j)
            (by positivity)
      _ = ((2 : Rat) ^ 40) ^ (j * (k - j) + k * j) := by
          rw [← pow_mul ((2 : Rat) ^ 40), ← pow_add]
      _ ≤ ((2 : Rat) ^ 40) ^ (k * k) := pow_le_pow_right₀ (by norm_num) hexp_le
      _ = (((2 : Rat) ^ 40) ^ k) ^ k := by rw [pow_mul]
  have hP₁_le : P₁ ≤ ((2 : Rat) ^ 40) ^ k := by
    by_contra hgt
    push Not at hgt
    have hpow_gt : (((2 : Rat) ^ 40) ^ k) ^ k < P₁ ^ k :=
      pow_lt_pow_left₀ hgt (by positivity) (by omega : k ≠ 0)
    linarith
  have hrat : (Hex.GramSchmidt.Int.gramDet B j hj : Rat) ≤ (2 : Rat) ^ (40 * k) := by
    rw [hP₁_eq]; simpa only [← pow_mul] using hP₁_le
  exact_mod_cast hrat

private theorem two_mul_sum_sub_Ico (j t : Nat) :
    2 * (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j (j + t), (m - i)) = j * t * (j + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : ∀ i ∈ Finset.range j,
        ∑ m ∈ Finset.Ico j (j + (t + 1)), (m - i) =
          (∑ m ∈ Finset.Ico j (j + t), (m - i)) + (j + t - i) := by
      intro i _
      rw [show j + (t + 1) = (j + t) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Nat.mul_add, ih]
    have hsum_i : 2 * ∑ i ∈ Finset.range j, (j + t - i) = j * (j + 2 * t + 1) := by
      clear ih hstep
      induction j with
      | zero => simp
      | succ j' ihj =>
        have h1 : ∀ i ∈ Finset.range j', j' + 1 + t - i = (j' + t - i) + 1 := fun i hi => by
          have := Finset.mem_range.mp hi; omega
        rw [Finset.sum_range_succ, Finset.sum_congr rfl h1, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
          show j' + 1 + t - j' = t + 1 by omega]
        linarith
    rw [hsum_i]
    ring

/-- **Exact Per-Index Hadamard–LLL Leading Determinant Bound (`dim ≤ 64`, `entryBits ≤ 32`)**:
for any `(99/100, 1/2)`-LLL-reduced basis `B` of the same full determinant as `B₀` with
`k ≤ 64` and `bkzRowNorm B₀ r ≤ 2^70`, every leading Gram determinant `d_j` satisfies
`d_j ^ 32 ≤ 2 ^ (7 * j * (k - j) + 2240 * j)`. -/
theorem lll_reduced_gramDet_pow32_le {k : Nat} (B₀ B : Hex.Matrix Int k k)
    (hk1 : 1 ≤ k) (hk64 : k ≤ 64)
    (hfull : Hex.GramSchmidt.Int.gramDet B k le_rfl = Hex.GramSchmidt.Int.gramDet B₀ k le_rfl)
    (hA₀ : ∀ r : Fin k, bkzRowNorm B₀ r ≤ (2 : Int) ^ 70)
    (hred : Hex.isLLLReduced B (99 / 100) (1 / 2))
    (j : Nat) (hj : j ≤ k) :
    (Hex.GramSchmidt.Int.gramDet B j hj) ^ 32 ≤ (2 : Int) ^ (7 * j * (k - j) + 2240 * j) := by
  let g : Nat → Rat := fun i =>
    if h : i < k then ((Hex.GramSchmidt.Int.basis B).row ⟨i, h⟩).normSq else 1
  have hg_nn : ∀ i, 0 ≤ g i := fun i => by
    dsimp only [g]; split_ifs with h
    · exact basis_normSq_nonneg_cert B ⟨i, h⟩
    · norm_num
  have hdk_le : (Hex.GramSchmidt.Int.gramDet B k le_rfl : Rat) ≤ ((2 : Rat) ^ 70) ^ k := by
    rw [hfull, gramDet_eq_prod_range B₀ k le_rfl]
    calc ∏ i ∈ Finset.range k,
            (if h : i < k then ((Hex.GramSchmidt.Int.basis B₀).row ⟨i, h⟩).normSq else 1)
        ≤ ∏ _i ∈ Finset.range k, ((2 : Rat) ^ 70) := by
          refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i hi => ?_)
          · split_ifs with h
            · exact basis_normSq_nonneg_cert B₀ ⟨i, h⟩
            · norm_num
          · have hik : i < k := Finset.mem_range.mp hi
            simp only [hik, ↓reduceDIte]
            exact (gso_normSq_le_rowNorm B₀ ⟨i, hik⟩).trans (by exact_mod_cast hA₀ ⟨i, hik⟩)
      _ = ((2 : Rat) ^ 70) ^ k := by simp
  let P₁ : Rat := ∏ i ∈ Finset.range j, g i
  let P₂ : Rat := ∏ m ∈ Finset.Ico j k, g m
  have hP₁_eq : (Hex.GramSchmidt.Int.gramDet B j hj : Rat) = P₁ := gramDet_eq_prod_range B j hj
  have hP₁_nn : 0 ≤ P₁ := Finset.prod_nonneg fun i _ => hg_nn i
  have hP₂_nn : 0 ≤ P₂ := Finset.prod_nonneg fun m _ => hg_nn m
  have hsplit : P₁ * P₂ = (Hex.GramSchmidt.Int.gramDet B k le_rfl : Rat) := by
    rw [gramDet_eq_prod_range B k le_rfl]; exact Finset.prod_range_mul_prod_Ico g hj
  have hpair : ∀ i ∈ Finset.range j, ∀ m ∈ Finset.Ico j k,
      g i ≤ (50 / 37 : Rat) ^ (m - i) * g m := by
    intro i hi m hm
    have hij : i < j := Finset.mem_range.mp hi
    have hjm : j ≤ m := (Finset.mem_Ico.mp hm).1
    have hmk : m < k := (Finset.mem_Ico.mp hm).2
    have hδη : (1 / 2 : Rat) * (1 / 2) < 99 / 100 := by norm_num
    have htele := Hex.Internal.LLLCore.teleBoundAdd B hred hδη i (m - i) (by omega)
    have hα_eq : (1 : Rat) / ((99 : Rat) / 100 - (1 / 2) * (1 / 2)) = 50 / 37 := by norm_num
    rw [hα_eq] at htele
    have hfin2 : (⟨i + (m - i), by omega⟩ : Fin k) = ⟨m, hmk⟩ := Fin.ext (by dsimp; omega)
    rw [hfin2] at htele
    dsimp only [g]
    have hik : i < k := by omega
    simp only [hik, hmk, ↓reduceDIte]
    exact htele
  have hP₁_for_m : ∀ m ∈ Finset.Ico j k,
      P₁ ≤ (50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, (m - i)) * (g m) ^ j := by
    intro m hm
    calc P₁ = ∏ i ∈ Finset.range j, g i := rfl
      _ ≤ ∏ i ∈ Finset.range j, ((50 / 37 : Rat) ^ (m - i) * g m) :=
          Finset.prod_le_prod₀ (fun i _ => hg_nn i) (fun i hi => hpair i hi m hm)
      _ = (∏ i ∈ Finset.range j, (50 / 37 : Rat) ^ (m - i)) * (∏ _i ∈ Finset.range j, g m) :=
          Finset.prod_mul_distrib
      _ = (50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, (m - i)) * (g m) ^ j := by
          rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_range]
  have hP₁_pow_kj : P₁ ^ (k - j) ≤
      (50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i)) * P₂ ^ j := by
    calc P₁ ^ (k - j)
        = ∏ _m ∈ Finset.Ico j k, P₁ := by rw [Finset.prod_const, Nat.card_Ico]
      _ ≤ ∏ m ∈ Finset.Ico j k, ((50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, (m - i)) * (g m) ^ j) :=
          Finset.prod_le_prod₀ (fun _ _ => hP₁_nn) hP₁_for_m
      _ = (∏ m ∈ Finset.Ico j k, (50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, (m - i))) *
          (∏ m ∈ Finset.Ico j k, (g m) ^ j) := Finset.prod_mul_distrib
      _ = (50 / 37 : Rat) ^ (∑ m ∈ Finset.Ico j k, ∑ i ∈ Finset.range j, (m - i)) * P₂ ^ j := by
          rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow]
      _ = (50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i)) * P₂ ^ j := by
          rw [Finset.sum_comm]
  have hsum_eq : 2 * (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i)) = j * (k - j) * k := by
    have hk_eq : k = j + (k - j) := by omega
    conv_lhs => rw [hk_eq]
    rw [two_mul_sum_sub_Ico j (k - j), ← hk_eq]
  have hP₁_pow_k : P₁ ^ k ≤
      (50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i)) *
        ((2 : Rat) ^ (70 * j)) ^ k := by
    have hk_eq : k = (k - j) + j := by omega
    calc P₁ ^ k = P₁ ^ (k - j) * P₁ ^ j := by conv_lhs => rw [hk_eq, pow_add]
      _ ≤ ((50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i)) * P₂ ^ j) * P₁ ^ j :=
          mul_le_mul_of_nonneg_right hP₁_pow_kj (pow_nonneg hP₁_nn j)
      _ = (50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i)) * (P₁ * P₂) ^ j := by
          rw [mul_assoc, ← mul_pow, mul_comm P₂ P₁]
      _ ≤ (50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i)) *
            (((2 : Rat) ^ 70) ^ k) ^ j := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by rw [← hsplit]; exact mul_nonneg hP₁_nn hP₂_nn) hdk_le j)
            (by positivity)
      _ = (50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i)) *
            ((2 : Rat) ^ (70 * j)) ^ k := by
          simp only [← pow_mul]; congr 2; ring
  have h50_16 : (50 / 37 : Rat) ^ 16 ≤ (2 : Rat) ^ 7 := by norm_num
  have hP₁_32_k : (P₁ ^ 32) ^ k ≤ ((2 : Rat) ^ (7 * j * (k - j) + 2240 * j)) ^ k := by
    have hpow32 := pow_le_pow_left₀ (pow_nonneg hP₁_nn k) hP₁_pow_k 32
    have hlhs : (P₁ ^ k) ^ 32 = (P₁ ^ 32) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hlhs, mul_pow] at hpow32
    have hterm1 : ((50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i))) ^ 32 ≤
        ((2 : Rat) ^ (7 * j * (k - j))) ^ k := by
      rw [← pow_mul, show (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i)) * 32 =
        16 * (2 * (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i))) by ring,
        hsum_eq, pow_mul]
      calc ((50 / 37 : Rat) ^ 16) ^ (j * (k - j) * k)
          ≤ ((2 : Rat) ^ 7) ^ (j * (k - j) * k) := pow_le_pow_left₀ (by positivity) h50_16 _
        _ = ((2 : Rat) ^ (7 * j * (k - j))) ^ k := by simp only [← pow_mul]; congr 1; ring
    have hterm2 : (((2 : Rat) ^ (70 * j)) ^ k) ^ 32 = ((2 : Rat) ^ (2240 * j)) ^ k := by
      simp only [← pow_mul]; congr 1; ring
    rw [hterm2] at hpow32
    calc (P₁ ^ 32) ^ k
        ≤ ((50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i))) ^ 32 *
            ((2 : Rat) ^ (2240 * j)) ^ k := hpow32
      _ ≤ ((2 : Rat) ^ (7 * j * (k - j))) ^ k * ((2 : Rat) ^ (2240 * j)) ^ k :=
          mul_le_mul_of_nonneg_right hterm1 (by positivity)
      _ = ((2 : Rat) ^ (7 * j * (k - j) + 2240 * j)) ^ k := by rw [← mul_pow, ← pow_add]
  have hP₁_32 : P₁ ^ 32 ≤ (2 : Rat) ^ (7 * j * (k - j) + 2240 * j) := by
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by omega : k ≠ 0)
    linarith
  have hrat : ((Hex.GramSchmidt.Int.gramDet B j hj : Rat)) ^ 32 ≤
      (2 : Rat) ^ (7 * j * (k - j) + 2240 * j) := by
    rw [hP₁_eq]; exact hP₁_32
  exact_mod_cast hrat


theorem lll_reduced_gramDet_pow32_le_75 {k : Nat} (B₀ B : Hex.Matrix Int k k)
    (hk1 : 1 ≤ k) (hk72 : k ≤ 72)
    (hfull : Hex.GramSchmidt.Int.gramDet B k le_rfl = Hex.GramSchmidt.Int.gramDet B₀ k le_rfl)
    (hA₀ : ∀ r : Fin k, bkzRowNorm B₀ r ≤ (2 : Int) ^ 75)
    (hred : Hex.isLLLReduced B (99 / 100) (1 / 2))
    (j : Nat) (hj : j ≤ k) :
    (Hex.GramSchmidt.Int.gramDet B j hj) ^ 32 ≤ (2 : Int) ^ (7 * j * (k - j) + 2400 * j) := by
  let g : Nat → Rat := fun i =>
    if h : i < k then ((Hex.GramSchmidt.Int.basis B).row ⟨i, h⟩).normSq else 1
  have hg_nn : ∀ i, 0 ≤ g i := fun i => by
    dsimp only [g]; split_ifs with h
    · exact basis_normSq_nonneg_cert B ⟨i, h⟩
    · norm_num
  have hdk_le : (Hex.GramSchmidt.Int.gramDet B k le_rfl : Rat) ≤ ((2 : Rat) ^ 75) ^ k := by
    rw [hfull, gramDet_eq_prod_range B₀ k le_rfl]
    calc ∏ i ∈ Finset.range k,
            (if h : i < k then ((Hex.GramSchmidt.Int.basis B₀).row ⟨i, h⟩).normSq else 1)
        ≤ ∏ _i ∈ Finset.range k, ((2 : Rat) ^ 75) := by
          refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i hi => ?_)
          · split_ifs with h
            · exact basis_normSq_nonneg_cert B₀ ⟨i, h⟩
            · norm_num
          · have hik : i < k := Finset.mem_range.mp hi
            simp only [hik, ↓reduceDIte]
            exact (gso_normSq_le_rowNorm B₀ ⟨i, hik⟩).trans (by exact_mod_cast hA₀ ⟨i, hik⟩)
      _ = ((2 : Rat) ^ 75) ^ k := by simp
  let P₁ : Rat := ∏ i ∈ Finset.range j, g i
  let P₂ : Rat := ∏ m ∈ Finset.Ico j k, g m
  have hP₁_eq : (Hex.GramSchmidt.Int.gramDet B j hj : Rat) = P₁ := gramDet_eq_prod_range B j hj
  have hP₁_nn : 0 ≤ P₁ := Finset.prod_nonneg fun i _ => hg_nn i
  have hP₂_nn : 0 ≤ P₂ := Finset.prod_nonneg fun m _ => hg_nn m
  have hsplit : P₁ * P₂ = (Hex.GramSchmidt.Int.gramDet B k le_rfl : Rat) := by
    rw [gramDet_eq_prod_range B k le_rfl]; exact Finset.prod_range_mul_prod_Ico g hj
  have hpair : ∀ i ∈ Finset.range j, ∀ m ∈ Finset.Ico j k,
      g i ≤ (50 / 37 : Rat) ^ (m - i) * g m := by
    intro i hi m hm
    have hij : i < j := Finset.mem_range.mp hi
    have hjm : j ≤ m := (Finset.mem_Ico.mp hm).1
    have hmk : m < k := (Finset.mem_Ico.mp hm).2
    have hδη : (1 / 2 : Rat) * (1 / 2) < 99 / 100 := by norm_num
    have htele := Hex.Internal.LLLCore.teleBoundAdd B hred hδη i (m - i) (by omega)
    have hα_eq : (1 : Rat) / ((99 : Rat) / 100 - (1 / 2) * (1 / 2)) = 50 / 37 := by norm_num
    rw [hα_eq] at htele
    have hfin2 : (⟨i + (m - i), by omega⟩ : Fin k) = ⟨m, hmk⟩ := Fin.ext (by dsimp; omega)
    rw [hfin2] at htele
    dsimp only [g]
    have hik : i < k := by omega
    simp only [hik, hmk, ↓reduceDIte]
    exact htele
  have hP₁_for_m : ∀ m ∈ Finset.Ico j k,
      P₁ ≤ (50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, (m - i)) * (g m) ^ j := by
    intro m hm
    calc P₁ = ∏ i ∈ Finset.range j, g i := rfl
      _ ≤ ∏ i ∈ Finset.range j, ((50 / 37 : Rat) ^ (m - i) * g m) :=
          Finset.prod_le_prod₀ (fun i _ => hg_nn i) (fun i hi => hpair i hi m hm)
      _ = (∏ i ∈ Finset.range j, (50 / 37 : Rat) ^ (m - i)) * (∏ _i ∈ Finset.range j, g m) :=
          Finset.prod_mul_distrib
      _ = (50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, (m - i)) * (g m) ^ j := by
          rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_range]
  have hP₁_pow_kj : P₁ ^ (k - j) ≤
      (50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i)) * P₂ ^ j := by
    calc P₁ ^ (k - j)
        = ∏ _m ∈ Finset.Ico j k, P₁ := by rw [Finset.prod_const, Nat.card_Ico]
      _ ≤ ∏ m ∈ Finset.Ico j k, ((50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, (m - i)) * (g m) ^ j) :=
          Finset.prod_le_prod₀ (fun _ _ => hP₁_nn) hP₁_for_m
      _ = (∏ m ∈ Finset.Ico j k, (50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, (m - i))) *
          (∏ m ∈ Finset.Ico j k, (g m) ^ j) := Finset.prod_mul_distrib
      _ = (50 / 37 : Rat) ^ (∑ m ∈ Finset.Ico j k, ∑ i ∈ Finset.range j, (m - i)) * P₂ ^ j := by
          rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow]
      _ = (50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i)) * P₂ ^ j := by
          rw [Finset.sum_comm]
  have hsum_eq : 2 * (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i)) = j * (k - j) * k := by
    have hk_eq : k = j + (k - j) := by omega
    conv_lhs => rw [hk_eq]
    rw [two_mul_sum_sub_Ico j (k - j), ← hk_eq]
  have hP₁_pow_k : P₁ ^ k ≤
      (50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i)) *
        ((2 : Rat) ^ (75 * j)) ^ k := by
    have hk_eq : k = (k - j) + j := by omega
    calc P₁ ^ k = P₁ ^ (k - j) * P₁ ^ j := by conv_lhs => rw [hk_eq, pow_add]
      _ ≤ ((50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i)) * P₂ ^ j) * P₁ ^ j :=
          mul_le_mul_of_nonneg_right hP₁_pow_kj (pow_nonneg hP₁_nn j)
      _ = (50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i)) * (P₁ * P₂) ^ j := by
          rw [mul_assoc, ← mul_pow, mul_comm P₂ P₁]
      _ ≤ (50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i)) *
            (((2 : Rat) ^ 75) ^ k) ^ j := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by rw [← hsplit]; exact mul_nonneg hP₁_nn hP₂_nn) hdk_le j)
            (by positivity)
      _ = (50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i)) *
            ((2 : Rat) ^ (75 * j)) ^ k := by
          simp only [← pow_mul]; congr 2; ring
  have h50_16 : (50 / 37 : Rat) ^ 16 ≤ (2 : Rat) ^ 7 := by norm_num
  have hP₁_32_k : (P₁ ^ 32) ^ k ≤ ((2 : Rat) ^ (7 * j * (k - j) + 2400 * j)) ^ k := by
    have hpow32 := pow_le_pow_left₀ (pow_nonneg hP₁_nn k) hP₁_pow_k 32
    have hlhs : (P₁ ^ k) ^ 32 = (P₁ ^ 32) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hlhs, mul_pow] at hpow32
    have hterm1 : ((50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i))) ^ 32 ≤
        ((2 : Rat) ^ (7 * j * (k - j))) ^ k := by
      rw [← pow_mul, show (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i)) * 32 =
        16 * (2 * (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i))) by ring,
        hsum_eq, pow_mul]
      calc ((50 / 37 : Rat) ^ 16) ^ (j * (k - j) * k)
          ≤ ((2 : Rat) ^ 7) ^ (j * (k - j) * k) := pow_le_pow_left₀ (by positivity) h50_16 _
        _ = ((2 : Rat) ^ (7 * j * (k - j))) ^ k := by simp only [← pow_mul]; congr 1; ring
    have hterm2 : (((2 : Rat) ^ (75 * j)) ^ k) ^ 32 = ((2 : Rat) ^ (2400 * j)) ^ k := by
      simp only [← pow_mul]; congr 1; ring
    rw [hterm2] at hpow32
    calc (P₁ ^ 32) ^ k
        ≤ ((50 / 37 : Rat) ^ (∑ i ∈ Finset.range j, ∑ m ∈ Finset.Ico j k, (m - i))) ^ 32 *
            ((2 : Rat) ^ (2400 * j)) ^ k := hpow32
      _ ≤ ((2 : Rat) ^ (7 * j * (k - j))) ^ k * ((2 : Rat) ^ (2400 * j)) ^ k :=
          mul_le_mul_of_nonneg_right hterm1 (by positivity)
      _ = ((2 : Rat) ^ (7 * j * (k - j) + 2400 * j)) ^ k := by rw [← mul_pow, ← pow_add]
  have hP₁_32 : P₁ ^ 32 ≤ (2 : Rat) ^ (7 * j * (k - j) + 2400 * j) := by
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by omega : k ≠ 0)
    linarith
  have hrat : ((Hex.GramSchmidt.Int.gramDet B j hj : Rat)) ^ 32 ≤
      (2 : Rat) ^ (7 * j * (k - j) + 2400 * j) := by
    rw [hP₁_eq]; exact hP₁_32
  exact_mod_cast hrat

end HermiteSVP.Bkz
