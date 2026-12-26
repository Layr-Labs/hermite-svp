import Submission.BkzMath.MinkowskiBall
import Submission.Vendor.HexLLLTheory.State

/-!
# Exact-Integer Cleared-Denominator Projected Norm and Reference Block Enumeration

This module builds on `MinkowskiBall.lean` and the exact-integer `Hex.Internal.LLLState`
representation to provide:
1. Exact-integer cleared-denominator projected squared norm on a block `[start, stop)` of a
   valid independent `LLLState n m`:
   * weights `W_u = ∏_{v ≠ u} (d_{start+v} * d_{start+v+1})` and
     `P_block = ∏_{v=0}^{s-1} (d_{start+v} * d_{start+v+1})`,
   * numerators `N_u(z) = d_{start+u+1} * z_u + ∑_{t > u} ν_{start+t, start+u} * z_t`,
   * the exact Bareiss identity equating `∑_u W_u * N_u(z)^2` to
     `P_block * ‖π_start (∑_u z_u b_{start+u})‖_2^2`.
2. Pure-Lean computable reference specification `enumBlock` of center-outward convex
   Schnorr–Euchner enumeration (starting from `bestZ = e_0`, `bestNorm = W_0 * d_{start+1}^2`,
   with optional Minkowski cap `cap?`), together with proofs of:
   * `enumBlock_nonzero`, `enumBlock_norm_eq`, `enumBlock_optimal`, and `enumBlock_minkowski`;
   * `enumBlock_coord_bound` and `enumBlock_coord_bound_lt_two_pow_42` under
     `(δ, 1/2)`-LLL reducedness (`|z_u| ≤ Z(s, α) < 2^42` for `s ≤ 36`, `3/4 ≤ δ`);
   * `enumBlock_node_bound` bounding total visited nodes by `maxEnumNodes α s` via the
     elementary integer-interval counting bound `⌊2 R_u⌋ + 1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace HermiteSVP.Bkz

open scoped BigOperators

/-! ## Exact-Integer Cleared-Denominator Projected Squared Norm -/

/-- Leading Gram determinant `d_{start + u}` stored in `sState`. -/
def blockD0 {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n) (u : Fin (stop - start)) : Int :=
  (sState.d.get ⟨start + u.val, by omega⟩ : Int)

/-- Leading Gram determinant `d_{start + u + 1}` stored in `sState`. -/
def blockD1 {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n) (u : Fin (stop - start)) : Int :=
  (sState.d.get ⟨start + u.val + 1, by omega⟩ : Int)

/-- Natural-number form of `d_{start + u + 1}`, matching `nearestQuotient`'s signature. -/
def blockD1Nat {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n) (u : Fin (stop - start)) : Nat :=
  sState.d.get ⟨start + u.val + 1, by omega⟩

/-- Per-coordinate Bareiss denominator `d_{start+u} * d_{start+u+1}`. -/
def blockDenom {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n) (u : Fin (stop - start)) : Int :=
  blockD0 sState start stop hstop u * blockD1 sState start stop hstop u

/-- Common Bareiss clearing product `P_block = ∏_{v=0}^{s-1} (d_{start+v} * d_{start+v+1})`. -/
def blockProd {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n) : Int :=
  ∏ v : Fin (stop - start), blockDenom sState start stop hstop v

/-- Per-level Bareiss weight `W_u = ∏_{v ≠ u} (d_{start+v} * d_{start+v+1})`. -/
def blockWeight {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n) (u : Fin (stop - start)) : Int :=
  ∏ v ∈ Finset.univ.erase u, blockDenom sState start stop hstop v

/-- Scaled Gram–Schmidt coefficient `ν_{start+t, start+u}` stored in `sState`. -/
def blockNu {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n) (t u : Fin (stop - start)) : Int :=
  (sState.ν.getRow ⟨start + t.val, by omega⟩).get ⟨start + u.val, by omega⟩

/-- Tail linear combination `C_u(z) = ∑_{t > u} ν_{start+t, start+u} * z_t`. -/
def blockTailSum {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n)
    (z : Fin (stop - start) → Int) (u : Fin (stop - start)) : Int :=
  ∑ t ∈ Finset.Ioi u, blockNu sState start stop hstop t u * z t

/-- Exact cleared numerator `N_u(z) = d_{start+u+1} * z_u + ∑_{t > u} ν_{start+t, start+u} * z_t`. -/
def blockNumer {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n)
    (z : Fin (stop - start) → Int) (u : Fin (stop - start)) : Int :=
  blockD1 sState start stop hstop u * z u + blockTailSum sState start stop hstop z u

/-- Exact-integer cleared-denominator projected squared norm `∑_u W_u * N_u(z)^2`. -/
def blockClearedNorm {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n) (z : Fin (stop - start) → Int) : Int :=
  ∑ u : Fin (stop - start),
    blockWeight sState start stop hstop u * (blockNumer sState start stop hstop z u) ^ 2

/-- Suffix partial sum `∑_{u ≥ r} W_u * N_u(z)^2` maintained during top-down enumeration. -/
def suffixClearedNorm {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n) (r : Nat) (z : Fin (stop - start) → Int) : Int :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin (stop - start) => r ≤ u.val),
    blockWeight sState start stop hstop u * (blockNumer sState start stop hstop z u) ^ 2

/-- First standard basis vector `e_0` of the block coordinate space `ℤ^{stop - start}`. -/
def blockUnit0 (start stop : Nat) : Fin (stop - start) → Int :=
  fun u => if u.val = 0 then 1 else 0

theorem blockUnit0_ne_zero {start stop : Nat} (hstart : start < stop) :
    blockUnit0 start stop ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, by omega⟩
  simp [blockUnit0] at h0

theorem blockD0_pos {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (start stop : Nat) (hstop : stop ≤ n) (u : Fin (stop - start)) :
    0 < blockD0 sState start stop hstop u := by
  unfold blockD0
  rw [hvalid.d_eq (start + u.val) (by omega)]
  exact_mod_cast gramDet_pos_all sState.b hind (start + u.val) (by omega)

theorem blockD1Nat_pos {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (start stop : Nat) (hstop : stop ≤ n) (u : Fin (stop - start)) :
    0 < blockD1Nat sState start stop hstop u := by
  unfold blockD1Nat
  rw [hvalid.d_eq (start + u.val + 1) (by omega)]
  exact gramDet_pos_all sState.b hind (start + u.val + 1) (by omega)

theorem blockD1_pos {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (start stop : Nat) (hstop : stop ≤ n) (u : Fin (stop - start)) :
    0 < blockD1 sState start stop hstop u := by
  unfold blockD1
  exact_mod_cast blockD1Nat_pos sState hvalid hind start stop hstop u

theorem blockDenom_pos {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (start stop : Nat) (hstop : stop ≤ n) (u : Fin (stop - start)) :
    0 < blockDenom sState start stop hstop u :=
  mul_pos (blockD0_pos sState hvalid hind start stop hstop u)
    (blockD1_pos sState hvalid hind start stop hstop u)

theorem blockProd_pos {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (start stop : Nat) (hstop : stop ≤ n) :
    0 < blockProd sState start stop hstop :=
  Finset.prod_pos fun v _ => blockDenom_pos sState hvalid hind start stop hstop v

theorem blockWeight_pos {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (start stop : Nat) (hstop : stop ≤ n) (u : Fin (stop - start)) :
    0 < blockWeight sState start stop hstop u :=
  Finset.prod_pos fun v _ => blockDenom_pos sState hvalid hind start stop hstop v

theorem blockDenom_mul_weight {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n) (u : Fin (stop - start)) :
    blockDenom sState start stop hstop u * blockWeight sState start stop hstop u =
      blockProd sState start stop hstop :=
  Finset.mul_prod_erase Finset.univ (blockDenom sState start stop hstop) (Finset.mem_univ u)

/-! ### Exact Bareiss Identity and Orthogonal Projection Bridge -/

/-- Orthogonal projection `π_start (∑_u z_u b_{start+u})` expressed directly in the
Gram–Schmidt orthogonal basis of `b`. -/
noncomputable def blockProjVec {n m : Nat} (b : Hex.Matrix Int n m)
    (start stop : Nat) (hstop : stop ≤ n) (z : Fin (stop - start) → ℤ) : _root_.Vector Rat m :=
  let fullCoeff : _root_.Vector Rat n :=
    _root_.Vector.ofFn fun j : Fin n =>
      if h : start ≤ j.val ∧ j.val < stop then
        let u : Fin (stop - start) := ⟨j.val - start, by omega⟩
        (z u : Rat) + ∑ t ∈ Finset.Ioi u,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
            ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ * (z t : Rat)
      else 0
  Hex.Matrix.vecMul fullCoeff (Hex.GramSchmidt.Int.basis b)

private theorem foldl_sum_fin {R : Type*} [AddCommMonoid R] {n : Nat} (f : Fin n → R) :
    Fin.foldl n (fun acc i => acc + f i) 0 = ∑ i : Fin n, f i := by
  have h := List.sum_ofFn (f := f)
  rw [List.ofFn_eq_map, List.sum_eq_foldl, List.foldl_map] at h
  simpa only [Fin.foldl_eq_finRange_foldl] using h

/-- The squared Euclidean norm of `blockProjVec b start stop hstop z` equals `projBlockNormSq`. -/
theorem blockProjVec_normSq {n m : Nat} (b : Hex.Matrix Int n m)
    (start stop : Nat) (hstop : stop ≤ n) (z : Fin (stop - start) → ℤ) :
    (blockProjVec b start stop hstop z).normSq = projBlockNormSq b start stop hstop z := by
  unfold blockProjVec
  have horth : ∀ i j : Fin n, i ≠ j →
      ((Hex.GramSchmidt.Int.basis b).row i).dotProduct ((Hex.GramSchmidt.Int.basis b).row j) = 0 := by
    intro i j hij
    exact Hex.GramSchmidt.Int.basis_orthogonal b i.val j.val i.isLt j.isLt
      (fun h => hij (Fin.ext h))
  rw [Hex.GramSchmidt.normSq_vecMul_of_orthogonal _ _ horth]
  rw [foldl_sum_fin]
  let c : Fin n → Rat := fun j =>
    if h : start ≤ j.val ∧ j.val < stop then
      let u : Fin (stop - start) := ⟨j.val - start, by omega⟩
      (z u : Rat) + ∑ t ∈ Finset.Ioi u,
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
          ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ * (z t : Rat)
    else 0
  have hsum_eq :
      ∑ j : Fin n,
          (_root_.Vector.ofFn c)[j] * (_root_.Vector.ofFn c)[j] *
            ((Hex.GramSchmidt.Int.basis b).row j).normSq =
        ∑ j : Fin n, c j ^ 2 * ((Hex.GramSchmidt.Int.basis b).row j).normSq := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [pow_two]
  rw [hsum_eq]
  -- Restrict the sum over `Fin n` to `[start, stop)` and reindex by `Fin (stop - start)`.
  let emb : Fin (stop - start) ↪ Fin n :=
    ⟨fun u => ⟨start + u.val, by omega⟩, fun u v huv => Fin.ext (by
      have hval := congrArg Fin.val huv
      dsimp at hval
      omega)⟩
  have hsupport :
      ∑ j : Fin n, c j ^ 2 * ((Hex.GramSchmidt.Int.basis b).row j).normSq =
        ∑ j ∈ Finset.univ.map emb, c j ^ 2 * ((Hex.GramSchmidt.Int.basis b).row j).normSq := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hnot : ¬ (start ≤ j.val ∧ j.val < stop) := by
      intro hmem
      apply hj
      rw [Finset.mem_map]
      refine ⟨⟨j.val - start, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      change start + (j.val - start) = j.val
      omega
    simp [c, hnot]
  rw [hsupport, Finset.sum_map]
  unfold projBlockNormSq
  refine Finset.sum_congr rfl fun u _ => ?_
  change c ⟨start + u.val, by omega⟩ ^ 2 *
      ((Hex.GramSchmidt.Int.basis b).row ⟨start + u.val, by omega⟩).normSq = _
  have hin : start ≤ start + u.val ∧ start + u.val < stop := by omega
  have hu_eq : (⟨start + u.val - start, by omega⟩ : Fin (stop - start)) = u :=
    Fin.ext (by dsimp; omega)
  have hc_val :
      c ⟨start + u.val, by omega⟩ =
        (z u : Rat) + ∑ t ∈ Finset.Ioi u,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
            ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ * (z t : Rat) := by
    dsimp only [c]
    rw [dite_eq_left hin]
    have hidx :
        (⟨start + (start + u.val - start), by omega⟩ : Fin n) = ⟨start + u.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    simp only [hu_eq, hidx]
  rw [hc_val]

/-- Embed a block integer coordinate vector `z : Fin (stop - start) → ℤ` into `Vector Int n`,
supported on indices `[start, stop)`. -/
def embedBlock {n : Nat} (start stop : Nat)
    (z : Fin (stop - start) → ℤ) : _root_.Vector Int n :=
  _root_.Vector.ofFn fun i : Fin n =>
    if h : start ≤ i.val ∧ i.val < stop then z ⟨i.val - start, by omega⟩ else 0

theorem embedBlock_ne_zero {n : Nat} {start stop : Nat} (hstop : stop ≤ n)
    {z : Fin (stop - start) → ℤ} (hz : z ≠ 0) :
    embedBlock (n := n) start stop z ≠ 0 := by
  intro h0
  apply hz
  funext u
  have hget := congrArg (fun v : _root_.Vector Int n => v[start + u.val]'(by omega)) h0
  have hin : start ≤ start + u.val ∧ start + u.val < stop := by omega
  have hu : (⟨start + u.val - start, by omega⟩ : Fin (stop - start)) = u :=
    Fin.ext (by dsimp; omega)
  simp only [embedBlock, _root_.Vector.getElem_ofFn, dite_eq_left hin, hu,
    _root_.Vector.getElem_zero] at hget
  exact hget

/-- The Gram–Schmidt coordinates of the embedded block combination `∑_{t} z_t b_{start+t}`
agree with `blockProjVec`'s coordinates on `[start, stop)` and vanish on `[stop, n)`. -/
theorem embedBlock_vecMul_coeffs {n m : Nat} (b : Hex.Matrix Int n m)
    (start stop : Nat) (hstop : stop ≤ n) (z : Fin (stop - start) → ℤ) (j : Fin n)
    (hj : start ≤ j.val) :
    (Hex.Matrix.vecMul
        (_root_.Vector.map (fun x : Int => (x : Rat)) (embedBlock (n := n) start stop z))
        (Hex.GramSchmidt.Int.coeffs b))[j] =
      if h : j.val < stop then
        let u : Fin (stop - start) := ⟨j.val - start, by omega⟩
        (z u : Rat) + ∑ t ∈ Finset.Ioi u,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b)
            ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ * (z t : Rat)
      else 0 := by
  -- Expand `(vecMul v (coeffs b))[j] = ∑ i : Fin n, μ_{i, j} * v[i]`.
  have hvecMul :
      (Hex.Matrix.vecMul
          (_root_.Vector.map (fun x : Int => (x : Rat)) (embedBlock (n := n) start stop z))
          (Hex.GramSchmidt.Int.coeffs b))[j] =
        ∑ i : Fin n,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i j *
            ((embedBlock (n := n) start stop z)[i] : Rat) := by
    change ((Hex.GramSchmidt.Int.coeffs b).transpose *
        _root_.Vector.map (fun x : Int => (x : Rat)) (embedBlock (n := n) start stop z))[j] = _
    rw [Hex.Matrix.getElem_mulVec]
    unfold _root_.Vector.dotProduct
    rw [← Fin.foldl_eq_finRange_foldl, foldl_sum_fin]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hentry :
        ((Hex.GramSchmidt.Int.coeffs b).transpose.row j)[i] =
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i j := by
      rw [Hex.Matrix.row_transpose, Hex.Matrix.getElem_col]
      rfl
    rw [hentry]
    congr 1
    exact _root_.Vector.getElem_map (f := fun x : Int => (x : Rat))
      (xs := embedBlock (n := n) start stop z) (i := i.val) (hi := i.isLt)
  rw [hvecMul]
  let emb : Fin (stop - start) ↪ Fin n :=
    ⟨fun t => ⟨start + t.val, by omega⟩, fun t₁ t₂ h => Fin.ext (by
      have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  have hrestrict :
      ∑ i : Fin n,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i j *
            ((embedBlock (n := n) start stop z)[i] : Rat) =
        ∑ t : Fin (stop - start),
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) ⟨start + t.val, by omega⟩ j *
            (z t : Rat) := by
    have hsub :
        ∑ i : Fin n,
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i j *
              ((embedBlock (n := n) start stop z)[i] : Rat) =
          ∑ i ∈ Finset.univ.map emb,
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i j *
              ((embedBlock (n := n) start stop z)[i] : Rat) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hnot : ¬ (start ≤ i.val ∧ i.val < stop) := by
        intro hmem
        apply hi
        rw [Finset.mem_map]
        refine ⟨⟨i.val - start, by omega⟩, Finset.mem_univ _, ?_⟩
        ext
        change start + (i.val - start) = i.val
        omega
      simp [embedBlock, hnot]
    rw [hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun t _ => ?_
    let idx : Fin n := ⟨start + t.val, by omega⟩
    have hin : start ≤ start + t.val ∧ start + t.val < stop := by omega
    have ht_eq : (⟨start + t.val - start, by omega⟩ : Fin (stop - start)) = t :=
      Fin.ext (by dsimp; omega)
    have hget : (embedBlock (n := n) start stop z)[idx] = z t := by
      change (embedBlock (n := n) start stop z)[start + t.val]'(by omega) = z t
      simp only [embedBlock, _root_.Vector.getElem_ofFn, dite_eq_left hin, ht_eq]
    change Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) idx j *
        ((embedBlock (n := n) start stop z)[idx] : Rat) = _
    rw [hget]
  rw [hrestrict]
  by_cases hjlt : j.val < stop
  · rw [dite_eq_left hjlt]
    let u : Fin (stop - start) := ⟨j.val - start, by omega⟩
    have hj_eq : j = ⟨start + u.val, by omega⟩ := Fin.ext (by dsimp [u]; omega)
    have hsplit_sum :
        ∑ t : Fin (stop - start),
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) ⟨start + t.val, by omega⟩ j *
              (z t : Rat) =
          ∑ t ∈ Finset.Ici u,
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) ⟨start + t.val, by omega⟩ j *
              (z t : Rat) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
      have hlt : t.val < u.val := by
        have hnot : ¬ u ≤ t := by simpa [Finset.mem_Ici] using ht
        exact Fin.lt_def.mp (lt_of_not_ge hnot)
      have hupper := Hex.GramSchmidt.Int.coeffs_upper b (start + t.val) j.val
        (by omega) j.isLt (by dsimp [u] at hlt; omega)
      rw [hupper, zero_mul]
    rw [hsplit_sum]
    have hIci : Finset.Ici u = insert u (Finset.Ioi u) := by
      ext t; simp [le_iff_eq_or_lt]
    have hnotmem : u ∉ Finset.Ioi u := by simp
    rw [hIci, Finset.sum_insert hnotmem]
    have hdiag :
        Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) ⟨start + u.val, by omega⟩ j = 1 := by
      rw [← hj_eq]
      exact Hex.GramSchmidt.Int.coeffs_diag b j.val j.isLt
    rw [hdiag, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    exact congrArg (fun col =>
      Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) ⟨start + t.val, by omega⟩ col * (z t : Rat))
      hj_eq
  · rw [dite_eq_right hjlt]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hupper := Hex.GramSchmidt.Int.coeffs_upper b (start + t.val) j.val
      (by omega) j.isLt (by omega)
    rw [hupper, zero_mul]

/-- When `start = 0`, `projBlockNormSq` equals the full Euclidean squared norm of the
integer lattice combination `Hex.Matrix.vecMul (embedBlock 0 stop z) b`. -/
theorem embedBlock_normSq_start_zero {n m : Nat} (b : Hex.Matrix Int n m)
    (stop : Nat) (hstop : stop ≤ n) (z : Fin (stop - 0) → ℤ) :
    (((Hex.Matrix.vecMul (embedBlock (n := n) 0 stop z) b).normSq : Int) : Rat) =
      projBlockNormSq b 0 stop hstop z := by
  rw [← blockProjVec_normSq b 0 stop hstop z, ← Hex.GramSchmidt.Int.normSq_map_intCast,
    Hex.GramSchmidt.Int.vecMul_basis_coeffs_reconstruction]
  congr 1
  unfold blockProjVec
  congr 1
  apply _root_.Vector.ext
  intro j hj
  let jFin : Fin n := ⟨j, hj⟩
  have h := embedBlock_vecMul_coeffs b 0 stop hstop z jFin (Nat.zero_le _)
  change (Hex.Matrix.vecMul
      (_root_.Vector.map (fun x : Int => (x : Rat)) (embedBlock (n := n) 0 stop z))
      (Hex.GramSchmidt.Int.coeffs b))[jFin] = _
  rw [h, _root_.Vector.getElem_ofFn]
  by_cases hjlt : j < stop
  · have hin : 0 ≤ j ∧ j < stop := ⟨Nat.zero_le _, hjlt⟩
    simp only [jFin, dite_eq_left hjlt, dite_eq_left hin]
  · have hnot : ¬ (0 ≤ j ∧ j < stop) := fun hc => hjlt hc.2
    simp only [jFin, dite_eq_right hjlt, dite_eq_right hnot]

/-- Exact rational form of `blockNumer`: `N_u(z) = d_{start+u+1} * (z_u + ∑_{t > u} μ_{start+t, start+u} z_t)`. -/
theorem blockNumer_rat_eq {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (start stop : Nat) (hstop : stop ≤ n)
    (z : Fin (stop - start) → Int) (u : Fin (stop - start)) :
    ((blockNumer sState start stop hstop z u : Int) : Rat) =
      (blockD1 sState start stop hstop u : Rat) *
        ((z u : Rat) + ∑ t ∈ Finset.Ioi u,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
            ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ * (z t : Rat)) := by
  unfold blockNumer blockTailSum
  push_cast
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hut : u.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
  have hν :
      ((blockNu sState start stop hstop t u : Int) : Rat) =
        (blockD1 sState start stop hstop u : Rat) *
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
            ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ := by
    unfold blockNu blockD1
    rw [Int.cast_natCast]
    exact HexLLLTheory.lllState_ν_eq_coeffs sState hvalid (start + t.val) (start + u.val)
      (by omega) (by omega) (by omega)
  rw [hν]
  ring

/-- Single-term Bareiss clearing identity:
`W_u * N_u(z)^2 = P_block * (z_u + ∑_{t > u} μ_{start+t, start+u} z_t)^2 * ‖b*_{start+u}‖^2`. -/
theorem bareiss_term_eq {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (start stop : Nat) (hstop : stop ≤ n)
    (z : Fin (stop - start) → Int) (u : Fin (stop - start)) :
    ((blockWeight sState start stop hstop u *
        (blockNumer sState start stop hstop z u) ^ 2 : Int) : Rat) =
      (blockProd sState start stop hstop : Rat) *
        (((z u : Rat) + ∑ t ∈ Finset.Ioi u,
          Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
            ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ * (z t : Rat)) ^ 2 *
          ((Hex.GramSchmidt.Int.basis sState.b).row ⟨start + u.val, by omega⟩).normSq) := by
  have hd0_pos : (0 : Rat) < (blockD0 sState start stop hstop u : Rat) := by
    exact_mod_cast blockD0_pos sState hvalid hind start stop hstop u
  have hd0_ne : (blockD0 sState start stop hstop u : Rat) ≠ 0 := hd0_pos.ne'
  have hnorm :
      ((Hex.GramSchmidt.Int.basis sState.b).row ⟨start + u.val, by omega⟩).normSq =
        (blockD1 sState start stop hstop u : Rat) / (blockD0 sState start stop hstop u : Rat) := by
    rw [Hex.GramSchmidt.Int.basis_normSq sState.b hind (start + u.val) (by omega)]
    unfold blockD0 blockD1
    rw [hvalid.d_eq (start + u.val) (by omega), hvalid.d_eq (start + u.val + 1) (by omega)]
    simp only [Int.cast_natCast]
  have hprod :
      (blockProd sState start stop hstop : Rat) =
        (blockD0 sState start stop hstop u : Rat) * (blockD1 sState start stop hstop u : Rat) *
          (blockWeight sState start stop hstop u : Rat) := by
    have h := blockDenom_mul_weight sState start stop hstop u
    unfold blockDenom at h
    exact_mod_cast h.symm
  push_cast
  rw [blockNumer_rat_eq sState hvalid start stop hstop z u, hnorm, hprod]
  field_simp [hd0_ne]

/-- Exact Bareiss identity equating the cleared-denominator integer projected squared norm
`∑_u W_u * N_u(z)^2` to `P_block * projBlockNormSq b start stop z`. -/
theorem bareiss_clearedNorm_eq_prod_mul_projBlockNormSq {n m : Nat}
    (sState : Hex.Internal.LLLState n m) (hvalid : sState.Valid) (hind : sState.b.independent)
    (start stop : Nat) (hstop : stop ≤ n) (z : Fin (stop - start) → Int) :
    ((blockClearedNorm sState start stop hstop z : Int) : Rat) =
      (blockProd sState start stop hstop : Rat) *
        projBlockNormSq sState.b start stop hstop z := by
  unfold blockClearedNorm projBlockNormSq
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simpa using bareiss_term_eq sState hvalid hind start stop hstop z u

/-- Combined Bareiss identity directly against `(blockProjVec sState.b start stop hstop z).normSq`. -/
theorem bareiss_clearedNorm_eq_prod_mul_projVec_normSq {n m : Nat}
    (sState : Hex.Internal.LLLState n m) (hvalid : sState.Valid) (hind : sState.b.independent)
    (start stop : Nat) (hstop : stop ≤ n) (z : Fin (stop - start) → Int) :
    ((blockClearedNorm sState start stop hstop z : Int) : Rat) =
      (blockProd sState start stop hstop : Rat) *
        (blockProjVec sState.b start stop hstop z).normSq := by
  rw [blockProjVec_normSq]
  exact bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind start stop hstop z

/-- Exact value of the cleared norm on the first unit vector `e_0`: `W_0 * d_{start+1}^2`. -/
theorem blockClearedNorm_unit0 {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ n) :
    blockClearedNorm sState start stop hstop (blockUnit0 start stop) =
      blockWeight sState start stop hstop ⟨0, by omega⟩ *
        (blockD1 sState start stop hstop ⟨0, by omega⟩) ^ 2 := by
  unfold blockClearedNorm
  let u0 : Fin (stop - start) := ⟨0, by omega⟩
  rw [Finset.sum_eq_single u0]
  · unfold blockNumer blockTailSum
    have htail :
        ∑ t ∈ Finset.Ioi u0, blockNu sState start stop hstop t u0 * blockUnit0 start stop t = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hne : t.val ≠ 0 := by
        have hgt : u0.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
        dsimp [u0] at hgt
        omega
      simp [blockUnit0, hne]
    rw [htail]
    simp [blockUnit0, u0]
  · intro u _ hu
    have hu_ne : u.val ≠ 0 := fun h0 => hu (Fin.ext h0)
    have htail :
        blockTailSum sState start stop hstop (blockUnit0 start stop) u = 0 := by
      unfold blockTailSum
      refine Finset.sum_eq_zero fun t ht => ?_
      have hgt : u.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
      have ht_ne : t.val ≠ 0 := by omega
      simp [blockUnit0, ht_ne]
    simp [blockNumer, htail, blockUnit0, hu_ne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ u0))

/-! ### Properties of `suffixClearedNorm` -/

theorem suffixClearedNorm_top {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n) (z : Fin (stop - start) → Int) :
    suffixClearedNorm sState start stop hstop (stop - start) z = 0 := by
  unfold suffixClearedNorm
  have hempty : Finset.univ.filter (fun u : Fin (stop - start) => stop - start ≤ u.val) = ∅ := by
    ext u
    simp
    omega
  rw [hempty, Finset.sum_empty]

theorem suffixClearedNorm_zero {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n) (z : Fin (stop - start) → Int) :
    suffixClearedNorm sState start stop hstop 0 z = blockClearedNorm sState start stop hstop z := by
  unfold suffixClearedNorm blockClearedNorm
  have hall : Finset.univ.filter (fun u : Fin (stop - start) => 0 ≤ u.val) = Finset.univ := by
    ext u
    simp
  rw [hall]

theorem suffixClearedNorm_step {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n) (u : Nat) (hu : u < stop - start)
    (z : Fin (stop - start) → Int) :
    suffixClearedNorm sState start stop hstop u z =
      suffixClearedNorm sState start stop hstop (u + 1) z +
        blockWeight sState start stop hstop ⟨u, hu⟩ *
          (blockNumer sState start stop hstop z ⟨u, hu⟩) ^ 2 := by
  unfold suffixClearedNorm
  let uFin : Fin (stop - start) := ⟨u, hu⟩
  have hsplit :
      Finset.univ.filter (fun v : Fin (stop - start) => u ≤ v.val) =
        insert uFin (Finset.univ.filter (fun v : Fin (stop - start) => u + 1 ≤ v.val)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, uFin]
    omega
  have hnotmem : uFin ∉ Finset.univ.filter (fun v : Fin (stop - start) => u + 1 ≤ v.val) := by
    simp [uFin]
  rw [hsplit, Finset.sum_insert hnotmem, add_comm]

theorem blockTailSum_congr_suffix {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n) (u : Fin (stop - start))
    {z₁ z₂ : Fin (stop - start) → Int}
    (hagree : ∀ t : Fin (stop - start), u.val + 1 ≤ t.val → z₁ t = z₂ t) :
    blockTailSum sState start stop hstop z₁ u = blockTailSum sState start stop hstop z₂ u := by
  unfold blockTailSum
  refine Finset.sum_congr rfl fun t ht => ?_
  have hgt : u.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
  rw [hagree t (by omega)]

theorem suffixClearedNorm_congr {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n) (r : Nat)
    {z₁ z₂ : Fin (stop - start) → Int}
    (hagree : ∀ t : Fin (stop - start), r ≤ t.val → z₁ t = z₂ t) :
    suffixClearedNorm sState start stop hstop r z₁ =
      suffixClearedNorm sState start stop hstop r z₂ := by
  unfold suffixClearedNorm
  refine Finset.sum_congr rfl fun u hu => ?_
  have hru : r ≤ u.val := (Finset.mem_filter.mp hu).2
  have hnum : blockNumer sState start stop hstop z₁ u = blockNumer sState start stop hstop z₂ u := by
    unfold blockNumer
    rw [hagree u hru, blockTailSum_congr_suffix sState start stop hstop u
      (fun t ht => hagree t (by omega))]
  rw [hnum]

theorem suffixClearedNorm_nonneg {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (start stop : Nat) (hstop : stop ≤ n) (r : Nat) (z : Fin (stop - start) → Int) :
    0 ≤ suffixClearedNorm sState start stop hstop r z := by
  unfold suffixClearedNorm
  refine Finset.sum_nonneg fun u _ => ?_
  exact mul_nonneg (blockWeight_pos sState hvalid hind start stop hstop u).le (sq_nonneg _)

theorem suffixClearedNorm_le_blockClearedNorm {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (start stop : Nat) (hstop : stop ≤ n) (r : Nat) (z : Fin (stop - start) → Int) :
    suffixClearedNorm sState start stop hstop r z ≤ blockClearedNorm sState start stop hstop z := by
  unfold suffixClearedNorm blockClearedNorm
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => ?_
  exact mul_nonneg (blockWeight_pos sState hvalid hind start stop hstop u).le (sq_nonneg _)

theorem single_term_le_suffixClearedNorm {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (start stop : Nat) (hstop : stop ≤ n) (r : Nat) (z : Fin (stop - start) → Int)
    (u : Fin (stop - start)) (hu : r ≤ u.val) :
    blockWeight sState start stop hstop u * (blockNumer sState start stop hstop z u) ^ 2 ≤
      suffixClearedNorm sState start stop hstop r z := by
  unfold suffixClearedNorm
  refine Finset.single_le_sum (fun v _ =>
    mul_nonneg (blockWeight_pos sState hvalid hind start stop hstop v).le (sq_nonneg _)) ?_
  simp [hu]

/-! ## 1D Center-Outward Convexity and Structural Scan-Step Bound -/

/-- Two-sided integer centering bounds for `z0 = -nearestQuotient C D`:
`-D ≤ 2 * (D * z0 + C) ≤ D`. -/
theorem nearestQuotient_neg_bounds (C : Int) {D : Nat} (hD : 0 < D) :
    -(D : Int) ≤ 2 * ((D : Int) * (-(Hex.Internal.LLLState.nearestQuotient C D)) + C) ∧
      2 * ((D : Int) * (-(Hex.Internal.LLLState.nearestQuotient C D)) + C) ≤ (D : Int) := by
  unfold Hex.Internal.LLLState.nearestQuotient
  simp only [Int.ofNat_eq_natCast]
  have hden_pos : (0 : Int) < 2 * (D : Int) := by omega
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega : (0 : Int) ≤ 2 * (D : Int))]
  set q : Int := (2 * C + (D : Int)) / (2 * (D : Int))
  have hlow : q * (2 * (D : Int)) ≤ 2 * C + (D : Int) :=
    Int.ediv_mul_le (2 * C + (D : Int)) hden_pos.ne'
  have hhigh : 2 * C + (D : Int) < (q + 1) * (2 * (D : Int)) := by
    have hlt : q < q + 1 := by omega
    exact (Int.ediv_lt_iff_lt_mul hden_pos).mp hlt
  have hrewrite : (D : Int) * (-q) + C = C - q * (D : Int) := by ring
  rw [hrewrite]
  constructor <;> nlinarith

/-- The rounded center `z0 = -nearestQuotient C D` satisfies `2 * |D * z0 + C| ≤ D`. -/
theorem nearestQuotient_neg_centered (C : Int) {D : Nat} (hD : 0 < D) :
    2 * |(D : Int) * (-(Hex.Internal.LLLState.nearestQuotient C D)) + C| ≤ (D : Int) := by
  obtain ⟨hlo, hhi⟩ := nearestQuotient_neg_bounds C hD
  set r0 : Int := (D : Int) * (-(Hex.Internal.LLLState.nearestQuotient C D)) + C
  rcases le_total 0 r0 with hnn | hnp
  · rw [abs_of_nonneg hnn]; exact hhi
  · rw [abs_of_nonpos hnp]; linarith

/-- Center-outward monotonicity to the right: `k ↦ W * (D * (z0 + k) + C)^2` is nondecreasing
on `k ∈ ℕ`. -/
theorem scanRight_term_mono {W : Int} (hW : 0 < W) {D : Nat} (hD : 0 < D) (C : Int)
    {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    let z0 := -(Hex.Internal.LLLState.nearestQuotient C D)
    W * ((D : Int) * (z0 + (k₁ : Int)) + C) ^ 2 ≤
      W * ((D : Int) * (z0 + (k₂ : Int)) + C) ^ 2 := by
  intro z0
  apply mul_le_mul_of_nonneg_left _ hW.le
  have hcent := nearestQuotient_neg_bounds C hD
  set r0 : Int := (D : Int) * z0 + C
  have hr1 : (D : Int) * (z0 + (k₁ : Int)) + C = r0 + (k₁ : Int) * (D : Int) := by
    dsimp [r0]; ring
  have hr2 : (D : Int) * (z0 + (k₂ : Int)) + C = r0 + (k₂ : Int) * (D : Int) := by
    dsimp [r0]; ring
  rw [hr1, hr2]
  have hD_int : (0 : Int) < (D : Int) := by exact_mod_cast hD
  have hk_int : (k₁ : Int) ≤ (k₂ : Int) := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk1_pos
  · rcases Nat.eq_zero_or_pos k₂ with rfl | hk2_pos
    · exact le_rfl
    · have hk2_ge : (1 : Int) ≤ (k₂ : Int) := by exact_mod_cast hk2_pos
      have hadd : 0 ≤ 2 * (r0 + (k₂ : Int) * (D : Int)) + 2 * r0 := by nlinarith
      have hsub : 0 ≤ 2 * (r0 + (k₂ : Int) * (D : Int)) - 2 * r0 := by nlinarith
      simp only [Nat.cast_zero, zero_mul, add_zero]
      nlinarith [mul_nonneg hadd hsub]
  · have hk1_ge : (1 : Int) ≤ (k₁ : Int) := by exact_mod_cast hk1_pos
    have hpos1 : (0 : Int) < 2 * (r0 + (k₁ : Int) * (D : Int)) := by nlinarith
    have hle : r0 + (k₁ : Int) * (D : Int) ≤ r0 + (k₂ : Int) * (D : Int) := by nlinarith
    nlinarith

/-- Center-outward monotonicity to the left: `k ↦ W * (D * (z0 - k) + C)^2` is nondecreasing
on `k ≥ 1`. -/
theorem scanLeft_term_mono {W : Int} (hW : 0 < W) {D : Nat} (hD : 0 < D) (C : Int)
    {k₁ k₂ : Nat} (hk1 : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    let z0 := -(Hex.Internal.LLLState.nearestQuotient C D)
    W * ((D : Int) * (z0 - (k₁ : Int)) + C) ^ 2 ≤
      W * ((D : Int) * (z0 - (k₂ : Int)) + C) ^ 2 := by
  intro z0
  apply mul_le_mul_of_nonneg_left _ hW.le
  have hcent := nearestQuotient_neg_bounds C hD
  set r0 : Int := (D : Int) * z0 + C
  have hr1 : (D : Int) * (z0 - (k₁ : Int)) + C = r0 - (k₁ : Int) * (D : Int) := by
    dsimp [r0]; ring
  have hr2 : (D : Int) * (z0 - (k₂ : Int)) + C = r0 - (k₂ : Int) * (D : Int) := by
    dsimp [r0]; ring
  rw [hr1, hr2]
  have hD_int : (0 : Int) < (D : Int) := by exact_mod_cast hD
  have hk1_int : (1 : Int) ≤ (k₁ : Int) := by exact_mod_cast hk1
  have hk_int : (k₁ : Int) ≤ (k₂ : Int) := by exact_mod_cast hk
  have hneg1 : 2 * (r0 - (k₁ : Int) * (D : Int)) ≤ -(D : Int) := by nlinarith
  have hle : r0 - (k₂ : Int) * (D : Int) ≤ r0 - (k₁ : Int) * (D : Int) := by nlinarith
  nlinarith

/-- Explicit structural fuel bound for scanning right or left from `z0`. Any step `k`
whose quadratic term fits within `rem` satisfies `k < maxScanSteps W D rem`. -/
def maxScanSteps (W : Int) (D : Nat) (rem : Int) : Nat :=
  if rem < 0 then 0 else Nat.sqrt (rem.toNat / W.toNat) / D + 2

private theorem scan_step_lt_maxScanSteps_aux {W : Int} (hW : 0 < W) {D : Nat} (hD : 0 < D)
    {rem : Int} {k : Nat}
    (hle : W * ((D : Int) * ((k - 1 : Nat) : Int)) ^ 2 ≤ rem) (hk2 : 2 ≤ k) :
    k < maxScanSteps W D rem := by
  have hrem_nn : 0 ≤ rem := le_trans (mul_nonneg hW.le (sq_nonneg _)) hle
  unfold maxScanSteps
  rw [ite_eq_right (not_lt.mpr hrem_nn)]
  have hW_eq : (W.toNat : Int) = W := Int.toNat_of_nonneg hW.le
  have hrem_eq : (rem.toNat : Int) = rem := Int.toNat_of_nonneg hrem_nn
  have hnat : W.toNat * (D * (k - 1)) ^ 2 ≤ rem.toNat := by
    have hcast : ((W.toNat * (D * (k - 1)) ^ 2 : Nat) : Int) ≤ (rem.toNat : Int) := by
      push_cast
      rw [hW_eq, hrem_eq]
      exact hle
    exact_mod_cast hcast
  have hW_nat : 0 < W.toNat := by omega
  have hdiv1 : (D * (k - 1)) ^ 2 ≤ rem.toNat / W.toNat :=
    (Nat.le_div_iff_mul_le hW_nat).mpr (by simpa [Nat.mul_comm] using hnat)
  have hsqrt : D * (k - 1) ≤ Nat.sqrt (rem.toNat / W.toNat) :=
    Nat.le_sqrt.mpr (by simpa [pow_two] using hdiv1)
  have hdiv2 : k - 1 ≤ Nat.sqrt (rem.toNat / W.toNat) / D :=
    (Nat.le_div_iff_mul_le hD).mpr (by simpa [Nat.mul_comm] using hsqrt)
  omega

theorem scanRight_step_lt_maxScanSteps {W : Int} (hW : 0 < W) {D : Nat} (hD : 0 < D)
    (C rem : Int) (k : Nat)
    (hle : W * ((D : Int) * (-(Hex.Internal.LLLState.nearestQuotient C D) + (k : Int)) + C) ^ 2 ≤ rem) :
    k < maxScanSteps W D rem := by
  have hrem_nn : 0 ≤ rem := le_trans (mul_nonneg hW.le (sq_nonneg _)) hle
  by_cases hk2 : 2 ≤ k
  · apply scan_step_lt_maxScanSteps_aux hW hD _ hk2
    have hcent := nearestQuotient_neg_bounds C hD
    set r0 : Int := (D : Int) * (-(Hex.Internal.LLLState.nearestQuotient C D)) + C
    have hD_int : (0 : Int) < (D : Int) := by exact_mod_cast hD
    have hk_sub : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
    have hlin : (D : Int) * ((k - 1 : Nat) : Int) ≤ r0 + (k : Int) * (D : Int) := by
      rw [hk_sub]
      nlinarith
    have hnonneg : 0 ≤ (D : Int) * ((k - 1 : Nat) : Int) := by positivity
    have hsq : ((D : Int) * ((k - 1 : Nat) : Int)) ^ 2 ≤ (r0 + (k : Int) * (D : Int)) ^ 2 := by
      nlinarith
    have hr : (D : Int) * (-(Hex.Internal.LLLState.nearestQuotient C D) + (k : Int)) + C =
        r0 + (k : Int) * (D : Int) := by dsimp [r0]; ring
    rw [hr] at hle
    exact (mul_le_mul_of_nonneg_left hsq hW.le).trans hle
  · unfold maxScanSteps
    rw [ite_eq_right (not_lt.mpr hrem_nn)]
    exact Nat.lt_of_lt_of_le (by omega : k < 2) (Nat.le_add_left 2 _)

theorem scanLeft_step_lt_maxScanSteps {W : Int} (hW : 0 < W) {D : Nat} (hD : 0 < D)
    (C rem : Int) (k : Nat)
    (hle : W * ((D : Int) * (-(Hex.Internal.LLLState.nearestQuotient C D) - (k : Int)) + C) ^ 2 ≤ rem) :
    k < maxScanSteps W D rem := by
  have hrem_nn : 0 ≤ rem := le_trans (mul_nonneg hW.le (sq_nonneg _)) hle
  by_cases hk2 : 2 ≤ k
  · apply scan_step_lt_maxScanSteps_aux hW hD _ hk2
    have hcent := nearestQuotient_neg_bounds C hD
    set r0 : Int := (D : Int) * (-(Hex.Internal.LLLState.nearestQuotient C D)) + C
    have hD_int : (0 : Int) < (D : Int) := by exact_mod_cast hD
    have hk_sub : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
    have hlin : r0 - (k : Int) * (D : Int) ≤ -((D : Int) * ((k - 1 : Nat) : Int)) := by
      rw [hk_sub]
      nlinarith
    have hnonneg : 0 ≤ (D : Int) * ((k - 1 : Nat) : Int) := by positivity
    have hsq : ((D : Int) * ((k - 1 : Nat) : Int)) ^ 2 ≤ (r0 - (k : Int) * (D : Int)) ^ 2 := by
      nlinarith
    have hr : (D : Int) * (-(Hex.Internal.LLLState.nearestQuotient C D) - (k : Int)) + C =
        r0 - (k : Int) * (D : Int) := by dsimp [r0]; ring
    rw [hr] at hle
    exact (mul_le_mul_of_nonneg_left hsq hW.le).trans hle
  · unfold maxScanSteps
    rw [ite_eq_right (not_lt.mpr hrem_nn)]
    exact Nat.lt_of_lt_of_le (by omega : k < 2) (Nat.le_add_left 2 _)

/-! ## Pure-Lean Reference Specification `enumBlock` -/

/-- Mutable accumulator threaded through pure-Lean Schnorr–Euchner enumeration.
`nodes` counts total recursive tree nodes visited; `maxAbsCoord` tracks the maximum
absolute value of every accepted coordinate explored during the search. -/
structure EnumState (s : Nat) where
  bestZ : Fin s → Int
  bestNorm : Int
  nodes : Nat
  maxAbsCoord : Nat

/-- Effective search upper bound combining current `bestNorm` with optional Minkowski cap `cap?`. -/
def enumCap (cap? : Option Int) (bestNorm : Int) : Int :=
  match cap? with
  | none => bestNorm
  | some M => min bestNorm M

theorem enumCap_le_bestNorm (cap? : Option Int) (bestNorm : Int) :
    enumCap cap? bestNorm ≤ bestNorm := by
  cases cap? <;> simp [enumCap]

theorem enumCap_mono {cap? : Option Int} {a b : Int} (h : a ≤ b) :
    enumCap cap? a ≤ enumCap cap? b := by
  cases cap? with
  | none => exact h
  | some M => exact min_le_min_right M h

theorem le_enumCap_of_le {cap? : Option Int} {B bestNorm : Int}
    (hb : B ≤ bestNorm) (hcap : ∀ M, cap? = some M → B ≤ M) :
    B ≤ enumCap cap? bestNorm := by
  cases cap? with
  | none => exact hb
  | some M => exact le_min hb (hcap M rfl)

/-- Center-outward right scan: visits `z0 + k, z0 + k + 1, ...` while
`W * (D * val + C)^2 ≤ enumCap cap? st.bestNorm - suffixCost`. -/
def enumScanRight {s : Nat} (W : Int) (D : Nat) (C z0 suffixCost : Int)
    (cap? : Option Int) (visit : Int → EnumState s → EnumState s)
    (k : Nat) : Nat → EnumState s → EnumState s
  | 0, st => st
  | fuel + 1, st =>
    let val : Int := z0 + (k : Int)
    let term : Int := W * ((D : Int) * val + C) ^ 2
    let rem : Int := enumCap cap? st.bestNorm - suffixCost
    if term ≤ rem then
      enumScanRight W D C z0 suffixCost cap? visit (k + 1) fuel (visit val st)
    else
      st

/-- Center-outward left scan: visits `z0 - k, z0 - k - 1, ...` while
`W * (D * val + C)^2 ≤ enumCap cap? st.bestNorm - suffixCost`. -/
def enumScanLeft {s : Nat} (W : Int) (D : Nat) (C z0 suffixCost : Int)
    (cap? : Option Int) (visit : Int → EnumState s → EnumState s)
    (k : Nat) : Nat → EnumState s → EnumState s
  | 0, st => st
  | fuel + 1, st =>
    let val : Int := z0 - (k : Int)
    let term : Int := W * ((D : Int) * val + C) ^ 2
    let rem : Int := enumCap cap? st.bestNorm - suffixCost
    if term ≤ rem then
      enumScanLeft W D C z0 suffixCost cap? visit (k + 1) fuel (visit val st)
    else
      st

/-- Computable test for `z ≠ 0` on `Fin s → Int`. -/
def vecIsNonzero {s : Nat} (z : Fin s → Int) : Bool :=
  (List.finRange s).any (fun i => decide (z i ≠ 0))

theorem vecIsNonzero_eq_true_iff {s : Nat} (z : Fin s → Int) :
    vecIsNonzero z = true ↔ z ≠ 0 := by
  unfold vecIsNonzero
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, hi⟩ hz0
    have hne : z i ≠ 0 := of_decide_eq_true hi
    exact hne (congrFun hz0 i)
  · intro hne
    by_contra hall
    apply hne
    funext i
    by_contra hzi
    exact hall ⟨i, List.mem_finRange i, decide_eq_true hzi⟩

/-- Top-down recursive Schnorr–Euchner enumeration over levels `r - 1, ..., 0`. -/
def enumRec {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n) (cap? : Option Int) :
    (r : Nat) → r ≤ stop - start →
    (Fin (stop - start) → Int) → Int → EnumState (stop - start) → EnumState (stop - start)
  | 0, _, z, suffixCost, st =>
    let st' := { st with nodes := st.nodes + 1 }
    if vecIsNonzero z = true ∧ suffixCost < st'.bestNorm then
      { st' with bestZ := z, bestNorm := suffixCost }
    else
      st'
  | u + 1, hu, z, suffixCost, st =>
    let st0 := { st with nodes := st.nodes + 1 }
    let uFin : Fin (stop - start) := ⟨u, by omega⟩
    let C : Int := blockTailSum sState start stop hstop z uFin
    let D : Nat := blockD1Nat sState start stop hstop uFin
    let W : Int := blockWeight sState start stop hstop uFin
    let z0 : Int := -(Hex.Internal.LLLState.nearestQuotient C D)
    let fuel : Nat := maxScanSteps W D (enumCap cap? st0.bestNorm - suffixCost)
    let visit : Int → EnumState (stop - start) → EnumState (stop - start) :=
      fun val stCur =>
        let term : Int := W * ((D : Int) * val + C) ^ 2
        let z' : Fin (stop - start) → Int := fun i => if i = uFin then val else z i
        let stIn : EnumState (stop - start) :=
          { stCur with maxAbsCoord := max stCur.maxAbsCoord val.natAbs }
        enumRec sState start stop hstop cap? u (by omega) z' (suffixCost + term) stIn
    let stR := enumScanRight W D C z0 suffixCost cap? visit 0 fuel st0
    enumScanLeft W D C z0 suffixCost cap? visit 1 fuel stR

/-- Reference center-outward convex Schnorr–Euchner block enumeration starting from
`bestZ = e_0`, `bestNorm = W_0 * d_{start+1}^2`, with optional Minkowski cap `cap?`. -/
def enumBlock {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ n)
    (cap? : Option Int := none) : EnumState (stop - start) :=
  let initNorm : Int :=
    blockWeight sState start stop hstop ⟨0, by omega⟩ *
      (blockD1 sState start stop hstop ⟨0, by omega⟩) ^ 2
  let initState : EnumState (stop - start) :=
    { bestZ := blockUnit0 start stop
      bestNorm := initNorm
      nodes := 0
      maxAbsCoord := 1 }
  enumRec sState start stop hstop cap? (stop - start) le_rfl (fun _ => 0) 0 initState

/-! ## Generic Combinator Lemmas for `enumScanRight` and `enumScanLeft` -/

private theorem enumScanRight_inv {s : Nat} (W : Int) (D : Nat) (C z0 suffixCost : Int)
    (cap? : Option Int) (visit : Int → EnumState s → EnumState s)
    (P : EnumState s → Prop)
    (hvisit : ∀ val st, P st →
      W * ((D : Int) * val + C) ^ 2 ≤ enumCap cap? st.bestNorm - suffixCost →
      P (visit val st)) :
    ∀ fuel k st, P st → P (enumScanRight W D C z0 suffixCost cap? visit k fuel st)
  | 0, _, _, hP => hP
  | fuel + 1, k, st, hP => by
    dsimp only [enumScanRight]
    split_ifs with hcond
    · exact enumScanRight_inv W D C z0 suffixCost cap? visit P hvisit fuel (k + 1) _
        (hvisit _ st hP hcond)
    · exact hP

private theorem enumScanLeft_inv {s : Nat} (W : Int) (D : Nat) (C z0 suffixCost : Int)
    (cap? : Option Int) (visit : Int → EnumState s → EnumState s)
    (P : EnumState s → Prop)
    (hvisit : ∀ val st, P st →
      W * ((D : Int) * val + C) ^ 2 ≤ enumCap cap? st.bestNorm - suffixCost →
      P (visit val st)) :
    ∀ fuel k st, P st → P (enumScanLeft W D C z0 suffixCost cap? visit k fuel st)
  | 0, _, _, hP => hP
  | fuel + 1, k, st, hP => by
    dsimp only [enumScanLeft]
    split_ifs with hcond
    · exact enumScanLeft_inv W D C z0 suffixCost cap? visit P hvisit fuel (k + 1) _
        (hvisit _ st hP hcond)
    · exact hP

private theorem enumScanRight_bestNorm_le {s : Nat} (W : Int) (D : Nat) (C z0 suffixCost : Int)
    (cap? : Option Int) (visit : Int → EnumState s → EnumState s)
    (hdec : ∀ val st, (visit val st).bestNorm ≤ st.bestNorm) :
    ∀ fuel k st, (enumScanRight W D C z0 suffixCost cap? visit k fuel st).bestNorm ≤ st.bestNorm := by
  intro fuel k st
  exact enumScanRight_inv W D C z0 suffixCost cap? visit (fun st' => st'.bestNorm ≤ st.bestNorm)
    (fun val st' hle _ => (hdec val st').trans hle) fuel k st le_rfl

private theorem enumScanLeft_bestNorm_le {s : Nat} (W : Int) (D : Nat) (C z0 suffixCost : Int)
    (cap? : Option Int) (visit : Int → EnumState s → EnumState s)
    (hdec : ∀ val st, (visit val st).bestNorm ≤ st.bestNorm) :
    ∀ fuel k st, (enumScanLeft W D C z0 suffixCost cap? visit k fuel st).bestNorm ≤ st.bestNorm := by
  intro fuel k st
  exact enumScanLeft_inv W D C z0 suffixCost cap? visit (fun st' => st'.bestNorm ≤ st.bestNorm)
    (fun val st' hle _ => (hdec val st').trans hle) fuel k st le_rfl

private theorem enumScanRight_visits_target {s : Nat} (W : Int) (D : Nat) (C z0 suffixCost : Int)
    (cap? : Option Int) (visit : Int → EnumState s → EnumState s) (B : Int) (target : Nat)
    (hdec : ∀ val st, (visit val st).bestNorm ≤ st.bestNorm)
    (hcap : ∀ M, cap? = some M → B ≤ M)
    (htarget : ∀ st, (visit (z0 + (target : Int)) st).bestNorm ≤ B) :
    ∀ fuel k st, k ≤ target → target < k + fuel →
      (∀ j, k ≤ j → j ≤ target → W * ((D : Int) * (z0 + (j : Int)) + C) ^ 2 ≤ B - suffixCost) →
      (enumScanRight W D C z0 suffixCost cap? visit k fuel st).bestNorm ≤ B
  | 0, k, _, hk, hlt, _ => by omega
  | fuel + 1, k, st, hk, hlt, hmono => by
    dsimp only [enumScanRight]
    by_cases hB : st.bestNorm ≤ B
    · split_ifs with hcond
      · exact (enumScanRight_bestNorm_le W D C z0 suffixCost cap? visit hdec fuel (k + 1) _).trans
          ((hdec _ st).trans hB)
      · exact hB
    · have hltB : B ≤ st.bestNorm := le_of_lt (lt_of_not_ge hB)
      have hB_cap : B ≤ enumCap cap? st.bestNorm := le_enumCap_of_le hltB hcap
      have hcond : W * ((D : Int) * (z0 + (k : Int)) + C) ^ 2 ≤
          enumCap cap? st.bestNorm - suffixCost :=
        (hmono k le_rfl hk).trans (by omega)
      rw [ite_eq_left hcond]
      by_cases heq : k = target
      · subst heq
        exact (enumScanRight_bestNorm_le W D C z0 suffixCost cap? visit hdec fuel (k + 1) _).trans
          (htarget st)
      · exact enumScanRight_visits_target W D C z0 suffixCost cap? visit B target hdec hcap
          htarget fuel (k + 1) (visit (z0 + (k : Int)) st) (by omega) (by omega)
          (fun j hj1 hj2 => hmono j (by omega) hj2)

private theorem enumScanLeft_visits_target {s : Nat} (W : Int) (D : Nat) (C z0 suffixCost : Int)
    (cap? : Option Int) (visit : Int → EnumState s → EnumState s) (B : Int) (target : Nat)
    (hdec : ∀ val st, (visit val st).bestNorm ≤ st.bestNorm)
    (hcap : ∀ M, cap? = some M → B ≤ M)
    (htarget : ∀ st, (visit (z0 - (target : Int)) st).bestNorm ≤ B) :
    ∀ fuel k st, k ≤ target → target < k + fuel →
      (∀ j, k ≤ j → j ≤ target → W * ((D : Int) * (z0 - (j : Int)) + C) ^ 2 ≤ B - suffixCost) →
      (enumScanLeft W D C z0 suffixCost cap? visit k fuel st).bestNorm ≤ B
  | 0, k, _, hk, hlt, _ => by omega
  | fuel + 1, k, st, hk, hlt, hmono => by
    dsimp only [enumScanLeft]
    by_cases hB : st.bestNorm ≤ B
    · split_ifs with hcond
      · exact (enumScanLeft_bestNorm_le W D C z0 suffixCost cap? visit hdec fuel (k + 1) _).trans
          ((hdec _ st).trans hB)
      · exact hB
    · have hltB : B ≤ st.bestNorm := le_of_lt (lt_of_not_ge hB)
      have hB_cap : B ≤ enumCap cap? st.bestNorm := le_enumCap_of_le hltB hcap
      have hcond : W * ((D : Int) * (z0 - (k : Int)) + C) ^ 2 ≤
          enumCap cap? st.bestNorm - suffixCost :=
        (hmono k le_rfl hk).trans (by omega)
      rw [ite_eq_left hcond]
      by_cases heq : k = target
      · subst heq
        exact (enumScanLeft_bestNorm_le W D C z0 suffixCost cap? visit hdec fuel (k + 1) _).trans
          (htarget st)
      · exact enumScanLeft_visits_target W D C z0 suffixCost cap? visit B target hdec hcap
          htarget fuel (k + 1) (visit (z0 - (k : Int)) st) (by omega) (by omega)
          (fun j hj1 hj2 => hmono j (by omega) hj2)

private theorem enumScanRight_nodes {s : Nat} (W : Int) (D : Nat) (C z0 suffixCost initBound : Int)
    (cap? : Option Int) (visit : Int → EnumState s → EnumState s) (childMax : Nat)
    (hdec : ∀ val st, (visit val st).bestNorm ≤ st.bestNorm)
    (hchild : ∀ val st, st.bestNorm ≤ initBound →
      W * ((D : Int) * val + C) ^ 2 ≤ enumCap cap? st.bestNorm - suffixCost →
      (visit val st).nodes ≤ st.nodes + childMax) :
    ∀ fuel k st, st.bestNorm ≤ initBound →
      ∃ m : Nat,
        (enumScanRight W D C z0 suffixCost cap? visit k fuel st).nodes ≤ st.nodes + m * childMax ∧
        (0 < m →
          W * ((D : Int) * (z0 + (k : Int)) + C) ^ 2 ≤ initBound - suffixCost ∧
          W * ((D : Int) * (z0 + ((k + m - 1 : Nat) : Int)) + C) ^ 2 ≤ initBound - suffixCost)
  | 0, _, _, _ => ⟨0, by simp [enumScanRight], by omega⟩
  | fuel + 1, k, st, hst => by
    dsimp only [enumScanRight]
    split_ifs with hcond
    · have hst' : (visit (z0 + (k : Int)) st).bestNorm ≤ initBound :=
        (hdec _ st).trans hst
      have hstep : (visit (z0 + (k : Int)) st).nodes ≤ st.nodes + childMax :=
        hchild _ st hst hcond
      have hacc0 : W * ((D : Int) * (z0 + (k : Int)) + C) ^ 2 ≤ initBound - suffixCost :=
        hcond.trans (by linarith [enumCap_le_bestNorm cap? st.bestNorm])
      obtain ⟨m', hm_nodes, hm_acc⟩ :=
        enumScanRight_nodes W D C z0 suffixCost initBound cap? visit childMax hdec hchild
          fuel (k + 1) (visit (z0 + (k : Int)) st) hst'
      refine ⟨m' + 1, ?_, ?_⟩
      · calc
          _ ≤ (visit (z0 + (k : Int)) st).nodes + m' * childMax := hm_nodes
          _ ≤ (st.nodes + childMax) + m' * childMax := Nat.add_le_add_right hstep _
          _ = st.nodes + (m' + 1) * childMax := by ring
      · intro _
        refine ⟨hacc0, ?_⟩
        rcases Nat.eq_zero_or_pos m' with rfl | hm'_pos
        · simpa using hacc0
        · have hidx : k + (m' + 1) - 1 = k + 1 + m' - 1 := by omega
          rw [hidx]
          exact (hm_acc hm'_pos).2
    · exact ⟨0, by simp, by omega⟩

private theorem enumScanLeft_nodes {s : Nat} (W : Int) (D : Nat) (C z0 suffixCost initBound : Int)
    (cap? : Option Int) (visit : Int → EnumState s → EnumState s) (childMax : Nat)
    (hdec : ∀ val st, (visit val st).bestNorm ≤ st.bestNorm)
    (hchild : ∀ val st, st.bestNorm ≤ initBound →
      W * ((D : Int) * val + C) ^ 2 ≤ enumCap cap? st.bestNorm - suffixCost →
      (visit val st).nodes ≤ st.nodes + childMax) :
    ∀ fuel k st, st.bestNorm ≤ initBound →
      ∃ m : Nat,
        (enumScanLeft W D C z0 suffixCost cap? visit k fuel st).nodes ≤ st.nodes + m * childMax ∧
        (0 < m →
          W * ((D : Int) * (z0 - (k : Int)) + C) ^ 2 ≤ initBound - suffixCost ∧
          W * ((D : Int) * (z0 - ((k + m - 1 : Nat) : Int)) + C) ^ 2 ≤ initBound - suffixCost)
  | 0, _, _, _ => ⟨0, by simp [enumScanLeft], by omega⟩
  | fuel + 1, k, st, hst => by
    dsimp only [enumScanLeft]
    split_ifs with hcond
    · have hst' : (visit (z0 - (k : Int)) st).bestNorm ≤ initBound :=
        (hdec _ st).trans hst
      have hstep : (visit (z0 - (k : Int)) st).nodes ≤ st.nodes + childMax :=
        hchild _ st hst hcond
      have hacc0 : W * ((D : Int) * (z0 - (k : Int)) + C) ^ 2 ≤ initBound - suffixCost :=
        hcond.trans (by linarith [enumCap_le_bestNorm cap? st.bestNorm])
      obtain ⟨m', hm_nodes, hm_acc⟩ :=
        enumScanLeft_nodes W D C z0 suffixCost initBound cap? visit childMax hdec hchild
          fuel (k + 1) (visit (z0 - (k : Int)) st) hst'
      refine ⟨m' + 1, ?_, ?_⟩
      · calc
          _ ≤ (visit (z0 - (k : Int)) st).nodes + m' * childMax := hm_nodes
          _ ≤ (st.nodes + childMax) + m' * childMax := Nat.add_le_add_right hstep _
          _ = st.nodes + (m' + 1) * childMax := by ring
      · intro _
        refine ⟨hacc0, ?_⟩
        rcases Nat.eq_zero_or_pos m' with rfl | hm'_pos
        · simpa using hacc0
        · have hidx : k + (m' + 1) - 1 = k + 1 + m' - 1 := by omega
          rw [hidx]
          exact (hm_acc hm'_pos).2
    · exact ⟨0, by simp, by omega⟩

/-! ## Correctness: Nonzero, Exact Norm, Global Optimality, and Minkowski Bound -/

private theorem enumRec_bestNorm_le {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n) (cap? : Option Int) :
    ∀ (r : Nat) (hr : r ≤ stop - start) (z : Fin (stop - start) → Int)
      (suffixCost : Int) (st : EnumState (stop - start)),
      (enumRec sState start stop hstop cap? r hr z suffixCost st).bestNorm ≤ st.bestNorm
  | 0, _, z, suffixCost, st => by
    unfold enumRec
    dsimp only
    split_ifs with h
    · exact le_of_lt h.2
    · exact le_rfl
  | u + 1, hu, z, suffixCost, st => by
    unfold enumRec
    dsimp only
    let uFin : Fin (stop - start) := ⟨u, by omega⟩
    let C : Int := blockTailSum sState start stop hstop z uFin
    let D : Nat := blockD1Nat sState start stop hstop uFin
    let W : Int := blockWeight sState start stop hstop uFin
    let z0 : Int := -(Hex.Internal.LLLState.nearestQuotient C D)
    let st0 := { st with nodes := st.nodes + 1 }
    let fuel : Nat := maxScanSteps W D (enumCap cap? st0.bestNorm - suffixCost)
    let visit : Int → EnumState (stop - start) → EnumState (stop - start) :=
      fun val stCur =>
        let term : Int := W * ((D : Int) * val + C) ^ 2
        let z' : Fin (stop - start) → Int := fun i => if i = uFin then val else z i
        let stIn : EnumState (stop - start) :=
          { stCur with maxAbsCoord := max stCur.maxAbsCoord val.natAbs }
        enumRec sState start stop hstop cap? u (by omega) z' (suffixCost + term) stIn
    have hdec : ∀ (val : Int) (stCur : EnumState (stop - start)),
        (visit val stCur).bestNorm ≤ stCur.bestNorm :=
      fun val stCur => enumRec_bestNorm_le sState start stop hstop cap? u (by omega) _ _ _
    have hL := enumScanLeft_bestNorm_le W D C z0 suffixCost cap? visit hdec fuel 1
      (enumScanRight W D C z0 suffixCost cap? visit 0 fuel st0)
    have hR := enumScanRight_bestNorm_le W D C z0 suffixCost cap? visit hdec fuel 0 st0
    exact hL.trans hR

private theorem enumRec_valid_state {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstop : stop ≤ n) (cap? : Option Int) :
    ∀ (r : Nat) (hr : r ≤ stop - start) (z : Fin (stop - start) → Int)
      (suffixCost : Int) (st : EnumState (stop - start)),
      suffixCost = suffixClearedNorm sState start stop hstop r z →
      st.bestZ ≠ 0 ∧ st.bestNorm = blockClearedNorm sState start stop hstop st.bestZ →
      let res := enumRec sState start stop hstop cap? r hr z suffixCost st
      res.bestZ ≠ 0 ∧ res.bestNorm = blockClearedNorm sState start stop hstop res.bestZ
  | 0, _, z, suffixCost, st, hsuf, hst => by
    unfold enumRec
    dsimp only
    split_ifs with h
    · have hnz : z ≠ 0 := (vecIsNonzero_eq_true_iff z).mp h.1
      rw [suffixClearedNorm_zero] at hsuf
      exact ⟨hnz, hsuf⟩
    · exact hst
  | u + 1, hu, z, suffixCost, st, hsuf, hst => by
    unfold enumRec
    dsimp only
    let uFin : Fin (stop - start) := ⟨u, by omega⟩
    let C : Int := blockTailSum sState start stop hstop z uFin
    let D : Nat := blockD1Nat sState start stop hstop uFin
    let W : Int := blockWeight sState start stop hstop uFin
    let z0 : Int := -(Hex.Internal.LLLState.nearestQuotient C D)
    let st0 := { st with nodes := st.nodes + 1 }
    let fuel : Nat := maxScanSteps W D (enumCap cap? st0.bestNorm - suffixCost)
    let visit : Int → EnumState (stop - start) → EnumState (stop - start) :=
      fun val stCur =>
        let term : Int := W * ((D : Int) * val + C) ^ 2
        let z' : Fin (stop - start) → Int := fun i => if i = uFin then val else z i
        let stIn : EnumState (stop - start) :=
          { stCur with maxAbsCoord := max stCur.maxAbsCoord val.natAbs }
        enumRec sState start stop hstop cap? u (by omega) z' (suffixCost + term) stIn
    let P : EnumState (stop - start) → Prop := fun stCur =>
      stCur.bestZ ≠ 0 ∧ stCur.bestNorm = blockClearedNorm sState start stop hstop stCur.bestZ
    have hvisit : ∀ val stCur, P stCur →
        W * ((D : Int) * val + C) ^ 2 ≤ enumCap cap? stCur.bestNorm - suffixCost →
        P (visit val stCur) := by
      intro val stCur hP _
      let z' : Fin (stop - start) → Int := fun i => if i = uFin then val else z i
      have hagree : ∀ t : Fin (stop - start), u + 1 ≤ t.val → z' t = z t := by
        intro t ht
        have hne : t ≠ uFin := fun heq => by subst heq; dsimp [uFin] at ht; omega
        simp [z', hne]
      have hnum : blockNumer sState start stop hstop z' uFin = (D : Int) * val + C := by
        unfold blockNumer blockD1
        rw [blockTailSum_congr_suffix sState start stop hstop uFin hagree]
        simp [z', D, C, blockD1Nat]
      have hsuf' :
          suffixCost + W * ((D : Int) * val + C) ^ 2 =
            suffixClearedNorm sState start stop hstop u z' := by
        rw [suffixClearedNorm_step sState start stop hstop u (by omega) z',
          suffixClearedNorm_congr sState start stop hstop (u + 1) (z₂ := z) hagree, ← hsuf]
        change suffixCost + W * ((D : Int) * val + C) ^ 2 =
          suffixCost + W * (blockNumer sState start stop hstop z' uFin) ^ 2
        rw [hnum]
      exact enumRec_valid_state sState start stop hstop cap? u (by omega) z' _ _ hsuf' hP
    have hR := enumScanRight_inv W D C z0 suffixCost cap? visit P hvisit fuel 0 st0 hst
    exact enumScanLeft_inv W D C z0 suffixCost cap? visit P hvisit fuel 1 _ hR

/-- `enumBlock` always returns a nonzero integer coordinate vector. -/
theorem enumBlock_nonzero {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ n)
    (cap? : Option Int := none) :
    (enumBlock sState start stop hstart hstop cap?).bestZ ≠ 0 := by
  unfold enumBlock
  exact (enumRec_valid_state sState start stop hstop cap? (stop - start) le_rfl (fun _ => 0) 0 _
    (suffixClearedNorm_top sState start stop hstop _).symm
    ⟨blockUnit0_ne_zero hstart, (blockClearedNorm_unit0 sState start stop hstart hstop).symm⟩).1

/-- `enumBlock`'s returned `bestNorm` equals `blockClearedNorm` of its returned `bestZ`. -/
theorem enumBlock_norm_eq {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ n)
    (cap? : Option Int := none) :
    (enumBlock sState start stop hstart hstop cap?).bestNorm =
      blockClearedNorm sState start stop hstop
        (enumBlock sState start stop hstart hstop cap?).bestZ := by
  unfold enumBlock
  exact (enumRec_valid_state sState start stop hstop cap? (stop - start) le_rfl (fun _ => 0) 0 _
    (suffixClearedNorm_top sState start stop hstop _).symm
    ⟨blockUnit0_ne_zero hstart, (blockClearedNorm_unit0 sState start stop hstart hstop).symm⟩).2

private theorem enumRec_optimal_aux {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (start stop : Nat) (hstop : stop ≤ n) (cap? : Option Int) :
    ∀ (r : Nat) (hr : r ≤ stop - start) (z zStar : Fin (stop - start) → Int)
      (suffixCost : Int) (st : EnumState (stop - start)),
      suffixCost = suffixClearedNorm sState start stop hstop r z →
      zStar ≠ 0 →
      (∀ t : Fin (stop - start), r ≤ t.val → zStar t = z t) →
      (∀ M, cap? = some M → blockClearedNorm sState start stop hstop zStar ≤ M) →
      (enumRec sState start stop hstop cap? r hr z suffixCost st).bestNorm ≤
        blockClearedNorm sState start stop hstop zStar
  | 0, _, z, zStar, suffixCost, st, hsuf, hzStar_ne, hagree, _ => by
    have heq : zStar = z := funext fun t => hagree t (Nat.zero_le _)
    subst heq
    rw [suffixClearedNorm_zero] at hsuf
    unfold enumRec
    dsimp only
    have hnz : vecIsNonzero zStar = true := (vecIsNonzero_eq_true_iff zStar).mpr hzStar_ne
    rw [hsuf]
    split_ifs with hlt
    · exact le_rfl
    · have hnotlt : ¬ (blockClearedNorm sState start stop hstop zStar < st.bestNorm) :=
        fun h => hlt ⟨hnz, h⟩
      exact le_of_not_gt hnotlt
  | u + 1, hu, z, zStar, suffixCost, st, hsuf, hzStar_ne, hagree, hcap => by
    unfold enumRec
    dsimp only
    let uFin : Fin (stop - start) := ⟨u, by omega⟩
    let C : Int := blockTailSum sState start stop hstop z uFin
    let D : Nat := blockD1Nat sState start stop hstop uFin
    let W : Int := blockWeight sState start stop hstop uFin
    let z0 : Int := -(Hex.Internal.LLLState.nearestQuotient C D)
    let st0 := { st with nodes := st.nodes + 1 }
    let fuel : Nat := maxScanSteps W D (enumCap cap? st0.bestNorm - suffixCost)
    let B : Int := blockClearedNorm sState start stop hstop zStar
    let visit : Int → EnumState (stop - start) → EnumState (stop - start) :=
      fun val stCur =>
        let term : Int := W * ((D : Int) * val + C) ^ 2
        let z' : Fin (stop - start) → Int := fun i => if i = uFin then val else z i
        let stIn : EnumState (stop - start) :=
          { stCur with maxAbsCoord := max stCur.maxAbsCoord val.natAbs }
        enumRec sState start stop hstop cap? u (by omega) z' (suffixCost + term) stIn
    have hdec : ∀ val stCur, (visit val stCur).bestNorm ≤ stCur.bestNorm :=
      fun val stCur => enumRec_bestNorm_le sState start stop hstop cap? u (by omega) _ _ _
    have hW_pos : 0 < W := blockWeight_pos sState hvalid hind start stop hstop uFin
    have hD_pos : 0 < D := blockD1Nat_pos sState hvalid hind start stop hstop uFin
    -- If `st0.bestNorm ≤ B`, monotonicity of `bestNorm` closes immediately.
    by_cases halready : st0.bestNorm ≤ B
    · exact (enumScanLeft_bestNorm_le _ _ _ _ _ _ _ hdec _ 1 _).trans
        ((enumScanRight_bestNorm_le _ _ _ _ _ _ _ hdec _ 0 _).trans halready)
    have hB_le_st0 : B ≤ st0.bestNorm := le_of_lt (lt_of_not_ge halready)
    have hB_le_cap0 : B ≤ enumCap cap? st0.bestNorm := le_enumCap_of_le hB_le_st0 hcap
    -- Relate `zStar uFin`'s term to `B - suffixCost`.
    have hsuf_star : suffixCost = suffixClearedNorm sState start stop hstop (u + 1) zStar := by
      rw [hsuf]
      exact suffixClearedNorm_congr sState start stop hstop (u + 1) (fun t ht => (hagree t ht).symm)
    have htail_star : C = blockTailSum sState start stop hstop zStar uFin :=
      blockTailSum_congr_suffix sState start stop hstop uFin (fun t ht => (hagree t ht).symm)
    have hterm_star_le : W * ((D : Int) * zStar uFin + C) ^ 2 ≤ B - suffixCost := by
      have hstep := suffixClearedNorm_step sState start stop hstop u (by omega) zStar
      have hle_full := suffixClearedNorm_le_blockClearedNorm sState hvalid hind start stop hstop u zStar
      have hnum : blockNumer sState start stop hstop zStar uFin = (D : Int) * zStar uFin + C := by
        unfold blockNumer blockD1
        rw [htail_star]
        rfl
      rw [hnum, ← hsuf_star] at hstep
      linarith
    -- Visiting `val = zStar uFin` achieves `bestNorm ≤ B` by the induction hypothesis at `u`.
    have hvisit_star : ∀ stCur, (visit (zStar uFin) stCur).bestNorm ≤ B := by
      intro stCur
      let z' : Fin (stop - start) → Int := fun i => if i = uFin then zStar uFin else z i
      have hagree' : ∀ t : Fin (stop - start), u ≤ t.val → zStar t = z' t := by
        intro t ht
        by_cases htu : t = uFin
        · subst htu; simp [z']
        · have hgt : u + 1 ≤ t.val := by
            have hne : t.val ≠ u := fun h => htu (Fin.ext h)
            omega
          simp [z', htu, hagree t hgt]
      have hnum' :
          blockNumer sState start stop hstop z' uFin = (D : Int) * zStar uFin + C := by
        unfold blockNumer blockD1
        have htail' : blockTailSum sState start stop hstop z' uFin = C :=
          blockTailSum_congr_suffix sState start stop hstop uFin fun t ht => by
            have hne : t ≠ uFin := fun h => by subst h; dsimp [uFin] at ht; omega
            simp [z', hne]
        rw [htail']
        simp [z', D, blockD1Nat]
      have hsuf' :
          suffixCost + W * ((D : Int) * zStar uFin + C) ^ 2 =
            suffixClearedNorm sState start stop hstop u z' := by
        rw [suffixClearedNorm_step sState start stop hstop u (by omega) z',
          suffixClearedNorm_congr sState start stop hstop (u + 1) (z₂ := z) (fun t ht => by
            have hne : t ≠ uFin := fun h => by subst h; dsimp [uFin] at ht; omega
            simp [z', hne]),
          ← hsuf]
        change suffixCost + W * ((D : Int) * zStar uFin + C) ^ 2 =
          suffixCost + W * (blockNumer sState start stop hstop z' uFin) ^ 2
        rw [hnum']
      exact enumRec_optimal_aux sState hvalid hind start stop hstop cap? u (by omega) z' zStar
        _ _ hsuf' hzStar_ne hagree' hcap
    -- Case split on whether `zStar uFin ≥ z0` (visited by `enumScanRight`) or `< z0` (`enumScanLeft`).
    by_cases hside : z0 ≤ zStar uFin
    · let target : Nat := (zStar uFin - z0).toNat
      have hval_eq : z0 + (target : Int) = zStar uFin := by
        dsimp [target]
        omega
      have htarget_lt : target < 0 + fuel := by
        rw [Nat.zero_add]
        apply scanRight_step_lt_maxScanSteps hW_pos hD_pos C
        have hval_eq' : -(Hex.Internal.LLLState.nearestQuotient C D) + (target : Int) = zStar uFin := hval_eq
        rw [hval_eq']
        exact hterm_star_le.trans (by omega)
      have hR_le :
          (enumScanRight W D C z0 suffixCost cap? visit 0 fuel st0).bestNorm ≤ B := by
        refine enumScanRight_visits_target W D C z0 suffixCost cap? visit B target hdec hcap
          (by simpa [hval_eq] using hvisit_star) fuel 0 st0 (Nat.zero_le _) htarget_lt ?_
        intro j _ hj
        have hmono := scanRight_term_mono hW_pos hD_pos C hj
        change W * ((D : Int) * (z0 + (j : Int)) + C) ^ 2 ≤
          W * ((D : Int) * (z0 + (target : Int)) + C) ^ 2 at hmono
        rw [hval_eq] at hmono
        exact hmono.trans hterm_star_le
      exact (enumScanLeft_bestNorm_le _ _ _ _ _ _ _ hdec _ 1 _).trans hR_le
    · let target : Nat := (z0 - zStar uFin).toNat
      have htarget_pos : 1 ≤ target := by dsimp [target]; omega
      have hval_eq : z0 - (target : Int) = zStar uFin := by
        dsimp [target]
        omega
      have htarget_lt : target < 1 + fuel := by
        have hval_eq' : -(Hex.Internal.LLLState.nearestQuotient C D) - (target : Int) = zStar uFin := hval_eq
        have hlt := scanLeft_step_lt_maxScanSteps hW_pos hD_pos C
          (enumCap cap? st0.bestNorm - suffixCost) target
          (by rw [hval_eq']; exact hterm_star_le.trans (by omega))
        omega
      refine enumScanLeft_visits_target W D C z0 suffixCost cap? visit B target hdec hcap
        (by simpa [hval_eq] using hvisit_star) fuel 1 _ htarget_pos htarget_lt ?_
      intro j hj1 hj2
      have hmono := scanLeft_term_mono hW_pos hD_pos C hj1 hj2
      change W * ((D : Int) * (z0 - (j : Int)) + C) ^ 2 ≤
        W * ((D : Int) * (z0 - (target : Int)) + C) ^ 2 at hmono
      rw [hval_eq] at hmono
      exact hmono.trans hterm_star_le

/-- Global optimality of `enumBlock`: whenever the optional cap `cap?` admits at least one
nonzero block vector (automatically satisfied when `cap? = none`, or by Minkowski's theorem
when `cap? = some M_mink`), `enumBlock` attains the global minimum cleared projected norm
over all `z ∈ ℤ^s \ {0}`. -/
theorem enumBlock_optimal {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ n)
    (cap? : Option Int := none)
    (hcap_admissible : ∀ M, cap? = some M →
      ∃ z0 : Fin (stop - start) → Int, z0 ≠ 0 ∧ blockClearedNorm sState start stop hstop z0 ≤ M)
    (z : Fin (stop - start) → Int) (hz : z ≠ 0) :
    (enumBlock sState start stop hstart hstop cap?).bestNorm ≤
      blockClearedNorm sState start stop hstop z := by
  by_cases hle_cap : ∀ M, cap? = some M → blockClearedNorm sState start stop hstop z ≤ M
  · unfold enumBlock
    exact enumRec_optimal_aux sState hvalid hind start stop hstop cap? (stop - start) le_rfl
      (fun _ => 0) z 0 _ (suffixClearedNorm_top sState start stop hstop _).symm hz
      (fun t ht => by omega) hle_cap
  · push Not at hle_cap
    rcases hle_cap with ⟨M, hcapM, hgtM⟩
    obtain ⟨z0, hz0_ne, hz0_le⟩ := hcap_admissible M hcapM
    have hopt0 : (enumBlock sState start stop hstart hstop cap?).bestNorm ≤
        blockClearedNorm sState start stop hstop z0 := by
      unfold enumBlock
      exact enumRec_optimal_aux sState hvalid hind start stop hstop cap? (stop - start) le_rfl
        (fun _ => 0) z0 0 _ (suffixClearedNorm_top sState start stop hstop _).symm hz0_ne
        (fun t ht => by omega) (fun M' hM' => by
          rw [hcapM] at hM'
          cases hM'
          exact hz0_le)
    exact hopt0.trans (hz0_le.trans (le_of_lt hgtM))

/-- Combining `enumBlock_optimal`, the Bareiss identity, and `exists_short_block_vector`
from `MinkowskiBall.lean`: the vector returned by `enumBlock` satisfies the rational
Minkowski bound for every block size `1 ≤ stop - start ≤ 36`. -/
theorem enumBlock_minkowski {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ n)
    (hsmall : stop - start ≤ 36)
    (cap? : Option Int := none)
    (hcap_admissible : ∀ M, cap? = some M →
      ∃ z0 : Fin (stop - start) → Int, z0 ≠ 0 ∧ blockClearedNorm sState start stop hstop z0 ≤ M) :
    (projBlockNormSq sState.b start stop hstop
        (enumBlock sState start stop hstart hstop cap?).bestZ) ^ (stop - start) ≤
      (gammaBarRat (stop - start)) ^ (stop - start) *
        ((Hex.GramSchmidt.Int.gramDet sState.b stop hstop : Rat) /
          (Hex.GramSchmidt.Int.gramDet sState.b start (by omega) : Rat)) := by
  obtain ⟨zM, hzM_ne, hzM_bound⟩ :=
    exists_short_block_vector sState.b hind start stop hstart hstop hsmall
  have hopt_int :
      blockClearedNorm sState start stop hstop
          (enumBlock sState start stop hstart hstop cap?).bestZ ≤
        blockClearedNorm sState start stop hstop zM := by
    rw [← enumBlock_norm_eq sState start stop hstart hstop cap?]
    exact enumBlock_optimal sState hvalid hind start stop hstart hstop cap? hcap_admissible zM hzM_ne
  have hopt_rat :
      ((blockClearedNorm sState start stop hstop
          (enumBlock sState start stop hstart hstop cap?).bestZ : Int) : Rat) ≤
        ((blockClearedNorm sState start stop hstop zM : Int) : Rat) := by
    exact_mod_cast hopt_int
  rw [bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind start stop hstop,
    bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind start stop hstop] at hopt_rat
  have hP_pos : (0 : Rat) < (blockProd sState start stop hstop : Rat) := by
    exact_mod_cast blockProd_pos sState hvalid hind start stop hstop
  have hproj_le :
      projBlockNormSq sState.b start stop hstop
          (enumBlock sState start stop hstart hstop cap?).bestZ ≤
        projBlockNormSq sState.b start stop hstop zM :=
    (mul_le_mul_iff_right₀ hP_pos).mp hopt_rat
  have hproj_nn :
      0 ≤ projBlockNormSq sState.b start stop hstop
          (enumBlock sState start stop hstart hstop cap?).bestZ := by
    rw [← blockProjVec_normSq]
    have hsum :
        ∀ (v : _root_.Vector Rat m), 0 ≤ v.normSq := fun v => by
      have hfold : v.normSq = ∑ i : Fin m, v[i] ^ 2 := by
        simpa only [_root_.Vector.normSq, _root_.Vector.dotProduct,
          Fin.foldl_eq_finRange_foldl, pow_two] using foldl_sum_fin (fun i : Fin m => v[i] * v[i])
      rw [hfold]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hsum _
  exact (pow_le_pow_left₀ hproj_nn hproj_le (stop - start)).trans hzM_bound

/-! ## Coordinate Bound under `(δ, 1/2)`-LLL Reducedness -/

/-- Explicit upper bound `Z(s, α) = ((3 / 2) * √α)^(s - 1)` on every enumerated block coordinate. -/
noncomputable def enumCoordBound (s : Nat) (α : ℝ) : ℝ :=
  ((3 / 2 : ℝ) * Real.sqrt α) ^ (s - 1)

private theorem alpha_ge_one {δ : Rat} (hδ_low : (1 : Rat) / 4 < δ) (hδ_high : δ ≤ 1) :
    (1 : Rat) ≤ 1 / (δ - 1 / 4) := by
  have hpos : (0 : Rat) < δ - 1 / 4 := by linarith
  have hle : δ - 1 / 4 ≤ 1 := by linarith
  exact (one_le_div hpos).mpr hle

private theorem real_sqrt_pow {x : ℝ} (hx : 0 ≤ x) (n : Nat) :
    Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih]

private theorem geom_sum_three_halves (k : Nat) :
    (1 / 2 : ℝ) * ∑ j ∈ Finset.range k, (3 / 2 : ℝ) ^ j = (3 / 2 : ℝ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- From a single cleared-norm term `W_u * N_u(z)^2 ≤ W_0 * d_{start+1}^2` on a
`(δ, 1/2)`-LLL-reduced basis, the rational shifted coordinate satisfies
`|z_u + ∑_{t > u} μ_{start+t, start+u} z_t| ≤ √(α^u)`. -/
theorem level_shifted_coord_bound {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    {δ : Rat} (hδ_low : (1 : Rat) / 4 < δ) (hδ_high : δ ≤ 1)
    (hred : Hex.isLLLReduced sState.b δ (1 / 2))
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ n)
    (z : Fin (stop - start) → Int) (u : Fin (stop - start))
    (hterm : blockWeight sState start stop hstop u *
        (blockNumer sState start stop hstop z u) ^ 2 ≤
      blockWeight sState start stop hstop ⟨0, by omega⟩ *
        (blockD1 sState start stop hstop ⟨0, by omega⟩) ^ 2) :
    let α : Rat := 1 / (δ - 1 / 4)
    |((z u : ℝ) + ∑ t ∈ Finset.Ioi u,
        ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
          ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ : Rat) : ℝ) * (z t : ℝ))| ≤
      Real.sqrt ((α : ℝ) ^ u.val) := by
  intro α
  let c : Rat := (z u : Rat) + ∑ t ∈ Finset.Ioi u,
    Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
      ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ * (z t : Rat)
  -- Convert the integer inequality to a rational inequality via Bareiss.
  have hterm_rat :
      ((blockWeight sState start stop hstop u *
          (blockNumer sState start stop hstop z u) ^ 2 : Int) : Rat) ≤
        ((blockWeight sState start stop hstop ⟨0, by omega⟩ *
          (blockD1 sState start stop hstop ⟨0, by omega⟩) ^ 2 : Int) : Rat) := by
    exact_mod_cast hterm
  have hlhs := bareiss_term_eq sState hvalid hind start stop hstop z u
  have hrhs :
      ((blockWeight sState start stop hstop ⟨0, by omega⟩ *
          (blockD1 sState start stop hstop ⟨0, by omega⟩) ^ 2 : Int) : Rat) =
        (blockProd sState start stop hstop : Rat) *
          ((Hex.GramSchmidt.Int.basis sState.b).row ⟨start, by omega⟩).normSq := by
    have h0 := bareiss_term_eq sState hvalid hind start stop hstop (blockUnit0 start stop) ⟨0, by omega⟩
    have hnum0 :
        blockNumer sState start stop hstop (blockUnit0 start stop) ⟨0, by omega⟩ =
          blockD1 sState start stop hstop ⟨0, by omega⟩ := by
      unfold blockNumer blockTailSum
      have htail :
          ∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin (stop - start)),
            blockNu sState start stop hstop t ⟨0, by omega⟩ * blockUnit0 start stop t = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hgt : (0 : Nat) < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
        simp [blockUnit0, Nat.ne_of_gt hgt]
      rw [htail]
      simp [blockUnit0]
    have hcoeff0 :
        ((blockUnit0 start stop ⟨0, by omega⟩ : Rat) +
          ∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin (stop - start)),
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
              ⟨start + t.val, by omega⟩ ⟨start + 0, by omega⟩ * (blockUnit0 start stop t : Rat)) = 1 := by
      have htail :
          ∑ t ∈ Finset.Ioi (⟨0, by omega⟩ : Fin (stop - start)),
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
              ⟨start + t.val, by omega⟩ ⟨start + 0, by omega⟩ * (blockUnit0 start stop t : Rat) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hgt : (0 : Nat) < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
        simp [blockUnit0, Nat.ne_of_gt hgt]
      rw [htail]
      simp [blockUnit0]
    rw [hnum0, hcoeff0] at h0
    simpa only [one_pow, one_mul, Nat.add_zero] using h0
  rw [hlhs, hrhs] at hterm_rat
  have hP_pos : (0 : Rat) < (blockProd sState start stop hstop : Rat) := by
    exact_mod_cast blockProd_pos sState hvalid hind start stop hstop
  have hnorm_le :
      c ^ 2 * ((Hex.GramSchmidt.Int.basis sState.b).row ⟨start + u.val, by omega⟩).normSq ≤
        ((Hex.GramSchmidt.Int.basis sState.b).row ⟨start, by omega⟩).normSq :=
    (mul_le_mul_iff_right₀ hP_pos).mp hterm_rat
  -- Apply LLL telescoping `‖b*_{start}‖^2 ≤ α^u * ‖b*_{start+u}‖^2`.
  have hδη : ((1 : Rat) / 2) * ((1 : Rat) / 2) < δ := by linarith
  have htele := Hex.Internal.LLLCore.teleBoundAdd sState.b hred hδη start u.val (by omega)
  have hα_eq : (1 : Rat) / (δ - (1 / 2) * (1 / 2)) = α := by
    dsimp [α]
    norm_num
  rw [hα_eq] at htele
  have hnorm_u_pos : 0 < ((Hex.GramSchmidt.Int.basis sState.b).row ⟨start + u.val, by omega⟩).normSq :=
    basis_normSq_pos sState.b hind (start + u.val) (by omega)
  have hcsq_rat : c ^ 2 ≤ α ^ u.val := by
    have hcomb :
        c ^ 2 * ((Hex.GramSchmidt.Int.basis sState.b).row ⟨start + u.val, by omega⟩).normSq ≤
          α ^ u.val * ((Hex.GramSchmidt.Int.basis sState.b).row ⟨start + u.val, by omega⟩).normSq :=
      hnorm_le.trans htele
    exact (mul_le_mul_iff_left₀ hnorm_u_pos).mp hcomb
  have hcsq_real : ((c : ℝ)) ^ 2 ≤ (α : ℝ) ^ u.val := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr hcsq_rat
    simpa only [Rat.cast_pow] using hcast
  have hα_nn : (0 : ℝ) ≤ (α : ℝ) := by
    have h1 := alpha_ge_one hδ_low hδ_high
    have h1R : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast h1
    linarith
  have habs_le : |(c : ℝ)| ≤ Real.sqrt ((α : ℝ) ^ u.val) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcsq_real
  have hc_cast :
      (c : ℝ) =
        (z u : ℝ) + ∑ t ∈ Finset.Ioi u,
          ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
            ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ : Rat) : ℝ) * (z t : ℝ) := by
    dsimp [c]
    push_cast
    rfl
  rwa [← hc_cast]

/-- Backwards-induction coordinate bound: any partial/full block vector `z` whose suffix norm
from `r` satisfies `suffixClearedNorm ... r z ≤ W_0 * d_{start+1}^2` has every coordinate
`u ≥ r` bounded by `(3 / 2)^(s - 1 - u) * √(α^(s - 1))`. -/
theorem suffix_coord_bound {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    {δ : Rat} (hδ_low : (1 : Rat) / 4 < δ) (hδ_high : δ ≤ 1)
    (hred : Hex.isLLLReduced sState.b δ (1 / 2))
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ n)
    (r : Nat) (z : Fin (stop - start) → Int)
    (hsuf : suffixClearedNorm sState start stop hstop r z ≤
      blockWeight sState start stop hstop ⟨0, by omega⟩ *
        (blockD1 sState start stop hstop ⟨0, by omega⟩) ^ 2) :
    let α : Rat := 1 / (δ - 1 / 4)
    ∀ u : Fin (stop - start), r ≤ u.val →
      |(z u : ℝ)| ≤
        (3 / 2 : ℝ) ^ (stop - start - 1 - u.val) *
          Real.sqrt ((α : ℝ) ^ (stop - start - 1)) := by
  intro α
  let s : Nat := stop - start
  have hα_ge1 : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast alpha_ge_one hδ_low hδ_high
  -- Prove by strong induction on `k = s - 1 - u.val`.
  suffices hstrong : ∀ k : Nat, ∀ u : Fin s, r ≤ u.val → s - 1 - u.val = k →
      |(z u : ℝ)| ≤ (3 / 2 : ℝ) ^ k * Real.sqrt ((α : ℝ) ^ (s - 1)) by
    intro u hu
    exact hstrong (s - 1 - u.val) u hu rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u hu hk
    have hterm_le :
        blockWeight sState start stop hstop u * (blockNumer sState start stop hstop z u) ^ 2 ≤
          blockWeight sState start stop hstop ⟨0, by omega⟩ *
            (blockD1 sState start stop hstop ⟨0, by omega⟩) ^ 2 :=
      (single_term_le_suffixClearedNorm sState hvalid hind start stop hstop r z u hu).trans hsuf
    have hshift := level_shifted_coord_bound sState hvalid hind hδ_low hδ_high hred
      start stop hstart hstop z u hterm_le
    have hsqrt_mono : Real.sqrt ((α : ℝ) ^ u.val) ≤ Real.sqrt ((α : ℝ) ^ (s - 1)) := by
      apply Real.sqrt_le_sqrt
      exact pow_le_pow_right₀ hα_ge1 (by omega)
    let tailSum : ℝ := ∑ t ∈ Finset.Ioi u,
      ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
        ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ : Rat) : ℝ) * (z t : ℝ)
    have htri : |(z u : ℝ)| ≤ |(z u : ℝ) + tailSum| + |tailSum| := by
      have hsub := abs_sub ((z u : ℝ) + tailSum) tailSum
      simpa only [add_sub_cancel_right] using hsub
    -- Bound each tail term using `|μ_{start+t, start+u}| ≤ 1/2` and the induction hypothesis.
    have hμ_le : ∀ t ∈ Finset.Ioi u,
        |((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
          ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ : Rat) : ℝ)| ≤ 1 / 2 := by
      intro t ht
      have hgt : u.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
      have hsq_rat := hred.1 (start + t.val) (start + u.val) (by omega) (by omega)
      have hsq_real :
          (((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
            ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ : Rat) : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        have hμ_eq :
            Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
              ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ =
            (Hex.GramSchmidt.Int.coeffs sState.b)[(⟨start + t.val, by omega⟩ : Fin n)][(⟨start + u.val, by omega⟩ : Fin n)] := rfl
        rw [hμ_eq, pow_two, pow_two]
        have hcast := (Rat.cast_le (K := ℝ)).mpr hsq_rat
        simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hcast
      have hsq_abs :
          |((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
            ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ : Rat) : ℝ)| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        simpa only [sq_abs] using hsq_real
      nlinarith [abs_nonneg ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
        ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ : Rat) : ℝ)]
    have htail_bound :
        |tailSum| ≤
          (1 / 2 : ℝ) * ∑ t ∈ Finset.Ioi u,
            (3 / 2 : ℝ) ^ (s - 1 - t.val) * Real.sqrt ((α : ℝ) ^ (s - 1)) := by
      calc
        |tailSum| ≤ ∑ t ∈ Finset.Ioi u,
            |((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
              ⟨start + t.val, by omega⟩ ⟨start + u.val, by omega⟩ : Rat) : ℝ) * (z t : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Finset.Ioi u,
            (1 / 2 : ℝ) * ((3 / 2 : ℝ) ^ (s - 1 - t.val) * Real.sqrt ((α : ℝ) ^ (s - 1))) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [abs_mul]
          have hgt : u.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
          have ht_ih := ih (s - 1 - t.val) (by omega) t (by omega) rfl
          exact mul_le_mul (hμ_le t ht) ht_ih (abs_nonneg _) (by norm_num)
        _ = _ := by rw [← Finset.mul_sum]
    -- Reindex `t ∈ Finset.Ioi u` to `j = s - 1 - t.val ∈ Finset.range k`.
    have hreindex :
        ∑ t ∈ Finset.Ioi u, (3 / 2 : ℝ) ^ (s - 1 - t.val) =
          ∑ j ∈ Finset.range k, (3 / 2 : ℝ) ^ j := by
      refine Finset.sum_nbij (fun t => s - 1 - t.val) ?_ ?_ ?_ ?_
      · intro t ht
        have hgt : u.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
        rw [Finset.mem_range]
        omega
      · intro t₁ _ t₂ _ heq
        have h1 : t₁.val < s := t₁.isLt
        have h2 : t₂.val < s := t₂.isLt
        have heq' : s - 1 - t₁.val = s - 1 - t₂.val := heq
        exact Fin.ext (by omega)
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_range] at hj
        refine ⟨⟨s - 1 - j, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_Ioi, Fin.lt_def]
          dsimp
          omega
        · dsimp
          omega
      · intro _ _; rfl
    have htail_eval :
        (1 / 2 : ℝ) * ∑ t ∈ Finset.Ioi u,
            (3 / 2 : ℝ) ^ (s - 1 - t.val) * Real.sqrt ((α : ℝ) ^ (s - 1)) =
          ((3 / 2 : ℝ) ^ k - 1) * Real.sqrt ((α : ℝ) ^ (s - 1)) := by
      rw [← Finset.sum_mul, hreindex, ← mul_assoc, geom_sum_three_halves k]
    have hshift_le : |(z u : ℝ) + tailSum| ≤ Real.sqrt ((α : ℝ) ^ (s - 1)) :=
      hshift.trans hsqrt_mono
    linarith [htri, htail_bound, htail_eval, hshift_le]

private theorem enumRec_maxAbsCoord_bound {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    {δ : Rat} (hδ_low : (1 : Rat) / 4 < δ) (hδ_high : δ ≤ 1)
    (hred : Hex.isLLLReduced sState.b δ (1 / 2))
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ n) (cap? : Option Int) :
    let α : Rat := 1 / (δ - 1 / 4)
    let initBound : Int :=
      blockWeight sState start stop hstop ⟨0, by omega⟩ *
        (blockD1 sState start stop hstop ⟨0, by omega⟩) ^ 2
    ∀ (r : Nat) (hr : r ≤ stop - start) (z : Fin (stop - start) → Int)
      (suffixCost : Int) (st : EnumState (stop - start)),
      suffixCost = suffixClearedNorm sState start stop hstop r z →
      suffixCost ≤ initBound →
      st.bestNorm ≤ initBound →
      (st.maxAbsCoord : ℝ) ≤ enumCoordBound (stop - start) (α : ℝ) →
      ((enumRec sState start stop hstop cap? r hr z suffixCost st).maxAbsCoord : ℝ) ≤
        enumCoordBound (stop - start) (α : ℝ) := by
  intro α initBound r
  induction r with
  | zero =>
    intro _ z suffixCost st _ _ _ hmax
    unfold enumRec
    dsimp only
    split_ifs <;> exact hmax
  | succ u ih =>
    intro hu z suffixCost st hsuf hsuf_le hst_le hmax
    unfold enumRec
    dsimp only
    let uFin : Fin (stop - start) := ⟨u, by omega⟩
    let C : Int := blockTailSum sState start stop hstop z uFin
    let D : Nat := blockD1Nat sState start stop hstop uFin
    let W : Int := blockWeight sState start stop hstop uFin
    let z0 : Int := -(Hex.Internal.LLLState.nearestQuotient C D)
    let st0 := { st with nodes := st.nodes + 1 }
    let fuel : Nat := maxScanSteps W D (enumCap cap? st0.bestNorm - suffixCost)
    let visit : Int → EnumState (stop - start) → EnumState (stop - start) :=
      fun val stCur =>
        let term : Int := W * ((D : Int) * val + C) ^ 2
        let z' : Fin (stop - start) → Int := fun i => if i = uFin then val else z i
        let stIn : EnumState (stop - start) :=
          { stCur with maxAbsCoord := max stCur.maxAbsCoord val.natAbs }
        enumRec sState start stop hstop cap? u (by omega) z' (suffixCost + term) stIn
    let P : EnumState (stop - start) → Prop := fun stCur =>
      stCur.bestNorm ≤ initBound ∧ (stCur.maxAbsCoord : ℝ) ≤ enumCoordBound (stop - start) (α : ℝ)
    have hα_ge1 : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast alpha_ge_one hδ_low hδ_high
    have hvisit : ∀ val stCur, P stCur →
        W * ((D : Int) * val + C) ^ 2 ≤ enumCap cap? stCur.bestNorm - suffixCost →
        P (visit val stCur) := by
      intro val stCur ⟨hbest, hcoord⟩ hcond
      let z' : Fin (stop - start) → Int := fun i => if i = uFin then val else z i
      have hagree : ∀ t : Fin (stop - start), u + 1 ≤ t.val → z' t = z t := by
        intro t ht
        have hne : t ≠ uFin := fun h => by subst h; dsimp [uFin] at ht; omega
        simp [z', hne]
      have hnum : blockNumer sState start stop hstop z' uFin = (D : Int) * val + C := by
        unfold blockNumer blockD1
        rw [blockTailSum_congr_suffix sState start stop hstop uFin hagree]
        simp [z', D, C, blockD1Nat]
      have hsuf' :
          suffixCost + W * ((D : Int) * val + C) ^ 2 =
            suffixClearedNorm sState start stop hstop u z' := by
        rw [suffixClearedNorm_step sState start stop hstop u (by omega) z',
          suffixClearedNorm_congr sState start stop hstop (u + 1) (z₂ := z) hagree, ← hsuf]
        change suffixCost + W * ((D : Int) * val + C) ^ 2 =
          suffixCost + W * (blockNumer sState start stop hstop z' uFin) ^ 2
        rw [hnum]
      have hnew_le : suffixCost + W * ((D : Int) * val + C) ^ 2 ≤ initBound := by
        have hcap_le := enumCap_le_bestNorm cap? stCur.bestNorm
        linarith
      -- Apply `suffix_coord_bound` to `z'` at coordinate `uFin` (where `z' uFin = val`).
      have hval_bound_raw :=
        suffix_coord_bound sState hvalid hind hδ_low hδ_high hred start stop hstart hstop
          u z' (hsuf' ▸ hnew_le) uFin le_rfl
      have hval_bound : (val.natAbs : ℝ) ≤ enumCoordBound (stop - start) (α : ℝ) := by
        have hz'u : z' uFin = val := by simp [z']
        rw [hz'u] at hval_bound_raw
        have habs : (val.natAbs : ℝ) = |(val : ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        rw [habs]
        have hpow_le :
            (3 / 2 : ℝ) ^ (stop - start - 1 - uFin.val) ≤ (3 / 2 : ℝ) ^ (stop - start - 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
        have heq_bound :
            (3 / 2 : ℝ) ^ (stop - start - 1) * Real.sqrt ((α : ℝ) ^ (stop - start - 1)) =
              enumCoordBound (stop - start) (α : ℝ) := by
          unfold enumCoordBound
          rw [mul_pow, real_sqrt_pow (by linarith : (0 : ℝ) ≤ (α : ℝ))]
        exact hval_bound_raw.trans
          ((mul_le_mul_of_nonneg_right hpow_le (Real.sqrt_nonneg _)).trans_eq heq_bound)
      have hmax_in :
          ((max stCur.maxAbsCoord val.natAbs : Nat) : ℝ) ≤
            enumCoordBound (stop - start) (α : ℝ) := by
        rw [Nat.cast_max]
        exact max_le hcoord hval_bound
      refine ⟨?_, ?_⟩
      · exact (enumRec_bestNorm_le sState start stop hstop cap? u (by omega) _ _ _).trans hbest
      · exact ih (by omega) z' _ _ hsuf' hnew_le hbest hmax_in
    have hR := enumScanRight_inv W D C z0 suffixCost cap? visit P hvisit fuel 0 st0 ⟨hst_le, hmax⟩
    exact (enumScanLeft_inv W D C z0 suffixCost cap? visit P hvisit fuel 1 _ hR).2

/-- General coordinate bound under `(δ, 1/2)`-LLL reducedness (`α = (δ - 1/4)⁻¹`):
every coordinate accepted anywhere during `enumBlock` (and in particular every coordinate
of `bestZ`) satisfies `|z_u| ≤ ((3 / 2) * √α)^(s - 1)`. -/
theorem enumBlock_coord_bound {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    {δ : Rat} (hδ_low : (1 : Rat) / 4 < δ) (hδ_high : δ ≤ 1)
    (hred : Hex.isLLLReduced sState.b δ (1 / 2))
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ n)
    (cap? : Option Int := none) :
    let α : Rat := 1 / (δ - 1 / 4)
    let res := enumBlock sState start stop hstart hstop cap?
    (res.maxAbsCoord : ℝ) ≤ enumCoordBound (stop - start) (α : ℝ) ∧
      ∀ u : Fin (stop - start), |(res.bestZ u : ℝ)| ≤ enumCoordBound (stop - start) (α : ℝ) := by
  intro α res
  have hα_ge1 : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast alpha_ge_one hδ_low hδ_high
  have hbound_ge1 : (1 : ℝ) ≤ enumCoordBound (stop - start) (α : ℝ) := by
    unfold enumCoordBound
    have hbase : (1 : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (α : ℝ) := by
      have hsq : (1 : ℝ) ≤ Real.sqrt (α : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hα_ge1
      linarith
    exact one_le_pow₀ hbase
  let initBound : Int :=
    blockWeight sState start stop hstop ⟨0, by omega⟩ *
      (blockD1 sState start stop hstop ⟨0, by omega⟩) ^ 2
  have hinit_nn : 0 ≤ initBound :=
    mul_nonneg (blockWeight_pos sState hvalid hind start stop hstop _).le (sq_nonneg _)
  have hmax : (res.maxAbsCoord : ℝ) ≤ enumCoordBound (stop - start) (α : ℝ) := by
    dsimp only [res, enumBlock]
    exact enumRec_maxAbsCoord_bound sState hvalid hind hδ_low hδ_high hred
      start stop hstart hstop cap? (stop - start) le_rfl (fun _ => 0) 0
      { bestZ := blockUnit0 start stop
        bestNorm := initBound
        nodes := 0
        maxAbsCoord := 1 }
      (suffixClearedNorm_top sState start stop hstop _).symm hinit_nn le_rfl
      (by simpa only [Nat.cast_one] using hbound_ge1)
  refine ⟨hmax, fun u => ?_⟩
  have hbest_le :
      blockClearedNorm sState start stop hstop res.bestZ ≤ initBound := by
    rw [← enumBlock_norm_eq sState start stop hstart hstop cap?]
    dsimp only [res, enumBlock]
    exact enumRec_bestNorm_le sState start stop hstop cap? (stop - start) le_rfl _ _ _
  have hsuf_le : suffixClearedNorm sState start stop hstop 0 res.bestZ ≤ initBound := by
    rwa [suffixClearedNorm_zero]
  have hcoord := suffix_coord_bound sState hvalid hind hδ_low hδ_high hred
    start stop hstart hstop 0 res.bestZ hsuf_le u (Nat.zero_le _)
  have hpow_le :
      (3 / 2 : ℝ) ^ (stop - start - 1 - u.val) ≤ (3 / 2 : ℝ) ^ (stop - start - 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have heq_bound :
      (3 / 2 : ℝ) ^ (stop - start - 1) * Real.sqrt ((α : ℝ) ^ (stop - start - 1)) =
        enumCoordBound (stop - start) (α : ℝ) := by
    unfold enumCoordBound
    rw [mul_pow, real_sqrt_pow (by linarith : (0 : ℝ) ≤ (α : ℝ))]
  exact hcoord.trans ((mul_le_mul_of_nonneg_right hpow_le (Real.sqrt_nonneg _)).trans_eq heq_bound)

/-- Numerical bound: for every block size `s ≤ 39` and `α ≤ 2` (which holds for every
`δ ≥ 3/4`, including classical `3/4` and `99/100`), `enumCoordBound s α < 2^42`. -/
theorem enumCoordBound_lt_two_pow_42 {s : Nat} (hs : s ≤ 39) {α : ℝ}
    (hα_nn : 0 ≤ α) (hα_le : α ≤ 2) :
    enumCoordBound s α < (2 : ℝ) ^ 42 := by
  have hsq : (enumCoordBound s α) ^ 2 < ((2 : ℝ) ^ 42) ^ 2 := by
    unfold enumCoordBound
    rw [← pow_mul, mul_comm (s - 1) 2, pow_mul, mul_pow, Real.sq_sqrt hα_nn]
    have hbase : (3 / 2 : ℝ) ^ 2 * α ≤ 9 / 2 := by linarith
    have hpow1 : ((3 / 2 : ℝ) ^ 2 * α) ^ (s - 1) ≤ (9 / 2 : ℝ) ^ (s - 1) :=
      pow_le_pow_left₀ (by positivity) hbase (s - 1)
    have hpow2 : (9 / 2 : ℝ) ^ (s - 1) ≤ (9 / 2 : ℝ) ^ 38 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hnum : (9 / 2 : ℝ) ^ 38 < ((2 : ℝ) ^ 42) ^ 2 := by norm_num
    exact (hpow1.trans hpow2).trans_lt hnum
  have hnn : 0 ≤ enumCoordBound s α := by unfold enumCoordBound; positivity
  nlinarith

/-- Sharper numerical bound for native `δ = 99/100` (`α = 50/37`): for every block size `s ≤ 48`
and `0 ≤ α ≤ 50 / 37`, `(3/2)^2 * α ≤ 225/74`, so `enumCoordBound s α < 2^42`. -/
theorem enumCoordBound_99_lt_two_pow_42 {s : Nat} (hs : s ≤ 48) {α : ℝ}
    (hα_nn : 0 ≤ α) (hα_le : α ≤ 50 / 37) :
    enumCoordBound s α < (2 : ℝ) ^ 42 := by
  have hsq : (enumCoordBound s α) ^ 2 < ((2 : ℝ) ^ 42) ^ 2 := by
    unfold enumCoordBound
    rw [← pow_mul, mul_comm (s - 1) 2, pow_mul, mul_pow, Real.sq_sqrt hα_nn]
    have hbase : (3 / 2 : ℝ) ^ 2 * α ≤ 225 / 74 := by linarith
    have hpow1 : ((3 / 2 : ℝ) ^ 2 * α) ^ (s - 1) ≤ (225 / 74 : ℝ) ^ (s - 1) :=
      pow_le_pow_left₀ (by positivity) hbase (s - 1)
    have hpow2 : (225 / 74 : ℝ) ^ (s - 1) ≤ (225 / 74 : ℝ) ^ 47 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hnum : (225 / 74 : ℝ) ^ 47 < ((2 : ℝ) ^ 42) ^ 2 := by norm_num
    exact (hpow1.trans hpow2).trans_lt hnum
  have hnn : 0 ≤ enumCoordBound s α := by unfold enumCoordBound; positivity
  nlinarith

/-- Concrete 42-bit coordinate bound: for `stop - start ≤ 39` and `3 / 4 ≤ δ ≤ 1`,
every coordinate visited during `enumBlock` (and every coordinate of `bestZ`) has
strict magnitude `< 2^42`. -/
theorem enumBlock_coord_bound_lt_two_pow_42 {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    {δ : Rat} (hδ_low : (3 : Rat) / 4 ≤ δ) (hδ_high : δ ≤ 1)
    (hred : Hex.isLLLReduced sState.b δ (1 / 2))
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ n)
    (hsmall : stop - start ≤ 39)
    (cap? : Option Int := none) :
    let res := enumBlock sState start stop hstart hstop cap?
    res.maxAbsCoord < 2 ^ 42 ∧
      ∀ u : Fin (stop - start), |res.bestZ u| < (2 : Int) ^ 42 := by
  have hδ_gt : (1 : Rat) / 4 < δ := by linarith
  have h := enumBlock_coord_bound sState hvalid hind hδ_gt hδ_high hred
    start stop hstart hstop cap?
  let α : Rat := 1 / (δ - 1 / 4)
  have hα_pos : (0 : Rat) < α := by
    dsimp [α]
    have hpos : (0 : Rat) < δ - 1 / 4 := by linarith
    exact div_pos (by norm_num) hpos
  have hα_le2 : α ≤ 2 := by
    dsimp [α]
    have hge : (1 : Rat) / 2 ≤ δ - 1 / 4 := by linarith
    have hpos : (0 : Rat) < δ - 1 / 4 := by linarith
    rw [div_le_iff₀ hpos]
    linarith
  have hlt_real : enumCoordBound (stop - start) (α : ℝ) < (2 : ℝ) ^ 42 :=
    enumCoordBound_lt_two_pow_42 hsmall (by exact_mod_cast hα_pos.le) (by exact_mod_cast hα_le2)
  refine ⟨?_, fun u => ?_⟩
  · have h1 : ((enumBlock sState start stop hstart hstop cap?).maxAbsCoord : ℝ) < (2 : ℝ) ^ 42 :=
      h.1.trans_lt hlt_real
    exact_mod_cast h1
  · have h2 : |((enumBlock sState start stop hstart hstop cap?).bestZ u : ℝ)| < (2 : ℝ) ^ 42 :=
      (h.2 u).trans_lt hlt_real
    have h2' : ((|(enumBlock sState start stop hstart hstop cap?).bestZ u| : Int) : ℝ) <
        (((2 : Int) ^ 42 : Int) : ℝ) := by
      simpa only [Int.cast_abs, Int.cast_pow, Int.cast_ofNat] using h2
    exact_mod_cast h2'

/-! ## Node Count Bound via the Integer-Interval Count `⌊2 R_u⌋ + 1` -/

/-- Exact branching bound `⌊2 * √(α^u)⌋ + 1` at enumeration level `u`, computed directly in `ℕ`. -/
def levelBranchBound (α : Rat) (u : Nat) : Nat :=
  Nat.sqrt ((4 * α.num.toNat ^ u) / α.den ^ u) + 1

/-- Explicit recursive upper bound on total visited nodes for a block of size `β` at LLL
ratio parameter `α = (δ - 1/4)⁻¹`. -/
def maxEnumNodes (α : Rat) : Nat → Nat
  | 0 => 1
  | u + 1 => 1 + levelBranchBound α u * maxEnumNodes α u

/-- The computable `Nat.sqrt` formula agrees identically with `⌊2 * √(α^u)⌋ + 1`. -/
theorem levelBranchBound_eq_floor {α : Rat} (hα : 0 ≤ α) (u : Nat) :
    levelBranchBound α u = Nat.floor (2 * Real.sqrt ((α : ℝ) ^ u)) + 1 := by
  unfold levelBranchBound
  congr 1
  have hαR : (0 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hnum_nn : 0 ≤ α.num := Rat.num_nonneg.mpr hα
  have hnum_cast : ((α.num.toNat : Nat) : ℝ) = (α.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum_nn
  have hden_pos : 0 < α.den := α.den_pos
  have hden_pow_pos : 0 < α.den ^ u := pow_pos hden_pos u
  have hα_div : (α : ℝ) = (α.num : ℝ) / (α.den : ℝ) := by
    rw [Rat.cast_def]
  have hiff : ∀ m : Nat,
      m ≤ Nat.sqrt ((4 * α.num.toNat ^ u) / α.den ^ u) ↔
        m ≤ Nat.floor (2 * Real.sqrt ((α : ℝ) ^ u)) := by
    intro m
    rw [Nat.le_sqrt, ← pow_two, Nat.le_div_iff_mul_le hden_pow_pos,
      Nat.le_floor_iff (by positivity)]
    constructor
    · intro hnat
      have hreal : ((m ^ 2 * α.den ^ u : Nat) : ℝ) ≤ ((4 * α.num.toNat ^ u : Nat) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hreal
      rw [hnum_cast] at hreal
      have hsq : (m : ℝ) ^ 2 ≤ (2 * Real.sqrt ((α : ℝ) ^ u)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (pow_nonneg hαR u), hα_div, div_pow]
        have hdenR : (0 : ℝ) < (α.den : ℝ) ^ u := by exact_mod_cast hden_pow_pos
        rw [mul_div_assoc', le_div_iff₀ hdenR]
        linarith
      nlinarith [Real.sqrt_nonneg ((α : ℝ) ^ u)]
    · intro hreal
      have hsq : (m : ℝ) ^ 2 ≤ (2 * Real.sqrt ((α : ℝ) ^ u)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) hreal 2
      rw [mul_pow, Real.sq_sqrt (pow_nonneg hαR u), hα_div, div_pow, mul_div_assoc'] at hsq
      have hdenR : (0 : ℝ) < (α.den : ℝ) ^ u := by exact_mod_cast hden_pow_pos
      rw [le_div_iff₀ hdenR] at hsq
      have hreal' : ((m ^ 2 * α.den ^ u : Nat) : ℝ) ≤ ((4 * α.num.toNat ^ u : Nat) : ℝ) := by
        push_cast
        rw [hnum_cast]
        linarith
      exact_mod_cast hreal'
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- Elementary 10-line integer-interval count: if integers `lo ≤ hi` both satisfy
`|x + c| ≤ R`, then the inclusive interval `[lo, hi]` contains at most `⌊2 R⌋ + 1` integers. -/
theorem int_interval_count_le {c R : ℝ} (hR : 0 ≤ R) {lo hi : ℤ}
    (hlo : |(lo : ℝ) + c| ≤ R) (hhi : |(hi : ℝ) + c| ≤ R) (hle : lo ≤ hi) :
    (hi - lo).toNat + 1 ≤ Nat.floor (2 * R) + 1 := by
  have h1 := (abs_le.mp hlo).1
  have h2 := (abs_le.mp hhi).2
  have hdiff : (hi : ℝ) - (lo : ℝ) ≤ 2 * R := by linarith
  have hcast : (((hi - lo).toNat : Nat) : ℝ) = (hi : ℝ) - (lo : ℝ) := by
    have hnn : 0 ≤ hi - lo := by omega
    have h := Int.toNat_of_nonneg hnn
    exact_mod_cast h
  have hfloor : (hi - lo).toNat ≤ Nat.floor (2 * R) :=
    (Nat.le_floor_iff (by linarith)).mpr (hcast.symm ▸ hdiff)
  omega

private theorem enumRec_nodes_bound {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    {δ : Rat} (hδ_low : (1 : Rat) / 4 < δ) (hδ_high : δ ≤ 1)
    (hred : Hex.isLLLReduced sState.b δ (1 / 2))
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ n) (cap? : Option Int) :
    let α : Rat := 1 / (δ - 1 / 4)
    let initBound : Int :=
      blockWeight sState start stop hstop ⟨0, by omega⟩ *
        (blockD1 sState start stop hstop ⟨0, by omega⟩) ^ 2
    ∀ (r : Nat) (hr : r ≤ stop - start) (z : Fin (stop - start) → Int)
      (suffixCost : Int) (st : EnumState (stop - start)),
      0 ≤ suffixCost →
      st.bestNorm ≤ initBound →
      (enumRec sState start stop hstop cap? r hr z suffixCost st).nodes ≤
        st.nodes + maxEnumNodes α r := by
  intro α initBound r
  induction r with
  | zero =>
    intro _ z suffixCost st _ _
    unfold enumRec maxEnumNodes
    dsimp only
    split_ifs <;> simp
  | succ u ih =>
    intro hu z suffixCost st hsuf_nn hst_le
    unfold enumRec maxEnumNodes
    dsimp only
    let uFin : Fin (stop - start) := ⟨u, by omega⟩
    let C : Int := blockTailSum sState start stop hstop z uFin
    let D : Nat := blockD1Nat sState start stop hstop uFin
    let W : Int := blockWeight sState start stop hstop uFin
    let z0 : Int := -(Hex.Internal.LLLState.nearestQuotient C D)
    let st0 := { st with nodes := st.nodes + 1 }
    let fuel : Nat := maxScanSteps W D (enumCap cap? st0.bestNorm - suffixCost)
    let visit : Int → EnumState (stop - start) → EnumState (stop - start) :=
      fun val stCur =>
        let term : Int := W * ((D : Int) * val + C) ^ 2
        let z' : Fin (stop - start) → Int := fun i => if i = uFin then val else z i
        let stIn : EnumState (stop - start) :=
          { stCur with maxAbsCoord := max stCur.maxAbsCoord val.natAbs }
        enumRec sState start stop hstop cap? u (by omega) z' (suffixCost + term) stIn
    have hW_pos : 0 < W := blockWeight_pos sState hvalid hind start stop hstop uFin
    have hdec : ∀ val stCur, (visit val stCur).bestNorm ≤ stCur.bestNorm :=
      fun val stCur => enumRec_bestNorm_le sState start stop hstop cap? u (by omega) _ _ _
    have hchild : ∀ val stCur, stCur.bestNorm ≤ initBound →
        W * ((D : Int) * val + C) ^ 2 ≤ enumCap cap? stCur.bestNorm - suffixCost →
        (visit val stCur).nodes ≤ stCur.nodes + maxEnumNodes α u := by
      intro val stCur hcur _
      have hterm_nn : 0 ≤ W * ((D : Int) * val + C) ^ 2 :=
        mul_nonneg hW_pos.le (sq_nonneg _)
      exact ih (by omega) _ _ _ (by linarith) hcur
    -- Count right-branch children `mR` and left-branch children `mL`.
    obtain ⟨mR, hmR_nodes, hmR_acc⟩ :=
      enumScanRight_nodes W D C z0 suffixCost initBound cap? visit (maxEnumNodes α u)
        hdec hchild fuel 0 st0 hst_le
    let stR := enumScanRight W D C z0 suffixCost cap? visit 0 fuel st0
    have hstR_le : stR.bestNorm ≤ initBound :=
      (enumScanRight_bestNorm_le _ _ _ _ _ _ _ hdec _ 0 _).trans hst_le
    obtain ⟨mL, hmL_nodes, hmL_acc⟩ :=
      enumScanLeft_nodes W D C z0 suffixCost initBound cap? visit (maxEnumNodes α u)
        hdec hchild fuel 1 stR hstR_le
    -- Any accepted integer `val` at level `u` lies in `[−c_u − √(α^u), −c_u + √(α^u)]`.
    let cTail : ℝ := ∑ t ∈ Finset.Ioi uFin,
      ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
        ⟨start + t.val, by omega⟩ ⟨start + uFin.val, by omega⟩ : Rat) : ℝ) * (z t : ℝ)
    have hval_in_ball : ∀ val : Int,
        W * ((D : Int) * val + C) ^ 2 ≤ initBound - suffixCost →
        |(val : ℝ) + cTail| ≤ Real.sqrt ((α : ℝ) ^ u) := by
      intro val hacc
      let z' : Fin (stop - start) → Int := fun i => if i = uFin then val else z i
      have hagree : ∀ t : Fin (stop - start), u + 1 ≤ t.val → z' t = z t := by
        intro t ht
        have hne : t ≠ uFin := fun h => by subst h; dsimp [uFin] at ht; omega
        simp [z', hne]
      have hnum : blockNumer sState start stop hstop z' uFin = (D : Int) * val + C := by
        unfold blockNumer blockD1
        rw [blockTailSum_congr_suffix sState start stop hstop uFin hagree]
        simp [z', C, D, blockD1Nat]
      have hterm_le :
          blockWeight sState start stop hstop uFin *
              (blockNumer sState start stop hstop z' uFin) ^ 2 ≤ initBound := by
        rw [hnum]
        linarith
      have hshift := level_shifted_coord_bound sState hvalid hind hδ_low hδ_high hred
        start stop hstart hstop z' uFin hterm_le
      have hz'u : z' uFin = val := by simp [z']
      have htail_eq :
          (∑ t ∈ Finset.Ioi uFin,
              ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
                ⟨start + t.val, by omega⟩ ⟨start + uFin.val, by omega⟩ : Rat) : ℝ) * (z' t : ℝ)) =
            cTail := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have hgt : uFin.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
        rw [hagree t (by dsimp [uFin] at hgt; omega)]
      simpa only [hz'u, htail_eq, uFin] using hshift
    -- Bound total accepted children `mR + mL ≤ levelBranchBound α u`.
    have hα_nn : (0 : Rat) ≤ α := (alpha_ge_one hδ_low hδ_high).trans' (by norm_num)
    have hbranch : mR + mL ≤ levelBranchBound α u := by
      rw [levelBranchBound_eq_floor hα_nn u]
      have hR_nn : 0 ≤ Real.sqrt ((α : ℝ) ^ u) := Real.sqrt_nonneg _
      rcases Nat.eq_zero_or_pos mR with rfl | hmR_pos
      · rcases Nat.eq_zero_or_pos mL with rfl | hmL_pos
        · omega
        · have hhi := hval_in_ball (z0 - 1) (hmL_acc hmL_pos).1
          have hlo := hval_in_ball (z0 - ((1 + mL - 1 : Nat) : Int)) (hmL_acc hmL_pos).2
          have hcnt := int_interval_count_le hR_nn hlo hhi (by omega)
          have hsub : (z0 - 1 - (z0 - ((1 + mL - 1 : Nat) : Int))).toNat + 1 = mL := by omega
          omega
      · rcases Nat.eq_zero_or_pos mL with rfl | hmL_pos
        · have hlo := hval_in_ball (z0 + (0 : Nat)) (hmR_acc hmR_pos).1
          have hhi := hval_in_ball (z0 + ((0 + mR - 1 : Nat) : Int)) (hmR_acc hmR_pos).2
          have hcnt := int_interval_count_le hR_nn hlo hhi (by omega)
          have hsub : (z0 + ((0 + mR - 1 : Nat) : Int) - (z0 + (0 : Nat))).toNat + 1 = mR := by omega
          omega
        · have hlo := hval_in_ball (z0 - ((1 + mL - 1 : Nat) : Int)) (hmL_acc hmL_pos).2
          have hhi := hval_in_ball (z0 + ((0 + mR - 1 : Nat) : Int)) (hmR_acc hmR_pos).2
          have hcnt := int_interval_count_le hR_nn hlo hhi (by omega)
          have hsub :
              (z0 + ((0 + mR - 1 : Nat) : Int) - (z0 - ((1 + mL - 1 : Nat) : Int))).toNat + 1 =
                mR + mL := by omega
          omega
    calc
      (enumScanLeft W D C z0 suffixCost cap? visit 1 fuel stR).nodes
          ≤ stR.nodes + mL * maxEnumNodes α u := hmL_nodes
      _ ≤ (st0.nodes + mR * maxEnumNodes α u) + mL * maxEnumNodes α u :=
          Nat.add_le_add_right hmR_nodes _
      _ = st.nodes + (1 + (mR + mL) * maxEnumNodes α u) := by
          dsimp [st0]; ring
      _ ≤ st.nodes + (1 + levelBranchBound α u * maxEnumNodes α u) :=
          Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ hbranch) 1) _

/-- Total visited nodes of `enumBlock` on a `(δ, 1/2)`-LLL-reduced valid independent state
are bounded by the explicit computable count `maxEnumNodes (1 / (δ - 1/4)) (stop - start)`. -/
theorem enumBlock_node_bound {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    {δ : Rat} (hδ_low : (1 : Rat) / 4 < δ) (hδ_high : δ ≤ 1)
    (hred : Hex.isLLLReduced sState.b δ (1 / 2))
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ n)
    (cap? : Option Int := none) :
    (enumBlock sState start stop hstart hstop cap?).nodes ≤
      maxEnumNodes (1 / (δ - 1 / 4)) (stop - start) := by
  unfold enumBlock
  let initNorm : Int :=
    blockWeight sState start stop hstop ⟨0, by omega⟩ *
      (blockD1 sState start stop hstop ⟨0, by omega⟩) ^ 2
  simpa using enumRec_nodes_bound sState hvalid hind hδ_low hδ_high hred
    start stop hstart hstop cap? (stop - start) le_rfl (fun _ => 0) 0
    { bestZ := blockUnit0 start stop
      bestNorm := initNorm
      nodes := 0
      maxAbsCoord := 1 }
    le_rfl le_rfl

end HermiteSVP.Bkz
