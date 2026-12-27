import Submission.EnumBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact Schur-Complement Integrality and Ellipsoid-Recurrence Enumeration Bounds

Proves:
1. `bD_mul_enumTailSum_int`: `(bD (gramMat B) j : ℚ) * enumTailSum B x j` is always an integer
   (via `Matrix.mul_adjugate` on the leading `j × j` Gram submatrix).
2. `enum_f_le_exact_tail`: exact ceiling-recurrence upper bound with zero rounding loss:
   `f_j ≤ bD (gramMat B) j * (best0 - enumTailSum B x' j)`.
3. `sorted_int_dist_ge_half`: for any `S : Finset ℤ` and `c : ℝ`, sorting `S` by `|t - c|`
   satisfies `|t_m - c| ≥ m / 2`.
4. `sum_sqrt_sub_sq_le`: for `m : Nat`, `c : ℝ`, `a > 0`, `R > 0`, and `S : Finset ℤ` with
   `∀ t ∈ S, (t - c)^2 / a^2 ≤ R`,
   `∑ t ∈ S, (√(R - (t - c)^2 / a^2)) ^ m ≤ (√R)^m + 2 * a * wallisQ m * (√R)^(m + 1)`.
5. `ellipCostNat` / `ellip_step_le`: exact computable `Nat`-coefficient ellipsoid polynomial
   bounding worst-case Fincke-Pohst enumeration cycles for `dim-16`/`dim-28`/`dim-33`, plus
   block-enumeration helpers (`ellipBoundNat`, `bD_mul_primalBlockTail_int`,
   `primal_block_f_le_exact_tail`, `primal_ellip_a_le`, `dual_ellip_a_le`) supporting
   any window dimension `1 ≤ d ≤ 16` (`k ≤ 33`, `L = 30`).
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Real intervalIntegral

-- =====================================================================
-- 1. Schur-complement integrality of `bD G j * enumTailSum B x j`
-- =====================================================================

private theorem gsDot_add_left {k : Nat} (u v w : Fin k → ℚ) :
    gsDot (fun r => u r + v r) w = gsDot u w + gsDot v w := by
  simp only [gsDot, add_mul, Finset.sum_add_distrib]

private theorem gsDot_sub_left' {k : Nat} (u v w : Fin k → ℚ) :
    gsDot (fun r => u r - v r) w = gsDot u w - gsDot v w := by
  simp only [gsDot, sub_mul, Finset.sum_sub_distrib]

private theorem gsDot_zero_of_orth_bStar_prefix {k : Nat} (B : Fin k → Fin k → Int)
    {j : Nat} (hj : j ≤ k) {u : Fin k → ℚ}
    (horth : ∀ a : Fin j, gsDot u (fun r => (B ⟨a.val, by omega⟩ r : ℚ)) = 0) :
    ∀ (l : Nat) (hl : l < j), gsDot u (bStar B l (by omega)) = 0 := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro hl
    have hrow : bStar B l (by omega) = fun r => (B ⟨l, by omega⟩ r : ℚ) -
        ∑ t : Fin l, gsMuQ B l t.val (by omega) (by omega) * bStar B t.val (by omega) r := by
      funext r; have := row_eq_bStar_sum B (by omega : l < k) r; linarith
    rw [hrow, gsDot_comm, gsDot_sub_left', gsDot_sum_left]
    have h1 : gsDot (fun r => (B ⟨l, by omega⟩ r : ℚ)) u = 0 := by
      rw [gsDot_comm]; exact horth ⟨l, hl⟩
    have h2 : ∑ t : Fin l, gsDot (fun r => gsMuQ B l t.val (by omega) (by omega) *
        bStar B t.val (by omega) r) u = 0 :=
      Finset.sum_eq_zero fun t _ => by
        rw [gsDot_smul_left, gsDot_comm, ih t.val t.isLt (by omega), mul_zero]
    rw [h1, h2, sub_zero]

/-- Leading `j × j` Gram submatrix over `ℤ`. -/
private def subGram {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (j : Nat) (hj : j ≤ k) :
    Matrix (Fin j) (Fin j) Int :=
  Matrix.of fun a b => G ⟨a.val, by omega⟩ ⟨b.val, by omega⟩

theorem bD_mul_enumTailSum_int {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (x : Fin k → Int) {j : Nat} (hj : j ≤ k) :
    ∃ z : Int, (bD (gramMat B) j : ℚ) * enumTailSum B x j = (z : ℚ) := by
  let G := gramMat B
  let Gj := subGram G j hj
  have hdet_Gj : Gj.det = bD G j := by simp [Gj, subGram, bD, hj]
  have hd_pos : 0 < bD G j := bD_gram_pos B hdet hj
  have hdQ_ne : (bD G j : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  -- Truncated vector v = ∑_{t ≥ j} x_t * B_t
  let v : Fin k → Int := fun r => ∑ t : Fin k, if j ≤ t.val then x t * B t r else 0
  let w : Fin j → Int := fun a => ∑ r : Fin k, v r * B ⟨a.val, by omega⟩ r
  let adjw : Fin j → Int := Gj.adjugate.mulVec w
  let z : Int := bD G j * (∑ r : Fin k, v r * v r) - ∑ a : Fin j, w a * adjw a
  refine ⟨z, ?_⟩
  -- α = adj(Gj) * w / d_j in ℚ^j
  let α : Fin j → ℚ := fun a => (adjw a : ℚ) / (bD G j : ℚ)
  let u : Fin k → ℚ := fun r => (v r : ℚ) - ∑ a : Fin j, α a * (B ⟨a.val, by omega⟩ r : ℚ)
  -- Key orthogonality: G_j * α = w, hence u ⊥ B_a for all a < j
  have hG_alpha : ∀ b : Fin j, ∑ a : Fin j, (Gj b a : ℚ) * α a = (w b : ℚ) := fun b => by
    have hmul : Gj.mulVec adjw b = bD G j * w b := by
      have hma : (Gj * Gj.adjugate).mulVec w b = (Gj.det • (1 : Matrix (Fin j) (Fin j) Int)).mulVec w b := by
        rw [Matrix.mul_adjugate]
      rw [← Matrix.mulVec_mulVec] at hma
      simpa [adjw, hdet_Gj, Matrix.smul_mulVec, Matrix.one_mulVec] using hma
    have hmulQ : ∑ a : Fin j, (Gj b a : ℚ) * (adjw a : ℚ) = (bD G j : ℚ) * (w b : ℚ) := by
      have : (Gj.mulVec adjw b : ℚ) = ((bD G j * w b : Int) : ℚ) := by exact_mod_cast hmul
      simpa [Matrix.mulVec, dotProduct] using this
    calc ∑ a : Fin j, (Gj b a : ℚ) * α a
        = (∑ a : Fin j, (Gj b a : ℚ) * (adjw a : ℚ)) / (bD G j : ℚ) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => by dsimp only [α]; ring
      _ = ((bD G j : ℚ) * (w b : ℚ)) / (bD G j : ℚ) := by rw [hmulQ]
      _ = (w b : ℚ) := mul_div_cancel_left₀ _ hdQ_ne
  have hu_orth_B : ∀ b : Fin j, gsDot u (fun r => (B ⟨b.val, by omega⟩ r : ℚ)) = 0 := fun b => by
    rw [gsDot_sub_left', gsDot_sum_left]
    have hv_dot : gsDot (fun r => (v r : ℚ)) (fun r => (B ⟨b.val, by omega⟩ r : ℚ)) = (w b : ℚ) := by
      simp [gsDot, w]
    have hs_dot : ∑ a : Fin j, gsDot (fun r => α a * (B ⟨a.val, by omega⟩ r : ℚ))
        (fun r => (B ⟨b.val, by omega⟩ r : ℚ)) = ∑ a : Fin j, (Gj b a : ℚ) * α a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [gsDot_smul_left]
      have hGba : (Gj b a : ℚ) = gsDot (fun r => (B ⟨a.val, by omega⟩ r : ℚ))
          (fun r => (B ⟨b.val, by omega⟩ r : ℚ)) := by
        simp [Gj, subGram, G, gramMat, gsDot, mul_comm]
      rw [hGba]; ring
    rw [hv_dot, hs_dot, hG_alpha b, sub_self]
  have hu_orth_bStar := gsDot_zero_of_orth_bStar_prefix B hj hu_orth_B
  -- Now express v in the orthogonal basis bStar!
  let coeff : Fin k → ℚ := fun m =>
    (if j ≤ m.val then (x m : ℚ) else 0) +
      ∑ t ∈ Finset.Ioi m, (if j ≤ t.val then (x t : ℚ) else 0) * gsMuQ B t.val m.val t.isLt m.isLt
  have hv_bStar : ∀ r : Fin k, (v r : ℚ) = ∑ m : Fin k, coeff m * bStar B m.val m.isLt r := by
    intro r
    have hvQ : (v r : ℚ) = ∑ t : Fin k, (if j ≤ t.val then (x t : ℚ) else 0) * (B t r : ℚ) := by
      simp only [v, Int.cast_sum]
      refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    rw [hvQ]
    have hexp : ∀ t : Fin k, (if j ≤ t.val then (x t : ℚ) else 0) * (B t r : ℚ) =
        (if j ≤ t.val then (x t : ℚ) else 0) * bStar B t.val t.isLt r +
          ∑ m : Fin k, if m < t then
            (if j ≤ t.val then (x t : ℚ) else 0) * gsMuQ B t.val m.val t.isLt m.isLt * bStar B m.val m.isLt r
          else 0 := fun t => by
      rw [row_eq_bStar_sum B t.isLt r, mul_add, Finset.mul_sum]
      congr 1
      have hbij : ∑ l : Fin t.val, (if j ≤ t.val then (x t : ℚ) else 0) *
            (gsMuQ B t.val l.val t.isLt (by omega) * bStar B l.val (by omega) r) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin k => m < t),
            (if j ≤ t.val then (x t : ℚ) else 0) * gsMuQ B t.val m.val t.isLt m.isLt * bStar B m.val m.isLt r := by
        refine Finset.sum_nbij (fun l : Fin t.val => (⟨l.val, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
        · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩
        · intro a _ b _ h; exact Fin.ext (congrArg (fun z : Fin k => z.val) h)
        · intro m hm
          have hlt : m.val < t.val := (Finset.mem_filter.mp hm).2
          exact ⟨⟨m.val, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
        · intro l _; ring
      rw [hbij, Finset.sum_filter]
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hIoi : ∑ t : Fin k, (if m < t then
          (if j ≤ t.val then (x t : ℚ) else 0) * gsMuQ B t.val m.val t.isLt m.isLt * bStar B m.val m.isLt r
        else 0) =
        (∑ t ∈ Finset.Ioi m, (if j ≤ t.val then (x t : ℚ) else 0) * gsMuQ B t.val m.val t.isLt m.isLt) *
          bStar B m.val m.isLt r := by
      rw [← Finset.sum_filter, Finset.sum_mul]
      congr 1; ext t; simp [Finset.mem_Ioi]
    rw [hIoi]; dsimp only [coeff]; ring
  -- Define u' = ∑_{m ≥ j} coeff m * bStar m
  let u' : Fin k → ℚ := fun r => ∑ m : Fin k, if j ≤ m.val then coeff m * bStar B m.val m.isLt r else 0
  -- For m ≥ j, coeff m matches enumTailSum's coefficient!
  have hcoeff_ge : ∀ m : Fin k, j ≤ m.val →
      coeff m = (x m : ℚ) + ∑ t ∈ Finset.Ioi m, (x t : ℚ) * gsMuQ B t.val m.val t.isLt m.isLt := by
    intro m hm
    dsimp only [coeff]
    simp only [hm, ite_true]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have hmt : m.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
    have ht_ge : j ≤ t.val := by omega
    simp only [ht_ge, ite_true]
  -- Orthogonality of bStar gives gsDot u' u' = enumTailSum B x j
  have hu'_dot : gsDot u' u' = enumTailSum B x j := by
    have h1 : gsDot u' u' = ∑ m : Fin k, gsDot (fun r => if j ≤ m.val then coeff m * bStar B m.val m.isLt r else 0) u' :=
      gsDot_sum_left _ _ u'
    rw [h1]
    unfold enumTailSum
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : j ≤ m.val
    · simp only [hm, ite_true]
      rw [gsDot_comm, gsDot_sum_left]
      rw [Finset.sum_eq_single m]
      · simp only [hm, ite_true]
        rw [gsDot_smul_left, gsDot_comm, gsDot_smul_left, hcoeff_ge m hm]
        unfold gsSqQ; ring
      · intro n _ hne
        by_cases hn : j ≤ n.val
        · simp only [hn, ite_true]
          rw [gsDot_smul_left, gsDot_comm, gsDot_smul_left]
          have hnv : n.val ≠ m.val := fun h => hne (Fin.ext h)
          rcases Nat.lt_or_gt_of_ne hnv with hlt | hgt
          · rw [(bStar_props B hdet m.val m.isLt).1 n.val hlt, mul_zero, mul_zero]
          · rw [gsDot_comm, (bStar_props B hdet n.val n.isLt).1 m.val hgt, mul_zero, mul_zero]
        · simp [hn, gsDot]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hm, gsDot]
  -- Show gsDot u u = gsDot u' u' because u - u' is in span{bStar 0..j-1} and orthogonal to bStar 0..j-1!
  have hdiff_orth : ∀ l (hl : l < j), gsDot (fun r => u r - u' r) (bStar B l (by omega)) = 0 := fun l hl => by
    rw [gsDot_sub_left', hu_orth_bStar l hl, zero_sub]
    have hu'_orth : gsDot u' (bStar B l (by omega)) = 0 := by
      rw [gsDot_sum_left]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : j ≤ m.val
      · simp only [hm, ite_true]
        rw [gsDot_smul_left, (bStar_props B hdet m.val m.isLt).1 l (by omega), mul_zero]
      · simp [hm, gsDot]
    rw [hu'_orth, neg_zero]
  have hdiff_orth_B : ∀ a : Fin j, gsDot (fun r => u r - u' r) (fun r => (B ⟨a.val, by omega⟩ r : ℚ)) = 0 := fun a => by
    rw [gsDot_comm]
    have hrow : (fun r => (B ⟨a.val, by omega⟩ r : ℚ)) = fun r => bStar B a.val (by omega) r +
        ∑ t : Fin a.val, gsMuQ B a.val t.val (by omega) (by omega) * bStar B t.val (by omega) r :=
      funext (row_eq_bStar_sum B (by omega))
    rw [hrow, gsDot_add_left, gsDot_sum_left, gsDot_comm (bStar B a.val (by omega)), hdiff_orth a.val a.isLt, zero_add]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [gsDot_smul_left, gsDot_comm, hdiff_orth t.val (by omega), mul_zero]
  have hdiff_eq : (fun r => u r - u' r) = fun r =>
      (∑ m : Fin k, if m.val < j then coeff m * bStar B m.val m.isLt r else 0) -
        ∑ a : Fin j, α a * (B ⟨a.val, by omega⟩ r : ℚ) := by
    funext r
    have hvu' : (v r : ℚ) - u' r = ∑ m : Fin k, if m.val < j then coeff m * bStar B m.val m.isLt r else 0 := by
      rw [hv_bStar r]
      dsimp only [u']
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by
        by_cases hm : j ≤ m.val
        · simp [hm, show ¬(m.val < j) by omega]
        · simp [hm, show m.val < j by omega]
    dsimp only [u]; linarith
  have hdiff_sq0 : gsDot (fun r => u r - u' r) (fun r => u r - u' r) = 0 := by
    have h0 : gsDot (fun r => u r - u' r) (fun r => u r - u' r) =
        gsDot (fun r => (∑ m : Fin k, if m.val < j then coeff m * bStar B m.val m.isLt r else 0) -
          ∑ a : Fin j, α a * (B ⟨a.val, by omega⟩ r : ℚ)) (fun r => u r - u' r) :=
      congrArg (fun g => gsDot g _) hdiff_eq
    rw [h0, gsDot_sub_left']
    have hA : gsDot (fun r => ∑ m : Fin k, if m.val < j then coeff m * bStar B m.val m.isLt r else 0)
        (fun r => u r - u' r) = 0 := by
      rw [gsDot_sum_left]
      exact Finset.sum_eq_zero fun m _ => by
        by_cases hm : m.val < j
        · simp only [hm, ite_true]
          rw [gsDot_smul_left, gsDot_comm, hdiff_orth m.val hm, mul_zero]
        · simp [hm, gsDot]
    have hB : gsDot (fun r => ∑ a : Fin j, α a * (B ⟨a.val, by omega⟩ r : ℚ))
        (fun r => u r - u' r) = 0 := by
      rw [gsDot_sum_left]
      exact Finset.sum_eq_zero fun a _ => by
        rw [gsDot_smul_left, gsDot_comm, hdiff_orth_B a, mul_zero]
    rw [hA, hB, sub_zero]
  have hu_eq_u' : u = u' := by
    funext r
    have hnn : ∀ i : Fin k, 0 ≤ (u i - u' i) * (u i - u' i) := fun i => mul_self_nonneg _
    have hle : (u r - u' r) * (u r - u' r) ≤ ∑ i : Fin k, (u i - u' i) * (u i - u' i) :=
      Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ r)
    have h0 : (u r - u' r) * (u r - u' r) = 0 := le_antisymm (by rw [gsDot] at hdiff_sq0; linarith) (hnn r)
    linarith [mul_self_eq_zero.mp h0]
  -- Compute gsDot u u = (z : ℚ) / (bD G j : ℚ)
  have hu_dot : gsDot u u = (z : ℚ) / (bD G j : ℚ) := by
    have h1 : gsDot u u = gsDot u (fun r => (v r : ℚ)) := by
      conv_lhs => rw [gsDot_comm]
      dsimp only [u]
      rw [gsDot_sub_left', gsDot_sum_left]
      have hzero : ∑ a : Fin j, gsDot (fun r => α a * (B ⟨a.val, by omega⟩ r : ℚ)) u = 0 :=
        Finset.sum_eq_zero fun a _ => by
          rw [gsDot_smul_left, gsDot_comm, hu_orth_B a, mul_zero]
      rw [hzero, sub_zero, gsDot_comm]
    rw [h1]
    dsimp only [u]
    rw [gsDot_sub_left', gsDot_sum_left]
    have hvv : gsDot (fun r => (v r : ℚ)) (fun r => (v r : ℚ)) = ((∑ r : Fin k, v r * v r : Int) : ℚ) := by
      simp [gsDot]
    have haw : ∑ a : Fin j, gsDot (fun r => α a * (B ⟨a.val, by omega⟩ r : ℚ)) (fun r => (v r : ℚ)) =
        ((∑ a : Fin j, w a * adjw a : Int) : ℚ) / (bD G j : ℚ) := by
      simp only [Int.cast_sum, Int.cast_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [gsDot_smul_left]
      have hwa : gsDot (fun r => (B ⟨a.val, by omega⟩ r : ℚ)) (fun r => (v r : ℚ)) = (w a : ℚ) := by
        simp [gsDot, w, mul_comm]
      rw [hwa]; dsimp only [α]; ring
    rw [hvv, haw]
    dsimp only [z]
    push_cast
    field_simp [hdQ_ne]
  rw [← hu'_dot, ← hu_eq_u', hu_dot, mul_div_cancel₀ _ hdQ_ne]

/-- Zero-slack ceiling-recurrence upper bound: if `f_{j+1} ≤ d_{j+1} * (best0 - enumTailSum(j+1))`,
then `cdiv (f_{j+1} * d_j - num^2) d_{j+1} ≤ d_j * (best0 - enumTailSum(j))`! -/
theorem enum_f_le_exact_tail {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (x : Fin k → Int) {j : Nat} (hj : j < k) {best0 f_jp1 : Int}
    (hprev : (f_jp1 : ℚ) ≤ ((best0 : ℚ) - enumTailSum B x (j + 1)) * (bD (gramMat B) (j + 1) : ℚ)) :
    let d_j := bD (gramMat B) j
    let d_jp1 := bD (gramMat B) (j + 1)
    let num := x ⟨j, hj⟩ * d_jp1 + enumSj (gramMat B) x j hj
    (cdiv (f_jp1 * d_j - num ^ 2) d_jp1 : ℚ) ≤
      ((best0 : ℚ) - enumTailSum B x j) * (d_j : ℚ) := by
  intro d_j d_jp1 num
  have hd_j : 0 < d_j := bD_gram_pos B hdet (by omega)
  have hd_jp1 : 0 < d_jp1 := bD_gram_pos B hdet (by omega)
  obtain ⟨z, hz⟩ := bD_mul_enumTailSum_int B hdet x (by omega : j ≤ k)
  let m : Int := best0 * d_j - z
  have hmQ : (m : ℚ) = ((best0 : ℚ) - enumTailSum B x j) * (d_j : ℚ) := by
    dsimp only [m]; push_cast; rw [← hz]; ring
  have hstep := enumTailSum_step B x hj
  have hnum_sq := enum_num_sq_eq B hdet x hj
  have hle_Q : ((f_jp1 * d_j - num ^ 2 : Int) : ℚ) ≤ ((m * d_jp1 : Int) : ℚ) := by
    have h1 : (f_jp1 : ℚ) * (d_j : ℚ) ≤
        ((best0 : ℚ) - enumTailSum B x (j + 1)) * (d_jp1 : ℚ) * (d_j : ℚ) :=
      mul_le_mul_of_nonneg_right hprev (by exact_mod_cast hd_j.le)
    have h2 : ((best0 : ℚ) - enumTailSum B x j) * (d_j : ℚ) * (d_jp1 : ℚ) =
        ((best0 : ℚ) - enumTailSum B x (j + 1)) * (d_jp1 : ℚ) * (d_j : ℚ) - (num : ℚ) ^ 2 := by
      rw [hstep, hnum_sq]; ring
    rw [Int.cast_mul, hmQ, h2]; push_cast; linarith
  have hle_Z : f_jp1 * d_j - num ^ 2 ≤ m * d_jp1 := by exact_mod_cast hle_Q
  have hcdiv : cdiv (f_jp1 * d_j - num ^ 2) d_jp1 ≤ m := cdiv_le_of_le_mul hd_jp1 hle_Z
  rw [← hmQ]; exact_mod_cast hcdiv

-- =====================================================================
-- 2. Sorted Integer Distance Spacing Lemma & Wallis Integral Bound
-- =====================================================================

/-- Pure rational upper bound for `∫_0^1 (√(1 - y^2))^m dy`. -/
def wallisNum : Nat → Nat
  | 0 => 1
  | 1 => 393
  | m + 2 => (m + 2) * wallisNum m

def wallisDen : Nat → Nat
  | 0 => 1
  | 1 => 500
  | m + 2 => (m + 3) * wallisDen m

theorem wallisDen_pos (m : Nat) : 0 < wallisDen m := by
  match m with
  | 0 => decide
  | 1 => decide
  | m + 2 => exact Nat.mul_pos (by omega) (wallisDen_pos m)

theorem integral_one_sub_sq_sqrt_pow (m : Nat) :
    ∫ x in (0 : ℝ)..1, (√(1 - x ^ 2)) ^ m = ∫ θ in (0 : ℝ)..(π / 2), cos θ ^ (m + 1) := by
  calc
    _ = ∫ x in sin 0..sin (π / 2), (√(1 - x ^ 2)) ^ m := by rw [sin_zero, sin_pi_div_two]
    _ = ∫ θ in (0 : ℝ)..(π / 2), (√(1 - sin θ ^ 2)) ^ m * cos θ :=
          (integral_comp_mul_deriv (fun x _ => hasDerivAt_sin x) continuousOn_cos
            (by fun_prop)).symm
    _ = ∫ θ in (0 : ℝ)..(π / 2), cos θ ^ (m + 1) := by
          refine integral_congr_ae (MeasureTheory.ae_of_all _ fun θ h => ?_)
          rw [Set.uIoc_of_le (le_of_lt (half_pos Real.pi_pos)), Set.mem_Ioc] at h
          rw [← Real.cos_eq_sqrt_one_sub_sin_sq (by linarith [Real.pi_pos, h.1]) h.2, pow_succ]

theorem integral_one_sub_sq_sqrt_pow_le (m : Nat) :
    ∫ x in (0 : ℝ)..1, (√(1 - x ^ 2)) ^ m ≤ (wallisNum m : ℝ) / (wallisDen m : ℝ) := by
  rw [integral_one_sub_sq_sqrt_pow]
  match m with
  | 0 =>
    simp [wallisNum, wallisDen]
  | 1 =>
    simp only [wallisNum, wallisDen]
    rw [show (1 : Nat) + 1 = 2 from rfl, integral_cos_sq]
    simp only [cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero, mul_zero, zero_mul, sub_zero, zero_add]
    have hpi : Real.pi < 3.144 := by linarith [Real.pi_lt_d4]
    linarith
  | m + 2 =>
    have ih := integral_one_sub_sq_sqrt_pow_le m
    rw [integral_one_sub_sq_sqrt_pow] at ih
    rw [show m + 2 + 1 = (m + 1) + 2 from rfl, integral_cos_pow]
    simp only [cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero, zero_pow (Nat.succ_ne_zero _),
      mul_zero, zero_mul, sub_zero, zero_div, zero_add]
    have hcoeff : ((↑(m + 1) : ℝ) + 1) / ((↑(m + 1) : ℝ) + 2) = ((m + 2 : Nat) : ℝ) / ((m + 3 : Nat) : ℝ) := by
      push_cast; ring
    rw [hcoeff]
    have hmul := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ ((m + 2 : Nat) : ℝ) / ((m + 3 : Nat) : ℝ))
    calc ((m + 2 : Nat) : ℝ) / ((m + 3 : Nat) : ℝ) * ∫ θ in (0 : ℝ)..(π / 2), cos θ ^ (m + 1)
        ≤ ((m + 2 : Nat) : ℝ) / ((m + 3 : Nat) : ℝ) * ((wallisNum m : ℝ) / (wallisDen m : ℝ)) := hmul
      _ = (wallisNum (m + 2) : ℝ) / (wallisDen (m + 2) : ℝ) := by
          simp only [wallisNum, wallisDen, Nat.cast_mul]; ring

/-- Elementary 1D spacing bound: sorting any `S : Finset ℤ` by `|t - c|` places the `k`-th element
at distance at least `k / 2` from `c`! -/
theorem sum_finset_antitone_dist_le (S : Finset ℤ) (c : ℝ) (f : ℝ → ℝ)
    (hf_anti : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → f y ≤ f x) :
    ∑ t ∈ S, f |(t : ℝ) - c| ≤ ∑ k ∈ Finset.range S.card, f ((k : ℝ) / 2) := by
  classical
  let cmp : ℤ → ℤ → Bool := fun a b => decide (|(a : ℝ) - c| ≤ |(b : ℝ) - c|)
  let l : List ℤ := S.toList.mergeSort cmp
  have hperm : l.Perm S.toList := List.mergeSort_perm _ _
  have hnodup : l.Nodup := hperm.nodup_iff.mpr S.nodup_toList
  have hlen : l.length = S.card := by rw [hperm.length_eq, Finset.length_toList]
  have hsorted : l.Pairwise (fun a b : ℤ => |(a : ℝ) - c| ≤ |(b : ℝ) - c|) := by
    have hp := List.pairwise_mergeSort (le := cmp)
      (fun a b d h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b => by
        rcases le_total |(a : ℝ) - c| |(b : ℝ) - c| with h | h
        · simp [cmp, decide_eq_true h]
        · simp [cmp, decide_eq_true h])
      S.toList
    exact hp.imp (fun {a b} h => of_decide_eq_true h)
  have hsum_eq : ∑ t ∈ S, f |(t : ℝ) - c| = ∑ k : Fin l.length, f |(l[k] : ℝ) - c| := by
    have htoF : l.toFinset = S := by ext x; simp [hperm.mem_iff]
    let g : ℤ → ℝ := fun t => f |(t : ℝ) - c|
    calc ∑ t ∈ S, g t
        = ∑ t ∈ l.toFinset, g t := by rw [htoF]
      _ = (l.map g).sum := List.sum_toFinset g hnodup
      _ = ((List.ofFn fun k : Fin l.length => l[k]).map g).sum := by
          congr 1; exact congrArg (List.map g) (List.ofFn_getElem (xs := l)).symm
      _ = ∑ k : Fin l.length, g l[k] := by
          rw [List.map_ofFn, List.sum_ofFn]; rfl
  have hsum_range : ∑ k ∈ Finset.range S.card, f ((k : ℝ) / 2) = ∑ k : Fin l.length, f ((k.val : ℝ) / 2) := by
    rw [← hlen, ← Fin.sum_univ_eq_sum_range]
  rw [hsum_eq, hsum_range]
  refine Finset.sum_le_sum fun k _ => ?_
  apply hf_anti (by positivity)
  -- The prefix {l[0], ..., l[k]} has k+1 distinct integers all within |l[k] - c| of c.
  let P : Finset ℤ := (Finset.univ.filter (fun i : Fin l.length => i.val ≤ k.val)).image (fun i => l[i])
  have hP_card : P.card = k.val + 1 := by
    rw [Finset.card_image_of_injOn]
    · have hfc : (Finset.univ.filter (fun i : Fin l.length => i.val ≤ k.val)).card = k.val + 1 := by
        have hbij : (Finset.univ.filter (fun i : Fin l.length => i.val ≤ k.val)).card =
            (Finset.range (k.val + 1)).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega)
          · intro a _ b _ h; exact Fin.ext h
          · intro m hm
            have hm' : m < k.val + 1 := Finset.mem_range.mp hm
            exact ⟨⟨m, by have := k.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show m ≤ k.val by omega⟩, rfl⟩
        rw [hbij, Finset.card_range]
      exact hfc
    · intro a _ b _ he
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp he)
  have hP_ne : P.Nonempty := Finset.card_pos.mp (by omega)
  let mn := P.min' hP_ne
  let mx := P.max' hP_ne
  have hspan : (k.val : Int) ≤ mx - mn := by
    have hsub : P ⊆ Finset.Icc mn mx := fun x hx =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le P x hx, Finset.le_max' P x hx⟩
    have hcle := Finset.card_le_card hsub
    have hmn_le : mn ≤ mx := Finset.min'_le P mx (Finset.max'_mem P hP_ne)
    have hcard_icc : (Finset.Icc mn mx).card = (mx - mn + 1).toNat := by
      rw [Int.card_Icc]; congr 1; omega
    rw [hP_card, hcard_icc] at hcle
    omega
  have hP_dist : ∀ x ∈ P, |(x : ℝ) - c| ≤ |(l[k] : ℝ) - c| := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hik : i.val ≤ k.val := (Finset.mem_filter.mp hi).2
    rcases lt_or_eq_of_le hik with hlt | heq
    · exact (List.pairwise_iff_getElem.mp hsorted) i.val k.val i.isLt k.isLt hlt
    · have : i = k := Fin.ext heq; rw [this]
  have hmn_d := hP_dist mn (Finset.min'_mem P hP_ne)
  have hmx_d := hP_dist mx (Finset.max'_mem P hP_ne)
  have hspanR : (k.val : ℝ) ≤ (mx : ℝ) - (mn : ℝ) := by exact_mod_cast hspan
  have h1 := le_abs_self ((mx : ℝ) - c)
  have h2 := neg_le_abs ((mn : ℝ) - c)
  linarith

/-- Main 1-step ellipsoid sum bound:
`∑_{t ∈ S} (√(R - (t - c)^2 / a^2))^m ≤ (√R)^m + 2 * a * (wallisNum m / wallisDen m) * (√R)^(m + 1)`. -/
theorem sum_sqrt_sub_sq_le (m : Nat) {c a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (S : Finset ℤ) (hS : ∀ t ∈ S, ((t : ℝ) - c) ^ 2 / a ^ 2 ≤ R) :
    ∑ t ∈ S, (√(R - ((t : ℝ) - c) ^ 2 / a ^ 2)) ^ m ≤
      (√R) ^ m + 2 * a * ((wallisNum m : ℝ) / (wallisDen m : ℝ)) * (√R) ^ (m + 1) := by
  let f : ℝ → ℝ := fun x => (√(max 0 (R - x ^ 2 / a ^ 2))) ^ m
  have hf_eq : ∀ t ∈ S, (√(R - ((t : ℝ) - c) ^ 2 / a ^ 2)) ^ m = f |(t : ℝ) - c| := fun t ht => by
    dsimp only [f]
    rw [sq_abs, max_eq_right (sub_nonneg.mpr (hS t ht))]
  have hf_anti : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → f y ≤ f x := by
    intro x y hx hxy
    dsimp only [f]
    apply pow_le_pow_left₀ (sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    apply max_le_max_left 0
    have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
    have hdiv : x ^ 2 / a ^ 2 ≤ y ^ 2 / a ^ 2 := div_le_div_of_nonneg_right hsq (sq_nonneg a)
    linarith
  have hstep1 : ∑ t ∈ S, (√(R - ((t : ℝ) - c) ^ 2 / a ^ 2)) ^ m ≤
      ∑ k ∈ Finset.range S.card, f ((k : ℝ) / 2) := by
    rw [Finset.sum_congr rfl hf_eq]
    exact sum_finset_antitone_dist_le S c f hf_anti
  -- Split off k = 0 and bound k ≥ 1 by Riemann integral on [0, a * √R]
  have hf0 : f 0 = (√R) ^ m := by
    dsimp only [f]; rw [zero_pow (by decide), zero_div, sub_zero, max_eq_right hR.le]
  have hf_cont : Continuous f := by
    dsimp only [f]; fun_prop
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x => pow_nonneg (sqrt_nonneg _) _
  have hB_pos : 0 < a * √R := mul_pos ha (sqrt_pos.mpr hR)
  have hf_zero_after : ∀ x : ℝ, a * √R ≤ x → f x = 0 → True := fun _ _ _ => trivial
  -- Actually for x ≥ a * √R, R - x^2 / a^2 ≤ 0, so f x = 0 if m ≥ 1; wait what if m = 0?!
  -- CAREFUL! If m = 0, f x = 1 even when x > a * √R!
  -- So handle m = 0 separately (trivial counting!) and m ≥ 1 via integral!
  by_cases hm0 : m = 0
  · subst hm0
    simp only [zero_add, pow_zero, pow_one, wallisNum, wallisDen, Nat.cast_one, div_one, mul_one,
      Finset.sum_const, nsmul_eq_mul]
    -- Show S.card ≤ 1 + 2 * a * √R
    by_cases hSne : S.Nonempty
    · let mn := S.min' hSne
      let mx := S.max' hSne
      have hcard_le : (S.card : ℝ) ≤ (mx : ℝ) - (mn : ℝ) + 1 := by
        have hsub : S ⊆ Finset.Icc mn mx := fun x hx =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
        have hc := Finset.card_le_card hsub
        have hle : mn ≤ mx := Finset.min'_le S mx (Finset.max'_mem S hSne)
        have hcard_icc : (Finset.Icc mn mx).card = (mx - mn + 1).toNat := by
          rw [Int.card_Icc]; congr 1; omega
        rw [hcard_icc] at hc
        have hZ : (S.card : Int) ≤ mx - mn + 1 := by omega
        exact_mod_cast hZ
      have hdist : ∀ x ∈ S, |(x : ℝ) - c| ≤ a * √R := fun x hx => by
        have h1 : ((x : ℝ) - c) ^ 2 ≤ R * a ^ 2 := (div_le_iff₀ (sq_pos_of_pos ha)).mp (hS x hx)
        have h2 : ((x : ℝ) - c) ^ 2 ≤ (a * √R) ^ 2 := by
          rw [mul_pow, sq_sqrt hR.le]; linarith
        exact abs_le_of_sq_le_sq h2 hB_pos.le
      have h1 := (abs_le.mp (hdist mx (Finset.max'_mem S hSne))).2
      have h2 := (abs_le.mp (hdist mn (Finset.min'_mem S hSne))).1
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty, Nat.cast_zero]
      linarith [hB_pos]
  · -- m ≥ 1: f x = 0 for all x ≥ a * √R!
    have hm_pos : 1 ≤ m := by omega
    have hf_eq0 : ∀ x : ℝ, a * √R ≤ x → f x = 0 := fun x hx => by
      have hsq : (a * √R) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hB_pos.le hx 2
      rw [mul_pow, sq_sqrt hR.le] at hsq
      have hdiv : R ≤ x ^ 2 / a ^ 2 := (le_div_iff₀ (sq_pos_of_pos ha)).mpr (by linarith)
      dsimp only [f]
      rw [max_eq_left (by linarith), sqrt_zero, zero_pow (by omega)]
    -- Integral of f on [0, a * √R] equals a * (√R)^(m+1) * ∫_0^1 (√(1 - y^2))^m dy
    have hint_eq : ∫ x in (0 : ℝ)..(a * √R), f x =
        a * (√R) ^ (m + 1) * ∫ y in (0 : ℝ)..1, (√(1 - y ^ 2)) ^ m := by
      have hsub := intervalIntegral.integral_comp_mul_left (fun x => f x) (a := (0 : ℝ)) (b := 1) (c := a * √R)
      rw [mul_zero, mul_one, smul_eq_mul] at hsub
      have hsub' : ∫ x in (0 : ℝ)..(a * √R), f x = (a * √R) * ∫ y in (0 : ℝ)..1, f ((a * √R) * y) := by
        have hne : a * √R ≠ 0 := hB_pos.ne'
        have := congrArg (fun z => (a * √R) * z) (hsub hne)
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at this
        exact this.symm
      rw [hsub']
      have hcongr : ∫ y in (0 : ℝ)..1, f ((a * √R) * y) =
          ∫ y in (0 : ℝ)..1, (√R) ^ m * (√(1 - y ^ 2)) ^ m := by
        refine integral_congr_ae (MeasureTheory.ae_of_all _ fun y hy => ?_)
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.mem_Ioc] at hy
        dsimp only [f]
        have hy1 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        have hsimp : R - ((a * √R) * y) ^ 2 / a ^ 2 = R * (1 - y ^ 2) := by
          have ha2 : a ^ 2 ≠ 0 := (sq_pos_of_pos ha).ne'
          rw [mul_pow, mul_pow, sq_sqrt hR.le]; field_simp [ha2]
        rw [hsimp, max_eq_right (mul_nonneg hR.le hy1), Real.sqrt_mul hR.le, mul_pow]
      rw [hcongr, intervalIntegral.integral_const_mul]
      rw [pow_succ]; ring
    -- Bound ∑_{k=0}^{N-1} f(k/2) ≤ f(0) + 2 * ∫_0^{a √R} f(x) dx
    have hsum_int : ∑ k ∈ Finset.range S.card, f ((k : ℝ) / 2) ≤
        f 0 + 2 * ∫ x in (0 : ℝ)..(a * √R), f x := by
      cases hN : S.card with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..(a * √R), f x :=
          intervalIntegral.integral_nonneg hB_pos.le fun x _ => hf_nn x
        linarith [hf_nn 0]
      | succ N =>
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_div]
        have htail : ∑ k ∈ Finset.range N, f (((k + 1 : Nat) : ℝ) / 2) ≤
            2 * ∫ x in (0 : ℝ)..(a * √R), f x := by
          have hstep_each : ∀ k : Nat, (1 / 2 : ℝ) * f (((k + 1 : Nat) : ℝ) / 2) ≤
              ∫ x in ((k : ℝ) / 2)..(((k + 1 : Nat) : ℝ) / 2), f x := fun k => by
            have hle : (k : ℝ) / 2 ≤ ((k + 1 : Nat) : ℝ) / 2 := by push_cast; linarith
            have hk0 : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
            have hmono := intervalIntegral.integral_mono_on hle
              (f := fun _ => f (((k + 1 : Nat) : ℝ) / 2)) (g := f)
              (intervalIntegrable_const (μ := MeasureTheory.volume)) (hf_cont.intervalIntegrable _ _)
              (fun x hx => hf_anti (hk0.trans hx.1) hx.2)
            rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
            have hlen : ((k + 1 : Nat) : ℝ) / 2 - (k : ℝ) / 2 = 1 / 2 := by push_cast; ring
            rw [hlen] at hmono; exact hmono
          have hsum_pieces : (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, f (((k + 1 : Nat) : ℝ) / 2) ≤
              ∫ x in (0 : ℝ)..((N : ℝ) / 2), f x := by
            rw [Finset.mul_sum]
            have htel : ∀ M : Nat, ∫ x in (0 : ℝ)..((M : ℝ) / 2), f x =
                ∑ k ∈ Finset.range M, ∫ x in ((k : ℝ) / 2)..(((k + 1 : Nat) : ℝ) / 2), f x := by
              intro M
              induction M with
              | zero => simp
              | succ n ih =>
                rw [Finset.sum_range_succ, ← ih]
                exact (intervalIntegral.integral_add_adjacent_intervals
                  (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
            rw [htel N]
            exact Finset.sum_le_sum fun k _ => hstep_each k
          have hint_le : ∫ x in (0 : ℝ)..((N : ℝ) / 2), f x ≤ ∫ x in (0 : ℝ)..(a * √R), f x := by
            by_cases hNB : (N : ℝ) / 2 ≤ a * √R
            · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
                (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) ((N : ℝ) / 2))
                (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) ((N : ℝ) / 2) (a * √R))).symm
              have hnn_rest : 0 ≤ ∫ x in ((N : ℝ) / 2)..(a * √R), f x :=
                intervalIntegral.integral_nonneg hNB fun x _ => hf_nn x
              linarith
            · push Not at hNB
              have hsplit := (intervalIntegral.integral_add_adjacent_intervals
                (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (a * √R))
                (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (a * √R) ((N : ℝ) / 2))).symm
              have hzero_rest : ∫ x in (a * √R)..((N : ℝ) / 2), f x = 0 := by
                have hcongr : ∫ x in (a * √R)..((N : ℝ) / 2), f x = ∫ _ in (a * √R)..((N : ℝ) / 2), (0 : ℝ) := by
                  refine intervalIntegral.integral_congr fun x hx => ?_
                  rw [Set.uIcc_of_le hNB.le] at hx
                  exact hf_eq0 x hx.1
                rw [hcongr, intervalIntegral.integral_zero]
              linarith
          linarith
        linarith
    have hwallis := integral_one_sub_sq_sqrt_pow_le m
    have hmain := hstep1.trans hsum_int
    rw [hf0, hint_eq] at hmain
    have hcoeff_nn : 0 ≤ 2 * (a * (√R) ^ (m + 1)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hwallis hcoeff_nn
    linarith

-- =====================================================================
-- 3. Computable Nat-Coefficient Ellipsoid Recurrence for `dim-16`
-- =====================================================================

/-- Rational numerator (over `1000`) upper-bounding `√((50/37)^j)` for `j < 16`. -/
def alphaSqrtNum : Nat → Nat
  | 0 => 1000
  | 1 => 1163
  | 2 => 1352
  | 3 => 1571
  | 4 => 1827
  | 5 => 2123
  | 6 => 2468
  | 7 => 2869
  | 8 => 3335
  | 9 => 3877
  | 10 => 4507
  | 11 => 5239
  | 12 => 6090
  | 13 => 7080
  | 14 => 8230
  | _ => 9567

theorem sqrt_alpha_pow_le {j : Nat} (hj : j < 16) :
    √(((50 : ℝ) / 37) ^ j) ≤ (alphaSqrtNum j : ℝ) / 1000 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  interval_cases j <;> norm_num [alphaSqrtNum]

/-- Ceiling division in `Nat`: `natCdiv a d = ⌈a / d⌉` when `d > 0`. -/
def natCdiv (a d : Nat) : Nat := (a + d - 1) / d

theorem div_le_natCdiv (a d : Nat) (hd : 0 < d) : (a : ℝ) / (d : ℝ) ≤ (natCdiv a d : ℝ) := by
  have h1 : a ≤ natCdiv a d * d := by
    unfold natCdiv
    have hmod := Nat.div_add_mod (a + d - 1) d
    have hlt := Nat.mod_lt (a + d - 1) hd
    rw [mul_comm] at hmod
    omega
  rw [div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]
  exact_mod_cast h1

/-- Computable `Nat` coefficients `C(j, m)` of the ellipsoid cycle-bound polynomial at level `j`. -/
def ellipCoeff (fresh tryLeaf tryInt tailUp : Nat) : Nat → Nat → Nat
  | 0, 0 => fresh + tailUp + tryLeaf
  | 0, 1 => 2 * tryLeaf
  | 0, _ => 0
  | j + 1, m =>
    let base := if m = 0 then fresh + tailUp else 0
    let cPrev (t : Nat) : Nat := ellipCoeff fresh tryLeaf tryInt tailUp j t + if t = 0 then tryInt else 0
    let term0 := if m < j + 2 then cPrev m else 0
    let term1 := if 1 ≤ m ∧ m - 1 < j + 2 then
      natCdiv (2 * alphaSqrtNum (j + 1) * wallisNum (m - 1) * cPrev (m - 1)) (1000 * wallisDen (m - 1))
    else 0
    base + term0 + term1

/-- Real polynomial `∑_{m=0}^{j+1} C(j, m) * (√u)^m`. -/
noncomputable def ellipPoly (fresh tryLeaf tryInt tailUp : Nat) (j : Nat) (u : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (j + 2), (ellipCoeff fresh tryLeaf tryInt tailUp j m : ℝ) * (√u) ^ m

theorem ellipPoly_one (fresh tryLeaf tryInt tailUp j : Nat) :
    ellipPoly fresh tryLeaf tryInt tailUp j 1 =
      ((∑ m ∈ Finset.range (j + 2), ellipCoeff fresh tryLeaf tryInt tailUp j m : Nat) : ℝ) := by
  unfold ellipPoly
  simp

/-- Base case (`j = 0`): leaf loop bound `fresh + tailUp + S.card * tryLeaf ≤ ellipPoly 0 u`. -/
theorem ellipPoly_base_le {fresh tryLeaf tryInt tailUp : Nat} {c a u : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hu : 0 < u)
    (S : Finset ℤ) (hS : ∀ t ∈ S, ((t : ℝ) - c) ^ 2 / a ^ 2 ≤ u) :
    (fresh : ℝ) + (tailUp : ℝ) + (S.card : ℝ) * (tryLeaf : ℝ) ≤
      ellipPoly fresh tryLeaf tryInt tailUp 0 u := by
  have hsum := sum_sqrt_sub_sq_le 0 ha hu S hS
  simp only [zero_add, pow_zero, pow_one, wallisNum, wallisDen, Nat.cast_one, div_one, mul_one,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (S.card : ℝ) ≤ 1 + 2 * √u := by
    have : 2 * a * √u ≤ 2 * 1 * √u := by nlinarith [sqrt_nonneg u]
    linarith
  unfold ellipPoly
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
    ellipCoeff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith

/-- Inductive step (`j + 1`): summing `tryInt + ellipPoly j (u - (t - c)^2 / a^2)` over `t ∈ S`. -/
theorem ellipPoly_step_le {fresh tryLeaf tryInt tailUp j : Nat} (hj : j + 1 < 16)
    {c a u : ℝ} (ha : 0 < a) (ha_le : a ≤ (alphaSqrtNum (j + 1) : ℝ) / 1000) (hu : 0 < u)
    (S : Finset ℤ) (hS : ∀ t ∈ S, ((t : ℝ) - c) ^ 2 / a ^ 2 ≤ u) :
    (fresh : ℝ) + (tailUp : ℝ) +
      ∑ t ∈ S, ((tryInt : ℝ) + ellipPoly fresh tryLeaf tryInt tailUp j (u - ((t : ℝ) - c) ^ 2 / a ^ 2)) ≤
      ellipPoly fresh tryLeaf tryInt tailUp (j + 1) u := by
  let cPrev : Nat → Nat := fun m => ellipCoeff fresh tryLeaf tryInt tailUp j m + if m = 0 then tryInt else 0
  have hchild_eq : ∀ t ∈ S,
      (tryInt : ℝ) + ellipPoly fresh tryLeaf tryInt tailUp j (u - ((t : ℝ) - c) ^ 2 / a ^ 2) =
      ∑ m ∈ Finset.range (j + 2), (cPrev m : ℝ) * (√(u - ((t : ℝ) - c) ^ 2 / a ^ 2)) ^ m := fun t _ => by
    unfold ellipPoly
    rw [Finset.sum_range_succ']
    have hsplit := Finset.sum_range_succ' (fun m => (cPrev m : ℝ) * (√(u - ((t : ℝ) - c) ^ 2 / a ^ 2)) ^ m) (j + 1)
    rw [hsplit]
    simp only [cPrev, ite_true, pow_zero, mul_one, Nat.cast_add, Nat.succ_ne_zero, ite_false, add_zero]
    ring
  rw [Finset.sum_congr rfl hchild_eq, Finset.sum_comm]
  have hterm_le : ∀ m ∈ Finset.range (j + 2),
      ∑ t ∈ S, (cPrev m : ℝ) * (√(u - ((t : ℝ) - c) ^ 2 / a ^ 2)) ^ m ≤
        (cPrev m : ℝ) * (√u) ^ m +
          (natCdiv (2 * alphaSqrtNum (j + 1) * wallisNum m * cPrev m) (1000 * wallisDen m) : ℝ) *
            (√u) ^ (m + 1) := fun m _ => by
    rw [← Finset.mul_sum]
    have hs := sum_sqrt_sub_sq_le m ha hu S hS
    have h1 : (cPrev m : ℝ) * ∑ t ∈ S, (√(u - ((t : ℝ) - c) ^ 2 / a ^ 2)) ^ m ≤
        (cPrev m : ℝ) * ((√u) ^ m + 2 * a * ((wallisNum m : ℝ) / (wallisDen m : ℝ)) * (√u) ^ (m + 1)) :=
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
    have h2 : (cPrev m : ℝ) * (2 * a * ((wallisNum m : ℝ) / (wallisDen m : ℝ))) ≤
        (natCdiv (2 * alphaSqrtNum (j + 1) * wallisNum m * cPrev m) (1000 * wallisDen m) : ℝ) := by
      have hd_pos : 0 < 1000 * wallisDen m := Nat.mul_pos (by decide) (wallisDen_pos m)
      have hcd := div_le_natCdiv (2 * alphaSqrtNum (j + 1) * wallisNum m * cPrev m) (1000 * wallisDen m) hd_pos
      have ha_mul : (cPrev m : ℝ) * (2 * a * ((wallisNum m : ℝ) / (wallisDen m : ℝ))) ≤
          (cPrev m : ℝ) * (2 * ((alphaSqrtNum (j + 1) : ℝ) / 1000) * ((wallisNum m : ℝ) / (wallisDen m : ℝ))) := by
        have hfac : 0 ≤ (cPrev m : ℝ) * (2 * ((wallisNum m : ℝ) / (wallisDen m : ℝ))) := by positivity
        nlinarith
      have heq : (cPrev m : ℝ) * (2 * ((alphaSqrtNum (j + 1) : ℝ) / 1000) * ((wallisNum m : ℝ) / (wallisDen m : ℝ))) =
          ((2 * alphaSqrtNum (j + 1) * wallisNum m * cPrev m : Nat) : ℝ) / ((1000 * wallisDen m : Nat) : ℝ) := by
        push_cast; ring
      linarith [ha_mul, heq, hcd]
    have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg (sqrt_nonneg u) (m + 1))
    linarith
  have hsum_all := Finset.sum_le_sum hterm_le
  rw [Finset.sum_add_distrib] at hsum_all
  -- Match LHS directly to ellipPoly (j + 1) u!
  have hrhs : ellipPoly fresh tryLeaf tryInt tailUp (j + 1) u =
      ((fresh : ℝ) + (tailUp : ℝ)) +
        (∑ m ∈ Finset.range (j + 2), (cPrev m : ℝ) * (√u) ^ m) +
        (∑ m ∈ Finset.range (j + 2),
          (natCdiv (2 * alphaSqrtNum (j + 1) * wallisNum m * cPrev m) (1000 * wallisDen m) : ℝ) *
            (√u) ^ (m + 1)) := by
    unfold ellipPoly
    have hsplit : ∀ m ∈ Finset.range (j + 3),
        (ellipCoeff fresh tryLeaf tryInt tailUp (j + 1) m : ℝ) * (√u) ^ m =
          (if m = 0 then ((fresh : ℝ) + (tailUp : ℝ)) * (√u) ^ m else 0) +
          (if m < j + 2 then (cPrev m : ℝ) * (√u) ^ m else 0) +
          (if 1 ≤ m ∧ m - 1 < j + 2 then
            (natCdiv (2 * alphaSqrtNum (j + 1) * wallisNum (m - 1) * cPrev (m - 1))
              (1000 * wallisDen (m - 1)) : ℝ) * (√u) ^ m
          else 0) := fun m _ => by
      simp only [ellipCoeff, cPrev]
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hA : ∑ m ∈ Finset.range (j + 3), (if m = 0 then ((fresh : ℝ) + (tailUp : ℝ)) * (√u) ^ m else 0) =
        (fresh : ℝ) + (tailUp : ℝ) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    have hB : ∑ m ∈ Finset.range (j + 3), (if m < j + 2 then (cPrev m : ℝ) * (√u) ^ m else 0) =
        ∑ m ∈ Finset.range (j + 2), (cPrev m : ℝ) * (√u) ^ m := by
      rw [Finset.sum_range_succ]
      simp only [lt_self_iff_false, ite_false, add_zero]
      exact Finset.sum_congr rfl fun m hm => by simp [Finset.mem_range.mp hm]
    have hC : ∑ m ∈ Finset.range (j + 3),
        (if 1 ≤ m ∧ m - 1 < j + 2 then
          (natCdiv (2 * alphaSqrtNum (j + 1) * wallisNum (m - 1) * cPrev (m - 1))
            (1000 * wallisDen (m - 1)) : ℝ) * (√u) ^ m
        else 0) =
        ∑ m ∈ Finset.range (j + 2),
          (natCdiv (2 * alphaSqrtNum (j + 1) * wallisNum m * cPrev m) (1000 * wallisDen m) : ℝ) *
            (√u) ^ (m + 1) := by
      rw [Finset.sum_range_succ']
      simp only [show ¬(1 ≤ 0 ∧ 0 - 1 < j + 2) by omega, ite_false, add_zero]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m < j + 2 := Finset.mem_range.mp hm
      simp [hm']
    rw [hA, hB, hC]
  linarith

-- =====================================================================
-- 4. Block-Enumeration Helpers for `dim-33` (`k ≤ 33`, `L = 30`, `1 ≤ d ≤ 16`)
-- =====================================================================

/-- Total computable `Nat` cycle bound for a Fincke-Pohst block enumeration of dimension `d ≥ 1`
at normalized radius `u ≤ 1`. -/
def ellipBoundNat (fresh tryLeaf tryInt tailUp d : Nat) : Nat :=
  ∑ m ∈ Finset.range (d + 1), ellipCoeff fresh tryLeaf tryInt tailUp (d - 1) m

theorem ellipPoly_mono_u (fresh tryLeaf tryInt tailUp j : Nat) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) :
    ellipPoly fresh tryLeaf tryInt tailUp j u ≤ ellipPoly fresh tryLeaf tryInt tailUp j v := by
  unfold ellipPoly
  refine Finset.sum_le_sum fun m _ => ?_
  have hsqrt : √u ≤ √v := Real.sqrt_le_sqrt huv
  have hpow : (√u) ^ m ≤ (√v) ^ m := pow_le_pow_left₀ (Real.sqrt_nonneg u) hsqrt m
  exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)

theorem ellipPoly_le_ellipBoundNat (fresh tryLeaf tryInt tailUp : Nat) {d : Nat}
    (hd : 1 ≤ d) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    ellipPoly fresh tryLeaf tryInt tailUp (d - 1) u ≤
      (ellipBoundNat fresh tryLeaf tryInt tailUp d : ℝ) := by
  have hm := ellipPoly_mono_u fresh tryLeaf tryInt tailUp (d - 1) hu hu1
  rw [ellipPoly_one] at hm
  have heq : d - 1 + 2 = d + 1 := by omega
  simpa [ellipBoundNat, heq] using hm

/-- Schur-complement integrality for a primal block `[t, c)` (`t ≤ c ≤ k`):
`bD (gramMat B) t * primalBlockTail B c x t` is always an integer.
Obtained immediately from `bD_mul_enumTailSum_int` by zero-extending `x` outside `[t, c)`. -/
theorem bD_mul_primalBlockTail_int {k : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) {c t : Nat} (hc : c ≤ k) (x : Nat → Int) (ht : t ≤ k) :
    ∃ z : Int, (bD (gramMat B) t : ℚ) * primalBlockTail B c x t = (z : ℚ) := by
  let xf : Fin k → Int := fun u => if u.val < c then x u.val else 0
  obtain ⟨z, hz⟩ := bD_mul_enumTailSum_int B hdet xf ht
  refine ⟨z, ?_⟩
  have heq : primalBlockTail B c x t = enumTailSum B xf t := by
    unfold primalBlockTail enumTailSum
    calc ∑ s ∈ Finset.Ico t c,
            (if hs : s < k then
              gsSqQ B s hs *
                ((x s : ℚ) + ∑ u ∈ Finset.Ico (s + 1) c,
                  if hu : u < k then (x u : ℚ) * gsMuQ B u s hu hs else 0) ^ 2
            else 0)
        = ∑ s ∈ Finset.Ico t c,
            (if hs : s < k then
              gsSqQ B s hs *
                ((xf ⟨s, hs⟩ : ℚ) + ∑ u ∈ Finset.Ioi (⟨s, hs⟩ : Fin k),
                  (xf u : ℚ) * gsMuQ B u.val s u.isLt hs) ^ 2
            else 0) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          have hsc : s < c := (Finset.mem_Ico.mp hs).2
          have hsk : s < k := lt_of_lt_of_le hsc hc
          rw [dif_pos hsk, dif_pos hsk]
          congr 2
          have hxs : xf ⟨s, hsk⟩ = x s := by simp [xf, hsc]
          rw [hxs]
          congr 1
          have hinner :
              ∑ u ∈ Finset.Ico (s + 1) c,
                (if hu : u < k then (x u : ℚ) * gsMuQ B u s hu hsk else 0) =
              ∑ u ∈ (Finset.Ioi (⟨s, hsk⟩ : Fin k)).filter (fun u => u.val < c),
                (x u.val : ℚ) * gsMuQ B u.val s u.isLt hsk := by
            refine Finset.sum_nbij (fun u => if hu : u < k then ⟨u, hu⟩ else ⟨s, hsk⟩)
              ?_ ?_ ?_ ?_
            · intro u hu
              have hu1 := (Finset.mem_Ico.mp hu).1
              have hu2 := (Finset.mem_Ico.mp hu).2
              have huk : u < k := lt_of_lt_of_le hu2 hc
              simp only [dif_pos huk, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioi,
                Fin.lt_def]
              exact ⟨by omega, hu2⟩
            · intro u1 hu1 u2 hu2 heq
              have h1k : u1 < k := lt_of_lt_of_le (Finset.mem_Ico.mp hu1).2 hc
              have h2k : u2 < k := lt_of_lt_of_le (Finset.mem_Ico.mp hu2).2 hc
              simp only [dif_pos h1k, dif_pos h2k] at heq
              exact congrArg Fin.val heq
            · intro u hu
              have hu' := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
              have hsu : s < u.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hu'.1)
              have huc : u.val < c := hu'.2
              refine ⟨u.val, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, huc⟩), ?_⟩
              simp [u.isLt]
            · intro u hu
              have huk : u < k := lt_of_lt_of_le (Finset.mem_Ico.mp hu).2 hc
              simp [huk]
          rw [hinner, Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases huc : u.val < c
          · simp [xf, huc]
          · simp [xf, huc]
      _ = ∑ s ∈ Finset.range k,
            (if t ≤ s ∧ s < c then
              (if hs : s < k then
                gsSqQ B s hs *
                  ((xf ⟨s, hs⟩ : ℚ) + ∑ u ∈ Finset.Ioi (⟨s, hs⟩ : Fin k),
                    (xf u : ℚ) * gsMuQ B u.val s u.isLt hs) ^ 2
              else 0)
            else 0) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext s
          simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
          omega
      _ = ∑ s : Fin k,
            (if t ≤ s.val then
              gsSqQ B s.val s.isLt *
                ((xf s : ℚ) + ∑ u ∈ Finset.Ioi s, (xf u : ℚ) * gsMuQ B u.val s.val u.isLt s.isLt) ^ 2
            else 0) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hts : t ≤ s.val
          · by_cases hsc : s.val < c
            · simp [hts, hsc, s.isLt]
            · have hxf0 : xf s = 0 := by simp [xf, hsc]
              have hsum0 : ∑ u ∈ Finset.Ioi s, (xf u : ℚ) * gsMuQ B u.val s.val u.isLt s.isLt = 0 :=
                Finset.sum_eq_zero fun u hu => by
                  have hsu : s.val < u.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hu)
                  have huc : ¬ u.val < c := by omega
                  simp [xf, huc]
              simp [hts, hsc, hxf0, hsum0]
          · simp [hts]
  rw [heq]; exact hz

/-- Zero-slack ceiling-recurrence upper bound for `primal_block_enum` on window `[a, c)`. -/
theorem primal_block_f_le_exact_tail {k : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) {c t : Nat} (htc : t < c) (hc : c ≤ k) (x : Nat → Int)
    {best0 f_tp1 : Int}
    (hprev : (f_tp1 : ℚ) ≤
      ((best0 : ℚ) - primalBlockTail B c x (t + 1)) * (bD (gramMat B) (t + 1) : ℚ)) :
    let d_t := bD (gramMat B) t
    let d_tp1 := bD (gramMat B) (t + 1)
    let num := primalBlockNum (gramMat B) c x t
    (cdiv (f_tp1 * d_t - num ^ 2) d_tp1 : ℚ) ≤
      ((best0 : ℚ) - primalBlockTail B c x t) * (d_t : ℚ) := by
  intro d_t d_tp1 num
  have hd_t : 0 < d_t := bD_gram_pos B hdet (by omega)
  have hd_tp1 : 0 < d_tp1 := bD_gram_pos B hdet (by omega)
  obtain ⟨z, hz⟩ := bD_mul_primalBlockTail_int B hdet hc x (by omega : t ≤ k)
  let m : Int := best0 * d_t - z
  have hmQ : (m : ℚ) = ((best0 : ℚ) - primalBlockTail B c x t) * (d_t : ℚ) := by
    dsimp only [m]; push_cast; rw [← hz]; ring
  have hstep := primalBlockTail_step B c x htc (by omega)
  have hnum_sq := primalBlockNum_sq_eq B hdet htc hc x
  have hle_Q : ((f_tp1 * d_t - num ^ 2 : Int) : ℚ) ≤ ((m * d_tp1 : Int) : ℚ) := by
    have h1 : (f_tp1 : ℚ) * (d_t : ℚ) ≤
        ((best0 : ℚ) - primalBlockTail B c x (t + 1)) * (d_tp1 : ℚ) * (d_t : ℚ) :=
      mul_le_mul_of_nonneg_right hprev (by exact_mod_cast hd_t.le)
    have h2 : ((best0 : ℚ) - primalBlockTail B c x t) * (d_t : ℚ) * (d_tp1 : ℚ) =
        ((best0 : ℚ) - primalBlockTail B c x (t + 1)) * (d_tp1 : ℚ) * (d_t : ℚ) - (num : ℚ) ^ 2 := by
      rw [hstep, hnum_sq]; ring
    rw [Int.cast_mul, hmQ, h2]; push_cast; linarith
  have hle_Z : f_tp1 * d_t - num ^ 2 ≤ m * d_tp1 := by exact_mod_cast hle_Q
  have hcdiv : cdiv (f_tp1 * d_t - num ^ 2) d_tp1 ≤ m := cdiv_le_of_le_mul hd_tp1 hle_Z
  rw [← hmQ]; exact_mod_cast hcdiv

/-- Ellipsoid semi-axis bound `√(best / gsSqQ B t) ≤ alphaSqrtNum (t - a) / 1000`
for primal block enumeration on `[a, c)` with `c - a ≤ 16`. -/
theorem primal_ellip_a_le {k a c t : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (hat : a ≤ t) (htc : t < c) (hc : c ≤ k) (hwin : c - a ≤ 16)
    (hred : ∀ r, a + 1 ≤ r → r < c → 2 * |minorB (gramMat B) (r - 1) r (r - 1)| ≤ bD (gramMat B) r)
    (hlov : ∀ r, a + 1 ≤ r → r < c →
      (99 : Int) * bD (gramMat B) r ^ 2 - (100 : Int) * minorB (gramMat B) (r - 1) r (r - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat B) (r + 1) * bD (gramMat B) (r - 1)))
    {best : ℝ} (hbest_le : best ≤ (gsSqQ B a (by omega) : ℝ)) :
    √(best / (gsSqQ B t (by omega) : ℝ)) ≤ (alphaSqrtNum (t - a) : ℝ) / 1000 := by
  have hchain : gsSqQ B a (by omega) ≤ ((50 : ℚ) / 37) ^ (t - a) * gsSqQ B t (by omega) :=
    gsSqQ_ratio_99_window B hdet hat (by omega : t < k)
      (fun r hr1 hr2 => hred r (by omega) (by omega))
      (fun r hr1 hr2 => hlov r (by omega) (by omega))
  have hchainR : (gsSqQ B a (by omega) : ℝ) ≤
      ((50 : ℝ) / 37) ^ (t - a) * (gsSqQ B t (by omega) : ℝ) := by
    have := Rat.cast_le (K := ℝ).mpr hchain
    push_cast at this
    exact this
  have hgt_pos : (0 : ℝ) < (gsSqQ B t (by omega) : ℝ) := by
    exact_mod_cast (bStar_props B hdet t (by omega)).2.1
  have hdiv : best / (gsSqQ B t (by omega) : ℝ) ≤ ((50 : ℝ) / 37) ^ (t - a) :=
    (div_le_iff₀ hgt_pos).mpr (hbest_le.trans hchainR)
  exact (Real.sqrt_le_sqrt hdiv).trans (sqrt_alpha_pow_le (by omega))

/-- Ellipsoid semi-axis bound `√(best * gsSqQ B i) ≤ alphaSqrtNum (c - 1 - i) / 1000`
for dual block enumeration on `[a, c)` with `c - a ≤ 16`. -/
theorem dual_ellip_a_le {k a c i : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (hai : a ≤ i) (hic : i < c) (hc : c ≤ k) (hwin : c - a ≤ 16)
    (hred : ∀ r, a + 1 ≤ r → r < c → 2 * |minorB (gramMat B) (r - 1) r (r - 1)| ≤ bD (gramMat B) r)
    (hlov : ∀ r, a + 1 ≤ r → r < c →
      (99 : Int) * bD (gramMat B) r ^ 2 - (100 : Int) * minorB (gramMat B) (r - 1) r (r - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat B) (r + 1) * bD (gramMat B) (r - 1)))
    {best : ℝ} (hbest_le : best ≤ ((gsSqQ B (c - 1) (by omega) : ℝ))⁻¹) :
    √(best * (gsSqQ B i (by omega) : ℝ)) ≤ (alphaSqrtNum (c - 1 - i) : ℝ) / 1000 := by
  have hchain : gsSqQ B i (by omega) ≤
      ((50 : ℚ) / 37) ^ (c - 1 - i) * gsSqQ B (c - 1) (by omega) :=
    gsSqQ_ratio_99_window B hdet (by omega : i ≤ c - 1) (by omega : c - 1 < k)
      (fun r hr1 hr2 => hred r (by omega) (by omega))
      (fun r hr1 hr2 => hlov r (by omega) (by omega))
  have hchainR : (gsSqQ B i (by omega) : ℝ) ≤
      ((50 : ℝ) / 37) ^ (c - 1 - i) * (gsSqQ B (c - 1) (by omega) : ℝ) := by
    have := Rat.cast_le (K := ℝ).mpr hchain
    push_cast at this
    exact this
  have hgi_pos : (0 : ℝ) < (gsSqQ B i (by omega) : ℝ) := by
    exact_mod_cast (bStar_props B hdet i (by omega)).2.1
  have hgc_pos : (0 : ℝ) < (gsSqQ B (c - 1) (by omega) : ℝ) := by
    exact_mod_cast (bStar_props B hdet (c - 1) (by omega)).2.1
  have hprod : best * (gsSqQ B i (by omega) : ℝ) ≤ ((50 : ℝ) / 37) ^ (c - 1 - i) := by
    calc best * (gsSqQ B i (by omega) : ℝ)
        ≤ (gsSqQ B (c - 1) (by omega) : ℝ)⁻¹ * (gsSqQ B i (by omega) : ℝ) :=
          mul_le_mul_of_nonneg_right hbest_le hgi_pos.le
      _ ≤ (gsSqQ B (c - 1) (by omega) : ℝ)⁻¹ *
            (((50 : ℝ) / 37) ^ (c - 1 - i) * (gsSqQ B (c - 1) (by omega) : ℝ)) :=
          mul_le_mul_of_nonneg_left hchainR (inv_nonneg.mpr hgc_pos.le)
      _ = ((50 : ℝ) / 37) ^ (c - 1 - i) := by
          field_simp [hgc_pos.ne']
  exact (Real.sqrt_le_sqrt hprod).trans (sqrt_alpha_pow_le (by omega))

end HermiteSVP.Gen
