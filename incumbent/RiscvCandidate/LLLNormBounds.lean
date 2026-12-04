import RiscvCandidate.LLLBridge

/-!
Bounds on rows and scaled Gram-Schmidt coefficients from bounded positive
Gram determinants. The orthogonal decomposition supplies both the upper
bound for a size-reduced row and the bound on each individual coefficient.
-/

namespace HermiteSVP.RiscvCandidate

open Hex.Internal

noncomputable def gsoCoeff {n m : Nat} (b : Hex.Matrix Int n m) (i j : Fin n) : Rat :=
  Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs b) i j

noncomputable def gsoNorm {n m : Nat} (b : Hex.Matrix Int n m) (j : Fin n) : Rat :=
  ((Hex.GramSchmidt.Int.basis b).row j).normSq

theorem gsoNorm_nonneg {n m : Nat} (b : Hex.Matrix Int n m) (j : Fin n) :
    0 ≤ gsoNorm b j := by
  rw [gsoNorm, _root_.Vector.normSq, HexMatrixTheory.dotProduct_eq]
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem row_norm_decomposition {n m : Nat} (b : Hex.Matrix Int n m) (i : Fin n) :
    (((b.row i).normSq : Int) : Rat) =
      ∑ j : Fin n, gsoCoeff b i j ^ 2 * gsoNorm b j := by
  rw [← Hex.GramSchmidt.Int.normSq_map_intCast,
    Hex.GramSchmidt.Int.row_reconstruction,
    Hex.GramSchmidt.normSq_vecMul_of_orthogonal]
  · rw [Fin.foldl_eq_finRange_foldl, Fin.sum_univ_def, List.sum_eq_foldl,
      List.foldl_map]
    simp only [gsoCoeff, gsoNorm, Hex.GramSchmidt.entry, Hex.Matrix.row, pow_two]
  · intro a c hac
    exact Hex.GramSchmidt.Int.basis_orthogonal b a.val c.val a.isLt c.isLt
      (fun h => hac (Fin.ext h))

theorem stored_gram_positive {n m : Nat} (s : LLLState n m)
    (valid : s.Valid) (independent : s.b.independent) (j : Fin (n + 1)) :
    0 < s.d.get j := by
  rw [valid.d_eq]
  rcases Nat.eq_zero_or_pos j.val with hz | hp
  · simp [hz, Hex.GramSchmidt.Int.gramDet_zero]
  · exact Hex.GramSchmidt.Int.gramDet_pos s.b independent j.val
      (Nat.le_of_lt_succ j.isLt) hp

theorem gsoNorm_stored_ratio {n m : Nat} (s : LLLState n m)
    (valid : s.Valid) (independent : s.b.independent) (j : Fin n) :
    gsoNorm s.b j =
      (s.d.get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Rat) /
        (s.d.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Rat) := by
  rw [gsoNorm, Hex.GramSchmidt.Int.basis_normSq s.b independent j.val j.isLt,
    valid.d_eq, valid.d_eq]

theorem gsoNorm_bounds {n m : Nat} (s : LLLState n m)
    (valid : s.Valid) (independent : s.b.independent) (D : Nat)
    (bound : ∀ j, s.d.get j ≤ D) (j : Fin n) :
    (1 : Rat) / D ≤ gsoNorm s.b j ∧ gsoNorm s.b j ≤ D := by
  let lo : Fin (n + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  let hi : Fin (n + 1) := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  have hlo : (1 : Rat) ≤ s.d.get lo := by
    exact_mod_cast stored_gram_positive s valid independent lo
  have hhi : (1 : Rat) ≤ s.d.get hi := by
    exact_mod_cast stored_gram_positive s valid independent hi
  have hhiD : (s.d.get hi : Rat) ≤ D := by exact_mod_cast bound hi
  have hloD : (s.d.get lo : Rat) ≤ D := by exact_mod_cast bound lo
  rw [gsoNorm_stored_ratio s valid independent]
  change (1 : Rat) / D ≤ (s.d.get hi : Rat) / s.d.get lo ∧
    (s.d.get hi : Rat) / s.d.get lo ≤ D
  constructor
  · exact div_le_div₀ (by linarith) hhi (by linarith) hloD
  · exact (div_le_self (by linarith) hlo).trans hhiD

theorem gso_term_le_row_norm {n m : Nat} (b : Hex.Matrix Int n m) (i j : Fin n) :
    gsoCoeff b i j ^ 2 * gsoNorm b j ≤ (((b.row i).normSq : Int) : Rat) := by
  rw [row_norm_decomposition]
  exact Finset.single_le_sum
    (fun a _ => mul_nonneg (sq_nonneg _) (gsoNorm_nonneg b a)) (Finset.mem_univ j)

theorem fully_reduced_row_norm_of_gsoCap {n m : Nat} (s : LLLState n m)
    (cap : Nat) (bounded : ∀ j : Fin n, gsoNorm s.b j ≤ cap) (k : Fin n)
    (reduced : ∀ j : Fin n, j.val < k.val →
      4 * gsoCoeff s.b k j * gsoCoeff s.b k j ≤ 1) :
    ((s.b.row k).normSq : Int) ≤ (n : Int) * cap := by
  have hcoeff : ∀ j : Fin n, gsoCoeff s.b k j ^ 2 ≤ 1 := by
    intro j
    rcases lt_trichotomy j.val k.val with hj | hj | hj
    · have h := reduced j hj
      nlinarith [sq_nonneg (gsoCoeff s.b k j)]
    · have same : j = k := Fin.ext hj
      subst j
      have h := Hex.GramSchmidt.Int.coeffs_diag s.b k.val k.isLt
      change gsoCoeff s.b k k = 1 at h
      rw [h]
      norm_num
    · have h := Hex.GramSchmidt.Int.coeffs_upper s.b k.val j.val k.isLt j.isLt hj
      change gsoCoeff s.b k j = 0 at h
      rw [h]
      norm_num
  have sum : (((s.b.row k).normSq : Int) : Rat) ≤ (n : Rat) * cap := by
    rw [row_norm_decomposition]
    calc
      _ ≤ ∑ _j : Fin n, (cap : Rat) := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [one_mul] using
          mul_le_mul (hcoeff j) (bounded j) (gsoNorm_nonneg s.b j) (by norm_num)
      _ = (n : Rat) * cap := by simp
  exact_mod_cast sum

/-- In a size-reduced row the diagonal coefficient is one and the
strictly earlier coefficients have magnitude at most one half. -/
theorem fully_reduced_row_norm_quarter {n m : Nat} (s : LLLState n m)
    (cap : Nat) (bounded : ∀ j : Fin n, gsoNorm s.b j ≤ cap) (k : Fin n)
    (reduced : ∀ j : Fin n, j.val < k.val →
      4 * gsoCoeff s.b k j * gsoCoeff s.b k j ≤ 1) :
    4 * (s.b.row k).normSq ≤ ((n : Int) + 3) * cap := by
  have pointwise (j : Fin n) :
      4 * (gsoCoeff s.b k j ^ 2 * gsoNorm s.b j) ≤
        (cap : Rat) + if j = k then 3 * cap else 0 := by
    rcases lt_trichotomy j.val k.val with earlier | equal | later
    · have unequal : j ≠ k := fun h => (Nat.ne_of_lt earlier) (congrArg Fin.val h)
      have factor : 4 * gsoCoeff s.b k j ^ 2 ≤ 1 := by
        simpa [pow_two, mul_assoc] using reduced j earlier
      have product := mul_le_mul factor (bounded j) (gsoNorm_nonneg s.b j) (by norm_num : (0:Rat)≤1)
      simpa [if_neg unequal, mul_assoc] using product
    · have same : j = k := Fin.ext equal
      subst j
      have h := Hex.GramSchmidt.Int.coeffs_diag s.b k.val k.isLt
      change gsoCoeff s.b k k = 1 at h
      rw [h,if_pos rfl]
      simp only [one_pow,one_mul]
      push_cast
      linarith [bounded k]
    · have unequal : j ≠ k := fun h => (Nat.ne_of_gt later) (congrArg Fin.val h)
      have h := Hex.GramSchmidt.Int.coeffs_upper s.b k.val j.val k.isLt j.isLt later
      change gsoCoeff s.b k j = 0 at h
      simp [h,unequal]
  have rat : 4 * (((s.b.row k).normSq : Int) : Rat) ≤ ((n : Rat)+3) * cap := by
    rw [row_norm_decomposition,Finset.mul_sum]
    refine (Finset.sum_le_sum (fun j _ => pointwise j)).trans_eq ?_
    rw [Finset.sum_add_distrib]
    simp
    ring
  exact_mod_cast rat

theorem fully_reduced_row_norm_le {n m : Nat} (s : LLLState n m)
    (valid : s.Valid) (independent : s.b.independent) (D : Nat)
    (bound : ∀ j, s.d.get j ≤ D) (k : Fin n)
    (reduced : ∀ j : Fin n, j.val < k.val →
      4 * gsoCoeff s.b k j * gsoCoeff s.b k j ≤ 1) :
    ((s.b.row k).normSq : Int) ≤ (n : Int) * D := by
  exact fully_reduced_row_norm_of_gsoCap s D
    (fun j => (gsoNorm_bounds s valid independent D bound j).2) k reduced

theorem scaled_coeff_sq_le {n m : Nat} (s : LLLState n m)
    (valid : s.Valid) (independent : s.b.independent) (D : Nat)
    (bound : ∀ j, s.d.get j ≤ D) (i j : Fin n) (hji : j.val < i.val)
    (R : Rat) (rowBound : (((s.b.row i).normSq : Int) : Rat) ≤ R) :
    (((s.ν.getRow i).get j : Int) : Rat) ^ 2 ≤ (D : Rat) ^ 3 * R := by
  have hDpos : (0 : Rat) < D := by
    have h := stored_gram_positive s valid independent ⟨0, by omega⟩
    have hd := bound ⟨0, by omega⟩
    exact_mod_cast lt_of_lt_of_le h hd
  have hg := (gsoNorm_bounds s valid independent D bound j).1
  have hunit : (1 : Rat) ≤ (D : Rat) * gsoNorm s.b j := by
    have h := (div_le_iff₀ hDpos).mp hg
    simpa only [mul_comm] using h
  have hterm := (gso_term_le_row_norm s.b i j).trans rowBound
  have hmu : gsoCoeff s.b i j ^ 2 ≤ (D : Rat) * R := by
    calc
      _ = gsoCoeff s.b i j ^ 2 * 1 := by ring
      _ ≤ gsoCoeff s.b i j ^ 2 * ((D : Rat) * gsoNorm s.b j) :=
        mul_le_mul_of_nonneg_left hunit (sq_nonneg _)
      _ = (D : Rat) * (gsoCoeff s.b i j ^ 2 * gsoNorm s.b j) := by ring
      _ ≤ (D : Rat) * R := mul_le_mul_of_nonneg_left hterm (le_of_lt hDpos)
  have hν := HexLLLTheory.lllState_ν_eq_coeffs s valid i.val j.val i.isLt j.isLt hji
  change (((s.ν.getRow i).get j : Int) : Rat) =
    (s.d.get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Rat) * gsoCoeff s.b i j at hν
  have hd : (s.d.get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Rat) ≤ D := by
    exact_mod_cast bound ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  calc
    _ = (s.d.get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Rat) ^ 2 *
        gsoCoeff s.b i j ^ 2 := by rw [hν]; ring
    _ ≤ (D : Rat) ^ 2 * ((D : Rat) * R) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hd 2) hmu
        (sq_nonneg _) (sq_nonneg _)
    _ = (D : Rat) ^ 3 * R := by ring

end HermiteSVP.RiscvCandidate
