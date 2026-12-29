import Submission.BKZInsertProjection
namespace HermiteSVP.FP
open scoped BigOperators Classical
open HermiteSVP.Gen
set_option maxHeartbeats 0

/-- Rational form of the triangle inequality, proved by pairwise
Cauchy-Schwarz, with no square-root approximations. -/
theorem combination_sq_bound {k : Nat} (B : Fin k → Fin k → Int)
    (x : Fin k → Int) (M : ℚ) (hM : 0 ≤ M)
    (hB : ∀ i : Fin k, rowSqQ B i.val i.isLt ≤ M^2) :
    ∑ r : Fin k, (∑ i : Fin k, (x i : ℚ)*(B i r : ℚ))^2 ≤
      (∑ i : Fin k, |(x i : ℚ)|)^2 * M^2 := by
  let v : Fin k → Fin k → ℚ := fun i r => (B i r : ℚ)
  have hdot : ∀ i j, |gsDot (v i) (v j)| ≤ M^2 := by
    intro i j
    have hc := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin k)))
      (f := v i) (g := v j)
    have he (t : Fin k) : ∑ r : Fin k, v t r ^ 2 = rowSqQ B t.val t.isLt := by
      rw [rowSqQ_eq_sum]
    have hcs : (gsDot (v i) (v j))^2 ≤ rowSqQ B i.val i.isLt * rowSqQ B j.val j.isLt := by
      simpa only [gsDot,← pow_two,he] using hc
    have hp : rowSqQ B i.val i.isLt * rowSqQ B j.val j.isLt ≤ M^2 * M^2 := by
      apply mul_le_mul (hB i) (hB j) _ (sq_nonneg _)
      rw [rowSqQ_eq_sum]; positivity
    have hh : |gsDot (v i) (v j)|^2 ≤ (M^2)^2 := by
      rw [sq_abs,pow_two (M^2)]; exact hcs.trans hp
    nlinarith [abs_nonneg (gsDot (v i) (v j)),sq_nonneg M]
  have he : ∑ r : Fin k, (∑ i : Fin k, (x i : ℚ)*(B i r : ℚ))^2 =
     gsDot (∑ i : Fin k, (x i : ℚ) • v i) (∑ i : Fin k, (x i : ℚ) • v i) := by
    simp [gsDot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,pow_two]
  rw [he,gsDot_sum_left']
  calc
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, |(x i : ℚ)| * |(x j : ℚ)| * M^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [gsDot_comm,gsDot_sum_left']
      apply Finset.sum_le_sum
      intro j _
      rw [gsDot_smul_left',gsDot_comm,gsDot_smul_left']
      calc
        _ ≤ |(x j : ℚ) * ((x i : ℚ) * gsDot (v i) (v j))| := le_abs_self _
        _ = |(x i : ℚ)| * |(x j : ℚ)| * |gsDot (v i) (v j)| := by
          rw [abs_mul,abs_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hdot i j) (by positivity)
    _ = _ := by
      simp only [← Finset.sum_mul,← Finset.mul_sum,pow_two]

theorem blockCoeff_l1 {k a q : Nat} (x : Nat → Int) (haq : a+q ≤ k) :
    ∑ i : Fin k, |(blockCoeff a q x i : ℚ)| = ∑ t ∈ Finset.range q, |(x t : ℚ)| := by
  let T := Finset.univ.filter (fun i : Fin k => a ≤ i.val ∧ i.val < a+q)
  have h : (∑ i : Fin k, |(blockCoeff a q x i : ℚ)|) =
      ∑ i ∈ T, |(blockCoeff a q x i : ℚ)| := by
    symm; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    have hn' : ¬(a ≤ i.val ∧ i.val < a+q) := fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)
    simp [blockCoeff,hn']
  rw [h]; symm
  by_cases hk : k=0
  · subst k; simp [show q=0 by omega,T]
  let i0 : Fin k := ⟨0,by omega⟩
  refine Finset.sum_nbij (fun t : Nat => if ht : t < q then (⟨a+t,by omega⟩ : Fin k) else i0) ?_ ?_ ?_ ?_
  · intro t ht; have h := Finset.mem_range.mp ht
    simp [T,h,show a+t < a+q by omega]
  · intro t ht u hu h
    simp only [Finset.mem_range.mp ht,Finset.mem_range.mp hu,dite_true,Fin.mk.injEq] at h
    omega
  · intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    refine ⟨i.val-a,Finset.mem_range.mpr (by omega),?_⟩
    simp only [show i.val-a < q by omega,dite_true]
    apply Fin.ext; simp; omega
  · intro t ht
    have hh := Finset.mem_range.mp ht
    simp [hh,blockCoeff,show a ≤ a+t ∧ a+t < a+q by omega]

theorem insertBasis_row_bound {k a q : Nat} (B : Fin k → Fin k → Int)
    (x : Nat → Int) (haq : a+q ≤ k) (ha : a < k+1)
    (hB : ∀ i (hi : i < k), rowSqQ B i hi ≤ fpParams32.S1^2)
    (hx : ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ (2 : ℚ)^16) :
    ∀ r (hr : r < k+1), rowSqQ
      (padRows (insertBasis B ⟨a,ha⟩ (blockCoeff a q x))) r hr ≤ fpParamsBKZ.S1^2 := by
  let C := padRows (insertBasis B ⟨a,ha⟩ (blockCoeff a q x))
  intro r hr
  by_cases he : (⟨r,hr⟩ : Fin (k+1)) = ⟨a,ha⟩
  · have hh : r=a := congrArg Fin.val he
    subst r
    rw [rowSqQ_eq_sum,inserted_row,Fin.sum_univ_castSucc]
    simp only [padBasis,padRows,extendRows,Fin.val_castSucc,Fin.isLt,dite_true,Int.cast_sum,Int.cast_mul]
    have hlast : ∑ i : Fin k, blockCoeff a q x i * padBasis B i.castSucc (Fin.last k) = 0 := by
      simp [padBasis,padRows,extendRows]
    have hlast' : (∑ i : Fin k, (blockCoeff a q x i : ℚ) * (padBasis B i.castSucc (Fin.last k) : ℚ)) = 0 := by exact_mod_cast hlast
    simp only [Fin.val_last,lt_self_iff_false,dite_false,Int.cast_zero,mul_zero,Finset.sum_const_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
    have h := combination_sq_bound B (blockCoeff a q x) fpParams32.S1 (by linarith [fpParams32.hS1_ge]) (fun i => hB i.val i.isLt)
    rw [blockCoeff_l1 x haq] at h
    apply h.trans
    have hnon : 0 ≤ ∑ t ∈ Finset.range q, |(x t : ℚ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hs := pow_le_pow_left₀ hnon hx 2
    have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg fpParams32.S1)
    exact hh.trans (by norm_num [fpParams32,fpParamsBKZ,FPParams.S1])
  · obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq he
    rw [rowSqQ_eq_sum,← hi,inserted_old_row,← rowSqQ_eq_sum]
    change rowSqQ (padBasis B) i.val (by omega) ≤ fpParamsBKZ.S1^2
    rw [rowSqQ_pad_prefix B _ (fun _ => rfl) i.val i.isLt]
    exact (hB i.val i.isLt).trans (by norm_num [fpParams32,fpParamsBKZ,FPParams.S1])

#print axioms combination_sq_bound
#print axioms blockCoeff_l1
#print axioms insertBasis_row_bound
end HermiteSVP.FP
