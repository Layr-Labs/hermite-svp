import Submission.LLLBounds

namespace HermiteSVP.Gen
open scoped BigOperators

private def pick {k : Nat} (c r : Nat) (hc : c ≤ r) (hr : r < k) : Fin (c+1) → Fin k :=
  fun a => if h : a.val < c then ⟨a.val, by omega⟩ else ⟨r, hr⟩

private theorem pick_inj {k c r : Nat} (hc : c ≤ r) (hr : r < k) :
    Function.Injective (pick c r hc hr) := by
  intro a b hab
  have hh := congrArg Fin.val hab
  unfold pick at hh
  split_ifs at hh <;> apply Fin.ext <;> simp_all <;> omega

private theorem pick_has {k c r t : Nat} (hc : c ≤ r) (hr : r < k) (ht : t < c) :
    pick c r hc hr ⟨t, by omega⟩ = ⟨t, by omega⟩ := by simp [pick, ht]

private theorem pick_last {k c r : Nat} (hc : c ≤ r) (hr : r < k) :
    pick c r hc hr ⟨c, by omega⟩ = ⟨r, hr⟩ := by simp [pick]

private theorem pick_absent {k c r i : Nat} (hc : c ≤ r) (hr : r < k)
    (hi : c ≤ i) (hne : r ≠ i) (hik : i < k) :
    ∀ a, pick c r hc hr a ≠ ⟨i, hik⟩ := by
  intro a ha
  have h := congrArg Fin.val ha
  unfold pick at h
  split_ifs at h <;> simp_all <;> omega

private def cross {k m : Nat} (B C : Fin k → Fin k → Int) (f g : Fin m → Fin k) :
    Matrix (Fin m) (Fin m) Int :=
  Matrix.of fun a b => ∑ t : Fin k, B (f a) t * C (g b) t

private theorem cross_trans {k m : Nat} (B C : Fin k → Fin k → Int) (f g : Fin m → Fin k) :
    (cross B C f g).transpose = cross C B g f := by
  ext a b; simp [cross, mul_comm]

private theorem cross_absent {k m : Nat} (B C : Fin k → Fin k → Int)
    (f g : Fin m → Fin k) (i j : Fin k) (q : Int) (h : ∀ a, f a ≠ i) :
    cross (rowUpdate B i j q) C f g = cross B C f g := by
  ext a b; simp [cross, rowUpdate, h a]

private theorem cross_update {k m : Nat} (B C : Fin k → Fin k → Int)
    (f g : Fin m → Fin k) (i j : Fin k) (q : Int) (a : Fin m)
    (hf : Function.Injective f) (hfa : f a = i) :
    cross (rowUpdate B i j q) C f g =
      (cross B C f g).updateRow a ((cross B C f g) a +
        (-q) • (fun b => ∑ t : Fin k, B j t * C (g b) t)) := by
  ext u v
  by_cases hu : u = a
  · subst u
    rw [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [cross, Matrix.of_apply, rowUpdate, hfa, ite_true]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht; ring
  · have hfi : f u ≠ i := fun h => hu (hf (h.trans hfa.symm))
    simp [Matrix.updateRow_ne hu, cross, rowUpdate, hfi]

private theorem cross_pres {k m : Nat} (B C : Fin k → Fin k → Int)
    (f g : Fin m → Fin k) (i j : Fin k) (q : Int) (a b : Fin m)
    (hf : Function.Injective f) (hfa : f a = i) (hfb : f b = j) (hab : a ≠ b) :
    (cross (rowUpdate B i j q) C f g).det = (cross B C f g).det := by
  rw [cross_update B C f g i j q a hf hfa]
  have hrow : (fun v => ∑ t : Fin k, B j t * C (g v) t) = (cross B C f g) b := by
    funext v; simp [cross, hfb]
  rw [hrow, Matrix.det_updateRow_add_smul_self _ hab]

/-- Every stored lower triangular Bareiss minor updates by one rank-one row operation. -/
theorem minor_table_size_update {k : Nat} (B : Fin k → Fin k → Int)
    {i j r c : Nat} (hji : j < i) (hik : i < k) (hr : r < k) (hc : c ≤ r) (q : Int) :
    minorB (gramMat (rowUpdate B ⟨i,hik⟩ ⟨j,by omega⟩ q)) c r c =
      if r = i ∧ c ≤ j then minorB (gramMat B) c r c - q * minorB (gramMat B) c j c
      else minorB (gramMat B) c r c := by
  have hck : c < k := by omega
  let f := pick c r hc hr
  let g := pick c c le_rfl hck
  let I : Fin k := ⟨i,hik⟩
  let J : Fin k := ⟨j,by omega⟩
  let B' := rowUpdate B I J q
  have minor_cross (A : Fin k → Fin k → Int) :
      minorB (gramMat A) c r c = (cross A A f g).det := by
    simp only [minorB, show c ≤ k by omega, hr, hck, and_self, dite_true]
    rfl
  change minorB (gramMat B') c r c = _
  rw [minor_cross B', minor_cross B]
  have hgd : Function.Injective g := pick_inj le_rfl hck
  have hfd : Function.Injective f := pick_inj hc hr
  have right_pres : (cross B' B' f g).det = (cross B' B f g).det := by
    rw [← Matrix.det_transpose (cross B' B' f g), cross_trans,
        ← Matrix.det_transpose (cross B' B f g), cross_trans]
    by_cases hi : i ≤ c
    · have hgi : g ⟨i,by omega⟩ = I := by
        by_cases hit : i < c
        · exact pick_has le_rfl hck hit
        · have hie : i = c := by omega
          subst i; exact pick_last le_rfl hck
      have hgj : g ⟨j,by omega⟩ = J := pick_has le_rfl hck (by omega)
      exact cross_pres B B' g f I J q _ _ hgd hgi hgj (by intro h; have he := congrArg (fun x : Fin (c+1) => x.val) h; change i = j at he; omega)
    · rw [cross_absent B B' g f I J q (pick_absent le_rfl hck (by omega) (by omega) hik)]
  rw [right_pres]
  by_cases hi : i < c
  · have hfi : f ⟨i,by omega⟩ = I := pick_has hc hr hi
    have hfj : f ⟨j,by omega⟩ = J := pick_has hc hr (by omega)
    rw [cross_pres B B f g I J q _ _ hfd hfi hfj (by intro h; have he := congrArg (fun x : Fin (c+1) => x.val) h; change i = j at he; omega)]
    simp [show ¬c ≤ j by omega]
  · by_cases hri : r = i
    · subst r
      have hfi : f (⟨c,by omega⟩ : Fin (c+1)) = I := pick_last hc hr
      by_cases hj : j < c
      · have hfj : f ⟨j,by omega⟩ = J := pick_has hc hr hj
        rw [cross_pres B B f g I J q _ _ hfd hfi hfj (by intro h; have he := congrArg (fun x : Fin (c+1) => x.val) h; change c = j at he; omega)]
        simp [show ¬c ≤ j by omega]
      · have hcj : c ≤ j := by omega
        simp only [eq_self, true_and, if_pos hcj]
        rw [cross_update B B f g I J q _ hfd hfi, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
        have hself : (cross B B f g).updateRow ⟨c,by omega⟩ ((cross B B f g) ⟨c,by omega⟩) = cross B B f g := by
          ext u v; by_cases h : u = ⟨c,by omega⟩
          · subst u; simp
          · simp [Matrix.updateRow_ne h]
        rw [hself]
        have heq : (cross B B f g).updateRow ⟨c,by omega⟩
            (fun v => ∑ t : Fin k, B J t * B (g v) t) =
            cross B B (pick c j hcj (by omega)) g := by
          ext u v
          by_cases h : u.val < c
          · have hn : u ≠ (⟨c,by omega⟩ : Fin (c+1)) := by intro hh; have hv := congrArg (fun x : Fin (c+1) => x.val) hh; change u.val = c at hv; omega
            simp [Matrix.updateRow_ne hn, cross, f, pick, h]
          · have hu : u = (⟨c,by omega⟩ : Fin (c+1)) := by apply Fin.ext; change u.val = c; omega
            rw [hu]; simp [cross, pick, J]
        rw [heq]
        have hm : minorB (gramMat B) c j c = (cross B B (pick c j hcj (by omega)) g).det := by
          simp only [minorB, show c ≤ k by omega, show j < k by omega, hck, and_self, dite_true]
          rfl
        rw [hm]; ring
    · rw [cross_absent B B f g I J q (pick_absent hc hr (by omega) hri hik)]
      simp [hri]

end HermiteSVP.Gen
