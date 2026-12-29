import Submission.BKZDependentMath

/-! Dependent-basis Gram determinant bridge. Adapted from LLLMathGen2
(Apache-2.0): only positive earlier Gram-Schmidt pivots are required.
The last pivot is allowed to be zero. -/
namespace HermiteSVP.FP
open HermiteSVP.Gen
open scoped BigOperators Classical
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem dep_borderSub_det_gs {k : Nat} (B : Fin k → Fin k → Int)
    {m i j : Nat} (hm : m ≤ k) (hi : i < k) (hj : j < k) (hmi : m ≤ i) (hmj : m ≤ j)
    (hp : ∀ l (hl : l < m), 0 < gsSqQ B l (by omega)) :
    (minorB (gramMat B) m i j : ℚ) =
      (∏ l : Fin m, gsSqQ B l.val (by omega)) *
        gsDot (fun r => (B ⟨i, hi⟩ r : ℚ) -
                ∑ l : Fin m, gsMuQ B i l.val hi (by omega) * bStar B l.val (by omega) r)
              (fun r => (B ⟨j, hj⟩ r : ℚ) -
                ∑ l : Fin m, gsMuQ B j l.val hj (by omega) * bStar B l.val (by omega) r) := by
  simp only [minorB, hm, hi, hj, and_self, dite_true]
  -- Factor borderSub = L * M^T where L (rows) and R (cols) express rows in orthogonal bStar[0..m-1] + remainder
  let idxR : Fin (m + 1) → Fin k := fun a => if h : a.val < m then ⟨a.val, by omega⟩ else ⟨i, hi⟩
  let idxC : Fin (m + 1) → Fin k := fun b => if h : b.val < m then ⟨b.val, by omega⟩ else ⟨j, hj⟩
  let pi : Fin k → ℚ := fun r => (B ⟨i, hi⟩ r : ℚ) -
    ∑ l : Fin m, gsMuQ B i l.val hi (by omega) * bStar B l.val (by omega) r
  let pj : Fin k → ℚ := fun r => (B ⟨j, hj⟩ r : ℚ) -
    ∑ l : Fin m, gsMuQ B j l.val hj (by omega) * bStar B l.val (by omega) r
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := Matrix.of fun a c =>
    if a.val = c.val then 1
    else if c.val < m then
      if ha : a.val < m then
        if c.val < a.val then gsMuQ B a.val c.val (by omega) (by omega) else 0
      else gsMuQ B i c.val hi (by omega)
    else 0
  let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := Matrix.of fun b c =>
    if b.val = c.val then 1
    else if c.val < m then
      if hb : b.val < m then
        if c.val < b.val then gsMuQ B b.val c.val (by omega) (by omega) else 0
      else gsMuQ B j c.val hj (by omega)
    else 0
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := Matrix.of fun a b =>
    if a.val = b.val then
      if ha : a.val < m then gsSqQ B a.val (by omega) else gsDot pi pj
    else 0
  have hpi_orth : ∀ l : Fin m, gsDot pi (bStar B l.val (by omega)) = 0 := by
    intro l
    rw [gsDot_sub_left, gsDot_sum_left, Finset.sum_eq_single l]
    · rw [gsDot_smul_left, gsMuQ]
      have hne := (hp l.val l.isLt).ne'
      simp only [gsSqQ] at hne
      rw [div_mul_cancel₀ _ hne, sub_self]
    · intro t _ hne; rw [gsDot_smul_left]
      have htv : t.val ≠ l.val := fun h => hne (Fin.ext h)
      by_cases hlt : t.val < l.val
      · rw [gsDot_comm, dep_orth B l.val (by omega) (fun u hu => hp u (by omega)) t.val hlt, mul_zero]
      · rw [dep_orth B t.val (by omega) (fun u hu => hp u (by omega)) l.val (by omega), mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hpj_orth : ∀ l : Fin m, gsDot (bStar B l.val (by omega)) pj = 0 := by
    intro l; rw [gsDot_comm, gsDot_sub_left, gsDot_sum_left, Finset.sum_eq_single l]
    · rw [gsDot_smul_left, gsMuQ]
      have hne := (hp l.val l.isLt).ne'
      simp only [gsSqQ] at hne
      rw [div_mul_cancel₀ _ hne, sub_self]
    · intro t _ hne; rw [gsDot_smul_left]
      have htv : t.val ≠ l.val := fun h => hne (Fin.ext h)
      by_cases hlt : t.val < l.val
      · rw [gsDot_comm, dep_orth B l.val (by omega) (fun u hu => hp u (by omega)) t.val hlt, mul_zero]
      · rw [dep_orth B t.val (by omega) (fun u hu => hp u (by omega)) l.val (by omega), mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let uvec : Fin (m + 1) → Fin k → ℚ := fun c =>
    if hc : c.val < m then bStar B c.val (by omega) else pi
  let vvec : Fin (m + 1) → Fin k → ℚ := fun c =>
    if hc : c.val < m then bStar B c.val (by omega) else pj
  have hLrow : ∀ a r, (B (idxR a) r : ℚ) = ∑ c : Fin (m + 1), L a c * uvec c r := by
    intro a r
    by_cases ha : a.val < m
    · simp only [idxR, ha, dite_true]
      rw [row_eq_bStar_sum B (by omega) r]
      have hsplit : ∑ c : Fin (m + 1), L a c * uvec c r =
          L a a * uvec a r + ∑ c ∈ Finset.univ.erase a, L a c * uvec c r :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
      rw [hsplit]
      have hdiag : L a a * uvec a r = bStar B a.val (by omega) r := by
        simp [L, uvec, ha]
      rw [hdiag]; congr 1
      have hf : ∑ c ∈ Finset.univ.erase a, L a c * uvec c r =
          ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) => c.val < a.val),
            gsMuQ B a.val c.val (by omega) (by omega) * bStar B c.val (by omega) r := by
        symm
        calc _ = ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) => c.val < a.val), L a c * uvec c r :=
              Finset.sum_congr rfl fun c hc => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
                have hne : a.val ≠ c.val := by omega
                have hcm : c.val < m := by omega
                simp only [L, uvec, Matrix.of_apply, hne, ite_false, hcm, ite_true, dif_pos ha, hc, dif_pos hcm]
          _ = _ := Finset.sum_subset (fun c hc => Finset.mem_erase.mpr
                ⟨fun he => by subst he; simp at hc, Finset.mem_univ c⟩) fun c hc1 hc2 => by
              have hne : a.val ≠ c.val := fun h => (Finset.mem_erase.mp hc1).1 (Fin.ext h.symm)
              have hnotlt : ¬(c.val < a.val) := fun h => hc2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
              by_cases hcm : c.val < m
              · simp only [L, Matrix.of_apply, hne, ite_false, hcm, ite_true, dif_pos ha, hnotlt, zero_mul]
              · simp only [L, Matrix.of_apply, hne, ite_false, hcm, zero_mul]
      rw [hf]
      refine Finset.sum_nbij (fun l : Fin a.val => (⟨l.val, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
      · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩
      · intro a1 _ a2 _ h; exact Fin.ext (congrArg (fun z : Fin (m + 1) => z.val) h)
      · intro c hc
        have hlt : c.val < a.val := (Finset.mem_filter.mp hc).2
        exact ⟨⟨c.val, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro l _; rfl
    · have ha_eq : a.val = m := by omega
      simp only [idxR, ha, dite_false]
      have hsplit : ∑ c : Fin (m + 1), L a c * uvec c r =
          L a a * uvec a r + ∑ c ∈ Finset.univ.erase a, L a c * uvec c r :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
      rw [hsplit]
      have hdiag : L a a * uvec a r = pi r := by simp [L, uvec, ha]
      rw [hdiag]
      have hsum : ∑ c ∈ Finset.univ.erase a, L a c * uvec c r =
          ∑ l : Fin m, gsMuQ B i l.val hi (by omega) * bStar B l.val (by omega) r := by
        symm
        refine Finset.sum_nbij (fun l : Fin m => (⟨l.val, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
        · intro l _; exact Finset.mem_erase.mpr ⟨fun h => by
            have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
        · intro a1 _ a2 _ h; exact Fin.ext (congrArg (fun z : Fin (m + 1) => z.val) h)
        · intro c hc
          have hne : c.val ≠ m := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext (by omega))
          exact ⟨⟨c.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
        · intro l _
          have hne : a.val ≠ l.val := by omega
          simp [L, uvec, ha, hne, l.isLt]
      rw [hsum]; simp only [pi]; ring
  have hRrow : ∀ b r, (B (idxC b) r : ℚ) = ∑ c : Fin (m + 1), R b c * vvec c r := by
    intro b r
    by_cases hb : b.val < m
    · simp only [idxC, hb, dite_true]
      rw [row_eq_bStar_sum B (by omega) r]
      have hsplit : ∑ c : Fin (m + 1), R b c * vvec c r =
          R b b * vvec b r + ∑ c ∈ Finset.univ.erase b, R b c * vvec c r :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ b)).symm
      rw [hsplit]
      have hdiag : R b b * vvec b r = bStar B b.val (by omega) r := by simp [R, vvec, hb]
      rw [hdiag]; congr 1
      have hf : ∑ c ∈ Finset.univ.erase b, R b c * vvec c r =
          ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) => c.val < b.val),
            gsMuQ B b.val c.val (by omega) (by omega) * bStar B c.val (by omega) r := by
        symm
        calc _ = ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) => c.val < b.val), R b c * vvec c r :=
              Finset.sum_congr rfl fun c hc => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
                have hne : b.val ≠ c.val := by omega
                have hcm : c.val < m := by omega
                simp only [R, vvec, Matrix.of_apply, hne, ite_false, hcm, ite_true, dif_pos hb, hc, dif_pos hcm]
          _ = _ := Finset.sum_subset (fun c hc => Finset.mem_erase.mpr
                ⟨fun he => by subst he; simp at hc, Finset.mem_univ c⟩) fun c hc1 hc2 => by
              have hne : b.val ≠ c.val := fun h => (Finset.mem_erase.mp hc1).1 (Fin.ext h.symm)
              have hnotlt : ¬(c.val < b.val) := fun h => hc2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
              by_cases hcm : c.val < m
              · simp only [R, Matrix.of_apply, hne, ite_false, hcm, ite_true, dif_pos hb, hnotlt, zero_mul]
              · simp only [R, Matrix.of_apply, hne, ite_false, hcm, zero_mul]
      rw [hf]
      refine Finset.sum_nbij (fun l : Fin b.val => (⟨l.val, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
      · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩
      · intro a1 _ a2 _ h; exact Fin.ext (congrArg (fun z : Fin (m + 1) => z.val) h)
      · intro c hc
        have hlt : c.val < b.val := (Finset.mem_filter.mp hc).2
        exact ⟨⟨c.val, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
      · intro l _; rfl
    · simp only [idxC, hb, dite_false]
      have hsplit : ∑ c : Fin (m + 1), R b c * vvec c r =
          R b b * vvec b r + ∑ c ∈ Finset.univ.erase b, R b c * vvec c r :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ b)).symm
      rw [hsplit]
      have hdiag : R b b * vvec b r = pj r := by simp [R, vvec, hb]
      rw [hdiag]
      have hsum : ∑ c ∈ Finset.univ.erase b, R b c * vvec c r =
          ∑ l : Fin m, gsMuQ B j l.val hj (by omega) * bStar B l.val (by omega) r := by
        symm
        refine Finset.sum_nbij (fun l : Fin m => (⟨l.val, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
        · intro l _; exact Finset.mem_erase.mpr ⟨fun h => by
            have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
        · intro a1 _ a2 _ h; exact Fin.ext (congrArg (fun z : Fin (m + 1) => z.val) h)
        · intro c hc
          have hne : c.val ≠ m := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext (by omega))
          exact ⟨⟨c.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
        · intro l _
          have hne : b.val ≠ l.val := by omega
          simp [R, vvec, hb, hne, l.isLt]
      rw [hsum]; simp only [pj]; ring
  have hfac : (Matrix.of fun a b : Fin (m + 1) =>
      ((borderSub (gramMat B) m i j hm hi hj a b) : ℚ)) = L * D * R.transpose := by
    ext a b
    have hD_dot : ∀ c d : Fin (m + 1), gsDot (uvec c) (vvec d) = D c d := by
      intro c d
      by_cases hcd : c.val = d.val
      · have he : c = d := Fin.ext hcd; subst he
        by_cases hcm : c.val < m
        · simp [uvec, vvec, D, hcm, gsSqQ]
        · simp [uvec, vvec, D, hcm]
      · simp only [D, Matrix.of_apply, hcd, ite_false]
        by_cases hcm : c.val < m <;> by_cases hdm : d.val < m
        · simp only [uvec, vvec, hcm, hdm, dite_true]
          by_cases hlt : c.val < d.val
          · rw [gsDot_comm]; exact dep_orth B d.val (by omega) (fun u hu => hp u (by omega)) c.val hlt
          · exact dep_orth B c.val (by omega) (fun u hu => hp u (by omega)) d.val (by omega)
        · simp only [uvec, vvec, hcm, hdm, dite_true, dite_false]
          exact hpj_orth ⟨c.val, hcm⟩
        · simp only [uvec, vvec, hcm, hdm, dite_true, dite_false]
          exact hpi_orth ⟨d.val, hdm⟩
        · omega
    simp only [borderSub, Matrix.of_apply, gramMat, Int.cast_sum, Int.cast_mul,
      Matrix.mul_apply, Matrix.transpose_apply]
    change gsDot (fun r => (B (idxR a) r : ℚ)) (fun r => (B (idxC b) r : ℚ)) = _
    simp_rw [hLrow a, hRrow b]
    rw [gsDot_sum_left]
    calc ∑ c : Fin (m + 1), gsDot (fun r => L a c * uvec c r) (fun r => ∑ d : Fin (m + 1), R b d * vvec d r)
        = ∑ c : Fin (m + 1), ∑ d : Fin (m + 1), L a c * D c d * R b d := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [gsDot_smul_left, gsDot_comm, gsDot_sum_left, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [gsDot_smul_left, gsDot_comm, hD_dot c d]; ring
      _ = ∑ d : Fin (m + 1), (∑ c : Fin (m + 1), L a c * D c d) * R b d := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d _ => (Finset.sum_mul ..).symm
  have hL_tri : L.transpose.BlockTriangular id := fun a b hab => by
    have hlt : b.val < a.val := hab
    simp only [Matrix.transpose_apply, L, Matrix.of_apply, show b.val ≠ a.val by omega, ite_false]
    split_ifs <;> first | rfl | omega
  have hR_tri : R.transpose.BlockTriangular id := fun a b hab => by
    have hlt : b.val < a.val := hab
    simp only [Matrix.transpose_apply, R, Matrix.of_apply, show b.val ≠ a.val by omega, ite_false]
    split_ifs <;> first | rfl | omega
  have hLdet : L.det = 1 := by
    rw [← Matrix.det_transpose L, Matrix.det_of_upperTriangular hL_tri]
    exact Finset.prod_eq_one fun a _ => by simp [Matrix.transpose_apply, L]
  have hRdet : R.det = 1 := by
    rw [← Matrix.det_transpose R, Matrix.det_of_upperTriangular hR_tri]
    exact Finset.prod_eq_one fun a _ => by simp [Matrix.transpose_apply, R]
  have hDdet : D.det = (∏ l : Fin m, gsSqQ B l.val (by omega)) * gsDot pi pj := by
    have hD_eq : D = Matrix.diagonal (fun a : Fin (m + 1) =>
        if ha : a.val < m then gsSqQ B a.val (by omega) else gsDot pi pj) := by
      ext a b; by_cases h : a = b <;> simp [D, Matrix.diagonal, h, Fin.ext_iff]
    rw [hD_eq, Matrix.det_diagonal, Fin.prod_univ_castSucc]
    simp
  have hcast : ((borderSub (gramMat B) m i j hm hi hj).det : ℚ) =
      (Matrix.of fun a b : Fin (m + 1) => ((borderSub (gramMat B) m i j hm hi hj a b) : ℚ)).det := by
    rw [Int.cast_det]; congr 1
  rw [hcast, hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hLdet, hRdet, hDdet]
  ring

theorem dep_bD_eq_prod_gsSqQ {k : Nat} (B : Fin k → Fin k → Int)
    {m : Nat} (hm : m ≤ k)
    (hp : ∀ l (hl : l + 1 < m), 0 < gsSqQ B l (by omega)) :
    (bD (gramMat B) m : ℚ) = ∏ l : Fin m, gsSqQ B l.val (by omega) := by
  cases m with
  | zero => simp [bD]
  | succ m' =>
    have h1 := dep_borderSub_det_gs B (m := m') (i := m') (j := m') (by omega) (by omega) (by omega) le_rfl le_rfl (fun l hl => hp l (by omega))
    rw [minorB_diag (gramMat B) (by omega)] at h1
    have hpi : (fun r => (B ⟨m', by omega⟩ r : ℚ) -
        ∑ l : Fin m', gsMuQ B m' l.val (by omega) (by omega) * bStar B l.val (by omega) r) =
        bStar B m' (by omega) := by
      funext r; rw [bStar]; rfl
    rw [hpi] at h1
    rw [h1, Fin.prod_univ_castSucc]
    rfl

theorem dep_minorB_eq_bD_mul_gsMuQ {k : Nat} (B : Fin k → Fin k → Int)
    {t j : Nat} (hj : j < k) (ht : t < k) (hjt : j ≤ t)
    (hp : ∀ l (hl : l ≤ j), 0 < gsSqQ B l (by omega)) :
    (minorB (gramMat B) j t j : ℚ) = (bD (gramMat B) (j + 1) : ℚ) * gsMuQ B t j ht hj := by
  have h1 := dep_borderSub_det_gs B (m := j) (i := t) (j := j) (by omega) ht hj hjt le_rfl (fun l hl => hp l (by omega))
  have hpj : (fun r => (B ⟨j, hj⟩ r : ℚ) -
      ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * bStar B l.val (by omega) r) =
      bStar B j hj := by funext r; rw [bStar]; rfl
  rw [hpj] at h1
  have hdot : gsDot (fun r => (B ⟨t, ht⟩ r : ℚ) -
      ∑ l : Fin j, gsMuQ B t l.val ht (by omega) * bStar B l.val (by omega) r)
      (bStar B j hj) = gsDot (fun r => (B ⟨t, ht⟩ r : ℚ)) (bStar B j hj) := by
    rw [gsDot_sub_left, gsDot_sum_left]
    have hz : ∑ l : Fin j, gsDot (fun r => gsMuQ B t l.val ht (by omega) * bStar B l.val (by omega) r)
        (bStar B j hj) = 0 := Finset.sum_eq_zero fun l _ => by
      rw [gsDot_smul_left, gsDot_comm, dep_orth B j hj (fun u hu => hp u (by omega)) l.val l.isLt, mul_zero]
    rw [hz, sub_zero]
  rw [hdot] at h1
  rw [h1, dep_bD_eq_prod_gsSqQ B (by omega) (fun l hl => hp l (by omega)), Fin.prod_univ_castSucc]
  have hne : gsSqQ B j hj ≠ 0 := (hp j le_rfl).ne'
  simp only [Fin.val_castSucc, Fin.val_last]
  have hprod_ne : (∏ l : Fin j, gsSqQ B l.val (by omega)) ≠ 0 :=
    (Finset.prod_pos fun l _ => (hp l.val (by omega))).ne'
  simp only [gsMuQ, gsSqQ] at hne ⊢
  rw [mul_assoc, mul_div_cancel₀ _ hne]

theorem dep_gsSqQ_eq_bD_div {k : Nat} (B : Fin k → Fin k → Int)
    {j : Nat} (hj : j < k)
    (hp : ∀ l (hl : l < j), 0 < gsSqQ B l (by omega)) :
    gsSqQ B j hj = (bD (gramMat B) (j + 1) : ℚ) / (bD (gramMat B) j : ℚ) := by
  have hprod_ne : (∏ l : Fin j, gsSqQ B l.val (by omega)) ≠ 0 :=
    (Finset.prod_pos fun l _ => (hp l.val (by omega))).ne'
  rw [dep_bD_eq_prod_gsSqQ B (m := j + 1) (by omega) (fun l hl => hp l (by omega)),
      dep_bD_eq_prod_gsSqQ B (m := j) (by omega) (fun l hl => hp l (by omega)), Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [mul_div_cancel_left₀ _ hprod_ne]

theorem dep_swap_cond_to_bD {k : Nat} (B : Fin k → Fin k → Int)
    {i d_num d_den : Nat} (hi : 1 ≤ i) (hik : i < k) (hden : 0 < d_den)
    (hp : ∀ l (hl : l < i), 0 < gsSqQ B l (by omega))
    (hlt : gsSqQ B i hik + (gsMuQ B i (i - 1) hik (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
      ((d_num : ℚ) / (d_den : ℚ)) * gsSqQ B (i - 1) (by omega)) :
    (d_den : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1)) <
      (d_num : Int) * bD (gramMat B) i ^ 2 -
        (d_den : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2 := by
  have hd_i : (0 : ℚ) < bD (gramMat B) i := by
    rw [dep_bD_eq_prod_gsSqQ B (by omega) (fun l hl => hp l (by omega))]
    exact Finset.prod_pos fun l _ => hp l.val (by omega)
  have hd_im1 : (0 : ℚ) < bD (gramMat B) (i - 1) := by
    rw [dep_bD_eq_prod_gsSqQ B (by omega) (fun l hl => hp l (by omega))]
    exact Finset.prod_pos fun l _ => hp l.val (by omega)
  have hdenQ : (0 : ℚ) < (d_den : ℚ) := by exact_mod_cast hden
  have hgs_i : gsSqQ B i hik = (bD (gramMat B) (i + 1) : ℚ) / (bD (gramMat B) i : ℚ) :=
    dep_gsSqQ_eq_bD_div B hik hp
  have hgs_im1 : gsSqQ B (i - 1) (by omega) = (bD (gramMat B) i : ℚ) / (bD (gramMat B) (i - 1) : ℚ) := by
    have h := dep_gsSqQ_eq_bD_div B (j := i - 1) (by omega) (fun l hl => hp l (by omega))
    rwa [show i - 1 + 1 = i by omega] at h
  have hmu_eq : gsMuQ B i (i - 1) hik (by omega) =
      (minorB (gramMat B) (i - 1) i (i - 1) : ℚ) / (bD (gramMat B) i : ℚ) := by
    have h := dep_minorB_eq_bD_mul_gsMuQ B (t := i) (j := i - 1) (by omega) hik (by omega) (fun l hl => hp l (by omega))
    rw [show i - 1 + 1 = i by omega] at h
    exact (eq_div_iff hd_i.ne').mpr (by linarith)
  rw [hgs_i, hgs_im1, hmu_eq] at hlt
  have hpos_mul : (0 : ℚ) < (d_den : ℚ) * (bD (gramMat B) i : ℚ) * (bD (gramMat B) (i - 1) : ℚ) := by positivity
  have hmul := mul_lt_mul_of_pos_right hlt hpos_mul
  have hL : ((bD (gramMat B) (i + 1) : ℚ) / (bD (gramMat B) i : ℚ) +
      ((minorB (gramMat B) (i - 1) i (i - 1) : ℚ) / (bD (gramMat B) i : ℚ)) ^ 2 *
        ((bD (gramMat B) i : ℚ) / (bD (gramMat B) (i - 1) : ℚ))) *
      ((d_den : ℚ) * (bD (gramMat B) i : ℚ) * (bD (gramMat B) (i - 1) : ℚ)) =
      (d_den : ℚ) * ((bD (gramMat B) (i + 1) : ℚ) * (bD (gramMat B) (i - 1) : ℚ)) +
        (d_den : ℚ) * (minorB (gramMat B) (i - 1) i (i - 1) : ℚ) ^ 2 := by
    field_simp [hd_i.ne', hd_im1.ne', hdenQ.ne']
  have hR : ((d_num : ℚ) / (d_den : ℚ)) * ((bD (gramMat B) i : ℚ) / (bD (gramMat B) (i - 1) : ℚ)) *
      ((d_den : ℚ) * (bD (gramMat B) i : ℚ) * (bD (gramMat B) (i - 1) : ℚ)) =
      (d_num : ℚ) * (bD (gramMat B) i : ℚ) ^ 2 := by
    field_simp [hd_i.ne', hd_im1.ne', hdenQ.ne']
  rw [hL, hR] at hmul
  have hQ : ((d_den : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1)) : ℚ) <
      ((d_num : Int) * bD (gramMat B) i ^ 2 - (d_den : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2 : ℚ) := by
    push_cast; linarith
  exact_mod_cast hQ

/-- Positive prefix Gram determinants remain positive without assuming full rank. -/
theorem dep_bD_pos {k : Nat} (B : Fin k → Fin k → Int) {m : Nat}
    (hm : m ≤ k) (hp : ∀ l (hl : l < m), 0 < gsSqQ B l (by omega)) :
    0 < bD (gramMat B) m := by
  have h : (0 : ℚ) < bD (gramMat B) m := by
    rw [dep_bD_eq_prod_gsSqQ B hm (fun l hl => hp l (by omega))]
    exact Finset.prod_pos fun l _ => hp l.val l.isLt
  exact_mod_cast h

/-- Modify the ordinary LLL potential so a zero minor contributes one rather
than annihilating the product. Doubling each positive minor also accounts
for swaps that change a positive minor to zero. -/
def depFactor (z : Int) : Int := max 1 (2 * z)

def depPhi {k : Nat} (B : Fin k → Fin k → Int) : Int :=
  ∏ m ∈ Finset.Ico 1 k, depFactor (bD (gramMat B) m)

theorem depFactor_pos (z : Int) : 0 < depFactor z :=
  lt_of_lt_of_le (by decide : (0 : Int) < 1) (le_max_left _ _)

theorem depPhi_pos {k : Nat} (B : Fin k → Fin k → Int) :
    0 < depPhi B := Finset.prod_pos fun m _ => depFactor_pos _

theorem depFactor_contraction {x y : Int} (hx : 0 < x)
    (h : 1000*y < 999*x) :
    1000*depFactor y ≤ 999*depFactor x := by
  have hx1 : 1 ≤ x := by omega
  have hx' : depFactor x = 2*x := max_eq_right (by omega)
  rw [hx']
  by_cases hy : 0 < y
  · have hy' : depFactor y = 2*y := max_eq_right (by omega)
    rw [hy']; omega
  · have hy' : depFactor y = 1 := max_eq_left (by omega)
    rw [hy']; omega

/-- Size reduction preserves the dependent potential, even if the matrix
has a zero determinant. -/
theorem depPhi_rowUpdate {k : Nat} (B : Fin k → Fin k → Int) {i j : Nat}
    (hji : j < i) (hik : i < k) (q : Int) :
    depPhi (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q) = depPhi B := by
  unfold depPhi
  apply Finset.prod_congr rfl
  intro m hm
  rw [bD_rowUpdate_eq B hji hik q (by have := (Finset.mem_Ico.mp hm).2; omega)]

/-- A failing Lovasz swap contracts the potential, including at the first
dependent row. No global independence assumption is needed. -/
theorem depPhi_swap {k : Nat} (B : Fin k → Fin k → Int) {i : Nat}
    (hi : 1 ≤ i) (hik : i < k)
    (hp : ∀ l (hl : l < i), 0 < gsSqQ B l (by omega))
    (hfail : gsSqQ B i hik + (gsMuQ B i (i-1) hik (by omega))^2 *
        gsSqQ B (i-1) (by omega) < (999/1000 : ℚ)*gsSqQ B (i-1) (by omega)) :
    1000 * depPhi (rowSwap B ⟨i-1, by omega⟩ ⟨i, hik⟩) ≤ 999 * depPhi B := by
  let G := gramMat B
  let B' := rowSwap B ⟨i-1, by omega⟩ ⟨i, hik⟩
  have hd_i : 0 < bD G i := dep_bD_pos B (by omega) hp
  have hd_prev : 0 < bD G (i-1) := dep_bD_pos B (by omega) (fun l hl => hp l (by omega))
  have hs : G.IsSymm := Matrix.IsSymm.ext fun a b => by simp [G, gramMat, mul_comm]
  have hstep := bareiss_step G (m := i-1) (i := i) (j := i) (by omega) hik hik hd_prev.ne'
  rw [show i-1+1=i by omega, minorB_diag G hik, minorB_symm G hs (i-1) (i-1) i] at hstep
  have hbare := dep_swap_cond_to_bD B (d_num := 999) (d_den := 1000) hi hik (by decide) hp (by norm_num; exact hfail)
  have hc : 1000 * bD (gramMat B') i < 999 * bD G i := by
    change 1000 * bD (gramMat B') i < 999 * bD (gramMat B) i
    rw [bD_rowSwap_adj_eq B hi hik]
    change 1000 * minorB G (i-1) i i < 999 * bD G i
    change (1000 : Int) * (bD G (i+1) * bD G (i-1)) <
        999 * bD G i ^ 2 - 1000 * minorB G (i-1) i (i-1)^2 at hbare
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h hd_i.le
    nlinarith
  have hf := depFactor_contraction hd_i hc
  have hmem : i ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨hi,hik⟩
  have hrest : ∏ m ∈ (Finset.Ico 1 k).erase i, depFactor (bD (gramMat B') m) =
      ∏ m ∈ (Finset.Ico 1 k).erase i, depFactor (bD G m) := by
    apply Finset.prod_congr rfl
    intro m hm
    have ⟨hne, hm'⟩ := Finset.mem_erase.mp hm
    rw [bD_rowSwap_adj_ne B hi hik (by have := (Finset.mem_Ico.mp hm').2; omega) hne]
  have hrest_pos : 0 < ∏ m ∈ (Finset.Ico 1 k).erase i, depFactor (bD G m) :=
    Finset.prod_pos fun m _ => depFactor_pos _
  change 1000 * depPhi B' ≤ 999 * depPhi B
  unfold depPhi
  rw [← Finset.mul_prod_erase _ _ hmem, hrest, ← Finset.mul_prod_erase _ _ hmem]
  dsimp only [G] at hf ⊢
  nlinarith [mul_le_mul_of_nonneg_right hf hrest_pos.le]

/-- Initial potential bound with one padded/extra row, assuming all leading
minors satisfy the indicated Hadamard bound. The factor of two per minor
costs at most 24 extra bits over the full-rank potential. -/
theorem depPhi_le_pow {k : Nat} (B : Fin k → Fin k → Int) (b : Nat)
    (h : ∀ m ∈ Finset.Ico 1 k, bD (gramMat B) m ≤ (2 : Int)^(b*m)) :
    depPhi B ≤ (2 : Int) ^ (∑ m ∈ Finset.Ico 1 k, (b*m+1)) := by
  unfold depPhi
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀
  · intro m hm; exact (depFactor_pos _).le
  · intro m hm
    unfold depFactor
    apply max_le
    · exact one_le_pow₀ (by decide)
    · rw [pow_succ]
      linarith [h m hm]

/-- The actual fixed-point comparison used by the cloned loop
(998/1000, with 1/1000 rounding slack) contracts the dependent potential. -/
theorem depPhi_failed_comparison {k : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {i P : Nat} {alpha : ℚ}
    (inv : DepCholeskyInv B MU D i P alpha) (hi1 : 1 ≤ i) (hi : i < k)
    {R_i MU_im1 : Int}
    (hmu : |gsMuQ B i (i-1) hi (by omega)| ≤ 501/1000)
    (hR : |(R_i : ℚ)/(2 : ℚ)^P-gsSqQ B i hi| ≤
      (71/100 : ℚ)*((8 : ℚ)^i/(2 : ℚ)^P)*gsSqQ B (i-1) (by omega))
    (hM : |(MU_im1 : ℚ)/(2 : ℚ)^P-gsMuQ B i (i-1) hi (by omega)| ≤
      4*((8 : ℚ)^(i-1)/(2 : ℚ)^P))
    (halpha : (998 : ℚ)/1000-1/1000-(501/1000 : ℚ)^2 ≥ 1/alpha)
    (hfail : 1000*(R_i+((MU_im1*MU_im1)/(2 : Int)^P*D (i-1))/(2 : Int)^P) < 998*D (i-1)) :
    1000 * depPhi (rowSwap B ⟨i-1, by omega⟩ ⟨i, hi⟩) ≤ 999 * depPhi B := by
  apply depPhi_swap B hi1 hi inv.hpos
  have hh := (dep_lovasz_sound inv hi1 hi hmu hR hM
    (by decide : (0 : Int) < 1000) (by decide : (998 : Int) ≤ 1000) halpha).1 hfail
  norm_num at hh ⊢
  exact hh

#print axioms dep_bD_eq_prod_gsSqQ
#print axioms dep_swap_cond_to_bD
#print axioms depPhi_pos
#print axioms depPhi_rowUpdate
#print axioms depPhi_swap
#print axioms depPhi_le_pow
#print axioms depPhi_failed_comparison
end HermiteSVP.FP
