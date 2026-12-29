import Submission.BKZPrefixPreservation
import Submission.BKZDepRankInvariant
namespace HermiteSVP.FP
open HermiteSVP.Gen
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 0

def posGso (xs : List ℚ) : List ℚ := xs.filter (fun x => x ≠ 0)

noncomputable def gsoAt {k : Nat} (B : Fin k → Fin k → Int) (j : Nat) : ℚ :=
  if h : j < k then gsSqQ B j h else 0

noncomputable def gsoList {k : Nat} (B : Fin k → Fin k → Int) : List ℚ :=
  (List.range k).map (gsoAt B)

/-- Squared volume of the first j independent pivots of a possibly
dependent ordered row family. This is stable in the presence of zero
rows and agrees with the leading Gram determinant for independent rows. -/
noncomputable def compressedPrefix {k : Nat} (B : Fin k → Fin k → Int) (j : Nat) : ℚ :=
  ((posGso (gsoList B)).take j).prod

theorem gsoAt_nonneg {k : Nat} (B : Fin k → Fin k → Int) (j : Nat) :
    0 ≤ gsoAt B j := by
  unfold gsoAt
  split <;> first | exact gsDot_self_nonneg _ | exact le_rfl

theorem gsoList_slice {k : Nat} (B : Fin k → Fin k → Int) (a b : Nat)
    (h : a+b=k) :
    gsoList B = (List.range a).map (gsoAt B) ++
      (List.range b).map (fun j => gsoAt B (a+j)) := by
  unfold gsoList
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 hj2
    simp only [List.getElem_map,List.getElem_range]
    by_cases hj : j < a
    · rw [List.getElem_append_left (by simpa using hj)]
      simp
    · rw [List.getElem_append_right (by simpa using show a ≤ j by omega)]
      simp
      congr 1; omega

theorem gsoList_pair {k : Nat} (B : Fin k → Fin k → Int) {i : Nat}
    (hi : 1 ≤ i) (hik : i < k) :
    gsoList B = (List.range (i-1)).map (gsoAt B) ++
      [gsoAt B (i-1),gsoAt B i] ++
      (List.range (k-i-1)).map (fun j => gsoAt B (i+1+j)) := by
  apply List.ext_getElem
  · simp [gsoList]; omega
  · intro j hj1 hj2
    simp only [gsoList,List.getElem_map,List.getElem_range]
    by_cases hj : j < i+1
    · rw [List.getElem_append_left (by simp; omega)]
      by_cases hj' : j < i-1
      · rw [List.getElem_append_left (by simpa using hj')]; simp
      · rw [List.getElem_append_right (by simpa using show i-1 ≤ j by omega)]
        have hh : j=i-1 ∨ j=i := by omega
        rcases hh with he|he
        · subst j; simp
        · subst j; simp [show i-(i-1)=1 by omega]
    · rw [List.getElem_append_right (by simp; omega)]
      simp
      congr 1; omega

theorem dep_swap_gso_off {k : Nat} (B : Fin k → Fin k → Int)
    {i t : Nat} (hi : 1 ≤ i) (hik : i < k) (ht : t < k)
    (ha : t ≠ i-1) (hb : t ≠ i) :
    gsSqQ (rowSwap B ⟨i-1,by omega⟩ ⟨i,hik⟩) t ht = gsSqQ B t ht := by
  let a : Fin k := ⟨i-1,by omega⟩
  let b : Fin k := ⟨i,hik⟩
  let C := rowSwap B a b
  have he : C ⟨t,ht⟩ = B ⟨t,ht⟩ := by
    funext r
    simp [C,rowSwap,Equiv.swap_apply_of_ne_of_ne (show (⟨t,ht⟩ : Fin k) ≠ a from Fin.ne_of_val_ne ha)
      (show (⟨t,ht⟩ : Fin k) ≠ b from Fin.ne_of_val_ne hb)]
  have hs : depPrefixSpan C t = depPrefixSpan B t := by
    by_cases hlt : t < i-1
    · apply depPrefixSpan_eq_of_prefix_eq
      intro j hj
      funext r
      have ha' : j ≠ a := Fin.ne_of_val_ne (by dsimp [a]; omega)
      have hb' : j ≠ b := Fin.ne_of_val_ne (by dsimp [b]; omega)
      simp [C,rowSwap,Equiv.swap_apply_of_ne_of_ne ha' hb']
    · exact dep_swap_span B a b t (by dsimp [a]; omega) (by dsimp [b]; omega)
  unfold gsSqQ
  rw [dep_bStar_same_prefix ht hs he]

theorem dep_swap_pair_product {k : Nat} (B : Fin k → Fin k → Int)
    {i : Nat} (hi : 1 ≤ i) (hik : i < k)
    (hp : ∀ l (hl : l < i), 0 < gsSqQ B l (by omega)) :
    let C := rowSwap B ⟨i-1,by omega⟩ ⟨i,hik⟩
    gsSqQ C (i-1) (by omega) * gsSqQ C i hik =
      gsSqQ B (i-1) (by omega) * gsSqQ B i hik := by
  dsimp only
  let C := rowSwap B ⟨i-1,by omega⟩ ⟨i,hik⟩
  have h := bD_rowSwap_adj_ne B hi hik (m := i+1) (by omega) (by omega)
  change bD (gramMat C) (i+1) = bD (gramMat B) (i+1) at h
  have hc := dep_bD_eq_prod_gsSqQ_all C (m := i+1) (by omega)
  have hb := dep_bD_eq_prod_gsSqQ_all B (m := i+1) (by omega)
  rw [h] at hc
  rw [hb] at hc
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc] at hc
  simp only [Fin.val_castSucc,Fin.val_last] at hc
  have he : i = (i-1)+1 := by omega
  have hsplit (E : Fin k → Fin k → Int) :
      (∏ t : Fin i, gsSqQ E t.val (by omega)) =
       (∏ t : Fin (i-1), gsSqQ E t.val (by omega)) * gsSqQ E (i-1) (by omega) := by
    have hh : (∏ t : Fin i, gsoAt E t.val) =
      (∏ t : Fin (i-1), gsoAt E t.val) * gsoAt E (i-1) := by
      conv_lhs => rw [he,Fin.prod_univ_castSucc]
      rfl
    have hi' : ∀ t : Fin i, t.val < k := fun t => by omega
    have hm' : ∀ t : Fin (i-1), t.val < k := fun t => by omega
    simpa only [gsoAt,hi',hm',show i-1<k by omega,dite_true] using hh
  have hc' := hsplit C
  have hb' := hsplit B
  rw [hc',hb'] at hc
  have hpref : (∏ t : Fin (i-1), gsSqQ C t.val (by omega)) =
      (∏ t : Fin (i-1), gsSqQ B t.val (by omega)) := by
    apply Finset.prod_congr rfl
    intro t _
    exact dep_swap_gso_off B hi hik (by omega) (by omega) (by omega)
  rw [hpref,mul_assoc,mul_assoc] at hc
  exact (mul_left_cancel₀ (Finset.prod_pos (fun (t : Fin (i-1)) _ => hp t.val (by omega))).ne' hc).symm

theorem depPrefixSpan_succ_of_zero {k : Nat} (B : Fin k → Fin k → Int)
    {i : Nat} (hi : i < k) (hz : gsSqQ B i hi = 0) :
    depPrefixSpan B (i+1) = depPrefixSpan B i := by
  apply le_antisymm _ (depPrefixSpan_mono B (by omega))
  apply Submodule.span_le.mpr
  rintro v ⟨j,hj,rfl⟩
  by_cases hj' : j.val < i
  · exact dep_row_mem B j hj'
  · have he : j = ⟨i,hi⟩ := Fin.ext (by change j.val = i; omega)
    rw [he]
    exact dep_zero_gso_mem B i hi hz

/-- If the left pivot after swapping is zero, the right pivot equals
the former positive pivot. The pair cannot lose a rank. -/
theorem dep_swap_left_zero {k : Nat} (B : Fin k → Fin k → Int)
    {i : Nat} (hi : 1 ≤ i) (hik : i < k)
    (hz : gsSqQ (rowSwap B ⟨i-1,by omega⟩ ⟨i,hik⟩) (i-1) (by omega) = 0) :
    gsSqQ (rowSwap B ⟨i-1,by omega⟩ ⟨i,hik⟩) i hik =
      gsSqQ B (i-1) (by omega) := by
  let a : Fin k := ⟨i-1,by omega⟩
  let b : Fin k := ⟨i,hik⟩
  let C := rowSwap B a b
  have hp : depPrefixSpan C (i-1) = depPrefixSpan B (i-1) := by
    apply depPrefixSpan_eq_of_prefix_eq
    intro j hj
    funext r
    have ha' : j ≠ a := Fin.ne_of_val_ne (by dsimp [a]; omega)
    have hb' : j ≠ b := Fin.ne_of_val_ne (by dsimp [b]; omega)
    simp [C,rowSwap,Equiv.swap_apply_of_ne_of_ne ha' hb']
  have hp' := depPrefixSpan_succ_of_zero C (by omega) hz
  rw [show i-1+1=i by omega,hp] at hp'
  have hrow : C b = B a := by funext r; simp [C,rowSwap]
  have he : bStar C i hik = bStar B (i-1) (by omega) := by
    symm
    apply dep_bStar_unique C i hik
    · change (fun r => (C b r : ℚ)) - _ ∈ _
      rw [hp',hrow]
      exact dep_residual_mem B (i-1) (by omega)
    · intro v hv
      exact dep_orth_span B (i-1) (by omega) v (by rwa [hp'] at hv)
  unfold gsSqQ
  rw [he]

/-- Prefix products of a pair of positive pivots do not increase when
the first decreases and the product stays fixed. A dependent pair may
instead have only one positive pivot. -/
theorem posGso_pair_prefix {a b c d : ℚ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hca : c ≤ a) (hprod : c*d = a*b)
    (hz : c=0 → d=a) :
    (posGso [c,d]).length = (posGso [a,b]).length ∧
    ∀ n : Nat, ((posGso [c,d]).take n).prod ≤ ((posGso [a,b]).take n).prod := by
  by_cases hb0 : b=0
  · subst b
    by_cases hc0 : c=0
    · subst c
      rw [hz rfl]
      simp [posGso,ha.ne']
    · have hd0 : d=0 := by
        simpa [hc0] using hprod
      subst d
      constructor
      · simp [posGso,ha.ne',hc0]
      · intro n; cases n <;> simp [posGso,ha.ne',hc0,hca]
  · have hp : 0 < a*b := mul_pos ha (lt_of_le_of_ne hb (Ne.symm hb0))
    have hc0 : c≠0 := by intro h; rw [h,zero_mul] at hprod; linarith
    have hd0 : d≠0 := by intro h; rw [h,mul_zero] at hprod; linarith
    constructor
    · simp [posGso,ha.ne',hb0,hc0,hd0]
    · intro n
      cases n with
      | zero => simp
      | succ n =>
        cases n with
        | zero => simpa [posGso,ha.ne',hb0,hc0,hd0] using hca
        | succ n => simpa [posGso,ha.ne',hb0,hc0,hd0] using hprod.le

/-- Local comparison extends to arbitrary identical lists of nonnegative
pivots preceding and following the replaced segment. -/
theorem prefix_prod_append_le (P Q X Y : List ℚ)
    (hP : ∀ x ∈ P, 0 ≤ x) (hQ : ∀ x ∈ Q, 0 ≤ x)
    (hlen : X.length=Y.length)
    (h : ∀ j : Nat, (X.take j).prod ≤ (Y.take j).prod) :
    ∀ j : Nat, ((P++X++Q).take j).prod ≤ ((P++Y++Q).take j).prod := by
  intro j
  induction P generalizing j with
  | nil =>
    simp only [List.nil_append]
    rw [List.take_append,List.take_append,hlen,List.prod_append,List.prod_append]
    apply mul_le_mul_of_nonneg_right (h j)
    exact List.prod_nonneg (fun x hx => hQ x (List.mem_of_mem_take hx))
  | cons p P ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.cons_append,List.take_succ_cons,List.prod_cons]
      exact mul_le_mul_of_nonneg_left (ih (fun x hx => hP x (by simp [hx])) j) (hP p (by simp))

theorem compressedPrefix_swap_le {k : Nat} (B : Fin k → Fin k → Int)
    {i : Nat} (hi : 1 ≤ i) (hik : i < k)
    (hp : ∀ l (hl : l < i), 0 < gsSqQ B l (by omega))
    (hf : gsSqQ B i hik + (gsMuQ B i (i-1) hik (by omega))^2 * gsSqQ B (i-1) (by omega)
      < (999/1000 : ℚ)*gsSqQ B (i-1) (by omega)) :
    ∀ j, compressedPrefix (rowSwap B ⟨i-1,by omega⟩ ⟨i,hik⟩) j ≤ compressedPrefix B j := by
  let C := rowSwap B ⟨i-1,by omega⟩ ⟨i,hik⟩
  let P := (List.range (i-1)).map (gsoAt B)
  let Q := (List.range (k-i-1)).map (fun j => gsoAt B (i+1+j))
  have hP : (List.range (i-1)).map (gsoAt C) = P := by
    apply List.map_congr_left
    intro t ht
    have ht' := List.mem_range.mp ht
    simp only [gsoAt,show t < k by omega,dite_true]
    exact dep_swap_gso_off B hi hik (by omega) (by omega) (by omega)
  have hQ : (List.range (k-i-1)).map (fun j => gsoAt C (i+1+j)) = Q := by
    apply List.map_congr_left
    intro t ht
    have ht' := List.mem_range.mp ht
    simp only [gsoAt,show i+1+t < k by omega,dite_true]
    exact dep_swap_gso_off B hi hik (by omega) (by omega) (by omega)
  have hPair := posGso_pair_prefix (a := gsoAt B (i-1)) (b := gsoAt B i)
    (c := gsoAt C (i-1)) (d := gsoAt C i)
    (by simpa [gsoAt,show i-1<k by omega] using hp (i-1) (by omega))
    (gsoAt_nonneg _ _) (gsoAt_nonneg _ _) (gsoAt_nonneg _ _)
    (by simpa [gsoAt,show i-1<k by omega,C] using dep_swap_gso_all B hi hik hp hf (i-1) (by omega))
    (by simpa [gsoAt,show i-1<k by omega,hik,C] using dep_swap_pair_product B hi hik hp)
    (by intro hz; simp only [gsoAt,show i-1<k by omega,hik,dite_true] at hz ⊢
        exact dep_swap_left_zero B hi hik hz)
  intro j
  change compressedPrefix C j ≤ compressedPrefix B j
  unfold compressedPrefix
  rw [gsoList_pair C hi hik,gsoList_pair B hi hik,hP,hQ]
  simp only [posGso,List.filter_append]
  apply prefix_prod_append_le _ _ _ _ _ _ hPair.1 hPair.2
  · intro x hx
    have hx' := (List.mem_filter.mp hx).1
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx'
    exact gsoAt_nonneg B t
  · intro x hx
    have hx' := (List.mem_filter.mp hx).1
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx'
    exact gsoAt_nonneg B (i+1+t)

#print axioms compressedPrefix_swap_le
theorem compressedPrefix_congr {k : Nat} {B C : Fin k → Fin k → Int}
    (h : ∀ t (ht : t < k), gsSqQ C t ht = gsSqQ B t ht) (j : Nat) :
    compressedPrefix C j = compressedPrefix B j := by
  have he : gsoList C = gsoList B := by
    unfold gsoList
    apply List.map_congr_left
    intro t ht
    have ht' := List.mem_range.mp ht
    simpa [gsoAt,ht'] using h t ht'
  simp [compressedPrefix,he]

theorem compressedPrefix_delete_eq {k : Nat} (B : Fin k → Fin k → Int)
    {i : Nat} (hi : i < k) (hz : B ⟨i,hi⟩ = 0) (j : Nat) :
    compressedPrefix (depDeleteRow B i) j = compressedPrefix B j := by
  let L := gsoList B
  have hL : L.length = k := by simp [L,gsoList]
  have hzi : gsoAt B i = 0 := by
    have hr : (fun r => (B ⟨i,hi⟩ r : ℚ)) - 0 ∈ depPrefixSpan B i := by
      rw [hz]; change (0 : Fin k → ℚ) - 0 ∈ depPrefixSpan B i; simp
    have he := dep_bStar_unique B i hi 0 hr (by intro v _; simp [gsDot])
    simp [gsoAt,hi,gsSqQ,← he,gsDot]
  have he : gsoList (depDeleteRow B i) = L.take i ++ L.drop (i+1) ++ [0] := by
    apply List.ext_getElem
    · simp [gsoList,hL]; omega
    · intro t ht1 ht2
      have ht : t < k := by simpa [gsoList] using ht1
      simp only [gsoList,List.getElem_map,List.getElem_range]
      by_cases hl : t+1 < k
      · rw [List.getElem_append_left (by simp [hL]; omega)]
        have h := depDelete_gso B hi hz hl
        by_cases hti : t < i
        · rw [List.getElem_append_left (by simp [hL]; omega),List.getElem_take]
          have he' : L[t] = gsoAt B t := by simp [L,gsoList]
          rw [he']
          simpa [gsoAt,ht,hti] using h
        · rw [List.getElem_append_right (by simp [hL]; omega),List.getElem_drop]
          simp only [List.length_take,hL,min_eq_left hi.le]
          have id : i+1+(t-i)=t+1 := by omega
          simp only [id]
          have he' : L[t+1] = gsoAt B (t+1) := by simp [L,gsoList]
          rw [he']
          simpa [gsoAt,ht,hl,hti] using h
      · have ht' : t=k-1 := by omega
        subst t
        rw [List.getElem_append_right (by simp [hL]; omega)]
        have he' : k-1-((L.take i ++ L.drop (i+1)).length)=0 := by simp [hL]; omega
        simp only [he',List.getElem_cons_zero]
        simpa [gsoAt,show k-1<k by omega] using depDelete_last_zero B hi hz
  have hd : L.drop i = 0 :: L.drop (i+1) := by
    rw [List.drop_eq_getElem_cons (by omega : i < L.length)]
    have he' : L[i] = gsoAt B i := by simp [L,gsoList]
    rw [he',hzi]
  have hf : posGso (gsoList (depDeleteRow B i)) = posGso L := by
    rw [he]
    conv_rhs => rw [← List.take_append_drop i L,hd]
    simp [posGso]
  simp [compressedPrefix,hf,L]

#print axioms compressedPrefix_delete_eq
theorem list_range_prod {f : Nat → ℚ} (j : Nat) :
    ((List.range j).map f).prod = ∏ t : Fin j, f t.val := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ,List.map_append,List.prod_append,ih,Fin.prod_univ_castSucc]
    simp

theorem compressedPrefix_eq_prod {k : Nat} (B : Fin k → Fin k → Int) {j : Nat}
    (hj : j ≤ k) (hp : ∀ t (ht : t < j), 0 < gsSqQ B t (by omega)) :
    compressedPrefix B j = ∏ t : Fin j, gsSqQ B t.val (by omega) := by
  have he := gsoList_slice B j (k-j) (by omega)
  have hfilter : posGso ((List.range j).map (gsoAt B)) = ((List.range j).map (gsoAt B)) := by
    apply List.filter_eq_self.mpr
    intro x h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    have ht' := List.mem_range.mp ht
    have hh := hp t ht'
    simp [gsoAt,show t<k by omega,ne_of_gt hh]
  unfold compressedPrefix
  rw [he]
  simp only [posGso,List.filter_append]
  change ((posGso ((List.range j).map (gsoAt B)) ++ _).take j).prod = _
  rw [hfilter,List.take_append_of_le_length (by simp)]
  rw [List.take_of_length_le (by simp),list_range_prod]
  apply Finset.prod_congr rfl
  intro t _
  simp [gsoAt,show t.val < k by have := t.isLt; omega]

theorem compressedPrefix_eq_bD {k : Nat} (B : Fin k → Fin k → Int) {j : Nat}
    (hj : j ≤ k) (hp : ∀ t (ht : t < j), 0 < gsSqQ B t (by omega)) :
    compressedPrefix B j = (bD (gramMat B) j : ℚ) := by
  rw [compressedPrefix_eq_prod B hj hp,dep_bD_eq_prod_gsSqQ_all B hj]

#print axioms compressedPrefix_eq_bD
end HermiteSVP.FP
