import Submission.BKZDepGSO
import Submission.BKZDependentPotential

namespace HermiteSVP.FP
open scoped BigOperators Classical
open HermiteSVP.Gen
set_option maxHeartbeats 0

theorem depPrefixSpan_eq_of_prefix_eq {k : Nat} {B C : Fin k → Fin k → Int} {n : Nat}
    (h : ∀ t : Fin k, t.val < n → B t = C t) :
    depPrefixSpan B n = depPrefixSpan C n := by
  unfold depPrefixSpan
  congr 1
  ext v
  constructor
  · rintro ⟨t,ht,he⟩
    exact ⟨t,ht,by rwa [← h t ht]⟩
  · rintro ⟨t,ht,he⟩
    exact ⟨t,ht,by rwa [h t ht]⟩

theorem dep_bStar_same_prefix {k : Nat} {B C : Fin k → Fin k → Int} {i : Nat} (hi : i < k)
    (hs : depPrefixSpan B i = depPrefixSpan C i)
    (hr : B ⟨i,hi⟩ = C ⟨i,hi⟩) :
    bStar B i hi = bStar C i hi := by
  symm
  apply dep_bStar_unique B i hi
  · rw [hs,hr]
    exact dep_residual_mem C i hi
  · intro v hv
    exact dep_orth_span C i hi v (by rwa [hs] at hv)

theorem dep_swap_span_le {k : Nat} (B : Fin k → Fin k → Int) (a b : Fin k) (t : Nat)
    (ha : a.val < t) (hb : b.val < t) :
    depPrefixSpan (rowSwap B a b) t ≤ depPrefixSpan B t := by
  apply Submodule.span_le.mpr
  rintro v ⟨j,hj,rfl⟩
  change (fun r => (B (Equiv.swap a b j) r : ℚ)) ∈ depPrefixSpan B t
  apply dep_row_mem
  by_cases hja : j = a
  · subst j; simpa using hb
  · by_cases hjb : j = b
    · subst j; simpa using ha
    · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
      exact hj

theorem dep_swap_span {k : Nat} (B : Fin k → Fin k → Int) (a b : Fin k) (t : Nat)
    (ha : a.val < t) (hb : b.val < t) :
    depPrefixSpan (rowSwap B a b) t = depPrefixSpan B t := by
  apply le_antisymm (dep_swap_span_le B a b t ha hb)
  have hh := dep_swap_span_le (rowSwap B a b) a b t ha hb
  rwa [rowSwap_invol] at hh

/-- A failing Lovasz swap cannot increase the maximum GSO length,
even in the presence of zero pivots in the unprocessed suffix. -/
theorem dep_swap_gso_all {k : Nat} (B : Fin k → Fin k → Int)
    {i : Nat} (hi : 1 ≤ i) (hik : i < k)
    (hp : ∀ l (hl : l < i), 0 < gsSqQ B l (by omega))
    (hf : gsSqQ B i hik + (gsMuQ B i (i-1) hik (by omega))^2 * gsSqQ B (i-1) (by omega)
      < (999/1000 : ℚ) * gsSqQ B (i-1) (by omega))
    (t : Nat) (ht : t < k) :
    gsSqQ (rowSwap B ⟨i-1,by omega⟩ ⟨i,hik⟩) t ht ≤
      max (gsSqQ B (i-1) (by omega)) (gsSqQ B t ht) := by
  let a : Fin k := ⟨i-1,by omega⟩
  let b : Fin k := ⟨i,hik⟩
  let C := rowSwap B a b
  have ha : a.val = i-1 := rfl
  have hb : b.val = i := rfl
  have hpref : ∀ j : Fin k, j.val < i-1 → C j = B j := by
    intro j hj
    have hja : j ≠ a := by intro h; rw [h,ha] at hj; omega
    have hjb : j ≠ b := by intro h; rw [h,hb] at hj; omega
    funext r
    simp [C,rowSwap,Equiv.swap_apply_of_ne_of_ne hja hjb]
  have hs : depPrefixSpan C (i-1) = depPrefixSpan B (i-1) := depPrefixSpan_eq_of_prefix_eq hpref
  have hCa : C a = B b := by funext r; simp [C,rowSwap]
  have hCb : C b = B a := by funext r; simp [C,rowSwap]
  change gsSqQ C t ht ≤ _
  by_cases hlow : t < i-1
  · have hs' : depPrefixSpan C t = depPrefixSpan B t :=
      depPrefixSpan_eq_of_prefix_eq (fun j hj => hpref j (by omega))
    have he := dep_bStar_same_prefix ht hs' (hpref ⟨t,ht⟩ (by simpa using hlow))
    unfold gsSqQ
    rw [he]
    exact le_max_right _ _
  by_cases hta : t = i-1
  · subst t
    have hpC : ∀ l (hl : l < i-1), 0 < gsSqQ C l (by omega) := by
      intro l hl
      have h := dep_bStar_same_prefix (B := C) (C := B) (i := l) (by omega)
        (depPrefixSpan_eq_of_prefix_eq (fun j hj => hpref j (by omega))) (hpref ⟨l,by omega⟩ (by simpa using hl))
      unfold gsSqQ
      rw [h]
      exact hp l (by omega)
    rw [dep_gsSqQ_eq_bD_div C (by omega) hpC, show i-1+1=i by omega]
    have hD0 : (0 : ℚ) < bD (gramMat B) (i-1) := by
      exact_mod_cast dep_bD_pos B (by omega) (fun l hl => hp l (by omega))
    have hDi : 0 < bD (gramMat B) i := dep_bD_pos B (by omega) hp
    have hDneq : bD (gramMat C) (i-1) = bD (gramMat B) (i-1) :=
      bD_rowSwap_adj_ne B hi hik (by omega) (by omega)
    have hfail := dep_swap_cond_to_bD B hi hik (d_num := 999) (d_den := 1000) (by decide) hp (by simpa using hf)
    norm_num at hfail
    have hsym : (gramMat B).IsSymm := Matrix.IsSymm.ext fun a b => by simp [gramMat,mul_comm]
    have hstep := bareiss_step (gramMat B) (m := i-1) (i := i) (j := i) (by omega) hik hik
      (dep_bD_pos B (by omega) (fun l hl => hp l (by omega))).ne'
    rw [show i-1+1=i by omega,minorB_diag _ hik,minorB_symm _ hsym (i-1) (i-1) i,← bD_rowSwap_adj_eq B hi hik] at hstep
    rw [← pow_two] at hstep
    change bD (gramMat B) (i-1) * bD (gramMat B) (i+1) =
      bD (gramMat B) i * bD (gramMat C) i - minorB (gramMat B) (i-1) i (i-1) ^ 2 at hstep
    have hle : bD (gramMat C) i ≤ bD (gramMat B) i := by
      by_contra hn
      have hh : bD (gramMat B) i < bD (gramMat C) i := by omega
      have hm := mul_lt_mul_of_pos_left hh hDi
      rw [← pow_two] at hm
      nlinarith [sq_nonneg (bD (gramMat B) i)]
    rw [hDneq]
    have hratio : gsSqQ B (i-1) (by omega) = (bD (gramMat B) i : ℚ) / bD (gramMat B) (i-1) := by
      rw [dep_gsSqQ_eq_bD_div B (by omega) (fun l hl => hp l (by omega)),show i-1+1=i by omega]
    rw [hratio]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hle) hD0.le).trans (le_max_left _ _)
  by_cases htb : t = i
  · subst t
    have hres := dep_residual_mem B (i-1) (by omega)
    have hr : (fun r => (C ⟨i,hik⟩ r : ℚ)) - bStar B (i-1) (by omega) ∈ depPrefixSpan C i := by
      apply depPrefixSpan_mono C (show i-1 ≤ i by omega)
      rw [hs]
      change (fun r => (C b r : ℚ)) - _ ∈ _
      rw [hCb]
      exact hres
    exact (dep_gso_min C i hik _ hr).trans (le_max_left _ _)
  · have hlt : i < t := by omega
    have ht1 : a.val < t := by omega
    have ht2 : b.val < t := by omega
    have hs' : depPrefixSpan C t = depPrefixSpan B t := dep_swap_span B a b t ht1 ht2
    have hta' : (⟨t,ht⟩ : Fin k) ≠ a := by intro hh; have := congrArg Fin.val hh; simp [a] at this; omega
    have htb' : (⟨t,ht⟩ : Fin k) ≠ b := by intro hh; have := congrArg Fin.val hh; simp [b] at this; omega
    have he := dep_bStar_same_prefix ht hs' (show C ⟨t,ht⟩ = B ⟨t,ht⟩ by
      funext r; simp [C,rowSwap,Equiv.swap_apply_of_ne_of_ne hta' htb'])
    unfold gsSqQ; rw [he]
    exact le_max_right _ _

#print axioms dep_swap_gso_all
end HermiteSVP.FP
