import Submission.BKZCutRows
import Submission.BKZDepSwapGSO
import Submission.BKZDepPotentialAll

namespace HermiteSVP.FP
open HermiteSVP.Gen
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 0

/-- All prefix lattices except the prefix cut between the swapped rows
are unchanged by an adjacent swap. -/
theorem cutRows_swap_adj_ne {k : Nat} (B : Fin k → Fin k → Int)
    {i n : Nat} (hi : 1 ≤ i) (hik : i < k) (hne : n ≠ i) :
    SameRowLat (cutRows (rowSwap B ⟨i-1,by omega⟩ ⟨i,hik⟩) n) (cutRows B n) := by
  by_cases hn : i < n
  · exact cutRows_swap B (by change i-1 < n; omega) (by exact hn)
  · have he : cutRows (rowSwap B ⟨i-1,by omega⟩ ⟨i,hik⟩) n = cutRows B n := by
      funext a r
      by_cases ha : a.val < n
      · have h1 : a ≠ (⟨i-1,by omega⟩ : Fin k) := Fin.ne_of_val_ne (by change a.val ≠ i-1; omega)
        have h2 : a ≠ (⟨i,hik⟩ : Fin k) := Fin.ne_of_val_ne (by change a.val ≠ i; omega)
        simp [cutRows,rowSwap,ha,Equiv.swap_apply_of_ne_of_ne h1 h2]
      · simp [cutRows,ha]
    rw [he]; exact sameRowLat_refl _

/-- The deletion of a genuinely zero row preserves each integer prefix
lattice containing that row, with the index shifted down by one.
This is needed for the rank-dependent block boundary invariant. -/
theorem cutRows_delete_prefix {k : Nat} (B : Fin (k+1) → Fin (k+1) → Int)
    {i n : Nat} (hi : i < k+1) (hin : i ≤ n) (hn : n ≤ k)
    (hz : B ⟨i,hi⟩ = 0) :
    SameRowLat (cutRows (depDeleteRow B i) n) (cutRows B (n+1)) := by
  constructor
  · intro j
    by_cases hjn : j.val < n+1
    · by_cases hji : j.val = i
      · have he : j = ⟨i,hi⟩ := Fin.ext hji
        refine ⟨fun _ => 0, fun r => ?_⟩
        simp [cutRows,hjn,he,hz]
      · by_cases hjlt : j.val < i
        · have hjk : j.val < n := by omega
          have hno : ¬(i ≤ j.val ∧ j.val+1 < k+1) := by omega
          refine ⟨fun t => if t=j then 1 else 0, fun r => ?_⟩
          simp [cutRows,depDeleteRow,hjn,hjk,hno,show ¬i ≤ j.val by omega]
        · let j' : Fin (k+1) := ⟨j.val-1,by omega⟩
          have hyes : i ≤ j'.val ∧ j'.val+1 < k+1 := by dsimp [j']; omega
          have hjk : j'.val < n := by dsimp [j']; omega
          have he : (⟨j'.val+1,hyes.2⟩ : Fin (k+1)) = j := by apply Fin.ext; dsimp [j']; omega
          refine ⟨fun t => if t=j' then 1 else 0, fun r => ?_⟩
          have hs : ∑ t : Fin (k+1), (if t=j' then 1 else 0) * cutRows (depDeleteRow B i) n t r = cutRows (depDeleteRow B i) n j' r := by simp
          rw [hs]
          simp only [cutRows,if_pos hjn,if_pos hjk,depDeleteRow,dif_pos hyes,he]
    · exact ⟨fun _ => 0,fun r => by simp [cutRows,hjn]⟩
  · intro j
    by_cases hjk : j.val < n
    · by_cases hj : i ≤ j.val ∧ j.val+1 < k+1
      · refine ⟨fun t => if t=⟨j.val+1,hj.2⟩ then 1 else 0, fun r => ?_⟩
        simp [cutRows,depDeleteRow,hjk,hj.1,show j.val < k by omega,show j.val ≤ n by omega]
      · refine ⟨fun t => if t=j then 1 else 0, fun r => ?_⟩
        have hno : ¬i ≤ j.val := by omega
        simp [cutRows,depDeleteRow,hjk,hno,show j.val ≤ n by omega]
    · exact ⟨fun _ => 0,fun r => by simp [cutRows,hjk]⟩

/-- A failing Lovasz swap decreases every ordinary prefix Gram
determinant (including zero determinants). -/
theorem dep_swap_prefix_det_le {k : Nat} (B : Fin k → Fin k → Int)
    {i : Nat} (hi : 1 ≤ i) (hik : i < k)
    (hp : ∀ l (hl : l < i), 0 < gsSqQ B l (by omega))
    (hf : gsSqQ B i hik + (gsMuQ B i (i-1) hik (by omega))^2 * gsSqQ B (i-1) (by omega)
      < (999/1000 : ℚ) * gsSqQ B (i-1) (by omega))
    (n : Nat) (hn : n ≤ k) :
    bD (gramMat (rowSwap B ⟨i-1,by omega⟩ ⟨i,hik⟩)) n ≤ bD (gramMat B) n := by
  by_cases he : n = i
  · subst n
    have hDi := dep_bD_pos B (by omega) hp
    have hfail := dep_swap_cond_to_bD B hi hik (d_num := 999) (d_den := 1000) (by decide) hp (by simpa using hf)
    norm_num at hfail
    have hsym : (gramMat B).IsSymm := Matrix.IsSymm.ext fun a b => by simp [gramMat,mul_comm]
    have hstep := bareiss_step (gramMat B) (m := i-1) (i := i) (j := i) (by omega) hik hik
      (dep_bD_pos B (by omega) (fun l hl => hp l (by omega))).ne'
    rw [show i-1+1=i by omega,minorB_diag _ hik,minorB_symm _ hsym (i-1) (i-1) i,← bD_rowSwap_adj_eq B hi hik] at hstep
    rw [← pow_two] at hstep
    by_contra hnot
    have hm := mul_lt_mul_of_pos_left (lt_of_not_ge hnot) hDi
    rw [← pow_two] at hm
    nlinarith [sq_nonneg (bD (gramMat B) i)]
  · rw [bD_rowSwap_adj_ne B hi hik hn he]

#print axioms cutRows_swap_adj_ne
#print axioms cutRows_delete_prefix
#print axioms dep_swap_prefix_det_le
end HermiteSVP.FP
