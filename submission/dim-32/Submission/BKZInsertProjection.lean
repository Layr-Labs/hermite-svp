import Submission.BKZInsertDeficiency
import Submission.BKZBlockQuality
import Submission.BKZInsertBounds

namespace HermiteSVP.FP
open scoped BigOperators Classical
open HermiteSVP.Gen
set_option maxHeartbeats 0

noncomputable def gsCombinationCoeff {k : Nat} (B : Fin k → Fin k → Int)
    (x : Fin k → Int) (j : Fin k) : ℚ :=
  (x j : ℚ) + ∑ t ∈ Finset.Ioi j, (x t : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt

theorem gsCombination_expand {k : Nat} (B : Fin k → Fin k → Int)
    (x : Fin k → Int) (r : Fin k) :
    ∑ i : Fin k, (x i : ℚ) * (B i r : ℚ) =
      ∑ j : Fin k, gsCombinationCoeff B x j * bStar B j.val j.isLt r := by
  let y := gsCombinationCoeff B x
  have hvec : ∀ r : Fin k, ∑ i : Fin k, (x i : ℚ) * (B i r : ℚ) =
      ∑ j : Fin k, y j * bStar B j.val j.isLt r := by
    intro r
    calc ∑ i : Fin k, (x i : ℚ) * (B i r : ℚ)
        = ∑ i : Fin k, (x i : ℚ) * (bStar B i.val i.isLt r +
            ∑ l : Fin i.val, gsMuQ B i.val l.val i.isLt (by omega) * bStar B l.val (by omega) r) :=
          Finset.sum_congr rfl fun i _ => by rw [← row_eq_bStar_sum B i.isLt r]
      _ = (∑ i : Fin k, (x i : ℚ) * bStar B i.val i.isLt r) +
          ∑ i : Fin k, ∑ j : Fin k,
            if j < i then (x i : ℚ) * gsMuQ B i.val j.val i.isLt j.isLt * bStar B j.val j.isLt r else 0 := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          have hf : ∑ j : Fin k, (if j < i then (x i : ℚ) * gsMuQ B i.val j.val i.isLt j.isLt *
              bStar B j.val j.isLt r else 0) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i),
                (x i : ℚ) * gsMuQ B i.val j.val i.isLt j.isLt * bStar B j.val j.isLt r := by
            calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i),
                    (if j < i then (x i : ℚ) * gsMuQ B i.val j.val i.isLt j.isLt *
                      bStar B j.val j.isLt r else 0) :=
                  (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                    have hnot : ¬(j < i) := fun hlt => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
                    rw [if_neg hnot]).symm
              _ = _ := Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_filter.mp hj).2]
          rw [hf]
          refine Finset.sum_nbij (fun l : Fin i.val => (⟨l.val, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
          · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩
          · intro a1 _ a2 _ h; exact Fin.ext (congrArg (fun z : Fin k => z.val) h)
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
          · intro l _; ring
      _ = (∑ j : Fin k, (x j : ℚ) * bStar B j.val j.isLt r) +
          ∑ j : Fin k, (∑ t ∈ Finset.Ioi j, (x t : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt) *
            bStar B j.val j.isLt r := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          symm
          calc _ = ∑ t ∈ Finset.univ.filter (fun t : Fin k => j < t),
                  (x t : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt * bStar B j.val j.isLt r := by
                congr 1; ext t; simp [Finset.mem_Ioi]
            _ = ∑ t ∈ Finset.univ.filter (fun t : Fin k => j < t),
                  (if j < t then (x t : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt *
                    bStar B j.val j.isLt r else 0) :=
                Finset.sum_congr rfl fun t ht => by
                  rw [if_pos (Finset.mem_filter.mp ht).2]
            _ = _ := Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => by
                have hnot : ¬(j < t) := fun hlt => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩)
                rw [if_neg hnot]
      _ = ∑ j : Fin k, y j * bStar B j.val j.isLt r := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by simp only [y,gsCombinationCoeff]; ring
  exact hvec r

theorem gsDot_sum_left' {k : Nat} {ι : Type*} (s : Finset ι)
    (f : ι → Fin k → ℚ) (w : Fin k → ℚ) :
    gsDot (∑ i ∈ s, f i) w = ∑ i ∈ s, gsDot (f i) w := by
  convert gsDot_sum_left s f w using 1
  congr 1
  funext r
  simp [Finset.sum_apply]

theorem gsDot_smul_left' {k : Nat} (c : ℚ) (u v : Fin k → ℚ) :
    gsDot (c • u) v = c * gsDot u v := gsDot_smul_left c u v

noncomputable def gsTail {k : Nat} (B : Fin k → Fin k → Int)
    (x : Fin k → Int) (a : Nat) : Fin k → ℚ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin k => a ≤ j.val),
    gsCombinationCoeff B x j • bStar B j.val j.isLt

theorem gsTail_residual {k : Nat} (B : Fin k → Fin k → Int)
    (x : Fin k → Int) (a : Nat) :
    (fun r => ∑ i : Fin k, (x i : ℚ) * (B i r : ℚ)) - gsTail B x a ∈ depPrefixSpan B a := by
  have he : (fun r => ∑ i : Fin k, (x i : ℚ) * (B i r : ℚ)) =
      ∑ j : Fin k, gsCombinationCoeff B x j • bStar B j.val j.isLt := by
    funext r
    simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,gsCombination_expand]
  rw [he,gsTail,← Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ) (p := fun j : Fin k => a ≤ j.val)
    (f := fun j => gsCombinationCoeff B x j • bStar B j.val j.isLt),add_sub_cancel_left]
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  exact depPrefixSpan_mono B (by have := (Finset.mem_filter.mp hj).2; omega)
    (dep_bStar_mem B j.val j.isLt)

theorem gsTail_orth {k : Nat} (B : Fin k → Fin k → Int)
    (x : Fin k → Int) (a : Nat) (v : Fin k → ℚ) (hv : v ∈ depPrefixSpan B a) :
    gsDot v (gsTail B x a) = 0 := by
  rw [gsDot_comm,gsTail,gsDot_sum_left']
  apply Finset.sum_eq_zero
  intro j hj
  have ha := (Finset.mem_filter.mp hj).2
  rw [gsDot_smul_left',gsDot_comm,dep_orth_span B j.val j.isLt v (depPrefixSpan_mono B ha hv),mul_zero]

theorem gsTail_norm {k : Nat} (B : Fin k → Fin k → Int)
    (x : Fin k → Int) (a : Nat) :
    gsDot (gsTail B x a) (gsTail B x a) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => a ≤ j.val),
        gsSqQ B j.val j.isLt * (gsCombinationCoeff B x j)^2 := by
  unfold gsTail
  rw [gsDot_sum_left']
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [gsDot_comm,gsDot_sum_left',Finset.sum_eq_single j]
  · rw [gsDot_smul_left',gsDot_comm,gsDot_smul_left',gsSqQ]; ring
  · intro t _ hne
    rw [gsDot_smul_left',gsDot_comm,gsDot_smul_left']
    have htv : t.val ≠ j.val := fun h => hne (Fin.ext h)
    by_cases hlt : t.val < j.val
    · rw [dep_orth_all B j.val j.isLt t.val hlt,mul_zero,mul_zero]
    · rw [gsDot_comm,dep_orth_all B t.val t.isLt j.val (by omega),mul_zero,mul_zero]
  · exact fun hn => False.elim (hn hj)

def blockCoeff {k : Nat} (a q : Nat) (x : Nat → Int) (j : Fin k) : Int :=
  if a ≤ j.val ∧ j.val < a+q then x (j.val-a) else 0

theorem blockCoeff_gs {k a q : Nat} (B : Fin k → Fin k → Int)
    (x : Nat → Int) (haq : a+q ≤ k) (r : Nat) (hr : r < q) :
    gsCombinationCoeff B (blockCoeff a q x) ⟨a+r,by omega⟩ =
      (x r : ℚ) + ∑ t ∈ Finset.Ico (r+1) q,
        if ht : t < q then (x t : ℚ)*gsMuQ B (a+t) (a+r) (by omega) (by omega) else 0 := by
  unfold gsCombinationCoeff
  simp only [blockCoeff,show a ≤ a+r ∧ a+r < a+q by omega,if_true,Nat.add_sub_cancel_left]
  congr 1
  let j : Fin k := ⟨a+r,by omega⟩
  let f : Fin k → ℚ := fun t => (blockCoeff a q x t : ℚ)*gsMuQ B t.val j.val t.isLt j.isLt
  change (∑ t ∈ Finset.Ioi j, f t) = _
  let T := (Finset.Ioi j).filter (fun t => t.val < a+q)
  have he : (∑ t ∈ Finset.Ioi j, f t) = ∑ t ∈ T, f t := by
    symm; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t ht hn
    have hh : ¬ t.val < a+q := fun h => hn (Finset.mem_filter.mpr ⟨ht,h⟩)
    simp [f,blockCoeff,hh]
  rw [he]
  symm
  refine Finset.sum_nbij (fun t : Nat => if ht : t < q then (⟨a+t,by omega⟩ : Fin k) else j)
    ?_ ?_ ?_ ?_
  · intro t ht
    have hh := Finset.mem_Ico.mp ht
    simp [T,j,hh.2,Fin.lt_def,show r < t by omega,show a+t < a+q by omega]
  · intro t ht u hu h
    have ht' := (Finset.mem_Ico.mp ht).2
    have hu' := (Finset.mem_Ico.mp hu).2
    simp only [ht',hu',dite_true,Fin.mk.injEq] at h
    omega
  · intro t ht
    have hh := Finset.mem_filter.mp ht
    have hjt := Finset.mem_Ioi.mp hh.1
    change a+r < t.val at hjt
    refine ⟨t.val-a,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    simp only [show t.val-a < q by omega,dite_true]
    apply Fin.ext; simp; omega
  · intro t ht
    have hh := Finset.mem_Ico.mp ht
    simp [hh.2,f,j,blockCoeff,show a ≤ a+t ∧ a+t < a+q by omega]

theorem blockCoeff_gs_zero {k a q : Nat} (B : Fin k → Fin k → Int)
    (x : Nat → Int) (j : Fin k) (hj : a+q ≤ j.val) :
    gsCombinationCoeff B (blockCoeff a q x) j = 0 := by
  unfold gsCombinationCoeff
  have hz : blockCoeff a q x j = 0 := by simp [blockCoeff,show ¬j.val < a+q by omega]
  rw [hz,Int.cast_zero,zero_add]
  apply Finset.sum_eq_zero
  intro t ht
  have h := Finset.mem_Ioi.mp ht
  change j.val < t.val at h
  simp [blockCoeff,show ¬ t.val < a+q by omega]

theorem gsTail_block_norm {k a q : Nat} (B : Fin k → Fin k → Int)
    (x : Nat → Int) (haq : a+q ≤ k) :
    gsDot (gsTail B (blockCoeff a q x) a) (gsTail B (blockCoeff a q x) a) =
      fpProjQForm B a q haq x := by
  rw [gsTail_norm]
  let f : Fin k → ℚ := fun j => gsSqQ B j.val j.isLt *
    (gsCombinationCoeff B (blockCoeff a q x) j)^2
  let T := (Finset.univ.filter (fun j : Fin k => a ≤ j.val)).filter (fun j => j.val < a+q)
  change (∑ j ∈ Finset.univ.filter (fun j : Fin k => a ≤ j.val), f j) = _
  have he : (∑ j ∈ Finset.univ.filter (fun j : Fin k => a ≤ j.val), f j) =
      ∑ j ∈ T, f j := by
    symm; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hn
    have hh : a+q ≤ j.val := by
      by_contra h; exact hn (Finset.mem_filter.mpr ⟨hj,by omega⟩)
    simp [f,blockCoeff_gs_zero B x j hh]
  rw [he]; unfold fpProjQForm
  symm
  by_cases hk : k = 0
  · subst k
    simp [show q=0 by omega,T]
  let j0 : Fin k := ⟨0,by omega⟩
  refine Finset.sum_nbij (fun r : Nat => if hr : r < q then (⟨a+r,by omega⟩ : Fin k) else j0)
    ?_ ?_ ?_ ?_
  · intro r hr
    have hh := Finset.mem_range.mp hr
    simp [T,hh,show a+r < a+q by omega]
  · intro r hr t ht h
    have hr' := Finset.mem_range.mp hr
    have ht' := Finset.mem_range.mp ht
    simp only [hr',ht',dite_true,Fin.mk.injEq] at h
    omega
  · intro j hj
    have h := Finset.mem_filter.mp hj
    have h' := (Finset.mem_filter.mp h.1).2
    refine ⟨j.val-a,Finset.mem_range.mpr (by omega),?_⟩
    simp only [show j.val-a < q by omega,dite_true]
    apply Fin.ext; simp; omega
  · intro r hr
    have hh := Finset.mem_range.mp hr
    simp only [hh,dite_true,f]
    rw [blockCoeff_gs B x haq r hh]

theorem pad_insert_eq {k : Nat} (B : Fin k → Fin k → Int) (a : Fin (k+1))
    (x : Fin k → Int) :
    padRows (insertBasis B a x) = depInsertRow (padBasis B) a.val
      (fun r => ∑ i : Fin k, x i * padBasis B i.castSucc r) := by
  funext t
  by_cases ht : t = a
  · subst t; simp [depInsertRow,inserted_row]
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ht
    rw [inserted_old_row]
    by_cases hi : i.castSucc < a
    · rw [Fin.succAbove_of_castSucc_lt _ _ hi]
      have hval : i.val < a.val := hi
      simp [depInsertRow,hval]
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hi)]
      have hh : a.val ≤ i.val := by simpa [Fin.le_def] using le_of_not_gt hi
      have h1 : ¬ i.succ.val < a.val := by simp; omega
      have h2 : i.succ.val ≠ a.val := by simp; omega
      simp only [depInsertRow,h1,h2,ite_false]
      congr 1

theorem fpProjQForm_pad {k a q : Nat} (B : Fin k → Fin k → Int)
    (x : Nat → Int) (haq : a+q ≤ k) :
    fpProjQForm (padBasis B) a q (by omega) x = fpProjQForm B a q haq x := by
  unfold fpProjQForm
  refine Finset.sum_congr rfl fun r h => ?_
  have hr := Finset.mem_range.mp h
  simp only [hr,dite_true]
  rw [gsSqQ_pad_prefix B _ (fun _ => rfl) (a+r) (by omega)]
  congr 3
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := (Finset.mem_Ico.mp ht).2
  simp only [ht',dite_true]
  rw [gsMuQ_pad_prefix B _ (fun _ => rfl) (a+t) (a+r) (by omega) (by omega)]

theorem insertBasis_projected_norm {k a q : Nat} (B : Fin k → Fin k → Int)
    (x : Nat → Int) (haq : a+q ≤ k) (ha : a < k+1) :
    gsSqQ (padRows (insertBasis B ⟨a,ha⟩ (blockCoeff a q x))) a ha =
      fpProjQForm B a q haq x := by
  let C := padRows (insertBasis B ⟨a,ha⟩ (blockCoeff a q x))
  let P := padBasis B
  let X : Fin (k+1) → Int := blockCoeff a q x
  have hc : ∀ t : Fin (k+1), t.val < a → C t = P t := by
    intro t ht
    simp [C,P,pad_insert_eq,depInsertRow,ht]
  have hs : depPrefixSpan C a = depPrefixSpan P a := depPrefixSpan_eq_of_prefix_eq hc
  have hv : (fun r => (C ⟨a,ha⟩ r : ℚ)) =
      fun r => ∑ i : Fin (k+1), (X i : ℚ)*(P i r : ℚ) := by
    funext r
    change (padRows (insertBasis B ⟨a,ha⟩ (blockCoeff a q x)) ⟨a,ha⟩ r : ℚ) = _
    rw [inserted_row,Int.cast_sum,Fin.sum_univ_castSucc]
    push_cast
    simp [X,blockCoeff,show ¬ k < a+q by omega,P,padBasis,padRows,extendRows]
  have he : bStar C a ha = gsTail P X a := by
    symm
    apply dep_bStar_unique C a ha
    · rw [hs,hv]; exact gsTail_residual P X a
    · intro v hmem; exact gsTail_orth P X a v (by rwa [hs] at hmem)
  change gsSqQ C a ha = _
  unfold gsSqQ
  rw [he,gsTail_block_norm P x (by omega),fpProjQForm_pad B x haq]

theorem insertBasis_accepted_gso {k l a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D x : Nat → Int} (hk : k ≤ 32) (hq : 1 ≤ q)
    (haq : a+q ≤ k) (hp : a+q ≤ l)
    (inv : FPCholeskyInv B MU D l FP_P fpParams32.alpha)
    (hgs : ∀ r (hr : r < k), gsSqQ B r hr ≤ fpParams32.M_sq_0)
    (htree : fpRho FP_P MU D a q x < fpRem0 (D a))
    (hmin : ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
      fpRho FP_P MU D a q y < fpRem0 (D a) →
      fpRho FP_P MU D a q x ≤ fpRho FP_P MU D a q y)
    (haccept : 1000*fpRho FP_P MU D a q x < 999*D a) :
    ∀ r (hr : r < k+1), gsSqQ
      (padRows (insertBasis B ⟨a,by omega⟩ (blockCoeff a q x))) r hr ≤ fpParamsBKZ.M_sq_0 := by
  have ha : a < k+1 := by omega
  have hin := (proj_threshold_sound (by omega : k ≤ 32) hq haq hp inv hgs htree hmin).1 haccept
  have hP : ∀ r (hr : r < k+1), gsSqQ (padBasis B) r hr ≤ fpParamsBKZ.M_sq_0 := by
    intro r hr
    by_cases h : r < k
    · rw [gsSqQ_pad_prefix B _ (fun _ => rfl) r h]; exact hgs r h
    · have he : r=k := by omega
      subst r; rw [padBasis_last_gso]; norm_num [fpParamsBKZ,fpParams32,FPParams.M_sq_0]
  have hnew := insertBasis_projected_norm B x haq ha
  have hBound : gsSqQ (padRows (insertBasis B ⟨a,ha⟩ (blockCoeff a q x))) a ha ≤ fpParamsBKZ.M_sq_0 :=
    by rw [hnew]; exact hin.le.trans (hgs a (by omega))
  intro r hr
  rw [pad_insert_eq] at hBound ⊢
  exact depInsert_gso_bound (padBasis B) ha _ hP hBound r hr

#print axioms insertBasis_accepted_gso
#print axioms insertBasis_projected_norm
#print axioms gsTail_block_norm
#print axioms gsTail_norm
#print axioms gsTail_residual
#print axioms gsTail_orth
end HermiteSVP.FP
