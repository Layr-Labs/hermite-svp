import Submission.Rank4ReductionAbstract
namespace HermiteSVP.Rank4Research
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def lengthN (v : Columns4) (j : Nat) : Nat := (norm4 (v j)).toNat

def prefixPot (v : Columns4) : Nat → Nat
  | 0 => 1
  | n+1 => prefixPot v n * lengthN v n

theorem lengthN_cast (v : Columns4) (j : Nat) : (lengthN v j : Int)=norm4 (v j) := by
  exact Int.toNat_of_nonneg (norm4_nonneg _)

theorem prefixPot_pos {v : Columns4} {k n : Nat} (h : ∀ i<k, 0<norm4 (v i)) (hn : n≤k) : 1≤prefixPot v n := by
  induction n with
  | zero => simp [prefixPot]
  | succ n ih =>
    rw [prefixPot]
    have hp := ih (by omega)
    have hq : 1≤lengthN v n := by have := h n (by omega); have := lengthN_cast v n; omega
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

theorem prefixPot_cap {v : Columns4} {k n : Nat} (h : ∀ i<k, norm4 (v i)≤68718428164) (hn : n≤k) : prefixPot v n≤68718428164^n := by
  induction n with
  | zero => simp [prefixPot]
  | succ n ih =>
    rw [prefixPot,pow_succ]
    have hq : lengthN v n≤68718428164 := by have := h n (by omega); have := lengthN_cast v n; omega
    exact Nat.mul_le_mul (ih (by omega)) hq

theorem prefixPot_congr {u v : Columns4} {n : Nat} (h : ∀ i<n, u i=v i) : prefixPot u n=prefixPot v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixPot,prefixPot,ih (fun i hi => h i (by omega)),lengthN,lengthN,h n (by omega)]

theorem prefixPot_set_le {v : Columns4} {r : Nat} {w : Vec4} (h : norm4 w≤norm4 (v r)) (n : Nat) :
    prefixPot (setColumn v r w) n≤prefixPot v n := by
  induction n with
  | zero => simp [prefixPot]
  | succ n ih =>
    rw [prefixPot,prefixPot]
    apply Nat.mul_le_mul ih
    by_cases hn : n=r
    · subst n; simp only [lengthN,setColumn_same]; exact Int.toNat_le_toNat h
    · simp [lengthN,setColumn_other v w hn]

theorem prefixPot_swap_le {v : Columns4} {j : Nat} (h : norm4 (v (j+1))≤norm4 (v j)) (n : Nat) :
    prefixPot (swapColumns v j) n≤prefixPot v n := by
  induction n with
  | zero => simp [prefixPot]
  | succ n ih =>
    by_cases h0 : n=j
    · subst n
      rw [prefixPot,prefixPot, (prefixPot_congr (fun i hi => swapColumns_other v (by omega : i≠j) (by omega : i≠j+1)) : prefixPot (swapColumns v j) j=prefixPot v j)]
      apply Nat.mul_le_mul_left
      simp only [lengthN,swapColumns_left]
      exact Int.toNat_le_toNat h
    · by_cases h1 : n=j+1
      · subst n
        rw [prefixPot,prefixPot,prefixPot,prefixPot]
        rw [(prefixPot_congr (fun i hi => swapColumns_other v (by omega : i≠j) (by omega : i≠j+1)) : prefixPot (swapColumns v j) j=prefixPot v j)]
        simp only [lengthN,swapColumns_left,swapColumns_right]
        exact le_of_eq (by ac_rfl)
      · rw [prefixPot,prefixPot]
        apply Nat.mul_le_mul ih
        simp [lengthN,swapColumns_other v h0 h1]

theorem prefixPot_insert_le (v : Columns4) (r n : Nat) : prefixPot (normalInsertion v r).2 n≤prefixPot v n := by
  induction r generalizing v with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [normalInsertion]
    split
    · rename_i h; exact (ih _).trans (prefixPot_swap_le h.le _)
    · exact Nat.le_refl _

theorem ReductionStep.pot_mono {k r q : Nat} {v v' w : Columns4} (s : ReductionStep k v v' w r q) (n : Nat) : prefixPot w n≤prefixPot v n := by
  obtain ⟨i,j,l,eq,opt,cap⟩ := s.cvp
  have h := prefixPot_insert_le v' r n
  rw [s.insertion] at h
  exact h.trans (by rw [eq]; exact prefixPot_set_le cap n)

theorem ReductionStep.top_drop {k r q : Nat} {v v' w : Columns4} (s : ReductionStep k v v' w r q) (hr : r=3) :
    128*prefixPot w 3≤97*prefixPot v 3 := by
  subst r
  have hn := s.normal
  unfold insertTestPC at hn
  simp only [ite_true] at hn
  split_ifs at hn with h1 h2
  · contradiction
  · contradiction
  have hshort : norm4 (v' 3)<norm4 (v' 2) := by omega
  have hratio : 128*lengthN v' 3≤97*lengthN v' 2 := by
    have := lengthN_cast v' 3
    have := lengthN_cast v' 2
    omega
  have hp := prefixPot_insert_le (swapColumns v' 2) 2 3
  have he : normalInsertion v' 3=normalInsertion (swapColumns v' 2) 2 := by rw [normalInsertion,if_pos hshort]
  rw [← he,s.insertion] at hp
  obtain ⟨i,j,l,eq,opt,cap⟩ := s.cvp
  have e0 : v' 0=v 0 := by rw [eq]; simp [setColumn]
  have e1 : v' 1=v 1 := by rw [eq]; simp [setColumn]
  have e2 : v' 2=v 2 := by rw [eq]; simp [setColumn]
  have hpot : prefixPot (swapColumns v' 2) 3=prefixPot v 2*lengthN v' 3 := by
    simp [prefixPot,lengthN,swapColumns,e0,e1]
  rw [hpot] at hp
  have H := Nat.mul_le_mul_left (prefixPot v 2) hratio
  have e : lengthN v' 2=lengthN v 2 := by simp [lengthN,e2]
  rw [e] at H
  rw [prefixPot]
  calc
    128*prefixPot w 3 ≤ 128*(prefixPot v 2*lengthN v' 3) := Nat.mul_le_mul_left _ hp
    _ = prefixPot v 2*(128*lengthN v' 3) := by ring
    _ ≤ prefixPot v 2*(97*lengthN v 2) := H
    _ = 97*(prefixPot v 2*lengthN v 2) := by ring

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.ReductionStep.pot_mono
#print axioms HermiteSVP.Rank4Research.ReductionStep.top_drop
