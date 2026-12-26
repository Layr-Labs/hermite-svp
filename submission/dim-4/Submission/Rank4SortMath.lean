import Submission.Rank4InitCopy
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64 Fits64)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

abbrev Columns4 := Nat → Vec4
def RecordMatches (s : State) (base : Word) (k : Nat) (v : Columns4) : Prop :=
  ∀ j<k, workVec s base (40*j)=v j ∧
    workWord s base (40*j+32)=W64 (norm4 (v j)) ∧ norm4 (v j)≤68718428164

def swapColumns (v : Columns4) (j : Nat) : Columns4 :=
  fun i => if i=j then v (j+1) else if i=j+1 then v j else v i

def compareColumns (v : Columns4) (j : Nat) : Columns4 :=
  if norm4 (v (j+1))<norm4 (v j) then swapColumns v j else v

theorem swapColumns_left (v : Columns4) (j : Nat) : swapColumns v j j=v (j+1) := by simp [swapColumns]
theorem swapColumns_right (v : Columns4) (j : Nat) : swapColumns v j (j+1)=v j := by simp [swapColumns]
theorem swapColumns_other (v : Columns4) {i j : Nat} (h1 : i≠j) (h2 : i≠j+1) : swapColumns v j i=v i := by simp [swapColumns,h1,h2]
theorem compare_left (v : Columns4) (j : Nat) :
    norm4 (compareColumns v j j)=min (norm4 (v j)) (norm4 (v (j+1))) := by
  unfold compareColumns
  split_ifs with h
  · rw [swapColumns_left,min_eq_right (by omega)]
  · rw [min_eq_left (by omega)]
theorem compare_right (v : Columns4) (j : Nat) :
    norm4 (compareColumns v j (j+1))=max (norm4 (v j)) (norm4 (v (j+1))) := by
  unfold compareColumns
  split_ifs with h
  · rw [swapColumns_right,max_eq_left (by omega)]
  · rw [max_eq_right (by omega)]
theorem compare_other (v : Columns4) {i j : Nat} (h1 : i≠j) (h2 : i≠j+1) :
    compareColumns v j i=v i := by unfold compareColumns; split_ifs; exact swapColumns_other v h1 h2; rfl

/-- A permutation of the first k entries, with the original vector values. -/
def PermColumns (k : Nat) (v w : Columns4) : Prop :=
  ∃ e : Fin k ≃ Fin k, ∀ i : Fin k, w i.val=v (e i).val

theorem PermColumns.refl (k : Nat) (v : Columns4) : PermColumns k v v := ⟨Equiv.refl _,fun _ => rfl⟩
theorem PermColumns.trans {k : Nat} {u v w : Columns4} (h : PermColumns k u v)
    (h' : PermColumns k v w) : PermColumns k u w := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := h'
  exact ⟨f.trans e,fun i => (hf i).trans (he (f i))⟩

theorem compare_perm {k j : Nat} (hj : j+1<k) (v : Columns4) :
    PermColumns k v (compareColumns v j) := by
  unfold compareColumns
  split_ifs
  · let a : Fin k := ⟨j,by omega⟩
    let b : Fin k := ⟨j+1,hj⟩
    refine ⟨Equiv.swap a b,?_⟩
    intro i
    by_cases h1 : i=a
    · subst i
      rw [Equiv.swap_apply_left]
      exact swapColumns_left v j
    · by_cases h2 : i=b
      · subst i
        rw [Equiv.swap_apply_right]
        exact swapColumns_right v j
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        apply swapColumns_other
        · intro h; exact h1 (Fin.ext h)
        · intro h; exact h2 (Fin.ext h)
  · exact PermColumns.refl k v

theorem norm_cap_fit {v : Vec4} (cap : norm4 v≤68718428164) : Fits64 (norm4 v) := by
  have := norm4_nonneg v
  unfold Fits64
  omega

def sortWrites (k : Nat) := List.range (40*k)

theorem sortWrites_bound {k o : Nat} (hk : k≤4) (ho : o∈sortWrites k) : o<464 := by
  have h := List.mem_range.mp ho
  omega

theorem RecordMatches.frame {s t : State} {base : Word} {k : Nat} {v : Columns4}
    (h : RecordMatches s base k v) (m : ∀ a, t.getMem a=s.getMem a) :
    RecordMatches t base k v := by
  intro j hj
  obtain ⟨h1,h2,h3⟩ := h j hj
  exact ⟨by simpa only [workVec,workWord,m] using h1,by simpa only [workWord,m] using h2,h3⟩

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.compare_perm
