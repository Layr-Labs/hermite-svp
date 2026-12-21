import Submission.CellOperationSafety64

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace HermiteSVP.Lll.CellReductionSafety64
open CellHeap64 CellPlan64 CellLayout64 CellInitializerSafety64 CellReduction64 CellStaging64
open CellOperationSafety64
open CellSafety64 (Digits)

theorem wide_placed (i : Nat) (inside : i < 4) : (wide i).placed := inside
theorem activeBasis_placed (i : Nat) (inside : i < 1024) : (activeBasis i).placed := inside
theorem activeNu_placed (i : Nat) (inside : i < 1024) : (activeNu i).placed := inside
theorem basis_placed (i j : Nat) (row : i < 1024) (col : j < 1024) : (basis i j).placed := by
  change 1024*i+j < 1048576
  omega
theorem nu_placed (i j : Nat) (row : i < 1024) (col : j < 1024) : (nu i j).placed := by
  change 1024*i+j < 1048576
  omega
theorem determinant_placed (i : Nat) (inside : i < 1025) : (determinant i).placed := inside
theorem quotient_placed : quotient.placed := by change 0 < 1;decide

theorem guard_safe (values : Heap) (j : Nat) (index : j < 1024)
    (entry : Digits (values (activeNu j)) 52737) (denominator : Digits (values (determinant (j+1))) 35137) :
    AllSafe (guardPlan j) values := by
  have aj := activeNu_placed j index
  have dj := determinant_placed (j+1) (by omega)
  have w0 := wide_placed 0 (by decide)
  have w1 := wide_placed 1 (by decide)
  have w2 := wide_placed 2 (by decide)
  have doubled : Digits (values (activeNu j)+values (activeNu j)) 52738 := digits_add entry entry
  have copied := Initializer64Safety.digits_mono doubled (show 52738 ≤ 18022400 by decide)
  have absolute := digits_abs doubled
  simp only [guardPlan,AllSafe]
  refine ⟨⟨w0,?_⟩,⟨w1,?_⟩,⟨w1,True.intro⟩,⟨w2,?_⟩,True.intro⟩
  · exact ⟨aj,aj,by simp [wide,activeNu],by simp [wide,activeNu],52737,52737,entry,entry,by decide⟩
  · simpa [Kind.capacity,CellSafety64.Fits,executeCall,Call.target,Call.result,CellHeap64.assign,wide,activeNu] using And.intro w0 copied
  · simpa [Kind.capacity,CellSafety64.Fits,executeCall,Call.target,Call.result,CellHeap64.assign,wide,activeNu,determinant]
      using (show (determinant (j+1)).placed ∧ (wide 1).placed ∧ wide 2≠determinant (j+1) ∧ wide 2≠wide 1 ∧
        ∃m n,Digits (values (determinant (j+1))) m ∧ Digits |values (activeNu j)+values (activeNu j)| n ∧ max m n+1 ≤ 18022400
        from ⟨dj,w1,by simp [wide,determinant],by decide,35137,52738,denominator,absolute,by decide⟩)

theorem quotient_safe (values : Heap) (j : Nat) (index : j < 1024)
    (twice : Digits (values (wide 0)) 52738) (denominator : Digits (values (determinant (j+1))) 35137)
    (positive : 0 < values (determinant (j+1)))
    (quotientBits : Digits ((values (wide 0)+values (determinant (j+1)))/
      (values (determinant (j+1))+values (determinant (j+1)))) 17601) : AllSafe (quotientPlan j) values := by
  have dj := determinant_placed (j+1) (by omega)
  have w0 := wide_placed 0 (by decide)
  have w1 := wide_placed 1 (by decide)
  have w2 := wide_placed 2 (by decide)
  have w3 := wide_placed 3 (by decide)
  have numerator : Digits (values (wide 0)+values (determinant (j+1))) 52739 := digits_add twice denominator
  have numeratorWide := Initializer64Safety.digits_mono numerator (show 52739 ≤ 18022400 by decide)
  have positiveTwice : 0 < values (determinant (j+1))+values (determinant (j+1)) := by omega
  simp only [quotientPlan,AllSafe]
  refine ⟨⟨w1,?_⟩,⟨w2,?_⟩,⟨w3,?_⟩,⟨quotient_placed,?_⟩,True.intro⟩
  · exact ⟨w0,dj,by decide,by simp [wide,determinant],52738,35137,twice,denominator,by decide⟩
  · simpa [Kind.capacity,CellSafety64.Fits,executeCall,Call.target,Call.result,CellHeap64.assign,wide,determinant]
      using (show (determinant (j+1)).placed ∧ (determinant (j+1)).placed ∧ wide 2≠determinant (j+1) ∧ wide 2≠determinant (j+1) ∧
        ∃m n,Digits (values (determinant (j+1))) m ∧ Digits (values (determinant (j+1))) n ∧ max m n+1 ≤ 18022400
        from ⟨dj,dj,by simp [wide,determinant],by simp [wide,determinant],35137,35137,denominator,denominator,by decide⟩)
  · simpa [Kind.capacity,CellSafety64.Fits,executeCall,Call.target,Call.result,CellHeap64.assign,wide,determinant]
      using (show (wide 1).placed ∧ (wide 2).placed ∧ wide 3≠wide 1 ∧ wide 3≠wide 2 ∧
        Digits (values (wide 0)+values (determinant (j+1))) 18022400 ∧ 0 < values (determinant (j+1))+values (determinant (j+1))
        from ⟨w1,w2,by decide,by decide,numeratorWide,positiveTwice⟩)
  · simpa [Kind.capacity,CellSafety64.Fits,executeCall,Call.target,Call.result,CellHeap64.assign,wide,determinant,quotient] using And.intro w3 quotientBits

theorem basisPlan_safe (values : Heap) (n j count : Nat) (small : n ≤ 1024) (row : j < 1024) (countBound : count ≤ n)
    (q : Digits (values quotient) 17601)
    (source : ∀l,l < n → Digits (values (basis j l)) 19)
    (current : ∀l,l < n → Digits (values (activeBasis l)) 17618)
    (result : ∀l,l < n → Digits (values (activeBasis l)-values quotient*values (basis j l)) 17618) :
    AllSafe (basisPlan count j) values := by
  induction count with
  | zero => trivial
  | succ count ih =>
    have before := ih (by omega)
    let state := executeCalls (basisPlan count j) values
    have qeq : state quotient=values quotient := basisPlan_frame values count j quotient (by simp [quotient]) (by intros;simp [quotient,activeBasis])
    have seq : state (basis j count)=values (basis j count) := basisPlan_frame values count j _ (by simp [basis]) (by intros;simp [basis,activeBasis])
    have teq : state (activeBasis count)=values (activeBasis count) :=
      basisPlan_frame values count j _ (by simp [activeBasis]) (by intro l hl;simp [activeBasis];omega)
    have step := update_step_safe state (activeBasis count) (basis j count) 19 17618
      (activeBasis_placed count (by omega)) (basis_placed j count row (by omega))
      (by simp [activeBasis]) (by simp [basis]) (by decide) (by decide)
      (by simpa only [qeq] using q) (by simpa only [seq] using source count (by omega))
      (by simpa only [teq] using current count (by omega))
      (by change Digits _ 17618;rw [teq,qeq,seq];exact result count (by omega))
    have split : basisPlan (count+1) j=basisPlan count j++basisStep j count := by simp [basisPlan,List.range_succ,List.flatMap_append]
    rw [split,allSafe_append]
    exact ⟨before,step⟩

theorem nuPrefix_safe (values : Heap) (j count : Nat) (row : j < 1024) (countBound : count ≤ j)
    (q : Digits (values quotient) 17601)
    (source : ∀l,l < j → Digits (values (nu j l)) 35137)
    (current : ∀l,l < j → Digits (values (activeNu l)) 52737)
    (result : ∀l,l < j → Digits (values (activeNu l)-values quotient*values (nu j l)) 52737) :
    AllSafe ((List.range count).flatMap (nuStep j)) values := by
  induction count with
  | zero => trivial
  | succ count ih =>
    have before := ih (by omega)
    let state := executeCalls ((List.range count).flatMap (nuStep j)) values
    have qeq : state quotient=values quotient := nuPrefix_frame values count j quotient (by simp [quotient]) (by intros;simp [quotient,activeNu])
    have seq : state (nu j count)=values (nu j count) := nuPrefix_frame values count j _ (by simp [nu]) (by intros;simp [nu,activeNu])
    have teq : state (activeNu count)=values (activeNu count) :=
      nuPrefix_frame values count j _ (by simp [activeNu]) (by intro l hl;simp [activeNu];omega)
    have step := update_step_safe state (activeNu count) (nu j count) 35137 52737
      (activeNu_placed count (by omega)) (nu_placed j count row (by omega))
      (by simp [activeNu]) (by simp [nu]) (by decide) (by decide)
      (by simpa only [qeq] using q) (by simpa only [seq] using source count (by omega))
      (by simpa only [teq] using current count (by omega))
      (by change Digits _ 52737;rw [teq,qeq,seq];exact result count (by omega))
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,allSafe_append]
    exact ⟨before,step⟩

structure UpdateBounds (n j : Nat) (values : Heap) : Prop where
  q : Digits (values quotient) 17601
  basisSource : ∀l,l < n → Digits (values (basis j l)) 19
  basisCurrent : ∀l,l < n → Digits (values (activeBasis l)) 17618
  nuSource : ∀l,l < j → Digits (values (nu j l)) 35137
  nuCurrent : ∀l,l ≤ j → Digits (values (activeNu l)) 52737
  determinant : Digits (values (CellReduction64.determinant (j+1))) 35137
  basisResult : ∀l,l < n → Digits (values (activeBasis l)-values quotient*values (basis j l)) 17618
  nuResult : ∀l,l < j → Digits (values (activeNu l)-values quotient*values (nu j l)) 52737
  pivotResult : Digits (values (activeNu j)-values quotient*values (CellReduction64.determinant (j+1))) 52737

theorem update_safe (values : Heap) (n j : Nat) (small : n ≤ 1024) (row : j < 1024)
    (bounds : UpdateBounds n j values) : AllSafe (updatePlan n j) values := by
  let afterBasis := executeCalls (basisPlan n j) values
  let afterNu := executeCalls (nuPlan j) afterBasis
  have fb (cell : Cell) (notWide : cell.kind≠.wide) (notActive : cell.kind≠.activeBasis) :
      afterBasis cell=values cell := basisPlan_frame values n j cell notWide
        (by intro l hl equal;exact notActive (congrArg Cell.kind equal))
  have qeq : afterBasis quotient=values quotient := fb _ (by simp [quotient]) (by simp [quotient])
  have aeq (l : Nat) : afterBasis (activeNu l)=values (activeNu l) := fb _ (by simp [activeNu]) (by simp [activeNu])
  have seq (l : Nat) : afterBasis (nu j l)=values (nu j l) := fb _ (by simp [nu]) (by simp [nu])
  have deq : afterBasis (determinant (j+1))=values (determinant (j+1)) := fb _ (by simp [determinant]) (by simp [determinant])
  have basisSafe := basisPlan_safe values n j n small row (Nat.le_refl _) bounds.q
    bounds.basisSource bounds.basisCurrent bounds.basisResult
  have nuSafe : AllSafe (nuPlan j) afterBasis := nuPrefix_safe afterBasis j j row (Nat.le_refl _)
    (by rw [qeq];exact bounds.q) (by intro l hl;rw [seq];exact bounds.nuSource l hl)
    (by intro l hl;rw [aeq];exact bounds.nuCurrent l (by omega))
    (by intro l hl;rw [aeq,qeq,seq];exact bounds.nuResult l hl)
  have fq : afterNu quotient=values quotient := by
    change executeCalls (nuPlan j) afterBasis _ = _
    rw [nuPlan,nuPrefix_frame _ j j quotient (by simp [quotient]) (by intros;simp [quotient,activeNu]),qeq]
  have fd : afterNu (determinant (j+1))=values (determinant (j+1)) := by
    change executeCalls (nuPlan j) afterBasis _ = _
    rw [nuPlan,nuPrefix_frame _ j j (determinant (j+1)) (by simp [determinant]) (by intros;simp [determinant,activeNu]),deq]
  have fa : afterNu (activeNu j)=values (activeNu j) := by
    change executeCalls (nuPlan j) afterBasis _ = _
    rw [nuPlan,nuPrefix_frame _ j j (activeNu j) (by simp [activeNu]) (by intro l hl;simp [activeNu];omega),aeq]
  have pivotSafe : AllSafe (pivotStep j) afterNu := update_step_safe afterNu (activeNu j) (determinant (j+1)) 35137 52737
    (activeNu_placed j row) (determinant_placed (j+1) (by omega))
    (by simp [activeNu]) (by simp [determinant]) (by decide) (by decide)
    (by rw [fq];exact bounds.q) (by rw [fd];exact bounds.determinant) (by rw [fa];exact bounds.nuCurrent j (Nat.le_refl _))
    (by change Digits _ 52737;rw [fa,fq,fd];exact bounds.pivotResult)
  rw [updatePlan,allSafe_append,allSafe_append,executeCalls_append]
  exact ⟨⟨basisSafe,nuSafe⟩,pivotSafe⟩

def columnQuotient (values : Heap) (j : Nat) : Int :=
  (values (activeNu j)+values (activeNu j)+values (determinant (j+1)))/
    (values (determinant (j+1))+values (determinant (j+1)))
def selectedCalls (values : Heap) (n j : Nat) : List Call := guardPlan j++
  if executeCalls (guardPlan j) values (wide 2)<0 then takenPlan n j else []

theorem selectedCalls_state (values : Heap) (n j : Nat) :
    executeCalls (selectedCalls values n j) values=reducedColumn values n j := by
  simp only [selectedCalls,executeCalls_append,reducedColumn]
  split_ifs <;> rfl

theorem column_safe (values : Heap) (n j : Nat) (small : n ≤ 1024) (row : j < 1024)
    (entry : Digits (values (activeNu j)) 52737) (denominator : Digits (values (determinant (j+1))) 35137)
    (positive : 0 < values (determinant (j+1))) (quotientBits : Digits (columnQuotient values j) 17601)
    (updated : executeCalls (guardPlan j) values (wide 2)<0 → UpdateBounds n j (prepared values j)) :
    AllSafe (selectedCalls values n j) values := by
  rw [selectedCalls,allSafe_append]
  refine ⟨guard_safe values j row entry denominator,?_⟩
  split_ifs with take
  · rw [takenPlan,allSafe_append]
    have denFrame := guard_frame values j (determinant (j+1)) (by simp [determinant])
    refine ⟨quotient_safe _ j row ?_ ?_ ?_ ?_,update_safe _ n j small row (updated take)⟩
    · rw [guard_sum];exact digits_add entry entry
    · rw [denFrame];exact denominator
    · rw [denFrame];exact positive
    · rw [guard_sum,denFrame];exact quotientBits
  · trivial

end HermiteSVP.Lll.CellReductionSafety64
