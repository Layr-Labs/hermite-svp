import Submission.CellSwapOperationSafety64
import Submission.CellSwapCoordinateSafety64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.CellSwapSafety64
open CellHeap64 CellPlan64 CellLayout64 CellInitializerSafety64 CellSwap64 CellStaging64
open CellSwapOperationSafety64
open CellSafety64 (Digits)

def savedCopies (k : Nat) : List Call :=
  [.copy (saved 0) (determinant (k-1)),.copy (saved 1) (determinant k),
   .copy (saved 2) (determinant (k+1)),.copy (saved 3) (nu k (k-1))]

theorem prepare_safe (values : Heap) (k : Nat) (positive : 0 < k) (small : k < 256)
    (dprev : Digits (values (determinant (k-1))) 85)
    (dcur : Digits (values (determinant k)) 85)
    (dnext : Digits (values (determinant (k+1))) 85)
    (pivot : Digits (values (nu k (k-1))) 85)
    (denPositive : 0 < values (determinant k))
    (result : Digits (newDeterminant values k) 85) : AllSafeEff (prepareCalls k) values := by
  have dp := CellReductionSafety64.determinant_placed (k-1) (by omega)
  have dc := CellReductionSafety64.determinant_placed k (by omega)
  have dn := CellReductionSafety64.determinant_placed (k+1) (by omega)
  have np := CellReductionSafety64.nu_placed k (k-1) small (by omega)
  have headSafe : AllSafeEff (savedCopies k) values := by
    simp only [savedCopies,AllSafeEff]
    refine ⟨⟨saved_placed 0 (by decide),dp,dprev⟩,⟨saved_placed 1 (by decide),dc,?_⟩,
      ⟨saved_placed 2 (by decide),dn,?_⟩,⟨saved_placed 3 (by decide),np,?_⟩,True.intro⟩
    all_goals simpa [executeCall,Call.target,Call.result,CellHeap64.assign,saved,determinant,nu,CellSafety64.effCap] using (by assumption : Digits _ 85)
  let ready := executeCalls (savedCopies k) values
  have s0 : ready (saved 0)=values (determinant (k-1)) := by simp [ready,savedCopies,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,saved,determinant,nu]
  have s1 : ready (saved 1)=values (determinant k) := by simp [ready,savedCopies,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,saved,determinant,nu]
  have s2 : ready (saved 2)=values (determinant (k+1)) := by simp [ready,savedCopies,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,saved,determinant,nu]
  have s3 : ready (saved 3)=values (nu k (k-1)) := by simp [ready,savedCopies,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,saved,determinant,nu]
  have tailSafe := quotientBlock_safe ready false (saved 4) (saved 2) (saved 0) (saved 3) (saved 3) (saved 1)
    (saved_placed 4 (by decide)) (saved_placed 2 (by decide)) (saved_placed 0 (by decide))
    (saved_placed 3 (by decide)) (saved_placed 3 (by decide)) (saved_placed 1 (by decide))
    (by simp [saved]) (by simp [saved]) (by simp [saved]) (by simp [saved]) (by simp [saved])
    (by simp [saved,CellSafety64.effCap]) (by simp [saved,CellSafety64.effCap])
    (by simp [saved,CellSafety64.effCap]) (by simp [saved,CellSafety64.effCap])
    (by simp [saved,CellSafety64.effCap])
    (by rw [s2];exact dnext) (by rw [s0];exact dprev) (by rw [s3];exact pivot) (by rw [s3];exact pivot)
    (by rw [s1];exact dcur)
    (by rw [s1];exact denPositive) (by change Digits _ 85;simpa only [numerator,ite_false,Bool.false_eq_true,s0,s1,s2,s3,newDeterminant,pow_two] using result)
  have split : prepareCalls k=savedCopies k++quotientBlock false (saved 4) (saved 2) (saved 0) (saved 3) (saved 3) (saved 1) := rfl
  rw [split,allSafeEff_append];exact ⟨headSafe,tailSafe⟩

theorem tailStep_safe (values : Heap) (k i : Nat) (positive : 0 < k) (ksmall : k < 256) (ismall : i < 256)
    (stored : ∀s,s < 4 → Digits (values (saved s)) 85)
    (previous : Digits (values (nu i (k-1))) 85) (current : Digits (values (nu i k)) 85)
    (denPositive : 0 < values (saved 1))
    (previousFits : Digits (previousResult values k i) 85)
    (currentFits : Digits (currentResult values k i) 85) : AllSafeEff (tailStep k i) values := by
  have p := CellReductionSafety64.nu_placed i (k-1) ismall (by omega)
  have q := CellReductionSafety64.nu_placed i k ismall ksmall
  let first := quotientBlock false (saved 5) (saved 0) (nu i k) (saved 3) (nu i (k-1)) (saved 1)
  let second := quotientBlock true (nu i k) (saved 2) (nu i (k-1)) (saved 3) (nu i k) (saved 1)
  let middle := executeCalls first values
  have firstSafe : AllSafeEff first values := quotientBlock_safe values false (saved 5) (saved 0) (nu i k) (saved 3) (nu i (k-1)) (saved 1)
    (saved_placed 5 (by decide)) (saved_placed 0 (by decide)) q (saved_placed 3 (by decide)) p (saved_placed 1 (by decide))
    (by simp [saved]) (by simp [nu]) (by simp [saved]) (by simp [nu]) (by simp [saved])
    (by simp [saved,CellSafety64.effCap]) (by simp [nu,CellSafety64.effCap])
    (by simp [saved,CellSafety64.effCap]) (by simp [nu,CellSafety64.effCap])
    (by simp [saved,CellSafety64.effCap])
    (stored 0 (by decide)) current (stored 3 (by decide)) previous (stored 1 (by decide)) denPositive previousFits
  have frame (cell : Cell) (notWide : cell.kind≠.wide) (notS5 : cell≠saved 5) : middle cell=values cell :=
    quotientBlock_frame values false (saved 5) (saved 0) (nu i k) (saved 3) (nu i (k-1)) (saved 1) cell notWide notS5
  have s2 : middle (saved 2)=values (saved 2) := frame _ (by simp [saved]) (by simp [saved])
  have s3 : middle (saved 3)=values (saved 3) := frame _ (by simp [saved]) (by simp [saved])
  have s1 : middle (saved 1)=values (saved 1) := frame _ (by simp [saved]) (by simp [saved])
  have np : middle (nu i (k-1))=values (nu i (k-1)) := frame _ (by simp [nu]) (by simp [nu,saved])
  have nq : middle (nu i k)=values (nu i k) := frame _ (by simp [nu]) (by simp [nu,saved])
  have secondSafe : AllSafeEff second middle := quotientBlock_safe middle true (nu i k) (saved 2) (nu i (k-1)) (saved 3) (nu i k) (saved 1)
    q (saved_placed 2 (by decide)) p (saved_placed 3 (by decide)) q (saved_placed 1 (by decide))
    (by simp [saved]) (by simp [nu]) (by simp [saved]) (by simp [nu]) (by simp [saved])
    (by simp [saved,CellSafety64.effCap]) (by simp [nu,CellSafety64.effCap])
    (by simp [saved,CellSafety64.effCap]) (by simp [nu,CellSafety64.effCap])
    (by simp [saved,CellSafety64.effCap])
    (by rw [s2];exact stored 2 (by decide)) (by rw [np];exact previous)
    (by rw [s3];exact stored 3 (by decide)) (by rw [nq];exact current)
    (by rw [s1];exact stored 1 (by decide)) (by rw [s1];exact denPositive)
    (by change Digits _ 85;simpa only [numerator,ite_true,s2,s3,s1,np,nq,currentResult] using currentFits)
  have savedValue : middle (saved 5)=previousResult values k i := by
    simp [middle,first,quotientBlock,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,
      wide,saved,nu,previousResult]
  have savedAfter : executeCalls second middle (saved 5)=previousResult values k i := by
    rw [quotientBlock_frame middle true (nu i k) (saved 2) (nu i (k-1)) (saved 3) (nu i k) (saved 1) (saved 5)
      (by simp [saved]) (by simp [saved,nu]),savedValue]
  have lastSafe : AllSafeEff [.copy (nu i (k-1)) (saved 5)] (executeCalls second middle) := by
    refine ⟨⟨p,saved_placed 5 (by decide),?_⟩,True.intro⟩
    change Digits _ 85;rw [savedAfter];exact previousFits
  have split : tailStep k i=first++second++[.copy (nu i (k-1)) (saved 5)] := rfl
  rw [split,allSafeEff_append,allSafeEff_append,executeCalls_append]
  exact ⟨⟨firstSafe,secondSafe⟩,lastSafe⟩

end HermiteSVP.Lll.CellSwapSafety64
