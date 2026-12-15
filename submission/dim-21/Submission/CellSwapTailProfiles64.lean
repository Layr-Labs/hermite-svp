import Submission.CellSwapPrepareProfiles64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace HermiteSVP.Lll.CellProfileCost64
open CellHeap64 CellPlan64 CellLayout64 CellStaging64 CellSwap64 CellSwapOperationSafety64
open CellSafety64 (Digits)

def savedWidth (k : Nat) : Nat → Nat
  | 0 => TargetBudget.determinantDigits (k-1)
  | 1 => TargetBudget.determinantDigits k
  | 2 => TargetBudget.determinantDigits (k+1)
  | 3 => TargetBudget.coefficientDigits (k-1)
  | _ => 0

def previousAnnotations (k i : Nat) : Annotated :=
  quotientBlockAnnotations false (saved 5) (saved 0) (nu i k) (saved 3) (nu i (k-1)) (saved 1)
    (TargetBudget.determinantDigits (k-1)) (TargetBudget.coefficientDigits k)
    (TargetBudget.coefficientDigits (k-1)) (TargetBudget.coefficientDigits (k-1))
    (TargetBudget.determinantDigits k) (TargetBudget.coefficientDigits (k-1))
def currentAnnotations (k i : Nat) : Annotated :=
  quotientBlockAnnotations true (nu i k) (saved 2) (nu i (k-1)) (saved 3) (nu i k) (saved 1)
    (TargetBudget.determinantDigits (k+1)) (TargetBudget.coefficientDigits (k-1))
    (TargetBudget.coefficientDigits (k-1)) (TargetBudget.coefficientDigits k)
    (TargetBudget.determinantDigits k) (TargetBudget.coefficientDigits k)
def tailStepAnnotations (k i : Nat) : Annotated := previousAnnotations k i++currentAnnotations k i++
  [(.copy (nu i (k-1)) (saved 5),⟨TargetBudget.coefficientDigits (k-1),0,0⟩)]
def tailAnnotations (k count : Nat) : Annotated := (List.range' (k+1) count).flatMap (tailStepAnnotations k)

theorem previousAnnotations_calls (k i : Nat) : calls (previousAnnotations k i)=
    quotientBlock false (saved 5) (saved 0) (nu i k) (saved 3) (nu i (k-1)) (saved 1) := by
  rw [previousAnnotations,quotientBlockAnnotations_calls]
theorem currentAnnotations_calls (k i : Nat) : calls (currentAnnotations k i)=
    quotientBlock true (nu i k) (saved 2) (nu i (k-1)) (saved 3) (nu i k) (saved 1) := by
  rw [currentAnnotations,quotientBlockAnnotations_calls]
theorem tailStepAnnotations_calls (k i : Nat) : calls (tailStepAnnotations k i)=tailStep k i := by
  rw [tailStepAnnotations,calls_append,calls_append,previousAnnotations_calls,currentAnnotations_calls];rfl

theorem tailAnnotations_calls (k count : Nat) :
    calls (tailAnnotations k count)=(List.range' (k+1) count).flatMap (tailStep k) := by
  simp only [tailAnnotations,calls,List.map_flatMap]
  have equal : (fun i => (tailStepAnnotations k i).map Prod.fst)=tailStep k := by
    funext i
    exact tailStepAnnotations_calls k i
  rw [equal]

theorem tailStep_profiles (values : Heap) (k i : Nat)
    (stored : ∀s,s < 4 → Digits (values (saved s)) (savedWidth k s))
    (previous : Digits (values (nu i (k-1))) (TargetBudget.coefficientDigits (k-1)))
    (current : Digits (values (nu i k)) (TargetBudget.coefficientDigits k))
    (denPositive : 0 < values (saved 1))
    (previousFits : Digits (previousResult values k i) (TargetBudget.coefficientDigits (k-1)))
    (currentFits : Digits (currentResult values k i) (TargetBudget.coefficientDigits k)) :
    Profiles (tailStepAnnotations k i) values := by
  let first := quotientBlock false (saved 5) (saved 0) (nu i k) (saved 3) (nu i (k-1)) (saved 1)
  let second := quotientBlock true (nu i k) (saved 2) (nu i (k-1)) (saved 3) (nu i k) (saved 1)
  let middle := executeCalls first values
  have firstProfiles : Profiles (previousAnnotations k i) values :=
    quotientBlock_profiles values false (saved 5) (saved 0) (nu i k) (saved 3) (nu i (k-1)) (saved 1) _ _ _ _ _ _
      (by simp [saved]) (by simp [nu]) (by simp [saved])
      (stored 0 (by decide)) current (stored 3 (by decide)) previous (stored 1 (by decide)) denPositive previousFits
  have frame (cell : Cell) (notWide : cell.kind≠.wide) (notS5 : cell≠saved 5) : middle cell=values cell :=
    quotientBlock_frame values false (saved 5) (saved 0) (nu i k) (saved 3) (nu i (k-1)) (saved 1) cell notWide notS5
  have s2 : middle (saved 2)=values (saved 2) := frame _ (by simp [saved]) (by simp [saved])
  have s3 : middle (saved 3)=values (saved 3) := frame _ (by simp [saved]) (by simp [saved])
  have s1 : middle (saved 1)=values (saved 1) := frame _ (by simp [saved]) (by simp [saved])
  have np : middle (nu i (k-1))=values (nu i (k-1)) := frame _ (by simp [nu]) (by simp [nu,saved])
  have nq : middle (nu i k)=values (nu i k) := frame _ (by simp [nu]) (by simp [nu,saved])
  have secondProfiles : Profiles (currentAnnotations k i) middle :=
    quotientBlock_profiles middle true (nu i k) (saved 2) (nu i (k-1)) (saved 3) (nu i k) (saved 1) _ _ _ _ _ _
      (by simp [saved]) (by simp [nu]) (by simp [saved])
      (by rw [s2];exact stored 2 (by decide)) (by rw [np];exact previous)
      (by rw [s3];exact stored 3 (by decide)) (by rw [nq];exact current) (by rw [s1];exact stored 1 (by decide))
      (by rw [s1];exact denPositive)
      (by simpa only [numerator,ite_true,s2,s3,s1,np,nq,currentResult] using currentFits)
  have savedValue : middle (saved 5)=previousResult values k i := by
    simp [middle,first,quotientBlock,executeCalls,executeCall,Call.target,Call.result,CellHeap64.assign,wide,saved,nu,previousResult]
  have lastProfiles : Profiles [(.copy (nu i (k-1)) (saved 5),⟨TargetBudget.coefficientDigits (k-1),0,0⟩)] (executeCalls second middle) := by
    refine ⟨?_,True.intro⟩
    change Digits (executeCalls second middle (saved 5)) _
    rw [quotientBlock_frame middle true (nu i k) (saved 2) (nu i (k-1)) (saved 3) (nu i k) (saved 1) (saved 5)
      (by simp [saved]) (by simp [saved,nu]),savedValue]
    exact previousFits
  rw [tailStepAnnotations,profiles_append,profiles_append,calls_append,executeCalls_append,previousAnnotations_calls,currentAnnotations_calls]
  exact ⟨⟨firstProfiles,secondProfiles⟩,lastProfiles⟩

theorem tail_profiles (values : Heap) (k count : Nat) (positive : 0 < k) (small : k+1+count ≤ 64)
    (stored : ∀s,s < 4 → Digits (values (saved s)) (savedWidth k s))
    (previous : ∀i,k < i → i < k+1+count → Digits (values (nu i (k-1))) (TargetBudget.coefficientDigits (k-1)))
    (current : ∀i,k < i → i < k+1+count → Digits (values (nu i k)) (TargetBudget.coefficientDigits k))
    (denPositive : 0 < values (saved 1))
    (previousFits : ∀i,k < i → i < k+1+count → Digits (previousResult values k i) (TargetBudget.coefficientDigits (k-1)))
    (currentFits : ∀i,k < i → i < k+1+count → Digits (currentResult values k i) (TargetBudget.coefficientDigits k)) :
    Profiles (tailAnnotations k count) values := by
  induction count with
  | zero => trivial
  | succ count ih =>
    have initial := ih (by omega) (by intro i h1 h2;exact previous i h1 (by omega))
      (by intro i h1 h2;exact current i h1 (by omega))
      (by intro i h1 h2;exact previousFits i h1 (by omega)) (by intro i h1 h2;exact currentFits i h1 (by omega))
    let ready := tailPrefix values k count
    have sv (s : Nat) (hs : s < 4) : ready (saved s)=values (saved s) := tailPrefix_saved values k count s (by omega)
    have nv (l : Nat) (hl : l < 64) : ready (nu (k+1+count) l)=values (nu (k+1+count) l) := by
      change tailPrefix values k count (nu (k+1+count) l)=_
      rw [tailPrefix_nu values k count (k+1+count) l positive (by omega) hl]
      simp only [Nat.lt_irrefl,and_false,false_and,ite_false]
    have prev : previousResult ready k (k+1+count)=previousResult values k (k+1+count) := by
      rw [previousResult,previousResult,sv 0 (by decide),sv 3 (by decide),sv 1 (by decide),nv k (by omega),nv (k-1) (by omega)]
    have curr : currentResult ready k (k+1+count)=currentResult values k (k+1+count) := by
      rw [currentResult,currentResult,sv 2 (by decide),sv 3 (by decide),sv 1 (by decide),nv k (by omega),nv (k-1) (by omega)]
    have one := tailStep_profiles ready k (k+1+count)
      (by intro s hs;rw [sv s hs];exact stored s hs)
      (by rw [nv (k-1) (by omega)];exact previous _ (by omega) (by omega))
      (by rw [nv k (by omega)];exact current _ (by omega) (by omega))
      (by rw [sv 1 (by decide)];exact denPositive)
      (by rw [prev];exact previousFits _ (by omega) (by omega))
      (by rw [curr];exact currentFits _ (by omega) (by omega))
    rw [tailAnnotations,List.range'_concat,Nat.one_mul,List.flatMap_append,List.flatMap_singleton,profiles_append]
    change Profiles (tailAnnotations k count) values ∧ Profiles _ (executeCalls (calls (tailAnnotations k count)) values)
    rw [tailAnnotations_calls];exact ⟨initial,one⟩

end HermiteSVP.Lll.CellProfileCost64
