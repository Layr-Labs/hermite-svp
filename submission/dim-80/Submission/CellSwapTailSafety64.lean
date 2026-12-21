import Submission.CellSwapArithmeticSafety64

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
namespace HermiteSVP.Lll.CellSwapSafety64
open CellHeap64 CellPlan64 CellLayout64 CellInitializerSafety64 CellSwap64 CellStaging64
open CellSafety64 (Digits)

theorem tailPrefix_safe (values : Heap) (k count : Nat) (positive : 0 < k) (small : k+1+count ≤ 1024)
    (stored : ∀s,s < 4 → Digits (values (saved s)) 35137)
    (previous : ∀i,k < i → i < k+1+count → Digits (values (nu i (k-1))) 35137)
    (current : ∀i,k < i → i < k+1+count → Digits (values (nu i k)) 35137)
    (denPositive : 0 < values (saved 1))
    (previousFits : ∀i,k < i → i < k+1+count → Digits (previousResult values k i) 35137)
    (currentFits : ∀i,k < i → i < k+1+count → Digits (currentResult values k i) 35137) :
    AllSafe ((List.range' (k+1) count).flatMap (tailStep k)) values := by
  induction count with
  | zero => trivial
  | succ count ih =>
    have initial := ih (by omega) (by intro i h1 h2;exact previous i h1 (by omega))
      (by intro i h1 h2;exact current i h1 (by omega))
      (by intro i h1 h2;exact previousFits i h1 (by omega)) (by intro i h1 h2;exact currentFits i h1 (by omega))
    let ready := tailPrefix values k count
    have sv (s : Nat) (hs : s < 4) : ready (saved s)=values (saved s) := tailPrefix_saved values k count s (by omega)
    have nv (l : Nat) (hl : l < 1024) : ready (nu (k+1+count) l)=values (nu (k+1+count) l) := by
      change tailPrefix values k count (nu (k+1+count) l)=_
      rw [tailPrefix_nu values k count (k+1+count) l positive (by omega) hl]
      simp only [Nat.lt_irrefl,and_false,false_and,ite_false]
    have prev : previousResult ready k (k+1+count)=previousResult values k (k+1+count) := by
      rw [previousResult,previousResult,sv 0 (by decide),sv 3 (by decide),sv 1 (by decide),nv k (by omega),nv (k-1) (by omega)]
    have curr : currentResult ready k (k+1+count)=currentResult values k (k+1+count) := by
      rw [currentResult,currentResult,sv 2 (by decide),sv 3 (by decide),sv 1 (by decide),nv k (by omega),nv (k-1) (by omega)]
    have one := tailStep_safe ready k (k+1+count) positive (by omega) (by omega)
      (by intro s hs;rw [sv s hs];exact stored s hs)
      (by rw [nv (k-1) (by omega)];exact previous _ (by omega) (by omega))
      (by rw [nv k (by omega)];exact current _ (by omega) (by omega))
      (by rw [sv 1 (by decide)];exact denPositive)
      (by rw [prev];exact previousFits _ (by omega) (by omega))
      (by rw [curr];exact currentFits _ (by omega) (by omega))
    rw [List.range'_concat,Nat.one_mul,List.flatMap_append,List.flatMap_singleton,allSafe_append]
    exact ⟨initial,one⟩

end HermiteSVP.Lll.CellSwapSafety64
