import Submission.CellColumnProfileCost64
import Submission.CellSwapOperationSafety64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.CellProfileCost64
open CellHeap64 CellPlan64 CellLayout64 CellStaging64 CellOperationSafety64 CellSwap64 CellSwapOperationSafety64
open CellSafety64 (Digits)

def quotientBlockAnnotations (subtract : Bool) (target a b c d denominator : Cell)
    (aw bw cw dw denWidth qWidth : Nat) : Annotated :=
  [(.mul (wide 0) a b,⟨aw,bw,0⟩),(.mul (wide 1) c d,⟨cw,dw,0⟩),
   ((if subtract then .sub (wide 2) (wide 0) (wide 1) else .add (wide 2) (wide 0) (wide 1)),⟨aw+bw,cw+dw,0⟩),
   (.floor (wide 0) (wide 2) denominator,⟨max (aw+bw) (cw+dw)+1,denWidth,qWidth⟩),
   (.copy target (wide 0),⟨qWidth,0,0⟩)]

theorem quotientBlockAnnotations_calls (subtract : Bool) (target a b c d denominator : Cell)
    (aw bw cw dw denWidth qWidth : Nat) :
    calls (quotientBlockAnnotations subtract target a b c d denominator aw bw cw dw denWidth qWidth)=
      quotientBlock subtract target a b c d denominator := by cases subtract <;> rfl

theorem quotientBlock_profiles (values : Heap) (subtract : Bool) (target a b c d denominator : Cell)
    (aw bw cw dw denWidth qWidth : Nat)
    (cKind : c.kind≠.wide) (dKind : d.kind≠.wide) (denKind : denominator.kind≠.wide)
    (aBits : Digits (values a) aw) (bBits : Digits (values b) bw)
    (cBits : Digits (values c) cw) (dBits : Digits (values d) dw) (denBits : Digits (values denominator) denWidth)
    (positive : 0 < values denominator)
    (result : Digits (numerator subtract (values a) (values b) (values c) (values d)/values denominator) qWidth) :
    Profiles (quotientBlockAnnotations subtract target a b c d denominator aw bw cw dw denWidth qWidth) values := by
  have c0 : c≠⟨.wide,0⟩ := not_wide c cKind 0
  have d0 : d≠⟨.wide,0⟩ := not_wide d dKind 0
  have dn0 : denominator≠⟨.wide,0⟩ := not_wide denominator denKind 0
  have dn1 : denominator≠⟨.wide,1⟩ := not_wide denominator denKind 1
  have dn2 : denominator≠⟨.wide,2⟩ := not_wide denominator denKind 2
  have pBits := digits_mul aBits bBits
  have qBits := digits_mul cBits dBits
  have numBits : Digits (numerator subtract (values a) (values b) (values c) (values d)) (max (aw+bw) (cw+dw)+1) := by
    cases subtract <;> simp only [numerator,Bool.false_eq_true,ite_false,ite_true]
    · exact digits_add pBits qBits
    · exact digits_sub pBits qBits
  have fdivBits : Digits ((numerator subtract (values a) (values b) (values c) (values d)).fdiv (values denominator)) qWidth := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ positive.le];exact result
  cases subtract <;> simp only [quotientBlockAnnotations,Bool.false_eq_true,ite_false,ite_true,Profiles,Profile]
  all_goals refine ⟨⟨aBits,bBits⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_,?_⟩,?_,True.intro⟩
  all_goals simpa [executeCall,Call.target,Call.result,CellHeap64.assign,wide,c0,d0,dn0,dn1,dn2,numerator]
    using (by assumption : Digits _ _)

theorem quotientBlock_core (subtract : Bool) (target a b c d denominator : Cell)
    (aw bw cw dw denWidth qWidth : Nat) :
    coreCost (quotientBlockAnnotations subtract target a b c d denominator aw bw cw dw denWidth qWidth)=
      14*(aw*bw+cw*dw)+TargetBudget.divisionCore (qWidth+1) denWidth := by
  cases subtract <;> simp only [quotientBlockAnnotations,coreCost,core,Bool.false_eq_true,ite_false,ite_true,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> ring

theorem quotientBlock_widths (subtract : Bool) (target a b c d denominator : Cell)
    (aw bw cw dw denWidth qWidth : Nat)
    (ha : aw≤141) (hb : bw≤141) (hc : cw≤141) (hd : dw≤141) (hden : denWidth≤141) (hq : qWidth≤141) :
    WidthBound (quotientBlockAnnotations subtract target a b c d denominator aw bw cw dw denWidth qWidth) 300 := by
  intro call widths member
  simp only [quotientBlockAnnotations,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with equal|equal|equal|equal|equal
  all_goals cases equal
  all_goals try dsimp only
  all_goals omega

end HermiteSVP.Lll.CellProfileCost64
