import Submission.CellOperationSafety64
import Submission.CellSwap64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.CellSwapOperationSafety64
open CellHeap64 CellPlan64 CellLayout64 CellInitializerSafety64 CellSwap64 CellStaging64
open CellOperationSafety64
open CellSafety64 (Digits)

def quotientBlock (subtract : Bool) (target a b c d denominator : Cell) : List Call :=
  [.mul (wide 0) a b,.mul (wide 1) c d,
   if subtract then .sub (wide 2) (wide 0) (wide 1) else .add (wide 2) (wide 0) (wide 1),
   .floor (wide 0) (wide 2) denominator,.copy target (wide 0)]
def numerator (subtract : Bool) (a b c d : Int) : Int := if subtract then a*b-c*d else a*b+c*d

theorem quotientBlock_safe (values : Heap) (subtract : Bool) (target a b c d denominator : Cell)
    (targetPlaced : target.placed) (aPlaced : a.placed) (bPlaced : b.placed)
    (cPlaced : c.placed) (dPlaced : d.placed) (denPlaced : denominator.placed)
    (aKind : a.kind≠.wide) (bKind : b.kind≠.wide) (cKind : c.kind≠.wide) (dKind : d.kind≠.wide)
    (denKind : denominator.kind≠.wide)
    (aEff : 85 ≤ CellSafety64.effCap a.kind) (bEff : 85 ≤ CellSafety64.effCap b.kind)
    (cEff : 85 ≤ CellSafety64.effCap c.kind) (dEff : 85 ≤ CellSafety64.effCap d.kind)
    (denEff : 85 ≤ CellSafety64.effCap denominator.kind)
    (aBits : Digits (values a) 85) (bBits : Digits (values b) 85)
    (cBits : Digits (values c) 85) (dBits : Digits (values d) 85)
    (denBits : Digits (values denominator) 85)
    (positive : 0 < values denominator)
    (result : Digits (numerator subtract (values a) (values b) (values c) (values d)/values denominator) (CellSafety64.effCap target.kind)) :
    AllSafeEff (quotientBlock subtract target a b c d denominator) values := by
  have a0 : a≠⟨.wide,0⟩ := not_wide a aKind 0
  have b0 : b≠⟨.wide,0⟩ := not_wide b bKind 0
  have c0 : c≠⟨.wide,0⟩ := not_wide c cKind 0
  have c1 : c≠⟨.wide,1⟩ := not_wide c cKind 1
  have d0 : d≠⟨.wide,0⟩ := not_wide d dKind 0
  have d1 : d≠⟨.wide,1⟩ := not_wide d dKind 1
  have dn0 : denominator≠⟨.wide,0⟩ := not_wide denominator denKind 0
  have dn1 : denominator≠⟨.wide,1⟩ := not_wide denominator denKind 1
  have dn2 : denominator≠⟨.wide,2⟩ := not_wide denominator denKind 2
  have w0 : (wide 0).placed := by change 0 < 4;decide
  have w1 : (wide 1).placed := by change 1 < 4;decide
  have w2 : (wide 2).placed := by change 2 < 4;decide
  have pBits := digits_mul aBits bBits
  have qBits := digits_mul cBits dBits
  have sumBits : Digits (numerator subtract (values a) (values b) (values c) (values d)) 171 := by
    cases subtract <;> simp only [numerator,Bool.false_eq_true,ite_false,ite_true]
    · exact digits_add pBits qBits
    · exact digits_sub pBits qBits
  have wideBits := Initializer64Safety.digits_mono sumBits (show 171≤174 by decide)
  have denWide : Digits (values denominator) (CellSafety64.effCap denominator.kind) := denBits.mono denEff
  have resMin : Digits (numerator subtract (values a) (values b) (values c) (values d)/values denominator) (min 174 (CellSafety64.effCap target.kind)) :=
    result.mono (by
      have hle : CellSafety64.effCap target.kind ≤ 174 := by cases h : target.kind <;> simp [CellSafety64.effCap]
      omega)
  cases subtract <;> simp only [quotientBlock,Bool.false_eq_true,ite_false,ite_true,AllSafeEff]
  all_goals refine ⟨⟨w0,?_⟩,⟨w1,?_⟩,⟨w2,?_⟩,⟨w0,?_⟩,⟨targetPlaced,?_⟩,True.intro⟩
  all_goals first
  | exact ⟨aPlaced,bPlaced,Ne.symm a0,Ne.symm b0,85,85,aBits,bBits,aEff,bEff,by decide⟩
  | simpa [CellSafety64.FitsEff,CellSafety64.effCap,executeCall,Call.target,Call.result,CellHeap64.assign,c0,d0,wide]
      using (show c.placed ∧ d.placed ∧ wide 1≠c ∧ wide 1≠d ∧
        ∃m n,Digits (values c) m ∧ Digits (values d) n ∧ m≤CellSafety64.effCap c.kind ∧ n≤CellSafety64.effCap d.kind ∧ m+n≤174
        from ⟨cPlaced,dPlaced,Ne.symm c1,Ne.symm d1,85,85,cBits,dBits,cEff,dEff,by decide⟩)
  | simpa [CellSafety64.FitsEff,CellSafety64.effCap,executeCall,Call.target,Call.result,CellHeap64.assign,wide,c0,d0]
      using (show (wide 0).placed ∧ (wide 1).placed ∧ wide 2≠⟨.wide,0⟩ ∧ wide 2≠⟨.wide,1⟩ ∧
        ∃m n,Digits (values a*values b) m ∧ Digits (values c*values d) n ∧ m≤174 ∧ n≤174 ∧ max m n+1≤174
        from ⟨w0,w1,by decide,by decide,170,170,pBits,qBits,by decide,by decide,by decide⟩)
  | simpa [CellSafety64.FitsEff,CellSafety64.effCap,executeCall,Call.target,Call.result,CellHeap64.assign,dn0,dn1,dn2,wide,c0,d0,numerator]
      using (show (wide 2).placed ∧ denominator.placed ∧ wide 0≠⟨.wide,2⟩ ∧ wide 0≠denominator ∧
        Digits (numerator _ (values a) (values b) (values c) (values d)) 174 ∧
        Digits (values denominator) (CellSafety64.effCap denominator.kind) ∧ 0<values denominator
        from ⟨w2,denPlaced,by decide,Ne.symm dn0,wideBits,denWide,positive⟩)
  | simpa [CellSafety64.FitsEff,CellSafety64.effCap,executeCall,Call.target,Call.result,CellHeap64.assign,dn0,dn1,dn2,wide,c0,d0,numerator]
      using And.intro w0 resMin

theorem quotientBlock_frame (values : Heap) (subtract : Bool) (target a b c d denominator cell : Cell)
    (notWide : cell.kind≠.wide) (notTarget : cell≠target) :
    executeCalls (quotientBlock subtract target a b c d denominator) values cell=values cell := by
  apply executeCalls_frame
  intro call member
  cases subtract <;> simp only [quotientBlock,Bool.false_eq_true,ite_false,ite_true,List.mem_cons,List.not_mem_nil,or_false] at member
  all_goals rcases member with rfl|rfl|rfl|rfl|rfl
  all_goals first
  | exact notTarget
  | intro equal;exact notWide (congrArg Cell.kind equal)

end HermiteSVP.Lll.CellSwapOperationSafety64
