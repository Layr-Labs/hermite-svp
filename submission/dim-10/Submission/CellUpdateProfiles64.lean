import Submission.CellProfiles64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
namespace HermiteSVP.Lll.CellProfileCost64
open CellHeap64 CellPlan64 CellLayout64 CellStaging64 CellReduction64 CellOperationSafety64
open CellSafety64 (Digits)

def updateAnnotations (target source : Cell) (sourceWidth currentWidth : Nat) : Annotated :=
  [(.mul (wide 0) quotient source,⟨73,sourceWidth,0⟩),
   (.sub (wide 1) target (wide 0),⟨currentWidth,73+sourceWidth,0⟩),
   (.copy target (wide 1),⟨max currentWidth (73+sourceWidth)+1,0,0⟩)]

theorem updateAnnotations_calls (target source : Cell) (sourceWidth currentWidth : Nat) :
    calls (updateAnnotations target source sourceWidth currentWidth)=
      [.mul (wide 0) quotient source,.sub (wide 1) target (wide 0),.copy target (wide 1)] := rfl

theorem update_profiles (values : Heap) (target source : Cell) (sourceWidth currentWidth : Nat)
    (targetKind : target.kind≠.wide) (sourceKind : source.kind≠.wide)
    (q : Digits (values quotient) 73) (a : Digits (values source) sourceWidth)
    (b : Digits (values target) currentWidth) : Profiles (updateAnnotations target source sourceWidth currentWidth) values := by
  have different : target≠wide 0 := not_wide target targetKind 0
  have different' : target≠⟨.wide,0⟩ := different
  have product := digits_mul q a
  have result := digits_sub b product
  simp only [updateAnnotations,Profiles,Profile]
  refine ⟨⟨q,a⟩,⟨?_,?_⟩,?_,True.intro⟩
  · change Digits (executeCall values (.mul (wide 0) quotient source) target) currentWidth
    rw [executeCall_frame _ (.mul (wide 0) quotient source) target different];exact b
  · simpa [executeCall,Call.target,Call.result,CellHeap64.assign] using product
  · simpa [executeCall,Call.target,Call.result,CellHeap64.assign,wide,different'] using result

theorem update_core (target source : Cell) (sourceWidth currentWidth : Nat) :
    coreCost (updateAnnotations target source sourceWidth currentWidth)=14*(73*sourceWidth) := rfl

theorem update_widths (target source : Cell) (sourceWidth currentWidth : Nat)
    (sourceSmall : sourceWidth≤141) (currentSmall : currentWidth≤213)
    (call : Call) (widths : Widths) (member : (call,widths)∈updateAnnotations target source sourceWidth currentWidth) :
    widths.left≤300 ∧ widths.right≤300 := by
  simp only [updateAnnotations,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with equal|equal|equal
  all_goals cases equal
  all_goals try dsimp only
  all_goals omega

end HermiteSVP.Lll.CellProfileCost64
