import Submission.Initializer64ProfilesBase

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.Initializer64Profiles
open TargetBudget (determinantDigits sigmaDigits)

def gramStep (i j k : Nat) : Annotated :=
  [(.mul (.wide 1) (.basis i k) (.basis j k),⟨1,1,0⟩),
   (.add (.wide 2) (.wide 0) (.wide 1),⟨3,2,0⟩),(.copy (.wide 0) (.wide 2),⟨3,0,0⟩)]
def gramCell (n i j : Nat) : Annotated :=
  [(.zero (.wide 0),⟨0,0,0⟩)]++(List.range n).flatMap (gramStep i j)++
    [(.copy (.gram i j) (.wide 0),⟨3,0,0⟩)]
def gramPlan (n : Nat) : Annotated :=
  (List.range n).flatMap (fun i => (List.range n).flatMap (gramCell n i))
def sigmaStep (i j p : Nat) : Annotated :=
  [(.mul (.wide 1) (.nu p p) (.wide 0),⟨determinantDigits (p+1),sigmaDigits (p-1),0⟩),
   (.mul (.wide 2) (.nu i p) (.nu j p),⟨determinantDigits (p+1),determinantDigits (p+1),0⟩),
   (.add (.wide 3) (.wide 1) (.wide 2),⟨sigmaDigits p,sigmaDigits p,0⟩),
   (.floor (.wide 0) (.wide 3) (.nu (p-1) (p-1)),⟨sigmaDigits p,determinantDigits p,sigmaDigits p⟩)]
def schurCell (i j : Nat) : Annotated :=
  if j=0 then [(.copy (.nu i 0) (.gram i 0),⟨3,0,0⟩)]
  else [(.mul (.wide 0) (.nu i 0) (.nu j 0),⟨determinantDigits 1,determinantDigits 1,0⟩)]++
    (List.range' 1 (j-1)).flatMap (sigmaStep i j)++
    [(.mul (.wide 1) (.nu (j-1) (j-1)) (.gram i j),⟨determinantDigits j,3,0⟩),
     (.sub (.wide 2) (.wide 1) (.wide 0),⟨determinantDigits (j+1),sigmaDigits (j-1),0⟩),
     (.copy (.nu i j) (.wide 2),⟨determinantDigits (j+1),0,0⟩)]
def zeroNu (n : Nat) : Annotated :=
  (List.range n).flatMap (fun i => (List.range n).map (fun j => (.zero (.nu i j),⟨0,0,0⟩)))
def schurPlan (n : Nat) : Annotated :=
  zeroNu n++(List.range n).flatMap (fun i => (List.range (i+1)).flatMap (schurCell i))
def determinantPlan (n : Nat) : Annotated :=
  [(.one (.determinant 0),⟨0,0,0⟩)]++(List.range n).map
    (fun i => (.copy (.determinant (i+1)) (.nu i i),⟨determinantDigits (i+1),0,0⟩))
def plan (n : Nat) : Annotated := gramPlan n++schurPlan n++determinantPlan n

theorem calls_flatMap {α : Type} (items : List α) (body : α → Annotated) :
    calls (items.flatMap body)=items.flatMap (fun item => calls (body item)) := by
  simp [calls,List.map_flatMap]
@[simp] theorem gramStep_calls (i j k : Nat) : calls (gramStep i j k)=Initializer64.gramStep i j k := rfl
@[simp] theorem gramCell_calls (n i j : Nat) : calls (gramCell n i j)=Initializer64.gramCell n i j := by
  simp only [gramCell,calls_append,calls_flatMap,gramStep_calls]
  rfl
@[simp] theorem gramPlan_calls (n : Nat) : calls (gramPlan n)=Initializer64.gramPlan n := by
  simp only [gramPlan,calls_flatMap,gramCell_calls]
  rfl
@[simp] theorem sigmaStep_calls (i j p : Nat) : calls (sigmaStep i j p)=Initializer64.sigmaStep i j p := rfl
@[simp] theorem schurCell_calls (i j : Nat) : calls (schurCell i j)=Initializer64.schurCell i j := by
  by_cases zero : j=0
  · simp [schurCell,Initializer64.schurCell,zero,calls]
  · simp only [schurCell,Initializer64.schurCell,if_neg zero,calls_append,calls_flatMap,sigmaStep_calls]
    rfl
@[simp] theorem zeroNu_calls (n : Nat) : calls (zeroNu n)=Initializer64.zeroNu n := by
  simp [zeroNu,Initializer64.zeroNu,calls,List.map_flatMap,List.map_map,Function.comp_def]
@[simp] theorem schurPlan_calls (n : Nat) : calls (schurPlan n)=Initializer64.schurPlan n := by
  simp only [schurPlan,calls_append,zeroNu_calls,calls_flatMap,schurCell_calls]
  rfl
@[simp] theorem determinantPlan_calls (n : Nat) : calls (determinantPlan n)=Initializer64.determinantPlan n := by
  simp [determinantPlan,Initializer64.determinantPlan,calls,List.map_map,Function.comp_def]
@[simp] theorem plan_calls (n : Nat) : calls (plan n)=Initializer64.plan n := by
  simp only [plan,calls_append,gramPlan_calls,schurPlan_calls,determinantPlan_calls]
  rfl

end HermiteSVP.Lll.Initializer64Profiles
