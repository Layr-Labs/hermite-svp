import Submission.Initializer64Gram

namespace HermiteSVP.Lll.Initializer64
open Hex.GramSchmidt.Int
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

def grid (cell : Nat → Nat → Cell) (n : Nat) (heap : Heap) : Array (Array Int) :=
  Array.ofFn (fun i : Fin n => Array.ofFn (fun j : Fin n => heap (cell i.val j.val)))
theorem grid_entry (cell : Nat → Nat → Cell) (n i j : Nat) (heap : Heap) (hi : i < n) (hj : j < n) :
    getArrayEntry (grid cell n heap) i j=heap (cell i j) := by simp [grid,getArrayEntry,hi,hj]
theorem grid_congr (cell : Nat → Nat → Cell) (n : Nat) (left right : Heap)
    (same : ∀i j,i < n → j < n → left (cell i j)=right (cell i j)) : grid cell n left=grid cell n right := by
  apply congrArg Array.ofFn
  funext i
  apply congrArg Array.ofFn
  funext j
  exact same i.val j.val i.isLt j.isLt

def sigma (i j : Nat) (heap : Heap) : Int :=
  (List.range' 1 (j-1)).foldl (fun total p =>
    (heap (.nu p p)*total+heap (.nu i p)*heap (.nu j p))/heap (.nu (p-1) (p-1)))
    (heap (.nu i 0)*heap (.nu j 0))

theorem sigmaStep_accumulator (i j p : Nat) (heap : Heap) : executeCalls (sigmaStep i j p) heap (.wide 0)=
    (heap (.nu p p)*heap (.wide 0)+heap (.nu i p)*heap (.nu j p))/heap (.nu (p-1) (p-1)) := by
  simp [sigmaStep,executeCalls,executeCall,Call.target,Call.result]
theorem sigmaStep_nu (i j p r c : Nat) (heap : Heap) : executeCalls (sigmaStep i j p) heap (.nu r c)=heap (.nu r c) := by
  simp [sigmaStep,executeCalls,executeCall,Call.target,Call.result]

theorem sigmaSteps_accumulator (ps : List Nat) (i j : Nat) (heap : Heap) :
    executeCalls (ps.flatMap (sigmaStep i j)) heap (.wide 0)=ps.foldl
      (fun total p => (heap (.nu p p)*total+heap (.nu i p)*heap (.nu j p))/heap (.nu (p-1) (p-1))) (heap (.wide 0)) := by
  induction ps generalizing heap with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,executeCalls_append,ih,List.foldl_cons,sigmaStep_accumulator]
    apply List.foldl_congr
    intro total index member
    rw [sigmaStep_nu,sigmaStep_nu,sigmaStep_nu,sigmaStep_nu]

theorem sigmaSteps_frame (ps : List Nat) (i j : Nat) (heap : Heap) (cell : Cell)
    (kind : ∀k,cell≠.wide k) : executeCalls (ps.flatMap (sigmaStep i j)) heap cell=heap cell := by
  apply executeCalls_frame
  intro call member
  simp only [sigmaStep,List.mem_flatMap,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
  aesop (add simp [Call.target])

def sigmaStart (i j : Nat) (heap : Heap) : Heap := executeCall heap (.mul (.wide 0) (.nu i 0) (.nu j 0))
def sigmaRun (i j : Nat) (heap : Heap) : Heap := executeCalls ((List.range' 1 (j-1)).flatMap (sigmaStep i j)) (sigmaStart i j heap)

theorem sigmaRun_accumulator (i j : Nat) (heap : Heap) : sigmaRun i j heap (.wide 0)=sigma i j heap := by
  rw [sigmaRun,sigmaSteps_accumulator]
  simp [sigmaStart,executeCall,Call.target,Call.result,sigma]
theorem sigmaRun_frame (i j : Nat) (heap : Heap) (cell : Cell) (kind : ∀k,cell≠.wide k) : sigmaRun i j heap cell=heap cell := by
  rw [sigmaRun,sigmaSteps_frame _ i j _ cell kind]
  exact executeCall_frame heap _ cell (kind 0)

theorem schurCell_value_int (i j : Nat) (heap : Heap) : executeCalls (schurCell i j) heap (.nu i j)=
    if j=0 then heap (.gram i 0) else heap (.nu (j-1) (j-1))*heap (.gram i j)-sigma i j heap := by
  by_cases first : j=0
  · subst j;simp [schurCell,executeCalls,executeCall,Call.target,Call.result]
  · simp only [schurCell,first,ite_false]
    rw [executeCalls_append,executeCalls_append]
    change executeCalls [.mul (.wide 1) (.nu (j-1) (j-1)) (.gram i j),.sub (.wide 2) (.wide 1) (.wide 0),.copy (.nu i j) (.wide 2)] (sigmaRun i j heap) (.nu i j)=_
    simp only [executeCalls,List.foldl_cons,List.foldl_nil,executeCall,Call.target,Call.result,
      Function.update_self,Function.update_of_ne (by decide : Cell.wide 0≠Cell.wide 1),
      Function.update_of_ne (by decide : Cell.wide 1≠Cell.wide 2)]
    rw [sigmaRun_accumulator,sigmaRun_frame _ _ _ (.nu (j-1) (j-1)) (by intro k;simp),sigmaRun_frame _ _ _ (.gram i j) (by intro k;simp)]

theorem schurCell_frame (i j : Nat) (heap : Heap) (cell : Cell)
    (kind : cell≠.nu i j ∧ ∀k,cell≠.wide k) : executeCalls (schurCell i j) heap cell=heap cell := by
  apply executeCalls_frame
  intro call member
  by_cases first : j=0
  · subst j
    simp only [schurCell,ite_true,List.mem_singleton] at member
    subst call;exact kind.1
  · simp only [schurCell,first,ite_false,sigmaStep,List.mem_append,List.mem_flatMap,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
    aesop (add simp [Call.target])

theorem schurSigma_fold (rows : Array (Array Int)) (i j : Nat) :
    schurSigma rows i j=(List.range' 1 (j-1)).foldl
      (fun total p => (getArrayEntry rows p p*total+getArrayEntry rows i p*getArrayEntry rows j p)/getArrayEntry rows (p-1) (p-1))
      (getArrayEntry rows i 0*getArrayEntry rows j 0) := by
  simp [schurSigma,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  rfl

theorem sigma_source (n i j : Nat) (hi : i < n) (hj : j < n) (positive : 0 < j) (heap : Heap) :
    sigma i j heap=schurSigma (grid Cell.nu n heap) i j := by
  rw [schurSigma_fold,grid_entry _ n i 0 _ hi (by omega),grid_entry _ n j 0 _ hj (by omega)]
  unfold sigma
  apply List.foldl_congr
  intro total p member
  have bounds := List.mem_range'.mp member
  have hp : p < n := by omega
  rw [grid_entry _ n p p _ hp hp,grid_entry _ n i p _ hi hp,grid_entry _ n j p _ hj hp,
    grid_entry _ n (p-1) (p-1) _ (by omega) (by omega)]

theorem schurCell_value (n i j : Nat) (hi : i < n) (hj : j ≤ i) (heap : Heap) :
    executeCalls (schurCell i j) heap (.nu i j)=
      schurScaledCoeffEntry (grid Cell.nu n heap) (grid Cell.gram n heap) i j := by
  rw [schurCell_value_int,schurScaledCoeffEntry]
  by_cases first : j=0
  · simp only [first,ite_true]
    exact (grid_entry _ n i 0 _ hi (by omega)).symm
  · simp only [first,ite_false]
    rw [grid_entry _ n (j-1) (j-1) _ (by omega) (by omega),grid_entry _ n i j _ hi (by omega),sigma_source n i j hi (by omega) (by omega)]
end HermiteSVP.Lll.Initializer64
