import Submission.CellSwap64ProfiledExecution

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.CellSwap64ProfiledExecution
open CellLayout64 CellProfileCost64 TargetFullBudget

theorem extra_append (left right : Annotated) (width : Nat) :
    extraCost (left++right) width=extraCost left width+extraCost right width := by
  simp [extraCost]

theorem extra_quotient (subtract : Bool) (target a b c d denominator : Cell)
    (aw bw cw dw denWidth qWidth width : Nat) :
    extraCost (quotientBlockAnnotations subtract target a b c d denominator aw bw cw dw denWidth qWidth) width=
      2*(mulExtra width+2)+(addExtra width+2)+(floorExtra width+2)+(copyExtra width+2) := by
  cases subtract <;> simp only [quotientBlockAnnotations,extraCost,extra,Bool.false_eq_true,ite_false,ite_true,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> ring

theorem extra_prepare (k width : Nat) : extraCost (prepareAnnotations k) width=
    2*(mulExtra width+2)+(addExtra width+2)+(floorExtra width+2)+5*(copyExtra width+2) := by
  rw [prepareAnnotations,extra_append,extra_quotient]
  simp only [savedAnnotations,extraCost,extra,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

theorem extra_coordinate (kind : Kind) (k count : Nat) (widths : Nat → Nat) (width : Nat) :
    extraCost (coordinateAnnotations kind k count widths) width=count*(3*(copyExtra width+2)) := by
  induction count with
  | zero => simp [coordinateAnnotations,extraCost]
  | succ count ih =>
    rw [coordinateAnnotations,List.range_succ,List.flatMap_append,List.flatMap_singleton,extra_append]
    change extraCost (coordinateAnnotations kind k count widths) width+_= _
    rw [ih]
    simp only [coordinateStepAnnotations,extraCost,extra,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring

theorem extra_tailStep (k i width : Nat) : extraCost (tailStepAnnotations k i) width=
    4*(mulExtra width+2)+2*(addExtra width+2)+2*(floorExtra width+2)+3*(copyExtra width+2) := by
  rw [tailStepAnnotations,extra_append,extra_append,previousAnnotations,currentAnnotations,extra_quotient,extra_quotient]
  simp only [extraCost,extra,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

theorem extra_tail (k count width : Nat) : extraCost (tailAnnotations k count) width=
    count*(4*(mulExtra width+2)+2*(addExtra width+2)+2*(floorExtra width+2)+3*(copyExtra width+2)) := by
  induction count with
  | zero => simp [tailAnnotations,extraCost]
  | succ count ih =>
    rw [tailAnnotations,List.range'_concat,Nat.one_mul,List.flatMap_append,List.flatMap_singleton,extra_append,extra_tailStep]
    change extraCost (tailAnnotations k count) width+_= _
    rw [ih];ring

theorem extra_swap (n k width : Nat) : extraCost (swapAnnotations n k) width=
    swapMul n k*(mulExtra width+2)+swapAdd n k*(addExtra width+2)+
      swapCopy n k*(copyExtra width+2)+swapFloor n k*(floorExtra width+2) := by
  rw [swapAnnotations,extra_append,extra_append,extra_append,extra_append,
    extra_prepare,extra_coordinate,extra_coordinate,extra_tail]
  simp only [extraCost,extra,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    swapMul,swapAdd,swapCopy,swapFloor]
  rw [show n-(k+1)=n-k-1 from by omega]
  ring

theorem extra_swap_bound (n k : Nat) (small : n ≤ 64) (positive : 1 ≤ k) (inside : k < n) :
    extraCost (swapAnnotations n k) 300 ≤ 5424897 := by
  obtain ⟨hm,ha,hc,hf⟩ := swap_counts n k small positive inside
  have pm := Nat.mul_le_mul_right (mulExtra 300+2) hm
  have pa := Nat.mul_le_mul_right (addExtra 300+2) ha
  have pc := Nat.mul_le_mul_right (copyExtra 300+2) hc
  have pf := Nat.mul_le_mul_right (floorExtra 300+2) hf
  rw [extra_swap]
  have total := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add pm pa) pc) pf
  norm_num only [mulExtra,addExtra,copyExtra,floorExtra] at total ⊢
  exact total


theorem setup_steps (n k : Nat) : CellSwap64Execution.budget setupSteps n k=
    268+2+n*(84+7)+4+2+(k-1)*(84+7)+4+2+(n-(k+1))*(380+7)+4+24 := rfl

theorem setup_cycles (n k : Nat) : CellSwap64Execution.budget setupCycles n k=
    290+2+n*(90+7)+4+2+(k-1)*(90+7)+4+2+(n-(k+1))*(410+7)+4+26 := rfl

theorem setup_bounds (n k : Nat) (small : n ≤ 64) (positive : 1 ≤ k) (inside : k < n) :
    CellSwap64Execution.budget setupSteps n k ≤ 50000 ∧
      CellSwap64Execution.budget setupCycles n k ≤ 50000 := by
  rw [setup_steps,setup_cycles]
  omega

/-- Uniform swap allowance used by the native iteration budget. -/
def cap : Nat := 14*745529+11729856+swapOverhead

theorem budget_bounds (n k : Nat) (small : n ≤ 64) (positive : 1 ≤ k) (inside : k < n) :
    budget setupSteps n k ≤ cap ∧ budget setupCycles n k ≤ cap := by
  have envelope := cost_envelope (swapAnnotations n k) 300 (swap_widths n k small inside)
  have core := swap_core_bound n k small positive inside
  have extras := extra_swap_bound n k small positive inside
  have setups := setup_bounds n k small positive inside
  have numeric := envelope.trans (Nat.add_le_add core extras)
  constructor
  · exact (Nat.add_le_add setups.1 numeric).trans (by decide)
  · exact (Nat.add_le_add setups.2 numeric).trans (by decide)

theorem cap_value : cap=27651967 := rfl

end HermiteSVP.Lll.CellSwap64ProfiledExecution
