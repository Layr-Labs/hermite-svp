import Submission.Initializer64SafetyBase

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace HermiteSVP.Lll.Initializer64Safety
open Initializer64
open CellSafety64 (Digits)
open TargetSchurBounds (sigmaCap)

def Coefficients (i j : Nat) (heap : Heap) : Prop :=
  ∀r c,r ≤ i → c < j → |heap (.nu r c)| ≤ TargetBounds.A^(c+1)
def Pivots (j : Nat) (heap : Heap) : Prop := ∀p,p < j → 0 < heap (.nu p p)

theorem coefficient_digits (i j r c : Nat) (heap : Heap) (small : i ≤ 1023) (lower : j ≤ i)
    (bounded : Coefficients i j heap) (row : r ≤ i) (col : c < j) : Digits (heap (.nu r c)) 35137 := by
  have bound := bounded r c row col
  have exponent : 1098*(c+1) < 32*35137 := by omega
  have power : TargetBounds.A^(c+1) < (2:Int)^(32*35137) := by
    rw [TargetBounds.A,← pow_mul]
    exact pow_lt_pow_right₀ (by decide) exponent
  exact digits_of_bits _ (32*35137) 35137 (by decide) (by omega) (bound.trans_lt power)

theorem sigma_digits (p : Nat) (value : Int) (small : p ≤ 1022) (bound : |value| ≤ sigmaCap p) : Digits value 17972131 :=
  digits_of_bits _ 575108169 17972131 (by decide) (by decide) (bound.trans_lt (TargetSchurBounds.sigmaCap_bound p small))

theorem digits_product {a b : Int} {m n : Nat} (ha : Digits a m) (hb : Digits b n) : Digits (a*b) (m+n) := by
  have positive := ha.1
  refine ⟨by omega,?_⟩
  simpa only [Nat.mul_add] using ha.2.mul hb.2

theorem sigmaStep_safe (i j p : Nat) (heap : Heap) (small : i ≤ 1023) (lower : j ≤ i)
    (positive : 1 ≤ p) (index : p < j) (bounded : Coefficients i j heap) (pivots : Pivots j heap)
    (accumulator : |heap (.wide 0)| ≤ sigmaCap (p-1)) :
    SafeCalls (sigmaStep i j p) heap ∧
      |executeCalls (sigmaStep i j p) heap (.wide 0)| ≤ sigmaCap p := by
  have pp := bounded p p (by omega) index
  have ip := bounded i p (by omega) index
  have jp := bounded j p lower index
  have exponent : p-1+2=p+1 := by omega
  have successor : p-1+1=p := by omega
  have sumBudget := TargetSchurBounds.sigma_product_budget (p-1)
    (heap (.nu p p)) (heap (.wide 0)) (heap (.nu i p)) (heap (.nu j p))
    (by simpa only [exponent] using pp) accumulator
    (by simpa only [exponent] using ip) (by simpa only [exponent] using jp)
  rw [successor] at sumBudget
  have firstBound : |heap (.nu p p)*heap (.wide 0)| ≤ sigmaCap p := by
    nlinarith [abs_nonneg (heap (.nu i p)*heap (.nu j p))]
  have secondBound : |heap (.nu i p)*heap (.nu j p)| ≤ sigmaCap p := by
    nlinarith [abs_nonneg (heap (.nu p p)*heap (.wide 0))]
  have numeratorBound : |heap (.nu p p)*heap (.wide 0)+heap (.nu i p)*heap (.nu j p)| ≤ sigmaCap p :=
    (abs_add_le _ _).trans sumBudget
  have dpp := coefficient_digits i j p p heap small lower bounded (by omega) index
  have dip := coefficient_digits i j i p heap small lower bounded (by omega) index
  have djp := coefficient_digits i j j p heap small lower bounded lower index
  have before := sigma_digits (p-1) (heap (.wide 0)) (by omega) accumulator
  have first := sigma_digits p _ (by omega) firstBound
  have second := sigma_digits p _ (by omega) secondBound
  have numerator := digits_mono (sigma_digits p _ (by omega) numeratorBound) (show 17972131 ≤ 18022400 by decide)
  have denominator := pivots (p-1) (by omega)
  refine ⟨?_,?_⟩
  · simp only [sigmaStep,SafeCalls]
    refine ⟨?_,?_,?_,?_,True.intro⟩
    · exact ⟨35137,17972131,dpp,before,by decide⟩
    · simpa [NumericSafe,executeCall,Call.target,Call.result,capacity,Cell.toLayout,CellLayout64.Kind.capacity]
        using (show ∃m n,Digits (heap (.nu i p)) m ∧ Digits (heap (.nu j p)) n ∧ m+n ≤ 18022400
          from ⟨35137,35137,dip,djp,by decide⟩)
    · simpa [NumericSafe,executeCall,Call.target,Call.result,capacity,Cell.toLayout,CellLayout64.Kind.capacity]
        using (show ∃m n,Digits (heap (.nu p p)*heap (.wide 0)) m ∧
          Digits (heap (.nu i p)*heap (.nu j p)) n ∧ max m n+1 ≤ 18022400
          from ⟨17972131,17972131,first,second,by decide⟩)
    · simpa [NumericSafe,executeCall,Call.target,Call.result,capacity,Cell.toLayout,CellLayout64.Kind.capacity]
        using And.intro numerator denominator
  · rw [sigmaStep_accumulator]
    have division : |(heap (.nu p p)*heap (.wide 0)+heap (.nu i p)*heap (.nu j p))/heap (.nu (p-1) (p-1))| ≤
        |heap (.nu p p)*heap (.wide 0)+heap (.nu i p)*heap (.nu j p)| := by
      rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
      exact_mod_cast Int.natAbs_ediv_le_natAbs _ _
    exact division.trans numeratorBound

theorem sigmaRange_safe (i j count p : Nat) (heap : Heap) (small : i ≤ 1023) (lower : j ≤ i)
    (positive : 1 ≤ p) (inside : p+count ≤ j) (bounded : Coefficients i j heap) (pivots : Pivots j heap)
    (accumulator : |heap (.wide 0)| ≤ sigmaCap (p-1)) :
    SafeCalls ((List.range' p count).flatMap (sigmaStep i j)) heap ∧
      |executeCalls ((List.range' p count).flatMap (sigmaStep i j)) heap (.wide 0)| ≤ sigmaCap (p+count-1) := by
  induction count generalizing p heap with
  | zero => simpa [SafeCalls,executeCalls] using accumulator
  | succ count ih =>
    have first := sigmaStep_safe i j p heap small lower positive (by omega) bounded pivots accumulator
    have afterBound : Coefficients i j (executeCalls (sigmaStep i j p) heap) := by
      intro r c hr hc
      rw [sigmaStep_nu]
      exact bounded r c hr hc
    have afterPivots : Pivots j (executeCalls (sigmaStep i j p) heap) := by
      intro r hr
      rw [sigmaStep_nu]
      exact pivots r hr
    have next := ih (p+1) _ (by omega) (by omega) afterBound afterPivots (by simpa using first.2)
    have split : (List.range' p (count+1)).flatMap (sigmaStep i j)=
        sigmaStep i j p++(List.range' (p+1) count).flatMap (sigmaStep i j) := by simp [List.range'_succ]
    rw [split,executeCalls_append]
    refine ⟨(safe_append _ _ _).mpr ⟨first.1,next.1⟩,?_⟩
    convert next.2 using 1 <;> congr 1 <;> omega

theorem sigmaRun_safe (i j : Nat) (heap : Heap) (small : i ≤ 1023) (lower : j ≤ i) (positive : 0 < j)
    (bounded : Coefficients i j heap) (pivots : Pivots j heap) :
    NumericSafe (.mul (.wide 0) (.nu i 0) (.nu j 0)) heap ∧
      SafeCalls ((List.range' 1 (j-1)).flatMap (sigmaStep i j)) (sigmaStart i j heap) ∧
      Digits (sigmaRun i j heap (.wide 0)) 17972131 := by
  have left := coefficient_digits i j i 0 heap small lower bounded (by omega) positive
  have right := coefficient_digits i j j 0 heap small lower bounded lower positive
  have initial : |heap (.nu i 0)*heap (.nu j 0)| ≤ sigmaCap 0 := by
    have a := bounded i 0 (by omega) positive
    have b := bounded j 0 lower positive
    have product := mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)
    simpa [abs_mul,TargetSchurBounds.sigmaCap,TargetSchurBounds.sigmaExponent,pow_two] using product
  have coefficients : Coefficients i j (sigmaStart i j heap) := by
    intro r c hr hc
    simpa [sigmaStart,executeCall,Call.target,Call.result] using bounded r c hr hc
  have diagonal : Pivots j (sigmaStart i j heap) := by
    intro p hp
    simpa [sigmaStart,executeCall,Call.target,Call.result] using pivots p hp
  have accumulator : |sigmaStart i j heap (.wide 0)| ≤ sigmaCap (1-1) := by
    simpa [sigmaStart,executeCall,Call.target,Call.result] using initial
  have run := sigmaRange_safe i j (j-1) 1 (sigmaStart i j heap) small lower (by decide) (by omega)
    coefficients diagonal accumulator
  refine ⟨⟨35137,35137,left,right,by decide⟩,run.1,?_⟩
  apply sigma_digits (j-1) _ (by omega)
  have index : 1+(j-1)-1=j-1 := by omega
  simpa only [index,sigmaRun] using run.2

theorem schurCell_safe (i j : Nat) (heap : Heap) (small : i ≤ 1023) (lower : j ≤ i)
    (bounded : Coefficients i j heap) (pivots : Pivots j heap) (gram : Digits (heap (.gram i j)) 35)
    (result : Digits (executeCalls (schurCell i j) heap (.nu i j)) 35137) : SafeCalls (schurCell i j) heap := by
  by_cases zero : j=0
  · subst j
    exact ⟨digits_mono gram (show 35 ≤ 35137 by decide),True.intro⟩
  · have positive : 0 < j := by omega
    have run := sigmaRun_safe i j heap small lower positive bounded pivots
    have prior := coefficient_digits i j (j-1) (j-1) heap small lower bounded (by omega) (by omega)
    have product : Digits (heap (.nu (j-1) (j-1))*heap (.gram i j)) 35172 := digits_product prior gram
    have finalValue : Digits (heap (.nu (j-1) (j-1))*heap (.gram i j)-sigma i j heap) 35137 := by
      simpa only [schurCell_value_int,if_neg zero] using result
    have nuFrame := sigmaRun_frame i j heap (.nu (j-1) (j-1)) (by intro k;simp)
    have gramFrame := sigmaRun_frame i j heap (.gram i j) (by intro k;simp)
    have finish : SafeCalls [.mul (.wide 1) (.nu (j-1) (j-1)) (.gram i j),
        .sub (.wide 2) (.wide 1) (.wide 0),.copy (.nu i j) (.wide 2)] (sigmaRun i j heap) := by
      simp only [SafeCalls]
      refine ⟨?_,?_,?_,True.intro⟩
      · exact ⟨35137,35,by simpa only [nuFrame] using prior,by simpa only [gramFrame] using gram,by decide⟩
      · simpa [NumericSafe,executeCall,Call.target,Call.result,capacity,Cell.toLayout,CellLayout64.Kind.capacity,nuFrame,gramFrame]
          using (show ∃m n,Digits (heap (.nu (j-1) (j-1))*heap (.gram i j)) m ∧
            Digits (sigmaRun i j heap (.wide 0)) n ∧ max m n+1 ≤ 18022400 from ⟨35172,17972131,product,run.2.2,by decide⟩)
      · simpa [NumericSafe,executeCall,Call.target,Call.result,capacity,Cell.toLayout,CellLayout64.Kind.capacity,
          nuFrame,gramFrame,sigmaRun_accumulator] using finalValue
    rw [schurCell,if_neg zero,safe_append,safe_append]
    exact ⟨⟨⟨run.1,True.intro⟩,run.2.1⟩,finish⟩

end HermiteSVP.Lll.Initializer64Safety
