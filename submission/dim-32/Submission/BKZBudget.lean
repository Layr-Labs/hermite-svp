import Submission.BKZFinalCost
import Submission.GenFPSVPMain
namespace HermiteSVP.Gen
open HermiteSVP.FP HermiteSVP.BKZ
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

def bkElemRow : Nat → List Nat
  | 0 => [1]
  | n+1 => let old := bkElemRow n
    (List.range (n+2)).map (fun m => if m=0 then 1 else old.getD m 0 + bkFinalAxis n * old.getD (m-1) 0)

def bkElemN (n m : Nat) : Nat := (bkElemRow n).getD m 0

theorem bkElemRow_length (n : Nat) : (bkElemRow n).length=n+1 := by cases n <;> simp [bkElemRow]

theorem bkElemN_zero (n : Nat) : bkElemN n 0=1 := by
  cases n <;> simp [bkElemN,bkElemRow,List.getD_eq_getElem?_getD]

theorem bkElemN_succ {n m : Nat} (hm : m ≤ n) :
    bkElemN (n+1) (m+1)=bkElemN n (m+1)+bkFinalAxis n*bkElemN n m := by
  simp [bkElemN,bkElemRow,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,show m+1<n+2 by omega]

theorem eSym_above_length (xs : List ℝ) (m : Nat) (hm : xs.length<m) : eSym xs m=0 := by
  induction xs generalizing m with
  | nil => cases m <;> simp_all [eSym]
  | cons a xs ih =>
    cases m with
    | zero => simp at hm
    | succ m => simp only [eSym]; rw [ih _ (by simp at hm; omega),ih _ (by simp at hm; omega)]; ring

theorem bkElemN_spec (n m : Nat) :
    eSym (bkAxes bkFinalAxis n) m=(bkElemN n m:ℝ)/(1000:ℝ)^m := by
  induction n generalizing m with
  | zero =>
    cases m <;> simp [bkElemN,bkElemRow,bkAxes,eSym,List.getD_eq_getElem?_getD]
  | succ n ih =>
    by_cases hm : m ≤ n+1
    · cases m with
      | zero => simp [eSym_zero,bkElemN_zero]
      | succ m =>
        rw [bkAxes,eSym,ih (m+1),ih m,bkElemN_succ (by omega)]
        push_cast
        rw [pow_succ]
        field_simp
    · rw [eSym_above_length _ _ (by rw [bkAxes_length]; omega)]
      unfold bkElemN
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [bkElemRow_length]; omega)]
      simp

def bkFinalBudget (k : Nat) : Nat :=
  cyEnInit k + ∑ m ∈ Finset.range (k+1),
    natCdiv (k*bkCostM (cyEnFresh k) (cyEnTryLeaf k) cyEnTryInt cyEnTryFailCost cyEnTailUp *
      bkWeightN m * bkElemN k m) (bkWeightD m*1000^m)

theorem bkFinalBudget_spec {k : Nat} {B E : Fin k → Fin k → Int} (hk : 0<k) (hk24 : k ≤ 32)
    (trace : LLLGSOTrace B E) (hd : (Matrix.of B).det ≠ 0)
    (axes : ∀ r (hr : r<k), Real.sqrt ((gsSqQ B 0 hk:ℝ)/(gsSqQ B r hr:ℝ)) ≤ (bkAxisMilli (r+1):ℝ)/1000) :
    cyEnBlock (bkActualAxis E (gsSqQ B 0 hk:ℝ)) k ≤ bkFinalBudget k := by
  let A := bkActualAxis E (gsSqQ B 0 hk:ℝ)
  let M := bkCostM (cyEnFresh k) (cyEnTryLeaf k) cyEnTryInt cyEnTryFailCost cyEnTailUp
  have he := bkz_total_sym_bound A (cyEnFresh k) (cyEnTryLeaf k) cyEnTryInt cyEnTryFailCost cyEnTailUp
    k hk hk24 (fun r _ => bkActualAxis_ge E _ r)
  suffices (cyEnBlock A k:ℝ) ≤ (bkFinalBudget k:ℝ) by exact_mod_cast this
  unfold cyEnBlock bkFinalBudget
  push_cast
  apply add_le_add_right
  apply he.trans
  change (k:ℝ)*M*∑ m ∈ Finset.range (k+1), bkE A k m  ≤  _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  have hs := bkz_final_sym hk hk24 trace hd axes m
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (k:ℝ)*M)).trans
  unfold bkE bkWeight
  rw [bkElemN_spec]
  have hdiv : 0<bkWeightD m*1000^m := by have := bkWeightD_pos m; positivity
  have hc := bkzCdiv_spec (k*M*bkWeightN m*bkElemN k m) (bkWeightD m*1000^m) hdiv
  change _  ≤  (bkzCdiv (k*M*bkWeightN m*bkElemN k m) (bkWeightD m*1000^m):ℝ)
  have hcR : (k:ℝ)*M*bkWeightN m*bkElemN k m  ≤  (bkWeightD m:ℝ)*1000^m*(bkzCdiv (k*M*bkWeightN m*bkElemN k m) (bkWeightD m*1000^m):ℝ) := by exact_mod_cast hc
  rw [show (k:ℝ)*M*((bkWeightN m:ℝ)/bkWeightD m*((bkElemN k m:ℝ)/1000^m)) =
    ((k:ℝ)*M*bkWeightN m*bkElemN k m)/((bkWeightD m:ℝ)*1000^m) by ring]
  exact (div_le_iff₀ (by exact_mod_cast hdiv : (0:ℝ)<(bkWeightD m:ℝ)*1000^m)).mpr (by simpa [mul_comm] using hcR)

def bkMaxSwaps (k : Nat) : Nat := fpParams32.e_half*(53*(k*(k-1)/2))
def cyBKZSVP (k inL outL : Nat) : Nat :=
  66+6*FP_L_W+(k*(15+k*(30+(7+9*max inL FP_L_B)))+2)+
  (20+cyFPLLL k (2*bkMaxSwaps k+k)+cyBKZRanks k k+
    cyFPLLL k (2*bkMaxSwaps k+k)+bkFinalBudget k+10)+
  (k*cyRecC k outL+2)+(20+(7+9*max FP_L_B outL))+4

#print axioms bkFinalBudget_spec
end HermiteSVP.Gen
