import Submission.TargetBounds
import Submission.IterationBounds

/-! Polynomial native pass counts for full32-bit LLL through cutoff64.
These counts are inputs to a later actual-RV cycle composition, not a cycle certificate. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace HermiteSVP.Lll.TargetIterationBounds
open LLLBounds TargetBounds

 theorem potential_positive {n m : Nat} {state : NativeState n m} (boundary : TargetBounds.Boundary state) :
    0 < loopPotential state := by
  apply Finset.prod_pos
  intro j member
  exact boundary.gram.positive (j+1) (by have := Finset.mem_range.mp member; omega)

 theorem potential_bound {n m : Nat} {state : NativeState n m} (boundary : TargetBounds.Boundary state)
    (small : n ≤ 64) : loopPotential state ≤ 2^141120 := by
  have compare : loopPotential state ≤ ∏ j ∈ Finset.range (n-1), TargetBounds.A^(j+1) := by
    apply Finset.prod_le_prod₀
    · intro j member
      exact (boundary.gram.positive (j+1) (by have := Finset.mem_range.mp member; omega)).le
    · intro j member
      exact boundary.gram.power (j+1) (by have := Finset.mem_range.mp member; omega)
  have sumBound : (∑ j ∈ Finset.range (n-1), (j+1)) ≤ 2016 := by
    calc
      _ ≤ ∑ j ∈ Finset.range 63, (j+1) :=
        Finset.sum_le_sum_of_subset (f := fun j : Nat => j+1) (Finset.range_mono (by omega))
      _ = 2016 := by norm_num [Finset.sum_range_succ]
  calc
    _ ≤ ∏ j ∈ Finset.range (n-1), TargetBounds.A^(j+1) := compare
    _ = TargetBounds.A^(∑ j ∈ Finset.range (n-1), (j+1)) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ TargetBounds.A^2016 := pow_le_pow_right₀ (by norm_num [TargetBounds.A]) sumBound
    _ = 2^141120 := by rw [TargetBounds.A,← pow_mul]

/-- Every actual failed classical Lovász test contracts the changed pivot by3/4. -/
theorem pivot_contraction {n m : Nat} {s : NativeState n m} (h : TargetBounds.Boundary s)
    (k : Fin n) (positive : 0<k.val) (fails : ¬Lovasz s k positive) :
    4*D (s.swapStep k.val) k.castSucc < 3*D s k.castSucc := by
  have denominator := LLLGeometry.state_gram_positive s h.valid h.independent k.castSucc
  have product := swap_pivot_product s h.valid h.independent k positive
  have fail : 4*(D s k.succ*D s (Hex.GramSchmidt.prevRow k positive).castSucc+
      Nu s k (Hex.GramSchmidt.prevRow k positive)^2) < 3*(D s k.castSucc)^2 := lt_of_not_ge fails
  have multiplied : (4*D (s.swapStep k.val) k.castSucc)*D s k.castSucc <
      (3*D s k.castSucc)*D s k.castSucc := by nlinarith
  exact lt_of_mul_lt_mul_right multiplied denominator.le

/-- Exact potential factorization around the one changed determinant. -/
theorem local_potential_around_pivot {n m : Nat} (s : NativeState n m) (k : Fin n) (positive : 0<k.val) :
    loopPotential s = D s k.castSucc *
      ∏ j ∈ (Finset.range (n-1)).erase (k.val-1), dAt s (j+1) := by
  have member : k.val-1 ∈ Finset.range (n-1) := Finset.mem_range.mpr (by omega)
  have factor := Finset.mul_prod_erase (Finset.range (n-1)) (fun j => dAt s (j+1)) member
  have index : k.val-1+1=k.val := by omega
  rw [index] at factor
  have lookup : dAt s k.val=D s k.castSucc := dAt_fin s k.castSucc
  rw [lookup] at factor
  exact factor.symm

/-- The entire positive potential contracts by3/4 on each native swap. -/
theorem swap_contraction {n m : Nat} {s : NativeState n m} (h : TargetBounds.Boundary s)
    (k : Fin n) (positive : 0<k.val) (fails : ¬Lovasz s k positive) :
    4*loopPotential (s.swapStep k.val) < 3*loopPotential s := by
  let others := ∏ j ∈ (Finset.range (n-1)).erase (k.val-1), dAt s (j+1)
  have othersPositive : 0<others := by
    apply Finset.prod_pos
    intro j member
    have within := Finset.mem_range.mp (Finset.mem_erase.mp member).2
    exact h.gram.positive (j+1) (by omega)
  have unchanged :
      (∏ j ∈ (Finset.range (n-1)).erase (k.val-1), dAt (s.swapStep k.val) (j+1))=others := by
    apply Finset.prod_congr rfl
    intro j member
    have different := (Finset.mem_erase.mp member).1
    rw [swap_dAt s k positive]
    dsimp only
    rw [ite_eq_right (by omega)]
  rw [local_potential_around_pivot _ k positive,local_potential_around_pivot s k positive,unchanged]
  have shrink := mul_lt_mul_of_pos_right (pivot_contraction h k positive fails) othersPositive
  simpa only [mul_assoc] using shrink

/-- Product form of the contraction after every counted trace of native passes. -/
theorem progress {n m : Nat} {basis : Hex.Matrix Int n m} {s : NativeState n m}
    {passes swaps k : Nat} (small : n≤64) (width : m≤64)
    (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (counted : CountedReachable basis passes swaps k s) :
    (4 : Int)^swaps * loopPotential s ≤ (3 : Int)^swaps * loopPotential (Lll.Core.initial basis) := by
  induction counted with
  | initial => rfl
  | advance k positive before check ih =>
    rw [phase_potential]
    exact ih
  | @swap s passes swaps k positive before check ih =>
    have boundary := TargetBounds.reachable_boundary small width bounded independent before.reachable
    have contraction := swap_contraction (boundary.phase small k) k positive check
    rw [phase_potential] at contraction
    simp only [pow_succ]
    calc
      _ = (4 : Int)^swaps * (4*loopPotential ((s.sizeReduce k.val).swapStep k.val)) := by ring
      _ ≤ (4 : Int)^swaps * (3*loopPotential s) :=
        mul_le_mul_of_nonneg_left contraction.le (by positivity)
      _ = 3*((4 : Int)^swaps*loopPotential s) := by ring
      _ ≤ 3*((3 : Int)^swaps*loopPotential (Lll.Core.initial basis)) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by ring


/-- No huge powers are evaluated: three contractions beat one potential bit. -/
theorem contraction_threshold : (3:Int)^423360 * 2^141120 < 4^423360 := by
  have shrink := pow_lt_pow_left₀ (show (54:Int)<64 by decide) (by decide : (0:Int)≤54)
    (show 141120≠0 by decide)
  calc
    _ = (54:Int)^141120 := by
      rw [show (54:Int)=3^3*2 by norm_num,mul_pow,← pow_mul]
    _ < 64^141120 := shrink
    _ = 4^423360 := by
      rw [show (64:Int)=4^3 by norm_num,← pow_mul]

theorem swap_count_bound (swaps : Nat) (current initial : Int) (currentPositive : 0<current)
    (initialBound : initial≤2^141120)
    (progress : (4 : Int)^swaps*current ≤ (3 : Int)^swaps*initial) : swaps<423360 := by
  have lower : (4 : Int)^swaps ≤ (3 : Int)^swaps * 2^141120 := by
    calc
      _ ≤ (4 : Int)^swaps * current := by
        have positive : 0≤(4 : Int)^swaps := by positivity
        nlinarith
      _ ≤ (3 : Int)^swaps * initial := progress
      _ ≤ _ := mul_le_mul_of_nonneg_left initialBound (by positivity)
  by_contra tooMany
  have count : 423360 ≤ swaps := by omega
  have split : swaps=423360+(swaps-423360) := by omega
  have constant : (3 : Int)^423360 * 2^141120 < (4 : Int)^423360 := contraction_threshold
  have contradiction : (3 : Int)^swaps * 2^141120 < (4 : Int)^swaps := by
    calc
      _ = ((3 : Int)^423360 * 2^141120) * (3 : Int)^(swaps-423360) := by
        rw [split,pow_add]
        simp only [Nat.add_sub_cancel_left]
        ring
      _ < (4 : Int)^423360 * (3 : Int)^(swaps-423360) :=
        mul_lt_mul_of_pos_right constant (by positivity)
      _ ≤ (4 : Int)^423360 * (4 : Int)^(swaps-423360) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
          (by positivity)
      _ = _ := by rw [split,pow_add]; simp only [Nat.add_sub_cancel_left]
  exact (not_lt_of_ge lower) contradiction


/-- Universal native counts for every full-precision input through64. -/
theorem counts {n m : Nat} {basis : Hex.Matrix Int n m} {state : NativeState n m}
    {passes swaps k : Nat} (positive : 1≤n) (small : n≤64) (width : m≤64)
    (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (counted : CountedReachable basis passes swaps k state) :
    swaps≤423359 ∧ passes≤846781 := by
  have boundary := TargetBounds.reachable_boundary small width bounded independent counted.reachable
  have initial := TargetBounds.Boundary.initial basis width bounded independent
  have contraction := progress small width bounded independent counted
  have swapsBound := swap_count_bound swaps (loopPotential state) (loopPotential (Core.initial basis))
    (potential_positive boundary) (potential_bound initial small) contraction
  have position := counted.position
  have inside := counted.inside positive
  omega

/-- Numeric-potential fuel is replaced by846782 real native update passes. -/
theorem bounded_run_complete {n m : Nat} (basis : Hex.Matrix Int n m)
    (positive : 1≤n) (small : n≤64) (width : m≤64) (bounded : TargetBounds.EntryBound basis)
    (independent : basis.independent) :
    ∃ (passes swaps : Nat) (state : NativeState n m),
      CountedReachable basis passes swaps n state ∧
      Hex.Internal.lllLoop (Core.initial basis) 1 (3/4) (by norm_num) (by norm_num)
        (by omega) positive 846782 = state.b := by
  obtain ⟨passes,swaps,last,state,trace,run,bound,finish⟩ :=
    CountedReachable.run 846782 (Core.initial basis) 1 (by omega) positive 0 0 CountedReachable.initial
  have count := counts positive small width bounded independent trace
  have inside := trace.inside positive
  have done : last=n := by
    by_contra incomplete
    have := finish (by omega)
    omega
  subst last
  exact ⟨passes,swaps,state,trace,run⟩

/-- Algebraic operation counts for the compact exact schedule. Machine loop,
call, address, and sign-dispatch costs must be accounted for separately. -/
def arithmeticBudget (passes swaps : Nat) : Nat × Nat :=
  (349504+6051*passes+250*swaps,41664+63*passes+125*swaps)

theorem arithmetic_budget {n m : Nat} {basis : Hex.Matrix Int n m} {state : NativeState n m}
    {passes swaps k : Nat} (positive : 1≤n) (small : n≤64) (width : m≤64)
    (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (counted : CountedReachable basis passes swaps k state) :
    (arithmeticBudget passes swaps).1≤5230061085 ∧
    (arithmeticBudget passes swaps).2≤106308742 := by
  have count := counts positive small width bounded independent counted
  simp only [arithmeticBudget]
  omega

end HermiteSVP.Lll.TargetIterationBounds
