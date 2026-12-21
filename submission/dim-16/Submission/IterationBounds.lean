import Submission.StateBounds

set_option autoImplicit false
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024

namespace HermiteSVP.LLLBounds

/-- The positive determinant product used to count true Lovász swaps. -/
def loopPotential {n m : Nat} (s : NativeState n m) : Int :=
  ∏ j ∈ Finset.range (n-1), dAt s (j+1)

theorem Boundary.potential_positive {n m : Nat} {s : NativeState n m} (h : Boundary s) :
    0 < loopPotential s := by
  apply Finset.prod_pos
  intro j member
  have limit := Finset.mem_range.mp member
  exact h.gram.positive (j+1) (by omega)

theorem Boundary.potential_bound {n m : Nat} {s : NativeState n m} (h : Boundary s)
    (small : n≤4) : loopPotential s ≤ 2^216 := by
  have compare : loopPotential s ≤ ∏ j ∈ Finset.range (n-1), A^(j+1) := by
    apply Finset.prod_le_prod₀
    · intro j member
      exact (h.gram.positive (j+1) (by have := Finset.mem_range.mp member; omega)).le
    · intro j member
      exact h.gram.power (j+1) (by have := Finset.mem_range.mp member; omega)
  have bound : (∏ j ∈ Finset.range (n-1), A^(j+1)) ≤ (2 : Int)^216 := by
    interval_cases n <;> norm_num [Finset.prod_range_succ,A]
  exact compare.trans bound

theorem phase_potential {n m : Nat} (s : NativeState n m) (k : Nat) :
    loopPotential (s.sizeReduce k)=loopPotential s := by
  unfold loopPotential
  rw [phase_dAt]

/-- Every actual failed Lovász test contracts the changed pivot by99/1000. -/
theorem pivot_contraction {n m : Nat} {s : NativeState n m} (h : Boundary s)
    (k : Fin n) (positive : 0<k.val) (fails : ¬Lovasz s k positive) :
    1000*D (s.swapStep k.val) k.castSucc < 999*D s k.castSucc := by
  have denominator := LLLGeometry.state_gram_positive s h.valid h.independent k.castSucc
  have product := swap_pivot_product s h.valid h.independent k positive
  have fail : 1000*(D s k.succ*D s (Hex.GramSchmidt.prevRow k positive).castSucc+
      Nu s k (Hex.GramSchmidt.prevRow k positive)^2) < 999*(D s k.castSucc)^2 := lt_of_not_ge fails
  have multiplied : (1000*D (s.swapStep k.val) k.castSucc)*D s k.castSucc <
      (999*D s k.castSucc)*D s k.castSucc := by nlinarith
  exact lt_of_mul_lt_mul_right multiplied denominator.le

/-- Exact potential factorization around the one changed determinant. -/
theorem potential_around_pivot {n m : Nat} (s : NativeState n m) (k : Fin n) (positive : 0<k.val) :
    loopPotential s = D s k.castSucc *
      ∏ j ∈ (Finset.range (n-1)).erase (k.val-1), dAt s (j+1) := by
  have member : k.val-1 ∈ Finset.range (n-1) := Finset.mem_range.mpr (by omega)
  have factor := Finset.mul_prod_erase (Finset.range (n-1)) (fun j => dAt s (j+1)) member
  have index : k.val-1+1=k.val := by omega
  rw [index] at factor
  have lookup : dAt s k.val=D s k.castSucc := dAt_fin s k.castSucc
  rw [lookup] at factor
  exact factor.symm

/-- The entire positive potential contracts by99/1000 on each native swap. -/
theorem Boundary.swap_contraction {n m : Nat} {s : NativeState n m} (h : Boundary s)
    (k : Fin n) (positive : 0<k.val) (fails : ¬Lovasz s k positive) :
    1000*loopPotential (s.swapStep k.val) < 999*loopPotential s := by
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
  rw [potential_around_pivot _ k positive,potential_around_pivot s k positive,unchanged]
  have shrink := mul_lt_mul_of_pos_right (pivot_contraction h k positive fails) othersPositive
  simpa only [mul_assoc] using shrink

/-- Native transitions with explicit counts of completed passes and true swaps. -/
inductive CountedReachable {n m : Nat} (basis : Hex.Matrix Int n m) :
    Nat → Nat → Nat → NativeState n m → Prop
  | initial : CountedReachable basis 0 0 1 (Lll.Core.initial basis)
  | advance {s : NativeState n m} {passes swaps : Nat} (k : Fin n) (positive : 0<k.val)
      (before : CountedReachable basis passes swaps k.val s)
      (check : Lovasz (s.sizeReduce k.val) k positive) :
      CountedReachable basis (passes+1) swaps (k.val+1) (s.sizeReduce k.val)
  | swap {s : NativeState n m} {passes swaps : Nat} (k : Fin n) (positive : 0<k.val)
      (before : CountedReachable basis passes swaps k.val s)
      (check : ¬Lovasz (s.sizeReduce k.val) k positive) :
      CountedReachable basis (passes+1) (swaps+1) (max (k.val-1) 1) ((s.sizeReduce k.val).swapStep k.val)

theorem CountedReachable.reachable {n m : Nat} {basis : Hex.Matrix Int n m} {s : NativeState n m}
    {passes swaps k : Nat} (counted : CountedReachable basis passes swaps k s) : Reachable basis k s := by
  induction counted with
  | initial => exact Reachable.initial
  | advance k positive before check ih => exact Reachable.advance k positive ih check
  | swap k positive before check ih => exact Reachable.swap k positive ih check

/-- Every forward pass increments the index; each swap decreases it by at most1. -/
theorem CountedReachable.position {n m : Nat} {basis : Hex.Matrix Int n m} {s : NativeState n m}
    {passes swaps k : Nat} (counted : CountedReachable basis passes swaps k s) :
    passes ≤ 2*swaps+k-1 := by
  induction counted with
  | initial => omega
  | advance k positive before check ih => omega
  | swap k positive before check ih => omega

theorem CountedReachable.inside {n m : Nat} {basis : Hex.Matrix Int n m} {s : NativeState n m}
    {passes swaps k : Nat} (positive : 1≤n) (counted : CountedReachable basis passes swaps k s) : k≤n := by
  cases counted with
  | initial => exact positive
  | advance k positive before check => omega
  | swap k positive before check => omega

/-- Product form of the contraction after every counted trace of native passes. -/
theorem CountedReachable.progress {n m : Nat} {basis : Hex.Matrix Int n m} {s : NativeState n m}
    {passes swaps k : Nat} (small : n≤4) (width : m≤4)
    (bounded : LLLInitialBounds.EntryBound basis) (independent : basis.independent)
    (counted : CountedReachable basis passes swaps k s) :
    (1000 : Int)^swaps * loopPotential s ≤ (999 : Int)^swaps * loopPotential (Lll.Core.initial basis) := by
  induction counted with
  | initial => rfl
  | advance k positive before check ih =>
    rw [phase_potential]
    exact ih
  | @swap s passes swaps k positive before check ih =>
    have boundary := before.reachable.boundary small width bounded independent
    have contraction := (boundary.phase small k).swap_contraction k positive check
    rw [phase_potential] at contraction
    simp only [pow_succ]
    calc
      _ = (1000 : Int)^swaps * (1000*loopPotential ((s.sizeReduce k.val).swapStep k.val)) := by ring
      _ ≤ (1000 : Int)^swaps * (999*loopPotential s) :=
        mul_le_mul_of_nonneg_left contraction.le (by positivity)
      _ = 999*((1000 : Int)^swaps*loopPotential s) := by ring
      _ ≤ 999*((999 : Int)^swaps*loopPotential (Lll.Core.initial basis)) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by ring

theorem contraction_threshold : (999:Int)^149904 * 2^216 < 1000^149904 := by
  have hbase : (999:Int)^694*2^1<1000^694 := by
    exact_mod_cast (show (999:Nat)^694*2^1<1000^694 by decide)
  have shrink := pow_lt_pow_left₀ hbase
    (by positivity : (0:Int)≤999^694*2^1) (show 216≠0 by decide)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at shrink
  exact shrink

theorem swap_count_bound (swaps : Nat) (current initial : Int) (currentPositive : 0<current)
    (initialBound : initial≤2^216)
    (progress : (1000 : Int)^swaps*current ≤ (999 : Int)^swaps*initial) : swaps<149904 := by
  have lower : (1000 : Int)^swaps ≤ (999 : Int)^swaps * 2^216 := by
    calc
      _ ≤ (1000 : Int)^swaps * current := by
        have positive : 0≤(1000 : Int)^swaps := by positivity
        nlinarith
      _ ≤ (999 : Int)^swaps * initial := progress
      _ ≤ _ := mul_le_mul_of_nonneg_left initialBound (by positivity)
  by_contra tooMany
  have count : 149904 ≤ swaps := by omega
  have split : swaps=149904+(swaps-149904) := by omega
  have constant : (999 : Int)^149904 * 2^216 < (1000 : Int)^149904 := contraction_threshold
  have contradiction : (999 : Int)^swaps * 2^216 < (1000 : Int)^swaps := by
    calc
      _ = ((999 : Int)^149904 * 2^216) * (999 : Int)^(swaps-149904) := by
        rw [split,pow_add]
        simp only [Nat.add_sub_cancel_left]
        ring
      _ < (1000 : Int)^149904 * (999 : Int)^(swaps-149904) :=
        mul_lt_mul_of_pos_right constant (by positivity)
      _ ≤ (1000 : Int)^149904 * (1000 : Int)^(swaps-149904) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
          (by positivity)
      _ = _ := by rw [split,pow_add]; simp only [Nat.add_sub_cancel_left]
  exact (not_lt_of_ge lower) contradiction

/-- Universal counts for full-precision cutoff4 native LLL traces. -/
theorem CountedReachable.counts {n m : Nat} {basis : Hex.Matrix Int n m} {s : NativeState n m}
    {passes swaps k : Nat} (positive : 1≤n) (small : n≤4) (width : m≤4)
    (bounded : LLLInitialBounds.EntryBound basis) (independent : basis.independent)
    (counted : CountedReachable basis passes swaps k s) : swaps≤149903 ∧ passes≤299809 := by
  have boundary := counted.reachable.boundary small width bounded independent
  have initial := Boundary.initial basis width bounded independent
  have progress := counted.progress small width bounded independent
  have swapsBound := swap_count_bound swaps (loopPotential s) (loopPotential (Lll.Core.initial basis))
    boundary.potential_positive (initial.potential_bound small) progress
  have position := counted.position
  have inside := counted.inside positive
  omega

/-- A bounded native run either reaches the finished index or accounts for
every unit of fuel as one actual update pass. -/
theorem CountedReachable.run {n m : Nat} {basis : Hex.Matrix Int n m} (fuel : Nat)
    (s : NativeState n m) (k : Nat) (positive : 1≤k) (inside : k≤n)
    (passes swaps : Nat) (counted : CountedReachable basis passes swaps k s) :
    ∃ (finalPasses finalSwaps last : Nat) (state : NativeState n m),
      CountedReachable basis finalPasses finalSwaps last state ∧
      Hex.Internal.lllLoop s k (999/1000) (by norm_num) (by norm_num) positive inside fuel = state.b ∧
      finalPasses ≤ passes+fuel ∧ (last<n → finalPasses=passes+fuel) := by
  induction fuel generalizing s k passes swaps with
  | zero => exact ⟨passes,swaps,k,s,counted,rfl,by omega,by intro _; omega⟩
  | succ fuel ih =>
    rw [Hex.Internal.lllLoop]
    by_cases done : k=n
    · rw [dite_eq_left done]
      exact ⟨passes,swaps,k,s,counted,rfl,by omega,by intro impossible; omega⟩
    · rw [dite_eq_right done]
      dsimp only
      split_ifs with passesCheck
      · have check : Lovasz (s.sizeReduce k) (⟨k,by omega⟩ : Fin n) (show 0<k from positive) := by
          norm_num at passesCheck
          simpa [Lovasz,D,Nu,Fin.castSucc,Fin.castAdd,Fin.castLE,Fin.succ,
            Hex.GramSchmidt.prevRow] using passesCheck
        obtain ⟨fp,fs,last,state,trace,run,bound,finish⟩ :=
          ih (s.sizeReduce k) (k+1) (by omega) (by omega) (passes+1) swaps
            (CountedReachable.advance (⟨k,by omega⟩ : Fin n) (show 0<k from positive) counted check)
        exact ⟨fp,fs,last,state,trace,run,by omega,by intro incomplete; have := finish incomplete; omega⟩
      · have check : ¬Lovasz (s.sizeReduce k) (⟨k,by omega⟩ : Fin n) (show 0<k from positive) := by
          norm_num at passesCheck
          simpa [Lovasz,D,Nu,Fin.castSucc,Fin.castAdd,Fin.castLE,Fin.succ,
            Hex.GramSchmidt.prevRow] using passesCheck
        obtain ⟨fp,fs,last,state,trace,run,bound,finish⟩ :=
          ih ((s.sizeReduce k).swapStep k) (max (k-1) 1) (by omega) (by omega) (passes+1) (swaps+1)
            (CountedReachable.swap (⟨k,by omega⟩ : Fin n) (show 0<k from positive) counted check)
        exact ⟨fp,fs,last,state,trace,run,by omega,by intro incomplete; have := finish incomplete; omega⟩

/--299810 fuel suffices for every full-precision independent basis through cutoff4.
The total fallback at fuel0 is never reached with an unfinished row index. -/
theorem bounded_run_complete {n m : Nat} (basis : Hex.Matrix Int n m)
    (positive : 1≤n) (small : n≤4) (width : m≤4) (bounded : LLLInitialBounds.EntryBound basis)
    (independent : basis.independent) :
    ∃ (passes swaps : Nat) (state : NativeState n m),
      CountedReachable basis passes swaps n state ∧
      Hex.Internal.lllLoop (Lll.Core.initial basis) 1 (999/1000) (by norm_num) (by norm_num)
        (by omega) positive 299810 = state.b := by
  obtain ⟨passes,swaps,last,state,trace,run,bound,finish⟩ :=
    CountedReachable.run 299810 (Lll.Core.initial basis) 1 (by omega) positive 0 0 CountedReachable.initial
  have counts := trace.counts positive small width bounded independent
  have inside := trace.inside positive
  have done : last=n := by
    by_contra incomplete
    have := finish (by omega)
    omega
  subst last
  exact ⟨passes,swaps,state,trace,run⟩

/-- Conservative source-level arithmetic budgets. These count full products,
additions/subtractions and divisions; they do not include RV memory, comparisons,
indexing, sign dispatch, or loop-guard cycles. The machine proof charges those
separately when composing the primitive costs. -/
def arithmeticBudget (passes swaps : Nat) : Nat × Nat × Nat :=
  (84+32*passes+10*swaps,74+22*passes+5*swaps,4+3*passes+5*swaps)

/-- Each descending phase has at most3 columns and4 coordinates per row. -/
theorem phase_operation_caps (k width : Nat) (target : k≤3) (columns : width≤4) :
    k*(width+3)+k*(k+1)/2 ≤ 27 ∧
    k*(width+1)+k*(k+1)/2 ≤ 21 ∧ k≤3 := by
  interval_cases k <;> omega

/-- A swap affects at most2 rows below the pivot, plus one pivot update. -/
theorem swap_operation_caps (n k : Nat) (small : n≤4) (positive : 1≤k) :
    2+4*(n-k-1)≤10 ∧ 1+2*(n-k-1)≤5 := by omega

/-- The counted update trace gives a finite bound on the source arithmetic budget. -/
theorem CountedReachable.arithmetic_budget {n m : Nat} {basis : Hex.Matrix Int n m} {s : NativeState n m}
    {passes swaps k : Nat} (positive : 1≤n) (small : n≤4) (width : m≤4)
    (bounded : LLLInitialBounds.EntryBound basis) (independent : basis.independent)
    (counted : CountedReachable basis passes swaps k s) :
    (arithmeticBudget passes swaps).1≤11093002 ∧
    (arithmeticBudget passes swaps).2.1≤7345387 ∧
    (arithmeticBudget passes swaps).2.2≤1648946 := by
  have counts := counted.counts positive small width bounded independent
  simp only [arithmeticBudget]
  omega

end HermiteSVP.LLLBounds
