import RiscvCandidate.MainOuterTest
import RiscvCandidate.NativeSwapStored
import RiscvCandidate.SwapCycles

/-! Bounds and native-state correspondence for the outer loop's swap branch. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 Hex.Internal MainLovasz
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

private theorem native_sizeReduced_gramDet_width {n : Nat} (basis : Hex.Matrix Int n n)
    (hn : 0 < n) (nle : n ≤ 8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (processed k : Nat) (i : Fin (n+1)) :
    ((nativeOuter basis hn processed).state.sizeReduce k).d.get i ≤ 2 ^ gramDetBits i.val := by
  rw [LLLState.sizeReduce_d]
  exact nativeOuter_gramDet_bound basis hn nle fits independent processed i

private theorem stored_coefficient_width {n : Nat} (reduced : LLLState n n)
    (valid : reduced.Valid) (reducedIndependent : reduced.b.independent)
    (detBits : Nat → Nat)
    (detBounds : ∀ i : Fin (n+1), reduced.d.get i ≤ 2 ^ detBits i.val)
    (r c : Fin n) (lower : c.val < r.val)
    (norm : (reduced.b.row r).normSq ≤ (2 : Int) ^ 37) :
    ((reduced.ν.getRow r).get c).natAbs ≤ 2 ^ ((38 + detBits c.val + detBits (c.val+1)) / 2) := by
  let lo : Fin (n+1) := ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩
  let hi : Fin (n+1) := ⟨c.val+1, Nat.succ_lt_succ c.isLt⟩
  have normRat : ((reduced.b.row r).normSq : Rat) ≤ 2 ^ 37 := by exact_mod_cast norm
  have dlo : (reduced.d.get lo : Rat) ≤ 2 ^ detBits c.val := by
    exact_mod_cast detBounds lo
  have dhi : (reduced.d.get hi : Rat) ≤ 2 ^ detBits (c.val + 1) := by
    exact_mod_cast detBounds hi
  have loPositive : (0 : Rat) < reduced.d.get lo := by
    exact_mod_cast stored_gram_positive reduced valid reducedIndependent lo
  have hiNonneg : (0 : Rat) ≤ reduced.d.get hi := by
    exact_mod_cast (stored_gram_positive reduced valid reducedIndependent hi).le
  have twoNonneg : (0 : Rat) ≤ 2 := by decide
  let μ := gsoCoeff reduced.b r c
  have term : μ^2 * ((reduced.d.get hi : Rat) / (reduced.d.get lo : Rat)) ≤ 2 ^ 37 := by
    rw [← gsoNorm_stored_ratio reduced valid reducedIndependent c]
    exact (gso_term_le_row_norm reduced.b r c).trans normRat
  have scaledTerm : μ^2 * (reduced.d.get hi : Rat) ≤ (2 : Rat)^37 * (reduced.d.get lo : Rat) := by
    apply (div_le_iff₀ loPositive).mp
    simpa only [mul_div_assoc] using term
  have eq := HexLLLTheory.lllState_ν_eq_coeffs reduced valid r.val c.val r.isLt c.isLt lower
  change (((reduced.ν.getRow r).get c : Int) : Rat) = (reduced.d.get hi : Rat) * μ at eq
  have square : ((((reduced.ν.getRow r).get c : Int) : Rat))^2 ≤ (2 : Rat)^(37 + detBits c.val + detBits (c.val+1)) := by
    calc
      _ = (reduced.d.get hi : Rat) * (μ^2 * (reduced.d.get hi : Rat)) := by rw [eq]; ring
      _ ≤ (reduced.d.get hi : Rat) * ((2 : Rat)^37 * (reduced.d.get lo : Rat)) :=
        mul_le_mul_of_nonneg_left scaledTerm hiNonneg
      _ ≤ (2 : Rat)^detBits (c.val+1) * ((2 : Rat)^37 * (2 : Rat)^detBits c.val) := by
        have powNonneg : (0 : Rat) ≤ 2^37 := pow_nonneg twoNonneg _
        exact mul_le_mul dhi (mul_le_mul_of_nonneg_left dlo powNonneg)
          (mul_nonneg powNonneg loPositive.le) (pow_nonneg twoNonneg _)
      _ = _ := by
        have exponent : detBits (c.val+1) + (37 + detBits c.val) = 37 + detBits c.val + detBits (c.val+1) := by
          omega
        rw [← pow_add, ← pow_add, exponent]
  exact natAbs_le_pow_of_sq_le _ (37 + detBits c.val + detBits (c.val+1)) (((38 + detBits c.val + detBits (c.val+1)) / 2))
    (by omega) (by exact_mod_cast square)

private theorem native_sizeReduced_laterCoefficient_width {n : Nat}
    (basis : Hex.Matrix Int n n) (hn : 0 < n) (nle : n ≤ 8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (processed : Nat) (k : Nat) (detBits : Nat → Nat)
    (bounds : ∀ i : Fin (n+1), ((nativeOuter basis hn processed).state.sizeReduce k).d.get i ≤ 2 ^ detBits i.val)
    (r c : Fin n) (later : k < r.val) (lower : c.val < r.val) :
    ((((nativeOuter basis hn processed).state.sizeReduce k).ν.getRow r).get c).natAbs ≤
      2 ^ ((38 + detBits c.val + detBits (c.val+1)) / 2) := by
  let s := (nativeOuter basis hn processed).state
  let reduced := s.sizeReduce k
  have good := nativeOuter_good basis hn independent processed
  have valid := LLLState.sizeReduce_valid s k good.1
  have reducedIndependent := LLLState.sizeReduce_independent s k good.2 good.1 valid
  have norm : (reduced.b.row r).normSq ≤ (2 : Int) ^ 37 := by
    rw [sizeReduce_b_row_ne s k r (by omega)]
    exact nativeOuter_smallNorms basis hn nle fits independent processed r
  exact stored_coefficient_width reduced valid reducedIndependent detBits bounds r c lower norm

private theorem native_sizeReduced_pivot_width {n : Nat} (basis : Hex.Matrix Int n n)
    (hn : 0 < n) (nle : n ≤ 8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (processed : Nat) (k : Fin n) (positive : 0 < k.val) (denBits : Nat)
    (cap : (nativeOuter basis hn processed).state.d.get ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩ ≤ 2 ^ denBits) :
    (pivotCoefficient ((nativeOuter basis hn processed).state.sizeReduce k.val) k).natAbs ≤
      2 ^ (denBits-1) := by
  let before := nativeOuter basis hn processed
  have good := nativeOuter_good basis hn independent processed
  have raw := LLLState.sizeReduce_ν_bound before.state k.val k.isLt good.1 good.2
    (k.val - 1) (by omega)
  have determinant : before.state.d.get
      ⟨k.val - 1 + 1, Nat.succ_lt_succ (previousRow k).isLt⟩ ≤ 2 ^ denBits := by
    have equal : (⟨k.val - 1 + 1, Nat.succ_lt_succ (previousRow k).isLt⟩ : Fin (n+1)) =
        ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩ := Fin.ext (by change k.val-1+1 = k.val; omega)
    rw [equal]
    exact cap
  change 2 * (pivotCoefficient (before.state.sizeReduce k.val) k).natAbs ≤ _ at raw
  cases denBits with
  | zero =>
    change (pivotCoefficient (before.state.sizeReduce k.val) k).natAbs ≤ 2^(0-1)
    norm_num at determinant ⊢
    omega
  | succ bits =>
    rw [pow_succ, Nat.mul_comm _ 2] at determinant
    exact Nat.le_of_mul_le_mul_left (raw.trans determinant) (by decide)

theorem outerReduced_bounds {n : Nat} (basis : Hex.Matrix Int n n) (hn : 0<n) (nle : n≤8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (processed : Nat)
    (running : (nativeOuter basis hn processed).index<n) (denBits : Nat)
    (cap : let position := nativeOuter basis hn processed
      let k := currentRow position running
      position.state.d.get ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩ ≤ 2 ^ denBits)
    (P N : Nat)
    (capP : let position := nativeOuter basis hn processed
      let k := currentRow position running
      position.state.d.get ⟨k.val-1,Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt)⟩ ≤ 2 ^ P)
    (capN : let position := nativeOuter basis hn processed
      let k := currentRow position running
      position.state.d.get ⟨k.val+1,Nat.succ_lt_succ k.isLt⟩ ≤ 2 ^ N) :
    let position := nativeOuter basis hn processed
    let k := currentRow position running
    let reduced := position.state.sizeReduce k.val
    (∀ i,i≤n → ((NativeSwap.valuesOf reduced).determinant i).natAbs ≤ 2 ^ gramDetBits i) ∧
    0<(NativeSwap.valuesOf reduced).determinant k.val ∧
    (∀ r,r<n → k.val<r → ∀ c,c<r → ((NativeSwap.valuesOf reduced).coefficient r c).natAbs ≤ 2 ^ swapCoefficientBits k.val denBits P N c) ∧
    ((NativeSwap.valuesOf reduced).coefficient k.val (k.val - 1)).natAbs ≤ 2 ^ (denBits-1) := by
  dsimp only
  let k : Fin n := currentRow (nativeOuter basis hn processed) running
  let reduced := (nativeOuter basis hn processed).state.sizeReduce k.val
  have detBounds (i : Fin (n+1)) : reduced.d.get i ≤ 2 ^ swapDetBits k.val denBits P N i.val := by
    by_cases pivot : i.val = k.val
    · have equal : i = ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩ := Fin.ext pivot
      subst i
      simpa only [swapDetBits,ite_true,reduced,LLLState.sizeReduce_d] using cap
    by_cases prev : i.val + 1 = k.val
    · have equal : i = ⟨k.val-1,Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt)⟩ := Fin.ext (by simp; omega)
      subst i
      simpa only [swapDetBits,if_neg pivot,if_pos prev,reduced,LLLState.sizeReduce_d] using capP
    by_cases nxt : i.val = k.val + 1
    · have equal : i = ⟨k.val+1,Nat.succ_lt_succ k.isLt⟩ := Fin.ext nxt
      subst i
      simpa only [swapDetBits,if_neg pivot,if_neg prev,if_pos nxt,ite_true,reduced,LLLState.sizeReduce_d] using capN
    · simpa only [swapDetBits,if_neg pivot,if_neg prev,if_neg nxt] using
        native_sizeReduced_gramDet_width basis hn nle fits independent processed k.val i
  have numeric := native_sizeReduced_bounds hn nle basis fits independent processed k.val
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have fi : i<n+1 := by omega
    rw [show (NativeSwap.valuesOf reduced).determinant i = (reduced.d.get ⟨i,fi⟩ : Int) from
      NativeSwap.values_determinant reduced ⟨i,fi⟩]
    exact native_sizeReduced_gramDet_width basis hn nle fits independent processed k.val ⟨i,fi⟩
  · rw [show (NativeSwap.valuesOf reduced).determinant k.val =
      (reduced.d.get ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩ : Int) from
        NativeSwap.values_determinant reduced ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩]
    exact_mod_cast (numeric.1 ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩).1
  · intro r hr later c hc
    have cn : c<n := by omega
    rw [show (NativeSwap.valuesOf reduced).coefficient r c =
      (reduced.ν.getRow ⟨r,hr⟩).get ⟨c,cn⟩ from
        NativeSwap.values_coefficient reduced ⟨r,hr⟩ ⟨c,cn⟩]
    exact native_sizeReduced_laterCoefficient_width basis hn nle fits independent processed k.val
      (swapDetBits k.val denBits P N) detBounds ⟨r,hr⟩ ⟨c,cn⟩ later hc
  · have equal := NativeSwap.values_coefficient reduced k (previousRow k)
    change (NativeSwap.valuesOf reduced).coefficient k.val (k.val - 1) =
      pivotCoefficient reduced k at equal
    rw [equal]
    exact native_sizeReduced_pivot_width basis hn nle fits independent processed k
      (nativeOuter basis hn processed).index_pos denBits cap

theorem outer_swapStored {n : Nat} (start finish : State) (basis : Hex.Matrix Int n n)
    (hn : 0<n) (nle : n≤8) (processed : Nat)
    (running : (nativeOuter basis hn processed).index<n)
    (tested : OuterTestResult start basis hn processed running)
    (fails : leftValue ((nativeOuter basis hn processed).state.sizeReduce
      (nativeOuter basis hn processed).index) (currentRow _ running) <
      rightValue ((nativeOuter basis hn processed).state.sizeReduce
      (nativeOuter basis hn processed).index) (currentRow _ running))
    (pc : finish.pc=BitVec.ofNat 64 (4096+4*(if (nativeOuter basis hn processed).index=1 then 172 else 179)))
    (ready : 1 < (nativeOuter basis hn processed).index → SkipReady basis hn (processed+1))
    (index : finish.getReg .x19=BitVec.ofNat 64 (max 1 ((nativeOuter basis hn processed).index-1)))
    (registers : ∀ reg,MainRegister reg → reg≠.x19 → reg≠.x21 → reg≠.x25 → reg≠.x26 → reg≠.x27 →
      reg≠.x28 → reg≠.x29 → finish.getReg reg=start.getReg reg)
    (output : MainSwap.OutputStored start finish n (nativeOuter basis hn processed).index
      (NativeSwap.valuesOf ((nativeOuter basis hn processed).state.sizeReduce
        (nativeOuter basis hn processed).index))) :
    OuterStored finish basis hn (processed+1) := by
  let position := nativeOuter basis hn processed
  let k : Fin n := currentRow position running
  let reduced := position.state.sizeReduce k.val
  have next := nativeOuter_succ basis hn processed _ (nativeNext_swap position running fails)
  have nextNative : NativeStored finish (nativeOuter basis hn (processed+1)).state := by
    rw [next]
    exact NativeSwap.native_of_output start finish reduced k position.index_pos nle tested.native output
  have entry : finish.pc = BitVec.ofNat 64 (4096+4*172) ∨
      (finish.pc = BitVec.ofNat 64 (4096+4*179) ∧ SkipReady basis hn (processed+1)) := by
    have kpos : 0 < position.index := position.index_pos
    by_cases one : position.index = 1
    · left
      have same : (nativeOuter basis hn processed).index = 1 := one
      simpa only [same,ite_true] using pc
    · right
      have other : (nativeOuter basis hn processed).index ≠ 1 := one
      exact ⟨by simpa only [other,ite_false] using pc,ready (by show 1 < position.index; omega)⟩
  refine ⟨entry,?_,?_,?_,nextNative,?_,?_⟩
  · exact (registers .x18 (by simp [MainRegister]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans tested.dimension
  · rw [next]
    simpa only [max_comm] using index
  · exact (registers .x23 (by simp [MainRegister]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans tested.fuel
  · intro i
    have entry := tested.constants i
    rw [temporarySlot_work] at entry ⊢
    exact entry.frame (output.constants _ (by omega) (by have := i.isLt; omega))
  · exact (registers .x2 (by simp [MainRegister]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans tested.control.stack


theorem outer_swap_quotient_caps {n : Nat} (basis : Hex.Matrix Int n n)
    (hn : 0 < n) (nle : n ≤ 8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (processed : Nat)
    (running : (nativeOuter basis hn processed).index < n)
    (denBits : Nat)
    (cap : let current := nativeOuter basis hn processed
      let k := currentRow current running
      current.state.d.get ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩ ≤ 2 ^ denBits)
    (P N : Nat)
    (capP : let current := nativeOuter basis hn processed
      let k := currentRow current running
      current.state.d.get ⟨k.val-1,Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt)⟩ ≤ 2 ^ P)
    (capN : let current := nativeOuter basis hn processed
      let k := currentRow current running
      current.state.d.get ⟨k.val+1,Nat.succ_lt_succ k.isLt⟩ ≤ 2 ^ N)
    (fails : let current := nativeOuter basis hn processed
      let k := currentRow current running
      let reduced := current.state.sizeReduce k.val
      leftValue reduced k < rightValue reduced k) :
    let current := nativeOuter basis hn processed
    let k := currentRow current running
    let values := NativeSwap.valuesOf (current.state.sizeReduce k.val)
    (MainSwap.numerator values k.val).natAbs ≤ 2^(2*denBits) ∧
    ((MainSwap.numerator values k.val / values.determinant k.val).natAbs ≤ 2^denBits) ∧
    (∀ row, k.val < row → row < n →
      (MainSwap.previousValue values k.val row).natAbs ≤ 2^swapCoefficientBits k.val denBits P N (k.val-1) ∧
      (MainSwap.currentValue values k.val row).natAbs ≤ 2^swapCoefficientBits k.val denBits P N k.val) := by
  let current := nativeOuter basis hn processed
  let k := currentRow current running
  let reduced := current.state.sizeReduce k.val
  let after := nativeOuter basis hn (processed+1)
  have positive : 0 < k.val := current.index_pos
  have next := nativeNext_swap current running fails
  have successor := nativeOuter_succ basis hn processed _ next
  have stateEq : after.state = reduced.swapStep k.val := congrArg NativePosition.state successor
  have bounds := nativeOuter_gramDet_bound basis hn nle fits independent (processed+1)
  have earlierGood := nativeOuter_good basis hn independent processed
  have afterPivot : after.state.d.get ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩ ≤ 2 ^ denBits := by
    rw [stateEq]
    exact (nativeNext_d_le current _ earlierGood next _).trans cap
  have afterBounds (i : Fin (n+1)) : after.state.d.get i ≤ 2 ^ swapDetBits k.val denBits P N i.val := by
    by_cases pivot : i.val = k.val
    · have equal : i = ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩ := Fin.ext pivot
      subst i
      simpa [swapDetBits] using afterPivot
    have shrink : after.state.d.get i ≤ current.state.d.get i := by
      rw [stateEq]
      exact nativeNext_d_le current _ earlierGood next i
    by_cases prev : i.val + 1 = k.val
    · have equal : i = ⟨k.val-1,Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt)⟩ := Fin.ext (by simp; omega)
      subst i
      simpa only [swapDetBits,if_neg pivot,if_pos prev] using shrink.trans capP
    by_cases nxt : i.val = k.val + 1
    · have equal : i = ⟨k.val+1,Nat.succ_lt_succ k.isLt⟩ := Fin.ext nxt
      subst i
      simpa only [swapDetBits,if_neg pivot,if_neg prev,if_pos nxt,ite_true] using shrink.trans capN
    · simpa [swapDetBits,pivot,prev,nxt,gramDetBits,after] using bounds i
  have norms := nativeOuter_smallNorms basis hn nle fits independent (processed+1)
  have good := nativeOuter_good basis hn independent (processed+1)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [NativeSwap.numerator_values]
    have nonneg : 0 ≤ numerator reduced k := by
      unfold numerator
      exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        (mul_self_nonneg _)
    have order : numerator reduced k ≤ (pivotDeterminant reduced k : Int) *
        pivotDeterminant reduced k := by
      change leftValue reduced k < rightValue reduced k at fails
      unfold leftValue rightValue at fails
      have hp : (lovaszNumerator k.val : Int) ≤ 96 := by
        have := lovaszNumerator_le k.val; omega
      have scaled := mul_le_mul_of_nonneg_left hp
        (mul_self_nonneg (pivotDeterminant reduced k : Int))
      nlinarith only [fails,mul_self_nonneg (pivotDeterminant reduced k : Int),scaled]
    have absOrder : (numerator reduced k).natAbs ≤ (pivotDeterminant reduced k)^2 := by
      have equality : ((numerator reduced k).natAbs : Int) = numerator reduced k := by
        rw [Int.natCast_natAbs, abs_of_nonneg nonneg]
      rw [← equality, ← pow_two] at order
      exact_mod_cast order
    have pivotCap : pivotDeterminant reduced k ≤ 2 ^ denBits := by
      unfold pivotDeterminant
      change ((current.state.sizeReduce k.val).d.get _) ≤ _
      rw [LLLState.sizeReduce_d]
      exact cap
    refine absOrder.trans ?_
    rw [Nat.mul_comm 2 denBits, pow_mul]
    exact Nat.pow_le_pow_left pivotCap 2
  · rw [NativeSwap.numerator_values]
    have d := NativeSwap.values_determinant reduced ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩
    change (NativeSwap.valuesOf reduced).determinant k.val = (pivotDeterminant reduced k : Int) at d
    change (numerator reduced k / (NativeSwap.valuesOf reduced).determinant k.val).natAbs ≤ _
    rw [d, ← NativeSwap.determinant_get_int reduced k positive, ← stateEq, Int.natAbs_natCast]
    exact afterPivot
  · intro row hr hnrow
    let r : Fin n := ⟨row,hnrow⟩
    let p := previousRow k
    have prev := stored_coefficient_width after.state good.1 good.2 (swapDetBits k.val denBits P N) afterBounds r p (by
      exact (Nat.sub_le k.val 1).trans_lt hr) (norms r)
    have curr := stored_coefficient_width after.state good.1 good.2 (swapDetBits k.val denBits P N) afterBounds r k hr (norms r)
    have eqPrev : ((after.state.ν.getRow r).get p) = NativeSwap.laterPrevious reduced k r := by
      rw [stateEq, NativeSwap.coefficients_later reduced k positive r p hr]
      have before : p.val ≠ k.val := by
        change k.val - 1 ≠ k.val
        omega
      rw [if_neg before, if_pos rfl]
    have eqCurr : ((after.state.ν.getRow r).get k) = NativeSwap.laterCurrent reduced k r := by
      rw [stateEq, NativeSwap.coefficients_later reduced k positive r k hr, if_pos rfl]
    rw [eqPrev] at prev
    rw [eqCurr] at curr
    change (MainSwap.previousValue (NativeSwap.valuesOf reduced) k.val r.val).natAbs ≤ _ ∧
      (MainSwap.currentValue (NativeSwap.valuesOf reduced) k.val r.val).natAbs ≤ _
    rw [NativeSwap.previous_values, NativeSwap.current_values]
    exact ⟨prev,curr⟩

end HermiteSVP.RiscvCandidate.MainExecution
