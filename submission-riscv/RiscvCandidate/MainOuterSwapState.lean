import RiscvCandidate.MainOuterTest
import RiscvCandidate.NativeSwapStored
import RiscvCandidate.SwapCycles

/-! Bounds and native-state correspondence for the outer loop's swap branch. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 Hex.Internal MainLovasz
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private theorem native_sizeReduced_gramDet_width {n : Nat} (basis : Hex.Matrix Int n n)
    (hn : 0 < n) (nle : n ≤ 8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (processed k : Nat) (i : Fin (n+1)) :
    ((nativeOuter basis hn processed).state.sizeReduce k).d.get i ≤ 2 ^ gramDetBits i.val := by
  rw [LLLState.sizeReduce_d]
  exact nativeOuter_gramDet_bound basis hn nle fits independent processed i

private theorem native_sizeReduced_laterCoefficient_width {n : Nat}
    (basis : Hex.Matrix Int n n) (hn : 0 < n) (nle : n ≤ 8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (processed : Nat) (k : Nat)
    (r c : Fin n) (later : k < r.val) (lower : c.val < r.val) :
    ((((nativeOuter basis hn processed).state.sizeReduce k).ν.getRow r).get c).natAbs ≤
      2 ^ swapCoefficientBits c.val := by
  let s := (nativeOuter basis hn processed).state
  let reduced := s.sizeReduce k
  let lo : Fin (n+1) := ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩
  let hi : Fin (n+1) := ⟨c.val+1, Nat.succ_lt_succ c.isLt⟩
  let D : Nat := 2 ^ gramDetBits c.val
  let boundBits : Nat := (38 + gramDetBits c.val + 1) / 2
  have good := nativeOuter_good basis hn independent processed
  have valid := LLLState.sizeReduce_valid s k good.1
  have reducedIndependent := LLLState.sizeReduce_independent s k good.2 good.1 valid
  have norm : (reduced.b.row r).normSq ≤ (2 : Int) ^ 38 := by
    rw [sizeReduce_b_row_ne s k r (by omega)]
    exact nativeOuter_smallNorms basis hn nle fits independent processed r
  have normRat : ((reduced.b.row r).normSq : Rat) ≤ 2 ^ 38 := by exact_mod_cast norm
  have dlo : (reduced.d.get lo : Rat) ≤ D := by
    exact_mod_cast native_sizeReduced_gramDet_width basis hn nle fits independent processed k lo
  have dhi : (1 : Rat) ≤ reduced.d.get hi := by
    exact_mod_cast stored_gram_positive reduced valid reducedIndependent hi
  have dPositive : (0 : Rat) < D := by dsimp [D]; positivity
  have unit : (1 : Rat) ≤ (D : Rat) * gsoNorm reduced.b c := by
    have lowerBound : (1 : Rat) / D ≤ gsoNorm reduced.b c := by
      rw [gsoNorm_stored_ratio reduced valid reducedIndependent c]
      have lopos : (0 : Rat) < reduced.d.get lo := by
        exact_mod_cast stored_gram_positive reduced valid reducedIndependent lo
      apply (div_le_div_iff₀ dPositive lopos).mpr
      calc
        1 * (reduced.d.get lo : Rat) = reduced.d.get lo := one_mul _
        _ ≤ D := dlo
        _ ≤ (reduced.d.get hi : Rat) * (D : Rat) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right dhi dPositive.le
    simpa only [mul_comm] using (div_le_iff₀ dPositive).mp lowerBound
  let μ := gsoCoeff reduced.b r c
  have term := (gso_term_le_row_norm reduced.b r c).trans normRat
  have sqBound : μ ^ 2 ≤ (2 ^ boundBits : Rat) ^ 2 := by
    calc
      _ ≤ μ ^ 2 * ((D : Rat) * gsoNorm reduced.b c) := by
        nth_rw 1 [← mul_one (μ ^ 2)]
        exact mul_le_mul_of_nonneg_left unit (sq_nonneg _)
      _ = (D : Rat) * (μ ^ 2 * gsoNorm reduced.b c) := by ring
      _ ≤ (D : Rat) * 2 ^ 38 := mul_le_mul_of_nonneg_left term dPositive.le
      _ ≤ _ := by
        dsimp only [D, boundBits]
        push_cast
        rw [← pow_add, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  have coeff := abs_le_of_sq_le_sq sqBound (by positivity)
  have eq := HexLLLTheory.lllState_ν_eq_coeffs reduced valid r.val c.val r.isLt c.isLt lower
  change (((reduced.ν.getRow r).get c : Int) : Rat) = (reduced.d.get hi : Rat) * μ at eq
  have numericHi : (reduced.d.get hi : Rat) ≤ 2 ^ gramDetBits (c.val + 1) := by
    exact_mod_cast native_sizeReduced_gramDet_width basis hn nle fits independent processed k hi
  have mag : |(((reduced.ν.getRow r).get c : Int) : Rat)| ≤ 2 ^ swapCoefficientBits c.val := by
    rw [eq, abs_mul, abs_of_nonneg (by positivity : (0 : Rat) ≤ reduced.d.get hi),
      swapCoefficientBits, pow_add]
    exact mul_le_mul numericHi coeff (abs_nonneg _) (by positivity)
  have integer : |(reduced.ν.getRow r).get c| ≤ (2 : Int) ^ swapCoefficientBits c.val := by
    exact_mod_cast mag
  rw [← Int.natCast_natAbs] at integer
  exact_mod_cast integer

private theorem native_sizeReduced_pivot_width {n : Nat} (basis : Hex.Matrix Int n n)
    (hn : 0 < n) (nle : n ≤ 8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (processed : Nat) (k : Fin n) (positive : 0 < k.val) :
    (pivotCoefficient ((nativeOuter basis hn processed).state.sizeReduce k.val) k).natAbs ≤
      2 ^ swapPivotCoefficientBits k.val := by
  let before := nativeOuter basis hn processed
  have good := nativeOuter_good basis hn independent processed
  have raw := LLLState.sizeReduce_ν_bound before.state k.val k.isLt good.1 good.2
    (k.val - 1) (by omega)
  have determinant := nativeOuter_gramDet_bound basis hn nle fits independent processed
    ⟨k.val - 1 + 1, Nat.succ_lt_succ (previousRow k).isLt⟩
  have indices : 35 * (k.val - 1 + 1) = swapPivotCoefficientBits k.val + 1 := by
    unfold swapPivotCoefficientBits gramDetBits
    omega
  change before.state.d.get ⟨k.val - 1 + 1, Nat.succ_lt_succ (previousRow k).isLt⟩ ≤
    2 ^ (35 * (k.val - 1 + 1)) at determinant
  rw [indices, pow_succ, Nat.mul_comm _ 2] at determinant
  change 2 * (pivotCoefficient (before.state.sizeReduce k.val) k).natAbs ≤ _ at raw
  exact Nat.le_of_mul_le_mul_left (raw.trans determinant) (by decide)

theorem outerReduced_bounds {n : Nat} (basis : Hex.Matrix Int n n) (hn : 0<n) (nle : n≤8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (processed : Nat)
    (running : (nativeOuter basis hn processed).index<n) :
    let position := nativeOuter basis hn processed
    let k := currentRow position running
    let reduced := position.state.sizeReduce k.val
    (∀ i,i≤n → ((NativeSwap.valuesOf reduced).determinant i).natAbs ≤ 2 ^ gramDetBits i) ∧
    0<(NativeSwap.valuesOf reduced).determinant k.val ∧
    (∀ r,r<n → k.val<r → ∀ c,c<r → ((NativeSwap.valuesOf reduced).coefficient r c).natAbs ≤ 2 ^ swapCoefficientBits c) ∧
    ((NativeSwap.valuesOf reduced).coefficient k.val (k.val - 1)).natAbs ≤ 2 ^ swapPivotCoefficientBits k.val := by
  dsimp only
  let k : Fin n := currentRow (nativeOuter basis hn processed) running
  let reduced := (nativeOuter basis hn processed).state.sizeReduce k.val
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
      ⟨r,hr⟩ ⟨c,cn⟩ later hc
  · have equal := NativeSwap.values_coefficient reduced k (previousRow k)
    change (NativeSwap.valuesOf reduced).coefficient k.val (k.val - 1) =
      pivotCoefficient reduced k at equal
    rw [equal]
    exact native_sizeReduced_pivot_width basis hn nle fits independent processed k
      (nativeOuter basis hn processed).index_pos

theorem outer_swapStored {n : Nat} (start finish : State) (basis : Hex.Matrix Int n n)
    (hn : 0<n) (nle : n≤8) (processed : Nat)
    (running : (nativeOuter basis hn processed).index<n)
    (tested : OuterTestResult start basis hn processed running)
    (fails : leftValue ((nativeOuter basis hn processed).state.sizeReduce
      (nativeOuter basis hn processed).index) (currentRow _ running) <
      rightValue ((nativeOuter basis hn processed).state.sizeReduce
      (nativeOuter basis hn processed).index) (currentRow _ running))
    (pc : finish.pc=BitVec.ofNat 64 (4096+4*172))
    (index : finish.getReg .x19=BitVec.ofNat 64 (max 1 ((nativeOuter basis hn processed).index-1)))
    (registers : ∀ reg,MainRegister reg → reg≠.x19 → reg≠.x21 →
      finish.getReg reg=start.getReg reg)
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
  refine ⟨pc,?_,?_,?_,nextNative,?_,?_⟩
  · exact (registers .x18 (by simp [MainRegister]) (by decide) (by decide)).trans tested.dimension
  · rw [next]
    simpa only [max_comm] using index
  · exact (registers .x23 (by simp [MainRegister]) (by decide) (by decide)).trans tested.fuel
  · intro i
    have entry := tested.constants i
    rw [temporarySlot_work] at entry ⊢
    exact entry.frame (output.constants _ (by omega) (by have := i.isLt; omega))
  · exact (registers .x2 (by simp [MainRegister]) (by decide) (by decide)).trans tested.control.stack

end HermiteSVP.RiscvCandidate.MainExecution
