import RiscvCandidate.MainOuterTest
import RiscvCandidate.NativeSwapStored

/-! Bounds and native-state correspondence for the outer loop's swap branch. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 Hex.Internal MainLovasz
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private theorem native_sizeReduced_laterCoefficient_bound {n : Nat}
    (basis : Hex.Matrix Int n n) (hn : 0 < n) (nle : n ≤ 8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (processed : Nat) (k : Nat)
    (r c : Fin n) (later : k < r.val) (lower : c.val < r.val) :
    ((((nativeOuter basis hn processed).state.sizeReduce k).ν.getRow r).get c).natAbs ≤ 2 ^ 439 := by
  let s := (nativeOuter basis hn processed).state
  let reduced := s.sizeReduce k
  have good := nativeOuter_good basis hn independent processed
  have valid := LLLState.sizeReduce_valid s k good.1
  have reducedIndependent := LLLState.sizeReduce_independent s k good.2 good.1 valid
  have norm : (reduced.b.row r).normSq ≤ (2 : Int) ^ 38 := by
    rw [sizeReduce_b_row_ne s k r (by omega)]
    exact nativeOuter_smallNorms basis hn nle fits independent processed r
  have square := scaled_coeff_sq_le reduced valid reducedIndependent (2 ^ 280)
    (native_sizeReduced_gramDet_bound basis hn nle fits independent processed k)
    r c lower (2 ^ 38) (by exact_mod_cast norm)
  have power : ((2 ^ 280 : Nat) : Rat) ^ 3 * 2 ^ 38 = (2 : Rat) ^ 878 := by
    push_cast
    rw [← pow_mul, ← pow_add]
  rw [power] at square
  exact natAbs_le_pow_of_sq_le _ 878 439 (by decide) (by exact_mod_cast square)

theorem outerReduced_bounds {n : Nat} (basis : Hex.Matrix Int n n) (hn : 0<n) (nle : n≤8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (processed : Nat)
    (running : (nativeOuter basis hn processed).index<n) :
    let position := nativeOuter basis hn processed
    let k := currentRow position running
    let reduced := position.state.sizeReduce k.val
    (∀ i,i≤n → ((NativeSwap.valuesOf reduced).determinant i).natAbs≤2^280) ∧
    0<(NativeSwap.valuesOf reduced).determinant k.val ∧
    (∀ r,r<n → k.val<r → ∀ c,c<r → ((NativeSwap.valuesOf reduced).coefficient r c).natAbs≤2^439) ∧
    ((NativeSwap.valuesOf reduced).coefficient k.val (k.val - 1)).natAbs ≤ 2^279 := by
  dsimp only
  let k : Fin n := currentRow (nativeOuter basis hn processed) running
  let reduced := (nativeOuter basis hn processed).state.sizeReduce k.val
  have numeric := native_sizeReduced_bounds hn nle basis fits independent processed k.val
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have fi : i<n+1 := by omega
    rw [show (NativeSwap.valuesOf reduced).determinant i = (reduced.d.get ⟨i,fi⟩ : Int) from
      NativeSwap.values_determinant reduced ⟨i,fi⟩]
    exact native_sizeReduced_gramDet_bound basis hn nle fits independent processed k.val ⟨i,fi⟩
  · rw [show (NativeSwap.valuesOf reduced).determinant k.val =
      (reduced.d.get ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩ : Int) from
        NativeSwap.values_determinant reduced ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩]
    exact_mod_cast (numeric.1 ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩).1
  · intro r hr later c hc
    have cn : c<n := by omega
    rw [show (NativeSwap.valuesOf reduced).coefficient r c =
      (reduced.ν.getRow ⟨r,hr⟩).get ⟨c,cn⟩ from
        NativeSwap.values_coefficient reduced ⟨r,hr⟩ ⟨c,cn⟩]
    exact native_sizeReduced_laterCoefficient_bound basis hn nle fits independent processed k.val
      ⟨r,hr⟩ ⟨c,cn⟩ later hc
  · have equal := NativeSwap.values_coefficient reduced k (previousRow k)
    change (NativeSwap.valuesOf reduced).coefficient k.val (k.val - 1) =
      pivotCoefficient reduced k at equal
    rw [equal]
    exact native_sizeReduced_pivot_bound basis hn nle fits independent processed k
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
