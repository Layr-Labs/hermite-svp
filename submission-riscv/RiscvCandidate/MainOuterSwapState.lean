import RiscvCandidate.MainOuterTest
import RiscvCandidate.NativeSwapStored

/-! Bounds and native-state correspondence for the outer loop's swap branch. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 Hex.Internal MainLovasz
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem outerReduced_bounds {n : Nat} (basis : Hex.Matrix Int n n) (hn : 0<n) (nle : n≤8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (processed : Nat)
    (running : (nativeOuter basis hn processed).index<n) :
    let position := nativeOuter basis hn processed
    let k := currentRow position running
    let reduced := position.state.sizeReduce k.val
    (∀ i,i≤n → ((NativeSwap.valuesOf reduced).determinant i).natAbs≤2^304) ∧
    0<(NativeSwap.valuesOf reduced).determinant k.val ∧
    (∀ r,r<n → ∀ c,c<r → ((NativeSwap.valuesOf reduced).coefficient r c).natAbs≤2^610) ∧
    ((NativeSwap.valuesOf reduced).coefficient k.val (k.val - 1)).natAbs ≤ 2^303 := by
  dsimp only
  let k : Fin n := currentRow (nativeOuter basis hn processed) running
  let reduced := (nativeOuter basis hn processed).state.sizeReduce k.val
  have numeric := native_sizeReduced_bounds hn nle basis fits independent processed k.val
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have fi : i<n+1 := by omega
    rw [show (NativeSwap.valuesOf reduced).determinant i = (reduced.d.get ⟨i,fi⟩ : Int) from
      NativeSwap.values_determinant reduced ⟨i,fi⟩]
    exact (numeric.1 ⟨i,fi⟩).2
  · rw [show (NativeSwap.valuesOf reduced).determinant k.val =
      (reduced.d.get ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩ : Int) from
        NativeSwap.values_determinant reduced ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩]
    exact_mod_cast (numeric.1 ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩).1
  · intro r hr c hc
    have cn : c<n := by omega
    rw [show (NativeSwap.valuesOf reduced).coefficient r c =
      (reduced.ν.getRow ⟨r,hr⟩).get ⟨c,cn⟩ from
        NativeSwap.values_coefficient reduced ⟨r,hr⟩ ⟨c,cn⟩]
    exact (numeric.2 ⟨r,hr⟩).1 ⟨c,cn⟩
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
