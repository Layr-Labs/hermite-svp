import RiscvCandidate.MainLovasz

/-! Native successor and terminal-state facts for concrete outer-loop composition. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Hex Hex.Internal MainLovasz
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def currentRow {n : Nat} (position : NativePosition n n) (running : position.index<n) : Fin n :=
  ⟨position.index,running⟩

theorem nativeNext_none_iff {n : Nat} (position : NativePosition n n) :
    nativeNext position = none ↔ position.index = n := by
  unfold nativeNext
  dsimp only
  split_ifs <;> simp_all

theorem nativeNext_advance {n : Nat} (position : NativePosition n n)
    (running : position.index<n)
    (passes : ¬leftValue (position.state.sizeReduce position.index) (currentRow position running) <
      rightValue (position.state.sizeReduce position.index) (currentRow position running)) :
    nativeNext position = some ⟨position.state.sizeReduce position.index,position.index+1,
      by omega,by omega⟩ := by
  have values := values_lovasz (position.state.sizeReduce position.index) (currentRow position running)
  rw [values.1,values.2] at passes
  simp only [nextDeterminant,previousDeterminant,pivotCoefficient,pivotDeterminant,currentRow,previousRow] at passes
  unfold nativeNext
  rw [dif_neg (Nat.ne_of_lt running)]
  dsimp only
  rw [if_pos (le_of_not_gt passes)]

theorem nativeNext_swap {n : Nat} (position : NativePosition n n)
    (running : position.index<n)
    (fails : leftValue (position.state.sizeReduce position.index) (currentRow position running) <
      rightValue (position.state.sizeReduce position.index) (currentRow position running)) :
    nativeNext position = some ⟨(position.state.sizeReduce position.index).swapStep position.index,
      max (position.index-1) 1,by omega,by have := position.index_pos; omega⟩ := by
  have values := values_lovasz (position.state.sizeReduce position.index) (currentRow position running)
  rw [values.1,values.2] at fails
  simp only [nextDeterminant,previousDeterminant,pivotCoefficient,pivotDeterminant,currentRow,previousRow] at fails
  unfold nativeNext
  rw [dif_neg (Nat.ne_of_lt running)]
  dsimp only
  rw [if_neg (not_le_of_gt fails)]

theorem nativeOuter_succ {n : Nat} (basis : Hex.Matrix Int n n) (hn : 0<n) (fuel : Nat)
    (next : NativePosition n n) (step : nativeNext (nativeOuter basis hn fuel) = some next) :
    nativeOuter basis hn (fuel+1) = next := by
  unfold nativeOuter
  rw [loopWithin_add]
  change loopWithin nativeNext 1 (nativeOuter basis hn fuel) = next
  rw [loopWithin,step]
  rfl

theorem nativeOuter_done_stable {n : Nat} (basis : Hex.Matrix Int n n) (hn : 0<n)
    (fuel extra : Nat) (done : (nativeOuter basis hn fuel).index = n) :
    nativeOuter basis hn (fuel+extra) = nativeOuter basis hn fuel := by
  unfold nativeOuter
  rw [loopWithin_add]
  apply loopWithin_of_done
  exact (nativeNext_none_iff _).mpr done

theorem nativeOuter_16808_done {n : Nat} (basis : Hex.Matrix Int n n) (hn : 0<n) (nle : n≤8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) : (nativeOuter basis hn 16808).index = n := by
  let position : NativePosition n n := ⟨LLLState.ofBasis basis,1,by omega,hn⟩
  have good : position.Good := ⟨HexLLLTheory.LLLState.ofBasis_valid basis,independent⟩
  have potential : position.state.potential < 2^1400 := native_initial_potential_bound nle basis fits
  have done := nativeProgressRules.log_fuel_finishes 1400 position good potential
  have stable := nativeProgressRules.log_fuel_stable 1400 position good potential (8-n)
  have full : 12*1400+n+(8-n)=16808 := by omega
  rw [full] at stable
  apply (nativeNext_none_iff _).mp
  change nativeNext (loopWithin nativeNext 16808 position) = none
  rw [stable]
  exact done

theorem nativeOuter_terminal_eq {n : Nat} (basis : Hex.Matrix Int n n) (hn : 0<n)
    (fuel : Nat) (bound : fuel≤16808) (done : (nativeOuter basis hn fuel).index=n) :
    nativeOuter basis hn fuel = nativeOuter basis hn 16808 := by
  have stable := nativeOuter_done_stable basis hn fuel (16808-fuel) done
  rw [Nat.add_sub_of_le bound] at stable
  exact stable.symm

theorem nativeOuter_boundedBasis {n : Nat} (basis : Basis n) (hn : 0<n) :
    (nativeOuter (hexBasis basis) hn baselineIterations).state.b = boundedBasis basis hn := by
  unfold nativeOuter boundedBasis
  exact (nativeLoop_eq ⟨LLLState.ofBasis (hexBasis basis),1,by omega,hn⟩ baselineIterations).symm

end HermiteSVP.RiscvCandidate.MainExecution
