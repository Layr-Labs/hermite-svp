import RiscvCandidate.InitialPotentialHadamard

/-!
A failing adjacent swap cannot increase the maximum squared Gram–Schmidt
norm. After size reduction all coefficients of the updated row have absolute
value at most one, so its squared norm stays within n times that maximum.
-/
namespace HermiteSVP.RiscvCandidate

open Hex Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem swapStep_d_of_ne {n m : Nat} (s : LLLState n m) (k : Nat)
    (hk : 0 < k) (inside : k < n) (j : Fin (n + 1)) (different : j.val ≠ k) :
    (s.swapStep k).d.get j = s.d.get j := by
  unfold LLLState.swapStep
  rw [dif_pos inside, dif_pos hk]
  exact _root_.Vector.getElem_set_ne (Nat.lt_succ_of_lt inside) j.isLt (fun h => different h.symm)

private theorem swapped_pivot_product_ge {n m : Nat} (s : LLLState n m)
    (valid : s.Valid) (independent : s.b.independent) (k : Nat) (positive : 0 < k) (inside : k < n) :
    let prev : Fin (n + 1) := ⟨k - 1, by omega⟩
    let pivot : Fin (n + 1) := ⟨k, by omega⟩
    let next : Fin (n + 1) := ⟨k + 1, by omega⟩
    (s.d.get next : Rat) * s.d.get prev ≤ ((s.swapStep k).d.get pivot : Rat) * s.d.get pivot := by
  let p : Fin n := ⟨k - 1, by omega⟩
  let q : Fin n := ⟨k, inside⟩
  have adjacent : p.val + 1 = q.val := by dsimp [p, q]; omega
  have result := GramSchmidt.Int.gramDet_rowSwap_adjacent_pivot_product s.b p q adjacent
  dsimp only at result ⊢
  have nonnegative := sq_nonneg (GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs s.b) q p)
  have integer : ((s.d.get ⟨k + 1, by omega⟩ : Nat) : Int) * (s.d.get ⟨k - 1, by omega⟩ : Int) ≤
      ((s.swapStep k).d.get ⟨k, by omega⟩ : Int) * (s.d.get ⟨k, by omega⟩ : Int) := by
    rw [(LLLState.swapStep_valid s k independent valid).d_eq, valid.d_eq, valid.d_eq, valid.d_eq,
      LLLState.swapStep_b_eq s k inside positive]
    have same :
        ((GramSchmidt.Int.gramDet (Hex.Matrix.rowSwap s.b p q) k (by omega) : Nat) : Int) *
          (GramSchmidt.Int.gramDet s.b k (by omega) : Int) =
        ((GramSchmidt.Int.gramDet s.b (k + 1) (by omega) : Nat) : Int) *
          (GramSchmidt.Int.gramDet s.b (k - 1) (by omega) : Int) +
        GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs s.b) q p ^ 2 := result
    exact (le_add_of_nonneg_right nonnegative).trans_eq same.symm
  exact_mod_cast integer

def GramSchmidtCap {n m : Nat} (s : LLLState n m) (cap : Nat) : Prop :=
  ∀ j : Fin n, gsoNorm s.b j ≤ cap

private theorem swapStep_gsoCap {n m : Nat} (s : LLLState n m)
    (valid : s.Valid) (independent : s.b.independent) (k : Nat) (positive : 0 < k) (inside : k < n)
    (decrease : (s.swapStep k).d.get ⟨k, by omega⟩ ≤ s.d.get ⟨k, by omega⟩)
    (cap : Nat) (bounded : GramSchmidtCap s cap) : GramSchmidtCap (s.swapStep k) cap := by
  let swapped := s.swapStep k
  have valid' := LLLState.swapStep_valid s k independent valid
  have independent' := LLLState.swapStep_independent s k independent valid positive inside
  let p : Fin n := ⟨k - 1, by omega⟩
  let d0 : Fin (n + 1) := ⟨k - 1, by omega⟩
  let d1 : Fin (n + 1) := ⟨k, by omega⟩
  let d2 : Fin (n + 1) := ⟨k + 1, by omega⟩
  have pNext : (⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩ : Fin (n + 1)) = d1 := by
    apply Fin.ext
    dsimp [p, d1]
    omega
  have pPrev : (⟨p.val, Nat.lt_succ_of_lt p.isLt⟩ : Fin (n + 1)) = d0 := rfl
  have pNorm := bounded p
  rw [gsoNorm_stored_ratio s valid independent p, pNext, pPrev] at pNorm
  have off0 := swapStep_d_of_ne s k positive inside d0 (by dsimp [d0]; omega)
  have off2 := swapStep_d_of_ne s k positive inside d2 (by dsimp [d2]; omega)
  intro j
  rw [gsoNorm_stored_ratio swapped valid' independent' j]
  by_cases prev : j.val = k - 1
  · have eq : j = p := Fin.ext prev
    subst j
    rw [pNext, pPrev, off0]
    have order : (swapped.d.get d1 : Rat) ≤ s.d.get d1 := by exact_mod_cast decrease
    exact (div_le_div_of_nonneg_right order (by positivity)).trans pNorm
  · by_cases pivot : j.val = k
    · have eq2 : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (n + 1)) = d2 :=
        Fin.ext (by dsimp [d2]; omega)
      have eq1 : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = d1 := Fin.ext pivot
      rw [eq2, eq1, off2]
      have h1 : (0 : Rat) < swapped.d.get d1 := by exact_mod_cast stored_gram_positive swapped valid' independent' d1
      have h0 : (0 : Rat) < s.d.get d0 := by exact_mod_cast stored_gram_positive s valid independent d0
      apply le_trans _ pNorm
      exact (div_le_div_iff₀ h1 h0).mpr (by simpa only [mul_comm] using swapped_pivot_product_ge s valid independent k positive inside)
    · rw [swapStep_d_of_ne s k positive inside _ (by change j.val + 1 ≠ k; omega),
        swapStep_d_of_ne s k positive inside _ pivot, ← gsoNorm_stored_ratio s valid independent]
      exact bounded j


private theorem sizeReduce_gsoCap {n m : Nat} (s : LLLState n m) (k : Nat)
    (valid : s.Valid) (independent : s.b.independent) (cap : Nat) (bounded : GramSchmidtCap s cap) :
    GramSchmidtCap (s.sizeReduce k) cap := by
  have valid' := LLLState.sizeReduce_valid s k valid
  have independent' := LLLState.sizeReduce_independent s k independent valid valid'
  intro j
  rw [gsoNorm_stored_ratio _ valid' independent', LLLState.sizeReduce_d,
    ← gsoNorm_stored_ratio s valid independent]
  exact bounded j

private theorem sizeReduce_norm_of_gsoCap {n m : Nat} (s : LLLState n m) (k : Nat)
    (valid : s.Valid) (independent : s.b.independent)
    (cap : Nat) (bounded : GramSchmidtCap (s.sizeReduce k) cap) (R : Int)
    (large : ((n : Int)+3) * cap ≤ 4*R) (initial : NormRowsBound s R) : NormRowsBound (s.sizeReduce k) R := by
  intro i
  by_cases active : i.val = k
  · have hk : k < n := by omega
    have iEq : i = ⟨k, hk⟩ := Fin.eq_of_val_eq active
    have reset := fully_reduced_row_norm_quarter (s.sizeReduce k) cap bounded i
      (by
        intro j smaller
        rw [iEq]
        have h := LLLState.sizeReduce_size_reduced s k hk valid independent j.val (by omega)
        simpa only [gsoCoeff] using h)
    omega
  · rw [sizeReduce_b_row_ne s k i active]
    exact initial i

private theorem nativeNext_smallNorms {n m : Nat} (position next : NativePosition n m)
    (good : position.Good) (step : nativeNext position = some next)
    (cap : Nat) (R : Int) (large : ((n : Int)+3) * cap ≤ 4*R)
    (gso : GramSchmidtCap position.state cap) (initial : NormRowsBound position.state R) :
    GramSchmidtCap next.state cap ∧ NormRowsBound next.state R := by
  rcases position with ⟨s, k, hk, hkn⟩
  by_cases done : k = n
  · simp [nativeNext, done] at step
  · have inside : k < n := by omega
    have positive : 0 < k := by omega
    have gsoReduced := sizeReduce_gsoCap s k good.1 good.2 cap gso
    have normsReduced := sizeReduce_norm_of_gsoCap s k good.1 good.2 cap gsoReduced R large initial
    simp only [nativeNext, done, ↓reduceDIte] at step
    split at step
    · cases Option.some.inj step
      exact ⟨gsoReduced, normsReduced⟩
    · rename_i fails
      cases Option.some.inj step
      have valid := LLLState.sizeReduce_valid s k good.1
      have independent := LLLState.sizeReduce_independent s k good.2 good.1 valid
      have dPositive := valid_d_pos (s.sizeReduce k) valid independent k positive (by omega)
      have ratio := (swapStep_pivot_ratio (s.sizeReduce k) k positive inside dPositive
        (by push Not at fails; exact fails)).trans
        (Nat.mul_le_mul_right _ (lovaszNumerator_le k))
      have pivotDecrease : ((s.sizeReduce k).swapStep k).d.get ⟨k, by omega⟩ ≤
          (s.sizeReduce k).d.get ⟨k, by omega⟩ := by omega
      exact ⟨swapStep_gsoCap (s.sizeReduce k) valid independent k positive inside pivotDecrease cap gsoReduced,
        swapStep_norm_bound _ k R normsReduced⟩

private theorem nativeLoop_smallNorms {n m : Nat} (position : NativePosition n m)
    (good : position.Good) (cap : Nat) (R : Int) (large : ((n : Int)+3) * cap ≤ 4*R)
    (gso : GramSchmidtCap position.state cap) (initial : NormRowsBound position.state R)
    (fuel : Nat) : GramSchmidtCap (loopWithin nativeNext fuel position).state cap ∧
      NormRowsBound (loopWithin nativeNext fuel position).state R := by
  induction fuel generalizing position with
  | zero => exact ⟨gso, initial⟩
  | succ fuel ih =>
    cases step : nativeNext position with
    | none => simpa only [loopWithin, step] using And.intro gso initial
    | some next =>
      have nextGood := (nativeProgressRules.step position next good step).1
      have nextBounds := nativeNext_smallNorms position next good step cap R large gso initial
      simpa only [loopWithin, step] using ih next nextGood nextBounds.1 nextBounds.2

theorem nativeOuter_smallNorms {n : Nat} (basis : Hex.Matrix Int n n)
    (hn : 0 < n) (nle : n ≤ 8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (fuel : Nat) :
    NormRowsBound (nativeOuter basis hn fuel).state (2 ^ 37) := by
  let position : NativePosition n n := ⟨LLLState.ofBasis basis, 1, by omega, hn⟩
  have good : position.Good := ⟨HexLLLTheory.LLLState.ofBasis_valid basis, independent⟩
  have initial := initial_norm_bound_35 nle basis fits
  have gso : GramSchmidtCap position.state (2 ^ 35) := fun j =>
    initial_gsoNorm_le_35 nle basis fits j
  have large : ((n : Int)+3) * (2 ^ 35 : Nat) ≤ 4*2^37 := by
    push_cast
    have dim : (n : Int) ≤ 8 := by exact_mod_cast nle
    calc
      _ ≤ 11 * (2 : Int)^35 := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      _ ≤ _ := by decide
  have row : NormRowsBound position.state (2^37) := by
    intro i
    exact (initial i).trans (by decide)
  exact (nativeLoop_smallNorms position good (2 ^ 35) (2 ^ 37) large gso row fuel).2


/-- Every row of the size-reduced native state, including the freshly reduced
active row, keeps the squared-norm cap `2^37`. -/
theorem nativeOuter_sizeReduce_smallNorms {n : Nat} (basis : Hex.Matrix Int n n)
    (hn : 0 < n) (nle : n ≤ 8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (fuel k : Nat) :
    NormRowsBound ((nativeOuter basis hn fuel).state.sizeReduce k) (2 ^ 37) := by
  let position : NativePosition n n := ⟨LLLState.ofBasis basis, 1, by omega, hn⟩
  have good : position.Good := ⟨HexLLLTheory.LLLState.ofBasis_valid basis, independent⟩
  have initial := initial_norm_bound_35 nle basis fits
  have gso : GramSchmidtCap position.state (2 ^ 35) := fun j =>
    initial_gsoNorm_le_35 nle basis fits j
  have large : ((n : Int)+3) * (2 ^ 35 : Nat) ≤ 4*2^37 := by
    push_cast
    have dim : (n : Int) ≤ 8 := by exact_mod_cast nle
    calc
      _ ≤ 11 * (2 : Int)^35 := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      _ ≤ _ := by decide
  have row : NormRowsBound position.state (2^37) := by
    intro i
    exact (initial i).trans (by decide)
  have both := nativeLoop_smallNorms position good (2 ^ 35) (2 ^ 37) large gso row fuel
  have current := nativeOuter_good basis hn independent fuel
  exact sizeReduce_norm_of_gsoCap _ k current.1 current.2 _
    (sizeReduce_gsoCap _ k current.1 current.2 _ both.1) _ large both.2

theorem nativeOuter_gramDet_bound {n : Nat} (basis : Hex.Matrix Int n n)
    (hn : 0 < n) (nle : n ≤ 8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (fuel : Nat) (j : Fin (n + 1)) :
    (nativeOuter basis hn fuel).state.d.get j ≤ 2 ^ (35 * j.val) := by
  let position : NativePosition n n := ⟨LLLState.ofBasis basis, 1, by omega, hn⟩
  have good : position.Good := ⟨HexLLLTheory.LLLState.ofBasis_valid basis, independent⟩
  have initial : position.state.d.get j ≤ 2 ^ (35 * j.val) := by
    change (LLLState.ofBasis basis).d.get j ≤ _
    rw [(HexLLLTheory.LLLState.ofBasis_valid basis).d_eq]
    exact native_gramDet_hadamard nle basis fits independent j.val (by have := j.isLt; omega)
  exact (nativeLoop_d_le position good fuel j).trans initial

theorem nativeOuter_smallGramDet {n : Nat} (basis : Hex.Matrix Int n n)
    (hn : 0 < n) (nle : n ≤ 8)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (fuel : Nat) (j : Fin (n + 1)) :
    (nativeOuter basis hn fuel).state.d.get j ≤ 2 ^ 280 :=
  (nativeOuter_gramDet_bound basis hn nle fits independent fuel j).trans
    (Nat.pow_le_pow_right (by decide) (by have := j.isLt; omega))

end HermiteSVP.RiscvCandidate
