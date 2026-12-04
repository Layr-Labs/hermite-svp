import RiscvCandidate.NativeSwapAccessors
import RiscvCandidate.MainSwapSpec
import RiscvCandidate.MainReduceStored

/-! Exact native-state reconstruction from the machine swap's raw slot contract. -/
namespace HermiteSVP.RiscvCandidate.NativeSwap
open Riscv RiscvZkvm.Rv64 MainExecution MainLovasz Hex Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {n : Nat}

def valuesOf (s : LLLState n n) : MainSwap.Values where
  basis := fun row col => if hr : row<n then rowValue s.b ⟨row,hr⟩ col else 0
  coefficient := fun row col => if hr : row<n then rowValue s.ν ⟨row,hr⟩ col else 0
  determinant := fun i => if hi : i<n+1 then (s.d.get ⟨i,hi⟩ : Int) else 0

@[simp] theorem values_basis (s : LLLState n n) (row col : Fin n) :
    (valuesOf s).basis row.val col.val = (s.b.getRow row).get col := by
  simp only [valuesOf,row.isLt,dif_pos,rowValue_fin]
@[simp] theorem values_coefficient (s : LLLState n n) (row col : Fin n) :
    (valuesOf s).coefficient row.val col.val = (s.ν.getRow row).get col := by
  simp only [valuesOf,row.isLt,dif_pos,rowValue_fin]
@[simp] theorem values_determinant (s : LLLState n n) (i : Fin (n+1)) :
    (valuesOf s).determinant i.val = (s.d.get i : Int) := by
  simp only [valuesOf,i.isLt,dif_pos]

theorem numerator_values (s : LLLState n n) (k : Fin n) :
    MainSwap.numerator (valuesOf s) k.val = MainLovasz.numerator s k := by
  unfold MainSwap.numerator MainLovasz.numerator
  rw [show (valuesOf s).determinant (k.val+1) = (nextDeterminant s k : Int) from
      values_determinant s ⟨k.val+1,Nat.succ_lt_succ k.isLt⟩,
    show (valuesOf s).determinant (k.val-1) = (previousDeterminant s k : Int) from
      values_determinant s ⟨k.val-1,Nat.lt_succ_of_lt (previousRow k).isLt⟩,
    show (valuesOf s).coefficient k.val (k.val-1) = pivotCoefficient s k from
      values_coefficient s k (previousRow k)]

theorem previous_values (s : LLLState n n) (k row : Fin n) :
    MainSwap.previousValue (valuesOf s) k.val row.val = laterPrevious s k row := by
  unfold MainSwap.previousValue laterPrevious
  rw [show (valuesOf s).determinant (k.val-1) = (previousDeterminant s k : Int) from
      values_determinant s ⟨k.val-1,Nat.lt_succ_of_lt (previousRow k).isLt⟩,
    show (valuesOf s).determinant k.val = (pivotDeterminant s k : Int) from
      values_determinant s ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩,
    values_coefficient s row k,
    show (valuesOf s).coefficient k.val (k.val-1) = pivotCoefficient s k from
      values_coefficient s k (previousRow k),
    show (valuesOf s).coefficient row.val (k.val-1) = (s.ν.getRow row).get (previousRow k) from
      values_coefficient s row (previousRow k)]

theorem current_values (s : LLLState n n) (k row : Fin n) :
    MainSwap.currentValue (valuesOf s) k.val row.val = laterCurrent s k row := by
  unfold MainSwap.currentValue laterCurrent
  rw [show (valuesOf s).determinant (k.val+1) = (nextDeterminant s k : Int) from
      values_determinant s ⟨k.val+1,Nat.succ_lt_succ k.isLt⟩,
    show (valuesOf s).determinant k.val = (pivotDeterminant s k : Int) from
      values_determinant s ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩,
    values_coefficient s row k,
    show (valuesOf s).coefficient k.val (k.val-1) = pivotCoefficient s k from
      values_coefficient s k (previousRow k),
    show (valuesOf s).coefficient row.val (k.val-1) = (s.ν.getRow row).get (previousRow k) from
      values_coefficient s row (previousRow k)]

theorem input_of_native (state : State) (s : LLLState n n) (stored : NativeStored state s) :
    MainSwap.InputStored state n (valuesOf s) := by
  constructor
  · intro row hr col hc
    have entry := stored.basis ⟨row,hr⟩ ⟨col,hc⟩
    simpa only [basisSlot_work,valuesOf,hr,hc,dif_pos,rowValue] using entry
  · intro row hr col hc
    have cn : col<n := by omega
    have entry := stored.coefficients ⟨row,hr⟩ ⟨col,cn⟩ hc
    simpa only [coefficientSlot_work,valuesOf,hr,cn,dif_pos,rowValue] using entry
  · intro i hi
    have lt : i<n+1 := by omega
    have entry := stored.determinants ⟨i,lt⟩
    simpa only [determinantSlot_work,valuesOf,lt,dif_pos] using entry

private theorem unaffected_basis (n k row col : Nat) (nle : n≤8)
    (hk : k<n) (hr : row<n) (hc : col<n) (nk : row≠k) (np : row≠k-1) :
    ¬MainSwap.Affected n k (8*row+col) := by
  intro affected
  rcases affected with pivot | ⟨c,cn,location⟩ | ⟨c,cp,location⟩ | ⟨r,kr,rn,location⟩
  · omega
  · rcases location with location|location <;> omega
  · rcases location with location|location <;> omega
  · rcases location with location|location <;> omega

private theorem unaffected_determinant (n k i : Nat) (nle : n≤8) (hk : k<n)
    (hi : i≤n) (ne : i≠k) : ¬MainSwap.Affected n k (192+i) := by
  intro affected
  rcases affected with pivot | ⟨c,cn,location⟩ | ⟨c,cp,location⟩ | ⟨r,kr,rn,location⟩
  · omega
  · rcases location with location|location <;> omega
  · rcases location with location|location <;> omega
  · rcases location with location|location <;> omega

private theorem unaffected_square (n k i : Nat) (nle : n≤8) (hk : k<n)
    (hi : i<n) (ne : i≠k) : ¬MainSwap.Affected n k (210+i) := by
  intro affected
  rcases affected with pivot | ⟨c,cn,location⟩ | ⟨c,cp,location⟩ | ⟨r,kr,rn,location⟩
  · omega
  · rcases location with location|location <;> omega
  · rcases location with location|location <;> omega
  · rcases location with location|location <;> omega

private theorem unaffected_coefficient (n k row col : Nat) (nle : n≤8) (hk : k<n)
    (hr : row<n) (hc : col<n)
    (prefixSafe : ¬((row=k ∨ row=k-1) ∧ col<k-1))
    (laterSafe : ¬(k<row ∧ (col=k-1 ∨ col=k))) :
    ¬MainSwap.Affected n k (64+8*row+col) := by
  intro affected
  rcases affected with pivot | ⟨c,cn,location⟩ | ⟨c,cp,location⟩ | ⟨r,kr,rn,location⟩
  · omega
  · rcases location with location|location <;> omega
  · rcases location with location|location <;> omega
  · rcases location with location|location <;> omega

theorem native_of_output (start finish : State) (s : LLLState n n) (k : Fin n)
    (positive : 0<k.val) (nle : n≤8) (before : NativeStored start s)
    (output : MainSwap.OutputStored start finish n k.val (valuesOf s)) :
    NativeStored finish (s.swapStep k.val) := by
  have keepCoeff (row col : Fin n) (lower : col.val≤row.val)
      (prefixSafe : ¬((row.val=k.val ∨ row.val=k.val-1) ∧ col.val<k.val-1))
      (laterSafe : ¬(k.val<row.val ∧ (col.val=k.val-1 ∨ col.val=k.val))) :
      StoresInt finish (coefficientSlot row.val col.val) ((s.ν.getRow row).get col) := by
    have entry := before.coefficients row col lower
    rw [coefficientSlot_work] at entry ⊢
    exact entry.frame (output.memory _ (by have := row.isLt; have := col.isLt; omega)
      (unaffected_coefficient n k.val row.val col.val nle k.isLt row.isLt col.isLt prefixSafe laterSafe))
  constructor
  · intro row col
    rw [basis_get s k positive]
    by_cases same : row=k
    · subst row
      rw [if_pos rfl,basisSlot_work]
      have value := values_basis s (previousRow k) col
      change (valuesOf s).basis (k.val-1) col.val = _ at value
      simpa only [value] using (output.basis col.val col.isLt).1
    · rw [if_neg same]
      by_cases prev : row=previousRow k
      · subst row
        rw [if_pos rfl,basisSlot_work]
        simpa only [values_basis,previousRow] using (output.basis col.val col.isLt).2
      · rw [if_neg prev]
        have entry := before.basis row col
        rw [basisSlot_work] at entry ⊢
        refine (shadow_of_frame (output.memory _ (by have := row.isLt; have := col.isLt; omega) ?_)).trans entry
        exact unaffected_basis n k.val row.val col.val nle k.isLt row.isLt col.isLt
          (by intro eq; exact same (Fin.ext eq))
          (by intro eq; exact prev (Fin.ext eq))
  · intro row col lower
    by_cases later : k.val<row.val
    · rw [coefficients_later s k positive row col later]
      by_cases curr : col.val=k.val
      · have same : col=k := Fin.ext curr
        subst col
        rw [if_pos rfl,coefficientSlot_work]
        simpa only [current_values] using (output.later row.val later row.isLt).2
      · rw [if_neg curr]
        by_cases prev : col.val=(previousRow k).val
        · have same : col=previousRow k := Fin.ext prev
          subst col
          rw [if_pos rfl,coefficientSlot_work]
          simpa only [previous_values,previousRow] using (output.later row.val later row.isLt).1
        · rw [if_neg prev]
          exact keepCoeff row col lower (by omega) (by simp only [previousRow] at prev; omega)
    · by_cases current : row=k
      · subst row
        rw [coefficients_current s k positive]
        by_cases pivot : col.val=(previousRow k).val
        · rw [if_pos pivot]
          have same : col=previousRow k := Fin.ext pivot
          subst col
          exact keepCoeff k (previousRow k) lower (by simp only [previousRow]; omega)
            (by omega)
        · rw [if_neg pivot]
          by_cases small : col.val<(previousRow k).val
          · rw [if_pos small,coefficientSlot_work]
            have value := values_coefficient s (previousRow k) col
            change (valuesOf s).coefficient (k.val-1) col.val = _ at value
            simpa only [value] using (output.prefixRows col.val small).1
          · rw [if_neg small]
            exact keepCoeff k col lower (by simp only [previousRow] at small; omega) (by omega)
      · by_cases previous : row=previousRow k
        · subst row
          rw [coefficients_previous s k positive]
          by_cases small : col.val<(previousRow k).val
          · rw [if_pos small,coefficientSlot_work]
            simpa only [values_coefficient,previousRow] using (output.prefixRows col.val small).2
          · rw [if_neg small]
            exact keepCoeff (previousRow k) col lower (by simp only [previousRow] at small ⊢; omega)
              (by simp only [previousRow]; omega)
        · have earlier : row.val<(previousRow k).val := by
            have nk : row.val≠k.val := by intro eq; exact current (Fin.ext eq)
            have np : row.val≠(previousRow k).val := by intro eq; exact previous (Fin.ext eq)
            simp only [previousRow] at np ⊢
            omega
          rw [coefficients_earlier s k positive row col earlier]
          exact keepCoeff row col lower (by simp only [previousRow] at earlier; omega) (by omega)
  · intro i
    by_cases pivot : i.val=k.val
    · have same : i = ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩ := Fin.ext pivot
      subst i
      rw [determinant_get_int s k positive,determinantSlot_work]
      simpa only [numerator_values,
        show (valuesOf s).determinant k.val = (pivotDeterminant s k : Int) from
          values_determinant s ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩] using output.pivot
    · rw [determinant_get s k positive,if_neg pivot]
      have entry := before.determinants i
      rw [determinantSlot_work] at entry ⊢
      exact entry.frame (output.memory _ (by have := i.isLt; omega)
        (unaffected_determinant n k.val i.val nle k.isLt (by have := i.isLt; omega) pivot))
  · intro i
    by_cases pivot : i.val=k.val
    · have same : i = k := Fin.ext pivot
      subst i
      rw [determinant_get_int s k positive]
      show StoresInt finish (workSlot (210+k.val)) _
      simpa only [numerator_values,
        show (valuesOf s).determinant k.val = (pivotDeterminant s k : Int) from
          values_determinant s ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩] using output.square
    · rw [determinant_get s k positive,if_neg pivot]
      exact (before.squares i).frame (output.memory _ (by have := i.isLt; omega)
        (unaffected_square n k.val i.val nle k.isLt i.isLt pivot))

end HermiteSVP.RiscvCandidate.NativeSwap
