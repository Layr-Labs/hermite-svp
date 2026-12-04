import RiscvCandidate.LLLLoopBound
import RiscvCandidate.LLLNormBounds
import RiscvCandidate.LLLInputBounds

namespace HermiteSVP.RiscvCandidate
open Hex Hex.Internal

/-- A failing swap changes just one stored leading Gram determinant, and
that determinant decreases. -/
theorem swapStep_d_le {n m : Nat} (s : LLLState n m) (k : Nat)
    (hk0 : 0 < k) (hk : k < n)
    (pivot : (s.swapStep k).d.get ⟨k, Nat.lt_succ_of_lt hk⟩ ≤
      s.d.get ⟨k, Nat.lt_succ_of_lt hk⟩) (i : Fin (n + 1)) :
    (s.swapStep k).d.get i ≤ s.d.get i := by
  by_cases hi : i.val = k
  · have idx : i = ⟨k, Nat.lt_succ_of_lt hk⟩ := Fin.eq_of_val_eq hi
    simpa only [idx] using pivot
  · have same : (s.swapStep k).d.get i = s.d.get i := by
      unfold LLLState.swapStep
      rw [dif_pos hk, dif_pos hk0]
      exact _root_.Vector.getElem_set_ne (Nat.lt_succ_of_lt hk) i.isLt (fun h => hi h.symm)
    exact same.le

/-- Each stored determinant is individually nonincreasing at every actual
outer transition, including the final determinant and the zero prefix. -/
theorem nativeNext_d_le {n m : Nat} (position next : NativePosition n m)
    (good : position.Good) (step : nativeNext position = some next) (i : Fin (n + 1)) :
    next.state.d.get i ≤ position.state.d.get i := by
  rcases position with ⟨s, k, hk, hkn⟩
  by_cases done : k = n
  · simp [nativeNext, done] at step
  · have running : k < n := by omega
    have valid := LLLState.sizeReduce_valid s k good.1
    have independent := LLLState.sizeReduce_independent s k good.2 good.1 valid
    simp only [nativeNext, done, ↓reduceDIte] at step
    split at step
    · cases Option.some.inj step
      simp only [LLLState.sizeReduce_d, le_refl]
    · rename_i failed
      have positive := valid_d_pos (s.sizeReduce k) valid independent k (by omega) (by omega)
      have ratio := (swapStep_pivot_ratio (s.sizeReduce k) k (by omega) running positive
        (by push Not at failed; exact failed)).trans
        (Nat.mul_le_mul_right _ (lovaszNumerator_le k))
      have pivot : ((s.sizeReduce k).swapStep k).d.get ⟨k, Nat.lt_succ_of_lt running⟩ ≤
          (s.sizeReduce k).d.get ⟨k, Nat.lt_succ_of_lt running⟩ := by omega
      have le := swapStep_d_le (s.sizeReduce k) k (by omega) running pivot i
      cases Option.some.inj step
      simpa only [LLLState.sizeReduce_d] using le

/-- The determinant bound holds after any number of native outer iterations. -/
theorem nativeLoop_d_le {n m : Nat} (position : NativePosition n m)
    (good : position.Good) (fuel : Nat) (i : Fin (n + 1)) :
    (loopWithin nativeNext fuel position).state.d.get i ≤ position.state.d.get i := by
  induction fuel generalizing position with
  | zero => exact le_refl _
  | succ fuel ih =>
      cases step : nativeNext position with
      | none => simp only [loopWithin, step, le_refl]
      | some next =>
          have nextGood := (nativeProgressRules.step position next good step).1
          have bound := (ih next nextGood).trans (nativeNext_d_le position next good step i)
          simpa only [loopWithin, step] using bound

/-- Once initial Gram determinants fit this cap, all outer states retain it. -/
theorem nativeLoop_d_bound {n m : Nat} (position : NativePosition n m)
    (good : position.Good) (D : Nat)
    (initial : ∀ i : Fin (n + 1), position.state.d.get i ≤ D)
    (fuel : Nat) (i : Fin (n + 1)) :
    (loopWithin nativeNext fuel position).state.d.get i ≤ D :=
  (nativeLoop_d_le position good fuel i).trans (initial i)

/-- Rounding a quotient by a positive integer cannot increase magnitude by
more than one. This is the exact `nearestQuotient` executed by size reduction. -/
theorem nearestQuotient_abs_le (a : Int) (d : Nat) (positive : 0 < d) :
    (LLLState.nearestQuotient a d).natAbs ≤ a.natAbs + 1 := by
  let q := LLLState.nearestQuotient a d
  let t : Int := 2 * a + d
  let v : Int := 2 * d
  have dpos : (0 : Int) < d := by exact_mod_cast positive
  have vpos : 0 < v := by dsimp [v]; positivity
  have remainder_nonneg := Int.fmod_nonneg_of_pos t vpos
  have remainder_lt := Int.fmod_lt_of_pos t vpos
  have identity : Int.fmod t v = t - q * v := by
    dsimp [q, t, v, LLLState.nearestQuotient]
    rw [Int.fmod_def]
    ring
  rw [identity] at remainder_nonneg remainder_lt
  have abs_nonneg : (0 : Int) ≤ a.natAbs := by positivity
  have lower : -(a.natAbs : Int) ≤ a := by omega
  have upper : a ≤ (a.natAbs : Int) := by omega
  have multiply : (a.natAbs : Int) ≤ (a.natAbs : Int) * d := by
    nlinarith
  have qUpper : q ≤ (a.natAbs : Int) + 1 := by
    have mulUpper : q * v ≤ ((a.natAbs : Int) + 1) * v := by
      dsimp [t, v] at *
      nlinarith
    exact Int.le_of_mul_le_mul_right mulUpper vpos
  have qLower : -((a.natAbs : Int) + 1) ≤ q := by
    have mulLower : -((a.natAbs : Int) + 1) * v ≤ q * v := by
      dsimp [t, v] at *
      nlinarith
    exact Int.le_of_mul_le_mul_right mulLower vpos
  change q.natAbs ≤ a.natAbs + 1
  omega

/-- Magnitude of one exact multiply-subtract, used for both coefficient and
basis-coordinate updates. The product itself has the smaller bound `Q * Y`. -/
theorem sub_mul_abs_le (x q y : Int) (X Q Y : Nat)
    (hx : x.natAbs ≤ X) (hq : q.natAbs ≤ Q) (hy : y.natAbs ≤ Y) :
    (x - q * y).natAbs ≤ X + Q * Y := by
  calc
    _ ≤ x.natAbs + (q * y).natAbs := Int.natAbs_sub_le _ _
    _ = x.natAbs + q.natAbs * y.natAbs := by rw [Int.natAbs_mul]
    _ ≤ _ := Nat.add_le_add hx (Nat.mul_le_mul hq hy)

/-- If earlier reduced coefficients and Gram determinants are at most `D`,
one descending reduction column grows the current row's coefficient cap by
at most `2 * (D + 1)`. -/
theorem column_coefficient_bound (x q y : Int) (A D : Nat)
    (positive : 0 < A) (hx : x.natAbs ≤ A) (hq : q.natAbs ≤ A + 1)
    (hy : y.natAbs ≤ D) :
    (x - q * y).natAbs ≤ A * (2 * (D + 1)) := by
  have bound := sub_mul_abs_le x q y A (A + 1) D hx hq hy
  have inequality : A + (A + 1) * D ≤ A * (2 * (D + 1)) := by nlinarith
  exact bound.trans inequality


/-- Both arrays of the active row have an integer magnitude cap. -/
def ActiveRowBound {n m : Nat} (s : LLLState n m) (k : Fin n) (A : Nat) : Prop :=
  (∀ j : Fin n, ((s.ν.getRow k).get j).natAbs ≤ A) ∧
    (∀ j : Fin m, ((s.b.getRow k).get j).natAbs ≤ A)

/-- Earlier rows are left intact by every column of the active row sweep. -/
def EarlierRowsBound {n m : Nat} (s : LLLState n m) (k : Fin n) (U : Nat) : Prop :=
  ∀ i : Fin n, i.val < k.val → ActiveRowBound s i U

private theorem vector_set_abs_le {n : Nat} (v : _root_.Vector Int n) (U : Nat)
    (bounded : ∀ i : Fin n, (v.get i).natAbs ≤ U) (j : Fin n) (x : Int)
    (hx : x.natAbs ≤ U) (i : Fin n) : ((v.set j x).get i).natAbs ≤ U := by
  by_cases eq : i = j
  · subst i
    rw [show (v.set j x).get j = x from _root_.Vector.getElem_set_self j.isLt]
    exact hx
  · have different : j.val ≠ i.val := fun h => eq (Fin.eq_of_val_eq h.symm)
    rw [show (v.set j x).get i = v.get i from
      _root_.Vector.getElem_set_ne j.isLt i.isLt different]
    exact bounded i

private theorem foldl_set_abs_le {n : Nat} {α : Type*} (xs : List α)
    (index : α → Fin n) (value : α → Int) (v : _root_.Vector Int n) (U : Nat)
    (bounded : ∀ i : Fin n, (v.get i).natAbs ≤ U)
    (updates : ∀ a ∈ xs, (value a).natAbs ≤ U) (i : Fin n) :
    ((xs.foldl (fun v a => v.set (index a) (value a)) v).get i).natAbs ≤ U := by
  induction xs generalizing v with
  | nil => exact bounded i
  | cons a rest ih =>
    apply ih
    · exact vector_set_abs_le v U bounded (index a) (value a) (updates a List.mem_cons_self)
    · exact fun x hx => updates x (List.mem_cons.mpr (.inr hx))

/-- A single real size-reduction column obeys the coefficient and basis
bound simultaneously; the earlier rows are not changed. -/
theorem sizeReduceColumn_active_bound {n m : Nat} (s : LLLState n m) (j k : Fin n)
    (hjk : j.val < k.val) (A U : Nat) (apos : 0 < A)
    (active : ActiveRowBound s k A) (source : ActiveRowBound s j U)
    (dpositive : 0 < s.d.get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    (dbound : s.d.get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ≤ U) :
    ActiveRowBound (s.sizeReduceColumn j k hjk) k (A * (2 * (U + 1))) := by
  let r := LLLState.nearestQuotient ((s.ν.getRow k).get j)
    (s.d.get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
  have rbound : r.natAbs ≤ A + 1 :=
    (nearestQuotient_abs_le _ _ dpositive).trans (Nat.add_le_add_right (active.1 j) 1)
  have enlarges : A ≤ A * (2 * (U + 1)) := by nlinarith
  by_cases reduce : LLLState.nearestQuotient ((s.ν.getRow k).get j)
      (s.d.get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ≠ 0
  · have nuRow : (s.sizeReduceColumn j k hjk).ν.getRow k =
        (Fin.foldl j.val
          (fun (row : _root_.Vector Int n) (l : Fin j.val) =>
            let lFin : Fin n := ⟨l.val, Nat.lt_trans l.isLt j.isLt⟩
            row.set lFin ((s.ν.getRow k).get lFin - r * (s.ν.getRow j).get lFin))
          (s.ν.getRow k)).set j ((s.ν.getRow k).get j -
            r * Int.ofNat (s.d.get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) := by
      unfold LLLState.sizeReduceColumn
      rw [dif_pos reduce]
      exact Hex.Matrix.setRow_get_self s.ν k _
    constructor
    · intro l
      rw [nuRow]
      apply vector_set_abs_le
      · intro i
        rw [Fin.foldl_eq_finRange_foldl]
        apply foldl_set_abs_le
        · exact fun t => (active.1 t).trans enlarges
        · intro t _
          exact column_coefficient_bound _ _ _ A U apos (active.1 _) rbound (source.1 _)
      · apply column_coefficient_bound _ _ _ A U apos (active.1 _) rbound
        exact dbound
    · intro l
      unfold LLLState.sizeReduceColumn
      rw [dif_pos reduce]
      change ((GramSchmidt.Int.sizeReduce s.b j k r).getRow k |>.get l).natAbs ≤ _
      unfold GramSchmidt.Int.sizeReduce
      change ((Hex.Matrix.rowAdd s.b j k (-r))[k][l]).natAbs ≤ _
      rw [Hex.Matrix.getElem_rowAdd, if_pos rfl]
      simp only [neg_mul, ← sub_eq_add_neg]
      exact column_coefficient_bound _ _ _ A U apos (active.2 _) rbound (source.2 _)
  · have unchanged : s.sizeReduceColumn j k hjk = s := by
      unfold LLLState.sizeReduceColumn; rw [dif_neg reduce]
    rw [unchanged]
    exact ⟨fun l => (active.1 l).trans enlarges, fun l => (active.2 l).trans enlarges⟩


/-- A column modifies no row other than the active one. -/
theorem sizeReduceColumn_other_row {n m : Nat} (s : LLLState n m) (j k i : Fin n)
    (hjk : j.val < k.val) (different : i ≠ k) (U : Nat)
    (bounded : ActiveRowBound s i U) :
    ActiveRowBound (s.sizeReduceColumn j k hjk) i U := by
  by_cases reduce : LLLState.nearestQuotient ((s.ν.getRow k).get j)
      (s.d.get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ≠ 0
  · constructor
    · intro l
      have row_eq : (s.sizeReduceColumn j k hjk).ν.getRow i = s.ν.getRow i := by
        unfold LLLState.sizeReduceColumn
        rw [dif_pos reduce]
        exact Hex.Matrix.setRow_row_ne _ _ _ _ different
      rw [row_eq]
      exact bounded.1 l
    · intro l
      unfold LLLState.sizeReduceColumn
      rw [dif_pos reduce]
      change ((GramSchmidt.Int.sizeReduce s.b j k _).getRow i |>.get l).natAbs ≤ _
      unfold GramSchmidt.Int.sizeReduce
      change ((Hex.Matrix.rowAdd s.b j k _)[i][l]).natAbs ≤ _
      rw [Hex.Matrix.getElem_rowAdd, if_neg different]
      exact bounded.2 l
  · have unchanged : s.sizeReduceColumn j k hjk = s := by
      unfold LLLState.sizeReduceColumn; rw [dif_neg reduce]
    rwa [unchanged]

/-- Column arithmetic does not modify any determinant. -/
theorem sizeReduceColumn_d_eq {n m : Nat} (s : LLLState n m) (j k : Fin n)
    (hjk : j.val < k.val) : (s.sizeReduceColumn j k hjk).d = s.d := by
  unfold LLLState.sizeReduceColumn
  dsimp only
  split <;> rfl

/-- The exact state transition of an individual column in the descending sweep. -/
def reduceColumn {n m : Nat} (k : Fin n) (s : LLLState n m) (j : Fin k.val) :
    LLLState n m :=
  s.sizeReduceColumn ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ k j.isLt

/-- Magnitudes throughout every prefix of a descending column sweep. The
statement also permits arbitrary order, so it applies to any execution prefix. -/
theorem reduceColumns_active_bound {n m : Nat} (k : Fin n)
    (xs : List (Fin k.val)) (s : LLLState n m) (A U : Nat) (apos : 0 < A)
    (active : ActiveRowBound s k A) (earlier : EarlierRowsBound s k U)
    (dpositive : ∀ j : Fin k.val,
      0 < s.d.get ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_trans j.isLt k.isLt)⟩)
    (dbound : ∀ j : Fin k.val,
      s.d.get ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_trans j.isLt k.isLt)⟩ ≤ U) :
    ActiveRowBound (xs.foldl (reduceColumn k) s) k (A * (2 * (U + 1)) ^ xs.length) := by
  induction xs generalizing s A with
  | nil => simpa using active
  | cons j rest ih =>
      let j' : Fin n := ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
      have active' := sizeReduceColumn_active_bound s j' k j.isLt A U apos active
        (earlier j' j.isLt) (dpositive j) (dbound j)
      have earlier' : EarlierRowsBound (reduceColumn k s j) k U := by
        intro i hi
        exact sizeReduceColumn_other_row s j' k i j.isLt
          (fun eq => (Nat.ne_of_lt hi) (congrArg Fin.val eq)) U (earlier i hi)
      have dpositive' : ∀ l : Fin k.val,
          0 < (reduceColumn k s j).d.get
            ⟨l.val + 1, Nat.succ_lt_succ (Nat.lt_trans l.isLt k.isLt)⟩ := by
        intro l
        change 0 < (s.sizeReduceColumn j' k j.isLt).d.get _
        rw [sizeReduceColumn_d_eq]
        exact dpositive l
      have dbound' : ∀ l : Fin k.val,
          (reduceColumn k s j).d.get
            ⟨l.val + 1, Nat.succ_lt_succ (Nat.lt_trans l.isLt k.isLt)⟩ ≤ U := by
        intro l
        change (s.sizeReduceColumn j' k j.isLt).d.get _ ≤ U
        rw [sizeReduceColumn_d_eq]
        exact dbound l
      have result := ih (reduceColumn k s j) (A * (2 * (U + 1)))
        (by positivity) active' earlier' dpositive' dbound'
      have arithmetic : A * (2 * (U + 1)) * (2 * (U + 1)) ^ rest.length =
          A * (2 * (U + 1)) ^ (rest.length + 1) := by ring
      simpa only [List.foldl_cons, List.length_cons, arithmetic] using result

/-- A uniform bit cap for every prefix of at most seven size-reduction
columns, using the outer-state cap of 610 bits. -/
theorem seven_columns_numeric_bound (length : Nat) (length_bound : length ≤ 7) :
    2 ^ 610 * (2 * (2 ^ 610 + 1)) ^ length ≤ 2 ^ 4894 := by
  have factor : 2 * (2 ^ 610 + 1) ≤ 2 ^ 612 := by
    have positive : 0 < (2 : Nat) ^ 610 := by positivity
    rw [show (612 : Nat) = 610 + 2 from rfl, pow_add]
    norm_num only [pow_two]
    omega
  calc
    _ ≤ 2 ^ 610 * (2 ^ 612) ^ length := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left factor _)
    _ = 2 ^ (610 + 612 * length) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)


/-- Specialization of the arbitrary-prefix proof to the selected bit caps. -/
theorem reduceColumns_4894_bound {n m : Nat} (k : Fin n)
    (xs : List (Fin k.val)) (length_bound : xs.length ≤ 7)
    (s : LLLState n m) (active : ActiveRowBound s k (2 ^ 610))
    (earlier : EarlierRowsBound s k (2 ^ 610))
    (dpositive : ∀ j : Fin k.val,
      0 < s.d.get ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_trans j.isLt k.isLt)⟩)
    (dbound : ∀ j : Fin k.val,
      s.d.get ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_trans j.isLt k.isLt)⟩ ≤ 2 ^ 610) :
    ActiveRowBound (xs.foldl (reduceColumn k) s) k (2 ^ 4894) := by
  have actual := reduceColumns_active_bound k xs s (2 ^ 610) (2 ^ 610)
    (by positivity) active earlier dpositive dbound
  have numeric := seven_columns_numeric_bound xs.length length_bound
  exact ⟨fun j => (actual.1 j).trans numeric, fun j => (actual.2 j).trans numeric⟩

/-- Any full size-reduction sweep in dimension at most eight has at most
seven columns, so the same cap holds for its actual result. -/
theorem sizeReduce_4894_bound {n m : Nat} (nle : n ≤ 8) (k : Fin n)
    (s : LLLState n m) (active : ActiveRowBound s k (2 ^ 610))
    (earlier : EarlierRowsBound s k (2 ^ 610))
    (dpositive : ∀ j : Fin k.val,
      0 < s.d.get ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_trans j.isLt k.isLt)⟩)
    (dbound : ∀ j : Fin k.val,
      s.d.get ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_trans j.isLt k.isLt)⟩ ≤ 2 ^ 610) :
    ActiveRowBound (s.sizeReduce k.val) k (2 ^ 4894) := by
  have actual := reduceColumns_4894_bound k (List.finRange k.val).reverse
    (by simp only [List.length_reverse, List.length_finRange]; have := k.isLt; omega)
    s active earlier dpositive dbound
  simpa [LLLState.sizeReduce, k.isLt, Fin.foldr_eq_finRange_foldr,
    reduceColumn] using actual

/-- Division by a positive integer has no magnitude growth beyond one.
This covers the signed floor divisions in the native swap formulas. -/
theorem ediv_abs_le_add_one (a : Int) (d : Nat) (positive : 0 < d) :
    (a / (d : Int)).natAbs ≤ a.natAbs + 1 := by
  let q := a / (d : Int)
  have dpos : (0 : Int) < d := by exact_mod_cast positive
  have remainder_nonneg := Int.emod_nonneg a (ne_of_gt dpos)
  have remainder_lt := Int.emod_lt_of_pos a dpos
  have identity : a % (d : Int) = a - q * (d : Int) := by
    dsimp [q]; rw [Int.emod_def]; ring
  rw [identity] at remainder_nonneg remainder_lt
  have abs_nonneg : (0 : Int) ≤ a.natAbs := by positivity
  have lower : -(a.natAbs : Int) ≤ a := by omega
  have upper : a ≤ (a.natAbs : Int) := by omega
  have multiply : (a.natAbs : Int) ≤ (a.natAbs : Int) * d := by nlinarith
  have qUpper : q ≤ (a.natAbs : Int) + 1 := by
    have mulUpper : q * (d : Int) ≤ ((a.natAbs : Int) + 1) * d := by nlinarith
    exact Int.le_of_mul_le_mul_right mulUpper dpos
  have qLower : -((a.natAbs : Int) + 1) ≤ q := by
    have mulLower : -((a.natAbs : Int) + 1) * d ≤ q * (d : Int) := by nlinarith
    exact Int.le_of_mul_le_mul_right mulLower dpos
  change q.natAbs ≤ a.natAbs + 1
  omega

/-- Products of values with known binary magnitude caps. -/
theorem mul_abs_pow_bound (a b : Int) (A B : Nat)
    (ha : a.natAbs ≤ 2 ^ A) (hb : b.natAbs ≤ 2 ^ B) :
    (a * b).natAbs ≤ 2 ^ (A + B) := by
  rw [Int.natAbs_mul, pow_add]
  exact Nat.mul_le_mul ha hb

/-- A sum of two values adds at most one magnitude bit. -/
theorem add_abs_pow_bound (a b : Int) (A : Nat)
    (ha : a.natAbs ≤ 2 ^ A) (hb : b.natAbs ≤ 2 ^ A) :
    (a + b).natAbs ≤ 2 ^ (A + 1) := by
  calc
    _ ≤ a.natAbs + b.natAbs := Int.natAbs_add_le _ _
    _ ≤ 2 ^ A + 2 ^ A := Nat.add_le_add ha hb
    _ = _ := by rw [pow_succ]; omega

/-- Every quotient-product and subtract in an inner column fits below the
8192-bit slot size, even using the looser cap for a completed seven-column sweep. -/
theorem column_temporary_bounds (a x y : Int) (d : Nat) (dpos : 0 < d)
    (ha : a.natAbs ≤ 2 ^ 4894) (hx : x.natAbs ≤ 2 ^ 4894)
    (hy : y.natAbs ≤ 2 ^ 610) (hd : d ≤ 2 ^ 610) :
    let q := LLLState.nearestQuotient a d
    q.natAbs ≤ 2 ^ 4895 ∧
    (q * y).natAbs ≤ 2 ^ 5505 ∧
    (x - q * y).natAbs ≤ 2 ^ 5506 ∧
    (2 * a + (d : Int)).natAbs ≤ 2 ^ 4896 := by
  dsimp only
  have quotient := (nearestQuotient_abs_le a d dpos).trans (Nat.add_le_add_right ha 1)
  have quotientBound : (LLLState.nearestQuotient a d).natAbs ≤ 2 ^ 4895 := by
    apply quotient.trans
    have positive : 0 < (2 : Nat) ^ 4894 := by positivity
    rw [show (4895 : Nat) = 4894 + 1 from rfl, pow_succ]
    omega
  have productBound := mul_abs_pow_bound _ _ 4895 610 quotientBound hy
  have xBound : x.natAbs ≤ 2 ^ 5505 :=
    hx.trans (Nat.pow_le_pow_right (by decide) (by decide))
  have subtractBound := add_abs_pow_bound x (-(LLLState.nearestQuotient a d * y)) 5505
    xBound (by simpa only [Int.natAbs_neg] using productBound)
  have doubleBound := mul_abs_pow_bound 2 a 1 4894 (by norm_num) ha
  have dBound : (d : Int).natAbs ≤ 2 ^ 4895 := by
    exact hd.trans (Nat.pow_le_pow_right (by decide) (by decide))
  have roundBound := add_abs_pow_bound (2 * a) d 4895 doubleBound dBound
  exact ⟨quotientBound, productBound, by simpa only [sub_eq_add_neg] using subtractBound, roundBound⟩


/-- Both multiply-add/subtract numerators of the native swap fit this cap
when the coefficients have their outer-state bound. -/
theorem swap_numerator_bound (d a B b : Int)
    (hd : d.natAbs ≤ 2 ^ 304) (ha : a.natAbs ≤ 2 ^ 610)
    (hB : B.natAbs ≤ 2 ^ 610) (hb : b.natAbs ≤ 2 ^ 610) :
    (d * a + B * b).natAbs ≤ 2 ^ 1221 ∧
      (d * a - B * b).natAbs ≤ 2 ^ 1221 := by
  have first := mul_abs_pow_bound d a 304 610 hd ha
  have second := mul_abs_pow_bound B b 610 610 hB hb
  have first' : (d * a).natAbs ≤ 2 ^ 1220 :=
    first.trans (Nat.pow_le_pow_right (by decide) (by decide))
  exact ⟨add_abs_pow_bound _ _ 1220 first' second,
    by simpa only [sub_eq_add_neg, Int.natAbs_neg] using
      add_abs_pow_bound (d * a) (-(B * b)) 1220 first' (by simpa using second)⟩

/-- A native swap division stays below 1222 magnitude bits. -/
theorem swap_division_bound (numerator : Int) (d : Nat) (dpos : 0 < d)
    (bound : numerator.natAbs ≤ 2 ^ 1221) :
    (numerator / (d : Int)).natAbs ≤ 2 ^ 1222 := by
  have estimate := (ediv_abs_le_add_one numerator d dpos).trans (Nat.add_le_add_right bound 1)
  apply estimate.trans
  have positive : 0 < (2 : Nat) ^ 1221 := by positivity
  rw [show (1222 : Nat) = 1221 + 1 from rfl, pow_succ]
  omega

/-- Margin for signed storage and temporary arithmetic in an 8192-bit slot. -/
theorem column_values_fit_8192 (value : Int) (bound : value.natAbs ≤ 2 ^ 5506) :
    value.natAbs < 2 ^ 8191 := by
  exact bound.trans_lt (Nat.pow_lt_pow_right (by decide) (by decide))


/-- Magnitude growth in one initial Schur sigma-chain update. The diagonal
factor costs 304 bits; addition and floor division cost at most two more. -/
theorem schur_step_bound (diagonal sigma a b : Int) (denominator : Nat)
    (positive : 0 < denominator) (A : Nat) (large : 1220 ≤ A)
    (hd : diagonal.natAbs ≤ 2 ^ 304) (hs : sigma.natAbs ≤ 2 ^ A)
    (ha : a.natAbs ≤ 2 ^ 610) (hb : b.natAbs ≤ 2 ^ 610) :
    ((diagonal * sigma + a * b) / (denominator : Int)).natAbs ≤ 2 ^ (A + 306) := by
  have first := mul_abs_pow_bound diagonal sigma 304 A hd hs
  have second := mul_abs_pow_bound a b 610 610 ha hb
  have second' : (a * b).natAbs ≤ 2 ^ (304 + A) :=
    second.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have sum := add_abs_pow_bound _ _ (304 + A) first second'
  have result := (ediv_abs_le_add_one _ denominator positive).trans (Nat.add_le_add_right sum 1)
  apply result.trans
  have nonzero : 0 < (2 : Nat) ^ (304 + A + 1) := by positivity
  have arithmetic : A + 306 = (304 + A + 1) + 1 := by omega
  rw [arithmetic, pow_succ]
  omega

/-- A bound for every prefix of the sigma chain, requiring only the values
already read by that prefix. -/
theorem schur_sigma_fold_bound (xs : List Nat) (rows : Array (Array Int)) (i j : Nat)
    (A : Nat) (large : 1220 ≤ A) (sigma : Int) (initial : sigma.natAbs ≤ 2 ^ A)
    (diagonal : ∀ p ∈ xs, (GramSchmidt.Int.getArrayEntry rows p p).natAbs ≤ 2 ^ 304)
    (positive : ∀ p ∈ xs, 0 < GramSchmidt.Int.getArrayEntry rows (p - 1) (p - 1))
    (rowI : ∀ p ∈ xs, (GramSchmidt.Int.getArrayEntry rows i p).natAbs ≤ 2 ^ 610)
    (rowJ : ∀ p ∈ xs, (GramSchmidt.Int.getArrayEntry rows j p).natAbs ≤ 2 ^ 610) :
    (xs.foldl (fun sigma p =>
      Hex.Matrix.exactDiv
        (GramSchmidt.Int.getArrayEntry rows p p * sigma +
          GramSchmidt.Int.getArrayEntry rows i p * GramSchmidt.Int.getArrayEntry rows j p)
        (GramSchmidt.Int.getArrayEntry rows (p - 1) (p - 1))) sigma).natAbs ≤
      2 ^ (A + 306 * xs.length) := by
  induction xs generalizing sigma A with
  | nil => simpa using initial
  | cons p rest ih =>
    let d := GramSchmidt.Int.getArrayEntry rows (p - 1) (p - 1)
    have dpositive : 0 < d := positive p List.mem_cons_self
    have dtoNat : (d.toNat : Int) = d := Int.toNat_of_nonneg dpositive.le
    have dnatpositive : 0 < d.toNat := by omega
    have bound := schur_step_bound (GramSchmidt.Int.getArrayEntry rows p p) sigma
      (GramSchmidt.Int.getArrayEntry rows i p) (GramSchmidt.Int.getArrayEntry rows j p)
      d.toNat dnatpositive A large (diagonal p List.mem_cons_self) initial
      (rowI p List.mem_cons_self) (rowJ p List.mem_cons_self)
    rw [dtoNat] at bound
    have result := ih (A + 306) (by omega) _ bound
      (fun p hp => diagonal p (List.mem_cons.mpr (.inr hp)))
      (fun p hp => positive p (List.mem_cons.mpr (.inr hp)))
      (fun p hp => rowI p (List.mem_cons.mpr (.inr hp)))
      (fun p hp => rowJ p (List.mem_cons.mpr (.inr hp)))
    have arithmetic : A + 306 + 306 * rest.length = A + 306 * (rest.length + 1) := by omega
    simpa only [List.foldl_cons, List.length_cons, arithmetic,
      Hex.Matrix.exactDiv, HexArith.Int.exactDiv] using result


/-- The exact native sigma-chain value fits 3056 magnitude bits for any
column up to seven. Prefix bounds are available separately above. -/
theorem schurSigma_3056_bound (rows : Array (Array Int)) (i j : Nat)
    (jpos : 0 < j) (jbound : j ≤ 7)
    (diagonal : ∀ p, p < j → (GramSchmidt.Int.getArrayEntry rows p p).natAbs ≤ 2 ^ 304)
    (positive : ∀ p, p < j → 0 < GramSchmidt.Int.getArrayEntry rows p p)
    (rowI : ∀ p, p < j → (GramSchmidt.Int.getArrayEntry rows i p).natAbs ≤ 2 ^ 610)
    (rowJ : ∀ p, p < j → (GramSchmidt.Int.getArrayEntry rows j p).natAbs ≤ 2 ^ 610) :
    (GramSchmidt.Int.schurSigma rows i j).natAbs ≤ 2 ^ 3056 := by
  have initial := mul_abs_pow_bound _ _ 610 610 (rowI 0 jpos) (rowJ 0 jpos)
  have actual := schur_sigma_fold_bound (List.range' 1 (j - 1)) rows i j 1220 (by omega)
    _ initial
    (by intro p hp; have := List.mem_range'.mp hp; exact diagonal p (by omega))
    (by intro p hp; have := List.mem_range'.mp hp; exact positive (p - 1) (by omega))
    (by intro p hp; have := List.mem_range'.mp hp; exact rowI p (by omega))
    (by intro p hp; have := List.mem_range'.mp hp; exact rowJ p (by omega))
  have numeric : 2 ^ (1220 + 306 * (List.range' 1 (j - 1)).length) ≤ (2 : Nat) ^ 3056 := by
    apply Nat.pow_le_pow_right (by decide)
    simp only [List.length_range']
    omega
  have result := actual.trans numeric
  simpa [GramSchmidt.Int.schurSigma, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size] using result

/-- The final multiply-subtract of the initial Schur entry construction
stays below 3057 bits under the same array-read bounds. -/
theorem schurScaledCoeffEntry_3057_bound (rows gram : Array (Array Int)) (i j : Nat)
    (jbound : j ≤ 7)
    (gramBound : ∀ p, p ≤ j → (GramSchmidt.Int.getArrayEntry gram i p).natAbs ≤ 2 ^ 35)
    (diagonal : ∀ p, p < j → (GramSchmidt.Int.getArrayEntry rows p p).natAbs ≤ 2 ^ 304)
    (positive : ∀ p, p < j → 0 < GramSchmidt.Int.getArrayEntry rows p p)
    (rowI : ∀ p, p < j → (GramSchmidt.Int.getArrayEntry rows i p).natAbs ≤ 2 ^ 610)
    (rowJ : ∀ p, p < j → (GramSchmidt.Int.getArrayEntry rows j p).natAbs ≤ 2 ^ 610) :
    (GramSchmidt.Int.schurScaledCoeffEntry rows gram i j).natAbs ≤ 2 ^ 3057 := by
  by_cases zero : j = 0
  · simp only [GramSchmidt.Int.schurScaledCoeffEntry, zero, ↓reduceIte]
    exact (gramBound 0 (by omega)).trans (Nat.pow_le_pow_right (by decide) (by decide))
  · have jpos : 0 < j := by omega
    have sigma := schurSigma_3056_bound rows i j jpos jbound diagonal positive rowI rowJ
    have product := mul_abs_pow_bound _ _ 304 35 (diagonal (j - 1) (by omega)) (gramBound j (by omega))
    have product' :
        (GramSchmidt.Int.getArrayEntry rows (j - 1) (j - 1) *
          GramSchmidt.Int.getArrayEntry gram i j).natAbs ≤ 2 ^ 3056 :=
      product.trans (Nat.pow_le_pow_right (by decide) (by decide))
    have sum := add_abs_pow_bound _ (-(GramSchmidt.Int.schurSigma rows i j)) 3056 product'
      (by simpa only [Int.natAbs_neg] using sigma)
    simpa only [GramSchmidt.Int.schurScaledCoeffEntry, if_neg zero, sub_eq_add_neg] using sum


/-- Equality of the upper triangles, including the diagonal. These entries
are stored but never modified by the native LLL updates. -/
def UpperTriangleEq {n : Nat} (a b : Hex.Matrix Int n n) : Prop :=
  ∀ i j : Fin n, i.val ≤ j.val → (a.getRow i).get j = (b.getRow i).get j

private theorem UpperTriangleEq.refl {n : Nat} (a : Hex.Matrix Int n n) :
    UpperTriangleEq a a := fun _ _ _ => rfl

private theorem UpperTriangleEq.trans {n : Nat} {a b c : Hex.Matrix Int n n}
    (ab : UpperTriangleEq a b) (bc : UpperTriangleEq b c) : UpperTriangleEq a c :=
  fun i j hij => (ab i j hij).trans (bc i j hij)

private theorem vector_set_fixed {n : Nat} (v : _root_.Vector Int n)
    (i j : Fin n) (different : i.val ≠ j.val) (x : Int) :
    (v.set i x).get j = v.get j := _root_.Vector.getElem_set_ne i.isLt j.isLt different

private theorem foldl_set_fixed {n : Nat} {α : Type*} (xs : List α)
    (index : α → Fin n) (update : _root_.Vector Int n → α → Int)
    (j : Fin n) (different : ∀ a ∈ xs, (index a).val ≠ j.val)
    (v : _root_.Vector Int n) :
    (xs.foldl (fun v a => v.set (index a) (update v a)) v).get j = v.get j := by
  induction xs generalizing v with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldl_cons, ih (fun a ha => different a (List.mem_cons.mpr (.inr ha)))]
    exact vector_set_fixed _ _ _ (different a List.mem_cons_self) _

private theorem modifyRow_upper_eq {n : Nat} (matrix : Hex.Matrix Int n n)
    (i : Fin n) (f : _root_.Vector Int n → _root_.Vector Int n)
    (fixed : ∀ v j, i.val ≤ j.val → (f v).get j = v.get j) :
    UpperTriangleEq (matrix.modifyRow i f) matrix := by
  intro row col upper
  by_cases same : row = i
  · subst row
    rw [Hex.Matrix.getRow_modifyRow_self]
    exact fixed _ _ upper
  · rw [Hex.Matrix.getRow_modifyRow_ne]
    exact fun h => same (Fin.eq_of_val_eq h.symm)

private theorem foldl_upper_eq {n : Nat} {α : Type*} (xs : List α)
    (step : Hex.Matrix Int n n → α → Hex.Matrix Int n n)
    (safe : ∀ matrix a, UpperTriangleEq (step matrix a) matrix)
    (matrix : Hex.Matrix Int n n) : UpperTriangleEq (xs.foldl step matrix) matrix := by
  induction xs generalizing matrix with
  | nil => exact .refl _
  | cons a rest ih => exact (ih _).trans (safe _ _)

/-- All upper-triangle entries survive a native swap without any arithmetic
assumptions on the state. -/
theorem swapStep_upper_eq {n m : Nat} (s : LLLState n m) (k : Nat) :
    UpperTriangleEq (s.swapStep k).ν s.ν := by
  unfold LLLState.swapStep
  dsimp only
  split
  · rename_i hk
    split
    · rename_i hk0
      dsimp only
      apply UpperTriangleEq.trans
      · rw [Fin.foldl_eq_finRange_foldl]
        apply foldl_upper_eq
        intro matrix i
        split
        · rename_i after
          apply modifyRow_upper_eq matrix i
          intro v j upper
          rw [vector_set_fixed _ ⟨k, hk⟩ j (by change k ≠ j.val; omega)]
          apply vector_set_fixed
          dsimp [GramSchmidt.prevRow] at *
          omega
        · exact .refl _
      · unfold LLLState.setEntry
        apply UpperTriangleEq.trans
        · apply modifyRow_upper_eq _ ⟨k, hk⟩
          intro v j upper
          apply vector_set_fixed
          dsimp [GramSchmidt.prevRow] at *
          omega
        · apply UpperTriangleEq.trans
          · apply modifyRow_upper_eq _ ⟨k, hk⟩
            intro v j upper
            rw [Fin.foldl_eq_finRange_foldl]
            apply foldl_set_fixed _
              (fun (a : Fin (GramSchmidt.prevRow ⟨k, hk⟩ hk0).val) =>
                (⟨a.val, Nat.lt_trans a.isLt (GramSchmidt.prevRow ⟨k, hk⟩ hk0).isLt⟩ : Fin n))
            intro a _
            have := a.isLt
            dsimp [GramSchmidt.prevRow] at *
            omega
          · apply modifyRow_upper_eq _ (GramSchmidt.prevRow ⟨k, hk⟩ hk0)
            intro v j upper
            rw [Fin.foldl_eq_finRange_foldl]
            apply foldl_set_fixed _
              (fun (a : Fin (GramSchmidt.prevRow ⟨k, hk⟩ hk0).val) =>
                (⟨a.val, Nat.lt_trans a.isLt (GramSchmidt.prevRow ⟨k, hk⟩ hk0).isLt⟩ : Fin n))
            intro a _
            have := a.isLt
            dsimp [GramSchmidt.prevRow] at *
            omega
    · exact .refl _
  · exact .refl _


/-- A single reduction column only writes strict-lower coefficient entries. -/
theorem sizeReduceColumn_upper_eq {n m : Nat} (s : LLLState n m) (j k : Fin n)
    (hjk : j.val < k.val) : UpperTriangleEq (s.sizeReduceColumn j k hjk).ν s.ν := by
  intro i col upper
  by_cases reduce : LLLState.nearestQuotient ((s.ν.getRow k).get j)
      (s.d.get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ≠ 0
  · by_cases same : i = k
    · subst i
      let r := LLLState.nearestQuotient ((s.ν.getRow k).get j)
        (s.d.get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      have row_eq : (s.sizeReduceColumn j k hjk).ν.getRow k =
          (Fin.foldl j.val
            (fun (row : _root_.Vector Int n) (l : Fin j.val) =>
              let lFin : Fin n := ⟨l.val, Nat.lt_trans l.isLt j.isLt⟩
              row.set lFin ((s.ν.getRow k).get lFin - r * (s.ν.getRow j).get lFin))
            (s.ν.getRow k)).set j ((s.ν.getRow k).get j -
              r * Int.ofNat (s.d.get ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) := by
        unfold LLLState.sizeReduceColumn
        rw [dif_pos reduce]
        exact Hex.Matrix.setRow_get_self s.ν k _
      rw [row_eq, vector_set_fixed _ j col (by omega)]
      rw [LLLState.foldl_finRange_set_outerSubMul_get_eq j.val (Nat.le_of_lt j.isLt)]
      rw [if_neg (by omega)]
    · have row_eq : (s.sizeReduceColumn j k hjk).ν.getRow i = s.ν.getRow i := by
        unfold LLLState.sizeReduceColumn
        rw [dif_pos reduce]
        exact Hex.Matrix.setRow_row_ne _ _ _ _ same
      rw [row_eq]
  · unfold LLLState.sizeReduceColumn
    rw [dif_neg reduce]

/-- The entire descending sweep preserves the upper coefficient triangle. -/
theorem sizeReduce_upper_eq {n m : Nat} (s : LLLState n m) (k : Nat) :
    UpperTriangleEq (s.sizeReduce k).ν s.ν := by
  unfold LLLState.sizeReduce
  split
  · rename_i hk
    have loop (xs : List (Fin k)) (s : LLLState n m) :
        UpperTriangleEq (xs.foldl (fun state j =>
          state.sizeReduceColumn ⟨j.val, Nat.lt_trans j.isLt hk⟩ ⟨k, hk⟩ j.isLt) s).ν s.ν := by
      induction xs generalizing s with
      | nil => exact .refl _
      | cons j rest ih =>
        exact (ih _).trans (sizeReduceColumn_upper_eq s _ _ j.isLt)
    simpa [Fin.foldr_eq_finRange_foldr] using loop (List.finRange k).reverse s
  · exact .refl _

/-- No actual native outer transition changes an upper coefficient entry. -/
theorem nativeNext_upper_eq {n m : Nat} (position next : NativePosition n m)
    (step : nativeNext position = some next) :
    UpperTriangleEq next.state.ν position.state.ν := by
  rcases position with ⟨s, k, hk, hkn⟩
  by_cases done : k = n
  · simp [nativeNext, done] at step
  · simp only [nativeNext, done, ↓reduceDIte] at step
    split at step
    · cases Option.some.inj step
      exact sizeReduce_upper_eq s k
    · cases Option.some.inj step
      exact (swapStep_upper_eq _ k).trans (sizeReduce_upper_eq s k)

/-- The initial diagonal and strict upper entries remain unchanged for the
whole native computation. -/
theorem nativeLoop_upper_eq {n m : Nat} (position : NativePosition n m) (fuel : Nat) :
    UpperTriangleEq (loopWithin nativeNext fuel position).state.ν position.state.ν := by
  induction fuel generalizing position with
  | zero => exact .refl _
  | succ fuel ih =>
    cases step : nativeNext position with
    | none => simpa only [loopWithin, step] using UpperTriangleEq.refl position.state.ν
    | some next =>
      simpa only [loopWithin, step] using (ih next).trans (nativeNext_upper_eq position next step)


/-- A common squared-norm cap on all integer basis rows. -/
def NormRowsBound {n m : Nat} (s : LLLState n m) (R : Int) : Prop :=
  ∀ i : Fin n, (s.b.row i).normSq ≤ R

private theorem sizeReduceColumn_b_row_ne {n m : Nat} (s : LLLState n m)
    (j k i : Fin n) (hjk : j.val < k.val) (different : i ≠ k) :
    (s.sizeReduceColumn j k hjk).b.row i = s.b.row i := by
  unfold LLLState.sizeReduceColumn
  dsimp only
  split
  · change (GramSchmidt.Int.sizeReduce s.b j k _).row i = _
    unfold GramSchmidt.Int.sizeReduce
    exact Hex.Matrix.row_rowAdd_of_ne s.b j _ different
  · rfl

theorem sizeReduce_b_row_ne {n m : Nat} (s : LLLState n m)
    (k : Nat) (i : Fin n) (different : i.val ≠ k) :
    (s.sizeReduce k).b.row i = s.b.row i := by
  unfold LLLState.sizeReduce
  split
  · rename_i hk
    have loop (xs : List (Fin k)) (s : LLLState n m) :
        (xs.foldl (fun state j => state.sizeReduceColumn
          ⟨j.val, Nat.lt_trans j.isLt hk⟩ ⟨k, hk⟩ j.isLt) s).b.row i = s.b.row i := by
      induction xs generalizing s with
      | nil => rfl
      | cons j rest ih =>
        rw [List.foldl_cons, ih]
        exact sizeReduceColumn_b_row_ne s _ _ i j.isLt
          (fun h => different (congrArg Fin.val h))
    simpa [Fin.foldr_eq_finRange_foldr] using loop (List.finRange k).reverse s
  · rfl

/-- Completed size reduction resets its active row norm using the stored
Gram determinant cap, and leaves every other basis row alone. -/
theorem sizeReduce_norm_bound {n m : Nat} (s : LLLState n m) (k : Nat)
    (valid : s.Valid) (independent : s.b.independent) (D : Nat)
    (dBound : ∀ j, s.d.get j ≤ D) (R : Int) (large : (n : Int) * D ≤ R)
    (initial : NormRowsBound s R) : NormRowsBound (s.sizeReduce k) R := by
  intro i
  by_cases active : i.val = k
  · have hk : k < n := by omega
    have iEq : i = ⟨k, hk⟩ := Fin.eq_of_val_eq active
    have valid' := LLLState.sizeReduce_valid s k valid
    have independent' := LLLState.sizeReduce_independent s k independent valid valid'
    have dBound' : ∀ j, (s.sizeReduce k).d.get j ≤ D := by
      intro j; rw [LLLState.sizeReduce_d]; exact dBound j
    have reset := fully_reduced_row_norm_le (s.sizeReduce k) valid' independent' D dBound' i
      (by
        intro j smaller
        rw [iEq]
        have h := LLLState.sizeReduce_size_reduced s k hk valid independent j.val (by omega)
        simpa only [gsoCoeff] using h)
    exact reset.trans large
  · rw [sizeReduce_b_row_ne s k i active]
    exact initial i

/-- Swapping basis rows preserves their common squared-norm cap. -/
theorem swapStep_norm_bound {n m : Nat} (s : LLLState n m) (k : Nat)
    (R : Int) (initial : NormRowsBound s R) : NormRowsBound (s.swapStep k) R := by
  unfold LLLState.swapStep
  dsimp only
  split
  · rename_i hk
    split
    · rename_i hk0
      intro i
      change ((GramSchmidt.Int.adjacentSwap s.b ⟨k, hk⟩ hk0).row i).normSq ≤ R
      unfold GramSchmidt.Int.adjacentSwap
      by_cases prev : i = GramSchmidt.prevRow ⟨k, hk⟩ hk0
      · rw [prev, Hex.Matrix.row_rowSwap_left]
        exact initial _
      · by_cases current : i = ⟨k, hk⟩
        · rw [current, Hex.Matrix.row_rowSwap_right]
          exact initial _
        · rw [Hex.Matrix.row_rowSwap_of_ne s.b prev current]
          exact initial i
    · exact initial
  · exact initial

/-- A complete native outer transition maintains the row-norm invariant. -/
theorem nativeNext_norm_bound {n m : Nat} (position next : NativePosition n m)
    (good : position.Good) (step : nativeNext position = some next)
    (D : Nat) (dBound : ∀ j, position.state.d.get j ≤ D)
    (R : Int) (large : (n : Int) * D ≤ R) (initial : NormRowsBound position.state R) :
    NormRowsBound next.state R := by
  rcases position with ⟨s, k, hk, hkn⟩
  by_cases done : k = n
  · simp [nativeNext, done] at step
  · have reduced := sizeReduce_norm_bound s k good.1 good.2 D dBound R large initial
    simp only [nativeNext, done, ↓reduceDIte] at step
    split at step
    · cases Option.some.inj step; exact reduced
    · cases Option.some.inj step; exact swapStep_norm_bound _ k R reduced

/-- All outer states of the actual native loop retain the squared-norm cap. -/
theorem nativeLoop_norm_bound {n m : Nat} (position : NativePosition n m)
    (good : position.Good) (D : Nat) (dBound : ∀ j, position.state.d.get j ≤ D)
    (R : Int) (large : (n : Int) * D ≤ R) (initial : NormRowsBound position.state R)
    (fuel : Nat) : NormRowsBound (loopWithin nativeNext fuel position).state R := by
  induction fuel generalizing position with
  | zero => exact initial
  | succ fuel ih =>
    cases step : nativeNext position with
    | none => simpa only [loopWithin, step] using initial
    | some next =>
      have nextGood := (nativeProgressRules.step position next good step).1
      have nextD := fun j => (nativeNext_d_le position next good step j).trans (dBound j)
      have nextR := nativeNext_norm_bound position next good step D dBound R large initial
      simpa only [loopWithin, step] using ih next nextGood nextD nextR


/-- Squared bounds on an integer imply the expected magnitude-bit bound. -/
theorem natAbs_le_pow_of_sq_le (value : Int) (a b : Nat) (exponent : a ≤ 2 * b)
    (square : value ^ 2 ≤ (2 : Int) ^ a) : value.natAbs ≤ 2 ^ b := by
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  have hs : value.natAbs ^ 2 ≤ 2 ^ a := by
    exact_mod_cast (show (value.natAbs : Int) ^ 2 ≤ (2 : Int) ^ a by
      rw [Int.natAbs_sq]; exact square)
  calc
    _ ≤ 2 ^ a := hs
    _ ≤ 2 ^ (b * 2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2 ^ b) ^ 2 := pow_mul _ _ _

/-- Each coordinate's square is a nonnegative summand in the squared norm. -/
theorem coordinate_sq_le_norm {n m : Nat} (b : Hex.Matrix Int n m)
    (i : Fin n) (j : Fin m) : ((b.getRow i).get j) ^ 2 ≤ (b.row i).normSq := by
  rw [_root_.Vector.normSq, HexMatrixTheory.dotProduct_eq]
  change ((b.getRow i).get j) ^ 2 ≤ ∑ a : Fin m, _
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun a : Fin m => HexMatrixTheory.vectorEquiv (b.row i) a *
      HexMatrixTheory.vectorEquiv (b.row i) a)
    (fun a _ => mul_self_nonneg _) (Finset.mem_univ j)
  simpa [pow_two, HexMatrixTheory.vectorEquiv, Equiv.coe_fn_mk, Hex.Matrix.getElem_row, Hex.Matrix.getElem_eq_getRow, _root_.Vector.get, Hex.Matrix.row] using h

/-- A native outer state has 610-bit coefficients and coordinates once its
strict-upper and diagonal slots retain their initial bound. -/
theorem outer_active_bound {n m : Nat} (s : LLLState n m)
    (valid : s.Valid) (independent : s.b.independent)
    (dBound : ∀ j, s.d.get j ≤ 2 ^ 304)
    (normBound : NormRowsBound s (2 ^ 307))
    (upper : ∀ i j : Fin n, i.val ≤ j.val → ((s.ν.getRow i).get j).natAbs ≤ 2 ^ 610)
    (i : Fin n) : ActiveRowBound s i (2 ^ 610) := by
  constructor
  · intro j
    by_cases lower : j.val < i.val
    · have h := scaled_coeff_sq_le s valid independent (2 ^ 304) dBound i j lower
        (2 ^ 307) (by exact_mod_cast normBound i)
      have he : ((2 ^ 304 : Nat) : Rat) ^ 3 * 2 ^ 307 = (2 : Rat) ^ 1219 := by
        push_cast
        rw [← pow_mul, ← pow_add]
      rw [he] at h
      exact natAbs_le_pow_of_sq_le _ 1219 610 (by decide) (by exact_mod_cast h)
    · exact upper i j (by omega)
  · intro j
    exact natAbs_le_pow_of_sq_le _ 307 610 (by decide)
      ((coordinate_sq_le_norm s.b i j).trans (normBound i))

/-- Each initial stored Gram determinant is at most 2^304. -/
theorem initial_d_bound {n : Nat} (nle : n ≤ 8) (b : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b))
    (j : Fin (n + 1)) : (LLLState.ofBasis b).d.get j ≤ 2 ^ 304 := by
  rw [(HexLLLTheory.LLLState.ofBasis_valid b).d_eq]
  exact (native_gramDet_bound nle b fits j.val (by omega)).trans
    (Nat.pow_le_pow_right (by decide) (by have := j.isLt; omega))

/-- The original small input rows satisfy the common norm invariant. -/
theorem initial_norm_bound_35 {n : Nat} (nle : n ≤ 8) (b : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b)) :
    NormRowsBound (LLLState.ofBasis b) (2 ^ 35) := by
  intro i
  change (b.row i).normSq ≤ _
  rw [_root_.Vector.normSq, HexMatrixTheory.dotProduct_eq]
  have term (j : Fin n) :
      HexMatrixTheory.vectorEquiv (b.row i) j *
        HexMatrixTheory.vectorEquiv (b.row i) j ≤ (2 : Int) ^ 32 := by
    have h := Nat.le_of_lt (fits i j)
    simp only [riscvEntryBits, HexMatrixTheory.matrixEquiv_apply, Hex.Matrix.getElem_eq_getRow] at h
    have hs := Nat.pow_le_pow_left h 2
    have hs' : (((b.getRow i).get j).natAbs : Int) ^ 2 ≤ ((2 : Int) ^ 16) ^ 2 := by
      exact_mod_cast hs
    rw [Int.natAbs_sq, ← pow_mul] at hs'
    simpa [pow_two, HexMatrixTheory.vectorEquiv, Equiv.coe_fn_mk, Hex.Matrix.getElem_row, Hex.Matrix.getElem_eq_getRow, _root_.Vector.get, Hex.Matrix.row] using hs'
  calc
    _ ≤ ∑ _j : Fin n, (2 : Int) ^ 32 := Finset.sum_le_sum (fun j _ => term j)
    _ = (n : Int) * 2 ^ 32 := by simp
    _ ≤ 8 * 2 ^ 32 := mul_le_mul_of_nonneg_right (by exact_mod_cast nle) (by positivity)
    _ = (2 : Int) ^ 35 := by norm_num

theorem initial_norm_bound {n : Nat} (nle : n ≤ 8) (b : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b)) :
    NormRowsBound (LLLState.ofBasis b) (2 ^ 307) := by
  intro i
  exact (initial_norm_bound_35 nle b fits i).trans
    (pow_le_pow_right₀ (by norm_num) (by decide))

/-- Initial diagonal slots are positive Gram determinants, while strict-upper
slots are zero. -/
theorem initial_upper_bound {n : Nat} (nle : n ≤ 8) (b : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b))
    (independent : b.independent) (i j : Fin n) (hij : i.val ≤ j.val) :
    (((LLLState.ofBasis b).ν.getRow i).get j).natAbs ≤ 2 ^ 610 := by
  change (GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs b) i j).natAbs ≤ _
  rcases lt_or_eq_of_le hij with strict | equal
  · rw [GramSchmidt.Int.scaledCoeffs_upper b i.val j.val i.isLt j.isLt strict]
    exact Nat.zero_le _
  · have hEq : j = i := Fin.ext equal.symm
    subst j
    have hdiag := GramSchmidt.Int.scaledCoeffs_diag_toNat b
      (GramSchmidt.Int.StepWitness.ofGram b) i.val i.isLt
    change (GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs b) i i).toNat = _ at hdiag
    have hpos := GramSchmidt.Int.gramDet_pos b independent (i.val + 1)
      (Nat.succ_le_of_lt i.isLt) (Nat.succ_pos _)
    have nonneg : 0 ≤ GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs b) i i := by
      omega
    have castEq := GramSchmidt.Int.scaledCoeffs_diag_of_nonneg b
      (GramSchmidt.Int.StepWitness.ofGram b) i.val i.isLt nonneg
    rw [castEq]
    change GramSchmidt.Int.gramDet b (i.val + 1) _ ≤ _
    exact (native_gramDet_bound nle b fits (i.val + 1) (by omega)).trans
      (Nat.pow_le_pow_right (by decide) (by have := i.isLt; omega))

/-- Eight rows with determinant cap 2^304 fit the selected row-norm cap. -/
theorem eight_rows_norm_cap {n : Nat} (nle : n ≤ 8) :
    (n : Int) * (2 ^ 304 : Nat) ≤ (2 : Int) ^ 307 := by
  push_cast
  calc
    _ ≤ 8 * (2 : Int) ^ 304 := mul_le_mul_of_nonneg_right (by exact_mod_cast nle)
      (by positivity)
    _ = (2 : Int) ^ 307 := by rw [show 307 = 3 + 304 by decide, pow_add]; norm_num

/-- The full numerical invariant, applying to every actual outer state,
including states reached with more fuel than the termination bound. -/
theorem nativeLoop_full_bounds {n : Nat} (hn : 0 < n) (nle : n ≤ 8)
    (b : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b))
    (independent : b.independent) (fuel : Nat) :
    let position : NativePosition n n := ⟨LLLState.ofBasis b, 1, by omega, hn⟩
    let result := (loopWithin nativeNext fuel position).state
    (∀ j, result.d.get j ≤ 2 ^ 304) ∧
      NormRowsBound result (2 ^ 307) ∧
      (∀ i, ActiveRowBound result i (2 ^ 610)) := by
  dsimp only
  let position : NativePosition n n := ⟨LLLState.ofBasis b, 1, by omega, hn⟩
  have good : position.Good := ⟨HexLLLTheory.LLLState.ofBasis_valid b, independent⟩
  have resultGood : (loopWithin nativeNext fuel position).Good :=
    nativeProgressRules.preserves fuel position good
  have dBound := nativeLoop_d_bound position good (2 ^ 304)
    (initial_d_bound nle b fits) fuel
  have normBound := nativeLoop_norm_bound position good (2 ^ 304)
    (initial_d_bound nle b fits) (2 ^ 307) (eight_rows_norm_cap nle)
    (initial_norm_bound nle b fits) fuel
  refine ⟨dBound, normBound, ?_⟩
  intro i
  apply outer_active_bound _ resultGood.1 resultGood.2 dBound normBound
  intro a c hac
  rw [nativeLoop_upper_eq position fuel a c hac]
  exact initial_upper_bound nle b fits independent a c hac


private theorem schur_set_row_ne (rows : Array (Array Int)) (row col r c : Nat)
    (value : Int) (different : r ≠ row) :
    GramSchmidt.Int.getArrayEntry (GramSchmidt.Int.setArrayEntry rows row col value) r c =
      GramSchmidt.Int.getArrayEntry rows r c := by
  grind [GramSchmidt.Int.getArrayEntry, GramSchmidt.Int.setArrayEntry]

private theorem schur_set_col_ne (rows : Array (Array Int)) (row col c : Nat)
    (value : Int) (different : c ≠ col) :
    GramSchmidt.Int.getArrayEntry (GramSchmidt.Int.setArrayEntry rows row col value) row c =
      GramSchmidt.Int.getArrayEntry rows row c := by
  grind [GramSchmidt.Int.getArrayEntry, GramSchmidt.Int.setArrayEntry]

private theorem schur_columns_row_ne
    (cols : List Nat) (rows gram : Array (Array Int)) (row r c : Nat) (hr : r ≠ row) :
    GramSchmidt.Int.getArrayEntry
      (cols.foldl (fun next col => GramSchmidt.Int.setArrayEntry next row col
        (GramSchmidt.Int.schurScaledCoeffEntry next gram row col)) rows) r c =
      GramSchmidt.Int.getArrayEntry rows r c := by
  induction cols generalizing rows with
  | nil => rfl
  | cons col cols ih =>
    rw [List.foldl_cons, ih]
    exact schur_set_row_ne rows row col r c _ hr

private theorem schur_columns_col_not_mem
    (cols : List Nat) (rows gram : Array (Array Int)) (row c : Nat) (hc : c ∉ cols) :
    GramSchmidt.Int.getArrayEntry
      (cols.foldl (fun next col => GramSchmidt.Int.setArrayEntry next row col
        (GramSchmidt.Int.schurScaledCoeffEntry next gram row col)) rows) row c =
      GramSchmidt.Int.getArrayEntry rows row c := by
  induction cols generalizing rows with
  | nil => rfl
  | cons col cols ih =>
    rw [List.foldl_cons, ih _ (fun h => hc (List.mem_cons_of_mem col h))]
    exact schur_set_col_ne rows row col c _ (fun h => hc (h ▸ List.mem_cons_self))

private theorem schur_rows_row_not_mem
    (indices : List Nat) (rows gram : Array (Array Int)) (i j : Nat) (hi : i ∉ indices) :
    GramSchmidt.Int.getArrayEntry
      (indices.foldl (fun next row => (List.range' 0 (row + 1)).foldl
        (fun next col => GramSchmidt.Int.setArrayEntry next row col
          (GramSchmidt.Int.schurScaledCoeffEntry next gram row col)) next) rows) i j =
      GramSchmidt.Int.getArrayEntry rows i j := by
  induction indices generalizing rows with
  | nil => rfl
  | cons row rest ih =>
    rw [List.foldl_cons, ih _ (fun h => hi (List.mem_cons_of_mem row h))]
    exact schur_columns_row_ne _ rows gram row i j (fun h => hi (h ▸ List.mem_cons_self))

/-- Exact array state just before column `column` of row `row` in the
native initialization. -/
def schurPrefix {n m : Nat} (b : Hex.Matrix Int n m) (row column : Nat) :
    Array (Array Int) :=
  (List.range' 0 column).foldl
    (fun rows col => GramSchmidt.Int.setArrayEntry rows row col
      (GramSchmidt.Int.schurScaledCoeffEntry rows (GramSchmidt.Int.gramRows b) row col))
    ((List.range' 0 row).foldl
      (fun rows i => (List.range' 0 (i + 1)).foldl
        (fun rows j => GramSchmidt.Int.setArrayEntry rows i j
          (GramSchmidt.Int.schurScaledCoeffEntry rows (GramSchmidt.Int.gramRows b) i j))
        rows) (GramSchmidt.Int.zeroRows n))

/-- Initialization never rewrites cells read by a later Schur step. -/
theorem schurPrefix_read_eq_final {n m : Nat} (b : Hex.Matrix Int n m)
    (row column : Nat) (rowLt : row < n) (colLe : column ≤ row)
    (i j : Nat) (past : i < row ∨ i = row ∧ j < column) :
    GramSchmidt.Int.getArrayEntry (schurPrefix b row column) i j =
      GramSchmidt.Int.getArrayEntry (GramSchmidt.Int.scaledCoeffRowsSchur b) i j := by
  have rowSplit : List.range' 0 n =
      List.range' 0 row ++ row :: List.range' (row + 1) (n - (row + 1)) := by
    rw [show n = row + (n - row) by omega, ← List.range'_append_1]
    simp only [Nat.zero_add]
    rw [show n - row = (n - (row + 1)) + 1 by omega, List.range'_succ]
    congr 3 <;> omega
  have colSplit : List.range' 0 (row + 1) =
      List.range' 0 column ++ List.range' column (row + 1 - column) := by
    rw [show row + 1 = column + (row + 1 - column) by omega,
      ← List.range'_append_1, Nat.zero_add]
    congr 2 <;> omega
  have rowNot : i ∉ List.range' (row + 1) (n - (row + 1)) := by
    simp only [List.mem_range']
    rcases past with h | ⟨h, _⟩ <;> omega
  symm
  simp [GramSchmidt.Int.scaledCoeffRowsSchur, rowSplit, colSplit]
  rw [schur_rows_row_not_mem _ _ _ _ _ rowNot]
  rcases past with earlier | ⟨equal, left⟩
  · rw [schur_columns_row_ne _ _ _ _ _ _ (by omega)]
    rfl
  · subst i
    rw [schur_columns_col_not_mem _ _ _ _ _
      (by simp only [List.mem_range']; omega)]
    rfl

/-- The initial stored diagonal is the corresponding positive Gram determinant. -/
theorem initial_diagonal_eq {n m : Nat} (b : Hex.Matrix Int n m)
    (independent : b.independent) (i : Fin n) :
    GramSchmidt.Int.getArrayEntry (GramSchmidt.Int.scaledCoeffRowsSchur b) i.val i.val =
      (GramSchmidt.Int.gramDet b (i.val + 1) (Nat.succ_le_of_lt i.isLt) : Int) := by
  rw [← GramSchmidt.Int.scaledCoeffs_entry_eq_getArrayEntry b i i]
  have hdiag := GramSchmidt.Int.scaledCoeffs_diag_toNat b
    (GramSchmidt.Int.StepWitness.ofGram b) i.val i.isLt
  change (GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs b) i i).toNat = _ at hdiag
  have hpos := GramSchmidt.Int.gramDet_pos b independent (i.val + 1)
    (Nat.succ_le_of_lt i.isLt) (Nat.succ_pos _)
  exact GramSchmidt.Int.scaledCoeffs_diag_of_nonneg b
    (GramSchmidt.Int.StepWitness.ofGram b) i.val i.isLt (by
      change 0 ≤ GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs b) i i
      omega)

/-- Every input Gram scalar product, including every summation prefix, is
small enough for initialization. -/
theorem initial_gram_prefix_bound {n : Nat} (nle : n ≤ 8) (b : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b))
    (i j : Fin n) (indices : Finset (Fin n)) :
    |∑ a ∈ indices, HexMatrixTheory.matrixEquiv b i a * HexMatrixTheory.matrixEquiv b j a|
      ≤ (2 : Int) ^ 35 := by
  have entries (i j : Fin n) : |HexMatrixTheory.matrixEquiv b i j| ≤ (2 : Int) ^ 16 := by
    have h : ((HexMatrixTheory.matrixEquiv b i j).natAbs : Int) ≤ (2 : Int) ^ 16 := by
      exact_mod_cast (Nat.le_of_lt (fits i j))
    simpa only [Int.natCast_natAbs] using h
  calc
    _ ≤ ∑ a ∈ indices, |HexMatrixTheory.matrixEquiv b i a * HexMatrixTheory.matrixEquiv b j a| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ indices, (2 : Int) ^ 32 := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul]
      have h := mul_le_mul (entries i a) (entries j a) (abs_nonneg _) (by positivity)
      norm_num at h ⊢
      exact h
    _ = (indices.card : Int) * 2 ^ 32 := by simp
    _ ≤ 8 * (2 : Int) ^ 32 := mul_le_mul_of_nonneg_right
      (by
        have hc : indices.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ indices)
        exact_mod_cast hc.trans nle) (by positivity)
    _ = (2 : Int) ^ 35 := by norm_num

/-- The exact native Gram entry shares the scalar-product bound. -/
theorem initial_gram_entry_bound {n : Nat} (nle : n ≤ 8) (b : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b)) (i j : Fin n) :
    (GramSchmidt.Int.getArrayEntry (GramSchmidt.Int.gramRows b) i.val j.val).natAbs ≤ 2 ^ 35 := by
  have h := initial_gram_prefix_bound nle b fits i j Finset.univ
  have read : GramSchmidt.Int.getArrayEntry (GramSchmidt.Int.gramRows b) i.val j.val =
      (b.row i).dotProduct (b.row j) := by
    simp [GramSchmidt.Int.getArrayEntry, GramSchmidt.Int.gramRows]
  rw [read, HexMatrixTheory.dotProduct_eq]
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs]
  simpa [dotProduct, HexMatrixTheory.matrixEquiv_apply, HexMatrixTheory.vectorEquiv,
    Hex.Matrix.getElem_row, Hex.Matrix.row] using h

/-- All reads from the exact native Schur prefix have the established
initial-state bounds; no array-value hypotheses are required from a caller. -/
theorem native_schur_prefix_reads {n : Nat} (hn : 0 < n) (nle : n ≤ 8)
    (b : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b))
    (independent : b.independent) (i j : Nat) (ilt : i < n) (jle : j ≤ i) :
    let rows := schurPrefix b i j
    (∀ p, p < j → (GramSchmidt.Int.getArrayEntry rows p p).natAbs ≤ 2 ^ 304) ∧
    (∀ p, p < j → 0 < GramSchmidt.Int.getArrayEntry rows p p) ∧
    (∀ p, p < j → (GramSchmidt.Int.getArrayEntry rows i p).natAbs ≤ 2 ^ 610) ∧
    (∀ p, p < j → (GramSchmidt.Int.getArrayEntry rows j p).natAbs ≤ 2 ^ 610) := by
  have caps := (nativeLoop_full_bounds hn nle b fits independent 0).2.2
  have read (a c : Nat) (ha : a < n) (hc : c < n)
      (past : a < i ∨ a = i ∧ c < j) :
      GramSchmidt.Int.getArrayEntry (schurPrefix b i j) a c =
        (((LLLState.ofBasis b).ν.getRow ⟨a, ha⟩).get ⟨c, hc⟩) := by
    rw [schurPrefix_read_eq_final b i j ilt jle a c past,
      ← GramSchmidt.Int.scaledCoeffs_entry_eq_getArrayEntry b ⟨a, ha⟩ ⟨c, hc⟩]
    rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [schurPrefix_read_eq_final b i j ilt jle p p (.inl (by omega)),
      initial_diagonal_eq b independent ⟨p, by omega⟩]
    change GramSchmidt.Int.gramDet b (p + 1) _ ≤ _
    exact (native_gramDet_bound nle b fits (p + 1) (by omega)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  · intro p hp
    rw [schurPrefix_read_eq_final b i j ilt jle p p (.inl (by omega)),
      initial_diagonal_eq b independent ⟨p, by omega⟩]
    exact_mod_cast GramSchmidt.Int.gramDet_pos b independent (p + 1) (by omega) (by omega)
  · intro p hp
    rw [read i p ilt (by omega) (.inr ⟨rfl, hp⟩)]
    exact (caps ⟨i, ilt⟩).1 ⟨p, by omega⟩
  · intro p hp
    rw [read j p (by omega) (by omega) (by omega)]
    exact (caps ⟨j, by omega⟩).1 ⟨p, by omega⟩

/-- The complete native initialization's Schur multiply-subtract outputs
are bounded on every allowed input. -/
theorem native_schur_entry_bound {n : Nat} (hn : 0 < n) (nle : n ≤ 8)
    (b : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b))
    (independent : b.independent) (i j : Nat) (ilt : i < n) (jle : j ≤ i) :
    (GramSchmidt.Int.schurScaledCoeffEntry (schurPrefix b i j)
      (GramSchmidt.Int.gramRows b) i j).natAbs ≤ 2 ^ 3057 := by
  obtain ⟨diag, positive, rowI, rowJ⟩ := native_schur_prefix_reads hn nle b fits independent i j ilt jle
  exact schurScaledCoeffEntry_3057_bound _ _ i j (by omega)
    (fun p hp => initial_gram_entry_bound nle b fits ⟨i, ilt⟩ ⟨p, by omega⟩)
    diag positive rowI rowJ


/-- A convenient name for the exact fuel-indexed native outer state. -/
def nativeOuter {n : Nat} (b : Hex.Matrix Int n n) (hn : 0 < n) (fuel : Nat) :
    NativePosition n n :=
  loopWithin nativeNext fuel ⟨LLLState.ofBasis b, 1, by omega, hn⟩

theorem nativeOuter_good {n : Nat} (b : Hex.Matrix Int n n) (hn : 0 < n)
    (independent : b.independent) (fuel : Nat) : (nativeOuter b hn fuel).Good :=
  nativeProgressRules.preserves fuel _ ⟨HexLLLTheory.LLLState.ofBasis_valid b, independent⟩

private theorem reduceColumns_d_eq {n m : Nat} (k : Fin n) (xs : List (Fin k.val))
    (s : LLLState n m) : (xs.foldl (reduceColumn k) s).d = s.d := by
  induction xs generalizing s with
  | nil => rfl
  | cons j rest ih =>
    rw [List.foldl_cons, ih]
    exact sizeReduceColumn_d_eq s _ k j.isLt

private theorem reduceColumns_earlier {n m : Nat} (k : Fin n) (xs : List (Fin k.val))
    (s : LLLState n m) (U : Nat) (earlier : EarlierRowsBound s k U) :
    EarlierRowsBound (xs.foldl (reduceColumn k) s) k U := by
  induction xs generalizing s with
  | nil => exact earlier
  | cons j rest ih =>
    rw [List.foldl_cons]
    apply ih
    intro i smaller
    exact sizeReduceColumn_other_row s _ k i j.isLt
      (fun equal => (Nat.ne_of_lt smaller) (congrArg Fin.val equal)) U (earlier i smaller)

/-- Every partial sweep reached from an actual outer state has a 4894-bit
active row, 610-bit source rows, and positive 304-bit divisors. -/
theorem native_reduction_prefix_bounds {n : Nat} (hn : 0 < n) (nle : n ≤ 8)
    (b : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b))
    (independent : b.independent) (fuel : Nat) (k : Fin n)
    (visited : List (Fin k.val)) (length : visited.length ≤ 7) :
    let state := visited.foldl (reduceColumn k) (nativeOuter b hn fuel).state
    (∀ j, 0 < state.d.get j ∧ state.d.get j ≤ 2 ^ 304) ∧
    ActiveRowBound state k (2 ^ 4894) ∧ EarlierRowsBound state k (2 ^ 610) := by
  have caps := nativeLoop_full_bounds hn nle b fits independent fuel
  have good := nativeOuter_good b hn independent fuel
  have dpos (j) : 0 < (nativeOuter b hn fuel).state.d.get j :=
    stored_gram_positive _ good.1 good.2 j
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [reduceColumns_d_eq]
    exact ⟨dpos j, caps.1 j⟩
  · apply reduceColumns_4894_bound k visited length _ (caps.2.2 k)
      (fun i _ => caps.2.2 i) (fun j => dpos _)
    intro j
    exact (caps.1 _).trans (Nat.pow_le_pow_right (by decide) (by decide))
  · exact reduceColumns_earlier k visited _ (2 ^ 610) (fun i _ => caps.2.2 i)

/-- Completing a sweep restores the 610-bit bound before the Lovasz test
and swap formulas are evaluated. -/
theorem native_sizeReduced_bounds {n : Nat} (hn : 0 < n) (nle : n ≤ 8)
    (b : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b))
    (independent : b.independent) (fuel k : Nat) :
    let result := (nativeOuter b hn fuel).state.sizeReduce k
    (∀ j, 0 < result.d.get j ∧ result.d.get j ≤ 2 ^ 304) ∧
      (∀ i, ActiveRowBound result i (2 ^ 610)) := by
  have good := nativeOuter_good b hn independent fuel
  have caps := nativeLoop_full_bounds hn nle b fits independent fuel
  let state := (nativeOuter b hn fuel).state
  have valid' := LLLState.sizeReduce_valid state k good.1
  have independent' := LLLState.sizeReduce_independent state k good.2 good.1 valid'
  have dBound : ∀ j, (state.sizeReduce k).d.get j ≤ 2 ^ 304 := by
    intro j; rw [LLLState.sizeReduce_d]; exact caps.1 j
  have normBound := sizeReduce_norm_bound state k good.1 good.2 (2 ^ 304) caps.1
    (2 ^ 307) (eight_rows_norm_cap nle) caps.2.1
  refine ⟨fun j => ⟨stored_gram_positive _ valid' independent' j, dBound j⟩, ?_⟩
  intro i
  apply outer_active_bound _ valid' independent' dBound normBound
  intro a c hac
  rw [sizeReduce_upper_eq state k a c hac]
  exact (caps.2.2 a).1 c

/-- All arithmetic of the next reduction column fits, for its actual
quotient and for each actual source/destination coordinate. -/
theorem native_column_temporary_bounds {n : Nat} (hn : 0 < n) (nle : n ≤ 8)
    (b : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b))
    (independent : b.independent) (fuel : Nat) (k : Fin n)
    (visited : List (Fin k.val)) (length : visited.length ≤ 7) (j : Fin k.val) :
    let state := visited.foldl (reduceColumn k) (nativeOuter b hn fuel).state
    let source : Fin n := ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
    let a := (state.ν.getRow k).get source
    let d := state.d.get ⟨j.val + 1, Nat.succ_lt_succ source.isLt⟩
    let q := LLLState.nearestQuotient a d
    q.natAbs ≤ 2 ^ 4895 ∧ (2 * a + d).natAbs ≤ 2 ^ 4896 ∧
    (∀ c, (q * (state.ν.getRow source).get c).natAbs ≤ 2 ^ 5505 ∧
      ((state.ν.getRow k).get c - q * (state.ν.getRow source).get c).natAbs ≤ 2 ^ 5506) ∧
    (∀ c, (q * (state.b.getRow source).get c).natAbs ≤ 2 ^ 5505 ∧
      ((state.b.getRow k).get c - q * (state.b.getRow source).get c).natAbs ≤ 2 ^ 5506) ∧
    (q * (d : Int)).natAbs ≤ 2 ^ 5505 ∧ (a - q * d).natAbs ≤ 2 ^ 5506 := by
  let state := visited.foldl (reduceColumn k) (nativeOuter b hn fuel).state
  let source : Fin n := ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
  obtain ⟨ds, active, earlier⟩ := native_reduction_prefix_bounds hn nle b fits independent fuel k visited length
  have src := earlier source j.isLt
  have bounds (x y : Int) (hx : x.natAbs ≤ 2 ^ 4894) (hy : y.natAbs ≤ 2 ^ 610) :=
    column_temporary_bounds ((state.ν.getRow k).get source) x y
      (state.d.get ⟨j.val + 1, Nat.succ_lt_succ source.isLt⟩)
      (ds _).1 (active.1 source) hx hy
      ((ds _).2.trans (Nat.pow_le_pow_right (by decide) (by decide)))
  have scalar := bounds _ (state.d.get ⟨j.val + 1, Nat.succ_lt_succ source.isLt⟩)
    (active.1 source) (by
      change state.d.get _ ≤ 2 ^ 610
      exact (ds _).2.trans (Nat.pow_le_pow_right (by decide) (by decide)))
  exact ⟨scalar.1, scalar.2.2.2,
    fun c => ⟨(bounds _ _ (active.1 c) (src.1 c)).2.1,
      (bounds _ _ (active.1 c) (src.1 c)).2.2.1⟩,
    fun c => ⟨(bounds _ _ (active.2 c) (src.2 c)).2.1,
      (bounds _ _ (active.2 c) (src.2 c)).2.2.1⟩,
    scalar.2.1, scalar.2.2.1⟩

/-- Every sigma-chain prefix occurring in initialization is bounded,
including the multiply/add temporaries before the exact division. -/
theorem native_schur_sigma_prefix_bound {n : Nat} (hn : 0 < n) (nle : n ≤ 8)
    (b : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv b))
    (independent : b.independent) (i j : Nat) (ilt : i < n) (jle : j ≤ i) (jpos : 0 < j)
    (visited : List Nat) (members : ∀ p ∈ visited, 1 ≤ p ∧ p < j)
    (length : visited.length ≤ 6) :
    let rows := schurPrefix b i j
    let sigma := visited.foldl (fun sigma p => Hex.Matrix.exactDiv
      (GramSchmidt.Int.getArrayEntry rows p p * sigma +
        GramSchmidt.Int.getArrayEntry rows i p * GramSchmidt.Int.getArrayEntry rows j p)
      (GramSchmidt.Int.getArrayEntry rows (p - 1) (p - 1)))
      (GramSchmidt.Int.getArrayEntry rows i 0 * GramSchmidt.Int.getArrayEntry rows j 0)
    sigma.natAbs ≤ 2 ^ 3056 ∧
      ∀ p, 1 ≤ p → p < j →
      (GramSchmidt.Int.getArrayEntry rows p p * sigma).natAbs ≤ 2 ^ 3360 ∧
      (GramSchmidt.Int.getArrayEntry rows p p * sigma +
        GramSchmidt.Int.getArrayEntry rows i p * GramSchmidt.Int.getArrayEntry rows j p).natAbs
        ≤ 2 ^ 3361 := by
  obtain ⟨diag, positive, rowI, rowJ⟩ := native_schur_prefix_reads hn nle b fits independent i j ilt jle
  have initial := mul_abs_pow_bound _ _ 610 610 (rowI 0 jpos) (rowJ 0 jpos)
  have sigma := schur_sigma_fold_bound visited (schurPrefix b i j) i j 1220 (by decide) _ initial
    (fun p hp => diag p (members p hp).2)
    (fun p hp => positive (p - 1) (by have := members p hp; omega))
    (fun p hp => rowI p (members p hp).2)
    (fun p hp => rowJ p (members p hp).2)
  have bounded := sigma.trans (Nat.pow_le_pow_right (by decide) (show 1220 + 306 * visited.length ≤ 3056 by omega))
  refine ⟨bounded, ?_⟩
  intro p _ hp
  have product := mul_abs_pow_bound _ _ 304 3056 (diag p hp) bounded
  have other := (mul_abs_pow_bound _ _ 610 610 (rowI p hp) (rowJ p hp)).trans
    (Nat.pow_le_pow_right (by decide) (show 610 + 610 ≤ 3360 by decide))
  exact ⟨product, add_abs_pow_bound _ _ 3360 product other⟩

end HermiteSVP.RiscvCandidate
