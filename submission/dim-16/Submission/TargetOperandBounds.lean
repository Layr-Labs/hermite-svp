import Submission.TargetBudget
import Submission.Digit32Capacity

/-! Effective used-digit bounds for the dynamic LLL operands. These bounds are
independent of the physical temporary capacity. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 16384
namespace HermiteSVP.Lll.TargetOperandBounds
open LLLBounds RiscvZkvm.Rv64 Riscv

@[irreducible] def Fits (value : Int) (bits : Nat) : Prop := |value| < 2^bits

theorem Fits.mono {value : Int} {bits upper : Nat} (h : Fits value bits) (bound : bits ≤ upper) : Fits value upper := by
  unfold Fits at *
  exact h.trans_le (pow_le_pow_right₀ (by decide) bound)

theorem Fits.mul {a b : Int} {x y : Nat} (ha : Fits a x) (hb : Fits b y) : Fits (a*b) (x+y) := by
  unfold Fits at *
  rw [abs_mul,pow_add]
  calc
    _ ≤ |a| * 2^y := mul_le_mul_of_nonneg_left hb.le (abs_nonneg a)
    _ < _ := mul_lt_mul_of_pos_right ha (by positivity)

theorem Fits.neg {a : Int} {x : Nat} (ha : Fits a x) : Fits (-a) x := by simpa only [Fits,abs_neg] using ha

theorem Fits.add {a b : Int} {x y : Nat} (ha : Fits a x) (hb : Fits b y) : Fits (a+b) (max x y+1) := by
  have aBound := ha.mono (Nat.le_max_left x y)
  have bBound := hb.mono (Nat.le_max_right x y)
  unfold Fits at *
  calc
    _ ≤ |a|+|b| := abs_add_le a b
    _ < 2^(max x y)+2^(max x y) := add_lt_add aBound bBound
    _ = _ := by rw [pow_succ];ring

theorem Fits.sub {a b : Int} {x y : Nat} (ha : Fits a x) (hb : Fits b y) : Fits (a-b) (max x y+1) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

theorem Fits.div {a b : Int} {x : Nat} (ha : Fits a x) : Fits (a/b) x := by
  have bound : |a/b| ≤ |a| := by
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
    exact_mod_cast Int.natAbs_ediv_le_natAbs a b
  unfold Fits at *
  exact bound.trans_lt ha

theorem Fits.abs {a : Int} {x : Nat} (ha : Fits a x) : Fits |a| x := by simpa only [Fits,abs_abs] using ha

/-- Every proper permanent coefficient and determinant fits the same permanent cells. -/
theorem permanent_coefficient {n m : Nat} {s : NativeState n m} (boundary : TargetBounds.Boundary s)
    (small : n ≤ 256) (i j : Fin n) (below : j.val < i.val) : Fits (Nu s i j) 43013 := by
  have h := boundary.coefficient i j below
  have h : Fits (Nu s i j) (168*(j.val+1)+5) := by simpa only [Fits,TargetBounds.boundaryNuLimit] using h
  exact h.mono (by have := j.isLt;omega)

theorem permanent_determinant {n m : Nat} {s : NativeState n m} (boundary : TargetBounds.Boundary s)
    (small : n ≤ 256) (j : Fin (n+1)) : Fits (D s j) 43009 := by
  obtain ⟨positive,bound⟩ := boundary.determinant j
  have upper : (2:Int)^(168*j.val) < 2^43009 :=
    pow_lt_pow_right₀ (by decide) (by have := j.isLt;omega)
  unfold Fits
  rw [abs_of_pos positive]
  exact bound.trans_lt upper

theorem permanent_coordinate {n m : Nat} {s : NativeState n m} (boundary : TargetBounds.Boundary s)
    (i : Fin n) (j : Fin m) : Fits (B s i j) 89 := by simpa only [Fits,TargetBounds.coordinateLimit] using boundary.coordinate i j

theorem active_coefficient {n m : Nat} {s : NativeState n m} {k : Fin n} {steps : Nat}
    (small : n ≤ 256) (count : steps ≤ 255) (phase : TargetBounds.SizeBounds k (TargetBounds.stageLimit steps) s)
    (gram : TargetBounds.GramGrowth n (dAt s)) (j : Fin n) (below : j.val < k.val) : Fits (Nu s k j) 64773 := by
  have h := phase.coefficient_bound count gram j below
  have h : Fits (Nu s k j) (21765+168*(j.val+1)) := by simpa only [Fits] using h
  exact h.mono (by have := k.isLt;omega)

/-- Size-reduction products and their updated entries fit well inside the arithmetic scratch space. -/
theorem phase_product {q coefficient : Int} (quotient : Fits q 21765) (stored : Fits coefficient 43013) :
    Fits (q*coefficient) 64778 := quotient.mul stored

theorem phase_difference {q coefficient current : Int} (quotient : Fits q 21765)
    (stored : Fits coefficient 43013) (active : Fits current 64773) :
    Fits (current-q*coefficient) 64779 := active.sub (phase_product quotient stored)

/-- Both guard expressions, and the numerator/denominator for nearest rounding. -/
theorem phase_guard {coefficient determinant : Int} (hc : Fits coefficient 64773) (hd : Fits determinant 43013) :
    Fits (coefficient+coefficient) 64774 ∧
    Fits (determinant-|coefficient+coefficient|) 64775 ∧
    Fits (coefficient+coefficient+determinant) 64775 ∧ Fits (determinant+determinant) 43014 := by
  have doubled := hc.add hc
  exact ⟨doubled,hd.sub doubled.abs,doubled.add hd,hd.add hd⟩

/-- Every two-product swap numerator is at most 86027 strict magnitude bits. -/
theorem swap_numerator {a b c d : Int} (ha : Fits a 43013) (hb : Fits b 43013)
    (hc : Fits c 43013) (hd : Fits d 43013) :
    Fits (a*b+c*d) 86027 ∧ Fits (a*b-c*d) 86027 :=
  ⟨(ha.mul hb).add (hc.mul hd),(ha.mul hb).sub (hc.mul hd)⟩

/-- The exact sequence of four products and four additions used by the image's
Lovasz comparison, including the final signed difference. -/
theorem lovasz_temporaries {dn dp pivot dk : Int} (hn : Fits dn 43013) (hp : Fits dp 43013)
    (hv : Fits pivot 43013) (hk : Fits dk 43013) :
    Fits (dn*dp+pivot*pivot) 86027 ∧
    Fits ((dn*dp+pivot*pivot)+(dn*dp+pivot*pivot)) 86028 ∧
    Fits (((dn*dp+pivot*pivot)+(dn*dp+pivot*pivot))+
      ((dn*dp+pivot*pivot)+(dn*dp+pivot*pivot))) 86029 ∧
    Fits (dk*dk*3) 86028 ∧ Fits (4*(dn*dp+pivot*pivot)-3*(dk*dk)) 86030 := by
  have sum := (hn.mul hp).add (hv.mul hv)
  have twice := sum.add sum
  have four := twice.add twice
  have constant : Fits (3:Int) 2 := by norm_num [Fits]
  have triple : Fits (dk*dk*3) 86028 := (hk.mul hk).mul constant
  refine ⟨sum,twice,four,triple,?_⟩
  have diff := four.sub triple
  convert diff using 1
  · ring
  · norm_num

theorem operation_bits_fit : 89 ≤ 32*2700 ∧ 43013 ≤ 32*2700 ∧ 64773 ≤ 32*2700 ∧
    64779 ≤ 32*2700 ∧ 86030 ≤ 32*2700 := by decide

/-- The arithmetic contracts may use the phase width as the effective
length once the semantic operand bound has been established. -/
theorem effective_length (s : State) (pointer : Word)
    (physical bits : Nat) (valid : Digit32Cell.Valid s pointer physical)
    (room : bits ≤ 86400) (fits : Fits (Digit32Cell.value s pointer) bits) :
    Digit32Cell.usedLength s pointer ≤ 2700 := by
  have natBound : (Digit32Cell.value s pointer).natAbs < 2^bits := by
    unfold Fits at fits
    rw [← Int.natCast_natAbs] at fits
    exact_mod_cast fits
  exact (Digit32Capacity.valid_shrink_bits s pointer physical 2700 bits valid (by decide) room natBound).fits

/-- Canonical zero is handled separately from the nonzero leading-digit bound.
Thus the quotient-width window estimate applies to every valid numerator. -/
theorem canonical_windows (numerator denominator : List Word) (q : Nat)
    (canonical : Digit32Cell.Canonical numerator) (digits : Digit32.Digits denominator)
    (positive : 0 < Digit32.value denominator)
    (quotient : Digit32.value numerator / Digit32.value denominator < Digit32.base^q) :
    numerator.length-denominator.length+1 ≤ q+1 := by
  rcases canonical with zero | ⟨nonempty,last⟩
  · rw [zero]
    have denNonempty : denominator≠[] := by
      intro same
      simp [same,Digit32.value] at positive
    have lenPositive : 0 < denominator.length := by
      cases denominator with
      | nil => exact (denNonempty rfl).elim
      | cons _ _ => simp
    simp only [List.length_singleton]
    omega
  · apply TargetBudget.quotient_windows Digit32.base (Digit32.value numerator)
      (Digit32.value denominator) numerator.length denominator.length q (by decide) positive
      (Digit32.value_bound denominator digits) ?_ quotient
    intro _
    exact Digit32CompareMath.nonzero_last_lower numerator nonempty last

/-! ## Tight `n ≤ 16` Native Precision Bounds (Keeping `A = 2^168` Unchanged) -/

def coefficientLimit16 : Int := 2^1265
def stageLimit16 (steps : Nat) : Int := 2^steps * coefficientLimit16

private theorem coefficientLimit16_pos : 0 < coefficientLimit16 := by
  unfold coefficientLimit16; positivity

theorem stageLimit16_positive (steps : Nat) : 0 < stageLimit16 steps := by
  unfold stageLimit16 coefficientLimit16; positivity

private theorem power_step16 (exponent : Nat) : (2 : Int) ^ exponent < 2 ^ (exponent + 1) := by
  rw [pow_succ]
  have positive : (0 : Int) < 2 ^ exponent := by positivity
  omega

theorem coefficient_ratio_16 {n m : Nat} {state : NativeState n m}
    (boundary : TargetBounds.Boundary state) (small : n ≤ 16)
    (i j : Fin n) (below : j.val < i.val) :
    |Nu state i j| ≤ coefficientLimit16 * D state j.succ := by
  have projection := LLLGeometry.scaled_coefficient_square state boundary.valid boundary.independent i j below
  change (Nu state i j) ^ 2 ≤ LLLGeometry.rowNorm state.b i * D state j.castSucc * D state j.succ at projection
  have row := boundary.rows i
  have dj := boundary.gram.power j.val (by omega)
  have djPositive := (boundary.determinant j.castSucc).1
  have dj1Positive := (boundary.determinant j.succ).1
  have hA1 : (1 : Int) ≤ TargetBounds.A := by norm_num [TargetBounds.A]
  have djBound : D state j.castSucc ≤ TargetBounds.A ^ 14 := by
    have power : TargetBounds.A ^ j.val ≤ TargetBounds.A ^ 14 :=
      pow_le_pow_right₀ hA1 (by have := i.isLt; omega)
    exact (by simpa [dAt, D, Fin.castSucc, Fin.castAdd, Fin.castLE, Nat.lt_succ_of_lt j.isLt] using dj :
      D state j.castSucc ≤ TargetBounds.A ^ j.val).trans power
  have first := mul_le_mul row djBound djPositive.le (by norm_num [TargetBounds.rowLimit] : (0 : Int) ≤ TargetBounds.rowLimit)
  have second := mul_le_mul_of_nonneg_right first dj1Positive.le
  have square : (Nu state i j) ^ 2 ≤ coefficientLimit16 ^ 2 * D state j.succ := by
    have sizes : TargetBounds.rowLimit * TargetBounds.A ^ 14 ≤ coefficientLimit16 ^ 2 := by
      unfold TargetBounds.rowLimit TargetBounds.A coefficientLimit16
      rw [← pow_mul, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ (by decide) (by decide)
    exact projection.trans (second.trans (mul_le_mul_of_nonneg_right sizes dj1Positive.le))
  have bigger : D state j.succ ≤ (D state j.succ) ^ 2 := by nlinarith
  have product := mul_le_mul_of_nonneg_left bigger (sq_nonneg coefficientLimit16)
  have final : (Nu state i j) ^ 2 ≤ (coefficientLimit16 * D state j.succ) ^ 2 := by nlinarith
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg coefficientLimit16_pos.le dj1Positive.le)).mp
    (by simpa only [sq_abs] using final)

theorem phase_start_16 {n m : Nat} {s : NativeState n m} (h : TargetBounds.Boundary s)
    (small : n ≤ 16) (k : Fin n) (δ : Rat) (reduced : Hex.prefixLLLReduced s.b k.val δ) :
    TargetBounds.SizeBounds k coefficientLimit16 s := by
  have base := h.phase_start (by omega) k δ reduced
  exact ⟨base.positive, base.earlierCoefficients, base.otherCoefficients, base.otherCoordinates,
    fun j below => coefficient_ratio_16 h small k j below,
    fun c => (h.coordinate k c).le.trans (by
      have one : 1 ≤ coefficientLimit16 := coefficientLimit16_pos
      simpa using mul_le_mul_of_nonneg_right one (by norm_num [TargetBounds.coordinateLimit]))⟩

theorem quotient_bits_16 {n m : Nat} {state : NativeState n m} {k : Fin n} {steps : Nat}
    (phase : TargetBounds.SizeBounds k (stageLimit16 steps) state) (j : Fin n) (below : j.val < k.val) :
    |Q state j k| < 2 ^ (steps + 1266) := by
  have bound : |Q state j k| ≤ stageLimit16 steps := by
    have quotientEq : Q state j k = nearest (Nu state k j) (D state j.succ) := nearest_matches _ _
    rw [quotientEq]
    exact nearest_abs_le (phase.positive j.succ) (phase.coefficients j below)
  calc
    _ ≤ stageLimit16 steps := bound
    _ = 2 ^ (steps + 1265) := by simp [stageLimit16, coefficientLimit16, pow_add]
    _ < 2 ^ (steps + 1266) := by simpa [Nat.add_assoc] using power_step16 (steps + 1265)

theorem coordinate_bits_16 {n m : Nat} {state : NativeState n m} {k : Fin n} {steps : Nat}
    (phase : TargetBounds.SizeBounds k (stageLimit16 steps) state) (c : Fin m) :
    |B state k c| < 2 ^ (steps + 1355) := by
  calc
    _ ≤ stageLimit16 steps * TargetBounds.coordinateLimit := phase.coordinates c
    _ = 2 ^ (steps + 1354) := by simp only [stageLimit16, coefficientLimit16, TargetBounds.coordinateLimit, ← pow_add]
    _ < 2 ^ (steps + 1355) := by simpa [Nat.add_assoc] using power_step16 (steps + 1354)

theorem coefficient_bits_16 {n m : Nat} {state : NativeState n m} {k : Fin n} {steps : Nat}
    (phase : TargetBounds.SizeBounds k (stageLimit16 steps) state) (gram : TargetBounds.GramGrowth n (dAt state))
    (j : Fin n) (below : j.val < k.val) :
    |Nu state k j| < 2 ^ (steps + 1266 + 168 * (j.val + 1)) := by
  have determinant : D state j.succ ≤ 2 ^ (168 * (j.val + 1)) := by
    calc
      D state j.succ = dAt state j.succ.val := (dAt_fin state j.succ).symm
      _ ≤ TargetBounds.A ^ j.succ.val := gram.power j.succ.val (by omega)
      _ = 2 ^ (168 * (j.val + 1)) := by rw [TargetBounds.A, ← pow_mul]; rfl
  calc
    _ ≤ stageLimit16 steps * D state j.succ := phase.coefficients j below
    _ ≤ stageLimit16 steps * 2 ^ (168 * (j.val + 1)) :=
      mul_le_mul_of_nonneg_left determinant (stageLimit16_positive steps).le
    _ = 2 ^ (steps + 1265 + 168 * (j.val + 1)) := by
      simp only [stageLimit16, coefficientLimit16, ← pow_add]
    _ < 2 ^ (steps + 1266 + 168 * (j.val + 1)) := by
      have h := power_step16 (steps + 1265 + 168 * (j.val + 1))
      convert h using 1 <;> congr 1 <;> omega

theorem quotient_bound_16 {n m : Nat} {state : NativeState n m} {k : Fin n} {steps : Nat}
    (count : steps ≤ 15) (phase : TargetBounds.SizeBounds k (stageLimit16 steps) state)
    (j : Fin n) (below : j.val < k.val) : |Q state j k| < 2 ^ 1281 :=
  (quotient_bits_16 phase j below).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))

theorem coordinate_bound_16 {n m : Nat} {state : NativeState n m} {k : Fin n} {steps : Nat}
    (count : steps ≤ 15) (phase : TargetBounds.SizeBounds k (stageLimit16 steps) state)
    (c : Fin m) : |B state k c| < 2 ^ 1370 :=
  (coordinate_bits_16 phase c).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))

theorem coefficient_bound_16 {n m : Nat} {state : NativeState n m} {k : Fin n} {steps : Nat}
    (count : steps ≤ 15) (phase : TargetBounds.SizeBounds k (stageLimit16 steps) state)
    (gram : TargetBounds.GramGrowth n (dAt state)) (j : Fin n) (below : j.val < k.val) :
    |Nu state k j| < 2 ^ (1281 + 168 * (j.val + 1)) :=
  (coefficient_bits_16 phase gram j below).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))

theorem permanent_coefficient_16 {n m : Nat} {s : NativeState n m} (boundary : TargetBounds.Boundary s)
    (small : n ≤ 16) (i j : Fin n) (below : j.val < i.val) : Fits (Nu s i j) 2525 := by
  have h := boundary.coefficient i j below
  have h : Fits (Nu s i j) (168 * (j.val + 1) + 5) := by simpa only [Fits, TargetBounds.boundaryNuLimit] using h
  exact h.mono (by have := i.isLt; omega)

theorem permanent_determinant_16 {n m : Nat} {s : NativeState n m} (boundary : TargetBounds.Boundary s)
    (small : n ≤ 16) (j : Fin (n + 1)) : Fits (D s j) 2689 := by
  obtain ⟨positive, bound⟩ := boundary.determinant j
  have upper : (2 : Int) ^ (168 * j.val) < 2 ^ 2689 :=
    pow_lt_pow_right₀ (by decide) (by have := j.isLt; omega)
  unfold Fits
  rw [abs_of_pos positive]
  exact bound.trans_lt upper

theorem active_coefficient_16 {n m : Nat} {s : NativeState n m} {k : Fin n} {steps : Nat}
    (small : n ≤ 16) (count : steps ≤ 15) (phase : TargetBounds.SizeBounds k (stageLimit16 steps) s)
    (gram : TargetBounds.GramGrowth n (dAt s)) (j : Fin n) (below : j.val < k.val) :
    Fits (Nu s k j) 3801 := by
  have h := coefficient_bound_16 count phase gram j below
  have h : Fits (Nu s k j) (1281 + 168 * (j.val + 1)) := by simpa only [Fits] using h
  exact h.mono (by have := k.isLt; omega)

end HermiteSVP.Lll.TargetOperandBounds
