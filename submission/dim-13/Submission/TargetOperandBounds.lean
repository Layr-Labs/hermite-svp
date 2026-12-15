import Submission.TargetFullBudget
import Submission.Digit32Capacity

/-! Effective used-digit bounds for the dynamic LLL operands. These bounds are
independent of the4556-digit physical temporary capacity. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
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

/-- Every proper permanent coefficient and determinant fits the same141 digits. -/
theorem permanent_coefficient {n m : Nat} {s : NativeState n m} (boundary : TargetBounds.Boundary s)
    (small : n ≤ 64) (i j : Fin n) (below : j.val < i.val) : Fits (Nu s i j) 4483 := by
  have h := boundary.coefficient i j below
  have h : Fits (Nu s i j) (70*(j.val+1)+3) := by simpa only [Fits,TargetBounds.boundaryNuLimit] using h
  exact h.mono (by have := j.isLt;omega)

theorem permanent_determinant {n m : Nat} {s : NativeState n m} (boundary : TargetBounds.Boundary s)
    (small : n ≤ 64) (j : Fin (n+1)) : Fits (D s j) 4481 := by
  obtain ⟨positive,bound⟩ := boundary.determinant j
  have upper : (2:Int)^(70*j.val) < 2^4481 :=
    pow_lt_pow_right₀ (by decide) (by have := j.isLt;omega)
  unfold Fits
  rw [abs_of_pos positive]
  exact bound.trans_lt upper

theorem permanent_coordinate {n m : Nat} {s : NativeState n m} (boundary : TargetBounds.Boundary s)
    (i : Fin n) (j : Fin m) : Fits (B s i j) 38 := by simpa only [Fits,TargetBounds.coordinateLimit] using boundary.coordinate i j

theorem active_coefficient {n m : Nat} {s : NativeState n m} {k : Fin n} {steps : Nat}
    (small : n ≤ 64) (count : steps ≤ 63) (phase : TargetBounds.SizeBounds k (TargetBounds.stageLimit steps) s)
    (gram : TargetBounds.GramGrowth n (dAt s)) (j : Fin n) (below : j.val < k.val) : Fits (Nu s k j) 6717 := by
  have h := phase.coefficient_bound count gram j below
  have h : Fits (Nu s k j) (2307+70*(j.val+1)) := by simpa only [Fits] using h
  exact h.mono (by have := k.isLt;omega)

/-- Size-reduction products and their updated entries fit well inside300 digits. -/
theorem phase_product {q coefficient : Int} (quotient : Fits q 2307) (stored : Fits coefficient 4483) :
    Fits (q*coefficient) 6790 := quotient.mul stored

theorem phase_difference {q coefficient current : Int} (quotient : Fits q 2307)
    (stored : Fits coefficient 4483) (active : Fits current 6717) :
    Fits (current-q*coefficient) 6791 := active.sub (phase_product quotient stored)

/-- Both guard expressions, and the numerator/denominator for nearest rounding. -/
theorem phase_guard {coefficient determinant : Int} (hc : Fits coefficient 6717) (hd : Fits determinant 4483) :
    Fits (coefficient+coefficient) 6718 ∧
    Fits (determinant-|coefficient+coefficient|) 6719 ∧
    Fits (coefficient+coefficient+determinant) 6719 ∧ Fits (determinant+determinant) 4484 := by
  have doubled := hc.add hc
  exact ⟨doubled,hd.sub doubled.abs,doubled.add hd,hd.add hd⟩

/-- Every two-product swap numerator is at most8967 strict magnitude bits. -/
theorem swap_numerator {a b c d : Int} (ha : Fits a 4483) (hb : Fits b 4483)
    (hc : Fits c 4483) (hd : Fits d 4483) :
    Fits (a*b+c*d) 8967 ∧ Fits (a*b-c*d) 8967 :=
  ⟨(ha.mul hb).add (hc.mul hd),(ha.mul hb).sub (hc.mul hd)⟩

/-- The exact sequence of four products and four additions used by the image's
Lovasz comparison, including the final signed difference. -/
theorem lovasz_temporaries {dn dp pivot dk : Int} (hn : Fits dn 4483) (hp : Fits dp 4483)
    (hv : Fits pivot 4483) (hk : Fits dk 4483) :
    Fits (dn*dp+pivot*pivot) 8967 ∧
    Fits ((dn*dp+pivot*pivot)+(dn*dp+pivot*pivot)) 8968 ∧
    Fits (((dn*dp+pivot*pivot)+(dn*dp+pivot*pivot))+
      ((dn*dp+pivot*pivot)+(dn*dp+pivot*pivot))) 8969 ∧
    Fits (dk*dk*3) 8968 ∧ Fits (4*(dn*dp+pivot*pivot)-3*(dk*dk)) 8970 := by
  have sum := (hn.mul hp).add (hv.mul hv)
  have twice := sum.add sum
  have four := twice.add twice
  have constant : Fits (3:Int) 2 := by norm_num [Fits]
  have triple : Fits (dk*dk*3) 8968 := (hk.mul hk).mul constant
  refine ⟨sum,twice,four,triple,?_⟩
  have diff := four.sub triple
  convert diff using 1
  · ring
  · norm_num

theorem operation_bits_fit : 38 ≤ 32*300 ∧ 4483 ≤ 32*300 ∧ 6717 ≤ 32*300 ∧
    6791 ≤ 32*300 ∧ 8970 ≤ 32*300 := by decide

/-- The arithmetic contracts may use300 rather than4556 as the effective
length once the semantic operand bound has been established. -/
theorem effective_length (s : State) (pointer : Word)
    (physical bits : Nat) (valid : Digit32Cell.Valid s pointer physical)
    (room : bits ≤ 9600) (fits : Fits (Digit32Cell.value s pointer) bits) :
    Digit32Cell.usedLength s pointer ≤ 300 := by
  have natBound : (Digit32Cell.value s pointer).natAbs < 2^bits := by
    unfold Fits at fits
    rw [← Int.natCast_natAbs] at fits
    exact_mod_cast fits
  exact (Digit32Capacity.valid_shrink_bits s pointer physical 300 bits valid (by decide) room natBound).fits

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

end HermiteSVP.Lll.TargetOperandBounds
