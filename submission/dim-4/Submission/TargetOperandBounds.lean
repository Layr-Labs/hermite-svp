import Submission.TargetBudget
import Submission.Digit32Capacity

/-! Effective used-digit bounds for the dynamic LLL operands. These bounds are
independent of the physical temporary capacity. -/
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

/-- Every proper permanent coefficient and determinant fits the same permanent cells. -/
theorem permanent_coefficient {n m : Nat} {s : NativeState n m} (boundary : TargetBounds.Boundary s)
    (small : n ≤ 128) (i j : Fin n) (below : j.val < i.val) : Fits (Nu s i j) 13188 := by
  have h := boundary.coefficient i j below
  have h : Fits (Nu s i j) (103*(j.val+1)+4) := by simpa only [Fits,TargetBounds.boundaryNuLimit] using h
  exact h.mono (by have := j.isLt;omega)

theorem permanent_determinant {n m : Nat} {s : NativeState n m} (boundary : TargetBounds.Boundary s)
    (small : n ≤ 128) (j : Fin (n+1)) : Fits (D s j) 13185 := by
  obtain ⟨positive,bound⟩ := boundary.determinant j
  have upper : (2:Int)^(103*j.val) < 2^13185 :=
    pow_lt_pow_right₀ (by decide) (by have := j.isLt;omega)
  unfold Fits
  rw [abs_of_pos positive]
  exact bound.trans_lt upper

theorem permanent_coordinate {n m : Nat} {s : NativeState n m} (boundary : TargetBounds.Boundary s)
    (i : Fin n) (j : Fin m) : Fits (B s i j) 56 := by simpa only [Fits,TargetBounds.coordinateLimit] using boundary.coordinate i j

theorem active_coefficient {n m : Nat} {s : NativeState n m} {k : Fin n} {steps : Nat}
    (small : n ≤ 128) (count : steps ≤ 127) (phase : TargetBounds.SizeBounds k (TargetBounds.stageLimit steps) s)
    (gram : TargetBounds.GramGrowth n (dAt s)) (j : Fin n) (below : j.val < k.val) : Fits (Nu s k j) 19908 := by
  have h := phase.coefficient_bound count gram j below
  have h : Fits (Nu s k j) (6724+103*(j.val+1)) := by simpa only [Fits] using h
  exact h.mono (by have := k.isLt;omega)

/-- Size-reduction products and their updated entries fit well inside the arithmetic scratch space. -/
theorem phase_product {q coefficient : Int} (quotient : Fits q 6724) (stored : Fits coefficient 13188) :
    Fits (q*coefficient) 19912 := quotient.mul stored

theorem phase_difference {q coefficient current : Int} (quotient : Fits q 6724)
    (stored : Fits coefficient 13188) (active : Fits current 19908) :
    Fits (current-q*coefficient) 19913 := active.sub (phase_product quotient stored)

/-- Both guard expressions, and the numerator/denominator for nearest rounding. -/
theorem phase_guard {coefficient determinant : Int} (hc : Fits coefficient 19908) (hd : Fits determinant 13188) :
    Fits (coefficient+coefficient) 19909 ∧
    Fits (determinant-|coefficient+coefficient|) 19910 ∧
    Fits (coefficient+coefficient+determinant) 19910 ∧ Fits (determinant+determinant) 13189 := by
  have doubled := hc.add hc
  exact ⟨doubled,hd.sub doubled.abs,doubled.add hd,hd.add hd⟩

/-- Every two-product swap numerator is at most 26377 strict magnitude bits. -/
theorem swap_numerator {a b c d : Int} (ha : Fits a 13188) (hb : Fits b 13188)
    (hc : Fits c 13188) (hd : Fits d 13188) :
    Fits (a*b+c*d) 26377 ∧ Fits (a*b-c*d) 26377 :=
  ⟨(ha.mul hb).add (hc.mul hd),(ha.mul hb).sub (hc.mul hd)⟩

/-- The exact sequence of four products and four additions used by the image's
Lovasz comparison, including the final signed difference. -/
theorem lovasz_temporaries {dn dp pivot dk : Int} (hn : Fits dn 13188) (hp : Fits dp 13188)
    (hv : Fits pivot 13188) (hk : Fits dk 13188) :
    Fits (dn*dp+pivot*pivot) 26377 ∧
    Fits ((dn*dp+pivot*pivot)+(dn*dp+pivot*pivot)) 26378 ∧
    Fits (((dn*dp+pivot*pivot)+(dn*dp+pivot*pivot))+
      ((dn*dp+pivot*pivot)+(dn*dp+pivot*pivot))) 26379 ∧
    Fits (dk*dk*3) 26378 ∧ Fits (4*(dn*dp+pivot*pivot)-3*(dk*dk)) 26380 := by
  have sum := (hn.mul hp).add (hv.mul hv)
  have twice := sum.add sum
  have four := twice.add twice
  have constant : Fits (3:Int) 2 := by norm_num [Fits]
  have triple : Fits (dk*dk*3) 26378 := (hk.mul hk).mul constant
  refine ⟨sum,twice,four,triple,?_⟩
  have diff := four.sub triple
  convert diff using 1
  · ring
  · norm_num

theorem operation_bits_fit : 56 ≤ 32*836 ∧ 13188 ≤ 32*836 ∧ 19908 ≤ 32*836 ∧
    19913 ≤ 32*836 ∧ 26380 ≤ 32*836 := by decide

/-- The arithmetic contracts may use the phase width as the effective
length once the semantic operand bound has been established. -/
theorem effective_length (s : State) (pointer : Word)
    (physical bits : Nat) (valid : Digit32Cell.Valid s pointer physical)
    (room : bits ≤ 26752) (fits : Fits (Digit32Cell.value s pointer) bits) :
    Digit32Cell.usedLength s pointer ≤ 836 := by
  have natBound : (Digit32Cell.value s pointer).natAbs < 2^bits := by
    unfold Fits at fits
    rw [← Int.natCast_natAbs] at fits
    exact_mod_cast fits
  exact (Digit32Capacity.valid_shrink_bits s pointer physical 836 bits valid (by decide) room natBound).fits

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
