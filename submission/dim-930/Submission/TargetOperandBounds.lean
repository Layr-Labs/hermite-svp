import Submission.TargetBudget
import Submission.Digit32Capacity

/-! Effective used-digit bounds for the dynamic LLL operands. These bounds are
independent of the physical temporary capacity. -/
set_option autoImplicit false
set_option exponentiation.threshold 2048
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
    (small : n ≤ 1024) (i j : Fin n) (below : j.val < i.val) : Fits (Nu s i j) 1124358 := by
  have h := boundary.coefficient i j below
  have h : Fits (Nu s i j) (1098*(j.val+1)+6) := by simpa only [Fits,TargetBounds.boundaryNuLimit] using h
  exact h.mono (by have := j.isLt;omega)

theorem permanent_determinant {n m : Nat} {s : NativeState n m} (boundary : TargetBounds.Boundary s)
    (small : n ≤ 1024) (j : Fin (n+1)) : Fits (D s j) 1124353 := by
  obtain ⟨positive,bound⟩ := boundary.determinant j
  have upper : (2:Int)^(1098*j.val) < 2^1124353 :=
    pow_lt_pow_right₀ (by decide) (by have := j.isLt;omega)
  unfold Fits
  rw [abs_of_pos positive]
  exact bound.trans_lt upper

theorem permanent_coordinate {n m : Nat} {s : NativeState n m} (boundary : TargetBounds.Boundary s)
    (i : Fin n) (j : Fin m) : Fits (B s i j) 555 := by simpa only [Fits,TargetBounds.coordinateLimit] using boundary.coordinate i j

theorem active_coefficient {n m : Nat} {s : NativeState n m} {k : Fin n} {steps : Nat}
    (small : n ≤ 1024) (count : steps ≤ 1023) (phase : TargetBounds.SizeBounds k (TargetBounds.stageLimit steps) s)
    (gram : TargetBounds.GramGrowth n (dAt s)) (j : Fin n) (below : j.val < k.val) : Fits (Nu s k j) 1687558 := by
  have h := phase.coefficient_bound count gram j below
  have h : Fits (Nu s k j) (563206+1098*(j.val+1)) := by simpa only [Fits] using h
  exact h.mono (by have := k.isLt;omega)

/-- Size-reduction products and their updated entries fit well inside the arithmetic scratch space. -/
theorem phase_product {q coefficient : Int} (quotient : Fits q 563206) (stored : Fits coefficient 1124358) :
    Fits (q*coefficient) 1687564 := quotient.mul stored

theorem phase_difference {q coefficient current : Int} (quotient : Fits q 563206)
    (stored : Fits coefficient 1124358) (active : Fits current 1687558) :
    Fits (current-q*coefficient) 1687565 := active.sub (phase_product quotient stored)

/-- Both guard expressions, and the numerator/denominator for nearest rounding. -/
theorem phase_guard {coefficient determinant : Int} (hc : Fits coefficient 1687558) (hd : Fits determinant 1124358) :
    Fits (coefficient+coefficient) 1687559 ∧
    Fits (determinant-|coefficient+coefficient|) 1687560 ∧
    Fits (coefficient+coefficient+determinant) 1687560 ∧ Fits (determinant+determinant) 1124359 := by
  have doubled := hc.add hc
  exact ⟨doubled,hd.sub doubled.abs,doubled.add hd,hd.add hd⟩

/-- Every two-product swap numerator is at most 2248717 strict magnitude bits. -/
theorem swap_numerator {a b c d : Int} (ha : Fits a 1124358) (hb : Fits b 1124358)
    (hc : Fits c 1124358) (hd : Fits d 1124358) :
    Fits (a*b+c*d) 2248717 ∧ Fits (a*b-c*d) 2248717 :=
  ⟨(ha.mul hb).add (hc.mul hd),(ha.mul hb).sub (hc.mul hd)⟩

/-- The exact sequence of four products and four additions used by the image's
Lovasz comparison, including the final signed difference. -/
theorem lovasz_temporaries {dn dp pivot dk : Int} (hn : Fits dn 1124358) (hp : Fits dp 1124358)
    (hv : Fits pivot 1124358) (hk : Fits dk 1124358) :
    Fits (dn*dp+pivot*pivot) 2248717 ∧
    Fits ((dn*dp+pivot*pivot)+(dn*dp+pivot*pivot)) 2248718 ∧
    Fits (((dn*dp+pivot*pivot)+(dn*dp+pivot*pivot))+
      ((dn*dp+pivot*pivot)+(dn*dp+pivot*pivot))) 2248719 ∧
    Fits (dk*dk*3) 2248718 ∧ Fits (4*(dn*dp+pivot*pivot)-3*(dk*dk)) 2248720 := by
  have sum := (hn.mul hp).add (hv.mul hv)
  have twice := sum.add sum
  have four := twice.add twice
  have constant : Fits (3:Int) 2 := by norm_num [Fits]
  have triple : Fits (dk*dk*3) 2248718 := (hk.mul hk).mul constant
  refine ⟨sum,twice,four,triple,?_⟩
  have diff := four.sub triple
  convert diff using 1
  · ring
  · norm_num

theorem operation_bits_fit : 555 ≤ 32*70288 ∧ 1124358 ≤ 32*70288 ∧ 1687558 ≤ 32*70288 ∧
    1687565 ≤ 32*70288 ∧ 2248720 ≤ 32*70288 := by decide

/-- The arithmetic contracts may use the phase width as the effective
length once the semantic operand bound has been established. -/
theorem effective_length (s : State) (pointer : Word)
    (physical bits : Nat) (valid : Digit32Cell.Valid s pointer physical)
    (room : bits ≤ 2249216) (fits : Fits (Digit32Cell.value s pointer) bits) :
    Digit32Cell.usedLength s pointer ≤ 70288 := by
  have natBound : (Digit32Cell.value s pointer).natAbs < 2^bits := by
    unfold Fits at fits
    rw [← Int.natCast_natAbs] at fits
    exact_mod_cast fits
  exact (Digit32Capacity.valid_shrink_bits s pointer physical 70288 bits valid (by decide) room natBound).fits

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
