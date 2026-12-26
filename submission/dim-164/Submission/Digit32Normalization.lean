import Submission.Digit32Arrays
import Submission.KnuthDivision

/-! Normalization and prefix arithmetic for exact radix2^32 Knuth division. -/
namespace HermiteSVP.Lll.Digit32
open RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Valid little-endian digit strings fit exactly in their declared radix width. -/
theorem value_bound (ws : List Word) (digits : Digits ws) : value ws<base^ws.length := by
  induction ws with
  | nil => simp [value]
  | cons w ws ih =>
    have head : w.toNat<base := digits w (by simp)
    have tail := ih (fun v member => digits v (by simp [member]))
    simp only [value,List.length_cons,pow_succ]
    have positive : 0<base := by decide
    nlinarith

/-- Dropping low digits agrees with integer division, including zero extension. -/
theorem value_drop (ws : List Word) (digits : Digits ws) (k : Nat) :
    value (ws.drop k)=value ws/base^k := by
  induction k generalizing ws with
  | zero => simp
  | succ k ih =>
    cases ws with
    | nil => simp [value]
    | cons w ws =>
      have head : w.toNat<base := digits w (by simp)
      have tail : Digits ws := fun v member => digits v (by simp [member])
      rw [List.drop_succ_cons,ih ws tail]
      rw [show base^(k+1)=base*base^k by rw [pow_succ];ring,
        ← Nat.div_div_eq_div_mul]
      simp only [value,Nat.add_mul_div_left _ _ (by decide : 0<base),Nat.div_eq_of_lt head,zero_add]

/-- Splitting one high-prefix digit uses the same quotient and remainder as the digit array. -/
theorem prefix_step (x k : Nat) :
    x/base^k=(x/base^(k+1))*base+(x/base^k)%base := by
  have equation := Nat.div_add_mod (x/base^k) base
  rw [Nat.div_div_eq_div_mul,← pow_succ] at equation
  simpa only [Nat.mul_comm] using equation.symm

def estimate (u v m : Nat) : Nat := min ((u/base^(m-1))/(v/base^(m-1))) (base-1)

/-- Normalization limits the uncorrected top-pair estimate to two above the true quotient. -/
theorem estimate_range (u v m : Nat) (positive : 0<v)
    (normalized : base/2≤v/base^(m-1)) (window : u<v*base) :
    u/v≤estimate u v m ∧ estimate u v m≤u/v+2 ∧ estimate u v m<base := by
  have quotientSmall : u/v<base := (Nat.div_lt_iff_lt_mul positive).mpr (by simpa only [Nat.mul_comm] using window)
  have leadingPositive : 0<v/base^(m-1) := by
    have halfPositive : 0<base/2 := by decide
    omega
  have scalePositive : 0<base^(m-1) := pow_pos (by decide) _
  have lower := KnuthDivision.quotient_le_truncated u v (base^(m-1)) scalePositive leadingPositive
  have upper := KnuthDivision.truncated_quotient_error u v (base^(m-1)) 2 positive scalePositive
    leadingPositive (by
      have doubledHalf : 2*(base/2)=base := by decide
      omega)
  unfold estimate
  exact ⟨le_min lower (by omega),(min_le_left _ _).trans upper,
    (min_le_right _ _).trans_lt (by
      have basePositive : 0<base := by decide
      omega)⟩

/-- The raw hardware pair/top division is at most radix+1 before clamping. -/
theorem raw_estimate_bound (u v m : Nat) (positive : 0<v)
    (normalized : base/2≤v/base^(m-1)) (window : u<v*base) :
    (u/base^(m-1))/(v/base^(m-1))≤base+1 := by
  have quotientSmall : u/v<base := (Nat.div_lt_iff_lt_mul positive).mpr (by simpa only [Nat.mul_comm] using window)
  have leadingPositive : 0<v/base^(m-1) := by
    have halfPositive : 0<base/2 := by decide
    omega
  have upper := KnuthDivision.truncated_quotient_error u v (base^(m-1)) 2 positive
    (pow_pos (by decide) _) leadingPositive (by
      have doubledHalf : 2*(base/2)=base := by decide
      omega)
  omega

/-- With a one-digit divisor the clamped pair quotient is already exact. -/
theorem estimate_single (u v : Nat) (positive : 0<v) (window : u<v*base) :
    estimate u v 1=u/v := by
  have quotientSmall : u/v<base := (Nat.div_lt_iff_lt_mul positive).mpr (by simpa only [Nat.mul_comm] using window)
  simp only [estimate,Nat.sub_self,pow_zero,Nat.div_one]
  exact min_eq_left (by omega)

/-- The second-prefix divisor is wide enough to reduce the remaining error to one. -/
theorem prefix_wide (u v m : Nat) (positive : 0<v) (two : 2≤m)
    (normalized : base/2≤v/base^(m-1)) (window : u<v*base) :
    u/v+1≤v/base^(m-2) := by
  have quotientSmall : u/v<base := (Nat.div_lt_iff_lt_mul positive).mpr (by simpa only [Nat.mul_comm] using window)
  have split := prefix_step v (m-2)
  rw [show m-2+1=m-1 by omega] at split
  have topPositive : 1≤v/base^(m-1) := by
    have halfPositive : 1≤base/2 := by decide
    omega
  have lower := Nat.mul_le_mul_right base topPositive
  omega

/-- The guarded machine test is exactly the top-three/top-two product comparison. -/
theorem correction_test (pair top nextU nextV q : Nat)
    (digitQ : q<base) (digitV : nextV<base) (fits : q*top≤pair) :
    (pair-q*top<base ∧ base*(pair-q*top)+nextU<q*nextV) ↔
      pair*base+nextU<q*(top*base+nextV) := by
  have subtraction := Nat.sub_add_cancel fits
  have productSmall : q*nextV<base*base := by
    have positive : 0<base := by decide
    nlinarith
  constructor
  · intro test
    nlinarith [congrArg (fun x : Nat => x*base) subtraction]
  · intro test
    have comparison : base*(pair-q*top)+nextU<q*nextV := by
      nlinarith [congrArg (fun x : Nat => x*base) subtraction]
    refine ⟨?_,comparison⟩
    by_contra larger
    have product := Nat.mul_le_mul_left base (Nat.le_of_not_gt larger)
    omega

/-- Clamped estimates make pair−q*top an ordinary nonnegative subtraction. -/
theorem estimate_fits_pair (u v m : Nat) :
    estimate u v m*(v/base^(m-1))≤u/base^(m-1) := by
  exact (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.div_mul_le_self _ _)

/-- Literal prefix extraction makes the reference correction test the generic correction predicate. -/
theorem estimate_correction_test (u v m : Nat) (positive : 0<v) (two : 2≤m)
    (normalized : base/2≤v/base^(m-1)) (window : u<v*base) :
    let q := estimate u v m
    let pair := u/base^(m-1)
    let top := v/base^(m-1)
    let nextU := (u/base^(m-2))%base
    let nextV := (v/base^(m-2))%base
    (pair-q*top<base ∧ base*(pair-q*top)+nextU<q*nextV) ↔
      u/base^(m-2)<q*(v/base^(m-2)) := by
  dsimp only
  have uSplit := prefix_step u (m-2)
  have vSplit := prefix_step v (m-2)
  rw [show m-2+1=m-1 by omega] at uSplit vSplit
  conv_rhs => rw [uSplit,vSplit]
  exact correction_test _ _ _ _ _ (estimate_range u v m positive normalized window).2.2
    (Nat.mod_lt _ (by decide)) (estimate_fits_pair u v m)

/-- Two prefix corrections leave only the possible single add-back. -/
theorem corrected_range (u v m : Nat) (positive : 0<v) (two : 2≤m)
    (normalized : base/2≤v/base^(m-1)) (window : u<v*base) :
    let q := KnuthDivision.correct (u/base^(m-2)) (v/base^(m-2))
      (KnuthDivision.correct (u/base^(m-2)) (v/base^(m-2)) (estimate u v m))
    u/v≤q ∧ q≤u/v+1 := by
  have range := estimate_range u v m positive normalized window
  have wide := prefix_wide u v m positive two normalized window
  exact KnuthDivision.corrected_estimate_range u v (base^(m-2)) (estimate u v m) positive
    (pow_pos (by decide) _) (lt_of_lt_of_le (Nat.succ_pos _) wide) wide ⟨range.1,range.2.1⟩

/-- Multiplying numerator and divisor by the normalization factor preserves quotient and scaled remainder. -/
theorem normalization_divmod (u v scale : Nat) (scalePositive : 0<scale) :
    (u*scale)/(v*scale)=u/v ∧ (u*scale)%(v*scale)=(u%v)*scale := by
  exact ⟨Nat.mul_div_mul_right u v scalePositive,Nat.mul_mod_mul_right scale u v⟩

/-- Right-shifting the normalized remainder recovers the original remainder exactly. -/
theorem normalization_recover (u v shift : Nat) :
    (u*2^shift)/(v*2^shift)=u/v ∧ ((u*2^shift)%(v*2^shift))/2^shift=u%v := by
  have positive : 0<2^shift := pow_pos (by decide) _
  have normalized := normalization_divmod u v (2^shift) positive
  exact ⟨normalized.1,by rw [normalized.2,Nat.mul_div_cancel _ positive]⟩

def normalizationShift (top : Nat) : Nat := 31-top.log2

/-- The exact leading-zero normalization used by the reference makes the top digit normalized. -/
theorem normalizationShift_spec (top : Nat) (positive : 0<top) (digit : top<base) :
    normalizationShift top≤31 ∧ base/2≤top*2^(normalizationShift top) ∧
      top*2^(normalizationShift top)<base := by
  have nonzero : top≠0 := Nat.ne_of_gt positive
  have logSmall : top.log2<32 := (Nat.log2_lt nonzero).mpr digit
  have lower : 2^top.log2≤top := by
    by_contra wrong
    have contradiction := (Nat.log2_lt nonzero).mpr (Nat.lt_of_not_ge wrong)
    omega
  have upper : top<2^(top.log2+1) := (Nat.log2_lt nonzero).mp (by omega)
  have exponent : top.log2+normalizationShift top=31 := by unfold normalizationShift;omega
  have scalePositive : 0<2^(normalizationShift top) := pow_pos (by decide) _
  have lowerProduct := Nat.mul_le_mul_right (2^(normalizationShift top)) lower
  have upperProduct := Nat.mul_lt_mul_of_pos_right upper scalePositive
  rw [← pow_add,exponent] at lowerProduct
  rw [← pow_add,show top.log2+1+normalizationShift top=32 by omega] at upperProduct
  exact ⟨by unfold normalizationShift;omega,lowerProduct,upperProduct⟩


/-- The correction equivalence remains valid after a preceding decrement. -/
theorem prefix_correction_test (u v m q : Nat) (two : 2≤m)
    (digitQ : q<base) (fits : q*(v/base^(m-1))≤u/base^(m-1)) :
    (u/base^(m-1)-q*(v/base^(m-1))<base ∧
      base*(u/base^(m-1)-q*(v/base^(m-1)))+(u/base^(m-2))%base<q*((v/base^(m-2))%base)) ↔
      u/base^(m-2)<q*(v/base^(m-2)) := by
  have uSplit := prefix_step u (m-2)
  have vSplit := prefix_step v (m-2)
  rw [show m-2+1=m-1 by omega] at uSplit vSplit
  conv_rhs => rw [uSplit,vSplit]
  exact correction_test _ _ _ _ _ digitQ (Nat.mod_lt _ (by decide)) fits

/-- Decrementing a positive estimate updates the tentative remainder by one top digit. -/
theorem correction_remainder (pair top q : Nat) (positive : 0<q) (fits : q*top≤pair) :
    pair-(q-1)*top=(pair-q*top)+top := by
  have previous : (q-1)*top≤pair := (Nat.mul_le_mul_right top (Nat.sub_le q 1)).trans fits
  have oldEquation := Nat.sub_add_cancel fits
  have newEquation := Nat.sub_add_cancel previous
  have qEquation : q-1+1=q := by omega
  nlinarith [congrArg (fun n : Nat => n*top) qEquation]

theorem normalization_shift_recover (u v shift : Nat) :
    (u<<<shift)/(v<<<shift)=u/v ∧ ((u<<<shift)%(v<<<shift))>>>shift=u%v := by
  simpa only [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow] using normalization_recover u v shift

theorem value_append (left right : List Word) :
    value (left++right)=value left+base^left.length*value right := by
  induction left with
  | nil => simp [value]
  | cons w ws ih => simp only [List.cons_append,value,ih,List.length_cons,pow_succ];ring

private theorem digit_ofNat (x : Nat) (small : x<base) :
    (BitVec.ofNat 64 x).toNat=x := by
  exact Nat.mod_eq_of_lt (small.trans (by decide : base<2^64))

/-- Carry propagation used when left shifting a little-endian digit array. -/
def shiftDigits (scale : Nat) : List Word → Nat → List Word × Nat
  | [],carry => ([],carry)
  | w::ws,carry =>
    let product := w.toNat*scale+carry
    let tail := shiftDigits scale ws (product/base)
    (BitVec.ofNat 64 (product%base)::tail.1,tail.2)

/-- Exact normalization traversal, including the final extra high digit. -/
theorem shiftDigits_spec (scale : Nat) (ws : List Word) (carry : Nat)
    (positive : 0<scale) (digits : Digits ws) (carrySmall : carry<scale) :
    let result := shiftDigits scale ws carry
    result.1.length=ws.length ∧ Digits result.1 ∧ result.2<scale ∧
      value result.1+base^ws.length*result.2=scale*value ws+carry := by
  induction ws generalizing carry with
  | nil => simpa [shiftDigits,value,Digits] using carrySmall
  | cons w ws ih =>
    have head : w.toNat<base := digits w (by simp)
    have tailDigits : Digits ws := fun v member => digits v (by simp [member])
    have productSmall : w.toNat*scale+carry<scale*base := by nlinarith
    have nextSmall : (w.toNat*scale+carry)/base<scale :=
      (Nat.div_lt_iff_lt_mul (by decide : 0<base)).mpr productSmall
    have lowSmall : (w.toNat*scale+carry)%base<base := Nat.mod_lt _ (by decide)
    have lowValue := digit_ofNat _ lowSmall
    have tail := ih ((w.toNat*scale+carry)/base) tailDigits nextSmall
    rcases result : shiftDigits scale ws ((w.toNat*scale+carry)/base) with ⟨out,last⟩
    rw [result] at tail
    rcases tail with ⟨length,outDigits,lastSmall,equation⟩
    simp only [shiftDigits,result]
    refine ⟨by simp [length],?_,lastSmall,?_⟩
    · intro v member
      rcases List.mem_cons.mp member with same|member
      · subst v
        change (BitVec.ofNat 64 ((w.toNat*scale+carry)%base)).toNat<base
        rw [lowValue]
        exact lowSmall
      · exact outDigits v member
    · simp only [value,List.length_cons,pow_succ,lowValue]
      have headEquation := Nat.mod_add_div (w.toNat*scale+carry) base
      nlinarith [congrArg (fun x : Nat => base*x) equation]

/-- The declared-width result needs no high carry when the normalized number still fits. -/
theorem shiftDigits_noCarry (scale : Nat) (ws : List Word) (positive : 0<scale)
    (digits : Digits ws) (fits : scale*value ws<base^ws.length) :
    (shiftDigits scale ws 0).2=0 ∧ value (shiftDigits scale ws 0).1=scale*value ws := by
  have spec := shiftDigits_spec scale ws 0 positive digits positive
  dsimp only at spec
  have equation := spec.2.2.2
  have powerPositive : 0<base^ws.length := pow_pos (by decide) _
  have zero : (shiftDigits scale ws 0).2=0 := by nlinarith
  exact ⟨zero,by simpa only [zero,mul_zero,add_zero] using equation⟩

def shiftLeftDigits (ws : List Word) (shift : Nat) : List Word :=
  let result := shiftDigits (2^shift) ws 0
  result.1++[BitVec.ofNat 64 result.2]

/-- Normalization adds exactly one high digit and represents the exact left shift. -/
theorem shiftLeftDigits_spec (ws : List Word) (shift : Nat) (small : shift≤32) (digits : Digits ws) :
    (shiftLeftDigits ws shift).length=ws.length+1 ∧ Digits (shiftLeftDigits ws shift) ∧
      value (shiftLeftDigits ws shift)=value ws*2^shift := by
  have positive : 0<2^shift := pow_pos (by decide) _
  have spec := shiftDigits_spec (2^shift) ws 0 positive digits positive
  dsimp only at spec
  have scaleBound : 2^shift≤base := pow_le_pow_right₀ (by decide) small
  have carryBound := spec.2.2.1.trans_le scaleBound
  have carryValue := digit_ofNat _ carryBound
  unfold shiftLeftDigits
  refine ⟨by simp [spec.1],?_,?_⟩
  · intro w member
    rcases List.mem_append.mp member with inPrefix|suffix
    · exact spec.2.1 w inPrefix
    · have same := List.mem_singleton.mp suffix
      subst w
      change (BitVec.ofNat 64 (shiftDigits (2^shift) ws 0).2).toNat<base
      rw [carryValue]
      exact carryBound
  · rw [value_append]
    simp only [value,List.length_nil,pow_zero,mul_zero,add_zero,spec.1,carryValue]
    simpa only [add_zero,Nat.mul_comm] using spec.2.2.2

/-- Normalizing a canonical positive divisor preserves its digit length and normalizes its actual top digit. -/
theorem normalization_bounds (v m : Nat) (lengthPositive : 0<m)
    (leading : base^(m-1)≤v) (fits : v<base^m) :
    let shift := normalizationShift (v/base^(m-1))
    v*2^shift<base^m ∧ base/2≤(v*2^shift)/base^(m-1) ∧
      (v*2^shift)/base^(m-1)<base := by
  dsimp only
  let top := v/base^(m-1)
  let shift := normalizationShift top
  have scalePositive : 0<base^(m-1) := pow_pos (by decide) _
  have width : base^m=base*base^(m-1) := by
    rw [← pow_succ']
    congr 1
    omega
  have topPositive : 0<top := Nat.div_pos leading scalePositive
  have topSmall : top<base := (Nat.div_lt_iff_lt_mul scalePositive).mpr (by rw [← width];exact fits)
  have shiftSpec := normalizationShift_spec top topPositive topSmall
  have factorPositive : 0<2^shift := pow_pos (by decide) _
  have logSmall : top.log2<32 := (Nat.log2_lt (Nat.ne_of_gt topPositive)).mpr topSmall
  have topUpper : top<2^(top.log2+1) := (Nat.log2_lt (Nat.ne_of_gt topPositive)).mp (by omega)
  have factorExponent : top.log2+1+shift=32 := by dsimp [shift,normalizationShift];omega
  have highProduct : (top+1)*2^shift≤base := by
    have bound := Nat.mul_le_mul_right (2^shift) (show top+1≤2^(top.log2+1) from topUpper)
    rw [← pow_add,factorExponent] at bound
    exact bound
  have upperV : v<(top+1)*base^(m-1) :=
    (Nat.div_lt_iff_lt_mul scalePositive).mp (Nat.lt_succ_self top)
  have normalizedFit : v*2^shift<base^m := by
    calc
      _ < ((top+1)*base^(m-1))*2^shift := Nat.mul_lt_mul_of_pos_right upperV factorPositive
      _ = ((top+1)*2^shift)*base^(m-1) := by ring
      _ ≤ base*base^(m-1) := Nat.mul_le_mul_right _ highProduct
      _ = _ := width.symm
  have lowV : top*base^(m-1)≤v := Nat.div_mul_le_self _ _
  have lowProduct : (top*2^shift)*base^(m-1)≤v*2^shift := by
    nlinarith [Nat.mul_le_mul_right (2^shift) lowV]
  have prefixLower : top*2^shift≤(v*2^shift)/base^(m-1) :=
    (Nat.le_div_iff_mul_le scalePositive).mpr lowProduct
  exact ⟨normalizedFit,shiftSpec.2.1.trans prefixLower,
    (Nat.div_lt_iff_lt_mul scalePositive).mpr (by rw [← width];exact normalizedFit)⟩

/-- Normalization's multiply-and-carry expression always fits a real64-bit word. -/
theorem shift_product_fit (w carry shift : Nat) (digit : w<base) (small : shift≤32)
    (carrySmall : carry<2^shift) : w*2^shift+carry<2^64 := by
  have scale : 2^shift≤base := pow_le_pow_right₀ (by decide) small
  have product : w*2^shift+carry<base*2^shift := by nlinarith
  have bound := Nat.mul_le_mul_left base scale
  exact product.trans_le (by simpa only [show base*base=2^64 from rfl] using bound)

/-- High-to-low carry propagation used to remove the normalization shift. -/
def unshiftDigits (scale : Nat) : List Word → Nat → List Word × Nat
  | [],carry => ([],carry)
  | w::ws,carry =>
    let tail := unshiftDigits scale ws carry
    let combined := w.toNat+base*tail.2
    (BitVec.ofNat 64 (combined/scale)::tail.1,combined%scale)

/-- Right-shifting digit arrays computes an exact quotient and low-bit remainder. -/
theorem unshiftDigits_spec (scale : Nat) (ws : List Word) (carry : Nat)
    (positive : 0<scale) (digits : Digits ws) (carrySmall : carry<scale) :
    let result := unshiftDigits scale ws carry
    result.1.length=ws.length ∧ Digits result.1 ∧ result.2<scale ∧
      scale*value result.1+result.2=value ws+base^ws.length*carry := by
  induction ws with
  | nil => simpa [unshiftDigits,value,Digits] using carrySmall
  | cons w ws ih =>
    have head : w.toNat<base := digits w (by simp)
    have tailDigits : Digits ws := fun v member => digits v (by simp [member])
    have tail := ih tailDigits
    rcases result : unshiftDigits scale ws carry with ⟨out,last⟩
    rw [result] at tail
    rcases tail with ⟨length,outDigits,lastSmall,equation⟩
    have combinedSmall : w.toNat+base*last<base*scale := by nlinarith
    have outSmall : (w.toNat+base*last)/scale<base :=
      (Nat.div_lt_iff_lt_mul positive).mpr combinedSmall
    have outValue := digit_ofNat _ outSmall
    simp only [unshiftDigits,result]
    refine ⟨by simp [length],?_,Nat.mod_lt _ positive,?_⟩
    · intro v member
      rcases List.mem_cons.mp member with same|member
      · subst v
        change (BitVec.ofNat 64 ((w.toNat+base*last)/scale)).toNat<base
        rw [outValue]
        exact outSmall
      · exact outDigits v member
    · simp only [value,List.length_cons,pow_succ,outValue]
      have headEquation := Nat.div_add_mod (w.toNat+base*last) scale
      nlinarith [congrArg (fun x : Nat => base*x) equation]

/-- Zero high carry yields ordinary Euclidean quotient and remainder. -/
theorem unshiftDigits_divmod (scale : Nat) (ws : List Word) (positive : 0<scale) (digits : Digits ws) :
    value (unshiftDigits scale ws 0).1=value ws/scale ∧ (unshiftDigits scale ws 0).2=value ws%scale := by
  have spec := unshiftDigits_spec scale ws 0 positive digits positive
  dsimp only at spec
  have equation : scale*value (unshiftDigits scale ws 0).1+(unshiftDigits scale ws 0).2=value ws := by
    simpa only [mul_zero,add_zero] using spec.2.2.2
  have lower : value (unshiftDigits scale ws 0).1≤value ws/scale :=
    (Nat.le_div_iff_mul_le positive).mpr (by nlinarith)
  have upper : value ws/scale<value (unshiftDigits scale ws 0).1+1 :=
    (Nat.div_lt_iff_lt_mul positive).mpr (by nlinarith [spec.2.2.1])
  have quotient : value (unshiftDigits scale ws 0).1=value ws/scale := by omega
  refine ⟨quotient,?_⟩
  have division := Nat.div_add_mod (value ws) scale
  rw [quotient] at equation
  omega

/-- Digit-array denormalization recovers the original remainder after normalized division. -/
theorem normalized_remainder_digits (u v shift : Nat) (ws : List Word) (digits : Digits ws)
    (stored : value ws=(u*2^shift)%(v*2^shift)) :
    value (unshiftDigits (2^shift) ws 0).1=u%v := by
  rw [(unshiftDigits_divmod (2^shift) ws (pow_pos (by decide) _) digits).1,stored]
  exact (normalization_recover u v shift).2

/-- The leading two radix2^32 digits fit exactly in the hardware64-bit dividend. -/
theorem pair_fits64 (u v m : Nat) (lengthPositive : 0<m) (divisorFits : v<base^m)
    (window : u<v*base) : u/base^(m-1)<2^64 := by
  have scalePositive : 0<base^(m-1) := pow_pos (by decide) _
  have powers : base^m*base=(2^64)*base^(m-1) := by
    change base^m*base=(base*base)*base^(m-1)
    rw [← pow_succ,← pow_two,← pow_add]
    congr 1
    omega
  have upper : u<(2^64)*base^(m-1) := by
    rw [← powers]
    exact window.trans (Nat.mul_lt_mul_of_pos_right divisorFits (by decide))
  exact (Nat.div_lt_iff_lt_mul scalePositive).mpr upper

/-- Both sides of the guarded second-digit test fit64 bits. -/
theorem correction_products_fit (q nextV remainder nextU : Nat)
    (hq : q<base) (hv : nextV<base) (hr : remainder<base) (hu : nextU<base) :
    q*nextV<2^64 ∧ base*remainder+nextU<2^64 := by
  have square : base*base=2^64 := rfl
  have product : q*nextV<base*base := by nlinarith
  have sum : base*remainder+nextU<base*base := by nlinarith
  exact ⟨by simpa only [square] using product,by simpa only [square] using sum⟩

end HermiteSVP.Lll.Digit32
