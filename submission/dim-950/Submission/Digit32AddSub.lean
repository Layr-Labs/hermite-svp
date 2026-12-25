import Submission.Digit32Normalization

/-! Unsigned base-2^32 addition and subtraction with explicit zero extension.
Unused cell capacity is not part of either operand. -/
namespace HermiteSVP.Lll.Digit32
open RiscvZkvm.Rv64 WordArithmetic
set_option maxHeartbeats 1000000

/-- Append mathematical zeros to the used digits; this does not read memory. -/
def pad (count : Nat) (ws : List Word) : List Word :=
  ws ++ List.replicate (count-ws.length) 0

theorem zero_value (count : Nat) : value (List.replicate count (0 : Word))=0 := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [List.replicate_succ]
    change (0 : Word).toNat+base*value (List.replicate count (0 : Word))=0
    rw [ih]
    rfl

theorem pad_spec (count : Nat) (ws : List Word) (length : ws.length≤count) (digits : Digits ws) :
    (pad count ws).length=count ∧ Digits (pad count ws) ∧ value (pad count ws)=value ws := by
  refine ⟨by simp only [pad,List.length_append,List.length_replicate];omega,?_,?_⟩
  · intro w member
    rcases List.mem_append.mp member with member | member
    · exact digits w member
    · have zero : w=0 := (List.mem_replicate.mp member).2
      subst w
      exact (show Digit (0 : Word) from by change (0 : Nat)<2^32; decide)
  · rw [pad,value_append,zero_value,Nat.mul_zero,Nat.add_zero]

/-- The extra input borrow can make the subtrahend exactly one radix. -/
def subSum (v carryIn : Word) : Word := v+carryIn
def subOut (u v carryIn : Word) : Word := low (u-subSum v carryIn)
def subCarry (u v carryIn : Word) : Word := borrow u (subSum v carryIn)

theorem subSum_toNat (v carryIn : Word) (digit : Digit v) (carry : carryIn.toNat≤1) :
    (subSum v carryIn).toNat=v.toNat+carryIn.toNat := by
  rw [subSum,BitVec.toNat_add]
  apply Nat.mod_eq_of_lt
  dsimp [Digit,base] at digit
  omega

theorem sub_spec (u v carryIn : Word) (hu : Digit u) (hv : Digit v) (hc : carryIn.toNat≤1) :
    Digit (subOut u v carryIn) ∧ (subCarry u v carryIn).toNat≤1 ∧
    (subOut u v carryIn).toNat+v.toNat+carryIn.toNat=
      u.toNat+base*(subCarry u v carryIn).toNat := by
  have sv := subSum_toNat v carryIn hv hc
  have eq := sub_exact u (subSum v carryIn)
  have bv := borrow_toNat u (subSum v carryIn)
  have uv := u.isLt
  have diff := (u-subSum v carryIn).isLt
  refine ⟨low_digit _,?_,?_⟩
  · rw [subCarry,bv]
    split_ifs <;> omega
  · rw [subOut,low_toNat,subCarry]
    rw [sv] at eq bv
    rw [bv] at eq ⊢
    dsimp [Digit,base,radix] at *
    split_ifs at * <;> omega

def subDigits : List Word → List Word → Word → List Word × Word
  | u::us,v::vs,carryIn =>
    let tail := subDigits us vs (subCarry u v carryIn)
    (subOut u v carryIn::tail.1,tail.2)
  | _,_,carryIn => ([],carryIn)

theorem subDigits_spec (us vs : List Word) (carryIn : Word)
    (sameLength : us.length=vs.length) (hu : Digits us) (hv : Digits vs) (hc : carryIn.toNat≤1) :
    let result := subDigits us vs carryIn
    result.1.length=us.length ∧ Digits result.1 ∧ result.2.toNat≤1 ∧
      value result.1+value vs+carryIn.toNat=value us+base^us.length*result.2.toNat := by
  induction us generalizing vs carryIn with
  | nil =>
    have vnil : vs=[] := by simpa using sameLength.symm
    subst vs
    simpa [subDigits,value,Digits] using hc
  | cons u us ih =>
    cases vs with
    | nil => simp at sameLength
    | cons v vs =>
      have len : us.length=vs.length := by simpa using sameLength
      have uhead : Digit u := hu u (by simp)
      have vhead : Digit v := hv v (by simp)
      have utail : Digits us := by intro w hw;exact hu w (by simp [hw])
      have vtail : Digits vs := by intro w hw;exact hv w (by simp [hw])
      have head := sub_spec u v carryIn uhead vhead hc
      have tail := ih vs (subCarry u v carryIn) len utail vtail head.2.1
      rcases pair : subDigits us vs (subCarry u v carryIn) with ⟨out,carryOut⟩
      rw [pair] at tail
      rcases tail with ⟨outLength,outDigits,outCarry,outEquation⟩
      simp only [subDigits,pair]
      refine ⟨by simp [outLength],?_,outCarry,?_⟩
      · intro w member
        rcases List.mem_cons.mp member with same | member
        · subst w;exact head.1
        · exact outDigits w member
      · simp only [value,List.length_cons,Nat.pow_succ]
        have headEquation := head.2.2
        nlinarith [congrArg (fun x : Nat => base*x) outEquation]

def addLong (us vs : List Word) (carryIn : Word) : List Word × Word :=
  addBackDigits us (pad us.length vs) carryIn

def subLong (us vs : List Word) (carryIn : Word) : List Word × Word :=
  subDigits us (pad us.length vs) carryIn

theorem addLong_spec (us vs : List Word) (carryIn : Word)
    (length : vs.length≤us.length) (hu : Digits us) (hv : Digits vs) (hc : carryIn.toNat≤1) :
    let result := addLong us vs carryIn
    result.1.length=us.length ∧ Digits result.1 ∧ result.2.toNat≤1 ∧
      value result.1+base^us.length*result.2.toNat=value us+value vs+carryIn.toNat := by
  have padded := pad_spec us.length vs length hv
  simpa only [addLong,padded.2.2] using addBackDigits_spec us (pad us.length vs) carryIn
    padded.1.symm hu padded.2.1 hc

theorem subLong_spec (us vs : List Word) (carryIn : Word)
    (length : vs.length≤us.length) (hu : Digits us) (hv : Digits vs) (hc : carryIn.toNat≤1) :
    let result := subLong us vs carryIn
    result.1.length=us.length ∧ Digits result.1 ∧ result.2.toNat≤1 ∧
      value result.1+value vs+carryIn.toNat=value us+base^us.length*result.2.toNat := by
  have padded := pad_spec us.length vs length hv
  simpa only [subLong,padded.2.2] using subDigits_spec us (pad us.length vs) carryIn
    padded.1.symm hu padded.2.1 hc

theorem subLong_exact (us vs : List Word) (length : vs.length≤us.length)
    (hu : Digits us) (hv : Digits vs) (larger : value vs≤value us) :
    (subLong us vs 0).2=0 ∧ value (subLong us vs 0).1=value us-value vs := by
  have spec := subLong_spec us vs 0 length hu hv (by decide)
  have bound := value_bound (subLong us vs 0).1 spec.2.1
  rw [spec.1] at bound
  have vb := value_bound us hu
  have cv := (subLong us vs 0).2.isLt
  have eq := spec.2.2.2
  change value (subLong us vs 0).1+value vs=value us+base^us.length*(subLong us vs 0).2.toNat at eq
  have zero : (subLong us vs 0).2.toNat=0 := by
    have c := spec.2.2.1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp c with h | h
    · exact h
    · rw [h,Nat.mul_one] at eq
      omega
  constructor
  · exact BitVec.eq_of_toNat_eq zero
  · rw [zero,Nat.mul_zero,Nat.add_zero] at eq
    omega

end HermiteSVP.Lll.Digit32
