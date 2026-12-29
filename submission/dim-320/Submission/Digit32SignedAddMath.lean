import Submission.Digit32AddSubArray
import Submission.Digit32Cell

namespace HermiteSVP.Lll.Digit32SignedAdd
open RiscvZkvm.Rv64 Digit32 Digit32AddSubControl
set_option maxHeartbeats 1000000

/-- List-level composition of the common-prefix and one-source tail loops. -/
theorem array_append (kind : Kind) (xs ys zs ws : List Word) (carryIn : Word) (same : xs.length=zs.length) :
    kind.array (xs++ys) (zs++ws) carryIn=
      let first := kind.array xs zs carryIn
      let last := kind.array ys ws first.2
      (first.1++last.1,last.2) := by
  induction xs generalizing zs carryIn with
  | nil =>
    have empty : zs=[] := by simpa using same.symm
    subst zs
    cases kind <;> rfl
  | cons x xs ih =>
    cases zs with
    | nil => simp at same
    | cons z zs =>
      have same : xs.length=zs.length := by simpa using same
      have next := ih zs (kind.carry x z carryIn) same
      simp only [List.cons_append,array_cons,next]

def long (kind : Kind) (us vs : List Word) (carryIn : Word) : List Word × Word :=
  kind.array us (pad us.length vs) carryIn

theorem long_split (kind : Kind) (xs ys zs : List Word) (carryIn : Word) (same : xs.length=zs.length) :
    long kind (xs++ys) zs carryIn=
      let first := kind.array xs zs carryIn
      let last := long kind ys [] first.2
      (first.1++last.1,last.2) := by
  unfold long pad
  simp only [List.length_append,List.length_nil,List.nil_append,Nat.sub_zero]
  rw [show xs.length+ys.length-zs.length=ys.length by omega,array_append kind xs ys zs _ carryIn same]

theorem add_tail (us vs : List Word) (carryIn : Word) :
    Kind.array .addTail us vs carryIn=long .add us [] carryIn := rfl

theorem sub_tail (us vs : List Word) (carryIn : Word) :
    Kind.array .subTail us vs carryIn=long .sub us [] carryIn := rfl

theorem add_long (us vs : List Word) (carryIn : Word) : long .add us vs carryIn=addLong us vs carryIn := rfl

theorem sub_long (us vs : List Word) (carryIn : Word) : long .sub us vs carryIn=subLong us vs carryIn := rfl

theorem append_carry_spec (us vs : List Word) (length : vs.length≤us.length) (hu : Digits us) (hv : Digits vs) :
    let sum := addLong us vs 0
    Digits (sum.1++[sum.2]) ∧ (sum.1++[sum.2]).length=us.length+1 ∧
      value (sum.1++[sum.2])=value us+value vs := by
  have spec := addLong_spec us vs 0 length hu hv (by decide)
  refine ⟨?_,?_,?_⟩
  · intro w member
    rcases List.mem_append.mp member with first | last
    · exact spec.2.1 w first
    · have equal : w=(addLong us vs 0).2 := by simpa only [List.mem_singleton] using last
      subst w
      have bounded := spec.2.2.1
      change (addLong us vs 0).2.toNat<2^32
      omega
  · simp only [List.length_append,List.length_singleton]
    exact congrArg (fun n : Nat => n+1) spec.1
  · rw [value_append,spec.1]
    have equation := spec.2.2.2
    change value (addLong us vs 0).1+base^us.length*(addLong us vs 0).2.toNat=value us+value vs
    exact equation

theorem signed_sum (negative : Bool) (us vs out : List Word) (sum : value out=value us+value vs) :
    Digit32Cell.signedValue negative out=Digit32Cell.signedValue negative us+Digit32Cell.signedValue negative vs := by
  cases negative <;> simp [Digit32Cell.signedValue,sum,Int.natCast_add] <;> omega

theorem signed_difference (negative : Bool) (us vs out : List Word)
    (larger : value vs≤value us) (difference : value out=value us-value vs) :
    Digit32Cell.signedValue negative out=Digit32Cell.signedValue negative us+Digit32Cell.signedValue (!negative) vs := by
  cases negative <;> simp [Digit32Cell.signedValue,difference,Int.natCast_sub larger] <;> omega

end HermiteSVP.Lll.Digit32SignedAdd
