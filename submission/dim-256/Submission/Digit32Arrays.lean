import Submission.Digit32

namespace HermiteSVP.Lll.Digit32
open RiscvZkvm.Rv64
set_option maxHeartbeats 2000000

def value : List Word → Nat
  | [] => 0
  | w::ws => w.toNat+base*value ws

def Digits (ws : List Word) : Prop := ∀ w∈ws, Digit w

def mulSubDigits (q : Word) : List Word → List Word → Word → List Word × Word
  | u::us,v::vs,carryIn =>
    let tail := mulSubDigits q us vs (mulSubCarry q u v carryIn)
    (mulSubOut q u v carryIn::tail.1,tail.2)
  | _,_,carryIn => ([],carryIn)

def addBackDigits : List Word → List Word → Word → List Word × Word
  | u::us,v::vs,carryIn =>
    let tail := addBackDigits us vs (addBackCarry u v carryIn)
    (addBackOut u v carryIn::tail.1,tail.2)
  | _,_,carryIn => ([],carryIn)

theorem mulSubDigits_spec (q : Word) (us vs : List Word) (carryIn : Word)
    (sameLength : us.length=vs.length) (hq : Digit q) (hu : Digits us) (hv : Digits vs)
    (hc : carryIn.toNat≤q.toNat) :
    let result := mulSubDigits q us vs carryIn
    result.1.length=us.length ∧ Digits result.1 ∧ result.2.toNat≤q.toNat ∧
      value result.1+q.toNat*value vs+carryIn.toNat=value us+base^us.length*result.2.toNat := by
  induction us generalizing vs carryIn with
  | nil =>
    have vnil : vs=[] := by simpa using sameLength.symm
    subst vs
    simpa [mulSubDigits,value,Digits] using hc
  | cons u us ih =>
    cases vs with
    | nil => simp at sameLength
    | cons v vs =>
      have len : us.length=vs.length := by simpa using sameLength
      have uhead : Digit u := hu u (by simp)
      have vhead : Digit v := hv v (by simp)
      have utail : Digits us := by intro w hw;exact hu w (by simp [hw])
      have vtail : Digits vs := by intro w hw;exact hv w (by simp [hw])
      have head := mulSub_spec q u v carryIn hq uhead vhead hc
      have tail := ih vs (mulSubCarry q u v carryIn) len utail vtail head.2.1
      rcases pair : mulSubDigits q us vs (mulSubCarry q u v carryIn) with ⟨out,carryOut⟩
      rw [pair] at tail
      rcases tail with ⟨outLength,outDigits,outCarry,outEquation⟩
      simp only [mulSubDigits,pair]
      refine ⟨by simp [outLength],?_,outCarry,?_⟩
      · intro w member
        rcases List.mem_cons.mp member with same | member
        · subst w;exact head.1
        · exact outDigits w member
      · simp only [value,List.length_cons,Nat.pow_succ]
        have headEquation := head.2.2
        nlinarith [congrArg (fun x : Nat => base*x) outEquation]

theorem addBackDigits_spec (us vs : List Word) (carryIn : Word)
    (sameLength : us.length=vs.length) (hu : Digits us) (hv : Digits vs)
    (hc : carryIn.toNat≤1) :
    let result := addBackDigits us vs carryIn
    result.1.length=us.length ∧ Digits result.1 ∧ result.2.toNat≤1 ∧
      value result.1+base^us.length*result.2.toNat=value us+value vs+carryIn.toNat := by
  induction us generalizing vs carryIn with
  | nil =>
    have vnil : vs=[] := by simpa using sameLength.symm
    subst vs
    simpa [addBackDigits,value,Digits] using hc
  | cons u us ih =>
    cases vs with
    | nil => simp at sameLength
    | cons v vs =>
      have len : us.length=vs.length := by simpa using sameLength
      have uhead : Digit u := hu u (by simp)
      have vhead : Digit v := hv v (by simp)
      have utail : Digits us := by intro w hw;exact hu w (by simp [hw])
      have vtail : Digits vs := by intro w hw;exact hv w (by simp [hw])
      have head := addBack_spec u v carryIn uhead vhead hc
      have tail := ih vs (addBackCarry u v carryIn) len utail vtail head.2.1
      rcases pair : addBackDigits us vs (addBackCarry u v carryIn) with ⟨out,carryOut⟩
      rw [pair] at tail
      rcases tail with ⟨outLength,outDigits,outCarry,outEquation⟩
      simp only [addBackDigits,pair]
      refine ⟨by simp [outLength],?_,outCarry,?_⟩
      · intro w member
        rcases List.mem_cons.mp member with same | member
        · subst w;exact head.1
        · exact outDigits w member
      · simp only [value,List.length_cons,Nat.pow_succ]
        have headEquation := head.2.2
        nlinarith [congrArg (fun x : Nat => base*x) outEquation]

end HermiteSVP.Lll.Digit32
