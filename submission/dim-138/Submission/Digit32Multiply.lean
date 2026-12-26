import Submission.Digit32Arrays

namespace HermiteSVP.Lll.Digit32
open RiscvZkvm.Rv64 WordArithmetic
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def macProduct (a b old carryIn : Word) : Word := a*b+old+carryIn
def macOut (a b old carryIn : Word) : Word := low (macProduct a b old carryIn)
def macCarry (a b old carryIn : Word) : Word := high (macProduct a b old carryIn)

theorem high_digit (w : Word) : Digit (high w) := by
  have bound := w.isLt
  rw [Digit,high_toNat]
  dsimp [base] at *
  omega

theorem mac_spec (a b old carryIn : Word) (ha : Digit a) (hb : Digit b)
    (ho : Digit old) (hc : Digit carryIn) :
    Digit (macOut a b old carryIn) ∧ Digit (macCarry a b old carryIn) ∧
    (macOut a b old carryIn).toNat+base*(macCarry a b old carryIn).toNat=
      a.toNat*b.toNat+old.toNat+carryIn.toNat := by
  have productBound : a.toNat*b.toNat≤(base-1)*(base-1) :=
    Nat.mul_le_mul (by dsimp [Digit] at ha;omega) (by dsimp [Digit] at hb;omega)
  have fit : a.toNat*b.toNat+old.toNat+carryIn.toNat<2^64 := by
    dsimp [Digit,base] at *
    omega
  have abfit : a.toNat*b.toNat<2^64 := by omega
  have abofit : a.toNat*b.toNat+old.toNat<2^64 := by omega
  have product : (macProduct a b old carryIn).toNat=a.toNat*b.toNat+old.toNat+carryIn.toNat := by
    rw [macProduct,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_mul,
      Nat.mod_eq_of_lt abfit,Nat.mod_eq_of_lt abofit,Nat.mod_eq_of_lt fit]
  refine ⟨low_digit _,high_digit _,?_⟩
  rw [macOut,macCarry,low_toNat,high_toNat,Nat.mod_add_div,product]

def macDigits (a : Word) : List Word → List Word → Word → List Word × Word
  | b::bs,old::acc,carryIn =>
    let rest := macDigits a bs acc (macCarry a b old carryIn)
    (macOut a b old carryIn::rest.1,rest.2)
  | _,_,carryIn => ([],carryIn)

theorem macDigits_spec (a : Word) (bs acc : List Word) (carryIn : Word)
    (sameLength : bs.length=acc.length) (ha : Digit a) (hb : Digits bs) (ho : Digits acc)
    (hc : Digit carryIn) :
    let result := macDigits a bs acc carryIn
    result.1.length=bs.length ∧ Digits result.1 ∧ Digit result.2 ∧
      value result.1+base^bs.length*result.2.toNat=a.toNat*value bs+value acc+carryIn.toNat := by
  induction bs generalizing acc carryIn with
  | nil =>
    have anil : acc=[] := by simpa using sameLength.symm
    subst acc
    simpa [macDigits,value,Digits] using hc
  | cons b bs ih =>
    cases acc with
    | nil => simp at sameLength
    | cons old acc =>
      have len : bs.length=acc.length := by simpa using sameLength
      have bhead : Digit b := hb b (by simp)
      have ohead : Digit old := ho old (by simp)
      have btail : Digits bs := by intro w hw;exact hb w (by simp [hw])
      have otail : Digits acc := by intro w hw;exact ho w (by simp [hw])
      have head := mac_spec a b old carryIn ha bhead ohead hc
      have tail := ih acc (macCarry a b old carryIn) len btail otail head.2.1
      rcases pair : macDigits a bs acc (macCarry a b old carryIn) with ⟨out,carryOut⟩
      rw [pair] at tail
      rcases tail with ⟨outLength,outDigits,outCarry,outEquation⟩
      simp only [macDigits,pair]
      refine ⟨by simp [outLength],?_,outCarry,?_⟩
      · intro w member
        rcases List.mem_cons.mp member with same | member
        · subst w;exact head.1
        · exact outDigits w member
      · simp only [value,List.length_cons,Nat.pow_succ]
        have headEquation := head.2.2
        nlinarith [congrArg (fun x : Nat => base*x) outEquation]

theorem value_append (xs ys : List Word) :
    value (xs++ys)=value xs+base^xs.length*value ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih => simp only [List.cons_append,value,List.length_cons,ih,Nat.pow_succ];ring

theorem value_head_tail (ws : List Word) :
    value ws=(ws.headD 0).toNat+base*value ws.tail := by cases ws <;> simp [value]

def fullMac (a : Word) (bs acc : List Word) : List Word :=
  let row := macDigits a bs acc 0
  row.1++[row.2]

theorem fullMac_spec (a : Word) (bs acc : List Word) (sameLength : bs.length=acc.length)
    (ha : Digit a) (hb : Digits bs) (ho : Digits acc) :
    (fullMac a bs acc).length=bs.length+1 ∧ Digits (fullMac a bs acc) ∧
      value (fullMac a bs acc)=a.toNat*value bs+value acc := by
  have row := macDigits_spec a bs acc 0 sameLength ha hb ho (by change 0<2^32;decide)
  rcases pair : macDigits a bs acc 0 with ⟨out,carryOut⟩
  rw [pair] at row
  rcases row with ⟨len,digits,carry,equation⟩
  simp only [fullMac,pair]
  refine ⟨by simp [len],?_,?_⟩
  · intro w member
    rcases List.mem_append.mp member with member | member
    · exact digits w member
    · have same : w=carryOut := by simpa using member
      subst w;exact carry
  · rw [value_append,len]
    simpa [value] using equation

/-- Little-endian schoolbook rows finalize the low digit, then advance the accumulator window. -/
def schoolbook : List Word → List Word → List Word → List Word
  | [],_,acc => acc
  | a::as,bs,acc =>
    let row := fullMac a bs acc
    row.headD 0::schoolbook as bs row.tail

theorem schoolbook_spec (as bs acc : List Word) (sameLength : bs.length=acc.length)
    (ha : Digits as) (hb : Digits bs) (ho : Digits acc) :
    (schoolbook as bs acc).length=as.length+bs.length ∧ Digits (schoolbook as bs acc) ∧
    value (schoolbook as bs acc)=value acc+value as*value bs := by
  induction as generalizing acc with
  | nil => simpa [schoolbook,value,Nat.add_comm] using And.intro sameLength.symm ho
  | cons a as ih =>
    have ahead : Digit a := ha a (by simp)
    have atail : Digits as := by intro w hw;exact ha w (by simp [hw])
    have row := fullMac_spec a bs acc sameLength ahead hb ho
    have tailLength : bs.length=(fullMac a bs acc).tail.length := by
      rw [List.length_tail,row.1];omega
    have rowTail : Digits (fullMac a bs acc).tail := by
      intro w member
      exact row.2.1 w (List.mem_of_mem_tail member)
    have rowHead : Digit ((fullMac a bs acc).headD 0) := by
      cases hrow : fullMac a bs acc with
      | nil => simp [hrow,Digit,base]
      | cons x xs => exact row.2.1 x (by simp [hrow])
    have tail := ih (fullMac a bs acc).tail tailLength atail rowTail
    refine ⟨?_,?_,?_⟩
    · simp only [schoolbook,List.length_cons,tail.1]
      omega
    · intro w member
      rcases List.mem_cons.mp member with same | member
      · subst w;exact rowHead
      · exact tail.2.1 w member
    · simp only [schoolbook,value,tail.2.2]
      have rowValue := row.2.2
      rw [value_head_tail] at rowValue
      nlinarith

end HermiteSVP.Lll.Digit32
