import Submission.WordArithmetic

/-! Exact base2^32 arithmetic for normalized word division. Digits occupy RV64 words. -/
namespace HermiteSVP.Lll.Digit32
open RiscvZkvm.Rv64 WordArithmetic
set_option maxHeartbeats 2000000

def base : Nat := 2^32
def Digit (w : Word) : Prop := w.toNat<base

def low (w : Word) : Word := (w <<< 32) >>> 32
def high (w : Word) : Word := w >>> 32

theorem base_square : base*base=radix := by decide

theorem low_toNat (w : Word) : (low w).toNat=w.toNat % base := by
  simp only [low,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  change (w.toNat*base % (base*base))/base=w.toNat%base
  rw [Nat.mul_mod_mul_right,Nat.mul_comm (w.toNat%base) base,
    Nat.mul_div_cancel_left _ (by decide : 0<base)]

theorem high_toNat (w : Word) : (high w).toNat=w.toNat/base := by
  simp [high,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,base]

theorem low_digit (w : Word) : Digit (low w) := by
  rw [Digit,low_toNat]
  exact Nat.mod_lt _ (by decide)

theorem borrow_toNat (u v : Word) :
    (borrow u v).toNat=if u.toNat<v.toNat then 1 else 0 := by
  simp only [borrow,BitVec.ult_eq_decide,decide_eq_true_eq]
  split_ifs <;> rfl

theorem low_sub_exact (u v : Word) (hu : Digit u) (hv : Digit v) :
    (low (u-v)).toNat+v.toNat=u.toNat+base*(borrow u v).toNat := by
  have equation := sub_exact u v
  rw [low_toNat,borrow_toNat] at *
  dsimp [Digit,base,radix] at *
  split_ifs at * <;> omega

def mulSubProduct (q v carryIn : Word) : Word := q*v+carryIn
def mulSubOut (q u v carryIn : Word) : Word := low (u-low (mulSubProduct q v carryIn))
def mulSubCarry (q u v carryIn : Word) : Word :=
  high (mulSubProduct q v carryIn)+borrow u (low (mulSubProduct q v carryIn))

theorem mulSubProduct_toNat (q v carryIn : Word)
    (hq : Digit q) (hv : Digit v) (hc : carryIn.toNat≤q.toNat) :
    (mulSubProduct q v carryIn).toNat=q.toNat*v.toNat+carryIn.toNat := by
  have productBound : q.toNat*v.toNat+carryIn.toNat≤q.toNat*base := by
    have vb : v.toNat+1≤base := by exact hv
    nlinarith
  have fit : q.toNat*v.toNat+carryIn.toNat<radix := by
    rw [← base_square]
    have positive : 0<base := by decide
    nlinarith [show q.toNat<base from hq]
  have fit64 : q.toNat*v.toNat+carryIn.toNat<2^64 := fit
  unfold mulSubProduct
  rw [BitVec.toNat_add,BitVec.toNat_mul,Nat.mod_eq_of_lt (by omega : q.toNat*v.toNat<2^64)]
  exact Nat.mod_eq_of_lt fit

theorem propagated_carry_bound (p q u : Nat) (bounded : p≤q*base) :
    p/base+(if u<p%base then 1 else 0)≤q := by
  have equation := Nat.mod_add_div p base
  by_cases less : u<p%base
  · rw [if_pos less]
    dsimp [base] at *
    omega
  · rw [if_neg less]
    dsimp [base] at *
    omega

/-- Knuth's propagated multiply-subtract carry remains at most the quotient digit. -/
theorem mulSub_spec (q u v carryIn : Word)
    (hq : Digit q) (hu : Digit u) (hv : Digit v) (hc : carryIn.toNat≤q.toNat) :
    Digit (mulSubOut q u v carryIn) ∧
    (mulSubCarry q u v carryIn).toNat≤q.toNat ∧
    (mulSubOut q u v carryIn).toNat+q.toNat*v.toNat+carryIn.toNat=
      u.toNat+base*(mulSubCarry q u v carryIn).toNat := by
  have prod := mulSubProduct_toNat q v carryIn hq hv hc
  have bounded : q.toNat*v.toNat+carryIn.toNat≤q.toNat*base := by
    have vb : v.toNat+1≤base := by exact hv
    nlinarith
  have remainder := Nat.mod_add_div (mulSubProduct q v carryIn).toNat base
  have lowBound := low_digit (mulSubProduct q v carryIn)
  have equation := low_sub_exact u (low (mulSubProduct q v carryIn)) hu lowBound
  have lowValue := low_toNat (mulSubProduct q v carryIn)
  have highValue := high_toNat (mulSubProduct q v carryIn)
  have borrowValue := borrow_toNat u (low (mulSubProduct q v carryIn))
  have carryBound : (high (mulSubProduct q v carryIn)).toNat+
      (borrow u (low (mulSubProduct q v carryIn))).toNat≤q.toNat := by
    simp only [highValue,borrowValue,lowValue]
    apply propagated_carry_bound
    rw [prod]
    exact bounded
  have carryValue : (mulSubCarry q u v carryIn).toNat=
      (high (mulSubProduct q v carryIn)).toNat+(borrow u (low (mulSubProduct q v carryIn))).toNat := by
    rw [mulSubCarry,BitVec.toNat_add]
    apply Nat.mod_eq_of_lt
    have qSmall : q.toNat<2^64 := q.isLt
    omega
  refine ⟨low_digit _,?_,?_⟩
  · rw [carryValue];exact carryBound
  · rw [carryValue]
    change (low (u-low (mulSubProduct q v carryIn))).toNat+q.toNat*v.toNat+carryIn.toNat=_
    rw [lowValue] at equation
    rw [highValue]
    dsimp [base] at *
    omega

def addBackSum (u v carryIn : Word) : Word := u+v+carryIn
def addBackOut (u v carryIn : Word) : Word := low (addBackSum u v carryIn)
def addBackCarry (u v carryIn : Word) : Word := high (addBackSum u v carryIn)

theorem addBack_spec (u v carryIn : Word) (hu : Digit u) (hv : Digit v)
    (hc : carryIn.toNat≤1) :
    Digit (addBackOut u v carryIn) ∧ (addBackCarry u v carryIn).toNat≤1 ∧
    (addBackOut u v carryIn).toNat+base*(addBackCarry u v carryIn).toNat=
      u.toNat+v.toNat+carryIn.toNat := by
  have bound : u.toNat+v.toNat+carryIn.toNat<2*base := by
    dsimp [Digit] at hu hv
    omega
  have fit : u.toNat+v.toNat+carryIn.toNat<2^64 := by dsimp [base] at bound;omega
  have sumValue : (addBackSum u v carryIn).toNat=u.toNat+v.toNat+carryIn.toNat := by
    have uvfit : u.toNat+v.toNat<2^64 := by omega
    rw [addBackSum,BitVec.toNat_add,BitVec.toNat_add,Nat.mod_eq_of_lt uvfit,Nat.mod_eq_of_lt fit]
  have remainder := Nat.mod_add_div (addBackSum u v carryIn).toNat base
  refine ⟨low_digit _,?_,?_⟩
  · rw [addBackCarry,high_toNat,sumValue]
    dsimp [base] at *
    omega
  · rw [addBackOut,addBackCarry,low_toNat,high_toNat]
    omega

end HermiteSVP.Lll.Digit32
