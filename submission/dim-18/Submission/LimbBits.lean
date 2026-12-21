import Submission.LimbDivide

namespace HermiteSVP.Lll.LimbArithmetic

open RiscvZkvm.Rv64 WordArithmetic

theorem bitPrefix_append (acc : Nat) (a b : List Bool) :
    bitPrefix acc (a++b)=bitPrefix (bitPrefix acc a) b := by
  induction a generalizing acc with
  | nil => rfl
  | cons bit bits ih => exact ih (2*acc+bit.toNat)

def wordBits : Nat → Word → List Bool
  | 0, _ => []
  | n+1, w => wordBits n (w >>> 1) ++ [w.getLsbD 0]

theorem wordBits_length (n : Nat) (w : Word) : (wordBits n w).length=n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp [wordBits, ih]

theorem lowBit_value (w : Word) : (w.getLsbD 0).toNat=w.toNat%2 := by
  have h := Nat.mod_two_eq_zero_or_one w.toNat
  rcases h with h | h <;> simp [BitVec.getLsbD, Nat.testBit_zero, h]

theorem wordBits_correct (n : Nat) (w : Word) (acc : Nat) (h : w.toNat<2^n) :
    bitPrefix acc (wordBits n w)=acc*2^n+w.toNat := by
  induction n generalizing w acc with
  | zero =>
    have hw : w.toNat=0 := by simpa using h
    simp [wordBits, bitPrefix, hw]
  | succ n ih =>
    have hshift : (w >>> 1).toNat=w.toNat/2 := by
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hbound : (w >>> 1).toNat<2^n := by
      rw [hshift]
      apply Nat.div_lt_of_lt_mul
      simpa [Nat.pow_succ, Nat.mul_comm] using h
    rw [wordBits, bitPrefix_append, ih _ acc hbound]
    change 2*(acc*2^n+(w >>> 1).toNat)+(w.getLsbD 0).toNat = acc*2^(n+1)+w.toNat
    rw [hshift, lowBit_value, Nat.pow_succ]
    have hs := Nat.mod_add_div' w.toNat 2
    nlinarith

def bufferBits : List Word → List Bool
  | [] => []
  | w::ws => bufferBits ws ++ wordBits 64 w

theorem bufferBits_length (ws : List Word) : (bufferBits ws).length=64*ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [bufferBits, List.length_append, wordBits_length, List.length_cons, ih]; omega

theorem bufferBits_correct (ws : List Word) (acc : Nat) :
    bitPrefix acc (bufferBits ws)=acc*radix^ws.length+value ws := by
  induction ws generalizing acc with
  | nil => simp [bufferBits, bitPrefix, value]
  | cons w ws ih =>
    rw [bufferBits, bitPrefix_append, wordBits_correct 64 w _ w.isLt, ih]
    change (acc*radix^ws.length+value ws)*radix+w.toNat =
      acc*radix^(ws.length+1)+(w.toNat+radix*value ws)
    ring

/-- Fixed-capacity unsigned division of equally sized numerator/divisor buffers. -/
def divide (a d : List Word) : List Word × List Word := divideBits d (bufferBits a)

theorem divide_exact (a d : List Word) (hlen : a.length=d.length) (hd : 0<value d) :
    let result := divide a d
    result.1.length=d.length ∧ result.2.length=d.length ∧
    value result.1=value a/value d ∧ value result.2=value a%value d := by
  have ha : bitPrefix 0 (bufferBits a)=value a := by simpa using bufferBits_correct a 0
  have hfit : bitPrefix 0 (bufferBits a)<radix^d.length := by
    rw [ha, ← hlen]
    exact value_lt a
  have h := divideBits_exact d (bufferBits a) hd hfit
  simpa only [divide, ha] using h

end HermiteSVP.Lll.LimbArithmetic

#print axioms HermiteSVP.Lll.LimbArithmetic.divide_exact
