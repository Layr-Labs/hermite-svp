import Submission.WordMultiply

namespace HermiteSVP.Lll.WordArithmetic
open RiscvZkvm.Rv64

/-- High word of a full multiply, incoming carry, and accumulator word. -/
def macCarry (a b c d : Word) : Word := mulAddCarry a b c+carry (a*b+c) d

theorem macCarry_toNat (a b c d : Word) :
    (macCarry a b c d).toNat=(mulAddCarry a b c).toNat+(carry (a*b+c) d).toNat := by
  have ha : a.toNat<radix := a.isLt
  have hb : b.toNat<radix := b.isLt
  have hc : c.toNat<radix := c.isLt
  have hd : d.toNat<radix := d.isLt
  have hr : 1<radix := by decide
  have hp : a.toNat*b.toNat≤(radix-1)*(radix-1) := Nat.mul_le_mul (by omega) (by omega)
  have h1 := mulAdd_exact a b c
  have h2 := add_exact (a*b+c) d
  have hf : (mulAddCarry a b c).toNat+(carry (a*b+c) d).toNat<radix := by
    nlinarith
  rw [macCarry, BitVec.toNat_add]
  exact Nat.mod_eq_of_lt hf

theorem mac_exact (a b c d : Word) :
    (a*b+c+d).toNat+(macCarry a b c d).toNat*radix=
      a.toNat*b.toNat+c.toNat+d.toNat := by
  rw [macCarry_toNat]
  have h1 := mulAdd_exact a b c
  have h2 := add_exact (a*b+c) d
  nlinarith

end HermiteSVP.Lll.WordArithmetic

#print axioms HermiteSVP.Lll.WordArithmetic.mac_exact
