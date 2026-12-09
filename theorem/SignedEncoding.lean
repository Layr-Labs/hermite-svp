import Mathlib.Algebra.Ring.Int.Defs

namespace HermiteSVP

/-- Limb zero comes first. Arithmetic division sign-extends negative values. -/
def signedLimb (x : Int) : Nat → BitVec 64
  | 0 => BitVec.ofInt 64 x
  | k + 1 => BitVec.ofInt 64 (x / (2 : Int) ^ (64 * (k + 1)))

/-- Only the most significant limb is signed. Lower limbs contribute their full
unsigned values, including when bit 63 of a lower limb is set. -/
def decodeSigned : Nat → (Nat → BitVec 64) → Int
  | 0, _ => 0
  | 1, word => (word 0).toInt
  | k + 2, word => (word 0).toNat + (2 : Int)^64 * decodeSigned (k + 1) (fun i => word (i + 1))

end HermiteSVP
