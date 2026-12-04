import RiscvCandidate.ShiftCanonical
import RiscvCandidate.ProgramDivSeedHead

namespace HermiteSVP.RiscvCandidate.LeafShift

open Riscv RiscvZkvm.Rv64
open ProgramDivSeed (wordNat)

theorem shiftWordMask (w : Word) :
    w &&& 4294967295#64 = (w <<< (32 : Nat)) >>> (32 : Nat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
  change (w.toNat &&& (2^32 - 1)) = ((w.toNat <<< 32) % 2^64) >>> 32
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem shiftWord_exact (digit carry : Nat) (valid : digit < limbBase) (small : carry < 2) :
    let total := (BitVec.ofNat 64 digit <<< (1 : Nat)) + BitVec.ofNat 64 carry
    total &&& 4294967295#64 = BitVec.ofNat 64 ((2*digit+carry) % limbBase) ∧
    total >>> (32 : Nat) = BitVec.ofNat 64 ((2*digit+carry) / limbBase) := by
  let x := BitVec.ofNat 64 digit
  let c := BitVec.ofNat 64 carry
  let total := (x <<< (1 : Nat)) + c
  change total &&& 4294967295#64 = _ ∧ total >>> (32 : Nat) = _
  have dNat : x.toNat = digit := wordNat (by norm_num [limbBase] at valid; omega)
  have cNat : c.toNat = carry := wordNat (by omega)
  have shifted : (x <<< (1 : Nat)).toNat = 2*digit := by
    rw [BitVec.toNat_shiftLeft, dNat, Nat.shiftLeft_eq]
    norm_num [limbBase] at valid ⊢
    omega
  have totalNat : total.toNat = 2*digit+carry := by
    unfold total
    rw [BitVec.toNat_add_of_lt (by rw [shifted,cNat]; norm_num [limbBase] at valid; omega),
      shifted,cNat]
  have carryBound : (2*digit+carry) / limbBase < 2 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < limbBase)).mpr (by omega)
  have modulusRoom : (2*digit+carry) % limbBase < 2^64 :=
    (Nat.mod_lt _ (by decide : 0 < limbBase)).trans (by decide)
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [shiftWordMask,lowLimb32_toNat,totalNat,wordNat modulusRoom]
  · apply BitVec.eq_of_toNat_eq
    rw [highLimb32_toNat,totalNat,wordNat (by omega)]

end HermiteSVP.RiscvCandidate.LeafShift
