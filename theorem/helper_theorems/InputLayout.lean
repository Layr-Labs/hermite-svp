import Challenge

/-! Signed multiword round-trips and aligned reads from the initial basis buffer. -/

namespace HermiteSVP

private theorem signedLimb_tail (x : Int) (k : Nat) :
    signedLimb x (k + 1) = signedLimb (x / 2^64) k := by
  cases k with
  | zero => rfl
  | succ j =>
    simp only [signedLimb, Int.ediv_ediv_of_nonneg (by decide : (0 : Int) ≤ 2^64)]
    rw [show 64 * (j + 1 + 1) = 64 + 64 * (j + 1) by omega, pow_add]

private theorem signedLimit_succ (k : Nat) :
    (2 : Int) ^ (64 * (k + 2) - 1) = 2 ^ (64 * (k + 1) - 1) * 2 ^ 64 := by
  rw [show 64 * (k + 2) - 1 = 64 * (k + 1) - 1 + 64 by omega, pow_add]

/-- Every integer representable in `limbs` signed 64-bit words survives an
encode/decode round trip, including `−2^(64*limbs−1)`. -/
theorem decodeSigned_signedLimb {limbs : Nat} (positive : 0 < limbs) (x : Int)
    (lo : -(2 : Int) ^ (64 * limbs - 1) ≤ x) (hi : x < (2 : Int) ^ (64 * limbs - 1)) :
    decodeSigned limbs (signedLimb x) = x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  clear positive
  induction k generalizing x with
  | zero => exact BitVec.toInt_ofInt_eq_self (by decide) lo hi
  | succ k ih =>
    rw [signedLimit_succ] at lo hi
    rw [decodeSigned, show (fun i => signedLimb x (i + 1)) = signedLimb (x / 2^64)
      from funext (signedLimb_tail x)]
    rw [ih (x / 2^64) ((Int.le_ediv_iff_mul_le (by decide)).mpr (by simpa using lo))
      ((Int.ediv_lt_iff_lt_mul (by decide)).mpr hi)]
    simp only [signedLimb, BitVec.toNat_ofInt]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg x (by decide : (((2 : Nat)^64 : Nat) : Int) ≠ 0))]
    exact Int.emod_add_mul_ediv x (2^64)

private theorem dimensionInputWord_limb {p k : Nat} (basis : Basis k) (i j : Fin k) (limb : Nat)
    (hlimb : limb < inputLimbs p) :
    dimensionInputWord p basis (((k * i.val + j.val) * inputLimbs p + limb) + 1) =
      signedLimb (basis i j) limb := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have hw := Nat.zero_lt_of_lt hlimb
  rw [Nat.mul_comm (k * i.val + j.val)]
  simp [dimensionInputWord, Nat.mul_add_div hw, Nat.mul_add_div hn,
    Nat.div_eq_of_lt hlimb, Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt hlimb, Nat.mod_eq_of_lt j.isLt,
    i.isLt, j.isLt]

/-- An aligned limb fetched from the model’s initial input buffer is exactly
the corresponding limb of the submitted basis entry. -/
theorem dimensionInitial_limb {p k : Nat} (hp : p ≤ 1024) (hk : k ≤ p) (image : Riscv.Image) (basis : Basis k)
    (S a b : Nat) (i j : Fin k) (limb : Nat) (hlimb : limb < inputLimbs p) :
    let index := (k * i.val + j.val) * inputLimbs p + limb + 1
    (riscvDimensionInitial p image basis S a b).getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * index)) =
      signedLimb (basis i j) limb := by
  intro index
  have hi := i.isLt
  have hj := j.isLt
  have hr := Nat.mul_le_mul_left k (show i.val + 1 ≤ k by omega)
  rw [Nat.mul_succ] at hr
  have hslot := Nat.mul_le_mul_right (inputLimbs p) (show k * i.val + j.val + 1 ≤ k * k by omega)
  rw [Nat.succ_mul] at hslot
  have hdim := hk.trans hp
  have hsquare := Nat.mul_le_mul hdim hdim
  have quarter : p ⌈/⌉ BASIS_DIMENSION_DIVISOR ≤ 256 :=
    (ceilDiv_le_iff_le_mul (by decide : 0 < BASIS_DIMENSION_DIVISOR)).2 hp
  have hwidth : inputLimbs p ≤ 5 := by
    apply (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).2
    simp only [riscvDimensionEntryBits, BASIS_ROUNDING_BITS, SIGN_BIT_COUNT, WORD_BITS]
    omega
  have hbytes := Nat.mul_le_mul hsquare hwidth
  have hidx : index < 1 + k * k * inputLimbs p := by dsimp [index]; omega
  have haddrLt : DIMENSION_INPUT_BASE + 8 * index < 2^64 := by unfold DIMENSION_INPUT_BASE; omega
  have haddr := Nat.mod_eq_of_lt haddrLt
  have hin : DIMENSION_INPUT_BASE ≤ DIMENSION_INPUT_BASE + 8 * index ∧ DIMENSION_INPUT_BASE + 8 * index < riscvDimensionOutputBase p k := by
    unfold riscvDimensionOutputBase inputBytes
    omega
  change (if _ then dimensionInputWord p basis _ else _) = _
  simp only [BitVec.toNat_ofNat, haddr, hin, and_self, if_true]
  rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  exact dimensionInputWord_limb basis i j limb hlimb

end HermiteSVP
