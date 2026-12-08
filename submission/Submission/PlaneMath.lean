import Submission.FirstColumn

namespace HermiteSVP.Plane

open RiscvZkvm.Rv64

private abbrev word := BitVec.ofInt 64
private def left (B : Basis 2) : Word := word (B 0 0) * word (B 1 1)
private def right (B : Basis 2) : Word := word (B 0 1) * word (B 1 0)

def low (B : Basis 2) : Word := left B - right B

def high (B : Basis 2) : Word :=
  rv64_mulh (word (B 0 0)) (word (B 1 1)) - rv64_mulh (word (B 0 1)) (word (B 1 0)) -
    (if (left B).ult (right B) then 1 else 0)

/-- Bias the high-order part of a signed word. The unsigned comparison accepts
exactly the signed interval from `-724 * 2^23` through `724 * 2^23 - 1`. -/
def inWindow (w : Word) : Bool := ((w.sshiftRight 23) + 724).ult 1448

/-- Check that the exact determinant fits in the low word and in the window. -/
def Small (B : Basis 2) : Prop :=
  high B = (low B).sshiftRight 63 ∧ inWindow (low B) = true

instance (B : Basis 2) : Decidable (Small B) := inferInstanceAs (Decidable (_ ∧ _))

def chosen (B : Basis 2) : Vector 2 :=
  if Small B then ![(low B).toInt, 0] else ![B 0 0, B 1 0]

private theorem word_signed {z : Int} (hz : z.natAbs < 2^32) : (word z).toInt = z :=
  BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

private theorem product_fits {x y : Int} (hx : x.natAbs < 2^32) (hy : y.natAbs < 2^32) :
    -(2^64 : Int) < x*y ∧ x*y < 2^64 := by
  have h := Nat.mul_le_mul (show x.natAbs ≤ 4294967295 by omega)
    (show y.natAbs ≤ 4294967295 by omega)
  rw [← Int.natAbs_mul] at h
  omega

/-- Signed high word and unsigned low word reconstruct the exact integer product. -/
private theorem product_words {x y : Int} (hx : x.natAbs < 2^32) (hy : y.natAbs < 2^32) :
    let hi := (rv64_mulh (word x) (word y)).toInt
    (-1 ≤ hi ∧ hi ≤ 0) ∧ x*y = 2^64*hi + ((word x * word y).toNat : Int) := by
  have bound := product_fits hx hy
  rw [rv64_mulh, BitVec.signExtend, BitVec.signExtend, word_signed hx, word_signed hy,
      ← BitVec.ofInt_mul, ← BitVec.ofInt_mul]
  dsimp only
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofInt]
  norm_num1
  omega

/-- The subtraction with an unsigned borrow reconstructs the signed determinant. -/
private theorem determinant_words (B : Basis 2) (h : RiscvDimensionInput B) :
    B.det = 2^64*(high B).toInt + ((low B).toNat : Int) := by
  have hp := product_words (h.2 0 0) (h.2 1 1)
  have hq := product_words (h.2 0 1) (h.2 1 0)
  let p := rv64_mulh (word (B 0 0)) (word (B 1 1))
  let q := rv64_mulh (word (B 0 1)) (word (B 1 0))
  change (-1 ≤ p.toInt ∧ p.toInt ≤ 0) ∧ _ = 2^64*p.toInt + ((left B).toNat : Int) at hp
  change (-1 ≤ q.toInt ∧ q.toInt ≤ 0) ∧ _ = 2^64*q.toInt + ((right B).toNat : Int) at hq
  have nd := (left B).isLt
  have ne := (right B).isLt
  have hd : (p-q).toInt = p.toInt-q.toInt := by
    rw [BitVec.toInt_sub, Int.bmod_eq_of_le] <;> omega
  rw [Matrix.det_fin_two]
  unfold low high
  change _ = 2^64*((p-q) - (if (left B).ult (right B) then 1 else 0)).toInt + _
  rw [BitVec.toInt_sub, hd, BitVec.toNat_sub]
  unfold BitVec.ult
  by_cases compare : (left B).toNat < (right B).toNat <;> simp only [compare, decide_true, decide_false, Bool.false_eq_true, if_false, if_true]
  · change _ = 2^64*((p.toInt-q.toInt)-1).bmod (2^64) + _
    rw [Int.bmod_eq_of_le] <;> omega
  · change _ = 2^64*((p.toInt-q.toInt)-0).bmod (2^64) + _
    rw [Int.bmod_eq_of_le] <;> omega

private theorem window_spec (w : Word) :
    inWindow w = true ↔ -6073352192 ≤ w.toInt ∧ w.toInt < 6073352192 := by
  have signed := BitVec.toInt_eq_toNat_cond (w.sshiftRight 23)
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow] at signed
  have lower := BitVec.le_toInt w
  have upper := BitVec.toInt_lt (x := w)
  have width := (w.sshiftRight 23).isLt
  simp only [inWindow, BitVec.ult, decide_eq_true_eq, BitVec.toNat_add]
  change ((w.sshiftRight 23).toNat + 724) % 18446744073709551616 < 1448 ↔ _
  split at signed <;> omega

/-- The high word and signed interval test classify the exact determinant, including
products whose low word wraps and determinants which do not fit in 64 bits. -/
private theorem compare_det (B : Basis 2) (h : RiscvDimensionInput B) :
    (Small B ↔ -6073352192 ≤ B.det ∧ B.det < 6073352192) ∧
    (Small B → (low B).toInt = B.det) := by
  have pair := determinant_words B h
  have finite := (low B).isLt
  have signed := BitVec.toInt_eq_toNat_cond (low B)
  simp only [Small, window_spec, ← BitVec.toInt_inj, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  split at signed <;> omega

private theorem length_from_norm (B : Basis 2) (v : Vector 2)
    (bound : squaredNorm v ≤ 2*(55112 : Int)^2*|B.det|) : ScaledLengthBound 55112 1 B v := by
  have hnorm : 0 ≤ squaredNorm v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have square := pow_le_pow_left₀ hnorm bound 2
  simp only [ScaledLengthBound, Nat.cast_one, one_pow, one_mul]
  calc
    squaredNorm v ^ 2 ≤ (2*(55112 : Int)^2*|B.det|)^2 := square
    _ = _ := by rw [mul_pow, sq_abs]; norm_num

/-- When the determinant is small, the integer column combination `(d,-c)`
gives `(det B,0)`. Otherwise the determinant itself bounds the first column's
normalized length. This argument applies to every full-rank 2 × 2 input. -/
theorem chosen_short (B : Basis 2) (h : RiscvDimensionInput B) :
    ScaledShortVector 55112 1 B (chosen B) := by
  obtain ⟨classify, signed⟩ := compare_det B h
  by_cases small : Small B
  · rw [chosen, if_pos small, signed small]
    have absdet : |B.det| ≤ 6073352192 := by
      have := classify.mp small; rw [abs_le]; omega
    refine ⟨?_, ?_, length_from_norm _ _ ?_⟩
    · intro zero; have atZero := congrFun zero 0; exact h.1 (by simpa using atZero)
    · refine ⟨![B 1 1, -(B 1 0)], ?_⟩
      intro i; fin_cases i <;> simp [Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
    · simp only [squaredNorm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero]
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _)
  · rw [chosen, if_neg small]
    have absdet : 6073352192 ≤ |B.det| := by
      have contra : ¬(-6073352192 ≤ B.det ∧ B.det < 6073352192) := fun H => small (classify.mpr H)
      by_cases sign : 0 ≤ B.det
      · rw [abs_of_nonneg sign]; omega
      · rw [abs_of_neg (by omega)]; omega
    have col : ![B 0 0, B 1 0] = (fun i : Fin 2 => B i 0) := by
      funext i; fin_cases i <;> rfl
    have hc := RiscvChallenge.firstColumn_short (n := 2) (by decide) B h
    change ScaledShortVector _ _ B (fun i => B i 0) at hc
    rw [col]
    refine ⟨hc.1, hc.2.1, length_from_norm _ _ ?_⟩
    have entry (i : Fin 2) : B i 0 ^ 2 ≤ (4294967295 : Int)^2 := by
      have hi := h.2 i 0
      change (B i 0).natAbs < 4294967296 at hi
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      rw [abs_le]; omega
    simp only [squaredNorm, Fin.sum_univ_two]
    have := entry 0; have := entry 1; omega

end HermiteSVP.Plane
