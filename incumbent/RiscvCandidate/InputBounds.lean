import Challenge
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Data.Nat.Factorial.Basic

/-!
Conservative bit bounds for the finite RISC-V input domain. These estimates
use the elementary determinant expansion, so no analytic determinant
inequality is needed. They are deliberately loose.
-/

namespace HermiteSVP.RiscvCandidate

theorem factorial_le_eight_pow (n : Nat) (hn : n ≤ 8) :
    (n.factorial : Int) ≤ (8 : Int) ^ n := by
  exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left hn n)

theorem finite_det_bound {n : Nat} (hn : n ≤ 8) (basis : Basis n)
    (fits : EntriesFit riscvEntryBits basis) :
    |basis.det| ≤ (2 : Int) ^ (19 * n) := by
  have entries : ∀ i j, |basis i j| ≤ (2 : Int) ^ 16 := by
    intro i j
    have h := fits i j
    change (basis i j).natAbs < 2 ^ 16 at h
    have hc : ((basis i j).natAbs : Int) ≤ (2 : Int) ^ 16 := by
      exact_mod_cast le_of_lt h
    simpa only [Int.natCast_natAbs] using hc
  have hd := Matrix.det_le (abv := AbsoluteValue.abs) entries
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at hd
  calc
    |basis.det| ≤ n.factorial * ((2 : Int) ^ 16) ^ n := by simpa using hd
    _ ≤ (8 : Int) ^ n * ((2 : Int) ^ 16) ^ n :=
      mul_le_mul_of_nonneg_right (factorial_le_eight_pow n hn) (by positivity)
    _ = (2 : Int) ^ (19 * n) := by
      rw [← mul_pow]
      rw [pow_mul]
      norm_num

/-- Even this loose determinant estimate forces every successful output
coordinate to fit comfortably in the signed 64-bit output word. -/
theorem finite_output_bound {n : Nat} (hn : 0 < n) (hmax : n ≤ 8)
    (basis : Basis n) (fits : EntriesFit riscvEntryBits basis)
    (vector : Vector n) (hshort : LengthBound basis vector) :
    ∀ i, |vector i| ≤ (2 : Int) ^ 24 := by
  have hdet := finite_det_bound hmax basis fits
  have hdetSq : basis.det ^ 2 ≤ ((2 : Int) ^ (19 * n)) ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hdet
  have hdim : (n : Int) ^ n ≤ (8 : Int) ^ n :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hmax) n
  have hnormPower : squaredNorm vector ^ n ≤ ((2 : Int) ^ 41) ^ n := by
    calc
      squaredNorm vector ^ n ≤ (n : Int) ^ n * basis.det ^ 2 := hshort
      _ ≤ (8 : Int) ^ n * ((2 : Int) ^ (19 * n)) ^ 2 :=
        mul_le_mul hdim hdetSq (sq_nonneg _) (by positivity)
      _ = ((2 : Int) ^ 41) ^ n := by
        have hp : ((2 : Int) ^ (19 * n)) ^ 2 = ((2 : Int) ^ 38) ^ n := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          omega
        rw [hp, ← mul_pow]
        norm_num
  have hnorm : squaredNorm vector ≤ (2 : Int) ^ 41 :=
    le_of_pow_le_pow_left₀ (by omega) (by positivity) hnormPower
  intro i
  have hi : vector i ^ 2 ≤ squaredNorm vector :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq (hi.trans (hnorm.trans (by norm_num))) (by positivity)

/-- Gram minors of an input matrix: each scalar product is at most 2^35,
and the factorial in the determinant expansion costs at most three bits
per row. The result applies to any choice of rows. -/
theorem finite_gram_det_bound {n k : Nat} (hn : n ≤ 8) (hk : k ≤ 8)
    (basis : Basis n) (fits : EntriesFit riscvEntryBits basis)
    (rows : Fin k → Fin n) :
    |Matrix.det (fun i j : Fin k => ∑ a : Fin n, basis (rows i) a * basis (rows j) a)|
      ≤ (2 : Int) ^ (38 * k) := by
  have entries : ∀ i j, |basis i j| ≤ (2 : Int) ^ 16 := by
    intro i j
    have h := fits i j
    change (basis i j).natAbs < 2 ^ 16 at h
    have hc : ((basis i j).natAbs : Int) ≤ (2 : Int) ^ 16 := by
      exact_mod_cast le_of_lt h
    simpa only [Int.natCast_natAbs] using hc
  have gram : ∀ i j : Fin k,
      |∑ a : Fin n, basis (rows i) a * basis (rows j) a| ≤ (2 : Int) ^ 35 := by
    intro i j
    calc
      |∑ a : Fin n, basis (rows i) a * basis (rows j) a|
          ≤ ∑ a : Fin n, |basis (rows i) a * basis (rows j) a| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin n, (2 : Int) ^ 32 := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul]
        have h := mul_le_mul (entries (rows i) a) (entries (rows j) a)
          (abs_nonneg _) (by positivity)
        norm_num at h ⊢
        exact h
      _ = (n : Int) * (2 : Int) ^ 32 := by simp
      _ ≤ 8 * (2 : Int) ^ 32 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
      _ = (2 : Int) ^ 35 := by norm_num
  have hd := Matrix.det_le (abv := AbsoluteValue.abs) gram
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at hd
  calc
    _ ≤ k.factorial * ((2 : Int) ^ 35) ^ k := by simpa using hd
    _ ≤ (8 : Int) ^ k * ((2 : Int) ^ 35) ^ k :=
      mul_le_mul_of_nonneg_right (factorial_le_eight_pow k hk) (by positivity)
    _ = (2 : Int) ^ (38 * k) := by
      rw [← mul_pow]
      rw [pow_mul]
      norm_num

/-- Including the zero-th and final Gram determinants only makes this
upper bound more generous than the LLL potential needs. -/
theorem initial_gram_potential_bound {n : Nat} (hn : n ≤ 8)
    (determinants : Fin (n + 1) → Nat)
    (hd : ∀ i, determinants i ≤ 2 ^ (38 * i.val)) :
    (∏ i, determinants i) < 2 ^ 1400 := by
  have hs : (∑ i : Fin (n + 1), i.val) ≤ 36 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]
    have hm : (n + 1) * (n + 1 - 1) ≤ 72 := by
      simpa using Nat.mul_le_mul (Nat.succ_le_succ hn) hn
    omega
  have hp := Finset.prod_le_prod' (s := Finset.univ) (fun i _ => hd i)
  calc
    (∏ i, determinants i) ≤ ∏ i : Fin (n + 1), 2 ^ (38 * i.val) := hp
    _ = 2 ^ (38 * ∑ i : Fin (n + 1), i.val) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    _ ≤ 2 ^ 1368 := Nat.pow_le_pow_right (by decide) (by omega)
    _ < 2 ^ 1400 := Nat.pow_lt_pow_right (a := 2) (m := 1368) (n := 1400)
      (by decide) (by decide)

end HermiteSVP.RiscvCandidate
