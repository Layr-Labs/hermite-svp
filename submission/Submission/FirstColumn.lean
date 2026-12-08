import Challenge
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace HermiteSVP.RiscvChallenge

private abbrev M : Int := 4294967295
private abbrev den : Int := 2097152
private abbrev num : Int := 9007199252512769  -- M * den - 131071

/-- Bernoulli's inequality bounds the cost of shrinking the multiplier when
the determinant supplies a factor of at least two. -/
private theorem powerSlack (m : Nat) (hm : m ≤ 32) : (den * M) ^ m ≤ 2 * num ^ m := by
  cases m with
  | zero => norm_num
  | succ m =>
    let base : Int := den * M
    have bernoulli := pow_add_mul_le_add_pow (a := base) (b := (-131071 : Int))
      (by norm_num [base, den, M]) (by norm_num [base, den, M]) (m + 1)
    have size : ((m + 1 : Nat) : Int) * 262142 ≤ base := by dsimp [base, den, M]; omega
    have adjusted : base + (-131071 : Int) = num := by norm_num [base, den, M, num]
    rw [adjusted, Nat.add_sub_cancel, pow_succ base] at bernoulli
    have h := mul_le_mul_of_nonneg_right size (pow_nonneg (show 0 ≤ base by norm_num [base, den, M]) m)
    change base ^ (m + 1) ≤ 2 * num ^ (m + 1)
    rw [pow_succ base]
    linarith only [bernoulli, h]

/-- If a first-column entry is below the maximum, its squared magnitude drops
by at least `2*M - 1`. If all entries attain the maximum, `M` divides the
nonzero determinant. Both cases give the multiplier `M - 131071/2097152`. -/
theorem firstColumn_short {n : Nat} (hn : 0 < n) (hmax : n ≤ 16) (basis : Basis n)
    (input : RiscvDimensionInput basis) :
    ScaledShortVector 9007199252512769 2097152 basis (fun i => basis i ⟨0, hn⟩) := by
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  change ScaledShortVector 9007199252512769 2097152 basis column
  obtain ⟨hdet, hentries⟩ := input
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [column, mul_ite]
  · have habs (i : Fin n) : |column i| ≤ M := by
      have h := hentries i first
      change (column i).natAbs < 4294967296 at h
      change |column i| ≤ (4294967295 : Int)
      rw [← Int.natCast_natAbs]
      exact_mod_cast (show (column i).natAbs ≤ 4294967295 from Nat.le_of_lt_succ h)
    have hentry (i : Fin n) : column i ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (habs i) _
    have hpositive : 0 ≤ squaredNorm column := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    change den ^ (2 * n) * squaredNorm column ^ n ≤ num ^ (2 * n) * (n : Int) ^ n * basis.det ^ 2
    by_cases hall : ∀ i, |column i| = M
    · have hdvd : M ∣ basis.det := by
        rw [Matrix.det_eq_sum_mul_adjugate_col basis first]
        apply Finset.dvd_sum
        intro i _
        apply dvd_mul_of_dvd_left
        change M ∣ column i
        rw [← Int.dvd_natAbs, Int.natCast_natAbs, hall]
      have hdetAbs := Int.natAbs_le_of_dvd_ne_zero hdvd hdet
      have hdetTwo : (2 : Int) ≤ |basis.det| := by
        rw [← Int.natCast_natAbs]; dsimp [M] at hdetAbs; omega
      have hdetSq : 2 ≤ basis.det ^ 2 := by
        rw [← sq_abs]; nlinarith [sq_nonneg (|basis.det| - 2)]
      have hnorm : squaredNorm column ≤ M ^ 2 * n := by
        calc
          squaredNorm column ≤ ∑ _ : Fin n, M ^ 2 := Finset.sum_le_sum (fun i _ => hentry i)
          _ = _ := by simp [mul_comm]
      calc
        _ ≤ den ^ (2 * n) * (M ^ 2 * (n : Int)) ^ n := by gcongr
        _ = (den * M) ^ (2 * n) * (n : Int) ^ n := by rw [mul_pow (M ^ 2), mul_pow den, pow_mul M, mul_assoc]
        _ ≤ (2 * num ^ (2 * n)) * (n : Int) ^ n := by
          exact mul_le_mul_of_nonneg_right (powerSlack _ (by omega)) (by positivity)
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hdetSq (show 0 ≤ num ^ (2*n) * (n:Int)^n by positivity)]
    · push Not at hall
      obtain ⟨row, hrow⟩ := hall
      have hsmall : |column row| ≤ M - 1 := by have := habs row; omega
      have hsq : column row ^ 2 ≤ (M - 1) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsmall _
      have hnorm : squaredNorm column ≤ M ^ 2 * n - (2 * M - 1) := by
        calc
          squaredNorm column ≤ ∑ i : Fin n, (M ^ 2 - if i = row then 2 * M - 1 else 0) := by
            apply Finset.sum_le_sum
            intro i _
            by_cases hi : i = row
            · subst i; simpa [M] using hsq
            · simpa [hi] using hentry i
          _ = _ := by simp [Finset.sum_sub_distrib, mul_comm]
      have hscaled : den ^ 2 * squaredNorm column ≤ num ^ 2 * n := by
        norm_num [M, den, num] at hnorm ⊢; omega
      have hdetSq : 1 ≤ basis.det ^ 2 := by have := sq_pos_of_ne_zero hdet; omega
      calc
        _ = (den ^ 2 * squaredNorm column) ^ n := by rw [mul_pow, pow_mul den]
        _ ≤ (num ^ 2 * (n : Int)) ^ n := pow_le_pow_left₀ (by positivity) hscaled _
        _ = num ^ (2 * n) * (n : Int) ^ n := by rw [mul_pow, pow_mul num]
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hdetSq

end HermiteSVP.RiscvChallenge
