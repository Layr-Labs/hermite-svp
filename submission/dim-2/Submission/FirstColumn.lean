import Challenge

namespace HermiteSVP.RiscvChallenge

abbrev small (z : Int) := (BitVec.ofInt 64 z + 131072#64) >>> 18 = 0#64

theorem small_iff (z : Int) (h : |z| ≤ 34359738368) :
    small z ↔ -131072 ≤ z ∧ z < 131072 := by
  have hb := abs_le.mp h
  unfold small
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_add, BitVec.toNat_ofInt]
  norm_num
  omega

theorem entries2 (B : Basis 2) (input : RiscvDimensionInput 2 B) (i j : Fin 2) :
    |B i j| ≤ 131072 := by
  have h := input.2 i j
  change (B i j).natAbs < 131072 at h
  rw [← Int.natCast_natAbs]; omega

theorem detFits (B : Basis 2) (input : RiscvDimensionInput 2 B) :
    |B.det| ≤ 34359738368 := by
  rw [Matrix.det_fin_two]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have prod (a b c d : Fin 2) : |B a b| * |B c d| ≤ 131072 * 131072 :=
    mul_le_mul (entries2 B input a b) (entries2 B input c d) (abs_nonneg _) (by decide)
  exact add_le_add (prod _ _ _ _) (prod _ _ _ _)

def result2 (B : Basis 2) : Vector 2 :=
  if small B.det then ![B.det, 0] else fun i => B i 0

theorem result2_short (B : Basis 2) (input : RiscvDimensionInput 2 B) :
    HermiteShortVector 512 1 B (result2 B) := by
  have hd := input.1
  have test := small_iff B.det (detFits B input)
  have cert (v : Vector 2) (h : squaredNorm v ≤ 512^2 * |B.det|) :
      HermiteLengthBound 512 1 B v := by
    unfold HermiteLengthBound
    norm_num only [Nat.cast_ofNat, div_one, ← Real.sqrt_eq_rpow, one_div]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    exact_mod_cast h
  unfold result2
  split
  next e =>
    refine ⟨fun h => hd (congrFun h 0), ?_, cert _ ?_⟩
    · refine ⟨![B 1 1, -B 1 0], ?_⟩
      intro i
      fin_cases i <;> simp [Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
    · simp [squaredNorm, Fin.sum_univ_two]
      have he := test.mp e
      have ha : |B.det| ≤ 131072 := abs_le.mpr (by omega)
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _)
  next e =>
    refine ⟨fun h => hd (Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => congrFun h i)), ?_, cert _ ?_⟩
    · refine ⟨![1, 0], ?_⟩
      intro i
      simp [Fin.sum_univ_two]
    · have he := mt test.mpr e
      have ha : 131072 ≤ |B.det| := by
        rcases le_total 0 B.det with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_nonpos h]; omega
      have bound (i : Fin 2) : B i 0 ^ 2 ≤ 131072 ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (entries2 B input i 0) _
      simp only [squaredNorm, Fin.sum_univ_two]
      have := bound 0
      have := bound 1
      omega

theorem one_short (B : Basis 1) (hd : B.det ≠ 0) :
    HermiteShortVector 512 1 B (fun i => B i 0) := by
  refine ⟨fun h => hd (Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => congrFun h i)), ?_, ?_⟩
  · exact ⟨fun _ => 1, by intro i; simp⟩
  · simp [HermiteLengthBound, squaredNorm, Real.sqrt_sq_eq_abs]
    nlinarith [abs_nonneg (B 0 0 : ℝ)]

end HermiteSVP.RiscvChallenge
