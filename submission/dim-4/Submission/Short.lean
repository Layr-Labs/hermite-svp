import Challenge

namespace HermiteSVP.Short

/-- The Cramer vector `(det B, 0, ..., 0)`. -/
def cramerVec {k : Nat} (hk : 0 < k) (d : ℤ) : Vector k := fun i => if i = ⟨0, hk⟩ then d else 0

/-- The first basis column. -/
def colVec {k : Nat} (hk : 0 < k) (B : Basis k) : Vector k := fun i => B i ⟨0, hk⟩

theorem cramer_inLattice {k : Nat} (hk : 0 < k) (B : Basis k) :
    InLattice B (cramerVec hk B.det) := by
  refine ⟨fun j => B.adjugate j ⟨0, hk⟩, fun i => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate B) i) ⟨0, hk⟩
  rw [Matrix.mul_apply] at h
  rw [h]
  by_cases hi : i = ⟨0, hk⟩
  · simp [cramerVec, hi]
  · simp [cramerVec, hi]

theorem col_inLattice {k : Nat} (hk : 0 < k) (B : Basis k) :
    InLattice B (colVec hk B) := by
  refine ⟨fun j => if j = ⟨0, hk⟩ then 1 else 0, fun i => ?_⟩
  simp [colVec, mul_ite]

theorem cramer_norm {k : Nat} (hk : 0 < k) (d : ℤ) : squaredNorm (cramerVec hk d) = d ^ 2 := by
  unfold squaredNorm cramerVec
  rw [Finset.sum_eq_single ⟨0, hk⟩]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem root_pow {k : ℕ} (hk : 1 ≤ k) (x : ℝ) (hx : 0 ≤ x) :
    (x ^ ((k : ℝ)⁻¹)) ^ k = x :=
  Real.rpow_inv_natCast_pow hx (by omega)

/-- The Cramer vector is short for determinants up to `2^18`. -/
theorem root_bound {k : ℕ} (hk : 1 ≤ k) (hk4 : k ≤ 4) (x : ℝ) (hx1 : 1 ≤ x) (hx : x ≤ 2 ^ 18) :
    x ≤ 11586 * x ^ ((k : ℝ)⁻¹) := by
  set r := x ^ ((k : ℝ)⁻¹) with hr
  have hrk : r ^ k = x := root_pow hk x (by linarith)
  have hr1 : 1 ≤ r := Real.one_le_rpow hx1 (by positivity)
  have hr0 : 0 ≤ r := by linarith
  rw [← hrk]
  rw [← hrk] at hx
  interval_cases k
  · simp only [pow_one]; nlinarith
  · have h512 : r ≤ 512 := by
      by_contra h
      push Not at h
      have : (512 : ℝ) ^ 2 < r ^ 2 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
      norm_num at this hx
      linarith
    nlinarith
  · have h64 : r ≤ 64 := by
      by_contra h
      push Not at h
      have : (64 : ℝ) ^ 3 < r ^ 3 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
      norm_num at this hx
      linarith
    have : r ^ 2 ≤ 4096 := by nlinarith
    nlinarith
  · have h3 : r ^ 3 ≤ 11586 := by
      by_contra h
      push Not at h
      have : (11586 : ℝ) ^ 4 < (r ^ 3) ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
      have e : (r ^ 3) ^ 4 = (r ^ 4) ^ 3 := by ring
      have : ((2 : ℝ) ^ 18) ^ 3 < (r ^ 4) ^ 3 ∨ True := Or.inr trivial
      have hle : (r ^ 4) ^ 3 ≤ ((2 : ℝ) ^ 18) ^ 3 := pow_le_pow_left₀ (by positivity) hx 3
      rw [e] at *
      norm_num at *
      linarith
    nlinarith

theorem col_root_bound {k : ℕ} (hk : 1 ≤ k) (hk4 : k ≤ 4) (x : ℝ) (hx18 : 2 ^ 18 ≤ x) :
    (262142 : ℝ) ≤ 11586 * x ^ ((k : ℝ)⁻¹) := by
  have hxpos : 0 ≤ x := by linarith [show (0 : ℝ) < 2 ^ 18 by norm_num]
  set r := x ^ ((k : ℝ)⁻¹) with hr
  have hrk : r ^ k = x := root_pow hk x hxpos
  have hr0 : 0 ≤ r := Real.rpow_nonneg hxpos _
  have hr1 : 1 ≤ r := Real.one_le_rpow (by linarith [show (1 : ℝ) < 2 ^ 18 by norm_num]) (by positivity)
  rw [← hrk] at hx18
  interval_cases k
  · simp only [pow_one] at hx18; nlinarith
  · have : 512 ≤ r := by
      by_contra h
      push Not at h
      have : r ^ 2 < 512 ^ 2 := pow_lt_pow_left₀ h hr0 (by norm_num)
      norm_num at this hx18
      linarith
    nlinarith
  · have : 64 ≤ r := by
      by_contra h
      push Not at h
      have : r ^ 3 < 64 ^ 3 := pow_lt_pow_left₀ h hr0 (by norm_num)
      norm_num at this hx18
      linarith
    nlinarith
  · by_contra h
    push Not at h
    have h' : r < 262142 / 11586 := by linarith
    have : r ^ 4 < (262142 / 11586) ^ 4 := pow_lt_pow_left₀ h' hr0 (by norm_num)
    norm_num at this hx18
    linarith

theorem cramer_short {k : Nat} (hk : 0 < k) (hk4 : k ≤ 4) (B : Basis k) (hd : B.det ≠ 0)
    (hlo : -2 ^ 18 ≤ B.det) (hhi : B.det ≤ 2 ^ 18) :
    HermiteShortVector 11586 1 B (cramerVec hk B.det) := by
  refine ⟨?_, cramer_inLattice hk B, ?_⟩
  · intro h
    have := congrFun h ⟨0, hk⟩
    simp [cramerVec] at this
    exact hd this
  · unfold HermiteLengthBound
    rw [cramer_norm, Int.cast_pow, Real.sqrt_sq_eq_abs]
    have h1 : (1 : ℝ) ≤ |(B.det : ℝ)| := by
      have : 1 ≤ B.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hd)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast this
    have h2 : |(B.det : ℝ)| ≤ 2 ^ 18 := by
      rw [← Int.cast_abs]
      have : |B.det| ≤ 2 ^ 18 := abs_le.mpr ⟨hlo, hhi⟩
      exact_mod_cast this
    have := root_bound (k := k) hk hk4 _ h1 h2
    simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using this

theorem col_short {k : Nat} (hk : 0 < k) (hk4 : k ≤ 4) (B : Basis k)
    (hd : B.det ≠ 0) (hent : ∀ i j, |B i j| ≤ 131071) (hbig : 2 ^ 18 ≤ |B.det|) :
    HermiteShortVector 11586 1 B (colVec hk B) := by
  refine ⟨?_, col_inLattice hk B, ?_⟩
  · intro hzero
    exact hd (Matrix.det_eq_zero_of_column_eq_zero ⟨0, hk⟩ (fun i => congrFun hzero i))
  · have entry (i : Fin k) : (colVec hk B i) ^ 2 ≤ (131071 : ℤ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hent i _) _
    have hnorm : squaredNorm (colVec hk B) ≤ 4 * 131071 ^ 2 := by
      calc squaredNorm (colVec hk B) ≤ ∑ _ : Fin k, (131071 : ℤ) ^ 2 :=
            Finset.sum_le_sum fun i _ => entry i
        _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have h : (k : ℤ) ≤ 4 := by exact_mod_cast hk4
          nlinarith
    have length : Real.sqrt (squaredNorm (colVec hk B) : ℝ) ≤ 262142 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have : (squaredNorm (colVec hk B) : ℝ) ≤ 4 * 131071 ^ 2 := by exact_mod_cast hnorm
      linarith
    unfold HermiteLengthBound
    refine length.trans ?_
    have hx18 : (2 : ℝ) ^ 18 ≤ |(B.det : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast hbig
    have := col_root_bound (k := k) hk hk4 _ hx18
    simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using this

end HermiteSVP.Short
