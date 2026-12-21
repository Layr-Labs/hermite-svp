import Submission.LLLSpec

namespace HermiteSVP.Dim4

/-!
# Exact 4D SVP Enumeration Optimality and Hermite's Constant for `k = 1..4`
-/

/-! ## General Vector Helpers -/

theorem rowPadded_four (B : Mat4) : RowPadded 4 B :=
  fun _ _ _ hr => by omega

theorem dot4_comm (u v : Vec4) : dot4 u v = dot4 v u := by
  unfold dot4; ring

theorem dot4_scale_left (s : Int) (u v : Vec4) :
    dot4 (fun r => s * u r) v = s * dot4 u v := by
  unfold dot4; ring

theorem dot4_sub_left (u v w : Vec4) (q : Int) :
    dot4 (fun r => u r - q * v r) w = dot4 u w - q * dot4 v w := by
  unfold dot4; ring

theorem barU1_sub_col0 (u v w : Vec4) (s q : Int) :
    normSq4 u * dot4 (fun r => s * w r - q * u r) v -
      dot4 (fun r => s * w r - q * u r) u * dot4 v u =
    s * (normSq4 u * dot4 w v - dot4 w u * dot4 v u) := by
  unfold normSq4 dot4; ring

theorem barU1_diag_eq_projSq (B : Mat4) :
    barU1 B 2 2 = normSq4 (B 0) * normSq4 (B 2) - dot4 (B 2) (B 0) ^ 2 := by
  unfold barU1 gram normSq4; ring

private theorem mulVec_eq_zero_of_det_ne_zero {n : Nat} {V : Matrix (Fin n) (Fin n) Int}
    (hVne : V.det ≠ 0) {w : Fin n → Int} (hVw : V.mulVec w = 0) : w = 0 := by
  ext i
  have h1 := congrFun (congrArg V.adjugate.mulVec hVw) i
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h1
  rcases (by simpa using h1 : V.det = 0 ∨ w i = 0) with h | h
  · exact absurd h hVne
  · exact h

theorem projSq_add_mul (u w : Vec4) (q : Int) :
    normSq4 u * normSq4 (fun r => q * u r + w r) - dot4 (fun r => q * u r + w r) u ^ 2 =
      normSq4 u * normSq4 w - dot4 w u ^ 2 := by
  unfold normSq4 dot4; ring

theorem barU1_sub_col1 (u v w : Vec4) (q : Int) :
    normSq4 u * dot4 (fun r => w r - q * v r) v -
      dot4 (fun r => w r - q * v r) u * dot4 v u =
    (normSq4 u * dot4 w v - dot4 w u * dot4 v u) -
      q * (normSq4 u * normSq4 v - dot4 v u ^ 2) := by
  unfold normSq4 dot4; ring

theorem normSq4_eq_zero_iff (v : Vec4) : normSq4 v = 0 ↔ v = 0 := by
  constructor
  · intro h; ext r
    unfold normSq4 dot4 at h
    have h0 : 0 ≤ v 0 ^ 2 := sq_nonneg _; have h1 : 0 ≤ v 1 ^ 2 := sq_nonneg _
    have h2 : 0 ≤ v 2 ^ 2 := sq_nonneg _; have h3 : 0 ≤ v 3 ^ 2 := sq_nonneg _
    fin_cases r <;> dsimp <;> nlinarith
  · rintro rfl; unfold normSq4 dot4; simp

theorem normSq4_orth_proj (u w : Vec4) :
    normSq4 (fun r => normSq4 u * w r - dot4 w u * u r) =
      normSq4 u * (normSq4 u * normSq4 w - dot4 w u ^ 2) := by
  unfold normSq4 dot4; ring

theorem normSq4R_linComb4 (u0 u1 u2 u3 : Vec4R) (a0 a1 a2 a3 : ℝ)
    (h10 : dot4R u1 u0 = 0) (h20 : dot4R u2 u0 = 0) (h30 : dot4R u3 u0 = 0)
    (h21 : dot4R u2 u1 = 0) (h31 : dot4R u3 u1 = 0) (h32 : dot4R u3 u2 = 0) :
    normSq4R (fun r => a0 * u0 r + a1 * u1 r + a2 * u2 r + a3 * u3 r) =
      a0 ^ 2 * normSq4R u0 + a1 ^ 2 * normSq4R u1 + a2 ^ 2 * normSq4R u2 + a3 ^ 2 * normSq4R u3 := by
  have heq : normSq4R (fun r => a0 * u0 r + a1 * u1 r + a2 * u2 r + a3 * u3 r) =
      a0 ^ 2 * normSq4R u0 + a1 ^ 2 * normSq4R u1 + a2 ^ 2 * normSq4R u2 + a3 ^ 2 * normSq4R u3 +
      2 * a0 * a1 * dot4R u1 u0 + 2 * a0 * a2 * dot4R u2 u0 + 2 * a0 * a3 * dot4R u3 u0 +
      2 * a1 * a2 * dot4R u2 u1 + 2 * a1 * a3 * dot4R u3 u1 + 2 * a2 * a3 * dot4R u3 u2 := by
    unfold normSq4R dot4R; ring
  rw [heq, h10, h20, h30, h21, h31, h32]; ring

theorem normSq4R_linComb3 (u0 u1 u2 : Vec4R) (a0 a1 a2 : ℝ)
    (h10 : dot4R u1 u0 = 0) (h20 : dot4R u2 u0 = 0) (h21 : dot4R u2 u1 = 0) :
    normSq4R (fun r => a0 * u0 r + a1 * u1 r + a2 * u2 r) =
      a0 ^ 2 * normSq4R u0 + a1 ^ 2 * normSq4R u1 + a2 ^ 2 * normSq4R u2 := by
  have h := normSq4R_linComb4 u0 u1 u2 0 a0 a1 a2 0 h10 h20
    (by unfold dot4R; simp) h21 (by unfold dot4R; simp) (by unfold dot4R; simp)
  simpa [normSq4R, dot4R] using h

theorem normSq4R_linComb2 (u0 u1 : Vec4R) (a0 a1 : ℝ) (h10 : dot4R u1 u0 = 0) :
    normSq4R (fun r => a0 * u0 r + a1 * u1 r) = a0 ^ 2 * normSq4R u0 + a1 ^ 2 * normSq4R u1 := by
  have h := normSq4R_linComb3 u0 u1 0 a0 a1 0 h10 (by unfold dot4R; simp) (by unfold dot4R; simp)
  simpa [normSq4R, dot4R] using h

/-! ## Part 1: 147-Candidate SVP Enumeration Optimality -/

def linComb4 (B : Mat4) (c : Fin 4 → Int) : Vec4 :=
  fun r => c 0 * B 0 r + c 1 * B 1 r + c 2 * B 2 r + c 3 * B 3 r

def extractVec {k : Nat} (hk : k ≤ 4) (v : Vec4) : Vector k :=
  fun i => v ⟨i.val, by omega⟩

def svpCand (B : Mat4) (z1 z2 z3 : Int) : Vec4 :=
  let w : Vec4 := fun r => z1 * B 1 r + z2 * B 2 r + z3 * B 3 r
  let z0 : Int := -roundDiv (dot4 w (B 0)) (normSq4 (B 0))
  fun r => w r + z0 * B 0 r

theorem normSq4_extractVec {k : Nat} (hk : k ≤ 4) (v : Vec4)
    (hpad : ∀ r : Fin 4, k ≤ r.val → v r = 0) :
    squaredNorm (extractVec hk v) = normSq4 v := by
  unfold squaredNorm extractVec normSq4 dot4
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  · simp [hpad 0 (by decide), hpad 1 (by decide), hpad 2 (by decide), hpad 3 (by decide)]
  · simp [Fin.sum_univ_one, hpad 1 (by decide), hpad 2 (by decide), hpad 3 (by decide)]; ring
  · simp [Fin.sum_univ_two, hpad 2 (by decide), hpad 3 (by decide)]; ring
  · simp [Fin.sum_univ_three, hpad 3 (by decide)]; ring
  · simp [Fin.sum_univ_four]; ring

theorem linComb4_padded {k : Nat} (B : Mat4) (hpad : RowPadded k B) (c : Fin 4 → Int)
    (hc : ∀ j : Fin 4, k ≤ j.val → c j = 0) (r : Fin 4) (hr : k ≤ r.val) :
    linComb4 B c r = 0 := by
  unfold linComb4
  have h0 : c 0 * B 0 r = 0 := by
    by_cases h : 0 < k
    · rw [hpad 0 r h hr]; ring
    · rw [hc 0 (by omega)]; ring
  have h1 : c 1 * B 1 r = 0 := by
    by_cases h : 1 < k
    · rw [hpad 1 r h hr]; ring
    · rw [hc 1 (by omega)]; ring
  have h2 : c 2 * B 2 r = 0 := by
    by_cases h : 2 < k
    · rw [hpad 2 r h hr]; ring
    · rw [hc 2 (by omega)]; ring
  have h3 : c 3 * B 3 r = 0 := by
    by_cases h : 3 < k
    · rw [hpad 3 r h hr]; ring
    · rw [hc 3 (by omega)]; ring
  linarith

theorem linComb4_inLattice {k : Nat} (hk : k ≤ 4) (basis : Basis k) (B : Mat4)
    (hlat : ColumnsInLattice hk basis B) (c : Fin 4 → Int)
    (hc : ∀ j : Fin 4, k ≤ j.val → c j = 0) :
    InLattice basis (extractVec hk (linComb4 B c)) := by
  have hcol : ∀ j : Fin k, ∃ coeff : Vector k,
      ∀ i : Fin k, B ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ = ∑ l, basis i l * coeff l :=
    fun j => hlat j
  choose coeff hcoeff using hcol
  refine ⟨fun l => ∑ j : Fin k, c ⟨j.val, by omega⟩ * coeff j l, fun i => ?_⟩
  have hsum : (∑ l : Fin k, basis i l * ∑ j : Fin k, c ⟨j.val, by omega⟩ * coeff j l) =
      ∑ j : Fin k, c ⟨j.val, by omega⟩ * B ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ := by
    trans (∑ j : Fin k, c ⟨j.val, by omega⟩ * ∑ l : Fin k, basis i l * coeff j l)
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    · refine Finset.sum_congr rfl fun j _ => by rw [← hcoeff j i]
  rw [hsum]
  unfold extractVec linComb4
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  · exact Fin.elim0 i
  · simp [hc 1 (by decide), hc 2 (by decide), hc 3 (by decide)]
  · simp [Fin.sum_univ_two, hc 2 (by decide), hc 3 (by decide)]
  · simp [Fin.sum_univ_three, hc 3 (by decide)]
  · simp [Fin.sum_univ_four]

theorem svpCand_min_z0 (B : Mat4) (hd0 : 0 < normSq4 (B 0)) (z1 z2 z3 z : Int) :
    normSq4 (svpCand B z1 z2 z3) ≤
      normSq4 (fun r => z1 * B 1 r + z2 * B 2 r + z3 * B 3 r + z * B 0 r) := by
  set w : Vec4 := fun r => z1 * B 1 r + z2 * B 2 r + z3 * B 3 r
  set q : Int := roundDiv (dot4 w (B 0)) (normSq4 (B 0))
  set z0 : Int := -q
  have hspec := roundDiv_spec (a := dot4 w (B 0)) hd0
  set A : Int := normSq4 (B 0)
  set R : Int := dot4 w (B 0) + z0 * A
  have hR : |2 * R| ≤ A := by
    have : R = dot4 w (B 0) - q * A := by simp [R, z0, A]; ring
    rw [this]; exact hspec
  have hdiff : normSq4 (fun r => w r + z * B 0 r) - normSq4 (svpCand B z1 z2 z3) =
      (z - z0) ^ 2 * A + 2 * (z - z0) * R := by
    change normSq4 (fun r => w r + z * B 0 r) - normSq4 (fun r => w r + z0 * B 0 r) = _
    dsimp only [A, R]
    unfold normSq4 dot4; ring
  set d : Int := z - z0
  have hle : -(d ^ 2 * A) ≤ 2 * d * R := by
    have h1 : |2 * d * R| ≤ |d| * A := by
      have : |2 * d * R| = |d| * |2 * R| := by rw [← abs_mul]; congr 1; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hR (abs_nonneg d)
    have h2 : |d| ≤ d ^ 2 := by
      rw [← sq_abs d]
      have hd0 : 0 ≤ |d| := abs_nonneg d
      rcases eq_or_lt_of_le hd0 with h0 | hpos
      · rw [← h0]; simp
      · nlinarith
    have h3 : |d| * A ≤ d ^ 2 * A := mul_le_mul_of_nonneg_right h2 (le_of_lt hd0)
    have h4 : |2 * d * R| ≤ d ^ 2 * A := le_trans h1 h3
    exact (abs_le.mp h4).1
  linarith

theorem linComb4_neg (B : Mat4) (c : Fin 4 → Int) :
    linComb4 B (fun j => -c j) = fun r => -linComb4 B c r := by
  ext r; unfold linComb4; ring

theorem normSq4_neg (v : Vec4) : normSq4 (fun r => -v r) = normSq4 v := by
  unfold normSq4 dot4; ring

private theorem svp_bounds_k2 (B : Mat4) (hpad : RowPadded 2 B)
    (hdet : (extractBasis (by decide : 2 ≤ 4) B).det ≠ 0) (hlll : IsLLLPrefix 2 B)
    (c : Fin 4 → Int) (hc : ∀ j : Fin 4, 2 ≤ j.val → c j = 0)
    (hlt : normSq4 (linComb4 B c) < normSq4 (B 0)) :
    c 3 = 0 ∧ c 2 = 0 ∧ -3 ≤ c 1 ∧ c 1 ≤ 3 := by
  have hd := barD_pos (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) B hpad hdet
  have hd1 : 0 < barD1 B := hd 1 (by decide)
  have hd2 : 0 < barD2 B := hd 2 (by decide)
  have hd1R : (barD1 B : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
  have h10 := dot_bstar1_bstar0 B hd1R
  have hn0 := bstar0_normSq B
  have hn1 := bstar1_normSq B hd1R
  have hlov1 : barD1 B ^ 2 ≤ 2 * (1 * barD2 B) := by
    simpa [barD] using lll_lovasz_half (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) B hpad hdet hlll 1 (by decide) (by decide)
  have hc2 : c 2 = 0 := hc 2 (by decide)
  have hc3 : c 3 = 0 := hc 3 (by decide)
  set y0 : ℝ := (c 0 : ℝ) + (c 1 : ℝ) * ((barNu B 1 0 : ℝ) / (barD1 B : ℝ))
  have hv : toVec4R (linComb4 B c) = fun r => y0 * bstar0 B r + (c 1 : ℝ) * bstar1 B r := by
    ext r; simp only [toVec4R, linComb4, hc2, hc3, Int.cast_add, Int.cast_mul, Int.cast_zero,
      zero_mul, add_zero, y0, bstar0, bstar1]; ring
  have hltR : (normSq4 (linComb4 B c) : ℝ) < (barD1 B : ℝ) := by exact_mod_cast hlt
  rw [normSq4_cast, hv, normSq4R_linComb2 _ _ _ _ h10, hn0, hn1] at hltR
  have h1p : (0 : ℝ) < barD1 B := by exact_mod_cast hd1
  have hlov1R : (barD1 B : ℝ) ^ 2 ≤ 2 * (barD2 B : ℝ) := by exact_mod_cast (by linarith : barD1 B ^ 2 ≤ 2 * barD2 B)
  have hb1 : (barD1 B : ℝ) / 2 ≤ (barD2 B : ℝ) / (barD1 B : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) h1p]; linarith
  have hnn0 : 0 ≤ y0 ^ 2 * (barD1 B : ℝ) := mul_nonneg (sq_nonneg _) (le_of_lt h1p)
  have hc1_sq : (c 1 : ℝ) ^ 2 < 2 := by nlinarith [sq_nonneg (c 1 : ℝ)]
  have hc1_int : c 1 ^ 2 < 2 := by exact_mod_cast hc1_sq
  exact ⟨hc3, hc2, by nlinarith, by nlinarith⟩

private theorem svp_bounds_k3 (B : Mat4) (hpad : RowPadded 3 B)
    (hdet : (extractBasis (by decide : 3 ≤ 4) B).det ≠ 0) (hlll : IsLLLPrefix 3 B)
    (c : Fin 4 → Int) (hc : ∀ j : Fin 4, 3 ≤ j.val → c j = 0)
    (hlt : normSq4 (linComb4 B c) < normSq4 (B 0)) :
    c 3 = 0 ∧ -3 ≤ c 2 ∧ c 2 ≤ 3 ∧ -3 ≤ c 1 ∧ c 1 ≤ 3 := by
  have hd := barD_pos (by decide : 1 ≤ 3) (by decide : 3 ≤ 4) B hpad hdet
  have hd1 : 0 < barD1 B := hd 1 (by decide)
  have hd2 : 0 < barD2 B := hd 2 (by decide)
  have hd3 : 0 < barD3 B := hd 3 (by decide)
  have hd1R : (barD1 B : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
  have hd2R : (barD2 B : ℝ) ≠ 0 := by exact_mod_cast hd2.ne'
  have h10 := dot_bstar1_bstar0 B hd1R
  have h20 := dot_bstar2_bstar0 B hd1R hd2R
  have h21 := dot_bstar2_bstar1 B hd1R hd2R
  have hn0 := bstar0_normSq B
  have hn1 := bstar1_normSq B hd1R
  have hn2 := bstar2_normSq B hd1R hd2R
  have hlov1 : barD1 B ^ 2 ≤ 2 * (1 * barD2 B) := by
    simpa [barD] using lll_lovasz_half (by decide : 1 ≤ 3) (by decide : 3 ≤ 4) B hpad hdet hlll 1 (by decide) (by decide)
  have hlov2 : barD2 B ^ 2 ≤ 2 * (barD1 B * barD3 B) := by
    simpa [barD] using lll_lovasz_half (by decide : 1 ≤ 3) (by decide : 3 ≤ 4) B hpad hdet hlll 2 (by decide) (by decide)
  have hsr21 : |2 * barNu B 2 1| ≤ barD2 B := hlll.1 2 1 (by decide) (by decide)
  have hc3 : c 3 = 0 := hc 3 (by decide)
  set y1 : ℝ := (c 1 : ℝ) + (c 2 : ℝ) * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ))
  set y0 : ℝ := (c 0 : ℝ) + (c 1 : ℝ) * ((barNu B 1 0 : ℝ) / (barD1 B : ℝ)) +
    (c 2 : ℝ) * ((barNu B 2 0 : ℝ) / (barD1 B : ℝ))
  have hv : toVec4R (linComb4 B c) = fun r => y0 * bstar0 B r + y1 * bstar1 B r + (c 2 : ℝ) * bstar2 B r := by
    ext r; simp only [toVec4R, linComb4, hc3, Int.cast_add, Int.cast_mul, Int.cast_zero,
      zero_mul, add_zero, y0, y1, bstar0, bstar1, bstar2]; ring
  have hltR : (normSq4 (linComb4 B c) : ℝ) < (barD1 B : ℝ) := by exact_mod_cast hlt
  rw [normSq4_cast, hv, normSq4R_linComb3 _ _ _ _ _ _ h10 h20 h21, hn0, hn1, hn2] at hltR
  have h1p : (0 : ℝ) < barD1 B := by exact_mod_cast hd1
  have h2p : (0 : ℝ) < barD2 B := by exact_mod_cast hd2
  have h3p : (0 : ℝ) < barD3 B := by exact_mod_cast hd3
  have hlov1R : (barD1 B : ℝ) ^ 2 ≤ 2 * (barD2 B : ℝ) := by exact_mod_cast (by linarith : barD1 B ^ 2 ≤ 2 * barD2 B)
  have hlov2R : (barD2 B : ℝ) ^ 2 ≤ 2 * ((barD1 B : ℝ) * (barD3 B : ℝ)) := by exact_mod_cast hlov2
  have hb1 : (barD1 B : ℝ) / 2 ≤ (barD2 B : ℝ) / (barD1 B : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) h1p]; linarith
  have hb2 : (barD1 B : ℝ) / 4 ≤ (barD3 B : ℝ) / (barD2 B : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) h2p]
    have : (barD1 B : ℝ) ^ 2 * (barD2 B : ℝ) ≤ 2 * (barD2 B : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hnn0 : 0 ≤ y0 ^ 2 * (barD1 B : ℝ) := mul_nonneg (sq_nonneg _) (le_of_lt h1p)
  have hnn1 : 0 ≤ y1 ^ 2 * ((barD2 B : ℝ) / (barD1 B : ℝ)) := mul_nonneg (sq_nonneg _) (by positivity)
  have hnn2 : 0 ≤ (c 2 : ℝ) ^ 2 * ((barD3 B : ℝ) / (barD2 B : ℝ)) := mul_nonneg (sq_nonneg _) (by positivity)
  have hc2_sq : (c 2 : ℝ) ^ 2 < 4 := by nlinarith only [hltR, hb2, hnn0, hnn1, h1p, sq_nonneg (c 2 : ℝ)]
  have hc2_int : c 2 ^ 2 < 4 := by exact_mod_cast hc2_sq
  have hc2_abs : |c 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hc2_int]
  have hy1_sq : y1 ^ 2 < 2 := by nlinarith only [hltR, hb1, hnn0, hnn2, h1p, sq_nonneg y1]
  have hy1_abs : |y1| < 3 / 2 := by rw [abs_lt]; constructor <;> nlinarith only [hy1_sq]
  have hmu21 : |(barNu B 2 1 : ℝ) / (barD2 B : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos h2p, div_le_iff₀ h2p]
    have : |2 * (barNu B 2 1 : ℝ)| ≤ (barD2 B : ℝ) := by exact_mod_cast hsr21
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)] at this; linarith
  have hc1_absR : |(c 1 : ℝ)| < 2 := by
    have h1 : (c 1 : ℝ) = y1 - (c 2 : ℝ) * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) := by simp [y1]
    have h2 : |(c 2 : ℝ)| ≤ 1 := by exact_mod_cast hc2_abs
    have h3 : |(c 2 : ℝ) * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ))| ≤ 1 / 2 := by
      rw [abs_mul]; nlinarith only [h2, hmu21, abs_nonneg (c 2 : ℝ), abs_nonneg ((barNu B 2 1 : ℝ) / (barD2 B : ℝ))]
    rw [h1]
    have := abs_sub y1 ((c 2 : ℝ) * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)))
    linarith only [this, hy1_abs, h3]
  have hc1_int : |c 1| < 2 := by exact_mod_cast hc1_absR
  rw [abs_le] at hc2_abs; rw [abs_lt] at hc1_int
  exact ⟨hc3, by omega, by omega, by omega, by omega⟩

private theorem svp_bounds_k4 (B : Mat4) (hpad : RowPadded 4 B)
    (hdet : (extractBasis (le_refl 4) B).det ≠ 0) (hlll : IsLLLPrefix 4 B)
    (c : Fin 4 → Int) (hc3 : 0 ≤ c 3)
    (hlt : normSq4 (linComb4 B c) < normSq4 (B 0)) :
    c 3 ≤ 2 ∧ -3 ≤ c 2 ∧ c 2 ≤ 3 ∧ -3 ≤ c 1 ∧ c 1 ≤ 3 := by
  have hd := barD_pos (by decide : 1 ≤ 4) (le_refl 4) B hpad hdet
  have hd1 : 0 < barD1 B := hd 1 (by decide)
  have hd2 : 0 < barD2 B := hd 2 (by decide)
  have hd3 : 0 < barD3 B := hd 3 (by decide)
  have hd4 : 0 < gramDet4 B := hd 4 (by decide)
  have hd1R : (barD1 B : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
  have hd2R : (barD2 B : ℝ) ≠ 0 := by exact_mod_cast hd2.ne'
  have hd3R : (barD3 B : ℝ) ≠ 0 := by exact_mod_cast hd3.ne'
  have h10 := dot_bstar1_bstar0 B hd1R
  have h20 := dot_bstar2_bstar0 B hd1R hd2R
  have h21 := dot_bstar2_bstar1 B hd1R hd2R
  have h30 := dot_bstar3_bstar0 B hd1R hd2R hd3R
  have h31 := dot_bstar3_bstar1 B hd1R hd2R hd3R
  have h32 := dot_bstar3_bstar2 B hd1R hd2R hd3R
  have hn0 := bstar0_normSq B
  have hn1 := bstar1_normSq B hd1R
  have hn2 := bstar2_normSq B hd1R hd2R
  have hn3 := bstar3_normSq B hd1R hd2R hd3R
  have hlov1 : barD1 B ^ 2 ≤ 2 * (1 * barD2 B) := by
    simpa [barD] using lll_lovasz_half (by decide : 1 ≤ 4) (le_refl 4) B hpad hdet hlll 1 (by decide) (by decide)
  have hlov2 : barD2 B ^ 2 ≤ 2 * (barD1 B * barD3 B) := by
    simpa [barD] using lll_lovasz_half (by decide : 1 ≤ 4) (le_refl 4) B hpad hdet hlll 2 (by decide) (by decide)
  have hlov3 : barD3 B ^ 2 ≤ 2 * (barD2 B * gramDet4 B) := by
    simpa [barD] using lll_lovasz_half (by decide : 1 ≤ 4) (le_refl 4) B hpad hdet hlll 3 (by decide) (by decide)
  have hsr21 : |2 * barNu B 2 1| ≤ barD2 B := hlll.1 2 1 (by decide) (by decide)
  have hsr31 : |2 * barNu B 3 1| ≤ barD2 B := hlll.1 3 1 (by decide) (by decide)
  have hsr32 : |2 * barNu B 3 2| ≤ barD3 B := hlll.1 3 2 (by decide) (by decide)
  set y2 : ℝ := (c 2 : ℝ) + (c 3 : ℝ) * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ))
  set y1 : ℝ := (c 1 : ℝ) + (c 2 : ℝ) * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) +
    (c 3 : ℝ) * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ))
  set y0 : ℝ := (c 0 : ℝ) + (c 1 : ℝ) * ((barNu B 1 0 : ℝ) / (barD1 B : ℝ)) +
    (c 2 : ℝ) * ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)) +
    (c 3 : ℝ) * ((barNu B 3 0 : ℝ) / (barD1 B : ℝ))
  have hv : toVec4R (linComb4 B c) =
      fun r => y0 * bstar0 B r + y1 * bstar1 B r + y2 * bstar2 B r + (c 3 : ℝ) * bstar3 B r := by
    ext r; simp only [toVec4R, linComb4, Int.cast_add, Int.cast_mul,
      y0, y1, y2, bstar0, bstar1, bstar2, bstar3]; ring
  have hltR : (normSq4 (linComb4 B c) : ℝ) < (barD1 B : ℝ) := by exact_mod_cast hlt
  rw [normSq4_cast, hv, normSq4R_linComb4 _ _ _ _ _ _ _ _ h10 h20 h30 h21 h31 h32,
    hn0, hn1, hn2, hn3] at hltR
  have h1p : (0 : ℝ) < barD1 B := by exact_mod_cast hd1
  have h2p : (0 : ℝ) < barD2 B := by exact_mod_cast hd2
  have h3p : (0 : ℝ) < barD3 B := by exact_mod_cast hd3
  have h4p : (0 : ℝ) < gramDet4 B := by exact_mod_cast hd4
  have hlov1R : (barD1 B : ℝ) ^ 2 ≤ 2 * (barD2 B : ℝ) := by exact_mod_cast (by linarith : barD1 B ^ 2 ≤ 2 * barD2 B)
  have hlov2R : (barD2 B : ℝ) ^ 2 ≤ 2 * ((barD1 B : ℝ) * (barD3 B : ℝ)) := by exact_mod_cast hlov2
  have hlov3R : (barD3 B : ℝ) ^ 2 ≤ 2 * ((barD2 B : ℝ) * (gramDet4 B : ℝ)) := by exact_mod_cast hlov3
  have hb1 : (barD1 B : ℝ) / 2 ≤ (barD2 B : ℝ) / (barD1 B : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) h1p]; linarith
  have hb2 : (barD1 B : ℝ) / 4 ≤ (barD3 B : ℝ) / (barD2 B : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) h2p]
    have h1 : (barD1 B : ℝ) ^ 2 * (barD2 B : ℝ) ≤ 2 * (barD2 B : ℝ) ^ 2 := by nlinarith only [hlov1R, h2p]
    nlinarith only [h1, hlov2R, h1p]
  have hb3 : (barD1 B : ℝ) / 8 ≤ (gramDet4 B : ℝ) / (barD3 B : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) h3p]
    have h23 : (barD1 B : ℝ) * (barD2 B : ℝ) ≤ 4 * (barD3 B : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) h2p] at hb2; linarith only [hb2]
    have h1 : (barD1 B : ℝ) * (barD2 B : ℝ) * (barD3 B : ℝ) ≤ 4 * (barD3 B : ℝ) ^ 2 := by nlinarith only [h23, h3p]
    nlinarith only [h1, hlov3R, h2p]
  have hnn0 : 0 ≤ y0 ^ 2 * (barD1 B : ℝ) := mul_nonneg (sq_nonneg _) (le_of_lt h1p)
  have hnn1 : 0 ≤ y1 ^ 2 * ((barD2 B : ℝ) / (barD1 B : ℝ)) := mul_nonneg (sq_nonneg _) (by positivity)
  have hnn2 : 0 ≤ y2 ^ 2 * ((barD3 B : ℝ) / (barD2 B : ℝ)) := mul_nonneg (sq_nonneg _) (by positivity)
  have hnn3 : 0 ≤ (c 3 : ℝ) ^ 2 * ((gramDet4 B : ℝ) / (barD3 B : ℝ)) := mul_nonneg (sq_nonneg _) (by positivity)
  have hc3_sq : (c 3 : ℝ) ^ 2 < 8 := by nlinarith only [hltR, hb3, hnn0, hnn1, hnn2, h1p, sq_nonneg (c 3 : ℝ)]
  have hc3_int : c 3 ^ 2 < 8 := by exact_mod_cast hc3_sq
  have hc3_le : c 3 ≤ 2 := by nlinarith only [hc3_int]
  have hy2_sq : y2 ^ 2 < 4 := by nlinarith only [hltR, hb2, hnn0, hnn1, hnn3, h1p, sq_nonneg y2]
  have hy2_abs : |y2| < 2 := by rw [abs_lt]; constructor <;> nlinarith only [hy2_sq]
  have hy1_sq : y1 ^ 2 < 2 := by nlinarith only [hltR, hb1, hnn0, hnn2, hnn3, h1p, sq_nonneg y1]
  have hy1_abs : |y1| < 3 / 2 := by rw [abs_lt]; constructor <;> nlinarith only [hy1_sq]
  have hmu32 : |(barNu B 3 2 : ℝ) / (barD3 B : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos h3p, div_le_iff₀ h3p]
    have : |2 * (barNu B 3 2 : ℝ)| ≤ (barD3 B : ℝ) := by exact_mod_cast hsr32
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)] at this; linarith
  have hmu31 : |(barNu B 3 1 : ℝ) / (barD2 B : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos h2p, div_le_iff₀ h2p]
    have : |2 * (barNu B 3 1 : ℝ)| ≤ (barD2 B : ℝ) := by exact_mod_cast hsr31
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)] at this; linarith
  have hmu21 : |(barNu B 2 1 : ℝ) / (barD2 B : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos h2p, div_le_iff₀ h2p]
    have : |2 * (barNu B 2 1 : ℝ)| ≤ (barD2 B : ℝ) := by exact_mod_cast hsr21
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)] at this; linarith
  have hc3_absR : |(c 3 : ℝ)| ≤ 2 := by
    have : |c 3| ≤ 2 := by rw [abs_le]; omega
    exact_mod_cast this
  have hc2_absR : |(c 2 : ℝ)| < 3 := by
    have h1 : (c 2 : ℝ) = y2 - (c 3 : ℝ) * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) := by simp [y2]
    have h2 : |(c 3 : ℝ) * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ))| ≤ 1 := by
      rw [abs_mul]; nlinarith only [hc3_absR, hmu32, abs_nonneg (c 3 : ℝ), abs_nonneg ((barNu B 3 2 : ℝ) / (barD3 B : ℝ))]
    rw [h1]
    have := abs_sub y2 ((c 3 : ℝ) * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)))
    linarith only [this, hy2_abs, h2]
  have hc2_int : |c 2| < 3 := by exact_mod_cast hc2_absR
  have hc2_le2 : |(c 2 : ℝ)| ≤ 2 := by
    rw [abs_lt] at hc2_int
    have : |c 2| ≤ 2 := by rw [abs_le]; omega
    exact_mod_cast this
  have hc1_absR : |(c 1 : ℝ)| < 4 := by
    have h1 : (c 1 : ℝ) = y1 - (c 2 : ℝ) * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) -
        (c 3 : ℝ) * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) := by simp [y1]; ring
    have h2 : |(c 2 : ℝ) * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ))| ≤ 1 := by
      rw [abs_mul]; nlinarith only [hc2_le2, hmu21, abs_nonneg (c 2 : ℝ), abs_nonneg ((barNu B 2 1 : ℝ) / (barD2 B : ℝ))]
    have h3 : |(c 3 : ℝ) * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ))| ≤ 1 := by
      rw [abs_mul]; nlinarith only [hc3_absR, hmu31, abs_nonneg (c 3 : ℝ), abs_nonneg ((barNu B 3 1 : ℝ) / (barD2 B : ℝ))]
    rw [h1]
    have h4 := abs_sub (y1 - (c 2 : ℝ) * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)))
      ((c 3 : ℝ) * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)))
    have h5 := abs_sub y1 ((c 2 : ℝ) * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)))
    linarith only [h4, h5, hy1_abs, h2, h3]
  have hc1_int : |c 1| < 4 := by exact_mod_cast hc1_absR
  rw [abs_lt] at hc2_int hc1_int
  exact ⟨hc3_le, by omega, by omega, by omega, by omega⟩

/-- Exact 147-candidate SVP enumeration optimality on any `(3/4, 1/2)`-LLL-reduced basis of dim `2..4`. -/
theorem svp_4d_optimal {k : Nat} (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (B : Mat4)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (hlll : IsLLLPrefix k B) (best : Vec4)
    (hbest0 : normSq4 best ≤ normSq4 (B 0))
    (hbest_enum : ∀ z3 z2 z1 : Int,
      0 ≤ z3 → z3 ≤ (if k = 4 then 2 else 0) →
      -(if 3 ≤ k then 3 else 0) ≤ z2 → z2 ≤ (if 3 ≤ k then 3 else 0) →
      -3 ≤ z1 → z1 ≤ 3 → (z1 ≠ 0 ∨ z2 ≠ 0 ∨ z3 ≠ 0) →
      normSq4 best ≤ normSq4 (svpCand B z1 z2 z3))
    (c : Fin 4 → Int) (hc : ∀ j : Fin 4, k ≤ j.val → c j = 0)
    (hne : linComb4 B c ≠ 0) :
    normSq4 best ≤ normSq4 (linComb4 B c) := by
  by_cases hge : normSq4 (B 0) ≤ normSq4 (linComb4 B c)
  · exact le_trans hbest0 hge
  push Not at hge
  suffices hmain : ∀ c' : Fin 4 → Int, (∀ j : Fin 4, k ≤ j.val → c' j = 0) →
      linComb4 B c' ≠ 0 → normSq4 (linComb4 B c') < normSq4 (B 0) → 0 ≤ c' 3 →
      normSq4 best ≤ normSq4 (linComb4 B c') by
    by_cases hc3 : 0 ≤ c 3
    · exact hmain c hc hne hge hc3
    · have hc' : ∀ j : Fin 4, k ≤ j.val → -c j = 0 := fun j hj => by rw [hc j hj]; ring
      have hne' : linComb4 B (fun j => -c j) ≠ 0 := by
        rw [linComb4_neg]; intro h; apply hne; ext r
        have := congrFun h r; dsimp at this; exact neg_eq_zero.mp this
      have hnorm : normSq4 (linComb4 B (fun j => -c j)) = normSq4 (linComb4 B c) := by
        rw [linComb4_neg, normSq4_neg]
      rw [← hnorm]
      exact hmain (fun j => -c j) hc' hne' (by rwa [hnorm]) (by omega)
  clear c hc hne hge
  intro c hc hne hlt hc3
  have hd1 : 0 < normSq4 (B 0) := by
    have := barD_pos (by omega) hk4 B hpad hdet 1 (by omega)
    exact this
  have hnot0 : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 := by
    by_contra h0; push Not at h0
    rcases h0 with ⟨h1, h2, h3⟩
    have hv : linComb4 B c = fun r => c 0 * B 0 r := by
      ext r; unfold linComb4; rw [h1, h2, h3]; ring
    have hc0 : c 0 ≠ 0 := by
      intro h0'; apply hne; rw [hv, h0']; ext r; simp
    have hns : normSq4 (linComb4 B c) = c 0 ^ 2 * normSq4 (B 0) := by
      rw [hv]; unfold normSq4 dot4; ring
    have hc0sq : 1 ≤ c 0 ^ 2 := by
      have : 1 ≤ |c 0| := Int.one_le_abs hc0
      rw [← sq_abs (c 0)]; nlinarith
    have : normSq4 (B 0) ≤ normSq4 (linComb4 B c) := by rw [hns]; nlinarith
    omega
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have hbounds : 0 ≤ c 3 ∧ c 3 ≤ (if k = 4 then 2 else 0) ∧
      -(if 3 ≤ k then 3 else 0) ≤ c 2 ∧ c 2 ≤ (if 3 ≤ k then 3 else 0) ∧
      -3 ≤ c 1 ∧ c 1 ≤ 3 := by
    rcases hk_cases with rfl | rfl | rfl
    · rcases svp_bounds_k2 B hpad hdet hlll c hc hlt with ⟨h3, h2, h1l, h1u⟩
      exact ⟨by omega, by simp [h3], by simp [h2], by simp [h2], h1l, h1u⟩
    · rcases svp_bounds_k3 B hpad hdet hlll c hc hlt with ⟨h3, h2l, h2u, h1l, h1u⟩
      exact ⟨by omega, by simp [h3], by simp [h2l], by simp [h2u], h1l, h1u⟩
    · rcases svp_bounds_k4 B hpad hdet hlll c hc3 hlt with ⟨h3u, h2l, h2u, h1l, h1u⟩
      exact ⟨hc3, by simp [h3u], by simp [h2l], by simp [h2u], h1l, h1u⟩
  rcases hbounds with ⟨h3lo, h3hi, h2lo, h2hi, h1lo, h1hi⟩
  have hcand := hbest_enum (c 3) (c 2) (c 1) h3lo h3hi h2lo h2hi h1lo h1hi hnot0
  have hmin := svpCand_min_z0 B hd1 (c 1) (c 2) (c 3) (c 0)
  have hlin : (fun r => c 1 * B 1 r + c 2 * B 2 r + c 3 * B 3 r + c 0 * B 0 r) = linComb4 B c := by
    ext r; unfold linComb4; ring
  rw [hlin] at hmin
  exact le_trans hcand hmin

/-! ## Part 2: Elementary 1-Shot `SL_n(ℤ)` Unimodular Completion (`n = 2, 3, 4`) -/

def IsPrimitive {n : Nat} (u : Fin n → Int) : Prop :=
  u ≠ 0 ∧ ∀ d : Int, 1 < d → ¬(∀ i, d ∣ u i)

private theorem int_dvd_gcd {k a b : Int} (h1 : k ∣ a) (h2 : k ∣ b) : k ∣ (Int.gcd a b : Int) := by
  rw [Int.gcd_eq_gcd_ab]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)

theorem prim_unimodular_2 (a b : Int) (hp : IsPrimitive ![a, b]) :
    ∃ x y : Int, a * x + b * y = 1 := by
  have hg : Int.gcd a b = 1 := by
    by_contra hne
    have h0 : Int.gcd a b ≠ 0 := by
      intro h0
      have ha : a = 0 := (Int.gcd_eq_zero_iff.mp h0).1
      have hb : b = 0 := (Int.gcd_eq_zero_iff.mp h0).2
      apply hp.1; ext i; fin_cases i <;> simp [ha, hb]
    have hgt : 1 < (Int.gcd a b : Int) := by omega
    apply hp.2 (Int.gcd a b) hgt
    intro i; fin_cases i <;> dsimp
    · exact Int.gcd_dvd_left a b
    · exact Int.gcd_dvd_right a b
  refine ⟨Int.gcdA a b, Int.gcdB a b, ?_⟩
  have h := Int.gcd_eq_gcd_ab a b
  rw [hg] at h
  change (1 : Int) = a * Int.gcdA a b + b * Int.gcdB a b at h
  linarith

theorem prim_unimodular_3 (u : Fin 3 → Int) (hp : IsPrimitive u) :
    ∃ U : Matrix (Fin 3) (Fin 3) Int, U.det = 1 ∧ ∀ i, U i 0 = u i := by
  set g : Nat := Int.gcd (u 0) (u 1)
  by_cases hg0 : g = 0
  · have hu0 : u 0 = 0 := (Int.gcd_eq_zero_iff.mp hg0).1
    have hu1 : u 1 = 0 := (Int.gcd_eq_zero_iff.mp hg0).2
    have hu2_ne : u 2 ≠ 0 := by
      intro h; apply hp.1; ext i; fin_cases i <;> simp [hu0, hu1, h]
    have hu2_abs : (u 2).natAbs = 1 := by
      by_contra hne
      have hgt : 1 < ((u 2).natAbs : Int) := by omega
      apply hp.2 (u 2).natAbs hgt
      intro i; fin_cases i <;> dsimp
      · simp [hu0]
      · simp [hu1]
      · exact Int.natAbs_dvd.mpr (dvd_refl _)
    have hu2_cases : u 2 = 1 ∨ u 2 = -1 := by omega
    rcases hu2_cases with h2 | h2
    · refine ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], ?_, ?_⟩
      · simp [Matrix.det_fin_three]
      · intro i; fin_cases i <;> simp [hu0, hu1, h2]
    · refine ⟨!![0, 1, 0; 0, 0, -1; -1, 0, 0], ?_, ?_⟩
      · simp [Matrix.det_fin_three]
      · intro i; fin_cases i <;> simp [hu0, hu1, h2]
  · have hg_pos : (0 : Int) < g := by omega
    have hgd0 : (g : Int) ∣ u 0 := Int.gcd_dvd_left (u 0) (u 1)
    have hgd1 : (g : Int) ∣ u 1 := Int.gcd_dvd_right (u 0) (u 1)
    rcases hgd0 with ⟨a, ha⟩
    rcases hgd1 with ⟨b, hb⟩
    have hab_prim : IsPrimitive ![a, b] := by
      refine ⟨?_, ?_⟩
      · intro h0
        have ha0 : a = 0 := by simpa using congrFun h0 0
        have hb0 : b = 0 := by simpa using congrFun h0 1
        have : u 0 = 0 ∧ u 1 = 0 := ⟨by rw [ha, ha0]; ring, by rw [hb, hb0]; ring⟩
        exact hg0 (Int.gcd_eq_zero_iff.mpr this)
      · intro d hd1 hdvd
        have hda : d ∣ a := hdvd 0
        have hdb : d ∣ b := hdvd 1
        have hgd0' : (g : Int) * d ∣ u 0 := by rw [ha]; exact mul_dvd_mul_left (g : Int) hda
        have hgd1' : (g : Int) * d ∣ u 1 := by rw [hb]; exact mul_dvd_mul_left (g : Int) hdb
        have hgdg : (g : Int) * d ∣ (g : Int) := int_dvd_gcd hgd0' hgd1'
        have hd1' : d ∣ 1 := by rcases hgdg with ⟨t, ht⟩; exact ⟨t, by nlinarith⟩
        have := Int.le_of_dvd (by decide) hd1'
        omega
    rcases prim_unimodular_2 a b hab_prim with ⟨x, y, hxy⟩
    have hgu2_prim : IsPrimitive ![(g : Int), u 2] := by
      refine ⟨?_, ?_⟩
      · intro h0
        have hgz : (g : Int) = 0 := by simpa using congrFun h0 0
        omega
      · intro d hd1 hdvd
        apply hp.2 d hd1
        intro i; fin_cases i <;> dsimp
        · exact dvd_trans (hdvd 0) ⟨a, ha⟩
        · exact dvd_trans (hdvd 0) ⟨b, hb⟩
        · exact hdvd 1
    rcases prim_unimodular_2 (g : Int) (u 2) hgu2_prim with ⟨p, q, hpq⟩
    refine ⟨!![u 0, -y, -a * q; u 1, x, -b * q; u 2, 0, p], ?_, ?_⟩
    · simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [ha, hb]
      linear_combination (p * (g : Int) + u 2 * q) * hxy + hpq
    · intro i; fin_cases i <;> simp

theorem prim_unimodular_4_row (u : Fin 4 → Int) (hp : IsPrimitive u) :
    ∃ U : Matrix (Fin 4) (Fin 4) Int, U.det = 1 ∧
      (∀ j : Fin 4, (∑ i : Fin 4, u i * U i j) = if j = 3 then 1 else 0) := by
  suffices hcol : ∃ M : Matrix (Fin 4) (Fin 4) Int, M.det = 1 ∧ ∀ i, M i 3 = u i by
    rcases hcol with ⟨M, hdet, hM3⟩
    refine ⟨M.adjugate.transpose, ?_, ?_⟩
    · rw [Matrix.det_transpose, Matrix.det_adjugate, hdet]; simp
    · intro j
      have hmul : (M.transpose * M.adjugate.transpose) 3 j = (1 : Matrix (Fin 4) (Fin 4) Int) 3 j := by
        rw [← Matrix.transpose_mul, Matrix.adjugate_mul, hdet, one_smul, Matrix.transpose_one]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hmul
      have hsum : (∑ i : Fin 4, u i * M.adjugate.transpose i j) =
          ∑ i : Fin 4, M i 3 * M.adjugate j i := by
        refine Finset.sum_congr rfl fun i _ => by rw [hM3 i, Matrix.transpose_apply]
      rw [hsum, hmul]
      by_cases hj : j = 3 <;> simp [hj, eq_comm]
  suffices hcol0 : ∃ M : Matrix (Fin 4) (Fin 4) Int, M.det = 1 ∧ ∀ i, M i 0 = u i by
    rcases hcol0 with ⟨M, hdet, hM0⟩
    let N : Matrix (Fin 4) (Fin 4) Int := Matrix.of fun i j =>
      if j = 0 then M i 3 else if j = 1 then -M i 1 else if j = 2 then M i 2 else M i 0
    refine ⟨N, ?_, fun i => by simp [N, hM0 i]⟩
    have hN : N = (M.updateCol 1 (fun i => -M i 1)).submatrix id (Equiv.swap (0 : Fin 4) 3) := by
      ext i j; fin_cases j <;> simp [N, Matrix.updateCol, Equiv.swap_apply_def]
    rw [hN, Matrix.det_permute', Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3)]
    have hneg : (M.updateCol 1 (fun i => -M i 1)).det = -M.det := by
      have : (fun i => -M i 1) = (-1 : Int) • (fun i => M i 1) := by ext i; simp
      rw [this, Matrix.det_updateCol_smul]
      have hsame : M.updateCol 1 (fun i => M i 1) = M := by
        ext i j; by_cases hj : j = 1 <;> simp [Matrix.updateCol, hj]
      rw [hsame]; ring
    rw [hneg, hdet]; simp
  set g12 : Nat := Int.gcd (u 1) (u 2)
  set g : Nat := Int.gcd (u 0) (g12 : Int)
  by_cases hg0 : g = 0
  · have hu0 : u 0 = 0 := (Int.gcd_eq_zero_iff.mp hg0).1
    have h12 : g12 = 0 := by have := (Int.gcd_eq_zero_iff.mp hg0).2; omega
    have hu1 : u 1 = 0 := (Int.gcd_eq_zero_iff.mp h12).1
    have hu2 : u 2 = 0 := (Int.gcd_eq_zero_iff.mp h12).2
    have hu3_ne : u 3 ≠ 0 := by
      intro h; apply hp.1; ext i; fin_cases i <;> simp [hu0, hu1, hu2, h]
    have hu3_abs : (u 3).natAbs = 1 := by
      by_contra hne
      have hgt : 1 < ((u 3).natAbs : Int) := by omega
      apply hp.2 (u 3).natAbs hgt
      intro i; fin_cases i
      · simp [hu0]
      · simp [hu1]
      · simp [hu2]
      · exact Int.natAbs_dvd.mpr (dvd_refl _)
    have hu3_cases : u 3 = 1 ∨ u 3 = -1 := by omega
    rcases hu3_cases with h3 | h3
    · refine ⟨!![0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0], ?_, ?_⟩
      · decide
      · intro i; fin_cases i <;> simp [hu0, hu1, hu2, h3]
    · refine ⟨!![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0], ?_, ?_⟩
      · decide
      · intro i; fin_cases i <;> simp [hu0, hu1, hu2, h3]
  · have hg_pos : (0 : Int) < g := by omega
    have hgd0 : (g : Int) ∣ u 0 := Int.gcd_dvd_left (u 0) (g12 : Int)
    have hgd12 : (g : Int) ∣ (g12 : Int) := Int.gcd_dvd_right (u 0) (g12 : Int)
    have hgd1 : (g : Int) ∣ u 1 := dvd_trans hgd12 (Int.gcd_dvd_left (u 1) (u 2))
    have hgd2 : (g : Int) ∣ u 2 := dvd_trans hgd12 (Int.gcd_dvd_right (u 1) (u 2))
    rcases hgd0 with ⟨a0, ha0⟩
    rcases hgd1 with ⟨a1, ha1⟩
    rcases hgd2 with ⟨a2, ha2⟩
    let v : Fin 3 → Int := ![a0, a1, a2]
    have hv_prim : IsPrimitive v := by
      refine ⟨?_, ?_⟩
      · intro h0
        have h00 : a0 = 0 := by simpa [v] using congrFun h0 0
        have h01 : a1 = 0 := by simpa [v] using congrFun h0 1
        have h02 : a2 = 0 := by simpa [v] using congrFun h0 2
        have : u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 :=
          ⟨by rw [ha0, h00]; ring, by rw [ha1, h01]; ring, by rw [ha2, h02]; ring⟩
        have h12 : g12 = 0 := Int.gcd_eq_zero_iff.mpr ⟨this.2.1, this.2.2⟩
        have : g = 0 := Int.gcd_eq_zero_iff.mpr ⟨this.1, by simp [h12]⟩
        exact hg0 this
      · intro d hd1 hdvd
        have h0 : (g : Int) * d ∣ u 0 := by rw [ha0]; exact mul_dvd_mul_left _ (hdvd 0)
        have h1 : (g : Int) * d ∣ u 1 := by rw [ha1]; exact mul_dvd_mul_left _ (hdvd 1)
        have h2 : (g : Int) * d ∣ u 2 := by rw [ha2]; exact mul_dvd_mul_left _ (hdvd 2)
        have h12 : (g : Int) * d ∣ (g12 : Int) := int_dvd_gcd h1 h2
        have hgdg : (g : Int) * d ∣ (g : Int) := int_dvd_gcd h0 h12
        have hd1' : d ∣ 1 := by rcases hgdg with ⟨t, ht⟩; exact ⟨t, by nlinarith⟩
        have := Int.le_of_dvd (by decide) hd1'
        omega
    rcases prim_unimodular_3 v hv_prim with ⟨V, hVdet, hV0⟩
    have hgu3_prim : IsPrimitive ![(g : Int), u 3] := by
      refine ⟨?_, ?_⟩
      · intro h0
        have hgz : (g : Int) = 0 := by simpa using congrFun h0 0
        omega
      · intro d hd1 hdvd
        apply hp.2 d hd1
        intro i; fin_cases i <;> dsimp
        · exact dvd_trans (hdvd 0) ⟨a0, ha0⟩
        · exact dvd_trans (hdvd 0) ⟨a1, ha1⟩
        · exact dvd_trans (hdvd 0) ⟨a2, ha2⟩
        · exact hdvd 1
    rcases prim_unimodular_2 (g : Int) (u 3) hgu3_prim with ⟨p, q, hpq⟩
    let M : Matrix (Fin 4) (Fin 4) Int :=
      !![(g : Int) * V 0 0, V 0 1, V 0 2, -q * V 0 0;
         (g : Int) * V 1 0, V 1 1, V 1 2, -q * V 1 0;
         (g : Int) * V 2 0, V 2 1, V 2 2, -q * V 2 0;
         u 3,               0,     0,     p]
    refine ⟨M, ?_, ?_⟩
    · have hVdet' :
        V 0 0 * (V 1 1 * V 2 2 - V 1 2 * V 2 1) -
        V 0 1 * (V 1 0 * V 2 2 - V 1 2 * V 2 0) +
        V 0 2 * (V 1 0 * V 2 1 - V 1 1 * V 2 0) = 1 := by
        rw [Matrix.det_fin_three] at hVdet; linarith
      have hMdet : M.det = (g * p + u 3 * q) *
        (V 0 0 * (V 1 1 * V 2 2 - V 1 2 * V 2 1) -
         V 0 1 * (V 1 0 * V 2 2 - V 1 2 * V 2 0) +
         V 0 2 * (V 1 0 * V 2 1 - V 1 1 * V 2 0)) := by
        rw [Matrix.det_succ_row M 3, Fin.sum_univ_four]
        have s30 : (3 : Fin 4).succAbove 0 = 0 := by decide
        have s31 : (3 : Fin 4).succAbove 1 = 1 := by decide
        have s32 : (3 : Fin 4).succAbove 2 = 2 := by decide
        have s00 : (0 : Fin 4).succAbove 0 = 1 := by decide
        have s01 : (0 : Fin 4).succAbove 1 = 2 := by decide
        have s02 : (0 : Fin 4).succAbove 2 = 3 := by decide
        have hM30 : M 3 0 = u 3 := rfl
        have hM31 : M 3 1 = 0 := rfl
        have hM32 : M 3 2 = 0 := rfl
        have hM33 : M 3 3 = p := rfl
        rw [hM30, hM31, hM32, hM33]
        simp only [mul_zero, zero_mul, add_zero, Matrix.det_fin_three, Matrix.submatrix_apply,
          s30, s31, s32, s00, s01, s02]
        have h00 : M 0 0 = (g : Int) * V 0 0 := rfl
        have h01 : M 0 1 = V 0 1 := rfl; have h02 : M 0 2 = V 0 2 := rfl; have h03 : M 0 3 = -q * V 0 0 := rfl
        have h10 : M 1 0 = (g : Int) * V 1 0 := rfl
        have h11 : M 1 1 = V 1 1 := rfl; have h12 : M 1 2 = V 1 2 := rfl; have h13 : M 1 3 = -q * V 1 0 := rfl
        have h20 : M 2 0 = (g : Int) * V 2 0 := rfl
        have h21 : M 2 1 = V 2 1 := rfl; have h22 : M 2 2 = V 2 2 := rfl; have h23 : M 2 3 = -q * V 2 0 := rfl
        rw [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23]
        norm_num [Fin.val_zero, show (3 : Fin 4).val = 3 from rfl]
        ring
      rw [hMdet, hpq, hVdet']; ring
    · intro i; fin_cases i
      · simp [M, hV0 0, v, ha0]
      · simp [M, hV0 1, v, ha1]
      · simp [M, hV0 2, v, ha2]
      · simp [M]

/-! ## Part 3: Exact 2D and 3D Hermite Constants (for Vectors in `ℤ^4`) -/

/-- The 10-line elementary algebraic core of `γ_3 = 2^(1/3)`. -/
private theorem kz3_algebra {B C a b c : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2)
    (ha0 : -(1 / 2) ≤ a) (ha1 : a ≤ 1 / 2)
    (hB : 1 ≤ B + b ^ 2)
    (hC1 : (1 - c ^ 2) * B ≤ C)
    (hC2 : 1 ≤ C + c ^ 2 * B + a ^ 2)
    (hC3 : 1 ≤ C + (1 - c) ^ 2 * B + (a - b) ^ 2)
    (hC4 : 1 ≤ C + (1 - c) ^ 2 * B + (a - b + 1) ^ 2) :
    1 / 2 ≤ B * C := by
  have hb2 : b ^ 2 ≤ 1 / 4 := by nlinarith
  have hB34 : 3 / 4 ≤ B := by linarith
  by_cases hBbig : 6 / 7 ≤ B
  · have hc2 : c ^ 2 ≤ 1 / 4 := by nlinarith only [hc0, hc1]
    have hC34 : 3 / 4 * B ≤ C := by nlinarith only [hC1, hc2, hB34]
    nlinarith only [hBbig, hC34]
  · by_cases hcsmall : c ≤ 1 / 3
    · have hc2 : c ^ 2 ≤ 1 / 9 := by nlinarith only [hc0, hcsmall]
      have hC89 : 8 / 9 * B ≤ C := by nlinarith only [hC1, hc2, hB34]
      nlinarith only [hB34, hC89]
    · push Not at hBbig hcsmall
      have hcsum : c ^ 2 + (1 - c) ^ 2 ≤ 5 / 9 := by
        have : (c - 1 / 3) * (c - 2 / 3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith
      have hbb : b ^ 2 ≤ b - b ^ 2 := by
        have : b * (1 - 2 * b) ≥ 0 := mul_nonneg hb0 (by linarith)
        linarith
      have h1mB : 1 - B ≤ b ^ 2 := by linarith
      have hbound : 2 ≤ 2 * C + (5 / 9) * B + (1 / 2 - b + b ^ 2) := by
        have hcsB : (c ^ 2 + (1 - c) ^ 2) * B ≤ (5 / 9) * B :=
          mul_le_mul_of_nonneg_right hcsum (by linarith)
        by_cases hab : -(1 / 2) ≤ a - b
        · have hfac : (2 * a - 1) * (a - b + 1 / 2) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          have had : a ^ 2 + (a - b) ^ 2 ≤ 1 / 2 - b + b ^ 2 := by linarith
          linarith
        · have hfac : (2 * a + 1) * (a - b + 1 / 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          have had : a ^ 2 + (a - b + 1) ^ 2 ≤ 1 / 2 - b + b ^ 2 := by linarith
          linarith
      have hClow : 5 / 4 - 7 / 9 * B ≤ C := by linarith only [hbound, hbb, h1mB]
      have hquad : 0 ≤ (4 * B - 3) * (6 - 7 * B) :=
        mul_nonneg (by linarith only [hB34]) (by linarith only [hBbig])
      have hmul : B * (5 / 4 - 7 / 9 * B) ≤ B * C :=
        mul_le_mul_of_nonneg_left hClow (by linarith only [hB34])
      linarith only [hquad, hmul]

/-- Minimum squared norm of a nonzero integer combination of 2 linearly independent vectors in `ℤ^4`
satisfies `3 * lam^2 ≤ 4 * barD2 B`. -/
theorem hermite_2d_in_Z4 (B : Mat4) (hd2 : 0 < barD2 B)
    (lam : Int) (hlam0 : 0 ≤ lam) (hlam_le : ∀ x y : Int, (x ≠ 0 ∨ y ≠ 0) →
      lam ≤ normSq4 (fun r => x * B 0 r + y * B 1 r)) :
    3 * lam ^ 2 ≤ 4 * barD2 B := by
  have hnz : ∀ x y : Int, (x ≠ 0 ∨ y ≠ 0) → 0 < normSq4 (fun r => x * B 0 r + y * B 1 r) := by
    intro x y hxy
    have hne : (fun r => x * B 0 r + y * B 1 r) ≠ 0 := by
      intro h0
      have hdot0 : x * dot4 (B 0) (B 0) + y * dot4 (B 0) (B 1) = 0 := by
        have := congrArg (fun v => dot4 v (B 0)) h0
        unfold dot4 at this ⊢; simp only [Pi.zero_apply] at this; linarith
      have hdot1 : x * dot4 (B 0) (B 1) + y * dot4 (B 1) (B 1) = 0 := by
        have := congrArg (fun v => dot4 v (B 1)) h0
        unfold dot4 at this ⊢; simp only [Pi.zero_apply] at this; linarith
      have hD2 : barD2 B = dot4 (B 0) (B 0) * dot4 (B 1) (B 1) - dot4 (B 0) (B 1) ^ 2 := by
        unfold barD2 barU1 gram dot4; ring
      have hx0 : x * barD2 B = 0 := by
        rw [hD2]; linear_combination dot4 (B 1) (B 1) * hdot0 - dot4 (B 0) (B 1) * hdot1
      have hy0 : y * barD2 B = 0 := by
        rw [hD2]; linear_combination dot4 (B 0) (B 0) * hdot1 - dot4 (B 0) (B 1) * hdot0
      rcases mul_eq_zero.mp hx0 with hx | hd
      · rcases mul_eq_zero.mp hy0 with hy | hd
        · exact hxy.elim (fun h => h hx) (fun h => h hy)
        · omega
      · omega
    have hnn := normSq4_nonneg (fun r => x * B 0 r + y * B 1 r)
    by_contra hle
    exact hne ((normSq4_eq_zero_iff _).mp (by omega))
  have hex : ∃ n : Nat, ∃ x y : Int, (x ≠ 0 ∨ y ≠ 0) ∧ normSq4 (fun r => x * B 0 r + y * B 1 r) = n :=
    ⟨(normSq4 (B 0)).toNat, 1, 0, Or.inl (by decide), by
      have h0 : 0 < normSq4 (B 0) := by
        have := hnz 1 0 (Or.inl (by decide)); simpa using this
      have heq : (fun r => (1 : Int) * B 0 r + 0 * B 1 r) = B 0 := by ext r; ring
      rw [heq]; exact (Int.toNat_of_nonneg (le_of_lt h0)).symm⟩
  classical
  let m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  have hm_min : ∀ x y : Int, (x ≠ 0 ∨ y ≠ 0) → (m : Int) ≤ normSq4 (fun r => x * B 0 r + y * B 1 r) := by
    intro x y hxy
    have hpos := hnz x y hxy
    have hle := Nat.find_min' hex (m := (normSq4 (fun r => x * B 0 r + y * B 1 r)).toNat)
      ⟨x, y, hxy, (Int.toNat_of_nonneg (le_of_lt hpos)).symm⟩
    omega
  rcases hm_spec with ⟨x0, y0, hxy0, hnorm0⟩
  have hprim : IsPrimitive ![x0, y0] := by
    refine ⟨fun h0 => hxy0.elim (fun h => h (by simpa using congrFun h0 0))
        (fun h => h (by simpa using congrFun h0 1)), ?_⟩
    intro d hd1 hdvd
    rcases hdvd 0 with ⟨x1, hx1⟩
    rcases hdvd 1 with ⟨y1, hy1⟩
    have hx1' : x0 = d * x1 := hx1
    have hy1' : y0 = d * y1 := hy1
    have hxy1 : x1 ≠ 0 ∨ y1 ≠ 0 := by
      rcases hxy0 with hx | hy
      · left; intro h; apply hx; rw [hx1', h]; ring
      · right; intro h; apply hy; rw [hy1', h]; ring
    have hsq : normSq4 (fun r => x0 * B 0 r + y0 * B 1 r) =
        d ^ 2 * normSq4 (fun r => x1 * B 0 r + y1 * B 1 r) := by
      have : (fun r => x0 * B 0 r + y0 * B 1 r) = fun r => d * (x1 * B 0 r + y1 * B 1 r) := by
        ext r; rw [hx1', hy1']; ring
      rw [this]; unfold normSq4 dot4; ring
    have hmin1 := hm_min x1 y1 hxy1
    have hpos1 := hnz x1 y1 hxy1
    have hd2' : 4 ≤ d ^ 2 := by nlinarith only [hd1]
    nlinarith only [hnorm0, hsq, hmin1, hpos1, hd2']
  rcases prim_unimodular_2 x0 y0 hprim with ⟨p, q, hpq⟩
  let e0 : Vec4 := fun r => x0 * B 0 r + y0 * B 1 r
  let f1 : Vec4 := fun r => (-q) * B 0 r + p * B 1 r
  have he0_pos : 0 < normSq4 e0 := hnz x0 y0 hxy0
  let r0 : Int := roundDiv (dot4 f1 e0) (normSq4 e0)
  let e1 : Vec4 := fun r => f1 r - r0 * e0 r
  have hdet_eq : normSq4 e0 * normSq4 e1 - dot4 e0 e1 ^ 2 = barD2 B := by
    have h1 : normSq4 e0 * normSq4 e1 - dot4 e0 e1 ^ 2 = normSq4 e0 * normSq4 f1 - dot4 e0 f1 ^ 2 := by
      dsimp only [e1]; unfold normSq4 dot4; ring
    rw [h1]
    have h2 : normSq4 e0 * normSq4 f1 - dot4 e0 f1 ^ 2 = (x0 * p + y0 * q) ^ 2 * barD2 B := by
      dsimp only [e0, f1]; unfold barD2 barU1 gram normSq4 dot4; ring
    rw [h2, hpq]; ring
  have hsr : |2 * dot4 e0 e1| ≤ normSq4 e0 := by
    have h := roundDiv_spec (a := dot4 f1 e0) he0_pos
    have heq : dot4 e0 e1 = dot4 f1 e0 - r0 * normSq4 e0 := by
      dsimp only [e1]; unfold normSq4 dot4; ring
    rw [heq]; exact h
  have he1_ge : normSq4 e0 ≤ normSq4 e1 := by
    have he1_eq : e1 = fun r => (-q - r0 * x0) * B 0 r + (p - r0 * y0) * B 1 r := by
      ext r; simp only [e1, f1, e0]; ring
    have hne1 : -q - r0 * x0 ≠ 0 ∨ p - r0 * y0 ≠ 0 := by
      by_contra h0; push Not at h0
      have : x0 * (p - r0 * y0) - y0 * (-q - r0 * x0) = 1 := by linear_combination hpq
      rw [h0.1, h0.2] at this; norm_num at this
    rw [he1_eq]
    have hm1 := hm_min (-q - r0 * x0) (p - r0 * y0) hne1
    change (m : Int) ≤ normSq4 (fun r => (-q - r0 * x0) * B 0 r + (p - r0 * y0) * B 1 r) at hm1
    dsimp only [e0]; linarith
  have hsq : 4 * dot4 e0 e1 ^ 2 ≤ normSq4 e0 ^ 2 := by
    rw [abs_le] at hsr; nlinarith
  have hlam : lam ≤ normSq4 e0 := hlam_le x0 y0 hxy0
  nlinarith

/-- 3×3 Gram matrix of 3 vectors in `ℤ^4`. -/
def gram3 (v0 v1 v2 : Vec4) : Matrix (Fin 3) (Fin 3) Int :=
  Matrix.of fun i j =>
    dot4 (match i with | 0 => v0 | 1 => v1 | 2 => v2)
         (match j with | 0 => v0 | 1 => v1 | 2 => v2)

theorem gram3_det_eq_barD3 (B : Mat4) (hd1 : 0 < barD1 B) :
    (gram3 (B 0) (B 1) (B 2)).det = barD3 B := by
  have hd1_ne : barD1 B ≠ 0 := hd1.ne'
  apply mul_left_cancel₀ hd1_ne
  have hid := bareiss_p1_id B 2 2
  change barD1 B * barD3 B = barD2 B * barU1 B 2 2 - barU1 B 2 1 * barU1 B 2 1 at hid
  rw [hid]
  simp only [gram3, Matrix.det_fin_three, Matrix.of_apply, barD1, barD2, barU1, gram, dot4]
  ring

theorem gram3_det_unimodular (v0 v1 v2 : Vec4) (U : Matrix (Fin 3) (Fin 3) Int) :
    let w : Fin 3 → Vec4 := fun j r =>
      U 0 j * v0 r + U 1 j * v1 r + U 2 j * v2 r
    (gram3 (w 0) (w 1) (w 2)).det = U.det ^ 2 * (gram3 v0 v1 v2).det := by
  intro w
  let G := gram3 v0 v1 v2
  have hmat : gram3 (w 0) (w 1) (w 2) = U.transpose * G * U := by
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp <;>
      (simp only [gram3, G, w, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_three, dot4]; ring)
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring

/-- Pure KZ-reduced 3D basis inequality: `barD1 E ^ 3 ≤ 2 * barD3 E`. -/
private theorem kz3_of_reduced_basis (E : Mat4)
    (hE_d1 : 0 < barD1 E) (hE_d2_pos : 0 < barD2 E)
    (hE_min : ∀ a b c : Int, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      barD1 E ≤ normSq4 (fun r => a * E 0 r + b * E 1 r + c * E 2 r))
    (hE_proj2 : barD2 E ≤ barU1 E 2 2)
    (hb_nonneg : 0 ≤ dot4 (E 1) (E 0)) (hb_le : 2 * dot4 (E 1) (E 0) ≤ barD1 E)
    (hc_nonneg : 0 ≤ barU1 E 2 1) (hc_le : 2 * barU1 E 2 1 ≤ barD2 E)
    (ha_abs : |2 * dot4 (E 2) (E 0)| ≤ barD1 E) :
    barD1 E ^ 3 ≤ 2 * barD3 E := by
  have hA : (0 : ℝ) < (barD1 E : ℝ) := by exact_mod_cast hE_d1
  have hA_ne : (barD1 E : ℝ) ≠ 0 := hA.ne'
  have hd2R : (0 : ℝ) < barD2 E := by exact_mod_cast hE_d2_pos
  have hd2_ne : (barD2 E : ℝ) ≠ 0 := hd2R.ne'
  set B_r : ℝ := (barD2 E : ℝ) / (barD1 E : ℝ) ^ 2
  set C_r : ℝ := (barD3 E : ℝ) / ((barD1 E : ℝ) * (barD2 E : ℝ))
  set b_r : ℝ := (dot4 (E 1) (E 0) : ℝ) / (barD1 E : ℝ)
  set c_r : ℝ := (barU1 E 2 1 : ℝ) / (barD2 E : ℝ)
  set a_r : ℝ := (dot4 (E 2) (E 0) : ℝ) / (barD1 E : ℝ)
  have hb0 : 0 ≤ b_r := div_nonneg (by exact_mod_cast hb_nonneg) (le_of_lt hA)
  have hb1 : b_r ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hA (by positivity)]
    have : 2 * (dot4 (E 1) (E 0) : ℝ) ≤ (barD1 E : ℝ) := by exact_mod_cast hb_le
    linarith
  have hc0 : 0 ≤ c_r := div_nonneg (by exact_mod_cast hc_nonneg) (le_of_lt hd2R)
  have hc1 : c_r ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hd2R (by positivity)]
    have : 2 * (barU1 E 2 1 : ℝ) ≤ (barD2 E : ℝ) := by exact_mod_cast hc_le
    linarith
  have ha_pair : -(1 / 2) ≤ a_r ∧ a_r ≤ 1 / 2 := by
    have hR : |2 * (dot4 (E 2) (E 0) : ℝ)| ≤ (barD1 E : ℝ) := by exact_mod_cast ha_abs
    rw [abs_le] at hR
    constructor
    · rw [le_div_iff₀ hA]; linarith
    · rw [div_le_iff₀ hA]; linarith
  have h10 := dot_bstar1_bstar0 E hA_ne
  have h20 := dot_bstar2_bstar0 E hA_ne hd2_ne
  have h21 := dot_bstar2_bstar1 E hA_ne hd2_ne
  have hn0 := bstar0_normSq E
  have hn1 := bstar1_normSq E hA_ne
  have hn2 := bstar2_normSq E hA_ne hd2_ne
  have hB : 1 ≤ B_r + b_r ^ 2 := by
    have hm1 : barD1 E ≤ normSq4 (E 1) := by
      simpa using hE_min 0 1 0 (Or.inr (Or.inl (by decide)))
    have hm1R : (barD1 E : ℝ) ≤ (normSq4 (E 1) : ℝ) := by exact_mod_cast hm1
    have hpyth : (normSq4 (E 1) : ℝ) / (barD1 E : ℝ) = B_r + b_r ^ 2 := by
      have hid : (barD2 E : ℝ) = (barD1 E : ℝ) * (normSq4 (E 1) : ℝ) - (dot4 (E 1) (E 0) : ℝ) ^ 2 := by
        have : barD2 E = barD1 E * normSq4 (E 1) - dot4 (E 1) (E 0) ^ 2 := by
          unfold barD2 barU1 barD1 gram normSq4 dot4; ring
        exact_mod_cast this
      simp only [B_r, b_r, hid]; field_simp; ring
    rw [← hpyth, le_div_iff₀ hA]; linarith
  have hC1 : (1 - c_r ^ 2) * B_r ≤ C_r := by
    have h1 : (barD1 E : ℝ) * (barD3 E : ℝ) = (barD2 E : ℝ) * (barU1 E 2 2 : ℝ) - (barU1 E 2 1 : ℝ) ^ 2 := by
      have := bareiss_p1_id E 2 2
      change barD1 E * barD3 E = barD2 E * barU1 E 2 2 - barU1 E 2 1 * barU1 E 2 1 at this
      exact_mod_cast (by linarith : barD1 E * barD3 E = barD2 E * barU1 E 2 2 - barU1 E 2 1 ^ 2)
    have hp2 : (barD2 E : ℝ) ≤ (barU1 E 2 2 : ℝ) := by exact_mod_cast hE_proj2
    have hge : (barD2 E : ℝ) ^ 2 - (barU1 E 2 1 : ℝ) ^ 2 ≤ (barD1 E : ℝ) * (barD3 E : ℝ) := by nlinarith
    simp only [B_r, C_r, c_r]
    rw [show (1 - ((barU1 E 2 1 : ℝ) / (barD2 E : ℝ)) ^ 2) * ((barD2 E : ℝ) / (barD1 E : ℝ) ^ 2) =
        ((barD2 E : ℝ) ^ 2 - (barU1 E 2 1 : ℝ) ^ 2) / ((barD1 E : ℝ) ^ 2 * (barD2 E : ℝ)) by field_simp]
    rw [show (barD3 E : ℝ) / ((barD1 E : ℝ) * (barD2 E : ℝ)) =
        ((barD1 E : ℝ) * (barD3 E : ℝ)) / ((barD1 E : ℝ) ^ 2 * (barD2 E : ℝ)) by field_simp]
    exact div_le_div_of_nonneg_right hge (by positivity)
  have hcomb_gso : ∀ p0 p1 : Int,
      (normSq4 (fun r => p0 * E 0 r + p1 * E 1 r + 1 * E 2 r) : ℝ) / (barD1 E : ℝ) =
        C_r + ((p1 : ℝ) + c_r) ^ 2 * B_r + ((p0 : ℝ) + (p1 : ℝ) * b_r + a_r) ^ 2 := by
    intro p0 p1
    have hv : toVec4R (fun r => p0 * E 0 r + p1 * E 1 r + 1 * E 2 r) =
        fun r => ((p0 : ℝ) + (p1 : ℝ) * b_r + a_r) * bstar0 E r +
          ((p1 : ℝ) + c_r) * bstar1 E r + (1 : ℝ) * bstar2 E r := by
      ext r
      have hnu10 : barNu E 1 0 = dot4 (E 1) (E 0) := rfl
      have hnu20 : barNu E 2 0 = dot4 (E 2) (E 0) := rfl
      have hnu21 : barNu E 2 1 = barU1 E 2 1 := rfl
      simp only [toVec4R, Int.cast_add, Int.cast_mul, Int.cast_one, one_mul,
        bstar0, bstar1, bstar2, b_r, c_r, a_r, hnu10, hnu20, hnu21]
      field_simp; ring
    rw [normSq4_cast, hv, normSq4R_linComb3 _ _ _ _ _ _ h10 h20 h21, hn0, hn1, hn2]
    simp only [B_r, C_r]; field_simp; ring
  have hC2 : 1 ≤ C_r + c_r ^ 2 * B_r + a_r ^ 2 := by
    have h := hcomb_gso 0 0; simp only [Int.cast_zero, zero_mul, zero_add] at h
    rw [← h, le_div_iff₀ hA, one_mul]
    have hm : barD1 E ≤ normSq4 (fun r => 1 * E 2 r) := by
      simpa using hE_min 0 0 1 (Or.inr (Or.inr (by decide)))
    exact_mod_cast hm
  have hC3 : 1 ≤ C_r + (1 - c_r) ^ 2 * B_r + (a_r - b_r) ^ 2 := by
    have h := hcomb_gso 0 (-1)
    have heq : ((-1 : Int) : ℝ) + c_r = -(1 - c_r) := by push_cast; ring
    have heq2 : ((0 : Int) : ℝ) + ((-1 : Int) : ℝ) * b_r + a_r = a_r - b_r := by push_cast; ring
    rw [heq, heq2, neg_sq] at h
    rw [← h, le_div_iff₀ hA, one_mul]
    exact_mod_cast hE_min 0 (-1) 1 (Or.inr (Or.inr (by decide)))
  have hC4 : 1 ≤ C_r + (1 - c_r) ^ 2 * B_r + (a_r - b_r + 1) ^ 2 := by
    have h := hcomb_gso 1 (-1)
    have heq : ((-1 : Int) : ℝ) + c_r = -(1 - c_r) := by push_cast; ring
    have heq2 : ((1 : Int) : ℝ) + ((-1 : Int) : ℝ) * b_r + a_r = a_r - b_r + 1 := by push_cast; ring
    rw [heq, heq2, neg_sq] at h
    rw [← h, le_div_iff₀ hA, one_mul]
    exact_mod_cast hE_min 1 (-1) 1 (Or.inr (Or.inr (by decide)))
  have hBC := kz3_algebra hb0 hb1 hc0 hc1 ha_pair.1 ha_pair.2 hB hC1 hC2 hC3 hC4
  have hBC_eq : B_r * C_r = (barD3 E : ℝ) / (barD1 E : ℝ) ^ 3 := by
    simp only [B_r, C_r]; field_simp
  rw [hBC_eq, le_div_iff₀ (by positivity)] at hBC
  have hres : ((barD1 E : ℝ) ^ 3) ≤ (2 * (barD3 E : ℝ)) := by linarith
  exact_mod_cast hres

private theorem hermite_3d_from_first_min (f : Fin 3 → Vec4)
    (he0_pos : 0 < normSq4 (f 0))
    (hf_min : ∀ a b c : Int, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      normSq4 (f 0) ≤ normSq4 (fun r => a * f 0 r + b * f 1 r + c * f 2 r)) :
    normSq4 (f 0) ^ 3 ≤ 2 * (gram3 (f 0) (f 1) (f 2)).det := by
  classical
  let projSq (w : Vec4) : Int := normSq4 (f 0) * normSq4 w - dot4 w (f 0) ^ 2
  have hproj_pos : ∀ b c : Int, (b ≠ 0 ∨ c ≠ 0) →
      0 < projSq (fun r => b * f 1 r + c * f 2 r) := by
    intro b c hbc
    set w : Vec4 := fun r => b * f 1 r + c * f 2 r
    have hnn : 0 ≤ projSq w := by
      have := dot4_sq_le w (f 0); dsimp only [projSq]; linarith
    by_contra hle
    have h0 : projSq w = 0 := by omega
    have hzero : normSq4 (fun r => (-dot4 w (f 0)) * f 0 r + (normSq4 (f 0) * b) * f 1 r +
        (normSq4 (f 0) * c) * f 2 r) = 0 := by
      have hvec : (fun r => (-dot4 w (f 0)) * f 0 r + (normSq4 (f 0) * b) * f 1 r +
          (normSq4 (f 0) * c) * f 2 r) = fun r => normSq4 (f 0) * w r - dot4 w (f 0) * f 0 r := by
        ext r; simp only [w]; ring
      rw [hvec, normSq4_orth_proj (f 0) w]
      change normSq4 (f 0) * projSq w = 0
      rw [h0]; ring
    have hne : (-dot4 w (f 0)) ≠ 0 ∨ (normSq4 (f 0) * b) ≠ 0 ∨ (normSq4 (f 0) * c) ≠ 0 := by
      rcases hbc with hb | hc
      · right; left; exact mul_ne_zero he0_pos.ne' hb
      · right; right; exact mul_ne_zero he0_pos.ne' hc
    have hmin := hf_min (-dot4 w (f 0)) (normSq4 (f 0) * b) (normSq4 (f 0) * c) hne
    omega
  have hex1 : ∃ n : Nat, ∃ b c : Int, (b ≠ 0 ∨ c ≠ 0) ∧
      projSq (fun r => b * f 1 r + c * f 2 r) = n :=
    ⟨(projSq (f 1)).toNat, 1, 0, Or.inl (by decide), by
      have h0 : 0 < projSq (f 1) := by simpa using hproj_pos 1 0 (Or.inl (by decide))
      have heq : (fun r => (1 : Int) * f 1 r + 0 * f 2 r) = f 1 := by ext r; ring
      rw [heq]; exact (Int.toNat_of_nonneg (le_of_lt h0)).symm⟩
  let m1 := Nat.find hex1
  have hm1_spec := Nat.find_spec hex1
  have hm1_min : ∀ b c : Int, (b ≠ 0 ∨ c ≠ 0) →
      (m1 : Int) ≤ projSq (fun r => b * f 1 r + c * f 2 r) := by
    intro b c hbc
    have hpos := hproj_pos b c hbc
    have hle := Nat.find_min' hex1 (m := (projSq (fun r => b * f 1 r + c * f 2 r)).toNat)
      ⟨b, c, hbc, (Int.toNat_of_nonneg (le_of_lt hpos)).symm⟩
    omega
  rcases hm1_spec with ⟨b1, c1, hbc1, hproj1⟩
  have hprim1 : IsPrimitive ![b1, c1] := by
    refine ⟨fun h0 => hbc1.elim (fun h => h (by simpa using congrFun h0 0))
      (fun h => h (by simpa using congrFun h0 1)), ?_⟩
    intro d hd1 hdvd
    rcases hdvd 0 with ⟨b2, hb2⟩; rcases hdvd 1 with ⟨c2, hc2⟩
    have hb2' : b1 = d * b2 := hb2; have hc2' : c1 = d * c2 := hc2
    have hbc2 : b2 ≠ 0 ∨ c2 ≠ 0 := by
      rcases hbc1 with hb | hc
      · left; intro h; apply hb; rw [hb2', h]; ring
      · right; intro h; apply hc; rw [hc2', h]; ring
    have hsq : projSq (fun r => b1 * f 1 r + c1 * f 2 r) =
        d ^ 2 * projSq (fun r => b2 * f 1 r + c2 * f 2 r) := by
      have : (fun r => b1 * f 1 r + c1 * f 2 r) = fun r => d * (b2 * f 1 r + c2 * f 2 r) := by
        ext r; rw [hb2', hc2']; ring
      rw [this]; dsimp only [projSq]; unfold normSq4 dot4; ring
    have hmin2 := hm1_min b2 c2 hbc2
    have hpos2 := hproj_pos b2 c2 hbc2
    have hd2' : 4 ≤ d ^ 2 := by nlinarith only [hd1]
    nlinarith only [hproj1, hsq, hmin2, hpos2, hd2']
  rcases prim_unimodular_2 b1 c1 hprim1 with ⟨p1, q1, hpq1⟩
  let U1 : Matrix (Fin 3) (Fin 3) Int := !![1, 0, 0; 0, b1, -q1; 0, c1, p1]
  have hU1det : U1.det = 1 := by simp [U1, Matrix.det_fin_three]; linarith
  let g0 : Vec4 := f 0
  let g1 : Vec4 := fun r => b1 * f 1 r + c1 * f 2 r
  let g2 : Vec4 := fun r => (-q1) * f 1 r + p1 * f 2 r
  let q10 : Int := roundDiv (dot4 g1 g0) (normSq4 g0)
  let e1' : Vec4 := fun r => g1 r - q10 * g0 r
  let s1 : Int := if 0 ≤ dot4 e1' g0 then 1 else -1
  let e1 : Vec4 := fun r => s1 * e1' r
  have hs1sq : s1 ^ 2 = 1 := by dsimp [s1]; split_ifs <;> decide
  have he1_proj : projSq e1 = projSq g1 := by
    dsimp only [projSq, e1, e1']
    have : normSq4 (f 0) * normSq4 (fun r => s1 * (g1 r - q10 * g0 r)) -
        dot4 (fun r => s1 * (g1 r - q10 * g0 r)) (f 0) ^ 2 =
        s1 ^ 2 * (normSq4 (f 0) * normSq4 g1 - dot4 g1 (f 0) ^ 2) := by
      unfold normSq4 dot4 g0; ring
    rw [this, hs1sq, one_mul]
  have he1_d2 : 0 < projSq e1 := by rw [he1_proj]; exact hproj_pos b1 c1 hbc1
  let u21_raw : Int := normSq4 g0 * dot4 g2 e1 - dot4 g2 g0 * dot4 e1 g0
  let q21 : Int := roundDiv u21_raw (projSq e1)
  let e2a : Vec4 := fun r => g2 r - q21 * e1 r
  let u21a : Int := normSq4 g0 * dot4 e2a e1 - dot4 e2a g0 * dot4 e1 g0
  let s2 : Int := if 0 ≤ u21a then 1 else -1
  have hs2sq : s2 ^ 2 = 1 := by dsimp [s2]; split_ifs <;> decide
  let e2b : Vec4 := fun r => s2 * e2a r
  let q20 : Int := roundDiv (dot4 e2b g0) (normSq4 g0)
  let e2 : Vec4 := fun r => e2b r - q20 * g0 r
  let E : Mat4 := fun j => match j with | 0 => g0 | 1 => e1 | 2 => e2 | 3 => 0
  have hE_unimod : ∃ V : Matrix (Fin 3) (Fin 3) Int, V.det ^ 2 = 1 ∧ V 1 0 = 0 ∧ V 2 0 = 0 ∧
      (∀ r, E 0 r = V 0 0 * f 0 r + V 1 0 * f 1 r + V 2 0 * f 2 r) ∧
      (∀ r, E 1 r = V 0 1 * f 0 r + V 1 1 * f 1 r + V 2 1 * f 2 r) ∧
      (∀ r, E 2 r = V 0 2 * f 0 r + V 1 2 * f 1 r + V 2 2 * f 2 r) := by
    let V1 : Matrix (Fin 3) (Fin 3) Int := !![1, -s1 * q10, 0; 0, s1, 0; 0, 0, 1]
    let V2 : Matrix (Fin 3) (Fin 3) Int := !![1, 0, -q20; 0, 1, -s2 * q21; 0, 0, s2]
    let V := U1 * V1 * V2
    refine ⟨V, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_mul, hU1det]
      have hV1 : V1.det = s1 := by simp [V1, Matrix.det_fin_three]
      have hV2 : V2.det = s2 := by simp [V2, Matrix.det_fin_three]
      rw [hV1, hV2]; linear_combination (s2 ^ 2) * hs1sq + hs2sq
    · simp [V, U1, V1, V2, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [V, U1, V1, V2, Matrix.mul_apply, Fin.sum_univ_three]
    · intro r; simp [V, U1, V1, V2, E, g0]
    · intro r; simp [V, U1, V1, V2, E, e1, e1', g1, g0]; ring
    · intro r; simp [V, U1, V1, V2, E, e2, e2b, e2a, e1, e1', g2, g1, g0]; ring
  rcases hE_unimod with ⟨V, hVdet, hV10, hV20, hE0, hE1, hE2⟩
  have hE_d1 : 0 < barD1 E := he0_pos
  have hE_d2 : barD2 E = projSq e1 := by
    unfold barD2 barU1 gram projSq; dsimp only [E, g0, normSq4]; ring
  have hE_d2_pos : 0 < barD2 E := by rw [hE_d2]; exact he1_d2
  have hE_d3 : barD3 E = (gram3 (f 0) (f 1) (f 2)).det := by
    rw [← gram3_det_eq_barD3 E hE_d1]
    have h := gram3_det_unimodular (f 0) (f 1) (f 2) V
    have hEeq : gram3 (E 0) (E 1) (E 2) =
        gram3 (fun r => V 0 0 * f 0 r + V 1 0 * f 1 r + V 2 0 * f 2 r)
              (fun r => V 0 1 * f 0 r + V 1 1 * f 1 r + V 2 1 * f 2 r)
              (fun r => V 0 2 * f 0 r + V 1 2 * f 1 r + V 2 2 * f 2 r) := by
      congr 1
      · ext r; exact hE0 r
      · ext r; exact hE1 r
      · ext r; exact hE2 r
    rw [hEeq, h, hVdet, one_mul]
  have hE_min : ∀ a b c : Int, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      barD1 E ≤ normSq4 (fun r => a * E 0 r + b * E 1 r + c * E 2 r) := by
    intro a b c habc
    set A0 := a * V 0 0 + b * V 0 1 + c * V 0 2
    set A1 := a * V 1 0 + b * V 1 1 + c * V 1 2
    set A2 := a * V 2 0 + b * V 2 1 + c * V 2 2
    have hcomb : (fun r => a * E 0 r + b * E 1 r + c * E 2 r) =
        fun r => A0 * f 0 r + A1 * f 1 r + A2 * f 2 r := by
      ext r; rw [hE0 r, hE1 r, hE2 r]; simp only [A0, A1, A2]; ring
    have hA : A0 ≠ 0 ∨ A1 ≠ 0 ∨ A2 ≠ 0 := by
      by_contra h0; push Not at h0
      let w : Fin 3 → Int := ![a, b, c]
      have hVw : V.mulVec w = 0 := by
        ext i; fin_cases i
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, w, A0, mul_comm] using h0.1
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, w, A1, mul_comm] using h0.2.1
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, w, A2, mul_comm] using h0.2.2
      have hVne : V.det ≠ 0 := by intro h; rw [h] at hVdet; norm_num at hVdet
      have hw0 : w = 0 := mulVec_eq_zero_of_det_ne_zero hVne hVw
      exact habc.elim (fun h => h (by simpa [w] using congrFun hw0 0))
        (fun h => h.elim (fun h => h (by simpa [w] using congrFun hw0 1))
          (fun h => h (by simpa [w] using congrFun hw0 2)))
    rw [hcomb]; exact hf_min A0 A1 A2 hA
  have hE_proj2 : barD2 E ≤ barU1 E 2 2 := by
    have he2_proj : barU1 E 2 2 = projSq (fun r => V 1 2 * f 1 r + V 2 2 * f 2 r) := by
      have h1 : barU1 E 2 2 = projSq (E 2) := barU1_diag_eq_projSq E
      rw [h1]
      set u : Vec4 := fun r => V 1 2 * f 1 r + V 2 2 * f 2 r
      have h2 : E 2 = fun r => V 0 2 * f 0 r + u r := by ext r; rw [hE2 r]; simp only [u]; ring
      rw [h2]; exact projSq_add_mul (f 0) u (V 0 2)
    have hV12 : V 1 2 ≠ 0 ∨ V 2 2 ≠ 0 := by
      by_contra h0; push Not at h0
      have hdet0 : V.det = 0 := by simp [Matrix.det_fin_three, hV10, hV20, h0.1, h0.2]
      rw [hdet0] at hVdet; norm_num at hVdet
    rw [hE_d2, he1_proj, hproj1, he2_proj]
    exact hm1_min (V 1 2) (V 2 2) hV12
  have hb_nonneg : 0 ≤ dot4 (E 1) (E 0) := by
    change 0 ≤ dot4 (fun r => s1 * e1' r) g0
    rw [dot4_scale_left]
    dsimp only [s1]; split_ifs with h <;> nlinarith only [h]
  have hb_le : 2 * dot4 (E 1) (E 0) ≤ barD1 E := by
    have hspec := roundDiv_spec (a := dot4 g1 g0) he0_pos
    have heq : dot4 e1' g0 = dot4 g1 g0 - q10 * normSq4 g0 := dot4_sub_left g1 g0 g0 q10
    have heq2 : dot4 (E 1) (E 0) = |dot4 e1' g0| := by
      change dot4 (fun r => s1 * e1' r) g0 = |dot4 e1' g0|
      rw [dot4_scale_left]; dsimp only [s1]; split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (by omega)]; ring
    rw [heq2]; rw [← heq] at hspec; rw [abs_mul, abs_of_pos (by decide : (0 : Int) < 2)] at hspec
    exact hspec
  have hbarU1_e2 : barU1 E 2 1 = s2 * u21a := by
    change normSq4 g0 * dot4 (fun r => s2 * e2a r - q20 * g0 r) e1 -
        dot4 (fun r => s2 * e2a r - q20 * g0 r) g0 * dot4 e1 g0 = s2 * u21a
    exact barU1_sub_col0 g0 e1 e2a s2 q20
  have hc_nonneg : 0 ≤ barU1 E 2 1 := by
    rw [hbarU1_e2]; dsimp only [s2]; split_ifs with h <;> nlinarith only [h]
  have hc_le : 2 * barU1 E 2 1 ≤ barD2 E := by
    have hspec := roundDiv_spec (a := u21_raw) he1_d2
    have heq : u21a = u21_raw - q21 * projSq e1 := barU1_sub_col1 g0 e1 g2 q21
    have heq2 : barU1 E 2 1 = |u21a| := by
      rw [hbarU1_e2]; dsimp only [s2]; split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (by omega)]; ring
    rw [heq2, hE_d2]; rw [← heq] at hspec
    rw [abs_mul, abs_of_pos (by decide : (0 : Int) < 2)] at hspec
    exact hspec
  have ha_abs : |2 * dot4 (E 2) (E 0)| ≤ barD1 E := by
    have hspec := roundDiv_spec (a := dot4 e2b g0) he0_pos
    have heq : dot4 (E 2) (E 0) = dot4 e2b g0 - q20 * normSq4 g0 := dot4_sub_left e2b g0 g0 q20
    rw [heq]; exact hspec
  rw [← hE_d3]
  exact kz3_of_reduced_basis E hE_d1 hE_d2_pos hE_min hE_proj2 hb_nonneg hb_le hc_nonneg hc_le ha_abs

/-- Minimum squared norm of a nonzero integer combination of 3 linearly independent vectors in `ℤ^4`
satisfies `lam^3 ≤ 2 * (gram3 v0 v1 v2).det` (`γ_3 = 2^(1/3)`). -/
theorem hermite_3d_in_Z4 (v0 v1 v2 : Vec4) (hd3 : 0 < (gram3 v0 v1 v2).det)
    (lam : Int) (hlam0 : 0 ≤ lam)
    (hlam_le : ∀ x y z : Int, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
      lam ≤ normSq4 (fun r => x * v0 r + y * v1 r + z * v2 r)) :
    lam ^ 3 ≤ 2 * (gram3 v0 v1 v2).det := by
  have hnz : ∀ x y z : Int, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
      0 < normSq4 (fun r => x * v0 r + y * v1 r + z * v2 r) := by
    intro x y z hxyz
    have hne : (fun r => x * v0 r + y * v1 r + z * v2 r) ≠ 0 := by
      intro h0
      let G := gram3 v0 v1 v2
      let c : Fin 3 → Int := ![x, y, z]
      have h0r : ∀ r : Fin 4, x * v0 r + y * v1 r + z * v2 r = 0 := fun r => congrFun h0 r
      have hGc : G.mulVec c = 0 := by
        ext i
        fin_cases i <;> dsimp <;>
          simp only [G, c, gram3, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, dot4, Pi.zero_apply]
        · linear_combination v0 0 * h0r 0 + v0 1 * h0r 1 + v0 2 * h0r 2 + v0 3 * h0r 3
        · linear_combination v1 0 * h0r 0 + v1 1 * h0r 1 + v1 2 * h0r 2 + v1 3 * h0r 3
        · linear_combination v2 0 * h0r 0 + v2 1 * h0r 1 + v2 2 * h0r 2 + v2 3 * h0r 3
      have hmul : ∀ i : Fin 3, G.det * c i = 0 := fun i => by
        have h1 := congrFun (congrArg G.adjugate.mulVec hGc) i
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_zero] at h1
        simpa using h1
      have hGne : G.det ≠ 0 := hd3.ne'
      have hx : x = 0 := by rcases mul_eq_zero.mp (hmul 0) with h | h; exact absurd h hGne; simpa [c] using h
      have hy : y = 0 := by rcases mul_eq_zero.mp (hmul 1) with h | h; exact absurd h hGne; simpa [c] using h
      have hz : z = 0 := by rcases mul_eq_zero.mp (hmul 2) with h | h; exact absurd h hGne; simpa [c] using h
      exact hxyz.elim (fun h => h hx) (fun h => h.elim (fun h => h hy) (fun h => h hz))
    have hnn := normSq4_nonneg (fun r => x * v0 r + y * v1 r + z * v2 r)
    by_contra hle
    exact hne ((normSq4_eq_zero_iff _).mp (by omega))
  have hex0 : ∃ n : Nat, ∃ x y z : Int, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      normSq4 (fun r => x * v0 r + y * v1 r + z * v2 r) = n :=
    ⟨(normSq4 v0).toNat, 1, 0, 0, Or.inl (by decide), by
      have h0 : 0 < normSq4 v0 := by simpa using hnz 1 0 0 (Or.inl (by decide))
      have heq : (fun r => (1 : Int) * v0 r + 0 * v1 r + 0 * v2 r) = v0 := by ext r; ring
      rw [heq]; exact (Int.toNat_of_nonneg (le_of_lt h0)).symm⟩
  classical
  let m0 := Nat.find hex0
  have hm0_spec := Nat.find_spec hex0
  have hm0_min : ∀ x y z : Int, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
      (m0 : Int) ≤ normSq4 (fun r => x * v0 r + y * v1 r + z * v2 r) := by
    intro x y z hxyz
    have hpos := hnz x y z hxyz
    have hle := Nat.find_min' hex0 (m := (normSq4 (fun r => x * v0 r + y * v1 r + z * v2 r)).toNat)
      ⟨x, y, z, hxyz, (Int.toNat_of_nonneg (le_of_lt hpos)).symm⟩
    omega
  rcases hm0_spec with ⟨x0, y0, z0, hxyz0, hnorm0⟩
  have hprim0 : IsPrimitive ![x0, y0, z0] := by
    refine ⟨fun h0 => hxyz0.elim (fun h => h (by simpa using congrFun h0 0))
      (fun h => h.elim (fun h => h (by simpa using congrFun h0 1))
        (fun h => h (by simpa using congrFun h0 2))), ?_⟩
    intro d hd1 hdvd
    rcases hdvd 0 with ⟨x1, hx1⟩; rcases hdvd 1 with ⟨y1, hy1⟩; rcases hdvd 2 with ⟨z1, hz1⟩
    have hx1' : x0 = d * x1 := hx1; have hy1' : y0 = d * y1 := hy1; have hz1' : z0 = d * z1 := hz1
    have hxyz1 : x1 ≠ 0 ∨ y1 ≠ 0 ∨ z1 ≠ 0 := by
      rcases hxyz0 with hx | hy | hz
      · left; intro h; apply hx; rw [hx1', h]; ring
      · right; left; intro h; apply hy; rw [hy1', h]; ring
      · right; right; intro h; apply hz; rw [hz1', h]; ring
    have hsq : normSq4 (fun r => x0 * v0 r + y0 * v1 r + z0 * v2 r) =
        d ^ 2 * normSq4 (fun r => x1 * v0 r + y1 * v1 r + z1 * v2 r) := by
      have : (fun r => x0 * v0 r + y0 * v1 r + z0 * v2 r) =
          fun r => d * (x1 * v0 r + y1 * v1 r + z1 * v2 r) := by ext r; rw [hx1', hy1', hz1']; ring
      rw [this]; unfold normSq4 dot4; ring
    have hmin1 := hm0_min x1 y1 z1 hxyz1
    have hpos1 := hnz x1 y1 z1 hxyz1
    have hd2' : 4 ≤ d ^ 2 := by nlinarith only [hd1]
    nlinarith only [hnorm0, hsq, hmin1, hpos1, hd2']
  rcases prim_unimodular_3 ![x0, y0, z0] hprim0 with ⟨U0, hU0det, hU0col⟩
  let f : Fin 3 → Vec4 := fun j r => U0 0 j * v0 r + U0 1 j * v1 r + U0 2 j * v2 r
  have hf0_eq : f 0 = fun r => x0 * v0 r + y0 * v1 r + z0 * v2 r := by
    ext r; simp only [f, hU0col 0, hU0col 1, hU0col 2]; rfl
  have hf_det : (gram3 (f 0) (f 1) (f 2)).det = (gram3 v0 v1 v2).det := by
    have := gram3_det_unimodular v0 v1 v2 U0
    rw [hU0det] at this; simpa [f] using this
  have hf_min : ∀ a b c : Int, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      normSq4 (f 0) ≤ normSq4 (fun r => a * f 0 r + b * f 1 r + c * f 2 r) := by
    intro a b c habc
    set X := a * U0 0 0 + b * U0 0 1 + c * U0 0 2
    set Y := a * U0 1 0 + b * U0 1 1 + c * U0 1 2
    set Z := a * U0 2 0 + b * U0 2 1 + c * U0 2 2
    have hcomb : (fun r => a * f 0 r + b * f 1 r + c * f 2 r) =
        fun r => X * v0 r + Y * v1 r + Z * v2 r := by
      ext r; simp only [f, X, Y, Z]; ring
    have hXYZ : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0 := by
      by_contra h0; push Not at h0
      let w : Fin 3 → Int := ![a, b, c]
      have hUw : U0.mulVec w = 0 := by
        ext i; fin_cases i
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, w, X, mul_comm] using h0.1
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, w, Y, mul_comm] using h0.2.1
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, w, Z, mul_comm] using h0.2.2
      have hw0 : w = 0 := by
        have h1 := congrArg (U0.adjugate.mulVec) hUw
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hU0det, one_smul, Matrix.one_mulVec,
          Matrix.mulVec_zero] at h1
        exact h1
      exact habc.elim (fun h => h (by simpa [w] using congrFun hw0 0))
        (fun h => h.elim (fun h => h (by simpa [w] using congrFun hw0 1))
          (fun h => h (by simpa [w] using congrFun hw0 2)))
    rw [hcomb, hf0_eq, hnorm0]
    exact hm0_min X Y Z hXYZ
  have he0_pos : 0 < normSq4 (f 0) := by rw [hf0_eq]; exact hnz x0 y0 z0 hxyz0
  have hA3 : normSq4 (f 0) ^ 3 ≤ 2 * (gram3 v0 v1 v2).det := by
    rw [← hf_det]; exact hermite_3d_from_first_min f he0_pos hf_min
  have hlam_le_A : lam ≤ normSq4 (f 0) := by
    rw [hf0_eq]; exact hlam_le x0 y0 z0 hxyz0
  have hlam3 : lam ^ 3 ≤ normSq4 (f 0) ^ 3 := pow_le_pow_left₀ hlam0 hlam_le_A 3
  linarith

/-! ## Part 4: Exact 4D Hermite Constant (`γ_4 = √2`) via Mordell's Integer Dual-Lattice Proof -/

theorem exists_lll_4d (basis : Basis 4) (hdet : basis.det ≠ 0) :
    ∃ B : Mat4, ColumnsInLattice (le_refl 4) basis B ∧
      (extractBasis (le_refl 4) B).det ^ 2 = basis.det ^ 2 ∧
      IsLLLPrefix 4 B := by
  suffices h : ∀ (P : Nat) (B : Mat4),
      ColumnsInLattice (le_refl 4) basis B →
      (extractBasis (le_refl 4) B).det ^ 2 = basis.det ^ 2 →
      (lllPotential 4 B).toNat ≤ P →
      ∃ B' : Mat4, ColumnsInLattice (le_refl 4) basis B' ∧
        (extractBasis (le_refl 4) B').det ^ 2 = basis.det ^ 2 ∧
        IsLLLPrefix 4 B' by
    let B0 := embedBasis (le_refl 4) basis
    have hlat0 : ColumnsInLattice (le_refl 4) basis B0 := columnsInLattice_embed (le_refl 4) basis
    have hdet0 : (extractBasis (le_refl 4) B0).det ^ 2 = basis.det ^ 2 := by
      rw [extract_embed]
    exact h (lllPotential 4 B0).toNat B0 hlat0 hdet0 le_rfl
  intro P
  induction P with
  | zero =>
    intro B _ hdetB hP
    have hBdet : (extractBasis (le_refl 4) B).det ≠ 0 := by
      intro h; rw [h] at hdetB; exact hdet (by nlinarith)
    have hpos := lllPotential_pos (by decide : 1 ≤ 4) (le_refl 4) B (rowPadded_four B) hBdet
    omega
  | succ P ih =>
    intro B hlat hdetB hP
    have hBdet : (extractBasis (le_refl 4) B).det ≠ 0 := by
      intro h; rw [h] at hdetB; exact hdet (by nlinarith)
    have hd := barD_pos (by decide : 1 ≤ 4) (le_refl 4) B (rowPadded_four B) hBdet
    let q10 := roundDiv (barNu B 1 0) (barD B 1)
    let B1 := colSub B 1 0 q10
    let q21 := roundDiv (barNu B1 2 1) (barD B1 2)
    let B2a := colSub B1 2 1 q21
    let q20 := roundDiv (barNu B2a 2 0) (barD B2a 1)
    let B2 := colSub B2a 2 0 q20
    let q32 := roundDiv (barNu B2 3 2) (barD B2 3)
    let B3a := colSub B2 3 2 q32
    let q31 := roundDiv (barNu B3a 3 1) (barD B3a 2)
    let B3b := colSub B3a 3 1 q31
    let q30 := roundDiv (barNu B3b 3 0) (barD B3b 1)
    let B3 := colSub B3b 3 0 q30
    have hD1 : ∀ p, barD B1 p = barD B p := fun p => barD_colSub B 1 0 (by decide) q10 p
    have hD2a : ∀ p, barD B2a p = barD B p := fun p => by rw [barD_colSub B1 2 1 (by decide) q21 p, hD1]
    have hD2 : ∀ p, barD B2 p = barD B p := fun p => by rw [barD_colSub B2a 2 0 (by decide) q20 p, hD2a]
    have hD3a : ∀ p, barD B3a p = barD B p := fun p => by rw [barD_colSub B2 3 2 (by decide) q32 p, hD2]
    have hD3b : ∀ p, barD B3b p = barD B p := fun p => by rw [barD_colSub B3a 3 1 (by decide) q31 p, hD3a]
    have hD3 : ∀ p, barD B3 p = barD B p := fun p => by rw [barD_colSub B3b 3 0 (by decide) q30 p, hD3b]
    have hlat1 : ColumnsInLattice (le_refl 4) basis B1 :=
      columnsInLattice_colSub (le_refl 4) basis B hlat 1 0 (by decide) (by decide) q10
    have hlat2a : ColumnsInLattice (le_refl 4) basis B2a :=
      columnsInLattice_colSub (le_refl 4) basis B1 hlat1 2 1 (by decide) (by decide) q21
    have hlat2 : ColumnsInLattice (le_refl 4) basis B2 :=
      columnsInLattice_colSub (le_refl 4) basis B2a hlat2a 2 0 (by decide) (by decide) q20
    have hlat3a : ColumnsInLattice (le_refl 4) basis B3a :=
      columnsInLattice_colSub (le_refl 4) basis B2 hlat2 3 2 (by decide) (by decide) q32
    have hlat3b : ColumnsInLattice (le_refl 4) basis B3b :=
      columnsInLattice_colSub (le_refl 4) basis B3a hlat3a 3 1 (by decide) (by decide) q31
    have hlat3 : ColumnsInLattice (le_refl 4) basis B3 :=
      columnsInLattice_colSub (le_refl 4) basis B3b hlat3b 3 0 (by decide) (by decide) q30
    have hdet3 : (extractBasis (le_refl 4) B3).det ^ 2 = basis.det ^ 2 := by
      rw [det_colSub (le_refl 4) B3b 3 0 (by decide) (by decide) (by decide) q30,
          det_colSub (le_refl 4) B3a 3 1 (by decide) (by decide) (by decide) q31,
          det_colSub (le_refl 4) B2 3 2 (by decide) (by decide) (by decide) q32,
          det_colSub (le_refl 4) B2a 2 0 (by decide) (by decide) (by decide) q20,
          det_colSub (le_refl 4) B1 2 1 (by decide) (by decide) (by decide) q21,
          det_colSub (le_refl 4) B 1 0 (by decide) (by decide) (by decide) q10]
      exact hdetB
    have hP3 : lllPotential 4 B3 = lllPotential 4 B := by
      simp [lllPotential, hD3]
    have hsr3 : ∀ i j : Fin 4, j.val < i.val → i.val < 4 → |2 * barNu B3 i j| ≤ barD B3 ⟨j.val + 1, by omega⟩ := by
      intro i j hji _
      have hd1 := hd 1 (by decide); have hd2 := hd 2 (by decide); have hd3 := hd 3 (by decide)
      have hs10 : |2 * barNu B1 1 0| ≤ barD B 1 := by
        rw [barNu_colSub_eq B 1 0 (by decide) q10]; exact roundDiv_spec hd1
      have hs21 : |2 * barNu B2a 2 1| ≤ barD B 2 := by
        rw [barNu_colSub_eq B1 2 1 (by decide) q21, hD1]
        have h := roundDiv_spec (a := barNu B1 2 1) (b := barD B1 2) (by rw [hD1]; exact hd2)
        simpa [q21, hD1] using h
      have hs20 : |2 * barNu B2 2 0| ≤ barD B 1 := by
        rw [barNu_colSub_eq B2a 2 0 (by decide) q20, hD2a]
        have h := roundDiv_spec (a := barNu B2a 2 0) (b := barD B2a 1) (by rw [hD2a]; exact hd1)
        simpa [q20, hD2a] using h
      have hs32 : |2 * barNu B3a 3 2| ≤ barD B 3 := by
        rw [barNu_colSub_eq B2 3 2 (by decide) q32, hD2]
        have h := roundDiv_spec (a := barNu B2 3 2) (b := barD B2 3) (by rw [hD2]; exact hd3)
        simpa [q32, hD2] using h
      have hs31 : |2 * barNu B3b 3 1| ≤ barD B 2 := by
        rw [barNu_colSub_eq B3a 3 1 (by decide) q31, hD3a]
        have h := roundDiv_spec (a := barNu B3a 3 1) (b := barD B3a 2) (by rw [hD3a]; exact hd2)
        simpa [q31, hD3a] using h
      have hs30 : |2 * barNu B3 3 0| ≤ barD B 1 := by
        rw [barNu_colSub_eq B3b 3 0 (by decide) q30, hD3b]
        have h := roundDiv_spec (a := barNu B3b 3 0) (b := barD B3b 1) (by rw [hD3b]; exact hd1)
        simpa [q30, hD3b] using h
      rw [hD3]
      fin_cases i <;> fin_cases j <;> dsimp at hji ⊢ <;> try (exfalso; omega)
      · rw [barNu_colSub_prefix B3b 3 0 1 0 (by decide) (by decide) q30,
            barNu_colSub_prefix B3a 3 1 1 0 (by decide) (by decide) q31,
            barNu_colSub_prefix B2 3 2 1 0 (by decide) (by decide) q32,
            barNu_colSub_prefix B2a 2 0 1 0 (by decide) (by decide) q20,
            barNu_colSub_prefix B1 2 1 1 0 (by decide) (by decide) q21]
        exact hs10
      · rw [barNu_colSub_prefix B3b 3 0 2 0 (by decide) (by decide) q30,
            barNu_colSub_prefix B3a 3 1 2 0 (by decide) (by decide) q31,
            barNu_colSub_prefix B2 3 2 2 0 (by decide) (by decide) q32]
        exact hs20
      · rw [barNu_colSub_prefix B3b 3 0 2 1 (by decide) (by decide) q30,
            barNu_colSub_prefix B3a 3 1 2 1 (by decide) (by decide) q31,
            barNu_colSub_prefix B2 3 2 2 1 (by decide) (by decide) q32,
            barNu_colSub_gt B2a 2 0 1 (by decide) (by decide) q20]
        exact hs21
      · exact hs30
      · rw [barNu_colSub_gt B3b 3 0 1 (by decide) (by decide) q30]; exact hs31
      · rw [barNu_colSub_gt B3b 3 0 2 (by decide) (by decide) q30,
            barNu_colSub_gt B3a 3 1 2 (by decide) (by decide) q31]; exact hs32
    by_cases hlov : ∀ i : Fin 4, 1 ≤ i.val → i.val < 4 →
        3 * barD B3 ⟨i.val, by omega⟩ ^ 2 ≤
          4 * (barD B3 ⟨i.val - 1, by omega⟩ * barD B3 ⟨i.val + 1, by omega⟩ + barNu B3 i ⟨i.val - 1, by omega⟩ ^ 2)
    · exact ⟨B3, hlat3, hdet3, hsr3, hlov⟩
    · push Not at hlov
      rcases hlov with ⟨m, hm1, hmk, hfail⟩
      let B4 := colSwap B3 ⟨m.val - 1, by omega⟩ m
      have hB3det : (extractBasis (le_refl 4) B3).det ≠ 0 := by
        intro h; rw [h] at hdet3; exact hdet (by nlinarith)
      have hPdec : 4 * lllPotential 4 B4 < 3 * lllPotential 4 B3 :=
        lllPotential_colSwap (by decide : 1 ≤ 4) (le_refl 4) B3 (rowPadded_four B3) hB3det m hm1 hmk hfail
      have hlat4 : ColumnsInLattice (le_refl 4) basis B4 :=
        columnsInLattice_colSwap (le_refl 4) basis B3 hlat3 ⟨m.val - 1, by omega⟩ m (by dsimp; omega) hmk
      have hdet4 : (extractBasis (le_refl 4) B4).det ^ 2 = basis.det ^ 2 := by
        have hne : (⟨m.val - 1, by omega⟩ : Fin 4) ≠ m := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [det_colSwap (le_refl 4) B3 ⟨m.val - 1, by omega⟩ m (by dsimp; omega) hmk hne, neg_sq]
        exact hdet3
      have hB4det : (extractBasis (le_refl 4) B4).det ≠ 0 := by
        intro h; rw [h] at hdet4; exact hdet (by nlinarith)
      have hP4pos := lllPotential_pos (by decide : 1 ≤ 4) (le_refl 4) B4 (rowPadded_four B4) hB4det
      have hP3pos := lllPotential_pos (by decide : 1 ≤ 4) (le_refl 4) B3 (rowPadded_four B3) hB3det
      have hPlt : (lllPotential 4 B4).toNat ≤ P := by omega
      exact ih B4 hlat4 hdet4 hPlt

private theorem lam1Sq4_exists (basis : Basis 4) (hdet : basis.det ≠ 0) :
    ∃ n : Nat, ∃ v : Vector 4, v ≠ 0 ∧ InLattice basis v ∧ squaredNorm v = n := by
  refine ⟨(squaredNorm (fun i => basis i 0)).toNat, fun i => basis i 0, ?_, ?_, ?_⟩
  · intro h0
    have : basis.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => congrFun h0 i)
    exact hdet this
  · refine ⟨fun j => if j = 0 then 1 else 0, fun i => by simp⟩
  · have hnn : 0 ≤ squaredNorm (fun i => basis i 0) := by
      unfold squaredNorm; exact Finset.sum_nonneg fun i _ => sq_nonneg _
    exact (Int.toNat_of_nonneg hnn).symm

/-- Shortest nonzero squared norm of a full-rank 4×4 integer lattice. -/
noncomputable def lam1Sq4 (basis : Basis 4) (hdet : basis.det ≠ 0) : Nat := by
  classical exact Nat.find (lam1Sq4_exists basis hdet)

theorem lam1Sq4_spec (basis : Basis 4) (hdet : basis.det ≠ 0) :
    (∃ v : Vector 4, v ≠ 0 ∧ InLattice basis v ∧ squaredNorm v = lam1Sq4 basis hdet) ∧
    (∀ v : Vector 4, v ≠ 0 → InLattice basis v → (lam1Sq4 basis hdet : Int) ≤ squaredNorm v) := by
  classical
  refine ⟨Nat.find_spec (lam1Sq4_exists basis hdet), fun v hv hlat => ?_⟩
  have hpos : 0 < squaredNorm v := by
    have hnn : 0 ≤ squaredNorm v := Finset.sum_nonneg fun i _ => sq_nonneg _
    by_contra hle
    have h0 : squaredNorm v = 0 := by omega
    apply hv; ext i
    have hi : v i ^ 2 ≤ squaredNorm v :=
      Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    change v i = 0; nlinarith
  have hle : lam1Sq4 basis hdet ≤ (squaredNorm v).toNat :=
    Nat.find_min' (lam1Sq4_exists basis hdet) ⟨v, hv, hlat, (Int.toNat_of_nonneg (le_of_lt hpos)).symm⟩
  have hcast : (lam1Sq4 basis hdet : Int) ≤ ((squaredNorm v).toNat : Int) := Int.ofNat_le.mpr hle
  rwa [Int.toNat_of_nonneg (le_of_lt hpos)] at hcast

theorem lam1Sq4_pos (basis : Basis 4) (hdet : basis.det ≠ 0) : 0 < lam1Sq4 basis hdet := by
  rcases (lam1Sq4_spec basis hdet).1 with ⟨v, hv, _, hsq⟩
  by_contra h0
  have h0' : squaredNorm v = 0 := by
    have hnat : lam1Sq4 basis hdet = 0 := Nat.eq_zero_of_not_pos h0
    rw [hsq, hnat]; rfl
  apply hv; ext i
  have hi : v i ^ 2 ≤ squaredNorm v :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  change v i = 0; nlinarith

theorem lam1Sq4_lll_bound (basis : Basis 4) (hdet : basis.det ≠ 0) :
    (lam1Sq4 basis hdet : ℝ) / Real.sqrt |(basis.det : ℝ)| ≤ 3 := by
  rcases exists_lll_4d basis hdet with ⟨B, hlat, hdetB, hlll⟩
  have hBdet : (extractBasis (le_refl 4) B).det ≠ 0 := by
    intro h; rw [h] at hdetB; exact hdet (by nlinarith)
  have hd := barD_pos (by decide : 1 ≤ 4) (le_refl 4) B (rowPadded_four B) hBdet
  have h1 := lll_lovasz_half (by decide : 1 ≤ 4) (le_refl 4) B (rowPadded_four B) hBdet hlll 1 (by decide) (by decide)
  have h2 := lll_lovasz_half (by decide : 1 ≤ 4) (le_refl 4) B (rowPadded_four B) hBdet hlll 2 (by decide) (by decide)
  have h3 := lll_lovasz_half (by decide : 1 ≤ 4) (le_refl 4) B (rowPadded_four B) hBdet hlll 3 (by decide) (by decide)
  have hd4_eq : barD B 4 = basis.det ^ 2 := by
    have h4 := barD_eq_det_sq (by decide : 1 ≤ 4) (le_refl 4) B (rowPadded_four B)
    change barD B 4 = (extractBasis (le_refl 4) B).det ^ 2 at h4
    rw [h4, hdetB]
  have hd1 := hd 1 (by decide); have hd2 := hd 2 (by decide); have hd3 := hd 3 (by decide)
  change barD B 1 ^ 2 ≤ 2 * (1 * barD B 2) at h1
  change barD B 2 ^ 2 ≤ 2 * (barD B 1 * barD B 3) at h2
  change barD B 3 ^ 2 ≤ 2 * (barD B 2 * barD B 4) at h3
  have hpow : barD B 1 ^ 4 ≤ 64 * basis.det ^ 2 := by
    rw [← hd4_eq]
    have hmul : (barD B 1 ^ 2) ^ 3 * (barD B 2 ^ 2) ^ 2 * (barD B 3 ^ 2) ≤
        (2 * (1 * barD B 2)) ^ 3 * (2 * (barD B 1 * barD B 3)) ^ 2 * (2 * (barD B 2 * barD B 4)) := by
      have p1 : (barD B 1 ^ 2) ^ 3 ≤ (2 * (1 * barD B 2)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      have p2 : (barD B 2 ^ 2) ^ 2 ≤ (2 * (barD B 1 * barD B 3)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      have p12 : (barD B 1 ^ 2) ^ 3 * (barD B 2 ^ 2) ^ 2 ≤
          (2 * (1 * barD B 2)) ^ 3 * (2 * (barD B 1 * barD B 3)) ^ 2 :=
        mul_le_mul p1 p2 (by positivity) (by positivity)
      exact mul_le_mul p12 h3 (by positivity) (by positivity)
    have hfactor : barD B 1 ^ 2 * barD B 2 ^ 4 * barD B 3 ^ 2 * barD B 1 ^ 4 ≤
        barD B 1 ^ 2 * barD B 2 ^ 4 * barD B 3 ^ 2 * (64 * barD B 4) := by linarith
    have hpos_f : 0 < barD B 1 ^ 2 * barD B 2 ^ 4 * barD B 3 ^ 2 := by positivity
    exact le_of_mul_le_mul_left hfactor hpos_f
  have hlam_le_d1 : (lam1Sq4 basis hdet : Int) ≤ barD B 1 := by
    have hcol0 : InLattice basis (fun i : Fin 4 => B 0 i) := hlat 0
    have hne0 : (fun i : Fin 4 => B 0 i) ≠ 0 := by
      intro h0
      have : normSq4 (B 0) = 0 := by unfold normSq4 dot4; simp [h0]
      change normSq4 (B 0) > 0 at hd1; omega
    have hle := (lam1Sq4_spec basis hdet).2 (fun i => B 0 i) hne0 hcol0
    have hsq : squaredNorm (fun i => B 0 i) = barD B 1 := by
      unfold squaredNorm barD barD1 gram dot4; simp [Fin.sum_univ_four]; ring
    rwa [hsq] at hle
  have hlam4 : (lam1Sq4 basis hdet : Int) ^ 4 ≤ 64 * basis.det ^ 2 :=
    le_trans (pow_le_pow_left₀ (by positivity) hlam_le_d1 4) hpow
  have hdet_pos : (0 : ℝ) < |(basis.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hdet)
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hdet_pos)]
  have h4R : ((lam1Sq4 basis hdet : ℝ) ^ 2) ^ 2 ≤ (9 * |(basis.det : ℝ)|) ^ 2 := by
    have h1R : (lam1Sq4 basis hdet : ℝ) ^ 4 ≤ 64 * (basis.det : ℝ) ^ 2 := by exact_mod_cast hlam4
    have hsq : |(basis.det : ℝ)| ^ 2 = (basis.det : ℝ) ^ 2 := sq_abs _
    nlinarith [sq_nonneg (basis.det : ℝ)]
  have h2R : (lam1Sq4 basis hdet : ℝ) ^ 2 ≤ (3 * Real.sqrt |(basis.det : ℝ)|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hdet_pos)]
    nlinarith [sq_nonneg ((lam1Sq4 basis hdet : ℝ) ^ 2), sq_nonneg (lam1Sq4 basis hdet : ℝ)]
  nlinarith [Real.sqrt_nonneg |(basis.det : ℝ)|]

private theorem det_block4_col3 (A : Matrix (Fin 3) (Fin 3) Int) (r3 : Fin 3 → Int) (d : Int) :
    (Matrix.of fun (i j : Fin 4) =>
      if hj : j = 3 then (if i = 3 then d else 0)
      else if hi : i = 3 then r3 ⟨j.val, by omega⟩
      else A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).det = A.det * d := by
  let B : Matrix (Fin 4) (Fin 4) Int := Matrix.of fun i j =>
    if hj : j = 3 then (if i = 3 then d else 0)
    else if hi : i = 3 then r3 ⟨j.val, by omega⟩
    else A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  change B.det = A.det * d
  rw [Matrix.det_succ_column B 3, Fin.sum_univ_four]
  have h03 : B 0 3 = 0 := rfl
  have h13 : B 1 3 = 0 := rfl
  have h23 : B 2 3 = 0 := rfl
  have h33 : B 3 3 = d := rfl
  rw [h03, h13, h23, h33]
  simp only [mul_zero, zero_mul, zero_add]
  have hsub : B.submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hsub]
  norm_num [show (3 : Fin 4).val = 3 from rfl]
  ring

/-- Mordell's integer dual-lattice proof of `γ_4 = √2`: for every full-rank 4×4 integer matrix,
`lam1Sq4(basis)^4 ≤ 4 * basis.det^2`. -/
theorem hermite_4d (basis : Basis 4) (hdet : basis.det ≠ 0) :
    (lam1Sq4 basis hdet : Int) ^ 4 ≤ 4 * basis.det ^ 2 := by
  let S : Set ℝ := { r | ∃ (M : Basis 4) (hM : M.det ≠ 0), r = (lam1Sq4 M hM : ℝ) / Real.sqrt |(M.det : ℝ)| }
  have h1_mem : (1 : ℝ) ∈ S := by
    refine ⟨1, by simp, ?_⟩
    have h1 : lam1Sq4 1 (by simp) = 1 := by
      have hle := (lam1Sq4_spec 1 (by simp)).2 (fun i => if i = 0 then 1 else 0)
        (by intro h; have := congrFun h 0; simp at this)
        ⟨fun j => if j = 0 then 1 else 0, fun i => by fin_cases i <;> simp [Matrix.one_apply]⟩
      have hpos := lam1Sq4_pos 1 (by simp)
      have hsq : squaredNorm (fun i : Fin 4 => if i = 0 then (1 : Int) else 0) = 1 := by
        unfold squaredNorm; simp [Fin.sum_univ_four]
      omega
    simp [h1]
  have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
  have hS_bdd : BddAbove S := ⟨3, by rintro r ⟨M, hM, rfl⟩; exact lam1Sq4_lll_bound M hM⟩
  let H4 : ℝ := sSup S
  have hH4_ge : ∀ (M : Basis 4) (hM : M.det ≠ 0),
      (lam1Sq4 M hM : ℝ) / Real.sqrt |(M.det : ℝ)| ≤ H4 :=
    fun M hM => le_csSup hS_bdd ⟨M, hM, rfl⟩
  have hH4_pos : 0 < H4 := by
    have h1 : (1 : ℝ) ≤ H4 := le_csSup hS_bdd h1_mem
    linarith
  have hmordell : ∀ (M : Basis 4) (hM : M.det ≠ 0),
      ((lam1Sq4 M hM : ℝ) / Real.sqrt |(M.det : ℝ)|) ^ 3 ≤ 2 * H4 := by
    intro M hM
    let A : Basis 4 := M.adjugate.transpose
    have hAdet : A.det = M.det ^ 3 := by
      simp only [A, Matrix.det_transpose, Matrix.det_adjugate, Fintype.card_fin]
    have hAdet_ne : A.det ≠ 0 := by rw [hAdet]; exact pow_ne_zero 3 hM
    rcases (lam1Sq4_spec A hAdet_ne).1 with ⟨w, hw_ne, ⟨u, hu⟩, hw_sq⟩
    have hu_ne : u ≠ 0 := by
      intro h0; apply hw_ne; ext i; rw [hu i]; simp [h0]
    have hu_prim : IsPrimitive u := by
      refine ⟨hu_ne, fun d hd1 hdvd => ?_⟩
      choose u' hu' using hdvd
      let w' : Vector 4 := fun i => ∑ j, A i j * u' j
      have hw_eq : ∀ i, w i = d * w' i := fun i => by
        rw [hu i]; dsimp only [w']; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [hu' j]; ring
      have hw'_ne : w' ≠ 0 := by
        intro h0; apply hw_ne; ext i; rw [hw_eq i, h0]; simp
      have hsq_eq : squaredNorm w = d ^ 2 * squaredNorm w' := by
        unfold squaredNorm; simp_rw [hw_eq, mul_pow, ← Finset.mul_sum]
      have hmin := (lam1Sq4_spec A hAdet_ne).2 w' hw'_ne ⟨u', fun _ => rfl⟩
      have hpos := lam1Sq4_pos A hAdet_ne
      have hd2' : 4 ≤ d ^ 2 := by nlinarith only [hd1]
      nlinarith only [hw_sq, hsq_eq, hmin, hpos, hd2']
    rcases prim_unimodular_4_row u hu_prim with ⟨U, hUdet, hUrow⟩
    let M' : Basis 4 := M * U
    have hM'det : M'.det = M.det := by rw [Matrix.det_mul, hUdet, mul_one]
    have hAT_M : A.transpose * M = M.det • (1 : Basis 4) := by
      simp only [A, Matrix.transpose_transpose, Matrix.adjugate_mul]
    have hw_orth : ∀ j : Fin 4, dot4 w (fun r => M' r j) = if j = 3 then M.det else 0 := by
      intro j
      have hsum : dot4 w (fun r => M' r j) = ∑ i : Fin 4, w i * M' i j := by
        unfold dot4; simp [Fin.sum_univ_four]
      rw [hsum]
      have h1 : (∑ i : Fin 4, w i * M' i j) = ∑ k : Fin 4, u k * ∑ i : Fin 4, A i k * M' i j := by
        simp_rw [hu, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      have h2 : ∀ k : Fin 4, (∑ i : Fin 4, A i k * M' i j) = M.det * U k j := by
        intro k
        have hmat : A.transpose * M' = M.det • U := by
          change A.transpose * (M * U) = M.det • U
          rw [← Matrix.mul_assoc, hAT_M, Matrix.smul_mul, Matrix.one_mul]
        have hEntry := congrFun (congrFun hmat k) j
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using hEntry
      rw [h1]
      simp_rw [h2]
      have h3 : (∑ k : Fin 4, u k * (M.det * U k j)) = M.det * ∑ k : Fin 4, u k * U k j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [h3, hUrow j]; split_ifs <;> ring
    let b0 : Vec4 := fun r => M' r 0
    let b1 : Vec4 := fun r => M' r 1
    let b2 : Vec4 := fun r => M' r 2
    have hgram3_eq : (gram3 b0 b1 b2).det = normSq4 w := by
      let N : Basis 4 := Matrix.of fun r j =>
        match j with | 0 => b0 r | 1 => b1 r | 2 => b2 r | 3 => w r
      have hNTN : (N.transpose * N).det = (gram3 b0 b1 b2).det * normSq4 w := by
        have hmat : N.transpose * N = Matrix.of fun i j =>
            if hj : j = 3 then (if i = 3 then normSq4 w else 0)
            else if hi : i = 3 then (0 : Int)
            else gram3 b0 b1 b2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
          ext i j
          have hdot : (N.transpose * N) i j = dot4 (fun r => N r i) (fun r => N r j) := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, dot4]
          rw [hdot]
          fin_cases i <;> fin_cases j <;> dsimp <;>
            simp only [N, gram3, Matrix.of_apply, normSq4, ↓reduceDIte, ↓reduceIte,
              Fin.isValue, Fin.reduceEq] <;>
            try rfl
          · have := hw_orth 0; simp only [Fin.reduceEq, ↓reduceIte] at this; dsimp only [b0]; unfold dot4 at this ⊢; linarith
          · have := hw_orth 1; simp only [Fin.reduceEq, ↓reduceIte] at this; dsimp only [b1]; unfold dot4 at this ⊢; linarith
          · have := hw_orth 2; simp only [Fin.reduceEq, ↓reduceIte] at this; dsimp only [b2]; unfold dot4 at this ⊢; linarith
          · have := hw_orth 0; simp only [Fin.reduceEq, ↓reduceIte] at this; exact this
          · have := hw_orth 1; simp only [Fin.reduceEq, ↓reduceIte] at this; exact this
          · have := hw_orth 2; simp only [Fin.reduceEq, ↓reduceIte] at this; exact this
        rw [hmat]; exact det_block4_col3 (gram3 b0 b1 b2) (fun _ => 0) (normSq4 w)
      have hM'TN : (M'.transpose * N).det = (gram3 b0 b1 b2).det * M.det := by
        have hmat : M'.transpose * N = Matrix.of fun i j =>
            if hj : j = 3 then (if i = 3 then M.det else 0)
            else if hi : i = 3 then dot4 (fun r => M' r 3) (fun r => N r j)
            else gram3 b0 b1 b2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
          ext i j
          have hdot : (M'.transpose * N) i j = dot4 (fun r => M' r i) (fun r => N r j) := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, dot4]
          rw [hdot]
          fin_cases i <;> fin_cases j <;> dsimp <;>
            simp only [N, gram3, Matrix.of_apply, ↓reduceDIte, ↓reduceIte, Fin.isValue, Fin.reduceEq, b0, b1, b2] <;>
            try rfl
          · have := hw_orth 0; simp only [Fin.reduceEq, ↓reduceIte] at this; unfold dot4 at this ⊢; linarith
          · have := hw_orth 1; simp only [Fin.reduceEq, ↓reduceIte] at this; unfold dot4 at this ⊢; linarith
          · have := hw_orth 2; simp only [Fin.reduceEq, ↓reduceIte] at this; unfold dot4 at this ⊢; linarith
          · have := hw_orth 3; simp only [↓reduceIte] at this; unfold dot4 at this ⊢; linarith
        rw [hmat]
        exact det_block4_col3 (gram3 b0 b1 b2)
          (fun j => dot4 (fun r => M' r 3) (fun r => N r ⟨j.val, by omega⟩)) M.det
      have h1 : N.det ^ 2 = (gram3 b0 b1 b2).det * normSq4 w := by
        rw [← hNTN, Matrix.det_mul, Matrix.det_transpose]; ring
      have h2 : M.det * N.det = (gram3 b0 b1 b2).det * M.det := by
        calc M.det * N.det = M'.det * N.det := by rw [hM'det]
          _ = M'.transpose.det * N.det := by rw [Matrix.det_transpose]
          _ = (M'.transpose * N).det := by rw [Matrix.det_mul]
          _ = (gram3 b0 b1 b2).det * M.det := hM'TN
      have hNdet : N.det = (gram3 b0 b1 b2).det := mul_left_cancel₀ hM (by linarith)
      rw [hNdet] at h1
      have hg3_ne : (gram3 b0 b1 b2).det ≠ 0 := by
        have hM'det_ne : (extractBasis (le_refl 4) (embedBasis (le_refl 4) M')).det ≠ 0 := by
          rw [extract_embed, hM'det]; exact hM
        have hdpos := barD_pos (by decide : 1 ≤ 4) (le_refl 4) (embedBasis (le_refl 4) M')
          (rowPadded_four _) hM'det_ne
        have hd1 := hdpos 1 (by decide)
        have hd3 := hdpos 3 (by decide)
        have heq := gram3_det_eq_barD3 (embedBasis (le_refl 4) M') hd1
        have hbe : gram3 b0 b1 b2 = gram3 (embedBasis (le_refl 4) M' 0)
            (embedBasis (le_refl 4) M' 1) (embedBasis (le_refl 4) M' 2) := by
          congr 1 <;> ext r <;> simp [b0, b1, b2, embedBasis]
        rw [hbe, heq]; exact hd3.ne'
      exact mul_left_cancel₀ hg3_ne (by linarith)
    have hlam_3d : (lam1Sq4 M hM : Int) ^ 3 ≤ 2 * (gram3 b0 b1 b2).det := by
      have hg3_pos : 0 < (gram3 b0 b1 b2).det := by
        rw [hgram3_eq]
        have : normSq4 w = squaredNorm w := by unfold normSq4 dot4 squaredNorm; simp [Fin.sum_univ_four]; ring
        rw [this, hw_sq]; exact_mod_cast lam1Sq4_pos A hAdet_ne
      apply hermite_3d_in_Z4 b0 b1 b2 hg3_pos (lam1Sq4 M hM) (by positivity)
      intro x y z hxyz
      let v : Vector 4 := fun r => x * b0 r + y * b1 r + z * b2 r
      have hv_lat : InLattice M v := by
        refine ⟨fun l => x * U l 0 + y * U l 1 + z * U l 2, fun r => ?_⟩
        simp only [v, b0, b1, b2, M', Matrix.mul_apply, Fin.sum_univ_four]; ring
      have hv_ne : v ≠ 0 := by
        intro h0
        let c : Fin 4 → Int := ![x, y, z, 0]
        have hM'c : M'.mulVec c = 0 := by
          ext r; have := congrFun h0 r
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, c, v, b0, b1, b2, mul_comm] using this
        have h1 : ∀ i, M'.det * c i = 0 := fun i => by
          have h := congrFun (congrArg M'.adjugate.mulVec hM'c) i
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
            Matrix.one_mulVec, Matrix.mulVec_zero] at h
          simpa using h
        have hM'ne : M'.det ≠ 0 := by rwa [hM'det]
        have hx : x = 0 := by rcases mul_eq_zero.mp (h1 0) with h | h; exact absurd h hM'ne; simpa [c] using h
        have hy : y = 0 := by rcases mul_eq_zero.mp (h1 1) with h | h; exact absurd h hM'ne; simpa [c] using h
        have hz : z = 0 := by rcases mul_eq_zero.mp (h1 2) with h | h; exact absurd h hM'ne; simpa [c] using h
        exact hxyz.elim (fun h => h hx) (fun h => h.elim (fun h => h hy) (fun h => h hz))
      have hle := (lam1Sq4_spec M hM).2 v hv_ne hv_lat
      have hsq : squaredNorm v = normSq4 v := by
        unfold squaredNorm normSq4 dot4; simp [Fin.sum_univ_four]; ring
      rwa [← hsq]
    rw [hgram3_eq] at hlam_3d
    have hw_ns : normSq4 w = lam1Sq4 A hAdet_ne := by
      have : normSq4 w = squaredNorm w := by unfold normSq4 dot4 squaredNorm; simp [Fin.sum_univ_four]; ring
      rw [this, hw_sq]
    rw [hw_ns] at hlam_3d
    have hA_bound := hH4_ge A hAdet_ne
    have hMpos : (0 : ℝ) < |(M.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hM)
    have hAabs : |(A.det : ℝ)| = |(M.det : ℝ)| ^ 3 := by
      rw [hAdet]; push_cast; rw [abs_pow]
    have hAsqrt : Real.sqrt |(A.det : ℝ)| = Real.sqrt |(M.det : ℝ)| ^ 3 := by
      rw [hAabs, show |(M.det : ℝ)| ^ 3 = |(M.det : ℝ)| ^ 2 * |(M.det : ℝ)| by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hMpos)]
      rw [show Real.sqrt |(M.det : ℝ)| ^ 3 = Real.sqrt |(M.det : ℝ)| ^ 2 * Real.sqrt |(M.det : ℝ)| by ring,
        Real.sq_sqrt (le_of_lt hMpos)]
    rw [hAsqrt, div_le_iff₀ (by positivity)] at hA_bound
    have hlam_R : (lam1Sq4 M hM : ℝ) ^ 3 ≤ 2 * (lam1Sq4 A hAdet_ne : ℝ) := by exact_mod_cast hlam_3d
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith only [hlam_R, hA_bound]
  have hH4_cube : H4 ^ 3 ≤ 2 * H4 := by
    have hle : H4 ≤ (2 * H4) ^ ((1 : ℝ) / 3) := by
      apply csSup_le hS_ne
      rintro r ⟨M, hM, rfl⟩
      have h3 := hmordell M hM
      have hr0 : 0 ≤ (lam1Sq4 M hM : ℝ) / Real.sqrt |(M.det : ℝ)| := by positivity
      calc (lam1Sq4 M hM : ℝ) / Real.sqrt |(M.det : ℝ)|
          = (((lam1Sq4 M hM : ℝ) / Real.sqrt |(M.det : ℝ)|) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_mul hr0]; norm_num
        _ ≤ (2 * H4) ^ ((1 : ℝ) / 3) := by
            apply Real.rpow_le_rpow (by positivity)
            · simpa using h3
            · norm_num
    have hpow := pow_le_pow_left₀ (le_of_lt hH4_pos) hle 3
    have hrpow : ((2 * H4) ^ ((1 : ℝ) / 3)) ^ (3 : Nat) = 2 * H4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have hH4_sq : H4 ^ 2 ≤ 2 := by nlinarith
  have hB := hH4_ge basis hdet
  have hdet_pos : (0 : ℝ) < |(basis.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hdet)
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hdet_pos)] at hB
  have hsq1 : (lam1Sq4 basis hdet : ℝ) ^ 2 ≤ 2 * |(basis.det : ℝ)| := by
    have h1 : (lam1Sq4 basis hdet : ℝ) ^ 2 ≤ (H4 * Real.sqrt |(basis.det : ℝ)|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hB 2
    rw [mul_pow, Real.sq_sqrt (le_of_lt hdet_pos)] at h1
    nlinarith
  have h4R : (lam1Sq4 basis hdet : ℝ) ^ 4 ≤ 4 * (basis.det : ℝ) ^ 2 := by
    have h2 : ((lam1Sq4 basis hdet : ℝ) ^ 2) ^ 2 ≤ (2 * |(basis.det : ℝ)|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsq1 2
    have hsq : |(basis.det : ℝ)| ^ 2 = (basis.det : ℝ) ^ 2 := sq_abs _
    nlinarith
  exact_mod_cast h4R

/-! ## Part 5: Final Certification Bridge (`gamma = 98411623 / 82753981 ≥ 2^(1/4)`) -/

def GAMMA_NUM : Nat := 429525935
def GAMMA_DEN : Nat := 361186819

theorem gamma_pow4_ge_two : (2 : ℝ) ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 4 := by
  have hden : (0 : ℝ) < GAMMA_DEN := by norm_num [GAMMA_DEN]
  rw [div_pow, le_div_iff₀ (pow_pos hden 4)]
  norm_num [GAMMA_NUM, GAMMA_DEN]

theorem hermiteShortVector_of_optimal {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (basis : Basis k) (hdet : basis.det ≠ 0) (v : Vector k)
    (hv_ne : v ≠ 0) (hv_lat : InLattice basis v)
    (hv_opt : ∀ w : Vector k, w ≠ 0 → InLattice basis w → squaredNorm v ≤ squaredNorm w) :
    HermiteShortVector GAMMA_NUM GAMMA_DEN basis v := by
  refine ⟨hv_ne, hv_lat, ?_⟩
  unfold HermiteLengthBound
  have hv_nn : 0 ≤ (squaredNorm v : ℝ) := by
    have : 0 ≤ squaredNorm v := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact_mod_cast this
  have hdet_pos : (0 : ℝ) < |(basis.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hdet)
  have hgamma_ge1 : (1 : ℝ) ≤ (GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) := by
    norm_num [GAMMA_NUM, GAMMA_DEN]
  have hgamma_pos : (0 : ℝ) < (GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) := by linarith
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · have hcol0 : InLattice basis (fun i => basis i 0) :=
      ⟨fun j => if j = 0 then 1 else 0, fun i => by simp⟩
    have hne0 : (fun i : Fin 1 => basis i 0) ≠ 0 := by
      intro h; apply hdet; rw [Matrix.det_fin_one]; exact congrFun h 0
    have hle := hv_opt _ hne0 hcol0
    have hsq0 : squaredNorm (fun i : Fin 1 => basis i 0) = basis.det ^ 2 := by
      unfold squaredNorm; simp [Fin.sum_univ_one, Matrix.det_fin_one]
    rw [hsq0] at hle
    have hleR : (squaredNorm v : ℝ) ≤ (|basis.det| : ℝ) ^ 2 := by
      rw [sq_abs]; exact_mod_cast hle
    have hsqrt : Real.sqrt (squaredNorm v : ℝ) ≤ (|basis.det| : ℝ) := by
      calc Real.sqrt (squaredNorm v : ℝ)
          ≤ Real.sqrt ((|basis.det| : ℝ) ^ 2) := Real.sqrt_le_sqrt hleR
        _ = (|basis.det| : ℝ) := Real.sqrt_sq (le_of_lt hdet_pos)
    simp only [Nat.cast_one, inv_one, Real.rpow_one]
    nlinarith
  · let B := embedBasis (by decide : 2 ≤ 4) basis
    have hd2_eq : barD2 B = basis.det ^ 2 := by
      have := barD_eq_det_sq (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) B (embed_rowPadded _ basis)
      rwa [extract_embed] at this
    have hd2_pos : 0 < barD2 B := by rw [hd2_eq]; exact sq_pos_of_ne_zero hdet
    have h2d : 3 * squaredNorm v ^ 2 ≤ 4 * basis.det ^ 2 := by
      rw [← hd2_eq]
      apply hermite_2d_in_Z4 B hd2_pos (squaredNorm v) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      intro x y hxy
      let w : Vector 2 := fun r => x * basis r 0 + y * basis r 1
      have hw_lat : InLattice basis w := ⟨![x, y], fun r => by simp [w, Fin.sum_univ_two]; ring⟩
      have hw_ne : w ≠ 0 := by
        intro h0
        have hw0 := congrFun h0 0; have hw1 := congrFun h0 1
        simp only [w, Pi.zero_apply] at hw0 hw1
        have hx : x * basis.det = 0 := by rw [Matrix.det_fin_two]; linear_combination basis 1 1 * hw0 - basis 0 1 * hw1
        have hy : y * basis.det = 0 := by rw [Matrix.det_fin_two]; linear_combination basis 0 0 * hw1 - basis 1 0 * hw0
        rcases mul_eq_zero.mp hx with hx0 | hd
        · rcases mul_eq_zero.mp hy with hy0 | hd
          · exact hxy.elim (fun h => h hx0) (fun h => h hy0)
          · exact hdet hd
        · exact hdet hd
      have hsq : squaredNorm w = normSq4 (fun r => x * B 0 r + y * B 1 r) := by
        unfold squaredNorm normSq4 dot4; simp [w, B, embedBasis, Fin.sum_univ_two]; ring
      rw [← hsq]; exact hv_opt w hw_ne hw_lat
    have hpow4 : (Real.sqrt (squaredNorm v : ℝ)) ^ 4 ≤
        ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) * (|basis.det| : ℝ) ^ ((2 : ℝ)⁻¹)) ^ 4 := by
      rw [show (Real.sqrt (squaredNorm v : ℝ)) ^ 4 = (Real.sqrt (squaredNorm v : ℝ) ^ 2) ^ 2 by ring,
        Real.sq_sqrt hv_nn, mul_pow]
      have hdet4 : ((|basis.det| : ℝ) ^ ((2 : ℝ)⁻¹)) ^ (4 : Nat) = (|basis.det| : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdet_pos)]; norm_num
      rw [hdet4]
      have h2dR : 3 * (squaredNorm v : ℝ) ^ 2 ≤ 4 * (|basis.det| : ℝ) ^ 2 := by
        rw [sq_abs]; exact_mod_cast h2d
      have hgp := gamma_pow4_ge_two
      nlinarith [sq_nonneg (|basis.det| : ℝ)]
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) hpow4
  · let B := embedBasis (by decide : 3 ≤ 4) basis
    have hpad := embed_rowPadded (by decide : 3 ≤ 4) basis
    have hdetB : (extractBasis (by decide : 3 ≤ 4) B).det ≠ 0 := by rwa [extract_embed]
    have hd1 := barD_pos (by decide : 1 ≤ 3) (by decide : 3 ≤ 4) B hpad hdetB 1 (by decide)
    have hd3_eq : (gram3 (B 0) (B 1) (B 2)).det = basis.det ^ 2 := by
      rw [gram3_det_eq_barD3 B hd1]
      have := barD_eq_det_sq (by decide : 1 ≤ 3) (by decide : 3 ≤ 4) B hpad
      rwa [extract_embed] at this
    have hd3_pos : 0 < (gram3 (B 0) (B 1) (B 2)).det := by rw [hd3_eq]; exact sq_pos_of_ne_zero hdet
    have h3d : squaredNorm v ^ 3 ≤ 2 * basis.det ^ 2 := by
      rw [← hd3_eq]
      apply hermite_3d_in_Z4 (B 0) (B 1) (B 2) hd3_pos (squaredNorm v) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      intro x y z hxyz
      let w : Vector 3 := fun r => x * basis r 0 + y * basis r 1 + z * basis r 2
      have hw_lat : InLattice basis w := ⟨![x, y, z], fun r => by simp [w, Fin.sum_univ_three]; ring⟩
      have hw_ne : w ≠ 0 := by
        intro h0
        let c : Fin 3 → Int := ![x, y, z]
        have hBc : basis.mulVec c = 0 := by
          ext r; have := congrFun h0 r
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, c, w, mul_comm] using this
        have h1 : ∀ i, basis.det * c i = 0 := fun i => by
          have h := congrFun (congrArg basis.adjugate.mulVec hBc) i
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
            Matrix.one_mulVec, Matrix.mulVec_zero] at h
          simpa using h
        have hx : x = 0 := by rcases mul_eq_zero.mp (h1 0) with h | h; exact absurd h hdet; simpa [c] using h
        have hy : y = 0 := by rcases mul_eq_zero.mp (h1 1) with h | h; exact absurd h hdet; simpa [c] using h
        have hz : z = 0 := by rcases mul_eq_zero.mp (h1 2) with h | h; exact absurd h hdet; simpa [c] using h
        exact hxyz.elim (fun h => h hx) (fun h => h.elim (fun h => h hy) (fun h => h hz))
      have hsq : squaredNorm w = normSq4 (fun r => x * B 0 r + y * B 1 r + z * B 2 r) := by
        unfold squaredNorm normSq4 dot4; simp [w, B, embedBasis, Fin.sum_univ_three]; ring
      rw [← hsq]; exact hv_opt w hw_ne hw_lat
    have hpow6 : (Real.sqrt (squaredNorm v : ℝ)) ^ 6 ≤
        ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) * (|basis.det| : ℝ) ^ ((3 : ℝ)⁻¹)) ^ 6 := by
      rw [show (Real.sqrt (squaredNorm v : ℝ)) ^ 6 = (Real.sqrt (squaredNorm v : ℝ) ^ 2) ^ 3 by ring,
        Real.sq_sqrt hv_nn, mul_pow]
      have hdet6 : ((|basis.det| : ℝ) ^ ((3 : ℝ)⁻¹)) ^ (6 : Nat) = (|basis.det| : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdet_pos)]; norm_num
      rw [hdet6]
      have h3dR : (squaredNorm v : ℝ) ^ 3 ≤ 2 * (|basis.det| : ℝ) ^ 2 := by
        rw [sq_abs]; exact_mod_cast h3d
      have hgp6 : (2 : ℝ) ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 6 := by
        have hgp := gamma_pow4_ge_two
        have h2 : (1 : ℝ) ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 := by nlinarith
        nlinarith
      nlinarith [sq_nonneg (|basis.det| : ℝ)]
    exact le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by positivity) hpow6
  · have h4d := hermite_4d basis hdet
    have hveq : squaredNorm v = (lam1Sq4 basis hdet : Int) := by
      rcases (lam1Sq4_spec basis hdet).1 with ⟨w, hw_ne, hw_lat, hw_sq⟩
      have h1 := hv_opt w hw_ne hw_lat
      have h2 := (lam1Sq4_spec basis hdet).2 v hv_ne hv_lat
      omega
    rw [← hveq] at h4d
    have hpow8 : (Real.sqrt (squaredNorm v : ℝ)) ^ 8 ≤
        ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) * (|basis.det| : ℝ) ^ ((4 : ℝ)⁻¹)) ^ 8 := by
      rw [show (Real.sqrt (squaredNorm v : ℝ)) ^ 8 = (Real.sqrt (squaredNorm v : ℝ) ^ 2) ^ 4 by ring,
        Real.sq_sqrt hv_nn, mul_pow]
      have hdet8 : ((|basis.det| : ℝ) ^ ((4 : ℝ)⁻¹)) ^ (8 : Nat) = (|basis.det| : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdet_pos)]; norm_num
      rw [hdet8]
      have h4dR : (squaredNorm v : ℝ) ^ 4 ≤ 4 * (|basis.det| : ℝ) ^ 2 := by
        rw [sq_abs]; exact_mod_cast h4d
      have hgp8 : (4 : ℝ) ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 8 := by
        have hgp := gamma_pow4_ge_two
        have : (((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 4) ^ 2 = ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 8 := by ring
        nlinarith
      nlinarith [sq_nonneg (|basis.det| : ℝ)]
    exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity) hpow8

/-! ## Part 6: `(1/2, 1/2)`-LLL SVP Enumeration Bounds (`(7, 5, 7)`) and Pure LLL Bound (`2^(3/2)`) -/

private theorem svp_bounds_k2_half (B : Mat4) (hpad : RowPadded 2 B)
    (hdet : (extractBasis (by decide : 2 ≤ 4) B).det ≠ 0) (hlll : IsLLLPrefixHalf 2 B)
    (c : Fin 4 → Int) (hc2 : c 2 = 0) (hc3 : c 3 = 0)
    (hlt : normSq4 (linComb4 B c) < normSq4 (B 0)) :
    c 3 = 0 ∧ c 2 = 0 ∧ -7 ≤ c 1 ∧ c 1 ≤ 7 := by
  have hd := barD_pos (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) B hpad hdet
  have hd1 : 0 < barD1 B := hd 1 (by decide)
  have hd2 : 0 < barD2 B := hd 2 (by decide)
  have hd1R : (barD1 B : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
  have h10 := dot_bstar1_bstar0 B hd1R
  have hn0 := bstar0_normSq B
  have hn1 := bstar1_normSq B hd1R
  have hlov1 : barD1 B ^ 2 ≤ 4 * (1 * barD2 B) := by
    simpa [barD] using lll_lovasz_quarter (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) B hpad hdet hlll 1 (by decide) (by decide)
  set y0 : ℝ := (c 0 : ℝ) + (c 1 : ℝ) * ((barNu B 1 0 : ℝ) / (barD1 B : ℝ))
  have hv : toVec4R (linComb4 B c) = fun r => y0 * bstar0 B r + (c 1 : ℝ) * bstar1 B r := by
    ext r; simp only [toVec4R, linComb4, hc2, hc3, Int.cast_add, Int.cast_mul, Int.cast_zero,
      zero_mul, add_zero, y0, bstar0, bstar1]; ring
  have hltR : (normSq4 (linComb4 B c) : ℝ) < (barD1 B : ℝ) := by exact_mod_cast hlt
  have hpyth : normSq4R (fun r => y0 * bstar0 B r + (c 1 : ℝ) * bstar1 B r) =
      y0 ^ 2 * normSq4R (bstar0 B) + (c 1 : ℝ) ^ 2 * normSq4R (bstar1 B) := by
    have : normSq4R (fun r => y0 * bstar0 B r + (c 1 : ℝ) * bstar1 B r) =
        y0 ^ 2 * normSq4R (bstar0 B) + (c 1 : ℝ) ^ 2 * normSq4R (bstar1 B) +
        2 * y0 * (c 1 : ℝ) * dot4R (bstar1 B) (bstar0 B) := by unfold normSq4R dot4R; ring
    rw [this, h10]; ring
  rw [normSq4_cast, hv, hpyth, hn0, hn1] at hltR
  have h1p : (0 : ℝ) < barD1 B := by exact_mod_cast hd1
  have hlov1R : (barD1 B : ℝ) ^ 2 ≤ 4 * (barD2 B : ℝ) := by exact_mod_cast (by linarith : barD1 B ^ 2 ≤ 4 * barD2 B)
  have hb1 : (barD1 B : ℝ) / 4 ≤ (barD2 B : ℝ) / (barD1 B : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) h1p]; linarith
  have hnn0 : 0 ≤ y0 ^ 2 * (barD1 B : ℝ) := mul_nonneg (sq_nonneg _) (le_of_lt h1p)
  have hc1_sq : (c 1 : ℝ) ^ 2 < 4 := by nlinarith only [hltR, hb1, hnn0, h1p, sq_nonneg (c 1 : ℝ)]
  have hc1_int : c 1 ^ 2 < 4 := by exact_mod_cast hc1_sq
  exact ⟨hc3, hc2, by nlinarith only [hc1_int], by nlinarith only [hc1_int]⟩

private theorem svp_bounds_k3_half (B : Mat4) (hpad : RowPadded 3 B)
    (hdet : (extractBasis (by decide : 3 ≤ 4) B).det ≠ 0) (hlll : IsLLLPrefixHalf 3 B)
    (c : Fin 4 → Int) (hc3 : c 3 = 0)
    (hlt : normSq4 (linComb4 B c) < normSq4 (B 0)) :
    c 3 = 0 ∧ -5 ≤ c 2 ∧ c 2 ≤ 5 ∧ -7 ≤ c 1 ∧ c 1 ≤ 7 := by
  have hd := barD_pos (by decide : 1 ≤ 3) (by decide : 3 ≤ 4) B hpad hdet
  have hd1 : 0 < barD1 B := hd 1 (by decide)
  have hd2 : 0 < barD2 B := hd 2 (by decide)
  have hd3 : 0 < barD3 B := hd 3 (by decide)
  have hd1R : (barD1 B : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
  have hd2R : (barD2 B : ℝ) ≠ 0 := by exact_mod_cast hd2.ne'
  have h10 := dot_bstar1_bstar0 B hd1R
  have h20 := dot_bstar2_bstar0 B hd1R hd2R
  have h21 := dot_bstar2_bstar1 B hd1R hd2R
  have hn0 := bstar0_normSq B
  have hn1 := bstar1_normSq B hd1R
  have hn2 := bstar2_normSq B hd1R hd2R
  have hlov1 : barD1 B ^ 2 ≤ 4 * (1 * barD2 B) := by
    simpa [barD] using lll_lovasz_quarter (by decide : 1 ≤ 3) (by decide : 3 ≤ 4) B hpad hdet hlll 1 (by decide) (by decide)
  have hlov2 : barD2 B ^ 2 ≤ 4 * (barD1 B * barD3 B) := by
    simpa [barD] using lll_lovasz_quarter (by decide : 1 ≤ 3) (by decide : 3 ≤ 4) B hpad hdet hlll 2 (by decide) (by decide)
  have hsr21 : |2 * barNu B 2 1| ≤ barD2 B := hlll.1 2 1 (by decide) (by decide)
  set y1 : ℝ := (c 1 : ℝ) + (c 2 : ℝ) * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ))
  set y0 : ℝ := (c 0 : ℝ) + (c 1 : ℝ) * ((barNu B 1 0 : ℝ) / (barD1 B : ℝ)) +
    (c 2 : ℝ) * ((barNu B 2 0 : ℝ) / (barD1 B : ℝ))
  have hv : toVec4R (linComb4 B c) =
      fun r => y0 * bstar0 B r + y1 * bstar1 B r + (c 2 : ℝ) * bstar2 B r + (0 : ℝ) * bstar3 B r := by
    ext r; simp only [toVec4R, linComb4, hc3, Int.cast_add, Int.cast_mul, Int.cast_zero,
      zero_mul, add_zero, y0, y1, bstar0, bstar1, bstar2]; ring
  have hltR : (normSq4 (linComb4 B c) : ℝ) < (barD1 B : ℝ) := by exact_mod_cast hlt
  have hpyth : normSq4R (fun r => y0 * bstar0 B r + y1 * bstar1 B r + (c 2 : ℝ) * bstar2 B r + (0 : ℝ) * bstar3 B r) =
      y0 ^ 2 * normSq4R (bstar0 B) + y1 ^ 2 * normSq4R (bstar1 B) + (c 2 : ℝ) ^ 2 * normSq4R (bstar2 B) := by
    have : normSq4R (fun r => y0 * bstar0 B r + y1 * bstar1 B r + (c 2 : ℝ) * bstar2 B r + (0 : ℝ) * bstar3 B r) =
        y0 ^ 2 * normSq4R (bstar0 B) + y1 ^ 2 * normSq4R (bstar1 B) + (c 2 : ℝ) ^ 2 * normSq4R (bstar2 B) +
        2 * y0 * y1 * dot4R (bstar1 B) (bstar0 B) + 2 * y0 * (c 2 : ℝ) * dot4R (bstar2 B) (bstar0 B) +
        2 * y1 * (c 2 : ℝ) * dot4R (bstar2 B) (bstar1 B) := by unfold normSq4R dot4R; ring
    rw [this, h10, h20, h21]; ring
  rw [normSq4_cast, hv, hpyth, hn0, hn1, hn2] at hltR
  have h1p : (0 : ℝ) < barD1 B := by exact_mod_cast hd1
  have h2p : (0 : ℝ) < barD2 B := by exact_mod_cast hd2
  have hlov1R : (barD1 B : ℝ) ^ 2 ≤ 4 * (barD2 B : ℝ) := by exact_mod_cast (by linarith : barD1 B ^ 2 ≤ 4 * barD2 B)
  have hlov2R : (barD2 B : ℝ) ^ 2 ≤ 4 * ((barD1 B : ℝ) * (barD3 B : ℝ)) := by exact_mod_cast hlov2
  have hb1 : (barD1 B : ℝ) / 4 ≤ (barD2 B : ℝ) / (barD1 B : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) h1p]; linarith
  have hb2 : (barD1 B : ℝ) / 16 ≤ (barD3 B : ℝ) / (barD2 B : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) h2p]
    have : (barD1 B : ℝ) ^ 2 * (barD2 B : ℝ) ≤ 4 * (barD2 B : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hnn0 : 0 ≤ y0 ^ 2 * (barD1 B : ℝ) := mul_nonneg (sq_nonneg _) (le_of_lt h1p)
  have hnn1 : 0 ≤ y1 ^ 2 * ((barD2 B : ℝ) / (barD1 B : ℝ)) := mul_nonneg (sq_nonneg _) (by positivity)
  have hnn2 : 0 ≤ (c 2 : ℝ) ^ 2 * ((barD3 B : ℝ) / (barD2 B : ℝ)) := mul_nonneg (sq_nonneg _) (by positivity)
  have hc2_sq : (c 2 : ℝ) ^ 2 < 16 := by nlinarith only [hltR, hb2, hnn0, hnn1, h1p, sq_nonneg (c 2 : ℝ)]
  have hc2_int : c 2 ^ 2 < 16 := by exact_mod_cast hc2_sq
  have hc2_abs : |c 2| ≤ 3 := by rw [abs_le]; constructor <;> nlinarith only [hc2_int]
  have hy1_sq : y1 ^ 2 < 4 := by nlinarith only [hltR, hb1, hnn0, hnn2, h1p, sq_nonneg y1]
  have hy1_abs : |y1| < 2 := by rw [abs_lt]; constructor <;> nlinarith only [hy1_sq]
  have hmu21 : |(barNu B 2 1 : ℝ) / (barD2 B : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos h2p, div_le_iff₀ h2p]
    have : |2 * (barNu B 2 1 : ℝ)| ≤ (barD2 B : ℝ) := by exact_mod_cast hsr21
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)] at this; linarith
  have hc1_absR : |(c 1 : ℝ)| < 4 := by
    have h1 : (c 1 : ℝ) = y1 - (c 2 : ℝ) * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) := by simp [y1]
    have h2 : |(c 2 : ℝ)| ≤ 3 := by exact_mod_cast hc2_abs
    have h3 : |(c 2 : ℝ) * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ))| ≤ 3 / 2 := by
      rw [abs_mul]; nlinarith only [h2, hmu21, abs_nonneg (c 2 : ℝ), abs_nonneg ((barNu B 2 1 : ℝ) / (barD2 B : ℝ))]
    rw [h1]
    have := abs_sub y1 ((c 2 : ℝ) * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)))
    linarith only [this, hy1_abs, h3]
  have hc1_int : |c 1| < 4 := by exact_mod_cast hc1_absR
  rw [abs_le] at hc2_abs; rw [abs_lt] at hc1_int
  exact ⟨hc3, by omega, by omega, by omega, by omega⟩

private theorem svp_bounds_k4_half (B : Mat4) (hpad : RowPadded 4 B)
    (hdet : (extractBasis (le_refl 4) B).det ≠ 0) (hlll : IsLLLPrefixHalf 4 B)
    (c : Fin 4 → Int) (hc3 : 0 ≤ c 3)
    (hlt : normSq4 (linComb4 B c) < normSq4 (B 0)) :
    c 3 ≤ 7 ∧ -5 ≤ c 2 ∧ c 2 ≤ 5 ∧ -7 ≤ c 1 ∧ c 1 ≤ 7 := by
  have hd := barD_pos (by decide : 1 ≤ 4) (le_refl 4) B hpad hdet
  have hd1 : 0 < barD1 B := hd 1 (by decide)
  have hd2 : 0 < barD2 B := hd 2 (by decide)
  have hd3 : 0 < barD3 B := hd 3 (by decide)
  have hd4 : 0 < gramDet4 B := hd 4 (by decide)
  have hd1R : (barD1 B : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
  have hd2R : (barD2 B : ℝ) ≠ 0 := by exact_mod_cast hd2.ne'
  have hd3R : (barD3 B : ℝ) ≠ 0 := by exact_mod_cast hd3.ne'
  have h10 := dot_bstar1_bstar0 B hd1R
  have h20 := dot_bstar2_bstar0 B hd1R hd2R
  have h21 := dot_bstar2_bstar1 B hd1R hd2R
  have h30 := dot_bstar3_bstar0 B hd1R hd2R hd3R
  have h31 := dot_bstar3_bstar1 B hd1R hd2R hd3R
  have h32 := dot_bstar3_bstar2 B hd1R hd2R hd3R
  have hn0 := bstar0_normSq B
  have hn1 := bstar1_normSq B hd1R
  have hn2 := bstar2_normSq B hd1R hd2R
  have hn3 := bstar3_normSq B hd1R hd2R hd3R
  have hlov1 : barD1 B ^ 2 ≤ 4 * (1 * barD2 B) := by
    simpa [barD] using lll_lovasz_quarter (by decide : 1 ≤ 4) (le_refl 4) B hpad hdet hlll 1 (by decide) (by decide)
  have hlov2 : barD2 B ^ 2 ≤ 4 * (barD1 B * barD3 B) := by
    simpa [barD] using lll_lovasz_quarter (by decide : 1 ≤ 4) (le_refl 4) B hpad hdet hlll 2 (by decide) (by decide)
  have hlov3 : barD3 B ^ 2 ≤ 4 * (barD2 B * gramDet4 B) := by
    simpa [barD] using lll_lovasz_quarter (by decide : 1 ≤ 4) (le_refl 4) B hpad hdet hlll 3 (by decide) (by decide)
  have hsr21 : |2 * barNu B 2 1| ≤ barD2 B := hlll.1 2 1 (by decide) (by decide)
  have hsr31 : |2 * barNu B 3 1| ≤ barD2 B := hlll.1 3 1 (by decide) (by decide)
  have hsr32 : |2 * barNu B 3 2| ≤ barD3 B := hlll.1 3 2 (by decide) (by decide)
  set y2 : ℝ := (c 2 : ℝ) + (c 3 : ℝ) * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ))
  set y1 : ℝ := (c 1 : ℝ) + (c 2 : ℝ) * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) +
    (c 3 : ℝ) * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ))
  set y0 : ℝ := (c 0 : ℝ) + (c 1 : ℝ) * ((barNu B 1 0 : ℝ) / (barD1 B : ℝ)) +
    (c 2 : ℝ) * ((barNu B 2 0 : ℝ) / (barD1 B : ℝ)) +
    (c 3 : ℝ) * ((barNu B 3 0 : ℝ) / (barD1 B : ℝ))
  have hv : toVec4R (linComb4 B c) =
      fun r => y0 * bstar0 B r + y1 * bstar1 B r + y2 * bstar2 B r + (c 3 : ℝ) * bstar3 B r := by
    ext r; simp only [toVec4R, linComb4, Int.cast_add, Int.cast_mul,
      y0, y1, y2, bstar0, bstar1, bstar2, bstar3]; ring
  have hltR : (normSq4 (linComb4 B c) : ℝ) < (barD1 B : ℝ) := by exact_mod_cast hlt
  rw [normSq4_cast, hv, normSq4R_linComb4 _ _ _ _ _ _ _ _ h10 h20 h30 h21 h31 h32,
    hn0, hn1, hn2, hn3] at hltR
  have h1p : (0 : ℝ) < barD1 B := by exact_mod_cast hd1
  have h2p : (0 : ℝ) < barD2 B := by exact_mod_cast hd2
  have h3p : (0 : ℝ) < barD3 B := by exact_mod_cast hd3
  have h4p : (0 : ℝ) < gramDet4 B := by exact_mod_cast hd4
  have hlov1R : (barD1 B : ℝ) ^ 2 ≤ 4 * (barD2 B : ℝ) := by exact_mod_cast (by linarith : barD1 B ^ 2 ≤ 4 * barD2 B)
  have hlov2R : (barD2 B : ℝ) ^ 2 ≤ 4 * ((barD1 B : ℝ) * (barD3 B : ℝ)) := by exact_mod_cast hlov2
  have hlov3R : (barD3 B : ℝ) ^ 2 ≤ 4 * ((barD2 B : ℝ) * (gramDet4 B : ℝ)) := by exact_mod_cast hlov3
  have hb1 : (barD1 B : ℝ) / 4 ≤ (barD2 B : ℝ) / (barD1 B : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) h1p]; linarith
  have hb2 : (barD1 B : ℝ) / 16 ≤ (barD3 B : ℝ) / (barD2 B : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) h2p]
    have h1 : (barD1 B : ℝ) ^ 2 * (barD2 B : ℝ) ≤ 4 * (barD2 B : ℝ) ^ 2 := by nlinarith only [hlov1R, h2p]
    nlinarith only [h1, hlov2R, h1p]
  have hb3 : (barD1 B : ℝ) / 64 ≤ (gramDet4 B : ℝ) / (barD3 B : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) h3p]
    have h23 : (barD1 B : ℝ) * (barD2 B : ℝ) ≤ 16 * (barD3 B : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) h2p] at hb2; linarith only [hb2]
    have h1 : (barD1 B : ℝ) * (barD2 B : ℝ) * (barD3 B : ℝ) ≤ 16 * (barD3 B : ℝ) ^ 2 := by nlinarith only [h23, h3p]
    nlinarith only [h1, hlov3R, h2p]
  have hnn0 : 0 ≤ y0 ^ 2 * (barD1 B : ℝ) := mul_nonneg (sq_nonneg _) (le_of_lt h1p)
  have hnn1 : 0 ≤ y1 ^ 2 * ((barD2 B : ℝ) / (barD1 B : ℝ)) := mul_nonneg (sq_nonneg _) (by positivity)
  have hnn2 : 0 ≤ y2 ^ 2 * ((barD3 B : ℝ) / (barD2 B : ℝ)) := mul_nonneg (sq_nonneg _) (by positivity)
  have hnn3 : 0 ≤ (c 3 : ℝ) ^ 2 * ((gramDet4 B : ℝ) / (barD3 B : ℝ)) := mul_nonneg (sq_nonneg _) (by positivity)
  have hc3_sq : (c 3 : ℝ) ^ 2 < 64 := by nlinarith only [hltR, hb3, hnn0, hnn1, hnn2, h1p, sq_nonneg (c 3 : ℝ)]
  have hc3_int : c 3 ^ 2 < 64 := by exact_mod_cast hc3_sq
  have hc3_le : c 3 ≤ 7 := by nlinarith only [hc3_int]
  have hy2_c3 : 4 * y2 ^ 2 + (c 3 : ℝ) ^ 2 < 64 := by
    nlinarith only [hltR, hb2, hb3, hnn0, hnn1, h1p, sq_nonneg y2, sq_nonneg (c 3 : ℝ)]
  have hy1_sq : y1 ^ 2 < 4 := by nlinarith only [hltR, hb1, hnn0, hnn2, hnn3, h1p, sq_nonneg y1]
  have hy1_abs : |y1| < 2 := by rw [abs_lt]; constructor <;> nlinarith only [hy1_sq]
  have hmu32 : |(barNu B 3 2 : ℝ) / (barD3 B : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos h3p, div_le_iff₀ h3p]
    have : |2 * (barNu B 3 2 : ℝ)| ≤ (barD3 B : ℝ) := by exact_mod_cast hsr32
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)] at this; linarith
  have hmu31 : |(barNu B 3 1 : ℝ) / (barD2 B : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos h2p, div_le_iff₀ h2p]
    have : |2 * (barNu B 3 1 : ℝ)| ≤ (barD2 B : ℝ) := by exact_mod_cast hsr31
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)] at this; linarith
  have hmu21 : |(barNu B 2 1 : ℝ) / (barD2 B : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos h2p, div_le_iff₀ h2p]
    have : |2 * (barNu B 2 1 : ℝ)| ≤ (barD2 B : ℝ) := by exact_mod_cast hsr21
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)] at this; linarith
  have hc2_sq : (c 2 : ℝ) ^ 2 < 32 := by
    have h1 : (c 2 : ℝ) = y2 - (c 3 : ℝ) * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ)) := by simp [y2]
    have h2 : |(c 3 : ℝ) * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ))| ≤ (1 / 2) * |(c 3 : ℝ)| := by
      rw [abs_mul]; nlinarith only [hmu32, abs_nonneg (c 3 : ℝ), abs_nonneg ((barNu B 3 2 : ℝ) / (barD3 B : ℝ))]
    have h3 : |(c 2 : ℝ)| ≤ |y2| + (1 / 2) * |(c 3 : ℝ)| := by
      rw [h1]; linarith only [abs_sub y2 ((c 3 : ℝ) * ((barNu B 3 2 : ℝ) / (barD3 B : ℝ))), h2]
    have h4 : (2 * |(c 2 : ℝ)|) ^ 2 ≤ (2 * |y2| + |(c 3 : ℝ)|) ^ 2 := by
      nlinarith only [h3, abs_nonneg (c 2 : ℝ), abs_nonneg y2, abs_nonneg (c 3 : ℝ)]
    have hcs : (2 * |y2| + |(c 3 : ℝ)|) ^ 2 ≤ 2 * (4 * y2 ^ 2 + (c 3 : ℝ) ^ 2) := by
      have : (2 * |y2| - |(c 3 : ℝ)|) ^ 2 ≥ 0 := sq_nonneg _
      have hy2s : |y2| ^ 2 = y2 ^ 2 := sq_abs _
      have hc3s : |(c 3 : ℝ)| ^ 2 = (c 3 : ℝ) ^ 2 := sq_abs _
      nlinarith only [this, hy2s, hc3s]
    have hc2s : |(c 2 : ℝ)| ^ 2 = (c 2 : ℝ) ^ 2 := sq_abs _
    nlinarith only [h4, hcs, hy2_c3, hc2s]
  have hc2_int : c 2 ^ 2 < 32 := by exact_mod_cast hc2_sq
  have hc2_abs : |c 2| ≤ 5 := by rw [abs_le]; constructor <;> nlinarith only [hc2_int]
  have hc2_le5 : |(c 2 : ℝ)| ≤ 5 := by exact_mod_cast hc2_abs
  have hc3_absR : |(c 3 : ℝ)| ≤ 7 := by
    have : |c 3| ≤ 7 := by rw [abs_le]; omega
    exact_mod_cast this
  have hc1_absR : |(c 1 : ℝ)| < 8 := by
    have h1 : (c 1 : ℝ) = y1 - (c 2 : ℝ) * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)) -
        (c 3 : ℝ) * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)) := by simp [y1]; ring
    have h2 : |(c 2 : ℝ) * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ))| ≤ 5 / 2 := by
      rw [abs_mul]; nlinarith only [hc2_le5, hmu21, abs_nonneg (c 2 : ℝ), abs_nonneg ((barNu B 2 1 : ℝ) / (barD2 B : ℝ))]
    have h3 : |(c 3 : ℝ) * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ))| ≤ 7 / 2 := by
      rw [abs_mul]; nlinarith only [hc3_absR, hmu31, abs_nonneg (c 3 : ℝ), abs_nonneg ((barNu B 3 1 : ℝ) / (barD2 B : ℝ))]
    rw [h1]
    have h4 := abs_sub (y1 - (c 2 : ℝ) * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)))
      ((c 3 : ℝ) * ((barNu B 3 1 : ℝ) / (barD2 B : ℝ)))
    have h5 := abs_sub y1 ((c 2 : ℝ) * ((barNu B 2 1 : ℝ) / (barD2 B : ℝ)))
    linarith only [h4, h5, hy1_abs, h2, h3]
  have hc1_int : |c 1| < 8 := by exact_mod_cast hc1_absR
  rw [abs_le] at hc2_abs; rw [abs_lt] at hc1_int
  exact ⟨hc3_le, hc2_abs.1, hc2_abs.2, by omega, by omega⟩

/-- Exact `(7, 5, 7)` SVP enumeration optimality on any `(1/2, 1/2)`-LLL-reduced basis of dim `2..4`. -/
theorem svp_4d_optimal_half {k : Nat} (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (B : Mat4)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (hlll : IsLLLPrefixHalf k B) (best : Vec4)
    (hbest0 : normSq4 best ≤ normSq4 (B 0))
    (hbest_enum : ∀ z3 z2 z1 : Int,
      0 ≤ z3 → z3 ≤ (if k = 4 then 7 else 0) →
      -(if 3 ≤ k then 5 else 0) ≤ z2 → z2 ≤ (if 3 ≤ k then 5 else 0) →
      -7 ≤ z1 → z1 ≤ 7 → (z1 ≠ 0 ∨ z2 ≠ 0 ∨ z3 ≠ 0) →
      normSq4 best ≤ normSq4 (svpCand B z1 z2 z3))
    (c : Fin 4 → Int) (hc : ∀ j : Fin 4, k ≤ j.val → c j = 0)
    (hne : linComb4 B c ≠ 0) :
    normSq4 best ≤ normSq4 (linComb4 B c) := by
  by_cases hge : normSq4 (B 0) ≤ normSq4 (linComb4 B c)
  · exact le_trans hbest0 hge
  push Not at hge
  suffices hmain : ∀ c' : Fin 4 → Int, (∀ j : Fin 4, k ≤ j.val → c' j = 0) →
      0 ≤ c' 3 → linComb4 B c' ≠ 0 → normSq4 (linComb4 B c') < normSq4 (B 0) →
      normSq4 best ≤ normSq4 (linComb4 B c') by
    by_cases hc3 : 0 ≤ c 3
    · exact hmain c hc hc3 hne hge
    · let c' : Fin 4 → Int := fun j => -c j
      have hlc : linComb4 B c' = fun r => -(linComb4 B c r) := by
        ext r; unfold linComb4 c'; ring
      have hns : normSq4 (linComb4 B c') = normSq4 (linComb4 B c) := by
        rw [hlc]; unfold normSq4 dot4; ring
      have hne' : linComb4 B c' ≠ 0 := by
        intro h0; apply hne; ext r; have := congrFun h0 r; rw [hlc] at this; simp at this; exact this
      rw [← hns]
      exact hmain c' (fun j hj => by simp [c', hc j hj]) (by dsimp [c']; omega) hne' (by rwa [hns])
  intro c' hc' hc3' hne' hlt'
  have hnz : c' 1 ≠ 0 ∨ c' 2 ≠ 0 ∨ c' 3 ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨h1, h2, h3⟩
    have hc0 : c' 0 ≠ 0 := by
      intro h0; apply hne'; ext r; simp [linComb4, h0, h1, h2, h3]
    have hcsq : 1 ≤ c' 0 ^ 2 := by have := Int.one_le_abs hc0; rw [← sq_abs]; nlinarith
    have hlc0 : normSq4 (linComb4 B c') = c' 0 ^ 2 * normSq4 (B 0) := by
      unfold normSq4 dot4 linComb4; rw [h1, h2, h3]; ring
    have hnn := normSq4_nonneg (B 0)
    nlinarith
  have hd1 : 0 < normSq4 (B 0) := barD_pos (by omega) hk4 B hpad hdet 1 (by omega)
  have hcand_le : normSq4 (svpCand B (c' 1) (c' 2) (c' 3)) ≤ normSq4 (linComb4 B c') := by
    have h := svpCand_min_z0 B hd1 (c' 1) (c' 2) (c' 3) (c' 0)
    have heq : (fun r => c' 1 * B 1 r + c' 2 * B 2 r + c' 3 * B 3 r + c' 0 * B 0 r) = linComb4 B c' := by
      ext r; unfold linComb4; ring
    rwa [heq] at h
  have hbox : c' 3 ≤ (if k = 4 then 7 else 0) ∧
      -(if 3 ≤ k then 5 else 0) ≤ c' 2 ∧ c' 2 ≤ (if 3 ≤ k then 5 else 0) ∧
      -7 ≤ c' 1 ∧ c' 1 ≤ 7 := by
    have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · have hb := svp_bounds_k2_half B hpad hdet hlll c' (hc' 2 (by decide)) (hc' 3 (by decide)) hlt'
      simp; omega
    · have hb := svp_bounds_k3_half B hpad hdet hlll c' (hc' 3 (by decide)) hlt'
      simp; omega
    · have hb := svp_bounds_k4_half B hpad hdet hlll c' hc3' hlt'
      simp; exact hb
  exact le_trans (hbest_enum (c' 3) (c' 2) (c' 1) hc3' hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2.1 hbox.2.2.2.2 hnz) hcand_le

def GAMMA_LLL_HALF_NUM : Nat := 131836323
def GAMMA_LLL_HALF_DEN : Nat := 46611179

/-- Pure `(1/2, 1/2)`-LLL certification: `‖b_0‖₂ ≤ 2^(3/2) * |det B|^(1/k)` for all `1 ≤ k ≤ 4`! -/
theorem hermiteShortVector_of_lll_half {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (basis : Basis k) (hdet : basis.det ≠ 0) (B : Mat4)
    (hpad : RowPadded k B) (hdetB : (extractBasis hk4 B).det ^ 2 = basis.det ^ 2)
    (hlat0 : InLattice basis (extractVec hk4 (B 0)))
    (hlll : IsLLLPrefixHalf k B) :
    HermiteShortVector GAMMA_LLL_HALF_NUM GAMMA_LLL_HALF_DEN basis (extractVec hk4 (B 0)) := by
  have hdet_ne : (extractBasis hk4 B).det ≠ 0 := by
    intro h0; rw [h0] at hdetB; simp at hdetB; exact hdet (sq_eq_zero_iff.mp hdetB.symm)
  have hd := barD_pos hk1 hk4 B hpad hdet_ne
  have hd1 : 0 < barD1 B := hd 1 (by omega)
  have hne0 : extractVec hk4 (B 0) ≠ 0 := by
    intro h0
    have hsq := normSq4_extractVec hk4 (B 0) (fun r hr => hpad 0 r (by omega) hr)
    rw [h0] at hsq
    have : squaredNorm (0 : Vector k) = 0 := by unfold squaredNorm; simp
    rw [this] at hsq; change (0 : Int) = barD1 B at hsq; omega
  refine ⟨hne0, hlat0, ?_⟩
  unfold HermiteLengthBound
  have hsq_eq : squaredNorm (extractVec hk4 (B 0)) = barD1 B := by
    have := normSq4_extractVec hk4 (B 0) (fun r hr => hpad 0 r (by omega) hr)
    simpa [barD1, gram, normSq4] using this
  rw [hsq_eq]
  have hdet_pos : (0 : ℝ) < |(basis.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hdet)
  have h1p : (0 : ℝ) < barD1 B := by exact_mod_cast hd1
  have hgam_sq : (8 : ℝ) ≤ ((GAMMA_LLL_HALF_NUM : ℝ) / (GAMMA_LLL_HALF_DEN : ℝ)) ^ 2 := by
    unfold GAMMA_LLL_HALF_NUM GAMMA_LLL_HALF_DEN; norm_num
  have hgam_pos : (0 : ℝ) < (GAMMA_LLL_HALF_NUM : ℝ) / (GAMMA_LLL_HALF_DEN : ℝ) := by
    unfold GAMMA_LLL_HALF_NUM GAMMA_LLL_HALF_DEN; positivity
  have hdk_eq : barD B ⟨k, by omega⟩ = basis.det ^ 2 := by
    rw [barD_eq_det_sq hk1 hk4 B hpad, hdetB]
  -- Prove barD1 B ^ k ≤ 4 ^ (k * (k - 1) / 2) * barD B k = 4 ^ (k*(k-1)/2) * basis.det ^ 2
  have hpow : (Real.sqrt (barD1 B : ℝ)) ^ (2 * k) ≤
      ((GAMMA_LLL_HALF_NUM : ℝ) / (GAMMA_LLL_HALF_DEN : ℝ) * |(basis.det : ℝ)| ^ ((k : ℝ)⁻¹)) ^ (2 * k) := by
    rw [pow_mul, Real.sq_sqrt (le_of_lt h1p), mul_pow]
    have hdetk : (|(basis.det : ℝ)| ^ ((k : ℝ)⁻¹)) ^ (2 * k) = (basis.det : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdet_pos)]
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      rw [show ((2 * k : Nat) : ℝ) = 2 * (k : ℝ) by push_cast; ring,
          show (k : ℝ)⁻¹ * (2 * (k : ℝ)) = 2 by field_simp,
          show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hdetk]
    have hgam_k : (8 : ℝ) ^ k ≤ ((GAMMA_LLL_HALF_NUM : ℝ) / (GAMMA_LLL_HALF_DEN : ℝ)) ^ (2 * k) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hgam_sq k
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl
    · have : barD1 B = basis.det ^ 2 := hdk_eq
      have hR : (barD1 B : ℝ) = (basis.det : ℝ) ^ 2 := by exact_mod_cast this
      rw [hR]; nlinarith [hgam_k, sq_nonneg (basis.det : ℝ)]
    · have hlov1 : barD1 B ^ 2 ≤ 4 * (1 * barD2 B) := by
        simpa [barD] using lll_lovasz_quarter (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) B hpad hdet_ne hlll 1 (by decide) (by decide)
      have : barD2 B = basis.det ^ 2 := hdk_eq
      have hR : (barD1 B : ℝ) ^ 2 ≤ 4 * (basis.det : ℝ) ^ 2 := by exact_mod_cast (by linarith : barD1 B ^ 2 ≤ 4 * basis.det ^ 2)
      nlinarith [hgam_k, sq_nonneg (basis.det : ℝ)]
    · have hlov1 : barD1 B ^ 2 ≤ 4 * (1 * barD2 B) := by
        simpa [barD] using lll_lovasz_quarter (by decide : 1 ≤ 3) (by decide : 3 ≤ 4) B hpad hdet_ne hlll 1 (by decide) (by decide)
      have hlov2 : barD2 B ^ 2 ≤ 4 * (barD1 B * barD3 B) := by
        simpa [barD] using lll_lovasz_quarter (by decide : 1 ≤ 3) (by decide : 3 ≤ 4) B hpad hdet_ne hlll 2 (by decide) (by decide)
      have hd3 : barD3 B = basis.det ^ 2 := hdk_eq
      have hd2p : 0 < barD2 B := hd 2 (by decide)
      have h3 : barD1 B ^ 3 ≤ 64 * basis.det ^ 2 := by
        have h1 : barD1 B ^ 4 ≤ 16 * barD2 B ^ 2 := by nlinarith
        have h2 : barD1 B ^ 4 ≤ 64 * barD1 B * barD3 B := by nlinarith
        rw [hd3] at h2; nlinarith
      have hR : (barD1 B : ℝ) ^ 3 ≤ 64 * (basis.det : ℝ) ^ 2 := by exact_mod_cast h3
      nlinarith [hgam_k, sq_nonneg (basis.det : ℝ)]
    · have hlov1 : barD1 B ^ 2 ≤ 4 * (1 * barD2 B) := by
        simpa [barD] using lll_lovasz_quarter (by decide : 1 ≤ 4) (le_refl 4) B hpad hdet_ne hlll 1 (by decide) (by decide)
      have hlov2 : barD2 B ^ 2 ≤ 4 * (barD1 B * barD3 B) := by
        simpa [barD] using lll_lovasz_quarter (by decide : 1 ≤ 4) (le_refl 4) B hpad hdet_ne hlll 2 (by decide) (by decide)
      have hlov3 : barD3 B ^ 2 ≤ 4 * (barD2 B * gramDet4 B) := by
        simpa [barD] using lll_lovasz_quarter (by decide : 1 ≤ 4) (le_refl 4) B hpad hdet_ne hlll 3 (by decide) (by decide)
      have hd4 : gramDet4 B = basis.det ^ 2 := hdk_eq
      have hd2p : 0 < barD2 B := hd 2 (by decide)
      have hd3p : 0 < barD3 B := hd 3 (by decide)
      have h4 : barD1 B ^ 4 ≤ 4096 * basis.det ^ 2 := by
        have h1 : barD1 B ^ 3 ≤ 64 * barD3 B := by
          have ha : barD1 B ^ 4 ≤ 16 * barD2 B ^ 2 := by nlinarith
          have hb : barD1 B ^ 4 ≤ 64 * barD1 B * barD3 B := by nlinarith
          nlinarith
        have hd12 : barD1 B * barD2 B ≤ 16 * barD3 B := by nlinarith
        have h6 : barD1 B ^ 4 * barD2 B ≤ 4096 * barD2 B * gramDet4 B := by
          have h3s : barD1 B ^ 3 * (barD1 B * barD2 B) ≤ (64 * barD3 B) * (16 * barD3 B) :=
            mul_le_mul h1 hd12 (by positivity) (by positivity)
          nlinarith
        rw [hd4] at h6; nlinarith
      have hR : (barD1 B : ℝ) ^ 4 ≤ 4096 * (basis.det : ℝ) ^ 2 := by exact_mod_cast h4
      nlinarith [hgam_k, sq_nonneg (basis.det : ℝ)]
  exact le_of_pow_le_pow_left₀ (by omega : 2 * k ≠ 0) (by positivity) hpow

/-- General `(a/b, 1/2)`-LLL Hermite-SVP certification for any `1/4 < a/b ≤ 1` and `1 ≤ k ≤ 4`! -/
theorem hermiteShortVector_of_lll_ab {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (a b : Int) (hb : 0 < b) (hp_pos : 0 < 4 * a - b) (hab : a ≤ b)
    (gNum gDen : Nat) (hgNum : 0 < gNum) (hgDen : 0 < gDen)
    (hgam : ((4 * b : Int) : ℝ) ^ 6 ≤ ((4 * a - b : Int) : ℝ) ^ 6 * ((gNum : ℝ) / (gDen : ℝ)) ^ 8)
    (basis : Basis k) (hdet : basis.det ≠ 0) (B : Mat4)
    (hpad : RowPadded k B) (hdetB : (extractBasis hk4 B).det ^ 2 = basis.det ^ 2)
    (hlat0 : InLattice basis (extractVec hk4 (B 0)))
    (hlll : IsLLLPrefixAB a b k B) :
    HermiteShortVector gNum gDen basis (extractVec hk4 (B 0)) := by
  have hdet_ne : (extractBasis hk4 B).det ≠ 0 := by
    intro h0; rw [h0] at hdetB; simp at hdetB; exact hdet (sq_eq_zero_iff.mp hdetB.symm)
  have hd := barD_pos hk1 hk4 B hpad hdet_ne
  have hd1 : 0 < barD1 B := hd 1 (by omega)
  have hne0 : extractVec hk4 (B 0) ≠ 0 := by
    intro h0
    have hsq := normSq4_extractVec hk4 (B 0) (fun r hr => hpad 0 r (by omega) hr)
    rw [h0] at hsq
    have : squaredNorm (0 : Vector k) = 0 := by unfold squaredNorm; simp
    rw [this] at hsq; change (0 : Int) = barD1 B at hsq; omega
  refine ⟨hne0, hlat0, ?_⟩
  unfold HermiteLengthBound
  have hsq_eq : squaredNorm (extractVec hk4 (B 0)) = barD1 B := by
    have := normSq4_extractVec hk4 (B 0) (fun r hr => hpad 0 r (by omega) hr)
    simpa [barD1, gram, normSq4] using this
  rw [hsq_eq]
  have hdet_pos : (0 : ℝ) < |(basis.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hdet)
  have h1p : (0 : ℝ) < barD1 B := by exact_mod_cast hd1
  set p : Int := 4 * a - b
  set q : Int := 4 * b
  set g : ℝ := (gNum : ℝ) / (gDen : ℝ)
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hpq : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : p ≤ q)
  have hg_pos : (0 : ℝ) < g := div_pos (by exact_mod_cast hgNum) (by exact_mod_cast hgDen)
  set C : ℝ := (q : ℝ) / (p : ℝ)
  have hC1 : (1 : ℝ) ≤ C := (one_le_div hpR).mpr hpq
  have hC6 : C ^ 6 ≤ g ^ 8 := by
    rw [div_pow, div_le_iff₀ (pow_pos hpR 6)]
    simpa [mul_comm] using hgam
  have hg1 : (1 : ℝ) ≤ g := by
    have h1 : (1 : ℝ) ^ 8 ≤ g ^ 8 := by
      have : (1 : ℝ) ≤ C ^ 6 := one_le_pow₀ hC1
      linarith
    exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (le_of_lt hg_pos) h1
  have hdk_eq : barD B ⟨k, by omega⟩ = basis.det ^ 2 := by
    rw [barD_eq_det_sq hk1 hk4 B hpad, hdetB]
  have hpow : (Real.sqrt (barD1 B : ℝ)) ^ (2 * k) ≤
      (g * |(basis.det : ℝ)| ^ ((k : ℝ)⁻¹)) ^ (2 * k) := by
    rw [pow_mul, Real.sq_sqrt (le_of_lt h1p), mul_pow]
    have hdetk : (|(basis.det : ℝ)| ^ ((k : ℝ)⁻¹)) ^ (2 * k) = (basis.det : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdet_pos)]
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      rw [show ((2 * k : Nat) : ℝ) = 2 * (k : ℝ) by push_cast; ring,
          show (k : ℝ)⁻¹ * (2 * (k : ℝ)) = 2 by field_simp,
          show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hdetk]
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl
    · have hR : (barD1 B : ℝ) = (basis.det : ℝ) ^ 2 := by exact_mod_cast hdk_eq
      have hg2 : (1 : ℝ) ≤ g ^ 2 := one_le_pow₀ hg1
      rw [hR]; simp only [pow_one, mul_one]; nlinarith [hg2, sq_nonneg (basis.det : ℝ)]
    · have hlov1 : p * barD1 B ^ 2 ≤ q * (1 * barD2 B) := by
        simpa [barD, p, q] using lll_lovasz_ab (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) a b hb B hpad hdet_ne hlll 1 (by decide) (by decide)
      have h2 : p * barD1 B ^ 2 ≤ q * basis.det ^ 2 := by rw [← hdk_eq]; change p * barD1 B ^ 2 ≤ q * barD2 B; linarith
      have h2R : (barD1 B : ℝ) ^ 2 ≤ C * (basis.det : ℝ) ^ 2 := by
        have h : (p : ℝ) * (barD1 B : ℝ) ^ 2 ≤ (q : ℝ) * (basis.det : ℝ) ^ 2 := by exact_mod_cast h2
        rw [show C * (basis.det : ℝ) ^ 2 = (q : ℝ) * (basis.det : ℝ) ^ 2 / (p : ℝ) by ring, le_div_iff₀ hpR]
        linarith
      have hCg4 : C ≤ g ^ 4 := by
        have h1 : C ^ 2 ≤ C ^ 6 := pow_le_pow_right₀ hC1 (by decide)
        have h2' : C ^ 2 ≤ (g ^ 4) ^ 2 := by
          calc C ^ 2 ≤ C ^ 6 := h1
            _ ≤ g ^ 8 := hC6
            _ = (g ^ 4) ^ 2 := by ring
        exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) h2'
      exact le_trans h2R (mul_le_mul_of_nonneg_right hCg4 (sq_nonneg _))
    · have hlov1 : p * barD1 B ^ 2 ≤ q * (1 * barD2 B) := by
        simpa [barD, p, q] using lll_lovasz_ab (by decide : 1 ≤ 3) (by decide : 3 ≤ 4) a b hb B hpad hdet_ne hlll 1 (by decide) (by decide)
      have hlov2 : p * barD2 B ^ 2 ≤ q * (barD1 B * barD3 B) := by
        simpa [barD, p, q] using lll_lovasz_ab (by decide : 1 ≤ 3) (by decide : 3 ≤ 4) a b hb B hpad hdet_ne hlll 2 (by decide) (by decide)
      have hd2p : 0 < barD2 B := hd 2 (by decide)
      have h3 : p ^ 3 * barD1 B ^ 3 ≤ q ^ 3 * basis.det ^ 2 := by
        have hsq1 : (p * barD1 B ^ 2) ^ 2 ≤ (q * barD2 B) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have hm1 : p * (p * barD1 B ^ 2) ^ 2 ≤ p * (q * barD2 B) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq1 (by omega)
        have hm2 : q ^ 2 * (p * barD2 B ^ 2) ≤ q ^ 2 * (q * (barD1 B * barD3 B)) :=
          mul_le_mul_of_nonneg_left hlov2 (by positivity)
        have h4 : p ^ 3 * barD1 B ^ 3 * barD1 B ≤ q ^ 3 * barD3 B * barD1 B := by
          have ha : p * (q * barD2 B) ^ 2 = q ^ 2 * (p * barD2 B ^ 2) := by ring
          have hb1 : p * (p * barD1 B ^ 2) ^ 2 = p ^ 3 * barD1 B ^ 3 * barD1 B := by ring
          have hb2 : q ^ 2 * (q * (barD1 B * barD3 B)) = q ^ 3 * barD3 B * barD1 B := by ring
          linarith
        have h3d : p ^ 3 * barD1 B ^ 3 ≤ q ^ 3 * barD3 B := le_of_mul_le_mul_right h4 hd1
        have hd3 : barD3 B = basis.det ^ 2 := hdk_eq
        rwa [hd3] at h3d
      have h3R : (barD1 B : ℝ) ^ 3 ≤ C ^ 3 * (basis.det : ℝ) ^ 2 := by
        have h : (p : ℝ) ^ 3 * (barD1 B : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 * (basis.det : ℝ) ^ 2 := by exact_mod_cast h3
        rw [div_pow, show (q : ℝ) ^ 3 / (p : ℝ) ^ 3 * (basis.det : ℝ) ^ 2 = (q : ℝ) ^ 3 * (basis.det : ℝ) ^ 2 / (p : ℝ) ^ 3 by ring,
            le_div_iff₀ (pow_pos hpR 3)]
        linarith
      have hC3g6 : C ^ 3 ≤ g ^ 6 := by
        have h1 : (C ^ 3) ^ 4 ≤ (C ^ 6) ^ 3 := by
          rw [← pow_mul, ← pow_mul]; exact pow_le_pow_right₀ hC1 (by decide)
        have h2' : (C ^ 6) ^ 3 ≤ (g ^ 8) ^ 3 := pow_le_pow_left₀ (by positivity) hC6 3
        have h3' : (C ^ 3) ^ 4 ≤ (g ^ 6) ^ 4 := by
          calc (C ^ 3) ^ 4 ≤ (C ^ 6) ^ 3 := h1
            _ ≤ (g ^ 8) ^ 3 := h2'
            _ = (g ^ 6) ^ 4 := by ring
        exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h3'
      exact le_trans h3R (mul_le_mul_of_nonneg_right hC3g6 (sq_nonneg _))
    · have hlov1 : p * barD1 B ^ 2 ≤ q * (1 * barD2 B) := by
        simpa [barD, p, q] using lll_lovasz_ab (by decide : 1 ≤ 4) (le_refl 4) a b hb B hpad hdet_ne hlll 1 (by decide) (by decide)
      have hlov2 : p * barD2 B ^ 2 ≤ q * (barD1 B * barD3 B) := by
        simpa [barD, p, q] using lll_lovasz_ab (by decide : 1 ≤ 4) (le_refl 4) a b hb B hpad hdet_ne hlll 2 (by decide) (by decide)
      have hlov3 : p * barD3 B ^ 2 ≤ q * (barD2 B * gramDet4 B) := by
        simpa [barD, p, q] using lll_lovasz_ab (by decide : 1 ≤ 4) (le_refl 4) a b hb B hpad hdet_ne hlll 3 (by decide) (by decide)
      have hd2p : 0 < barD2 B := hd 2 (by decide)
      have hd3p : 0 < barD3 B := hd 3 (by decide)
      have h4 : p ^ 6 * barD1 B ^ 4 ≤ q ^ 6 * basis.det ^ 2 := by
        have hsq1 : (p * barD1 B ^ 2) ^ 2 ≤ (q * barD2 B) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have hm1 : p * (p * barD1 B ^ 2) ^ 2 ≤ p * (q * barD2 B) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq1 (by omega)
        have hm2 : q ^ 2 * (p * barD2 B ^ 2) ≤ q ^ 2 * (q * (barD1 B * barD3 B)) :=
          mul_le_mul_of_nonneg_left hlov2 (by positivity)
        have h3d : p ^ 3 * barD1 B ^ 3 ≤ q ^ 3 * barD3 B := by
          have ha : p * (q * barD2 B) ^ 2 = q ^ 2 * (p * barD2 B ^ 2) := by ring
          have hb1 : p * (p * barD1 B ^ 2) ^ 2 = p ^ 3 * barD1 B ^ 3 * barD1 B := by ring
          have hb2 : q ^ 2 * (q * (barD1 B * barD3 B)) = q ^ 3 * barD3 B * barD1 B := by ring
          exact le_of_mul_le_mul_right (by linarith) hd1
        have h12 : p ^ 2 * barD1 B * barD2 B ≤ q ^ 2 * barD3 B := by
          have hmul : (p * barD1 B ^ 2) * (p * barD2 B ^ 2) ≤ (q * barD2 B) * (q * (barD1 B * barD3 B)) :=
            mul_le_mul (by linarith) hlov2 (by positivity) (by positivity)
          have hd12 : 0 < barD1 B * barD2 B := mul_pos hd1 hd2p
          have hre1 : (p * barD1 B ^ 2) * (p * barD2 B ^ 2) = (p ^ 2 * barD1 B * barD2 B) * (barD1 B * barD2 B) := by ring
          have hre2 : (q * barD2 B) * (q * (barD1 B * barD3 B)) = (q ^ 2 * barD3 B) * (barD1 B * barD2 B) := by ring
          exact le_of_mul_le_mul_right (by linarith) hd12
        have h5 : (p ^ 3 * barD1 B ^ 3) * (p ^ 2 * barD1 B * barD2 B) ≤ (q ^ 3 * barD3 B) * (q ^ 2 * barD3 B) :=
          mul_le_mul h3d h12 (by positivity) (by positivity)
        have h6a : p * (p ^ 5 * barD1 B ^ 4 * barD2 B) ≤ p * (q ^ 5 * barD3 B ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by omega)
        have h6b : q ^ 5 * (p * barD3 B ^ 2) ≤ q ^ 5 * (q * (barD2 B * gramDet4 B)) :=
          mul_le_mul_of_nonneg_left hlov3 (by positivity)
        have hd4 : gramDet4 B = basis.det ^ 2 := hdk_eq
        have h6c : (p ^ 6 * barD1 B ^ 4) * barD2 B ≤ (q ^ 6 * gramDet4 B) * barD2 B := by
          have ha : p * (q ^ 5 * barD3 B ^ 2) = q ^ 5 * (p * barD3 B ^ 2) := by ring
          have hb1 : p * (p ^ 5 * barD1 B ^ 4 * barD2 B) = (p ^ 6 * barD1 B ^ 4) * barD2 B := by ring
          have hb2 : q ^ 5 * (q * (barD2 B * gramDet4 B)) = (q ^ 6 * gramDet4 B) * barD2 B := by ring
          linarith
        have h6d : p ^ 6 * barD1 B ^ 4 ≤ q ^ 6 * gramDet4 B := le_of_mul_le_mul_right h6c hd2p
        rwa [hd4] at h6d
      have h4R : (barD1 B : ℝ) ^ 4 ≤ C ^ 6 * (basis.det : ℝ) ^ 2 := by
        have h : (p : ℝ) ^ 6 * (barD1 B : ℝ) ^ 4 ≤ (q : ℝ) ^ 6 * (basis.det : ℝ) ^ 2 := by exact_mod_cast h4
        rw [div_pow, show (q : ℝ) ^ 6 / (p : ℝ) ^ 6 * (basis.det : ℝ) ^ 2 = (q : ℝ) ^ 6 * (basis.det : ℝ) ^ 2 / (p : ℝ) ^ 6 by ring,
            le_div_iff₀ (pow_pos hpR 6)]
        linarith
      exact le_trans h4R (mul_le_mul_of_nonneg_right hC6 (sq_nonneg _))
  exact le_of_pow_le_pow_left₀ (by omega : 2 * k ≠ 0) (by positivity) hpow

end HermiteSVP.Dim4
