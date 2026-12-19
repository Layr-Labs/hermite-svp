import Challenge
import Mathlib.Tactic

namespace HermiteSVP.Enum27

structure Vec2 where
  x : Int
  y : Int
  deriving DecidableEq

def Vec2.norm (v : Vec2) : Int := v.x * v.x + v.y * v.y
def Vec2.dot (u v : Vec2) : Int := u.x * v.x + u.y * v.y
def Vec2.det (u v : Vec2) : Int := u.x * v.y - u.y * v.x
def Vec2.subMul (v : Vec2) (q : Int) (u : Vec2) : Vec2 := ⟨v.x - q * u.x, v.y - q * u.y⟩
def Vec2.neg (v : Vec2) : Vec2 := ⟨-v.x, -v.y⟩
def Vec2.toVector (v : Vec2) : Vector 2 := fun i => if i.val = 0 then v.x else v.y

theorem Vec2.norm_nonneg (v : Vec2) : 0 ≤ v.norm := by
  unfold Vec2.norm; nlinarith

theorem Vec2.lagrange (u v : Vec2) :
    u.norm * v.norm - (u.dot v) ^ 2 = (u.det v) ^ 2 := by
  unfold Vec2.norm Vec2.dot Vec2.det; ring

theorem Vec2.norm_pos_of_det_ne_zero {u v : Vec2} (h : u.det v ≠ 0) :
    0 < u.norm ∧ 0 < v.norm := by
  have hlag := Vec2.lagrange u v
  have hdet : 0 < (u.det v) ^ 2 := sq_pos_of_ne_zero h
  have hu : 0 ≤ u.norm := u.norm_nonneg
  have hv : 0 ≤ v.norm := v.norm_nonneg
  constructor <;> nlinarith

theorem Vec2.norm_subMul (u v : Vec2) (q : Int) :
    (v.subMul q u).norm = v.norm - 2 * q * u.dot v + q * q * u.norm := by
  unfold Vec2.subMul Vec2.norm Vec2.dot; ring

theorem Vec2.det_subMul (u v : Vec2) (q : Int) :
    u.det (v.subMul q u) = u.det v := by
  unfold Vec2.subMul Vec2.det; ring

theorem Vec2.det_swap (u v : Vec2) : v.det u = -(u.det v) := by
  unfold Vec2.det; ring

def basisCol0 (basis : Basis 2) : Vec2 := ⟨basis 0 0, basis 1 0⟩
def basisCol1 (basis : Basis 2) : Vec2 := ⟨basis 0 1, basis 1 1⟩

theorem det_basisCols (basis : Basis 2) :
    (basisCol0 basis).det (basisCol1 basis) = basis.det := by
  rw [Matrix.det_fin_two]
  unfold basisCol0 basisCol1 Vec2.det
  simp only [mul_comm]

def linComb (basis : Basis 2) (c0 c1 : Int) : Vec2 :=
  ⟨c0 * basis 0 0 + c1 * basis 0 1, c0 * basis 1 0 + c1 * basis 1 1⟩

theorem inLattice_linComb (basis : Basis 2) (c0 c1 : Int) :
    InLattice basis (linComb basis c0 c1).toVector := by
  refine ⟨fun j => if j.val = 0 then c0 else c1, fun i => ?_⟩
  fin_cases i <;> simp [linComb, Vec2.toVector, Fin.sum_univ_two] <;> ring

theorem squaredNorm_toVector (v : Vec2) : squaredNorm v.toVector = v.norm := by
  simp [squaredNorm, Vec2.toVector, Vec2.norm, Fin.sum_univ_two]
  ring

/-- Existence of a Gauss-reduced basis vector `w = c0 * col0 + c1 * col1` via well-founded descent
on `u.norm + v.norm`. -/
private theorem exists_gauss_reduced_aux (basis : Basis 2) :
    ∀ s : Nat, ∀ a0 a1 b0 b1 : Int,
      let u := linComb basis a0 a1
      let v := linComb basis b0 b1
      u.det v ≠ 0 →
      |u.det v| = |basis.det| →
      (u.norm + v.norm).toNat ≤ s →
      ∃ c0 c1 : Int,
        let w := linComb basis c0 c1
        0 < w.norm ∧ 3 * w.norm ^ 2 ≤ 4 * basis.det ^ 2 := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a0 a1 b0 b1 u v hdet_ne hdet_eq hsum
    have hpos := Vec2.norm_pos_of_det_ne_zero hdet_ne
    by_cases hlt : v.norm < u.norm
    · -- Swap u and v, then reduce u by v or check if already reduced
      have hdet_swap : v.det u ≠ 0 := by rw [Vec2.det_swap]; omega
      have hdet_swap_eq : |v.det u| = |basis.det| := by rw [Vec2.det_swap, abs_neg]; exact hdet_eq
      by_cases hred : |2 * v.dot u| ≤ v.norm
      · refine ⟨b0, b1, hpos.2, ?_⟩
        have hlag := Vec2.lagrange v u
        have hdsq : (2 * v.dot u) ^ 2 ≤ v.norm ^ 2 := by
          rw [← sq_abs (2 * v.dot u)]
          exact pow_le_pow_left₀ (abs_nonneg _) hred 2
        have hds : v.det u ^ 2 = basis.det ^ 2 := by
          rw [← sq_abs, ← sq_abs basis.det, hdet_swap_eq]
        nlinarith
      · -- Either v.dot u > v.norm / 2 (use q = 1) or -2 * v.dot u > v.norm (use q = -1)
        by_cases hgt : v.norm < 2 * v.dot u
        · have hu' : linComb basis (a0 - b0) (a1 - b1) = u.subMul 1 v := by
            simp only [linComb, Vec2.subMul, u, v]; congr 1 <;> ring
          have hnorm' : (u.subMul 1 v).norm < u.norm := by
            rw [Vec2.norm_subMul]; linarith
          have hsum' : ((u.subMul 1 v).norm + v.norm).toNat < s := by
            have := (u.subMul 1 v).norm_nonneg
            omega
          apply ih ((u.subMul 1 v).norm + v.norm).toNat hsum' (a0 - b0) (a1 - b1) b0 b1
          · rw [hu', Vec2.det_swap, Vec2.det_subMul, ← Vec2.det_swap]; exact hdet_ne
          · rw [hu', Vec2.det_swap, Vec2.det_subMul, ← Vec2.det_swap]; exact hdet_eq
          · rw [hu']
        · have hneg : v.norm < -(2 * v.dot u) := by
            rw [abs_le] at hred; omega
          have hu' : linComb basis (a0 + b0) (a1 + b1) = u.subMul (-1) v := by
            simp only [linComb, Vec2.subMul, u, v]; congr 1 <;> ring
          have hnorm' : (u.subMul (-1) v).norm < u.norm := by
            rw [Vec2.norm_subMul]; linarith
          have hsum' : ((u.subMul (-1) v).norm + v.norm).toNat < s := by
            have := (u.subMul (-1) v).norm_nonneg
            omega
          apply ih ((u.subMul (-1) v).norm + v.norm).toNat hsum' (a0 + b0) (a1 + b1) b0 b1
          · rw [hu', Vec2.det_swap, Vec2.det_subMul, ← Vec2.det_swap]; exact hdet_ne
          · rw [hu', Vec2.det_swap, Vec2.det_subMul, ← Vec2.det_swap]; exact hdet_eq
          · rw [hu']
    · -- u.norm ≤ v.norm
      have hle : u.norm ≤ v.norm := by omega
      by_cases hred : |2 * u.dot v| ≤ u.norm
      · refine ⟨a0, a1, hpos.1, ?_⟩
        have hlag := Vec2.lagrange u v
        have hdsq : (2 * u.dot v) ^ 2 ≤ u.norm ^ 2 := by
          rw [← sq_abs (2 * u.dot v)]
          exact pow_le_pow_left₀ (abs_nonneg _) hred 2
        have hds : u.det v ^ 2 = basis.det ^ 2 := by
          rw [← sq_abs, ← sq_abs basis.det, hdet_eq]
        nlinarith
      · by_cases hgt : u.norm < 2 * u.dot v
        · have hv' : linComb basis (b0 - a0) (b1 - a1) = v.subMul 1 u := by
            simp only [linComb, Vec2.subMul, u, v]; congr 1 <;> ring
          have hnorm' : (v.subMul 1 u).norm < v.norm := by
            rw [Vec2.norm_subMul]; linarith
          have hsum' : (u.norm + (v.subMul 1 u).norm).toNat < s := by
            have := (v.subMul 1 u).norm_nonneg
            omega
          apply ih (u.norm + (v.subMul 1 u).norm).toNat hsum' a0 a1 (b0 - a0) (b1 - a1)
          · rw [hv', Vec2.det_subMul]; exact hdet_ne
          · rw [hv', Vec2.det_subMul]; exact hdet_eq
          · rw [hv']
        · have hneg : u.norm < -(2 * u.dot v) := by
            rw [abs_le] at hred; omega
          have hv' : linComb basis (b0 + a0) (b1 + a1) = v.subMul (-1) u := by
            simp only [linComb, Vec2.subMul, u, v]; congr 1 <;> ring
          have hnorm' : (v.subMul (-1) u).norm < v.norm := by
            rw [Vec2.norm_subMul]; linarith
          have hsum' : (u.norm + (v.subMul (-1) u).norm).toNat < s := by
            have := (v.subMul (-1) u).norm_nonneg
            omega
          apply ih (u.norm + (v.subMul (-1) u).norm).toNat hsum' a0 a1 (b0 + a0) (b1 + a1)
          · rw [hv', Vec2.det_subMul]; exact hdet_ne
          · rw [hv', Vec2.det_subMul]; exact hdet_eq
          · rw [hv']

private theorem abs_lt_of_pow4_lt {x B : Int} (hB : 0 ≤ B) (h : x ^ 4 < B ^ 4) : -B < x ∧ x < B := by
  have habs : |x| < B := by
    by_contra hge
    have hle : B ≤ |x| := not_lt.mp hge
    have h4 : B ^ 4 ≤ |x| ^ 4 := pow_le_pow_left₀ hB hle 4
    have h1 : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
    have h2 : x ^ 4 = (x ^ 2) ^ 2 := by ring
    rw [h1, sq_abs, ← h2] at h4
    omega
  exact abs_lt.mp habs

/-- Every eligible full-rank 2×2 basis admits a nonzero integer combination `(c0, c1)`
with `0 ≤ c0 < 2^18`, `-2^18 < c1 < 2^18`, `|w.x|, |w.y| < 2^18`, and `3 * w.norm^2 ≤ 4 * det^2`. -/
theorem exists_short_combination (basis : Basis 2)
    (hdet_ne : basis.det ≠ 0)
    (hbound : ∀ i j : Fin 2, |basis i j| < (2 : Int) ^ 17) :
    ∃ c0 c1 : Int,
      0 ≤ c0 ∧ c0 < (2 : Int) ^ 18 ∧
      -(2 : Int) ^ 18 < c1 ∧ c1 < (2 : Int) ^ 18 ∧
      (c0 ≠ 0 ∨ c1 ≠ 0) ∧
      -(2 : Int) ^ 18 < (linComb basis c0 c1).x ∧ (linComb basis c0 c1).x < (2 : Int) ^ 18 ∧
      -(2 : Int) ^ 18 < (linComb basis c0 c1).y ∧ (linComb basis c0 c1).y < (2 : Int) ^ 18 ∧
      0 < (linComb basis c0 c1).norm ∧ 3 * (linComb basis c0 c1).norm ^ 2 ≤ 4 * basis.det ^ 2 := by
  have hu0 : linComb basis 1 0 = basisCol0 basis := by
    simp [linComb, basisCol0]
  have hv0 : linComb basis 0 1 = basisCol1 basis := by
    simp [linComb, basisCol1]
  have hdet0 : (linComb basis 1 0).det (linComb basis 0 1) = basis.det := by
    rw [hu0, hv0, det_basisCols]
  obtain ⟨a0, a1, hpos, hherm⟩ :=
    exists_gauss_reduced_aux basis ((linComb basis 1 0).norm + (linComb basis 0 1).norm).toNat
      1 0 0 1 (by rw [hdet0]; exact hdet_ne) (by rw [hdet0]) le_rfl
  -- Flip sign if a0 < 0 so c0 ≥ 0
  have hchoose : ∃ c0 c1 : Int, 0 ≤ c0 ∧
      0 < (linComb basis c0 c1).norm ∧ 3 * (linComb basis c0 c1).norm ^ 2 ≤ 4 * basis.det ^ 2 := by
    by_cases ha : 0 ≤ a0
    · exact ⟨a0, a1, ha, hpos, hherm⟩
    · refine ⟨-a0, -a1, by omega, ?_, ?_⟩
      · have hnorm_neg : (linComb basis (-a0) (-a1)).norm = (linComb basis a0 a1).norm := by
          simp only [linComb, Vec2.norm]; ring
        rw [hnorm_neg]; exact hpos
      · have hnorm_neg : (linComb basis (-a0) (-a1)).norm = (linComb basis a0 a1).norm := by
          simp only [linComb, Vec2.norm]; ring
        rw [hnorm_neg]
        exact hherm
  obtain ⟨c0, c1, hc0_nn, hw_pos, hw_herm⟩ := hchoose
  set w := linComb basis c0 c1
  -- Entry bounds
  have hb00 : |basis 0 0| ≤ 131071 := by have := hbound 0 0; omega
  have hb01 : |basis 0 1| ≤ 131071 := by have := hbound 0 1; omega
  have hb10 : |basis 1 0| ≤ 131071 := by have := hbound 1 0; omega
  have hb11 : |basis 1 1| ≤ 131071 := by have := hbound 1 1; omega
  have hsq00 : basis 0 0 ^ 2 ≤ 131071 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb00 2
  have hsq01 : basis 0 1 ^ 2 ≤ 131071 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb01 2
  have hsq10 : basis 1 0 ^ 2 ≤ 131071 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb10 2
  have hsq11 : basis 1 1 ^ 2 ≤ 131071 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb11 2
  have hu_norm_le : (basisCol0 basis).norm ≤ 2 * 131071 ^ 2 := by
    unfold basisCol0 Vec2.norm; nlinarith
  have hv_norm_le : (basisCol1 basis).norm ≤ 2 * 131071 ^ 2 := by
    unfold basisCol1 Vec2.norm; nlinarith
  -- Det bound: det^2 ≤ u.norm * v.norm ≤ 4 * 131071^4
  have hdet_sq_le : basis.det ^ 2 ≤ 4 * 131071 ^ 4 := by
    have hlag := Vec2.lagrange (basisCol0 basis) (basisCol1 basis)
    rw [det_basisCols] at hlag
    have hun := (basisCol0 basis).norm_nonneg
    have hvn := (basisCol1 basis).norm_nonneg
    nlinarith
  have hdet_sq_ge : (1 : Int) ≤ basis.det ^ 2 := by
    have : basis.det ≠ 0 := hdet_ne
    nlinarith
  -- Cramer's rule identities
  have hcramer0 : basis.det * c0 = w.x * basis 1 1 - w.y * basis 0 1 := by
    rw [Matrix.det_fin_two]; simp only [w, linComb]; ring
  have hcramer1 : basis.det * c1 = basis 0 0 * w.y - basis 1 0 * w.x := by
    rw [Matrix.det_fin_two]; simp only [w, linComb]; ring
  -- Cauchy-Schwarz for Cramer's rule
  have hcs0 : (basis.det * c0) ^ 2 ≤ w.norm * (basisCol1 basis).norm := by
    rw [hcramer0]; unfold basisCol1 Vec2.norm
    have : (w.x * basis 1 1 - w.y * basis 0 1) ^ 2 + (w.x * basis 0 1 + w.y * basis 1 1) ^ 2 =
        (w.x * w.x + w.y * w.y) * (basis 0 1 * basis 0 1 + basis 1 1 * basis 1 1) := by ring
    nlinarith
  have hcs1 : (basis.det * c1) ^ 2 ≤ w.norm * (basisCol0 basis).norm := by
    rw [hcramer1]; unfold basisCol0 Vec2.norm
    have : (basis 0 0 * w.y - basis 1 0 * w.x) ^ 2 + (basis 0 0 * w.x + basis 1 0 * w.y) ^ 2 =
        (w.x * w.x + w.y * w.y) * (basis 0 0 * basis 0 0 + basis 1 0 * basis 1 0) := by ring
    nlinarith
  -- Bound c0^4 and c1^4 cleanly without degree-4 nlinarith
  have hconst : (16 : Int) * 131071 ^ 4 < 3 * ((2 : Int) ^ 18) ^ 4 := by decide
  have hdp : 0 < basis.det ^ 2 := sq_pos_of_ne_zero hdet_ne
  have hc0_4 : 3 * c0 ^ 4 < 3 * ((2 : Int) ^ 18) ^ 4 := by
    have hv_nn := (basisCol1 basis).norm_nonneg
    have h1 : (basis.det * c0) ^ 4 ≤ (w.norm * (basisCol1 basis).norm) ^ 2 := by
      have : (basis.det * c0) ^ 4 = ((basis.det * c0) ^ 2) ^ 2 := by ring
      rw [this]
      exact pow_le_pow_left₀ (sq_nonneg _) hcs0 2
    have h2 : basis.det ^ 2 * (3 * basis.det ^ 2 * c0 ^ 4) ≤
        basis.det ^ 2 * (4 * (basisCol1 basis).norm ^ 2) := by
      calc basis.det ^ 2 * (3 * basis.det ^ 2 * c0 ^ 4)
          = 3 * (basis.det * c0) ^ 4 := by ring
        _ ≤ 3 * (w.norm * (basisCol1 basis).norm) ^ 2 := by linarith
        _ = (3 * w.norm ^ 2) * (basisCol1 basis).norm ^ 2 := by ring
        _ ≤ (4 * basis.det ^ 2) * (basisCol1 basis).norm ^ 2 :=
            mul_le_mul_of_nonneg_right hw_herm (sq_nonneg _)
        _ = basis.det ^ 2 * (4 * (basisCol1 basis).norm ^ 2) := by ring
    have h3 : 3 * basis.det ^ 2 * c0 ^ 4 ≤ 4 * (basisCol1 basis).norm ^ 2 :=
      le_of_mul_le_mul_left h2 hdp
    have h4 : (basisCol1 basis).norm ^ 2 ≤ (2 * 131071 ^ 2) ^ 2 :=
      pow_le_pow_left₀ hv_nn hv_norm_le 2
    have h5 : 3 * c0 ^ 4 ≤ 3 * basis.det ^ 2 * c0 ^ 4 := by
      have hc0_4_nn : 0 ≤ 3 * c0 ^ 4 := by positivity
      calc 3 * c0 ^ 4 = 1 * (3 * c0 ^ 4) := by ring
        _ ≤ basis.det ^ 2 * (3 * c0 ^ 4) := mul_le_mul_of_nonneg_right hdet_sq_ge hc0_4_nn
        _ = 3 * basis.det ^ 2 * c0 ^ 4 := by ring
    have h6 : 4 * (2 * 131071 ^ 2) ^ 2 = (16 : Int) * 131071 ^ 4 := by ring
    linarith
  have hc1_4 : 3 * c1 ^ 4 < 3 * ((2 : Int) ^ 18) ^ 4 := by
    have hu_nn := (basisCol0 basis).norm_nonneg
    have h1 : (basis.det * c1) ^ 4 ≤ (w.norm * (basisCol0 basis).norm) ^ 2 := by
      have : (basis.det * c1) ^ 4 = ((basis.det * c1) ^ 2) ^ 2 := by ring
      rw [this]
      exact pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    have h2 : basis.det ^ 2 * (3 * basis.det ^ 2 * c1 ^ 4) ≤
        basis.det ^ 2 * (4 * (basisCol0 basis).norm ^ 2) := by
      calc basis.det ^ 2 * (3 * basis.det ^ 2 * c1 ^ 4)
          = 3 * (basis.det * c1) ^ 4 := by ring
        _ ≤ 3 * (w.norm * (basisCol0 basis).norm) ^ 2 := by linarith
        _ = (3 * w.norm ^ 2) * (basisCol0 basis).norm ^ 2 := by ring
        _ ≤ (4 * basis.det ^ 2) * (basisCol0 basis).norm ^ 2 :=
            mul_le_mul_of_nonneg_right hw_herm (sq_nonneg _)
        _ = basis.det ^ 2 * (4 * (basisCol0 basis).norm ^ 2) := by ring
    have h3 : 3 * basis.det ^ 2 * c1 ^ 4 ≤ 4 * (basisCol0 basis).norm ^ 2 :=
      le_of_mul_le_mul_left h2 hdp
    have h4 : (basisCol0 basis).norm ^ 2 ≤ (2 * 131071 ^ 2) ^ 2 :=
      pow_le_pow_left₀ hu_nn hu_norm_le 2
    have h5 : 3 * c1 ^ 4 ≤ 3 * basis.det ^ 2 * c1 ^ 4 := by
      have hc1_4_nn : 0 ≤ 3 * c1 ^ 4 := by positivity
      calc 3 * c1 ^ 4 = 1 * (3 * c1 ^ 4) := by ring
        _ ≤ basis.det ^ 2 * (3 * c1 ^ 4) := mul_le_mul_of_nonneg_right hdet_sq_ge hc1_4_nn
        _ = 3 * basis.det ^ 2 * c1 ^ 4 := by ring
    have h6 : 4 * (2 * 131071 ^ 2) ^ 2 = (16 : Int) * 131071 ^ 4 := by ring
    linarith
  have hc0_lt : c0 < (2 : Int) ^ 18 := (abs_lt_of_pow4_lt (by decide) (by omega : c0 ^ 4 < ((2 : Int) ^ 18) ^ 4)).2
  have hc1_b := abs_lt_of_pow4_lt (by decide) (by omega : c1 ^ 4 < ((2 : Int) ^ 18) ^ 4)
  have hne : c0 ≠ 0 ∨ c1 ≠ 0 := by
    by_contra h0
    have hc0 : c0 = 0 := by omega
    have hc1 : c1 = 0 := by omega
    subst hc0; subst hc1
    simp [w, linComb, Vec2.norm] at hw_pos
  -- Bound w.x and w.y
  have hwx_4 : 3 * w.x ^ 4 < 3 * ((2 : Int) ^ 18) ^ 4 := by
    have hle : w.x ^ 2 ≤ w.norm := by unfold Vec2.norm; nlinarith
    have h1 : (w.x ^ 2) ^ 2 ≤ w.norm ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hle 2
    have h2 : w.x ^ 4 = (w.x ^ 2) ^ 2 := by ring
    linarith
  have hwy_4 : 3 * w.y ^ 4 < 3 * ((2 : Int) ^ 18) ^ 4 := by
    have hle : w.y ^ 2 ≤ w.norm := by unfold Vec2.norm; nlinarith
    have h1 : (w.y ^ 2) ^ 2 ≤ w.norm ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hle 2
    have h2 : w.y ^ 4 = (w.y ^ 2) ^ 2 := by ring
    linarith
  have hwx_b := abs_lt_of_pow4_lt (by decide) (by omega : w.x ^ 4 < ((2 : Int) ^ 18) ^ 4)
  have hwy_b := abs_lt_of_pow4_lt (by decide) (by omega : w.y ^ 4 < ((2 : Int) ^ 18) ^ 4)
  exact ⟨c0, c1, hc0_nn, hc0_lt, hc1_b.1, hc1_b.2, hne,
    hwx_b.1, hwx_b.2, hwy_b.1, hwy_b.2, hw_pos, hw_herm⟩

/-- Any nonzero 2D lattice vector `w` with `3 * w.norm^2 ≤ 4 * basis.det^2` satisfies
the exact binary64-optimal Hermite-SVP bound `87967528 / 81863009`. -/
theorem short_of_norm_bound {basis : Basis 2} {w : Vec2}
    (hw_pos : 0 < w.norm) (hw_lat : InLattice basis w.toVector)
    (hherm : 3 * w.norm ^ 2 ≤ 4 * basis.det ^ 2) :
    HermiteShortVector 87967528 81863009 basis w.toVector := by
  refine ⟨?_, hw_lat, ?_⟩
  · intro h0
    have hsq : squaredNorm w.toVector = 0 := by rw [h0]; simp [squaredNorm]
    rw [squaredNorm_toVector] at hsq
    omega
  · unfold HermiteLengthBound
    rw [squaredNorm_toVector]
    have hconst : (4 : Int) * (81863009 : Int) ^ 4 ≤ 3 * (87967528 : Int) ^ 4 := by decide
    have hint4 : (81863009 : Int) ^ 4 * w.norm ^ 2 ≤ (87967528 : Int) ^ 4 * basis.det ^ 2 := by
      nlinarith
    have hreal4 : ((81863009 : ℝ) ^ 4) * (w.norm : ℝ) ^ 2 ≤
        ((87967528 : ℝ) ^ 4) * (basis.det : ℝ) ^ 2 := by
      have h := (Int.cast_le (R := ℝ)).mpr hint4
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h
      exact h
    have hreal2 : (81863009 : ℝ) ^ 2 * (w.norm : ℝ) ≤
        (87967528 : ℝ) ^ 2 * |(basis.det : ℝ)| := by
      have hl : 0 ≤ (81863009 : ℝ) ^ 2 * (w.norm : ℝ) := by positivity
      have hr : 0 ≤ (87967528 : ℝ) ^ 2 * |(basis.det : ℝ)| := by positivity
      have hsq : ((81863009 : ℝ) ^ 2 * (w.norm : ℝ)) ^ 2 ≤
          ((87967528 : ℝ) ^ 2 * |(basis.det : ℝ)|) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]
        linarith
      nlinarith
    have hdiv : (w.norm : ℝ) ≤ ((87967528 : ℝ) / (81863009 : ℝ)) ^ 2 * |(basis.det : ℝ)| := by
      have hpos : (0 : ℝ) < (81863009 : ℝ) ^ 2 := by positivity
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpos]
      linarith
    have hrhs_nonneg : 0 ≤ (87967528 : ℝ) / (81863009 : ℝ) * |(basis.det : ℝ)| ^ ((2 : ℝ)⁻¹) := by
      positivity
    rw [Real.sqrt_le_iff]
    refine ⟨hrhs_nonneg, ?_⟩
    change (w.norm : ℝ) ≤ ((87967528 : ℝ) / (81863009 : ℝ) * |(basis.det : ℝ)| ^ ((2 : ℝ)⁻¹)) ^ 2
    rw [mul_pow, ← Real.rpow_natCast (|(basis.det : ℝ)| ^ (2 : ℝ)⁻¹) 2,
        ← Real.rpow_mul (abs_nonneg _)]
    have hhalf : (2 : ℝ)⁻¹ * (2 : Nat) = 1 := by norm_num
    rw [hhalf, Real.rpow_one]
    exact hdiv

end HermiteSVP.Enum27
