import Submission.LLLMathGen3

/-!
# Exact Error Analysis and Termination of Fixed-Point Cholesky LLL (`1 ≤ k ≤ 1024`)

Provides a completely general, pure-power-of-2 error analysis of fixed-point
Cholesky LLL with fractional scale `2^P` (`P = 64 * P_words`):

1. `gsR_eq_cholesky`: exact Cholesky identity
   `gsR B i j = (gramMat B i j : ℚ) - ∑ l < j, gsMuQ B j l * gsR B i l`.
2. `FPCholeskyInv`: static invariant on rows `0 .. i - 1`:
   - `|gsMuQ B a b| ≤ 501 / 1000`
   - `gsSqQ B a ≤ alpha * gsSqQ B (a + 1)` (for `alpha ≤ 7 / 5`)
   - `|(D a : ℚ) / 2^P - gsSqQ B a| ≤ 8^a / 2^P * gsSqQ B a`
   - `|(MU a b : ℚ) / 2^P - gsMuQ B a b| ≤ 4 * 8^b / 2^P`
3. `fp_cholesky_reduced_err`: proves a single Cholesky pass on a size-reduced row `i`
   preserves `|R_row[j]/2^P - gsR B i j| ≤ 8^j/2^P * gsSqQ B j` (`j < i`),
   `|MU_row[j]/2^P - gsMuQ B i j| ≤ 4 * 8^j/2^P` (`j < i`), and
   `|R_row[i]/2^P - gsSqQ B i| ≤ (7/10) * 8^i/2^P * gsSqQ B (i - 1)`.
4. `fp_cholesky_unreduced_err`: proves a single Cholesky pass on an unreduced row `i`
   (with `rowSqQ B i ≤ M1`) satisfies `|R_row[j]/2^P - gsR B i j| ≤ 16^j * S1 / 2^P * gsSqQ B j`
   and `|MU_row[j]/2^P - gsMuQ B i j| ≤ 2^(4*j + 3) * S1 / 2^P`.
5. `fp_size_reduce_correct`: proves 1-pass backward size-reduction (`j = i - 1 .. 0`)
   with `q = round(MU_row[j] / 2^P)` achieves exact `|gsMuQ B' i j| ≤ 501 / 1000` for all
   `j < i`, while bounding `|q| ≤ 2^(j + 2) * S1` and `|B'[i][c]|`.
6. `fp_lovasz_sound`: proves the integer fixed-point Lovasz test guarantees either
   exact Lovasz reduction `gsSqQ B (i - 1) ≤ alpha * gsSqQ B i` (preserving `FPCholeskyInv`
   to `i + 1`) or strict potential decrease `lllPhi B' * delta_den ≤ lllPhi B * delta_swap_num`.
7. `fp_lll_hermite_bound`: proves `squaredNorm (B 0) ≤ alpha^((k - 1) / 2) * |det B|^(2 / k)`.
-/

namespace HermiteSVP.FP

open scoped BigOperators
open HermiteSVP.Gen

/-- Exact Gram-Schmidt projection inner product `r_{i,j} = ⟨b_i, b_j^*⟩`. -/
noncomputable def gsR {k : Nat} (B : Fin k → Fin k → Int) (i j : Nat) (hi : i < k) (hj : j < k) : ℚ :=
  gsDot (fun r => (B ⟨i, hi⟩ r : ℚ)) (bStar B j hj)

/-- Rational squared norm of row `i`. -/
def rowSqQ {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) (hi : i < k) : ℚ :=
  (gramMat B ⟨i, hi⟩ ⟨i, hi⟩ : ℚ)

theorem rowSqQ_eq_sum {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) (hi : i < k) :
    rowSqQ B i hi = ∑ r : Fin k, (B ⟨i, hi⟩ r : ℚ) ^ 2 := by
  simp [rowSqQ, gramMat, sq]

theorem gsR_self {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i : Nat} (hi : i < k) : gsR B i i hi hi = gsSqQ B i hi := by
  have hb := bStar_props B hdet
  unfold gsR gsSqQ
  have hrow : (fun r => (B ⟨i, hi⟩ r : ℚ)) =
      fun r => bStar B i hi r + ∑ l : Fin i, gsMuQ B i l.val hi (by omega) * bStar B l.val (by omega) r := by
    funext r; exact row_eq_bStar_sum B hi r
  rw [hrow]
  have hadd : gsDot (fun r => bStar B i hi r +
        ∑ l : Fin i, gsMuQ B i l.val hi (by omega) * bStar B l.val (by omega) r) (bStar B i hi) =
      gsDot (bStar B i hi) (bStar B i hi) +
        ∑ l : Fin i, gsMuQ B i l.val hi (by omega) * gsDot (bStar B l.val (by omega)) (bStar B i hi) := by
    simp only [gsDot, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hadd]
  have hzero : ∑ l : Fin i, gsMuQ B i l.val hi (by omega) * gsDot (bStar B l.val (by omega)) (bStar B i hi) = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [gsDot_comm, (hb i hi).1 l.val l.isLt, mul_zero]
  rw [hzero, add_zero]

theorem gsR_eq_mu_mul_gsSqQ {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i j : Nat} (hi : i < k) (hj : j < k) (_hji : j < i) :
    gsR B i j hi hj = gsMuQ B i j hi hj * gsSqQ B j hj := by
  have hpos := (bStar_props B hdet j hj).2.1
  unfold gsMuQ gsR
  exact (div_mul_cancel₀ _ hpos.ne').symm

theorem gsR_eq_cholesky {k : Nat} (B : Fin k → Fin k → Int)
    {i j : Nat} (hi : i < k) (hj : j < k) :
    gsR B i j hi hj = (gramMat B ⟨i, hi⟩ ⟨j, hj⟩ : ℚ) -
      ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * gsR B i l.val hi (by omega) := by
  have hrow : (fun r => (B ⟨j, hj⟩ r : ℚ)) =
      fun r => bStar B j hj r + ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * bStar B l.val (by omega) r := by
    funext r; exact row_eq_bStar_sum B hj r
  have hgram : (gramMat B ⟨i, hi⟩ ⟨j, hj⟩ : ℚ) =
      gsDot (fun r => (B ⟨i, hi⟩ r : ℚ)) (fun r => (B ⟨j, hj⟩ r : ℚ)) := by
    simp [gramMat, gsDot]
  rw [hgram, hrow]
  have hsplit : gsDot (fun r => (B ⟨i, hi⟩ r : ℚ))
        (fun r => bStar B j hj r + ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * bStar B l.val (by omega) r) =
      gsR B i j hi hj + ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * gsR B i l.val hi (by omega) := by
    simp only [gsDot, gsR, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun r _ => by ring
  linarith

/-- Cauchy-Schwarz: `(gsR B i j)^2 ≤ rowSqQ B i * gsSqQ B j`. -/
theorem gsR_sq_le_rowSqQ_mul_gsSqQ {k : Nat} (B : Fin k → Fin k → Int)
    {i j : Nat} (hi : i < k) (hj : j < k) :
    (gsR B i j hi hj) ^ 2 ≤ rowSqQ B i hi * gsSqQ B j hj := by
  unfold gsR gsSqQ
  rw [rowSqQ_eq_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin k)))
    (f := fun r => (B ⟨i, hi⟩ r : ℚ)) (g := fun r => bStar B j hj r)
  simpa [gsDot, sq] using hcs

/-- Floor division by `2^P` error: `0 ≤ x / 2^P - (x / 2^P_floor) < 1`. -/
theorem floor_div_pow2_err (x : Int) (P : Nat) :
    |(x : ℚ) / (2 : ℚ) ^ P - ((x / ((2 : Int) ^ P) : Int) : ℚ)| < 1 := by
  have hpos : (0 : Int) < 2 ^ P := by positivity
  have hdiv := Int.mul_ediv_add_emod x ((2 : Int) ^ P)
  have hmod_nn := Int.emod_nonneg x hpos.ne'
  have hmod_lt := Int.emod_lt_of_pos x hpos
  have hQ : (x : ℚ) = (2 : ℚ) ^ P * ((x / ((2 : Int) ^ P) : Int) : ℚ) + ((x % ((2 : Int) ^ P) : Int) : ℚ) := by
    exact_mod_cast hdiv.symm
  have hposQ : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hdiff : (x : ℚ) / (2 : ℚ) ^ P - ((x / ((2 : Int) ^ P) : Int) : ℚ) =
      ((x % ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P := by
    rw [hQ]; field_simp [hposQ.ne']; ring
  rw [hdiff, abs_of_nonneg (div_nonneg (by exact_mod_cast hmod_nn) hposQ.le), div_lt_one hposQ]
  exact_mod_cast hmod_lt

/-- Rounding division by `2^P`: `q = (x + 2^(P-1)) / 2^P` satisfies `|x / 2^P - q| ≤ 1/2`. -/
theorem round_div_pow2_err (x : Int) {P : Nat} (hP : 1 ≤ P) :
    let q := (x + (2 : Int) ^ (P - 1)) / ((2 : Int) ^ P)
    |(x : ℚ) / (2 : ℚ) ^ P - (q : ℚ)| ≤ 1 / 2 := by
  intro q
  have hpos : (0 : Int) < 2 ^ P := by positivity
  have hposQ : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have h2 : (2 : Int) ^ P = 2 * 2 ^ (P - 1) := by
    conv_lhs => rw [show P = (P - 1) + 1 by omega]
    rw [pow_succ]; ring
  have hdiv := Int.mul_ediv_add_emod (x + (2 : Int) ^ (P - 1)) ((2 : Int) ^ P)
  have hmod_nn := Int.emod_nonneg (x + (2 : Int) ^ (P - 1)) hpos.ne'
  have hmod_lt := Int.emod_lt_of_pos (x + (2 : Int) ^ (P - 1)) hpos
  have hbound : |2 * (x - q * 2 ^ P)| ≤ 2 ^ P := by
    rw [abs_le]; constructor <;> nlinarith
  have hboundQ : |(2 : ℚ) * ((x : ℚ) - (q : ℚ) * (2 : ℚ) ^ P)| ≤ (2 : ℚ) ^ P := by
    exact_mod_cast hbound
  have h1 : (x : ℚ) / (2 : ℚ) ^ P - (q : ℚ) = ((x : ℚ) - (q : ℚ) * (2 : ℚ) ^ P) / (2 : ℚ) ^ P := by
    field_simp [hposQ.ne']
  rw [h1, abs_div, abs_of_pos hposQ, div_le_iff₀ hposQ]
  have h2q : 2 * |(x : ℚ) - (q : ℚ) * (2 : ℚ) ^ P| ≤ (2 : ℚ) ^ P := by
    rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 2)] at hboundQ
  linarith

/-- Static Cholesky invariant on the already-reduced prefix `0 .. i - 1`. -/
structure FPCholeskyInv {k : Nat} (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int)
    (D : Nat → Int) (i P : Nat) (alpha : ℚ) : Prop where
  hi : i ≤ k
  hdet : (Matrix.of B).det ≠ 0
  halpha_ge : 1 ≤ alpha
  halpha_le : alpha ≤ 287 / 200
  hP_big : (163 / 50 : ℚ) ^ k * 100000000 ≤ (2 : ℚ) ^ P
  hmu : ∀ a b (ha : a < i) (hb : b < a), |gsMuQ B a b (by omega) (by omega)| ≤ 501 / 1000
  hlov : ∀ a (ha : a + 1 < i), gsSqQ B a (by omega) ≤ alpha * gsSqQ B (a + 1) (by omega)
  hlov_mu : ∀ a (ha : a + 1 < i),
    (1 / alpha + (501 / 1000 : ℚ) ^ 2) * gsSqQ B a (by omega) ≤
      gsSqQ B (a + 1) (by omega) + (gsMuQ B (a + 1) a (by omega) (by omega)) ^ 2 * gsSqQ B a (by omega)
  hD_err : ∀ a (ha : a < i),
    |(D a : ℚ) / (2 : ℚ) ^ P - gsSqQ B a (by omega)| ≤ 100 * ((163 / 50 : ℚ) ^ a / (2 : ℚ) ^ P) * gsSqQ B a (by omega)
  hMU_err : ∀ a b (ha : a < i) (hb : b < a),
    |(MU a b : ℚ) / (2 : ℚ) ^ P - gsMuQ B a b (by omega) (by omega)| ≤ 152 * ((163 / 50 : ℚ) ^ b / (2 : ℚ) ^ P)

/-- Lower bound `1 ≤ alpha^j * gsSqQ B j` for any `j < i` under `FPCholeskyInv`. -/
theorem fp_gsSqQ_lower {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    {j : Nat} (hj : j < i) :
    (1 : ℚ) ≤ alpha ^ j * gsSqQ B j (lt_of_lt_of_le hj inv.hi) := by
  have hik : i ≤ k := inv.hi
  have hchain : ∀ m (hm : m < i), gsSqQ B 0 (by omega) ≤ alpha ^ m * gsSqQ B m (by omega) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := inv.hlov m hm
      have ha_nn : (0 : ℚ) ≤ alpha ^ m := pow_nonneg (by linarith [inv.halpha_ge]) m
      calc gsSqQ B 0 (by omega) ≤ alpha ^ m * gsSqQ B m (by omega) := h1
        _ ≤ alpha ^ m * (alpha * gsSqQ B (m + 1) (by omega)) := mul_le_mul_of_nonneg_left h2 ha_nn
        _ = alpha ^ (m + 1) * gsSqQ B (m + 1) (by omega) := by rw [pow_succ]; ring
  have h0_ge1 : (1 : ℚ) ≤ gsSqQ B 0 (by omega) := by
    rw [gsSqQ_eq_bD_div B inv.hdet (by omega), bD_zero]
    have hpos : 0 < bD (gramMat B) 1 := bD_gram_pos B inv.hdet (by omega)
    have h1 : (1 : Int) ≤ bD (gramMat B) 1 := by omega
    simp only [Int.cast_one, div_one]; exact_mod_cast h1
  exact h0_ge1.trans (hchain j hj)

/-- Ratio bound `gsSqQ B l ≤ alpha^(j - l) * gsSqQ B j` for `l ≤ j < i`. -/
theorem fp_gsSqQ_ratio {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    {l j : Nat} (hlj : l ≤ j) (hj : j < i) :
    gsSqQ B l (lt_of_le_of_lt hlj (lt_of_lt_of_le hj inv.hi)) ≤
      alpha ^ (j - l) * gsSqQ B j (lt_of_lt_of_le hj inv.hi) := by
  have hik : i ≤ k := inv.hi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlj
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := inv.hlov (l + d) (by omega)
    have ha_nn : (0 : ℚ) ≤ alpha ^ d := pow_nonneg (by linarith [inv.halpha_ge]) d
    calc gsSqQ B l (by omega) ≤ alpha ^ d * gsSqQ B (l + d) (by omega) := h1
      _ ≤ alpha ^ d * (alpha * gsSqQ B (l + d + 1) (by omega)) := mul_le_mul_of_nonneg_left h2 ha_nn
      _ = alpha ^ (d + 1) * gsSqQ B (l + (d + 1)) (by omega) := by rw [pow_succ]; ring

/-- Positive diagonal guarantee: `(999/1000) * gsSqQ B a ≤ (D a : ℚ) / 2^P` and `0 < D a`. -/
theorem fp_D_pos {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    {a : Nat} (ha : a < i) :
    (999 / 1000 : ℚ) * gsSqQ B a (lt_of_lt_of_le ha inv.hi) ≤ (D a : ℚ) / (2 : ℚ) ^ P ∧ 0 < D a := by
  have hik : i ≤ k := inv.hi
  have hgs_pos : 0 < gsSqQ B a (by omega) := (bStar_props B inv.hdet a (by omega)).2.1
  have hB : (163 / 50 : ℚ) ^ a ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hsmall : 100 * ((163 / 50 : ℚ) ^ a / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
    rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [inv.hP_big]
  have herr := (abs_le.mp (inv.hD_err a ha)).1
  have hlow : (999 / 1000 : ℚ) * gsSqQ B a (by omega) ≤ (D a : ℚ) / (2 : ℚ) ^ P := by
    nlinarith
  have hD_posQ : (0 : ℚ) < (D a : ℚ) / (2 : ℚ) ^ P := by nlinarith
  have hD_pos : (0 : ℚ) < (D a : ℚ) := (div_pos_iff_of_pos_right hP_pos).mp hD_posQ
  exact ⟨hlow, by exact_mod_cast hD_pos⟩

/-- Quotient error lemma: if `|r_hat - r| ≤ eR * d`, `|d_hat - d| ≤ eD * d`, `|r / d| ≤ M`,
`(999/1000)*d ≤ d_hat`, and `mu_hat = floor(2^P * R_hat / D_hat) / 2^P`, then
`|mu_hat - r / d| ≤ (1000/999) * (eR + M * eD) + 1 / 2^P`. -/
theorem fp_quot_err {R_hat D_hat : Int} {r d eR eD M : ℚ} {P : Nat}
    (hd : 0 < d) (hD_low : (999 / 1000 : ℚ) * d ≤ (D_hat : ℚ) / (2 : ℚ) ^ P)
    (hR : |(R_hat : ℚ) / (2 : ℚ) ^ P - r| ≤ eR * d)
    (hD : |(D_hat : ℚ) / (2 : ℚ) ^ P - d| ≤ eD * d)
    (hM : |r / d| ≤ M) :
    let q : Int := (R_hat * (2 : Int) ^ P) / D_hat
    |(q : ℚ) / (2 : ℚ) ^ P - r / d| ≤ (1000 / 999 : ℚ) * (eR + M * eD) + 1 / (2 : ℚ) ^ P := by
  intro q
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hD_posQ : (0 : ℚ) < (D_hat : ℚ) / (2 : ℚ) ^ P := by linarith
  have hD_pos_rat : (0 : ℚ) < (D_hat : ℚ) := (div_pos_iff_of_pos_right hP_pos).mp hD_posQ
  have hD_pos : 0 < D_hat := by exact_mod_cast hD_pos_rat
  -- Integer floor division error: |(q : ℚ) - (R_hat * 2^P : ℚ) / D_hat| < 1
  have hfloor : |(q : ℚ) - ((R_hat : ℚ) * (2 : ℚ) ^ P) / (D_hat : ℚ)| < 1 := by
    have hdiv := Int.mul_ediv_add_emod (R_hat * (2 : Int) ^ P) D_hat
    have hmod_nn := Int.emod_nonneg (R_hat * (2 : Int) ^ P) hD_pos.ne'
    have hmod_lt := Int.emod_lt_of_pos (R_hat * (2 : Int) ^ P) hD_pos
    have hQ : ((R_hat : ℚ) * (2 : ℚ) ^ P) = (D_hat : ℚ) * (q : ℚ) + ((R_hat * (2 : Int) ^ P % D_hat : Int) : ℚ) := by
      exact_mod_cast hdiv.symm
    have hdiff : (q : ℚ) - ((R_hat : ℚ) * (2 : ℚ) ^ P) / (D_hat : ℚ) =
        -(((R_hat * (2 : Int) ^ P % D_hat : Int) : ℚ) / (D_hat : ℚ)) := by
      rw [hQ]; field_simp [hD_pos_rat.ne']; ring
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (by exact_mod_cast hmod_nn) hD_pos_rat.le),
      div_lt_one hD_pos_rat]
    exact_mod_cast hmod_lt
  have hfl_div : |(q : ℚ) / (2 : ℚ) ^ P - ((R_hat : ℚ) / (2 : ℚ) ^ P) / ((D_hat : ℚ) / (2 : ℚ) ^ P)| ≤
      1 / (2 : ℚ) ^ P := by
    have heq : (q : ℚ) / (2 : ℚ) ^ P - ((R_hat : ℚ) / (2 : ℚ) ^ P) / ((D_hat : ℚ) / (2 : ℚ) ^ P) =
        ((q : ℚ) - ((R_hat : ℚ) * (2 : ℚ) ^ P) / (D_hat : ℚ)) / (2 : ℚ) ^ P := by
      field_simp [hP_pos.ne', hD_pos_rat.ne']
    rw [heq, abs_div, abs_of_pos hP_pos]
    exact (div_le_div_iff_of_pos_right hP_pos).mpr hfloor.le
  -- Continuous quotient perturbation: |r_hat / d_hat - r / d| = |(r_hat - r) - (r/d)*(d_hat - d)| / d_hat
  let r_hat : ℚ := (R_hat : ℚ) / (2 : ℚ) ^ P
  let d_hat : ℚ := (D_hat : ℚ) / (2 : ℚ) ^ P
  have hcont : |r_hat / d_hat - r / d| ≤ (1000 / 999 : ℚ) * (eR + M * eD) := by
    have hdhat_pos : 0 < d_hat := hD_posQ
    have hid : r_hat / d_hat - r / d = ((r_hat - r) - (r / d) * (d_hat - d)) / d_hat := by
      field_simp [hd.ne', hdhat_pos.ne']; ring
    rw [hid, abs_div, abs_of_pos hD_posQ, div_le_iff₀ hD_posQ]
    have hnum : |(r_hat - r) - (r / d) * (d_hat - d)| ≤ (eR + M * eD) * d := by
      calc |(r_hat - r) - (r / d) * (d_hat - d)|
          ≤ |r_hat - r| + |(r / d) * (d_hat - d)| := abs_sub _ _
        _ = |r_hat - r| + |r / d| * |d_hat - d| := by rw [abs_mul]
        _ ≤ eR * d + M * (eD * d) := add_le_add hR (mul_le_mul hM hD (abs_nonneg _) (le_trans (abs_nonneg _) hM))
        _ = (eR + M * eD) * d := by ring
    have henn : 0 ≤ eR + M * eD := by
      have heR : 0 ≤ eR := by nlinarith [abs_nonneg (r_hat - r)]
      have heD : 0 ≤ eD := by nlinarith [abs_nonneg (d_hat - d)]
      have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
      positivity
    calc |(r_hat - r) - (r / d) * (d_hat - d)|
        ≤ (eR + M * eD) * d := hnum
      _ = (1000 / 999 : ℚ) * (eR + M * eD) * ((999 / 1000 : ℚ) * d) := by ring
      _ ≤ (1000 / 999 : ℚ) * (eR + M * eD) * d_hat :=
          mul_le_mul_of_nonneg_left hD_low (by positivity)
  calc |(q : ℚ) / (2 : ℚ) ^ P - r / d|
      = |((q : ℚ) / (2 : ℚ) ^ P - r_hat / d_hat) + (r_hat / d_hat - r / d)| := by congr 1; ring
    _ ≤ |(q : ℚ) / (2 : ℚ) ^ P - r_hat / d_hat| + |r_hat / d_hat - r / d| := abs_add_le _ _
    _ ≤ 1 / (2 : ℚ) ^ P + (1000 / 999 : ℚ) * (eR + M * eD) := add_le_add hfl_div hcont
    _ = (1000 / 999 : ℚ) * (eR + M * eD) + 1 / (2 : ℚ) ^ P := add_comm _ _

/-- Key geometric contraction for base `B = 13/4`, `C_D = 100`, `C_MU = 152`, `alpha ≤ 287 / 200`:
`∑_{l < j} (15794/125) * (13/4)^l * alpha^(j - l) + j * alpha^j ≤ 100 * (13/4)^j` for all `j ≥ 1`. -/
theorem fp_geom_sum_le {alpha : ℚ} (ha_nn : 0 ≤ alpha) (ha_le : alpha ≤ 287 / 200) :
    ∀ j : Nat, 1 ≤ j →
      (∑ l ∈ Finset.range j, (15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l * alpha ^ (j - l)) +
        (j : ℚ) * alpha ^ j ≤ 100 * (163 / 50 : ℚ) ^ j := by
  intro j hj
  have hterm : ∀ l ∈ Finset.range j,
      (15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l * alpha ^ (j - l) ≤
        (15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l * (287 / 200 : ℚ) ^ (j - l) := fun l _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn ha_le _) (by positivity)
  have h1 := Finset.sum_le_sum hterm
  have h2 : (j : ℚ) * alpha ^ j ≤ (j : ℚ) * (287 / 200 : ℚ) ^ j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn ha_le _) (Nat.cast_nonneg _)
  have hgeom : ∑ l ∈ Finset.range j, (163 / 50 : ℚ) ^ l * (287 / 200 : ℚ) ^ (j - l) =
      (287 / 365 : ℚ) * ((163 / 50 : ℚ) ^ j - (287 / 200 : ℚ) ^ j) := by
    clear hj h1 h2 hterm
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hshift : ∑ l ∈ Finset.range m, (163 / 50 : ℚ) ^ l * (287 / 200 : ℚ) ^ (m + 1 - l) =
          (287 / 200 : ℚ) * ∑ l ∈ Finset.range m, (163 / 50 : ℚ) ^ l * (287 / 200 : ℚ) ^ (m - l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlm : l < m := Finset.mem_range.mp hl
        rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ]; ring
      rw [hshift, ih, show m + 1 - m = 1 by omega, pow_one, pow_succ, pow_succ]
      ring
  have hlin : (j : ℚ) * (287 / 200 : ℚ) ^ j ≤ (1 / 2 : ℚ) * (163 / 50 : ℚ) ^ j := by
    clear h1 h2 hterm hgeom
    induction j with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; norm_num
      · have ihm := ih (by omega)
        have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (show 1 ≤ m by omega)
        have hBm : (0 : ℚ) ≤ (163 / 50 : ℚ) ^ m := by positivity
        rw [pow_succ, pow_succ]
        have hstep : ((m + 1 : Nat) : ℚ) * ((287 / 200 : ℚ) ^ m * (287 / 200)) ≤
            2 * ((m : ℚ) * (287 / 200 : ℚ) ^ m) * (287 / 200) := by
          push_cast; nlinarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 287 / 200) m]
        nlinarith
  have hsum_eq : ∑ l ∈ Finset.range j, (15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l * (287 / 200 : ℚ) ^ (j - l) =
      (15794 / 125 : ℚ) * ((287 / 365 : ℚ) * ((163 / 50 : ℚ) ^ j - (287 / 200 : ℚ) ^ j)) := by
    rw [← hgeom, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hpow_nn : (0 : ℚ) ≤ (287 / 200 : ℚ) ^ j := by positivity
  have hB_nn : (0 : ℚ) ≤ (163 / 50 : ℚ) ^ j := by positivity
  linarith [h1, h2, hsum_eq, hlin]

/-- Pure Hermite factor theorem for `(alpha)`-LLL reduced bases (arbitrary `k ≥ 1`, any rational `alpha ≥ 1`). -/
theorem fp_lll_hermite_sq {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : 1 ≤ k) {alpha : ℚ} (halpha : 1 ≤ alpha)
    (hlov : ∀ a (ha : a + 1 < k), gsSqQ B a (by omega) ≤ alpha * gsSqQ B (a + 1) (by omega)) :
    (gsSqQ B 0 (by omega) : ℝ) ^ k ≤
      ((alpha : ℝ) ^ (k * (k - 1) / 2)) * (((Matrix.of B).det : ℝ) ^ 2) := by
  have hchain : ∀ j (hj : j < k), gsSqQ B 0 (by omega) ≤ alpha ^ j * gsSqQ B j hj := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hlov j hj
      have ha_nn : (0 : ℚ) ≤ alpha ^ j := pow_nonneg (by linarith) j
      calc gsSqQ B 0 (by omega) ≤ alpha ^ j * gsSqQ B j (by omega) := h1
        _ ≤ alpha ^ j * (alpha * gsSqQ B (j + 1) hj) := mul_le_mul_of_nonneg_left h2 ha_nn
        _ = alpha ^ (j + 1) * gsSqQ B (j + 1) hj := by rw [pow_succ]; ring
  have hprodQ : (gsSqQ B 0 (by omega)) ^ k ≤
      (∏ j : Fin k, alpha ^ j.val) * (∏ j : Fin k, gsSqQ B j.val j.isLt) := by
    rw [← Finset.prod_mul_distrib]
    have h0nn : 0 ≤ gsSqQ B 0 (by omega) := (bStar_props B hdet 0 (by omega)).2.1.le
    have hstep : ∀ m (hm : m ≤ k), (gsSqQ B 0 (by omega)) ^ m ≤
        ∏ j ∈ Finset.range m, if hj : j < k then alpha ^ j * gsSqQ B j hj else 1 := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [pow_succ, Finset.prod_range_succ]
        simp only [show m < k by omega, dite_true]
        have hprod_nn : 0 ≤ ∏ j ∈ Finset.range m, if hj : j < k then alpha ^ j * gsSqQ B j hj else 1 := by
          refine Finset.prod_nonneg fun x _ => ?_
          by_cases hx : x < k
          · simp only [hx, dite_true]
            exact mul_nonneg (pow_nonneg (by linarith) x) (bStar_props B hdet x hx).2.1.le
          · simp [hx]
        exact mul_le_mul (ih (by omega)) (hchain m (by omega)) h0nn hprod_nn
    have hfin := hstep k le_rfl
    have hprod_eq : (∏ j ∈ Finset.range k, if hj : j < k then alpha ^ j * gsSqQ B j hj else 1) =
        ∏ j : Fin k, (alpha ^ j.val * gsSqQ B j.val j.isLt) := by
      rw [← Fin.prod_univ_eq_prod_range (fun j => if hj : j < k then alpha ^ j * gsSqQ B j hj else 1) k]
      exact Finset.prod_congr rfl fun j _ => by simp [j.isLt]
    rwa [hprod_eq] at hfin
  have hsum_idx : ∑ j : Fin k, j.val = k * (k - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun x => x) k]
    exact Finset.sum_range_id k
  have halpha_prod : ∏ j : Fin k, alpha ^ j.val = alpha ^ (k * (k - 1) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum, hsum_idx]
  have hgs_prod : ∏ j : Fin k, gsSqQ B j.val j.isLt = (((Matrix.of B).det : ℚ) ^ 2) := by
    have hbd := bD_eq_prod_gsSqQ B hdet (le_refl k)
    have hself := bD_self (gramMat B)
    have hgram_det : (gramMat B).det = (Matrix.of B).det ^ 2 := by
      unfold gramMat
      have hmul : Matrix.of (fun i j : Fin k => ∑ r : Fin k, B i r * B j r) =
          (Matrix.of B) * (Matrix.of B).transpose := by
        ext i j; simp [Matrix.mul_apply]
      rw [hmul, Matrix.det_mul, Matrix.det_transpose, sq]
    rw [hself, hgram_det] at hbd
    have hfin : ∏ j : Fin k, gsSqQ B j.val j.isLt =
        ∏ j : Fin k, gsSqQ B j.val (by omega) := rfl
    rw [← hbd]; push_cast; rfl
  rw [halpha_prod, hgs_prod] at hprodQ
  have hR := Rat.cast_le (K := ℝ).mpr hprodQ
  simpa using hR

-- =====================================================================
-- 2. Fixed-point Cholesky row error bounds (reduced & unreduced rows)
-- =====================================================================

/-- Exact single-term product error:
`|floor(MU * R / 2^P) / 2^P - mu * r| ≤ |MU/2^P - mu| * |r| + |MU/2^P| * |R/2^P - r| + 1/2^P`. -/
theorem fp_prod_term_err (MU R : Int) (mu r : ℚ) (P : Nat) :
    let prod_shift : Int := (MU * R) / ((2 : Int) ^ P)
    |(prod_shift : ℚ) / (2 : ℚ) ^ P - mu * r| ≤
      |(MU : ℚ) / (2 : ℚ) ^ P - mu| * |r| +
        |(MU : ℚ) / (2 : ℚ) ^ P| * |(R : ℚ) / (2 : ℚ) ^ P - r| + 1 / (2 : ℚ) ^ P := by
  intro prod_shift
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hfl := floor_div_pow2_err (MU * R) P
  have hfl_div : |(prod_shift : ℚ) / (2 : ℚ) ^ P - ((MU : ℚ) / (2 : ℚ) ^ P) * ((R : ℚ) / (2 : ℚ) ^ P)| ≤
      1 / (2 : ℚ) ^ P := by
    have heq : (prod_shift : ℚ) / (2 : ℚ) ^ P - ((MU : ℚ) / (2 : ℚ) ^ P) * ((R : ℚ) / (2 : ℚ) ^ P) =
        -(((MU * R : Int) : ℚ) / (2 : ℚ) ^ P - (prod_shift : ℚ)) / (2 : ℚ) ^ P := by
      push_cast; field_simp [hP_pos.ne']; ring
    rw [heq, abs_div, abs_neg, abs_of_pos hP_pos]
    exact (div_le_div_iff_of_pos_right hP_pos).mpr hfl.le
  have hbilin : |((MU : ℚ) / (2 : ℚ) ^ P) * ((R : ℚ) / (2 : ℚ) ^ P) - mu * r| ≤
      |(MU : ℚ) / (2 : ℚ) ^ P - mu| * |r| +
        |(MU : ℚ) / (2 : ℚ) ^ P| * |(R : ℚ) / (2 : ℚ) ^ P - r| := by
    have hid : ((MU : ℚ) / (2 : ℚ) ^ P) * ((R : ℚ) / (2 : ℚ) ^ P) - mu * r =
        ((MU : ℚ) / (2 : ℚ) ^ P - mu) * r + ((MU : ℚ) / (2 : ℚ) ^ P) * ((R : ℚ) / (2 : ℚ) ^ P - r) := by ring
    rw [hid]
    calc _ ≤ |((MU : ℚ) / (2 : ℚ) ^ P - mu) * r| + |((MU : ℚ) / (2 : ℚ) ^ P) * ((R : ℚ) / (2 : ℚ) ^ P - r)| :=
          abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul]
  calc |(prod_shift : ℚ) / (2 : ℚ) ^ P - mu * r|
      = |((prod_shift : ℚ) / (2 : ℚ) ^ P - ((MU : ℚ) / (2 : ℚ) ^ P) * ((R : ℚ) / (2 : ℚ) ^ P)) +
          (((MU : ℚ) / (2 : ℚ) ^ P) * ((R : ℚ) / (2 : ℚ) ^ P) - mu * r)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 1 / (2 : ℚ) ^ P + (|(MU : ℚ) / (2 : ℚ) ^ P - mu| * |r| +
          |(MU : ℚ) / (2 : ℚ) ^ P| * |(R : ℚ) / (2 : ℚ) ^ P - r|) := add_le_add hfl_div hbilin
    _ = _ := by ring

/-- Fixed-point Cholesky row error for a SIZE-REDUCED row `i` (`∀ l < i, |gsMuQ B i l| ≤ 501/1000`):
proves `|R_row[j]/2^P - gsR B i j| ≤ 100 * (13/4)^j / 2^P * gsSqQ B j` and
`|MU_row[j]/2^P - gsMuQ B i j| ≤ 152 * (13/4)^j / 2^P` for all `j < i`, AND
`|R_row[i]/2^P - gsSqQ B i| ≤ (1 / alpha) * (100 * ((13/4)^i / 2^P)) * gsSqQ B (i - 1)` when `1 ≤ i`. -/
theorem fp_cholesky_reduced_err {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hi : i < k)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 501 / 1000)
    (R_row MU_row : Nat → Int)
    (hR_def : ∀ j (hj : j ≤ i), R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ P -
      ∑ l ∈ Finset.range j, ((if j < i then MU j l else MU_row l) * R_row l) / ((2 : Int) ^ P))
    (hMU_def : ∀ j < i, MU_row j = (R_row j * (2 : Int) ^ P) / D j) :
    (∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        100 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤ 152 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P)) ∧
    (1 ≤ i → |(R_row i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤
      (1 / alpha) * (100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P)) * gsSqQ B (i - 1) (by omega)) := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have halpha_pos : (0 : ℚ) < alpha := by linarith [inv.halpha_ge]
  have hpref : ∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        100 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤ 152 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hgs_j : 0 < gsSqQ B j (by omega) := (bStar_props B inv.hdet j (by omega)).2.1
      have hR_err : |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
          100 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
        by_cases hj0 : j = 0
        · subst hj0
          have h0 : R_row 0 = gramMat B ⟨i, hi⟩ ⟨0, by omega⟩ * (2 : Int) ^ P := by
            simpa using hR_def 0 (Nat.zero_le i)
          have hch := gsR_eq_cholesky B hi (by omega : 0 < k)
          simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch
          rw [h0, hch]; push_cast; rw [mul_div_cancel_right₀ _ hP_pos.ne', sub_self, abs_zero]
          positivity
        · have hj1 : 1 ≤ j := by omega
          have hR_j : (R_row j : ℚ) / (2 : ℚ) ^ P = (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) -
              ∑ l : Fin j, ((((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
            rw [hR_def j (by omega)]
            push_cast
            rw [sub_div, mul_div_cancel_right₀ _ hP_pos.ne', Finset.sum_div,
              Fin.sum_univ_eq_sum_range (fun l => (((MU j l * R_row l) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) j]
            congr 1; refine Finset.sum_congr rfl fun l _ => by simp [hj]
          have hch : gsR B i j hi (by omega) = (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) -
              ∑ l : Fin j, gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) :=
            gsR_eq_cholesky B hi (by omega)
          have hsub : (R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega) =
              ∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) -
                (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
            rw [hR_j, hch, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
          rw [hsub]
          have hsum_le : |∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) -
                (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P)| ≤
              ∑ l : Fin j, ((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) /
                (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
            calc _ ≤ ∑ l : Fin j, |gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) -
                  (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P| :=
                Finset.abs_sum_le_sum_abs _ _
              _ ≤ _ := Finset.sum_le_sum fun l _ => by
                have hlj : l.val < j := l.isLt
                rw [abs_sub_comm]
                have hpt := fp_prod_term_err (MU j l.val) (R_row l.val)
                  (gsMuQ B j l.val (by omega) (by omega)) (gsR B i l.val hi (by omega)) P
                have hM_err := inv.hMU_err j l.val hj hlj
                have hM_abs : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
                  have hmu_jl := inv.hmu j l.val hj hlj
                  have hB : (163 / 50 : ℚ) ^ l.val ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
                  have hsm : 152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
                    rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [inv.hP_big]
                  have htri : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤
                      |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| +
                      |gsMuQ B j l.val (by omega) (by omega)| := by
                    have h := abs_add_le ((MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega))
                      (gsMuQ B j l.val (by omega) (by omega))
                    rwa [sub_add_cancel] at h
                  linarith
                have hr_abs : |gsR B i l.val hi (by omega)| ≤ (501 / 1000 : ℚ) * gsSqQ B l.val (by omega) := by
                  rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) (by omega), abs_mul,
                    abs_of_pos (bStar_props B inv.hdet l.val (by omega)).2.1]
                  exact mul_le_mul_of_nonneg_right (hmu_i l.val (by omega)) (bStar_props B inv.hdet l.val (by omega)).2.1.le
                have hRl := (ih l.val hlj (by omega)).1
                have hrat := fp_gsSqQ_ratio inv hlj.le hj
                have hlow := fp_gsSqQ_lower inv hj
                have ht1 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| *
                    |gsR B i l.val hi (by omega)| ≤
                    (152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) :=
                  mul_le_mul hM_err hr_abs (abs_nonneg _) (by positivity)
                have ht2 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| *
                    |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsR B i l.val hi (by omega)| ≤
                    (502 / 1000 : ℚ) * (100 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) :=
                  mul_le_mul hM_abs hRl (abs_nonneg _) (by positivity)
                have ht12 : (152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
                    (502 / 1000 : ℚ) * (100 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) ≤
                    ((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (j - l.val)) / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
                  have : (152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
                      (502 / 1000 : ℚ) * (100 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) =
                      ((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega) := by ring
                  rw [this]
                  calc _ ≤ ((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) * (alpha ^ (j - l.val) * gsSqQ B j (by omega)) :=
                        mul_le_mul_of_nonneg_left hrat (by positivity)
                    _ = _ := by ring
                have ht3 : 1 / (2 : ℚ) ^ P ≤ (alpha ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
                  calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
                    _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ j * gsSqQ B j (by omega)) :=
                        mul_le_mul_of_nonneg_left hlow (by positivity)
                    _ = _ := by ring
                have hcomb : ((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (j - l.val)) / (2 : ℚ) ^ P * gsSqQ B j (by omega) +
                    (alpha ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) =
                    ((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) /
                      (2 : ℚ) ^ P * gsSqQ B j (by omega) := by ring
                calc _ ≤ _ := hpt
                  _ ≤ _ := by linarith [ht1, ht2, ht12, ht3, hcomb]
          have hgeom := fp_geom_sum_le (by linarith [inv.halpha_ge]) inv.halpha_le j hj1
          have hfact : ∑ l : Fin j, ((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) /
                (2 : ℚ) ^ P * gsSqQ B j (by omega) =
              ((∑ l ∈ Finset.range j, (15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l * alpha ^ (j - l)) +
                (j : ℚ) * alpha ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
            rw [Fin.sum_univ_eq_sum_range (fun l => ((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l * alpha ^ (j - l) + alpha ^ j) /
              (2 : ℚ) ^ P * gsSqQ B j (by omega)) j]
            rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
          rw [hfact] at hsum_le
          have hfinal : ((∑ l ∈ Finset.range j, (15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l * alpha ^ (j - l)) +
                (j : ℚ) * alpha ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) ≤
              (100 * (163 / 50 : ℚ) ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) :=
            mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr hgeom) hgs_j.le
          have hring : (100 * (163 / 50 : ℚ) ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) =
              100 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by ring
          exact hsum_le.trans (hfinal.trans_eq hring)
      refine ⟨hR_err, ?_⟩
      -- Deduce MU_row j error via fp_quot_err
      have hD_pos := (fp_D_pos inv hj).1
      have hM_le : |gsR B i j hi (by omega) / gsSqQ B j (by omega)| ≤ 501 / 1000 := by
        rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hj, mul_div_cancel_right₀ _ hgs_j.ne']
        exact hmu_i j hj
      have hq := fp_quot_err hgs_j hD_pos hR_err (inv.hD_err j hj) hM_le
      rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hj, mul_div_cancel_right₀ _ hgs_j.ne'] at hq
      rw [hMU_def j hj]
      have hBge1 : (1 : ℚ) ≤ (163 / 50 : ℚ) ^ j := one_le_pow₀ (by norm_num)
      have hstep : (1000 / 999 : ℚ) * (100 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) +
          501 / 1000 * (100 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P))) +
          1 / (2 : ℚ) ^ P ≤ 152 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) := by
        have h1P : 1 / (2 : ℚ) ^ P ≤ (163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P := (div_le_div_iff_of_pos_right hP_pos).mpr hBge1
        have hBP : 0 ≤ (163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P := by positivity
        linarith
      exact hq.trans hstep
  refine ⟨hpref, ?_⟩
  intro hi1
  -- Diagonal entry j = i: bound error relative to (1 / alpha) * gsSqQ B (i - 1) (no wasted alpha factor!)
  have hgs_im1 : 0 < gsSqQ B (i - 1) (by omega) := (bStar_props B inv.hdet (i - 1) (by omega)).2.1
  have hR_i : (R_row i : ℚ) / (2 : ℚ) ^ P = (gramMat B ⟨i, hi⟩ ⟨i, hi⟩ : ℚ) -
      ∑ l : Fin i, ((((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
    rw [hR_def i le_rfl]
    push_cast
    rw [sub_div, mul_div_cancel_right₀ _ hP_pos.ne', Finset.sum_div,
      Fin.sum_univ_eq_sum_range (fun l => (((MU_row l * R_row l) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) i]
    congr 1; refine Finset.sum_congr rfl fun l _ => by simp
  have hch : gsSqQ B i hi = (gramMat B ⟨i, hi⟩ ⟨i, hi⟩ : ℚ) -
      ∑ l : Fin i, gsMuQ B i l.val hi (by omega) * gsR B i l.val hi (by omega) := by
    rw [← gsR_self B inv.hdet hi]
    exact gsR_eq_cholesky B hi hi
  have hsub : (R_row i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi =
      ∑ l : Fin i, (gsMuQ B i l.val hi (by omega) * gsR B i l.val hi (by omega) -
        (((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
    rw [hR_i, hch, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  rw [hsub]
  have hsum_le : |∑ l : Fin i, (gsMuQ B i l.val hi (by omega) * gsR B i l.val hi (by omega) -
        (((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P)| ≤
      ∑ l : Fin i, (1 / alpha) * (((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) /
        (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) := by
    calc _ ≤ ∑ l : Fin i, |gsMuQ B i l.val hi (by omega) * gsR B i l.val hi (by omega) -
          (((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun l _ => by
        have hli : l.val < i := l.isLt
        rw [abs_sub_comm]
        have hpt := fp_prod_term_err (MU_row l.val) (R_row l.val)
          (gsMuQ B i l.val hi (by omega)) (gsR B i l.val hi (by omega)) P
        have hM_err := (hpref l.val hli).2
        have hM_abs : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
          have hmu_il := hmu_i l.val hli
          have hB : (163 / 50 : ℚ) ^ l.val ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          have hsm : 152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
            rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [inv.hP_big]
          have htri : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P| ≤
              |(MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega)| +
              |gsMuQ B i l.val hi (by omega)| := by
            have h := abs_add_le ((MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega))
              (gsMuQ B i l.val hi (by omega))
            rwa [sub_add_cancel] at h
          linarith
        have hr_abs : |gsR B i l.val hi (by omega)| ≤ (501 / 1000 : ℚ) * gsSqQ B l.val (by omega) := by
          rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hli, abs_mul,
            abs_of_pos (bStar_props B inv.hdet l.val (by omega)).2.1]
          exact mul_le_mul_of_nonneg_right (hmu_i l.val hli) (bStar_props B inv.hdet l.val (by omega)).2.1.le
        have hRl := (hpref l.val hli).1
        have hrat0 := fp_gsSqQ_ratio inv (show l.val ≤ i - 1 by omega) (by omega : i - 1 < i)
        have hrat : gsSqQ B l.val (by omega) ≤ (1 / alpha) * alpha ^ (i - l.val) * gsSqQ B (i - 1) (by omega) := by
          have ha_eq : alpha ^ (i - 1 - l.val) = (1 / alpha) * alpha ^ (i - l.val) := by
            rw [show i - l.val = (i - 1 - l.val) + 1 by omega, pow_succ]
            field_simp [halpha_pos.ne']
          rwa [ha_eq] at hrat0
        have hlow0 := fp_gsSqQ_lower inv (by omega : i - 1 < i)
        have hlow : (1 : ℚ) ≤ (1 / alpha) * alpha ^ i * gsSqQ B (i - 1) (by omega) := by
          have ha_eq : alpha ^ (i - 1) = (1 / alpha) * alpha ^ i := by
            conv_rhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
            field_simp [halpha_pos.ne']
          rwa [ha_eq] at hlow0
        have ht1 : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega)| * |gsR B i l.val hi (by omega)| ≤
            (152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) :=
          mul_le_mul hM_err hr_abs (abs_nonneg _) (by positivity)
        have ht2 : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P| * |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsR B i l.val hi (by omega)| ≤
            (502 / 1000 : ℚ) * (100 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) :=
          mul_le_mul hM_abs hRl (abs_nonneg _) (by positivity)
        have ht12 : (152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
            (502 / 1000 : ℚ) * (100 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) ≤
            (1 / alpha) * (((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (i - l.val)) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) := by
          have : (152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
              (502 / 1000 : ℚ) * (100 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) =
              ((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega) := by ring
          rw [this]
          calc _ ≤ ((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) *
                ((1 / alpha) * alpha ^ (i - l.val) * gsSqQ B (i - 1) (by omega)) :=
                mul_le_mul_of_nonneg_left hrat (by positivity)
            _ = _ := by ring
        have ht3 : 1 / (2 : ℚ) ^ P ≤ (1 / alpha) * ((alpha ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega)) := by
          calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
            _ ≤ (1 / (2 : ℚ) ^ P) * ((1 / alpha) * alpha ^ i * gsSqQ B (i - 1) (by omega)) :=
                mul_le_mul_of_nonneg_left hlow (by positivity)
            _ = _ := by ring
        have hcomb : (1 / alpha) * (((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (i - l.val)) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) +
            (1 / alpha) * ((alpha ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega)) =
            (1 / alpha) * (((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) /
              (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) := by ring
        calc _ ≤ _ := hpt
          _ ≤ _ := by linarith [ht1, ht2, ht12, ht3, hcomb]
  have hgeom := fp_geom_sum_le (by linarith [inv.halpha_ge]) inv.halpha_le i hi1
  have hfact : ∑ l : Fin i, (1 / alpha) * (((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) /
        (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) =
      (1 / alpha) * (((∑ l ∈ Finset.range i, (15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l * alpha ^ (i - l)) +
        (i : ℚ) * alpha ^ i) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun l => ((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l * alpha ^ (i - l) + alpha ^ i) /
      (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) i]
    rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [hfact] at hsum_le
  calc _ ≤ (1 / alpha) * (((∑ l ∈ Finset.range i, (15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l * alpha ^ (i - l)) +
        (i : ℚ) * alpha ^ i) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) := hsum_le
    _ ≤ (1 / alpha) * ((100 * (163 / 50 : ℚ) ^ i) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr hgeom) hgs_im1.le)
          (by positivity)
    _ = (1 / alpha) * (100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P)) * gsSqQ B (i - 1) (by omega) := by ring

/-- Soundness of the fixed-point Lovasz test (`delta_den * (R_row i + mu2_d) < delta_num * D (i-1)`):
guarantees either exact potential drop (`< delta_swap`) or exact Lovasz condition (`≥ delta_pass`)
AND exact static diagonal error `|R_row i / 2^P - gsSqQ B i| ≤ 100 * (13/4)^i / 2^P * gsSqQ B i`! -/
theorem fp_lovasz_sound {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hi1 : 1 ≤ i) (hi : i < k)
    {R_i MU_im1 : Int}
    (hmu_im1 : |gsMuQ B i (i - 1) hi (by omega)| ≤ 501 / 1000)
    (hRi_err : |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤
      (1 / alpha) * (100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P)) * gsSqQ B (i - 1) (by omega))
    (hMU_err : |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤
      152 * ((163 / 50 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P))
    {delta_num delta_den : Int} (hden : 0 < delta_den) (hnum_le : delta_num ≤ delta_den)
    (halpha_def : (delta_num : ℚ) / (delta_den : ℚ) - 1 / 100000 - (501 / 1000 : ℚ) ^ 2 ≥ 1 / alpha) :
    let t1 : Int := (MU_im1 * MU_im1) / ((2 : Int) ^ P)
    let mu2_d : Int := (t1 * D (i - 1)) / ((2 : Int) ^ P)
    (delta_den * (R_i + mu2_d) < delta_num * D (i - 1) →
      gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
        ((delta_num : ℚ) / (delta_den : ℚ) + 1 / 100000) * gsSqQ B (i - 1) (by omega)) ∧
    (delta_num * D (i - 1) ≤ delta_den * (R_i + mu2_d) →
      gsSqQ B (i - 1) (by omega) ≤ alpha * gsSqQ B i hi ∧
      (1 / alpha + (501 / 1000 : ℚ) ^ 2) * gsSqQ B (i - 1) (by omega) ≤
        gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) ∧
      |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤ 100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B i hi) := by
  intro t1 mu2_d
  have ht1_def : t1 = (MU_im1 * MU_im1) / ((2 : Int) ^ P) := rfl
  have hmu2d_def : mu2_d = (t1 * D (i - 1)) / ((2 : Int) ^ P) := rfl
  clear_value t1 mu2_d
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have halpha_pos : (0 : ℚ) < alpha := by linarith [inv.halpha_ge]
  have hdenQ : (0 : ℚ) < (delta_den : ℚ) := by exact_mod_cast hden
  have hgs_im1 : 0 < gsSqQ B (i - 1) (by omega) := (bStar_props B inv.hdet (i - 1) (by omega)).2.1
  have hD_err := inv.hD_err (i - 1) (by omega)
  have hBi : (163 / 50 : ℚ) ^ i ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hBim1 : (163 / 50 : ℚ) ^ (i - 1) ≤ (163 / 50 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
  have heps : 100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P) ≤ 1 / 1000000 := by
    rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [inv.hP_big]
  have h1P : 1 / (2 : ℚ) ^ P ≤ 1 / 1000000 := by
    have : (1 : ℚ) ≤ 100 * (163 / 50 : ℚ) ^ i := by
      have : (1 : ℚ) ≤ (163 / 50 : ℚ) ^ i := one_le_pow₀ (by norm_num)
      linarith
    have hdiv : 1 / (2 : ℚ) ^ P ≤ (100 * (163 / 50 : ℚ) ^ i) / (2 : ℚ) ^ P :=
      (div_le_div_iff_of_pos_right hP_pos).mpr this
    linarith [show (100 * (163 / 50 : ℚ) ^ i) / (2 : ℚ) ^ P = 100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P) by ring]
  have hlow_im1 := fp_gsSqQ_lower inv (by omega : i - 1 < i)
  have ha_pow : alpha ^ (i - 1) ≤ (163 / 50 : ℚ) ^ i :=
    (pow_le_pow_left₀ (by linarith [inv.halpha_ge]) (by linarith [inv.halpha_le] : alpha ≤ 163 / 50) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1_le_d : 1 / (2 : ℚ) ^ P ≤ (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
      _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ (i - 1) * gsSqQ B (i - 1) (by omega)) :=
          mul_le_mul_of_nonneg_left hlow_im1 (by positivity)
      _ = (alpha ^ (i - 1) / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) := by ring
      _ ≤ ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) :=
          mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr ha_pow) hgs_im1.le
      _ ≤ (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
          have : (163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P ≤ 1 / 1000000 := by
            have : (0 : ℚ) ≤ (163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P := by positivity
            linarith [heps]
          exact mul_le_mul_of_nonneg_right this hgs_im1.le
  -- Bound |mu2_d / 2^P - mu^2 * d_{i-1}| <= (8/1000000) * d_{i-1}
  have hMU_sm : |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤ 4 / 1000000 := by
    have : 152 * ((163 / 50 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P) ≤ 4 / 1000000 := by
      have h1 : (163 / 50 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P ≤ (163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P :=
        (div_le_div_iff_of_pos_right hP_pos).mpr hBim1
      linarith [heps]
    linarith [hMU_err]
  have hmu_abs : |(MU_im1 : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
    have htri : |(MU_im1 : ℚ) / (2 : ℚ) ^ P| ≤
        |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| +
        |gsMuQ B i (i - 1) hi (by omega)| := by
      have h := abs_add_le ((MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega))
        (gsMuQ B i (i - 1) hi (by omega))
      rwa [sub_add_cancel] at h
    linarith
  have ht1_err : |(t1 : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2| ≤ 6 / 1000000 := by
    have hp := fp_prod_term_err MU_im1 MU_im1 (gsMuQ B i (i - 1) hi (by omega)) (gsMuQ B i (i - 1) hi (by omega)) P
    dsimp only at hp
    rw [← ht1_def, ← sq] at hp
    have h1 : |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| *
        |gsMuQ B i (i - 1) hi (by omega)| ≤ (4 / 1000000 : ℚ) * (501 / 1000) :=
      mul_le_mul hMU_sm hmu_im1 (abs_nonneg _) (by positivity)
    have h2 : |(MU_im1 : ℚ) / (2 : ℚ) ^ P| *
        |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤ (502 / 1000 : ℚ) * (4 / 1000000) :=
      mul_le_mul hmu_abs hMU_sm (abs_nonneg _) (by positivity)
    linarith [hp, h1, h2, h1P]
  have ht1_abs : |(t1 : ℚ) / (2 : ℚ) ^ P| ≤ 3 / 10 := by
    have hsq : |(gsMuQ B i (i - 1) hi (by omega)) ^ 2| ≤ (501 / 1000 : ℚ) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hmu_im1 2
    have htri : |(t1 : ℚ) / (2 : ℚ) ^ P| ≤
        |(t1 : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2| +
        |(gsMuQ B i (i - 1) hi (by omega)) ^ 2| := by
      have h := abs_add_le ((t1 : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2)
        ((gsMuQ B i (i - 1) hi (by omega)) ^ 2)
      rwa [sub_add_cancel] at h
    linarith
  have hD_sm : |(D (i - 1) : ℚ) / (2 : ℚ) ^ P - gsSqQ B (i - 1) (by omega)| ≤
      (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    have : 100 * ((163 / 50 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P) ≤ 1 / 1000000 := by
      have h1 : (163 / 50 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P ≤ (163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P :=
        (div_le_div_iff_of_pos_right hP_pos).mpr hBim1
      linarith [heps]
    exact hD_err.trans (mul_le_mul_of_nonneg_right this hgs_im1.le)
  have hmu2d_err : |(mu2_d : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega)| ≤
      (8 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    have hp := fp_prod_term_err t1 (D (i - 1)) ((gsMuQ B i (i - 1) hi (by omega)) ^ 2) (gsSqQ B (i - 1) (by omega)) P
    dsimp only at hp
    rw [← hmu2d_def, abs_of_pos hgs_im1] at hp
    have h1 := mul_le_mul_of_nonneg_right ht1_err hgs_im1.le
    have h2 := mul_le_mul ht1_abs hD_sm (abs_nonneg _) (by positivity)
    linarith [hp, h1, h2, h1_le_d]
  have hRi_sm : |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤ (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    have h1a : 1 / alpha ≤ 1 := (div_le_one halpha_pos).mpr inv.halpha_ge
    have hprod : (1 / alpha) * (100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P)) ≤ 1 / 1000000 := by
      calc (1 / alpha) * (100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P))
          ≤ 1 * (1 / 1000000 : ℚ) := mul_le_mul h1a heps (by positivity) (by norm_num)
        _ = 1 / 1000000 := one_mul _
    exact hRi_err.trans (mul_le_mul_of_nonneg_right hprod hgs_im1.le)
  have hdel_le : (delta_num : ℚ) / (delta_den : ℚ) ≤ 1 :=
    (div_le_one hdenQ).mpr (by exact_mod_cast hnum_le)
  have hpos_del : (0 : ℚ) ≤ (delta_num : ℚ) / (delta_den : ℚ) := by
    have : (0 : ℚ) < 1 / alpha := by positivity
    linarith [halpha_def]
  have h1 := abs_le.mp hRi_sm
  have h2 := abs_le.mp hmu2d_err
  have h3 := abs_le.mp hD_sm
  constructor
  · intro hlt
    have hltQ : ((R_i : ℚ) / (2 : ℚ) ^ P) + ((mu2_d : ℚ) / (2 : ℚ) ^ P) <
        ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by
      have hz : (delta_den : ℚ) * ((R_i : ℚ) + (mu2_d : ℚ)) < (delta_num : ℚ) * (D (i - 1) : ℚ) := by
        exact_mod_cast hlt
      have hz2 := (div_lt_div_iff_of_pos_right hP_pos).mpr hz
      have hz3 := (div_lt_div_iff_of_pos_right hdenQ).mpr hz2
      have hL : (delta_den : ℚ) * ((R_i : ℚ) + (mu2_d : ℚ)) / (2 : ℚ) ^ P / (delta_den : ℚ) =
          (R_i : ℚ) / (2 : ℚ) ^ P + (mu2_d : ℚ) / (2 : ℚ) ^ P := by field_simp [hdenQ.ne', hP_pos.ne']
      have hR : (delta_num : ℚ) * (D (i - 1) : ℚ) / (2 : ℚ) ^ P / (delta_den : ℚ) =
          ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by ring
      linarith
    have hD_ub : ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) ≤
        ((delta_num : ℚ) / (delta_den : ℚ)) * gsSqQ B (i - 1) (by omega) +
        (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
      have hm := mul_le_mul_of_nonneg_left (show (D (i - 1) : ℚ) / (2 : ℚ) ^ P ≤
        gsSqQ B (i - 1) (by omega) + (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) by linarith [h3.2]) hpos_del
      have hm2 := mul_le_mul_of_nonneg_right hdel_le (show (0 : ℚ) ≤ (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) by positivity)
      linarith
    linarith
  · intro hge
    have hgeQ : ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) ≤
        ((R_i : ℚ) / (2 : ℚ) ^ P) + ((mu2_d : ℚ) / (2 : ℚ) ^ P) := by
      have hz : (delta_num : ℚ) * (D (i - 1) : ℚ) ≤ (delta_den : ℚ) * ((R_i : ℚ) + (mu2_d : ℚ)) := by
        exact_mod_cast hge
      have hz2 := (div_le_div_iff_of_pos_right hP_pos).mpr hz
      have hz3 := (div_le_div_iff_of_pos_right hdenQ).mpr hz2
      have hL : (delta_num : ℚ) * (D (i - 1) : ℚ) / (2 : ℚ) ^ P / (delta_den : ℚ) =
          ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by ring
      have hR : (delta_den : ℚ) * ((R_i : ℚ) + (mu2_d : ℚ)) / (2 : ℚ) ^ P / (delta_den : ℚ) =
          (R_i : ℚ) / (2 : ℚ) ^ P + (mu2_d : ℚ) / (2 : ℚ) ^ P := by field_simp [hdenQ.ne', hP_pos.ne']
      linarith
    have hD_lb : ((delta_num : ℚ) / (delta_den : ℚ)) * gsSqQ B (i - 1) (by omega) -
        (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) ≤
        ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by
      have hm := mul_le_mul_of_nonneg_left (show gsSqQ B (i - 1) (by omega) -
        (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) ≤ (D (i - 1) : ℚ) / (2 : ℚ) ^ P by linarith [h3.1]) hpos_del
      have hm2 := mul_le_mul_of_nonneg_right hdel_le (show (0 : ℚ) ≤ (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) by positivity)
      linarith
    have hlov_exact : ((delta_num : ℚ) / (delta_den : ℚ) - 1 / 100000) * gsSqQ B (i - 1) (by omega) ≤
        gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) := by
      linarith
    have hmu_sq : (gsMuQ B i (i - 1) hi (by omega)) ^ 2 ≤ (501 / 1000 : ℚ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hmu_im1 2
    have hmu_sq_d := mul_le_mul_of_nonneg_right hmu_sq hgs_im1.le
    have halp_d := mul_le_mul_of_nonneg_right halpha_def hgs_im1.le
    have hratio : (1 / alpha) * gsSqQ B (i - 1) (by omega) ≤ gsSqQ B i hi := by linarith
    have hlov_out : gsSqQ B (i - 1) (by omega) ≤ alpha * gsSqQ B i hi := by
      have h := mul_le_mul_of_nonneg_left hratio halpha_pos.le
      rw [← mul_assoc, mul_one_div_cancel halpha_pos.ne', one_mul] at h
      exact h
    have hlov_mu_out : (1 / alpha + (501 / 1000 : ℚ) ^ 2) * gsSqQ B (i - 1) (by omega) ≤
        gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) := by
      linarith
    refine ⟨hlov_out, hlov_mu_out, ?_⟩
    calc |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi|
        ≤ (1 / alpha) * (100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P)) * gsSqQ B (i - 1) (by omega) := hRi_err
      _ ≤ (1 / alpha) * (100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P)) * (alpha * gsSqQ B i hi) :=
          mul_le_mul_of_nonneg_left hlov_out (by positivity)
      _ = 100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B i hi := by
          field_simp [halpha_pos.ne']

-- =====================================================================
-- 3. Unreduced Cholesky pass error bound (pure ℚ, zero Real.sqrt)
-- =====================================================================

/-- Pure-`ℚ` Cauchy-Schwarz bound on `|gsR B i l|` and `|gsMuQ B i l|` using `alpha ≤ 34/25 < (7/6)^2`. -/
theorem fp_gsR_abs_le {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hi : i < k) {S1 : ℚ} (hS1 : 1 ≤ S1) (hrow : rowSqQ B i hi ≤ S1 ^ 2)
    {l : Nat} (hl : l < i) :
    |gsR B i l hi (by omega)| ≤ S1 * (6 / 5 : ℚ) ^ l * gsSqQ B l (by omega) ∧
    |gsMuQ B i l hi (by omega)| ≤ S1 * (6 / 5 : ℚ) ^ l := by
  have hik : i ≤ k := inv.hi
  have hgs_l : 0 < gsSqQ B l (by omega) := (bStar_props B inv.hdet l (by omega)).2.1
  have hcs := gsR_sq_le_rowSqQ_mul_gsSqQ B hi (by omega : l < k)
  have hlow := fp_gsSqQ_lower inv hl
  have halp_sq : alpha ≤ (6 / 5 : ℚ) ^ 2 := by linarith [inv.halpha_le]
  have hpow : alpha ^ l ≤ ((6 / 5 : ℚ) ^ l) ^ 2 := by
    calc alpha ^ l ≤ ((6 / 5 : ℚ) ^ 2) ^ l := pow_le_pow_left₀ (by linarith [inv.halpha_ge]) halp_sq l
      _ = ((6 / 5 : ℚ) ^ l) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have h1_le : (1 : ℚ) ≤ ((6 / 5 : ℚ) ^ l) ^ 2 * gsSqQ B l (by omega) :=
    hlow.trans (mul_le_mul_of_nonneg_right hpow hgs_l.le)
  have hsq : (gsR B i l hi (by omega)) ^ 2 ≤ (S1 * (6 / 5 : ℚ) ^ l * gsSqQ B l (by omega)) ^ 2 := by
    calc (gsR B i l hi (by omega)) ^ 2
        ≤ rowSqQ B i hi * gsSqQ B l (by omega) := hcs
      _ ≤ S1 ^ 2 * gsSqQ B l (by omega) := mul_le_mul_of_nonneg_right hrow hgs_l.le
      _ = S1 ^ 2 * (1 * gsSqQ B l (by omega)) := by ring
      _ ≤ S1 ^ 2 * ((((6 / 5 : ℚ) ^ l) ^ 2 * gsSqQ B l (by omega)) * gsSqQ B l (by omega)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le hgs_l.le) (by positivity)
      _ = (S1 * (6 / 5 : ℚ) ^ l * gsSqQ B l (by omega)) ^ 2 := by ring
  have hrhs_nn : 0 ≤ S1 * (6 / 5 : ℚ) ^ l * gsSqQ B l (by omega) :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) hgs_l.le
  have hR_abs : |gsR B i l hi (by omega)| ≤ S1 * (6 / 5 : ℚ) ^ l * gsSqQ B l (by omega) := by
    have h := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hrhs_nn] at h
  refine ⟨hR_abs, ?_⟩
  have hmu_eq : gsMuQ B i l hi (by omega) = gsR B i l hi (by omega) / gsSqQ B l (by omega) := by
    rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hl, mul_div_cancel_right₀ _ hgs_l.ne']
  rw [hmu_eq, abs_div, abs_of_pos hgs_l, div_le_iff₀ hgs_l]
  exact hR_abs

/-- Geometric sum contraction for unreduced Cholesky error with base `4`:
`∑_{l<j} (152 * (91/24)^l + (502/1000) * 500 * 4^l) * alpha^(j - l) + j * alpha^j ≤ 500 * 4^j`. -/
theorem fp_unred_geom_sum_le {alpha : ℚ} (ha_nn : 0 ≤ alpha) (ha_le : alpha ≤ 287 / 200) :
    ∀ j : Nat, 1 ≤ j →
      (∑ l ∈ Finset.range j, (152 * (489 / 125 : ℚ) ^ l + 251 * (98 / 25 : ℚ) ^ l) * alpha ^ (j - l)) +
        (j : ℚ) * alpha ^ j ≤ 500 * (98 / 25 : ℚ) ^ j := by
  intro j hj
  have h1 : ∑ l ∈ Finset.range j, (152 * (489 / 125 : ℚ) ^ l + 251 * (98 / 25 : ℚ) ^ l) * alpha ^ (j - l) ≤
      ∑ l ∈ Finset.range j, (152 * (489 / 125 : ℚ) ^ l + 251 * (98 / 25 : ℚ) ^ l) * (287 / 200 : ℚ) ^ (j - l) :=
    Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn ha_le _) (by positivity)
  have h2 : (j : ℚ) * alpha ^ j ≤ (j : ℚ) * (287 / 200 : ℚ) ^ j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn ha_le _) (Nat.cast_nonneg _)
  have hg91 : ∑ l ∈ Finset.range j, (489 / 125 : ℚ) ^ l * (287 / 200 : ℚ) ^ (j - l) =
      (1435 / 2477 : ℚ) * ((489 / 125 : ℚ) ^ j - (287 / 200 : ℚ) ^ j) := by
    clear hj h1 h2
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hshift : ∑ l ∈ Finset.range m, (489 / 125 : ℚ) ^ l * (287 / 200 : ℚ) ^ (m + 1 - l) =
          (287 / 200 : ℚ) * ∑ l ∈ Finset.range m, (489 / 125 : ℚ) ^ l * (287 / 200 : ℚ) ^ (m - l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlm : l < m := Finset.mem_range.mp hl
        rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ]; ring
      rw [hshift, ih, show m + 1 - m = 1 by omega, pow_one, pow_succ, pow_succ]; ring
  have hg4 : ∑ l ∈ Finset.range j, (98 / 25 : ℚ) ^ l * (287 / 200 : ℚ) ^ (j - l) =
      (41 / 71 : ℚ) * ((98 / 25 : ℚ) ^ j - (287 / 200 : ℚ) ^ j) := by
    clear hj h1 h2 hg91
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hshift : ∑ l ∈ Finset.range m, (98 / 25 : ℚ) ^ l * (287 / 200 : ℚ) ^ (m + 1 - l) =
          (287 / 200 : ℚ) * ∑ l ∈ Finset.range m, (98 / 25 : ℚ) ^ l * (287 / 200 : ℚ) ^ (m - l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlm : l < m := Finset.mem_range.mp hl
        rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ]; ring
      rw [hshift, ih, show m + 1 - m = 1 by omega, pow_one, pow_succ, pow_succ]; ring
  have hlin : (j : ℚ) * (287 / 200 : ℚ) ^ j ≤ (1 / 2 : ℚ) * (98 / 25 : ℚ) ^ j := by
    clear h1 h2 hg91 hg4
    induction j with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; norm_num
      · have ihm := ih (by omega)
        have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (show 1 ≤ m by omega)
        have h4m : (0 : ℚ) ≤ (98 / 25 : ℚ) ^ m := by positivity
        rw [pow_succ, pow_succ]
        have hstep : ((m + 1 : Nat) : ℚ) * ((287 / 200 : ℚ) ^ m * (287 / 200)) ≤
            2 * ((m : ℚ) * (287 / 200 : ℚ) ^ m) * (287 / 200) := by
          push_cast; nlinarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 287 / 200) m]
        nlinarith
  have hsplit : ∑ l ∈ Finset.range j, (152 * (489 / 125 : ℚ) ^ l + 251 * (98 / 25 : ℚ) ^ l) * (287 / 200 : ℚ) ^ (j - l) =
      152 * ((1435 / 2477 : ℚ) * ((489 / 125 : ℚ) ^ j - (287 / 200 : ℚ) ^ j)) +
        251 * ((41 / 71 : ℚ) * ((98 / 25 : ℚ) ^ j - (287 / 200 : ℚ) ^ j)) := by
    rw [← hg91, ← hg4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h91_le : (489 / 125 : ℚ) ^ j ≤ (98 / 25 : ℚ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have h34_nn : (0 : ℚ) ≤ (287 / 200 : ℚ) ^ j := by positivity
  have h4_nn : (0 : ℚ) ≤ (98 / 25 : ℚ) ^ j := by positivity
  linarith [h1, h2, hsplit, hlin, h91_le]

/-- Fixed-point Cholesky pass on an UNREDUCED row `i` (`rowSqQ B i ≤ S1^2`, `1 ≤ S1`):
proves `|R_row[j]/2^P - gsR B i j| ≤ 500 * (4^j * S1 / 2^P) * gsSqQ B j` and
`|MU_row[j]/2^P - gsMuQ B i j| ≤ 603 * (4^j * S1 / 2^P)` for all `j < i`. -/
theorem fp_cholesky_unreduced_err {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hi : i < k) {S1 : ℚ} (hS1 : 1 ≤ S1) (hrow : rowSqQ B i hi ≤ S1 ^ 2)
    (R_row MU_row : Nat → Int)
    (hR_def : ∀ j (hj : j < i), R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ P -
      ∑ l ∈ Finset.range j, (MU j l * R_row l) / ((2 : Int) ^ P))
    (hMU_def : ∀ j < i, MU_row j = (R_row j * (2 : Int) ^ P) / D j) :
    ∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        500 * ((98 / 25 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤
        603 * ((98 / 25 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) := by
  have hik : i ≤ k := inv.hi
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hS1_pos : (0 : ℚ) < S1 := by linarith
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hgs_j : 0 < gsSqQ B j (by omega) := (bStar_props B inv.hdet j (by omega)).2.1
    have hR_err : |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        500 * ((98 / 25 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
      by_cases hj0 : j = 0
      · subst hj0
        have h0 : R_row 0 = gramMat B ⟨i, hi⟩ ⟨0, by omega⟩ * (2 : Int) ^ P := by
          simpa using hR_def 0 hj
        have hch := gsR_eq_cholesky B hi (by omega : 0 < k)
        simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch
        rw [h0, hch]; push_cast; rw [mul_div_cancel_right₀ _ hP_pos.ne', sub_self, abs_zero]
        exact mul_nonneg (by positivity) hgs_j.le
      · have hj1 : 1 ≤ j := by omega
        have hR_j : (R_row j : ℚ) / (2 : ℚ) ^ P = (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) -
            ∑ l : Fin j, ((((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
          rw [hR_def j hj]
          push_cast
          rw [sub_div, mul_div_cancel_right₀ _ hP_pos.ne', Finset.sum_div,
            Fin.sum_univ_eq_sum_range (fun l => (((MU j l * R_row l) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) j]
        have hch : gsR B i j hi (by omega) = (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) -
            ∑ l : Fin j, gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) :=
          gsR_eq_cholesky B hi (by omega)
        have hsub : (R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega) =
            ∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) -
              (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
          rw [hR_j, hch, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
        rw [hsub]
        have hsum_le : |∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) -
              (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P)| ≤
            ∑ l : Fin j, ((152 * (489 / 125 : ℚ) ^ l.val + 251 * (98 / 25 : ℚ) ^ l.val) * alpha ^ (j - l.val) +
              alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
          calc _ ≤ ∑ l : Fin j, |gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) -
                (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ _ := Finset.sum_le_sum fun l _ => by
              have hlj : l.val < j := l.isLt
              rw [abs_sub_comm]
              have hpt := fp_prod_term_err (MU j l.val) (R_row l.val)
                (gsMuQ B j l.val (by omega) (by omega)) (gsR B i l.val hi (by omega)) P
              have hM_err := inv.hMU_err j l.val hj hlj
              have hM_abs : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
                have hmu_jl := inv.hmu j l.val hj hlj
                have hB : (163 / 50 : ℚ) ^ l.val ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
                have hsm : 152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
                  rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [inv.hP_big]
                have htri : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤
                    |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| +
                    |gsMuQ B j l.val (by omega) (by omega)| := by
                  have h := abs_add_le ((MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega))
                    (gsMuQ B j l.val (by omega) (by omega))
                  rwa [sub_add_cancel] at h
                linarith
              have hr_abs := (fp_gsR_abs_le inv hi hS1 hrow (by omega : l.val < i)).1
              have hRl := (ih l.val hlj (by omega)).1
              have hrat := fp_gsSqQ_ratio inv hlj.le hj
              have hlow := fp_gsSqQ_lower inv hj
              have ht1 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| *
                  |gsR B i l.val hi (by omega)| ≤
                  (152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * (S1 * (6 / 5 : ℚ) ^ l.val * gsSqQ B l.val (by omega)) :=
                mul_le_mul hM_err hr_abs (abs_nonneg _) (by positivity)
              have ht2 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| *
                  |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsR B i l.val hi (by omega)| ≤
                  (502 / 1000 : ℚ) * (500 * ((98 / 25 : ℚ) ^ l.val * S1 / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) :=
                mul_le_mul hM_abs hRl (abs_nonneg _) (by positivity)
              have hB76 : (163 / 50 : ℚ) ^ l.val * (6 / 5 : ℚ) ^ l.val = (489 / 125 : ℚ) ^ l.val := by
                rw [← mul_pow]; norm_num
              have ht12 : (152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * (S1 * (6 / 5 : ℚ) ^ l.val * gsSqQ B l.val (by omega)) +
                  (502 / 1000 : ℚ) * (500 * ((98 / 25 : ℚ) ^ l.val * S1 / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) ≤
                  ((152 * (489 / 125 : ℚ) ^ l.val + 251 * (98 / 25 : ℚ) ^ l.val) * alpha ^ (j - l.val)) *
                    S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
                have heq : (152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * (S1 * (6 / 5 : ℚ) ^ l.val * gsSqQ B l.val (by omega)) +
                    (502 / 1000 : ℚ) * (500 * ((98 / 25 : ℚ) ^ l.val * S1 / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) =
                    ((152 * (489 / 125 : ℚ) ^ l.val + 251 * (98 / 25 : ℚ) ^ l.val) * S1 / (2 : ℚ) ^ P) *
                      gsSqQ B l.val (by omega) := by
                  rw [← hB76]; ring
                rw [heq]
                calc _ ≤ ((152 * (489 / 125 : ℚ) ^ l.val + 251 * (98 / 25 : ℚ) ^ l.val) * S1 / (2 : ℚ) ^ P) *
                      (alpha ^ (j - l.val) * gsSqQ B j (by omega)) :=
                      mul_le_mul_of_nonneg_left hrat (by positivity)
                  _ = _ := by ring
              have ht3 : 1 / (2 : ℚ) ^ P ≤ (alpha ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
                have h1s : (1 : ℚ) ≤ alpha ^ j * gsSqQ B j (by omega) * S1 := by
                  calc (1 : ℚ) = 1 * 1 := by ring
                    _ ≤ (alpha ^ j * gsSqQ B j (by omega)) * S1 := mul_le_mul hlow hS1 (by norm_num) (by linarith)
                calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
                  _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ j * gsSqQ B j (by omega) * S1) :=
                      mul_le_mul_of_nonneg_left h1s (by positivity)
                  _ = _ := by ring
              have hcomb : ((152 * (489 / 125 : ℚ) ^ l.val + 251 * (98 / 25 : ℚ) ^ l.val) * alpha ^ (j - l.val)) *
                    S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) +
                    (alpha ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) =
                  ((152 * (489 / 125 : ℚ) ^ l.val + 251 * (98 / 25 : ℚ) ^ l.val) * alpha ^ (j - l.val) +
                    alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by ring
              calc _ ≤ _ := hpt
                _ ≤ _ := by linarith [ht1, ht2, ht12, ht3, hcomb]
        have hgeom := fp_unred_geom_sum_le (by linarith [inv.halpha_ge]) inv.halpha_le j hj1
        have hfact : ∑ l : Fin j, ((152 * (489 / 125 : ℚ) ^ l.val + 251 * (98 / 25 : ℚ) ^ l.val) * alpha ^ (j - l.val) +
              alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) =
            ((∑ l ∈ Finset.range j, (152 * (489 / 125 : ℚ) ^ l + 251 * (98 / 25 : ℚ) ^ l) * alpha ^ (j - l)) +
              (j : ℚ) * alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
          rw [Fin.sum_univ_eq_sum_range (fun l => ((152 * (489 / 125 : ℚ) ^ l + 251 * (98 / 25 : ℚ) ^ l) *
            alpha ^ (j - l) + alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega)) j]
          rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hfact] at hsum_le
        calc _ ≤ ((∑ l ∈ Finset.range j, (152 * (489 / 125 : ℚ) ^ l + 251 * (98 / 25 : ℚ) ^ l) * alpha ^ (j - l)) +
              (j : ℚ) * alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := hsum_le
          _ ≤ (500 * ((98 / 25 : ℚ) ^ j * S1 / (2 : ℚ) ^ P)) * gsSqQ B j (by omega) := by
              have hmul := mul_le_mul_of_nonneg_right hgeom hS1_pos.le
              have hdiv := (div_le_div_iff_of_pos_right hP_pos).mpr hmul
              have hring : 500 * (98 / 25 : ℚ) ^ j * S1 / (2 : ℚ) ^ P = 500 * ((98 / 25 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) := by ring
              rw [hring] at hdiv
              exact mul_le_mul_of_nonneg_right hdiv hgs_j.le
    refine ⟨hR_err, ?_⟩
    have hD_pos := (fp_D_pos inv hj).1
    have hmu_le := (fp_gsR_abs_le inv hi hS1 hrow hj).2
    have hM_le : |gsR B i j hi (by omega) / gsSqQ B j (by omega)| ≤ S1 * (6 / 5 : ℚ) ^ j := by
      rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hj, mul_div_cancel_right₀ _ hgs_j.ne']
      exact hmu_le
    have hq := fp_quot_err hgs_j hD_pos hR_err (inv.hD_err j hj) hM_le
    rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hj, mul_div_cancel_right₀ _ hgs_j.ne'] at hq
    rw [hMU_def j hj]
    have hB76 : (6 / 5 : ℚ) ^ j * (163 / 50 : ℚ) ^ j ≤ (98 / 25 : ℚ) ^ j := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
    have hprod_le : S1 * (6 / 5 : ℚ) ^ j * (100 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P)) ≤
        100 * ((98 / 25 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) := by
      have heq : S1 * (6 / 5 : ℚ) ^ j * (100 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P)) =
          100 * (((6 / 5 : ℚ) ^ j * (163 / 50 : ℚ) ^ j) * S1 / (2 : ℚ) ^ P) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hP_pos).mpr (mul_le_mul_of_nonneg_right hB76 hS1_pos.le)) (by norm_num)
    have h1P : 1 / (2 : ℚ) ^ P ≤ (98 / 25 : ℚ) ^ j * S1 / (2 : ℚ) ^ P := by
      have h4ge1 : (1 : ℚ) ≤ (98 / 25 : ℚ) ^ j * S1 := by
        calc (1 : ℚ) = 1 * 1 := by ring
          _ ≤ (98 / 25 : ℚ) ^ j * S1 := mul_le_mul (one_le_pow₀ (by norm_num)) hS1 (by norm_num) (by positivity)
      exact (div_le_div_iff_of_pos_right hP_pos).mpr h4ge1
    have hbase_nn : (0 : ℚ) ≤ (98 / 25 : ℚ) ^ j * S1 / (2 : ℚ) ^ P := by positivity
    linarith [hq, hprod_le, h1P]

-- =====================================================================
-- 4. Row-update Gram-Schmidt identities & 1-pass backward size-reduction
-- =====================================================================

/-- Updating row `i` by subtracting `q * row j` (`j < i`) does not alter `bStar` on rows `l < i`. -/
theorem bStar_rowUpdate_lt {k : Nat} (B : Fin k → Fin k → Int) {i j l : Nat}
    (hji : j < i) (hik : i < k) (hli : l < i) (q : Int) :
    bStar (rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q) l (by omega) = bStar B l (by omega) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    funext r
    conv_lhs => rw [bStar]
    conv_rhs => rw [bStar]
    have hne : (⟨l, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [rowUpdate, hne, ite_false]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have htl : t.val < l := t.isLt
    have heq := ih t.val htl (by omega)
    simp only [heq]

/-- Exact effect of `rowUpdate B i j q` (`j < i`) on `gsMuQ B i l` for all `l < i`. -/
theorem gsMuQ_rowUpdate {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i j l : Nat} (hji : j < i) (hik : i < k) (hli : l < i) (q : Int) :
    let B' := rowUpdate B ⟨i, hik⟩ ⟨j, by omega⟩ q
    gsMuQ B' i l hik (by omega) =
      if j < l then gsMuQ B i l hik (by omega)
      else if l = j then gsMuQ B i j hik (by omega) - (q : ℚ)
      else gsMuQ B i l hik (by omega) - (q : ℚ) * gsMuQ B j l (by omega) (by omega) := by
  intro B'
  have hb_eq : bStar B' l (by omega) = bStar B l (by omega) := bStar_rowUpdate_lt B hji hik hli q
  have hgs_pos : 0 < gsSqQ B l (by omega) := (bStar_props B hdet l (by omega)).2.1
  have hrow_i : (fun r => (B' ⟨i, hik⟩ r : ℚ)) =
      fun r => (B ⟨i, hik⟩ r : ℚ) - (q : ℚ) * (B ⟨j, by omega⟩ r : ℚ) := by
    funext r; simp [B', rowUpdate]
  have hnum : gsDot (fun r => (B' ⟨i, hik⟩ r : ℚ)) (bStar B' l (by omega)) =
      gsDot (fun r => (B ⟨i, hik⟩ r : ℚ)) (bStar B l (by omega)) -
        (q : ℚ) * gsDot (fun r => (B ⟨j, by omega⟩ r : ℚ)) (bStar B l (by omega)) := by
    rw [hb_eq, hrow_i, gsDot_sub_left, gsDot_smul_left]
  unfold gsMuQ
  rw [hnum, hb_eq, sub_div, mul_div_assoc]
  by_cases hjl : j < l
  · simp only [hjl, ite_true]
    have hzero : gsDot (fun r => (B ⟨j, by omega⟩ r : ℚ)) (bStar B l (by omega)) = 0 := by
      have hrowj : (fun r => (B ⟨j, by omega⟩ r : ℚ)) =
          fun r => bStar B j (by omega) r +
            ∑ t : Fin j, gsMuQ B j t.val (by omega) (by omega) * bStar B t.val (by omega) r := by
        funext r; exact row_eq_bStar_sum B (by omega) r
      rw [hrowj]
      have hadd : gsDot (fun r => bStar B j (by omega) r +
            ∑ t : Fin j, gsMuQ B j t.val (by omega) (by omega) * bStar B t.val (by omega) r) (bStar B l (by omega)) =
          gsDot (bStar B j (by omega)) (bStar B l (by omega)) +
            ∑ t : Fin j, gsMuQ B j t.val (by omega) (by omega) *
              gsDot (bStar B t.val (by omega)) (bStar B l (by omega)) := by
        simp only [gsDot, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => by ring
      rw [hadd, gsDot_comm, (bStar_props B hdet l (by omega)).1 j hjl, zero_add]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [gsDot_comm, (bStar_props B hdet l (by omega)).1 t.val (by omega), mul_zero]
    rw [hzero, zero_div, mul_zero, sub_zero]
  · simp only [hjl, ite_false]
    by_cases hlj : l = j
    · subst hlj
      simp only [ite_true]
      have hself : gsDot (fun r => (B ⟨l, by omega⟩ r : ℚ)) (bStar B l (by omega)) =
          gsDot (bStar B l (by omega)) (bStar B l (by omega)) := gsR_self B hdet (by omega)
      unfold gsSqQ at hgs_pos
      rw [hself, div_self hgs_pos.ne', mul_one]
    · simp only [hlj, ite_false]

/-- Exact Gram-Schmidt orthogonal decomposition of `rowSqQ`:
`rowSqQ B a = gsSqQ B a + ∑_{l < a} (gsMuQ B a l)^2 * gsSqQ B l`. -/
theorem rowSqQ_eq_gsSqQ_add_sum {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {a : Nat} (ha : a < k) :
    rowSqQ B a ha = gsSqQ B a ha +
      ∑ l : Fin a, (gsMuQ B a l.val ha (by omega)) ^ 2 * gsSqQ B l.val (by omega) := by
  have hb := bStar_props B hdet
  have hrow : (fun r => (B ⟨a, ha⟩ r : ℚ)) =
      fun r => bStar B a ha r + ∑ l : Fin a, gsMuQ B a l.val ha (by omega) * bStar B l.val (by omega) r := by
    funext r; exact row_eq_bStar_sum B ha r
  have hsq : rowSqQ B a ha = gsDot (fun r => (B ⟨a, ha⟩ r : ℚ)) (fun r => (B ⟨a, ha⟩ r : ℚ)) := by
    simp [rowSqQ, gramMat, gsDot]
  rw [hsq]
  conv_lhs => arg 1; rw [hrow]
  have hsplit : gsDot (fun r => bStar B a ha r +
        ∑ l : Fin a, gsMuQ B a l.val ha (by omega) * bStar B l.val (by omega) r)
      (fun r => (B ⟨a, ha⟩ r : ℚ)) =
      gsR B a a ha ha + ∑ l : Fin a, gsMuQ B a l.val ha (by omega) * gsR B a l.val ha (by omega) := by
    simp only [gsDot, gsR, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => by ring
  rw [hsplit, gsR_self B hdet ha]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [gsR_eq_mu_mul_gsSqQ B hdet ha (by omega) l.isLt]; ring

/-- Any size-reduced row `a` has `rowSqQ B a ≤ (1 + a) * M_sq` whenever `∀ l < k, gsSqQ B l ≤ M_sq`. -/
theorem rowSqQ_reduced_le {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {a : Nat} (ha : a < k) {M_sq : ℚ} (_hM_nn : 0 ≤ M_sq)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ M_sq)
    (hmu_a : ∀ l (hl : l < a), |gsMuQ B a l ha (by omega)| ≤ 501 / 1000) :
    rowSqQ B a ha ≤ (1 + (a : ℚ)) * M_sq := by
  rw [rowSqQ_eq_gsSqQ_add_sum B hdet ha]
  have hterm : ∑ l : Fin a, (gsMuQ B a l.val ha (by omega)) ^ 2 * gsSqQ B l.val (by omega) ≤
      ∑ _l : Fin a, M_sq := by
    refine Finset.sum_le_sum fun l _ => ?_
    have hmu_sq : (gsMuQ B a l.val ha (by omega)) ^ 2 ≤ 1 := by
      have h1 : (gsMuQ B a l.val ha (by omega)) ^ 2 ≤ (501 / 1000 : ℚ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hmu_a l.val l.isLt) 2
      linarith
    have hgl_nn : 0 ≤ gsSqQ B l.val (by omega) := (bStar_props B hdet l.val (by omega)).2.1.le
    calc (gsMuQ B a l.val ha (by omega)) ^ 2 * gsSqQ B l.val (by omega)
        ≤ 1 * gsSqQ B l.val (by omega) := mul_le_mul_of_nonneg_right hmu_sq hgl_nn
      _ = gsSqQ B l.val (by omega) := one_mul _
      _ ≤ M_sq := hgs_le l.val (by omega)
  have hsum_const : ∑ _l : Fin a, M_sq = (a : ℚ) * M_sq := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have ha_le := hgs_le a ha
  linarith

/-- Entry bound from `rowSqQ`: `rowSqQ B a ≤ S1^2` implies `∀ c, |(B a c : ℚ)| ≤ S1`. -/
theorem entry_abs_le_of_rowSqQ {k : Nat} (B : Fin k → Fin k → Int) {a : Nat} (ha : a < k)
    {S1 : ℚ} (hS1 : 0 ≤ S1) (hrow : rowSqQ B a ha ≤ S1 ^ 2) (c : Fin k) :
    |(B ⟨a, ha⟩ c : ℚ)| ≤ S1 := by
  have hsq : (B ⟨a, ha⟩ c : ℚ) ^ 2 ≤ rowSqQ B a ha := by
    rw [rowSqQ_eq_sum]
    exact Finset.single_le_sum (fun r _ => sq_nonneg (B ⟨a, ha⟩ r : ℚ)) (Finset.mem_univ c)
  have h := sq_le_sq.mp (hsq.trans hrow)
  rwa [abs_of_nonneg hS1] at h

/-- Pure functional specification of 1-pass backward size-reduction (`j = rem - 1` down to `0`). -/
def fpSizeReduceLoop {k : Nat} (MU : Nat → Nat → Int) (i P : Nat) (hi : i < k) :
    Nat → (Fin k → Fin k → Int) × (Nat → Int) → (Fin k → Fin k → Int) × (Nat → Int)
  | 0, st => st
  | j + 1, (B_cur, MU_cur) =>
    if hj : j < i then
      let q : Int := (MU_cur j + (2 : Int) ^ (P - 1)) / ((2 : Int) ^ P)
      let B_next := rowUpdate B_cur ⟨i, hi⟩ ⟨j, by omega⟩ q
      let MU_next := fun l => if l < j then MU_cur l - q * MU j l else MU_cur l
      fpSizeReduceLoop MU i P hi j (B_next, MU_next)
    else (B_cur, MU_cur)

/-- Complete soundness and intermediate-width guarantee for 1-pass backward size-reduction:
under `900000 * 4^k * S1 ≤ 2^P`, proves:
1. Same row lattice, preserved determinant, all rows `< i` unchanged, all `gsSqQ` unchanged.
2. Every quotient `|q_j| ≤ 3 * (1057/600)^i * S1` and every intermediate entry `|B_cur[i][c]| ≤ 7 * (1057/600)^i * S1^2`.
3. Final reduced row satisfies `∀ l < i, |gsMuQ B_fin i l| ≤ 501 / 1000`. -/
theorem fp_size_reduce_correct {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hi : i < k) (hP1 : 1 ≤ P) {S1 : ℚ} (hS1 : 1 ≤ S1)
    (hP_unred : 900000 * (98 / 25 : ℚ) ^ k * S1 ≤ (2 : ℚ) ^ P)
    (hrows_S1 : ∀ a (ha : a ≤ i), rowSqQ B a (by omega) ≤ S1 ^ 2)
    (MU_row : Nat → Int)
    (hMU_init : ∀ l (hl : l < i),
      |(MU_row l : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l hi (by omega)| ≤
        603 * ((98 / 25 : ℚ) ^ l * S1 / (2 : ℚ) ^ P)) :
    let res := fpSizeReduceLoop MU i P hi i (B, MU_row)
    SameRowLat res.1 B ∧
    (Matrix.of res.1).det = (Matrix.of B).det ∧
    (∀ a (ha : a < i), res.1 ⟨a, by omega⟩ = B ⟨a, by omega⟩) ∧
    (∀ l (hl : l < i), |gsMuQ res.1 i l hi (by omega)| ≤ 501 / 1000) := by
  have hik : i ≤ k := inv.hi
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  let U0 : ℚ := S1 * (6 / 5 : ℚ) ^ i + 2
  have hU0_pos : 0 < U0 := by dsimp only [U0]; positivity
  have hU0_le : U0 ≤ 3 * S1 * (6 / 5 : ℚ) ^ i := by
    have h76 : (1 : ℚ) ≤ (6 / 5 : ℚ) ^ i := one_le_pow₀ (by norm_num)
    have hmul : (1 : ℚ) ≤ S1 * (6 / 5 : ℚ) ^ i := by
      calc (1 : ℚ) = 1 * 1 := by ring
        _ ≤ S1 * (6 / 5 : ℚ) ^ i := mul_le_mul hS1 h76 (by norm_num) (by linarith)
    dsimp only [U0]; linarith
  -- Inductive loop invariant parameterized by remaining index `rem` (`0 ≤ rem ≤ i`), with `m = i - rem` steps done.
  have hloop : ∀ rem (hrem : rem ≤ i) (B_cur : Fin k → Fin k → Int) (MU_cur : Nat → Int),
      SameRowLat B_cur B →
      (Matrix.of B_cur).det = (Matrix.of B).det →
      (∀ a (ha : a < i), B_cur ⟨a, by omega⟩ = B ⟨a, by omega⟩) →
      (∀ t (ht1 : rem ≤ t) (ht2 : t < i), |gsMuQ B_cur i t hi (by omega)| ≤ 501 / 1000) →
      (∀ l (hl : l < rem), |gsMuQ B_cur i l hi (by omega)| + 2 ≤ (151 / 100 : ℚ) ^ (i - rem) * U0) →
      (∀ l (hl : l < rem),
        |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| ≤
          603 * ((98 / 25 : ℚ) ^ l * S1 / (2 : ℚ) ^ P) +
            (15200 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (i - rem) - 1) * U0 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P)) →
      let res := fpSizeReduceLoop MU i P hi rem (B_cur, MU_cur)
      SameRowLat res.1 B ∧
      (Matrix.of res.1).det = (Matrix.of B).det ∧
      (∀ a (ha : a < i), res.1 ⟨a, by omega⟩ = B ⟨a, by omega⟩) ∧
      (∀ l (hl : l < i), |gsMuQ res.1 i l hi (by omega)| ≤ 501 / 1000) := by
    intro rem
    induction rem with
    | zero =>
      intro _ B_cur MU_cur hlat hdet_cur hpref hred _ _
      exact ⟨hlat, hdet_cur, hpref, fun l hl => hred l (Nat.zero_le l) hl⟩
    | succ j ih =>
      intro hj1 B_cur MU_cur hlat hdet_cur hpref hred hmag herr
      have hji : j < i := by omega
      have hdet_nz : (Matrix.of B_cur).det ≠ 0 := by rw [hdet_cur]; exact inv.hdet
      have hsub_mu_j : ∀ l (hl : l < j), gsMuQ B_cur j l (by omega) (by omega) = gsMuQ B j l (by omega) (by omega) := by
        have hb_same : ∀ t (ht : t < i), bStar B_cur t (by omega) = bStar B t (by omega) := by
          intro t
          induction t using Nat.strong_induction_on with
          | ind t iht =>
            intro ht
            funext r
            conv_lhs => rw [bStar]
            conv_rhs => rw [bStar]
            dsimp only
            have hr := congrFun (hpref t ht) r
            rw [hr]
            congr 1
            refine Finset.sum_congr rfl fun u _ => ?_
            have hu := iht u.val u.isLt (by omega)
            have hru : (fun c => (B_cur ⟨t, by omega⟩ c : ℚ)) = fun c => (B ⟨t, by omega⟩ c : ℚ) := by
              funext c; rw [congrFun (hpref t ht) c]
            simp only [hu, hru]
        intro l hl
        unfold gsMuQ
        rw [hb_same l (by omega)]
        have hrj : (fun r => (B_cur ⟨j, by omega⟩ r : ℚ)) = fun r => (B ⟨j, by omega⟩ r : ℚ) := by
          funext r; rw [congrFun (hpref j hji) r]
        rw [hrj]
      let m : Nat := i - (j + 1)
      have hm_eq : i - j = m + 1 := by omega
      -- Step 1: Show error in MU_cur j is <= 1 / 1000
      have herr_j_small : |(MU_cur j : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i j hi (by omega)| ≤ 1 / 1000 := by
        have hej := herr j (by omega)
        have hG_le : (151 / 100 : ℚ) ^ m - 1 ≤ (151 / 100 : ℚ) ^ m := by linarith
        have hm_j : (151 / 100 : ℚ) ^ m * (163 / 50 : ℚ) ^ j ≤ (163 / 50 : ℚ) ^ (i - 1) := by
          calc (151 / 100 : ℚ) ^ m * (163 / 50 : ℚ) ^ j
              ≤ (163 / 50 : ℚ) ^ m * (163 / 50 : ℚ) ^ j :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by positivity)
            _ = (163 / 50 : ℚ) ^ (m + j) := (pow_add (163 / 50) m j).symm
            _ = (163 / 50 : ℚ) ^ (i - 1) := by rw [show m + j = i - 1 by omega]
        have hBi : (163 / 50 : ℚ) ^ (i - 1) * (6 / 5 : ℚ) ^ i ≤ (50 / 163 : ℚ) * (98 / 25 : ℚ) ^ i := by
          have hBsplit : (163 / 50 : ℚ) ^ i = (163 / 50 : ℚ) * (163 / 50 : ℚ) ^ (i - 1) := by
            conv_lhs => rw [show i = (i - 1) + 1 by omega]
            rw [pow_succ]; ring
          have h91 : (163 / 50 : ℚ) ^ i * (6 / 5 : ℚ) ^ i ≤ (98 / 25 : ℚ) ^ i := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
          rw [hBsplit] at h91; linarith
        have hterm2 : (15200 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * U0 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) ≤
            295 * ((98 / 25 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
          have hnn : (0 : ℚ) ≤ U0 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) := by positivity
          calc (15200 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * U0 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P)
              = (15200 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * (U0 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P)) := by ring
            _ ≤ (15200 / 51 : ℚ) * (151 / 100 : ℚ) ^ m * (U0 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG_le (by norm_num)) hnn
            _ = (15200 / 51 : ℚ) * U0 * ((151 / 100 : ℚ) ^ m * (163 / 50 : ℚ) ^ j) / (2 : ℚ) ^ P := by ring
            _ ≤ (15200 / 51 : ℚ) * (3 * S1 * (6 / 5 : ℚ) ^ i) * (163 / 50 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P := by
                refine (div_le_div_iff_of_pos_right hP_pos).mpr ?_
                have h1 := mul_le_mul_of_nonneg_left hU0_le (by norm_num : (0 : ℚ) ≤ 15200 / 51)
                exact mul_le_mul h1 hm_j (by positivity) (by positivity)
            _ = (15200 / 17 : ℚ) * S1 * ((163 / 50 : ℚ) ^ (i - 1) * (6 / 5 : ℚ) ^ i) / (2 : ℚ) ^ P := by ring
            _ ≤ (15200 / 17 : ℚ) * S1 * ((50 / 163 : ℚ) * (98 / 25 : ℚ) ^ i) / (2 : ℚ) ^ P := by
                refine (div_le_div_iff_of_pos_right hP_pos).mpr ?_
                exact mul_le_mul_of_nonneg_left hBi (by positivity)
            _ ≤ 295 * ((98 / 25 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
                have h4s : (0 : ℚ) ≤ (98 / 25 : ℚ) ^ i * S1 / (2 : ℚ) ^ P := by positivity
                have heq : (15200 / 17 : ℚ) * S1 * ((50 / 163 : ℚ) * (98 / 25 : ℚ) ^ i) / (2 : ℚ) ^ P =
                    (760000 / 2771 : ℚ) * ((98 / 25 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by ring
                rw [heq]; linarith
        have h4_j : (98 / 25 : ℚ) ^ j ≤ (98 / 25 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
        have h4_i : (98 / 25 : ℚ) ^ i ≤ (98 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have hterm1 : 603 * ((98 / 25 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) ≤ 603 * ((98 / 25 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
          refine mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hP_pos).mpr ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_right h4_j (by linarith)
        have hbig : 900 * ((98 / 25 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
          rw [mul_div_assoc', div_le_iff₀ hP_pos]
          have h4s : (98 / 25 : ℚ) ^ i * S1 ≤ (98 / 25 : ℚ) ^ k * S1 := mul_le_mul_of_nonneg_right h4_i (by linarith)
          linarith [hP_unred]
        have h4nn : 0 ≤ (98 / 25 : ℚ) ^ i * S1 / (2 : ℚ) ^ P := by positivity
        linarith [hej, hterm1, hterm2, hbig]
      let q : Int := (MU_cur j + (2 : Int) ^ (P - 1)) / ((2 : Int) ^ P)
      let B_next := rowUpdate B_cur ⟨i, hi⟩ ⟨j, by omega⟩ q
      let MU_next := fun l => if l < j then MU_cur l - q * MU j l else MU_cur l
      -- Rounding bound |q - gsMuQ B_cur i j| <= 501 / 1000
      have hround : |(MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ)| ≤ 1 / 2 :=
        round_div_pow2_err (MU_cur j) hP1
      have hq_diff : |gsMuQ B_cur i j hi (by omega) - (q : ℚ)| ≤ 501 / 1000 := by
        have htri := abs_add_le (gsMuQ B_cur i j hi (by omega) - (MU_cur j : ℚ) / (2 : ℚ) ^ P)
          ((MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ))
        have heq : gsMuQ B_cur i j hi (by omega) - (MU_cur j : ℚ) / (2 : ℚ) ^ P +
            ((MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ)) = gsMuQ B_cur i j hi (by omega) - (q : ℚ) := by ring
        rw [heq] at htri
        rw [abs_sub_comm (gsMuQ B_cur i j hi (by omega)) ((MU_cur j : ℚ) / (2 : ℚ) ^ P)] at htri
        linarith
      have hq_abs : |(q : ℚ)| ≤ (151 / 100 : ℚ) ^ m * U0 := by
        have hmag_j := hmag j (by omega)
        have htri : |(q : ℚ)| ≤ |gsMuQ B_cur i j hi (by omega) - (q : ℚ)| + |gsMuQ B_cur i j hi (by omega)| := by
          have h := abs_add_le ((q : ℚ) - gsMuQ B_cur i j hi (by omega)) (gsMuQ B_cur i j hi (by omega))
          rwa [sub_add_cancel, abs_sub_comm] at h
        linarith
      have hstep_eq : fpSizeReduceLoop MU i P hi (j + 1) (B_cur, MU_cur) =
          fpSizeReduceLoop MU i P hi j (B_next, MU_next) := by
        simp only [fpSizeReduceLoop, hji, dite_true, q, B_next, MU_next]
      rw [hstep_eq]
      apply ih (by omega) B_next MU_next
      · exact sameRowLat_trans (sameRowLat_rowUpdate B_cur (Fin.ne_of_val_ne (by dsimp; omega)) q).symm hlat
      · rw [det_rowUpdate B_cur (Fin.ne_of_val_ne (by dsimp; omega)) q, hdet_cur]
      · intro a ha
        have hne : (⟨a, by omega⟩ : Fin k) ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        funext r
        simp only [B_next, rowUpdate, hne, ite_false]
        exact congrFun (hpref a ha) r
      · intro t ht1 ht2
        have hmu_u := gsMuQ_rowUpdate B_cur hdet_nz hji hi ht2 q
        dsimp only at hmu_u
        rw [hmu_u]
        by_cases hjt : j < t
        · simp only [hjt, ite_true]; exact hred t (by omega) ht2
        · have hteq : t = j := by omega
          subst hteq
          simp only [lt_irrefl, ite_false, ite_true]
          exact hq_diff
      · intro l hl
        have hmu_u := gsMuQ_rowUpdate B_cur hdet_nz hji hi (by omega : l < i) q
        dsimp only at hmu_u
        rw [hmu_u]
        simp only [show ¬(j < l) by omega, show l ≠ j by omega, ite_false]
        rw [hsub_mu_j l hl]
        have hmu_jl := inv.hmu j l hji hl
        have hmag_l := hmag l (by omega)
        have htri : |gsMuQ B_cur i l hi (by omega) - (q : ℚ) * gsMuQ B j l (by omega) (by omega)| ≤
            |gsMuQ B_cur i l hi (by omega)| + |(q : ℚ)| * |gsMuQ B j l (by omega) (by omega)| := by
          calc _ ≤ |gsMuQ B_cur i l hi (by omega)| + |(q : ℚ) * gsMuQ B j l (by omega) (by omega)| := abs_sub _ _
            _ = _ := by rw [abs_mul]
        have hqmul : |(q : ℚ)| * |gsMuQ B j l (by omega) (by omega)| ≤ ((151 / 100 : ℚ) ^ m * U0) * (501 / 1000) :=
          mul_le_mul hq_abs hmu_jl (abs_nonneg _) (by positivity)
        have hstep_pow : (151 / 100 : ℚ) ^ (i - j) * U0 = (151 / 100 : ℚ) * ((151 / 100 : ℚ) ^ m * U0) := by
          rw [hm_eq, pow_succ]; ring
        have hpos_m : 0 ≤ (151 / 100 : ℚ) ^ m * U0 := by positivity
        linarith [htri, hqmul, hmag_l, hstep_pow]
      · intro l hl
        have hmu_u := gsMuQ_rowUpdate B_cur hdet_nz hji hi (by omega : l < i) q
        dsimp only at hmu_u
        rw [hmu_u]
        simp only [show ¬(j < l) by omega, show l ≠ j by omega, ite_false]
        rw [hsub_mu_j l hl]
        have hMUn : MU_next l = MU_cur l - q * MU j l := by simp [MU_next, hl]
        rw [hMUn]
        have hdiff_eq : ((MU_cur l - q * MU j l : Int) : ℚ) / (2 : ℚ) ^ P -
              (gsMuQ B_cur i l hi (by omega) - (q : ℚ) * gsMuQ B j l (by omega) (by omega)) =
            ((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)) -
              (q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l (by omega) (by omega)) := by
          push_cast; ring
        rw [hdiff_eq]
        have htri : |((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)) -
              (q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l (by omega) (by omega))| ≤
            |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| +
              |(q : ℚ)| * |(MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l (by omega) (by omega)| := by
          calc _ ≤ _ + |(q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l (by omega) (by omega))| := abs_sub _ _
            _ = _ := by rw [abs_mul]
        have herr_l := herr l (by omega)
        have hmu_err := inv.hMU_err j l hji hl
        have hqmul : |(q : ℚ)| * |(MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l (by omega) (by omega)| ≤
            ((151 / 100 : ℚ) ^ m * U0) * (152 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P)) :=
          mul_le_mul hq_abs hmu_err (abs_nonneg _) (by positivity)
        have htele : (15200 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * U0 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P) +
            ((151 / 100 : ℚ) ^ m * U0) * (152 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P)) =
            (15200 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (i - j) - 1) * U0 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P) := by
          rw [hm_eq, pow_succ]; ring
        linarith [htri, herr_l, hqmul, htele]
  -- Instantiate loop at rem = i
  apply hloop i le_rfl B MU_row (sameRowLat_refl B) rfl (fun _ _ => rfl)
  · intro t ht1 ht2; omega
  · intro l hl
    rw [Nat.sub_self, pow_zero, one_mul]
    have hmu_le := (fp_gsR_abs_le inv hi hS1 (hrows_S1 i le_rfl) hl).2
    have h76 : (6 / 5 : ℚ) ^ l ≤ (6 / 5 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : S1 * (6 / 5 : ℚ) ^ l ≤ S1 * (6 / 5 : ℚ) ^ i := mul_le_mul_of_nonneg_left h76 (by linarith)
    dsimp only [U0]; linarith
  · intro l hl
    rw [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, zero_mul, add_zero]
    exact hMU_init l hl

-- =====================================================================
-- 5. Swap potential drop & monotone max(gsSqQ) bridge
-- =====================================================================

/-- Bridges the rational fixed-point Lovász swap condition directly to the Bareiss integer
condition required by `lll_swap_decreases_phi` and `gsSqQ_rowSwap_adj_le`. -/
theorem fp_swap_cond_to_bD {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i d_num d_den : Nat} (hi : 1 ≤ i) (hik : i < k) (hden : 0 < d_den)
    (hlt : gsSqQ B i hik + (gsMuQ B i (i - 1) hik (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
      ((d_num : ℚ) / (d_den : ℚ)) * gsSqQ B (i - 1) (by omega)) :
    (d_den : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1)) <
      (d_num : Int) * bD (gramMat B) i ^ 2 -
        (d_den : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2 := by
  have hd_i : (0 : ℚ) < bD (gramMat B) i := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hd_im1 : (0 : ℚ) < bD (gramMat B) (i - 1) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hdenQ : (0 : ℚ) < (d_den : ℚ) := by exact_mod_cast hden
  have hgs_i : gsSqQ B i hik = (bD (gramMat B) (i + 1) : ℚ) / (bD (gramMat B) i : ℚ) :=
    gsSqQ_eq_bD_div B hdet hik
  have hgs_im1 : gsSqQ B (i - 1) (by omega) = (bD (gramMat B) i : ℚ) / (bD (gramMat B) (i - 1) : ℚ) := by
    have h := gsSqQ_eq_bD_div B hdet (j := i - 1) (by omega)
    rwa [show i - 1 + 1 = i by omega] at h
  have hmu_eq : gsMuQ B i (i - 1) hik (by omega) =
      (minorB (gramMat B) (i - 1) i (i - 1) : ℚ) / (bD (gramMat B) i : ℚ) := by
    have h := minorB_eq_bD_mul_gsMuQ B hdet (t := i) (j := i - 1) (by omega) hik (by omega)
    rw [show i - 1 + 1 = i by omega] at h
    exact (eq_div_iff hd_i.ne').mpr (by linarith)
  rw [hgs_i, hgs_im1, hmu_eq] at hlt
  have hpos_mul : (0 : ℚ) < (d_den : ℚ) * (bD (gramMat B) i : ℚ) * (bD (gramMat B) (i - 1) : ℚ) := by positivity
  have hmul := mul_lt_mul_of_pos_right hlt hpos_mul
  have hL : ((bD (gramMat B) (i + 1) : ℚ) / (bD (gramMat B) i : ℚ) +
      ((minorB (gramMat B) (i - 1) i (i - 1) : ℚ) / (bD (gramMat B) i : ℚ)) ^ 2 *
        ((bD (gramMat B) i : ℚ) / (bD (gramMat B) (i - 1) : ℚ))) *
      ((d_den : ℚ) * (bD (gramMat B) i : ℚ) * (bD (gramMat B) (i - 1) : ℚ)) =
      (d_den : ℚ) * ((bD (gramMat B) (i + 1) : ℚ) * (bD (gramMat B) (i - 1) : ℚ)) +
        (d_den : ℚ) * (minorB (gramMat B) (i - 1) i (i - 1) : ℚ) ^ 2 := by
    field_simp [hd_i.ne', hd_im1.ne', hdenQ.ne']
  have hR : ((d_num : ℚ) / (d_den : ℚ)) * ((bD (gramMat B) i : ℚ) / (bD (gramMat B) (i - 1) : ℚ)) *
      ((d_den : ℚ) * (bD (gramMat B) i : ℚ) * (bD (gramMat B) (i - 1) : ℚ)) =
      (d_num : ℚ) * (bD (gramMat B) i : ℚ) ^ 2 := by
    field_simp [hd_i.ne', hd_im1.ne', hdenQ.ne']
  rw [hL, hR] at hmul
  have hQ : ((d_den : Int) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1)) : ℚ) <
      ((d_num : Int) * bD (gramMat B) i ^ 2 - (d_den : Int) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2 : ℚ) := by
    push_cast; linarith
  exact_mod_cast hQ

/-- Direct corollary: under the fixed-point Lovász swap condition, `lllPhi` drops by `< d_num / d_den`
AND `max_t gsSqQ B t` is non-increasing. -/
theorem fp_swap_decreases_phi_and_preserves_max {k : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) {i d_num d_den : Nat} (hi : 1 ≤ i) (hik : i < k)
    (hden : 0 < d_den) (hdel_le : d_num ≤ d_den)
    (hlt : gsSqQ B i hik + (gsMuQ B i (i - 1) hik (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
      ((d_num : ℚ) / (d_den : ℚ)) * gsSqQ B (i - 1) (by omega)) :
    (d_den : Int) * lllPhi (gramMat (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩)) <
      (d_num : Int) * lllPhi (gramMat B) ∧
    ∀ t (ht : t < k), gsSqQ (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩) t ht ≤
      max (gsSqQ B (i - 1) (by omega)) (gsSqQ B t ht) := by
  have hfail := fp_swap_cond_to_bD B hdet hi hik hden hlt
  exact ⟨lll_swap_decreases_phi B hdet hi hik hden hfail,
    fun t ht => gsSqQ_rowSwap_adj_le B hdet hi hik hden hdel_le hfail ht⟩

/-- Stepwise invariant for 1-pass backward size-reduction (directly reusable by RV64IM loop proof). -/
structure FPSizeRedInv {k : Nat} (B0 B_cur : Fin k → Fin k → Int) (MU : Nat → Nat → Int)
    (MU_cur : Nat → Int) (i rem P : Nat) (hi : i < k) (S1 : ℚ) : Prop where
  hrem : rem ≤ i
  hlat : SameRowLat B_cur B0
  hdet : (Matrix.of B_cur).det = (Matrix.of B0).det
  hpref : ∀ a (ha : a < i), B_cur ⟨a, by omega⟩ = B0 ⟨a, by omega⟩
  hred : ∀ t, rem ≤ t → ∀ (ht2 : t < i), |gsMuQ B_cur i t hi (by omega)| ≤ 501 / 1000
  hmag : ∀ l (hl : l < rem), |gsMuQ B_cur i l hi (by omega)| + 2 ≤
    (151 / 100 : ℚ) ^ (i - rem) * (S1 * (6 / 5 : ℚ) ^ i + 2)
  herr : ∀ l (hl : l < rem),
    |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| ≤
      603 * ((98 / 25 : ℚ) ^ l * S1 / (2 : ℚ) ^ P) +
        (15200 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (i - rem) - 1) * (S1 * (6 / 5 : ℚ) ^ i + 2) * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P)
  hbnd : ∀ c : Fin k, |(B_cur ⟨i, hi⟩ c : ℚ)| ≤
    S1 + (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (i - rem) - 1) * (S1 * (6 / 5 : ℚ) ^ i + 2) * S1

/-- Single backward size-reduction step (`rem = j + 1 → j`), proving exact bit-width bounds on `q`,
`MU_cur`, and `B_cur[i][c]` alongside preservation of `FPSizeRedInv`. -/
theorem fp_size_reduce_step {k : Nat} {B0 B_cur : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {MU_cur : Nat → Int} {i j P : Nat} {alpha S1 : ℚ}
    (inv : FPCholeskyInv B0 MU D i P alpha) (hi : i < k) (hP1 : 1 ≤ P) (hS1 : 1 ≤ S1)
    (hP_unred : 900000 * (98 / 25 : ℚ) ^ k * S1 ≤ (2 : ℚ) ^ P)
    (hrows_S1 : ∀ a (ha : a < i), rowSqQ B0 a (by omega) ≤ S1 ^ 2)
    (sri : FPSizeRedInv B0 B_cur MU MU_cur i (j + 1) P hi S1) :
    let q : Int := (MU_cur j + (2 : Int) ^ (P - 1)) / ((2 : Int) ^ P)
    let B_next := rowUpdate B_cur ⟨i, hi⟩ ⟨j, lt_trans (Nat.lt_of_succ_le sri.hrem) hi⟩ q
    let MU_next := fun l => if l < j then MU_cur l - q * MU j l else MU_cur l
    |(q : ℚ)| ≤ 3 * (453 / 250 : ℚ) ^ i * S1 ∧
    (∀ l, l < j + 1 → |(MU_cur l : ℚ) / (2 : ℚ) ^ P| ≤ 3 * (453 / 250 : ℚ) ^ i * S1) ∧
    (∀ c : Fin k, |(B_next ⟨i, hi⟩ c : ℚ)| ≤ 7 * (453 / 250 : ℚ) ^ i * S1 ^ 2) ∧
    FPSizeRedInv B0 B_next MU MU_next i j P hi S1 := by
  have hik : i ≤ k := inv.hi
  have hj1 : j + 1 ≤ i := sri.hrem
  have hji : j < i := by omega
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  let U0 : ℚ := S1 * (6 / 5 : ℚ) ^ i + 2
  have hU0_pos : 0 < U0 := by dsimp only [U0]; positivity
  have hU0_le : U0 ≤ 3 * S1 * (6 / 5 : ℚ) ^ i := by
    have h76 : (1 : ℚ) ≤ (6 / 5 : ℚ) ^ i := one_le_pow₀ (by norm_num)
    have hmul : (1 : ℚ) ≤ S1 * (6 / 5 : ℚ) ^ i := by
      calc (1 : ℚ) = 1 * 1 := by ring
        _ ≤ S1 * (6 / 5 : ℚ) ^ i := mul_le_mul hS1 h76 (by norm_num) (by linarith)
    dsimp only [U0]; linarith
  have hdet_nz : (Matrix.of B_cur).det ≠ 0 := by rw [sri.hdet]; exact inv.hdet
  have hsub_mu_j : ∀ l (hl : l < j), gsMuQ B_cur j l (by omega) (by omega) = gsMuQ B0 j l (by omega) (by omega) := by
    have hb_same : ∀ t (ht : t < i), bStar B_cur t (by omega) = bStar B0 t (by omega) := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t iht =>
        intro ht
        funext r
        conv_lhs => rw [bStar]
        conv_rhs => rw [bStar]
        dsimp only
        rw [congrFun (sri.hpref t ht) r]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        have hu := iht u.val u.isLt (by omega)
        have hru : (fun c => (B_cur ⟨t, by omega⟩ c : ℚ)) = fun c => (B0 ⟨t, by omega⟩ c : ℚ) := by
          funext c; rw [congrFun (sri.hpref t ht) c]
        simp only [hu, hru]
    intro l hl
    unfold gsMuQ
    rw [hb_same l (by omega)]
    have hrj : (fun r => (B_cur ⟨j, by omega⟩ r : ℚ)) = fun r => (B0 ⟨j, by omega⟩ r : ℚ) := by
      funext r; rw [congrFun (sri.hpref j hji) r]
    rw [hrj]
  let m : Nat := i - (j + 1)
  have hm_eq : i - j = m + 1 := by omega
  have herr_small : ∀ l (hl : l < j + 1), |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| ≤ 1 / 1000 := by
    intro l hl
    have hel := sri.herr l hl
    have hG_le : (151 / 100 : ℚ) ^ m - 1 ≤ (151 / 100 : ℚ) ^ m := by linarith
    have hm_l : (151 / 100 : ℚ) ^ m * (163 / 50 : ℚ) ^ l ≤ (163 / 50 : ℚ) ^ (i - 1) := by
      calc (151 / 100 : ℚ) ^ m * (163 / 50 : ℚ) ^ l
          ≤ (163 / 50 : ℚ) ^ m * (163 / 50 : ℚ) ^ l :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by positivity)
        _ = (163 / 50 : ℚ) ^ (m + l) := (pow_add (163 / 50) m l).symm
        _ ≤ (163 / 50 : ℚ) ^ (i - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hBi : (163 / 50 : ℚ) ^ (i - 1) * (6 / 5 : ℚ) ^ i ≤ (50 / 163 : ℚ) * (98 / 25 : ℚ) ^ i := by
      have hBsplit : (163 / 50 : ℚ) ^ i = (163 / 50 : ℚ) * (163 / 50 : ℚ) ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        rw [pow_succ]; ring
      have h91 : (163 / 50 : ℚ) ^ i * (6 / 5 : ℚ) ^ i ≤ (98 / 25 : ℚ) ^ i := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
      rw [hBsplit] at h91; linarith
    have hterm2 : (15200 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * U0 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P) ≤
        295 * ((98 / 25 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
      have hnn : (0 : ℚ) ≤ U0 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P) := by positivity
      calc (15200 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * U0 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P)
          = (15200 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * (U0 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P)) := by ring
        _ ≤ (15200 / 51 : ℚ) * (151 / 100 : ℚ) ^ m * (U0 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG_le (by norm_num)) hnn
        _ = (15200 / 51 : ℚ) * U0 * ((151 / 100 : ℚ) ^ m * (163 / 50 : ℚ) ^ l) / (2 : ℚ) ^ P := by ring
        _ ≤ (15200 / 51 : ℚ) * (3 * S1 * (6 / 5 : ℚ) ^ i) * (163 / 50 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P := by
            refine (div_le_div_iff_of_pos_right hP_pos).mpr ?_
            have h1 := mul_le_mul_of_nonneg_left hU0_le (by norm_num : (0 : ℚ) ≤ 15200 / 51)
            exact mul_le_mul h1 hm_l (by positivity) (by positivity)
        _ = (15200 / 17 : ℚ) * S1 * ((163 / 50 : ℚ) ^ (i - 1) * (6 / 5 : ℚ) ^ i) / (2 : ℚ) ^ P := by ring
        _ ≤ (15200 / 17 : ℚ) * S1 * ((50 / 163 : ℚ) * (98 / 25 : ℚ) ^ i) / (2 : ℚ) ^ P := by
            refine (div_le_div_iff_of_pos_right hP_pos).mpr ?_
            exact mul_le_mul_of_nonneg_left hBi (by positivity)
        _ ≤ 295 * ((98 / 25 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
            have h4s : (0 : ℚ) ≤ (98 / 25 : ℚ) ^ i * S1 / (2 : ℚ) ^ P := by positivity
            have heq : (15200 / 17 : ℚ) * S1 * ((50 / 163 : ℚ) * (98 / 25 : ℚ) ^ i) / (2 : ℚ) ^ P =
                (760000 / 2771 : ℚ) * ((98 / 25 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by ring
            rw [heq]; linarith
    have h4_l : (98 / 25 : ℚ) ^ l ≤ (98 / 25 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4_i : (98 / 25 : ℚ) ^ i ≤ (98 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hterm1 : 603 * ((98 / 25 : ℚ) ^ l * S1 / (2 : ℚ) ^ P) ≤ 603 * ((98 / 25 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
      refine mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hP_pos).mpr ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_right h4_l (by linarith)
    have hbig : 900 * ((98 / 25 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
      rw [mul_div_assoc', div_le_iff₀ hP_pos]
      have h4s : (98 / 25 : ℚ) ^ i * S1 ≤ (98 / 25 : ℚ) ^ k * S1 := mul_le_mul_of_nonneg_right h4_i (by linarith)
      linarith [hP_unred]
    have h4nn : 0 ≤ (98 / 25 : ℚ) ^ i * S1 / (2 : ℚ) ^ P := by positivity
    linarith [hel, hterm1, hterm2, hbig]
  intro q B_next MU_next
  have hround : |(MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ)| ≤ 1 / 2 :=
    round_div_pow2_err (MU_cur j) hP1
  have hq_diff : |gsMuQ B_cur i j hi (by omega) - (q : ℚ)| ≤ 501 / 1000 := by
    have htri := abs_add_le (gsMuQ B_cur i j hi (by omega) - (MU_cur j : ℚ) / (2 : ℚ) ^ P)
      ((MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ))
    have heq : gsMuQ B_cur i j hi (by omega) - (MU_cur j : ℚ) / (2 : ℚ) ^ P +
        ((MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ)) = gsMuQ B_cur i j hi (by omega) - (q : ℚ) := by ring
    rw [heq] at htri
    rw [abs_sub_comm (gsMuQ B_cur i j hi (by omega)) ((MU_cur j : ℚ) / (2 : ℚ) ^ P)] at htri
    linarith [herr_small j (by omega)]
  have hq_abs : |(q : ℚ)| ≤ (151 / 100 : ℚ) ^ m * U0 := by
    have hmag_j := sri.hmag j (by omega)
    have htri : |(q : ℚ)| ≤ |gsMuQ B_cur i j hi (by omega) - (q : ℚ)| + |gsMuQ B_cur i j hi (by omega)| := by
      have h := abs_add_le ((q : ℚ) - gsMuQ B_cur i j hi (by omega)) (gsMuQ B_cur i j hi (by omega))
      rwa [sub_add_cancel, abs_sub_comm] at h
    linarith
  have hpowGS : (151 / 100 : ℚ) ^ m * U0 ≤ 3 * (453 / 250 : ℚ) ^ i * S1 := by
    have hm_le_i : (151 / 100 : ℚ) ^ m ≤ (151 / 100 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have hprod : (151 / 100 : ℚ) ^ i * (6 / 5 : ℚ) ^ i = (453 / 250 : ℚ) ^ i := by rw [← mul_pow]; norm_num
    calc (151 / 100 : ℚ) ^ m * U0
        ≤ (151 / 100 : ℚ) ^ i * (3 * S1 * (6 / 5 : ℚ) ^ i) :=
          mul_le_mul hm_le_i hU0_le hU0_pos.le (by positivity)
      _ = 3 * ((151 / 100 : ℚ) ^ i * (6 / 5 : ℚ) ^ i) * S1 := by ring
      _ = 3 * (453 / 250 : ℚ) ^ i * S1 := by rw [hprod]
  have hpowGS_succ : (151 / 100 : ℚ) ^ (m + 1) * U0 ≤ 3 * (453 / 250 : ℚ) ^ i * S1 := by
    have hm1_le_i : (151 / 100 : ℚ) ^ (m + 1) ≤ (151 / 100 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have hprod : (151 / 100 : ℚ) ^ i * (6 / 5 : ℚ) ^ i = (453 / 250 : ℚ) ^ i := by rw [← mul_pow]; norm_num
    calc (151 / 100 : ℚ) ^ (m + 1) * U0
        ≤ (151 / 100 : ℚ) ^ i * (3 * S1 * (6 / 5 : ℚ) ^ i) :=
          mul_le_mul hm1_le_i hU0_le hU0_pos.le (by positivity)
      _ = 3 * ((151 / 100 : ℚ) ^ i * (6 / 5 : ℚ) ^ i) * S1 := by ring
      _ = 3 * (453 / 250 : ℚ) ^ i * S1 := by rw [hprod]
  have hb_next_bnd : ∀ c : Fin k, |(B_next ⟨i, hi⟩ c : ℚ)| ≤
      S1 + (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (i - j) - 1) * U0 * S1 := by
    intro c
    have hBc : (B_next ⟨i, hi⟩ c : ℚ) = (B_cur ⟨i, hi⟩ c : ℚ) - (q : ℚ) * (B0 ⟨j, by omega⟩ c : ℚ) := by
      have hBj := congrFun (sri.hpref j hji) c
      simp only [B_next, rowUpdate, ite_true, hBj]; push_cast; rfl
    rw [hBc]
    have hBj_abs : |(B0 ⟨j, by omega⟩ c : ℚ)| ≤ S1 :=
      entry_abs_le_of_rowSqQ B0 (by omega) (by linarith) (hrows_S1 j hji) c
    have htri : |(B_cur ⟨i, hi⟩ c : ℚ) - (q : ℚ) * (B0 ⟨j, by omega⟩ c : ℚ)| ≤
        |(B_cur ⟨i, hi⟩ c : ℚ)| + |(q : ℚ)| * |(B0 ⟨j, by omega⟩ c : ℚ)| := by
      calc _ ≤ _ + |(q : ℚ) * (B0 ⟨j, by omega⟩ c : ℚ)| := abs_sub _ _
        _ = _ := by rw [abs_mul]
    have hqm : |(q : ℚ)| * |(B0 ⟨j, by omega⟩ c : ℚ)| ≤ ((151 / 100 : ℚ) ^ m * U0) * S1 :=
      mul_le_mul hq_abs hBj_abs (abs_nonneg _) (by positivity)
    have htele : S1 + (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * U0 * S1 + ((151 / 100 : ℚ) ^ m * U0) * S1 =
        S1 + (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (i - j) - 1) * U0 * S1 := by
      rw [hm_eq, pow_succ]; ring
    linarith [htri, sri.hbnd c, hqm, htele]
  refine ⟨hq_abs.trans hpowGS, ?_, ?_, ?_⟩
  · intro l hl
    have htri : |(MU_cur l : ℚ) / (2 : ℚ) ^ P| ≤
        |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| + |gsMuQ B_cur i l hi (by omega)| := by
      have h := abs_add_le ((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega))
        (gsMuQ B_cur i l hi (by omega))
      rwa [sub_add_cancel] at h
    have hml := sri.hmag l hl
    linarith [herr_small l hl, hpowGS]
  · intro c
    have hc := hb_next_bnd c
    rw [hm_eq] at hc
    have h1 : (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (m + 1) - 1) * U0 * S1 ≤ 6 * (453 / 250 : ℚ) ^ i * S1 ^ 2 := by
      have hsub_le : (151 / 100 : ℚ) ^ (m + 1) - 1 ≤ (151 / 100 : ℚ) ^ (m + 1) := by linarith
      calc (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (m + 1) - 1) * U0 * S1
          = (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (m + 1) - 1) * (U0 * S1) := by ring
        _ ≤ (100 / 51 : ℚ) * (151 / 100 : ℚ) ^ (m + 1) * (U0 * S1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_le (by norm_num)) (by positivity)
        _ = (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (m + 1) * U0) * S1 := by ring
        _ ≤ (100 / 51 : ℚ) * (3 * (453 / 250 : ℚ) ^ i * S1) * S1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowGS_succ (by norm_num)) (by linarith)
        _ ≤ 6 * (453 / 250 : ℚ) ^ i * S1 ^ 2 := by
            have hnn : (0 : ℚ) ≤ (453 / 250 : ℚ) ^ i * S1 ^ 2 := by positivity
            have heq : (100 / 51 : ℚ) * (3 * (453 / 250 : ℚ) ^ i * S1) * S1 =
                (100 / 17 : ℚ) * ((453 / 250 : ℚ) ^ i * S1 ^ 2) := by ring
            rw [heq]; linarith
    have hS1_le : S1 ≤ (453 / 250 : ℚ) ^ i * S1 ^ 2 := by
      have hGSge1 : (1 : ℚ) ≤ (453 / 250 : ℚ) ^ i := one_le_pow₀ (by norm_num)
      have hsq : S1 ≤ S1 ^ 2 := by nlinarith
      calc S1 = 1 * S1 := (one_mul S1).symm
        _ ≤ (453 / 250 : ℚ) ^ i * S1 ^ 2 := mul_le_mul hGSge1 hsq (by linarith) (by positivity)
    linarith
  · exact
    { hrem := by omega
      hlat := sameRowLat_trans (sameRowLat_rowUpdate B_cur (Fin.ne_of_val_ne (by dsimp; omega)) q).symm sri.hlat
      hdet := by rw [det_rowUpdate B_cur (Fin.ne_of_val_ne (by dsimp; omega)) q, sri.hdet]
      hpref := fun a ha => by
        have hne : (⟨a, by omega⟩ : Fin k) ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        funext r
        simp only [B_next, rowUpdate, hne, ite_false]; exact congrFun (sri.hpref a ha) r
      hred := fun t ht1 ht2 => by
        have hmu_u := gsMuQ_rowUpdate B_cur hdet_nz hji hi ht2 q
        dsimp only at hmu_u; rw [hmu_u]
        by_cases hjt : j < t
        · simp only [hjt, ite_true]; exact sri.hred t (by omega) ht2
        · have hteq : t = j := by omega
          subst hteq; simp only [lt_irrefl, ite_false, ite_true]; exact hq_diff
      hmag := fun l hl => by
        have hmu_u := gsMuQ_rowUpdate B_cur hdet_nz hji hi (by omega : l < i) q
        dsimp only at hmu_u; rw [hmu_u]
        simp only [show ¬(j < l) by omega, show l ≠ j by omega, ite_false]
        rw [hsub_mu_j l hl]
        have hmu_jl := inv.hmu j l hji hl
        have hmag_l := sri.hmag l (by omega)
        have htri : |gsMuQ B_cur i l hi (by omega) - (q : ℚ) * gsMuQ B0 j l (by omega) (by omega)| ≤
            |gsMuQ B_cur i l hi (by omega)| + |(q : ℚ)| * |gsMuQ B0 j l (by omega) (by omega)| := by
          calc _ ≤ _ + |(q : ℚ) * gsMuQ B0 j l (by omega) (by omega)| := abs_sub _ _
            _ = _ := by rw [abs_mul]
        have hqmul : |(q : ℚ)| * |gsMuQ B0 j l (by omega) (by omega)| ≤ ((151 / 100 : ℚ) ^ m * U0) * (501 / 1000) :=
          mul_le_mul hq_abs hmu_jl (abs_nonneg _) (by positivity)
        have hstep_pow : (151 / 100 : ℚ) ^ (i - j) * U0 = (151 / 100 : ℚ) * ((151 / 100 : ℚ) ^ m * U0) := by
          rw [hm_eq, pow_succ]; ring
        have hpos_m : 0 ≤ (151 / 100 : ℚ) ^ m * U0 := by positivity
        linarith [htri, hqmul, hmag_l, hstep_pow]
      herr := fun l hl => by
        have hmu_u := gsMuQ_rowUpdate B_cur hdet_nz hji hi (by omega : l < i) q
        dsimp only at hmu_u; rw [hmu_u]
        simp only [show ¬(j < l) by omega, show l ≠ j by omega, ite_false]
        rw [hsub_mu_j l hl]
        have hMUn : MU_next l = MU_cur l - q * MU j l := by simp [MU_next, hl]
        rw [hMUn]
        have hdiff_eq : ((MU_cur l - q * MU j l : Int) : ℚ) / (2 : ℚ) ^ P -
              (gsMuQ B_cur i l hi (by omega) - (q : ℚ) * gsMuQ B0 j l (by omega) (by omega)) =
            ((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)) -
              (q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)) := by
          push_cast; ring
        rw [hdiff_eq]
        have htri : |((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)) -
              (q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega))| ≤
            |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| +
              |(q : ℚ)| * |(MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)| := by
          calc _ ≤ _ + |(q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega))| := abs_sub _ _
            _ = _ := by rw [abs_mul]
        have herr_l := sri.herr l (by omega)
        have hmu_err := inv.hMU_err j l hji hl
        have hqmul : |(q : ℚ)| * |(MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)| ≤
            ((151 / 100 : ℚ) ^ m * U0) * (152 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P)) :=
          mul_le_mul hq_abs hmu_err (abs_nonneg _) (by positivity)
        have htele : (15200 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * U0 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P) +
            ((151 / 100 : ℚ) ^ m * U0) * (152 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P)) =
            (15200 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (i - j) - 1) * U0 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P) := by
          rw [hm_eq, pow_succ]; ring
        linarith [htri, herr_l, hqmul, htele]
      hbnd := hb_next_bnd }

-- =====================================================================
-- 6. Block-Local Gap Generalization (`FPCholeskyInvGap`, `FPSizeRedInvGap`)
-- =====================================================================

/-- Gap multiplier at index `a` relative to boundary `lo`: `1` before `lo`, `C_gap` at or after `lo`. -/
def gapFac (lo a : Nat) (C_gap : ℚ) : ℚ :=
  if a < lo then 1 else C_gap

theorem gapFac_ge_one {lo a : Nat} {C_gap : ℚ} (hC : 1 ≤ C_gap) : 1 ≤ gapFac lo a C_gap := by
  unfold gapFac; split_ifs <;> linarith

theorem gapFac_le {lo a : Nat} {C_gap : ℚ} (hC : 1 ≤ C_gap) : gapFac lo a C_gap ≤ C_gap := by
  unfold gapFac; split_ifs <;> linarith

theorem gapFac_pos {lo a : Nat} {C_gap : ℚ} (hC : 1 ≤ C_gap) : 0 < gapFac lo a C_gap :=
  lt_of_lt_of_le zero_lt_one (gapFac_ge_one hC)

@[simp] theorem gapFac_zero (a : Nat) (C_gap : ℚ) : gapFac 0 a C_gap = C_gap := by
  simp [gapFac]

@[simp] theorem gapFac_one (lo a : Nat) : gapFac lo a 1 = 1 := by
  unfold gapFac; split_ifs <;> rfl

/-- Generalized static Cholesky invariant on prefix `0 .. i - 1` permitting a single bounded
Lovász gap `gsSqQ B (lo - 1) ≤ C_gap * alpha * gsSqQ B lo` at boundary `lo`. -/
structure FPCholeskyInvGap {k : Nat} (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int)
    (D : Nat → Int) (lo : Nat) (C_gap : ℚ) (i P : Nat) (alpha : ℚ) : Prop where
  hi : i ≤ k
  hdet : (Matrix.of B).det ≠ 0
  halpha_ge : 1 ≤ alpha
  halpha_le : alpha ≤ 287 / 200
  hC_ge : 1 ≤ C_gap
  hP_big : C_gap * (163 / 50 : ℚ) ^ k * 100000000 ≤ (2 : ℚ) ^ P
  hmu : ∀ a b (ha : a < i) (hb : b < a), |gsMuQ B a b (by omega) (by omega)| ≤ 501 / 1000
  hlov : ∀ a (ha : a + 1 < i), a + 1 ≠ lo → gsSqQ B a (by omega) ≤ alpha * gsSqQ B (a + 1) (by omega)
  hlov_mu : ∀ a (ha : a + 1 < i), a + 1 ≠ lo →
    (1 / alpha + (501 / 1000 : ℚ) ^ 2) * gsSqQ B a (by omega) ≤
      gsSqQ B (a + 1) (by omega) + (gsMuQ B (a + 1) a (by omega) (by omega)) ^ 2 * gsSqQ B a (by omega)
  hgap : ∀ (hlo0 : 0 < lo) (hloi : lo < i), gsSqQ B (lo - 1) (by omega) ≤ C_gap * alpha * gsSqQ B lo (by omega)
  hD_err : ∀ a (ha : a < i),
    |(D a : ℚ) / (2 : ℚ) ^ P - gsSqQ B a (by omega)| ≤
      gapFac lo a C_gap * 100 * ((163 / 50 : ℚ) ^ a / (2 : ℚ) ^ P) * gsSqQ B a (by omega)
  hMU_err : ∀ a b (ha : a < i) (hb : b < a),
    |(MU a b : ℚ) / (2 : ℚ) ^ P - gsMuQ B a b (by omega) (by omega)| ≤
      gapFac lo b C_gap * 152 * ((163 / 50 : ℚ) ^ b / (2 : ℚ) ^ P)

/-- Lift a global `FPCholeskyInv` to `FPCholeskyInvGap` at `lo = 0, C_gap = 1`. -/
theorem FPCholeskyInv.toGap {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha) :
    FPCholeskyInvGap B MU D 0 1 i P alpha where
  hi := inv.hi
  hdet := inv.hdet
  halpha_ge := inv.halpha_ge
  halpha_le := inv.halpha_le
  hC_ge := le_rfl
  hP_big := by simpa using inv.hP_big
  hmu := inv.hmu
  hlov := fun a ha _ => inv.hlov a ha
  hlov_mu := fun a ha _ => inv.hlov_mu a ha
  hgap := fun hlo0 _ => by omega
  hD_err := fun a ha => by simpa using inv.hD_err a ha
  hMU_err := fun a b ha hb => by simpa using inv.hMU_err a b ha hb

/-- Lift a global `FPCholeskyInv` to `FPCholeskyInvGap` at arbitrary `lo, C_gap ≥ 1`. -/
theorem FPCholeskyInv.toGap_with {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {lo i P : Nat} {C_gap alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hC : 1 ≤ C_gap) (hP : C_gap * (163 / 50 : ℚ) ^ k * 100000000 ≤ (2 : ℚ) ^ P) :
    FPCholeskyInvGap B MU D lo C_gap i P alpha where
  hi := inv.hi
  hdet := inv.hdet
  halpha_ge := inv.halpha_ge
  halpha_le := inv.halpha_le
  hC_ge := hC
  hP_big := hP
  hmu := inv.hmu
  hlov := fun a ha _ => inv.hlov a ha
  hlov_mu := fun a ha _ => inv.hlov_mu a ha
  hgap := fun hlo0 hloi => by
    have h1 := inv.hlov (lo - 1) (by omega)
    have hgs_eq : gsSqQ B (lo - 1 + 1) (by have := inv.hi; omega) = gsSqQ B lo (by have := inv.hi; omega) := by
      congr 1; omega
    rw [hgs_eq] at h1
    have hgs_nn := (bStar_props B inv.hdet lo (by have := inv.hi; omega)).2.1.le
    have ha_nn : (0 : ℚ) ≤ alpha := by linarith [inv.halpha_ge]
    calc gsSqQ B (lo - 1) (by have := inv.hi; omega)
        ≤ 1 * (alpha * gsSqQ B lo (by have := inv.hi; omega)) := by simpa using h1
      _ ≤ C_gap * (alpha * gsSqQ B lo (by have := inv.hi; omega)) :=
          mul_le_mul_of_nonneg_right hC (mul_nonneg ha_nn hgs_nn)
      _ = C_gap * alpha * gsSqQ B lo (by have := inv.hi; omega) := by ring
  hD_err := fun a ha => by
    have h1 := inv.hD_err a ha
    have hgf := gapFac_ge_one (lo := lo) (a := a) hC
    have hnn : 0 ≤ 100 * ((163 / 50 : ℚ) ^ a / (2 : ℚ) ^ P) * gsSqQ B a (by have := inv.hi; omega) :=
      mul_nonneg (by positivity) (bStar_props B inv.hdet a (by have := inv.hi; omega)).2.1.le
    calc |(D a : ℚ) / (2 : ℚ) ^ P - gsSqQ B a (by have := inv.hi; omega)|
        ≤ 1 * (100 * ((163 / 50 : ℚ) ^ a / (2 : ℚ) ^ P) * gsSqQ B a (by have := inv.hi; omega)) := by simpa using h1
      _ ≤ gapFac lo a C_gap * (100 * ((163 / 50 : ℚ) ^ a / (2 : ℚ) ^ P) * gsSqQ B a (by have := inv.hi; omega)) :=
          mul_le_mul_of_nonneg_right hgf hnn
      _ = _ := by ring
  hMU_err := fun a b ha hb => by
    have h1 := inv.hMU_err a b ha hb
    have hgf := gapFac_ge_one (lo := lo) (a := b) hC
    calc |(MU a b : ℚ) / (2 : ℚ) ^ P - gsMuQ B a b (by have := inv.hi; omega) (by have := inv.hi; omega)|
        ≤ 1 * (152 * ((163 / 50 : ℚ) ^ b / (2 : ℚ) ^ P)) := by simpa using h1
      _ ≤ gapFac lo b C_gap * (152 * ((163 / 50 : ℚ) ^ b / (2 : ℚ) ^ P)) :=
          mul_le_mul_of_nonneg_right hgf (by positivity)
      _ = _ := by ring

/-- Recover global `FPCholeskyInv` when `lo = 0` and `C_gap = 1`. -/
theorem FPCholeskyInvGap.toGlobal {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInvGap B MU D 0 1 i P alpha) :
    FPCholeskyInv B MU D i P alpha where
  hi := inv.hi
  hdet := inv.hdet
  halpha_ge := inv.halpha_ge
  halpha_le := inv.halpha_le
  hP_big := by simpa using inv.hP_big
  hmu := inv.hmu
  hlov := fun a ha => inv.hlov a ha (by omega)
  hlov_mu := fun a ha => inv.hlov_mu a ha (by omega)
  hD_err := fun a ha => by simpa using inv.hD_err a ha
  hMU_err := fun a b ha hb => by simpa using inv.hMU_err a b ha hb

/-- Exact ratio identity with gap multiplier:
`gapFac lo l C_gap * gsSqQ B l ≤ gapFac lo j C_gap * alpha^(j - l) * gsSqQ B j` for all `l ≤ j < i`. -/
theorem fp_gsSqQ_ratio_gap {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {lo i P : Nat} {C_gap alpha : ℚ} (inv : FPCholeskyInvGap B MU D lo C_gap i P alpha)
    {l j : Nat} (hlj : l ≤ j) (hj : j < i) :
    gapFac lo l C_gap * gsSqQ B l (lt_of_le_of_lt hlj (lt_of_lt_of_le hj inv.hi)) ≤
      gapFac lo j C_gap * alpha ^ (j - l) * gsSqQ B j (lt_of_lt_of_le hj inv.hi) := by
  have hik : i ≤ k := inv.hi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlj
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have ha_nn : (0 : ℚ) ≤ alpha ^ d := pow_nonneg (by linarith [inv.halpha_ge]) d
    have hgf_nn : 0 ≤ gapFac lo (l + d) C_gap := (gapFac_pos inv.hC_ge).le
    by_cases hcross : l + d + 1 = lo
    · have hlt : l + d < lo := by omega
      have hge : ¬ (l + (d + 1) < lo) := by omega
      have hgf1 : gapFac lo (l + d) C_gap = 1 := if_pos hlt
      have hgf2 : gapFac lo (l + (d + 1)) C_gap = C_gap := if_neg hge
      have hgap_step : gsSqQ B (l + d) (by omega) ≤ C_gap * alpha * gsSqQ B (l + (d + 1)) (by omega) := by
        have hg := inv.hgap (by omega) (by omega)
        have heq1 : gsSqQ B (lo - 1) (by omega) = gsSqQ B (l + d) (by omega) := by congr 1; omega
        have heq2 : gsSqQ B lo (by omega) = gsSqQ B (l + (d + 1)) (by omega) := by congr 1; omega
        rw [heq1, heq2] at hg
        exact hg
      rw [hgf1, one_mul] at h1
      rw [hgf2]
      calc gapFac lo l C_gap * gsSqQ B l (by omega)
          ≤ alpha ^ d * gsSqQ B (l + d) (by omega) := h1
        _ ≤ alpha ^ d * (C_gap * alpha * gsSqQ B (l + (d + 1)) (by omega)) :=
            mul_le_mul_of_nonneg_left hgap_step ha_nn
        _ = C_gap * alpha ^ (d + 1) * gsSqQ B (l + (d + 1)) (by omega) := by rw [pow_succ]; ring
    · have hgf_eq : gapFac lo (l + d) C_gap = gapFac lo (l + (d + 1)) C_gap := by
        unfold gapFac; by_cases hlt : l + d < lo
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
      have h2 := inv.hlov (l + d) (by omega) hcross
      have heq_idx : gsSqQ B (l + d + 1) (by omega) = gsSqQ B (l + (d + 1)) (by omega) := by congr 1
      rw [heq_idx] at h2
      rw [hgf_eq] at h1
      calc gapFac lo l C_gap * gsSqQ B l (by omega)
          ≤ gapFac lo (l + (d + 1)) C_gap * alpha ^ d * gsSqQ B (l + d) (by omega) := h1
        _ ≤ gapFac lo (l + (d + 1)) C_gap * alpha ^ d * (alpha * gsSqQ B (l + (d + 1)) (by omega)) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (gapFac_pos inv.hC_ge).le ha_nn)
        _ = gapFac lo (l + (d + 1)) C_gap * alpha ^ (d + 1) * gsSqQ B (l + (d + 1)) (by omega) := by
            rw [pow_succ]; ring

/-- Lower bound `1 ≤ gapFac lo j C_gap * alpha^j * gsSqQ B j` for any `j < i` under `FPCholeskyInvGap`. -/
theorem fp_gsSqQ_lower_gap {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {lo i P : Nat} {C_gap alpha : ℚ} (inv : FPCholeskyInvGap B MU D lo C_gap i P alpha)
    {j : Nat} (hj : j < i) :
    (1 : ℚ) ≤ gapFac lo j C_gap * alpha ^ j * gsSqQ B j (lt_of_lt_of_le hj inv.hi) := by
  have hik : i ≤ k := inv.hi
  have h0_ge1 : (1 : ℚ) ≤ gsSqQ B 0 (by omega) := by
    rw [gsSqQ_eq_bD_div B inv.hdet (by omega), bD_zero]
    have hpos : 0 < bD (gramMat B) 1 := bD_gram_pos B inv.hdet (by omega)
    have h1 : (1 : Int) ≤ bD (gramMat B) 1 := by omega
    simp only [Int.cast_one, div_one]; exact_mod_cast h1
  have hrat := fp_gsSqQ_ratio_gap inv (l := 0) (j := j) (Nat.zero_le j) hj
  rw [Nat.sub_zero] at hrat
  have hgf0 := gapFac_ge_one (lo := lo) (a := 0) inv.hC_ge
  have h1 : (1 : ℚ) ≤ gapFac lo 0 C_gap * gsSqQ B 0 (by omega) := by
    calc (1 : ℚ) = 1 * 1 := by ring
      _ ≤ gapFac lo 0 C_gap * gsSqQ B 0 (by omega) := mul_le_mul hgf0 h0_ge1 zero_le_one (by linarith)
  exact h1.trans hrat

/-- Gap-free ratio on any interval that does NOT cross `lo` (`j < lo` or `lo ≤ l`). -/
theorem fp_gsSqQ_ratio_no_cross {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {lo i P : Nat} {C_gap alpha : ℚ} (inv : FPCholeskyInvGap B MU D lo C_gap i P alpha)
    {l j : Nat} (hlj : l ≤ j) (hj : j < i) (hnc : j < lo ∨ lo ≤ l) :
    gsSqQ B l (lt_of_le_of_lt hlj (lt_of_lt_of_le hj inv.hi)) ≤
      alpha ^ (j - l) * gsSqQ B j (lt_of_lt_of_le hj inv.hi) := by
  have hrat := fp_gsSqQ_ratio_gap inv hlj hj
  have heq : gapFac lo l C_gap = gapFac lo j C_gap := by
    unfold gapFac; rcases hnc with h1 | h2
    · rw [if_pos (by omega), if_pos h1]
    · rw [if_neg (by omega), if_neg (by omega)]
  rw [heq, mul_assoc] at hrat
  exact le_of_mul_le_mul_left hrat (gapFac_pos inv.hC_ge)

/-- Positive diagonal guarantee under `FPCholeskyInvGap`. -/
theorem fp_D_pos_gap {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {lo i P : Nat} {C_gap alpha : ℚ} (inv : FPCholeskyInvGap B MU D lo C_gap i P alpha)
    {a : Nat} (ha : a < i) :
    (999 / 1000 : ℚ) * gsSqQ B a (lt_of_lt_of_le ha inv.hi) ≤ (D a : ℚ) / (2 : ℚ) ^ P ∧ 0 < D a := by
  have hik : i ≤ k := inv.hi
  have hgs_pos : 0 < gsSqQ B a (by omega) := (bStar_props B inv.hdet a (by omega)).2.1
  have hB : (163 / 50 : ℚ) ^ a ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hsmall : gapFac lo a C_gap * 100 * ((163 / 50 : ℚ) ^ a / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
    rw [mul_div_assoc', div_le_iff₀ hP_pos]
    have hgf := gapFac_le (lo := lo) (a := a) inv.hC_ge
    have hmul : gapFac lo a C_gap * (163 / 50 : ℚ) ^ a ≤ C_gap * (163 / 50 : ℚ) ^ k :=
      mul_le_mul hgf hB (by positivity) (by linarith [inv.hC_ge])
    linarith [inv.hP_big]
  have herr := (abs_le.mp (inv.hD_err a ha)).1
  have hlow : (999 / 1000 : ℚ) * gsSqQ B a (by omega) ≤ (D a : ℚ) / (2 : ℚ) ^ P := by nlinarith
  have hD_posQ : (0 : ℚ) < (D a : ℚ) / (2 : ℚ) ^ P := by nlinarith
  have hD_pos : (0 : ℚ) < (D a : ℚ) := (div_pos_iff_of_pos_right hP_pos).mp hD_posQ
  exact ⟨hlow, by exact_mod_cast hD_pos⟩

/-- Fixed-point Cholesky row error for a SIZE-REDUCED row `i` under `FPCholeskyInvGap`. -/
theorem fp_cholesky_reduced_err_gap {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {lo i P : Nat} {C_gap alpha : ℚ} (inv : FPCholeskyInvGap B MU D lo C_gap i P alpha)
    (hi : i < k)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 501 / 1000)
    (R_row MU_row : Nat → Int)
    (hR_def : ∀ j (hj : j ≤ i), R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ P -
      ∑ l ∈ Finset.range j, ((if j < i then MU j l else MU_row l) * R_row l) / ((2 : Int) ^ P))
    (hMU_def : ∀ j < i, MU_row j = (R_row j * (2 : Int) ^ P) / D j) :
    (∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        gapFac lo j C_gap * 100 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤
        gapFac lo j C_gap * 152 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P)) ∧
    (1 ≤ i → |(R_row i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤
      gapFac lo (i - 1) C_gap * (1 / alpha) * (100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P)) *
        gsSqQ B (i - 1) (by omega)) := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have halpha_pos : (0 : ℚ) < alpha := by linarith [inv.halpha_ge]
  have hC_nn : 0 ≤ C_gap := by linarith [inv.hC_ge]
  have hpref : ∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        gapFac lo j C_gap * 100 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤
        gapFac lo j C_gap * 152 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hgs_j : 0 < gsSqQ B j (by omega) := (bStar_props B inv.hdet j (by omega)).2.1
      have hgf_j_pos := gapFac_pos (lo := lo) (a := j) inv.hC_ge
      have hR_err : |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
          gapFac lo j C_gap * 100 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
        by_cases hj0 : j = 0
        · subst hj0
          have h0 : R_row 0 = gramMat B ⟨i, hi⟩ ⟨0, by omega⟩ * (2 : Int) ^ P := by
            simpa using hR_def 0 (Nat.zero_le i)
          have hch := gsR_eq_cholesky B hi (by omega : 0 < k)
          simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch
          rw [h0, hch]; push_cast; rw [mul_div_cancel_right₀ _ hP_pos.ne', sub_self, abs_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg hgf_j_pos.le (by norm_num)) (by positivity)) hgs_j.le
        · have hj1 : 1 ≤ j := by omega
          have hR_j : (R_row j : ℚ) / (2 : ℚ) ^ P = (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) -
              ∑ l : Fin j, ((((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
            rw [hR_def j (by omega)]; push_cast
            rw [sub_div, mul_div_cancel_right₀ _ hP_pos.ne', Finset.sum_div,
              Fin.sum_univ_eq_sum_range (fun l => (((MU j l * R_row l) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) j]
            congr 1; refine Finset.sum_congr rfl fun l _ => by simp [hj]
          have hch := gsR_eq_cholesky B hi (by omega : j < k)
          have hsub : (R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega) =
              ∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) -
                (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
            rw [hR_j, hch, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
          rw [hsub]
          have hsum_le : |∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) -
                (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P)| ≤
              ∑ l : Fin j, gapFac lo j C_gap * (((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) /
                (2 : ℚ) ^ P * gsSqQ B j (by omega)) := by
            calc _ ≤ ∑ l : Fin j, |gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) -
                  (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P| :=
                Finset.abs_sum_le_sum_abs _ _
              _ ≤ _ := Finset.sum_le_sum fun l _ => by
                have hlj : l.val < j := l.isLt
                rw [abs_sub_comm]
                have hpt := fp_prod_term_err (MU j l.val) (R_row l.val)
                  (gsMuQ B j l.val (by omega) (by omega)) (gsR B i l.val hi (by omega)) P
                have hM_err := inv.hMU_err j l.val hj hlj
                have hM_abs : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
                  have hmu_jl := inv.hmu j l.val hj hlj
                  have hB : (163 / 50 : ℚ) ^ l.val ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
                  have hgf := gapFac_le (lo := lo) (a := l.val) inv.hC_ge
                  have hsm : gapFac lo l.val C_gap * 152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
                    rw [mul_div_assoc', div_le_iff₀ hP_pos]
                    have hmul := mul_le_mul hgf hB (by positivity) hC_nn
                    linarith [inv.hP_big]
                  have htri : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤
                      |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| +
                      |gsMuQ B j l.val (by omega) (by omega)| := by
                    have h := abs_add_le ((MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega))
                      (gsMuQ B j l.val (by omega) (by omega))
                    rwa [sub_add_cancel] at h
                  linarith
                have hr_abs : |gsR B i l.val hi (by omega)| ≤ (501 / 1000 : ℚ) * gsSqQ B l.val (by omega) := by
                  rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) (by omega), abs_mul,
                    abs_of_pos (bStar_props B inv.hdet l.val (by omega)).2.1]
                  exact mul_le_mul_of_nonneg_right (hmu_i l.val (by omega)) (bStar_props B inv.hdet l.val (by omega)).2.1.le
                have hRl := (ih l.val hlj (by omega)).1
                have hrat := fp_gsSqQ_ratio_gap inv hlj.le hj
                have hlow := fp_gsSqQ_lower_gap inv hj
                have ht1 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| *
                    |gsR B i l.val hi (by omega)| ≤
                    (gapFac lo l.val C_gap * 152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) :=
                  mul_le_mul hM_err hr_abs (abs_nonneg _) (mul_nonneg (mul_nonneg (gapFac_pos inv.hC_ge).le (by norm_num)) (by positivity))
                have ht2 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| *
                    |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsR B i l.val hi (by omega)| ≤
                    (502 / 1000 : ℚ) * (gapFac lo l.val C_gap * 100 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) :=
                  mul_le_mul hM_abs hRl (abs_nonneg _) (by positivity)
                have ht12 : (gapFac lo l.val C_gap * 152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
                    (502 / 1000 : ℚ) * (gapFac lo l.val C_gap * 100 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) ≤
                    gapFac lo j C_gap * (((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (j - l.val)) / (2 : ℚ) ^ P * gsSqQ B j (by omega)) := by
                  have heq : (gapFac lo l.val C_gap * 152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
                      (502 / 1000 : ℚ) * (gapFac lo l.val C_gap * 100 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) =
                      ((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) * (gapFac lo l.val C_gap * gsSqQ B l.val (by omega)) := by ring
                  rw [heq]
                  calc _ ≤ ((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) *
                        (gapFac lo j C_gap * alpha ^ (j - l.val) * gsSqQ B j (by omega)) :=
                        mul_le_mul_of_nonneg_left hrat (by positivity)
                    _ = _ := by ring
                have ht3 : 1 / (2 : ℚ) ^ P ≤ gapFac lo j C_gap * ((alpha ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega)) := by
                  calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
                    _ ≤ (1 / (2 : ℚ) ^ P) * (gapFac lo j C_gap * alpha ^ j * gsSqQ B j (by omega)) :=
                        mul_le_mul_of_nonneg_left hlow (by positivity)
                    _ = _ := by ring
                have hcomb : gapFac lo j C_gap * (((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (j - l.val)) / (2 : ℚ) ^ P * gsSqQ B j (by omega)) +
                    gapFac lo j C_gap * ((alpha ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega)) =
                    gapFac lo j C_gap * (((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) /
                      (2 : ℚ) ^ P * gsSqQ B j (by omega)) := by ring
                calc _ ≤ _ := hpt
                  _ ≤ _ := by linarith [ht1, ht2, ht12, ht3, hcomb]
          have hgeom := fp_geom_sum_le (by linarith [inv.halpha_ge]) inv.halpha_le j hj1
          have hfact : ∑ l : Fin j, gapFac lo j C_gap * (((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) /
                (2 : ℚ) ^ P * gsSqQ B j (by omega)) =
              gapFac lo j C_gap * (((∑ l ∈ Finset.range j, (15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l * alpha ^ (j - l)) +
                (j : ℚ) * alpha ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega)) := by
            rw [← Finset.mul_sum]; congr 1
            rw [Fin.sum_univ_eq_sum_range (fun l => ((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l * alpha ^ (j - l) + alpha ^ j) /
              (2 : ℚ) ^ P * gsSqQ B j (by omega)) j]
            rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
          rw [hfact] at hsum_le
          calc _ ≤ gapFac lo j C_gap * (((∑ l ∈ Finset.range j, (15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l * alpha ^ (j - l)) +
                (j : ℚ) * alpha ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega)) := hsum_le
            _ ≤ gapFac lo j C_gap * ((100 * (163 / 50 : ℚ) ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr hgeom) hgs_j.le) hgf_j_pos.le
            _ = gapFac lo j C_gap * 100 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by ring
      refine ⟨hR_err, ?_⟩
      have hD_pos := (fp_D_pos_gap inv hj).1
      have hM_le : |gsR B i j hi (by omega) / gsSqQ B j (by omega)| ≤ 501 / 1000 := by
        rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hj, mul_div_cancel_right₀ _ hgs_j.ne']; exact hmu_i j hj
      have hq := fp_quot_err hgs_j hD_pos hR_err (inv.hD_err j hj) hM_le
      rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hj, mul_div_cancel_right₀ _ hgs_j.ne'] at hq
      rw [hMU_def j hj]
      have hBge1 : (1 : ℚ) ≤ gapFac lo j C_gap * (163 / 50 : ℚ) ^ j := by
        calc (1 : ℚ) = 1 * 1 := by ring
          _ ≤ gapFac lo j C_gap * (163 / 50 : ℚ) ^ j := mul_le_mul (gapFac_ge_one inv.hC_ge) (one_le_pow₀ (by norm_num)) zero_le_one hgf_j_pos.le
      have h1P : 1 / (2 : ℚ) ^ P ≤ gapFac lo j C_gap * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) := by
        rw [mul_div_assoc']; exact (div_le_div_iff_of_pos_right hP_pos).mpr hBge1
      have hBP : 0 ≤ gapFac lo j C_gap * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) := mul_nonneg hgf_j_pos.le (by positivity)
      have heq1 : gapFac lo j C_gap * 100 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) =
          100 * (gapFac lo j C_gap * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P)) := by ring
      have heq2 : gapFac lo j C_gap * 152 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) =
          152 * (gapFac lo j C_gap * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P)) := by ring
      rw [heq1] at hq; rw [heq2]; linarith
  refine ⟨hpref, ?_⟩
  intro hi1
  have hgs_im1 : 0 < gsSqQ B (i - 1) (by omega) := (bStar_props B inv.hdet (i - 1) (by omega)).2.1
  have hgf_im1_pos := gapFac_pos (lo := lo) (a := i - 1) inv.hC_ge
  have hR_i : (R_row i : ℚ) / (2 : ℚ) ^ P = (gramMat B ⟨i, hi⟩ ⟨i, hi⟩ : ℚ) -
      ∑ l : Fin i, ((((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
    rw [hR_def i le_rfl]; push_cast
    rw [sub_div, mul_div_cancel_right₀ _ hP_pos.ne', Finset.sum_div,
      Fin.sum_univ_eq_sum_range (fun l => (((MU_row l * R_row l) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) i]
    congr 1; refine Finset.sum_congr rfl fun l _ => by simp
  have hch : gsSqQ B i hi = (gramMat B ⟨i, hi⟩ ⟨i, hi⟩ : ℚ) -
      ∑ l : Fin i, gsMuQ B i l.val hi (by omega) * gsR B i l.val hi (by omega) := by
    rw [← gsR_self B inv.hdet hi]; exact gsR_eq_cholesky B hi hi
  have hsub : (R_row i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi =
      ∑ l : Fin i, (gsMuQ B i l.val hi (by omega) * gsR B i l.val hi (by omega) -
        (((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
    rw [hR_i, hch, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  rw [hsub]
  have hsum_le : |∑ l : Fin i, (gsMuQ B i l.val hi (by omega) * gsR B i l.val hi (by omega) -
        (((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P)| ≤
      ∑ l : Fin i, gapFac lo (i - 1) C_gap * (1 / alpha) *
        (((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) /
          (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) := by
    calc _ ≤ ∑ l : Fin i, |gsMuQ B i l.val hi (by omega) * gsR B i l.val hi (by omega) -
          (((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun l _ => by
        have hli : l.val < i := l.isLt
        rw [abs_sub_comm]
        have hpt := fp_prod_term_err (MU_row l.val) (R_row l.val)
          (gsMuQ B i l.val hi (by omega)) (gsR B i l.val hi (by omega)) P
        have hM_err := (hpref l.val hli).2
        have hM_abs : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
          have hmu_il := hmu_i l.val hli
          have hB : (163 / 50 : ℚ) ^ l.val ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          have hgf := gapFac_le (lo := lo) (a := l.val) inv.hC_ge
          have hsm : gapFac lo l.val C_gap * 152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
            rw [mul_div_assoc', div_le_iff₀ hP_pos]
            have hmul := mul_le_mul hgf hB (by positivity) hC_nn
            linarith [inv.hP_big]
          have htri : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P| ≤
              |(MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega)| +
              |gsMuQ B i l.val hi (by omega)| := by
            have h := abs_add_le ((MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega))
              (gsMuQ B i l.val hi (by omega))
            rwa [sub_add_cancel] at h
          linarith
        have hr_abs : |gsR B i l.val hi (by omega)| ≤ (501 / 1000 : ℚ) * gsSqQ B l.val (by omega) := by
          rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hli, abs_mul,
            abs_of_pos (bStar_props B inv.hdet l.val (by omega)).2.1]
          exact mul_le_mul_of_nonneg_right (hmu_i l.val hli) (bStar_props B inv.hdet l.val (by omega)).2.1.le
        have hRl := (hpref l.val hli).1
        have hrat0 := fp_gsSqQ_ratio_gap inv (show l.val ≤ i - 1 by omega) (by omega : i - 1 < i)
        have hrat : gapFac lo l.val C_gap * gsSqQ B l.val (by omega) ≤
            gapFac lo (i - 1) C_gap * (1 / alpha) * alpha ^ (i - l.val) * gsSqQ B (i - 1) (by omega) := by
          have ha_eq : alpha ^ (i - 1 - l.val) = (1 / alpha) * alpha ^ (i - l.val) := by
            rw [show i - l.val = (i - 1 - l.val) + 1 by omega, pow_succ]; field_simp [halpha_pos.ne']
          rw [ha_eq] at hrat0; linarith only [hrat0]
        have hlow0 := fp_gsSqQ_lower_gap inv (by omega : i - 1 < i)
        have hlow : (1 : ℚ) ≤ gapFac lo (i - 1) C_gap * (1 / alpha) * alpha ^ i * gsSqQ B (i - 1) (by omega) := by
          have ha_eq : alpha ^ (i - 1) = (1 / alpha) * alpha ^ i := by
            conv_rhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
            field_simp [halpha_pos.ne']
          rw [ha_eq] at hlow0; linarith only [hlow0]
        have ht1 : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega)| * |gsR B i l.val hi (by omega)| ≤
            (gapFac lo l.val C_gap * 152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) :=
          mul_le_mul hM_err hr_abs (abs_nonneg _) (mul_nonneg (mul_nonneg (gapFac_pos inv.hC_ge).le (by norm_num)) (by positivity))
        have ht2 : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P| * |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsR B i l.val hi (by omega)| ≤
            (502 / 1000 : ℚ) * (gapFac lo l.val C_gap * 100 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) :=
          mul_le_mul hM_abs hRl (abs_nonneg _) (by positivity)
        have ht12 : (gapFac lo l.val C_gap * 152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
            (502 / 1000 : ℚ) * (gapFac lo l.val C_gap * 100 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) ≤
            gapFac lo (i - 1) C_gap * (1 / alpha) *
              (((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (i - l.val)) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) := by
          have heq : (gapFac lo l.val C_gap * 152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
              (502 / 1000 : ℚ) * (gapFac lo l.val C_gap * 100 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) =
              ((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) * (gapFac lo l.val C_gap * gsSqQ B l.val (by omega)) := by ring
          rw [heq]
          calc _ ≤ ((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) *
                (gapFac lo (i - 1) C_gap * (1 / alpha) * alpha ^ (i - l.val) * gsSqQ B (i - 1) (by omega)) :=
                mul_le_mul_of_nonneg_left hrat (by positivity)
            _ = _ := by ring
        have ht3 : 1 / (2 : ℚ) ^ P ≤ gapFac lo (i - 1) C_gap * (1 / alpha) * ((alpha ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega)) := by
          calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
            _ ≤ (1 / (2 : ℚ) ^ P) * (gapFac lo (i - 1) C_gap * (1 / alpha) * alpha ^ i * gsSqQ B (i - 1) (by omega)) :=
                mul_le_mul_of_nonneg_left hlow (by positivity)
            _ = _ := by ring
        have hcomb : gapFac lo (i - 1) C_gap * (1 / alpha) * (((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (i - l.val)) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) +
            gapFac lo (i - 1) C_gap * (1 / alpha) * ((alpha ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega)) =
            gapFac lo (i - 1) C_gap * (1 / alpha) * (((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) /
              (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) := by ring
        calc _ ≤ _ := hpt
          _ ≤ _ := by linarith [ht1, ht2, ht12, ht3, hcomb]
  have hgeom := fp_geom_sum_le (by linarith [inv.halpha_ge]) inv.halpha_le i hi1
  have hfact : ∑ l : Fin i, gapFac lo (i - 1) C_gap * (1 / alpha) *
        (((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) /
          (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) =
      gapFac lo (i - 1) C_gap * (1 / alpha) * (((∑ l ∈ Finset.range i, (15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l * alpha ^ (i - l)) +
        (i : ℚ) * alpha ^ i) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) := by
    rw [← Finset.mul_sum]; congr 1
    rw [Fin.sum_univ_eq_sum_range (fun l => ((15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l * alpha ^ (i - l) + alpha ^ i) /
      (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) i]
    rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [hfact] at hsum_le
  calc _ ≤ gapFac lo (i - 1) C_gap * (1 / alpha) * (((∑ l ∈ Finset.range i, (15794 / 125 : ℚ) * (163 / 50 : ℚ) ^ l * alpha ^ (i - l)) +
        (i : ℚ) * alpha ^ i) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) := hsum_le
    _ ≤ gapFac lo (i - 1) C_gap * (1 / alpha) * ((100 * (163 / 50 : ℚ) ^ i) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr hgeom) hgs_im1.le)
          (mul_nonneg hgf_im1_pos.le (by positivity))
    _ = gapFac lo (i - 1) C_gap * (1 / alpha) * (100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P)) * gsSqQ B (i - 1) (by omega) := by ring

/-- Exact diagonal error at the skipped Lovász boundary `i = lo` (`1 ≤ lo`):
`gsSqQ B (lo - 1) ≤ C_gap * alpha * gsSqQ B lo` converts the `(1/alpha) * gsSqQ (lo - 1)` error
directly into `gapFac lo lo C_gap * 100 * ((163/50)^lo / 2^P) * gsSqQ B lo` with zero loss! -/
theorem fp_diag_err_at_gap {k : Nat} {B : Fin k → Fin k → Int} {lo P : Nat} {C_gap alpha : ℚ}
    {R_lo : Int} (hlo1 : 1 ≤ lo) (hlok : lo < k) (halpha_pos : 0 < alpha)
    (hRi_err : |(R_lo : ℚ) / (2 : ℚ) ^ P - gsSqQ B lo hlok| ≤
      gapFac lo (lo - 1) C_gap * (1 / alpha) * (100 * ((163 / 50 : ℚ) ^ lo / (2 : ℚ) ^ P)) *
        gsSqQ B (lo - 1) (by omega))
    (hgap_lo : gsSqQ B (lo - 1) (by omega) ≤ C_gap * alpha * gsSqQ B lo hlok) :
    |(R_lo : ℚ) / (2 : ℚ) ^ P - gsSqQ B lo hlok| ≤
      gapFac lo lo C_gap * 100 * ((163 / 50 : ℚ) ^ lo / (2 : ℚ) ^ P) * gsSqQ B lo hlok := by
  have hg1 : gapFac lo (lo - 1) C_gap = 1 := if_pos (by omega)
  have hg2 : gapFac lo lo C_gap = C_gap := if_neg (by omega)
  rw [hg1, one_mul] at hRi_err
  rw [hg2]
  calc |(R_lo : ℚ) / (2 : ℚ) ^ P - gsSqQ B lo hlok|
      ≤ (1 / alpha) * (100 * ((163 / 50 : ℚ) ^ lo / (2 : ℚ) ^ P)) * gsSqQ B (lo - 1) (by omega) := hRi_err
    _ ≤ (1 / alpha) * (100 * ((163 / 50 : ℚ) ^ lo / (2 : ℚ) ^ P)) * (C_gap * alpha * gsSqQ B lo hlok) :=
        mul_le_mul_of_nonneg_left hgap_lo (by positivity)
    _ = C_gap * 100 * ((163 / 50 : ℚ) ^ lo / (2 : ℚ) ^ P) * gsSqQ B lo hlok := by
        field_simp [halpha_pos.ne']

/-- Soundness of the fixed-point Lovász test under `FPCholeskyInvGap` at any non-boundary index `i ≠ lo`. -/
theorem fp_lovasz_sound_gap {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {lo i P : Nat} {C_gap alpha : ℚ} (inv : FPCholeskyInvGap B MU D lo C_gap i P alpha)
    (hi1 : 1 ≤ i) (hi : i < k) (hne_lo : i ≠ lo)
    {delta_num delta_den : Nat} (hden : 0 < delta_den) (hnum_le : delta_num ≤ delta_den)
    (halpha_def : 1 / alpha + (501 / 1000 : ℚ) ^ 2 ≤ (delta_num : ℚ) / (delta_den : ℚ) - 1 / 100000)
    (hmu_im1 : |gsMuQ B i (i - 1) hi (by omega)| ≤ 501 / 1000)
    (R_i MU_im1 : Int)
    (hMU_err : |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤
      gapFac lo (i - 1) C_gap * 152 * ((163 / 50 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P))
    (hRi_err : |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤
      gapFac lo (i - 1) C_gap * (1 / alpha) * (100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P)) *
        gsSqQ B (i - 1) (by omega)) :
    let t1 : Int := (MU_im1 * MU_im1) / ((2 : Int) ^ P)
    let mu2_d : Int := (t1 * D (i - 1)) / ((2 : Int) ^ P)
    ((delta_den : Int) * (R_i + mu2_d) < (delta_num : Int) * D (i - 1) →
      gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
        ((delta_num : ℚ) / (delta_den : ℚ) + 1 / 100000) * gsSqQ B (i - 1) (by omega)) ∧
    ((delta_num : Int) * D (i - 1) ≤ (delta_den : Int) * (R_i + mu2_d) →
      gsSqQ B (i - 1) (by omega) ≤ alpha * gsSqQ B i hi ∧
      (1 / alpha + (501 / 1000 : ℚ) ^ 2) * gsSqQ B (i - 1) (by omega) ≤
        gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) ∧
      |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤
        gapFac lo i C_gap * 100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B i hi) := by
  intro t1 mu2_d
  have ht1_def : t1 = (MU_im1 * MU_im1) / ((2 : Int) ^ P) := rfl
  have hmu2d_def : mu2_d = (t1 * D (i - 1)) / ((2 : Int) ^ P) := rfl
  clear_value t1 mu2_d
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have halpha_pos : (0 : ℚ) < alpha := by linarith [inv.halpha_ge]
  have hdenQ : (0 : ℚ) < (delta_den : ℚ) := by exact_mod_cast hden
  have hgs_im1 : 0 < gsSqQ B (i - 1) (by omega) := (bStar_props B inv.hdet (i - 1) (by omega)).2.1
  have hgf_eq : gapFac lo (i - 1) C_gap = gapFac lo i C_gap := by
    unfold gapFac; by_cases hlt : i - 1 < lo
    · rw [if_pos hlt, if_pos (by omega)]
    · rw [if_neg hlt, if_neg (by omega)]
  have hgf_pos := gapFac_pos (lo := lo) (a := i - 1) inv.hC_ge
  have hgf_le := gapFac_le (lo := lo) (a := i - 1) inv.hC_ge
  have hD_err := inv.hD_err (i - 1) (by omega)
  have hBi : (163 / 50 : ℚ) ^ i ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hBim1 : (163 / 50 : ℚ) ^ (i - 1) ≤ (163 / 50 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
  have heps : gapFac lo (i - 1) C_gap * 100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P) ≤ 1 / 1000000 := by
    rw [mul_div_assoc', div_le_iff₀ hP_pos]
    have hmul := mul_le_mul hgf_le hBi (by positivity) (by linarith [inv.hC_ge])
    linarith [inv.hP_big]
  have h1P : 1 / (2 : ℚ) ^ P ≤ 1 / 1000000 := by
    have h1 : (1 : ℚ) ≤ gapFac lo (i - 1) C_gap * 100 * (163 / 50 : ℚ) ^ i := by
      have hg1 := gapFac_ge_one (lo := lo) (a := i - 1) inv.hC_ge
      have hb1 : (1 : ℚ) ≤ (163 / 50 : ℚ) ^ i := one_le_pow₀ (by norm_num)
      nlinarith
    have hdiv : 1 / (2 : ℚ) ^ P ≤ (gapFac lo (i - 1) C_gap * 100 * (163 / 50 : ℚ) ^ i) / (2 : ℚ) ^ P :=
      (div_le_div_iff_of_pos_right hP_pos).mpr h1
    linarith [show (gapFac lo (i - 1) C_gap * 100 * (163 / 50 : ℚ) ^ i) / (2 : ℚ) ^ P =
      gapFac lo (i - 1) C_gap * 100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P) by ring]
  have hlow_im1 := fp_gsSqQ_lower_gap inv (by omega : i - 1 < i)
  have ha_pow : alpha ^ (i - 1) ≤ (163 / 50 : ℚ) ^ i :=
    (pow_le_pow_left₀ (by linarith [inv.halpha_ge]) (by linarith [inv.halpha_le] : alpha ≤ 163 / 50) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1_le_d : 1 / (2 : ℚ) ^ P ≤ (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
      _ ≤ (1 / (2 : ℚ) ^ P) * (gapFac lo (i - 1) C_gap * alpha ^ (i - 1) * gsSqQ B (i - 1) (by omega)) :=
          mul_le_mul_of_nonneg_left hlow_im1 (by positivity)
      _ = (gapFac lo (i - 1) C_gap * alpha ^ (i - 1) / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) := by ring
      _ ≤ (gapFac lo (i - 1) C_gap * (163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) :=
          mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr
            (mul_le_mul_of_nonneg_left ha_pow hgf_pos.le)) hgs_im1.le
      _ ≤ (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
          have : gapFac lo (i - 1) C_gap * (163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P ≤ 1 / 1000000 := by
            have hnn : (0 : ℚ) ≤ gapFac lo (i - 1) C_gap * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P) :=
              mul_nonneg hgf_pos.le (by positivity)
            have heq : gapFac lo (i - 1) C_gap * (163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P =
                gapFac lo (i - 1) C_gap * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P) := by ring
            rw [heq]; linarith [heps]
          exact mul_le_mul_of_nonneg_right this hgs_im1.le
  have hMU_sm : |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤ 4 / 1000000 := by
    have : gapFac lo (i - 1) C_gap * 152 * ((163 / 50 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P) ≤ 4 / 1000000 := by
      have h1 : (163 / 50 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P ≤ (163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P :=
        (div_le_div_iff_of_pos_right hP_pos).mpr hBim1
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hgf_pos.le (by norm_num : (0 : ℚ) ≤ 152))
      linarith [heps]
    linarith [hMU_err]
  have hmu_abs : |(MU_im1 : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
    have htri : |(MU_im1 : ℚ) / (2 : ℚ) ^ P| ≤
        |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| +
        |gsMuQ B i (i - 1) hi (by omega)| := by
      have h := abs_add_le ((MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega))
        (gsMuQ B i (i - 1) hi (by omega))
      rwa [sub_add_cancel] at h
    linarith
  have ht1_err : |(t1 : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2| ≤ 6 / 1000000 := by
    have hp := fp_prod_term_err MU_im1 MU_im1 (gsMuQ B i (i - 1) hi (by omega)) (gsMuQ B i (i - 1) hi (by omega)) P
    dsimp only at hp; rw [← ht1_def, ← sq] at hp
    have h1 := mul_le_mul hMU_sm hmu_im1 (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul hmu_abs hMU_sm (abs_nonneg _) (by positivity)
    linarith [hp, h1, h2, h1P]
  have ht1_abs : |(t1 : ℚ) / (2 : ℚ) ^ P| ≤ 3 / 10 := by
    have hsq : |(gsMuQ B i (i - 1) hi (by omega)) ^ 2| ≤ (501 / 1000 : ℚ) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hmu_im1 2
    have htri : |(t1 : ℚ) / (2 : ℚ) ^ P| ≤
        |(t1 : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2| +
        |(gsMuQ B i (i - 1) hi (by omega)) ^ 2| := by
      have h := abs_add_le ((t1 : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2)
        ((gsMuQ B i (i - 1) hi (by omega)) ^ 2)
      rwa [sub_add_cancel] at h
    linarith
  have hD_sm : |(D (i - 1) : ℚ) / (2 : ℚ) ^ P - gsSqQ B (i - 1) (by omega)| ≤
      (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    have : gapFac lo (i - 1) C_gap * 100 * ((163 / 50 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P) ≤ 1 / 1000000 := by
      have h1 : (163 / 50 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P ≤ (163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P :=
        (div_le_div_iff_of_pos_right hP_pos).mpr hBim1
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hgf_pos.le (by norm_num : (0 : ℚ) ≤ 100))
      linarith [heps]
    exact hD_err.trans (mul_le_mul_of_nonneg_right this hgs_im1.le)
  have hmu2d_err : |(mu2_d : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega)| ≤
      (8 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    have hp := fp_prod_term_err t1 (D (i - 1)) ((gsMuQ B i (i - 1) hi (by omega)) ^ 2) (gsSqQ B (i - 1) (by omega)) P
    dsimp only at hp; rw [← hmu2d_def, abs_of_pos hgs_im1] at hp
    have h1 := mul_le_mul_of_nonneg_right ht1_err hgs_im1.le
    have h2 := mul_le_mul ht1_abs hD_sm (abs_nonneg _) (by positivity)
    linarith [hp, h1, h2, h1_le_d]
  have hRi_sm : |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤ (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    have h1a : 1 / alpha ≤ 1 := (div_le_one halpha_pos).mpr inv.halpha_ge
    have hprod : gapFac lo (i - 1) C_gap * (1 / alpha) * (100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P)) ≤ 1 / 1000000 := by
      have heq : gapFac lo (i - 1) C_gap * (1 / alpha) * (100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P)) =
          (1 / alpha) * (gapFac lo (i - 1) C_gap * 100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P)) := by ring
      rw [heq]
      calc _ ≤ 1 * (1 / 1000000 : ℚ) := mul_le_mul h1a heps (mul_nonneg (mul_nonneg hgf_pos.le (by norm_num)) (by positivity)) (by norm_num)
        _ = 1 / 1000000 := one_mul _
    exact hRi_err.trans (mul_le_mul_of_nonneg_right hprod hgs_im1.le)
  have hdel_le : (delta_num : ℚ) / (delta_den : ℚ) ≤ 1 := (div_le_one hdenQ).mpr (by exact_mod_cast hnum_le)
  have hpos_del : (0 : ℚ) ≤ (delta_num : ℚ) / (delta_den : ℚ) := by
    have : (0 : ℚ) < 1 / alpha := by positivity
    linarith [halpha_def]
  have h1 := abs_le.mp hRi_sm; have h2 := abs_le.mp hmu2d_err; have h3 := abs_le.mp hD_sm
  constructor
  · intro hlt
    have hltQ : ((R_i : ℚ) / (2 : ℚ) ^ P) + ((mu2_d : ℚ) / (2 : ℚ) ^ P) <
        ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by
      have hz : (delta_den : ℚ) * ((R_i : ℚ) + (mu2_d : ℚ)) < (delta_num : ℚ) * (D (i - 1) : ℚ) := by exact_mod_cast hlt
      have hz3 := (div_lt_div_iff_of_pos_right hdenQ).mpr ((div_lt_div_iff_of_pos_right hP_pos).mpr hz)
      have hL : (delta_den : ℚ) * ((R_i : ℚ) + (mu2_d : ℚ)) / (2 : ℚ) ^ P / (delta_den : ℚ) =
          (R_i : ℚ) / (2 : ℚ) ^ P + (mu2_d : ℚ) / (2 : ℚ) ^ P := by field_simp [hdenQ.ne', hP_pos.ne']
      have hR : (delta_num : ℚ) * (D (i - 1) : ℚ) / (2 : ℚ) ^ P / (delta_den : ℚ) =
          ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by ring
      linarith
    have hD_ub : ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) ≤
        ((delta_num : ℚ) / (delta_den : ℚ)) * gsSqQ B (i - 1) (by omega) + (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
      have hm := mul_le_mul_of_nonneg_left (show (D (i - 1) : ℚ) / (2 : ℚ) ^ P ≤
        gsSqQ B (i - 1) (by omega) + (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) by linarith [h3.2]) hpos_del
      have hm2 := mul_le_mul_of_nonneg_right hdel_le (show (0 : ℚ) ≤ (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) by positivity)
      linarith
    linarith
  · intro hge
    have hgeQ : ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) ≤
        ((R_i : ℚ) / (2 : ℚ) ^ P) + ((mu2_d : ℚ) / (2 : ℚ) ^ P) := by
      have hz : (delta_num : ℚ) * (D (i - 1) : ℚ) ≤ (delta_den : ℚ) * ((R_i : ℚ) + (mu2_d : ℚ)) := by exact_mod_cast hge
      have hz3 := (div_le_div_iff_of_pos_right hdenQ).mpr ((div_le_div_iff_of_pos_right hP_pos).mpr hz)
      have hL : (delta_num : ℚ) * (D (i - 1) : ℚ) / (2 : ℚ) ^ P / (delta_den : ℚ) =
          ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by ring
      have hR : (delta_den : ℚ) * ((R_i : ℚ) + (mu2_d : ℚ)) / (2 : ℚ) ^ P / (delta_den : ℚ) =
          (R_i : ℚ) / (2 : ℚ) ^ P + (mu2_d : ℚ) / (2 : ℚ) ^ P := by field_simp [hdenQ.ne', hP_pos.ne']
      linarith
    have hD_lb : ((delta_num : ℚ) / (delta_den : ℚ)) * gsSqQ B (i - 1) (by omega) -
        (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) ≤
        ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by
      have hm := mul_le_mul_of_nonneg_left (show gsSqQ B (i - 1) (by omega) -
        (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) ≤ (D (i - 1) : ℚ) / (2 : ℚ) ^ P by linarith [h3.1]) hpos_del
      have hm2 := mul_le_mul_of_nonneg_right hdel_le (show (0 : ℚ) ≤ (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) by positivity)
      linarith
    have hlov_exact : ((delta_num : ℚ) / (delta_den : ℚ) - 1 / 100000) * gsSqQ B (i - 1) (by omega) ≤
        gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) := by linarith
    have hmu_sq : (gsMuQ B i (i - 1) hi (by omega)) ^ 2 ≤ (501 / 1000 : ℚ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hmu_im1 2
    have hmu_sq_d := mul_le_mul_of_nonneg_right hmu_sq hgs_im1.le
    have halp_d := mul_le_mul_of_nonneg_right halpha_def hgs_im1.le
    have hratio : (1 / alpha) * gsSqQ B (i - 1) (by omega) ≤ gsSqQ B i hi := by linarith
    have hlov_out : gsSqQ B (i - 1) (by omega) ≤ alpha * gsSqQ B i hi := by
      have h := mul_le_mul_of_nonneg_left hratio halpha_pos.le
      rw [← mul_assoc, mul_one_div_cancel halpha_pos.ne', one_mul] at h; exact h
    have hlov_mu_out : (1 / alpha + (501 / 1000 : ℚ) ^ 2) * gsSqQ B (i - 1) (by omega) ≤
        gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) := by linarith
    refine ⟨hlov_out, hlov_mu_out, ?_⟩
    rw [← hgf_eq]
    calc |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi|
        ≤ gapFac lo (i - 1) C_gap * (1 / alpha) * (100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P)) * gsSqQ B (i - 1) (by omega) := hRi_err
      _ ≤ gapFac lo (i - 1) C_gap * (1 / alpha) * (100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P)) * (alpha * gsSqQ B i hi) :=
          mul_le_mul_of_nonneg_left hlov_out (mul_nonneg (mul_nonneg hgf_pos.le (by positivity)) (by positivity))
      _ = gapFac lo (i - 1) C_gap * 100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B i hi := by
          field_simp [halpha_pos.ne']

/-- Pure-`ℚ` Cauchy-Schwarz bound under `FPCholeskyInvGap` with `C_gap ≤ S_gap ^ 2`. -/
theorem fp_gsR_abs_le_gap {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {lo i P : Nat} {C_gap S_gap alpha : ℚ} (inv : FPCholeskyInvGap B MU D lo C_gap i P alpha)
    (hi : i < k) (hSg : 1 ≤ S_gap) (hCS : C_gap ≤ S_gap ^ 2)
    {S1 : ℚ} (hS1 : 1 ≤ S1) (hrow : rowSqQ B i hi ≤ S1 ^ 2)
    {l : Nat} (hl : l < i) :
    |gsR B i l hi (by omega)| ≤ (S_gap * S1) * (6 / 5 : ℚ) ^ l * gsSqQ B l (by omega) ∧
    |gsMuQ B i l hi (by omega)| ≤ (S_gap * S1) * (6 / 5 : ℚ) ^ l := by
  have hik : i ≤ k := inv.hi
  have hgs_l : 0 < gsSqQ B l (by omega) := (bStar_props B inv.hdet l (by omega)).2.1
  have hcs := gsR_sq_le_rowSqQ_mul_gsSqQ B hi (by omega : l < k)
  have hlow := fp_gsSqQ_lower_gap inv hl
  have halp_sq : alpha ≤ (6 / 5 : ℚ) ^ 2 := by linarith [inv.halpha_le]
  have hpow : alpha ^ l ≤ ((6 / 5 : ℚ) ^ l) ^ 2 := by
    calc alpha ^ l ≤ ((6 / 5 : ℚ) ^ 2) ^ l := pow_le_pow_left₀ (by linarith [inv.halpha_ge]) halp_sq l
      _ = ((6 / 5 : ℚ) ^ l) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hgf_le : gapFac lo l C_gap ≤ S_gap ^ 2 := (gapFac_le inv.hC_ge).trans hCS
  have h1_le : (1 : ℚ) ≤ (S_gap * (6 / 5 : ℚ) ^ l) ^ 2 * gsSqQ B l (by omega) := by
    have hmul : gapFac lo l C_gap * alpha ^ l ≤ (S_gap * (6 / 5 : ℚ) ^ l) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul hgf_le hpow (pow_nonneg (by linarith [inv.halpha_ge]) l) (by positivity)
    exact hlow.trans (mul_le_mul_of_nonneg_right hmul hgs_l.le)
  have hsq : (gsR B i l hi (by omega)) ^ 2 ≤ ((S_gap * S1) * (6 / 5 : ℚ) ^ l * gsSqQ B l (by omega)) ^ 2 := by
    calc (gsR B i l hi (by omega)) ^ 2
        ≤ rowSqQ B i hi * gsSqQ B l (by omega) := hcs
      _ ≤ S1 ^ 2 * gsSqQ B l (by omega) := mul_le_mul_of_nonneg_right hrow hgs_l.le
      _ = S1 ^ 2 * (1 * gsSqQ B l (by omega)) := by ring
      _ ≤ S1 ^ 2 * (((S_gap * (6 / 5 : ℚ) ^ l) ^ 2 * gsSqQ B l (by omega)) * gsSqQ B l (by omega)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le hgs_l.le) (by positivity)
      _ = ((S_gap * S1) * (6 / 5 : ℚ) ^ l * gsSqQ B l (by omega)) ^ 2 := by ring
  have hrhs_nn : 0 ≤ (S_gap * S1) * (6 / 5 : ℚ) ^ l * gsSqQ B l (by omega) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)) hgs_l.le
  have hR_abs : |gsR B i l hi (by omega)| ≤ (S_gap * S1) * (6 / 5 : ℚ) ^ l * gsSqQ B l (by omega) := by
    have h := sq_le_sq.mp hsq; rwa [abs_of_nonneg hrhs_nn] at h
  refine ⟨hR_abs, ?_⟩
  have hmu_eq : gsMuQ B i l hi (by omega) = gsR B i l hi (by omega) / gsSqQ B l (by omega) := by
    rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hl, mul_div_cancel_right₀ _ hgs_l.ne']
  rw [hmu_eq, abs_div, abs_of_pos hgs_l, div_le_iff₀ hgs_l]
  exact hR_abs

/-- Fixed-point Cholesky pass on an UNREDUCED row `i` under `FPCholeskyInvGap`. -/
theorem fp_cholesky_unreduced_err_gap {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {lo i P : Nat} {C_gap S_gap alpha : ℚ} (inv : FPCholeskyInvGap B MU D lo C_gap i P alpha)
    (hi : i < k) (hSg : 1 ≤ S_gap) (hCS : C_gap ≤ S_gap ^ 2)
    {S1 : ℚ} (hS1 : 1 ≤ S1) (hrow : rowSqQ B i hi ≤ S1 ^ 2)
    (R_row MU_row : Nat → Int)
    (hR_def : ∀ j (hj : j < i), R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ P -
      ∑ l ∈ Finset.range j, (MU j l * R_row l) / ((2 : Int) ^ P))
    (hMU_def : ∀ j < i, MU_row j = (R_row j * (2 : Int) ^ P) / D j) :
    ∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        gapFac lo j C_gap * 500 * ((98 / 25 : ℚ) ^ j * (S_gap * S1) / (2 : ℚ) ^ P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤
        gapFac lo j C_gap * 603 * ((98 / 25 : ℚ) ^ j * (S_gap * S1) / (2 : ℚ) ^ P) := by
  have hik : i ≤ k := inv.hi
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  let S1e : ℚ := S_gap * S1
  have hS1e_ge : 1 ≤ S1e := by
    dsimp only [S1e]
    calc (1 : ℚ) = 1 * 1 := by ring
      _ ≤ S_gap * S1 := mul_le_mul hSg hS1 zero_le_one (by linarith)
  have hS1e_pos : 0 < S1e := by linarith
  have hC_nn : 0 ≤ C_gap := by linarith [inv.hC_ge]
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hgs_j : 0 < gsSqQ B j (by omega) := (bStar_props B inv.hdet j (by omega)).2.1
    have hgf_j_pos := gapFac_pos (lo := lo) (a := j) inv.hC_ge
    have hR_err : |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        gapFac lo j C_gap * 500 * ((98 / 25 : ℚ) ^ j * S1e / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
      by_cases hj0 : j = 0
      · subst hj0
        have h0 : R_row 0 = gramMat B ⟨i, hi⟩ ⟨0, by omega⟩ * (2 : Int) ^ P := by simpa using hR_def 0 hj
        have hch := gsR_eq_cholesky B hi (by omega : 0 < k)
        simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch
        rw [h0, hch]; push_cast; rw [mul_div_cancel_right₀ _ hP_pos.ne', sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg hgf_j_pos.le (by norm_num)) (by positivity)) hgs_j.le
      · have hj1 : 1 ≤ j := by omega
        have hR_j : (R_row j : ℚ) / (2 : ℚ) ^ P = (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) -
            ∑ l : Fin j, ((((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
          rw [hR_def j hj]; push_cast
          rw [sub_div, mul_div_cancel_right₀ _ hP_pos.ne', Finset.sum_div,
            Fin.sum_univ_eq_sum_range (fun l => (((MU j l * R_row l) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) j]
        have hch := gsR_eq_cholesky B hi (by omega : j < k)
        have hsub : (R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega) =
            ∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) -
              (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
          rw [hR_j, hch, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
        rw [hsub]
        have hsum_le : |∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) -
              (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P)| ≤
            ∑ l : Fin j, gapFac lo j C_gap * (((152 * (489 / 125 : ℚ) ^ l.val + 251 * (98 / 25 : ℚ) ^ l.val) * alpha ^ (j - l.val) +
              alpha ^ j) * S1e / (2 : ℚ) ^ P * gsSqQ B j (by omega)) := by
          calc _ ≤ ∑ l : Fin j, |gsMuQ B j l.val (by omega) (by omega) * gsR B i l.val hi (by omega) -
                (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ _ := Finset.sum_le_sum fun l _ => by
              have hlj : l.val < j := l.isLt
              rw [abs_sub_comm]
              have hpt := fp_prod_term_err (MU j l.val) (R_row l.val)
                (gsMuQ B j l.val (by omega) (by omega)) (gsR B i l.val hi (by omega)) P
              have hM_err := inv.hMU_err j l.val hj hlj
              have hM_abs : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
                have hmu_jl := inv.hmu j l.val hj hlj
                have hB : (163 / 50 : ℚ) ^ l.val ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
                have hgf := gapFac_le (lo := lo) (a := l.val) inv.hC_ge
                have hsm : gapFac lo l.val C_gap * 152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
                  rw [mul_div_assoc', div_le_iff₀ hP_pos]
                  have hmul := mul_le_mul hgf hB (by positivity) hC_nn
                  linarith [inv.hP_big]
                have htri : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤
                    |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| +
                    |gsMuQ B j l.val (by omega) (by omega)| := by
                  have h := abs_add_le ((MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega))
                    (gsMuQ B j l.val (by omega) (by omega))
                  rwa [sub_add_cancel] at h
                linarith
              have hr_abs := (fp_gsR_abs_le_gap inv hi hSg hCS hS1 hrow (by omega : l.val < i)).1
              have hRl := (ih l.val hlj (by omega)).1
              have hrat := fp_gsSqQ_ratio_gap inv hlj.le hj
              have hlow := fp_gsSqQ_lower_gap inv hj
              have ht1 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| *
                  |gsR B i l.val hi (by omega)| ≤
                  (gapFac lo l.val C_gap * 152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * (S1e * (6 / 5 : ℚ) ^ l.val * gsSqQ B l.val (by omega)) :=
                mul_le_mul hM_err hr_abs (abs_nonneg _) (mul_nonneg (mul_nonneg (gapFac_pos inv.hC_ge).le (by norm_num)) (by positivity))
              have ht2 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| *
                  |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsR B i l.val hi (by omega)| ≤
                  (502 / 1000 : ℚ) * (gapFac lo l.val C_gap * 500 * ((98 / 25 : ℚ) ^ l.val * S1e / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) :=
                mul_le_mul hM_abs hRl (abs_nonneg _) (by positivity)
              have hB76 : (163 / 50 : ℚ) ^ l.val * (6 / 5 : ℚ) ^ l.val = (489 / 125 : ℚ) ^ l.val := by rw [← mul_pow]; norm_num
              have ht12 : (gapFac lo l.val C_gap * 152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * (S1e * (6 / 5 : ℚ) ^ l.val * gsSqQ B l.val (by omega)) +
                  (502 / 1000 : ℚ) * (gapFac lo l.val C_gap * 500 * ((98 / 25 : ℚ) ^ l.val * S1e / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) ≤
                  gapFac lo j C_gap * (((152 * (489 / 125 : ℚ) ^ l.val + 251 * (98 / 25 : ℚ) ^ l.val) * alpha ^ (j - l.val)) *
                    S1e / (2 : ℚ) ^ P * gsSqQ B j (by omega)) := by
                have heq : (gapFac lo l.val C_gap * 152 * ((163 / 50 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * (S1e * (6 / 5 : ℚ) ^ l.val * gsSqQ B l.val (by omega)) +
                    (502 / 1000 : ℚ) * (gapFac lo l.val C_gap * 500 * ((98 / 25 : ℚ) ^ l.val * S1e / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) =
                    ((152 * (489 / 125 : ℚ) ^ l.val + 251 * (98 / 25 : ℚ) ^ l.val) * S1e / (2 : ℚ) ^ P) *
                      (gapFac lo l.val C_gap * gsSqQ B l.val (by omega)) := by rw [← hB76]; ring
                rw [heq]
                calc _ ≤ ((152 * (489 / 125 : ℚ) ^ l.val + 251 * (98 / 25 : ℚ) ^ l.val) * S1e / (2 : ℚ) ^ P) *
                      (gapFac lo j C_gap * alpha ^ (j - l.val) * gsSqQ B j (by omega)) :=
                      mul_le_mul_of_nonneg_left hrat (by positivity)
                  _ = _ := by ring
              have ht3 : 1 / (2 : ℚ) ^ P ≤ gapFac lo j C_gap * ((alpha ^ j * S1e / (2 : ℚ) ^ P) * gsSqQ B j (by omega)) := by
                have h1s : (1 : ℚ) ≤ gapFac lo j C_gap * alpha ^ j * gsSqQ B j (by omega) * S1e := by
                  calc (1 : ℚ) = 1 * 1 := by ring
                    _ ≤ (gapFac lo j C_gap * alpha ^ j * gsSqQ B j (by omega)) * S1e := mul_le_mul hlow hS1e_ge zero_le_one (by linarith)
                calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
                  _ ≤ (1 / (2 : ℚ) ^ P) * (gapFac lo j C_gap * alpha ^ j * gsSqQ B j (by omega) * S1e) :=
                      mul_le_mul_of_nonneg_left h1s (by positivity)
                  _ = _ := by ring
              have hcomb : gapFac lo j C_gap * (((152 * (489 / 125 : ℚ) ^ l.val + 251 * (98 / 25 : ℚ) ^ l.val) * alpha ^ (j - l.val)) *
                    S1e / (2 : ℚ) ^ P * gsSqQ B j (by omega)) +
                    gapFac lo j C_gap * ((alpha ^ j * S1e / (2 : ℚ) ^ P) * gsSqQ B j (by omega)) =
                  gapFac lo j C_gap * (((152 * (489 / 125 : ℚ) ^ l.val + 251 * (98 / 25 : ℚ) ^ l.val) * alpha ^ (j - l.val) +
                    alpha ^ j) * S1e / (2 : ℚ) ^ P * gsSqQ B j (by omega)) := by ring
              calc _ ≤ _ := hpt
                _ ≤ _ := by linarith [ht1, ht2, ht12, ht3, hcomb]
        have hgeom := fp_unred_geom_sum_le (by linarith [inv.halpha_ge]) inv.halpha_le j hj1
        have hfact : ∑ l : Fin j, gapFac lo j C_gap * (((152 * (489 / 125 : ℚ) ^ l.val + 251 * (98 / 25 : ℚ) ^ l.val) * alpha ^ (j - l.val) +
              alpha ^ j) * S1e / (2 : ℚ) ^ P * gsSqQ B j (by omega)) =
            gapFac lo j C_gap * (((∑ l ∈ Finset.range j, (152 * (489 / 125 : ℚ) ^ l + 251 * (98 / 25 : ℚ) ^ l) * alpha ^ (j - l)) +
              (j : ℚ) * alpha ^ j) * S1e / (2 : ℚ) ^ P * gsSqQ B j (by omega)) := by
          rw [← Finset.mul_sum]; congr 1
          rw [Fin.sum_univ_eq_sum_range (fun l => ((152 * (489 / 125 : ℚ) ^ l + 251 * (98 / 25 : ℚ) ^ l) *
            alpha ^ (j - l) + alpha ^ j) * S1e / (2 : ℚ) ^ P * gsSqQ B j (by omega)) j]
          rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hfact] at hsum_le
        calc _ ≤ gapFac lo j C_gap * (((∑ l ∈ Finset.range j, (152 * (489 / 125 : ℚ) ^ l + 251 * (98 / 25 : ℚ) ^ l) * alpha ^ (j - l)) +
              (j : ℚ) * alpha ^ j) * S1e / (2 : ℚ) ^ P * gsSqQ B j (by omega)) := hsum_le
          _ ≤ gapFac lo j C_gap * ((500 * ((98 / 25 : ℚ) ^ j * S1e / (2 : ℚ) ^ P)) * gsSqQ B j (by omega)) := by
              have hmul := mul_le_mul_of_nonneg_right hgeom hS1e_pos.le
              have hdiv := (div_le_div_iff_of_pos_right hP_pos).mpr hmul
              have hring : 500 * (98 / 25 : ℚ) ^ j * S1e / (2 : ℚ) ^ P = 500 * ((98 / 25 : ℚ) ^ j * S1e / (2 : ℚ) ^ P) := by ring
              rw [hring] at hdiv
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv hgs_j.le) hgf_j_pos.le
          _ = gapFac lo j C_gap * 500 * ((98 / 25 : ℚ) ^ j * S1e / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by ring
    refine ⟨hR_err, ?_⟩
    have hD_pos := (fp_D_pos_gap inv hj).1
    have hmu_le := (fp_gsR_abs_le_gap inv hi hSg hCS hS1 hrow hj).2
    have hM_le : |gsR B i j hi (by omega) / gsSqQ B j (by omega)| ≤ S1e * (6 / 5 : ℚ) ^ j := by
      rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hj, mul_div_cancel_right₀ _ hgs_j.ne']; exact hmu_le
    have hq := fp_quot_err hgs_j hD_pos hR_err (inv.hD_err j hj) hM_le
    rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hj, mul_div_cancel_right₀ _ hgs_j.ne'] at hq
    rw [hMU_def j hj]
    have hB76 : (6 / 5 : ℚ) ^ j * (163 / 50 : ℚ) ^ j ≤ (98 / 25 : ℚ) ^ j := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
    have hprod_le : S1e * (6 / 5 : ℚ) ^ j * (gapFac lo j C_gap * 100 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P)) ≤
        gapFac lo j C_gap * 100 * ((98 / 25 : ℚ) ^ j * S1e / (2 : ℚ) ^ P) := by
      have heq : S1e * (6 / 5 : ℚ) ^ j * (gapFac lo j C_gap * 100 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P)) =
          gapFac lo j C_gap * 100 * (((6 / 5 : ℚ) ^ j * (163 / 50 : ℚ) ^ j) * S1e / (2 : ℚ) ^ P) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hP_pos).mpr (mul_le_mul_of_nonneg_right hB76 hS1e_pos.le))
        (mul_nonneg hgf_j_pos.le (by norm_num))
    have h1P : 1 / (2 : ℚ) ^ P ≤ gapFac lo j C_gap * ((98 / 25 : ℚ) ^ j * S1e / (2 : ℚ) ^ P) := by
      have h4ge1 : (1 : ℚ) ≤ gapFac lo j C_gap * ((98 / 25 : ℚ) ^ j * S1e) := by
        have h4s : (1 : ℚ) ≤ (98 / 25 : ℚ) ^ j * S1e := by
          calc (1 : ℚ) = 1 * 1 := by ring
            _ ≤ (98 / 25 : ℚ) ^ j * S1e := mul_le_mul (one_le_pow₀ (by norm_num)) hS1e_ge zero_le_one (by positivity)
        calc (1 : ℚ) = 1 * 1 := by ring
          _ ≤ gapFac lo j C_gap * ((98 / 25 : ℚ) ^ j * S1e) := mul_le_mul (gapFac_ge_one inv.hC_ge) h4s zero_le_one hgf_j_pos.le
      rw [mul_div_assoc']; exact (div_le_div_iff_of_pos_right hP_pos).mpr h4ge1
    have hbase_nn : (0 : ℚ) ≤ gapFac lo j C_gap * ((98 / 25 : ℚ) ^ j * S1e / (2 : ℚ) ^ P) :=
      mul_nonneg hgf_j_pos.le (by positivity)
    have heqR : gapFac lo j C_gap * 500 * ((98 / 25 : ℚ) ^ j * S1e / (2 : ℚ) ^ P) =
        500 * (gapFac lo j C_gap * ((98 / 25 : ℚ) ^ j * S1e / (2 : ℚ) ^ P)) := by ring
    have heqP : gapFac lo j C_gap * 100 * ((98 / 25 : ℚ) ^ j * S1e / (2 : ℚ) ^ P) =
        100 * (gapFac lo j C_gap * ((98 / 25 : ℚ) ^ j * S1e / (2 : ℚ) ^ P)) := by ring
    have heqO : gapFac lo j C_gap * 603 * ((98 / 25 : ℚ) ^ j * S1e / (2 : ℚ) ^ P) =
        603 * (gapFac lo j C_gap * ((98 / 25 : ℚ) ^ j * S1e / (2 : ℚ) ^ P)) := by ring
    rw [heqR] at hq; rw [heqP] at hprod_le; rw [heqO]; linarith

/-- Generalized stepwise invariant for 1-pass backward size-reduction under `FPCholeskyInvGap`. -/
structure FPSizeRedInvGap {k : Nat} (B0 B_cur : Fin k → Fin k → Int) (MU : Nat → Nat → Int)
    (MU_cur : Nat → Int) (C_gap S_gap : ℚ) (i rem P : Nat) (hi : i < k) (S1 : ℚ) : Prop where
  hrem : rem ≤ i
  hlat : SameRowLat B_cur B0
  hdet : (Matrix.of B_cur).det = (Matrix.of B0).det
  hpref : ∀ a (ha : a < i), B_cur ⟨a, by omega⟩ = B0 ⟨a, by omega⟩
  hred : ∀ t, rem ≤ t → ∀ (ht2 : t < i), |gsMuQ B_cur i t hi (by omega)| ≤ 501 / 1000
  hmag : ∀ l (hl : l < rem), |gsMuQ B_cur i l hi (by omega)| + 2 ≤
    (151 / 100 : ℚ) ^ (i - rem) * ((S_gap * S1) * (6 / 5 : ℚ) ^ i + 2)
  herr : ∀ l (hl : l < rem),
    |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| ≤
      C_gap * (603 * ((98 / 25 : ℚ) ^ l * (S_gap * S1) / (2 : ℚ) ^ P) +
        (15200 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (i - rem) - 1) * ((S_gap * S1) * (6 / 5 : ℚ) ^ i + 2) *
          ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P))
  hbnd : ∀ c : Fin k, |(B_cur ⟨i, hi⟩ c : ℚ)| ≤
    S1 + (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (i - rem) - 1) * ((S_gap * S1) * (6 / 5 : ℚ) ^ i + 2) * S1

/-- Single backward size-reduction step (`rem = j + 1 → j`) under `FPCholeskyInvGap`. -/
theorem fp_size_reduce_step_gap {k : Nat} {B0 B_cur : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {MU_cur : Nat → Int} {lo i j P : Nat} {C_gap S_gap alpha S1 : ℚ}
    (inv : FPCholeskyInvGap B0 MU D lo C_gap i P alpha) (hi : i < k) (hP1 : 1 ≤ P)
    (hSg : 1 ≤ S_gap) (hS1 : 1 ≤ S1)
    (hP_unred : C_gap * 900000 * (98 / 25 : ℚ) ^ k * (S_gap * S1) ≤ (2 : ℚ) ^ P)
    (hrows_S1 : ∀ a (ha : a < i), rowSqQ B0 a (by omega) ≤ S1 ^ 2)
    (sri : FPSizeRedInvGap B0 B_cur MU MU_cur C_gap S_gap i (j + 1) P hi S1) :
    let q : Int := (MU_cur j + (2 : Int) ^ (P - 1)) / ((2 : Int) ^ P)
    let B_next := rowUpdate B_cur ⟨i, hi⟩ ⟨j, lt_trans (Nat.lt_of_succ_le sri.hrem) hi⟩ q
    let MU_next := fun l => if l < j then MU_cur l - q * MU j l else MU_cur l
    |(q : ℚ)| ≤ 3 * (453 / 250 : ℚ) ^ i * (S_gap * S1) ∧
    (∀ l, l < j + 1 → |(MU_cur l : ℚ) / (2 : ℚ) ^ P| ≤ 3 * (453 / 250 : ℚ) ^ i * (S_gap * S1)) ∧
    (∀ c : Fin k, |(B_next ⟨i, hi⟩ c : ℚ)| ≤ 7 * (453 / 250 : ℚ) ^ i * (S_gap * S1) * S1) ∧
    FPSizeRedInvGap B0 B_next MU MU_next C_gap S_gap i j P hi S1 := by
  have hik : i ≤ k := inv.hi
  have hj1 : j + 1 ≤ i := sri.hrem
  have hji : j < i := by omega
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hC_nn : 0 ≤ C_gap := by linarith [inv.hC_ge]
  let S1e : ℚ := S_gap * S1
  have hS1e_ge : 1 ≤ S1e := by
    dsimp only [S1e]
    calc (1 : ℚ) = 1 * 1 := by ring
      _ ≤ S_gap * S1 := mul_le_mul hSg hS1 zero_le_one (by linarith)
  let U0 : ℚ := S1e * (6 / 5 : ℚ) ^ i + 2
  have hU0_pos : 0 < U0 := by dsimp only [U0]; positivity
  have hU0_le : U0 ≤ 3 * S1e * (6 / 5 : ℚ) ^ i := by
    have h76 : (1 : ℚ) ≤ (6 / 5 : ℚ) ^ i := one_le_pow₀ (by norm_num)
    have hmul : (1 : ℚ) ≤ S1e * (6 / 5 : ℚ) ^ i := by
      calc (1 : ℚ) = 1 * 1 := by ring
        _ ≤ S1e * (6 / 5 : ℚ) ^ i := mul_le_mul hS1e_ge h76 zero_le_one (by linarith)
    dsimp only [U0]; linarith
  have hdet_nz : (Matrix.of B_cur).det ≠ 0 := by rw [sri.hdet]; exact inv.hdet
  have hsub_mu_j : ∀ l (hl : l < j), gsMuQ B_cur j l (by omega) (by omega) = gsMuQ B0 j l (by omega) (by omega) := by
    have hb_same : ∀ t (ht : t < i), bStar B_cur t (by omega) = bStar B0 t (by omega) := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t iht =>
        intro ht; funext r
        conv_lhs => rw [bStar]
        conv_rhs => rw [bStar]
        dsimp only
        rw [congrFun (sri.hpref t ht) r]; congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        have hu := iht u.val u.isLt (by omega)
        have hru : (fun c => (B_cur ⟨t, by omega⟩ c : ℚ)) = fun c => (B0 ⟨t, by omega⟩ c : ℚ) := by
          funext c; rw [congrFun (sri.hpref t ht) c]
        simp only [hu, hru]
    intro l hl; unfold gsMuQ; rw [hb_same l (by omega)]
    have hrj : (fun r => (B_cur ⟨j, by omega⟩ r : ℚ)) = fun r => (B0 ⟨j, by omega⟩ r : ℚ) := by
      funext r; rw [congrFun (sri.hpref j hji) r]
    rw [hrj]
  let m : Nat := i - (j + 1)
  have hm_eq : i - j = m + 1 := by omega
  have herr_small : ∀ l (hl : l < j + 1), |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| ≤ 1 / 1000 := by
    intro l hl
    have hel := sri.herr l hl
    have hG_le : (151 / 100 : ℚ) ^ m - 1 ≤ (151 / 100 : ℚ) ^ m := by linarith
    have hm_l : (151 / 100 : ℚ) ^ m * (163 / 50 : ℚ) ^ l ≤ (163 / 50 : ℚ) ^ (i - 1) := by
      calc (151 / 100 : ℚ) ^ m * (163 / 50 : ℚ) ^ l
          ≤ (163 / 50 : ℚ) ^ m * (163 / 50 : ℚ) ^ l :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by positivity)
        _ = (163 / 50 : ℚ) ^ (m + l) := (pow_add (163 / 50) m l).symm
        _ ≤ (163 / 50 : ℚ) ^ (i - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hBi : (163 / 50 : ℚ) ^ (i - 1) * (6 / 5 : ℚ) ^ i ≤ (50 / 163 : ℚ) * (98 / 25 : ℚ) ^ i := by
      have hBsplit : (163 / 50 : ℚ) ^ i = (163 / 50 : ℚ) * (163 / 50 : ℚ) ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        rw [pow_succ]; ring
      have h91 : (163 / 50 : ℚ) ^ i * (6 / 5 : ℚ) ^ i ≤ (98 / 25 : ℚ) ^ i := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
      rw [hBsplit] at h91; linarith
    have hterm2 : (15200 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * U0 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P) ≤
        295 * ((98 / 25 : ℚ) ^ i * S1e / (2 : ℚ) ^ P) := by
      have hnn : (0 : ℚ) ≤ U0 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P) := by positivity
      calc (15200 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * U0 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P)
          = (15200 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * (U0 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P)) := by ring
        _ ≤ (15200 / 51 : ℚ) * (151 / 100 : ℚ) ^ m * (U0 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG_le (by norm_num)) hnn
        _ = (15200 / 51 : ℚ) * U0 * ((151 / 100 : ℚ) ^ m * (163 / 50 : ℚ) ^ l) / (2 : ℚ) ^ P := by ring
        _ ≤ (15200 / 51 : ℚ) * (3 * S1e * (6 / 5 : ℚ) ^ i) * (163 / 50 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P := by
            refine (div_le_div_iff_of_pos_right hP_pos).mpr ?_
            exact mul_le_mul (mul_le_mul_of_nonneg_left hU0_le (by norm_num)) hm_l (by positivity) (by positivity)
        _ = (15200 / 17 : ℚ) * S1e * ((163 / 50 : ℚ) ^ (i - 1) * (6 / 5 : ℚ) ^ i) / (2 : ℚ) ^ P := by ring
        _ ≤ (15200 / 17 : ℚ) * S1e * ((50 / 163 : ℚ) * (98 / 25 : ℚ) ^ i) / (2 : ℚ) ^ P := by
            refine (div_le_div_iff_of_pos_right hP_pos).mpr (mul_le_mul_of_nonneg_left hBi (by positivity))
        _ ≤ 295 * ((98 / 25 : ℚ) ^ i * S1e / (2 : ℚ) ^ P) := by
            have h4s : (0 : ℚ) ≤ (98 / 25 : ℚ) ^ i * S1e / (2 : ℚ) ^ P := by positivity
            have heq : (15200 / 17 : ℚ) * S1e * ((50 / 163 : ℚ) * (98 / 25 : ℚ) ^ i) / (2 : ℚ) ^ P =
                (760000 / 2771 : ℚ) * ((98 / 25 : ℚ) ^ i * S1e / (2 : ℚ) ^ P) := by ring
            rw [heq]; linarith
    have h4_l : (98 / 25 : ℚ) ^ l ≤ (98 / 25 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4_i : (98 / 25 : ℚ) ^ i ≤ (98 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hterm1 : 603 * ((98 / 25 : ℚ) ^ l * S1e / (2 : ℚ) ^ P) ≤ 603 * ((98 / 25 : ℚ) ^ i * S1e / (2 : ℚ) ^ P) :=
      mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hP_pos).mpr (mul_le_mul_of_nonneg_right h4_l (by linarith))) (by norm_num)
    have hbig : C_gap * (900 * ((98 / 25 : ℚ) ^ i * S1e / (2 : ℚ) ^ P)) ≤ 1 / 1000 := by
      have heq : C_gap * (900 * ((98 / 25 : ℚ) ^ i * S1e / (2 : ℚ) ^ P)) =
          (C_gap * 900 * (98 / 25 : ℚ) ^ i * S1e) / (2 : ℚ) ^ P := by ring
      rw [heq, div_le_iff₀ hP_pos]
      have h4s : C_gap * (98 / 25 : ℚ) ^ i * S1e ≤ C_gap * (98 / 25 : ℚ) ^ k * S1e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4_i hC_nn) (by linarith)
      linarith [hP_unred]
    have h4nn : 0 ≤ (98 / 25 : ℚ) ^ i * S1e / (2 : ℚ) ^ P := by positivity
    have hsum_in : 603 * ((98 / 25 : ℚ) ^ l * S1e / (2 : ℚ) ^ P) +
        (15200 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * U0 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P) ≤
        900 * ((98 / 25 : ℚ) ^ i * S1e / (2 : ℚ) ^ P) := by linarith
    exact hel.trans ((mul_le_mul_of_nonneg_left hsum_in hC_nn).trans hbig)
  intro q B_next MU_next
  have hround : |(MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ)| ≤ 1 / 2 := round_div_pow2_err (MU_cur j) hP1
  have hq_diff : |gsMuQ B_cur i j hi (by omega) - (q : ℚ)| ≤ 501 / 1000 := by
    have htri := abs_add_le (gsMuQ B_cur i j hi (by omega) - (MU_cur j : ℚ) / (2 : ℚ) ^ P)
      ((MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ))
    have heq : gsMuQ B_cur i j hi (by omega) - (MU_cur j : ℚ) / (2 : ℚ) ^ P +
        ((MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ)) = gsMuQ B_cur i j hi (by omega) - (q : ℚ) := by ring
    rw [heq, abs_sub_comm (gsMuQ B_cur i j hi (by omega)) ((MU_cur j : ℚ) / (2 : ℚ) ^ P)] at htri
    linarith [herr_small j (by omega)]
  have hq_abs : |(q : ℚ)| ≤ (151 / 100 : ℚ) ^ m * U0 := by
    have hmag_j := sri.hmag j (by omega)
    have htri : |(q : ℚ)| ≤ |gsMuQ B_cur i j hi (by omega) - (q : ℚ)| + |gsMuQ B_cur i j hi (by omega)| := by
      have h := abs_add_le ((q : ℚ) - gsMuQ B_cur i j hi (by omega)) (gsMuQ B_cur i j hi (by omega))
      rwa [sub_add_cancel, abs_sub_comm] at h
    linarith
  have hpowGS : (151 / 100 : ℚ) ^ m * U0 ≤ 3 * (453 / 250 : ℚ) ^ i * S1e := by
    have hm_le_i : (151 / 100 : ℚ) ^ m ≤ (151 / 100 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have hprod : (151 / 100 : ℚ) ^ i * (6 / 5 : ℚ) ^ i = (453 / 250 : ℚ) ^ i := by rw [← mul_pow]; norm_num
    calc (151 / 100 : ℚ) ^ m * U0 ≤ (151 / 100 : ℚ) ^ i * (3 * S1e * (6 / 5 : ℚ) ^ i) :=
          mul_le_mul hm_le_i hU0_le hU0_pos.le (by positivity)
      _ = 3 * ((151 / 100 : ℚ) ^ i * (6 / 5 : ℚ) ^ i) * S1e := by ring
      _ = 3 * (453 / 250 : ℚ) ^ i * S1e := by rw [hprod]
  have hpowGS_succ : (151 / 100 : ℚ) ^ (m + 1) * U0 ≤ 3 * (453 / 250 : ℚ) ^ i * S1e := by
    have hm1_le_i : (151 / 100 : ℚ) ^ (m + 1) ≤ (151 / 100 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have hprod : (151 / 100 : ℚ) ^ i * (6 / 5 : ℚ) ^ i = (453 / 250 : ℚ) ^ i := by rw [← mul_pow]; norm_num
    calc (151 / 100 : ℚ) ^ (m + 1) * U0 ≤ (151 / 100 : ℚ) ^ i * (3 * S1e * (6 / 5 : ℚ) ^ i) :=
          mul_le_mul hm1_le_i hU0_le hU0_pos.le (by positivity)
      _ = 3 * ((151 / 100 : ℚ) ^ i * (6 / 5 : ℚ) ^ i) * S1e := by ring
      _ = 3 * (453 / 250 : ℚ) ^ i * S1e := by rw [hprod]
  have hb_next_bnd : ∀ c : Fin k, |(B_next ⟨i, hi⟩ c : ℚ)| ≤
      S1 + (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (i - j) - 1) * U0 * S1 := by
    intro c
    have hBc : (B_next ⟨i, hi⟩ c : ℚ) = (B_cur ⟨i, hi⟩ c : ℚ) - (q : ℚ) * (B0 ⟨j, by omega⟩ c : ℚ) := by
      have hBj := congrFun (sri.hpref j hji) c
      simp only [B_next, rowUpdate, ite_true, hBj]; push_cast; rfl
    rw [hBc]
    have hBj_abs : |(B0 ⟨j, by omega⟩ c : ℚ)| ≤ S1 :=
      entry_abs_le_of_rowSqQ B0 (by omega) (by linarith) (hrows_S1 j hji) c
    have htri : |(B_cur ⟨i, hi⟩ c : ℚ) - (q : ℚ) * (B0 ⟨j, by omega⟩ c : ℚ)| ≤
        |(B_cur ⟨i, hi⟩ c : ℚ)| + |(q : ℚ)| * |(B0 ⟨j, by omega⟩ c : ℚ)| := by
      calc _ ≤ _ + |(q : ℚ) * (B0 ⟨j, by omega⟩ c : ℚ)| := abs_sub _ _
        _ = _ := by rw [abs_mul]
    have hqm : |(q : ℚ)| * |(B0 ⟨j, by omega⟩ c : ℚ)| ≤ ((151 / 100 : ℚ) ^ m * U0) * S1 :=
      mul_le_mul hq_abs hBj_abs (abs_nonneg _) (by positivity)
    have htele : S1 + (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * U0 * S1 + ((151 / 100 : ℚ) ^ m * U0) * S1 =
        S1 + (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (i - j) - 1) * U0 * S1 := by rw [hm_eq, pow_succ]; ring
    linarith [htri, sri.hbnd c, hqm, htele]
  refine ⟨hq_abs.trans hpowGS, ?_, ?_, ?_⟩
  · intro l hl
    have htri : |(MU_cur l : ℚ) / (2 : ℚ) ^ P| ≤
        |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| + |gsMuQ B_cur i l hi (by omega)| := by
      have h := abs_add_le ((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega))
        (gsMuQ B_cur i l hi (by omega))
      rwa [sub_add_cancel] at h
    have hml := sri.hmag l hl
    linarith [herr_small l hl, hpowGS]
  · intro c
    have hc := hb_next_bnd c; rw [hm_eq] at hc
    have h1 : (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (m + 1) - 1) * U0 * S1 ≤ 6 * (453 / 250 : ℚ) ^ i * S1e * S1 := by
      have hsub_le : (151 / 100 : ℚ) ^ (m + 1) - 1 ≤ (151 / 100 : ℚ) ^ (m + 1) := by linarith
      calc (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (m + 1) - 1) * U0 * S1
          = (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (m + 1) - 1) * (U0 * S1) := by ring
        _ ≤ (100 / 51 : ℚ) * (151 / 100 : ℚ) ^ (m + 1) * (U0 * S1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_le (by norm_num)) (by positivity)
        _ = (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (m + 1) * U0) * S1 := by ring
        _ ≤ (100 / 51 : ℚ) * (3 * (453 / 250 : ℚ) ^ i * S1e) * S1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowGS_succ (by norm_num)) (by linarith)
        _ ≤ 6 * (453 / 250 : ℚ) ^ i * S1e * S1 := by
            have hnn : (0 : ℚ) ≤ (453 / 250 : ℚ) ^ i * S1e * S1 := by positivity
            have heq : (100 / 51 : ℚ) * (3 * (453 / 250 : ℚ) ^ i * S1e) * S1 =
                (100 / 17 : ℚ) * ((453 / 250 : ℚ) ^ i * S1e * S1) := by ring
            rw [heq]; linarith
    have hS1_le : S1 ≤ (453 / 250 : ℚ) ^ i * S1e * S1 := by
      have hGSge1 : (1 : ℚ) ≤ (453 / 250 : ℚ) ^ i * S1e :=
        calc (1 : ℚ) = 1 * 1 := by ring
          _ ≤ (453 / 250 : ℚ) ^ i * S1e := mul_le_mul (one_le_pow₀ (by norm_num)) hS1e_ge zero_le_one (by positivity)
      calc S1 = 1 * S1 := (one_mul S1).symm
        _ ≤ ((453 / 250 : ℚ) ^ i * S1e) * S1 := mul_le_mul_of_nonneg_right hGSge1 (by linarith)
    linarith
  · exact
    { hrem := by omega
      hlat := sameRowLat_trans (sameRowLat_rowUpdate B_cur (Fin.ne_of_val_ne (by dsimp; omega)) q).symm sri.hlat
      hdet := by rw [det_rowUpdate B_cur (Fin.ne_of_val_ne (by dsimp; omega)) q, sri.hdet]
      hpref := fun a ha => by
        have hne : (⟨a, by omega⟩ : Fin k) ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        funext r; simp only [B_next, rowUpdate, hne, ite_false]; exact congrFun (sri.hpref a ha) r
      hred := fun t ht1 ht2 => by
        have hmu_u := gsMuQ_rowUpdate B_cur hdet_nz hji hi ht2 q
        dsimp only at hmu_u; rw [hmu_u]
        by_cases hjt : j < t
        · simp only [hjt, ite_true]; exact sri.hred t (by omega) ht2
        · have hteq : t = j := by omega
          subst hteq; simp only [lt_irrefl, ite_false, ite_true]; exact hq_diff
      hmag := fun l hl => by
        have hmu_u := gsMuQ_rowUpdate B_cur hdet_nz hji hi (by omega : l < i) q
        dsimp only at hmu_u; rw [hmu_u]
        simp only [show ¬(j < l) by omega, show l ≠ j by omega, ite_false]
        rw [hsub_mu_j l hl]
        have hmu_jl := inv.hmu j l hji hl
        have hmag_l := sri.hmag l (by omega)
        have htri : |gsMuQ B_cur i l hi (by omega) - (q : ℚ) * gsMuQ B0 j l (by omega) (by omega)| ≤
            |gsMuQ B_cur i l hi (by omega)| + |(q : ℚ)| * |gsMuQ B0 j l (by omega) (by omega)| := by
          calc _ ≤ _ + |(q : ℚ) * gsMuQ B0 j l (by omega) (by omega)| := abs_sub _ _
            _ = _ := by rw [abs_mul]
        have hqmul : |(q : ℚ)| * |gsMuQ B0 j l (by omega) (by omega)| ≤ ((151 / 100 : ℚ) ^ m * U0) * (501 / 1000) :=
          mul_le_mul hq_abs hmu_jl (abs_nonneg _) (by positivity)
        have hstep_pow : (151 / 100 : ℚ) ^ (i - j) * U0 = (151 / 100 : ℚ) * ((151 / 100 : ℚ) ^ m * U0) := by
          rw [hm_eq, pow_succ]; ring
        have hpos_m : 0 ≤ (151 / 100 : ℚ) ^ m * U0 := by positivity
        linarith [htri, hqmul, hmag_l, hstep_pow]
      herr := fun l hl => by
        have hmu_u := gsMuQ_rowUpdate B_cur hdet_nz hji hi (by omega : l < i) q
        dsimp only at hmu_u; rw [hmu_u]
        simp only [show ¬(j < l) by omega, show l ≠ j by omega, ite_false]
        rw [hsub_mu_j l hl]
        have hMUn : MU_next l = MU_cur l - q * MU j l := by simp [MU_next, hl]
        rw [hMUn]
        have hdiff_eq : ((MU_cur l - q * MU j l : Int) : ℚ) / (2 : ℚ) ^ P -
              (gsMuQ B_cur i l hi (by omega) - (q : ℚ) * gsMuQ B0 j l (by omega) (by omega)) =
            ((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)) -
              (q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)) := by push_cast; ring
        rw [hdiff_eq]
        have htri : |((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)) -
              (q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega))| ≤
            |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| +
              |(q : ℚ)| * |(MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)| := by
          calc _ ≤ _ + |(q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega))| := abs_sub _ _
            _ = _ := by rw [abs_mul]
        have herr_l := sri.herr l (by omega)
        have hmu_err : |(MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)| ≤
            C_gap * 152 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P) :=
          (inv.hMU_err j l hji hl).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (gapFac_le inv.hC_ge) (by norm_num)) (by positivity))
        have hqmul : |(q : ℚ)| * |(MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)| ≤
            ((151 / 100 : ℚ) ^ m * U0) * (C_gap * 152 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P)) :=
          mul_le_mul hq_abs hmu_err (abs_nonneg _) (by positivity)
        have htele : C_gap * (603 * ((98 / 25 : ℚ) ^ l * S1e / (2 : ℚ) ^ P) +
              (15200 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * U0 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P)) +
            ((151 / 100 : ℚ) ^ m * U0) * (C_gap * 152 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P)) =
            C_gap * (603 * ((98 / 25 : ℚ) ^ l * S1e / (2 : ℚ) ^ P) +
              (15200 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (i - j) - 1) * U0 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ P)) := by
          rw [hm_eq, pow_succ]; ring
        linarith [htri, herr_l, hqmul, htele]
      hbnd := hb_next_bnd }

end HermiteSVP.FP
