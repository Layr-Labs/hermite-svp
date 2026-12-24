import Submission.LLLMathGen3

/-!
# Exact Error Analysis and Termination of Fixed-Point Cholesky LLL (`1 ≤ k ≤ 1024`)

Provides a completely general, pure-power-of-2 error analysis of fixed-point
Cholesky LLL with fractional scale `2^P` (`P = 64 * P_words`):

1. `gsR_eq_cholesky`: exact Cholesky identity
   `gsR B i j = (gramMat B i j : ℚ) - ∑ l < j, gsMuQ B j l * gsR B i l`.
2. `FPCholeskyInv`: static invariant on rows `0 .. i - 1`:
   - `|gsMuQ B a b| ≤ 50000011 / 100000000`
   - `gsSqQ B a ≤ alpha * gsSqQ B (a + 1)` (for `alpha ≤ 1397 / 1000`)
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
   with `q = round(MU_row[j] / 2^P)` achieves exact `|gsMuQ B' i j| ≤ 50000011 / 100000000` for all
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
  halpha_le : alpha ≤ 1397 / 1000
  hP_big : (8391 / 2000 : ℚ) ^ k * 10000 ≤ (2 : ℚ) ^ P
  hP_tight : (8391 / 2000 : ℚ) ^ k * 1000000000000000000 ≤ (2 : ℚ) ^ P
  hmu : ∀ a b (ha : a < i) (hb : b < a), |gsMuQ B a b (by omega) (by omega)| ≤ 50000011 / 100000000
  hlov : ∀ a (ha : a + 1 < i), gsSqQ B a (by omega) ≤ alpha * gsSqQ B (a + 1) (by omega)
  hD_err : ∀ a (ha : a < i),
    |(D a : ℚ) / (2 : ℚ) ^ P - gsSqQ B a (by omega)| ≤ ((8391 / 2000 : ℚ) ^ a / (2 : ℚ) ^ P) * gsSqQ B a (by omega)
  hMU_err : ∀ a b (ha : a < i) (hb : b < a),
    |(MU a b : ℚ) / (2 : ℚ) ^ P - gsMuQ B a b (by omega) (by omega)| ≤ (188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ b / (2 : ℚ) ^ P)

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

/-- Positive diagonal guarantee: `(3/4) * gsSqQ B a ≤ (D a : ℚ) / 2^P` and `0 < D a`. -/
theorem fp_D_pos {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    {a : Nat} (ha : a < i) :
    (199 / 200 : ℚ) * gsSqQ B a (lt_of_lt_of_le ha inv.hi) ≤ (D a : ℚ) / (2 : ℚ) ^ P ∧ 0 < D a := by
  have hik : i ≤ k := inv.hi
  have hgs_pos : 0 < gsSqQ B a (by omega) := (bStar_props B inv.hdet a (by omega)).2.1
  have h8 : (8391 / 2000 : ℚ) ^ a ≤ (8391 / 2000 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hsmall : (8391 / 2000 : ℚ) ^ a / (2 : ℚ) ^ P ≤ 1 / 10000 := by
    rw [div_le_iff₀ hP_pos]
    have hmul : (8391 / 2000 : ℚ) ^ a * 10000 ≤ (2 : ℚ) ^ P := by
      have h2 : (8391 / 2000 : ℚ) ^ a * 10000 ≤ (8391 / 2000 : ℚ) ^ k * 10000 :=
        mul_le_mul_of_nonneg_right h8 (by norm_num)
      exact h2.trans inv.hP_big
    linarith
  have herr := (abs_le.mp (inv.hD_err a ha)).1
  have hlow : (199 / 200 : ℚ) * gsSqQ B a (by omega) ≤ (D a : ℚ) / (2 : ℚ) ^ P := by
    nlinarith
  have hD_posQ : (0 : ℚ) < (D a : ℚ) / (2 : ℚ) ^ P := by nlinarith
  have hD_pos : (0 : ℚ) < (D a : ℚ) := (div_pos_iff_of_pos_right hP_pos).mp hD_posQ
  exact ⟨hlow, by exact_mod_cast hD_pos⟩

/-- Quotient error lemma: if `|r_hat - r| ≤ eR * d`, `|d_hat - d| ≤ eD * d`, `|r / d| ≤ M`,
`(3/4)*d ≤ d_hat`, and `mu_hat = floor(2^P * R_hat / D_hat) / 2^P`, then
`|mu_hat - r / d| ≤ (4/3) * (eR + M * eD) + 1 / 2^P`. -/
theorem fp_quot_err {R_hat D_hat : Int} {r d eR eD M : ℚ} {P : Nat}
    (hd : 0 < d) (hD_low : (199 / 200 : ℚ) * d ≤ (D_hat : ℚ) / (2 : ℚ) ^ P)
    (hR : |(R_hat : ℚ) / (2 : ℚ) ^ P - r| ≤ eR * d)
    (hD : |(D_hat : ℚ) / (2 : ℚ) ^ P - d| ≤ eD * d)
    (hM : |r / d| ≤ M) :
    let q : Int := (R_hat * (2 : Int) ^ P) / D_hat
    |(q : ℚ) / (2 : ℚ) ^ P - r / d| ≤ (200 / 199 : ℚ) * (eR + M * eD) + 1 / (2 : ℚ) ^ P := by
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
  have hcont : |r_hat / d_hat - r / d| ≤ (200 / 199 : ℚ) * (eR + M * eD) := by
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
      _ = (200 / 199 : ℚ) * (eR + M * eD) * ((199 / 200 : ℚ) * d) := by ring
      _ ≤ (200 / 199 : ℚ) * (eR + M * eD) * d_hat :=
          mul_le_mul_of_nonneg_left hD_low (by positivity)
  calc |(q : ℚ) / (2 : ℚ) ^ P - r / d|
      = |((q : ℚ) / (2 : ℚ) ^ P - r_hat / d_hat) + (r_hat / d_hat - r / d)| := by congr 1; ring
    _ ≤ |(q : ℚ) / (2 : ℚ) ^ P - r_hat / d_hat| + |r_hat / d_hat - r / d| := abs_add_le _ _
    _ ≤ 1 / (2 : ℚ) ^ P + (200 / 199 : ℚ) * (eR + M * eD) := add_le_add hfl_div hcont
    _ = (200 / 199 : ℚ) * (eR + M * eD) + 1 / (2 : ℚ) ^ P := add_comm _ _

/-- Key geometric contraction for `K = 22559/20000`, base `9/2`, `alpha ≤ 7/5`:
`∑_{l < j} K * (9/2)^l * alpha^(j - l) + j * alpha^j ≤ (7/10) * (9/2)^j` for all `j ≥ 1`. -/
private theorem geom_lin_3 : ∀ m : Nat, 3 ≤ m → (m : ℚ) * (2794 / 8391 : ℚ) ^ m ≤ 1 / 8 := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro hm
    by_cases hm2 : m = 2
    · subst hm2; norm_num
    · have hm_ge : 3 ≤ m := by omega
      have ihm := ih hm_ge
      have hmq : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_ge
      have hstep : ((m + 1 : Nat) : ℚ) * (2794 / 8391 : ℚ) ^ (m + 1) ≤ (m : ℚ) * (2794 / 8391 : ℚ) ^ m := by
        rw [pow_succ]
        have hrat : ((m : ℚ) + 1) * (2794 / 8391) ≤ (m : ℚ) := by nlinarith
        have hpow_nn : (0 : ℚ) ≤ (2794 / 8391 : ℚ) ^ m := by positivity
        calc ((m + 1 : Nat) : ℚ) * ((2794 / 8391 : ℚ) ^ m * (2794 / 8391))
            = (((m : ℚ) + 1) * (2794 / 8391)) * (2794 / 8391 : ℚ) ^ m := by push_cast; ring
          _ ≤ (m : ℚ) * (2794 / 8391 : ℚ) ^ m := mul_le_mul_of_nonneg_right hrat hpow_nn
      linarith

private theorem geom_base_9_2 (j : Nat) :
    ∑ l ∈ Finset.range j, (8391 / 2000 : ℚ) ^ l * (1397 / 1000 : ℚ) ^ (j - l) =
      (2794 / 5597 : ℚ) * ((8391 / 2000 : ℚ) ^ j - (1397 / 1000 : ℚ) ^ j) := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hshift : ∑ l ∈ Finset.range m, (8391 / 2000 : ℚ) ^ l * (1397 / 1000 : ℚ) ^ (m + 1 - l) =
        (1397 / 1000 : ℚ) * ∑ l ∈ Finset.range m, (8391 / 2000 : ℚ) ^ l * (1397 / 1000 : ℚ) ^ (m - l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlm : l < m := Finset.mem_range.mp hl
      rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ]; ring
    rw [hshift, ih, show m + 1 - m = 1 by omega, pow_one, pow_succ, pow_succ]; ring

theorem fp_geom_sum_le {alpha : ℚ} (ha_nn : 0 ≤ alpha) (ha_le : alpha ≤ 1397 / 1000) :
    ∀ j : Nat, 1 ≤ j →
      (∑ l ∈ Finset.range j, (3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l * alpha ^ (j - l)) +
        (j : ℚ) * alpha ^ j ≤ (3579 / 5000 : ℚ) * (8391 / 2000 : ℚ) ^ j := by
  intro j hj
  have hK_nn : (0 : ℚ) ≤ 3472911767 / 3125000000 := by norm_num
  have hC_nn : (0 : ℚ) ≤ (8391 / 2000 : ℚ) ^ j := by positivity
  have hsum_mono : ∑ l ∈ Finset.range j, (3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l * alpha ^ (j - l) ≤
      ∑ l ∈ Finset.range j, (3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l * (1397 / 1000 : ℚ) ^ (j - l) :=
    Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn ha_le _) (by positivity)
  have hlin_mono : (j : ℚ) * alpha ^ j ≤ (j : ℚ) * (1397 / 1000 : ℚ) ^ j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn ha_le _) (Nat.cast_nonneg _)
  have hsum_le := add_le_add hsum_mono hlin_mono
  -- Case analysis on j = 1, 2, or j >= 3
  by_cases hj1 : j = 1
  · subst hj1
    have hsum1 : ∑ l ∈ Finset.range 1, (3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l * alpha ^ (1 - l) =
        (3472911767 / 3125000000 : ℚ) * alpha := by
      norm_num [Finset.sum_range_one]
    rw [hsum1]
    have ha1 : alpha ^ 1 = alpha := pow_one alpha
    rw [ha1]
    norm_num
    nlinarith [ha_nn, ha_le]
  · by_cases hj2 : j = 2
    · subst hj2
      have hsum2 : ∑ l ∈ Finset.range 2, (3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l * alpha ^ (2 - l) =
          (3472911767 / 3125000000 : ℚ) * (alpha ^ 2 + (8391 / 2000 : ℚ) * alpha) := by
        norm_num [Finset.sum_range_succ]; ring
      rw [hsum2]
      have hbracket : (3472911767 / 3125000000 : ℚ) * (alpha ^ 2 + (8391 / 2000 : ℚ) * alpha) ≤
          (3472911767 / 3125000000 : ℚ) * (((1397 / 1000 : ℚ) ^ 2) + (8391 / 2000 : ℚ) * (1397 / 1000)) := by
        have ha2 := pow_le_pow_left₀ ha_nn ha_le 2
        have hmul : (8391 / 2000 : ℚ) * alpha ≤ (8391 / 2000 : ℚ) * (1397 / 1000) :=
          mul_le_mul_of_nonneg_left ha_le (by norm_num)
        nlinarith
      have hlin2 : (2 : ℚ) * alpha ^ 2 ≤ 2 * (1397 / 1000 : ℚ) ^ 2 := by
        have ha2 := pow_le_pow_left₀ ha_nn ha_le 2; linarith
      have hrhs : (3472911767 / 3125000000 : ℚ) * (((1397 / 1000 : ℚ) ^ 2) + (8391 / 2000 : ℚ) * (1397 / 1000)) + 2 * (1397 / 1000 : ℚ) ^ 2 ≤
          (3579 / 5000 : ℚ) * (8391 / 2000 : ℚ) ^ 2 := by norm_num
      push_cast
      linarith [hbracket, hlin2, hrhs]
    · have hj3 : 3 ≤ j := by omega
      have hgeom_base := geom_base_9_2 j
      have hsum_eq : ∑ l ∈ Finset.range j, (3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l * (1397 / 1000 : ℚ) ^ (j - l) ≤
          ((3472911767 / 3125000000 : ℚ) * (2794 / 5597 : ℚ)) * (8391 / 2000 : ℚ) ^ j := by
        have h1 : ∀ l, (3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l * (1397 / 1000 : ℚ) ^ (j - l) =
            (3472911767 / 3125000000 : ℚ) * ((8391 / 2000 : ℚ) ^ l * (1397 / 1000 : ℚ) ^ (j - l)) := fun l => by ring
        simp only [h1]
        rw [← Finset.mul_sum, hgeom_base]
        have hpow_nn : (0 : ℚ) ≤ (1397 / 1000 : ℚ) ^ j := by positivity
        have hCj_nn : (0 : ℚ) ≤ (8391 / 2000 : ℚ) ^ j := by positivity
        nlinarith
      have hlin_le : (j : ℚ) * (1397 / 1000 : ℚ) ^ j ≤ (1 / 8 : ℚ) * (8391 / 2000 : ℚ) ^ j := by
        have hx : (1397 / 1000 : ℚ) ^ j = (2794 / 8391 : ℚ) ^ j * (8391 / 2000 : ℚ) ^ j := by
          rw [← mul_pow]; norm_num
        rw [hx]
        have hm := geom_lin_3 j hj3
        have hC : (0 : ℚ) ≤ (8391 / 2000 : ℚ) ^ j := by positivity
        nlinarith
      have hconst : (3472911767 / 3125000000 : ℚ) * (2794 / 5597 : ℚ) + 1 / 8 ≤ (3579 / 5000 : ℚ) := by norm_num
      have hCj : (0 : ℚ) ≤ (8391 / 2000 : ℚ) ^ j := by positivity
      calc (∑ l ∈ Finset.range j, (3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l * alpha ^ (j - l)) +
            (j : ℚ) * alpha ^ j
          ≤ (∑ l ∈ Finset.range j, (3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l * (1397 / 1000 : ℚ) ^ (j - l)) +
            (j : ℚ) * (1397 / 1000 : ℚ) ^ j := hsum_le
        _ ≤ ((3472911767 / 3125000000 : ℚ) * (2794 / 5597 : ℚ)) * (8391 / 2000 : ℚ) ^ j +
            (1 / 8 : ℚ) * (8391 / 2000 : ℚ) ^ j := add_le_add hsum_eq hlin_le
        _ = ((3472911767 / 3125000000 : ℚ) * (2794 / 5597 : ℚ) + 1 / 8) * (8391 / 2000 : ℚ) ^ j := by ring
        _ ≤ (3579 / 5000 : ℚ) * (8391 / 2000 : ℚ) ^ j := by
            exact mul_le_mul_of_nonneg_right hconst hCj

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
proves `|R_row[j]/2^P - gsR B i j| ≤ (71/100) * 8^j / 2^P * gsSqQ B j` and
`|MU_row[j]/2^P - gsMuQ B i j| ≤ 4 * 8^j / 2^P` for all `j < i`, AND
`|R_row[i]/2^P - gsSqQ B i| ≤ (71/100) * 8^i / 2^P * gsSqQ B (i - 1)` when `1 ≤ i`. -/
theorem fp_cholesky_reduced_err {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hi : i < k)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 50000011 / 100000000)
    (R_row MU_row : Nat → Int)
    (hR_def : ∀ j (hj : j ≤ i), R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ P -
      ∑ l ∈ Finset.range j, ((if j < i then MU j l else MU_row l) * R_row l) / ((2 : Int) ^ P))
    (hMU_def : ∀ j < i, MU_row j = (R_row j * (2 : Int) ^ P) / D j) :
    (∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        (3579 / 5000 : ℚ) * ((8391 / 2000 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤ (188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ j / (2 : ℚ) ^ P)) ∧
    (1 ≤ i → |(R_row i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤
      (3579 / 5000 : ℚ) * ((8391 / 2000 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega)) := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hpref : ∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        (3579 / 5000 : ℚ) * ((8391 / 2000 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤ (188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ j / (2 : ℚ) ^ P) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hgs_j : 0 < gsSqQ B j (by omega) := (bStar_props B inv.hdet j (by omega)).2.1
      have hR_err : |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
          (3579 / 5000 : ℚ) * ((8391 / 2000 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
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
              ∑ l : Fin j, ((3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) /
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
                  have h8 : (8391 / 2000 : ℚ) ^ l.val ≤ (8391 / 2000 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
                  have hsm : (188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
                    rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [inv.hP_big]
                  have htri : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤
                      |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| +
                      |gsMuQ B j l.val (by omega) (by omega)| := by
                    have h := abs_add_le ((MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega))
                      (gsMuQ B j l.val (by omega) (by omega))
                    rwa [sub_add_cancel] at h
                  linarith
                have hr_abs : |gsR B i l.val hi (by omega)| ≤ (50000011 / 100000000 : ℚ) * gsSqQ B l.val (by omega) := by
                  rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) (by omega), abs_mul,
                    abs_of_pos (bStar_props B inv.hdet l.val (by omega)).2.1]
                  exact mul_le_mul_of_nonneg_right (hmu_i l.val (by omega)) (bStar_props B inv.hdet l.val (by omega)).2.1.le
                have hRl := (ih l.val hlj (by omega)).1
                have hrat := fp_gsSqQ_ratio inv hlj.le hj
                have hlow := fp_gsSqQ_lower inv hj
                have ht1 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| *
                    |gsR B i l.val hi (by omega)| ≤
                    ((188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((50000011 / 100000000 : ℚ) * gsSqQ B l.val (by omega)) :=
                  mul_le_mul hM_err hr_abs (abs_nonneg _) (by positivity)
                have ht2 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| *
                    |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsR B i l.val hi (by omega)| ≤
                    (502 / 1000 : ℚ) * ((3579 / 5000 : ℚ) * ((8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) :=
                  mul_le_mul hM_abs hRl (abs_nonneg _) (by positivity)
                have ht12 : ((188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((50000011 / 100000000 : ℚ) * gsSqQ B l.val (by omega)) +
                    (502 / 1000 : ℚ) * (3579 / 5000 : ℚ) * (((8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) ≤
                    ((3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l.val * alpha ^ (j - l.val)) / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
                  have : ((188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((50000011 / 100000000 : ℚ) * gsSqQ B l.val (by omega)) +
                      (502 / 1000 : ℚ) * (3579 / 5000 : ℚ) * (((8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) =
                      ((3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega) := by ring
                  rw [this]
                  calc _ ≤ ((3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P) * (alpha ^ (j - l.val) * gsSqQ B j (by omega)) :=
                        mul_le_mul_of_nonneg_left hrat (by positivity)
                    _ = _ := by ring
                have ht3 : 1 / (2 : ℚ) ^ P ≤ (alpha ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
                  calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
                    _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ j * gsSqQ B j (by omega)) :=
                        mul_le_mul_of_nonneg_left hlow (by positivity)
                    _ = _ := by ring
                have hcomb : ((3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l.val * alpha ^ (j - l.val)) / (2 : ℚ) ^ P * gsSqQ B j (by omega) +
                    (alpha ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) =
                    ((3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) /
                      (2 : ℚ) ^ P * gsSqQ B j (by omega) := by ring
                calc _ ≤ _ := hpt
                  _ ≤ _ := by linarith [ht1, ht2, ht12, ht3, hcomb]
          have hgeom := fp_geom_sum_le (by linarith [inv.halpha_ge]) inv.halpha_le j hj1
          have hfact : ∑ l : Fin j, ((3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) /
                (2 : ℚ) ^ P * gsSqQ B j (by omega) =
              ((∑ l ∈ Finset.range j, (3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l * alpha ^ (j - l)) +
                (j : ℚ) * alpha ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
            rw [Fin.sum_univ_eq_sum_range (fun l => ((3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l * alpha ^ (j - l) + alpha ^ j) /
              (2 : ℚ) ^ P * gsSqQ B j (by omega)) j]
            rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
          rw [hfact] at hsum_le
          have hfinal : ((∑ l ∈ Finset.range j, (3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l * alpha ^ (j - l)) +
                (j : ℚ) * alpha ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) ≤
              ((3579 / 5000 : ℚ) * (8391 / 2000 : ℚ) ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) :=
            mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr hgeom) hgs_j.le
          have h71 : ((3579 / 5000 : ℚ) * (8391 / 2000 : ℚ) ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) ≤
              (3579 / 5000 : ℚ) * ((8391 / 2000 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
            have heq : ((3579 / 5000 : ℚ) * (8391 / 2000 : ℚ) ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) =
                (3579 / 5000 : ℚ) * ((8391 / 2000 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by ring
            rw [heq]
          exact hsum_le.trans (hfinal.trans h71)
      refine ⟨hR_err, ?_⟩
      -- Deduce MU_row j error via fp_quot_err
      have hD_pos := (fp_D_pos inv hj).1
      have hM_le : |gsR B i j hi (by omega) / gsSqQ B j (by omega)| ≤ 50000011 / 100000000 := by
        rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hj, mul_div_cancel_right₀ _ hgs_j.ne']
        exact hmu_i j hj
      by_cases hj0 : j = 0
      · subst hj0
        have hR0 : R_row 0 = gramMat B ⟨i, hi⟩ ⟨0, by omega⟩ * (2 : Int) ^ P := by
          simpa using hR_def 0 (Nat.zero_le i)
        have hR0eq : (R_row 0 : ℚ) / (2 : ℚ) ^ P = gsR B i 0 hi (by omega) := by
          have hch := gsR_eq_cholesky B hi (by omega : 0 < k)
          simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch
          rw [hR0, hch]; push_cast; rw [mul_div_cancel_right₀ _ hP_pos.ne']
        have hq := fp_quot_err hgs_j hD_pos
          (show |(R_row 0 : ℚ) / (2 : ℚ) ^ P - gsR B i 0 hi (by omega)| ≤ (0 : ℚ) * gsSqQ B 0 (by omega) by
            rw [hR0eq, sub_self, abs_zero]; simp)
          (inv.hD_err 0 hj) hM_le
        rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) (by omega),
          mul_div_cancel_right₀ _ hgs_j.ne'] at hq
        rw [hMU_def 0 hj]
        have hstep0 : (200 / 199 : ℚ) * (0 + 50000011 / 100000000 * (((8391 / 2000 : ℚ) ^ 0) / (2 : ℚ) ^ P)) +
            1 / (2 : ℚ) ^ P ≤ (188 / 125 : ℚ) * (((8391 / 2000 : ℚ) ^ 0) / (2 : ℚ) ^ P) := by
          rw [show (8391 / 2000 : ℚ) ^ 0 = 1 by norm_num]
          rw [show (200 / 199 : ℚ) * (0 + 50000011 / 100000000 * (1 / (2 : ℚ) ^ P)) + 1 / (2 : ℚ) ^ P =
              ((200 / 199 : ℚ) * (50000011 / 100000000) + 1) / (2 : ℚ) ^ P by ring,
            show (188 / 125 : ℚ) * (1 / (2 : ℚ) ^ P) = (188 / 125 : ℚ) / (2 : ℚ) ^ P by ring]
          rw [div_le_div_iff_of_pos_right hP_pos]
          norm_num
        exact hq.trans hstep0
      · have hj1 : 1 ≤ j := by omega
        have hq := fp_quot_err hgs_j hD_pos hR_err (inv.hD_err j hj) hM_le
        rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hj, mul_div_cancel_right₀ _ hgs_j.ne'] at hq
        rw [hMU_def j hj]
        have hCge : (8391 / 2000 : ℚ) ≤ (8391 / 2000 : ℚ) ^ j := by
          simpa using (pow_le_pow_right₀ (m := 1) (by norm_num : (1 : ℚ) ≤ 8391 / 2000) hj1)
        have h1P : 1 / (2 : ℚ) ^ P ≤ (2000 / 8391 : ℚ) * ((8391 / 2000 : ℚ) ^ j / (2 : ℚ) ^ P) := by
          rw [div_le_iff₀ hP_pos]
          have hX : (2000 / 8391 : ℚ) * ((8391 / 2000 : ℚ) ^ j / (2 : ℚ) ^ P) * (2 : ℚ) ^ P = (2000 / 8391 : ℚ) * (8391 / 2000 : ℚ) ^ j := by
            field_simp
          rw [hX]
          nlinarith
        have hX : (0 : ℚ) ≤ (8391 / 2000 : ℚ) ^ j / (2 : ℚ) ^ P := by positivity
        refine hq.trans ?_
        have hmul : |gsR B i j hi (by omega) / gsSqQ B j (by omega)| *
            ((8391 / 2000 : ℚ) ^ j / (2 : ℚ) ^ P) ≤
            (50000011 / 100000000 : ℚ) * ((8391 / 2000 : ℚ) ^ j / (2 : ℚ) ^ P) :=
          mul_le_mul_of_nonneg_right hM_le hX
        nlinarith [hmul, h1P, hX, hR_err]
  refine ⟨hpref, ?_⟩
  intro hi1
  -- Diagonal entry j = i: bound error relative to gsSqQ B (i - 1)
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
      ∑ l : Fin i, ((3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) /
        (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega) := by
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
          have h8 : (8391 / 2000 : ℚ) ^ l.val ≤ (8391 / 2000 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          have hsm : (188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
            rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [inv.hP_big]
          have htri : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P| ≤
              |(MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega)| +
              |gsMuQ B i l.val hi (by omega)| := by
            have h := abs_add_le ((MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega))
              (gsMuQ B i l.val hi (by omega))
            rwa [sub_add_cancel] at h
          linarith
        have hr_abs : |gsR B i l.val hi (by omega)| ≤ (50000011 / 100000000 : ℚ) * gsSqQ B l.val (by omega) := by
          rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hli, abs_mul,
            abs_of_pos (bStar_props B inv.hdet l.val (by omega)).2.1]
          exact mul_le_mul_of_nonneg_right (hmu_i l.val hli) (bStar_props B inv.hdet l.val (by omega)).2.1.le
        have hRl := (hpref l.val hli).1
        have hrat0 := fp_gsSqQ_ratio inv (show l.val ≤ i - 1 by omega) (by omega : i - 1 < i)
        have hrat : gsSqQ B l.val (by omega) ≤ alpha ^ (i - l.val) * gsSqQ B (i - 1) (by omega) := by
          have ha_pow : alpha ^ (i - 1 - l.val) ≤ alpha ^ (i - l.val) := pow_le_pow_right₀ inv.halpha_ge (by omega)
          exact hrat0.trans (mul_le_mul_of_nonneg_right ha_pow hgs_im1.le)
        have hlow0 := fp_gsSqQ_lower inv (by omega : i - 1 < i)
        have hlow : (1 : ℚ) ≤ alpha ^ i * gsSqQ B (i - 1) (by omega) := by
          have ha_pow : alpha ^ (i - 1) ≤ alpha ^ i := pow_le_pow_right₀ inv.halpha_ge (by omega)
          exact hlow0.trans (mul_le_mul_of_nonneg_right ha_pow hgs_im1.le)
        have ht1 : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega)| * |gsR B i l.val hi (by omega)| ≤
            ((188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((50000011 / 100000000 : ℚ) * gsSqQ B l.val (by omega)) :=
          mul_le_mul hM_err hr_abs (abs_nonneg _) (by positivity)
        have ht2 : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P| * |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsR B i l.val hi (by omega)| ≤
            (502 / 1000 : ℚ) * ((3579 / 5000 : ℚ) * ((8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) :=
          mul_le_mul hM_abs hRl (abs_nonneg _) (by positivity)
        have ht12 : ((188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((50000011 / 100000000 : ℚ) * gsSqQ B l.val (by omega)) +
            (502 / 1000 : ℚ) * (3579 / 5000 : ℚ) * (((8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) ≤
            ((3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l.val * alpha ^ (i - l.val)) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega) := by
          have : ((188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((50000011 / 100000000 : ℚ) * gsSqQ B l.val (by omega)) +
              (502 / 1000 : ℚ) * (3579 / 5000 : ℚ) * (((8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) =
              ((3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega) := by ring
          rw [this]
          calc _ ≤ ((3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P) * (alpha ^ (i - l.val) * gsSqQ B (i - 1) (by omega)) :=
                mul_le_mul_of_nonneg_left hrat (by positivity)
            _ = _ := by ring
        have ht3 : 1 / (2 : ℚ) ^ P ≤ (alpha ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) := by
          calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
            _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ i * gsSqQ B (i - 1) (by omega)) :=
                mul_le_mul_of_nonneg_left hlow (by positivity)
            _ = _ := by ring
        have hcomb : ((3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l.val * alpha ^ (i - l.val)) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega) +
            (alpha ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) =
            ((3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) /
              (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega) := by ring
        calc _ ≤ _ := hpt
          _ ≤ _ := by linarith [ht1, ht2, ht12, ht3, hcomb]
  have hgeom := fp_geom_sum_le (by linarith [inv.halpha_ge]) inv.halpha_le i hi1
  have hfact : ∑ l : Fin i, ((3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) /
        (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega) =
      ((∑ l ∈ Finset.range i, (3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l * alpha ^ (i - l)) +
        (i : ℚ) * alpha ^ i) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega) := by
    rw [Fin.sum_univ_eq_sum_range (fun l => ((3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l * alpha ^ (i - l) + alpha ^ i) /
      (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) i]
    rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [hfact] at hsum_le
  calc _ ≤ ((∑ l ∈ Finset.range i, (3472911767 / 3125000000 : ℚ) * (8391 / 2000 : ℚ) ^ l * alpha ^ (i - l)) +
        (i : ℚ) * alpha ^ i) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega) := hsum_le
    _ ≤ ((3579 / 5000 : ℚ) * (8391 / 2000 : ℚ) ^ i) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega) :=
        mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr hgeom) hgs_im1.le
    _ = (3579 / 5000 : ℚ) * ((8391 / 2000 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) := by ring

/-- Soundness of the fixed-point Lovasz test (`delta_den * (R_row i + mu2_d) < delta_num * D (i-1)`):
guarantees either exact potential drop (`< delta_swap`) or exact Lovasz condition (`≥ delta_pass`)
AND exact static diagonal error `|R_row i / 2^P - gsSqQ B i| ≤ 8^i / 2^P * gsSqQ B i`! -/
theorem fp_lovasz_sound {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hi1 : 1 ≤ i) (hi : i < k)
    {R_i MU_im1 : Int}
    (hmu_im1 : |gsMuQ B i (i - 1) hi (by omega)| ≤ 50000011 / 100000000)
    (hRi_err : |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤
      (3579 / 5000 : ℚ) * ((8391 / 2000 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega))
    (hMU_err : |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤
      (188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P))
    {delta_num delta_den : Int} (hden : 0 < delta_den) (hnum_le : delta_num ≤ delta_den)
    (halpha_def : (delta_num : ℚ) / (delta_den : ℚ) - 1 / 1000000000000 - (50000011 / 100000000 : ℚ) ^ 2 ≥ 1 / alpha) :
    let t1 : Int := (MU_im1 * MU_im1) / ((2 : Int) ^ P)
    let mu2_d : Int := (t1 * D (i - 1)) / ((2 : Int) ^ P)
    (delta_den * (R_i + mu2_d) < delta_num * D (i - 1) →
      gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
        ((delta_num : ℚ) / (delta_den : ℚ) + 1 / 1000000000000) * gsSqQ B (i - 1) (by omega)) ∧
    (delta_num * D (i - 1) ≤ delta_den * (R_i + mu2_d) →
      gsSqQ B (i - 1) (by omega) ≤ alpha * gsSqQ B i hi ∧
      |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤ ((8391 / 2000 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B i hi) := by
  intro t1 mu2_d
  have ht1_def : t1 = (MU_im1 * MU_im1) / ((2 : Int) ^ P) := rfl
  have hmu2d_def : mu2_d = (t1 * D (i - 1)) / ((2 : Int) ^ P) := rfl
  clear_value t1 mu2_d
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hdenQ : (0 : ℚ) < (delta_den : ℚ) := by exact_mod_cast hden
  have hgs_im1 : 0 < gsSqQ B (i - 1) (by omega) := (bStar_props B inv.hdet (i - 1) (by omega)).2.1
  have hD_err := inv.hD_err (i - 1) (by omega)
  have h8i : (8391 / 2000 : ℚ) ^ i ≤ (8391 / 2000 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have h8im1 : (8391 / 2000 : ℚ) ^ (i - 1) ≤ (8391 / 2000 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
  have heps : (8391 / 2000 : ℚ) ^ i / (2 : ℚ) ^ P ≤ 1 / 1000000000000000000 := by
    rw [div_le_iff₀ hP_pos]
    have hmul : (8391 / 2000 : ℚ) ^ i * 1000000000000000000 ≤ (2 : ℚ) ^ P := by
      have h2 : (8391 / 2000 : ℚ) ^ i * 1000000000000000000 ≤ (8391 / 2000 : ℚ) ^ k * 1000000000000000000 :=
        mul_le_mul_of_nonneg_right h8i (by norm_num)
      exact h2.trans inv.hP_tight
    have hdiv : (8391 / 2000 : ℚ) ^ i ≤ (2 : ℚ) ^ P / 1000000000000000000 :=
      (le_div_iff₀ (by norm_num : (0 : ℚ) < 1000000000000000000)).mpr hmul
    calc (8391 / 2000 : ℚ) ^ i ≤ (2 : ℚ) ^ P / 1000000000000000000 := hdiv
      _ = (1 / 1000000000000000000) * (2 : ℚ) ^ P := by rw [div_eq_mul_inv]; ring
  have h1P : 1 / (2 : ℚ) ^ P ≤ 1 / 1000000000000000000 := by
    have : (1 : ℚ) ≤ (8391 / 2000 : ℚ) ^ i := one_le_pow₀ (by norm_num)
    exact ((div_le_div_iff_of_pos_right hP_pos).mpr this).trans heps
  have hlow_im1 := fp_gsSqQ_lower inv (by omega : i - 1 < i)
  have ha_pow : alpha ^ (i - 1) ≤ (8391 / 2000 : ℚ) ^ i :=
    (pow_le_pow_left₀ (by linarith [inv.halpha_ge])
      (by linarith [inv.halpha_le] : alpha ≤ 8391 / 2000) (i - 1)).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 8391 / 2000) (show i - 1 ≤ i by omega))
  have h1_le_d : 1 / (2 : ℚ) ^ P ≤ (1 / 1000000000000000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
      _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ (i - 1) * gsSqQ B (i - 1) (by omega)) :=
          mul_le_mul_of_nonneg_left hlow_im1 (by positivity)
      _ = (alpha ^ (i - 1) / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) := by ring
      _ ≤ ((8391 / 2000 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) :=
          mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr ha_pow) hgs_im1.le
      _ ≤ (1 / 1000000000000000000 : ℚ) * gsSqQ B (i - 1) (by omega) := mul_le_mul_of_nonneg_right heps hgs_im1.le
  -- Bound |mu2_d / 2^P - mu^2 * d_{i-1}| <= (8/1000000000000000000) * d_{i-1}
  have hMU_sm : |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤ 4 / 1000000000000000000 := by
    have : (8391 / 2000 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P ≤ 1 / 1000000000000000000 :=
      ((div_le_div_iff_of_pos_right hP_pos).mpr h8im1).trans heps
    linarith [hMU_err]
  have hmu_abs : |(MU_im1 : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
    have htri : |(MU_im1 : ℚ) / (2 : ℚ) ^ P| ≤
        |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| +
        |gsMuQ B i (i - 1) hi (by omega)| := by
      have h := abs_add_le ((MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega))
        (gsMuQ B i (i - 1) hi (by omega))
      rwa [sub_add_cancel] at h
    linarith
  have ht1_err : |(t1 : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2| ≤ 6 / 1000000000000000000 := by
    have hp := fp_prod_term_err MU_im1 MU_im1 (gsMuQ B i (i - 1) hi (by omega)) (gsMuQ B i (i - 1) hi (by omega)) P
    dsimp only at hp
    rw [← ht1_def, ← sq] at hp
    have h1 : |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| *
        |gsMuQ B i (i - 1) hi (by omega)| ≤ (4 / 1000000000000000000 : ℚ) * (50000011 / 100000000) :=
      mul_le_mul hMU_sm hmu_im1 (abs_nonneg _) (by positivity)
    have h2 : |(MU_im1 : ℚ) / (2 : ℚ) ^ P| *
        |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤ (502 / 1000 : ℚ) * (4 / 1000000000000000000) :=
      mul_le_mul hmu_abs hMU_sm (abs_nonneg _) (by positivity)
    linarith [hp, h1, h2, h1P]
  have ht1_abs : |(t1 : ℚ) / (2 : ℚ) ^ P| ≤ 3 / 10 := by
    have hsq : |(gsMuQ B i (i - 1) hi (by omega)) ^ 2| ≤ (50000011 / 100000000 : ℚ) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hmu_im1 2
    have htri : |(t1 : ℚ) / (2 : ℚ) ^ P| ≤
        |(t1 : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2| +
        |(gsMuQ B i (i - 1) hi (by omega)) ^ 2| := by
      have h := abs_add_le ((t1 : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2)
        ((gsMuQ B i (i - 1) hi (by omega)) ^ 2)
      rwa [sub_add_cancel] at h
    linarith
  have hmu2d_err : |(mu2_d : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega)| ≤
      (8 / 1000000000000000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    have hp := fp_prod_term_err t1 (D (i - 1)) ((gsMuQ B i (i - 1) hi (by omega)) ^ 2) (gsSqQ B (i - 1) (by omega)) P
    dsimp only at hp
    rw [← hmu2d_def, abs_of_pos hgs_im1] at hp
    have hD_sm : |(D (i - 1) : ℚ) / (2 : ℚ) ^ P - gsSqQ B (i - 1) (by omega)| ≤
        (1 / 1000000000000000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
      have : (8391 / 2000 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P ≤ 1 / 1000000000000000000 :=
        ((div_le_div_iff_of_pos_right hP_pos).mpr h8im1).trans heps
      exact hD_err.trans (mul_le_mul_of_nonneg_right this hgs_im1.le)
    have h1 := mul_le_mul_of_nonneg_right ht1_err hgs_im1.le
    have h2 := mul_le_mul ht1_abs hD_sm (abs_nonneg _) (by positivity)
    linarith [hp, h1, h2, h1_le_d]
  have hRi_sm : |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤ (1 / 1000000000000000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    have hcoef : (3579 / 5000 : ℚ) * ((8391 / 2000 : ℚ) ^ i / (2 : ℚ) ^ P) ≤ (3579 / 5000 : ℚ) * (1 / 1000000000000000000) :=
      mul_le_mul_of_nonneg_left heps (by norm_num)
    have hsmall : (3579 / 5000 : ℚ) * (1 / 1000000000000000000) ≤ 1 / 1000000000000000000 := by norm_num
    exact hRi_err.trans (mul_le_mul_of_nonneg_right (hcoef.trans hsmall) hgs_im1.le)
  have hD_sm : |(D (i - 1) : ℚ) / (2 : ℚ) ^ P - gsSqQ B (i - 1) (by omega)| ≤
      (1 / 1000000000000000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    have : (8391 / 2000 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P ≤ 1 / 1000000000000000000 :=
      ((div_le_div_iff_of_pos_right hP_pos).mpr h8im1).trans heps
    exact hD_err.trans (mul_le_mul_of_nonneg_right this hgs_im1.le)
  have hdel_le : (delta_num : ℚ) / (delta_den : ℚ) ≤ 1 :=
    (div_le_one hdenQ).mpr (by exact_mod_cast hnum_le)
  have hpos_del : (0 : ℚ) ≤ (delta_num : ℚ) / (delta_den : ℚ) := by
    have halpha_pos : (0 : ℚ) < alpha := by linarith [inv.halpha_ge]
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
        (1 / 1000000000000000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
      have hm := mul_le_mul_of_nonneg_left (show (D (i - 1) : ℚ) / (2 : ℚ) ^ P ≤
        gsSqQ B (i - 1) (by omega) + (1 / 1000000000000000000 : ℚ) * gsSqQ B (i - 1) (by omega) by linarith [h3.2]) hpos_del
      have hm2 := mul_le_mul_of_nonneg_right hdel_le (show (0 : ℚ) ≤ (1 / 1000000000000000000 : ℚ) * gsSqQ B (i - 1) (by omega) by positivity)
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
        (1 / 1000000000000000000 : ℚ) * gsSqQ B (i - 1) (by omega) ≤
        ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by
      have hm := mul_le_mul_of_nonneg_left (show gsSqQ B (i - 1) (by omega) -
        (1 / 1000000000000000000 : ℚ) * gsSqQ B (i - 1) (by omega) ≤ (D (i - 1) : ℚ) / (2 : ℚ) ^ P by linarith [h3.1]) hpos_del
      have hm2 := mul_le_mul_of_nonneg_right hdel_le (show (0 : ℚ) ≤ (1 / 1000000000000000000 : ℚ) * gsSqQ B (i - 1) (by omega) by positivity)
      linarith
    have hlov_exact : ((delta_num : ℚ) / (delta_den : ℚ) - 1 / 1000000000000) * gsSqQ B (i - 1) (by omega) ≤
        gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) := by
      linarith
    have hmu_sq : (gsMuQ B i (i - 1) hi (by omega)) ^ 2 ≤ (50000011 / 100000000 : ℚ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hmu_im1 2
    have hmu_sq_d := mul_le_mul_of_nonneg_right hmu_sq hgs_im1.le
    have halp_d := mul_le_mul_of_nonneg_right halpha_def hgs_im1.le
    have hratio : (1 / alpha) * gsSqQ B (i - 1) (by omega) ≤ gsSqQ B i hi := by linarith
    have halpha_pos : (0 : ℚ) < alpha := by linarith [inv.halpha_ge]
    have hlov_out : gsSqQ B (i - 1) (by omega) ≤ alpha * gsSqQ B i hi := by
      have h := mul_le_mul_of_nonneg_left hratio halpha_pos.le
      rw [← mul_assoc, mul_one_div_cancel halpha_pos.ne', one_mul] at h
      exact h
    refine ⟨hlov_out, ?_⟩
    have h71a : (3579 / 5000 : ℚ) * alpha ≤ 1 := by linarith [inv.halpha_le]
    calc |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi|
        ≤ (3579 / 5000 : ℚ) * ((8391 / 2000 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) := hRi_err
      _ ≤ (3579 / 5000 : ℚ) * ((8391 / 2000 : ℚ) ^ i / (2 : ℚ) ^ P) * (alpha * gsSqQ B i hi) :=
          mul_le_mul_of_nonneg_left hlov_out (by positivity)
      _ = ((3579 / 5000 : ℚ) * alpha) * (((8391 / 2000 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B i hi) := by ring
      _ ≤ 1 * (((8391 / 2000 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B i hi) :=
          mul_le_mul_of_nonneg_right h71a (mul_nonneg (by positivity) (bStar_props B inv.hdet i hi).2.1.le)
      _ = ((8391 / 2000 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B i hi := one_mul _

-- =====================================================================
-- 3. Unreduced Cholesky pass error bound (pure ℚ, zero Real.sqrt)
-- =====================================================================

/-- Pure-`ℚ` Cauchy-Schwarz bound on `|gsR B i l|` and `|gsMuQ B i l|` using `alpha ≤ 7/5 < (6/5)^2`. -/
theorem fp_gsR_abs_le {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hi : i < k) {S1 : ℚ} (hS1 : 1 ≤ S1) (hrow : rowSqQ B i hi ≤ S1 ^ 2)
    {l : Nat} (hl : l < i) :
    |gsR B i l hi (by omega)| ≤ S1 * (119 / 100 : ℚ) ^ l * gsSqQ B l (by omega) ∧
    |gsMuQ B i l hi (by omega)| ≤ S1 * (119 / 100 : ℚ) ^ l := by
  have hik : i ≤ k := inv.hi
  have hgs_l : 0 < gsSqQ B l (by omega) := (bStar_props B inv.hdet l (by omega)).2.1
  have hcs := gsR_sq_le_rowSqQ_mul_gsSqQ B hi (by omega : l < k)
  have hlow := fp_gsSqQ_lower inv hl
  have halp_sq : alpha ≤ (119 / 100 : ℚ) ^ 2 := by linarith [inv.halpha_le]
  have hpow : alpha ^ l ≤ ((119 / 100 : ℚ) ^ l) ^ 2 := by
    calc alpha ^ l ≤ ((119 / 100 : ℚ) ^ 2) ^ l := pow_le_pow_left₀ (by linarith [inv.halpha_ge]) halp_sq l
      _ = ((119 / 100 : ℚ) ^ l) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have h1_le : (1 : ℚ) ≤ ((119 / 100 : ℚ) ^ l) ^ 2 * gsSqQ B l (by omega) :=
    hlow.trans (mul_le_mul_of_nonneg_right hpow hgs_l.le)
  have hsq : (gsR B i l hi (by omega)) ^ 2 ≤ (S1 * (119 / 100 : ℚ) ^ l * gsSqQ B l (by omega)) ^ 2 := by
    calc (gsR B i l hi (by omega)) ^ 2
        ≤ rowSqQ B i hi * gsSqQ B l (by omega) := hcs
      _ ≤ S1 ^ 2 * gsSqQ B l (by omega) := mul_le_mul_of_nonneg_right hrow hgs_l.le
      _ = S1 ^ 2 * (1 * gsSqQ B l (by omega)) := by ring
      _ ≤ S1 ^ 2 * ((((119 / 100 : ℚ) ^ l) ^ 2 * gsSqQ B l (by omega)) * gsSqQ B l (by omega)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le hgs_l.le) (by positivity)
      _ = (S1 * (119 / 100 : ℚ) ^ l * gsSqQ B l (by omega)) ^ 2 := by ring
  have hrhs_nn : 0 ≤ S1 * (119 / 100 : ℚ) ^ l * gsSqQ B l (by omega) :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) hgs_l.le
  have hR_abs : |gsR B i l hi (by omega)| ≤ S1 * (119 / 100 : ℚ) ^ l * gsSqQ B l (by omega) := by
    have h := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hrhs_nn] at h
  refine ⟨hR_abs, ?_⟩
  have hmu_eq : gsMuQ B i l hi (by omega) = gsR B i l hi (by omega) / gsSqQ B l (by omega) := by
    rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hl, mul_div_cancel_right₀ _ hgs_l.ne']
  rw [hmu_eq, abs_div, abs_of_pos hgs_l, div_le_iff₀ hgs_l]
  exact hR_abs

private theorem unred_lin_3 : ∀ m : Nat, 3 ≤ m → (m : ℚ) * (279400 / 998529 : ℚ) ^ m ≤ 1 / 15 := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro hm
    by_cases hm2 : m = 2
    · subst hm2; norm_num
    · have hm_ge : 3 ≤ m := by omega
      have ihm := ih hm_ge
      have hmq : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm_ge
      have hstep : ((m + 1 : Nat) : ℚ) * (279400 / 998529 : ℚ) ^ (m + 1) ≤ (m : ℚ) * (279400 / 998529 : ℚ) ^ m := by
        rw [pow_succ]
        have hrat : ((m : ℚ) + 1) * (279400 / 998529) ≤ (m : ℚ) := by nlinarith
        have hpow_nn : (0 : ℚ) ≤ (279400 / 998529 : ℚ) ^ m := by positivity
        calc ((m + 1 : Nat) : ℚ) * ((279400 / 998529 : ℚ) ^ m * (279400 / 998529))
            = (((m : ℚ) + 1) * (279400 / 998529)) * (279400 / 998529 : ℚ) ^ m := by push_cast; ring
          _ ≤ (m : ℚ) * (279400 / 998529 : ℚ) ^ m := mul_le_mul_of_nonneg_right hrat hpow_nn
      linarith

private theorem unred_geom_base (j : Nat) :
    ∑ l ∈ Finset.range j, (998529 / 200000 : ℚ) ^ l * (1397 / 1000 : ℚ) ^ (j - l) =
      (279400 / 719129 : ℚ) * ((998529 / 200000 : ℚ) ^ j - (1397 / 1000 : ℚ) ^ j) := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hshift : ∑ l ∈ Finset.range m, (998529 / 200000 : ℚ) ^ l * (1397 / 1000 : ℚ) ^ (m + 1 - l) =
        (1397 / 1000 : ℚ) * ∑ l ∈ Finset.range m, (998529 / 200000 : ℚ) ^ l * (1397 / 1000 : ℚ) ^ (m - l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlm : l < m := Finset.mem_range.mp hl
      rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ]; ring
    rw [hshift, ih, show m + 1 - m = 1 by omega, pow_one, pow_succ, pow_succ]; ring

/-- Geometric sum contraction for unreduced Cholesky error with base `27/5`:
`∑_{l<j} (8/5 + 251/625) * (27/5)^l * alpha^(j - l) + j * alpha^j ≤ (4/5) * (27/5)^j`. -/
theorem fp_unred_geom_sum_le {alpha : ℚ} (ha_nn : 0 ≤ alpha) (ha_le : alpha ≤ 1397 / 1000) :
    ∀ j : Nat, 1 ≤ j →
      (∑ l ∈ Finset.range j, ((188 / 125 : ℚ) * (998529 / 200000 : ℚ) ^ l + (502 / 1000 : ℚ) * (998529 / 200000 : ℚ) ^ l) * alpha ^ (j - l)) +
        (j : ℚ) * alpha ^ j ≤ (9 / 10 : ℚ) * (998529 / 200000 : ℚ) ^ j := by
  intro j hj
  have hK_eq : ∀ l : Nat, ((188 / 125 : ℚ) * (998529 / 200000 : ℚ) ^ l + (502 / 1000 : ℚ) * (998529 / 200000 : ℚ) ^ l) =
      (1003 / 500 : ℚ) * (998529 / 200000 : ℚ) ^ l := by
    intro l; ring
  have hsum_eq : ∑ l ∈ Finset.range j, ((188 / 125 : ℚ) * (998529 / 200000 : ℚ) ^ l + (502 / 1000 : ℚ) * (998529 / 200000 : ℚ) ^ l) * alpha ^ (j - l) =
      ∑ l ∈ Finset.range j, (1003 / 500 : ℚ) * (998529 / 200000 : ℚ) ^ l * alpha ^ (j - l) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hK_eq l]
  rw [hsum_eq]
  have hsum_mono : ∑ l ∈ Finset.range j, (1003 / 500 : ℚ) * (998529 / 200000 : ℚ) ^ l * alpha ^ (j - l) ≤
      ∑ l ∈ Finset.range j, (1003 / 500 : ℚ) * (998529 / 200000 : ℚ) ^ l * (1397 / 1000 : ℚ) ^ (j - l) :=
    Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn ha_le _) (by positivity)
  have hlin_mono : (j : ℚ) * alpha ^ j ≤ (j : ℚ) * (1397 / 1000 : ℚ) ^ j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn ha_le _) (Nat.cast_nonneg _)
  have hsum_le := add_le_add hsum_mono hlin_mono
  by_cases hj1 : j = 1
  · subst hj1
    have hsum1 : ∑ l ∈ Finset.range 1, (1003 / 500 : ℚ) * (998529 / 200000 : ℚ) ^ l * alpha ^ (1 - l) =
        (1003 / 500 : ℚ) * alpha := by
      norm_num [Finset.sum_range_one]
    rw [hsum1]
    have ha1 : alpha ^ 1 = alpha := pow_one alpha
    rw [ha1]
    norm_num
    nlinarith [ha_nn, ha_le]
  · by_cases hj2 : j = 2
    · subst hj2
      have hsum2 : ∑ l ∈ Finset.range 2, (1003 / 500 : ℚ) * (998529 / 200000 : ℚ) ^ l * alpha ^ (2 - l) =
          (1003 / 500 : ℚ) * (alpha ^ 2 + (998529 / 200000 : ℚ) * alpha) := by
        norm_num [Finset.sum_range_succ]; ring
      rw [hsum2]
      have hbracket : (1003 / 500 : ℚ) * (alpha ^ 2 + (998529 / 200000 : ℚ) * alpha) ≤
          (1003 / 500 : ℚ) * (((1397 / 1000 : ℚ) ^ 2) + (998529 / 200000 : ℚ) * (1397 / 1000)) := by
        have ha2 := pow_le_pow_left₀ ha_nn ha_le 2
        have hmul : (998529 / 200000 : ℚ) * alpha ≤ (998529 / 200000 : ℚ) * (1397 / 1000) :=
          mul_le_mul_of_nonneg_left ha_le (by norm_num)
        nlinarith
      have hlin2 : (2 : ℚ) * alpha ^ 2 ≤ 2 * (1397 / 1000 : ℚ) ^ 2 := by
        have ha2 := pow_le_pow_left₀ ha_nn ha_le 2; linarith
      have hrhs : (1003 / 500 : ℚ) * (((1397 / 1000 : ℚ) ^ 2) + (998529 / 200000 : ℚ) * (1397 / 1000)) + 2 * (1397 / 1000 : ℚ) ^ 2 ≤
          (9 / 10 : ℚ) * (998529 / 200000 : ℚ) ^ 2 := by norm_num
      push_cast
      linarith [hbracket, hlin2, hrhs]
    · have hj3 : 3 ≤ j := by omega
      have hgeom_base := unred_geom_base j
      have hsum_eq2 : ∑ l ∈ Finset.range j, (1003 / 500 : ℚ) * (998529 / 200000 : ℚ) ^ l * (1397 / 1000 : ℚ) ^ (j - l) ≤
          ((1003 / 500 : ℚ) * (279400 / 719129 : ℚ)) * (998529 / 200000 : ℚ) ^ j := by
        have h1 : ∀ l, (1003 / 500 : ℚ) * (998529 / 200000 : ℚ) ^ l * (1397 / 1000 : ℚ) ^ (j - l) =
            (1003 / 500 : ℚ) * ((998529 / 200000 : ℚ) ^ l * (1397 / 1000 : ℚ) ^ (j - l)) := fun l => by ring
        simp only [h1]
        rw [← Finset.mul_sum, hgeom_base]
        have hpow_nn : (0 : ℚ) ≤ (1397 / 1000 : ℚ) ^ j := by positivity
        have hBj_nn : (0 : ℚ) ≤ (998529 / 200000 : ℚ) ^ j := by positivity
        nlinarith
      have hlin_le : (j : ℚ) * (1397 / 1000 : ℚ) ^ j ≤ (1 / 15 : ℚ) * (998529 / 200000 : ℚ) ^ j := by
        have hx : (1397 / 1000 : ℚ) ^ j = (279400 / 998529 : ℚ) ^ j * (998529 / 200000 : ℚ) ^ j := by
          rw [← mul_pow]; norm_num
        rw [hx]
        have hm := unred_lin_3 j hj3
        have hB : (0 : ℚ) ≤ (998529 / 200000 : ℚ) ^ j := by positivity
        nlinarith
      have hconst : (1003 / 500 : ℚ) * (279400 / 719129 : ℚ) + 1 / 15 ≤ (9 / 10 : ℚ) := by norm_num
      have hBj : (0 : ℚ) ≤ (998529 / 200000 : ℚ) ^ j := by positivity
      calc (∑ l ∈ Finset.range j, (1003 / 500 : ℚ) * (998529 / 200000 : ℚ) ^ l * alpha ^ (j - l)) +
            (j : ℚ) * alpha ^ j
          ≤ (∑ l ∈ Finset.range j, (1003 / 500 : ℚ) * (998529 / 200000 : ℚ) ^ l * (1397 / 1000 : ℚ) ^ (j - l)) +
            (j : ℚ) * (1397 / 1000 : ℚ) ^ j := hsum_le
        _ ≤ ((1003 / 500 : ℚ) * (279400 / 719129 : ℚ)) * (998529 / 200000 : ℚ) ^ j +
            (1 / 15 : ℚ) * (998529 / 200000 : ℚ) ^ j := add_le_add hsum_eq2 hlin_le
        _ = ((1003 / 500 : ℚ) * (279400 / 719129 : ℚ) + 1 / 15) * (998529 / 200000 : ℚ) ^ j := by ring
        _ ≤ (9 / 10 : ℚ) * (998529 / 200000 : ℚ) ^ j := mul_le_mul_of_nonneg_right hconst hBj

/-- Fixed-point Cholesky pass on an UNREDUCED row `i` (`rowSqQ B i ≤ S1^2`, `1 ≤ S1`):
proves `|R_row[j]/2^P - gsR B i j| ≤ (10^j * S1 / 2^P) * gsSqQ B j` and
`|MU_row[j]/2^P - gsMuQ B i j| ≤ 4 * (10^j * S1 / 2^P)` for all `j < i`. -/
theorem fp_cholesky_unreduced_err {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hi : i < k) {S1 : ℚ} (hS1 : 1 ≤ S1) (hrow : rowSqQ B i hi ≤ S1 ^ 2)
    (R_row MU_row : Nat → Int)
    (hR_def : ∀ j (hj : j < i), R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ P -
      ∑ l ∈ Finset.range j, (MU j l * R_row l) / ((2 : Int) ^ P))
    (hMU_def : ∀ j < i, MU_row j = (R_row j * (2 : Int) ^ P) / D j) :
    ∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        ((998529 / 200000 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤
        3 * ((998529 / 200000 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) := by
  have hik : i ≤ k := inv.hi
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hS1_pos : (0 : ℚ) < S1 := by linarith
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hgs_j : 0 < gsSqQ B j (by omega) := (bStar_props B inv.hdet j (by omega)).2.1
    have hR_err : |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        ((998529 / 200000 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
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
            ∑ l : Fin j, (((188 / 125 : ℚ) * (998529 / 200000 : ℚ) ^ l.val + (502 / 1000 : ℚ) * (998529 / 200000 : ℚ) ^ l.val) * alpha ^ (j - l.val) +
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
                have h8 : (8391 / 2000 : ℚ) ^ l.val ≤ (8391 / 2000 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
                have hsm : (188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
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
                  ((188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * (S1 * (119 / 100 : ℚ) ^ l.val * gsSqQ B l.val (by omega)) :=
                mul_le_mul hM_err hr_abs (abs_nonneg _) (by positivity)
              have ht2 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| *
                  |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsR B i l.val hi (by omega)| ≤
                  (502 / 1000 : ℚ) * (((998529 / 200000 : ℚ) ^ l.val * S1 / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) :=
                mul_le_mul hM_abs hRl (abs_nonneg _) (by positivity)
              have h86 : (8391 / 2000 : ℚ) ^ l.val * (119 / 100 : ℚ) ^ l.val = (998529 / 200000 : ℚ) ^ l.val := by
                rw [← mul_pow]; norm_num
              have ht12 : ((188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * (S1 * (119 / 100 : ℚ) ^ l.val * gsSqQ B l.val (by omega)) +
                  (502 / 1000 : ℚ) * (((998529 / 200000 : ℚ) ^ l.val * S1 / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) ≤
                  (((188 / 125 : ℚ) * (998529 / 200000 : ℚ) ^ l.val + (502 / 1000 : ℚ) * (998529 / 200000 : ℚ) ^ l.val) * alpha ^ (j - l.val)) *
                    S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
                have heq : ((188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * (S1 * (119 / 100 : ℚ) ^ l.val * gsSqQ B l.val (by omega)) +
                    (502 / 1000 : ℚ) * (((998529 / 200000 : ℚ) ^ l.val * S1 / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) =
                    (((188 / 125 : ℚ) * (998529 / 200000 : ℚ) ^ l.val + (502 / 1000 : ℚ) * (998529 / 200000 : ℚ) ^ l.val) * S1 / (2 : ℚ) ^ P) *
                      gsSqQ B l.val (by omega) := by
                  rw [← h86]; ring
                rw [heq]
                calc _ ≤ (((188 / 125 : ℚ) * (998529 / 200000 : ℚ) ^ l.val + (502 / 1000 : ℚ) * (998529 / 200000 : ℚ) ^ l.val) * S1 / (2 : ℚ) ^ P) *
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
              have hcomb : (((188 / 125 : ℚ) * (998529 / 200000 : ℚ) ^ l.val + (502 / 1000 : ℚ) * (998529 / 200000 : ℚ) ^ l.val) * alpha ^ (j - l.val)) *
                    S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) +
                    (alpha ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) =
                  (((188 / 125 : ℚ) * (998529 / 200000 : ℚ) ^ l.val + (502 / 1000 : ℚ) * (998529 / 200000 : ℚ) ^ l.val) * alpha ^ (j - l.val) +
                    alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by ring
              calc _ ≤ _ := hpt
                _ ≤ _ := by linarith [ht1, ht2, ht12, ht3, hcomb]
        have hgeom := fp_unred_geom_sum_le (by linarith [inv.halpha_ge]) inv.halpha_le j hj1
        have hfact : ∑ l : Fin j, (((188 / 125 : ℚ) * (998529 / 200000 : ℚ) ^ l.val + (502 / 1000 : ℚ) * (998529 / 200000 : ℚ) ^ l.val) * alpha ^ (j - l.val) +
              alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) =
            ((∑ l ∈ Finset.range j, ((188 / 125 : ℚ) * (998529 / 200000 : ℚ) ^ l + (502 / 1000 : ℚ) * (998529 / 200000 : ℚ) ^ l) * alpha ^ (j - l)) +
              (j : ℚ) * alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
          rw [Fin.sum_univ_eq_sum_range (fun l => (((188 / 125 : ℚ) * (998529 / 200000 : ℚ) ^ l + (502 / 1000 : ℚ) * (998529 / 200000 : ℚ) ^ l) *
            alpha ^ (j - l) + alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega)) j]
          rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hfact] at hsum_le
        calc _ ≤ ((∑ l ∈ Finset.range j, ((188 / 125 : ℚ) * (998529 / 200000 : ℚ) ^ l + (502 / 1000 : ℚ) * (998529 / 200000 : ℚ) ^ l) * alpha ^ (j - l)) +
              (j : ℚ) * alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := hsum_le
          _ ≤ ((998529 / 200000 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
              have hmul := mul_le_mul_of_nonneg_right hgeom hS1_pos.le
              have hstep := mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr hmul) hgs_j.le
              refine hstep.trans ?_
              have h13 : ((9 / 10 : ℚ) * (998529 / 200000 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) ≤
                  ((998529 / 200000 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) := by
                rw [div_le_div_iff_of_pos_right hP_pos]
                have hpow : (0 : ℚ) ≤ (998529 / 200000 : ℚ) ^ j := by positivity
                nlinarith [hS1_pos, hpow]
              exact mul_le_mul_of_nonneg_right h13 hgs_j.le
    refine ⟨hR_err, ?_⟩
    have hD_pos := (fp_D_pos inv hj).1
    have hmu_le := (fp_gsR_abs_le inv hi hS1 hrow hj).2
    have hM_le : |gsR B i j hi (by omega) / gsSqQ B j (by omega)| ≤ S1 * (119 / 100 : ℚ) ^ j := by
      rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hj, mul_div_cancel_right₀ _ hgs_j.ne']
      exact hmu_le
    have hq := fp_quot_err hgs_j hD_pos hR_err (inv.hD_err j hj) hM_le
    rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hj, mul_div_cancel_right₀ _ hgs_j.ne'] at hq
    by_cases hj0 : j = 0
    · subst hj0
      have hR0 : R_row 0 = gramMat B ⟨i, hi⟩ ⟨0, by omega⟩ * (2 : Int) ^ P := by
        simpa using hR_def 0 hj
      have hR0eq : (R_row 0 : ℚ) / (2 : ℚ) ^ P = gsR B i 0 hi (by omega) := by
        have hch := gsR_eq_cholesky B hi (by omega : 0 < k)
        simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch
        rw [hR0, hch]; push_cast; rw [mul_div_cancel_right₀ _ hP_pos.ne']
      have hq0 := fp_quot_err hgs_j hD_pos
        (show |(R_row 0 : ℚ) / (2 : ℚ) ^ P - gsR B i 0 hi (by omega)| ≤ (0 : ℚ) * gsSqQ B 0 (by omega) by
          rw [hR0eq, sub_self, abs_zero]; simp)
        (inv.hD_err 0 hj) hM_le
      rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) (by omega),
        mul_div_cancel_right₀ _ hgs_j.ne'] at hq0
      rw [hMU_def 0 hj]
      have hstep0 : (200 / 199 : ℚ) * (0 + S1 * (119 / 100 : ℚ) ^ 0 * ((8391 / 2000 : ℚ) ^ 0 / (2 : ℚ) ^ P)) +
          1 / (2 : ℚ) ^ P ≤ 3 * ((998529 / 200000 : ℚ) ^ 0 * S1 / (2 : ℚ) ^ P) := by
        have hpow1 : (1 : ℚ) ≤ (2 : ℚ) ^ P := by
          have h1n : (1 : Nat) ≤ 2 ^ P := Nat.one_le_pow _ _ (by decide)
          exact_mod_cast h1n
        rw [show (200 / 199 : ℚ) * (0 + S1 * (119 / 100 : ℚ) ^ 0 * ((8391 / 2000 : ℚ) ^ 0 / (2 : ℚ) ^ P)) +
            1 / (2 : ℚ) ^ P = (S1 * (200 / 199 : ℚ) + 1) / (2 : ℚ) ^ P by norm_num; ring,
          show (3 : ℚ) * ((998529 / 200000 : ℚ) ^ 0 * S1 / (2 : ℚ) ^ P) = (3 * S1) / (2 : ℚ) ^ P by norm_num; ring]
        rw [div_le_div_iff_of_pos_right hP_pos]
        nlinarith [hS1]
      exact hq0.trans hstep0
    · have hj1 : 1 ≤ j := by omega
      have h86 : (119 / 100 : ℚ) ^ j * (8391 / 2000 : ℚ) ^ j ≤ (998529 / 200000 : ℚ) ^ j := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have hprod_le : S1 * (119 / 100 : ℚ) ^ j * ((8391 / 2000 : ℚ) ^ j / (2 : ℚ) ^ P) ≤ (998529 / 200000 : ℚ) ^ j * S1 / (2 : ℚ) ^ P := by
        have heq : S1 * (119 / 100 : ℚ) ^ j * ((8391 / 2000 : ℚ) ^ j / (2 : ℚ) ^ P) =
            ((119 / 100 : ℚ) ^ j * (8391 / 2000 : ℚ) ^ j) * S1 / (2 : ℚ) ^ P := by ring
        rw [heq]
        exact (div_le_div_iff_of_pos_right hP_pos).mpr (mul_le_mul_of_nonneg_right h86 hS1_pos.le)
      have h1P : 1 / (2 : ℚ) ^ P ≤ (200000 / 998529 : ℚ) * ((998529 / 200000 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) := by
        rw [div_le_iff₀ hP_pos]
        have hge : (998529 / 200000 : ℚ) ≤ (998529 / 200000 : ℚ) ^ j * S1 := by
          have h1 : (998529 / 200000 : ℚ) ≤ (998529 / 200000 : ℚ) ^ j := by
            simpa using (pow_le_pow_right₀ (m := 1) (by norm_num : (1 : ℚ) ≤ 998529 / 200000) (by omega : 1 ≤ j))
          calc (998529 / 200000 : ℚ) = (998529 / 200000 : ℚ) * 1 := by ring
            _ ≤ (998529 / 200000 : ℚ) ^ j * S1 := mul_le_mul h1 hS1 (by norm_num) (by positivity)
        have heq : (200000 / 998529 : ℚ) * ((998529 / 200000 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * (2 : ℚ) ^ P =
            (200000 / 998529 : ℚ) * ((998529 / 200000 : ℚ) ^ j * S1) := by field_simp
        rw [heq]
        nlinarith [hge]
      have hX : (0 : ℚ) ≤ (998529 / 200000 : ℚ) ^ j * S1 / (2 : ℚ) ^ P := by positivity
      rw [hMU_def j hj]
      refine hq.trans ?_
      nlinarith [hprod_le, h1P, hX, hR_err]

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
    (hmu_a : ∀ l (hl : l < a), |gsMuQ B a l ha (by omega)| ≤ 50000011 / 100000000) :
    rowSqQ B a ha ≤ (1 + (a : ℚ)) * M_sq := by
  rw [rowSqQ_eq_gsSqQ_add_sum B hdet ha]
  have hterm : ∑ l : Fin a, (gsMuQ B a l.val ha (by omega)) ^ 2 * gsSqQ B l.val (by omega) ≤
      ∑ _l : Fin a, M_sq := by
    refine Finset.sum_le_sum fun l _ => ?_
    have hmu_sq : (gsMuQ B a l.val ha (by omega)) ^ 2 ≤ 1 := by
      have h1 : (gsMuQ B a l.val ha (by omega)) ^ 2 ≤ (50000011 / 100000000 : ℚ) ^ 2 := by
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
under `1000000000000000000 * 10^k * S1 ≤ 2^P`, proves:
1. Same row lattice, preserved determinant, all rows `< i` unchanged, all `gsSqQ` unchanged.
2. Every quotient `|q_j| ≤ 3 * (48/25)^i * S1` and every intermediate entry `|B_cur[i][c]| ≤ 6 * (48/25)^i * S1^2`.
3. Final reduced row satisfies `∀ l < i, |gsMuQ B_fin i l| ≤ 50000011 / 100000000`. -/
theorem fp_size_reduce_correct {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hi : i < k) (hP1 : 1 ≤ P) {S1 : ℚ} (hS1 : 1 ≤ S1)
    (hP_unred : 47000000 * (998529 / 200000 : ℚ) ^ k * S1 ≤ (2 : ℚ) ^ P)
    (hrows_S1 : ∀ a (ha : a ≤ i), rowSqQ B a (by omega) ≤ S1 ^ 2)
    (MU_row : Nat → Int)
    (hMU_init : ∀ l (hl : l < i),
      |(MU_row l : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l hi (by omega)| ≤
        3 * ((998529 / 200000 : ℚ) ^ l * S1 / (2 : ℚ) ^ P)) :
    let res := fpSizeReduceLoop MU i P hi i (B, MU_row)
    SameRowLat res.1 B ∧
    (Matrix.of res.1).det = (Matrix.of B).det ∧
    (∀ a (ha : a < i), res.1 ⟨a, by omega⟩ = B ⟨a, by omega⟩) ∧
    (∀ l (hl : l < i), |gsMuQ res.1 i l hi (by omega)| ≤ 50000011 / 100000000) := by
  have hik : i ≤ k := inv.hi
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  let U0 : ℚ := S1 * (119 / 100 : ℚ) ^ i + 2
  have hU0_pos : 0 < U0 := by dsimp only [U0]; positivity
  have hU0_le : U0 ≤ 3 * S1 * (119 / 100 : ℚ) ^ i := by
    have h65 : (1 : ℚ) ≤ (119 / 100 : ℚ) ^ i := one_le_pow₀ (by norm_num)
    have hmul : (1 : ℚ) ≤ S1 * (119 / 100 : ℚ) ^ i := by
      calc (1 : ℚ) = 1 * 1 := by ring
        _ ≤ S1 * (119 / 100 : ℚ) ^ i := mul_le_mul hS1 h65 (by norm_num) (by linarith)
    dsimp only [U0]; linarith
  -- Inductive loop invariant parameterized by remaining index `rem` (`0 ≤ rem ≤ i`), with `m = i - rem` steps done.
  have hloop : ∀ rem (hrem : rem ≤ i) (B_cur : Fin k → Fin k → Int) (MU_cur : Nat → Int),
      SameRowLat B_cur B →
      (Matrix.of B_cur).det = (Matrix.of B).det →
      (∀ a (ha : a < i), B_cur ⟨a, by omega⟩ = B ⟨a, by omega⟩) →
      (∀ t (ht1 : rem ≤ t) (ht2 : t < i), |gsMuQ B_cur i t hi (by omega)| ≤ 50000011 / 100000000) →
      (∀ l (hl : l < rem), |gsMuQ B_cur i l hi (by omega)| + 2 ≤ (1501 / 1000 : ℚ) ^ (i - rem) * U0) →
      (∀ l (hl : l < rem),
        |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| ≤
          3 * ((998529 / 200000 : ℚ) ^ l * S1 / (2 : ℚ) ^ P) +
            (1504 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (i - rem) - 1) * U0 * ((8391 / 2000 : ℚ) ^ l / (2 : ℚ) ^ P)) →
      let res := fpSizeReduceLoop MU i P hi rem (B_cur, MU_cur)
      SameRowLat res.1 B ∧
      (Matrix.of res.1).det = (Matrix.of B).det ∧
      (∀ a (ha : a < i), res.1 ⟨a, by omega⟩ = B ⟨a, by omega⟩) ∧
      (∀ l (hl : l < i), |gsMuQ res.1 i l hi (by omega)| ≤ 50000011 / 100000000) := by
    intro rem
    induction rem with
    | zero =>
      intro _ B_cur MU_cur hlat hdet_cur hpref hred _ _
      exact ⟨hlat, hdet_cur, hpref, fun l hl => hred l (Nat.zero_le l) hl⟩
    | succ j ih =>
      intro hj1 B_cur MU_cur hlat hdet_cur hpref hred hmag herr
      have hji : j < i := by omega
      have hdet_nz : (Matrix.of B_cur).det ≠ 0 := by rw [hdet_cur]; exact inv.hdet
      -- All rows < i in B_cur equal B, so gsMuQ B_cur j l = gsMuQ B j l for l < j < i!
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
      have herr_j_small : |(MU_cur j : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i j hi (by omega)| ≤ 11 / 100000000 := by
        have hej := herr j (by omega)
        have h85_le : (1501 / 1000 : ℚ) ^ m - 1 ≤ (1501 / 1000 : ℚ) ^ m := by linarith
        have hm_j : (1501 / 1000 : ℚ) ^ m * (8391 / 2000 : ℚ) ^ j ≤ (8391 / 2000 : ℚ) ^ (i - 1) := by
          calc (1501 / 1000 : ℚ) ^ m * (8391 / 2000 : ℚ) ^ j
              ≤ (8391 / 2000 : ℚ) ^ m * (8391 / 2000 : ℚ) ^ j :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by positivity)
            _ = (8391 / 2000 : ℚ) ^ (m + j) := (pow_add (8391 / 2000 : ℚ) m j).symm
            _ = (8391 / 2000 : ℚ) ^ (i - 1) := by rw [show m + j = i - 1 by omega]
        have h8i : (8391 / 2000 : ℚ) ^ (i - 1) * (119 / 100 : ℚ) ^ i ≤ (2000 / 8391 : ℚ) * (998529 / 200000 : ℚ) ^ i := by
          have h8split : (8391 / 2000 : ℚ) ^ i = (8391 / 2000 : ℚ) * (8391 / 2000 : ℚ) ^ (i - 1) := by
            conv_lhs => rw [show i = (i - 1) + 1 by omega]
            rw [pow_succ]; ring
          have h48 : (8391 / 2000 : ℚ) ^ i * (119 / 100 : ℚ) ^ i ≤ (998529 / 200000 : ℚ) ^ i := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
          rw [h8split] at h48; linarith
        have hterm2 : (1504 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ m - 1) * U0 * ((8391 / 2000 : ℚ) ^ j / (2 : ℚ) ^ P) ≤
            (3008000 / 1401297 : ℚ) * ((998529 / 200000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
          have hnn : (0 : ℚ) ≤ U0 * ((8391 / 2000 : ℚ) ^ j / (2 : ℚ) ^ P) := by positivity
          calc (1504 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ m - 1) * U0 * ((8391 / 2000 : ℚ) ^ j / (2 : ℚ) ^ P)
              = (1504 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ m - 1) * (U0 * ((8391 / 2000 : ℚ) ^ j / (2 : ℚ) ^ P)) := by ring
            _ ≤ (1504 / 501 : ℚ) * (1501 / 1000 : ℚ) ^ m * (U0 * ((8391 / 2000 : ℚ) ^ j / (2 : ℚ) ^ P)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h85_le (by norm_num)) hnn
            _ = (1504 / 501 : ℚ) * U0 * ((1501 / 1000 : ℚ) ^ m * (8391 / 2000 : ℚ) ^ j) / (2 : ℚ) ^ P := by ring
            _ ≤ (1504 / 501 : ℚ) * (3 * S1 * (119 / 100 : ℚ) ^ i) * (8391 / 2000 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P := by
                refine (div_le_div_iff_of_pos_right hP_pos).mpr ?_
                have h1 := mul_le_mul_of_nonneg_left hU0_le (by norm_num : (0 : ℚ) ≤ 1504 / 501)
                exact mul_le_mul h1 hm_j (by positivity) (by positivity)
            _ = (1504 / 167 : ℚ) * S1 * ((8391 / 2000 : ℚ) ^ (i - 1) * (119 / 100 : ℚ) ^ i) / (2 : ℚ) ^ P := by ring
            _ ≤ (3008000 / 1401297 : ℚ) * S1 * ((998529 / 200000 : ℚ) ^ i) / (2 : ℚ) ^ P := by
                refine (div_le_div_iff_of_pos_right hP_pos).mpr ?_
                have h' := mul_le_mul_of_nonneg_left h8i (by positivity : (0 : ℚ) ≤ (1504 / 167) * S1)
                have heq : (1504 / 167 : ℚ) * S1 * ((2000 / 8391 : ℚ) * (998529 / 200000 : ℚ) ^ i) =
                    (3008000 / 1401297 : ℚ) * S1 * ((998529 / 200000 : ℚ) ^ i) := by ring
                linarith
            _ = (3008000 / 1401297 : ℚ) * ((998529 / 200000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by ring
        have h10_j : (998529 / 200000 : ℚ) ^ j ≤ (998529 / 200000 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
        have h10_i : (998529 / 200000 : ℚ) ^ i ≤ (998529 / 200000 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have hterm1 : 3 * ((998529 / 200000 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) ≤ 3 * ((998529 / 200000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
          refine mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hP_pos).mpr ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_right h10_j (by linarith)
        have hbig : (7211891 / 1401297 : ℚ) * ((998529 / 200000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) ≤ 11 / 100000000 := by
          rw [mul_div_assoc', div_le_iff₀ hP_pos]
          have h10s : (998529 / 200000 : ℚ) ^ i * S1 ≤ (998529 / 200000 : ℚ) ^ k * S1 := mul_le_mul_of_nonneg_right h10_i (by linarith)
          linarith [hP_unred]
        have h10nn : 0 ≤ (998529 / 200000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P := by positivity
        linarith [hej, hterm1, hterm2, hbig]
      let q : Int := (MU_cur j + (2 : Int) ^ (P - 1)) / ((2 : Int) ^ P)
      let B_next := rowUpdate B_cur ⟨i, hi⟩ ⟨j, by omega⟩ q
      let MU_next := fun l => if l < j then MU_cur l - q * MU j l else MU_cur l
      -- Rounding bound |q - gsMuQ B_cur i j| <= 50000011 / 100000000
      have hround : |(MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ)| ≤ 1 / 2 :=
        round_div_pow2_err (MU_cur j) hP1
      have hq_diff : |gsMuQ B_cur i j hi (by omega) - (q : ℚ)| ≤ 50000011 / 100000000 := by
        have htri := abs_add_le (gsMuQ B_cur i j hi (by omega) - (MU_cur j : ℚ) / (2 : ℚ) ^ P)
          ((MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ))
        have heq : gsMuQ B_cur i j hi (by omega) - (MU_cur j : ℚ) / (2 : ℚ) ^ P +
            ((MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ)) = gsMuQ B_cur i j hi (by omega) - (q : ℚ) := by ring
        rw [heq] at htri
        rw [abs_sub_comm (gsMuQ B_cur i j hi (by omega)) ((MU_cur j : ℚ) / (2 : ℚ) ^ P)] at htri
        linarith
      have hq_abs : |(q : ℚ)| ≤ (1501 / 1000 : ℚ) ^ m * U0 := by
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
        have hqmul : |(q : ℚ)| * |gsMuQ B j l (by omega) (by omega)| ≤ ((1501 / 1000 : ℚ) ^ m * U0) * (50000011 / 100000000) :=
          mul_le_mul hq_abs hmu_jl (abs_nonneg _) (by positivity)
        have hstep_pow : (1501 / 1000 : ℚ) ^ (i - j) * U0 = (1501 / 1000 : ℚ) * ((1501 / 1000 : ℚ) ^ m * U0) := by
          rw [hm_eq, pow_succ]; ring
        have hpos_m : 0 ≤ (1501 / 1000 : ℚ) ^ m * U0 := by positivity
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
            ((1501 / 1000 : ℚ) ^ m * U0) * ((188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ l / (2 : ℚ) ^ P)) :=
          mul_le_mul hq_abs hmu_err (abs_nonneg _) (by positivity)
        have htele : (1504 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ m - 1) * U0 * ((8391 / 2000 : ℚ) ^ l / (2 : ℚ) ^ P) +
            ((1501 / 1000 : ℚ) ^ m * U0) * ((188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ l / (2 : ℚ) ^ P)) =
            (1504 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (i - j) - 1) * U0 * ((8391 / 2000 : ℚ) ^ l / (2 : ℚ) ^ P) := by
          rw [hm_eq, pow_succ]; ring
        linarith [htri, herr_l, hqmul, htele]
  -- Instantiate loop at rem = i
  apply hloop i le_rfl B MU_row (sameRowLat_refl B) rfl (fun _ _ => rfl)
  · intro t ht1 ht2; omega
  · intro l hl
    rw [Nat.sub_self, pow_zero, one_mul]
    have hmu_le := (fp_gsR_abs_le inv hi hS1 (hrows_S1 i le_rfl) hl).2
    have h65 : (119 / 100 : ℚ) ^ l ≤ (119 / 100 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : S1 * (119 / 100 : ℚ) ^ l ≤ S1 * (119 / 100 : ℚ) ^ i := mul_le_mul_of_nonneg_left h65 (by linarith)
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
  hred : ∀ t, rem ≤ t → ∀ (ht2 : t < i), |gsMuQ B_cur i t hi (by omega)| ≤ 50000011 / 100000000
  hmag : ∀ l (hl : l < rem), |gsMuQ B_cur i l hi (by omega)| + 2 ≤
    (1501 / 1000 : ℚ) ^ (i - rem) * (S1 * (119 / 100 : ℚ) ^ i + 2)
  herr : ∀ l (hl : l < rem),
    |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| ≤
      3 * ((998529 / 200000 : ℚ) ^ l * S1 / (2 : ℚ) ^ P) +
        (1504 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (i - rem) - 1) * (S1 * (119 / 100 : ℚ) ^ i + 2) * ((8391 / 2000 : ℚ) ^ l / (2 : ℚ) ^ P)
  hbnd : ∀ c : Fin k, |(B_cur ⟨i, hi⟩ c : ℚ)| ≤
    S1 + (1000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (i - rem) - 1) * (S1 * (119 / 100 : ℚ) ^ i + 2) * S1

/-- Single backward size-reduction step (`rem = j + 1 → j`), proving exact bit-width bounds on `q`,
`MU_cur`, and `B_cur[i][c]` alongside preservation of `FPSizeRedInv`. -/
theorem fp_size_reduce_step {k : Nat} {B0 B_cur : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {MU_cur : Nat → Int} {i j P : Nat} {alpha S1 : ℚ}
    (inv : FPCholeskyInv B0 MU D i P alpha) (hi : i < k) (hP1 : 1 ≤ P) (hS1 : 1 ≤ S1)
    (hP_unred : 47000000 * (998529 / 200000 : ℚ) ^ k * S1 ≤ (2 : ℚ) ^ P)
    (hrows_S1 : ∀ a (ha : a < i), rowSqQ B0 a (by omega) ≤ S1 ^ 2)
    (sri : FPSizeRedInv B0 B_cur MU MU_cur i (j + 1) P hi S1) :
    let q : Int := (MU_cur j + (2 : Int) ^ (P - 1)) / ((2 : Int) ^ P)
    let B_next := rowUpdate B_cur ⟨i, hi⟩ ⟨j, lt_trans (Nat.lt_of_succ_le sri.hrem) hi⟩ q
    let MU_next := fun l => if l < j then MU_cur l - q * MU j l else MU_cur l
    |(q : ℚ)| ≤ 3 * (178619 / 100000 : ℚ) ^ i * S1 ∧
    (∀ l, l < j + 1 → |(MU_cur l : ℚ) / (2 : ℚ) ^ P| ≤ 3 * (178619 / 100000 : ℚ) ^ i * S1) ∧
    (∀ c : Fin k, |(B_next ⟨i, hi⟩ c : ℚ)| ≤ 7 * (178619 / 100000 : ℚ) ^ i * S1 ^ 2) ∧
    FPSizeRedInv B0 B_next MU MU_next i j P hi S1 := by
  have hik : i ≤ k := inv.hi
  have hj1 : j + 1 ≤ i := sri.hrem
  have hji : j < i := by omega
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  let U0 : ℚ := S1 * (119 / 100 : ℚ) ^ i + 2
  have hU0_pos : 0 < U0 := by dsimp only [U0]; positivity
  have hU0_le : U0 ≤ 3 * S1 * (119 / 100 : ℚ) ^ i := by
    have h65 : (1 : ℚ) ≤ (119 / 100 : ℚ) ^ i := one_le_pow₀ (by norm_num)
    have hmul : (1 : ℚ) ≤ S1 * (119 / 100 : ℚ) ^ i := by
      calc (1 : ℚ) = 1 * 1 := by ring
        _ ≤ S1 * (119 / 100 : ℚ) ^ i := mul_le_mul hS1 h65 (by norm_num) (by linarith)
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
  have herr_small : ∀ l (hl : l < j + 1), |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| ≤ 11 / 100000000 := by
    intro l hl
    have hel := sri.herr l hl
    have h85_le : (1501 / 1000 : ℚ) ^ m - 1 ≤ (1501 / 1000 : ℚ) ^ m := by linarith
    have hm_l : (1501 / 1000 : ℚ) ^ m * (8391 / 2000 : ℚ) ^ l ≤ (8391 / 2000 : ℚ) ^ (i - 1) := by
      calc (1501 / 1000 : ℚ) ^ m * (8391 / 2000 : ℚ) ^ l
          ≤ (8391 / 2000 : ℚ) ^ m * (8391 / 2000 : ℚ) ^ l :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by positivity)
        _ = (8391 / 2000 : ℚ) ^ (m + l) := (pow_add (8391 / 2000 : ℚ) m l).symm
        _ ≤ (8391 / 2000 : ℚ) ^ (i - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h8i : (8391 / 2000 : ℚ) ^ (i - 1) * (119 / 100 : ℚ) ^ i ≤ (2000 / 8391 : ℚ) * (998529 / 200000 : ℚ) ^ i := by
      have h8split : (8391 / 2000 : ℚ) ^ i = (8391 / 2000 : ℚ) * (8391 / 2000 : ℚ) ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        rw [pow_succ]; ring
      have h48 : (8391 / 2000 : ℚ) ^ i * (119 / 100 : ℚ) ^ i ≤ (998529 / 200000 : ℚ) ^ i := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
      rw [h8split] at h48; linarith
    have hterm2 : (1504 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ m - 1) * U0 * ((8391 / 2000 : ℚ) ^ l / (2 : ℚ) ^ P) ≤
        (3008000 / 1401297 : ℚ) * ((998529 / 200000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
      have hnn : (0 : ℚ) ≤ U0 * ((8391 / 2000 : ℚ) ^ l / (2 : ℚ) ^ P) := by positivity
      calc (1504 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ m - 1) * U0 * ((8391 / 2000 : ℚ) ^ l / (2 : ℚ) ^ P)
          = (1504 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ m - 1) * (U0 * ((8391 / 2000 : ℚ) ^ l / (2 : ℚ) ^ P)) := by ring
        _ ≤ (1504 / 501 : ℚ) * (1501 / 1000 : ℚ) ^ m * (U0 * ((8391 / 2000 : ℚ) ^ l / (2 : ℚ) ^ P)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h85_le (by norm_num)) hnn
        _ = (1504 / 501 : ℚ) * U0 * ((1501 / 1000 : ℚ) ^ m * (8391 / 2000 : ℚ) ^ l) / (2 : ℚ) ^ P := by ring
        _ ≤ (1504 / 501 : ℚ) * (3 * S1 * (119 / 100 : ℚ) ^ i) * (8391 / 2000 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P := by
            refine (div_le_div_iff_of_pos_right hP_pos).mpr ?_
            have h1 := mul_le_mul_of_nonneg_left hU0_le (by norm_num : (0 : ℚ) ≤ 1504 / 501)
            exact mul_le_mul h1 hm_l (by positivity) (by positivity)
        _ = (1504 / 167 : ℚ) * S1 * ((8391 / 2000 : ℚ) ^ (i - 1) * (119 / 100 : ℚ) ^ i) / (2 : ℚ) ^ P := by ring
        _ ≤ (3008000 / 1401297 : ℚ) * S1 * ((998529 / 200000 : ℚ) ^ i) / (2 : ℚ) ^ P := by
            refine (div_le_div_iff_of_pos_right hP_pos).mpr ?_
            have h' := mul_le_mul_of_nonneg_left h8i (by positivity : (0 : ℚ) ≤ (1504 / 167) * S1)
            have heq : (1504 / 167 : ℚ) * S1 * ((2000 / 8391 : ℚ) * (998529 / 200000 : ℚ) ^ i) =
                (3008000 / 1401297 : ℚ) * S1 * ((998529 / 200000 : ℚ) ^ i) := by ring
            linarith
        _ = (3008000 / 1401297 : ℚ) * ((998529 / 200000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by ring
    have h10_l : (998529 / 200000 : ℚ) ^ l ≤ (998529 / 200000 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have h10_i : (998529 / 200000 : ℚ) ^ i ≤ (998529 / 200000 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hterm1 : 3 * ((998529 / 200000 : ℚ) ^ l * S1 / (2 : ℚ) ^ P) ≤ 3 * ((998529 / 200000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
      refine mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hP_pos).mpr ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_right h10_l (by linarith)
    have hbig : (7211891 / 1401297 : ℚ) * ((998529 / 200000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) ≤ 11 / 100000000 := by
      rw [mul_div_assoc', div_le_iff₀ hP_pos]
      have h10s : (998529 / 200000 : ℚ) ^ i * S1 ≤ (998529 / 200000 : ℚ) ^ k * S1 := mul_le_mul_of_nonneg_right h10_i (by linarith)
      linarith [hP_unred]
    have h10nn : 0 ≤ (998529 / 200000 : ℚ) ^ i * S1 / (2 : ℚ) ^ P := by positivity
    linarith [hel, hterm1, hterm2, hbig]
  intro q B_next MU_next
  have hround : |(MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ)| ≤ 1 / 2 :=
    round_div_pow2_err (MU_cur j) hP1
  have hq_diff : |gsMuQ B_cur i j hi (by omega) - (q : ℚ)| ≤ 50000011 / 100000000 := by
    have htri := abs_add_le (gsMuQ B_cur i j hi (by omega) - (MU_cur j : ℚ) / (2 : ℚ) ^ P)
      ((MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ))
    have heq : gsMuQ B_cur i j hi (by omega) - (MU_cur j : ℚ) / (2 : ℚ) ^ P +
        ((MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ)) = gsMuQ B_cur i j hi (by omega) - (q : ℚ) := by ring
    rw [heq] at htri
    rw [abs_sub_comm (gsMuQ B_cur i j hi (by omega)) ((MU_cur j : ℚ) / (2 : ℚ) ^ P)] at htri
    linarith [herr_small j (by omega)]
  have hq_abs : |(q : ℚ)| ≤ (1501 / 1000 : ℚ) ^ m * U0 := by
    have hmag_j := sri.hmag j (by omega)
    have htri : |(q : ℚ)| ≤ |gsMuQ B_cur i j hi (by omega) - (q : ℚ)| + |gsMuQ B_cur i j hi (by omega)| := by
      have h := abs_add_le ((q : ℚ) - gsMuQ B_cur i j hi (by omega)) (gsMuQ B_cur i j hi (by omega))
      rwa [sub_add_cancel, abs_sub_comm] at h
    linarith
  have hpow48 : (1501 / 1000 : ℚ) ^ m * U0 ≤ 3 * (178619 / 100000 : ℚ) ^ i * S1 := by
    have hm_le_i : (1501 / 1000 : ℚ) ^ m ≤ (1501 / 1000 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have hprod : (1501 / 1000 : ℚ) ^ i * (119 / 100 : ℚ) ^ i = (178619 / 100000 : ℚ) ^ i := by rw [← mul_pow]; norm_num
    calc (1501 / 1000 : ℚ) ^ m * U0
        ≤ (1501 / 1000 : ℚ) ^ i * (3 * S1 * (119 / 100 : ℚ) ^ i) :=
          mul_le_mul hm_le_i hU0_le hU0_pos.le (by positivity)
      _ = 3 * ((1501 / 1000 : ℚ) ^ i * (119 / 100 : ℚ) ^ i) * S1 := by ring
      _ = 3 * (178619 / 100000 : ℚ) ^ i * S1 := by rw [hprod]
  have hpow48_succ : (1501 / 1000 : ℚ) ^ (m + 1) * U0 ≤ 3 * (178619 / 100000 : ℚ) ^ i * S1 := by
    have hm1_le_i : (1501 / 1000 : ℚ) ^ (m + 1) ≤ (1501 / 1000 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have hprod : (1501 / 1000 : ℚ) ^ i * (119 / 100 : ℚ) ^ i = (178619 / 100000 : ℚ) ^ i := by rw [← mul_pow]; norm_num
    calc (1501 / 1000 : ℚ) ^ (m + 1) * U0
        ≤ (1501 / 1000 : ℚ) ^ i * (3 * S1 * (119 / 100 : ℚ) ^ i) :=
          mul_le_mul hm1_le_i hU0_le hU0_pos.le (by positivity)
      _ = 3 * ((1501 / 1000 : ℚ) ^ i * (119 / 100 : ℚ) ^ i) * S1 := by ring
      _ = 3 * (178619 / 100000 : ℚ) ^ i * S1 := by rw [hprod]
  have hb_next_bnd : ∀ c : Fin k, |(B_next ⟨i, hi⟩ c : ℚ)| ≤
      S1 + (1000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (i - j) - 1) * U0 * S1 := by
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
    have hqm : |(q : ℚ)| * |(B0 ⟨j, by omega⟩ c : ℚ)| ≤ ((1501 / 1000 : ℚ) ^ m * U0) * S1 :=
      mul_le_mul hq_abs hBj_abs (abs_nonneg _) (by positivity)
    have htele : S1 + (1000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ m - 1) * U0 * S1 + ((1501 / 1000 : ℚ) ^ m * U0) * S1 =
        S1 + (1000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (i - j) - 1) * U0 * S1 := by
      rw [hm_eq, pow_succ]; ring
    linarith [htri, sri.hbnd c, hqm, htele]
  refine ⟨hq_abs.trans hpow48, ?_, ?_, ?_⟩
  · intro l hl
    have htri : |(MU_cur l : ℚ) / (2 : ℚ) ^ P| ≤
        |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| + |gsMuQ B_cur i l hi (by omega)| := by
      have h := abs_add_le ((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega))
        (gsMuQ B_cur i l hi (by omega))
      rwa [sub_add_cancel] at h
    have hml := sri.hmag l hl
    linarith [herr_small l hl, hpow48]
  · intro c
    have hc := hb_next_bnd c
    rw [hm_eq] at hc
    have h1 : (1000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (m + 1) - 1) * U0 * S1 ≤ 6 * (178619 / 100000 : ℚ) ^ i * S1 ^ 2 := by
      have hsub_le : (1501 / 1000 : ℚ) ^ (m + 1) - 1 ≤ (1501 / 1000 : ℚ) ^ (m + 1) := by linarith
      calc (1000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (m + 1) - 1) * U0 * S1
          = (1000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (m + 1) - 1) * (U0 * S1) := by ring
        _ ≤ (1000 / 501 : ℚ) * (1501 / 1000 : ℚ) ^ (m + 1) * (U0 * S1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_le (by norm_num)) (by positivity)
        _ = (1000 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (m + 1) * U0) * S1 := by ring
        _ ≤ (1000 / 501 : ℚ) * (3 * (178619 / 100000 : ℚ) ^ i * S1) * S1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow48_succ (by norm_num)) (by linarith)
        _ = (1000 / 167 : ℚ) * (178619 / 100000 : ℚ) ^ i * S1 ^ 2 := by ring
        _ ≤ 6 * (178619 / 100000 : ℚ) ^ i * S1 ^ 2 := by
            have hX : (0 : ℚ) ≤ (178619 / 100000 : ℚ) ^ i * S1 ^ 2 := by positivity
            nlinarith
    have hS1_le : S1 ≤ (178619 / 100000 : ℚ) ^ i * S1 ^ 2 := by
      have h48ge1 : (1 : ℚ) ≤ (178619 / 100000 : ℚ) ^ i := one_le_pow₀ (by norm_num)
      have hsq : S1 ≤ S1 ^ 2 := by nlinarith
      calc S1 = 1 * S1 := (one_mul S1).symm
        _ ≤ (178619 / 100000 : ℚ) ^ i * S1 ^ 2 := mul_le_mul h48ge1 hsq (by linarith) (by positivity)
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
        have hqmul : |(q : ℚ)| * |gsMuQ B0 j l (by omega) (by omega)| ≤ ((1501 / 1000 : ℚ) ^ m * U0) * (50000011 / 100000000) :=
          mul_le_mul hq_abs hmu_jl (abs_nonneg _) (by positivity)
        have hstep_pow : (1501 / 1000 : ℚ) ^ (i - j) * U0 = (1501 / 1000 : ℚ) * ((1501 / 1000 : ℚ) ^ m * U0) := by
          rw [hm_eq, pow_succ]; ring
        have hpos_m : 0 ≤ (1501 / 1000 : ℚ) ^ m * U0 := by positivity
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
            ((1501 / 1000 : ℚ) ^ m * U0) * ((188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ l / (2 : ℚ) ^ P)) :=
          mul_le_mul hq_abs hmu_err (abs_nonneg _) (by positivity)
        have htele : (1504 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ m - 1) * U0 * ((8391 / 2000 : ℚ) ^ l / (2 : ℚ) ^ P) +
            ((1501 / 1000 : ℚ) ^ m * U0) * ((188 / 125 : ℚ) * ((8391 / 2000 : ℚ) ^ l / (2 : ℚ) ^ P)) =
            (1504 / 501 : ℚ) * ((1501 / 1000 : ℚ) ^ (i - j) - 1) * U0 * ((8391 / 2000 : ℚ) ^ l / (2 : ℚ) ^ P) := by
          rw [hm_eq, pow_succ]; ring
        linarith [htri, herr_l, hqmul, htele]
      hbnd := hb_next_bnd }

end HermiteSVP.FP
