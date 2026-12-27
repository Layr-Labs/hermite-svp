import Submission.BigIntMul
import Submission.BigIntMulS
import Submission.FPCholeskyMath

section Submission_FPCholeskyMath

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
  halpha_le : alpha ≤ 13773 / 10000
  hP_big : (78 / 25 : ℚ) ^ k * 1000000000 ≤ (2 : ℚ) ^ P
  hmu : ∀ a b (ha : a < i) (hb : b < a), |gsMuQ B a b (by omega) (by omega)| ≤ 501 / 1000
  hlov : ∀ a (ha : a + 1 < i), gsSqQ B a (by omega) ≤ alpha * gsSqQ B (a + 1) (by omega)
  hD_err : ∀ a (ha : a < i),
    |(D a : ℚ) / (2 : ℚ) ^ P - gsSqQ B a (by omega)| ≤ 125 * ((78 / 25 : ℚ) ^ a / (2 : ℚ) ^ P) * gsSqQ B a (by omega)
  hMU_err : ∀ a b (ha : a < i) (hb : b < a),
    |(MU a b : ℚ) / (2 : ℚ) ^ P - gsMuQ B a b (by omega) (by omega)| ≤ 189 * ((78 / 25 : ℚ) ^ b / (2 : ℚ) ^ P)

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
  have hB : (78 / 25 : ℚ) ^ a ≤ (78 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hsmall : 125 * ((78 / 25 : ℚ) ^ a / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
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

/-- Key geometric contraction for base `B = 61/20`, `C_D = 125`, `C_MU = 189`, `alpha ≤ 13773 / 10000`:
`∑_{l < j} (35499/200) * (61/20)^l * alpha^(j - l) + j * alpha^j ≤ 125 * (61/20)^j` for all `j ≥ 1`. -/
theorem fp_geom_sum_le {alpha : ℚ} (ha_nn : 0 ≤ alpha) (ha_le : alpha ≤ 13773 / 10000) :
    ∀ j : Nat, 1 ≤ j →
      (∑ l ∈ Finset.range j, (157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l * alpha ^ (j - l)) +
        (j : ℚ) * alpha ^ j ≤ 125 * (78 / 25 : ℚ) ^ j := by
  intro j hj
  have hterm : ∀ l ∈ Finset.range j,
      (157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l * alpha ^ (j - l) ≤
        (157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l * (13773 / 10000 : ℚ) ^ (j - l) := fun l _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn ha_le _) (by positivity)
  have h1 := Finset.sum_le_sum hterm
  have h2 : (j : ℚ) * alpha ^ j ≤ (j : ℚ) * (13773 / 10000 : ℚ) ^ j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn ha_le _) (Nat.cast_nonneg _)
  have hgeom : ∑ l ∈ Finset.range j, (78 / 25 : ℚ) ^ l * (13773 / 10000 : ℚ) ^ (j - l) =
      (13773 / 17427 : ℚ) * ((78 / 25 : ℚ) ^ j - (13773 / 10000 : ℚ) ^ j) := by
    clear hj h1 h2 hterm
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hshift : ∑ l ∈ Finset.range m, (78 / 25 : ℚ) ^ l * (13773 / 10000 : ℚ) ^ (m + 1 - l) =
          (13773 / 10000 : ℚ) * ∑ l ∈ Finset.range m, (78 / 25 : ℚ) ^ l * (13773 / 10000 : ℚ) ^ (m - l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlm : l < m := Finset.mem_range.mp hl
        rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ]; ring
      rw [hshift, ih, show m + 1 - m = 1 by omega, pow_one, pow_succ, pow_succ]
      ring
  have hlin : (j : ℚ) * (13773 / 10000 : ℚ) ^ j ≤ (1 / 2 : ℚ) * (78 / 25 : ℚ) ^ j := by
    clear h1 h2 hterm hgeom
    induction j with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; norm_num
      · have ihm := ih (by omega)
        have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (show 1 ≤ m by omega)
        have hBm : (0 : ℚ) ≤ (78 / 25 : ℚ) ^ m := by positivity
        rw [pow_succ, pow_succ]
        have hstep : ((m + 1 : Nat) : ℚ) * ((13773 / 10000 : ℚ) ^ m * (13773 / 10000)) ≤
            2 * ((m : ℚ) * (13773 / 10000 : ℚ) ^ m) * (13773 / 10000) := by
          push_cast; nlinarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 13773 / 10000) m]
        nlinarith
  have hsum_eq : ∑ l ∈ Finset.range j, (157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l * (13773 / 10000 : ℚ) ^ (j - l) =
      (157439 / 1000 : ℚ) * ((13773 / 17427 : ℚ) * ((78 / 25 : ℚ) ^ j - (13773 / 10000 : ℚ) ^ j)) := by
    rw [← hgeom, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hpow_nn : (0 : ℚ) ≤ (13773 / 10000 : ℚ) ^ j := by positivity
  have hB_nn : (0 : ℚ) ≤ (78 / 25 : ℚ) ^ j := by positivity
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
proves `|R_row[j]/2^P - gsR B i j| ≤ 125 * (61/20)^j / 2^P * gsSqQ B j` and
`|MU_row[j]/2^P - gsMuQ B i j| ≤ 189 * (61/20)^j / 2^P` for all `j < i`, AND
`|R_row[i]/2^P - gsSqQ B i| ≤ (1 / alpha) * (125 * ((61/20)^i / 2^P)) * gsSqQ B (i - 1)` when `1 ≤ i`. -/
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
        125 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤ 189 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P)) ∧
    (1 ≤ i → |(R_row i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤
      (1 / alpha) * (125 * ((78 / 25 : ℚ) ^ i / (2 : ℚ) ^ P)) * gsSqQ B (i - 1) (by omega)) := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have halpha_pos : (0 : ℚ) < alpha := by linarith [inv.halpha_ge]
  have hpref : ∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        125 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤ 189 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hgs_j : 0 < gsSqQ B j (by omega) := (bStar_props B inv.hdet j (by omega)).2.1
      have hR_err : |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
          125 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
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
              ∑ l : Fin j, ((157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) /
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
                  have hB : (78 / 25 : ℚ) ^ l.val ≤ (78 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
                  have hsm : 189 * ((78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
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
                    (189 * ((78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) :=
                  mul_le_mul hM_err hr_abs (abs_nonneg _) (by positivity)
                have ht2 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| *
                    |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsR B i l.val hi (by omega)| ≤
                    (502 / 1000 : ℚ) * (125 * ((78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) :=
                  mul_le_mul hM_abs hRl (abs_nonneg _) (by positivity)
                have ht12 : (189 * ((78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
                    (502 / 1000 : ℚ) * (125 * ((78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) ≤
                    ((157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l.val * alpha ^ (j - l.val)) / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
                  have : (189 * ((78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
                      (502 / 1000 : ℚ) * (125 * ((78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) =
                      ((157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega) := by ring
                  rw [this]
                  calc _ ≤ ((157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P) * (alpha ^ (j - l.val) * gsSqQ B j (by omega)) :=
                        mul_le_mul_of_nonneg_left hrat (by positivity)
                    _ = _ := by ring
                have ht3 : 1 / (2 : ℚ) ^ P ≤ (alpha ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
                  calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
                    _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ j * gsSqQ B j (by omega)) :=
                        mul_le_mul_of_nonneg_left hlow (by positivity)
                    _ = _ := by ring
                have hcomb : ((157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l.val * alpha ^ (j - l.val)) / (2 : ℚ) ^ P * gsSqQ B j (by omega) +
                    (alpha ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) =
                    ((157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) /
                      (2 : ℚ) ^ P * gsSqQ B j (by omega) := by ring
                calc _ ≤ _ := hpt
                  _ ≤ _ := by linarith [ht1, ht2, ht12, ht3, hcomb]
          have hgeom := fp_geom_sum_le (by linarith [inv.halpha_ge]) inv.halpha_le j hj1
          have hfact : ∑ l : Fin j, ((157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) /
                (2 : ℚ) ^ P * gsSqQ B j (by omega) =
              ((∑ l ∈ Finset.range j, (157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l * alpha ^ (j - l)) +
                (j : ℚ) * alpha ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
            rw [Fin.sum_univ_eq_sum_range (fun l => ((157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l * alpha ^ (j - l) + alpha ^ j) /
              (2 : ℚ) ^ P * gsSqQ B j (by omega)) j]
            rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
          rw [hfact] at hsum_le
          have hfinal : ((∑ l ∈ Finset.range j, (157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l * alpha ^ (j - l)) +
                (j : ℚ) * alpha ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) ≤
              (125 * (78 / 25 : ℚ) ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) :=
            mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr hgeom) hgs_j.le
          have hring : (125 * (78 / 25 : ℚ) ^ j) / (2 : ℚ) ^ P * gsSqQ B j (by omega) =
              125 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by ring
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
      have hBge1 : (1 : ℚ) ≤ (78 / 25 : ℚ) ^ j := one_le_pow₀ (by norm_num)
      have hstep : (1000 / 999 : ℚ) * (125 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P) +
          501 / 1000 * (125 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P))) +
          1 / (2 : ℚ) ^ P ≤ 189 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P) := by
        have h1P : 1 / (2 : ℚ) ^ P ≤ (78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P := (div_le_div_iff_of_pos_right hP_pos).mpr hBge1
        have hBP : 0 ≤ (78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P := by positivity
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
      ∑ l : Fin i, (1 / alpha) * (((157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) /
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
          have hB : (78 / 25 : ℚ) ^ l.val ≤ (78 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          have hsm : 189 * ((78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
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
            (189 * ((78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) :=
          mul_le_mul hM_err hr_abs (abs_nonneg _) (by positivity)
        have ht2 : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P| * |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsR B i l.val hi (by omega)| ≤
            (502 / 1000 : ℚ) * (125 * ((78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) :=
          mul_le_mul hM_abs hRl (abs_nonneg _) (by positivity)
        have ht12 : (189 * ((78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
            (502 / 1000 : ℚ) * (125 * ((78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) ≤
            (1 / alpha) * (((157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l.val * alpha ^ (i - l.val)) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) := by
          have : (189 * ((78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * ((501 / 1000 : ℚ) * gsSqQ B l.val (by omega)) +
              (502 / 1000 : ℚ) * (125 * ((78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) =
              ((157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega) := by ring
          rw [this]
          calc _ ≤ ((157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P) *
                ((1 / alpha) * alpha ^ (i - l.val) * gsSqQ B (i - 1) (by omega)) :=
                mul_le_mul_of_nonneg_left hrat (by positivity)
            _ = _ := by ring
        have ht3 : 1 / (2 : ℚ) ^ P ≤ (1 / alpha) * ((alpha ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega)) := by
          calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
            _ ≤ (1 / (2 : ℚ) ^ P) * ((1 / alpha) * alpha ^ i * gsSqQ B (i - 1) (by omega)) :=
                mul_le_mul_of_nonneg_left hlow (by positivity)
            _ = _ := by ring
        have hcomb : (1 / alpha) * (((157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l.val * alpha ^ (i - l.val)) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) +
            (1 / alpha) * ((alpha ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega)) =
            (1 / alpha) * (((157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) /
              (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) := by ring
        calc _ ≤ _ := hpt
          _ ≤ _ := by linarith [ht1, ht2, ht12, ht3, hcomb]
  have hgeom := fp_geom_sum_le (by linarith [inv.halpha_ge]) inv.halpha_le i hi1
  have hfact : ∑ l : Fin i, (1 / alpha) * (((157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) /
        (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) =
      (1 / alpha) * (((∑ l ∈ Finset.range i, (157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l * alpha ^ (i - l)) +
        (i : ℚ) * alpha ^ i) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun l => ((157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l * alpha ^ (i - l) + alpha ^ i) /
      (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) i]
    rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [hfact] at hsum_le
  calc _ ≤ (1 / alpha) * (((∑ l ∈ Finset.range i, (157439 / 1000 : ℚ) * (78 / 25 : ℚ) ^ l * alpha ^ (i - l)) +
        (i : ℚ) * alpha ^ i) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) := hsum_le
    _ ≤ (1 / alpha) * ((125 * (78 / 25 : ℚ) ^ i) / (2 : ℚ) ^ P * gsSqQ B (i - 1) (by omega)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr hgeom) hgs_im1.le)
          (by positivity)
    _ = (1 / alpha) * (125 * ((78 / 25 : ℚ) ^ i / (2 : ℚ) ^ P)) * gsSqQ B (i - 1) (by omega) := by ring

/-- Soundness of the fixed-point Lovasz test (`delta_den * (R_row i + mu2_d) < delta_num * D (i-1)`):
guarantees either exact potential drop (`< delta_swap`) or exact Lovasz condition (`≥ delta_pass`)
AND exact static diagonal error `|R_row i / 2^P - gsSqQ B i| ≤ 125 * (61/20)^i / 2^P * gsSqQ B i`! -/
theorem fp_lovasz_sound {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hi1 : 1 ≤ i) (hi : i < k)
    {R_i MU_im1 : Int}
    (hmu_im1 : |gsMuQ B i (i - 1) hi (by omega)| ≤ 501 / 1000)
    (hRi_err : |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤
      (1 / alpha) * (125 * ((78 / 25 : ℚ) ^ i / (2 : ℚ) ^ P)) * gsSqQ B (i - 1) (by omega))
    (hMU_err : |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤
      189 * ((78 / 25 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P))
    {delta_num delta_den : Int} (hden : 0 < delta_den) (hnum_le : delta_num ≤ delta_den)
    (halpha_def : (delta_num : ℚ) / (delta_den : ℚ) - 1 / 100000 - (501 / 1000 : ℚ) ^ 2 ≥ 1 / alpha) :
    let t1 : Int := (MU_im1 * MU_im1) / ((2 : Int) ^ P)
    let mu2_d : Int := (t1 * D (i - 1)) / ((2 : Int) ^ P)
    (delta_den * (R_i + mu2_d) < delta_num * D (i - 1) →
      gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
        ((delta_num : ℚ) / (delta_den : ℚ) + 1 / 100000) * gsSqQ B (i - 1) (by omega)) ∧
    (delta_num * D (i - 1) ≤ delta_den * (R_i + mu2_d) →
      gsSqQ B (i - 1) (by omega) ≤ alpha * gsSqQ B i hi ∧
      |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi| ≤ 125 * ((78 / 25 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B i hi) := by
  intro t1 mu2_d
  have ht1_def : t1 = (MU_im1 * MU_im1) / ((2 : Int) ^ P) := rfl
  have hmu2d_def : mu2_d = (t1 * D (i - 1)) / ((2 : Int) ^ P) := rfl
  clear_value t1 mu2_d
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have halpha_pos : (0 : ℚ) < alpha := by linarith [inv.halpha_ge]
  have hdenQ : (0 : ℚ) < (delta_den : ℚ) := by exact_mod_cast hden
  have hgs_im1 : 0 < gsSqQ B (i - 1) (by omega) := (bStar_props B inv.hdet (i - 1) (by omega)).2.1
  have hD_err := inv.hD_err (i - 1) (by omega)
  have hBi : (78 / 25 : ℚ) ^ i ≤ (78 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hBim1 : (78 / 25 : ℚ) ^ (i - 1) ≤ (78 / 25 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
  have heps : 125 * ((78 / 25 : ℚ) ^ i / (2 : ℚ) ^ P) ≤ 1 / 1000000 := by
    rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [inv.hP_big]
  have h1P : 1 / (2 : ℚ) ^ P ≤ 1 / 1000000 := by
    have : (1 : ℚ) ≤ 125 * (78 / 25 : ℚ) ^ i := by
      have : (1 : ℚ) ≤ (78 / 25 : ℚ) ^ i := one_le_pow₀ (by norm_num)
      linarith
    have hdiv : 1 / (2 : ℚ) ^ P ≤ (125 * (78 / 25 : ℚ) ^ i) / (2 : ℚ) ^ P :=
      (div_le_div_iff_of_pos_right hP_pos).mpr this
    linarith [show (125 * (78 / 25 : ℚ) ^ i) / (2 : ℚ) ^ P = 125 * ((78 / 25 : ℚ) ^ i / (2 : ℚ) ^ P) by ring]
  have hlow_im1 := fp_gsSqQ_lower inv (by omega : i - 1 < i)
  have ha_pow : alpha ^ (i - 1) ≤ (78 / 25 : ℚ) ^ i :=
    (pow_le_pow_left₀ (by linarith [inv.halpha_ge]) (by linarith [inv.halpha_le] : alpha ≤ 78 / 25) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1_le_d : 1 / (2 : ℚ) ^ P ≤ (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
    calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
      _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ (i - 1) * gsSqQ B (i - 1) (by omega)) :=
          mul_le_mul_of_nonneg_left hlow_im1 (by positivity)
      _ = (alpha ^ (i - 1) / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) := by ring
      _ ≤ ((78 / 25 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B (i - 1) (by omega) :=
          mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr ha_pow) hgs_im1.le
      _ ≤ (1 / 1000000 : ℚ) * gsSqQ B (i - 1) (by omega) := by
          have : (78 / 25 : ℚ) ^ i / (2 : ℚ) ^ P ≤ 1 / 1000000 := by
            have : (0 : ℚ) ≤ (78 / 25 : ℚ) ^ i / (2 : ℚ) ^ P := by positivity
            linarith [heps]
          exact mul_le_mul_of_nonneg_right this hgs_im1.le
  -- Bound |mu2_d / 2^P - mu^2 * d_{i-1}| <= (8/1000000) * d_{i-1}
  have hMU_sm : |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤ 4 / 1000000 := by
    have : 189 * ((78 / 25 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P) ≤ 4 / 1000000 := by
      have h1 : (78 / 25 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P ≤ (78 / 25 : ℚ) ^ i / (2 : ℚ) ^ P :=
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
    have : 125 * ((78 / 25 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P) ≤ 1 / 1000000 := by
      have h1 : (78 / 25 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P ≤ (78 / 25 : ℚ) ^ i / (2 : ℚ) ^ P :=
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
    have hprod : (1 / alpha) * (125 * ((78 / 25 : ℚ) ^ i / (2 : ℚ) ^ P)) ≤ 1 / 1000000 := by
      calc (1 / alpha) * (125 * ((78 / 25 : ℚ) ^ i / (2 : ℚ) ^ P))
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
    refine ⟨hlov_out, ?_⟩
    calc |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqQ B i hi|
        ≤ (1 / alpha) * (125 * ((78 / 25 : ℚ) ^ i / (2 : ℚ) ^ P)) * gsSqQ B (i - 1) (by omega) := hRi_err
      _ ≤ (1 / alpha) * (125 * ((78 / 25 : ℚ) ^ i / (2 : ℚ) ^ P)) * (alpha * gsSqQ B i hi) :=
          mul_le_mul_of_nonneg_left hlov_out (by positivity)
      _ = 125 * ((78 / 25 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqQ B i hi := by
          field_simp [halpha_pos.ne']

-- =====================================================================
-- 3. Unreduced Cholesky pass error bound (pure ℚ, zero Real.sqrt)
-- =====================================================================

/-- Pure-`ℚ` Cauchy-Schwarz bound on `|gsR B i l|` and `|gsMuQ B i l|` using `alpha ≤ 539/400 < (7/6)^2`. -/
theorem fp_gsR_abs_le {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hi : i < k) {S1 : ℚ} (hS1 : 1 ≤ S1) (hrow : rowSqQ B i hi ≤ S1 ^ 2)
    {l : Nat} (hl : l < i) :
    |gsR B i l hi (by omega)| ≤ S1 * (587 / 500 : ℚ) ^ l * gsSqQ B l (by omega) ∧
    |gsMuQ B i l hi (by omega)| ≤ S1 * (587 / 500 : ℚ) ^ l := by
  have hik : i ≤ k := inv.hi
  have hgs_l : 0 < gsSqQ B l (by omega) := (bStar_props B inv.hdet l (by omega)).2.1
  have hcs := gsR_sq_le_rowSqQ_mul_gsSqQ B hi (by omega : l < k)
  have hlow := fp_gsSqQ_lower inv hl
  have halp_sq : alpha ≤ (587 / 500 : ℚ) ^ 2 := by linarith [inv.halpha_le]
  have hpow : alpha ^ l ≤ ((587 / 500 : ℚ) ^ l) ^ 2 := by
    calc alpha ^ l ≤ ((587 / 500 : ℚ) ^ 2) ^ l := pow_le_pow_left₀ (by linarith [inv.halpha_ge]) halp_sq l
      _ = ((587 / 500 : ℚ) ^ l) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have h1_le : (1 : ℚ) ≤ ((587 / 500 : ℚ) ^ l) ^ 2 * gsSqQ B l (by omega) :=
    hlow.trans (mul_le_mul_of_nonneg_right hpow hgs_l.le)
  have hsq : (gsR B i l hi (by omega)) ^ 2 ≤ (S1 * (587 / 500 : ℚ) ^ l * gsSqQ B l (by omega)) ^ 2 := by
    calc (gsR B i l hi (by omega)) ^ 2
        ≤ rowSqQ B i hi * gsSqQ B l (by omega) := hcs
      _ ≤ S1 ^ 2 * gsSqQ B l (by omega) := mul_le_mul_of_nonneg_right hrow hgs_l.le
      _ = S1 ^ 2 * (1 * gsSqQ B l (by omega)) := by ring
      _ ≤ S1 ^ 2 * ((((587 / 500 : ℚ) ^ l) ^ 2 * gsSqQ B l (by omega)) * gsSqQ B l (by omega)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le hgs_l.le) (by positivity)
      _ = (S1 * (587 / 500 : ℚ) ^ l * gsSqQ B l (by omega)) ^ 2 := by ring
  have hrhs_nn : 0 ≤ S1 * (587 / 500 : ℚ) ^ l * gsSqQ B l (by omega) :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) hgs_l.le
  have hR_abs : |gsR B i l hi (by omega)| ≤ S1 * (587 / 500 : ℚ) ^ l * gsSqQ B l (by omega) := by
    have h := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hrhs_nn] at h
  refine ⟨hR_abs, ?_⟩
  have hmu_eq : gsMuQ B i l hi (by omega) = gsR B i l hi (by omega) / gsSqQ B l (by omega) := by
    rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hl, mul_div_cancel_right₀ _ hgs_l.ne']
  rw [hmu_eq, abs_div, abs_of_pos hgs_l, div_le_iff₀ hgs_l]
  exact hR_abs

/-- Geometric sum contraction for unreduced Cholesky error with base `4`:
`∑_{l<j} (189 * (70821/20000)^l + (502/1000) * 166 * 4^l) * alpha^(j - l) + j * alpha^j ≤ 166 * 4^j`. -/
theorem fp_unred_geom_sum_le {alpha : ℚ} (ha_nn : 0 ≤ alpha) (ha_le : alpha ≤ 13773 / 10000) :
    ∀ j : Nat, 1 ≤ j →
      (∑ l ∈ Finset.range j, (189 * (22893 / 6250 : ℚ) ^ l + 20833 / 250 * (22893 / 6250 : ℚ) ^ l) * alpha ^ (j - l)) +
        (j : ℚ) * alpha ^ j ≤ 166 * (22893 / 6250 : ℚ) ^ j := by
  intro j hj
  have h1 : ∑ l ∈ Finset.range j, (189 * (22893 / 6250 : ℚ) ^ l + 20833 / 250 * (22893 / 6250 : ℚ) ^ l) * alpha ^ (j - l) ≤
      ∑ l ∈ Finset.range j, (189 * (22893 / 6250 : ℚ) ^ l + 20833 / 250 * (22893 / 6250 : ℚ) ^ l) * (13773 / 10000 : ℚ) ^ (j - l) :=
    Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn ha_le _) (by positivity)
  have h2 : (j : ℚ) * alpha ^ j ≤ (j : ℚ) * (13773 / 10000 : ℚ) ^ j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn ha_le _) (Nat.cast_nonneg _)
  have hg91 : ∑ l ∈ Finset.range j, (22893 / 6250 : ℚ) ^ l * (13773 / 10000 : ℚ) ^ (j - l) =
      (22955 / 38093 : ℚ) * ((22893 / 6250 : ℚ) ^ j - (13773 / 10000 : ℚ) ^ j) := by
    clear hj h1 h2
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hshift : ∑ l ∈ Finset.range m, (22893 / 6250 : ℚ) ^ l * (13773 / 10000 : ℚ) ^ (m + 1 - l) =
          (13773 / 10000 : ℚ) * ∑ l ∈ Finset.range m, (22893 / 6250 : ℚ) ^ l * (13773 / 10000 : ℚ) ^ (m - l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlm : l < m := Finset.mem_range.mp hl
        rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ]; ring
      rw [hshift, ih, show m + 1 - m = 1 by omega, pow_one, pow_succ, pow_succ]; ring
  have hg4 : ∑ l ∈ Finset.range j, (22893 / 6250 : ℚ) ^ l * (13773 / 10000 : ℚ) ^ (j - l) =
      (22955 / 38093 : ℚ) * ((22893 / 6250 : ℚ) ^ j - (13773 / 10000 : ℚ) ^ j) := by
    clear hj h1 h2 hg91
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hshift : ∑ l ∈ Finset.range m, (22893 / 6250 : ℚ) ^ l * (13773 / 10000 : ℚ) ^ (m + 1 - l) =
          (13773 / 10000 : ℚ) * ∑ l ∈ Finset.range m, (22893 / 6250 : ℚ) ^ l * (13773 / 10000 : ℚ) ^ (m - l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlm : l < m := Finset.mem_range.mp hl
        rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ]; ring
      rw [hshift, ih, show m + 1 - m = 1 by omega, pow_one, pow_succ, pow_succ]; ring
  have hlin : (j : ℚ) * (13773 / 10000 : ℚ) ^ j ≤ (1 / 2 : ℚ) * (22893 / 6250 : ℚ) ^ j := by
    clear h1 h2 hg91 hg4
    induction j with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; norm_num
      · have ihm := ih (by omega)
        have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (show 1 ≤ m by omega)
        have h4m : (0 : ℚ) ≤ (22893 / 6250 : ℚ) ^ m := by positivity
        rw [pow_succ, pow_succ]
        have hstep : ((m + 1 : Nat) : ℚ) * ((13773 / 10000 : ℚ) ^ m * (13773 / 10000)) ≤
            2 * ((m : ℚ) * (13773 / 10000 : ℚ) ^ m) * (13773 / 10000) := by
          push_cast; nlinarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 13773 / 10000) m]
        nlinarith
  have hsplit : ∑ l ∈ Finset.range j, (189 * (22893 / 6250 : ℚ) ^ l + 20833 / 250 * (22893 / 6250 : ℚ) ^ l) * (13773 / 10000 : ℚ) ^ (j - l) =
      189 * ((22955 / 38093 : ℚ) * ((22893 / 6250 : ℚ) ^ j - (13773 / 10000 : ℚ) ^ j)) +
        20833 / 250 * ((22955 / 38093 : ℚ) * ((22893 / 6250 : ℚ) ^ j - (13773 / 10000 : ℚ) ^ j)) := by
    rw [← hg91, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h91_le : (22893 / 6250 : ℚ) ^ j ≤ (22893 / 6250 : ℚ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have h34_nn : (0 : ℚ) ≤ (13773 / 10000 : ℚ) ^ j := by positivity
  have h4_nn : (0 : ℚ) ≤ (22893 / 6250 : ℚ) ^ j := by positivity
  linarith [h1, h2, hsplit, hlin, h91_le]

/-- Fixed-point Cholesky pass on an UNREDUCED row `i` (`rowSqQ B i ≤ S1^2`, `1 ≤ S1`):
proves `|R_row[j]/2^P - gsR B i j| ≤ 166 * (4^j * S1 / 2^P) * gsSqQ B j` and
`|MU_row[j]/2^P - gsMuQ B i j| ≤ 293 * (4^j * S1 / 2^P)` for all `j < i`. -/
theorem fp_cholesky_unreduced_err {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hi : i < k) {S1 : ℚ} (hS1 : 1 ≤ S1) (hrow : rowSqQ B i hi ≤ S1 ^ 2)
    (R_row MU_row : Nat → Int)
    (hR_def : ∀ j (hj : j < i), R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ P -
      ∑ l ∈ Finset.range j, (MU j l * R_row l) / ((2 : Int) ^ P))
    (hMU_def : ∀ j < i, MU_row j = (R_row j * (2 : Int) ^ P) / D j) :
    ∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        166 * ((22893 / 6250 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤
        293 * ((22893 / 6250 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) := by
  have hik : i ≤ k := inv.hi
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hS1_pos : (0 : ℚ) < S1 := by linarith
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hgs_j : 0 < gsSqQ B j (by omega) := (bStar_props B inv.hdet j (by omega)).2.1
    have hR_err : |(R_row j : ℚ) / (2 : ℚ) ^ P - gsR B i j hi (by omega)| ≤
        166 * ((22893 / 6250 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) := by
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
            ∑ l : Fin j, ((189 * (22893 / 6250 : ℚ) ^ l.val + 20833 / 250 * (22893 / 6250 : ℚ) ^ l.val) * alpha ^ (j - l.val) +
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
                have hB : (78 / 25 : ℚ) ^ l.val ≤ (78 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
                have hsm : 189 * ((78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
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
                  (189 * ((78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * (S1 * (587 / 500 : ℚ) ^ l.val * gsSqQ B l.val (by omega)) :=
                mul_le_mul hM_err hr_abs (abs_nonneg _) (by positivity)
              have ht2 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| *
                  |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsR B i l.val hi (by omega)| ≤
                  (502 / 1000 : ℚ) * (166 * ((22893 / 6250 : ℚ) ^ l.val * S1 / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) :=
                mul_le_mul hM_abs hRl (abs_nonneg _) (by positivity)
              have hB76 : (78 / 25 : ℚ) ^ l.val * (587 / 500 : ℚ) ^ l.val = (22893 / 6250 : ℚ) ^ l.val := by
                rw [← mul_pow]; norm_num
              have ht12 : (189 * ((78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * (S1 * (587 / 500 : ℚ) ^ l.val * gsSqQ B l.val (by omega)) +
                  (502 / 1000 : ℚ) * (166 * ((22893 / 6250 : ℚ) ^ l.val * S1 / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) ≤
                  ((189 * (22893 / 6250 : ℚ) ^ l.val + 20833 / 250 * (22893 / 6250 : ℚ) ^ l.val) * alpha ^ (j - l.val)) *
                    S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
                have heq : (189 * ((78 / 25 : ℚ) ^ l.val / (2 : ℚ) ^ P)) * (S1 * (587 / 500 : ℚ) ^ l.val * gsSqQ B l.val (by omega)) +
                    (502 / 1000 : ℚ) * (166 * ((22893 / 6250 : ℚ) ^ l.val * S1 / (2 : ℚ) ^ P) * gsSqQ B l.val (by omega)) =
                    ((189 * (22893 / 6250 : ℚ) ^ l.val + 20833 / 250 * (22893 / 6250 : ℚ) ^ l.val) * S1 / (2 : ℚ) ^ P) *
                      gsSqQ B l.val (by omega) := by
                  rw [← hB76]; ring
                rw [heq]
                calc _ ≤ ((189 * (22893 / 6250 : ℚ) ^ l.val + 20833 / 250 * (22893 / 6250 : ℚ) ^ l.val) * S1 / (2 : ℚ) ^ P) *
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
              have hcomb : ((189 * (22893 / 6250 : ℚ) ^ l.val + 20833 / 250 * (22893 / 6250 : ℚ) ^ l.val) * alpha ^ (j - l.val)) *
                    S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) +
                    (alpha ^ j * S1 / (2 : ℚ) ^ P) * gsSqQ B j (by omega) =
                  ((189 * (22893 / 6250 : ℚ) ^ l.val + 20833 / 250 * (22893 / 6250 : ℚ) ^ l.val) * alpha ^ (j - l.val) +
                    alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by ring
              calc _ ≤ _ := hpt
                _ ≤ _ := by linarith [ht1, ht2, ht12, ht3, hcomb]
        have hgeom := fp_unred_geom_sum_le (by linarith [inv.halpha_ge]) inv.halpha_le j hj1
        have hfact : ∑ l : Fin j, ((189 * (22893 / 6250 : ℚ) ^ l.val + 20833 / 250 * (22893 / 6250 : ℚ) ^ l.val) * alpha ^ (j - l.val) +
              alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) =
            ((∑ l ∈ Finset.range j, (189 * (22893 / 6250 : ℚ) ^ l + 20833 / 250 * (22893 / 6250 : ℚ) ^ l) * alpha ^ (j - l)) +
              (j : ℚ) * alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := by
          rw [Fin.sum_univ_eq_sum_range (fun l => ((189 * (22893 / 6250 : ℚ) ^ l + 20833 / 250 * (22893 / 6250 : ℚ) ^ l) *
            alpha ^ (j - l) + alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega)) j]
          rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hfact] at hsum_le
        calc _ ≤ ((∑ l ∈ Finset.range j, (189 * (22893 / 6250 : ℚ) ^ l + 20833 / 250 * (22893 / 6250 : ℚ) ^ l) * alpha ^ (j - l)) +
              (j : ℚ) * alpha ^ j) * S1 / (2 : ℚ) ^ P * gsSqQ B j (by omega) := hsum_le
          _ ≤ (166 * ((22893 / 6250 : ℚ) ^ j * S1 / (2 : ℚ) ^ P)) * gsSqQ B j (by omega) := by
              have hmul := mul_le_mul_of_nonneg_right hgeom hS1_pos.le
              have hdiv := (div_le_div_iff_of_pos_right hP_pos).mpr hmul
              have hring : 166 * (22893 / 6250 : ℚ) ^ j * S1 / (2 : ℚ) ^ P = 166 * ((22893 / 6250 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) := by ring
              rw [hring] at hdiv
              exact mul_le_mul_of_nonneg_right hdiv hgs_j.le
    refine ⟨hR_err, ?_⟩
    have hD_pos := (fp_D_pos inv hj).1
    have hmu_le := (fp_gsR_abs_le inv hi hS1 hrow hj).2
    have hM_le : |gsR B i j hi (by omega) / gsSqQ B j (by omega)| ≤ S1 * (587 / 500 : ℚ) ^ j := by
      rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hj, mul_div_cancel_right₀ _ hgs_j.ne']
      exact hmu_le
    have hq := fp_quot_err hgs_j hD_pos hR_err (inv.hD_err j hj) hM_le
    rw [gsR_eq_mu_mul_gsSqQ B inv.hdet hi (by omega) hj, mul_div_cancel_right₀ _ hgs_j.ne'] at hq
    rw [hMU_def j hj]
    have hB76 : (587 / 500 : ℚ) ^ j * (78 / 25 : ℚ) ^ j ≤ (22893 / 6250 : ℚ) ^ j := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
    have hprod_le : S1 * (587 / 500 : ℚ) ^ j * (125 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P)) ≤
        125 * ((22893 / 6250 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) := by
      have heq : S1 * (587 / 500 : ℚ) ^ j * (125 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P)) =
          125 * (((587 / 500 : ℚ) ^ j * (78 / 25 : ℚ) ^ j) * S1 / (2 : ℚ) ^ P) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hP_pos).mpr (mul_le_mul_of_nonneg_right hB76 hS1_pos.le)) (by norm_num)
    have h1P : 1 / (2 : ℚ) ^ P ≤ (22893 / 6250 : ℚ) ^ j * S1 / (2 : ℚ) ^ P := by
      have h4ge1 : (1 : ℚ) ≤ (22893 / 6250 : ℚ) ^ j * S1 := by
        calc (1 : ℚ) = 1 * 1 := by ring
          _ ≤ (22893 / 6250 : ℚ) ^ j * S1 := mul_le_mul (one_le_pow₀ (by norm_num)) hS1 (by norm_num) (by positivity)
      exact (div_le_div_iff_of_pos_right hP_pos).mpr h4ge1
    have hbase_nn : (0 : ℚ) ≤ (22893 / 6250 : ℚ) ^ j * S1 / (2 : ℚ) ^ P := by positivity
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
under `650000 * 4^k * S1 ≤ 2^P`, proves:
1. Same row lattice, preserved determinant, all rows `< i` unchanged, all `gsSqQ` unchanged.
2. Every quotient `|q_j| ≤ 3 * (44/25)^i * S1` and every intermediate entry `|B_cur[i][c]| ≤ 7 * (44/25)^i * S1^2`.
3. Final reduced row satisfies `∀ l < i, |gsMuQ B_fin i l| ≤ 501 / 1000`. -/
theorem fp_size_reduce_correct {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D i P alpha)
    (hi : i < k) (hP1 : 1 ≤ P) {S1 : ℚ} (hS1 : 1 ≤ S1)
    (hP_unred : 650000 * (22893 / 6250 : ℚ) ^ k * S1 ≤ (2 : ℚ) ^ P)
    (hrows_S1 : ∀ a (ha : a ≤ i), rowSqQ B a (by omega) ≤ S1 ^ 2)
    (MU_row : Nat → Int)
    (hMU_init : ∀ l (hl : l < i),
      |(MU_row l : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l hi (by omega)| ≤
        293 * ((22893 / 6250 : ℚ) ^ l * S1 / (2 : ℚ) ^ P)) :
    let res := fpSizeReduceLoop MU i P hi i (B, MU_row)
    SameRowLat res.1 B ∧
    (Matrix.of res.1).det = (Matrix.of B).det ∧
    (∀ a (ha : a < i), res.1 ⟨a, by omega⟩ = B ⟨a, by omega⟩) ∧
    (∀ l (hl : l < i), |gsMuQ res.1 i l hi (by omega)| ≤ 501 / 1000) := by
  have hik : i ≤ k := inv.hi
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  let U0 : ℚ := S1 * (587 / 500 : ℚ) ^ i + 2
  have hU0_pos : 0 < U0 := by dsimp only [U0]; positivity
  have hU0_le : U0 ≤ 3 * S1 * (587 / 500 : ℚ) ^ i := by
    have h76 : (1 : ℚ) ≤ (587 / 500 : ℚ) ^ i := one_le_pow₀ (by norm_num)
    have hmul : (1 : ℚ) ≤ S1 * (587 / 500 : ℚ) ^ i := by
      calc (1 : ℚ) = 1 * 1 := by ring
        _ ≤ S1 * (587 / 500 : ℚ) ^ i := mul_le_mul hS1 h76 (by norm_num) (by linarith)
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
          293 * ((22893 / 6250 : ℚ) ^ l * S1 / (2 : ℚ) ^ P) +
            (18900 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (i - rem) - 1) * U0 * ((78 / 25 : ℚ) ^ l / (2 : ℚ) ^ P)) →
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
        have hm_j : (151 / 100 : ℚ) ^ m * (78 / 25 : ℚ) ^ j ≤ (78 / 25 : ℚ) ^ (i - 1) := by
          calc (151 / 100 : ℚ) ^ m * (78 / 25 : ℚ) ^ j
              ≤ (78 / 25 : ℚ) ^ m * (78 / 25 : ℚ) ^ j :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by positivity)
            _ = (78 / 25 : ℚ) ^ (m + j) := (pow_add (78 / 25) m j).symm
            _ = (78 / 25 : ℚ) ^ (i - 1) := by rw [show m + j = i - 1 by omega]
        have hBi : (78 / 25 : ℚ) ^ (i - 1) * (587 / 500 : ℚ) ^ i ≤ (25 / 78 : ℚ) * (22893 / 6250 : ℚ) ^ i := by
          have hBsplit : (78 / 25 : ℚ) ^ i = (78 / 25 : ℚ) * (78 / 25 : ℚ) ^ (i - 1) := by
            conv_lhs => rw [show i = (i - 1) + 1 by omega]
            rw [pow_succ]; ring
          have h91 : (78 / 25 : ℚ) ^ i * (587 / 500 : ℚ) ^ i ≤ (22893 / 6250 : ℚ) ^ i := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
          rw [hBsplit] at h91; linarith
        have hterm2 : (18900 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * U0 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P) ≤
            357 * ((22893 / 6250 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
          have hnn : (0 : ℚ) ≤ U0 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P) := by positivity
          calc (18900 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * U0 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P)
              = (18900 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * (U0 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P)) := by ring
            _ ≤ (18900 / 51 : ℚ) * (151 / 100 : ℚ) ^ m * (U0 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG_le (by norm_num)) hnn
            _ = (18900 / 51 : ℚ) * U0 * ((151 / 100 : ℚ) ^ m * (78 / 25 : ℚ) ^ j) / (2 : ℚ) ^ P := by ring
            _ ≤ (18900 / 51 : ℚ) * (3 * S1 * (587 / 500 : ℚ) ^ i) * (78 / 25 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P := by
                refine (div_le_div_iff_of_pos_right hP_pos).mpr ?_
                have h1 := mul_le_mul_of_nonneg_left hU0_le (by norm_num : (0 : ℚ) ≤ 18900 / 51)
                exact mul_le_mul h1 hm_j (by positivity) (by positivity)
            _ = (18900 / 17 : ℚ) * S1 * ((78 / 25 : ℚ) ^ (i - 1) * (587 / 500 : ℚ) ^ i) / (2 : ℚ) ^ P := by ring
            _ ≤ (18900 / 17 : ℚ) * S1 * ((25 / 78 : ℚ) * (22893 / 6250 : ℚ) ^ i) / (2 : ℚ) ^ P := by
                refine (div_le_div_iff_of_pos_right hP_pos).mpr ?_
                exact mul_le_mul_of_nonneg_left hBi (by positivity)
            _ ≤ 357 * ((22893 / 6250 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
                have h4s : (0 : ℚ) ≤ (22893 / 6250 : ℚ) ^ i * S1 / (2 : ℚ) ^ P := by positivity
                have heq : (18900 / 17 : ℚ) * S1 * ((25 / 78 : ℚ) * (22893 / 6250 : ℚ) ^ i) / (2 : ℚ) ^ P =
                    (78750 / 221 : ℚ) * ((22893 / 6250 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by ring
                rw [heq]; linarith
        have h4_j : (22893 / 6250 : ℚ) ^ j ≤ (22893 / 6250 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
        have h4_i : (22893 / 6250 : ℚ) ^ i ≤ (22893 / 6250 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have hterm1 : 293 * ((22893 / 6250 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) ≤ 293 * ((22893 / 6250 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
          refine mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hP_pos).mpr ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_right h4_j (by linarith)
        have hbig : 650 * ((22893 / 6250 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
          rw [mul_div_assoc', div_le_iff₀ hP_pos]
          have h4s : (22893 / 6250 : ℚ) ^ i * S1 ≤ (22893 / 6250 : ℚ) ^ k * S1 := mul_le_mul_of_nonneg_right h4_i (by linarith)
          linarith [hP_unred]
        have h4nn : 0 ≤ (22893 / 6250 : ℚ) ^ i * S1 / (2 : ℚ) ^ P := by positivity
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
            ((151 / 100 : ℚ) ^ m * U0) * (189 * ((78 / 25 : ℚ) ^ l / (2 : ℚ) ^ P)) :=
          mul_le_mul hq_abs hmu_err (abs_nonneg _) (by positivity)
        have htele : (18900 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * U0 * ((78 / 25 : ℚ) ^ l / (2 : ℚ) ^ P) +
            ((151 / 100 : ℚ) ^ m * U0) * (189 * ((78 / 25 : ℚ) ^ l / (2 : ℚ) ^ P)) =
            (18900 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (i - j) - 1) * U0 * ((78 / 25 : ℚ) ^ l / (2 : ℚ) ^ P) := by
          rw [hm_eq, pow_succ]; ring
        linarith [htri, herr_l, hqmul, htele]
  -- Instantiate loop at rem = i
  apply hloop i le_rfl B MU_row (sameRowLat_refl B) rfl (fun _ _ => rfl)
  · intro t ht1 ht2; omega
  · intro l hl
    rw [Nat.sub_self, pow_zero, one_mul]
    have hmu_le := (fp_gsR_abs_le inv hi hS1 (hrows_S1 i le_rfl) hl).2
    have h76 : (587 / 500 : ℚ) ^ l ≤ (587 / 500 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : S1 * (587 / 500 : ℚ) ^ l ≤ S1 * (587 / 500 : ℚ) ^ i := mul_le_mul_of_nonneg_left h76 (by linarith)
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
    (151 / 100 : ℚ) ^ (i - rem) * (S1 * (587 / 500 : ℚ) ^ i + 2)
  herr : ∀ l (hl : l < rem),
    |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| ≤
      293 * ((22893 / 6250 : ℚ) ^ l * S1 / (2 : ℚ) ^ P) +
        (18900 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (i - rem) - 1) * (S1 * (587 / 500 : ℚ) ^ i + 2) * ((78 / 25 : ℚ) ^ l / (2 : ℚ) ^ P)
  hbnd : ∀ c : Fin k, |(B_cur ⟨i, hi⟩ c : ℚ)| ≤
    S1 + (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (i - rem) - 1) * (S1 * (587 / 500 : ℚ) ^ i + 2) * S1

/-- Single backward size-reduction step (`rem = j + 1 → j`), proving exact bit-width bounds on `q`,
`MU_cur`, and `B_cur[i][c]` alongside preservation of `FPSizeRedInv`. -/
theorem fp_size_reduce_step {k : Nat} {B0 B_cur : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {MU_cur : Nat → Int} {i j P : Nat} {alpha S1 : ℚ}
    (inv : FPCholeskyInv B0 MU D i P alpha) (hi : i < k) (hP1 : 1 ≤ P) (hS1 : 1 ≤ S1)
    (hP_unred : 650000 * (22893 / 6250 : ℚ) ^ k * S1 ≤ (2 : ℚ) ^ P)
    (hrows_S1 : ∀ a (ha : a < i), rowSqQ B0 a (by omega) ≤ S1 ^ 2)
    (sri : FPSizeRedInv B0 B_cur MU MU_cur i (j + 1) P hi S1) :
    let q : Int := (MU_cur j + (2 : Int) ^ (P - 1)) / ((2 : Int) ^ P)
    let B_next := rowUpdate B_cur ⟨i, hi⟩ ⟨j, lt_trans (Nat.lt_of_succ_le sri.hrem) hi⟩ q
    let MU_next := fun l => if l < j then MU_cur l - q * MU j l else MU_cur l
    |(q : ℚ)| ≤ 3 * (88637 / 50000 : ℚ) ^ i * S1 ∧
    (∀ l, l < j + 1 → |(MU_cur l : ℚ) / (2 : ℚ) ^ P| ≤ 3 * (88637 / 50000 : ℚ) ^ i * S1) ∧
    (∀ c : Fin k, |(B_next ⟨i, hi⟩ c : ℚ)| ≤ 7 * (88637 / 50000 : ℚ) ^ i * S1 ^ 2) ∧
    FPSizeRedInv B0 B_next MU MU_next i j P hi S1 := by
  have hik : i ≤ k := inv.hi
  have hj1 : j + 1 ≤ i := sri.hrem
  have hji : j < i := by omega
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  let U0 : ℚ := S1 * (587 / 500 : ℚ) ^ i + 2
  have hU0_pos : 0 < U0 := by dsimp only [U0]; positivity
  have hU0_le : U0 ≤ 3 * S1 * (587 / 500 : ℚ) ^ i := by
    have h76 : (1 : ℚ) ≤ (587 / 500 : ℚ) ^ i := one_le_pow₀ (by norm_num)
    have hmul : (1 : ℚ) ≤ S1 * (587 / 500 : ℚ) ^ i := by
      calc (1 : ℚ) = 1 * 1 := by ring
        _ ≤ S1 * (587 / 500 : ℚ) ^ i := mul_le_mul hS1 h76 (by norm_num) (by linarith)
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
    have hm_l : (151 / 100 : ℚ) ^ m * (78 / 25 : ℚ) ^ l ≤ (78 / 25 : ℚ) ^ (i - 1) := by
      calc (151 / 100 : ℚ) ^ m * (78 / 25 : ℚ) ^ l
          ≤ (78 / 25 : ℚ) ^ m * (78 / 25 : ℚ) ^ l :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by positivity)
        _ = (78 / 25 : ℚ) ^ (m + l) := (pow_add (78 / 25) m l).symm
        _ ≤ (78 / 25 : ℚ) ^ (i - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hBi : (78 / 25 : ℚ) ^ (i - 1) * (587 / 500 : ℚ) ^ i ≤ (25 / 78 : ℚ) * (22893 / 6250 : ℚ) ^ i := by
      have hBsplit : (78 / 25 : ℚ) ^ i = (78 / 25 : ℚ) * (78 / 25 : ℚ) ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        rw [pow_succ]; ring
      have h91 : (78 / 25 : ℚ) ^ i * (587 / 500 : ℚ) ^ i ≤ (22893 / 6250 : ℚ) ^ i := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
      rw [hBsplit] at h91; linarith
    have hterm2 : (18900 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * U0 * ((78 / 25 : ℚ) ^ l / (2 : ℚ) ^ P) ≤
        357 * ((22893 / 6250 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
      have hnn : (0 : ℚ) ≤ U0 * ((78 / 25 : ℚ) ^ l / (2 : ℚ) ^ P) := by positivity
      calc (18900 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * U0 * ((78 / 25 : ℚ) ^ l / (2 : ℚ) ^ P)
          = (18900 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * (U0 * ((78 / 25 : ℚ) ^ l / (2 : ℚ) ^ P)) := by ring
        _ ≤ (18900 / 51 : ℚ) * (151 / 100 : ℚ) ^ m * (U0 * ((78 / 25 : ℚ) ^ l / (2 : ℚ) ^ P)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG_le (by norm_num)) hnn
        _ = (18900 / 51 : ℚ) * U0 * ((151 / 100 : ℚ) ^ m * (78 / 25 : ℚ) ^ l) / (2 : ℚ) ^ P := by ring
        _ ≤ (18900 / 51 : ℚ) * (3 * S1 * (587 / 500 : ℚ) ^ i) * (78 / 25 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P := by
            refine (div_le_div_iff_of_pos_right hP_pos).mpr ?_
            have h1 := mul_le_mul_of_nonneg_left hU0_le (by norm_num : (0 : ℚ) ≤ 18900 / 51)
            exact mul_le_mul h1 hm_l (by positivity) (by positivity)
        _ = (18900 / 17 : ℚ) * S1 * ((78 / 25 : ℚ) ^ (i - 1) * (587 / 500 : ℚ) ^ i) / (2 : ℚ) ^ P := by ring
        _ ≤ (18900 / 17 : ℚ) * S1 * ((25 / 78 : ℚ) * (22893 / 6250 : ℚ) ^ i) / (2 : ℚ) ^ P := by
            refine (div_le_div_iff_of_pos_right hP_pos).mpr ?_
            exact mul_le_mul_of_nonneg_left hBi (by positivity)
        _ ≤ 357 * ((22893 / 6250 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
            have h4s : (0 : ℚ) ≤ (22893 / 6250 : ℚ) ^ i * S1 / (2 : ℚ) ^ P := by positivity
            have heq : (18900 / 17 : ℚ) * S1 * ((25 / 78 : ℚ) * (22893 / 6250 : ℚ) ^ i) / (2 : ℚ) ^ P =
                (78750 / 221 : ℚ) * ((22893 / 6250 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by ring
            rw [heq]; linarith
    have h4_l : (22893 / 6250 : ℚ) ^ l ≤ (22893 / 6250 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4_i : (22893 / 6250 : ℚ) ^ i ≤ (22893 / 6250 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hterm1 : 293 * ((22893 / 6250 : ℚ) ^ l * S1 / (2 : ℚ) ^ P) ≤ 293 * ((22893 / 6250 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) := by
      refine mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hP_pos).mpr ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_right h4_l (by linarith)
    have hbig : 650 * ((22893 / 6250 : ℚ) ^ i * S1 / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
      rw [mul_div_assoc', div_le_iff₀ hP_pos]
      have h4s : (22893 / 6250 : ℚ) ^ i * S1 ≤ (22893 / 6250 : ℚ) ^ k * S1 := mul_le_mul_of_nonneg_right h4_i (by linarith)
      linarith [hP_unred]
    have h4nn : 0 ≤ (22893 / 6250 : ℚ) ^ i * S1 / (2 : ℚ) ^ P := by positivity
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
  have hpowGS : (151 / 100 : ℚ) ^ m * U0 ≤ 3 * (88637 / 50000 : ℚ) ^ i * S1 := by
    have hm_le_i : (151 / 100 : ℚ) ^ m ≤ (151 / 100 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have hprod : (151 / 100 : ℚ) ^ i * (587 / 500 : ℚ) ^ i = (88637 / 50000 : ℚ) ^ i := by rw [← mul_pow]; norm_num
    calc (151 / 100 : ℚ) ^ m * U0
        ≤ (151 / 100 : ℚ) ^ i * (3 * S1 * (587 / 500 : ℚ) ^ i) :=
          mul_le_mul hm_le_i hU0_le hU0_pos.le (by positivity)
      _ = 3 * ((151 / 100 : ℚ) ^ i * (587 / 500 : ℚ) ^ i) * S1 := by ring
      _ = 3 * (88637 / 50000 : ℚ) ^ i * S1 := by rw [hprod]
  have hpowGS_succ : (151 / 100 : ℚ) ^ (m + 1) * U0 ≤ 3 * (88637 / 50000 : ℚ) ^ i * S1 := by
    have hm1_le_i : (151 / 100 : ℚ) ^ (m + 1) ≤ (151 / 100 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have hprod : (151 / 100 : ℚ) ^ i * (587 / 500 : ℚ) ^ i = (88637 / 50000 : ℚ) ^ i := by rw [← mul_pow]; norm_num
    calc (151 / 100 : ℚ) ^ (m + 1) * U0
        ≤ (151 / 100 : ℚ) ^ i * (3 * S1 * (587 / 500 : ℚ) ^ i) :=
          mul_le_mul hm1_le_i hU0_le hU0_pos.le (by positivity)
      _ = 3 * ((151 / 100 : ℚ) ^ i * (587 / 500 : ℚ) ^ i) * S1 := by ring
      _ = 3 * (88637 / 50000 : ℚ) ^ i * S1 := by rw [hprod]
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
    have h1 : (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (m + 1) - 1) * U0 * S1 ≤ 6 * (88637 / 50000 : ℚ) ^ i * S1 ^ 2 := by
      have hsub_le : (151 / 100 : ℚ) ^ (m + 1) - 1 ≤ (151 / 100 : ℚ) ^ (m + 1) := by linarith
      calc (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (m + 1) - 1) * U0 * S1
          = (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (m + 1) - 1) * (U0 * S1) := by ring
        _ ≤ (100 / 51 : ℚ) * (151 / 100 : ℚ) ^ (m + 1) * (U0 * S1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_le (by norm_num)) (by positivity)
        _ = (100 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (m + 1) * U0) * S1 := by ring
        _ ≤ (100 / 51 : ℚ) * (3 * (88637 / 50000 : ℚ) ^ i * S1) * S1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowGS_succ (by norm_num)) (by linarith)
        _ ≤ 6 * (88637 / 50000 : ℚ) ^ i * S1 ^ 2 := by
            have hnn : (0 : ℚ) ≤ (88637 / 50000 : ℚ) ^ i * S1 ^ 2 := by positivity
            have heq : (100 / 51 : ℚ) * (3 * (88637 / 50000 : ℚ) ^ i * S1) * S1 =
                (100 / 17 : ℚ) * ((88637 / 50000 : ℚ) ^ i * S1 ^ 2) := by ring
            rw [heq]; linarith
    have hS1_le : S1 ≤ (88637 / 50000 : ℚ) ^ i * S1 ^ 2 := by
      have hGSge1 : (1 : ℚ) ≤ (88637 / 50000 : ℚ) ^ i := one_le_pow₀ (by norm_num)
      have hsq : S1 ≤ S1 ^ 2 := by nlinarith
      calc S1 = 1 * S1 := (one_mul S1).symm
        _ ≤ (88637 / 50000 : ℚ) ^ i * S1 ^ 2 := mul_le_mul hGSge1 hsq (by linarith) (by positivity)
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
            ((151 / 100 : ℚ) ^ m * U0) * (189 * ((78 / 25 : ℚ) ^ l / (2 : ℚ) ^ P)) :=
          mul_le_mul hq_abs hmu_err (abs_nonneg _) (by positivity)
        have htele : (18900 / 51 : ℚ) * ((151 / 100 : ℚ) ^ m - 1) * U0 * ((78 / 25 : ℚ) ^ l / (2 : ℚ) ^ P) +
            ((151 / 100 : ℚ) ^ m * U0) * (189 * ((78 / 25 : ℚ) ^ l / (2 : ℚ) ^ P)) =
            (18900 / 51 : ℚ) * ((151 / 100 : ℚ) ^ (i - j) - 1) * U0 * ((78 / 25 : ℚ) ^ l / (2 : ℚ) ^ P) := by
          rw [hm_eq, pow_succ]; ring
        linarith [htri, herr_l, hqmul, htele]
      hbnd := hb_next_bnd }

end HermiteSVP.FP

end Submission_FPCholeskyMath

section Submission_FPEnumMath

/-!
# Fixed-Point `<< 128` Fincke-Pohst Enumeration Mathematics (`FPEnumMath`)

100% pure mathematics (zero RV64IM state), reusable across Milestone A (`dim-32` exact SVP)
and Milestone B (`dim-64..1024` Gama-Nguyen slide tower block SVP oracle).

Proves:
1. Bit-exact fixed-point Fincke-Pohst step functions (`fpRem0`, `fpSj`, `fpQ128`, `fpRad64`,
   `fpLo`, `fpHi`, `fpTerm`, `fpRho`, `fpTailRho`).
2. `fp_interval_sound`: exact integer proof that `fpTerm < rem → fpLo ≤ xr ≤ fpHi`.
3. `fp_term_lower_real`, `fp_card_Icc_le`, `fpPadRem_step`, `fpRTop_div_D_le`: bridge to
   `EllipsoidBound.fpEllipPoly` for worst-case cycle certification.
4. `fp_x_abs_le`: backward-induction coordinate bound `|x t| ≤ U_max * (1502/1000)^(q-1-t)`.
5. `fp_rho_approx`: `|fpRho / 2^P - fpProjQForm| ≤ err` for arbitrary block `[a, a+q)`.
6. `fp_e0_in_tree` & `fp_best_is_exact_svp`: when `a = 0, q = k` and `err < 1/4`, the fixed-point
   minimizer is an **exact global shortest nonzero lattice vector**!
7. `blichfeldt_bound_of_check`: uniform computable `Nat` Blichfeldt (1914) verifier for `1 ≤ k ≤ 64`.
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Real HermiteSVP.FP

-- =====================================================================
-- 1. Fixed-Point Fincke-Pohst Functional Model
-- =====================================================================

/-- Initial fixed-point radius `rem0 = floor(1001 * D_a / 1000) + 1`. -/
def fpRem0 (D_a : Int) : Int := (1001 * D_a) / 1000 + 1

/-- Fixed-point partial Gram-Schmidt shift `sj_r = ∑_{t=r+1}^{q-1} x_t * MU[a+t, a+r]`. -/
def fpSj (MU : Nat → Nat → Int) (a r q : Nat) (x : Nat → Int) : Int :=
  ∑ t ∈ Finset.Ico (r + 1) q, x t * MU (a + t) (a + r)

/-- Scaled radius quotient `q128 = floor((rem << 128) / D_r) + 1`. -/
def fpQ128 (rem D_r : Int) : Nat := ((rem * (2 : Int) ^ 128) / D_r).toNat + 1

/-- Integer square-root radius `rad64 = isqrt(q128) + 1`. -/
def fpRad64 (rem D_r : Int) : Int := (Nat.sqrt (fpQ128 rem D_r) : Int) + 1

/-- Arithmetic right shift by `P - 64` bits: `sj64 = floor(sj / 2^(P - 64))`. -/
def fpSj64 (P : Nat) (sj : Int) : Int := sj / (2 : Int) ^ (P - 64)

/-- Lower integer endpoint `lo = floor((-sj64 - rad64 - 1) / 2^64)`. -/
def fpLo (P : Nat) (D_r rem sj : Int) : Int :=
  (-fpSj64 P sj - fpRad64 rem D_r - 1) / (2 : Int) ^ 64

/-- Upper integer endpoint `hi = floor((-sj64 + rad64) / 2^64)`. -/
def fpHi (P : Nat) (D_r rem sj : Int) : Int :=
  (-fpSj64 P sj + fpRad64 rem D_r) / (2 : Int) ^ 64

/-- Fixed-point level contribution `term = floor(floor(u^2 / 2^P) * D_r / 2^P)`. -/
def fpTerm (P : Nat) (D_r sj xr : Int) : Int :=
  let u := sj + xr * (2 : Int) ^ P
  let u2 := (u * u) / (2 : Int) ^ P
  (u2 * D_r) / (2 : Int) ^ P

/-- Tail sum of fixed-point level contributions on `[r, q)`. -/
def fpTailRho (P : Nat) (MU : Nat → Nat → Int) (D : Nat → Int) (a r q : Nat) (x : Nat → Int) : Int :=
  ∑ j ∈ Finset.Ico r q, fpTerm P (D (a + j)) (fpSj MU a j q x) (x j)

/-- Full block fixed-point norm `rho_fp = ∑_{r < q} fpTerm_r`. -/
def fpRho (P : Nat) (MU : Nat → Nat → Int) (D : Nat → Int) (a q : Nat) (x : Nat → Int) : Int :=
  fpTailRho P MU D a 0 q x

theorem fpSj_congr_suffix {MU : Nat → Nat → Int} {a r q : Nat} {x y : Nat → Int}
    (h : ∀ t, r < t → t < q → x t = y t) :
    fpSj MU a r q x = fpSj MU a r q y := by
  unfold fpSj
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_Ico] at ht
  rw [h t (by omega) ht.2]

theorem fpTailRho_congr_suffix {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a r q : Nat}
    {x y : Nat → Int} (h : ∀ t, r ≤ t → t < q → x t = y t) :
    fpTailRho P MU D a r q x = fpTailRho P MU D a r q y := by
  unfold fpTailRho
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  rw [h j hj.1 hj.2, fpSj_congr_suffix (fun t ht1 ht2 => h t (by omega) ht2)]

theorem fpTailRho_split {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a r q : Nat}
    (hrq : r < q) (x : Nat → Int) :
    fpTailRho P MU D a r q x =
      fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) + fpTailRho P MU D a (r + 1) q x := by
  unfold fpTailRho
  rw [Finset.sum_eq_sum_Ico_succ_bot hrq]

theorem fpTailRho_self {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a q : Nat} (x : Nat → Int) :
    fpTailRho P MU D a q q x = 0 := by
  simp [fpTailRho]

theorem fpTerm_nonneg {P : Nat} {D_r sj xr : Int} (hD : 0 < D_r) :
    0 ≤ fpTerm P D_r sj xr := by
  unfold fpTerm
  have hP : (0 : Int) < (2 : Int) ^ P := by positivity
  have hu2 : 0 ≤ (sj + xr * (2 : Int) ^ P) * (sj + xr * (2 : Int) ^ P) / (2 : Int) ^ P :=
    Int.ediv_nonneg (mul_self_nonneg _) hP.le
  exact Int.ediv_nonneg (mul_nonneg hu2 hD.le) hP.le

theorem fpTailRho_nonneg {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a r q : Nat}
    (hD : ∀ j, r ≤ j → j < q → 0 < D (a + j)) (x : Nat → Int) :
    0 ≤ fpTailRho P MU D a r q x := by
  unfold fpTailRho
  refine Finset.sum_nonneg fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  exact fpTerm_nonneg (hD j hj.1 hj.2)

theorem fpRem0_gt {D_a : Int} (hD : 0 < D_a) : D_a < fpRem0 D_a := by
  unfold fpRem0
  have h1 : 1000 * D_a ≤ 1001 * D_a := by omega
  have h2 : D_a ≤ (1001 * D_a) / 1000 := by omega
  omega

theorem fpLo_le_fpHi {P : Nat} {D_r rem sj : Int} :
    fpLo P D_r rem sj ≤ fpHi P D_r rem sj := by
  unfold fpLo fpHi fpRad64
  have hrad : (0 : Int) < (Nat.sqrt (fpQ128 rem D_r) : Int) + 1 := by omega
  exact Int.ediv_le_ediv (by positivity) (by omega)

-- =====================================================================
-- 2. Exact Integer Interval Soundness (`fp_interval_sound`)
-- =====================================================================

/-- Pure integer soundness: if `fpTerm P D_r sj xr < rem`, then `fpLo ≤ xr ≤ fpHi`! -/
theorem fp_interval_sound {P : Nat} {D_r rem sj xr : Int}
    (hP : 128 ≤ P) (hD : 0 < D_r) (hrem : 0 < rem)
    (hlt : fpTerm P D_r sj xr < rem) :
    fpLo P D_r rem sj ≤ xr ∧ xr ≤ fpHi P D_r rem sj := by
  have h2P : (0 : Int) < (2 : Int) ^ P := by positivity
  have h264 : (0 : Int) < (2 : Int) ^ 64 := by positivity
  have h2Pm64 : (0 : Int) < (2 : Int) ^ (P - 64) := by positivity
  have h2P_split : (2 : Int) ^ P = (2 : Int) ^ 64 * (2 : Int) ^ (P - 64) := by
    rw [← pow_add, show 64 + (P - 64) = P by omega]
  let u : Int := sj + xr * (2 : Int) ^ P
  let u2 : Int := (u * u) / (2 : Int) ^ P
  have hterm_eq : (u2 * D_r) / (2 : Int) ^ P < rem := hlt
  -- Step 1: u2 * D_r < rem * 2^P
  have hu2D_lt : u2 * D_r < rem * (2 : Int) ^ P := by
    have hmod := Int.mul_ediv_add_emod (u2 * D_r) ((2 : Int) ^ P)
    have hrem_nn : 0 ≤ (u2 * D_r) % (2 : Int) ^ P := Int.emod_nonneg _ h2P.ne'
    have hrem_lt : (u2 * D_r) % (2 : Int) ^ P < (2 : Int) ^ P := Int.emod_lt_of_pos _ h2P
    nlinarith
  -- Step 2: u * u < (u2 + 1) * 2^P
  have huu_lt : u * u < (u2 + 1) * (2 : Int) ^ P := by
    have hmod := Int.mul_ediv_add_emod (u * u) ((2 : Int) ^ P)
    have hrem_lt : (u * u) % (2 : Int) ^ P < (2 : Int) ^ P := Int.emod_lt_of_pos _ h2P
    dsimp only [u2] at hmod ⊢
    nlinarith
  -- Step 3: u * u * D_r < rem * 2^(2P) + D_r * 2^P
  have huuD_lt : u * u * D_r < rem * (2 : Int) ^ (2 * P) + D_r * (2 : Int) ^ P := by
    have h1 : u * u * D_r < (u2 + 1) * (2 : Int) ^ P * D_r :=
      mul_lt_mul_of_pos_right huu_lt hD
    have h2 : (u2 + 1) * (2 : Int) ^ P * D_r = (u2 * D_r) * (2 : Int) ^ P + D_r * (2 : Int) ^ P := by ring
    have h3 : (u2 * D_r) * (2 : Int) ^ P < (rem * (2 : Int) ^ P) * (2 : Int) ^ P :=
      mul_lt_mul_of_pos_right hu2D_lt h2P
    have h4 : (rem * (2 : Int) ^ P) * (2 : Int) ^ P = rem * (2 : Int) ^ (2 * P) := by
      rw [mul_assoc, ← pow_add, show P + P = 2 * P by omega]
    linarith
  -- Step 4: rad64^2 >= q128 + 1 > (rem * 2^128) / D_r + 1
  have hq_nn : 0 ≤ (rem * (2 : Int) ^ 128) / D_r := Int.ediv_nonneg (by positivity) hD.le
  have hq128_cast : (fpQ128 rem D_r : Int) = (rem * (2 : Int) ^ 128) / D_r + 1 := by
    unfold fpQ128; omega
  have hq128_gt : rem * (2 : Int) ^ 128 < (fpQ128 rem D_r : Int) * D_r := by
    have hmod := Int.mul_ediv_add_emod (rem * (2 : Int) ^ 128) D_r
    have hlt_m : (rem * (2 : Int) ^ 128) % D_r < D_r := Int.emod_lt_of_pos _ hD
    rw [hq128_cast]
    nlinarith
  have hrad_sq : (fpQ128 rem D_r : Int) + 1 ≤ fpRad64 rem D_r * fpRad64 rem D_r := by
    have hnat : fpQ128 rem D_r + 1 ≤ (Nat.sqrt (fpQ128 rem D_r) + 1) * (Nat.sqrt (fpQ128 rem D_r) + 1) := by
      have h1 := Nat.lt_succ_sqrt (fpQ128 rem D_r)
      simpa [Nat.succ_eq_add_one, Nat.pow_two] using Nat.succ_le_of_lt h1
    unfold fpRad64
    exact_mod_cast hnat
  -- Step 5: u^2 < (rad64 * 2^(P-64))^2
  have hpow_ge : (2 : Int) ^ P ≤ (2 : Int) ^ (2 * P - 128) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow_eq1 : (2 : Int) ^ 128 * (2 : Int) ^ (2 * P - 128) = (2 : Int) ^ (2 * P) := by
    rw [← pow_add, show 128 + (2 * P - 128) = 2 * P by omega]
  have hpow_eq2 : (2 : Int) ^ (P - 64) * (2 : Int) ^ (P - 64) = (2 : Int) ^ (2 * P - 128) := by
    rw [← pow_add, show (P - 64) + (P - 64) = 2 * P - 128 by omega]
  have hrad_D_gt : u * u * D_r < (fpRad64 rem D_r * (2 : Int) ^ (P - 64)) * (fpRad64 rem D_r * (2 : Int) ^ (P - 64)) * D_r := by
    have h2m_pos : (0 : Int) < (2 : Int) ^ (2 * P - 128) := by positivity
    have hA : rem * (2 : Int) ^ (2 * P) + D_r * (2 : Int) ^ P ≤
        (rem * (2 : Int) ^ 128 + D_r) * (2 : Int) ^ (2 * P - 128) := by
      rw [add_mul, mul_assoc, hpow_eq1]
      nlinarith
    have hB : (rem * (2 : Int) ^ 128 + D_r) * (2 : Int) ^ (2 * P - 128) <
        ((fpQ128 rem D_r : Int) + 1) * D_r * (2 : Int) ^ (2 * P - 128) := by
      have : rem * (2 : Int) ^ 128 + D_r < ((fpQ128 rem D_r : Int) + 1) * D_r := by linarith
      exact mul_lt_mul_of_pos_right this h2m_pos
    have hC : ((fpQ128 rem D_r : Int) + 1) * D_r * (2 : Int) ^ (2 * P - 128) ≤
        (fpRad64 rem D_r * fpRad64 rem D_r) * D_r * (2 : Int) ^ (2 * P - 128) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrad_sq hD.le) h2m_pos.le
    have hD_eq : (fpRad64 rem D_r * fpRad64 rem D_r) * D_r * (2 : Int) ^ (2 * P - 128) =
        (fpRad64 rem D_r * (2 : Int) ^ (P - 64)) * (fpRad64 rem D_r * (2 : Int) ^ (P - 64)) * D_r := by
      rw [← hpow_eq2]; ring
    linarith
  have hu_sq_lt : u * u < (fpRad64 rem D_r * (2 : Int) ^ (P - 64)) * (fpRad64 rem D_r * (2 : Int) ^ (P - 64)) :=
    lt_of_mul_lt_mul_right hrad_D_gt hD.le
  have hrad_pos : 0 < fpRad64 rem D_r * (2 : Int) ^ (P - 64) := by
    have : 0 < fpRad64 rem D_r := by unfold fpRad64; omega
    positivity
  have hu_lt : u < fpRad64 rem D_r * (2 : Int) ^ (P - 64) := by nlinarith
  have hu_gt : -(fpRad64 rem D_r * (2 : Int) ^ (P - 64)) < u := by nlinarith
  -- Step 6: Split sj = fpSj64 * 2^(P-64) + r_sj with 0 <= r_sj < 2^(P-64)
  have hsj_mod := Int.mul_ediv_add_emod sj ((2 : Int) ^ (P - 64))
  have hrsj_nn : 0 ≤ sj % (2 : Int) ^ (P - 64) := Int.emod_nonneg _ h2Pm64.ne'
  have hrsj_lt : sj % (2 : Int) ^ (P - 64) < (2 : Int) ^ (P - 64) := Int.emod_lt_of_pos _ h2Pm64
  have hu_eq : u = (fpSj64 P sj + xr * (2 : Int) ^ 64) * (2 : Int) ^ (P - 64) + sj % (2 : Int) ^ (P - 64) := by
    dsimp only [u, fpSj64]
    rw [h2P_split]
    linarith [hsj_mod]
  set M64 : Int := (2 : Int) ^ 64 with hM64_def
  have hM64_pos : 0 < M64 := h264
  constructor
  · -- fpLo <= xr
    have h1 : -(fpRad64 rem D_r) * (2 : Int) ^ (P - 64) <
        (fpSj64 P sj + xr * M64 + 1) * (2 : Int) ^ (P - 64) := by
      linarith
    have h2 : -(fpRad64 rem D_r) < fpSj64 P sj + xr * M64 + 1 :=
      lt_of_mul_lt_mul_right h1 h2Pm64.le
    have h3 : -fpSj64 P sj - fpRad64 rem D_r - 1 < xr * M64 := by linarith
    unfold fpLo
    rw [← hM64_def]
    have hdiv_le : (-fpSj64 P sj - fpRad64 rem D_r - 1) / M64 * M64 ≤
        -fpSj64 P sj - fpRad64 rem D_r - 1 := by
      have hm := Int.mul_ediv_add_emod (-fpSj64 P sj - fpRad64 rem D_r - 1) M64
      have hnn := Int.emod_nonneg (-fpSj64 P sj - fpRad64 rem D_r - 1) hM64_pos.ne'
      have hcomm : M64 * ((-fpSj64 P sj - fpRad64 rem D_r - 1) / M64) =
          (-fpSj64 P sj - fpRad64 rem D_r - 1) / M64 * M64 := mul_comm _ _
      linarith
    have hlt_q : (-fpSj64 P sj - fpRad64 rem D_r - 1) / M64 * M64 < xr * M64 :=
      lt_of_le_of_lt hdiv_le h3
    exact le_of_lt (lt_of_mul_lt_mul_right hlt_q hM64_pos.le)
  · -- xr <= fpHi
    have h1 : (fpSj64 P sj + xr * M64) * (2 : Int) ^ (P - 64) <
        fpRad64 rem D_r * (2 : Int) ^ (P - 64) := by
      linarith
    have h2 : fpSj64 P sj + xr * M64 < fpRad64 rem D_r :=
      lt_of_mul_lt_mul_right h1 h2Pm64.le
    have h3 : xr * M64 ≤ -fpSj64 P sj + fpRad64 rem D_r := by linarith
    unfold fpHi
    rw [← hM64_def]
    have hmod := Int.mul_ediv_add_emod (-fpSj64 P sj + fpRad64 rem D_r) M64
    have hlt_m := Int.emod_lt_of_pos (-fpSj64 P sj + fpRad64 rem D_r) hM64_pos
    have hadd : M64 * ((-fpSj64 P sj + fpRad64 rem D_r) / M64) + M64 =
        ((-fpSj64 P sj + fpRad64 rem D_r) / M64 + 1) * M64 := by ring
    have hlt_q : xr * M64 < ((-fpSj64 P sj + fpRad64 rem D_r) / M64 + 1) * M64 := by linarith
    have hlt_x : xr < (-fpSj64 P sj + fpRad64 rem D_r) / M64 + 1 :=
      lt_of_mul_lt_mul_right hlt_q hM64_pos.le
    omega

-- =====================================================================
-- 3. Real Ellipsoid Bridge (`fp_term_lower_real`, `fp_card_Icc_le`, `fpPadRem`)
-- =====================================================================

/-- Real lower bound for `fpTerm`: loses at most `D_r / 2^P + 1` from the two integer floors. -/
theorem fp_term_lower_real {P : Nat} {D_r sj xr : Int} (hD : 0 < D_r) :
    ((xr : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P) ^ 2 * (D_r : ℝ) - ((D_r : ℝ) / (2 : ℝ) ^ P + 1) <
      (fpTerm P D_r sj xr : ℝ) := by
  have h2P_pos : (0 : Int) < (2 : Int) ^ P := by positivity
  have h2P_R : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hDR : (0 : ℝ) < (D_r : ℝ) := by exact_mod_cast hD
  let u : Int := sj + xr * (2 : Int) ^ P
  let u2 : Int := (u * u) / (2 : Int) ^ P
  have hu2_gt : ((u : ℝ) ^ 2) / (2 : ℝ) ^ P - 1 < (u2 : ℝ) := by
    have hm := Int.mul_ediv_add_emod (u * u) ((2 : Int) ^ P)
    have hlt := Int.emod_lt_of_pos (u * u) h2P_pos
    have hI : u * u < (u2 + 1) * (2 : Int) ^ P := by dsimp only [u2] at hm ⊢; nlinarith
    have hR : (u : ℝ) ^ 2 < ((u2 : ℝ) + 1) * (2 : ℝ) ^ P := by
      have : ((u * u : Int) : ℝ) < (((u2 + 1) * (2 : Int) ^ P : Int) : ℝ) := by exact_mod_cast hI
      push_cast at this; linarith [sq (u : ℝ)]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h2P_R]; linarith
  have ht_gt : ((u2 : ℝ) * (D_r : ℝ)) / (2 : ℝ) ^ P - 1 < (fpTerm P D_r sj xr : ℝ) := by
    have hm := Int.mul_ediv_add_emod (u2 * D_r) ((2 : Int) ^ P)
    have hlt := Int.emod_lt_of_pos (u2 * D_r) h2P_pos
    have hI : u2 * D_r < (fpTerm P D_r sj xr + 1) * (2 : Int) ^ P := by
      unfold fpTerm; dsimp only [u2, u] at hm ⊢; nlinarith
    have hR : (u2 : ℝ) * (D_r : ℝ) < ((fpTerm P D_r sj xr : ℝ) + 1) * (2 : ℝ) ^ P := by
      exact_mod_cast hI
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h2P_R]; linarith
  have hu_eq : ((xr : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P) ^ 2 = ((u : ℝ) ^ 2) / ((2 : ℝ) ^ P * (2 : ℝ) ^ P) := by
    have huR : (u : ℝ) = (sj : ℝ) + (xr : ℝ) * (2 : ℝ) ^ P := by dsimp only [u]; push_cast; ring
    rw [huR]; field_simp; ring
  rw [hu_eq]
  have h1 : (((u : ℝ) ^ 2) / (2 : ℝ) ^ P - 1) * (D_r : ℝ) / (2 : ℝ) ^ P <
      ((u2 : ℝ) * (D_r : ℝ)) / (2 : ℝ) ^ P := by
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hu2_gt hDR) h2P_R
  have h2 : (((u : ℝ) ^ 2) / (2 : ℝ) ^ P - 1) * (D_r : ℝ) / (2 : ℝ) ^ P =
      ((u : ℝ) ^ 2) / ((2 : ℝ) ^ P * (2 : ℝ) ^ P) * (D_r : ℝ) - (D_r : ℝ) / (2 : ℝ) ^ P := by
    field_simp
  linarith

private theorem fp_card_Icc_le_aux {M64 : Int} {M64R : ℝ} {M128 : Int}
    {D_r rem sj64 rad64 : Int} {q128 : Nat} {R_top R_rem : ℝ}
    (h264_I : 0 < M64) (h264_R : 0 < M64R) (hM64R_ge2 : 2 ≤ M64R)
    (hM64_cast : (M64 : ℝ) = M64R) (hM128_cast : (M128 : ℝ) = M64R ^ 2)
    (hD : 0 < D_r) (hrem : 0 < rem) (hRtop : 0 < R_top) (hRrem : (rem : ℝ) ≤ R_rem)
    (hq128_eq : (q128 : Int) = (rem * M128) / D_r + 1)
    (hrad_eq : rad64 = (Nat.sqrt q128 : Int) + 1)
    (hle : (-sj64 - rad64 - 1) / M64 ≤ (-sj64 + rad64) / M64) :
    ((Finset.Icc ((-sj64 - rad64 - 1) / M64) ((-sj64 + rad64) / M64)).card : ℝ) ≤
      5 + 2 * √(R_top / (D_r : ℝ)) * √(R_rem / R_top) := by
  have hDR : (0 : ℝ) < (D_r : ℝ) := by exact_mod_cast hD
  have hremR : (0 : ℝ) < (rem : ℝ) := by exact_mod_cast hrem
  set lo : Int := (-sj64 - rad64 - 1) / M64
  set hi : Int := (-sj64 + rad64) / M64
  have hcard : ((Finset.Icc lo hi).card : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hZ : ((hi + 1 - lo).toNat : Int) = hi + 1 - lo := by omega
    have hR : ((hi + 1 - lo).toNat : ℝ) = ((hi + 1 - lo : Int) : ℝ) := by exact_mod_cast hZ
    rw [hR]; push_cast; ring
  have hhi_le : (hi : ℝ) ≤ (-(sj64 : ℝ) + (rad64 : ℝ)) / M64R := by
    have hm := Int.mul_ediv_add_emod (-sj64 + rad64) M64
    have hnn := Int.emod_nonneg (-sj64 + rad64) h264_I.ne'
    have hcomm : M64 * hi = hi * M64 := mul_comm _ _
    have hI : hi * M64 ≤ -sj64 + rad64 := by dsimp only [hi] at hm hcomm ⊢; linarith
    have hR : ((hi * M64 : Int) : ℝ) ≤ ((-sj64 + rad64 : Int) : ℝ) := by exact_mod_cast hI
    rw [Int.cast_mul, Int.cast_add, Int.cast_neg, hM64_cast] at hR
    exact (le_div_iff₀ h264_R).mpr hR
  have hlo_gt : (-(sj64 : ℝ) - (rad64 : ℝ) - 1) / M64R - 1 < (lo : ℝ) := by
    have hm := Int.mul_ediv_add_emod (-sj64 - rad64 - 1) M64
    have hlt := Int.emod_lt_of_pos (-sj64 - rad64 - 1) h264_I
    have hadd : M64 * lo + M64 = (lo + 1) * M64 := by ring
    have hI : -sj64 - rad64 - 1 < (lo + 1) * M64 := by dsimp only [lo] at hm hadd ⊢; linarith
    have hR : ((-sj64 - rad64 - 1 : Int) : ℝ) < (((lo + 1) * M64 : Int) : ℝ) := by exact_mod_cast hI
    rw [Int.cast_sub, Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_mul, Int.cast_add,
        Int.cast_one, hM64_cast] at hR
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h264_R]; linarith
  have hq128_le : (q128 : ℝ) ≤ (rem : ℝ) * M64R ^ 2 / (D_r : ℝ) + 1 := by
    have hm := Int.mul_ediv_add_emod (rem * M128) D_r
    have hnn := Int.emod_nonneg (rem * M128) hD.ne'
    have hcomm : D_r * ((rem * M128) / D_r) = ((rem * M128) / D_r) * D_r := mul_comm _ _
    have hI : ((rem * M128) / D_r) * D_r ≤ rem * M128 := by linarith
    have hR : (((rem * M128) / D_r : Int) : ℝ) * (D_r : ℝ) ≤ (rem : ℝ) * M64R ^ 2 := by
      have h1 : (((rem * M128) / D_r * D_r : Int) : ℝ) ≤ ((rem * M128 : Int) : ℝ) := by
        exact_mod_cast hI
      rw [Int.cast_mul, Int.cast_mul, hM128_cast] at h1; exact h1
    have hdiv := (le_div_iff₀ hDR).mpr hR
    have hcastR : ((q128 : Int) : ℝ) = ((((rem * M128) / D_r + 1 : Int) : ℝ)) := by
      exact_mod_cast hq128_eq
    rw [Int.cast_natCast, Int.cast_add, Int.cast_one] at hcastR
    linarith
  have hsqrt_le : (Nat.sqrt q128 : ℝ) ≤ √((rem : ℝ) / (D_r : ℝ)) * M64R + 1 := by
    set S : ℝ := (Nat.sqrt q128 : ℝ)
    set B : ℝ := √((rem : ℝ) / (D_r : ℝ)) * M64R
    have hS_nn : 0 ≤ S := Nat.cast_nonneg _
    have hB_nn : 0 ≤ B := by positivity
    have h1 : S ^ 2 ≤ (q128 : ℝ) := by
      have hnat := Nat.sqrt_le q128
      have hcast : ((Nat.sqrt q128 * Nat.sqrt q128 : Nat) : ℝ) ≤ (q128 : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul] at hcast
      dsimp only [S]; rw [sq]; exact hcast
    have h2 : B ^ 2 = (rem : ℝ) * M64R ^ 2 / (D_r : ℝ) := by
      dsimp only [B]; rw [mul_pow, sq_sqrt (by positivity)]; ring
    have hsq : S ^ 2 ≤ (B + 1) ^ 2 := by nlinarith
    nlinarith
  have hrad_le : (rad64 : ℝ) ≤ √((rem : ℝ) / (D_r : ℝ)) * M64R + 2 := by
    have hr : (rad64 : ℝ) = (((Nat.sqrt q128 : Int) + 1 : Int) : ℝ) := by exact_mod_cast hrad_eq
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one] at hr
    linarith
  have hprod : √((rem : ℝ) / (D_r : ℝ)) ≤ √(R_top / (D_r : ℝ)) * √(R_rem / R_top) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have heq : R_top / (D_r : ℝ) * (R_rem / R_top) = R_rem / (D_r : ℝ) := by field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right hRrem hDR.le
  have hdiff : (hi : ℝ) - (lo : ℝ) + 1 ≤ (2 * (rad64 : ℝ) + 1) / M64R + 2 := by
    have : (-(sj64 : ℝ) + (rad64 : ℝ)) / M64R -
        ((-(sj64 : ℝ) - (rad64 : ℝ) - 1) / M64R - 1) + 1 =
        (2 * (rad64 : ℝ) + 1) / M64R + 2 := by ring
    linarith
  have h2rad : (2 * (rad64 : ℝ) + 1) / M64R ≤ 2 * √((rem : ℝ) / (D_r : ℝ)) + 5 / M64R := by
    rw [div_le_iff₀ h264_R]
    have : (2 * √((rem : ℝ) / (D_r : ℝ)) + 5 / M64R) * M64R =
        2 * (√((rem : ℝ) / (D_r : ℝ)) * M64R) + 5 := by field_simp
    linarith
  have h5 : (5 : ℝ) / M64R ≤ 3 := by rw [div_le_iff₀ h264_R]; linarith
  rw [hcard]
  linarith

/-- Interval cardinality upper bound: `(Finset.Icc lo hi).card ≤ 5 + 2 * √(R_top / D_r) * √(R_rem / R_top)`. -/
theorem fp_card_Icc_le {P : Nat} {D_r rem sj : Int} {R_top R_rem : ℝ}
    (hD : 0 < D_r) (hrem : 0 < rem) (hRtop : 0 < R_top) (hRrem : (rem : ℝ) ≤ R_rem) :
    ((Finset.Icc (fpLo P D_r rem sj) (fpHi P D_r rem sj)).card : ℝ) ≤
      5 + 2 * √(R_top / (D_r : ℝ)) * √(R_rem / R_top) := by
  have hM128_nn : (0 : Int) ≤ (2 : Int) ^ 128 := pow_nonneg (by norm_num) 128
  have hq_nn : 0 ≤ (rem * (2 : Int) ^ 128) / D_r :=
    Int.ediv_nonneg (mul_nonneg hrem.le hM128_nn) hD.le
  exact fp_card_Icc_le_aux
    (M64 := (2 : Int) ^ 64) (M64R := (2 : ℝ) ^ 64) (M128 := (2 : Int) ^ 128)
    (sj64 := fpSj64 P sj) (rad64 := fpRad64 rem D_r) (q128 := fpQ128 rem D_r)
    (pow_pos (by norm_num) 64)
    (pow_pos (by norm_num) 64)
    (le_trans (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 1) (pow_le_pow_right₀ (by norm_num) (by decide : 1 ≤ 64)))
    (by rw [Int.cast_pow, Int.cast_ofNat])
    (by rw [Int.cast_pow, Int.cast_ofNat, ← pow_mul])
    hD hrem hRtop hRrem
    (by unfold fpQ128; rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hq_nn])
    rfl
    (fpLo_le_fpHi (P := P) (D_r := D_r) (rem := rem) (sj := sj))

/-- Per-level real floor-loss cushion `D_j / 2^P + 1`. -/
noncomputable def fpDelta (P : Nat) (D_j : Int) : ℝ := (D_j : ℝ) / (2 : ℝ) ^ P + 1

/-- Padded real remainder at level `r`: absorbs all downstream floor losses in `0..r-1`. -/
noncomputable def fpPadRem (P : Nat) (D : Nat → Int) (a r : Nat) (rem : Int) : ℝ :=
  (rem : ℝ) + ∑ j ∈ Finset.range r, fpDelta P (D (a + j))

/-- Top padded real radius at level `q`. -/
noncomputable def fpRTop (P : Nat) (D : Nat → Int) (a q : Nat) : ℝ :=
  fpPadRem P D a q (fpRem0 (D a))

theorem fpPadRem_ge_rem {P : Nat} {D : Nat → Int} {a r : Nat} {rem : Int}
    (hD : ∀ j < r, 0 < D (a + j)) : (rem : ℝ) ≤ fpPadRem P D a r rem := by
  unfold fpPadRem fpDelta
  have hnn : 0 ≤ ∑ j ∈ Finset.range r, ((D (a + j) : ℝ) / (2 : ℝ) ^ P + 1) :=
    Finset.sum_nonneg fun j hj => by
      have : (0 : ℝ) < (D (a + j) : ℝ) := by exact_mod_cast hD j (Finset.mem_range.mp hj)
      positivity
  linarith

theorem fpPadRem_pos {P : Nat} {D : Nat → Int} {a r : Nat} {rem : Int}
    (hrem : 0 < rem) (hD : ∀ j < r, 0 < D (a + j)) : 0 < fpPadRem P D a r rem := by
  have h1 := fpPadRem_ge_rem (P := P) (rem := rem) hD
  have h2 : (0 : ℝ) < (rem : ℝ) := by exact_mod_cast hrem
  linarith

theorem fpPadRem_step {P : Nat} {D : Nat → Int} {a r : Nat} {rem sj xr : Int}
    (hD : 0 < D (a + r)) :
    fpPadRem P D a r (rem - fpTerm P (D (a + r)) sj xr) <
      fpPadRem P D a (r + 1) rem -
        ((xr : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P) ^ 2 * (D (a + r) : ℝ) := by
  unfold fpPadRem
  rw [Finset.sum_range_succ, Int.cast_sub]
  have hlow := fp_term_lower_real (P := P) (sj := sj) (xr := xr) hD
  unfold fpDelta
  linarith

/-- Normalized ellipsoid step: if `rem' = rem - fpTerm >= 1`, then
`(xr - c)^2 / a_r^2 < u(r+1)` AND `u(r) < u(r+1) - (xr - c)^2 / a_r^2`. -/
theorem fpPadRem_u_step {P : Nat} {D : Nat → Int} {a r q : Nat} {rem sj xr : Int}
    (hRtop : 0 < fpRTop P D a q) (hDr : 0 < D (a + r))
    (hD_lo : ∀ j < r, 0 < D (a + j)) (hrem' : 0 < rem - fpTerm P (D (a + r)) sj xr) :
    let aR := √(fpRTop P D a q / (D (a + r) : ℝ))
    let cR := -((sj : ℝ) / (2 : ℝ) ^ P)
    let u_hi := fpPadRem P D a (r + 1) rem / fpRTop P D a q
    let u_lo := fpPadRem P D a r (rem - fpTerm P (D (a + r)) sj xr) / fpRTop P D a q
    0 < aR ∧ ((xr : ℝ) - cR) ^ 2 / aR ^ 2 ≤ u_hi ∧ u_lo ≤ u_hi - ((xr : ℝ) - cR) ^ 2 / aR ^ 2 := by
  intro aR cR u_hi u_lo
  have hDr_R : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast hDr
  have haR_pos : 0 < aR := Real.sqrt_pos.mpr (div_pos hRtop hDr_R)
  have haR_sq : aR ^ 2 = fpRTop P D a q / (D (a + r) : ℝ) := Real.sq_sqrt (div_pos hRtop hDr_R).le
  have hstep := fpPadRem_step (P := P) (D := D) (a := a) (r := r) (rem := rem) (sj := sj) (xr := xr) hDr
  have hpos_lo := fpPadRem_pos (P := P) (D := D) (a := a) (r := r) hrem' hD_lo
  have hdiv : u_lo < u_hi - ((xr : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P) ^ 2 * (D (a + r) : ℝ) / fpRTop P D a q := by
    dsimp only [u_lo, u_hi]
    rw [← sub_div]
    exact div_lt_div_of_pos_right hstep hRtop
  have hterm_eq : ((xr : ℝ) - cR) ^ 2 / aR ^ 2 =
      ((xr : ℝ) + (sj : ℝ) / (2 : ℝ) ^ P) ^ 2 * (D (a + r) : ℝ) / fpRTop P D a q := by
    rw [haR_sq]; dsimp only [cR]; field_simp; ring
  rw [hterm_eq]
  have hu_lo_pos : 0 < u_lo := div_pos hpos_lo hRtop
  exact ⟨haR_pos, by linarith, by linarith⟩

/-- Bound `fpRTop / D[a + r] ≤ (1002 / 1000) * alpha^r` under `FPCholeskyInv` and cushion bound. -/
theorem fpRTop_div_D_le {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D k P alpha)
    {a q r : Nat} (haq : a + q ≤ k) (hrq : r < q)
    (hcush : ∑ j ∈ Finset.range q, fpDelta P (D (a + j)) ≤ (D a : ℝ) / 2000)
    (h1000 : (1001 / 1000 + 1 / 2000 + 1 / (D a : ℝ)) * ((1 + 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P)) /
      (1 - 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P))) ≤ 1002 / 1000) :
    fpRTop P D a q / (D (a + r) : ℝ) ≤ (1002 / 1000 : ℝ) * (alpha : ℝ) ^ r := by
  have hDa_pos : (0 : ℝ) < (D a : ℝ) := by exact_mod_cast (fp_D_pos inv (by omega)).2
  have hDr_pos : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast (fp_D_pos inv (by omega)).2
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hrem0_le : (fpRem0 (D a) : ℝ) ≤ (1001 / 1000 : ℝ) * (D a : ℝ) + 1 := by
    unfold fpRem0
    have hm := Int.mul_ediv_add_emod (1001 * D a) 1000
    have hnn := Int.emod_nonneg (1001 * D a) (by norm_num : (1000 : Int) ≠ 0)
    have hI : ((1001 * D a) / 1000) * 1000 ≤ 1001 * D a := by linarith
    have hR : ((((1001 * D a) / 1000 : Int) : ℝ)) * 1000 ≤ 1001 * (D a : ℝ) := by exact_mod_cast hI
    push_cast; linarith
  have hRtop_le : fpRTop P D a q ≤ (1001 / 1000 + 1 / 2000 + 1 / (D a : ℝ)) * (D a : ℝ) := by
    unfold fpRTop fpPadRem
    have h1 : (1 / (D a : ℝ)) * (D a : ℝ) = 1 := one_div_mul_cancel hDa_pos.ne'
    linarith
  have heps_lt : 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P) ≤ 1 / 10000 := by
    have hQ : 189 * (78 / 25 : ℚ) ^ k * 10000 ≤ (2 : ℚ) ^ P := by
      have hnn : (0 : ℚ) ≤ (78 / 25 : ℚ) ^ k := by positivity
      nlinarith [inv.hP_big]
    have hR : (189 : ℝ) * (78 / 25 : ℝ) ^ k * 10000 ≤ (2 : ℝ) ^ P := by
      have h1 : (((189 : ℚ) * (78 / 25 : ℚ) ^ k * 10000 : ℚ) : ℝ) ≤ (((2 : ℚ) ^ P : ℚ) : ℝ) := by
        exact_mod_cast hQ
      push_cast at h1
      simpa only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_pow] using h1
    have hgoal : 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P) = (189 * (78 / 25 : ℝ) ^ k) / (2 : ℝ) ^ P := by ring
    rw [hgoal, div_le_div_iff₀ h2P_pos (by norm_num)]
    linarith [hR]
  have hDa_err : (D a : ℝ) / (2 : ℝ) ^ P ≤ (1 + 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P)) * (gsSqQ B a (by omega) : ℝ) := by
    have hQ := (abs_le.mp (inv.hD_err a (by omega))).2
    have h8 : (78 / 25 : ℚ) ^ a ≤ (78 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hgs_nn : (0 : ℚ) ≤ gsSqQ B a (by omega) := (bStar_props B inv.hdet a (by omega)).2.1.le
    have h1 : (D a : ℚ) / (2 : ℚ) ^ P ≤ (1 + 189 * ((78 / 25 : ℚ) ^ k / (2 : ℚ) ^ P)) * gsSqQ B a (by omega) := by
      have hdiv : 125 * ((78 / 25 : ℚ) ^ a / (2 : ℚ) ^ P) ≤ 189 * ((78 / 25 : ℚ) ^ k / (2 : ℚ) ^ P) := by
        have hp : (78 / 25 : ℚ) ^ a / (2 : ℚ) ^ P ≤ (78 / 25 : ℚ) ^ k / (2 : ℚ) ^ P :=
          div_le_div_of_nonneg_right h8 (by positivity)
        have hnn : (0 : ℚ) ≤ (78 / 25 : ℚ) ^ a / (2 : ℚ) ^ P := by positivity
        nlinarith
      have hdiv' : (125 * ((78 / 25 : ℚ) ^ a / (2 : ℚ) ^ P)) * gsSqQ B a (by omega) ≤
          189 * ((78 / 25 : ℚ) ^ k / (2 : ℚ) ^ P) * gsSqQ B a (by omega) :=
        mul_le_mul_of_nonneg_right hdiv hgs_nn
      linarith [hQ, hdiv']
    have h1R : (((D a : ℚ) / (2 : ℚ) ^ P : ℚ) : ℝ) ≤
        (((1 + 189 * ((78 / 25 : ℚ) ^ k / (2 : ℚ) ^ P)) * gsSqQ B a (by omega) : ℚ) : ℝ) := by exact_mod_cast h1
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_pow,
      Rat.cast_intCast, Rat.cast_ofNat] using h1R
  have hDr_err : (1 - 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P)) * (gsSqQ B (a + r) (by omega) : ℝ) ≤ (D (a + r) : ℝ) / (2 : ℝ) ^ P := by
    have hQ := (abs_le.mp (inv.hD_err (a + r) (by omega))).1
    have h8 : (78 / 25 : ℚ) ^ (a + r) ≤ (78 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hgs_nn : (0 : ℚ) ≤ gsSqQ B (a + r) (by omega) := (bStar_props B inv.hdet (a + r) (by omega)).2.1.le
    have h1 : (1 - 189 * ((78 / 25 : ℚ) ^ k / (2 : ℚ) ^ P)) * gsSqQ B (a + r) (by omega) ≤ (D (a + r) : ℚ) / (2 : ℚ) ^ P := by
      have hdiv : 125 * ((78 / 25 : ℚ) ^ (a + r) / (2 : ℚ) ^ P) ≤ 189 * ((78 / 25 : ℚ) ^ k / (2 : ℚ) ^ P) := by
        have hp : (78 / 25 : ℚ) ^ (a + r) / (2 : ℚ) ^ P ≤ (78 / 25 : ℚ) ^ k / (2 : ℚ) ^ P :=
          div_le_div_of_nonneg_right h8 (by positivity)
        have hnn : (0 : ℚ) ≤ (78 / 25 : ℚ) ^ (a + r) / (2 : ℚ) ^ P := by positivity
        nlinarith
      have hdiv' : (125 * ((78 / 25 : ℚ) ^ (a + r) / (2 : ℚ) ^ P)) * gsSqQ B (a + r) (by omega) ≤
          189 * ((78 / 25 : ℚ) ^ k / (2 : ℚ) ^ P) * gsSqQ B (a + r) (by omega) :=
        mul_le_mul_of_nonneg_right hdiv hgs_nn
      linarith [hQ, hdiv']
    have h1R : (((1 - 189 * ((78 / 25 : ℚ) ^ k / (2 : ℚ) ^ P)) * gsSqQ B (a + r) (by omega) : ℚ) : ℝ) ≤
        (((D (a + r) : ℚ) / (2 : ℚ) ^ P : ℚ) : ℝ) := by exact_mod_cast h1
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_pow,
      Rat.cast_intCast, Rat.cast_ofNat] using h1R
  have hratio : (gsSqQ B a (by omega) : ℝ) ≤ (alpha : ℝ) ^ r * (gsSqQ B (a + r) (by omega) : ℝ) := by
    have hQ := fp_gsSqQ_ratio inv (l := a) (j := a + r) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at hQ
    exact_mod_cast hQ
  have h1m_pos : (0 : ℝ) < 1 - 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P) := by linarith
  have hDa_div_Dr : (D a : ℝ) / (D (a + r) : ℝ) ≤
      ((1 + 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P)) / (1 - 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P))) * (alpha : ℝ) ^ r := by
    have hDa_le : (D a : ℝ) ≤ (1 + 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P)) * (gsSqQ B a (by omega) : ℝ) * (2 : ℝ) ^ P :=
      (div_le_iff₀ h2P_pos).mp hDa_err
    have hDr_ge : (1 - 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P)) * (gsSqQ B (a + r) (by omega) : ℝ) * (2 : ℝ) ^ P ≤ (D (a + r) : ℝ) :=
      (le_div_iff₀ h2P_pos).mp hDr_err
    rw [div_le_iff₀ hDr_pos]
    have h1 : (D a : ℝ) ≤ (1 + 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P)) * ((alpha : ℝ) ^ r * (gsSqQ B (a + r) (by omega) : ℝ)) * (2 : ℝ) ^ P := by
      have : (0 : ℝ) ≤ (1 + 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P)) * (2 : ℝ) ^ P := by positivity
      nlinarith
    have h2 : (1 + 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P)) * ((alpha : ℝ) ^ r * (gsSqQ B (a + r) (by omega) : ℝ)) * (2 : ℝ) ^ P =
        ((1 + 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P)) / (1 - 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P))) * (alpha : ℝ) ^ r *
          ((1 - 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P)) * (gsSqQ B (a + r) (by omega) : ℝ) * (2 : ℝ) ^ P) := by
      have hsub_ne : (2 : ℝ) ^ P - 189 * (78 / 25 : ℝ) ^ k ≠ 0 := by
        have hpow_nn : (0 : ℝ) ≤ (78 / 25 : ℝ) ^ k := by positivity
        have hbound : 189 * (78 / 25 : ℝ) ^ k ≤ (2 : ℝ) ^ P / 10000 := by
          calc 189 * (78 / 25 : ℝ) ^ k
              = (189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P)) * (2 : ℝ) ^ P := by
                field_simp [h2P_pos.ne']
            _ ≤ (1 / 10000 : ℝ) * (2 : ℝ) ^ P := mul_le_mul_of_nonneg_right heps_lt h2P_pos.le
            _ = (2 : ℝ) ^ P / 10000 := by ring
        have hlt : 189 * (78 / 25 : ℝ) ^ k < (2 : ℝ) ^ P := by
          have h2 : (2 : ℝ) ^ P / 10000 < (2 : ℝ) ^ P := by nlinarith [h2P_pos]
          linarith
        linarith
      field_simp [h1m_pos.ne', hsub_ne]
    have hcoeff_nn : 0 ≤ ((1 + 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P)) / (1 - 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P))) * (alpha : ℝ) ^ r := by
      have : (1 : ℝ) ≤ (alpha : ℝ) := by exact_mod_cast inv.halpha_ge
      positivity
    nlinarith
  have hc_pos : (0 : ℝ) ≤ 1001 / 1000 + 1 / 2000 + 1 / (D a : ℝ) := by positivity
  have halpha_nn : (0 : ℝ) ≤ (alpha : ℝ) ^ r := by
    have : (1 : ℝ) ≤ (alpha : ℝ) := by exact_mod_cast inv.halpha_ge
    positivity
  calc fpRTop P D a q / (D (a + r) : ℝ)
      ≤ ((1001 / 1000 + 1 / 2000 + 1 / (D a : ℝ)) * (D a : ℝ)) / (D (a + r) : ℝ) :=
        div_le_div_of_nonneg_right hRtop_le hDr_pos.le
    _ = (1001 / 1000 + 1 / 2000 + 1 / (D a : ℝ)) * ((D a : ℝ) / (D (a + r) : ℝ)) := by ring
    _ ≤ (1001 / 1000 + 1 / 2000 + 1 / (D a : ℝ)) *
          (((1 + 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P)) / (1 - 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P))) * (alpha : ℝ) ^ r) :=
        mul_le_mul_of_nonneg_left hDa_div_Dr hc_pos
    _ = ((1001 / 1000 + 1 / 2000 + 1 / (D a : ℝ)) *
          ((1 + 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P)) / (1 - 189 * ((78 / 25 : ℝ) ^ k / (2 : ℝ) ^ P)))) * (alpha : ℝ) ^ r := by ring
    _ ≤ (1002 / 1000 : ℝ) * (alpha : ℝ) ^ r := mul_le_mul_of_nonneg_right h1000 halpha_nn

-- =====================================================================
-- 4. Coordinate Bounds & Projected Quadratic Form Accuracy
-- =====================================================================

/-- Exact rational projected squared norm of `∑_{t < q} x_t * π_a(b_{a+t})`. -/
noncomputable def fpProjQForm {k : Nat} (B : Fin k → Fin k → Int) (a q : Nat) (haq : a + q ≤ k) (x : Nat → Int) : ℚ :=
  ∑ r ∈ Finset.range q,
    if hr : r < q then
      gsSqQ B (a + r) (by omega) *
        ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2
    else 0

theorem fpProjQForm_full {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (x : Nat → Int) :
    fpProjQForm B 0 k (by omega) x = (qform (gramMat B) (fun i => x i.val) : ℚ) := by
  rw [qform_eq_sum_gs B hdet]
  unfold fpProjQForm
  rw [← Fin.sum_univ_eq_sum_range (n := k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [j.isLt, dite_true, zero_add]
  congr 2
  have h1 : (∑ t ∈ Finset.Ioi j, (x t.val : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt) =
      ∑ t : Fin k, (fun n => if hn : n < k then if j.val < n then (x n : ℚ) * gsMuQ B n j.val hn j.isLt else 0 else 0) t.val := by
    have h2 : (∑ t : Fin k, (fun n => if hn : n < k then if j.val < n then (x n : ℚ) * gsMuQ B n j.val hn j.isLt else 0 else 0) t.val) =
        ∑ t : Fin k, if j < t then (x t.val : ℚ) * gsMuQ B t.val j.val t.isLt j.isLt else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [t.isLt, dite_true, Fin.lt_def]
    rw [h2, ← Finset.sum_filter]
    congr 1; ext t; simp [Finset.mem_Ioi]
  rw [h1]
  have hsum := Fin.sum_univ_eq_sum_range (n := k) (fun n =>
      (if hn : n < k then if j.val < n then (x n : ℚ) * gsMuQ B n j.val hn j.isLt else 0 else 0 : ℚ))
  rw [hsum]
  have hfilt : (Finset.range k).filter (fun t => j.val < t) = Finset.Ico (j.val + 1) k := by
    ext t; simp [Finset.mem_Ico]; omega
  rw [← hfilt, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have htk : t < k := Finset.mem_range.mp ht
  simp only [htk, dite_true]

/-- General telescoping backward induction for triangular-system coordinates `|x_r + ∑_{t>r} m_{t,r} x_t| ≤ U`. -/
theorem fp_tri_x_bound {q : Nat} {x : Nat → Int} {m : Nat → Nat → ℚ} {U : ℚ}
    (_hU : 0 ≤ U)
    (hm : ∀ t r, r < t → t < q → |m t r| ≤ 502 / 1000)
    (hu : ∀ r, r < q → |(x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q, (x t : ℚ) * m t r| ≤ U) :
    (∀ r, r < q → |(x r : ℚ)| ≤ U * (1502 / 1000 : ℚ) ^ (q - 1 - r)) ∧
    (∀ r, r ≤ q → ∑ t ∈ Finset.Ico r q, |(x t : ℚ)| ≤
      U * ((1502 / 1000 : ℚ) ^ (q - r) - 1) / (502 / 1000)) := by
  have hmain : ∀ d, d ≤ q →
      (∀ t, q - d ≤ t → t < q → |(x t : ℚ)| ≤ U * (1502 / 1000 : ℚ) ^ (q - 1 - t)) ∧
      ∑ t ∈ Finset.Ico (q - d) q, |(x t : ℚ)| ≤ U * ((1502 / 1000 : ℚ) ^ d - 1) / (502 / 1000) := by
    intro d
    induction d with
    | zero =>
      intro _; exact ⟨fun t h1 h2 => by omega, by simp⟩
    | succ d ih =>
      intro hd
      obtain ⟨ih_x, ih_s⟩ := ih (by omega)
      let r := q - (d + 1)
      have hr_lt : r < q := by omega
      have hico_eq : Finset.Ico (r + 1) q = Finset.Ico (q - d) q := by congr 1; omega
      have hsum_le : |∑ t ∈ Finset.Ico (r + 1) q, (x t : ℚ) * m t r| ≤
          (502 / 1000 : ℚ) * ∑ t ∈ Finset.Ico (q - d) q, |(x t : ℚ)| := by
        rw [hico_eq, Finset.mul_sum]
        calc |∑ t ∈ Finset.Ico (q - d) q, (x t : ℚ) * m t r|
            ≤ ∑ t ∈ Finset.Ico (q - d) q, |(x t : ℚ) * m t r| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ t ∈ Finset.Ico (q - d) q, |(x t : ℚ)| * |m t r| :=
              Finset.sum_congr rfl fun t _ => abs_mul _ _
          _ ≤ ∑ t ∈ Finset.Ico (q - d) q, (502 / 1000 : ℚ) * |(x t : ℚ)| := by
              refine Finset.sum_le_sum fun t ht => ?_
              rw [Finset.mem_Ico] at ht
              have hmt := hm t r (by omega) ht.2
              have habs : (0 : ℚ) ≤ |(x t : ℚ)| := abs_nonneg _
              nlinarith
      have hxr_le : |(x r : ℚ)| ≤ U * (1502 / 1000 : ℚ) ^ d := by
        have htri : |(x r : ℚ)| ≤ |(x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q, (x t : ℚ) * m t r| +
            |∑ t ∈ Finset.Ico (r + 1) q, (x t : ℚ) * m t r| := by
          have := abs_sub ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q, (x t : ℚ) * m t r)
            (∑ t ∈ Finset.Ico (r + 1) q, (x t : ℚ) * m t r)
          simpa only [add_sub_cancel_right] using this
        have hur := hu r hr_lt
        have hstep : (502 / 1000 : ℚ) * ∑ t ∈ Finset.Ico (q - d) q, |(x t : ℚ)| ≤
            U * ((1502 / 1000 : ℚ) ^ d - 1) := by
          have := mul_le_mul_of_nonneg_left ih_s (by norm_num : (0 : ℚ) ≤ 502 / 1000)
          have heq : (502 / 1000 : ℚ) * (U * ((1502 / 1000 : ℚ) ^ d - 1) / (502 / 1000)) =
              U * ((1502 / 1000 : ℚ) ^ d - 1) := by ring
          linarith
        linarith
      constructor
      · intro t ht1 ht2
        by_cases hteq : t = r
        · subst hteq; rw [show q - 1 - r = d by omega]; exact hxr_le
        · exact ih_x t (by omega) ht2
      · rw [show Finset.Ico (q - (d + 1)) q = Finset.Ico r q from rfl,
            Finset.sum_eq_sum_Ico_succ_bot hr_lt, hico_eq]
        have hcomb : U * (1502 / 1000 : ℚ) ^ d + U * ((1502 / 1000 : ℚ) ^ d - 1) / (502 / 1000) =
            U * ((1502 / 1000 : ℚ) ^ (d + 1) - 1) / (502 / 1000) := by
          rw [pow_succ]; ring
        linarith
  exact ⟨fun r hr => (hmain q le_rfl).1 r (by omega) hr,
         fun r hr => by have := (hmain (q - r) (by omega)).2; rwa [show q - (q - r) = r by omega] at this⟩

/-- Rational `fpTerm` bounds: `u^2 * (D_r/2^P) - (D_r/2^P + 1)/2^P < fpTerm/2^P ≤ u^2 * (D_r/2^P)`. -/
theorem fpTerm_div_bounds {P : Nat} {D_r sj xr : Int} (hD : 0 < D_r) :
    let uQ : ℚ := (xr : ℚ) + (sj : ℚ) / (2 : ℚ) ^ P
    uQ ^ 2 * ((D_r : ℚ) / (2 : ℚ) ^ P) - ((D_r : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P <
      (fpTerm P D_r sj xr : ℚ) / (2 : ℚ) ^ P ∧
    (fpTerm P D_r sj xr : ℚ) / (2 : ℚ) ^ P ≤ uQ ^ 2 * ((D_r : ℚ) / (2 : ℚ) ^ P) := by
  intro uQ
  have h2P_I : (0 : Int) < (2 : Int) ^ P := by positivity
  have h2P_Q : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hDQ : (0 : ℚ) < (D_r : ℚ) := by exact_mod_cast hD
  let u : Int := sj + xr * (2 : Int) ^ P
  let u2 : Int := (u * u) / (2 : Int) ^ P
  have hu_eq : uQ ^ 2 = (u : ℚ) ^ 2 / ((2 : ℚ) ^ P * (2 : ℚ) ^ P) := by
    have huQ : (u : ℚ) = (sj : ℚ) + (xr : ℚ) * (2 : ℚ) ^ P := by dsimp only [u]; push_cast; ring
    dsimp only [uQ]; rw [huQ]; field_simp; ring
  have hu2_le : (u2 : ℚ) ≤ (u : ℚ) ^ 2 / (2 : ℚ) ^ P := by
    have hm := Int.mul_ediv_add_emod (u * u) ((2 : Int) ^ P)
    have hnn := Int.emod_nonneg (u * u) h2P_I.ne'
    have hI : u2 * (2 : Int) ^ P ≤ u * u := by dsimp only [u2] at hm ⊢; linarith
    have hQ : (u2 : ℚ) * (2 : ℚ) ^ P ≤ (u : ℚ) ^ 2 := by
      have : ((u2 * (2 : Int) ^ P : Int) : ℚ) ≤ ((u * u : Int) : ℚ) := by exact_mod_cast hI
      push_cast at this; linarith [sq (u : ℚ)]
    exact (le_div_iff₀ h2P_Q).mpr hQ
  have hu2_gt : (u : ℚ) ^ 2 / (2 : ℚ) ^ P - 1 < (u2 : ℚ) := by
    have hm := Int.mul_ediv_add_emod (u * u) ((2 : Int) ^ P)
    have hlt := Int.emod_lt_of_pos (u * u) h2P_I
    have hI : u * u < (u2 + 1) * (2 : Int) ^ P := by dsimp only [u2] at hm ⊢; nlinarith
    have hQ : (u : ℚ) ^ 2 < ((u2 : ℚ) + 1) * (2 : ℚ) ^ P := by
      have : ((u * u : Int) : ℚ) < (((u2 + 1) * (2 : Int) ^ P : Int) : ℚ) := by exact_mod_cast hI
      push_cast at this; linarith [sq (u : ℚ)]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h2P_Q]; linarith
  have ht_le : (fpTerm P D_r sj xr : ℚ) ≤ (u2 : ℚ) * (D_r : ℚ) / (2 : ℚ) ^ P := by
    have hm := Int.mul_ediv_add_emod (u2 * D_r) ((2 : Int) ^ P)
    have hnn := Int.emod_nonneg (u2 * D_r) h2P_I.ne'
    have hI : fpTerm P D_r sj xr * (2 : Int) ^ P ≤ u2 * D_r := by
      unfold fpTerm; dsimp only [u2, u] at hm ⊢; linarith
    have hQ : (fpTerm P D_r sj xr : ℚ) * (2 : ℚ) ^ P ≤ (u2 : ℚ) * (D_r : ℚ) := by exact_mod_cast hI
    exact (le_div_iff₀ h2P_Q).mpr hQ
  have ht_gt : (u2 : ℚ) * (D_r : ℚ) / (2 : ℚ) ^ P - 1 < (fpTerm P D_r sj xr : ℚ) := by
    have hm := Int.mul_ediv_add_emod (u2 * D_r) ((2 : Int) ^ P)
    have hlt := Int.emod_lt_of_pos (u2 * D_r) h2P_I
    have hI : u2 * D_r < (fpTerm P D_r sj xr + 1) * (2 : Int) ^ P := by
      unfold fpTerm; dsimp only [u2, u] at hm ⊢; nlinarith
    have hQ : (u2 : ℚ) * (D_r : ℚ) < ((fpTerm P D_r sj xr : ℚ) + 1) * (2 : ℚ) ^ P := by exact_mod_cast hI
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h2P_Q]; linarith
  rw [hu_eq]
  constructor
  · have h1 : ((u : ℚ) ^ 2 / (2 : ℚ) ^ P - 1) * (D_r : ℚ) / (2 : ℚ) ^ P < (u2 : ℚ) * (D_r : ℚ) / (2 : ℚ) ^ P :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hu2_gt hDQ) h2P_Q
    have h2 : (((u : ℚ) ^ 2 / (2 : ℚ) ^ P - 1) * (D_r : ℚ) / (2 : ℚ) ^ P - 1) / (2 : ℚ) ^ P <
        (fpTerm P D_r sj xr : ℚ) / (2 : ℚ) ^ P :=
      div_lt_div_of_pos_right (by linarith) h2P_Q
    have h3 : (((u : ℚ) ^ 2 / (2 : ℚ) ^ P - 1) * (D_r : ℚ) / (2 : ℚ) ^ P - 1) / (2 : ℚ) ^ P =
        (u : ℚ) ^ 2 / ((2 : ℚ) ^ P * (2 : ℚ) ^ P) * ((D_r : ℚ) / (2 : ℚ) ^ P) -
          ((D_r : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P := by field_simp [h2P_Q.ne']; ring
    linarith
  · have h1 : (u2 : ℚ) * (D_r : ℚ) / (2 : ℚ) ^ P ≤ ((u : ℚ) ^ 2 / (2 : ℚ) ^ P) * (D_r : ℚ) / (2 : ℚ) ^ P :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu2_le hDQ.le) h2P_Q.le
    have h2 : (fpTerm P D_r sj xr : ℚ) / (2 : ℚ) ^ P ≤ (((u : ℚ) ^ 2 / (2 : ℚ) ^ P) * (D_r : ℚ) / (2 : ℚ) ^ P) / (2 : ℚ) ^ P :=
      div_le_div_of_nonneg_right (ht_le.trans h1) h2P_Q.le
    have h3 : (((u : ℚ) ^ 2 / (2 : ℚ) ^ P) * (D_r : ℚ) / (2 : ℚ) ^ P) / (2 : ℚ) ^ P =
        (u : ℚ) ^ 2 / ((2 : ℚ) ^ P * (2 : ℚ) ^ P) * ((D_r : ℚ) / (2 : ℚ) ^ P) := by field_simp [h2P_Q.ne']
    linarith

/-- Unified fixed-point accuracy lemma: given `|u_fp r| ≤ U` and `∑ |x_t| ≤ X_sum`,
bounds `|fpRho / 2^P - fpProjQForm|` across the entire block `[a, a+q)`. -/
theorem fp_rho_approx_of_bounds {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {P : Nat} {alpha M_sq : ℚ}
    (inv : FPCholeskyInv B MU D k P alpha)
    (hgs_le : ∀ r (hr : r < k), gsSqQ B r hr ≤ M_sq)
    {a q : Nat} (haq : a + q ≤ k) {x : Nat → Int} {U X_sum : ℚ}
    (hU : 0 ≤ U) (hX : 0 ≤ X_sum) (hM : 0 ≤ M_sq)
    (hsumX : ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ X_sum)
    (hu_fp : ∀ r, r < q → |(x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P| ≤ U) :
    let eps8 : ℚ := 189 * ((78 / 25 : ℚ) ^ k / (2 : ℚ) ^ P)
    let du : ℚ := X_sum * eps8
    |(fpRho P MU D a q x : ℚ) / (2 : ℚ) ^ P - fpProjQForm B a q haq x| ≤
      (q : ℚ) * (((2 * U + du) * du + U ^ 2 * eps8 + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P) := by
  intro eps8 du
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have heps_nn : 0 ≤ eps8 := by dsimp only [eps8]; positivity
  have heps_le : eps8 ≤ 1 / 10000 := by
    dsimp only [eps8]
    have hmul : 189 * (78 / 25 : ℚ) ^ k ≤ (2 : ℚ) ^ P / 10000 := by
      have hnn : (0 : ℚ) ≤ (78 / 25 : ℚ) ^ k := by positivity
      nlinarith [inv.hP_big]
    have hgoal : 189 * ((78 / 25 : ℚ) ^ k / (2 : ℚ) ^ P) = (189 * (78 / 25 : ℚ) ^ k) / (2 : ℚ) ^ P := by ring
    rw [hgoal, div_le_div_iff₀ h2P_pos (by norm_num)]
    linarith
  have hdu_nn : 0 ≤ du := by dsimp only [du]; positivity
  have hrho_eq : (fpRho P MU D a q x : ℚ) / (2 : ℚ) ^ P - fpProjQForm B a q haq x =
      ∑ r ∈ Finset.range q,
        ((fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
          if hr : r < q then
            gsSqQ B (a + r) (by omega) *
              ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
                if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2
          else 0) := by
    unfold fpRho fpTailRho fpProjQForm
    rw [Nat.Ico_zero_eq_range, Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  rw [hrho_eq]
  have hterm_err : ∀ r ∈ Finset.range q,
      |(fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
        if hr : r < q then
          gsSqQ B (a + r) (by omega) *
            ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
              if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2
        else 0| ≤
      ((2 * U + du) * du + U ^ 2 * eps8 + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P := by
    intro r hr_mem
    have hr : r < q := Finset.mem_range.mp hr_mem
    simp only [hr, dite_true]
    let u_fp : ℚ := (x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P
    let u_ex : ℚ := (x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
      if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0
    have hufp_le : |u_fp| ≤ U := hu_fp r hr
    -- 1. |u_fp - u_ex| <= du
    have hdu_bound : |u_fp - u_ex| ≤ du := by
      have hdiff : u_fp - u_ex = ∑ t ∈ Finset.Ico (r + 1) q,
          (x t : ℚ) * ((MU (a + t) (a + r) : ℚ) / (2 : ℚ) ^ P -
            if ht : t < q then gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) := by
        dsimp only [u_fp, u_ex, fpSj]
        rw [Int.cast_sum, Finset.sum_div, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htq : t < q := (Finset.mem_Ico.mp ht).2
        simp only [htq, dite_true, Int.cast_mul]; ring
      rw [hdiff]
      have h1 : |∑ t ∈ Finset.Ico (r + 1) q,
          (x t : ℚ) * ((MU (a + t) (a + r) : ℚ) / (2 : ℚ) ^ P -
            if ht : t < q then gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0)| ≤
          ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| * (eps8) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
        rw [Finset.mem_Ico] at ht
        simp only [ht.2, dite_true, abs_mul]
        have hmu_e := inv.hMU_err (a + t) (a + r) (by omega) (by omega)
        have h8 : (78 / 25 : ℚ) ^ (a + r) ≤ (78 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have he_le : 189 * ((78 / 25 : ℚ) ^ (a + r) / (2 : ℚ) ^ P) ≤ eps8 := by
          dsimp only [eps8]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h8 h2P_pos.le) (by norm_num)
        exact mul_le_mul_of_nonneg_left (hmu_e.trans he_le) (abs_nonneg _)
      rw [← Finset.sum_mul] at h1
      have hsub : ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| ≤ ∑ t ∈ Finset.range q, |(x t : ℚ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
          (fun _ _ _ => abs_nonneg _)
      calc _ ≤ (∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)|) * (eps8) := h1
        _ ≤ X_sum * (eps8) := mul_le_mul_of_nonneg_right (hsub.trans hsumX) (by positivity)
        _ = du := by dsimp only [du]
    -- 2. |u_fp^2 - u_ex^2| <= (2*U + du) * du
    have husq_bound : |u_fp ^ 2 - u_ex ^ 2| ≤ (2 * U + du) * du := by
      have hfac : u_fp ^ 2 - u_ex ^ 2 = (u_fp - u_ex) * (u_fp + u_ex) := by ring
      rw [hfac, abs_mul]
      have hsum_le : |u_fp + u_ex| ≤ 2 * U + du := by
        have h1 : u_fp + u_ex = 2 * u_fp - (u_fp - u_ex) := by ring
        rw [h1]
        calc |2 * u_fp - (u_fp - u_ex)| ≤ |2 * u_fp| + |u_fp - u_ex| := abs_sub _ _
          _ = 2 * |u_fp| + |u_fp - u_ex| := by rw [abs_mul, abs_of_pos (by norm_num)]
          _ ≤ 2 * U + du := by linarith
      calc |u_fp - u_ex| * |u_fp + u_ex| ≤ du * (2 * U + du) :=
            mul_le_mul hdu_bound hsum_le (abs_nonneg _) hdu_nn
        _ = (2 * U + du) * du := by ring
    -- 3. Combine the 3 error terms via triangle inequality
    have hDr_pos := (fp_D_pos inv (by omega : a + r < k)).2
    have htb := fpTerm_div_bounds (P := P) (sj := fpSj MU a r q x) (xr := x r) hDr_pos
    have hgs_pos : 0 < gsSqQ B (a + r) (by omega) := (bStar_props B inv.hdet (a + r) (by omega)).2.1
    have hgs_M : gsSqQ B (a + r) (by omega) ≤ M_sq := hgs_le (a + r) (by omega)
    have hD_err : |(D (a + r) : ℚ) / (2 : ℚ) ^ P - gsSqQ B (a + r) (by omega)| ≤
        eps8 * gsSqQ B (a + r) (by omega) := by
      have h1 := inv.hD_err (a + r) (by omega)
      have h8 : (78 / 25 : ℚ) ^ (a + r) ≤ (78 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have hdiv : 125 * ((78 / 25 : ℚ) ^ (a + r) / (2 : ℚ) ^ P) ≤ eps8 := by
        dsimp only [eps8]
        have hp : (78 / 25 : ℚ) ^ (a + r) / (2 : ℚ) ^ P ≤ (78 / 25 : ℚ) ^ k / (2 : ℚ) ^ P :=
          div_le_div_of_nonneg_right h8 h2P_pos.le
        have hnn : (0 : ℚ) ≤ (78 / 25 : ℚ) ^ (a + r) / (2 : ℚ) ^ P := by positivity
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right hdiv hgs_pos.le)
    have hD_le_2M : (D (a + r) : ℚ) / (2 : ℚ) ^ P ≤ 2 * M_sq := by
      have := (abs_le.mp hD_err).2
      nlinarith
    have h1_abs : |(fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
        u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P)| ≤ (2 * M_sq + 1) / (2 : ℚ) ^ P := by
      rw [abs_le]
      have hdiv : ((D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P ≤ (2 * M_sq + 1) / (2 : ℚ) ^ P :=
        div_le_div_of_nonneg_right (by linarith) h2P_pos.le
      constructor <;> linarith [htb.1, htb.2]
    have h2_abs : |u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P) - u_fp ^ 2 * gsSqQ B (a + r) (by omega)| ≤
        U ^ 2 * eps8 * M_sq := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg u_fp)]
      have hufp_sq : u_fp ^ 2 ≤ U ^ 2 := by
        rw [← sq_abs u_fp]; exact pow_le_pow_left₀ (abs_nonneg _) hufp_le 2
      calc u_fp ^ 2 * |(D (a + r) : ℚ) / (2 : ℚ) ^ P - gsSqQ B (a + r) (by omega)|
          ≤ U ^ 2 * (eps8 * gsSqQ B (a + r) (by omega)) :=
            mul_le_mul hufp_sq hD_err (abs_nonneg _) (sq_nonneg U)
        _ ≤ U ^ 2 * (eps8 * M_sq) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgs_M heps_nn) (sq_nonneg U)
        _ = U ^ 2 * eps8 * M_sq := by ring
    have h3_abs : |u_fp ^ 2 * gsSqQ B (a + r) (by omega) - gsSqQ B (a + r) (by omega) * u_ex ^ 2| ≤
        (2 * U + du) * du * M_sq := by
      rw [show u_fp ^ 2 * gsSqQ B (a + r) (by omega) - gsSqQ B (a + r) (by omega) * u_ex ^ 2 =
          (u_fp ^ 2 - u_ex ^ 2) * gsSqQ B (a + r) (by omega) by ring,
          abs_mul, abs_of_nonneg hgs_pos.le]
      exact mul_le_mul husq_bound hgs_M hgs_pos.le (by positivity)
    have htri : |(fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
        gsSqQ B (a + r) (by omega) * u_ex ^ 2| ≤
        |(fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
          u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P)| +
        |u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P) - u_fp ^ 2 * gsSqQ B (a + r) (by omega)| +
        |u_fp ^ 2 * gsSqQ B (a + r) (by omega) - gsSqQ B (a + r) (by omega) * u_ex ^ 2| := by
      have t1 := abs_sub_le ((fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P)
        (u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P)) (gsSqQ B (a + r) (by omega) * u_ex ^ 2)
      have t2 := abs_sub_le (u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P))
        (u_fp ^ 2 * gsSqQ B (a + r) (by omega)) (gsSqQ B (a + r) (by omega) * u_ex ^ 2)
      linarith
    have hrhs_eq : (2 * M_sq + 1) / (2 : ℚ) ^ P + U ^ 2 * eps8 * M_sq + (2 * U + du) * du * M_sq =
        ((2 * U + du) * du + U ^ 2 * eps8 + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P := by ring
    linarith
  calc _ ≤ ∑ r ∈ Finset.range q,
        |(fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
          if hr : r < q then
            gsSqQ B (a + r) (by omega) *
              ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
                if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2
          else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range q,
        (((2 * U + du) * du + U ^ 2 * eps8 + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P) :=
        Finset.sum_le_sum hterm_err
    _ = (q : ℚ) * (((2 * U + du) * du + U ^ 2 * eps8 + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- `e_0 = (1, 0, ..., 0)` has `fpRho = D a < fpRem0 (D a)`. -/
theorem fp_e0_in_tree {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a q : Nat}
    (hq : 0 < q) (hDa : 0 < D a) :
    let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
    fpRho P MU D a q e0 = D a ∧ fpRho P MU D a q e0 < fpRem0 (D a) := by
  intro e0
  have h2P : (0 : Int) < (2 : Int) ^ P := by positivity
  have hsj0 : ∀ r, fpSj MU a r q e0 = 0 := fun r => by
    unfold fpSj
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [Finset.mem_Ico] at ht
    simp [e0, show t ≠ 0 by omega]
  have ht0 : fpTerm P (D (a + 0)) (fpSj MU a 0 q e0) (e0 0) = D a := by
    rw [hsj0 0]; simp only [e0, ite_true, add_zero, fpTerm, zero_add, one_mul]
    rw [Int.mul_ediv_cancel _ h2P.ne', Int.mul_ediv_cancel_left _ h2P.ne']
  have ht_pos : ∀ r, 0 < r → fpTerm P (D (a + r)) (fpSj MU a r q e0) (e0 r) = 0 := fun r hr => by
    rw [hsj0 r]; simp [e0, show r ≠ 0 by omega, fpTerm]
  have hrho : fpRho P MU D a q e0 = D a := by
    unfold fpRho fpTailRho
    rw [Finset.sum_eq_sum_Ico_succ_bot hq, ht0]
    have hrest : ∑ j ∈ Finset.Ico 1 q, fpTerm P (D (a + j)) (fpSj MU a j q e0) (e0 j) = 0 :=
      Finset.sum_eq_zero fun j hj => ht_pos j (by rw [Finset.mem_Ico] at hj; omega)
    linarith
  exact ⟨hrho, hrho.symm ▸ fpRem0_gt hDa⟩

/-- Helper: under `FPCholeskyInv`, `|MU[a+t, a+r] / 2^P| ≤ 502 / 1000`. -/
theorem fp_mu_abs_le {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D k P alpha)
    {i j : Nat} (hi : i < k) (hj : j < i) :
    |(MU i j : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
  have hmu := inv.hmu i j hi hj
  have herr := inv.hMU_err i j hi hj
  have h8 : (78 / 25 : ℚ) ^ j ≤ (78 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have h4 : 189 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P) ≤ 1 / 10000 := by
    have h189 : 189 * (78 / 25 : ℚ) ^ j * 10000 ≤ (78 / 25 : ℚ) ^ k * 1000000000 := by
      have hnnj : (0 : ℚ) ≤ (78 / 25 : ℚ) ^ j := by positivity
      have h1 : (78 / 25 : ℚ) ^ j * 1890000 ≤ (78 / 25 : ℚ) ^ k * 1890000 :=
        mul_le_mul_of_nonneg_right h8 (by norm_num)
      have h2 : (78 / 25 : ℚ) ^ k * 1890000 ≤ (78 / 25 : ℚ) ^ k * 1000000000 :=
        mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      linarith
    have hbig : 189 * (78 / 25 : ℚ) ^ j * 10000 ≤ (2 : ℚ) ^ P := by linarith [h189, inv.hP_big]
    have hgoal : 189 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ P) = (189 * (78 / 25 : ℚ) ^ j) / (2 : ℚ) ^ P := by ring
    rw [hgoal, div_le_div_iff₀ h2P_pos (by norm_num)]
    linarith
  have htri : |(MU i j : ℚ) / (2 : ℚ) ^ P| ≤
      |(MU i j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| + |gsMuQ B i j hi (by omega)| := by
    have := abs_add_le ((MU i j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega))
      (gsMuQ B i j hi (by omega))
    simpa only [sub_add_cancel] using this
  linarith

/-- Helper: for any vector `x` in the fixed-point tree (`fpRho x < fpRem0 (D a)`),
every level satisfies `|u_fp r| ≤ U` when `(fpRem0 (D a) + D(a+r)/2^P + 1) / D(a+r) ≤ U^2`. -/
theorem fp_u_abs_of_in_tree {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {P : Nat} {alpha : ℚ} (inv : FPCholeskyInv B MU D k P alpha)
    {a q : Nat} (haq : a + q ≤ k) {x : Nat → Int} {U : ℚ} (hU : 0 ≤ U)
    (htree : fpRho P MU D a q x < fpRem0 (D a))
    (hU_sq : ∀ r, r < q → ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (D (a + r) : ℚ) ≤ U ^ 2) :
    ∀ r, r < q → |(x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P| ≤ U := by
  intro r hr
  have hDr_pos := (fp_D_pos inv (by omega : a + r < k)).2
  have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hDr_pos
  have h2P_Q : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  -- fpTerm r <= fpRho < fpRem0
  have hterm_le : fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) ≤ fpRho P MU D a q x := by
    unfold fpRho fpTailRho
    exact Finset.single_le_sum (fun j hj => fpTerm_nonneg (fp_D_pos inv (by rw [Finset.mem_Ico] at hj; omega)).2)
      (Finset.mem_Ico.mpr ⟨Nat.zero_le r, hr⟩)
  have hterm_lt : (fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) < (fpRem0 (D a) : ℚ) := by
    exact_mod_cast lt_of_le_of_lt hterm_le htree
  have htb := (fpTerm_div_bounds (P := P) (sj := fpSj MU a r q x) (xr := x r) hDr_pos).1
  have hsq_lt : ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P) ^ 2 ≤ U ^ 2 := by
    have h1 : ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P) ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P) <
        ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P := by
      have : (fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P < (fpRem0 (D a) : ℚ) / (2 : ℚ) ^ P :=
        div_lt_div_of_pos_right hterm_lt h2P_Q
      have hsplit : ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P =
          (fpRem0 (D a) : ℚ) / (2 : ℚ) ^ P + ((D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P := by ring
      linarith
    have h2 : ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P) ^ 2 * (D (a + r) : ℚ) <
        (fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ P + 1 := by
      have hmul := mul_lt_mul_of_pos_right h1 h2P_Q
      have hL : ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P) ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P) * (2 : ℚ) ^ P =
          ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P) ^ 2 * (D (a + r) : ℚ) := by field_simp
      have hR : ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P * (2 : ℚ) ^ P =
          (fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ P + 1 := by field_simp
      linarith
    have h3 := (le_div_iff₀ hDr_Q).mpr h2.le
    exact h3.trans (hU_sq r hr)
  have habs_sq : |(x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P| ^ 2 ≤ U ^ 2 := by
    rwa [sq_abs]
  nlinarith [abs_nonneg ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P)]

/-- **Exact Global SVP Theorem (Milestone A):**
When `a = 0, q = k` and the fixed-point precision error is `< 1 / 4000`, the fixed-point
Fincke-Pohst minimizer `bestX` is an **EXACT global shortest nonzero lattice vector**! -/
theorem fp_best_is_exact_svp {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {P : Nat} {alpha M_sq U : ℚ}
    (hk : 0 < k) (inv : FPCholeskyInv B MU D k P alpha)
    (hgs_le : ∀ r (hr : r < k), gsSqQ B r hr ≤ M_sq)
    (hU : 0 ≤ U) (hM : 0 ≤ M_sq)
    (hU_sq : ∀ r, r < k → ((fpRem0 (D 0) : ℚ) + (D r : ℚ) / (2 : ℚ) ^ P + 1) / (D r : ℚ) ≤ U ^ 2)
    (hU_ex : ∀ r, r < k → alpha ^ r ≤ U ^ 2)
    (hPrec :
      let X_sum : ℚ := U * ((1502 / 1000 : ℚ) ^ k - 1) / (502 / 1000)
      let eps8 : ℚ := 189 * ((78 / 25 : ℚ) ^ k / (2 : ℚ) ^ P)
      let du : ℚ := X_sum * eps8
      du ≤ 1 ∧
      (k : ℚ) * (((2 * (U + 1) + du) * du + (U + 1) ^ 2 * eps8 + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P) < 1 / 4000)
    {bestX : Nat → Int}
    (hbest_nz : ∃ t < k, bestX t ≠ 0)
    (hbest_tree : fpRho P MU D 0 k bestX < fpRem0 (D 0))
    (hbest_min : ∀ y : Nat → Int, (∃ t < k, y t ≠ 0) → fpRho P MU D 0 k y < fpRem0 (D 0) →
      fpRho P MU D 0 k bestX ≤ fpRho P MU D 0 k y) :
    ∀ y : Fin k → Int, y ≠ 0 →
      qform (gramMat B) (fun i => bestX i.val) ≤ qform (gramMat B) y := by
  intro y hy_ne
  let X_sum : ℚ := U * ((1502 / 1000 : ℚ) ^ k - 1) / (502 / 1000)
  let eps8 : ℚ := 189 * ((78 / 25 : ℚ) ^ k / (2 : ℚ) ^ P)
  let du : ℚ := X_sum * eps8
  have hX_nn : 0 ≤ X_sum := by
    dsimp only [X_sum]
    have h1 : (1 : ℚ) ≤ (1502 / 1000 : ℚ) ^ k := one_le_pow₀ (by norm_num)
    have : 0 ≤ U * ((1502 / 1000 : ℚ) ^ k - 1) := mul_nonneg hU (by linarith)
    positivity
  have h2P_Q : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  -- Error bound for bestX
  have hbest_u : ∀ r, r < k → |(bestX r : ℚ) + (fpSj MU 0 r k bestX : ℚ) / (2 : ℚ) ^ P| ≤ U :=
    fp_u_abs_of_in_tree inv (by omega) hU hbest_tree (by simpa using hU_sq)
  have hbest_tri := fp_tri_x_bound (q := k) (x := bestX)
    (m := fun t r => (MU t r : ℚ) / (2 : ℚ) ^ P) (U := U) hU
    (fun t r hrt htk => fp_mu_abs_le inv htk hrt)
    (fun r hr => by
      have h1 := hbest_u r hr
      have h2 : (fpSj MU 0 r k bestX : ℚ) / (2 : ℚ) ^ P =
          ∑ t ∈ Finset.Ico (r + 1) k, (bestX t : ℚ) * ((MU t r : ℚ) / (2 : ℚ) ^ P) := by
        unfold fpSj; rw [Int.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun t _ => by simp [Int.cast_mul, mul_div_assoc]
      rwa [← h2])
  have hbest_sumX : ∑ t ∈ Finset.range k, |(bestX t : ℚ)| ≤ X_sum := by
    have := hbest_tri.2 0 (Nat.zero_le k)
    rwa [Nat.Ico_zero_eq_range, Nat.sub_zero] at this
  have hbest_err : |(fpRho P MU D 0 k bestX : ℚ) / (2 : ℚ) ^ P - (qform (gramMat B) (fun i => bestX i.val) : ℚ)| < 1 / 4000 := by
    rw [← fpProjQForm_full B inv.hdet bestX]
    have h1 := fp_rho_approx_of_bounds inv hgs_le (a := 0) (q := k) (by omega) (x := bestX)
      (U := U + 1) (X_sum := X_sum) (by linarith) hX_nn hM hbest_sumX (fun r hr => (hbest_u r hr).trans (by linarith))
    exact lt_of_le_of_lt h1 hPrec.2
  -- Case split on qform y <= gsSqQ B 0 vs > gsSqQ B 0
  have hgs0_ge1 : (1 : ℚ) ≤ gsSqQ B 0 hk := by
    have h := fp_gsSqQ_lower inv hk; simp only [pow_zero, one_mul] at h; exact h
  by_cases hy_big : gsSqQ B 0 hk < (qform (gramMat B) y : ℚ)
  · -- Compare bestX against e0 = (1, 0, ..., 0)
    let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
    have hD0_pos := (fp_D_pos inv hk).2
    have he0 := fp_e0_in_tree (P := P) (MU := MU) (D := D) (a := 0) (q := k) hk hD0_pos
    have hmin_e0 : fpRho P MU D 0 k bestX ≤ D 0 := by
      have := hbest_min e0 ⟨0, hk, by simp [e0]⟩ he0.2
      rwa [he0.1] at this
    have hD0_err : |(D 0 : ℚ) / (2 : ℚ) ^ P - gsSqQ B 0 hk| ≤ (1 / 10000 : ℚ) * gsSqQ B 0 hk := by
      have h1 := inv.hD_err 0 hk
      have hle : 125 * ((78 / 25 : ℚ) ^ 0 / (2 : ℚ) ^ P) ≤ 1 / 10000 := by
        have hPge : (1000000000 : ℚ) ≤ (2 : ℚ) ^ P := by
          have hk1 : (1 : ℚ) ≤ (78 / 25 : ℚ) ^ k := one_le_pow₀ (by norm_num)
          nlinarith [inv.hP_big]
        have hgoal : 125 * ((78 / 25 : ℚ) ^ 0 / (2 : ℚ) ^ P) = 125 / (2 : ℚ) ^ P := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        rw [hgoal, div_le_div_iff₀ h2P_Q (by norm_num)]
        linarith [hPge]
      exact h1.trans (mul_le_mul_of_nonneg_right hle (by linarith))
    -- Wait: qform e0 = gsSqQ B 0 is an integer! So gsSqQ B 0 + 1 <= qform y!
    have hgs0_int : gsSqQ B 0 hk = (qform (gramMat B) (fun i => e0 i.val) : ℚ) := by
      rw [← fpProjQForm_full B inv.hdet e0]
      unfold fpProjQForm
      have hzero : ∀ r (hr : r < k),
          (∑ t ∈ Finset.Ico (r + 1) k,
            if ht : t < k then (e0 t : ℚ) * gsMuQ B (0 + t) (0 + r) (by omega) (by omega) else 0) = 0 := by
        intro r hr
        refine Finset.sum_eq_zero fun t ht => ?_
        have h1 : t ≠ 0 := by rw [Finset.mem_Ico] at ht; omega
        simp [e0, h1]
      rw [Finset.sum_eq_single 0]
      · simp only [hk, dite_true, hzero 0 hk]; simp [e0]
      · intro r hr_mem hr0
        have hr : r < k := Finset.mem_range.mp hr_mem
        simp only [hr, dite_true, hzero r hr]; simp [e0, hr0]
      · intro h; exact (h (Finset.mem_range.mpr hk)).elim
    -- Actually wait: if gsSqQ 0 is large, (1/10000)*gsSqQ 0 could exceed 1!
    -- Instead, use fp_rho_approx directly on e0! (e0 has u_fp = 1 at r=0 and 0 elsewhere, sumX = 1!)
    have he0_u : ∀ r, r < k → |(e0 r : ℚ) + (fpSj MU 0 r k e0 : ℚ) / (2 : ℚ) ^ P| ≤ U :=
      fp_u_abs_of_in_tree inv (by omega) hU he0.2 (by simpa using hU_sq)
    have he0_tri := fp_tri_x_bound (q := k) (x := e0)
      (m := fun t r => (MU t r : ℚ) / (2 : ℚ) ^ P) (U := U) hU
      (fun t r hrt htk => fp_mu_abs_le inv htk hrt)
      (fun r hr => by
        have h1 := he0_u r hr
        have h2 : (fpSj MU 0 r k e0 : ℚ) / (2 : ℚ) ^ P =
            ∑ t ∈ Finset.Ico (r + 1) k, (e0 t : ℚ) * ((MU t r : ℚ) / (2 : ℚ) ^ P) := by
          unfold fpSj; rw [Int.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun t _ => by simp [Int.cast_mul, mul_div_assoc]
        rwa [← h2])
    have he0_sumX : ∑ t ∈ Finset.range k, |(e0 t : ℚ)| ≤ X_sum := by
      have := he0_tri.2 0 (Nat.zero_le k)
      rwa [Nat.Ico_zero_eq_range, Nat.sub_zero] at this
    have he0_err : |(fpRho P MU D 0 k e0 : ℚ) / (2 : ℚ) ^ P - (qform (gramMat B) (fun i => e0 i.val) : ℚ)| < 1 / 4000 := by
      rw [← fpProjQForm_full B inv.hdet e0]
      exact lt_of_le_of_lt (fp_rho_approx_of_bounds inv hgs_le (a := 0) (q := k) (by omega) (x := e0)
        (U := U + 1) (X_sum := X_sum) (by linarith) hX_nn hM he0_sumX (fun r hr => (he0_u r hr).trans (by linarith))) hPrec.2
    have hrho_le_Q : (fpRho P MU D 0 k bestX : ℚ) / (2 : ℚ) ^ P ≤ (fpRho P MU D 0 k e0 : ℚ) / (2 : ℚ) ^ P := by
      rw [he0.1]; exact div_le_div_of_nonneg_right (by exact_mod_cast hmin_e0) h2P_Q.le
    have hq_lt : (qform (gramMat B) (fun i => bestX i.val) : ℚ) < (qform (gramMat B) y : ℚ) + 1 := by
      have hb := (abs_lt.mp hbest_err).1
      have he := (abs_lt.mp he0_err).2
      linarith
    have hq_int : qform (gramMat B) (fun i => bestX i.val) < qform (gramMat B) y + 1 := by exact_mod_cast hq_lt
    omega
  · -- Case 2: qform y <= gsSqQ B 0 -> show y is inside fpRho < fpRem0!
    push Not at hy_big
    let yN : Nat → Int := fun t => if ht : t < k then y ⟨t, ht⟩ else 0
    have hyN_eq : (fun i : Fin k => yN i.val) = y := by
      funext i; simp [yN, i.isLt]
    have hyN_nz : ∃ t < k, yN t ≠ 0 := by
      by_contra h
      push Not at h
      apply hy_ne
      funext i
      have := h i.val i.isLt
      simpa [yN, i.isLt] using this
    -- Exact GS terms are all <= gsSqQ B 0, so |u_ex r| <= U
    have hy_uex : ∀ r (hr : r < k),
        |(yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
          (yN t : ℚ) * (if ht : t < k then gsMuQ B t r ht hr else 0)| ≤ U := by
      intro r hr
      have hq := fpProjQForm_full B inv.hdet yN
      rw [hyN_eq] at hq
      have hterm_le : gsSqQ B r hr *
          ((yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
            if ht : t < k then (yN t : ℚ) * gsMuQ B t r ht hr else 0) ^ 2 ≤ (qform (gramMat B) y : ℚ) := by
        rw [← hq]; unfold fpProjQForm
        have h1 := Finset.single_le_sum (f := fun j =>
            if hj : j < k then
              gsSqQ B (0 + j) (by omega) *
                ((yN j : ℚ) + ∑ t ∈ Finset.Ico (j + 1) k,
                  if ht : t < k then (yN t : ℚ) * gsMuQ B (0 + t) (0 + j) (by omega) (by omega) else 0) ^ 2
            else 0)
          (fun j _ => by
            split_ifs with hj
            · exact mul_nonneg (bStar_props B inv.hdet (0 + j) (by omega)).2.1.le (sq_nonneg _)
            · exact le_rfl)
          (Finset.mem_range.mpr hr)
        simpa only [hr, dite_true, zero_add] using h1
      have hgsr_pos : 0 < gsSqQ B r hr := (bStar_props B inv.hdet r hr).2.1
      have hrat := fp_gsSqQ_ratio inv (l := 0) (j := r) (Nat.zero_le r) hr
      simp only [Nat.sub_zero] at hrat
      have hsum_eq : (∑ t ∈ Finset.Ico (r + 1) k,
          (yN t : ℚ) * (if ht : t < k then gsMuQ B t r ht hr else 0)) =
          ∑ t ∈ Finset.Ico (r + 1) k, if ht : t < k then (yN t : ℚ) * gsMuQ B t r ht hr else 0 :=
        Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
      rw [hsum_eq]
      have hsq : ((yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
          if ht : t < k then (yN t : ℚ) * gsMuQ B t r ht hr else 0) ^ 2 ≤ U ^ 2 := by
        have h1 : gsSqQ B r hr * ((yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
            if ht : t < k then (yN t : ℚ) * gsMuQ B t r ht hr else 0) ^ 2 ≤ alpha ^ r * gsSqQ B r hr :=
          (hterm_le.trans hy_big).trans hrat
        have h2 : ((yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
            if ht : t < k then (yN t : ℚ) * gsMuQ B t r ht hr else 0) ^ 2 ≤ alpha ^ r := by
          nlinarith
        exact h2.trans (hU_ex r hr)
      have habs_sq : |(yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
          if ht : t < k then (yN t : ℚ) * gsMuQ B t r ht hr else 0| ^ 2 ≤ U ^ 2 := by
        rwa [sq_abs]
      nlinarith [abs_nonneg ((yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
        if ht : t < k then (yN t : ℚ) * gsMuQ B t r ht hr else 0)]
    -- Backward induction gives ∑ |yN t| <= X_sum
    have hy_tri := fp_tri_x_bound (q := k) (x := yN)
      (m := fun t r => if ht : t < k then if hr : r < k then gsMuQ B t r ht hr else 0 else 0)
      (U := U) hU
      (fun t r hrt htk => by
        have hrk : r < k := by omega
        simp only [htk, hrk, dite_true]
        exact (inv.hmu t r htk hrt).trans (by norm_num))
      (fun r hr => by
        have h1 := hy_uex r hr
        have hcongr : (∑ t ∈ Finset.Ico (r + 1) k,
            (yN t : ℚ) * (if ht : t < k then if hr' : r < k then gsMuQ B t r ht hr' else 0 else 0)) =
            ∑ t ∈ Finset.Ico (r + 1) k, (yN t : ℚ) * (if ht : t < k then gsMuQ B t r ht hr else 0) :=
          Finset.sum_congr rfl fun t _ => by simp only [hr, dite_true]
        rwa [hcongr])
    have hy_sumX : ∑ t ∈ Finset.range k, |(yN t : ℚ)| ≤ X_sum := by
      have := hy_tri.2 0 (Nat.zero_le k)
      rwa [Nat.Ico_zero_eq_range, Nat.sub_zero] at this
    -- Bound |u_fp(yN) r| <= U + du <= U + 1
    have hy_ufp : ∀ r, r < k → |(yN r : ℚ) + (fpSj MU 0 r k yN : ℚ) / (2 : ℚ) ^ P| ≤ U + 1 := by
      intro r hr
      have hdiff : ((yN r : ℚ) + (fpSj MU 0 r k yN : ℚ) / (2 : ℚ) ^ P) -
          ((yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
            (yN t : ℚ) * (if ht : t < k then gsMuQ B t r ht hr else 0)) =
          ∑ t ∈ Finset.Ico (r + 1) k,
            (yN t : ℚ) * ((MU t r : ℚ) / (2 : ℚ) ^ P - if ht : t < k then gsMuQ B t r ht hr else 0) := by
        unfold fpSj; rw [Int.cast_sum, Finset.sum_div, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => by
          simp only [zero_add, Int.cast_mul, mul_div_assoc, mul_sub]
      have hdu_y : |((yN r : ℚ) + (fpSj MU 0 r k yN : ℚ) / (2 : ℚ) ^ P) -
          ((yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
            (yN t : ℚ) * (if ht : t < k then gsMuQ B t r ht hr else 0))| ≤ du := by
        rw [hdiff]
        have h1 : |∑ t ∈ Finset.Ico (r + 1) k,
            (yN t : ℚ) * ((MU t r : ℚ) / (2 : ℚ) ^ P - if ht : t < k then gsMuQ B t r ht hr else 0)| ≤
            ∑ t ∈ Finset.Ico (r + 1) k, |(yN t : ℚ)| * (eps8) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
          rw [Finset.mem_Ico] at ht
          simp only [ht.2, dite_true, abs_mul]
          have hmu_e := inv.hMU_err t r ht.2 (by omega)
          have h8 : (78 / 25 : ℚ) ^ r ≤ (78 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          have he_le : 189 * ((78 / 25 : ℚ) ^ r / (2 : ℚ) ^ P) ≤ eps8 := by
            dsimp only [eps8]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h8 h2P_Q.le) (by norm_num)
          exact mul_le_mul_of_nonneg_left (hmu_e.trans he_le) (abs_nonneg _)
        rw [← Finset.sum_mul] at h1
        have hsub : ∑ t ∈ Finset.Ico (r + 1) k, |(yN t : ℚ)| ≤ ∑ t ∈ Finset.range k, |(yN t : ℚ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
            (fun _ _ _ => abs_nonneg _)
        calc _ ≤ (∑ t ∈ Finset.Ico (r + 1) k, |(yN t : ℚ)|) * (eps8) := h1
          _ ≤ X_sum * (eps8) := mul_le_mul_of_nonneg_right (hsub.trans hy_sumX) (by dsimp only [eps8]; positivity)
          _ = du := by dsimp only [du]
      have htri := abs_add_le
        (((yN r : ℚ) + (fpSj MU 0 r k yN : ℚ) / (2 : ℚ) ^ P) -
          ((yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
            (yN t : ℚ) * (if ht : t < k then gsMuQ B t r ht hr else 0)))
        ((yN r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) k,
          (yN t : ℚ) * (if ht : t < k then gsMuQ B t r ht hr else 0))
      simp only [sub_add_cancel] at htri
      have hdu_le1 : du ≤ 1 := hPrec.1
      linarith [hy_uex r hr, hdu_le1]
    -- Apply unified fp_rho_approx_of_bounds to yN!
    have hy_err : |(fpRho P MU D 0 k yN : ℚ) / (2 : ℚ) ^ P - (qform (gramMat B) y : ℚ)| < 1 / 4000 := by
      have hfull := fpProjQForm_full B inv.hdet yN
      rw [hyN_eq] at hfull
      rw [← hfull]
      exact lt_of_le_of_lt (fp_rho_approx_of_bounds inv hgs_le (a := 0) (q := k) (by omega) (x := yN)
        (U := U + 1) (X_sum := X_sum) (by linarith) hX_nn hM hy_sumX hy_ufp) hPrec.2
    -- Show fpRho yN < fpRem0 (D 0)!
    have hy_in_tree : fpRho P MU D 0 k yN < fpRem0 (D 0) := by
      have hD0_ge : (1 - 1 / 10000 : ℚ) * gsSqQ B 0 hk ≤ (D 0 : ℚ) / (2 : ℚ) ^ P := by
        have h1 := (abs_le.mp (inv.hD_err 0 hk)).1
        have hle : 125 * ((78 / 25 : ℚ) ^ 0 / (2 : ℚ) ^ P) ≤ 1 / 10000 := by
          have hPge : (1000000000 : ℚ) ≤ (2 : ℚ) ^ P := by
            have hk1 : (1 : ℚ) ≤ (78 / 25 : ℚ) ^ k := one_le_pow₀ (by norm_num)
            nlinarith [inv.hP_big]
          have hgoal : 125 * ((78 / 25 : ℚ) ^ 0 / (2 : ℚ) ^ P) = 125 / (2 : ℚ) ^ P := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
          rw [hgoal, div_le_div_iff₀ h2P_Q (by norm_num)]
          linarith [hPge]
        have hterm : 125 * ((78 / 25 : ℚ) ^ 0 / (2 : ℚ) ^ P) * gsSqQ B 0 hk ≤ (1 / 10000) * gsSqQ B 0 hk :=
          mul_le_mul_of_nonneg_right hle (by linarith [hgs0_ge1])
        have hlow := h1
        nlinarith [hlow, hterm]
      have hrem0_ge : (1001 / 1000 : ℚ) * (D 0 : ℚ) < (fpRem0 (D 0) : ℚ) := by
        unfold fpRem0
        have hm := Int.mul_ediv_add_emod (1001 * D 0) 1000
        have hlt := Int.emod_lt_of_pos (1001 * D 0) (by norm_num : (0 : Int) < 1000)
        have hI : 1001 * D 0 < ((1001 * D 0) / 1000 + 1) * 1000 := by nlinarith
        have hQ : 1001 * (D 0 : ℚ) < ((((1001 * D 0) / 1000 + 1 : Int) : ℚ)) * 1000 := by exact_mod_cast hI
        push_cast at hQ ⊢; linarith
      have hrem0_div : (1001 / 1000 : ℚ) * ((1 - 1 / 10000 : ℚ) * gsSqQ B 0 hk) < (fpRem0 (D 0) : ℚ) / (2 : ℚ) ^ P := by
        have h1 := div_lt_div_of_pos_right hrem0_ge h2P_Q
        have h2 : (1001 / 1000 : ℚ) * (D 0 : ℚ) / (2 : ℚ) ^ P = (1001 / 1000 : ℚ) * ((D 0 : ℚ) / (2 : ℚ) ^ P) := by ring
        linarith [mul_le_mul_of_nonneg_left hD0_ge (by norm_num : (0 : ℚ) ≤ 1001 / 1000)]
      have hy_rho_lt : (fpRho P MU D 0 k yN : ℚ) / (2 : ℚ) ^ P < (fpRem0 (D 0) : ℚ) / (2 : ℚ) ^ P := by
        have hy_up := (abs_lt.mp hy_err).2
        linarith [hgs0_ge1]
      have hQ_lt : (fpRho P MU D 0 k yN : ℚ) < (fpRem0 (D 0) : ℚ) := by
        exact (div_lt_div_iff_of_pos_right h2P_Q).mp hy_rho_lt
      exact_mod_cast hQ_lt
    -- Conclude qform bestX <= qform y!
    have hmin_y := hbest_min yN hyN_nz hy_in_tree
    have hmin_Q : (fpRho P MU D 0 k bestX : ℚ) / (2 : ℚ) ^ P ≤ (fpRho P MU D 0 k yN : ℚ) / (2 : ℚ) ^ P :=
      div_le_div_of_nonneg_right (by exact_mod_cast hmin_y) h2P_Q.le
    have hq_lt : (qform (gramMat B) (fun i => bestX i.val) : ℚ) < (qform (gramMat B) y : ℚ) + 1 := by
      have hb := (abs_lt.mp hbest_err).1
      have hy := (abs_lt.mp hy_err).2
      linarith
    have hq_int : qform (gramMat B) (fun i => bestX i.val) < qform (gramMat B) y + 1 := by exact_mod_cast hq_lt
    omega

-- =====================================================================
-- 5. Uniform Computable Blichfeldt (1914) Verifier (`1 ≤ k ≤ 64`)
-- =====================================================================

/-- Double factorial product `∏_{i < m} (2*i + 1)`. -/
def oddProd : Nat → Nat
  | 0 => 1
  | m + 1 => (2 * m + 1) * oddProd m

/-- Computable `Nat` checker certifying `(2 / π) * Γ(k/2 + 2)^(2/k) ≤ (gNum / gDen)^2`.
Uses `π > 3141592 / 10^6` (`Real.pi_gt_d6`) and `π < 3141593 / 10^6` (`Real.pi_lt_d6`). -/
def blichfeldtCheck (k gNum gDen : Nat) : Bool :=
  let bNum := gNum * gNum * 3141592
  let bDen := gDen * gDen * 2000000
  if k % 2 = 0 then
    let q := k / 2
    decide ((q + 1).factorial * bDen ^ q ≤ bNum ^ q)
  else
    let q := k / 2
    let p := oddProd (q + 2)
    decide (p * p * 3141593 * bDen ^ k ≤ 4 ^ (q + 2) * 1000000 * bNum ^ k)

private theorem gamma_half_eq_oddProd (m : Nat) :
    Real.Gamma ((m : ℝ) + 1 / 2) = ((oddProd m : ℝ) / (2 : ℝ) ^ m) * Real.sqrt Real.pi := by
  induction m with
  | zero => rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]; simp [oddProd]
  | succ m ih =>
    rw [Nat.cast_succ, show (m : ℝ) + 1 + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 by ring,
        Real.Gamma_add_one (by positivity), ih]
    simp only [oddProd, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

theorem blichfeldt_bound_of_check {k gNum gDen : Nat} (hk1 : 1 ≤ k) (hden : 0 < gDen)
    (hchk : blichfeldtCheck k gNum gDen = true) :
    (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      ((gNum : ℝ) / (gDen : ℝ)) ^ 2 := by
  have hpi_lo : (3141592 : ℝ) / 1000000 < Real.pi := by
    have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141593 : ℝ) / 1000000 := by
    have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  let bNum : Nat := gNum * gNum * 3141592
  let bDen : Nat := gDen * gDen * 2000000
  have hbDen_pos : (0 : ℝ) < (bDen : ℝ) := by dsimp only [bDen]; positivity
  have hB_le : (bNum : ℝ) / (bDen : ℝ) ≤ ((gNum : ℝ) / (gDen : ℝ)) ^ 2 * (Real.pi / 2) := by
    dsimp only [bNum, bDen]
    have hgD : (0 : ℝ) < (gDen : ℝ) := by exact_mod_cast hden
    have heq : (((gNum * gNum * 3141592 : Nat) : ℝ) / ((gDen * gDen * 2000000 : Nat) : ℝ)) =
        ((gNum : ℝ) / (gDen : ℝ)) ^ 2 * ((3141592 / 1000000 : ℝ) / 2) := by
      push_cast; field_simp; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hG_pos : 0 < Real.Gamma ((k : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
  have hmain_rpow : (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤ (bNum : ℝ) / (bDen : ℝ) := by
    unfold blichfeldtCheck at hchk
    by_cases hev : k % 2 = 0
    · simp only [hev, ite_true, decide_eq_true_eq] at hchk
      let q := k / 2
      have hk_eq : k = 2 * q := by omega
      have hq_pos : 0 < q := by omega
      have hG : Real.Gamma ((k : ℝ) / 2 + 2) = ((q + 1).factorial : ℝ) := by
        have harg : (k : ℝ) / 2 + 2 = ((q + 1 : Nat) : ℝ) + 1 := by
          rw [hk_eq]; push_cast; ring
        rw [harg, Real.Gamma_nat_eq_factorial]
      rw [hG]
      have hfac_le : ((q + 1).factorial : ℝ) ≤ ((bNum : ℝ) / (bDen : ℝ)) ^ q := by
        rw [div_pow, le_div_iff₀ (pow_pos hbDen_pos q)]
        exact_mod_cast hchk
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hfac_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) / (k : ℝ))
      rw [← Real.rpow_natCast _ q, ← Real.rpow_mul (by positivity)] at h1
      have hexp : (q : ℝ) * ((2 : ℝ) / (k : ℝ)) = 1 := by
        have hqR : (k : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hk_eq
        have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hqR]; field_simp
      rwa [hexp, Real.rpow_one] at h1
    · simp only [hev, ite_false, decide_eq_true_eq] at hchk
      let q := k / 2
      have hk_eq : k = 2 * q + 1 := by omega
      have hG : Real.Gamma ((k : ℝ) / 2 + 2) =
          ((oddProd (q + 2) : ℝ) / (2 : ℝ) ^ (q + 2)) * Real.sqrt Real.pi := by
        have harg : (k : ℝ) / 2 + 2 = ((q + 2 : Nat) : ℝ) + 1 / 2 := by
          rw [hk_eq]; push_cast; ring
        rw [harg, gamma_half_eq_oddProd]
      have hG_sq : (Real.Gamma ((k : ℝ) / 2 + 2)) ^ 2 ≤ ((bNum : ℝ) / (bDen : ℝ)) ^ k := by
        rw [hG, mul_pow, div_pow, Real.sq_sqrt hpi_pos.le]
        have h1 : ((oddProd (q + 2) : ℝ) ^ 2 / ((2 : ℝ) ^ (q + 2)) ^ 2) * Real.pi ≤
            ((oddProd (q + 2) : ℝ) ^ 2 / ((2 : ℝ) ^ (q + 2)) ^ 2) * ((3141593 : ℝ) / 1000000) :=
          mul_le_mul_of_nonneg_left hpi_hi.le (by positivity)
        have h2 : ((oddProd (q + 2) : ℝ) ^ 2 / ((2 : ℝ) ^ (q + 2)) ^ 2) * ((3141593 : ℝ) / 1000000) ≤
            ((bNum : ℝ) / (bDen : ℝ)) ^ k := by
          rw [div_pow]
          have h4 : ((2 : ℝ) ^ (q + 2)) ^ 2 = (4 : ℝ) ^ (q + 2) := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h4]
          have hchkR : (((oddProd (q + 2) * oddProd (q + 2) * 3141593 * bDen ^ k : Nat) : ℝ)) ≤
              (((4 ^ (q + 2) * 1000000 * bNum ^ k : Nat) : ℝ)) := by exact_mod_cast hchk
          push_cast at hchkR
          rw [show ((oddProd (q + 2) : ℝ) ^ 2 / (4 : ℝ) ^ (q + 2)) * (3141593 / 1000000) =
              ((oddProd (q + 2) : ℝ) ^ 2 * 3141593) / ((4 : ℝ) ^ (q + 2) * 1000000) by ring]
          rw [div_le_div_iff₀ (by positivity) (pow_pos hbDen_pos k)]
          nlinarith [sq (oddProd (q + 2) : ℝ)]
        exact h1.trans h2
      have h1 := Real.rpow_le_rpow (sq_nonneg _) hG_sq (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ))
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hG_pos.le,
          ← Real.rpow_natCast ((bNum : ℝ) / (bDen : ℝ)) k, ← Real.rpow_mul (by positivity)] at h1
      have hexp1 : ((2 : Nat) : ℝ) * ((1 : ℝ) / (k : ℝ)) = (2 : ℝ) / (k : ℝ) := by push_cast; ring
      have hexp2 : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := by
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk_ne]
      rwa [hexp1, hexp2, Real.rpow_one] at h1
  have hmul := mul_le_mul_of_nonneg_left (hmain_rpow.trans hB_le) (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
  have hcancel : (2 / Real.pi) * (((gNum : ℝ) / (gDen : ℝ)) ^ 2 * (Real.pi / 2)) =
      ((gNum : ℝ) / (gDen : ℝ)) ^ 2 := by field_simp
  linarith

theorem blichfeldt_dim32_bound {k : Nat} (hk1 : 1 ≤ k) (hk32 : k ≤ 32) :
    (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (k : ℝ)) ≤
      ((227333 : ℝ) / 100000) ^ 2 := by
  have hall : ∀ j ∈ Finset.Icc 1 32, blichfeldtCheck j 227333 100000 = true := by decide
  exact blichfeldt_bound_of_check hk1 (by decide) (hall k (Finset.mem_Icc.mpr ⟨hk1, hk32⟩))

end HermiteSVP.Gen
end Submission_FPEnumMath
