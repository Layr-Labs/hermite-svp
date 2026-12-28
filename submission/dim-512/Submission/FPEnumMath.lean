import Submission.FPCholeskyMath
import Submission.EllipsoidBound
import Submission.Blichfeldt1914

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
    (h1000 : (1001 / 1000 + 1 / 2000 + 1 / (D a : ℝ)) * ((1 + 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) /
      (1 - 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P)) ≤ 1002 / 1000) :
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
  have heps_lt : 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P ≤ 1 / 1000000 := by
    have hQ : (100 * (163 / 50 : ℚ) ^ k * 1000000 : ℚ) ≤ (2 : ℚ) ^ P := by linarith [inv.hP_big]
    have hR : 100 * (163 / 50 : ℝ) ^ k * 1000000 ≤ (2 : ℝ) ^ P := by
      have h1 : (((100 * (163 / 50 : ℚ) ^ k * 1000000 : ℚ) : ℝ)) ≤ (((2 : ℚ) ^ P : ℚ) : ℝ) := by exact_mod_cast hQ
      simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h1
    rw [div_le_div_iff₀ h2P_pos (by norm_num)]; linarith
  have hDa_err : (D a : ℝ) / (2 : ℝ) ^ P ≤ (1 + 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) * (gsSqQ B a (by omega) : ℝ) := by
    have hQ := (abs_le.mp (inv.hD_err a (by omega))).2
    have hB : (163 / 50 : ℚ) ^ a ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hgs_nn : (0 : ℚ) ≤ gsSqQ B a (by omega) := (bStar_props B inv.hdet a (by omega)).2.1.le
    have h1 : (D a : ℚ) / (2 : ℚ) ^ P ≤ (1 + 100 * (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P) * gsSqQ B a (by omega) := by
      have hdiv : 100 * ((163 / 50 : ℚ) ^ a / (2 : ℚ) ^ P) ≤ 100 * (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      nlinarith
    have h1R : (((D a : ℚ) / (2 : ℚ) ^ P : ℚ) : ℝ) ≤
        (((1 + 100 * (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P) * gsSqQ B a (by omega) : ℚ) : ℝ) := by exact_mod_cast h1
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_pow,
      Rat.cast_intCast, Rat.cast_ofNat] using h1R
  have hDr_err : (1 - 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) * (gsSqQ B (a + r) (by omega) : ℝ) ≤ (D (a + r) : ℝ) / (2 : ℝ) ^ P := by
    have hQ := (abs_le.mp (inv.hD_err (a + r) (by omega))).1
    have hB : (163 / 50 : ℚ) ^ (a + r) ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hgs_nn : (0 : ℚ) ≤ gsSqQ B (a + r) (by omega) := (bStar_props B inv.hdet (a + r) (by omega)).2.1.le
    have h1 : (1 - 100 * (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P) * gsSqQ B (a + r) (by omega) ≤ (D (a + r) : ℚ) / (2 : ℚ) ^ P := by
      have hdiv : 100 * ((163 / 50 : ℚ) ^ (a + r) / (2 : ℚ) ^ P) ≤ 100 * (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      nlinarith
    have h1R : (((1 - 100 * (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P) * gsSqQ B (a + r) (by omega) : ℚ) : ℝ) ≤
        (((D (a + r) : ℚ) / (2 : ℚ) ^ P : ℚ) : ℝ) := by exact_mod_cast h1
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_pow,
      Rat.cast_intCast, Rat.cast_ofNat] using h1R
  have hratio : (gsSqQ B a (by omega) : ℝ) ≤ (alpha : ℝ) ^ r * (gsSqQ B (a + r) (by omega) : ℝ) := by
    have hQ := fp_gsSqQ_ratio inv (l := a) (j := a + r) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at hQ
    exact_mod_cast hQ
  have h1m_pos : (0 : ℝ) < 1 - 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P := by linarith
  have hDa_div_Dr : (D a : ℝ) / (D (a + r) : ℝ) ≤
      ((1 + 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) / (1 - 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P)) * (alpha : ℝ) ^ r := by
    have hDa_le : (D a : ℝ) ≤ (1 + 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) * (gsSqQ B a (by omega) : ℝ) * (2 : ℝ) ^ P :=
      (div_le_iff₀ h2P_pos).mp hDa_err
    have hDr_ge : (1 - 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) * (gsSqQ B (a + r) (by omega) : ℝ) * (2 : ℝ) ^ P ≤ (D (a + r) : ℝ) :=
      (le_div_iff₀ h2P_pos).mp hDr_err
    rw [div_le_iff₀ hDr_pos]
    have h1 : (D a : ℝ) ≤ (1 + 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) * ((alpha : ℝ) ^ r * (gsSqQ B (a + r) (by omega) : ℝ)) * (2 : ℝ) ^ P := by
      have : (0 : ℝ) ≤ (1 + 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) * (2 : ℝ) ^ P := by positivity
      nlinarith
    have h2 : (1 + 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) * ((alpha : ℝ) ^ r * (gsSqQ B (a + r) (by omega) : ℝ)) * (2 : ℝ) ^ P =
        ((1 + 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) / (1 - 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P)) * (alpha : ℝ) ^ r *
          ((1 - 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) * (gsSqQ B (a + r) (by omega) : ℝ) * (2 : ℝ) ^ P) := by
      have hsub_ne : (2 : ℝ) ^ P - 100 * (163 / 50 : ℝ) ^ k ≠ 0 := by
        have hlt : 100 * (163 / 50 : ℝ) ^ k < (2 : ℝ) ^ P := by
          have := (div_le_iff₀ h2P_pos).mp heps_lt; linarith
        linarith
      field_simp [h1m_pos.ne', hsub_ne]
    have hcoeff_nn : 0 ≤ ((1 + 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) / (1 - 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P)) * (alpha : ℝ) ^ r := by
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
          (((1 + 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) / (1 - 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P)) * (alpha : ℝ) ^ r) :=
        mul_le_mul_of_nonneg_left hDa_div_Dr hc_pos
    _ = ((1001 / 1000 + 1 / 2000 + 1 / (D a : ℝ)) *
          ((1 + 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) / (1 - 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P))) * (alpha : ℝ) ^ r := by ring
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
    let eps8 : ℚ := 100 * (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P
    let du : ℚ := 2 * X_sum * eps8
    |(fpRho P MU D a q x : ℚ) / (2 : ℚ) ^ P - fpProjQForm B a q haq x| ≤
      (q : ℚ) * (((2 * U + du) * du + U ^ 2 * eps8 + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P) := by
  intro eps8 du
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have heps_nn : 0 ≤ eps8 := by dsimp only [eps8]; positivity
  have heps_le : eps8 ≤ 1 / 1000000 := by
    dsimp only [eps8]
    rw [div_le_div_iff₀ h2P_pos (by norm_num)]
    linarith [inv.hP_big]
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
          ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| * (2 * eps8) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
        rw [Finset.mem_Ico] at ht
        simp only [ht.2, dite_true, abs_mul]
        have hmu_e := inv.hMU_err (a + t) (a + r) (by omega) (by omega)
        have hB : (163 / 50 : ℚ) ^ (a + r) ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have he_le : 152 * ((163 / 50 : ℚ) ^ (a + r) / (2 : ℚ) ^ P) ≤ 2 * eps8 := by
          dsimp only [eps8]
          have hdiv : (163 / 50 : ℚ) ^ (a + r) / (2 : ℚ) ^ P ≤ (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P :=
            div_le_div_of_nonneg_right hB h2P_pos.le
          have hnn : 0 ≤ (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P := by positivity
          have heq : 2 * (100 * (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P) = 200 * ((163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P) := by ring
          linarith
        exact mul_le_mul_of_nonneg_left (hmu_e.trans he_le) (abs_nonneg _)
      rw [← Finset.sum_mul] at h1
      have hsub : ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| ≤ ∑ t ∈ Finset.range q, |(x t : ℚ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
          (fun _ _ _ => abs_nonneg _)
      calc _ ≤ (∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)|) * (2 * eps8) := h1
        _ ≤ X_sum * (2 * eps8) := mul_le_mul_of_nonneg_right (hsub.trans hsumX) (by positivity)
        _ = du := by dsimp only [du]; ring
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
      have hB : (163 / 50 : ℚ) ^ (a + r) ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have hdiv : 100 * ((163 / 50 : ℚ) ^ (a + r) / (2 : ℚ) ^ P) ≤ eps8 := by
        dsimp only [eps8]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) h2P_pos.le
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
  have hB : (163 / 50 : ℚ) ^ j ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have h4 : 152 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) ≤ 4 / 1000000 := by
    have hdiv : (163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P ≤ (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P :=
      div_le_div_of_nonneg_right hB h2P_pos.le
    have hbig : (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P ≤ 1 / 100000000 := by
      rw [div_le_div_iff₀ h2P_pos (by norm_num)]; linarith [inv.hP_big]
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
      let eps8 : ℚ := 100 * (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P
      let du : ℚ := 2 * X_sum * eps8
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
  let eps8 : ℚ := 100 * (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P
  let du : ℚ := 2 * X_sum * eps8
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
      have hB : (163 / 50 : ℚ) ^ 0 ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have he : 100 * ((163 / 50 : ℚ) ^ 0 / (2 : ℚ) ^ P) ≤ 1 / 10000 := by
        rw [← mul_div_assoc, div_le_div_iff₀ h2P_Q (by norm_num)]; linarith [inv.hP_big, hB]
      exact h1.trans (mul_le_mul_of_nonneg_right he (by linarith))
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
            ∑ t ∈ Finset.Ico (r + 1) k, |(yN t : ℚ)| * (2 * eps8) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
          rw [Finset.mem_Ico] at ht
          simp only [ht.2, dite_true, abs_mul]
          have hmu_e := inv.hMU_err t r ht.2 (by omega)
          have hB : (163 / 50 : ℚ) ^ r ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          have he_le : 152 * ((163 / 50 : ℚ) ^ r / (2 : ℚ) ^ P) ≤ 2 * eps8 := by
            dsimp only [eps8]
            have hdiv : (163 / 50 : ℚ) ^ r / (2 : ℚ) ^ P ≤ (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P :=
              div_le_div_of_nonneg_right hB h2P_Q.le
            have hnn : 0 ≤ (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P := by positivity
            have heq : 2 * (100 * (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P) = 200 * ((163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P) := by ring
            linarith
          exact mul_le_mul_of_nonneg_left (hmu_e.trans he_le) (abs_nonneg _)
        rw [← Finset.sum_mul] at h1
        have hsub : ∑ t ∈ Finset.Ico (r + 1) k, |(yN t : ℚ)| ≤ ∑ t ∈ Finset.range k, |(yN t : ℚ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
            (fun _ _ _ => abs_nonneg _)
        calc _ ≤ (∑ t ∈ Finset.Ico (r + 1) k, |(yN t : ℚ)|) * (2 * eps8) := h1
          _ ≤ X_sum * (2 * eps8) := mul_le_mul_of_nonneg_right (hsub.trans hy_sumX) (by dsimp only [eps8]; positivity)
          _ = du := by dsimp only [du]; ring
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
        have hBk : (163 / 50 : ℚ) ^ 0 ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have hB : 100 * ((163 / 50 : ℚ) ^ 0 / (2 : ℚ) ^ P) ≤ 1 / 10000 := by
          rw [← mul_div_assoc, div_le_div_iff₀ h2P_Q (by norm_num)]; linarith [inv.hP_big, hBk]
        nlinarith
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

-- =====================================================================
-- 8. Negation Symmetry & Block-Local `FPCholeskyInvGap` Generalizations
-- =====================================================================

/-- Exact negation symmetry of `fpSj`: `fpSj MU a r q (-x) = -fpSj MU a r q x`. -/
theorem fpSj_neg (MU : Nat → Nat → Int) (a r q : Nat) (x : Nat → Int) :
    fpSj MU a r q (fun t => -x t) = -fpSj MU a r q x := by
  unfold fpSj
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => by ring

/-- Exact negation symmetry of `fpTerm`: `fpTerm P D_r (-sj) (-xr) = fpTerm P D_r sj xr`. -/
theorem fpTerm_neg (P : Nat) (D_r sj xr : Int) :
    fpTerm P D_r (-sj) (-xr) = fpTerm P D_r sj xr := by
  unfold fpTerm; dsimp only
  have hu : (-sj + -xr * (2 : Int) ^ P) * (-sj + -xr * (2 : Int) ^ P) =
      (sj + xr * (2 : Int) ^ P) * (sj + xr * (2 : Int) ^ P) := by ring
  rw [hu]

/-- Exact negation symmetry of `fpRho`: `fpRho P MU D a q (-x) = fpRho P MU D a q x`. -/
theorem fpRho_neg (P : Nat) (MU : Nat → Nat → Int) (D : Nat → Int) (a q : Nat) (x : Nat → Int) :
    fpRho P MU D a q (fun t => -x t) = fpRho P MU D a q x := by
  unfold fpRho fpTailRho
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fpSj_neg, fpTerm_neg]

/-- Gap-aware `fp_mu_abs_le`: under `FPCholeskyInvGap`, `|MU[i, j] / 2^P| ≤ 502 / 1000`. -/
theorem fp_mu_abs_le_gap {k lo hi : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {P : Nat} {C_gap alpha : ℚ} (inv : FPCholeskyInvGap B MU D lo C_gap hi P alpha)
    {i j : Nat} (hi_lt : i < hi) (hj : j < i) :
    |(MU i j : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
  have hik := inv.hi
  have hmu := inv.hmu i j hi_lt hj
  have herr := inv.hMU_err i j hi_lt hj
  have hB : (163 / 50 : ℚ) ^ j ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hgf := gapFac_le (lo := lo) (a := j) inv.hC_ge
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have h4 : gapFac lo j C_gap * 152 * ((163 / 50 : ℚ) ^ j / (2 : ℚ) ^ P) ≤ 4 / 1000000 := by
    rw [mul_div_assoc', div_le_div_iff₀ h2P_pos (by norm_num)]
    have hmul := mul_le_mul hgf hB (by positivity) (by linarith [inv.hC_ge])
    have h1 : gapFac lo j C_gap * 152 * (163 / 50 : ℚ) ^ j = 152 * (gapFac lo j C_gap * (163 / 50 : ℚ) ^ j) := by ring
    linarith [inv.hP_big]
  have htri : |(MU i j : ℚ) / (2 : ℚ) ^ P| ≤
      |(MU i j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j (by omega) (by omega)| + |gsMuQ B i j (by omega) (by omega)| := by
    have := abs_add_le ((MU i j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j (by omega) (by omega)) (gsMuQ B i j (by omega) (by omega))
    simpa only [sub_add_cancel] using this
  linarith

/-- Gap-aware `fp_u_abs_of_in_tree` under `FPCholeskyInvGap`. -/
theorem fp_u_abs_of_in_tree_gap {k lo hi : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {P : Nat} {C_gap alpha : ℚ} (inv : FPCholeskyInvGap B MU D lo C_gap hi P alpha)
    {a q : Nat} (haq : a + q ≤ hi) {x : Nat → Int} {U : ℚ} (hU : 0 ≤ U)
    (htree : fpRho P MU D a q x < fpRem0 (D a))
    (hU_sq : ∀ r, r < q → ((fpRem0 (D a) : ℚ) + (D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (D (a + r) : ℚ) ≤ U ^ 2) :
    ∀ r, r < q → |(x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P| ≤ U := by
  intro r hr
  have hDr_pos := (fp_D_pos_gap inv (by omega : a + r < hi)).2
  have hDr_Q : (0 : ℚ) < (D (a + r) : ℚ) := by exact_mod_cast hDr_pos
  have h2P_Q : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hterm_le : fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) ≤ fpRho P MU D a q x := by
    unfold fpRho fpTailRho
    exact Finset.single_le_sum (fun j hj => fpTerm_nonneg (fp_D_pos_gap inv (by rw [Finset.mem_Ico] at hj; omega)).2)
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
    exact ((le_div_iff₀ hDr_Q).mpr h2.le).trans (hU_sq r hr)
  have habs_sq : |(x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P| ^ 2 ≤ U ^ 2 := by rwa [sq_abs]
  nlinarith [abs_nonneg ((x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P)]

/-- Gap-aware `fpRTop_div_D_le` on any block `[a, a+q)` not crossing `lo` (`a + q ≤ lo ∨ lo ≤ a`). -/
theorem fpRTop_div_D_le_gap {k lo hi : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {P : Nat} {C_gap alpha : ℚ} (inv : FPCholeskyInvGap B MU D lo C_gap hi P alpha)
    {a q r : Nat} (haq : a + q ≤ hi) (hrq : r < q) (hnc : a + q ≤ lo ∨ lo ≤ a)
    (hcush : ∑ j ∈ Finset.range q, fpDelta P (D (a + j)) ≤ (D a : ℝ) / 2000)
    (h1000 : (1001 / 1000 + 1 / 2000 + 1 / (D a : ℝ)) * ((1 + (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) /
      (1 - (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P)) ≤ 1002 / 1000) :
    fpRTop P D a q / (D (a + r) : ℝ) ≤ (1002 / 1000 : ℝ) * (alpha : ℝ) ^ r := by
  have hik := inv.hi
  have hDa_pos : (0 : ℝ) < (D a : ℝ) := by exact_mod_cast (fp_D_pos_gap inv (by omega)).2
  have hDr_pos : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast (fp_D_pos_gap inv (by omega)).2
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
  have heps_lt : (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P ≤ 1 / 1000000 := by
    have hQ : (C_gap * 100 * (163 / 50 : ℚ) ^ k * 1000000 : ℚ) ≤ (2 : ℚ) ^ P := by linarith [inv.hP_big]
    have hR : (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k * 1000000 ≤ (2 : ℝ) ^ P := by
      have h1 : (((C_gap * 100 * (163 / 50 : ℚ) ^ k * 1000000 : ℚ) : ℝ)) ≤ (((2 : ℚ) ^ P : ℚ) : ℝ) := by exact_mod_cast hQ
      simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h1
    rw [div_le_div_iff₀ h2P_pos (by norm_num)]; linarith
  have hC_nn : (0 : ℚ) ≤ C_gap := by linarith [inv.hC_ge]
  have hDa_err : (D a : ℝ) / (2 : ℝ) ^ P ≤ (1 + (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) * (gsSqQ B a (by omega) : ℝ) := by
    have hQ := (abs_le.mp (inv.hD_err a (by omega))).2
    have hB : (163 / 50 : ℚ) ^ a ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hgf := gapFac_le (lo := lo) (a := a) inv.hC_ge
    have hgs_nn : (0 : ℚ) ≤ gsSqQ B a (by omega) := (bStar_props B inv.hdet a (by omega)).2.1.le
    have h1 : (D a : ℚ) / (2 : ℚ) ^ P ≤ (1 + C_gap * 100 * (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P) * gsSqQ B a (by omega) := by
      have hdiv : gapFac lo a C_gap * 100 * ((163 / 50 : ℚ) ^ a / (2 : ℚ) ^ P) ≤ C_gap * 100 * (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by have := mul_le_mul hgf hB (by positivity) hC_nn; linarith) (by positivity)
      nlinarith
    have h1R : (((D a : ℚ) / (2 : ℚ) ^ P : ℚ) : ℝ) ≤
        (((1 + C_gap * 100 * (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P) * gsSqQ B a (by omega) : ℚ) : ℝ) := by exact_mod_cast h1
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_pow, Rat.cast_intCast, Rat.cast_ofNat] using h1R
  have hDr_err : (1 - (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) * (gsSqQ B (a + r) (by omega) : ℝ) ≤ (D (a + r) : ℝ) / (2 : ℝ) ^ P := by
    have hQ := (abs_le.mp (inv.hD_err (a + r) (by omega))).1
    have hB : (163 / 50 : ℚ) ^ (a + r) ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hgf := gapFac_le (lo := lo) (a := a + r) inv.hC_ge
    have hgs_nn : (0 : ℚ) ≤ gsSqQ B (a + r) (by omega) := (bStar_props B inv.hdet (a + r) (by omega)).2.1.le
    have h1 : (1 - C_gap * 100 * (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P) * gsSqQ B (a + r) (by omega) ≤ (D (a + r) : ℚ) / (2 : ℚ) ^ P := by
      have hdiv : gapFac lo (a + r) C_gap * 100 * ((163 / 50 : ℚ) ^ (a + r) / (2 : ℚ) ^ P) ≤ C_gap * 100 * (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by have := mul_le_mul hgf hB (by positivity) hC_nn; linarith) (by positivity)
      nlinarith
    have h1R : (((1 - C_gap * 100 * (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P) * gsSqQ B (a + r) (by omega) : ℚ) : ℝ) ≤
        (((D (a + r) : ℚ) / (2 : ℚ) ^ P : ℚ) : ℝ) := by exact_mod_cast h1
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_pow, Rat.cast_intCast, Rat.cast_ofNat] using h1R
  have hratio : (gsSqQ B a (by omega) : ℝ) ≤ (alpha : ℝ) ^ r * (gsSqQ B (a + r) (by omega) : ℝ) := by
    have hnc_r : a + r < lo ∨ lo ≤ a := by rcases hnc with h1 | h2; exact Or.inl (by omega); exact Or.inr h2
    have hQ := fp_gsSqQ_ratio_no_cross inv (l := a) (j := a + r) (by omega) (by omega) hnc_r
    rw [Nat.add_sub_cancel_left] at hQ; exact_mod_cast hQ
  have h1m_pos : (0 : ℝ) < 1 - (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P := by linarith
  have hC_posR : (0 : ℝ) ≤ (C_gap : ℝ) := by exact_mod_cast hC_nn
  have hDa_div_Dr : (D a : ℝ) / (D (a + r) : ℝ) ≤
      ((1 + (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) /
        (1 - (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P)) * (alpha : ℝ) ^ r := by
    have hDa_le : (D a : ℝ) ≤ (1 + (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) * (gsSqQ B a (by omega) : ℝ) * (2 : ℝ) ^ P :=
      (div_le_iff₀ h2P_pos).mp hDa_err
    have hDr_ge : (1 - (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) * (gsSqQ B (a + r) (by omega) : ℝ) * (2 : ℝ) ^ P ≤ (D (a + r) : ℝ) :=
      (le_div_iff₀ h2P_pos).mp hDr_err
    rw [div_le_iff₀ hDr_pos]
    have h1 : (D a : ℝ) ≤ (1 + (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) *
        ((alpha : ℝ) ^ r * (gsSqQ B (a + r) (by omega) : ℝ)) * (2 : ℝ) ^ P := by
      have : (0 : ℝ) ≤ (1 + (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) * (2 : ℝ) ^ P := by positivity
      nlinarith
    have h2 : (1 + (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) *
        ((alpha : ℝ) ^ r * (gsSqQ B (a + r) (by omega) : ℝ)) * (2 : ℝ) ^ P =
        ((1 + (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) /
          (1 - (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P)) * (alpha : ℝ) ^ r *
          ((1 - (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) * (gsSqQ B (a + r) (by omega) : ℝ) * (2 : ℝ) ^ P) := by
      have hsub_ne : (2 : ℝ) ^ P - (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k ≠ 0 := by
        have hlt : (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k < (2 : ℝ) ^ P := by
          have := (div_le_iff₀ h2P_pos).mp heps_lt; linarith
        linarith
      field_simp [h1m_pos.ne', hsub_ne]
    have hcoeff_nn : 0 ≤ ((1 + (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) /
        (1 - (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P)) * (alpha : ℝ) ^ r := by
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
          (((1 + (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) /
            (1 - (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P)) * (alpha : ℝ) ^ r) :=
        mul_le_mul_of_nonneg_left hDa_div_Dr hc_pos
    _ = ((1001 / 1000 + 1 / 2000 + 1 / (D a : ℝ)) *
          ((1 + (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P) /
            (1 - (C_gap : ℝ) * 100 * (163 / 50 : ℝ) ^ k / (2 : ℝ) ^ P))) * (alpha : ℝ) ^ r := by ring
    _ ≤ (1002 / 1000 : ℝ) * (alpha : ℝ) ^ r := mul_le_mul_of_nonneg_right h1000 halpha_nn

/-- Gap-aware `fp_rho_approx_of_bounds` under `FPCholeskyInvGap`. -/
theorem fp_rho_approx_of_bounds_gap {k lo hi : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {P : Nat} {C_gap alpha M_sq : ℚ}
    (inv : FPCholeskyInvGap B MU D lo C_gap hi P alpha)
    (hgs_le : ∀ r (hr : r < hi), gsSqQ B r (lt_of_lt_of_le hr inv.hi) ≤ M_sq)
    {a q : Nat} (haq : a + q ≤ hi) {x : Nat → Int} {U X_sum : ℚ}
    (hU : 0 ≤ U) (hX : 0 ≤ X_sum) (hM : 0 ≤ M_sq)
    (hsumX : ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ X_sum)
    (hu_fp : ∀ r, r < q → |(x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ P| ≤ U) :
    let eps8 : ℚ := C_gap * 100 * (163 / 50 : ℚ) ^ k / (2 : ℚ) ^ P
    let du : ℚ := 2 * X_sum * eps8
    |(fpRho P MU D a q x : ℚ) / (2 : ℚ) ^ P - fpProjQForm B a q (haq.trans inv.hi) x| ≤
      (q : ℚ) * (((2 * U + du) * du + U ^ 2 * eps8 + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P) := by
  intro eps8 du
  have hik := inv.hi
  have haqk : a + q ≤ k := haq.trans hik
  have h2P_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hC_nn : 0 ≤ C_gap := by linarith [inv.hC_ge]
  have heps_nn : 0 ≤ eps8 := by dsimp only [eps8]; positivity
  have heps_le : eps8 ≤ 1 / 1000000 := by
    dsimp only [eps8]; rw [div_le_div_iff₀ h2P_pos (by norm_num)]; linarith [inv.hP_big]
  have hdu_nn : 0 ≤ du := by dsimp only [du]; positivity
  have hrho_eq : (fpRho P MU D a q x : ℚ) / (2 : ℚ) ^ P - fpProjQForm B a q haqk x =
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
          ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| * (2 * eps8) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
        rw [Finset.mem_Ico] at ht; simp only [ht.2, dite_true, abs_mul]
        have hmu_e := inv.hMU_err (a + t) (a + r) (by omega) (by omega)
        have hB : (163 / 50 : ℚ) ^ (a + r) ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have hgf := gapFac_le (lo := lo) (a := a + r) inv.hC_ge
        have he_le : gapFac lo (a + r) C_gap * 152 * ((163 / 50 : ℚ) ^ (a + r) / (2 : ℚ) ^ P) ≤ 2 * eps8 := by
          dsimp only [eps8]; rw [mul_div_assoc', ← mul_div_assoc]
          have hmul : gapFac lo (a + r) C_gap * (163 / 50 : ℚ) ^ (a + r) ≤ C_gap * (163 / 50 : ℚ) ^ k :=
            mul_le_mul hgf hB (by positivity) hC_nn
          have hnn : (0 : ℚ) ≤ C_gap * (163 / 50 : ℚ) ^ k := by positivity
          have hnum : gapFac lo (a + r) C_gap * 152 * (163 / 50 : ℚ) ^ (a + r) ≤ 2 * (C_gap * 100 * (163 / 50 : ℚ) ^ k) := by
            linarith [show gapFac lo (a + r) C_gap * 152 * (163 / 50 : ℚ) ^ (a + r) =
                152 * (gapFac lo (a + r) C_gap * (163 / 50 : ℚ) ^ (a + r)) by ring,
              show 2 * (C_gap * 100 * (163 / 50 : ℚ) ^ k) = 200 * (C_gap * (163 / 50 : ℚ) ^ k) by ring]
          exact div_le_div_of_nonneg_right hnum h2P_pos.le
        exact mul_le_mul_of_nonneg_left (hmu_e.trans he_le) (abs_nonneg _)
      rw [← Finset.sum_mul] at h1
      have hsub : ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| ≤ ∑ t ∈ Finset.range q, |(x t : ℚ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2) (fun _ _ _ => abs_nonneg _)
      calc _ ≤ (∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)|) * (2 * eps8) := h1
        _ ≤ X_sum * (2 * eps8) := mul_le_mul_of_nonneg_right (hsub.trans hsumX) (by positivity)
        _ = du := by dsimp only [du]; ring
    have husq_bound : |u_fp ^ 2 - u_ex ^ 2| ≤ (2 * U + du) * du := by
      have hfac : u_fp ^ 2 - u_ex ^ 2 = (u_fp - u_ex) * (u_fp + u_ex) := by ring
      rw [hfac, abs_mul]
      have hsum_le : |u_fp + u_ex| ≤ 2 * U + du := by
        have h1 : u_fp + u_ex = 2 * u_fp - (u_fp - u_ex) := by ring
        rw [h1]
        calc |2 * u_fp - (u_fp - u_ex)| ≤ |2 * u_fp| + |u_fp - u_ex| := abs_sub _ _
          _ = 2 * |u_fp| + |u_fp - u_ex| := by rw [abs_mul, abs_of_pos (by norm_num)]
          _ ≤ 2 * U + du := by linarith
      calc |u_fp - u_ex| * |u_fp + u_ex| ≤ du * (2 * U + du) := mul_le_mul hdu_bound hsum_le (abs_nonneg _) hdu_nn
        _ = (2 * U + du) * du := by ring
    have hDr_pos := (fp_D_pos_gap inv (by omega : a + r < hi)).2
    have htb := fpTerm_div_bounds (P := P) (sj := fpSj MU a r q x) (xr := x r) hDr_pos
    have hgs_pos : 0 < gsSqQ B (a + r) (by omega) := (bStar_props B inv.hdet (a + r) (by omega)).2.1
    have hgs_M : gsSqQ B (a + r) (by omega) ≤ M_sq := hgs_le (a + r) (by omega)
    have hD_err : |(D (a + r) : ℚ) / (2 : ℚ) ^ P - gsSqQ B (a + r) (by omega)| ≤ eps8 * gsSqQ B (a + r) (by omega) := by
      have h1 := inv.hD_err (a + r) (by omega)
      have hB : (163 / 50 : ℚ) ^ (a + r) ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have hgf := gapFac_le (lo := lo) (a := a + r) inv.hC_ge
      have hdiv : gapFac lo (a + r) C_gap * 100 * ((163 / 50 : ℚ) ^ (a + r) / (2 : ℚ) ^ P) ≤ eps8 := by
        dsimp only [eps8]; rw [mul_div_assoc']
        have hmul : gapFac lo (a + r) C_gap * (163 / 50 : ℚ) ^ (a + r) ≤ C_gap * (163 / 50 : ℚ) ^ k :=
          mul_le_mul hgf hB (by positivity) hC_nn
        have hnum : gapFac lo (a + r) C_gap * 100 * (163 / 50 : ℚ) ^ (a + r) ≤ C_gap * 100 * (163 / 50 : ℚ) ^ k := by
          linarith [show gapFac lo (a + r) C_gap * 100 * (163 / 50 : ℚ) ^ (a + r) =
              100 * (gapFac lo (a + r) C_gap * (163 / 50 : ℚ) ^ (a + r)) by ring,
            show C_gap * 100 * (163 / 50 : ℚ) ^ k = 100 * (C_gap * (163 / 50 : ℚ) ^ k) by ring]
        exact div_le_div_of_nonneg_right hnum h2P_pos.le
      exact h1.trans (mul_le_mul_of_nonneg_right hdiv hgs_pos.le)
    have hD_le_2M : (D (a + r) : ℚ) / (2 : ℚ) ^ P ≤ 2 * M_sq := by have := (abs_le.mp hD_err).2; nlinarith
    have h1_abs : |(fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
        u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P)| ≤ (2 * M_sq + 1) / (2 : ℚ) ^ P := by
      rw [abs_le]
      have hdiv : ((D (a + r) : ℚ) / (2 : ℚ) ^ P + 1) / (2 : ℚ) ^ P ≤ (2 * M_sq + 1) / (2 : ℚ) ^ P :=
        div_le_div_of_nonneg_right (by linarith) h2P_pos.le
      constructor <;> linarith [htb.1, htb.2]
    have h2_abs : |u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P) - u_fp ^ 2 * gsSqQ B (a + r) (by omega)| ≤ U ^ 2 * eps8 * M_sq := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg u_fp)]
      have hufp_sq : u_fp ^ 2 ≤ U ^ 2 := by rw [← sq_abs u_fp]; exact pow_le_pow_left₀ (abs_nonneg _) hufp_le 2
      calc u_fp ^ 2 * |(D (a + r) : ℚ) / (2 : ℚ) ^ P - gsSqQ B (a + r) (by omega)|
          ≤ U ^ 2 * (eps8 * gsSqQ B (a + r) (by omega)) := mul_le_mul hufp_sq hD_err (abs_nonneg _) (sq_nonneg U)
        _ ≤ U ^ 2 * (eps8 * M_sq) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgs_M heps_nn) (sq_nonneg U)
        _ = U ^ 2 * eps8 * M_sq := by ring
    have h3_abs : |u_fp ^ 2 * gsSqQ B (a + r) (by omega) - gsSqQ B (a + r) (by omega) * u_ex ^ 2| ≤ (2 * U + du) * du * M_sq := by
      rw [show u_fp ^ 2 * gsSqQ B (a + r) (by omega) - gsSqQ B (a + r) (by omega) * u_ex ^ 2 =
          (u_fp ^ 2 - u_ex ^ 2) * gsSqQ B (a + r) (by omega) by ring, abs_mul, abs_of_nonneg hgs_pos.le]
      exact mul_le_mul husq_bound hgs_M hgs_pos.le (by positivity)
    have htri : |(fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P - gsSqQ B (a + r) (by omega) * u_ex ^ 2| ≤
        (2 * M_sq + 1) / (2 : ℚ) ^ P + U ^ 2 * eps8 * M_sq + (2 * U + du) * du * M_sq := by
      have hid : (fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P - gsSqQ B (a + r) (by omega) * u_ex ^ 2 =
          ((fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P - u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P)) +
          ((u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P) - u_fp ^ 2 * gsSqQ B (a + r) (by omega)) +
           (u_fp ^ 2 * gsSqQ B (a + r) (by omega) - gsSqQ B (a + r) (by omega) * u_ex ^ 2)) := by ring
      rw [hid]
      have h12 := abs_add_le
        ((fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P - u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P))
        ((u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P) - u_fp ^ 2 * gsSqQ B (a + r) (by omega)) +
         (u_fp ^ 2 * gsSqQ B (a + r) (by omega) - gsSqQ B (a + r) (by omega) * u_ex ^ 2))
      have h23 := abs_add_le
        (u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ P) - u_fp ^ 2 * gsSqQ B (a + r) (by omega))
        (u_fp ^ 2 * gsSqQ B (a + r) (by omega) - gsSqQ B (a + r) (by omega) * u_ex ^ 2)
      linarith
    have hring : (2 * M_sq + 1) / (2 : ℚ) ^ P + U ^ 2 * eps8 * M_sq + (2 * U + du) * du * M_sq =
        ((2 * U + du) * du + U ^ 2 * eps8 + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P := by ring
    exact htri.trans_eq hring
  calc _ ≤ ∑ r ∈ Finset.range q,
        |(fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ P -
          if hr : r < q then
            gsSqQ B (a + r) (by omega) *
              ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
                if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2
          else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range q, (((2 * U + du) * du + U ^ 2 * eps8 + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P) :=
        Finset.sum_le_sum hterm_err
    _ = (q : ℚ) * (((2 * U + du) * du + U ^ 2 * eps8 + 2 / (2 : ℚ) ^ P) * M_sq + 1 / (2 : ℚ) ^ P) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end HermiteSVP.Gen
