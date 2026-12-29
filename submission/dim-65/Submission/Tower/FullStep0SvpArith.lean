import Submission.Tower.FullStep0Svp

/-!
# Step 0 `FPEnumArithOk`, Primal/Dual `x`-Bounds & Post-LLL Row-Norm Bound (`FullStep0SvpArith`)

Reusable arithmetic certificates completing `FullStep0Svp.lean` for Step 0 SVP calls
(`2 ≤ q ≤ 28`, `a + q ≤ k ≤ 65`, `G_hi ∈ [1, 2^50]`, `gsSqQ ≤ 65 * 2^66`):
1. **`step0_mu_le_502_1000`** — tight `|MU(a+i, a+j)| ≤ (502/1000) * 2^384` from `FPCholeskyInvGen`.
2. **`step0_dualLInv_le_503`** — exact `|fpDualLInv 384 MU a i j| ≤ (503/1000) * (1503/1000)^(i-j-1) * 2^384`.
3. **`step0_fpEnumArithOk_of_bounds`** — unified `FPEnumArithOk MU D a q aBound` for BOTH primal & dual
   (`10 * (5/2)^27 < 2^40`, `|fpSj64| < 2^105 ≪ 2^125`, `|fpLo|, |fpHi| < 2^41 ≪ 2^62`).
4. **`step0_rowSq_le_77_of_lll`** — `rowSqQ B r ≤ 2^77` (`rowMax ≤ 2^39`) for any size-reduced row.
5. **`step0_dual_x_bound`** — Cauchy-Schwarz `|x_t| ≤ 11` (`q ≤ 16`, `Bu = 4`) / `≤ 64` (`q ≤ 28`, `Bu = 7`).
6. **`step0_primal_x_bound`** — `|x_t| ≤ 2^13` (`q ≤ 16`) / `≤ 2^21` (`q ≤ 28`) & `primalPhi ≤ 2^64`.

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP
open Submission.Step0

-- =====================================================================
-- Section 1: Tight `|MU| ≤ 502/1000` & `|fpDualLInv|` Recurrence
-- =====================================================================

/-- Tight `|MU|` bound from `FPCholeskyInvGen`: `|MU (a+i) (a+j)| ≤ (502/1000) * 2^384`. -/
theorem step0_mu_le_502_1000 {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ}
    (haq : a + q ≤ k)
    (hchol : FPCholeskyInvGen B MU D (a + q) 384 0 (136 / 100) G) :
    ∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (502 / 1000 : ℝ) * (2 : ℝ) ^ 384 := by
  intro i hi j hj
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  have hsm : 4 * (G (a + j) * (8 : ℚ) ^ (a + j) / (2 : ℚ) ^ 384) ≤ 1 / 1000 := by
    rw [mul_div_assoc', div_le_iff₀ hP_pos]
    have hmul : G (a + j) * (8 : ℚ) ^ (a + j) ≤ G k * (8 : ℚ) ^ k :=
      mul_le_mul (hchol.hG_mono (a + j) k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega))
        (by positivity) (by linarith only [hchol.hG_ge1 k])
    have hnn : 0 ≤ G (a + j) * (8 : ℚ) ^ (a + j) :=
      mul_nonneg (by linarith only [hchol.hG_ge1 (a + j)]) (by positivity)
    calc 4 * (G (a + j) * (8 : ℚ) ^ (a + j))
        ≤ 10 * (G k * (8 : ℚ) ^ k) := mul_le_mul (by norm_num) hmul hnn (by norm_num)
      _ = (1 / 1000 : ℚ) * (G k * (8 : ℚ) ^ k * 10000) := by ring
      _ ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ 384 := mul_le_mul_of_nonneg_left hchol.hG_big (by norm_num)
  have hmu := hchol.hmu (a + i) (a + j) (by omega) (by omega)
  have herr := hchol.hMU_err (a + i) (a + j) (by omega) (by omega)
  have htri : |(MU (a + i) (a + j) : ℚ) / (2 : ℚ) ^ 384| ≤
      |(MU (a + i) (a + j) : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B (a + i) (a + j) (by omega) (by omega)| +
      |gsMuQ B (a + i) (a + j) (by omega) (by omega)| := by
    have h := abs_add_le
      ((MU (a + i) (a + j) : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B (a + i) (a + j) (by omega) (by omega))
      (gsMuQ B (a + i) (a + j) (by omega) (by omega))
    rwa [sub_add_cancel] at h
  have hQ : |(MU (a + i) (a + j) : ℚ)| ≤ (502 / 1000 : ℚ) * (2 : ℚ) ^ 384 := by
    rw [abs_div, abs_of_pos hP_pos] at htri
    have h1 : |(MU (a + i) (a + j) : ℚ)| / (2 : ℚ) ^ 384 ≤ 502 / 1000 := by
      linarith only [htri, herr, hsm, hmu]
    exact (div_le_iff₀ hP_pos).mp h1
  have hR := (Rat.cast_le (K := ℝ)).mpr hQ
  simpa only [Rat.cast_abs, Rat.cast_intCast, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using hR

private theorem geom_503 (d : Nat) :
    (503 / 1000 : ℝ) + ∑ s ∈ Finset.range d, (503 / 1000 : ℝ) * ((503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s) =
      (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ d := by
  induction d with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, mul_one]
  | succ d ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring

/-- Tight bound on `|fpDualLInv 384 MU a i j|` under `|MU| ≤ (502/1000) * 2^384` (`q ≤ 28`):
`|fpDualLInv 384 MU a i j| ≤ (503/1000) * (1503/1000)^(i - j - 1) * 2^384`. -/
theorem step0_dualLInv_le_503 {q a : Nat} {MU : Nat → Nat → Int} (hq28 : q ≤ 28)
    (hmu : ∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (502 / 1000 : ℝ) * (2 : ℝ) ^ 384) :
    ∀ i < q, ∀ j < i,
      (|fpDualLInv 384 MU a i j| : ℝ) ≤
        (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (i - j - 1) * (2 : ℝ) ^ 384 := by
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hP2_pos : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
  have hbase : ∀ d, ∀ i < q, ∀ j < i, i - j - 1 = d →
      (|fpDualLInv 384 MU a i j| : ℝ) ≤
        (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ d * (2 : ℝ) ^ 384 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hi j hj hdiff
      have hrec : fpDualLInv 384 MU a i j =
          -(MU (a + i) (a + j) +
            ∑ t ∈ Finset.Ico (j + 1) i, (fpDualLInv 384 MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ 384) := by
        conv_lhs => rw [fpDualLInv]
        rw [dite_eq_left hj]
        congr 2
        exact Finset.sum_attach (Finset.Ico (j + 1) i) fun t => (fpDualLInv 384 MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ 384
      rw [hrec, Int.cast_neg, abs_neg]
      let term : Nat → Int := fun t => (fpDualLInv 384 MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ 384
      have hterm_le : ∀ t ∈ Finset.Ico (j + 1) i, (|term t| : ℝ) ≤
          (503 / 1000 : ℝ) * ((503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (i - t - 1)) * (2 : ℝ) ^ 384 := by
        intro t ht
        have ⟨hjt, hti⟩ := Finset.mem_Ico.mp ht
        have hLt := ih (i - t - 1) (by omega) i hi t hti rfl
        have hMt := hmu t (by omega) j (by omega)
        have hdiv := Int.mul_ediv_add_emod (fpDualLInv 384 MU a i t * MU (a + t) (a + j)) ((2 : Int) ^ 384)
        have hr0 := Int.emod_nonneg (fpDualLInv 384 MU a i t * MU (a + t) (a + j)) hP2_pos.ne'
        have hr1 := Int.emod_lt_of_pos (fpDualLInv 384 MU a i t * MU (a + t) (a + j)) hP2_pos
        have hcast : ((fpDualLInv 384 MU a i t * MU (a + t) (a + j) : Int) : ℝ) =
            (term t : ℝ) * (2 : ℝ) ^ 384 +
            (((fpDualLInv 384 MU a i t * MU (a + t) (a + j)) % (2 : Int) ^ 384 : Int) : ℝ) := by
          dsimp only [term]
          have h' : fpDualLInv 384 MU a i t * MU (a + t) (a + j) =
              (fpDualLInv 384 MU a i t * MU (a + t) (a + j)) / (2 : Int) ^ 384 * (2 : Int) ^ 384 +
              (fpDualLInv 384 MU a i t * MU (a + t) (a + j)) % (2 : Int) ^ 384 := by
            rw [mul_comm _ ((2 : Int) ^ 384)]; exact hdiv.symm
          have hR := congrArg (fun z : Int => (z : ℝ)) h'
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hR
        have hpow_ge1 : (1 : ℝ) ≤ (1503 / 1000 : ℝ) ^ (i - t - 1) := one_le_pow₀ (by norm_num)
        have hslack : (502 / 1000 : ℝ) * (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (i - t - 1) * (2 : ℝ) ^ 384 + 1 ≤
            (503 / 1000 : ℝ) * ((503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (i - t - 1)) * (2 : ℝ) ^ 384 := by
          have h1 : (1 : ℝ) ≤ (1 / 1000 : ℝ) * (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (i - t - 1) * (2 : ℝ) ^ 384 := by
            have h2 : (2000 : ℝ) ≤ (2 : ℝ) ^ 384 :=
              (by norm_num : (2000 : ℝ) ≤ (2 : ℝ) ^ 11).trans (pow_le_pow_right₀ (by norm_num) (by decide))
            calc (1 : ℝ) = (1 / 1000 : ℝ) * (500 / 1000 : ℝ) * 1 * 2000 := by norm_num
              _ ≤ (1 / 1000 : ℝ) * (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (i - t - 1) * (2 : ℝ) ^ 384 := by
                  refine mul_le_mul ?_ h2 (by norm_num) (by positivity)
                  exact mul_le_mul (by norm_num) hpow_ge1 (by norm_num) (by positivity)
          linarith only [h1]
        have hprod : (|fpDualLInv 384 MU a i t| : ℝ) * (|MU (a + t) (a + j)| : ℝ) ≤
            (502 / 1000 : ℝ) * (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (i - t - 1) * (2 : ℝ) ^ 384 * (2 : ℝ) ^ 384 := by
          calc _ ≤ ((503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (i - t - 1) * (2 : ℝ) ^ 384) *
                    ((502 / 1000 : ℝ) * (2 : ℝ) ^ 384) := mul_le_mul hLt hMt (abs_nonneg _) (by positivity)
            _ = _ := by ring
        have habs : |((fpDualLInv 384 MU a i t * MU (a + t) (a + j) : Int) : ℝ)| =
            (|fpDualLInv 384 MU a i t| : ℝ) * (|MU (a + t) (a + j)| : ℝ) := by
          rw [Int.cast_mul, abs_mul]
        have hr0R : (0 : ℝ) ≤ (((fpDualLInv 384 MU a i t * MU (a + t) (a + j)) % (2 : Int) ^ 384 : Int) : ℝ) := by
          exact_mod_cast hr0
        have hr1R : (((fpDualLInv 384 MU a i t * MU (a + t) (a + j)) % (2 : Int) ^ 384 : Int) : ℝ) < (2 : ℝ) ^ 384 := by
          have : (((fpDualLInv 384 MU a i t * MU (a + t) (a + j)) % (2 : Int) ^ 384 : Int) : ℝ) <
              (((2 : Int) ^ 384 : Int) : ℝ) := by exact_mod_cast hr1
          simpa only [Int.cast_pow, Int.cast_ofNat] using this
        rw [abs_le]; constructor
        · have hlb := (abs_le.mp (le_of_eq habs)).1
          have h1 : -((502 / 1000 : ℝ) * (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (i - t - 1) * (2 : ℝ) ^ 384 + 1) *
              (2 : ℝ) ^ 384 ≤ (term t : ℝ) * (2 : ℝ) ^ 384 := by
            linarith only [hcast, hr1R, hlb, hprod]
          have h2 := le_of_mul_le_mul_right h1 hP_pos
          exact (neg_le_neg hslack).trans h2
        · have hub := (abs_le.mp (le_of_eq habs)).2
          have h1 : (term t : ℝ) * (2 : ℝ) ^ 384 ≤
              (502 / 1000 : ℝ) * (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (i - t - 1) * (2 : ℝ) ^ 384 * (2 : ℝ) ^ 384 := by
            linarith only [hcast, hr0R, hub, hprod]
          exact (le_of_mul_le_mul_right h1 hP_pos).trans ((le_add_of_nonneg_right zero_le_one).trans hslack)
      have hsum_eq : ∑ t ∈ Finset.Ico (j + 1) i,
            (503 / 1000 : ℝ) * ((503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (i - t - 1)) * (2 : ℝ) ^ 384 =
          (∑ s ∈ Finset.range d, (503 / 1000 : ℝ) * ((503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s)) * (2 : ℝ) ^ 384 := by
        rw [Finset.sum_mul]
        refine Finset.sum_bij (fun t _ => i - t - 1)
          (fun t ht => by have := Finset.mem_Ico.mp ht; exact Finset.mem_range.mpr (by omega))
          (fun t1 ht1 t2 ht2 h => by have := Finset.mem_Ico.mp ht1; have := Finset.mem_Ico.mp ht2; omega)
          (fun s hs => ⟨i - 1 - s, Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hs; omega,
            by have := Finset.mem_range.mp hs; omega⟩, by have := Finset.mem_range.mp hs; omega⟩)
          (fun _ _ => rfl)
      have htri : |((MU (a + i) (a + j) + ∑ t ∈ Finset.Ico (j + 1) i, term t : Int) : ℝ)| ≤
          (|MU (a + i) (a + j)| : ℝ) + ∑ t ∈ Finset.Ico (j + 1) i, (|term t| : ℝ) := by
        have h1 : |MU (a + i) (a + j) + ∑ t ∈ Finset.Ico (j + 1) i, term t| ≤
            |MU (a + i) (a + j)| + ∑ t ∈ Finset.Ico (j + 1) i, |term t| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
        have hR : ((|MU (a + i) (a + j) + ∑ t ∈ Finset.Ico (j + 1) i, term t| : Int) : ℝ) ≤
            ((|MU (a + i) (a + j)| + ∑ t ∈ Finset.Ico (j + 1) i, |term t| : Int) : ℝ) := by exact_mod_cast h1
        simpa only [Int.cast_add, Int.cast_sum, Int.cast_abs] using hR
      have hM0 : (|MU (a + i) (a + j)| : ℝ) ≤ (503 / 1000 : ℝ) * (2 : ℝ) ^ 384 :=
        (hmu i hi j hj).trans (mul_le_mul_of_nonneg_right (by norm_num) hP_pos.le)
      have hgs := geom_503 d
      calc |((MU (a + i) (a + j) + ∑ t ∈ Finset.Ico (j + 1) i, term t : Int) : ℝ)|
          ≤ (503 / 1000 : ℝ) * (2 : ℝ) ^ 384 +
              (∑ s ∈ Finset.range d, (503 / 1000 : ℝ) * ((503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s)) * (2 : ℝ) ^ 384 := by
            exact htri.trans (add_le_add hM0 ((Finset.sum_le_sum hterm_le).trans_eq hsum_eq))
        _ = ((503 / 1000 : ℝ) + ∑ s ∈ Finset.range d, (503 / 1000 : ℝ) * ((503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s)) *
              (2 : ℝ) ^ 384 := by ring
        _ = (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ d * (2 : ℝ) ^ 384 := by rw [hgs]
  exact fun i hi j hj => hbase (i - j - 1) i hi j hj rfl

-- =====================================================================
-- Section 2: Unified `FPEnumArithOk` Certificate (`2 ≤ q ≤ 28`)
-- =====================================================================

private theorem fsa_tail_geom (m : Nat) :
    (∑ s ∈ Finset.range m, (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s / (5 / 2 : ℝ) ^ (s + 1)) ≤ 503 / 997 := by
  have h1 : ∀ m, (∑ s ∈ Finset.range m, (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s / (5 / 2 : ℝ) ^ (s + 1)) =
      (503 / 997 : ℝ) * (1 - (1503 / 2500 : ℝ) ^ m) := by
    intro m; induction m with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, sub_self, mul_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hterm : (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ m / (5 / 2 : ℝ) ^ (m + 1) =
          (503 / 2500 : ℝ) * (1503 / 2500 : ℝ) ^ m := by
        have h1 : (1503 / 1000 : ℝ) ^ m / (5 / 2 : ℝ) ^ m = (1503 / 2500 : ℝ) ^ m := by
          rw [← div_pow]; congr 1; norm_num
        rw [pow_succ, ← div_div, show (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ m / (5 / 2 : ℝ) ^ m =
          (503 / 1000 : ℝ) * ((1503 / 1000 : ℝ) ^ m / (5 / 2 : ℝ) ^ m) by ring, h1]; ring
      rw [hterm, pow_succ]; ring
  rw [h1 m]
  have hnn : (0 : ℝ) ≤ (1503 / 2500 : ℝ) ^ m := by positivity
  linarith only [hnn]

private theorem fsa_10_pow_5_2_27 : (10 : ℝ) * (5 / 2 : ℝ) ^ 27 < (2 : ℝ) ^ 40 := by
  have hnat : 10 * 5 ^ 27 < 2 ^ 67 := by decide
  have hR : (10 : ℝ) * (5 : ℝ) ^ 27 < (2 : ℝ) ^ 67 := by exact_mod_cast hnat
  rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 27)]
  calc (10 : ℝ) * (5 : ℝ) ^ 27 < (2 : ℝ) ^ 67 := hR
    _ = (2 : ℝ) ^ 40 * (2 : ℝ) ^ 27 := by rw [← pow_add]

private theorem fsa_fpTerm_nonneg {D_r sj xr : Int} (hDr : 0 ≤ D_r) : 0 ≤ fpTerm 384 D_r sj xr := by
  unfold fpTerm
  have hP : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
  have hu2 : 0 ≤ ((sj + xr * (2 : Int) ^ 384) * (sj + xr * (2 : Int) ^ 384)) / (2 : Int) ^ 384 :=
    Int.ediv_nonneg (mul_self_nonneg _) hP.le
  exact Int.ediv_nonneg (mul_nonneg hu2 hDr) hP.le

private theorem fsa_u_abs_le_10 {D_r rem sj xr : Int}
    (hDr : (2 : ℝ) ^ 300 ≤ (D_r : ℝ)) (hrem_lt : (rem : ℝ) ≤ 83 * (D_r : ℝ))
    (hterm : fpTerm 384 D_r sj xr ≤ rem) :
    |(sj : ℝ) / (2 : ℝ) ^ 384 + (xr : ℝ)| ≤ 10 := by
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hP2_pos : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
  have hDr_pos : (0 : ℝ) < (D_r : ℝ) := lt_of_lt_of_le (by positivity) hDr
  set u : Int := sj + xr * (2 : Int) ^ 384
  set u2 : Int := (u * u) / (2 : Int) ^ 384
  have h1 : (u2 : ℝ) * (D_r : ℝ) / (2 : ℝ) ^ 384 ≤ (rem : ℝ) + 1 := by
    have hdiv := Int.mul_ediv_add_emod (u2 * D_r) ((2 : Int) ^ 384)
    have hr := Int.emod_lt_of_pos (u2 * D_r) hP2_pos
    have ht : (fpTerm 384 D_r sj xr : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hterm
    have hcast : (u2 : ℝ) * (D_r : ℝ) = (fpTerm 384 D_r sj xr : ℝ) * (2 : ℝ) ^ 384 +
        (((u2 * D_r) % (2 : Int) ^ 384 : Int) : ℝ) := by
      unfold fpTerm
      have h' : u2 * D_r = (u2 * D_r) / (2 : Int) ^ 384 * (2 : Int) ^ 384 + (u2 * D_r) % (2 : Int) ^ 384 := by
        rw [mul_comm _ ((2 : Int) ^ 384)]; exact hdiv.symm
      have hR := congrArg (fun z : Int => (z : ℝ)) h'
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat] using hR
    have hrR : (((u2 * D_r) % (2 : Int) ^ 384 : Int) : ℝ) < (2 : ℝ) ^ 384 := by
      have : (((u2 * D_r) % (2 : Int) ^ 384 : Int) : ℝ) < (((2 : Int) ^ 384 : Int) : ℝ) := by exact_mod_cast hr
      simpa only [Int.cast_pow, Int.cast_ofNat] using this
    rw [div_le_iff₀ hP_pos]; linarith only [hcast, hrR, mul_le_mul_of_nonneg_right ht hP_pos.le]
  have h2 : ((u : ℝ) / (2 : ℝ) ^ 384) ^ 2 ≤ 100 := by
    have hdiv := Int.mul_ediv_add_emod (u * u) ((2 : Int) ^ 384)
    have hr := Int.emod_lt_of_pos (u * u) hP2_pos
    have hcast : (u : ℝ) * (u : ℝ) = (u2 : ℝ) * (2 : ℝ) ^ 384 +
        (((u * u) % (2 : Int) ^ 384 : Int) : ℝ) := by
      have h' : u * u = u2 * (2 : Int) ^ 384 + (u * u) % (2 : Int) ^ 384 := by
        dsimp only [u2]; rw [mul_comm _ ((2 : Int) ^ 384)]; exact hdiv.symm
      have hR := congrArg (fun z : Int => (z : ℝ)) h'
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat] using hR
    have hrR : (((u * u) % (2 : Int) ^ 384 : Int) : ℝ) < (2 : ℝ) ^ 384 := by
      have : (((u * u) % (2 : Int) ^ 384 : Int) : ℝ) < (((2 : Int) ^ 384 : Int) : ℝ) := by exact_mod_cast hr
      simpa only [Int.cast_pow, Int.cast_ofNat] using this
    have hu2_le : (u2 : ℝ) ≤ 84 * (2 : ℝ) ^ 384 := by
      have h1' : (u2 : ℝ) * (D_r : ℝ) ≤ (83 * (D_r : ℝ) + 1) * (2 : ℝ) ^ 384 := by
        have hle := (div_le_iff₀ hP_pos).mp h1
        have hr' := mul_le_mul_of_nonneg_right hrem_lt hP_pos.le
        have hadd : ((rem : ℝ) + 1) * (2 : ℝ) ^ 384 = (rem : ℝ) * (2 : ℝ) ^ 384 + (2 : ℝ) ^ 384 := by ring
        have hadd2 : (83 * (D_r : ℝ) + 1) * (2 : ℝ) ^ 384 = (83 * (D_r : ℝ)) * (2 : ℝ) ^ 384 + (2 : ℝ) ^ 384 := by ring
        linarith only [hle, hr', hadd, hadd2]
      have h1D : (1 : ℝ) ≤ (D_r : ℝ) :=
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hDr
      have h2' : (u2 : ℝ) * (D_r : ℝ) ≤ (84 * (2 : ℝ) ^ 384) * (D_r : ℝ) := by
        have hmul : (83 * (D_r : ℝ) + 1) * (2 : ℝ) ^ 384 ≤ (83 * (D_r : ℝ) + (D_r : ℝ)) * (2 : ℝ) ^ 384 :=
          mul_le_mul_of_nonneg_right (by linarith only [h1D]) hP_pos.le
        calc (u2 : ℝ) * (D_r : ℝ) ≤ (83 * (D_r : ℝ) + 1) * (2 : ℝ) ^ 384 := h1'
          _ ≤ (83 * (D_r : ℝ) + (D_r : ℝ)) * (2 : ℝ) ^ 384 := hmul
          _ = (84 * (2 : ℝ) ^ 384) * (D_r : ℝ) := by ring
      exact le_of_mul_le_mul_right h2' hDr_pos
    have hu_sq : (u : ℝ) ^ 2 ≤ 85 * ((2 : ℝ) ^ 384) ^ 2 := by
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ 384 := one_le_pow₀ (by norm_num)
      have hP_sq : (2 : ℝ) ^ 384 ≤ ((2 : ℝ) ^ 384) ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_left hP_pos.le h1_le
      have hmul : (u2 : ℝ) * (2 : ℝ) ^ 384 ≤ 84 * ((2 : ℝ) ^ 384) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hu2_le hP_pos.le
        rw [sq]; linarith only [this]
      have hcast' : (u : ℝ) ^ 2 = (u2 : ℝ) * (2 : ℝ) ^ 384 + (((u * u) % (2 : Int) ^ 384 : Int) : ℝ) := by
        rw [sq]; exact hcast
      calc (u : ℝ) ^ 2
          = (u2 : ℝ) * (2 : ℝ) ^ 384 + (((u * u) % (2 : Int) ^ 384 : Int) : ℝ) := hcast'
        _ ≤ 84 * ((2 : ℝ) ^ 384) ^ 2 + ((2 : ℝ) ^ 384) ^ 2 := add_le_add hmul (hrR.le.trans hP_sq)
        _ = 85 * ((2 : ℝ) ^ 384) ^ 2 := by ring
    rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ 384) ^ 2)]
    have h85 : (85 : ℝ) ≤ 100 := by norm_num
    exact hu_sq.trans (mul_le_mul_of_nonneg_right h85 (sq_nonneg _))
  have heq : (u : ℝ) / (2 : ℝ) ^ 384 = (sj : ℝ) / (2 : ℝ) ^ 384 + (xr : ℝ) := by
    dsimp only [u]; push_cast; field_simp
  rw [← heq]
  have hsq : |(u : ℝ) / (2 : ℝ) ^ 384| ^ 2 ≤ (10 : ℝ) ^ 2 := by rw [sq_abs]; linarith only [h2]
  nlinarith only [hsq, abs_nonneg ((u : ℝ) / (2 : ℝ) ^ 384)]

/-- Unified `FPEnumArithOk` certificate for BOTH primal and dual Step-0 blocks (`1 ≤ q ≤ 28`). -/
theorem step0_fpEnumArithOk_of_bounds {MU : Nat → Nat → Int} {D : Nat → Int}
    {a q : Nat} {aBound : Nat → Nat}
    (hq1 : 1 ≤ q) (hq28 : q ≤ 28)
    (hD_pos : ∀ r < q, 0 < D (a + r))
    (hD_lb : ∀ r < q, (2 : ℝ) ^ 300 ≤ (D (a + r) : ℝ))
    (hD_ub : ∀ r < q, D (a + r) < (2 : Int) ^ 510)
    (hMU_le : ∀ i < q, ∀ j < i,
      (|MU (a + i) (a + j)| : ℝ) ≤ (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (i - j - 1) * (2 : ℝ) ^ 384)
    (haBound_lt : ∀ r < q, aBound r < 9100)
    (hRtop_le : ∀ r < q,
      Real.sqrt (fpRTop 384 D a q / (D (a + r) : ℝ)) ≤ (aBound r : ℝ) / 1000) :
    FPEnumArithOk MU D a q aBound := by
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hP2_pos : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
  have hrem0_le_Rtop : (fpRem0 (D a) : ℝ) ≤ fpRTop 384 D a q := by
    unfold fpRTop fpPadRem
    have hnn : 0 ≤ ∑ j ∈ Finset.range q, fpDelta 384 (D (a + j)) :=
      Finset.sum_nonneg fun j hj => by
        unfold fpDelta
        have hp : (0 : ℝ) < (D (a + j) : ℝ) := by exact_mod_cast hD_pos j (Finset.mem_range.mp hj)
        positivity
    linarith only [hnn]
  have hrem0_div : ∀ r < q, (fpRem0 (D a) : ℝ) ≤ 83 * (D (a + r) : ℝ) := fun r hr => by
    have hDr : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast hD_pos r hr
    have ha : (aBound r : ℝ) / 1000 ≤ 91 / 10 := by
      have : (aBound r : ℝ) ≤ 9100 := by exact_mod_cast (haBound_lt r hr).le
      linarith only [this]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((hRtop_le r hr).trans ha) 2
    have hRtop_nn : 0 ≤ fpRTop 384 D a q := by
      have hDa : (0 : Int) ≤ D a := by
        have h0 := hD_pos 0 (by omega); rw [Nat.add_zero] at h0; exact h0.le
      have hrm : (0 : ℝ) ≤ (fpRem0 (D a) : ℝ) := by
        unfold fpRem0
        have : 0 ≤ (1001 * D a) / 1000 + 1 := by
          have := Int.ediv_nonneg (show 0 ≤ 1001 * D a by omega) (by decide : (0 : Int) ≤ 1000); omega
        exact_mod_cast this
      exact hrm.trans hrem0_le_Rtop
    rw [Real.sq_sqrt (div_nonneg hRtop_nn hDr.le)] at hsq
    have h83 : (91 / 10 : ℝ) ^ 2 ≤ 83 := by norm_num
    exact (div_le_iff₀ hDr).mp ((div_le_div_of_nonneg_right hrem0_le_Rtop hDr.le).trans (hsq.trans h83))
  have hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 895 := by
    have hDa_p : (0 : Int) < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
    have hDa_ub : (D a : ℝ) < (2 : ℝ) ^ 510 := by
      have h0 : D a < (2 : Int) ^ 510 := by simpa only [Nat.add_zero] using hD_ub 0 (by omega)
      have h0R : (D a : ℝ) < (((2 : Int) ^ 510 : Int) : ℝ) := Int.cast_lt.mpr h0
      rwa [Int.cast_pow, Int.cast_ofNat] at h0R
    have h1 := (hrem0_div 0 (by omega)); rw [Nat.add_zero] at h1
    have hR : (fpRem0 (D a) : ℝ) < (((2 : Int) ^ 895 : Int) : ℝ) := by
      rw [Int.cast_pow, Int.cast_ofNat]
      have h83 : (83 : ℝ) < (2 : ℝ) ^ 7 := by norm_num
      have hpow : (2 : ℝ) ^ 517 ≤ (2 : ℝ) ^ 895 := pow_le_pow_right₀ (by norm_num) (by decide)
      calc (fpRem0 (D a) : ℝ) ≤ 83 * (D a : ℝ) := h1
        _ < (2 : ℝ) ^ 7 * (2 : ℝ) ^ 510 := mul_lt_mul'' h83 hDa_ub (by norm_num) (by exact_mod_cast hDa_p.le)
        _ = (2 : ℝ) ^ 517 := by rw [← pow_add]
        _ ≤ (2 : ℝ) ^ 895 := hpow
    exact Int.cast_lt.mp hR
  have hq128_lt : ∀ r < q, ∀ rem : Int, 0 < rem → rem ≤ fpRem0 (D a) →
      fpQ128 rem (D (a + r)) < 2 ^ 256 ∧ fpRad64 rem (D (a + r)) < (2 : Int) ^ 125 := fun r hr rem hrem_p hrem_le => by
    have hDr_p : (0 : Int) < D (a + r) := hD_pos r hr
    have hrem_83 : rem ≤ 83 * D (a + r) := by
      have h1 : (rem : ℝ) ≤ (fpRem0 (D a) : ℝ) := by exact_mod_cast hrem_le
      exact_mod_cast h1.trans (hrem0_div r hr)
    have hdiv_le : (rem * (2 : Int) ^ 128) / D (a + r) ≤ 83 * (2 : Int) ^ 128 := by
      refine (Int.ediv_le_iff_le_mul hDr_p).mpr ?_
      have : (rem * (2 : Int) ^ 128) ≤ 83 * (2 : Int) ^ 128 * D (a + r) := by
        calc rem * (2 : Int) ^ 128 ≤ (83 * D (a + r)) * (2 : Int) ^ 128 :=
              mul_le_mul_of_nonneg_right hrem_83 (pow_nonneg (by decide) _)
          _ = 83 * (2 : Int) ^ 128 * D (a + r) := by ring
      linarith only [this, hDr_p]
    have hq_lt : fpQ128 rem (D (a + r)) < 2 ^ 136 := by
      unfold fpQ128
      have h1 : ((rem * (2 : Int) ^ 128) / D (a + r)).toNat ≤ 83 * 2 ^ 128 := by
        have hnn : 0 ≤ (rem * (2 : Int) ^ 128) / D (a + r) :=
          Int.ediv_nonneg (mul_nonneg hrem_p.le (pow_nonneg (by decide) _)) hDr_p.le
        exact_mod_cast (show (((rem * (2 : Int) ^ 128) / D (a + r)).toNat : Int) ≤ 83 * (2 : Int) ^ 128 by
          rw [Int.toNat_of_nonneg hnn]; exact hdiv_le)
      have h2 : 83 * 2 ^ 128 + 1 < 2 ^ 136 := by decide
      omega
    have hrad_lt : fpRad64 rem (D (a + r)) < (2 : Int) ^ 125 := by
      unfold fpRad64
      have hsq_lt : Nat.sqrt (fpQ128 rem (D (a + r))) < 2 ^ 68 := by
        by_contra hge
        have h1 : 2 ^ 68 * 2 ^ 68 ≤ Nat.sqrt (fpQ128 rem (D (a + r))) * Nat.sqrt (fpQ128 rem (D (a + r))) :=
          Nat.mul_le_mul (not_lt.mp hge) (not_lt.mp hge)
        have h2 := Nat.sqrt_le (fpQ128 rem (D (a + r)))
        have h3 : 2 ^ 68 * 2 ^ 68 = 2 ^ 136 := by rw [← pow_add]
        omega
      have hZ : (Nat.sqrt (fpQ128 rem (D (a + r))) : Int) + 1 < (2 : Int) ^ 69 := by
        have hlt : Nat.sqrt (fpQ128 rem (D (a + r))) + 1 < 2 ^ 69 := by
          have : 2 ^ 68 < 2 ^ 69 := by decide
          omega
        exact_mod_cast hlt
      exact hZ.trans (pow_lt_pow_right₀ (by decide) (by decide))
    exact ⟨hq_lt.trans (pow_lt_pow_right₀ (by decide) (by decide)), hrad_lt⟩
  refine {
    hD_pos := hD_pos
    hrem0_lt := hrem0_lt
    hRtop_pos := by
      have hDa : (0 : Int) < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
      have : (0 : ℝ) < (fpRem0 (D a) : ℝ) := by unfold fpRem0; exact_mod_cast (by omega : 0 < (1001 * D a) / 1000 + 1)
      linarith only [this, hrem0_le_Rtop]
    haBound_ok := hRtop_le
    hq128_lt := hq128_lt
    htail_ok := fun r hr x rem hrem_p hrem_eq => by
      -- Downward induction: |x t| ≤ 10 * (5/2)^(q - 1 - t) < 2^40 for ALL r < t < q!
      have htail_le : ∀ t, r < t → t < q → fpTerm 384 (D (a + t)) (fpSj MU a t q x) (x t) ≤ fpRem0 (D a) := fun t hrt htq => by
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico (r + 1) q, fpTerm 384 (D (a + j)) (fpSj MU a j q x) (x j) :=
          Finset.sum_nonneg fun j hj => fsa_fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2).le
        have hsingle : fpTerm 384 (D (a + t)) (fpSj MU a t q x) (x t) ≤ fpTailRho 384 MU D a (r + 1) q x := by
          unfold fpTailRho
          exact Finset.single_le_sum (fun j hj => fsa_fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2).le)
            (Finset.mem_Ico.mpr ⟨by omega, htq⟩)
        omega
      have hx_real : ∀ d, ∀ t, r < t → t < q → q - 1 - t = d →
          |(x t : ℝ)| ≤ 10 * (5 / 2 : ℝ) ^ d := by
        intro d; induction d using Nat.strong_induction_on with
        | ind d ih =>
          intro t hrt htq hd
          have hsj_le : |(fpSj MU a t q x : ℝ) / (2 : ℝ) ^ 384| ≤
              10 * (5 / 2 : ℝ) ^ d * (503 / 997 : ℝ) := by
            unfold fpSj
            rw [Int.cast_sum, Finset.sum_div]
            calc |∑ u ∈ Finset.Ico (t + 1) q, ((x u * MU (a + u) (a + t) : Int) : ℝ) / (2 : ℝ) ^ 384|
                ≤ ∑ u ∈ Finset.Ico (t + 1) q, |((x u * MU (a + u) (a + t) : Int) : ℝ) / (2 : ℝ) ^ 384| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ u ∈ Finset.Ico (t + 1) q,
                    (10 * (5 / 2 : ℝ) ^ (q - 1 - u)) * ((503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (u - t - 1)) := by
                  refine Finset.sum_le_sum fun u hu => ?_
                  have ⟨htu, huq⟩ := Finset.mem_Ico.mp hu
                  rw [abs_div, abs_of_pos hP_pos, Int.cast_mul, abs_mul, mul_div_assoc]
                  have hxu := ih (q - 1 - u) (by omega) u (by omega) huq rfl
                  have hmu_u : (|MU (a + u) (a + t)| : ℝ) / (2 : ℝ) ^ 384 ≤
                      (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (u - t - 1) :=
                    (div_le_iff₀ hP_pos).mpr (hMU_le u huq t (by exact show t < u by omega))
                  exact mul_le_mul hxu hmu_u (by positivity) (by positivity)
              _ = 10 * (5 / 2 : ℝ) ^ d *
                    ∑ s ∈ Finset.range d, (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s / (5 / 2 : ℝ) ^ (s + 1) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_bij (fun u _ => u - t - 1)
                    (fun u hu => by have := Finset.mem_Ico.mp hu; exact Finset.mem_range.mpr (by omega))
                    (fun u1 hu1 u2 hu2 h => by have := Finset.mem_Ico.mp hu1; have := Finset.mem_Ico.mp hu2; omega)
                    (fun s hs => ⟨t + 1 + s, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩, by omega⟩)
                    (fun u hu => by
                      have ⟨htu, huq⟩ := Finset.mem_Ico.mp hu
                      have hexp : d = (q - 1 - u) + ((u - t - 1) + 1) := by omega
                      rw [hexp, pow_add]; field_simp)
              _ ≤ 10 * (5 / 2 : ℝ) ^ d * (503 / 997 : ℝ) :=
                  mul_le_mul_of_nonneg_left (fsa_tail_geom d) (by positivity)
          have hu10 := fsa_u_abs_le_10 (hD_lb t htq) (hrem0_div t htq) (htail_le t hrt htq)
          have htri : |(x t : ℝ)| ≤ |(fpSj MU a t q x : ℝ) / (2 : ℝ) ^ 384 + (x t : ℝ)| +
              |(fpSj MU a t q x : ℝ) / (2 : ℝ) ^ 384| := by
            have h := abs_sub ((fpSj MU a t q x : ℝ) / (2 : ℝ) ^ 384 + (x t : ℝ))
              ((fpSj MU a t q x : ℝ) / (2 : ℝ) ^ 384)
            rwa [add_sub_cancel_left] at h
          by_cases hd0 : d = 0
          · subst hd0
            have : (∑ u ∈ Finset.Ico (t + 1) q, x u * MU (a + u) (a + t)) = 0 :=
              Finset.sum_eq_zero fun u hu => by have := Finset.mem_Ico.mp hu; omega
            have hsj0 : fpSj MU a t q x = 0 := this
            rw [hsj0, Int.cast_zero, zero_div, zero_add] at hu10
            simpa only [pow_zero, mul_one] using hu10
          · have h25 : (1 : ℝ) ≤ (2 / 5 : ℝ) * (5 / 2 : ℝ) ^ d := by
              calc (1 : ℝ) = (2 / 5 : ℝ) * (5 / 2 : ℝ) ^ 1 := by norm_num
                _ ≤ (2 / 5 : ℝ) * (5 / 2 : ℝ) ^ d :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
            linarith only [htri, hu10, hsj_le, h25]
      have hx_40 : ∀ t, r < t → t < q → |(x t : ℝ)| < (2 : ℝ) ^ 40 := fun t hrt htq => by
        have h1 := hx_real (q - 1 - t) t hrt htq rfl
        have h2 : (5 / 2 : ℝ) ^ (q - 1 - t) ≤ (5 / 2 : ℝ) ^ 27 := pow_le_pow_right₀ (by norm_num) (by omega)
        calc |(x t : ℝ)| ≤ 10 * (5 / 2 : ℝ) ^ (q - 1 - t) := h1
          _ ≤ 10 * (5 / 2 : ℝ) ^ 27 := mul_le_mul_of_nonneg_left h2 (by norm_num)
          _ < (2 : ℝ) ^ 40 := fsa_10_pow_5_2_27
      have hx_62 : ∀ t, r < t → t < q → -(2 ^ 62 : Int) ≤ x t ∧ x t < (2 : Int) ^ 62 := fun t hrt htq => by
        have hlt : |(x t : ℝ)| < (((2 : Int) ^ 62 : Int) : ℝ) := by
          rw [Int.cast_pow, Int.cast_ofNat]
          exact (hx_40 t hrt htq).trans (pow_lt_pow_right₀ (by norm_num) (by decide))
        have ⟨hl, hr'⟩ := abs_lt.mp hlt
        exact ⟨(Int.cast_lt (R := ℝ).mp (by rwa [Int.cast_neg])).le, Int.cast_lt (R := ℝ).mp hr'⟩
      -- Bound |sj_r / 2^384| < 2^40 (and every partial sum < 2^450 < 2^895)
      have hsj_part_40 : ∀ m, r + 1 ≤ m → m ≤ q →
          |∑ u ∈ Finset.Ico (r + 1) m, ((x u * MU (a + u) (a + r) : Int) : ℝ) / (2 : ℝ) ^ 384| < (2 : ℝ) ^ 40 := fun m hrm hmq => by
        have h1 : |∑ u ∈ Finset.Ico (r + 1) m, ((x u * MU (a + u) (a + r) : Int) : ℝ) / (2 : ℝ) ^ 384| ≤
            10 * (5 / 2 : ℝ) ^ (q - 1 - r) * (503 / 997 : ℝ) := by
          calc _ ≤ ∑ u ∈ Finset.Ico (r + 1) m, |((x u * MU (a + u) (a + r) : Int) : ℝ) / (2 : ℝ) ^ 384| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ u ∈ Finset.Ico (r + 1) q, |((x u * MU (a + u) (a + r) : Int) : ℝ) / (2 : ℝ) ^ 384| :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hmq) fun _ _ _ => abs_nonneg _
            _ ≤ ∑ u ∈ Finset.Ico (r + 1) q,
                  (10 * (5 / 2 : ℝ) ^ (q - 1 - u)) * ((503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (u - r - 1)) := by
                refine Finset.sum_le_sum fun u hu => ?_
                have ⟨hru, huq⟩ := Finset.mem_Ico.mp hu
                rw [abs_div, abs_of_pos hP_pos, Int.cast_mul, abs_mul, mul_div_assoc]
                have hxu := hx_real (q - 1 - u) u (by omega) huq rfl
                have hmu_u : (|MU (a + u) (a + r)| : ℝ) / (2 : ℝ) ^ 384 ≤
                    (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (u - r - 1) :=
                  (div_le_iff₀ hP_pos).mpr (hMU_le u huq r (by exact show r < u by omega))
                exact mul_le_mul hxu hmu_u (by positivity) (by positivity)
            _ = 10 * (5 / 2 : ℝ) ^ (q - 1 - r) *
                  ∑ s ∈ Finset.range (q - 1 - r), (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s / (5 / 2 : ℝ) ^ (s + 1) := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun u _ => u - r - 1)
                  (fun u hu => by have := Finset.mem_Ico.mp hu; exact Finset.mem_range.mpr (by omega))
                  (fun u1 hu1 u2 hu2 h => by have := Finset.mem_Ico.mp hu1; have := Finset.mem_Ico.mp hu2; omega)
                  (fun s hs => ⟨r + 1 + s, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩, by omega⟩)
                  (fun u hu => by
                    have ⟨hru, huq⟩ := Finset.mem_Ico.mp hu
                    have hexp : q - 1 - r = (q - 1 - u) + ((u - r - 1) + 1) := by omega
                    rw [hexp, pow_add]; field_simp)
            _ ≤ 10 * (5 / 2 : ℝ) ^ (q - 1 - r) * (503 / 997 : ℝ) :=
                mul_le_mul_of_nonneg_left (fsa_tail_geom _) (by positivity)
        have h2 : (5 / 2 : ℝ) ^ (q - 1 - r) ≤ (5 / 2 : ℝ) ^ 27 := pow_le_pow_right₀ (by norm_num) (by omega)
        calc _ ≤ 10 * (5 / 2 : ℝ) ^ 27 * (503 / 997 : ℝ) := h1.trans (by nlinarith only [h2])
          _ ≤ 10 * (5 / 2 : ℝ) ^ 27 := mul_le_of_le_one_right (by positivity) (by norm_num)
          _ < (2 : ℝ) ^ 40 := fsa_10_pow_5_2_27
      have hpart_895 : ∀ m, r + 1 ≤ m → m ≤ q →
          |∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| < (2 : Int) ^ 895 := fun m hrm hmq => by
        have h1 := hsj_part_40 m hrm hmq
        rw [← Finset.sum_div, abs_div, abs_of_pos hP_pos, div_lt_iff₀ hP_pos] at h1
        have hR : ((|∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| : Int) : ℝ) < (((2 : Int) ^ 895 : Int) : ℝ) := by
          rw [Int.cast_abs, Int.cast_sum, Int.cast_pow, Int.cast_ofNat]
          calc _ < (2 : ℝ) ^ 40 * (2 : ℝ) ^ 384 := h1
            _ = (2 : ℝ) ^ 424 := by rw [← pow_add]
            _ ≤ (2 : ℝ) ^ 895 := pow_le_pow_right₀ (by norm_num) (by decide)
        exact Int.cast_lt.mp hR
      have hsj_lt_424 : |(fpSj MU a r q x : ℝ)| < (2 : ℝ) ^ 424 := by
        have h1 := hsj_part_40 q (by omega) le_rfl
        rw [← Finset.sum_div, abs_div, abs_of_pos hP_pos, div_lt_iff₀ hP_pos] at h1
        calc |(fpSj MU a r q x : ℝ)| = |∑ u ∈ Finset.Ico (r + 1) q, ((x u * MU (a + u) (a + r) : Int) : ℝ)| := by
              unfold fpSj; rw [Int.cast_sum]
          _ < (2 : ℝ) ^ 40 * (2 : ℝ) ^ 384 := h1
          _ = (2 : ℝ) ^ 424 := by rw [← pow_add]
      have hsj64_lt : |fpSj64 384 (fpSj MU a r q x)| < (2 : Int) ^ 125 := by
        unfold fpSj64
        have h320_p : (0 : Int) < (2 : Int) ^ (384 - 64) := pow_pos (by decide) _
        have hZ : |fpSj MU a r q x| < (2 : Int) ^ 424 := by
          have hR : ((|fpSj MU a r q x| : Int) : ℝ) < (((2 : Int) ^ 424 : Int) : ℝ) := by
            rw [Int.cast_abs, Int.cast_pow, Int.cast_ofNat]; exact hsj_lt_424
          exact Int.cast_lt.mp hR
        have hab := abs_lt.mp hZ
        have hpow : (2 : Int) ^ 424 ≤ ((2 : Int) ^ 125 - 1) * (2 : Int) ^ (384 - 64) := by decide
        have hlo : -((2 : Int) ^ 125 - 1) ≤ fpSj MU a r q x / (2 : Int) ^ (384 - 64) :=
          (Int.le_ediv_iff_mul_le h320_p).mpr (by
            have hneg : (-((2 : Int) ^ 125 - 1)) * (2 : Int) ^ (384 - 64) = -(((2 : Int) ^ 125 - 1) * (2 : Int) ^ (384 - 64)) := by ring
            linarith only [hab.1, hpow, hneg])
        have hhi : fpSj MU a r q x / (2 : Int) ^ (384 - 64) < (2 : Int) ^ 125 :=
          (Int.ediv_lt_iff_lt_mul h320_p).mpr (lt_of_lt_of_le hab.2 (hpow.trans (by
            have hsub : ((2 : Int) ^ 125 - 1) * (2 : Int) ^ (384 - 64) = (2 : Int) ^ 125 * (2 : Int) ^ (384 - 64) - (2 : Int) ^ (384 - 64) := by ring
            linarith only [h320_p, hsub])))
        exact abs_lt.mpr ⟨by linarith only [hlo], hhi⟩
      have hrem_le : rem ≤ fpRem0 (D a) := by
        have hsum_nn : 0 ≤ fpTailRho 384 MU D a (r + 1) q x :=
          Finset.sum_nonneg fun j hj => fsa_fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2).le
        omega
      have hsj64_105 : |fpSj64 384 (fpSj MU a r q x)| < (2 : Int) ^ 105 := by
        unfold fpSj64
        have h320_p : (0 : Int) < (2 : Int) ^ (384 - 64) := pow_pos (by decide) _
        have hZ : |fpSj MU a r q x| < (2 : Int) ^ 424 := by
          have hR : ((|fpSj MU a r q x| : Int) : ℝ) < (((2 : Int) ^ 424 : Int) : ℝ) := by
            rw [Int.cast_abs, Int.cast_pow, Int.cast_ofNat]; exact hsj_lt_424
          exact Int.cast_lt.mp hR
        have hpow : (2 : Int) ^ 424 ≤ ((2 : Int) ^ 105 - 1) * (2 : Int) ^ (384 - 64) := by decide
        have hab := abs_lt.mp hZ
        have hlo : -((2 : Int) ^ 105 - 1) ≤ fpSj MU a r q x / (2 : Int) ^ (384 - 64) :=
          (Int.le_ediv_iff_mul_le h320_p).mpr (by
            have hneg : (-((2 : Int) ^ 105 - 1)) * (2 : Int) ^ (384 - 64) = -(((2 : Int) ^ 105 - 1) * (2 : Int) ^ (384 - 64)) := by ring
            linarith only [hab.1, hpow, hneg])
        have hhi : fpSj MU a r q x / (2 : Int) ^ (384 - 64) < (2 : Int) ^ 105 :=
          (Int.ediv_lt_iff_lt_mul h320_p).mpr (lt_of_lt_of_le hab.2 (hpow.trans (by
            have hsub : ((2 : Int) ^ 105 - 1) * (2 : Int) ^ (384 - 64) = (2 : Int) ^ 105 * (2 : Int) ^ (384 - 64) - (2 : Int) ^ (384 - 64) := by ring
            linarith only [h320_p, hsub])))
        exact abs_lt.mpr ⟨by linarith only [hlo], hhi⟩
      have hrad_69 : fpRad64 rem (D (a + r)) < (2 : Int) ^ 69 := by
        have hq_lt : fpQ128 rem (D (a + r)) < 2 ^ 136 := by
          have hDr_p := hD_pos r hr
          have hrem_83 : rem ≤ 83 * D (a + r) := by
            have h1 : (rem : ℝ) ≤ (fpRem0 (D a) : ℝ) := by exact_mod_cast hrem_le
            exact_mod_cast h1.trans (hrem0_div r hr)
          have hd : (rem * (2 : Int) ^ 128) / D (a + r) ≤ 83 * (2 : Int) ^ 128 := by
            refine (Int.ediv_le_iff_le_mul hDr_p).mpr ?_
            have : rem * (2 : Int) ^ 128 ≤ 83 * (2 : Int) ^ 128 * D (a + r) := by
              calc rem * (2 : Int) ^ 128 ≤ (83 * D (a + r)) * (2 : Int) ^ 128 :=
                    mul_le_mul_of_nonneg_right hrem_83 (pow_nonneg (by decide) _)
                _ = 83 * (2 : Int) ^ 128 * D (a + r) := by ring
            linarith only [this, hDr_p]
          unfold fpQ128
          have hnn : 0 ≤ (rem * (2 : Int) ^ 128) / D (a + r) :=
            Int.ediv_nonneg (mul_nonneg hrem_p.le (pow_nonneg (by decide) _)) hDr_p.le
          have h1 : ((rem * (2 : Int) ^ 128) / D (a + r)).toNat ≤ 83 * 2 ^ 128 := by
            exact_mod_cast (show (((rem * (2 : Int) ^ 128) / D (a + r)).toNat : Int) ≤ 83 * (2 : Int) ^ 128 by
              rw [Int.toNat_of_nonneg hnn]; exact hd)
          have h2 : 83 * 2 ^ 128 + 1 < 2 ^ 136 := by decide
          omega
        unfold fpRad64
        have hsq : Nat.sqrt (fpQ128 rem (D (a + r))) < 2 ^ 68 := by
          by_contra hge
          have h1 := Nat.mul_le_mul (not_lt.mp hge) (not_lt.mp hge)
          have h2 := Nat.sqrt_le (fpQ128 rem (D (a + r)))
          have h3 : 2 ^ 68 * 2 ^ 68 = 2 ^ 136 := by rw [← pow_add]
          omega
        have hlt : Nat.sqrt (fpQ128 rem (D (a + r))) + 1 < 2 ^ 69 := by
          have : 2 ^ 68 < 2 ^ 69 := by decide
          omega
        exact_mod_cast hlt
      have hrad_nn : 0 ≤ fpRad64 rem (D (a + r)) := by unfold fpRad64; omega
      have h64_pos : (0 : Int) < (2 : Int) ^ 64 := pow_pos (by decide) 64
      have hlo_ge : -(2 ^ 42 : Int) ≤ fpLo 384 (D (a + r)) rem (fpSj MU a r q x) := by
        unfold fpLo
        have hab := abs_lt.mp hsj64_105
        have hpow : (2 : Int) ^ 105 + (2 : Int) ^ 69 + 1 ≤ (2 : Int) ^ 42 * (2 : Int) ^ 64 := by decide
        exact (Int.le_ediv_iff_mul_le h64_pos).mpr (by rw [neg_mul]; linarith only [hab.2, hrad_69, hpow])
      have hhi_lt : fpHi 384 (D (a + r)) rem (fpSj MU a r q x) + 1 < (2 : Int) ^ 42 := by
        unfold fpHi
        have hab := abs_lt.mp hsj64_105
        have hpow : (2 : Int) ^ 105 + (2 : Int) ^ 69 < ((2 : Int) ^ 42 - 1) * (2 : Int) ^ 64 := by decide
        have h1 : (-fpSj64 384 (fpSj MU a r q x) + fpRad64 rem (D (a + r))) / (2 : Int) ^ 64 < (2 : Int) ^ 42 - 1 :=
          (Int.ediv_lt_iff_lt_mul h64_pos).mpr (by linarith only [hab.1, hrad_69, hpow])
        linarith only [h1]
      have h42_62 : (2 : Int) ^ 42 ≤ (2 : Int) ^ 62 := pow_le_pow_right₀ (by decide) (by decide)
      refine ⟨hx_62, hpart_895, hsj64_lt,
        ⟨by linarith only [hlo_ge, h42_62], by linarith only [hhi_lt, h42_62]⟩,
        fun xr hxl hxh => ?_⟩
      have hxr_abs : |xr| ≤ (2 : Int) ^ 42 := abs_le.mpr ⟨by omega, by omega⟩
      have hsj_abs : |fpSj MU a r q x| < (2 : Int) ^ 424 := by
        have hR : ((|fpSj MU a r q x| : Int) : ℝ) < (((2 : Int) ^ 424 : Int) : ℝ) := by
          rw [Int.cast_abs, Int.cast_pow, Int.cast_ofNat]; exact hsj_lt_424
        exact Int.cast_lt.mp hR
      have hu_bnd : |fpSj MU a r q x + xr * (2 : Int) ^ 384| < (2 : Int) ^ 895 := by
        have h1 : |fpSj MU a r q x + xr * (2 : Int) ^ 384| ≤ |fpSj MU a r q x| + |xr| * (2 : Int) ^ 384 := by
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [abs_mul, abs_of_pos hP2_pos]
        have h2 : |xr| * (2 : Int) ^ 384 ≤ (2 : Int) ^ 42 * (2 : Int) ^ 384 := mul_le_mul_of_nonneg_right hxr_abs hP2_pos.le
        have h3 : (2 : Int) ^ 424 + (2 : Int) ^ 42 * (2 : Int) ^ 384 < (2 : Int) ^ 895 := by decide
        have hle := h1.trans (add_le_add hsj_abs.le h2)
        exact lt_of_le_of_lt hle h3
      have hu_427 : |fpSj MU a r q x + xr * (2 : Int) ^ 384| < (2 : Int) ^ 427 := by
        have h1 : |fpSj MU a r q x + xr * (2 : Int) ^ 384| ≤ |fpSj MU a r q x| + |xr| * (2 : Int) ^ 384 := by
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [abs_mul, abs_of_pos hP2_pos]
        have h2 : |xr| * (2 : Int) ^ 384 ≤ (2 : Int) ^ 42 * (2 : Int) ^ 384 := mul_le_mul_of_nonneg_right hxr_abs hP2_pos.le
        have h3 : (2 : Int) ^ 424 + (2 : Int) ^ 42 * (2 : Int) ^ 384 ≤ (2 : Int) ^ 427 := by decide
        exact lt_of_lt_of_le (lt_of_le_of_lt h1 (add_lt_add_of_lt_of_le hsj_abs h2)) h3
      set u := fpSj MU a r q x + xr * (2 : Int) ^ 384
      have hu2_lt : (u * u) / (2 : Int) ^ 384 < (2 : Int) ^ 470 := by
        refine (Int.ediv_lt_iff_lt_mul hP2_pos).mpr ?_
        have hsq : u * u < (2 : Int) ^ 427 * (2 : Int) ^ 427 := by
          have hnn : 0 ≤ |u| := abs_nonneg u
          have : |u| * |u| < (2 : Int) ^ 427 * (2 : Int) ^ 427 :=
            mul_lt_mul'' hu_427 hu_427 hnn hnn
          rwa [← sq, sq_abs, sq] at this
        have hpow : (2 : Int) ^ 427 * (2 : Int) ^ 427 ≤ (2 : Int) ^ 470 * (2 : Int) ^ 384 := by
          rw [← pow_add, ← pow_add]
        exact hsq.trans_le hpow
      have hterm_lt : fpTerm 384 (D (a + r)) (fpSj MU a r q x) xr < (2 : Int) ^ 895 := by
        unfold fpTerm
        refine (Int.ediv_lt_iff_lt_mul hP2_pos).mpr ?_
        have hDr_p := hD_pos r hr
        have hDr_lt := hD_ub r hr
        have hu2_nn : 0 ≤ (u * u) / (2 : Int) ^ 384 := Int.ediv_nonneg (mul_self_nonneg _) hP2_pos.le
        calc (u * u) / (2 : Int) ^ 384 * D (a + r)
            < (2 : Int) ^ 470 * (2 : Int) ^ 510 := mul_lt_mul'' hu2_lt hDr_lt hu2_nn hDr_p.le
          _ ≤ (2 : Int) ^ 895 * (2 : Int) ^ 384 := by decide
      exact ⟨hu_bnd, hu2_lt.trans (pow_lt_pow_right₀ (by decide) (by decide)), hterm_lt⟩
  }

-- =====================================================================
-- Section 3: Post-LLL Row-Norm & Dual/Primal `x` Bounds
-- =====================================================================

/-- For ANY row `r` with `|μ_{r,l}| ≤ 501/1000` (`l < r`) and `gsSqQ l ≤ 65 * 2^66`:
`rowSqQ B r ≤ 2^77` (so `rowMax ≤ 2^39`). -/
theorem step0_rowSq_le_77_of_lll {k r : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hk65 : k ≤ 65) (hr : r < k)
    (hgs : ∀ l (hl : l < k), gsSqQ B l hl ≤ (65 : ℚ) * (2 : ℚ) ^ 66)
    (hmu : ∀ l (hl : l < r), |gsMuQ B r l hr (by omega)| ≤ 501 / 1000) :
    rowSqQ B r hr ≤ (2 : ℚ) ^ 77 := by
  have heq := rowSqQ_eq_gsSqQ_add_sum B hdet hr
  rw [heq]
  have hsum : ∑ l : Fin r, gsMuQ B r l.val hr (by omega) ^ 2 * gsSqQ B l.val (by omega) ≤
      64 * (501 / 1000 : ℚ) ^ 2 * ((65 : ℚ) * (2 : ℚ) ^ 66) := by
    calc ∑ l : Fin r, gsMuQ B r l.val hr (by omega) ^ 2 * gsSqQ B l.val (by omega)
        ≤ ∑ _l : Fin r, (501 / 1000 : ℚ) ^ 2 * ((65 : ℚ) * (2 : ℚ) ^ 66) :=
          Finset.sum_le_sum fun l _ => by
            have hm2 : gsMuQ B r l.val hr (by omega) ^ 2 ≤ (501 / 1000 : ℚ) ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hmu l.val l.isLt) 2
            exact mul_le_mul hm2 (hgs l.val (by omega))
              (bStar_props B hdet l.val (by omega)).2.1.le (by positivity)
      _ = (r : ℚ) * ((501 / 1000 : ℚ) ^ 2 * ((65 : ℚ) * (2 : ℚ) ^ 66)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ 64 * ((501 / 1000 : ℚ) ^ 2 * ((65 : ℚ) * (2 : ℚ) ^ 66)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r ≤ 64)) (by positivity)
      _ = _ := by ring
  have hc : (1 + 64 * (501 / 1000 : ℚ) ^ 2) * 65 ≤ (2 : ℚ) ^ 11 := by norm_num
  calc gsSqQ B r hr + ∑ l : Fin r, gsMuQ B r l.val hr (by omega) ^ 2 * gsSqQ B l.val (by omega)
      ≤ (1 + 64 * (501 / 1000 : ℚ) ^ 2) * ((65 : ℚ) * (2 : ℚ) ^ 66) := by linarith only [hgs r hr, hsum]
    _ = ((1 + 64 * (501 / 1000 : ℚ) ^ 2) * 65) * (2 : ℚ) ^ 66 := by ring
    _ ≤ (2 : ℚ) ^ 11 * (2 : ℚ) ^ 66 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (2 : ℚ) ^ 77 := by rw [← pow_add]

/-- Every entry `|B r c| ≤ 2^39` whenever `rowSqQ B r ≤ 2^77`. -/
theorem step0_rowMax_le_39_of_rowSq {k r : Nat} {B : Fin k → Fin k → Int} (hr : r < k)
    (hrow : rowSqQ B r hr ≤ (2 : ℚ) ^ 77) :
    ∀ c : Fin k, (B ⟨r, hr⟩ c).natAbs ≤ 2 ^ 39 := by
  intro c
  have h1 : ((B ⟨r, hr⟩ c : ℚ)) ^ 2 ≤ rowSqQ B r hr := by
    rw [rowSqQ_eq_sum]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ((B ⟨r, hr⟩ j : ℚ))) (Finset.mem_univ c)
  have h2 : ((B ⟨r, hr⟩ c).natAbs : ℚ) ^ 2 ≤ ((2 ^ 39 : Nat) : ℚ) ^ 2 := by
    have hsq : ((B ⟨r, hr⟩ c).natAbs : ℚ) ^ 2 = (B ⟨r, hr⟩ c : ℚ) ^ 2 := by
      have h1 : ((B ⟨r, hr⟩ c).natAbs : Int) ^ 2 = (B ⟨r, hr⟩ c) ^ 2 := Int.natAbs_sq _
      have h2 := congrArg (fun z : Int => (z : ℚ)) h1
      simpa only [Int.cast_pow, Int.cast_natCast] using h2
    rw [hsq]
    exact h1.trans (hrow.trans (by norm_num : (2 : ℚ) ^ 77 ≤ ((2 ^ 39 : Nat) : ℚ) ^ 2))
  exact_mod_cast (show ((B ⟨r, hr⟩ c).natAbs : ℚ) ≤ ((2 ^ 39 : Nat) : ℚ) by
    nlinarith only [h2, (Nat.cast_nonneg (B ⟨r, hr⟩ c).natAbs : (0 : ℚ) ≤ ((B ⟨r, hr⟩ c).natAbs : ℚ))])

private theorem geom_inv_136 (r : Nat) :
    ∑ l ∈ Finset.range r, (136 / 100 : ℝ) ^ (r - 1 - l) ≤
      (136 / 36 : ℝ) * (136 / 100 : ℝ) ^ (r - 1) := by
  have heq : ∀ n, ∑ l ∈ Finset.range n, (136 / 100 : ℝ) ^ (n - 1 - l) =
      (100 / 36 : ℝ) * ((136 / 100 : ℝ) ^ n - 1) := by
    intro n; induction n with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, sub_self, mul_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero]
      have hsum : ∑ l ∈ Finset.range n, (136 / 100 : ℝ) ^ (n - l) =
          (136 / 100 : ℝ) * ∑ l ∈ Finset.range n, (136 / 100 : ℝ) ^ (n - 1 - l) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl => ?_
        have := Finset.mem_range.mp hl
        rw [show n - l = (n - 1 - l) + 1 by omega, pow_succ']
      rw [hsum, ih, pow_succ]; ring
  rw [heq r]
  rcases r with _ | r'
  · simp only [pow_zero, sub_self, mul_zero]; positivity
  · rw [Nat.add_sub_cancel, pow_succ]; linarith only []

/-- Dual Cauchy-Schwarz coordinate bound: if `y` is orthogonal to `b_0..b_{a-1}`,
`dualDot y B (a+r) = x(q-1-r)`, `‖y‖^2 ≤ 1.005 / gsSqR B (a+q-1)`, and `[a, a+q)` is `0.99-LLL`
reduced (`|μ| ≤ 501/1000`, Siegel `136/100`), then `|x t| ≤ 15` (`q ≤ 16`) or `≤ 89` (`q ≤ 28`). -/
theorem step0_dual_x_natAbs_le {k a q : Nat} {B : Fin k → Fin k → Int}
    {y : Fin k → ℝ} {x : Nat → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hq1 : 1 ≤ q) (hq28 : q ≤ 28) (haq : a + q ≤ k)
    (hgs_siegel : ∀ l (hl : l < a + q - 1), a ≤ l →
      gsSqQ B l (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (l + 1) (by omega))
    (hmu_blk : ∀ r (hr : r < q), ∀ l (hl : l < r),
      |gsMuQ B (a + r) (a + l) (by omega) (by omega)| ≤ 501 / 1000)
    (horth : ∀ j (hj : j < a), ∑ c : Fin k, y c * (B ⟨j, by omega⟩ c : ℝ) = 0)
    (hdot : ∀ r (hr : r < q), ∑ c : Fin k, y c * (B ⟨a + r, by omega⟩ c : ℝ) = (x (q - 1 - r) : ℝ))
    (hy_sq : ∑ c : Fin k, y c ^ 2 ≤ (1005 / 1000 : ℝ) / (gsSqQ B (a + q - 1) (by omega) : ℝ)) :
    ∀ t < q, (x t).natAbs ≤ if q ≤ 16 then 15 else 89 := by
  have hsieg_pow : ∀ l, a ≤ l → ∀ (hl : l < a + q),
      (gsSqQ B l (by omega) : ℝ) ≤ (136 / 100 : ℝ) ^ (a + q - 1 - l) * (gsSqQ B (a + q - 1) (by omega) : ℝ) := by
    intro l hal hlq
    have hstep : ∀ d, ∀ j, a ≤ j → ∀ (hj : j < a + q), a + q - 1 - j = d →
        (gsSqQ B j (by omega) : ℝ) ≤ (136 / 100 : ℝ) ^ d * (gsSqQ B (a + q - 1) (by omega) : ℝ) := by
      intro d; induction d with
      | zero =>
        intro j _ _ hd
        have heq : j = a + q - 1 := by omega
        subst heq; simp only [pow_zero, one_mul, le_rfl]
      | succ d ih =>
        intro j haj hjq hd
        have h1Q := hgs_siegel j (by omega) haj
        have h1R : (gsSqQ B j (by omega) : ℝ) ≤ (136 / 100 : ℝ) * (gsSqQ B (j + 1) (by omega) : ℝ) := by
          have := (Rat.cast_le (K := ℝ)).mpr h1Q
          simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using this
        have h2 := ih (j + 1) (by omega) (by omega) (by omega)
        calc (gsSqQ B j (by omega) : ℝ)
            ≤ (136 / 100 : ℝ) * ((136 / 100 : ℝ) ^ d * (gsSqQ B (a + q - 1) (by omega) : ℝ)) :=
              h1R.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
          _ = (136 / 100 : ℝ) ^ (d + 1) * (gsSqQ B (a + q - 1) (by omega) : ℝ) := by rw [pow_succ']; ring
    exact hstep (a + q - 1 - l) l hal hlq rfl
  have hgs_last_pos : (0 : ℝ) < (gsSqQ B (a + q - 1) (by omega) : ℝ) := by
    exact_mod_cast (bStar_props B hdet (a + q - 1) (by omega)).2.1
  intro t ht
  set r := q - 1 - t
  have hrq : r < q := by omega
  have har_lt : a + r < k := by omega
  have ht_eq : q - 1 - r = t := by omega
  have hy_bstar_lt : ∀ j (hj : j < a), ∑ c : Fin k, y c * (bStar B j (by omega) c : ℝ) = 0 := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hb : ∀ c : Fin k, (bStar B j (by omega) c : ℝ) =
          (B ⟨j, by omega⟩ c : ℝ) - ∑ u : Fin j, (gsMuQ B j u.val (by omega) (by omega) : ℝ) * (bStar B u.val (by omega) c : ℝ) := by
        intro c; conv_lhs => rw [bStar]
        dsimp only [gsMuQ, gsSqQ]; push_cast; rfl
      calc ∑ c : Fin k, y c * (bStar B j (by omega) c : ℝ)
          = ∑ c : Fin k, y c * (B ⟨j, by omega⟩ c : ℝ) -
              ∑ u : Fin j, (gsMuQ B j u.val (by omega) (by omega) : ℝ) * ∑ c : Fin k, y c * (bStar B u.val (by omega) c : ℝ) := by
            simp_rw [hb, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            exact Finset.sum_congr rfl fun c _ => by ring
        _ = 0 := by
            rw [horth j hj, Finset.sum_eq_zero fun u _ => by rw [ih u.val u.isLt (by omega), mul_zero], sub_zero]
  let pvec : Fin k → ℝ := fun c => (bStar B (a + r) har_lt c : ℝ) +
    ∑ l : Fin r, (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) * (bStar B (a + l.val) (by omega) c : ℝ)
  have hdot_pvec : ∑ c : Fin k, y c * pvec c = (x t : ℝ) := by
    have hrow : ∀ c : Fin k, (B ⟨a + r, har_lt⟩ c : ℝ) = pvec c +
        ∑ l : Fin a, (gsMuQ B (a + r) l.val har_lt (by omega) : ℝ) * (bStar B l.val (by omega) c : ℝ) := by
      intro c
      have h1 : (bStar B (a + r) har_lt c : ℝ) = (B ⟨a + r, har_lt⟩ c : ℝ) -
          ∑ u : Fin (a + r), (gsMuQ B (a + r) u.val har_lt (by omega) : ℝ) * (bStar B u.val (by omega) c : ℝ) := by
        conv_lhs => rw [bStar]
        dsimp only [gsMuQ, gsSqQ]; push_cast; rfl
      let termFn : Nat → ℝ := fun u =>
        if hu : u < a + r then (gsMuQ B (a + r) u har_lt (by omega) : ℝ) * (bStar B u (by omega) c : ℝ) else 0
      have hsplit : ∑ u : Fin (a + r), (gsMuQ B (a + r) u.val har_lt (by omega) : ℝ) * (bStar B u.val (by omega) c : ℝ) =
          (∑ l : Fin a, (gsMuQ B (a + r) l.val har_lt (by omega) : ℝ) * (bStar B l.val (by omega) c : ℝ)) +
          ∑ l : Fin r, (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) * (bStar B (a + l.val) (by omega) c : ℝ) := by
        calc _ = ∑ u ∈ Finset.range (a + r), termFn u := by
              rw [← Fin.sum_univ_eq_sum_range]
              exact Finset.sum_congr rfl fun u _ => by dsimp only [termFn]; rw [dite_eq_left u.isLt]
          _ = (∑ l ∈ Finset.range a, termFn l) + ∑ l ∈ Finset.range r, termFn (a + l) := Finset.sum_range_add termFn a r
          _ = _ := by
              congr 1
              · rw [← Fin.sum_univ_eq_sum_range]
                exact Finset.sum_congr rfl fun l _ => by dsimp only [termFn]; rw [dite_eq_left (by omega)]
              · rw [← Fin.sum_univ_eq_sum_range]
                exact Finset.sum_congr rfl fun l _ => by dsimp only [termFn]; rw [dite_eq_left (by omega)]
      dsimp only [pvec]; linarith only [h1, hsplit]
    have h0 := hdot r hrq; rw [ht_eq] at h0
    rw [← h0]
    simp_rw [hrow, mul_add, Finset.sum_add_distrib]
    have hzero : ∑ c : Fin k, y c * ∑ l : Fin a,
        (gsMuQ B (a + r) l.val har_lt (by omega) : ℝ) * (bStar B l.val (by omega) c : ℝ) = 0 := by
      calc _ = ∑ l : Fin a, (gsMuQ B (a + r) l.val har_lt (by omega) : ℝ) *
              ∑ c : Fin k, y c * (bStar B l.val (by omega) c : ℝ) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            exact Finset.sum_congr rfl fun c _ => by ring
        _ = 0 := Finset.sum_eq_zero fun l _ => by rw [hy_bstar_lt l.val l.isLt, mul_zero]
    rw [hzero, add_zero]
  have hcs : (x t : ℝ) ^ 2 ≤ (∑ c : Fin k, y c ^ 2) * ∑ c : Fin k, pvec c ^ 2 := by
    rw [← hdot_pvec]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y pvec
  have horth_bs : ∀ i j (hi : i < k) (hj : j < k), i ≠ j →
      ∑ c : Fin k, (bStar B i hi c : ℝ) * (bStar B j hj c : ℝ) = 0 := fun i j hi hj hne => by
    have hQ : gsDot (bStar B i hi) (bStar B j hj) = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [gsDot_comm]; exact (bStar_props B hdet j hj).1 i hlt
      · exact (bStar_props B hdet i hi).1 j hgt
    have hR := congrArg (fun z : ℚ => (z : ℝ)) hQ
    unfold gsDot at hR; simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zero] using hR
  have hnorm_bs : ∀ i (hi : i < k), ∑ c : Fin k, (bStar B i hi c : ℝ) ^ 2 = (gsSqQ B i hi : ℝ) := fun i hi => by
    unfold gsSqQ gsDot; simp_rw [Rat.cast_sum, Rat.cast_mul, sq]
  let f : Fin (r + 1) → Fin k → ℝ := fun l c =>
    if hl : l.val < r then (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) * (bStar B (a + l.val) (by omega) c : ℝ)
    else (bStar B (a + r) har_lt c : ℝ)
  have hp_eq : ∀ c, pvec c = ∑ l : Fin (r + 1), f l c := fun c => by
    rw [Fin.sum_univ_castSucc]; dsimp only [pvec, f]
    simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, add_comm]
    congr 1; exact Finset.sum_congr rfl fun l _ => by simp only [Fin.val_castSucc, l.isLt, ↓reduceDIte]
  have hpvec_sq : ∑ c : Fin k, pvec c ^ 2 = (gsSqQ B (a + r) har_lt : ℝ) +
      ∑ l : Fin r, (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) ^ 2 *
        (gsSqQ B (a + l.val) (by omega) : ℝ) := by
    calc ∑ c : Fin k, pvec c ^ 2
        = ∑ c : Fin k, ∑ l : Fin (r + 1), ∑ m : Fin (r + 1), f l c * f m c := by
          refine Finset.sum_congr rfl fun c _ => by rw [hp_eq c, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      _ = ∑ l : Fin (r + 1), ∑ m : Fin (r + 1), ∑ c : Fin k, f l c * f m c := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ l : Fin (r + 1), ∑ c : Fin k, f l c * f l c := Finset.sum_congr rfl fun l _ => by
          rw [Finset.sum_eq_single l]
          · intro m _ hne
            dsimp only [f]; split_ifs with h1 h2
            · calc ∑ c : Fin k, ((gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) * (bStar B (a + l.val) (by omega) c : ℝ)) *
                      ((gsMuQ B (a + r) (a + m.val) har_lt (by omega) : ℝ) * (bStar B (a + m.val) (by omega) c : ℝ))
                  = ((gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) * (gsMuQ B (a + r) (a + m.val) har_lt (by omega) : ℝ)) *
                      ∑ c : Fin k, (bStar B (a + l.val) (by omega) c : ℝ) * (bStar B (a + m.val) (by omega) c : ℝ) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
                _ = 0 := by
                    rw [horth_bs (a + l.val) (a + m.val) (by omega) (by omega) (fun he => hne (Fin.ext (by omega)).symm), mul_zero]
            · calc _ = (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) *
                      ∑ c : Fin k, (bStar B (a + l.val) (by omega) c : ℝ) * (bStar B (a + r) har_lt c : ℝ) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
                _ = 0 := by rw [horth_bs (a + l.val) (a + r) (by omega) har_lt (by omega), mul_zero]
            · calc _ = (gsMuQ B (a + r) (a + m.val) har_lt (by omega) : ℝ) *
                      ∑ c : Fin k, (bStar B (a + r) har_lt c : ℝ) * (bStar B (a + m.val) (by omega) c : ℝ) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
                _ = 0 := by rw [horth_bs (a + r) (a + m.val) har_lt (by omega) (by omega), mul_zero]
            · exfalso; exact hne (Fin.ext (by omega))
          · intro h; exact absurd (Finset.mem_univ l) h
      _ = _ := by
          rw [Fin.sum_univ_castSucc]; dsimp only [f]
          simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, add_comm]
          congr 1
          · simpa only [sq] using hnorm_bs (a + r) har_lt
          · refine Finset.sum_congr rfl fun l _ => ?_
            simp only [Fin.val_castSucc, l.isLt, ↓reduceDIte]
            calc _ = (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) ^ 2 *
                    ∑ c : Fin k, (bStar B (a + l.val) (by omega) c : ℝ) ^ 2 := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
              _ = _ := by rw [hnorm_bs (a + l.val) (by omega)]
  have hp_bd : ∑ c : Fin k, pvec c ^ 2 ≤
      (1005 / 1000 : ℝ)⁻¹ * (if q ≤ 16 then (15 : ℝ) else 89) ^ 2 * (gsSqQ B (a + q - 1) (by omega) : ℝ) := by
    rw [hpvec_sq]
    have h0 := (hsieg_pow (a + r) (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 136 / 100) (by omega : a + q - 1 - (a + r) ≤ q - 1)) hgs_last_pos.le)
    have hsum_le : ∑ l : Fin r, (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) ^ 2 *
          (gsSqQ B (a + l.val) (by omega) : ℝ) ≤
        ((501 / 1000 : ℝ) ^ 2 * (136 / 36 : ℝ) * (136 / 100 : ℝ) ^ (q - 1)) * (gsSqQ B (a + q - 1) (by omega) : ℝ) := by
      calc _ ≤ ∑ l : Fin r, (501 / 1000 : ℝ) ^ 2 *
              ((136 / 100 : ℝ) ^ (q - 1 - l.val) * (gsSqQ B (a + q - 1) (by omega) : ℝ)) :=
            Finset.sum_le_sum fun l _ => by
              have hm : (gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ) ^ 2 ≤ (501 / 1000 : ℝ) ^ 2 := by
                have hQ := hmu_blk r hrq l.val l.isLt
                have hR : |(gsMuQ B (a + r) (a + l.val) har_lt (by omega) : ℝ)| ≤ 501 / 1000 := by
                  have := (Rat.cast_le (K := ℝ)).mpr hQ
                  simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using this
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hR 2
              have hl_bd := hsieg_pow (a + l.val) (by omega) (by omega)
              rw [show a + q - 1 - (a + l.val) = q - 1 - l.val by omega] at hl_bd
              exact mul_le_mul hm hl_bd (by exact_mod_cast (bStar_props B hdet (a + l.val) (by omega)).2.1.le) (by positivity)
        _ = (501 / 1000 : ℝ) ^ 2 * (∑ l ∈ Finset.range r, (136 / 100 : ℝ) ^ (q - 1 - l)) * (gsSqQ B (a + q - 1) (by omega) : ℝ) := by
            rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ => by ring
        _ ≤ (501 / 1000 : ℝ) ^ 2 * ((136 / 36 : ℝ) * (136 / 100 : ℝ) ^ (q - 1)) * (gsSqQ B (a + q - 1) (by omega) : ℝ) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hgs_last_pos.le
            calc ∑ l ∈ Finset.range r, (136 / 100 : ℝ) ^ (q - 1 - l)
                ≤ ∑ l ∈ Finset.range q, (136 / 100 : ℝ) ^ (q - 1 - l) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity
              _ ≤ (136 / 36 : ℝ) * (136 / 100 : ℝ) ^ (q - 1) := geom_inv_136 q
        _ = _ := by ring
    have hcoeff : (1 + (501 / 1000 : ℝ) ^ 2 * (136 / 36 : ℝ)) * (136 / 100 : ℝ) ^ (q - 1) ≤
        (1005 / 1000 : ℝ)⁻¹ * (if q ≤ 16 then (15 : ℝ) else 89) ^ 2 := by
      split_ifs with h16
      · have hp_le : (136 / 100 : ℝ) ^ (q - 1) ≤ (136 / 100 : ℝ) ^ 15 := pow_le_pow_right₀ (by norm_num) (by omega)
        have hnum : (1 + (501 / 1000 : ℝ) ^ 2 * (136 / 36 : ℝ)) * (136 / 100 : ℝ) ^ 15 ≤ (1005 / 1000 : ℝ)⁻¹ * 15 ^ 2 := by norm_num
        exact (mul_le_mul_of_nonneg_left hp_le (by norm_num)).trans hnum
      · have hp_le : (136 / 100 : ℝ) ^ (q - 1) ≤ (136 / 100 : ℝ) ^ 27 := pow_le_pow_right₀ (by norm_num) (by omega)
        have hnum : (1 + (501 / 1000 : ℝ) ^ 2 * (136 / 36 : ℝ)) * (136 / 100 : ℝ) ^ 27 ≤ (1005 / 1000 : ℝ)⁻¹ * 89 ^ 2 := by norm_num
        exact (mul_le_mul_of_nonneg_left hp_le (by norm_num)).trans hnum
    calc _ ≤ ((1 + (501 / 1000 : ℝ) ^ 2 * (136 / 36 : ℝ)) * (136 / 100 : ℝ) ^ (q - 1)) * (gsSqQ B (a + q - 1) (by omega) : ℝ) := by
          linarith only [h0, hsum_le]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hgs_last_pos.le
  have hxt_sq : (x t : ℝ) ^ 2 ≤ (if q ≤ 16 then (15 : ℝ) else 89) ^ 2 := by
    calc (x t : ℝ) ^ 2 ≤ (∑ c : Fin k, y c ^ 2) * ∑ c : Fin k, pvec c ^ 2 := hcs
      _ ≤ ((1005 / 1000 : ℝ) / (gsSqQ B (a + q - 1) (by omega) : ℝ)) *
            ((1005 / 1000 : ℝ)⁻¹ * (if q ≤ 16 then (15 : ℝ) else 89) ^ 2 * (gsSqQ B (a + q - 1) (by omega) : ℝ)) :=
          mul_le_mul hy_sq hp_bd (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (if q ≤ 16 then (15 : ℝ) else 89) ^ 2 := by field_simp [hgs_last_pos.ne']
  have hnat_sq : ((x t).natAbs : ℝ) ^ 2 ≤ ((if q ≤ 16 then 15 else 89 : Nat) : ℝ) ^ 2 := by
    have h1 : ((x t).natAbs : ℝ) ^ 2 = (x t : ℝ) ^ 2 := by
      have hz : ((x t).natAbs : Int) ^ 2 = (x t) ^ 2 := Int.natAbs_sq _
      have hr := congrArg (fun z : Int => (z : ℝ)) hz
      simpa only [Int.cast_pow, Int.cast_natCast] using hr
    have h2 : ((if q ≤ 16 then 15 else 89 : Nat) : ℝ) = if q ≤ 16 then (15 : ℝ) else 89 := by split_ifs <;> norm_num
    rw [h1, h2]; exact hxt_sq
  have hnn : (0 : ℝ) ≤ ((if q ≤ 16 then 15 else 89 : Nat) : ℝ) := by positivity
  exact_mod_cast (show ((x t).natAbs : ℝ) ≤ ((if q ≤ 16 then 15 else 89 : Nat) : ℝ) by
    nlinarith only [hnat_sq, hnn, (Nat.cast_nonneg (x t).natAbs : (0 : ℝ) ≤ ((x t).natAbs : ℝ))])

end Submission.Tower
