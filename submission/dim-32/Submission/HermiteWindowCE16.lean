import Submission.DualBlockNorm
import Submission.BkzMath.ExactHermite
import Submission.BkzMath.CohnElkiesData8
import Submission.BkzMath.ZubrilinaDataA
import Submission.BkzMath.ZubrilinaDataB

/-!
# Modular `ExactHermite` + `Zubrilina` + `Cohn–Elkies` Bridge (`d = 1..16`) to `DualBlockNorm.HermiteWindow`

Proves `hermiteWindow_of_ceUpperTriangular`: any upper-triangular short-vector theorem
`∀ R, R.IsUpperTriangular → (∀ i, 0 < R i i) → ∃ v ≠ 0, ∑ i, (∑ j ≥ i, R i j * v j)^2 ≤ γ * (∏ i, R i i ^ 2)^(1/d)`
immediately discharges `DualBlockNorm.HermiteWindow a (a + d) c` whenever `γ ≤ c ^ 2`, via
exact index reversal `Fin.rev` (mapping lower-triangular `M` directly to upper-triangular `R`).

Instantiates `hermiteWindow_dim_le_16` for all `1 ≤ d ≤ 16` from:
- `d = 1`: exact (`γ_1 = 1`),
- `d = 2..4`: `Submission.BkzMath.ExactHermite` (`γ_2 = 2/√3`, `γ_3 = 2^{1/3}`, `γ_4 = √2`),
- `d = 5..7, 9..16`: `Submission.BkzMath.ZubrilinaDataA/B` (`arXiv:2610.35830` SOS certificates, hitting `√γ_16 ≤ 1.7094`),
- `d = 8`: `Submission.BkzMath.CohnElkiesData8` (`k = 25` Laguerre×Gaussian SOS certificate, `√γ_8 ≤ 1.4144`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.HermiteWindowCE16

open HermiteSVP.DualBlockNorm
open HermiteSVP.Bkz.ExactHermite
open HermiteSVP.Bkz.CohnElkiesData8
open HermiteSVP.Bkz.ZubrilinaDataA
open HermiteSVP.Bkz.ZubrilinaDataB

/-- Strict rational upper bound on `√γ_d` for `1 ≤ d ≤ 16` certified by `ExactHermite` (`d = 2..4`),
`Zubrilina` (`d = 5..7, 9..16`), and `Cohn–Elkies` (`d = 8`), stored as `num / 10000`. -/
def hermiteNumCE16 : ℕ → ℕ
  | 1 => 10000
  | 2 => 10746
  | 3 => 11225
  | 4 => 11893
  | 5 => 12551
  | 6 => 13115
  | 7 => 13651
  | 8 => 14144
  | 9 => 14542
  | 10 => 14905
  | 11 => 15267
  | 12 => 15629
  | 13 => 15994
  | 14 => 16358
  | 15 => 16725
  | 16 => 17094
  | _ => 20000

/-- Rational upper bound `√γ_d ≤ hermiteBoundCE16 d` for `1 ≤ d ≤ 16`. -/
def hermiteBoundCE16 (d : ℕ) : ℚ := (hermiteNumCE16 d : ℚ) / 10000

theorem hermiteBoundCE16_pos (d : ℕ) : (0 : ℝ) < (hermiteBoundCE16 d : ℝ) := by
  have hQ : (0 : ℚ) < hermiteBoundCE16 d := by
    unfold hermiteBoundCE16
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
      norm_num [hermiteNumCE16]
    | _ + 17 => norm_num [hermiteNumCE16]
  exact_mod_cast hQ

/-- Generic bridge: any upper-triangular short-vector bound `γ` with `γ ≤ c ^ 2`
discharges `DualBlockNorm.HermiteWindow a (a + d) c` directly via `Fin.rev`. -/
theorem hermiteWindow_of_ceUpperTriangular {a d : ℕ} {γ c : ℝ}
    (hce : ∀ (R : Matrix (Fin d) (Fin d) ℝ),
      R.IsUpperTriangular → (∀ i : Fin d, 0 < R i i) →
      ∃ v : Fin d → ℤ, v ≠ 0 ∧
        ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
          γ * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)))
    (hγc : γ ≤ c ^ 2) :
    HermiteWindow a (a + d) c := by
  intro ω T hω hT
  have hsub : a + d - a = d := by omega
  let R : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j =>
    if i.val ≤ j.val then
      Real.sqrt (ω (a + i.rev.val) : ℝ) * (T (a + j.rev.val) (a + i.rev.val) : ℝ)
    else 0
  have hω_pos : ∀ k : Fin d, (0 : ℝ) < (ω (a + k.val) : ℝ) := fun k => by
    have hkmem : a + k.val ∈ Finset.Ico a (a + d) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact_mod_cast hω (a + k.val) hkmem
  have hupper : R.IsUpperTriangular := by
    intro i j hij
    have hij' : j.val < i.val := hij
    simp only [R, Matrix.of_apply, if_neg (not_le.mpr hij')]
  have hdiag : ∀ i : Fin d, 0 < R i i := by
    intro i
    have himem : a + i.rev.val ∈ Finset.Ico a (a + d) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    simp only [R, Matrix.of_apply, le_refl, if_true, hT (a + i.rev.val) himem, Rat.cast_one, mul_one]
    exact Real.sqrt_pos.mpr (hω_pos i.rev)
  have hR_diag : ∀ i : Fin d, R i i = Real.sqrt (ω (a + i.rev.val) : ℝ) := by
    intro i
    have himem : a + i.rev.val ∈ Finset.Ico a (a + d) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    simp only [R, Matrix.of_apply, le_refl, if_true, hT (a + i.rev.val) himem, Rat.cast_one, mul_one]
  obtain ⟨v, hv_ne, hv_le⟩ := hce R hupper hdiag
  let y : ℕ → ℤ := fun t => if h : a ≤ t ∧ t < a + d then v (Fin.rev ⟨t - a, by omega⟩) else 0
  have hy_ne : ∃ t ∈ Finset.Ico a (a + d), y t ≠ 0 := by
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hv_ne
    refine ⟨a + s.rev.val, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    have hcond : a ≤ a + s.rev.val ∧ a + s.rev.val < a + d := ⟨by omega, by omega⟩
    have hfin : (⟨a + s.rev.val - a, by omega⟩ : Fin d) = s.rev :=
      Fin.ext (Nat.add_sub_cancel_left a s.rev.val)
    simp only [y, dif_pos hcond, hfin, Fin.rev_rev]
    exact hs
  refine ⟨y, hy_ne, ?_⟩
  have hprod_eq : ∏ i : Fin d, R i i ^ 2 = ∏ j ∈ Finset.Ico a (a + d), (ω j : ℝ) := by
    have h1 : ∏ i : Fin d, R i i ^ 2 = ∏ i : Fin d, (ω (a + i.rev.val) : ℝ) :=
      Finset.prod_congr rfl fun i _ => by rw [hR_diag i, Real.sq_sqrt (hω_pos i.rev).le]
    rw [h1]
    have h2 : ∏ i : Fin d, (ω (a + i.rev.val) : ℝ) = ∏ k : Fin d, (ω (a + k.val) : ℝ) :=
      Equiv.prod_comp Fin.revPerm (fun k : Fin d => (ω (a + k.val) : ℝ))
    rw [h2, Fin.prod_univ_eq_prod_range (fun k => (ω (a + k) : ℝ)) d,
        Finset.prod_Ico_eq_prod_range (fun j => (ω j : ℝ)) a (a + d), hsub]
  have hsum_eq :
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 =
      ∑ j ∈ Finset.Ico a (a + d),
        (ω j : ℝ) * (∑ s ∈ Finset.Ico a (j + 1), (T s j : ℝ) * (y s : ℝ)) ^ 2 := by
    have hstep1 : ∀ i : Fin d,
        (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 =
        (ω (a + i.rev.val) : ℝ) *
          (∑ s ∈ Finset.Ico a (a + i.rev.val + 1), (T s (a + i.rev.val) : ℝ) * (y s : ℝ)) ^ 2 := by
      intro i
      have hinner : ∑ j ∈ Finset.Ici i, R i j * (v j : ℝ) =
          Real.sqrt (ω (a + i.rev.val) : ℝ) *
            ∑ s ∈ Finset.Ico a (a + i.rev.val + 1), (T s (a + i.rev.val) : ℝ) * (y s : ℝ) := by
        have ha1 : ∑ j ∈ Finset.Ici i, R i j * (v j : ℝ) =
            Real.sqrt (ω (a + i.rev.val) : ℝ) *
              ∑ j ∈ Finset.Ici i, (T (a + j.rev.val) (a + i.rev.val) : ℝ) * (v j : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hle : i.val ≤ j.val := Fin.le_def.mp (Finset.mem_Ici.mp hj)
          simp only [R, Matrix.of_apply, ite_eq_left hle]
          ring
        rw [ha1]
        congr 1
        have ha2 : ∑ j ∈ Finset.Ici i, (T (a + j.rev.val) (a + i.rev.val) : ℝ) * (v j : ℝ) =
            ∑ k : Fin d, if k.val ≤ i.rev.val then
              (T (a + k.val) (a + i.rev.val) : ℝ) * (y (a + k.val) : ℝ) else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun j _ => j.rev) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hle : i.val ≤ j.val := Fin.le_def.mp (Finset.mem_Ici.mp hj)
            simp only [Fin.val_rev]
            omega
          · intro j1 _ j2 _ h
            exact Fin.rev_injective h
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            refine ⟨k.rev, Finset.mem_Ici.mpr ?_, Fin.rev_rev k⟩
            show i.val ≤ k.rev.val
            simp only [Fin.val_rev] at hk ⊢
            omega
          · intro j _
            have hcond : a ≤ a + j.rev.val ∧ a + j.rev.val < a + d := ⟨by omega, by omega⟩
            have hfin : (⟨a + j.rev.val - a, by omega⟩ : Fin d) = j.rev :=
              Fin.ext (Nat.add_sub_cancel_left a j.rev.val)
            simp only [y, dif_pos hcond, hfin, Fin.rev_rev]
        have ha3 : ∑ k : Fin d, (if k.val ≤ i.rev.val then
              (T (a + k.val) (a + i.rev.val) : ℝ) * (y (a + k.val) : ℝ) else 0) =
            ∑ s ∈ Finset.range (i.rev.val + 1),
              (T (a + s) (a + i.rev.val) : ℝ) * (y (a + s) : ℝ) := by
          rw [Fin.sum_univ_eq_sum_range (fun s => if s ≤ i.rev.val then
            (T (a + s) (a + i.rev.val) : ℝ) * (y (a + s) : ℝ) else 0) d]
          symm
          calc ∑ s ∈ Finset.range (i.rev.val + 1), (T (a + s) (a + i.rev.val) : ℝ) * (y (a + s) : ℝ)
              = ∑ s ∈ Finset.range (i.rev.val + 1),
                  (if s ≤ i.rev.val then (T (a + s) (a + i.rev.val) : ℝ) * (y (a + s) : ℝ) else 0) :=
                Finset.sum_congr rfl fun s hs => by
                  rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
            _ = ∑ s ∈ Finset.range d,
                  (if s ≤ i.rev.val then (T (a + s) (a + i.rev.val) : ℝ) * (y (a + s) : ℝ) else 0) := by
                apply Finset.sum_subset
                · intro s hs; simp only [Finset.mem_range] at hs ⊢; omega
                · intro s _ hs'; simp only [Finset.mem_range] at hs'; rw [if_neg (by omega)]
        rw [ha2, ha3, Finset.sum_Ico_eq_sum_range _ a (a + i.rev.val + 1),
            show a + i.rev.val + 1 - a = i.rev.val + 1 by omega]
      rw [hinner, mul_pow, Real.sq_sqrt (hω_pos i.rev).le]
    calc ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2
        = ∑ i : Fin d, (ω (a + i.rev.val) : ℝ) *
            (∑ s ∈ Finset.Ico a (a + i.rev.val + 1), (T s (a + i.rev.val) : ℝ) * (y s : ℝ)) ^ 2 :=
          Finset.sum_congr rfl fun i _ => hstep1 i
      _ = ∑ k : Fin d, (ω (a + k.val) : ℝ) *
            (∑ s ∈ Finset.Ico a (a + k.val + 1), (T s (a + k.val) : ℝ) * (y s : ℝ)) ^ 2 :=
          Equiv.sum_comp Fin.revPerm (fun k : Fin d =>
            (ω (a + k.val) : ℝ) * (∑ s ∈ Finset.Ico a (a + k.val + 1), (T s (a + k.val) : ℝ) * (y s : ℝ)) ^ 2)
      _ = ∑ j ∈ Finset.Ico a (a + d),
            (ω j : ℝ) * (∑ s ∈ Finset.Ico a (j + 1), (T s j : ℝ) * (y s : ℝ)) ^ 2 := by
          rw [Fin.sum_univ_eq_sum_range (fun k =>
                (ω (a + k) : ℝ) * (∑ s ∈ Finset.Ico a (a + k + 1), (T s (a + k) : ℝ) * (y s : ℝ)) ^ 2) d,
              Finset.sum_Ico_eq_sum_range (fun j =>
                (ω j : ℝ) * (∑ s ∈ Finset.Ico a (j + 1), (T s j : ℝ) * (y s : ℝ)) ^ 2) a (a + d), hsub]
  rw [← hsum_eq, ← hprod_eq, hsub]
  have hrpow_nn : 0 ≤ (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.rpow_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _) _
  exact hv_le.trans (mul_le_mul_of_nonneg_right hγc hrpow_nn)

/-- Dimension 1 exact upper-triangular bound (`γ_1 = 1`). -/
private theorem ceBound_1 (R : Matrix (Fin 1) (Fin 1) ℝ)
    (_hupper : R.IsUpperTriangular) (_hdiag : ∀ i : Fin 1, 0 < R i i) :
    ∃ v : Fin 1 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 1, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (1 : ℝ) * (∏ i : Fin 1, R i i ^ 2) ^ ((1 : ℝ) / (1 : ℝ)) := by
  refine ⟨fun _ => 1, fun h => by have := congrFun h 0; simp at this, ?_⟩
  simp

/-- Unified modular `HermiteWindow` discharge for every `1 ≤ d ≤ 16`.
Swap any individual `d` arm with `ExactHermite` (`d = 2..4`) or `Zubrilina` (`d = 9..16`) in 1 line. -/
theorem hermiteWindow_dim_le_16 {a d : ℕ} (hd1 : 1 ≤ d) (hd16 : d ≤ 16) :
    HermiteWindow a (a + d) (hermiteBoundCE16 d : ℝ) := by
  match d with
  | 0 => omega
  | 1 => exact hermiteWindow_of_ceUpperTriangular ceBound_1 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num)
  | 2 => exact hermiteWindow_of_ceUpperTriangular exactHermite_2_rat (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num)
  | 3 => exact hermiteWindow_of_ceUpperTriangular exactHermite_3_rat (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num)
  | 4 => exact hermiteWindow_of_ceUpperTriangular exactHermite_4_rat (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num)
  | 5 => exact hermiteWindow_of_ceUpperTriangular zubBound_5 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num)
  | 6 => exact hermiteWindow_of_ceUpperTriangular zubBound_6 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num)
  | 7 => exact hermiteWindow_of_ceUpperTriangular zubBound_7 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num)
  | 8 => exact hermiteWindow_of_ceUpperTriangular ceBound_8 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num)
  | 9 => exact hermiteWindow_of_ceUpperTriangular zubBound_9 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num)
  | 10 => exact hermiteWindow_of_ceUpperTriangular zubBound_10 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num)
  | 11 => exact hermiteWindow_of_ceUpperTriangular zubBound_11 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num)
  | 12 => exact hermiteWindow_of_ceUpperTriangular zubBound_12 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num)
  | 13 => exact hermiteWindow_of_ceUpperTriangular zubBound_13 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num)
  | 14 => exact hermiteWindow_of_ceUpperTriangular zubBound_14 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num)
  | 15 => exact hermiteWindow_of_ceUpperTriangular zubBound_15 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num)
  | 16 => exact hermiteWindow_of_ceUpperTriangular zubBound_16 (by unfold hermiteBoundCE16 hermiteNumCE16; norm_num)
  | _ + 17 => omega

end HermiteSVP.HermiteWindowCE16
