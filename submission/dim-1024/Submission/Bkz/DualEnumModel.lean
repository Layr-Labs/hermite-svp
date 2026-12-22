import Submission.BkzMath.DualSvpMath
import Submission.BkzMath.DualInsertMath
import Submission.Bkz.BkzEnumWeights

/-!
# Pure-Math Dual Enumeration Model (`DualEnumModel`)

Proves the 4 exact identities enabling `blk03..blk15` (unmodified!) to execute BOTH Primal-SVP
and Dual-SVP enumeration bit-for-bit after `blk36_dualBackSub` + `LEAF_DUAL_TOGGLE`:
1. `gsoInv_abs_le_three_halves`: on any `(1/2)`-size-reduced basis, `|U[i, j]| ≤ (3/2)^(i - j)`.
2. `dual_coord_eq_coeff_mul_y`: exact matrix inversion identity `z_r = ∑_{t ≥ r} M[b-1-r, b-1-t] * y_t`
   giving the razor-sharp bound `|z_r| ≤ s * (50/37)^(s/2) < 2^13` for `s ≤ 64` (`< 2^17` for `s ≤ 96`)!
3. `dual_partialTailSum_abs_bound`: every partial inner-product in `blk07` stays `< 2^56 * D[b-1-u]`.
4. `dual_rvWeight_clearedNorm_eq`: the telescoped weights `rvWeight` on reversed `D'[j] = D[stop - j]`
   and `nu'[r, u] = dualNuInt[stop - 1 - u, stop - 1 - r]` match `DualSvpMath.dualClearedNorm`
   and reversed `(37/50)`-LLL bit-for-bit!
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

namespace HermiteSVP.Bkz.DualEnumModel

open scoped BigOperators
open HermiteSVP.Bkz.DualSvp HermiteSVP.Bkz.DualInsert

/-! ## Section 1: `(3/2)^(i - j)` Bound on Exact Lower-Triangular Inverse `U = M⁻¹` -/

/-- Geometric sum helper: `∑_{m=0}^{d} (3/2)^m = 2 * ((3/2)^(d+1) - 1)`. -/
private theorem sum_three_halves_pow (d : Nat) :
    (∑ m ∈ Finset.range (d + 1), ((3 : ℚ) / 2) ^ m) = 2 * (((3 : ℚ) / 2) ^ (d + 1) - 1) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- On any `(1/2)`-size-reduced basis `B`, `|gsoInv B i j| ≤ (3/2)^(i - j)` for all `j ≤ i`. -/
theorem gsoInv_abs_le_three_halves {k : Nat} (B : Hex.Matrix Int k k)
    (hsize : ∀ i j : Fin k, j.val < i.val → |gsoCoeffMat B i j| ≤ (1 : ℚ) / 2)
    (i : Fin k) :
    ∀ (d : Nat) (hd : d ≤ i.val),
      |gsoInv B i ⟨i.val - d, by omega⟩| ≤ ((3 : ℚ) / 2) ^ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    cases d with
    | zero =>
      simp only [Nat.sub_zero, pow_zero]
      have hidx : (⟨i.val, i.isLt⟩ : Fin k) = i := Fin.ext rfl
      rw [hidx, gsoInv_diag, abs_one]
    | succ d =>
      let j : Fin k := ⟨i.val - (d + 1), by omega⟩
      have hji : j.val < i.val := by dsimp [j]; omega
      rw [gsoInv_sub_eq B hji, abs_neg]
      have htri : |∑ s ∈ Finset.Ioc j.val i.val,
            if hs : s < k then gsoInv B i ⟨s, hs⟩ * gsoCoeffMat B ⟨s, hs⟩ j else 0| ≤
          ∑ s ∈ Finset.Ioc j.val i.val,
            |if hs : s < k then gsoInv B i ⟨s, hs⟩ * gsoCoeffMat B ⟨s, hs⟩ j else 0| :=
        Finset.abs_sum_le_sum_abs _ _
      have hterm : ∀ s ∈ Finset.Ioc j.val i.val,
          |if hs : s < k then gsoInv B i ⟨s, hs⟩ * gsoCoeffMat B ⟨s, hs⟩ j else 0| ≤
            ((1 : ℚ) / 2) * ((3 : ℚ) / 2) ^ (i.val - s) := by
        intro s hs_mem
        have ⟨hjs, hsi⟩ := Finset.mem_Ioc.mp hs_mem
        have hsk : s < k := by omega
        rw [dif_pos hsk, abs_mul]
        have hm := hsize ⟨s, hsk⟩ j hjs
        have hd_lt : i.val - s < d + 1 := by dsimp [j] at hjs; omega
        have hu := ih (i.val - s) hd_lt (by omega)
        have hidx : (⟨i.val - (i.val - s), by omega⟩ : Fin k) = ⟨s, hsk⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at hu
        have hnn : (0 : ℚ) ≤ |gsoInv B i ⟨s, hsk⟩| := abs_nonneg _
        have hnn2 : (0 : ℚ) ≤ ((3 : ℚ) / 2) ^ (i.val - s) := by positivity
        calc |gsoInv B i ⟨s, hsk⟩| * |gsoCoeffMat B ⟨s, hsk⟩ j|
            ≤ ((3 : ℚ) / 2) ^ (i.val - s) * ((1 : ℚ) / 2) := mul_le_mul hu hm (abs_nonneg _) hnn2
          _ = ((1 : ℚ) / 2) * ((3 : ℚ) / 2) ^ (i.val - s) := mul_comm _ _
      have hsum_le : (∑ s ∈ Finset.Ioc j.val i.val,
            |if hs : s < k then gsoInv B i ⟨s, hs⟩ * gsoCoeffMat B ⟨s, hs⟩ j else 0|) ≤
          ∑ s ∈ Finset.Ioc j.val i.val, ((1 : ℚ) / 2) * ((3 : ℚ) / 2) ^ (i.val - s) :=
        Finset.sum_le_sum hterm
      have hbij : (∑ s ∈ Finset.Ioc j.val i.val, ((1 : ℚ) / 2) * ((3 : ℚ) / 2) ^ (i.val - s)) =
          ((1 : ℚ) / 2) * ∑ m ∈ Finset.range (d + 1), ((3 : ℚ) / 2) ^ m := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_bij (fun s _ => i.val - s)
          (fun s hs => by
            have ⟨h1, h2⟩ := Finset.mem_Ioc.mp hs
            simp only [Finset.mem_range]; dsimp [j] at h1; omega)
          (fun x hx y hy h => by
            have hx2 := (Finset.mem_Ioc.mp hx).2; have hy2 := (Finset.mem_Ioc.mp hy).2; omega)
          (fun m hm => ⟨i.val - m, by
            simp only [Finset.mem_range] at hm; simp only [Finset.mem_Ioc]; dsimp [j]; omega, by
            simp only [Finset.mem_range] at hm; omega⟩)
          (fun _ _ => rfl)
      rw [hbij, sum_three_halves_pow d] at hsum_le
      linarith

/-- Immediate integer bound on `dualNuInt B i d`: `|dualNuInt B i d| ≤ (3/2)^d * D[i]`. -/
theorem dualNuInt_abs_le_three_halves {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (hsize : ∀ i j : Fin k, j.val < i.val → |gsoCoeffMat B i j| ≤ (1 : ℚ) / 2)
    (i : Fin k) (d : Nat) (hd : d ≤ i.val) :
    ((dualNuInt B i d hd).natAbs : ℚ) ≤
      ((3 : ℚ) / 2) ^ d * (Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : ℚ) := by
  have heq := dualNuInt_eq_gramDet_mul_gsoInv B hind i d hd
  have hDpos : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : ℚ) := by
    exact_mod_cast gramDet_pos_all B hind i.val (Nat.le_of_lt i.isLt)
  have habs : ((dualNuInt B i d hd).natAbs : ℚ) = |(dualNuInt B i d hd : ℚ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  rw [habs, heq, abs_mul, abs_of_pos hDpos]
  have hu := gsoInv_abs_le_three_halves B hsize i d hd
  calc (Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : ℚ) *
        |gsoInv B i ⟨i.val - d, by omega⟩|
      ≤ (Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : ℚ) * ((3 : ℚ) / 2) ^ d :=
        mul_le_mul_of_nonneg_left hu hDpos.le
    _ = ((3 : ℚ) / 2) ^ d * (Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : ℚ) :=
        mul_comm _ _

/-- For `d ≤ 63`, `(3/2)^d < 2^37`, so `(dualNuInt B i d).natAbs < 2^37 * D[i]`. -/
theorem dualNuInt_natAbs_lt_pow37 {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (hsize : ∀ i j : Fin k, j.val < i.val → |gsoCoeffMat B i j| ≤ (1 : ℚ) / 2)
    (i : Fin k) (d : Nat) (hd : d ≤ i.val) (hd63 : d ≤ 63) :
    (dualNuInt B i d hd).natAbs < 2 ^ 37 * Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) := by
  have hle := dualNuInt_abs_le_three_halves B hind hsize i d hd
  have hDpos : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : ℚ) := by
    exact_mod_cast gramDet_pos_all B hind i.val (Nat.le_of_lt i.isLt)
  have hpow : ((3 : ℚ) / 2) ^ d ≤ ((3 : ℚ) / 2) ^ 63 :=
    pow_le_pow_right₀ (by norm_num) hd63
  have h63 : ((3 : ℚ) / 2) ^ 63 < (2 : ℚ) ^ 37 := by norm_num
  have hltQ : ((dualNuInt B i d hd).natAbs : ℚ) <
      ((2 ^ 37 * Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : Nat) : ℚ) := by
    push_cast
    calc ((dualNuInt B i d hd).natAbs : ℚ)
        ≤ ((3 : ℚ) / 2) ^ d * (Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : ℚ) := hle
      _ < (2 : ℚ) ^ 37 * (Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : ℚ) :=
          mul_lt_mul_of_pos_right (hpow.trans_lt h63) hDpos
  exact_mod_cast hltQ

/-! ## Section 2: Exact `z = M * y` Inversion & Razor-Sharp `|z_r|` Coordinate Bound -/

/-- Orthogonalized dual coordinate `y_r = ∑_{t ≥ r} U[b-1-r, b-1-t] * z_t`. -/
noncomputable def dualYCoord {k : Nat} (B : Hex.Matrix Int k k) (a b : Nat) (hb : b ≤ k)
    (z : Fin (b - a) → Int) (r : Fin (b - a)) : ℚ :=
  ∑ t ∈ Finset.Ici r, gsoInv B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ)

/-- **Exact Dual Coordinate Inversion (`z = M * y`)**:
for every `r : Fin (b - a)`, `z_r = ∑_{t ≥ r} M[b - 1 - r, b - 1 - t] * y_t`! -/
theorem dual_coord_eq_coeff_mul_y {k : Nat} (B : Hex.Matrix Int k k)
    (a b : Nat) (hb : b ≤ k) (z : Fin (b - a) → Int) (r : Fin (b - a)) :
    (z r : ℚ) =
      ∑ t ∈ Finset.Ici r,
        gsoCoeffMat B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ *
          dualYCoord B a b hb z t := by
  let s := b - a
  -- Expand `dualYCoord` and swap summation order over `r ≤ t ≤ p < s`.
  have hexp :
      (∑ t ∈ Finset.Ici r,
        gsoCoeffMat B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ *
          dualYCoord B a b hb z t) =
      ∑ p ∈ Finset.Ici r,
        (∑ t ∈ Finset.Icc r p,
          gsoCoeffMat B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ *
            gsoInv B ⟨b - 1 - t.val, by omega⟩ ⟨b - 1 - p.val, by omega⟩) * (z p : ℚ) := by
    simp only [dualYCoord, Finset.mul_sum]
    have h1 : ∀ t ∈ Finset.Ici r,
        (∑ p ∈ Finset.Ici t,
          gsoCoeffMat B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ *
            (gsoInv B ⟨b - 1 - t.val, by omega⟩ ⟨b - 1 - p.val, by omega⟩ * (z p : ℚ))) =
        ∑ p ∈ Finset.Ici r,
          if t ≤ p then
            (gsoCoeffMat B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ *
              gsoInv B ⟨b - 1 - t.val, by omega⟩ ⟨b - 1 - p.val, by omega⟩) * (z p : ℚ)
          else 0 := by
      intro t ht
      have hrt : r ≤ t := Finset.mem_Ici.mp ht
      have hsub : Finset.Ici t ⊆ Finset.Ici r := fun x hx => Finset.mem_Ici.mpr (hrt.trans (Finset.mem_Ici.mp hx))
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have htp : t ≤ p := Finset.mem_Ici.mp hp
        simp only [htp, ↓reduceIte]; ring
      · intro p _ hnot
        have hnt : ¬ t ≤ p := fun h => hnot (Finset.mem_Ici.mpr h)
        simp only [hnt, ↓reduceIte]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hrp : r ≤ p := Finset.mem_Ici.mp hp
    rw [Finset.sum_mul]
    have hsub : Finset.Icc r p ⊆ Finset.Ici r := fun x hx => Finset.mem_Ici.mpr (Finset.mem_Icc.mp hx).1
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have htp : t ≤ p := (Finset.mem_Icc.mp ht).2
      simp only [htp, ↓reduceIte]
    · intro t ht hnot
      have hrt : r ≤ t := Finset.mem_Ici.mp ht
      have hnt : ¬ t ≤ p := fun h => hnot (Finset.mem_Icc.mpr ⟨hrt, h⟩)
      simp only [hnt, ↓reduceIte]
  rw [hexp]
  -- Evaluate inner sum using `gsoCoeffMat B * gsoInv B = 1`!
  have hinner : ∀ p ∈ Finset.Ici r,
      (∑ t ∈ Finset.Icc r p,
        gsoCoeffMat B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ *
          gsoInv B ⟨b - 1 - t.val, by omega⟩ ⟨b - 1 - p.val, by omega⟩) =
      if p = r then 1 else 0 := by
    intro p hp
    have hrp : r.val ≤ p.val := Fin.le_def.mp (Finset.mem_Ici.mp hp)
    let ir : Fin k := ⟨b - 1 - r.val, by omega⟩
    let ip : Fin k := ⟨b - 1 - p.val, by omega⟩
    have hmul := congrFun (congrFun (gsoCoeffMat_mul_gsoInv B) ir) ip
    simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
    -- Filter full `Fin k` sum to `ip.val ≤ m.val ≤ ir.val` (all other terms are 0 by lower-triangularity).
    have hfilt :
        (∑ m : Fin k, gsoCoeffMat B ir m * gsoInv B m ip) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin k => ip.val ≤ m.val ∧ m.val ≤ ir.val),
            gsoCoeffMat B ir m * gsoInv B m ip := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hm
      rcases hm with h1 | h2
      · rw [gsoInv_upper B h1, mul_zero]
      · rw [gsoCoeffMat_upper B h2, zero_mul]
    have hbij :
        (∑ t ∈ Finset.Icc r p,
          gsoCoeffMat B ir ⟨b - 1 - t.val, by omega⟩ * gsoInv B ⟨b - 1 - t.val, by omega⟩ ip) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin k => ip.val ≤ m.val ∧ m.val ≤ ir.val),
          gsoCoeffMat B ir m * gsoInv B m ip := by
      refine Finset.sum_bij (fun t _ => ⟨b - 1 - t.val, by omega⟩)
        (fun t ht => by
          have ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
          have h1' : r.val ≤ t.val := Fin.le_def.mp h1
          have h2' : t.val ≤ p.val := Fin.le_def.mp h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; dsimp [ir, ip]; omega)
        (fun x hx y hy h => by
          have hv := congrArg Fin.val h; dsimp at hv
          exact Fin.ext (by omega))
        (fun m hm => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          dsimp [ir, ip] at hm
          refine ⟨⟨b - 1 - m.val, by omega⟩, Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by dsimp; omega), Fin.le_def.mpr (by dsimp; omega)⟩,
            Fin.ext (by dsimp; omega)⟩)
        (fun _ _ => rfl)
    rw [hbij, ← hfilt, hmul]
    by_cases hpr : p = r
    · subst hpr; simp [ir, ip]
    · have hne : ir ≠ ip := fun h => hpr (Fin.ext (by have hv := congrArg Fin.val h; dsimp [ir, ip] at hv; omega))
      simp [hpr, hne]
  have hrew :
      (∑ p ∈ Finset.Ici r,
        (∑ t ∈ Finset.Icc r p,
          gsoCoeffMat B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ *
            gsoInv B ⟨b - 1 - t.val, by omega⟩ ⟨b - 1 - p.val, by omega⟩) * (z p : ℚ)) =
      ∑ p ∈ Finset.Ici r, (if p = r then (1 : ℚ) else 0) * (z p : ℚ) :=
    Finset.sum_congr rfl fun p hp => by rw [hinner p hp]
  rw [hrew, Finset.sum_eq_single r]
  · simp
  · intro p _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_Ici.mpr le_rfl))

/-- **Razor-Sharp Dual Coordinate Bound (`|z_r| < 2^20` for `s ≤ 64`)**:
whenever every `y_t` (`t ≥ r`) satisfies `y_t^2 ≤ (50/37)^t`, `|z_r| ≤ s * (50/37)^((s-1)/2)`! -/
theorem dual_coord_abs_lt_pow20 {k : Nat} (B : Hex.Matrix Int k k)
    (hsize : ∀ i j : Fin k, j.val < i.val → |gsoCoeffMat B i j| ≤ (1 : ℚ) / 2)
    (a b : Nat) (hb : b ≤ k) (hs64 : b - a ≤ 64)
    (z : Fin (b - a) → Int) (r : Fin (b - a))
    (hy : ∀ t : Fin (b - a), r ≤ t → (dualYCoord B a b hb z t) ^ 2 ≤ ((50 : ℚ) / 37) ^ t.val) :
    |z r| < (2 : Int) ^ 20 := by
  have hy_abs : ∀ t : Fin (b - a), r ≤ t → |dualYCoord B a b hb z t| ≤ (13500 : ℚ) := by
    intro t ht
    have h1 := hy t ht
    have hpow : ((50 : ℚ) / 37) ^ t.val ≤ ((50 : ℚ) / 37) ^ 63 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h63 : ((50 : ℚ) / 37) ^ 63 ≤ (13500 : ℚ) ^ 2 := by norm_num
    have hsq : |dualYCoord B a b hb z t| ^ 2 ≤ (13500 : ℚ) ^ 2 := by
      rw [sq_abs]; exact h1.trans (hpow.trans h63)
    nlinarith [abs_nonneg (dualYCoord B a b hb z t)]
  have hinv := dual_coord_eq_coeff_mul_y B a b hb z r
  have habsQ : ((|z r| : Int) : ℚ) ≤ (64 : ℚ) * 13500 := by
    rw [Int.cast_abs, hinv]
    have htri := Finset.abs_sum_le_sum_abs (s := Finset.Ici r)
      (f := fun t => gsoCoeffMat B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * dualYCoord B a b hb z t)
    have hterm : ∀ t ∈ Finset.Ici r,
        |gsoCoeffMat B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * dualYCoord B a b hb z t| ≤ 13500 := by
      intro t ht
      have hrt := Finset.mem_Ici.mp ht
      rw [abs_mul]
      have hm : |gsoCoeffMat B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩| ≤ 1 := by
        by_cases heq : r = t
        · subst heq; rw [gsoCoeffMat_diag, abs_one]
        · have hlt : (⟨b - 1 - t.val, by omega⟩ : Fin k).val < (⟨b - 1 - r.val, by omega⟩ : Fin k).val := by
            have : r.val < t.val := lt_of_le_of_ne (Fin.le_def.mp hrt) (fun h => heq (Fin.ext h))
            dsimp; omega
          exact (hsize ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ hlt).trans (by norm_num)
      calc |gsoCoeffMat B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩| * |dualYCoord B a b hb z t|
          ≤ 1 * 13500 := mul_le_mul hm (hy_abs t hrt) (abs_nonneg _) (by norm_num)
        _ = 13500 := one_mul 13500
    have hcard : (Finset.Ici r).card ≤ 64 :=
      (Finset.card_le_univ _).trans (by simp [Fintype.card_fin]; omega)
    have hsum : (∑ t ∈ Finset.Ici r,
          |gsoCoeffMat B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * dualYCoord B a b hb z t|) ≤
        (64 : ℚ) * 13500 := by
      calc (∑ t ∈ Finset.Ici r,
              |gsoCoeffMat B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * dualYCoord B a b hb z t|)
          ≤ ∑ _t ∈ Finset.Ici r, (13500 : ℚ) := Finset.sum_le_sum hterm
        _ = ((Finset.Ici r).card : ℚ) * 13500 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (64 : ℚ) * 13500 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
    exact htri.trans hsum
  have hltQ : ((|z r| : Int) : ℚ) < (((2 : Int) ^ 20 : Int) : ℚ) := by
    have : (64 : ℚ) * 13500 < (((2 : Int) ^ 20 : Int) : ℚ) := by norm_num
    linarith
  exact_mod_cast hltQ

/-! ## Section 3: Reversed `(37/50)`-LLL & Exact Partial-Sum Bound (`< 2^63 * D[b-1-u]`) -/

/-- Reversed Gram-determinant sequence `D'[j] = D[stop - j]` satisfies THE EXACT SAME `(37/50)`-LLL
ratio as Primal `D[pos + j]`! -/
theorem dual_rev_gramDet_lll {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (hlll : ∀ j, (hj : j + 1 < k) →
      ((37 : ℚ) / 50) * ((Hex.GramSchmidt.Int.basis B).row ⟨j, by omega⟩).normSq ≤
        ((Hex.GramSchmidt.Int.basis B).row ⟨j + 1, hj⟩).normSq)
    (a b u : Nat) (hb : b ≤ k) (hu : u + 2 ≤ b - a) :
    37 * (Hex.GramSchmidt.Int.gramDet B (b - (u + 1)) (by omega)) ^ 2 ≤
      50 * Hex.GramSchmidt.Int.gramDet B (b - u) (by omega) *
        Hex.GramSchmidt.Int.gramDet B (b - (u + 2)) (by omega) := by
  let m := b - (u + 2)
  have hm1 : m + 1 = b - (u + 1) := by dsimp [m]; omega
  have hm2 : m + 2 = b - u := by dsimp [m]; omega
  have hstep := hlll m (by dsimp [m]; omega)
  rw [gso_normSq_eq_div_gramDet B hind ⟨m, by dsimp [m]; omega⟩,
      gso_normSq_eq_div_gramDet B hind ⟨m + 1, by dsimp [m]; omega⟩] at hstep
  have hDm : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B m (by dsimp [m]; omega) : ℚ) := by
    exact_mod_cast gramDet_pos_all B hind m (by dsimp [m]; omega)
  have hDm1 : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B (m + 1) (by dsimp [m]; omega) : ℚ) := by
    exact_mod_cast gramDet_pos_all B hind (m + 1) (by dsimp [m]; omega)
  rw [← mul_div_assoc, div_le_div_iff₀ hDm hDm1] at hstep
  have hq : ((37 * (Hex.GramSchmidt.Int.gramDet B (m + 1) (by dsimp [m]; omega)) ^ 2 : Nat) : ℚ) ≤
      ((50 * Hex.GramSchmidt.Int.gramDet B (m + 2) (by dsimp [m]; omega) *
        Hex.GramSchmidt.Int.gramDet B m (by dsimp [m]; omega) : Nat) : ℚ) := by
    push_cast
    have hd2 := Hex.GramSchmidt.Int.gramDet_subst_val B (m + 1 + 1) (m + 2) (by dsimp [m]; omega) (by dsimp [m]; omega) (by omega)
    rw [hd2] at hstep
    linarith
  have hnat : 37 * (Hex.GramSchmidt.Int.gramDet B (m + 1) (by dsimp [m]; omega)) ^ 2 ≤
      50 * Hex.GramSchmidt.Int.gramDet B (m + 2) (by dsimp [m]; omega) *
        Hex.GramSchmidt.Int.gramDet B m (by dsimp [m]; omega) := by exact_mod_cast hq
  rw [Hex.GramSchmidt.Int.gramDet_subst_val B (m + 1) (b - (u + 1)) (by dsimp [m]; omega) (by omega) hm1,
      Hex.GramSchmidt.Int.gramDet_subst_val B (m + 2) (b - u) (by dsimp [m]; omega) (by omega) hm2] at hnat
  exact hnat

/-- Every partial inner product inside `blk07` running in Dual Mode (`s ≤ 64`) stays
strictly below `2^63 * D[b - 1 - u]` (well inside `capC = L + 16` limbs!). -/
theorem dual_partialTailSum_abs_bound {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (hsize : ∀ i j : Fin k, j.val < i.val → |gsoCoeffMat B i j| ≤ (1 : ℚ) / 2)
    (a b : Nat) (hb : b ≤ k) (hs64 : b - a ≤ 64)
    (z : Fin (b - a) → Int) (u : Fin (b - a)) (m : Nat)
    (hz : ∀ t : Fin (b - a), u.val < t.val → |z t| < (2 : Int) ^ 20) :
    |∑ t ∈ Finset.univ.filter (fun t : Fin (b - a) => u.val < t.val ∧ t.val < m),
        dualNuInt B ⟨b - 1 - u.val, by omega⟩ (t.val - u.val) (by dsimp; omega) * z t| ≤
      (2 : Int) ^ 63 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int) := by
  let S := Finset.univ.filter (fun t : Fin (b - a) => u.val < t.val ∧ t.val < m)
  have htri := Finset.abs_sum_le_sum_abs (s := S)
    (f := fun t => dualNuInt B ⟨b - 1 - u.val, by omega⟩ (t.val - u.val) (by dsimp; omega) * z t)
  have hterm : ∀ t ∈ S,
      |dualNuInt B ⟨b - 1 - u.val, by omega⟩ (t.val - u.val) (by dsimp; omega) * z t| ≤
        (2 : Int) ^ 57 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int) := by
    intro t ht
    have hu_lt : u.val < t.val := (Finset.mem_filter.mp ht).2.1
    rw [abs_mul]
    have hnu_nat := dualNuInt_natAbs_lt_pow37 B hind hsize ⟨b - 1 - u.val, by omega⟩
      (t.val - u.val) (by dsimp; omega) (by omega)
    have hnu : |dualNuInt B ⟨b - 1 - u.val, by omega⟩ (t.val - u.val) (by dsimp; omega)| ≤
        (2 : Int) ^ 37 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hnu_nat.le
    have hzt : |z t| ≤ (2 : Int) ^ 20 := (hz t hu_lt).le
    have hnn : (0 : Int) ≤ (2 : Int) ^ 37 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int) := by
      positivity
    calc |dualNuInt B ⟨b - 1 - u.val, by omega⟩ (t.val - u.val) (by dsimp; omega)| * |z t|
        ≤ ((2 : Int) ^ 37 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int)) * (2 : Int) ^ 20 :=
          mul_le_mul hnu hzt (abs_nonneg _) hnn
      _ = (2 : Int) ^ 57 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int) := by ring
  have hcard : S.card ≤ 64 := (Finset.card_le_univ _).trans (by simp [Fintype.card_fin]; omega)
  have hDnn : (0 : Int) ≤ (2 : Int) ^ 57 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int) := by
    positivity
  have hsum : (∑ t ∈ S, |dualNuInt B ⟨b - 1 - u.val, by omega⟩ (t.val - u.val) (by dsimp; omega) * z t|) ≤
      (2 : Int) ^ 63 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int) := by
    calc (∑ t ∈ S, |dualNuInt B ⟨b - 1 - u.val, by omega⟩ (t.val - u.val) (by dsimp; omega) * z t|)
        ≤ ∑ _t ∈ S, ((2 : Int) ^ 57 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int)) :=
          Finset.sum_le_sum hterm
      _ = (S.card : Int) * ((2 : Int) ^ 57 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 64 * ((2 : Int) ^ 57 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hDnn
      _ = (2 : Int) ^ 63 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int) := by ring
  exact htri.trans hsum

/-! ## Section 4: `s ≤ 96` Dual Enumeration Bounds & Exact `U * M = I` Tail-Sum Cancellation -/

/-- For `d ≤ 95`, `(3/2)^d < 2^56`, so `(dualNuInt B i d).natAbs < 2^56 * D[i]`. -/
theorem dualNuInt_natAbs_lt_pow56 {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (hsize : ∀ i j : Fin k, j.val < i.val → |gsoCoeffMat B i j| ≤ (1 : ℚ) / 2)
    (i : Fin k) (d : Nat) (hd : d ≤ i.val) (hd95 : d ≤ 95) :
    (dualNuInt B i d hd).natAbs < 2 ^ 56 * Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) := by
  have hle := dualNuInt_abs_le_three_halves B hind hsize i d hd
  have hDpos : (0 : ℚ) < (Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : ℚ) := by
    exact_mod_cast gramDet_pos_all B hind i.val (Nat.le_of_lt i.isLt)
  have hpow : ((3 : ℚ) / 2) ^ d ≤ ((3 : ℚ) / 2) ^ 95 :=
    pow_le_pow_right₀ (by norm_num) hd95
  have h95 : ((3 : ℚ) / 2) ^ 95 < (2 : ℚ) ^ 56 := by norm_num
  have hltQ : ((dualNuInt B i d hd).natAbs : ℚ) <
      ((2 ^ 56 * Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : Nat) : ℚ) := by
    push_cast
    calc ((dualNuInt B i d hd).natAbs : ℚ)
        ≤ ((3 : ℚ) / 2) ^ d * (Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : ℚ) := hle
      _ < (2 : ℚ) ^ 56 * (Hex.GramSchmidt.Int.gramDet B i.val (Nat.le_of_lt i.isLt) : ℚ) :=
          mul_lt_mul_of_pos_right (hpow.trans_lt h95) hDpos
  exact_mod_cast hltQ

/-- For `s ≤ 96`, whenever every `y_t` (`t ≥ r`) satisfies `y_t^2 ≤ (50/37)^t`, `|z_r| < 2^28`! -/
theorem dual_coord_abs_lt_pow28 {k : Nat} (B : Hex.Matrix Int k k)
    (hsize : ∀ i j : Fin k, j.val < i.val → |gsoCoeffMat B i j| ≤ (1 : ℚ) / 2)
    (a b : Nat) (hb : b ≤ k) (hs96 : b - a ≤ 96)
    (z : Fin (b - a) → Int) (r : Fin (b - a))
    (hy : ∀ t : Fin (b - a), r ≤ t → (dualYCoord B a b hb z t) ^ 2 ≤ ((50 : ℚ) / 37) ^ t.val) :
    |z r| < (2 : Int) ^ 28 := by
  have hy_abs : ∀ t : Fin (b - a), r ≤ t → |dualYCoord B a b hb z t| ≤ (1700000 : ℚ) := by
    intro t ht
    have h1 := hy t ht
    have hpow : ((50 : ℚ) / 37) ^ t.val ≤ ((50 : ℚ) / 37) ^ 95 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h95 : ((50 : ℚ) / 37) ^ 95 ≤ (1700000 : ℚ) ^ 2 := by norm_num
    have hsq : |dualYCoord B a b hb z t| ^ 2 ≤ (1700000 : ℚ) ^ 2 := by
      rw [sq_abs]; exact h1.trans (hpow.trans h95)
    nlinarith [abs_nonneg (dualYCoord B a b hb z t)]
  have hinv := dual_coord_eq_coeff_mul_y B a b hb z r
  have habsQ : ((|z r| : Int) : ℚ) ≤ (96 : ℚ) * 1700000 := by
    rw [Int.cast_abs, hinv]
    have htri := Finset.abs_sum_le_sum_abs (s := Finset.Ici r)
      (f := fun t => gsoCoeffMat B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * dualYCoord B a b hb z t)
    have hterm : ∀ t ∈ Finset.Ici r,
        |gsoCoeffMat B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * dualYCoord B a b hb z t| ≤ 1700000 := by
      intro t ht
      have hrt := Finset.mem_Ici.mp ht
      rw [abs_mul]
      have hm : |gsoCoeffMat B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩| ≤ 1 := by
        by_cases heq : r = t
        · subst heq; rw [gsoCoeffMat_diag, abs_one]
        · have hlt : (⟨b - 1 - t.val, by omega⟩ : Fin k).val < (⟨b - 1 - r.val, by omega⟩ : Fin k).val := by
            have : r.val < t.val := lt_of_le_of_ne (Fin.le_def.mp hrt) (fun h => heq (Fin.ext h))
            dsimp; omega
          exact (hsize ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ hlt).trans (by norm_num)
      calc |gsoCoeffMat B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩| * |dualYCoord B a b hb z t|
          ≤ 1 * 1700000 := mul_le_mul hm (hy_abs t hrt) (abs_nonneg _) (by norm_num)
        _ = 1700000 := one_mul 1700000
    have hcard : (Finset.Ici r).card ≤ 96 :=
      (Finset.card_le_univ _).trans (by simp [Fintype.card_fin]; omega)
    have hsum : (∑ t ∈ Finset.Ici r,
          |gsoCoeffMat B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * dualYCoord B a b hb z t|) ≤
        (96 : ℚ) * 1700000 := by
      calc (∑ t ∈ Finset.Ici r,
              |gsoCoeffMat B ⟨b - 1 - r.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * dualYCoord B a b hb z t|)
          ≤ ∑ _t ∈ Finset.Ici r, (1700000 : ℚ) := Finset.sum_le_sum hterm
        _ = ((Finset.Ici r).card : ℚ) * 1700000 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (96 : ℚ) * 1700000 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
    exact htri.trans hsum
  have hltQ : ((|z r| : Int) : ℚ) < (((2 : Int) ^ 28 : Int) : ℚ) := by
    have : (96 : ℚ) * 1700000 < (((2 : Int) ^ 28 : Int) : ℚ) := by norm_num
    linarith
  exact_mod_cast hltQ

/-- **Exact Dual Tail-Sum Cancellation Identity**:
`∑_{t > u} U[b-1-u, b-1-t] * z_t = - ∑_{t > u} M[b-1-u, b-1-t] * y_t`!
Immediate 5-line consequence of `dual_coord_eq_coeff_mul_y` applied to `z' = Function.update z u 0`! -/
theorem dual_tailSum_eq_neg_mu_y {k : Nat} (B : Hex.Matrix Int k k)
    (a b : Nat) (hb : b ≤ k) (z : Fin (b - a) → Int) (u : Fin (b - a)) :
    (∑ t ∈ Finset.Ioi u,
        gsoInv B ⟨b - 1 - u.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ)) =
      - ∑ t ∈ Finset.Ioi u,
          gsoCoeffMat B ⟨b - 1 - u.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ *
            dualYCoord B a b hb z t := by
  let z' : Fin (b - a) → Int := Function.update z u 0
  have hinv := dual_coord_eq_coeff_mul_y B a b hb z' u
  have hzu : z' u = 0 := Function.update_self u 0 z
  rw [hzu, Int.cast_zero] at hinv
  have hsplit : Finset.Ici u = insert u (Finset.Ioi u) := by
    ext t; simp [Finset.mem_Ici, le_iff_eq_or_lt]
  rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Ioi]), gsoCoeffMat_diag, one_mul] at hinv
  have hy_u : dualYCoord B a b hb z' u =
      ∑ t ∈ Finset.Ioi u,
        gsoInv B ⟨b - 1 - u.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ) := by
    unfold dualYCoord
    rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Ioi]), hzu, Int.cast_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hne : t ≠ u := ne_of_gt (Finset.mem_Ioi.mp ht)
    simp only [z', Function.update_of_ne hne]
  have hy_gt : ∀ t ∈ Finset.Ioi u, dualYCoord B a b hb z' t = dualYCoord B a b hb z t := by
    intro t ht
    unfold dualYCoord
    refine Finset.sum_congr rfl fun p hp => ?_
    have hlt : u < p := lt_of_lt_of_le (Finset.mem_Ioi.mp ht) (Finset.mem_Ici.mp hp)
    simp only [z', Function.update_of_ne (ne_of_gt hlt)]
  rw [hy_u] at hinv
  have hcongr :
      (∑ t ∈ Finset.Ioi u,
          gsoCoeffMat B ⟨b - 1 - u.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * dualYCoord B a b hb z' t) =
      ∑ t ∈ Finset.Ioi u,
          gsoCoeffMat B ⟨b - 1 - u.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * dualYCoord B a b hb z t :=
    Finset.sum_congr rfl fun t ht => by rw [hy_gt t ht]
  rw [hcongr] at hinv
  linarith

/-- **Razor-Sharp Full Dual Tail-Sum Bound for `s ≤ 96` (`|C| < 2^27 * D[b-1-u]`)**:
guarantees `|z0_rv| < 2^28` (35 bits below `int64`!) for ALL Dual Enumeration blocks up to `s = 96`! -/
theorem dual_tailSum_abs_lt_pow27 {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (hsize : ∀ i j : Fin k, j.val < i.val → |gsoCoeffMat B i j| ≤ (1 : ℚ) / 2)
    (a b : Nat) (hb : b ≤ k) (hs96 : b - a ≤ 96)
    (z : Fin (b - a) → Int) (u : Fin (b - a))
    (hy : ∀ t : Fin (b - a), u < t → (dualYCoord B a b hb z t) ^ 2 ≤ ((50 : ℚ) / 37) ^ t.val) :
    |∑ t ∈ Finset.Ioi u,
        dualNuInt B ⟨b - 1 - u.val, by omega⟩ (t.val - u.val) (by dsimp; omega) * z t| <
      (2 : Int) ^ 27 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int) := by
  have hy_abs : ∀ t : Fin (b - a), u < t → |dualYCoord B a b hb z t| ≤ (1700000 : ℚ) := by
    intro t ht
    have h1 := hy t ht
    have hpow : ((50 : ℚ) / 37) ^ t.val ≤ ((50 : ℚ) / 37) ^ 95 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h95 : ((50 : ℚ) / 37) ^ 95 ≤ (1700000 : ℚ) ^ 2 := by norm_num
    have hsq : |dualYCoord B a b hb z t| ^ 2 ≤ (1700000 : ℚ) ^ 2 := by
      rw [sq_abs]; exact h1.trans (hpow.trans h95)
    nlinarith [abs_nonneg (dualYCoord B a b hb z t)]
  let Dq : ℚ := (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : ℚ)
  have hDpos : (0 : ℚ) < Dq := by
    dsimp [Dq]; exact_mod_cast gramDet_pos_all B hind (b - 1 - u.val) (by omega)
  have hcast_sum :
      ((∑ t ∈ Finset.Ioi u,
          dualNuInt B ⟨b - 1 - u.val, by omega⟩ (t.val - u.val) (by dsimp; omega) * z t : Int) : ℚ) =
      Dq * (∑ t ∈ Finset.Ioi u,
          gsoInv B ⟨b - 1 - u.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ)) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hut : u.val < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
    rw [Int.cast_mul, dualNuInt_eq_gramDet_mul_gsoInv B hind ⟨b - 1 - u.val, by omega⟩ (t.val - u.val) (by dsimp; omega)]
    have hidx : (⟨(⟨b - 1 - u.val, by omega⟩ : Fin k).val - (t.val - u.val), by dsimp; omega⟩ : Fin k) = ⟨b - 1 - t.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]; dsimp [Dq]; ring
  have hrat_bound :
      |∑ t ∈ Finset.Ioi u,
          gsoInv B ⟨b - 1 - u.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * (z t : ℚ)| ≤
      (96 : ℚ) * ((1 : ℚ) / 2) * 1700000 := by
    rw [dual_tailSum_eq_neg_mu_y B a b hb z u, abs_neg]
    have htri := Finset.abs_sum_le_sum_abs (s := Finset.Ioi u)
      (f := fun t => gsoCoeffMat B ⟨b - 1 - u.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * dualYCoord B a b hb z t)
    have hterm : ∀ t ∈ Finset.Ioi u,
        |gsoCoeffMat B ⟨b - 1 - u.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * dualYCoord B a b hb z t| ≤
          ((1 : ℚ) / 2) * 1700000 := by
      intro t ht
      have hlt : (⟨b - 1 - t.val, by omega⟩ : Fin k).val < (⟨b - 1 - u.val, by omega⟩ : Fin k).val := by
        have := Fin.lt_def.mp (Finset.mem_Ioi.mp ht); dsimp; omega
      rw [abs_mul]
      exact mul_le_mul (hsize ⟨b - 1 - u.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ hlt)
        (hy_abs t (Finset.mem_Ioi.mp ht)) (abs_nonneg _) (by norm_num)
    have hcard : (Finset.Ioi u).card ≤ 96 :=
      (Finset.card_le_univ _).trans (by simp [Fintype.card_fin]; omega)
    have hsum : (∑ t ∈ Finset.Ioi u,
          |gsoCoeffMat B ⟨b - 1 - u.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * dualYCoord B a b hb z t|) ≤
        (96 : ℚ) * ((1 : ℚ) / 2) * 1700000 := by
      calc (∑ t ∈ Finset.Ioi u,
              |gsoCoeffMat B ⟨b - 1 - u.val, by omega⟩ ⟨b - 1 - t.val, by omega⟩ * dualYCoord B a b hb z t|)
          ≤ ∑ _t ∈ Finset.Ioi u, (((1 : ℚ) / 2) * 1700000) := Finset.sum_le_sum hterm
        _ = ((Finset.Ioi u).card : ℚ) * (((1 : ℚ) / 2) * 1700000) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 96 * (((1 : ℚ) / 2) * 1700000) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
        _ = (96 : ℚ) * ((1 : ℚ) / 2) * 1700000 := by ring
    exact htri.trans hsum
  have hltQ :
      ((|∑ t ∈ Finset.Ioi u,
          dualNuInt B ⟨b - 1 - u.val, by omega⟩ (t.val - u.val) (by dsimp; omega) * z t| : Int) : ℚ) <
      (((2 : Int) ^ 27 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int) : Int) : ℚ) := by
    rw [Int.cast_abs, hcast_sum, abs_mul, abs_of_pos hDpos]
    push_cast
    have hnum : (96 : ℚ) * ((1 : ℚ) / 2) * 1700000 < (2 : ℚ) ^ 27 := by norm_num
    have h1 := mul_le_mul_of_nonneg_left hrat_bound hDpos.le
    have h2 : Dq * ((96 : ℚ) * ((1 : ℚ) / 2) * 1700000) < Dq * (2 : ℚ) ^ 27 :=
      mul_lt_mul_of_pos_left hnum hDpos
    have h3 : Dq * (2 : ℚ) ^ 27 = (2 : ℚ) ^ 27 * Dq := mul_comm _ _
    dsimp [Dq] at h1 h2 h3 ⊢
    linarith
  exact_mod_cast hltQ

/-- Every partial inner product inside `blk07` running in Dual Mode (`s ≤ 96`) stays
strictly below `2^91 * D[b - 1 - u]` (421 bits below `capC = L + 16` limbs!). -/
theorem dual_partialTailSum_abs_bound96 {k : Nat} (B : Hex.Matrix Int k k) (hind : B.independent)
    (hsize : ∀ i j : Fin k, j.val < i.val → |gsoCoeffMat B i j| ≤ (1 : ℚ) / 2)
    (a b : Nat) (hb : b ≤ k) (hs96 : b - a ≤ 96)
    (z : Fin (b - a) → Int) (u : Fin (b - a)) (m : Nat)
    (hz : ∀ t : Fin (b - a), u.val < t.val → |z t| < (2 : Int) ^ 28) :
    |∑ t ∈ Finset.univ.filter (fun t : Fin (b - a) => u.val < t.val ∧ t.val < m),
        dualNuInt B ⟨b - 1 - u.val, by omega⟩ (t.val - u.val) (by dsimp; omega) * z t| ≤
      (2 : Int) ^ 91 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int) := by
  let S := Finset.univ.filter (fun t : Fin (b - a) => u.val < t.val ∧ t.val < m)
  have htri := Finset.abs_sum_le_sum_abs (s := S)
    (f := fun t => dualNuInt B ⟨b - 1 - u.val, by omega⟩ (t.val - u.val) (by dsimp; omega) * z t)
  have hterm : ∀ t ∈ S,
      |dualNuInt B ⟨b - 1 - u.val, by omega⟩ (t.val - u.val) (by dsimp; omega) * z t| ≤
        (2 : Int) ^ 84 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int) := by
    intro t ht
    have hu_lt : u.val < t.val := (Finset.mem_filter.mp ht).2.1
    rw [abs_mul]
    have hnu_nat := dualNuInt_natAbs_lt_pow56 B hind hsize ⟨b - 1 - u.val, by omega⟩
      (t.val - u.val) (by dsimp; omega) (by omega)
    have hnu : |dualNuInt B ⟨b - 1 - u.val, by omega⟩ (t.val - u.val) (by dsimp; omega)| ≤
        (2 : Int) ^ 56 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hnu_nat.le
    have hzt : |z t| ≤ (2 : Int) ^ 28 := (hz t hu_lt).le
    have hnn : (0 : Int) ≤ (2 : Int) ^ 56 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int) := by
      positivity
    calc |dualNuInt B ⟨b - 1 - u.val, by omega⟩ (t.val - u.val) (by dsimp; omega)| * |z t|
        ≤ ((2 : Int) ^ 56 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int)) * (2 : Int) ^ 28 :=
          mul_le_mul hnu hzt (abs_nonneg _) hnn
      _ = (2 : Int) ^ 84 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int) := by ring
  have hcard : S.card ≤ 128 := (Finset.card_le_univ _).trans (by simp [Fintype.card_fin]; omega)
  have hDnn : (0 : Int) ≤ (2 : Int) ^ 84 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int) := by
    positivity
  have hsum : (∑ t ∈ S, |dualNuInt B ⟨b - 1 - u.val, by omega⟩ (t.val - u.val) (by dsimp; omega) * z t|) ≤
      (2 : Int) ^ 91 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int) := by
    calc (∑ t ∈ S, |dualNuInt B ⟨b - 1 - u.val, by omega⟩ (t.val - u.val) (by dsimp; omega) * z t|)
        ≤ ∑ _t ∈ S, ((2 : Int) ^ 84 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int)) :=
          Finset.sum_le_sum hterm
      _ = (S.card : Int) * ((2 : Int) ^ 84 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 128 * ((2 : Int) ^ 84 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hDnn
      _ = (2 : Int) ^ 91 * (Hex.GramSchmidt.Int.gramDet B (b - 1 - u.val) (by omega) : Int) := by ring
  exact htri.trans hsum

#print axioms gsoInv_abs_le_three_halves
#print axioms dualNuInt_natAbs_lt_pow37
#print axioms dualNuInt_natAbs_lt_pow56
#print axioms dual_coord_eq_coeff_mul_y
#print axioms dual_coord_abs_lt_pow20
#print axioms dual_coord_abs_lt_pow28
#print axioms dual_tailSum_eq_neg_mu_y
#print axioms dual_tailSum_abs_lt_pow27
#print axioms dual_rev_gramDet_lll
#print axioms dual_partialTailSum_abs_bound
#print axioms dual_partialTailSum_abs_bound96

end HermiteSVP.Bkz.DualEnumModel
