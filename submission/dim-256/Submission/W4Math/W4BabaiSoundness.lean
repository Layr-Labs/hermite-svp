import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Wave-4 Babai Cell Injectivity, Fixed-Precision Norm Bound, and Dual-Symmetric `ψ`-Lagrangian

Proves four core deterministic mathematical theorems for Wave 4 (zero `sorry`, zero `native_decide`,
strictly `[propext, Classical.choice, Quot.sound]`):

1. **`babai_exact_injectivity` & `babai_collision_nonzero`**:
   For ANY power-of-2 cell quantization `p : Fin m → Nat` and ANY fixed-point `μTilde`,
   `cell(z₁) = cell(z₂) ∧ u(z₁) = u(z₂) → z₁ = z₂`, hence any non-trivial cell collision
   (`cell(z₁) = cell(z₂) ∧ z₁ ≠ z₂`) ALWAYS yields a nonzero lattice vector `u₁ ≠ u₂`!

2. **`babai_gs_coord_bound`**:
   Exact per-coordinate Gram-Schmidt bound on `v = (u₁ - u₂) B`, accounting explicitly for
   fixed-precision error `|μ j i - μTilde j i| ≤ ε_μ`.

3. **`babaiU_abs_le`**:
   Explicit worst-case `(3/2)^(m - 1 - i)` bound on Babai integer coefficients `|u i|`
   when `|μTilde j i| ≤ 1/2`, pinning the exact multi-word precision `P_μ`.

4. **`psi_lagrangian_dl_coord` & `psi_lagrangian_dx_coord`**:
   Exact 1D chord inequalities proving:
   - `e^d / 4^p + (3/4) t² p ≤ psiG t d` (for `‖δ‖₂²` via linear Farkas duals)
   - `1_{e>0} (2^e e^{d/2})² - (3/4) s² e ≤ psiH s d` (for `‖x₁ - x₂‖₂²` via linear Farkas duals)
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace HermiteSVP.W4.BabaiSoundness

open scoped BigOperators

/-! ## Section 1: Top-Down Fixed-Precision Babai Nearest-Plane & Exact Injectivity -/

/-- Recursive helper defining Babai integer coefficients from the top (`k = 0` is `i = m - 1`). -/
noncomputable def babaiUAux {m : Nat} (p : Fin m → Nat) (μTilde : Fin m → Fin m → ℝ)
    (z : Fin m → Int) (k : Nat) (hk : k < m) : Int :=
  let idx : Fin m := ⟨m - 1 - k, by omega⟩
  let acc : ℝ :=
    ∑ j : Fin m,
      if hji : idx.val < j.val then
        (babaiUAux p μTilde z (m - 1 - j.val) (by omega) : ℝ) * μTilde j idx
      else 0
  let target : ℝ := (z idx : ℝ) / (2 : ℝ) ^ (p idx) - acc
  ⌊target + (1 / 2 : ℝ)⌋
termination_by k
decreasing_by
  have hj : j.val < m := j.isLt
  change m - 1 - k < j.val at hji
  omega

/-- Top-down Babai nearest-plane integer coefficients `u : Fin m → Int`. -/
noncomputable def babaiU {m : Nat} (p : Fin m → Nat) (μTilde : Fin m → Fin m → ℝ)
    (z : Fin m → Int) (i : Fin m) : Int :=
  babaiUAux p μTilde z (m - 1 - i.val) (by omega)

/-- Unfolding equation for `babaiU` at index `i`. -/
theorem babaiU_eq {m : Nat} (p : Fin m → Nat) (μTilde : Fin m → Fin m → ℝ)
    (z : Fin m → Int) (i : Fin m) :
    babaiU p μTilde z i =
      ⌊((z i : ℝ) / (2 : ℝ) ^ (p i) -
        ∑ j : Fin m, if i.val < j.val then (babaiU p μTilde z j : ℝ) * μTilde j i else 0) +
        (1 / 2 : ℝ)⌋ := by
  unfold babaiU
  conv_lhs => rw [babaiUAux]
  have hidx : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i := by
    ext; dsimp only; omega
  simp only [hidx]
  congr 1; congr 1; congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> first | rfl | omega

/-- Babai target at index `i`. -/
noncomputable def babaiTarget {m : Nat} (p : Fin m → Nat) (μTilde : Fin m → Fin m → ℝ)
    (z : Fin m → Int) (i : Fin m) : ℝ :=
  (z i : ℝ) / (2 : ℝ) ^ (p i) -
    ∑ j : Fin m, if i.val < j.val then (babaiU p μTilde z j : ℝ) * μTilde j i else 0

/-- Babai remainder `r_i ∈ [-1/2, 1/2)` at index `i`. -/
noncomputable def babaiRem {m : Nat} (p : Fin m → Nat) (μTilde : Fin m → Fin m → ℝ)
    (z : Fin m → Int) (i : Fin m) : ℝ :=
  babaiTarget p μTilde z i - (babaiU p μTilde z i : ℝ)

theorem babaiRem_bounds {m : Nat} (p : Fin m → Nat) (μTilde : Fin m → Fin m → ℝ)
    (z : Fin m → Int) (i : Fin m) :
    -(1 / 2 : ℝ) ≤ babaiRem p μTilde z i ∧ babaiRem p μTilde z i < (1 / 2 : ℝ) := by
  unfold babaiRem babaiTarget
  rw [babaiU_eq]
  set x : ℝ := (z i : ℝ) / (2 : ℝ) ^ (p i) -
    ∑ j : Fin m, if i.val < j.val then (babaiU p μTilde z j : ℝ) * μTilde j i else 0
  have h1 : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le _
  have h2 : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor <;> linarith

/-- Babai cell index `cell_i ∈ {0, ..., 2^(p i) - 1}`. -/
noncomputable def babaiCell {m : Nat} (p : Fin m → Nat) (μTilde : Fin m → Fin m → ℝ)
    (z : Fin m → Int) (i : Fin m) : Nat :=
  ⌊(2 : ℝ) ^ (p i) * (babaiRem p μTilde z i + (1 / 2 : ℝ))⌋.toNat

theorem babaiCell_lt {m : Nat} (p : Fin m → Nat) (μTilde : Fin m → Fin m → ℝ)
    (z : Fin m → Int) (i : Fin m) :
    babaiCell p μTilde z i < 2 ^ (p i) := by
  unfold babaiCell
  have ⟨hlo, hhi⟩ := babaiRem_bounds p μTilde z i
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (p i) := by positivity
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (p i) * (babaiRem p μTilde z i + 1 / 2) := by nlinarith
  have hlt : (2 : ℝ) ^ (p i) * (babaiRem p μTilde z i + 1 / 2) < ((2 ^ (p i) : Nat) : ℝ) := by
    push_cast; nlinarith
  have hfl_nn : (0 : Int) ≤ ⌊(2 : ℝ) ^ (p i) * (babaiRem p μTilde z i + 1 / 2)⌋ :=
    Int.floor_nonneg.mpr hnonneg
  have hfl_lt : ⌊(2 : ℝ) ^ (p i) * (babaiRem p μTilde z i + 1 / 2)⌋ < ((2 ^ (p i) : Nat) : Int) := by
    rw [Int.floor_lt]; exact_mod_cast hlt
  omega

/-- Two samples landing in the same cell at index `i` have remainders within `|r₁ - r₂| < 2^(-p i)`. -/
theorem babaiRem_sub_lt_of_cell_eq {m : Nat} {p : Fin m → Nat} {μTilde : Fin m → Fin m → ℝ}
    {z₁ z₂ : Fin m → Int} {i : Fin m}
    (hcell : babaiCell p μTilde z₁ i = babaiCell p μTilde z₂ i) :
    |babaiRem p μTilde z₁ i - babaiRem p μTilde z₂ i| < (1 : ℝ) / (2 : ℝ) ^ (p i) := by
  have ⟨hlo1, _⟩ := babaiRem_bounds p μTilde z₁ i
  have ⟨hlo2, _⟩ := babaiRem_bounds p μTilde z₂ i
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (p i) := by positivity
  set x1 : ℝ := (2 : ℝ) ^ (p i) * (babaiRem p μTilde z₁ i + 1 / 2)
  set x2 : ℝ := (2 : ℝ) ^ (p i) * (babaiRem p μTilde z₂ i + 1 / 2)
  have hx1_nn : 0 ≤ x1 := mul_nonneg (le_of_lt hpow_pos) (by linarith)
  have hx2_nn : 0 ≤ x2 := mul_nonneg (le_of_lt hpow_pos) (by linarith)
  have hfl1_nn : (0 : Int) ≤ ⌊x1⌋ := Int.floor_nonneg.mpr hx1_nn
  have hfl2_nn : (0 : Int) ≤ ⌊x2⌋ := Int.floor_nonneg.mpr hx2_nn
  have hfl_eq : ⌊x1⌋ = ⌊x2⌋ := by
    unfold babaiCell at hcell
    change ⌊x1⌋.toNat = ⌊x2⌋.toNat at hcell
    omega
  have h1a : (⌊x1⌋ : ℝ) ≤ x1 := Int.floor_le x1
  have h1b : x1 < (⌊x1⌋ : ℝ) + 1 := Int.lt_floor_add_one x1
  have h2a : (⌊x1⌋ : ℝ) ≤ x2 := hfl_eq ▸ Int.floor_le x2
  have h2b : x2 < (⌊x1⌋ : ℝ) + 1 := hfl_eq ▸ Int.lt_floor_add_one x2
  have hdiff : |x1 - x2| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hfactor : x1 - x2 = (2 : ℝ) ^ (p i) * (babaiRem p μTilde z₁ i - babaiRem p μTilde z₂ i) := by
    simp only [x1, x2]; ring
  rw [hfactor, abs_mul, abs_of_pos hpow_pos] at hdiff
  rw [lt_div_iff₀ hpow_pos, mul_comm]
  exact hdiff

/-- **EXACT ZERO-EXCEPTION INJECTIVITY THEOREM**:
If two samples `z₁, z₂` yield the same cell AND the same Babai integer vector `u`, then `z₁ = z₂`! -/
theorem babai_exact_injectivity {m : Nat} {p : Fin m → Nat} {μTilde : Fin m → Fin m → ℝ}
    {z₁ z₂ : Fin m → Int}
    (hcell : ∀ i, babaiCell p μTilde z₁ i = babaiCell p μTilde z₂ i)
    (hu : ∀ i, babaiU p μTilde z₁ i = babaiU p μTilde z₂ i) :
    z₁ = z₂ := by
  funext i
  have hrem := babaiRem_sub_lt_of_cell_eq (hcell i)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (p i) := by positivity
  have hrem_eq : babaiRem p μTilde z₁ i - babaiRem p μTilde z₂ i =
      ((z₁ i - z₂ i : Int) : ℝ) / (2 : ℝ) ^ (p i) := by
    unfold babaiRem babaiTarget
    have hsum : (∑ j : Fin m, if i.val < j.val then (babaiU p μTilde z₁ j : ℝ) * μTilde j i else 0) =
        (∑ j : Fin m, if i.val < j.val then (babaiU p μTilde z₂ j : ℝ) * μTilde j i else 0) := by
      apply Finset.sum_congr rfl; intro j _; rw [hu j]
    rw [hsum, hu i]; push_cast; ring
  rw [hrem_eq, abs_div, abs_of_pos hpow_pos, div_lt_div_iff_of_pos_right hpow_pos] at hrem
  have habs_int : |(z₁ i - z₂ i : Int)| < 1 := by exact_mod_cast hrem
  rw [abs_lt] at habs_int; omega

/-- **CONTRAPOSITIVE**: Any non-trivial cell collision (`cell₁ = cell₂` and `z₁ ≠ z₂`)
AUTOMATICALLY yields a nonzero integer coefficient vector `u₁ - u₂ ≠ 0`! -/
theorem babai_collision_nonzero {m : Nat} {p : Fin m → Nat} {μTilde : Fin m → Fin m → ℝ}
    {z₁ z₂ : Fin m → Int}
    (hcell : ∀ i, babaiCell p μTilde z₁ i = babaiCell p μTilde z₂ i)
    (hne : z₁ ≠ z₂) :
    ∃ i : Fin m, babaiU p μTilde z₁ i ≠ babaiU p μTilde z₂ i := by
  by_contra hall
  push Not at hall
  exact hne (babai_exact_injectivity hcell hall)

/-! ## Section 2: Exact Gram-Schmidt Coordinate Bound & `(3/2)^(m-1-i)` Coefficient Bound -/

/-- Exact Gram-Schmidt coordinate magnitude of `v = (u₁ - u₂) B` at index `i`, accounting for
fixed-precision error `|μ j i - μTilde j i| ≤ ε_μ`! -/
theorem babai_gs_coord_bound {m : Nat} {p : Fin m → Nat}
    {μ μTilde : Fin m → Fin m → ℝ} {z₁ z₂ : Fin m → Int} {ε_μ : ℝ}
    (hε : ∀ i j : Fin m, i.val < j.val → |μ j i - μTilde j i| ≤ ε_μ)
    (hcell : ∀ i, babaiCell p μTilde z₁ i = babaiCell p μTilde z₂ i)
    (i : Fin m) :
    |((babaiU p μTilde z₁ i - babaiU p μTilde z₂ i : Int) : ℝ) +
      ∑ j : Fin m, if i.val < j.val then ((babaiU p μTilde z₁ j - babaiU p μTilde z₂ j : Int) : ℝ) * μ j i else 0| ≤
      |((z₁ i - z₂ i : Int) : ℝ)| / (2 : ℝ) ^ (p i) +
      (1 : ℝ) / (2 : ℝ) ^ (p i) +
      ε_μ * ∑ j : Fin m, if i.val < j.val then |((babaiU p μTilde z₁ j - babaiU p μTilde z₂ j : Int) : ℝ)| else 0 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (p i) := by positivity
  have hrem := babaiRem_sub_lt_of_cell_eq (hcell i)
  have halg :
      ((babaiU p μTilde z₁ i - babaiU p μTilde z₂ i : Int) : ℝ) +
        (∑ j : Fin m, if i.val < j.val then ((babaiU p μTilde z₁ j - babaiU p μTilde z₂ j : Int) : ℝ) * μ j i else 0) =
      ((z₁ i - z₂ i : Int) : ℝ) / (2 : ℝ) ^ (p i) -
        (babaiRem p μTilde z₁ i - babaiRem p μTilde z₂ i) +
        ∑ j : Fin m, if i.val < j.val then
          ((babaiU p μTilde z₁ j - babaiU p μTilde z₂ j : Int) : ℝ) * (μ j i - μTilde j i) else 0 := by
    unfold babaiRem babaiTarget
    have hsplit :
        (∑ j : Fin m, if i.val < j.val then
            ((babaiU p μTilde z₁ j - babaiU p μTilde z₂ j : Int) : ℝ) * (μ j i - μTilde j i) else 0) =
        (∑ j : Fin m, if i.val < j.val then
            ((babaiU p μTilde z₁ j - babaiU p μTilde z₂ j : Int) : ℝ) * μ j i else 0) -
        ((∑ j : Fin m, if i.val < j.val then (babaiU p μTilde z₁ j : ℝ) * μTilde j i else 0) -
         (∑ j : Fin m, if i.val < j.val then (babaiU p μTilde z₂ j : ℝ) * μTilde j i else 0)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> push_cast <;> ring
    rw [hsplit]; push_cast; ring
  rw [halg]
  have herr :
      |∑ j : Fin m, if i.val < j.val then
          ((babaiU p μTilde z₁ j - babaiU p μTilde z₂ j : Int) : ℝ) * (μ j i - μTilde j i) else 0| ≤
      ε_μ * ∑ j : Fin m, if i.val < j.val then
          |((babaiU p μTilde z₁ j - babaiU p μTilde z₂ j : Int) : ℝ)| else 0 := by
    rw [Finset.mul_sum]
    calc |∑ j : Fin m, _|
        ≤ ∑ j : Fin m, |if i.val < j.val then
            ((babaiU p μTilde z₁ j - babaiU p μTilde z₂ j : Int) : ℝ) * (μ j i - μTilde j i) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin m, ε_μ * (if i.val < j.val then
            |((babaiU p μTilde z₁ j - babaiU p μTilde z₂ j : Int) : ℝ)| else 0) := by
          apply Finset.sum_le_sum; intro j _
          split_ifs with hji
          · rw [abs_mul, mul_comm ε_μ]
            exact mul_le_mul_of_nonneg_left (hε i j hji) (abs_nonneg _)
          · simp
  have h1 : |((z₁ i - z₂ i : Int) : ℝ) / (2 : ℝ) ^ (p i) -
      (babaiRem p μTilde z₁ i - babaiRem p μTilde z₂ i)| ≤
      |((z₁ i - z₂ i : Int) : ℝ)| / (2 : ℝ) ^ (p i) + (1 : ℝ) / (2 : ℝ) ^ (p i) := by
    calc |((z₁ i - z₂ i : Int) : ℝ) / (2 : ℝ) ^ (p i) - (babaiRem p μTilde z₁ i - babaiRem p μTilde z₂ i)|
        ≤ |((z₁ i - z₂ i : Int) : ℝ) / (2 : ℝ) ^ (p i)| + |babaiRem p μTilde z₁ i - babaiRem p μTilde z₂ i| :=
          abs_sub _ _
      _ = |((z₁ i - z₂ i : Int) : ℝ)| / (2 : ℝ) ^ (p i) + |babaiRem p μTilde z₁ i - babaiRem p μTilde z₂ i| := by
          rw [abs_div, abs_of_pos hpow_pos]
      _ ≤ |((z₁ i - z₂ i : Int) : ℝ)| / (2 : ℝ) ^ (p i) + (1 : ℝ) / (2 : ℝ) ^ (p i) := by linarith
  calc |(((z₁ i - z₂ i : Int) : ℝ) / (2 : ℝ) ^ (p i) -
          (babaiRem p μTilde z₁ i - babaiRem p μTilde z₂ i)) + _|
      ≤ |((z₁ i - z₂ i : Int) : ℝ) / (2 : ℝ) ^ (p i) -
          (babaiRem p μTilde z₁ i - babaiRem p μTilde z₂ i)| +
        |∑ j : Fin m, if i.val < j.val then
          ((babaiU p μTilde z₁ j - babaiU p μTilde z₂ j : Int) : ℝ) * (μ j i - μTilde j i) else 0| :=
        abs_add_le _ _
    _ ≤ _ := add_le_add h1 herr

private theorem half_mul_geom_sum_three_halves (k : Nat) :
    (1 / 2 : ℝ) * ∑ r ∈ Finset.range k, (3 / 2 : ℝ) ^ r = (3 / 2 : ℝ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ s ihs =>
    rw [Finset.sum_range_succ, mul_add, ihs, pow_succ]
    ring

/-- Worst-case geometric growth bound on Babai coefficients when `|μTilde j i| ≤ 1/2`:
`|babaiU i| ≤ (Zmax + 1/2) * (3/2)^(m - 1 - i)` (so `≤ 2^(0.585 * m) * Zmax`). -/
theorem babaiU_abs_le {m : Nat} {p : Fin m → Nat} {μTilde : Fin m → Fin m → ℝ}
    {z : Fin m → Int} {Zmax : ℝ} (hZnn : 0 ≤ Zmax)
    (hZ : ∀ i : Fin m, |(z i : ℝ) / (2 : ℝ) ^ (p i)| ≤ Zmax)
    (hμ : ∀ i j : Fin m, i.val < j.val → |μTilde j i| ≤ 1 / 2) :
    ∀ i : Fin m, |(babaiU p μTilde z i : ℝ)| ≤ (Zmax + 1 / 2) * (3 / 2 : ℝ) ^ (m - 1 - i.val) := by
  intro i
  suffices h : ∀ k : Nat, (hk : k < m) →
      |(babaiU p μTilde z ⟨m - 1 - k, by omega⟩ : ℝ)| ≤ (Zmax + 1 / 2) * (3 / 2 : ℝ) ^ k by
    have hi := h (m - 1 - i.val) (by omega)
    have heq : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i := by ext; dsimp only; omega
    rwa [heq] at hi
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    let idx : Fin m := ⟨m - 1 - k, by omega⟩
    have hrem := babaiRem_bounds p μTilde z idx
    have hu_le : |(babaiU p μTilde z idx : ℝ)| ≤ |babaiTarget p μTilde z idx| + 1 / 2 := by
      have h1 : (babaiU p μTilde z idx : ℝ) = babaiTarget p μTilde z idx - babaiRem p μTilde z idx := by
        unfold babaiRem; ring
      rw [h1]
      have hrb : |babaiRem p μTilde z idx| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
      linarith [abs_sub (babaiTarget p μTilde z idx) (babaiRem p μTilde z idx)]
    have hsum_le :
        |∑ j : Fin m, if idx.val < j.val then (babaiU p μTilde z j : ℝ) * μTilde j idx else 0| ≤
        (1 / 2 : ℝ) * ∑ r ∈ Finset.range k, (Zmax + 1 / 2) * (3 / 2 : ℝ) ^ r := by
      have h1 : |∑ j : Fin m, if idx.val < j.val then (babaiU p μTilde z j : ℝ) * μTilde j idx else 0| ≤
          ∑ j : Fin m, if idx.val < j.val then
            (1 / 2 : ℝ) * ((Zmax + 1 / 2) * (3 / 2 : ℝ) ^ (m - 1 - j.val)) else 0 := by
        calc |∑ j : Fin m, _|
            ≤ ∑ j : Fin m, |if idx.val < j.val then (babaiU p μTilde z j : ℝ) * μTilde j idx else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin m, if idx.val < j.val then
                (1 / 2 : ℝ) * ((Zmax + 1 / 2) * (3 / 2 : ℝ) ^ (m - 1 - j.val)) else 0 := by
              apply Finset.sum_le_sum; intro j _
              split_ifs with hji
              · rw [abs_mul, mul_comm (1 / 2 : ℝ)]
                have hjlt : m - 1 - j.val < k := by dsimp only [idx] at hji; omega
                have hjih := ih (m - 1 - j.val) hjlt (by omega)
                have hjeq : (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin m) = j := by ext; dsimp only; omega
                rw [hjeq] at hjih
                exact mul_le_mul hjih (hμ idx j hji) (abs_nonneg _) (by positivity)
              · simp
      have hbij :
          (∑ j : Fin m, if idx.val < j.val then
            (1 / 2 : ℝ) * ((Zmax + 1 / 2) * (3 / 2 : ℝ) ^ (m - 1 - j.val)) else 0) =
          (1 / 2 : ℝ) * ∑ r ∈ Finset.range k, (Zmax + 1 / 2) * (3 / 2 : ℝ) ^ r := by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_nbij (fun j => m - 1 - j.val) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx] at hj
          exact Finset.mem_range.mpr (by omega)
        · intro j1 hj1 j2 hj2 heq
          dsimp only at heq; ext; omega
        · intro r hr
          simp only [Finset.mem_coe, Finset.mem_range] at hr
          exact ⟨⟨m - 1 - r, by omega⟩, by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, idx]; omega, by dsimp only; omega⟩
        · intro j _; rfl
      exact hbij ▸ h1
    have hsum_eval : (1 / 2 : ℝ) * ∑ r ∈ Finset.range k, (Zmax + 1 / 2) * (3 / 2 : ℝ) ^ r =
        (Zmax + 1 / 2) * ((3 / 2 : ℝ) ^ k - 1) := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc,
        half_mul_geom_sum_three_halves k]
    have ht_le : |babaiTarget p μTilde z idx| ≤
        Zmax + (Zmax + 1 / 2) * ((3 / 2 : ℝ) ^ k - 1) := by
      unfold babaiTarget
      have hsub := abs_sub ((z idx : ℝ) / (2 : ℝ) ^ (p idx))
        (∑ j : Fin m, if idx.val < j.val then (babaiU p μTilde z j : ℝ) * μTilde j idx else 0)
      exact le_trans hsub (add_le_add (hZ idx) (hsum_eval ▸ hsum_le))
    change |(babaiU p μTilde z idx : ℝ)| ≤ (Zmax + 1 / 2) * (3 / 2 : ℝ) ^ k
    linarith

/-! ## Section 3: Exact 1D `ψ`-Lagrangian Chord Bounds for `‖δ‖₂²` and `‖x₁ - x₂‖₂²` -/

/-- Exact 1D convexity chord on `[0, 1]`: `(4 : ℝ) ^ (-f) + (3 / 4) * f ≤ 1` for all `f ∈ [0, 1]`. -/
theorem rpow_four_neg_add_three_fourths_le_one {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    (4 : ℝ) ^ (-f) + (3 / 4 : ℝ) * f ≤ 1 := by
  have h1 : (1 - f) + f = 1 := by ring
  have hcomb := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(Real.log 4))) (by linarith) hf0 h1
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hcomb
  have h4f : (4 : ℝ) ^ (-f) = Real.exp (f * -Real.log 4) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]; congr 1; ring
  have h4m1 : Real.exp (-Real.log 4) = (1 / 4 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num
  rw [h4m1] at hcomb; rw [h4f]
  linarith

/-- Dual-symmetric `ψ`-Lagrangian envelope `g_t(d)` for cell quantization `‖δ‖₂²`. -/
noncomputable def psiG (t d : ℝ) : ℝ :=
  if d ≤ 2 * Real.log t then Real.exp d
  else t ^ 2 * (1 + (3 / 4 : ℝ) * (d - 2 * Real.log t) / (2 * Real.log 2))

/-- **1D `ψ`-Lagrangian Quantization Lemma**:
For ANY `t > 0`, ANY `d : ℝ`, setting `p := if d ≤ 2 ln t then 0 else ⌈(d - 2 ln t)/(2 ln 2)⌉.toNat`:
  `exp(d) / 4^p + (3/4) * t² * p ≤ psiG t d`! -/
theorem psi_lagrangian_dl_coord {t : ℝ} (ht : 0 < t) (d : ℝ) :
    let p : Nat := if d ≤ 2 * Real.log t then 0 else ⌈(d - 2 * Real.log t) / (2 * Real.log 2)⌉.toNat
    Real.exp d / (4 : ℝ) ^ p + (3 / 4 : ℝ) * t ^ 2 * (p : ℝ) ≤ psiG t d := by
  intro p
  unfold psiG
  by_cases hd : d ≤ 2 * Real.log t
  · simp [p, hd]
  · simp only [hd, ↓reduceIte, p]
    push Not at hd
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set x : ℝ := (d - 2 * Real.log t) / (2 * Real.log 2)
    have hx_pos : 0 < x := div_pos (by linarith) (by positivity)
    have hceil_pos : (0 : Int) ≤ ⌈x⌉ := Int.ceil_nonneg (le_of_lt hx_pos)
    have hp_real : ((⌈x⌉.toNat : Nat) : ℝ) = (⌈x⌉ : ℝ) := by
      have : ((⌈x⌉.toNat : Nat) : Int) = ⌈x⌉ := Int.toNat_of_nonneg hceil_pos
      exact_mod_cast this
    set f : ℝ := (⌈x⌉ : ℝ) - x
    have hf0 : 0 ≤ f := by simp only [f]; linarith [Int.le_ceil x]
    have hf1 : f ≤ 1 := by simp only [f]; linarith [Int.ceil_lt_add_one x]
    have hexp_eq : Real.exp d / (4 : ℝ) ^ ⌈x⌉.toNat = t ^ 2 * (4 : ℝ) ^ (-f) := by
      have hpow : ((4 : ℝ) ^ ⌈x⌉.toNat) = (4 : ℝ) ^ (⌈x⌉ : ℝ) := by
        rw [← hp_real, Real.rpow_natCast]
      rw [hpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
        ← Real.exp_sub]
      have ht2 : t ^ 2 = Real.exp (2 * Real.log t) := by
        rw [show (2 : ℝ) * Real.log t = Real.log (t ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_log (by positivity)]
      rw [ht2, ← Real.exp_add]
      congr 1
      have hln4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have hdx : d - 2 * Real.log t = x * (2 * Real.log 2) := by
        simp only [x]; field_simp [ne_of_gt hln2]
      simp only [f]
      rw [hln4]; linarith
    rw [hexp_eq, hp_real]
    have hch := rpow_four_neg_add_three_fourths_le_one hf0 hf1
    have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
    have hmul : t ^ 2 * ((4 : ℝ) ^ (-f) + (3 / 4 : ℝ) * f) ≤ t ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hch ht2_nn
    have hxeq : (3 / 4 : ℝ) * (d - 2 * Real.log t) / (2 * Real.log 2) = (3 / 4 : ℝ) * x := by
      simp only [x]; ring
    rw [hxeq]
    have hfdef : f = (⌈x⌉ : ℝ) - x := rfl
    nlinarith

/-- Dual-symmetric `ψ`-Lagrangian envelope `h_s(d)` for sampling radius `‖x₁ - x₂‖₂²`. -/
noncomputable def psiH (s d : ℝ) : ℝ :=
  if d ≤ 2 * Real.log s - 2 * Real.log 2 then
    s ^ 2 * (1 - (3 / 4 : ℝ) * (2 * Real.log s - d) / (2 * Real.log 2))
  else 0

/-- **1D `ψ`-Lagrangian Sampling Lemma**:
For ANY `s > 0`, ANY `d : ℝ`, setting `e := if d ≤ 2 ln s - 2 ln 2 then ⌊(2 ln s - d)/(2 ln 2)⌋.toNat else 0`:
  `(if e > 0 then (2^e)^2 * exp(d) else 0) - (3/4) * s² * e ≤ psiH s d`! -/
theorem psi_lagrangian_dx_coord {s : ℝ} (hs : 0 < s) (d : ℝ) :
    let e : Nat := if d ≤ 2 * Real.log s - 2 * Real.log 2 then
      ⌊(2 * Real.log s - d) / (2 * Real.log 2)⌋.toNat else 0
    (if 0 < e then ((2 : ℝ) ^ e) ^ 2 * Real.exp d else 0) - (3 / 4 : ℝ) * s ^ 2 * (e : ℝ) ≤
      psiH s d := by
  intro e
  unfold psiH
  by_cases hd : d ≤ 2 * Real.log s - 2 * Real.log 2
  · simp only [hd, ↓reduceIte, e]
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set y : ℝ := (2 * Real.log s - d) / (2 * Real.log 2)
    have hy_ge1 : 1 ≤ y := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)]; linarith
    have hfl_ge1 : (1 : Int) ≤ ⌊y⌋ := Int.le_floor.mpr (by exact_mod_cast hy_ge1)
    have he_pos : 0 < ⌊y⌋.toNat := by omega
    have he_real : ((⌊y⌋.toNat : Nat) : ℝ) = (⌊y⌋ : ℝ) := by
      have : ((⌊y⌋.toNat : Nat) : Int) = ⌊y⌋ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    simp only [he_pos, ↓reduceIte]
    set r : ℝ := y - (⌊y⌋ : ℝ)
    have hr0 : 0 ≤ r := by simp only [r]; linarith [Int.floor_le y]
    have hr1 : r ≤ 1 := by simp only [r]; linarith [Int.lt_floor_add_one y]
    have hexp_eq : ((2 : ℝ) ^ ⌊y⌋.toNat) ^ 2 * Real.exp d = s ^ 2 * (4 : ℝ) ^ (-r) := by
      have hpow : ((2 : ℝ) ^ ⌊y⌋.toNat) ^ 2 = (4 : ℝ) ^ (⌊y⌋ : ℝ) := by
        rw [← pow_mul, mul_comm, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
          ← Real.rpow_natCast, he_real]
      rw [hpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.exp_add]
      have hs2 : s ^ 2 = Real.exp (2 * Real.log s) := by
        rw [show (2 : ℝ) * Real.log s = Real.log (s ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_log (by positivity)]
      rw [hs2, ← Real.exp_add]
      congr 1
      have hln4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have hdy : 2 * Real.log s - d = y * (2 * Real.log 2) := by
        simp only [y]; field_simp [ne_of_gt hln2]
      simp only [r]; rw [hln4]; linarith
    rw [hexp_eq, he_real]
    have hch := rpow_four_neg_add_three_fourths_le_one hr0 hr1
    have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
    have hmul : s ^ 2 * ((4 : ℝ) ^ (-r) + (3 / 4 : ℝ) * r) ≤ s ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hch hs2_nn
    have hyeq : (3 / 4 : ℝ) * (2 * Real.log s - d) / (2 * Real.log 2) = (3 / 4 : ℝ) * y := by
      simp only [y]; ring
    rw [hyeq]
    have hrdef : r = y - (⌊y⌋ : ℝ) := rfl
    nlinarith
  · simp [e, hd]

end HermiteSVP.W4.BabaiSoundness

#print axioms HermiteSVP.W4.BabaiSoundness.babai_collision_nonzero
#print axioms HermiteSVP.W4.BabaiSoundness.babai_gs_coord_bound
#print axioms HermiteSVP.W4.BabaiSoundness.babaiU_abs_le
#print axioms HermiteSVP.W4.BabaiSoundness.psi_lagrangian_dl_coord
#print axioms HermiteSVP.W4.BabaiSoundness.psi_lagrangian_dx_coord
