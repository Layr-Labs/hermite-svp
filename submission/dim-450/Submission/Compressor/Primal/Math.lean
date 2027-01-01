module

public import Submission.Compressor.Primal.MathCore
public import Mathlib.Algebra.Order.Round

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primal Basis Compression: Compensated Rounding, Fixed-Point Composition & End-to-End Transfer

Pure-Mathlib unconditional foundations (Sections 4–5) building on `Compressor.Primal.MathCore`:

4. **Tightened Upper-Triangular Compensated Rounding & Fixed-Point Error Composition:**
   - Sequential row-wise compensated rounding `Z = compRoundZ s A_approx` with
     `Z = (I + F_round) * (s • A_approx)`, upper-triangular `Z` and `F_round`,
     `|F_round i j| ≤ 1 / (2 * s * r_j)`, tightened Frobenius/operator norm bound
     `‖F_round‖₂ ≤ ‖F_round‖_F ≤ √(∑_{i ≤ j} (2 * s * r_j)⁻²)` (saving the `√2` factor
     and exact per-column sum), and entry caps `|Z_{ij}| ≤ H + k / 2` (and sharper
     size-reduced caps).
   - Fixed-point Cholesky + `isqrt` error composition: `A_approx = (I + E_fp) * A` gives
     `Z = (I + F_tot) * (s • A)` with `‖F_tot‖₂ ≤ η_round + η_fp + η_round * η_fp`, plus
     `isqrt_rel_err_of_sq_rel_err` and `fp_diag_left_err`.

5. **End-to-End Primal HSVP Transfer Theorems:**
   - `primal_hsvp_transfer`, `primal_hsvp_transfer_floor_fp`, and `primal_hsvp_transfer_of_qr`:
     any nonzero `z : Fin k → ℤ` with `‖Z *ᵥ z‖₂ ≤ γ * g(Z)` lifts via zero-padding to
     `A_orig *ᵥ pad(z) ≠ 0` with
     `‖A_orig *ᵥ pad(z)‖₂ ≤ ((1 + η) / (1 - η)) * (∏ d_i)^(1/k) * γ * g(A_orig)`.
-/

@[expose] public section

open Matrix
open scoped Matrix RealInnerProductSpace

namespace Compressor.Primal

/-! ## 4. Tightened Upper-Triangular Compensated Rounding & Fixed-Point Composition -/

/-- Structural recursion building the compensated rounding errors on columns `0 .. m - 1`
for a single target row `w : Fin k → ℝ`. -/
noncomputable def compErrAux {k : ℕ} (A : Square k) (w : Fin k → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | m + 1 =>
    let prev := compErrAux A w m
    fun j =>
      if j < m then prev j
      else if j = m then
        if hm : m < k then
          let u := w ⟨m, hm⟩ +
            ∑ l ∈ Finset.range m, prev l * (if hl : l < k then A ⟨l, hl⟩ ⟨m, hm⟩ else 0)
          ((round u : ℝ) - u) / A ⟨m, hm⟩ ⟨m, hm⟩
        else 0
      else 0

private theorem compErrAux_of_lt {k : ℕ} (A : Square k) (w : Fin k → ℝ)
    {m n j : ℕ} (hjm : j < m) (hmn : m ≤ n) :
    compErrAux A w n j = compErrAux A w m j := by
  induction hmn with
  | refl => rfl
  | step hle ih =>
    rename_i n'
    change (if j < n' then compErrAux A w n' j else _) = compErrAux A w m j
    rw [ite_eq_left (lt_of_lt_of_le hjm hle), ih]

/-- Compensated error `e_j` at column index `j : ℕ` for row `w`. -/
noncomputable def compErrNat {k : ℕ} (A : Square k) (w : Fin k → ℝ) (j : ℕ) : ℝ :=
  compErrAux A w (j + 1) j

/-- Compensated pre-rounding value `u_j = w_j + ∑_{l < j} e_l * A_{l j}`. -/
noncomputable def compRowU {k : ℕ} (A : Square k) (w : Fin k → ℝ) (j : Fin k) : ℝ :=
  w j + ∑ l : Fin j.val, compErrNat A w l.val * A ⟨l.val, l.isLt.trans j.isLt⟩ j

/-- Rounded integer entry `z_j = round(u_j)`. -/
noncomputable def compRowZ {k : ℕ} (A : Square k) (w : Fin k → ℝ) (j : Fin k) : ℤ :=
  round (compRowU A w j)

/-- Compensated column error `e_j = (z_j - u_j) / A_{j j}`. -/
noncomputable def compRowE {k : ℕ} (A : Square k) (w : Fin k → ℝ) (j : Fin k) : ℝ :=
  compErrNat A w j.val

theorem compRowE_eq {k : ℕ} (A : Square k) (w : Fin k → ℝ) (j : Fin k) :
    compRowE A w j = ((compRowZ A w j : ℝ) - compRowU A w j) / A j j := by
  unfold compRowE compErrNat compRowZ compRowU
  change (if j.val < j.val then _ else if j.val = j.val then
    if hm : j.val < k then
      let u := w ⟨j.val, hm⟩ +
        ∑ l ∈ Finset.range j.val,
          compErrAux A w j.val l * (if hl : l < k then A ⟨l, hl⟩ ⟨j.val, hm⟩ else 0)
      ((round u : ℝ) - u) / A ⟨j.val, hm⟩ ⟨j.val, hm⟩
    else 0 else 0) = _
  rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, dite_eq_left j.isLt]
  have hsum :
      (∑ l ∈ Finset.range j.val,
        compErrAux A w j.val l * (if hl : l < k then A ⟨l, hl⟩ j else 0)) =
      ∑ l : Fin j.val, compErrNat A w l.val * A ⟨l.val, l.isLt.trans j.isLt⟩ j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hlt : l.val < k := l.isLt.trans j.isLt
    rw [dite_eq_left hlt, compErrAux_of_lt A w (Nat.lt_succ_self l.val) l.isLt]
    rfl
  rw [hsum]

theorem compRowE_abs_le {k : ℕ} (A : Square k) (hpos : ∀ j, 0 < A j j)
    (w : Fin k → ℝ) (j : Fin k) :
    |compRowE A w j| ≤ 1 / (2 * A j j) := by
  rw [compRowE_eq, abs_div, abs_of_pos (hpos j)]
  have hr : |(compRowZ A w j : ℝ) - compRowU A w j| ≤ 1 / 2 := by
    simpa only [compRowZ, abs_sub_comm] using abs_sub_round (compRowU A w j)
  rw [show 1 / (2 * A j j) = (1 / 2) / A j j by ring]
  exact div_le_div_of_nonneg_right hr (hpos j).le

/-- Leading zeros in `w` produce exact zeros in `u`, `z`, and `e`. -/
theorem compRow_zero_prefix {k : ℕ} (A : Square k) (w : Fin k → ℝ) {i : Fin k}
    (hw : ∀ j : Fin k, j < i → w j = 0) :
    ∀ j : Fin k, j < i → compRowZ A w j = 0 ∧ compRowE A w j = 0 := by
  have hstrong : ∀ m : ℕ, ∀ (hm : m < k), m < i.val →
      compRowZ A w ⟨m, hm⟩ = 0 ∧ compRowE A w ⟨m, hm⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm hmi
      have hu : compRowU A w ⟨m, hm⟩ = 0 := by
        unfold compRowU
        rw [hw ⟨m, hm⟩ hmi, zero_add]
        refine Finset.sum_eq_zero fun l _ => ?_
        have hl : compErrNat A w l.val = 0 :=
          (ih l.val l.isLt (l.isLt.trans hm) (lt_trans l.isLt hmi)).2
        rw [hl, zero_mul]
      have hz : compRowZ A w ⟨m, hm⟩ = 0 := by
        simp only [compRowZ, hu, round_zero]
      have he : compRowE A w ⟨m, hm⟩ = 0 := by
        rw [compRowE_eq, hz, hu, Int.cast_zero, sub_zero, zero_div]
      exact ⟨hz, he⟩
  intro j hj
  exact hstrong j.val j.isLt hj

/-- Exact row compensation identity for an upper-triangular matrix `A`. -/
theorem compRow_identity {k : ℕ} (A : Square k) (htri : A.IsUpperTriangular)
    (hpos : ∀ j, 0 < A j j) (w : Fin k → ℝ) (j : Fin k) :
    w j + ∑ l : Fin k, compRowE A w l * A l j = (compRowZ A w j : ℝ) := by
  have hsplit : (∑ l : Fin k, compRowE A w l * A l j) =
      (∑ l : Fin j.val, compErrNat A w l.val * A ⟨l.val, l.isLt.trans j.isLt⟩ j) +
        compRowE A w j * A j j := by
    have hzero : ∀ l : Fin k, j < l → compRowE A w l * A l j = 0 := by
      intro l hjl
      rw [htri hjl, mul_zero]
    have hle_sum :
        (∑ l : Fin k, compRowE A w l * A l j) =
          ∑ l ∈ Finset.Iic j, compRowE A w l * A l j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
      exact hzero l (lt_of_not_ge (by simpa only [Finset.mem_Iic] using hl))
    rw [hle_sum]
    have hIic : Finset.Iic j = insert j (Finset.Iio j) := by
      ext l
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio, le_iff_eq_or_lt]
    rw [hIic, Finset.sum_insert Finset.notMem_Iio_self, add_comm]
    congr 1
    refine Finset.sum_bij (fun (l : Fin k) (hl : l ∈ Finset.Iio j) =>
        (⟨l.val, Fin.lt_def.mp (Finset.mem_Iio.mp hl)⟩ : Fin j.val))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin j.val → ℕ) h))
      (fun l _ => ⟨⟨l.val, l.isLt.trans j.isLt⟩, Finset.mem_Iio.mpr l.isLt, rfl⟩)
      (fun _ _ => rfl)
  rw [hsplit, ← add_assoc]
  change compRowU A w j + compRowE A w j * A j j = (compRowZ A w j : ℝ)
  rw [compRowE_eq, div_mul_cancel₀ _ (hpos j).ne']
  ring

/-- Compensated upper-triangular integer rounding `Z` of `s • A`. -/
noncomputable def compRoundZ {k : ℕ} (s : ℝ) (A : Square k) : IntMatrix k :=
  Matrix.of fun i j => compRowZ A (fun c => s * A i c) j

/-- Relative rounding perturbation matrix `F_round` satisfying
`castIntMatrix (compRoundZ s A) = (1 + compRoundF s A) * (s • A)`. -/
noncomputable def compRoundF {k : ℕ} (s : ℝ) (A : Square k) : Square k :=
  Matrix.of fun i j => compRowE A (fun c => s * A i c) j / s

theorem compRoundZ_isUpperTriangular {k : ℕ} (s : ℝ) (A : Square k)
    (htri : A.IsUpperTriangular) : (compRoundZ s A).IsUpperTriangular := by
  intro i j hij
  exact (compRow_zero_prefix A (fun c => s * A i c)
    (fun l hli => by rw [htri hli, mul_zero]) j hij).1

theorem compRoundF_isUpperTriangular {k : ℕ} (s : ℝ) (A : Square k)
    (htri : A.IsUpperTriangular) : (compRoundF s A).IsUpperTriangular := by
  intro i j hij
  have he : compRowE A (fun c => s * A i c) j = 0 :=
    (compRow_zero_prefix A (fun c => s * A i c)
      (fun l hli => by rw [htri hli, mul_zero]) j hij).2
  change compRowE A (fun c => s * A i c) j / s = 0
  rw [he, zero_div]

/-- Exact multiplicative perturbation identity `Z = (I + F_round) * (s • A)`. -/
theorem compRound_eq {k : ℕ} {s : ℝ} (hs : s ≠ 0) (A : Square k)
    (htri : A.IsUpperTriangular) (hpos : ∀ j, 0 < A j j) :
    castIntMatrix (compRoundZ s A) = (1 + compRoundF s A) * (s • A) := by
  ext i j
  rw [add_mul, one_mul]
  change (compRowZ A (fun c => s * A i c) j : ℝ) =
    s * A i j + ∑ l : Fin k, (compRowE A (fun c => s * A i c) l / s) * (s * A l j)
  rw [← compRow_identity A htri hpos (fun c => s * A i c) j]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp [hs]

/-- Entrywise perturbation bound `|F_round i j| ≤ 1 / (2 * s * A j j)`. -/
theorem compRoundF_abs_le {k : ℕ} {s : ℝ} (hs : 0 < s) (A : Square k)
    (hpos : ∀ j, 0 < A j j) (i j : Fin k) :
    |compRoundF s A i j| ≤ 1 / (2 * s * A j j) := by
  change |compRowE A (fun c => s * A i c) j / s| ≤ _
  rw [abs_div, abs_of_pos hs]
  refine (div_le_div_of_nonneg_right (compRowE_abs_le A hpos _ j) hs.le).trans_eq ?_
  rw [div_div]
  ring

/-- Tightened upper-triangular operator & Frobenius norm bound:
`‖F_round‖₂ ≤ ‖F_round‖_F ≤ √(∑_{j} (j + 1) * (2 s A_{jj})⁻²)`. -/
theorem compRoundF_opNorm_le_frob {k : ℕ} {s : ℝ} (hs : 0 < s) (A : Square k)
    (htri : A.IsUpperTriangular) (hpos : ∀ j, 0 < A j j) :
    ‖action (compRoundF s A)‖ ≤ frobNorm (compRoundF s A) ∧
    frobNorm (compRoundF s A) ≤
      Real.sqrt (∑ j : Fin k, ((j.val + 1 : ℝ) * (1 / (2 * s * A j j)) ^ 2)) := by
  refine ⟨opNorm_le_frobNorm _, ?_⟩
  exact frobNorm_le_of_upperTriangular (compRoundF s A)
    (compRoundF_isUpperTriangular s A htri)
    (fun j => 1 / (2 * s * A j j))
    (fun i j _ => compRoundF_abs_le hs A hpos i j)

/-- Equivalent double-sum form `‖F_round‖₂ ≤ √(∑_{i ≤ j} (2 s A_{jj})⁻²)`. -/
theorem compRoundF_opNorm_le_upper_sum {k : ℕ} {s : ℝ} (hs : 0 < s) (A : Square k)
    (htri : A.IsUpperTriangular) (hpos : ∀ j, 0 < A j j) :
    ‖action (compRoundF s A)‖ ≤
      Real.sqrt (∑ i : Fin k, ∑ j : Fin k,
        if i ≤ j then (1 / (2 * s * A j j)) ^ 2 else 0) := by
  rw [sum_upperTriangular_eq]
  have h := compRoundF_opNorm_le_frob hs A htri hpos
  exact h.1.trans h.2

/-- Uniform spread corollary saving the `√2` upper-triangular factor:
if `s * A_{jj} ≥ H / S` for all `j`, then `‖F_round‖₂ ≤ √(k(k + 1) / 2) * S / (2 H)`. -/
theorem compRoundF_opNorm_le_spread {k : ℕ} {s H S : ℝ}
    (hs : 0 < s) (hH : 0 < H) (hS : 0 ≤ S) (A : Square k)
    (htri : A.IsUpperTriangular) (hpos : ∀ j, 0 < A j j)
    (hlower : ∀ j : Fin k, H ≤ S * (s * A j j)) :
    ‖action (compRoundF s A)‖ ≤
      Real.sqrt (((k : ℝ) * ((k : ℝ) + 1)) / 2) * (S / (2 * H)) := by
  refine (opNorm_le_frobNorm _).trans ?_
  refine frobNorm_le_of_upperTriangular_uniform (compRoundF s A)
    (compRoundF_isUpperTriangular s A htri) (by positivity) fun i j _ => ?_
  refine (compRoundF_abs_le hs A hpos i j).trans ?_
  rw [div_le_div_iff₀ (by have := hpos j; positivity) (by positivity)]
  nlinarith only [hlower j]

/-- **Sharp Rearrangement Operator-Norm Bound (Floored Min-Covolume Prefix):**
`‖F_round‖₂ ≤ √(∑_{j < k} (j + 1) * min(max 1 (M / τ), q^j)²) / (2 * s * M)`. -/
theorem compRoundF_opNorm_le_rearrangement_floor {t k : ℕ} (A_orig : Square t)
    (htri : A_orig.IsUpperTriangular) (hpos : ∀ i : Fin t, 0 < A_orig i i)
    {q τ s : ℝ} (hq : 1 ≤ q) (hτ : 0 < τ) (hs : 0 < s)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < t),
      A_orig ⟨i, by omega⟩ ⟨i, by omega⟩ ≤ q * A_orig ⟨i + 1, hi⟩ ⟨i + 1, hi⟩)
    (hk0 : 0 < k) (hkt : k ≤ t)
    (hmin : ∀ j, 1 ≤ j → j ≤ t →
      prefixGeoMean (fun i => A_orig i i) k ≤ prefixGeoMean (fun i => A_orig i i) j) :
    let A_pre := leading A_orig hkt
    let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk0⟩, Finset.mem_univ _⟩
    let M : ℝ := Finset.univ.sup' hne (fun i => A_pre i i)
    ‖action (compRoundF s (diagonalFloor A_pre τ))‖ ≤
      Real.sqrt (∑ j : Fin k, ((j.val + 1 : ℝ) * (min (max 1 (M / τ)) (q ^ j.val)) ^ 2)) /
        (2 * s * M) := by
  intro A_pre hne M
  have hpre_tri : A_pre.IsUpperTriangular := leading_isUpperTriangular A_orig htri hkt
  have hpre_pos : ∀ i : Fin k, 0 < A_pre i i := fun i => hpos (Fin.castLE hkt i)
  have hfl_tri : (diagonalFloor A_pre τ).IsUpperTriangular :=
    diagonalFloor_isUpperTriangular A_pre τ hpre_tri
  have hfl_pos : ∀ i : Fin k, 0 < diagonalFloor A_pre τ i i :=
    diagonalFloor_diag_pos A_pre hpre_pos τ
  have hMpos : 0 < M :=
    lt_of_lt_of_le (hpre_pos ⟨0, hk0⟩) (Finset.le_sup' (fun i => A_pre i i) (Finset.mem_univ _))
  have hden : 0 < 2 * s * M := by positivity
  have hbase := compRoundF_opNorm_le_frob hs (diagonalFloor A_pre τ) hfl_tri hfl_pos
  have hrew :
      (∑ j : Fin k, ((j.val + 1 : ℝ) * (1 / (2 * s * diagonalFloor A_pre τ j j)) ^ 2)) =
      (∑ j : Fin k, ((j.val + 1 : ℝ) * (M / max (A_pre j j) τ) ^ 2)) / (2 * s * M) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diagonalFloor_diag A_pre hpre_pos τ j]
    have hmax_pos : 0 < max (A_pre j j) τ := lt_of_lt_of_le hτ (le_max_right _ _)
    field_simp [hden.ne', hmax_pos.ne']
  have hrearr := diagonalFloor_worstCase_frobSum_le (fun i => A_orig i i) hpos hq hτ hstep
    hk0 hkt hmin
  refine (hbase.1.trans hbase.2).trans ?_
  rw [hrew, Real.sqrt_div (Finset.sum_nonneg fun _ _ => by positivity), Real.sqrt_sq hden.le]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hrearr) hden.le

/-- **Sharp Rearrangement Operator-Norm Bound (Unfloored Min-Covolume Prefix):**
`‖F_round‖₂ ≤ √(∑_{j < k} (j + 1) * q^(2j)) / (2 * s * M)`. -/
theorem compRoundF_opNorm_le_rearrangement {t k : ℕ} (A_orig : Square t)
    (htri : A_orig.IsUpperTriangular) (hpos : ∀ i : Fin t, 0 < A_orig i i)
    {q s : ℝ} (hq : 1 ≤ q) (hs : 0 < s)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < t),
      A_orig ⟨i, by omega⟩ ⟨i, by omega⟩ ≤ q * A_orig ⟨i + 1, hi⟩ ⟨i + 1, hi⟩)
    (hk0 : 0 < k) (hkt : k ≤ t)
    (hmin : ∀ j, 1 ≤ j → j ≤ t →
      prefixGeoMean (fun i => A_orig i i) k ≤ prefixGeoMean (fun i => A_orig i i) j) :
    let A_pre := leading A_orig hkt
    let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk0⟩, Finset.mem_univ _⟩
    let M : ℝ := Finset.univ.sup' hne (fun i => A_pre i i)
    ‖action (compRoundF s A_pre)‖ ≤
      Real.sqrt (∑ j : Fin k, ((j.val + 1 : ℝ) * (q ^ j.val) ^ 2)) / (2 * s * M) := by
  intro A_pre hne M
  have hpre_tri : A_pre.IsUpperTriangular := leading_isUpperTriangular A_orig htri hkt
  have hpre_pos : ∀ i : Fin k, 0 < A_pre i i := fun i => hpos (Fin.castLE hkt i)
  have hMpos : 0 < M :=
    lt_of_lt_of_le (hpre_pos ⟨0, hk0⟩) (Finset.le_sup' (fun i => A_pre i i) (Finset.mem_univ _))
  have hden : 0 < 2 * s * M := by positivity
  have hbase := compRoundF_opNorm_le_frob hs A_pre hpre_tri hpre_pos
  have hrew :
      (∑ j : Fin k, ((j.val + 1 : ℝ) * (1 / (2 * s * A_pre j j)) ^ 2)) =
      (∑ j : Fin k, ((j.val + 1 : ℝ) * (M / A_pre j j) ^ 2)) / (2 * s * M) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hden.ne', (hpre_pos j).ne']
  have hrearr := min_prefix_unfloored_frobSum_le (fun i => A_orig i i) hpos hq hstep hk0 hkt hmin
  refine (hbase.1.trans hbase.2).trans ?_
  rw [hrew, Real.sqrt_div (Finset.sum_nonneg fun _ _ => by positivity), Real.sqrt_sq hden.le]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hrearr) hden.le

/-- Entry cap for compensated triangular rounding:
if `|A_{ij}| ≤ A_{ii}` and `s * A_{ii} ≤ H`, then `|Z_{ij}| ≤ H + k / 2`. -/
theorem compRoundZ_entry_bound {k : ℕ} {s H : ℝ} (hs : 0 < s) (A : Square k)
    (htri : A.IsUpperTriangular) (hpos : ∀ i, 0 < A i i)
    (hsize : ∀ i j, |A i j| ≤ A i i) (hmax : ∀ i, s * A i i ≤ H)
    (i j : Fin k) :
    |(compRoundZ s A i j : ℝ)| ≤ H + (k : ℝ) / 2 := by
  have hId := compRow_identity A htri hpos (fun c => s * A i c) j
  change |(compRowZ A (fun c => s * A i c) j : ℝ)| ≤ _
  rw [← hId]
  have h0 : |s * A i j| ≤ H := by
    rw [abs_mul, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (hsize i j) hs.le).trans (hmax i)
  have hterm (l : Fin k) : |compRowE A (fun c => s * A i c) l * A l j| ≤ 1 / 2 := by
    rw [abs_mul]
    calc
      |compRowE A (fun c => s * A i c) l| * |A l j|
          ≤ (1 / (2 * A l l)) * A l l :=
        mul_le_mul (compRowE_abs_le A hpos _ l) (hsize l j) (abs_nonneg _)
          (by have := hpos l; positivity)
      _ = 1 / 2 := by field_simp [(hpos l).ne']
  have hsum : |∑ l : Fin k, compRowE A (fun c => s * A i c) l * A l j| ≤ (k : ℝ) / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ l : Fin k, |compRowE A (fun c => s * A i c) l * A l j|
          ≤ ∑ _l : Fin k, (1 / 2 : ℝ) := Finset.sum_le_sum fun l _ => hterm l
      _ = (k : ℝ) / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  exact (abs_add_le _ _).trans (add_le_add h0 hsum)

/-- Sharper entry cap under size reduction `|A_{ij}| ≤ η_sr * A_{ii}` for `i < j`:
diagonal entries satisfy `|Z_{ii}| ≤ s * A_{ii} + 1/2`, and strictly upper entries satisfy
`|Z_{ij}| ≤ η_sr * (s * A_{ii}) + (j - i) * (η_sr / 2) + 1/2`. -/
theorem compRoundZ_entry_bound_size_reduced {k : ℕ} {s η_sr : ℝ}
    (hs : 0 < s) (A : Square k)
    (htri : A.IsUpperTriangular) (hpos : ∀ i, 0 < A i i)
    (hsize : ∀ a b, a < b → |A a b| ≤ η_sr * A a a) :
    (∀ i : Fin k, |(compRoundZ s A i i : ℝ)| ≤ s * A i i + 1 / 2) ∧
    (∀ i j : Fin k, i < j →
      |(compRoundZ s A i j : ℝ)| ≤
        η_sr * (s * A i i) + ((j.val - i.val : ℕ) : ℝ) * (η_sr / 2) + 1 / 2) := by
  have hzero (i : Fin k) : ∀ l : Fin k, l < i → compRowE A (fun c => s * A i c) l = 0 :=
    fun l hli => (compRow_zero_prefix A (fun c => s * A i c)
      (fun c hci => by rw [htri hci, mul_zero]) l hli).2
  constructor
  · intro i
    have hu : compRowU A (fun c => s * A i c) i = s * A i i := by
      unfold compRowU
      have hs0 : ∑ l : Fin i.val,
          compErrNat A (fun c => s * A i c) l.val * A ⟨l.val, l.isLt.trans i.isLt⟩ i = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        have hli : (⟨l.val, l.isLt.trans i.isLt⟩ : Fin k) < i := l.isLt
        change compRowE A (fun c => s * A i c) ⟨l.val, l.isLt.trans i.isLt⟩ * _ = 0
        rw [hzero i _ hli, zero_mul]
      rw [hs0, add_zero]
    have hdiff : |(compRoundZ s A i i : ℝ) - s * A i i| ≤ 1 / 2 := by
      change |(round (compRowU A (fun c => s * A i c) i) : ℝ) - s * A i i| ≤ 1 / 2
      rw [hu, abs_sub_comm]
      exact abs_sub_round _
    have hpos_si : 0 ≤ s * A i i := mul_nonneg hs.le (hpos i).le
    have htri_abs := abs_sub_abs_le_abs_sub (compRoundZ s A i i : ℝ) (s * A i i)
    rw [abs_of_nonneg hpos_si] at htri_abs
    linarith
  · intro i j hij
    let u := compRowU A (fun c => s * A i c) j
    have hdiff : |(compRoundZ s A i j : ℝ) - u| ≤ 1 / 2 := by
      change |(round u : ℝ) - u| ≤ 1 / 2
      rw [abs_sub_comm]
      exact abs_sub_round u
    have hu_le : |u| ≤ η_sr * (s * A i i) + ((j.val - i.val : ℕ) : ℝ) * (η_sr / 2) := by
      unfold u compRowU
      have h0 : |s * A i j| ≤ η_sr * (s * A i i) := by
        rw [abs_mul, abs_of_pos hs]
        have h := mul_le_mul_of_nonneg_left (hsize i j hij) hs.le
        linarith
      have hsum :
          |∑ l : Fin j.val,
            compErrNat A (fun c => s * A i c) l.val * A ⟨l.val, l.isLt.trans j.isLt⟩ j| ≤
          ((j.val - i.val : ℕ) : ℝ) * (η_sr / 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hle_ite :
            (∑ l : Fin j.val,
              |compErrNat A (fun c => s * A i c) l.val * A ⟨l.val, l.isLt.trans j.isLt⟩ j|) ≤
            ∑ l : Fin j.val, if i.val ≤ l.val then η_sr / 2 else 0 := by
          refine Finset.sum_le_sum fun l _ => ?_
          let lf : Fin k := ⟨l.val, l.isLt.trans j.isLt⟩
          split_ifs with hil
          · rw [abs_mul]
            have hlj : lf < j := l.isLt
            calc
              |compRowE A (fun c => s * A i c) lf| * |A lf j|
                  ≤ (1 / (2 * A lf lf)) * (η_sr * A lf lf) :=
                mul_le_mul (compRowE_abs_le A hpos _ lf) (hsize lf j hlj) (abs_nonneg _)
                  (by have := hpos lf; positivity)
              _ = η_sr / 2 := by field_simp [(hpos lf).ne']
          · have hli : lf < i := lt_of_not_ge hil
            change |compRowE A (fun c => s * A i c) lf * A lf j| ≤ 0
            rw [hzero i lf hli, zero_mul, abs_zero]
        refine hle_ite.trans_eq ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard :
            (Finset.univ.filter (fun l : Fin j.val => i.val ≤ l.val)).card = j.val - i.val := by
          have hbij :
              (Finset.univ.filter (fun l : Fin j.val => i.val ≤ l.val)).card =
                (Finset.Ico i.val j.val).card := by
            refine Finset.card_bij (fun l _ => l.val)
              (fun l hl => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hl).2, l.isLt⟩)
              (fun _ _ _ _ h => Fin.ext h)
              (fun m hm => ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
          rw [hbij, Nat.card_Ico]
        rw [hcard]
      exact (abs_add_le _ _).trans (add_le_add h0 hsum)
    have htri_abs := abs_sub_abs_le_abs_sub (compRoundZ s A i j : ℝ) u
    linarith

/-- Tighter integer entry cap at `H = 2^b - 1` (saving 1 full bit over `H = 2^(b-1)`):
if `s * A_{ii} ≤ H` (`H : ℕ`, `H < 2^b`), `|A_{ij}| ≤ μ_max * A_{ii}` for `i < j`, and
`μ_max * H + (k - 1) * (μ_max / 2) + 1/2 < 2^b`, then EVERY entry satisfies `|Z_{ij}| < 2^b`. -/
theorem compRoundZ_entriesFit_tight {k b H : ℕ} {s μ_max : ℝ}
    (hs : 0 < s) (hμ : 0 ≤ μ_max) (A : Square k)
    (htri : A.IsUpperTriangular) (hpos : ∀ i, 0 < A i i)
    (hsize : ∀ a b, a < b → |A a b| ≤ μ_max * A a a)
    (hmax : ∀ i, s * A i i ≤ (H : ℝ))
    (hHlt : H < 2 ^ b)
    (hoff : μ_max * (H : ℝ) + ((k - 1 : ℕ) : ℝ) * (μ_max / 2) + 1 / 2 < (2 : ℝ) ^ b) :
    ∀ i j : Fin k, (compRoundZ s A i j).natAbs < 2 ^ b := by
  have hzero (i : Fin k) : ∀ l : Fin k, l < i → compRowE A (fun c => s * A i c) l = 0 :=
    fun l hli => (compRow_zero_prefix A (fun c => s * A i c)
      (fun c hci => by rw [htri hci, mul_zero]) l hli).2
  have hsr := compRoundZ_entry_bound_size_reduced hs A htri hpos hsize
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h1 := hsr.2 i j hij
    have hdiff_le : ((j.val - i.val : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show j.val - i.val ≤ k - 1 by omega)
    have hlt : |(compRoundZ s A i j : ℝ)| < (2 : ℝ) ^ b := by
      calc
        |(compRoundZ s A i j : ℝ)|
            ≤ μ_max * (s * A i i) + ((j.val - i.val : ℕ) : ℝ) * (μ_max / 2) + 1 / 2 := h1
        _ ≤ μ_max * (H : ℝ) + ((k - 1 : ℕ) : ℝ) * (μ_max / 2) + 1 / 2 := by
          gcongr
          exact hmax i
        _ < (2 : ℝ) ^ b := hoff
    exact_mod_cast (show ((compRoundZ s A i j).natAbs : ℝ) < (2 : ℝ) ^ b by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hlt)
  · have hu : compRowU A (fun c => s * A i c) i = s * A i i := by
      unfold compRowU
      have hs0 : ∑ l : Fin i.val,
          compErrNat A (fun c => s * A i c) l.val * A ⟨l.val, l.isLt.trans i.isLt⟩ i = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        have hli : (⟨l.val, l.isLt.trans i.isLt⟩ : Fin k) < i := l.isLt
        change compRowE A (fun c => s * A i c) ⟨l.val, l.isLt.trans i.isLt⟩ * _ = 0
        rw [hzero i _ hli, zero_mul]
      rw [hs0, add_zero]
    have hdiff : |(compRoundZ s A i i : ℝ) - s * A i i| ≤ 1 / 2 := by
      change |(round (compRowU A (fun c => s * A i c) i) : ℝ) - s * A i i| ≤ 1 / 2
      rw [hu, abs_sub_comm]
      exact abs_sub_round _
    have hlo_r : ((-1 : ℤ) : ℝ) < (compRoundZ s A i i : ℝ) := by
      have hpos_si : 0 ≤ s * A i i := mul_nonneg hs.le (hpos i).le
      have := (abs_le.mp hdiff).1
      norm_num
      linarith
    have hhi_r : (compRoundZ s A i i : ℝ) < (((H : ℤ) + 1 : ℤ) : ℝ) := by
      have := (abs_le.mp hdiff).2
      have hmi := hmax i
      push_cast
      linarith
    have hlo : 0 ≤ compRoundZ s A i i := by
      have : (-1 : ℤ) < compRoundZ s A i i := by exact_mod_cast hlo_r
      omega
    have hhi : compRoundZ s A i i ≤ (H : ℤ) := by
      have : compRoundZ s A i i < (H : ℤ) + 1 := by exact_mod_cast hhi_r
      omega
    omega
  · have hz0 : compRoundZ s A i j = 0 := compRoundZ_isUpperTriangular s A htri hji
    rw [hz0, Int.natAbs_zero]
    exact Nat.pos_of_ne_zero (by positivity)

/-! ### Division-Free Compensated Rounding Recurrence (Unified RV64IM Kernel) -/

/-- Division-free structural recursion computing rounding residuals `δ_l = Z_l - u_l` using
only the unit upper-triangular matrix `U` (`A = diag(r) * U`), canceling `r_l` completely
so the `O(k^3 / 6)` inner loop has ZERO divisions. -/
noncomputable def compDivFreeDeltaAux {k : ℕ} (U : Square k) (w : Fin k → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | m + 1 =>
    let prev := compDivFreeDeltaAux U w m
    fun j =>
      if j < m then prev j
      else if j = m then
        if hm : m < k then
          let u := w ⟨m, hm⟩ +
            ∑ l ∈ Finset.range m, prev l * (if hl : l < k then U ⟨l, hl⟩ ⟨m, hm⟩ else 0)
          (round u : ℝ) - u
        else 0
      else 0

/-- Exact equivalence between the division-free residual `δ_l` and `e_l * r_l` for `A = diag(r) * U`. -/
theorem compDivFreeDeltaAux_eq {k : ℕ} (r : Fin k → ℝ) (hr : ∀ i, 0 < r i)
    (U : Square k) (hUdiag : ∀ i, U i i = 1) (w : Fin k → ℝ) :
    ∀ m j : ℕ,
      compDivFreeDeltaAux U w m j =
        compErrAux (Matrix.diagonal r * U) w m j * (if hj : j < k then r ⟨j, hj⟩ else 0) := by
  intro m
  induction m with
  | zero =>
    intro j
    simp only [compDivFreeDeltaAux, compErrAux, zero_mul]
  | succ m ih =>
    intro j
    change (if j < m then compDivFreeDeltaAux U w m j else if j = m then _ else 0) =
      (if j < m then compErrAux (Matrix.diagonal r * U) w m j else if j = m then _ else 0) * _
    by_cases hjm : j < m
    · rw [ite_eq_left hjm, ite_eq_left hjm]
      exact ih j
    · rw [ite_eq_right hjm, ite_eq_right hjm]
      by_cases hjeq : j = m
      · subst hjeq
        rw [ite_eq_left rfl, ite_eq_left rfl]
        by_cases hm : j < k
        · rw [dite_eq_left hm, dite_eq_left hm, dite_eq_left hm]
          have hsum :
              (∑ l ∈ Finset.range j,
                compDivFreeDeltaAux U w j l * (if hl : l < k then U ⟨l, hl⟩ ⟨j, hm⟩ else 0)) =
              ∑ l ∈ Finset.range j,
                compErrAux (Matrix.diagonal r * U) w j l *
                  (if hl : l < k then (Matrix.diagonal r * U) ⟨l, hl⟩ ⟨j, hm⟩ else 0) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [ih l]
            by_cases hl : l < k
            · rw [dite_eq_left hl, dite_eq_left hl, dite_eq_left hl, Matrix.diagonal_mul, mul_assoc]
            · rw [dite_eq_right hl, dite_eq_right hl, dite_eq_right hl, mul_zero, mul_zero]
          rw [hsum, Matrix.diagonal_mul, hUdiag ⟨j, hm⟩, mul_one,
            div_mul_cancel₀ _ (hr ⟨j, hm⟩).ne']
        · rw [dite_eq_right hm, dite_eq_right hm, dite_eq_right hm, mul_zero]
      · rw [ite_eq_right hjeq, ite_eq_right hjeq, zero_mul]

/-- Division-free compensated pre-rounding value `u_j = w_j + ∑_{l < j} δ_l * U_{lj}`. -/
noncomputable def compDivFreeU {k : ℕ} (U : Square k) (w : Fin k → ℝ) (j : Fin k) : ℝ :=
  w j + ∑ l : Fin j.val, compDivFreeDeltaAux U w (l.val + 1) l.val * U ⟨l.val, l.isLt.trans j.isLt⟩ j

/-- Division-free rounded integer matrix `Z` from diagonal `r`, unit upper-triangular `U`,
and scale `s`. Identical to `compRoundZ s (diag(r) * U)` with zero divisions in the loop. -/
noncomputable def compDivFreeZ {k : ℕ} (s : ℝ) (r : Fin k → ℝ) (U : Square k) : IntMatrix k :=
  Matrix.of fun i j => round (compDivFreeU U (fun c => s * (r i * U i c)) j)

theorem compDivFreeU_eq_compRowU {k : ℕ} (r : Fin k → ℝ) (hr : ∀ i, 0 < r i)
    (U : Square k) (hUdiag : ∀ i, U i i = 1) (w : Fin k → ℝ) (j : Fin k) :
    compDivFreeU U w j = compRowU (Matrix.diagonal r * U) w j := by
  unfold compDivFreeU compRowU compErrNat
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hl : l.val < k := l.isLt.trans j.isLt
  rw [compDivFreeDeltaAux_eq r hr U hUdiag w (l.val + 1) l.val, dite_eq_left hl,
    Matrix.diagonal_mul, mul_assoc]

/-- **Division-Free Equivalence Theorem:**
`compDivFreeZ s r U = compRoundZ s (diag(r) * U)` unconditionally for every `r > 0`
and unit upper-triangular `U`. -/
theorem compDivFreeZ_eq_compRoundZ {k : ℕ} (s : ℝ) (r : Fin k → ℝ) (hr : ∀ i, 0 < r i)
    (U : Square k) (hUdiag : ∀ i, U i i = 1) :
    compDivFreeZ s r U = compRoundZ s (Matrix.diagonal r * U) := by
  ext i j
  change round (compDivFreeU U (fun c => s * (r i * U i c)) j) =
    round (compRowU (Matrix.diagonal r * U) (fun c => s * (Matrix.diagonal r * U) i c) j)
  have hw : (fun c => s * (r i * U i c)) = (fun c => s * (Matrix.diagonal r * U) i c) := by
    funext c
    rw [Matrix.diagonal_mul]
  rw [hw, compDivFreeU_eq_compRowU r hr U hUdiag]

/-- **Fixed-Point Cholesky + `isqrt` Error Composition Theorem:**
If `A_approx = (1 + E_fp) * A` with `‖E_fp‖₂ ≤ η_fp` and `R = (1 + F_round) * (s • A_approx)`
with `‖F_round‖₂ ≤ η_round`, then `R = (1 + F_tot) * (s • A)` where
`F_tot = F_round + E_fp + F_round * E_fp` satisfies `‖F_tot‖₂ ≤ η_round + η_fp + η_round * η_fp`. -/
theorem fp_error_compose {k : ℕ} (A A_approx R F_round E_fp : Square k)
    {s η_round η_fp : ℝ}
    (hfp : A_approx = (1 + E_fp) * A)
    (hround : R = (1 + F_round) * (s • A_approx))
    (hF : ‖action F_round‖ ≤ η_round) (hE : ‖action E_fp‖ ≤ η_fp) :
    let F_tot : Square k := F_round + E_fp + F_round * E_fp
    R = (1 + F_tot) * (s • A) ∧
      ‖action F_tot‖ ≤ η_round + η_fp + η_round * η_fp := by
  intro F_tot
  constructor
  · rw [hround, hfp, ← mul_smul_comm, ← Matrix.mul_assoc]
    congr 1
    simp only [F_tot, add_mul, mul_add, one_mul, mul_one, add_assoc]
  · have hmap :
        action F_tot = action F_round + action E_fp + action F_round * action E_fp := by
      simp only [F_tot, map_add, map_mul]
    rw [hmap]
    have hηr : 0 ≤ η_round := (norm_nonneg _).trans hF
    calc
      ‖action F_round + action E_fp + action F_round * action E_fp‖
          ≤ ‖action F_round + action E_fp‖ + ‖action F_round * action E_fp‖ :=
        norm_add_le _ _
      _ ≤ (‖action F_round‖ + ‖action E_fp‖) + ‖action F_round‖ * ‖action E_fp‖ :=
        add_le_add (norm_add_le _ _) (norm_mul_le _ _)
      _ ≤ η_round + η_fp + η_round * η_fp :=
        add_le_add (add_le_add hF hE)
          (mul_le_mul hF hE (norm_nonneg _) hηr)

/-- Direct specialization of fixed-point composition to `compRoundZ s A_approx`. -/
theorem compRound_fp_compose {k : ℕ} {s η_round η_fp : ℝ} (hs : s ≠ 0)
    (A A_approx E_fp : Square k)
    (htri_approx : A_approx.IsUpperTriangular) (hpos_approx : ∀ i, 0 < A_approx i i)
    (hfp : A_approx = (1 + E_fp) * A)
    (hF : ‖action (compRoundF s A_approx)‖ ≤ η_round) (hE : ‖action E_fp‖ ≤ η_fp) :
    let F_tot : Square k :=
      compRoundF s A_approx + E_fp + compRoundF s A_approx * E_fp
    castIntMatrix (compRoundZ s A_approx) = (1 + F_tot) * (s • A) ∧
      ‖action F_tot‖ ≤ η_round + η_fp + η_round * η_fp :=
  fp_error_compose A A_approx (castIntMatrix (compRoundZ s A_approx))
    (compRoundF s A_approx) E_fp hfp
    (compRound_eq hs A_approx htri_approx hpos_approx) hF hE

/-- When both `F_round` and `E_fp` are upper-triangular, the composed error
`F_tot = F_round + E_fp + F_round * E_fp` is upper-triangular with exact diagonal
`F_tot i i = F_round i i + E_fp i i + F_round i i * E_fp i i`. -/
theorem fp_error_compose_upperTriangular {k : ℕ} (F_round E_fp : Square k)
    (hFtri : F_round.IsUpperTriangular) (hEtri : E_fp.IsUpperTriangular) :
    let F_tot : Square k := F_round + E_fp + F_round * E_fp
    F_tot.IsUpperTriangular ∧
      ∀ i : Fin k, F_tot i i = F_round i i + E_fp i i + F_round i i * E_fp i i := by
  intro F_tot
  have hmul_tri : (F_round * E_fp).IsUpperTriangular := hFtri.mul hEtri
  constructor
  · intro i j hij
    simp only [F_tot, Matrix.add_apply, hFtri hij, hEtri hij, hmul_tri hij, add_zero]
  · intro i
    simp only [F_tot, Matrix.add_apply, Matrix.mul_apply]
    congr 1
    rw [Finset.sum_eq_single i]
    · intro l _ hli
      rcases lt_or_gt_of_ne hli with hlt | hgt
      · rw [hFtri hlt, zero_mul]
      · rw [hEtri hgt, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- Helper for `isqrt` relative error: if `|r̂² - r²| ≤ ε * r²` with `r > 0, r̂ ≥ 0`,
then `|r̂ / r - 1| ≤ ε`. -/
theorem isqrt_rel_err_of_sq_rel_err {r r_hat ε : ℝ} (hr : 0 < r) (hrhat : 0 ≤ r_hat)
    (hsq : |r_hat ^ 2 - r ^ 2| ≤ ε * r ^ 2) :
    |r_hat / r - 1| ≤ ε := by
  have hfac : |r_hat ^ 2 - r ^ 2| = |r_hat - r| * (r_hat + r) := by
    rw [show r_hat ^ 2 - r ^ 2 = (r_hat - r) * (r_hat + r) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ r_hat + r by linarith)]
  have h1 : |r_hat - r| * r ≤ ε * r ^ 2 := by
    calc
      |r_hat - r| * r ≤ |r_hat - r| * (r_hat + r) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |r_hat ^ 2 - r ^ 2| := hfac.symm
      _ ≤ ε * r ^ 2 := hsq
  have h2 : |r_hat - r| ≤ ε * r := by
    apply le_of_mul_le_mul_right _ hr
    simpa only [mul_assoc, sq] using h1
  rw [show r_hat / r - 1 = (r_hat - r) / r by field_simp [hr.ne'], abs_div, abs_of_pos hr,
    div_le_iff₀ hr]
  exact h2

/-- Pure diagonal approximation error `diag(r̃) * U = (1 + diag(r̃/r - 1)) * (diag(r) * U)`
has operator norm bounded directly by `max_i |r̃_i / r_i - 1|` (independent of `U` and spread). -/
theorem fp_diag_left_err {k : ℕ} (r r_hat : Fin k → ℝ) (hr : ∀ i, 0 < r i)
    (U : Square k) {ε_r : ℝ} (hε : 0 ≤ ε_r)
    (hrel : ∀ i, |r_hat i / r i - 1| ≤ ε_r) :
    let E_diag : Square k := Matrix.diagonal (fun i => r_hat i / r i - 1)
    Matrix.diagonal r_hat * U = (1 + E_diag) * (Matrix.diagonal r * U) ∧
      ‖action E_diag‖ ≤ ε_r := by
  intro E_diag
  constructor
  · rw [← Matrix.mul_assoc]
    congr 1
    ext i j
    simp only [E_diag, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      field_simp [(hr i).ne']
      ring
    · simp only [hij, ↓reduceIte, add_zero, zero_mul]
  · refine (action E_diag).opNorm_le_bound hε fun x => ?_
    apply le_of_sq_le_sq _ (mul_nonneg hε (norm_nonneg x))
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : action E_diag x i = (r_hat i / r i - 1) * x i := by
      simp only [E_diag, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
    rw [hi, mul_pow]
    have hsq : (r_hat i / r i - 1) ^ 2 ≤ ε_r ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hrel i) 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-! ## 5. End-to-End Primal HSVP Transfer Theorems -/

theorem leading_det_eq_prefixProd {t k : ℕ} (A : Square t) (htri : A.IsUpperTriangular)
    (hkt : k ≤ t) :
    (leading A hkt).det = prefixProd (fun i => A i i) k := by
  rw [Matrix.det_of_isUpperTriangular (leading_isUpperTriangular A htri hkt),
    prefixProd_eq_fin _ hkt]
  rfl

/-- Exact coordinate description of `A_orig *ᵥ pad(z)` for upper-triangular `A_orig`. -/
theorem leading_mulVec_pad_apply {t k : ℕ} (A_orig : Square t)
    (htri : A_orig.IsUpperTriangular) (hkt : k ≤ t) (z : Fin k → ℤ) (i : Fin t) :
    (A_orig *ᵥ realVec (padVec hkt z)) i =
      if hi : i.val < k then (leading A_orig hkt *ᵥ realVec z) ⟨i.val, hi⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, realVec, padVec]
  split_ifs with hi
  · let f : ℕ → ℝ := fun j =>
      if hj : j < k then A_orig i ⟨j, hj.trans_le hkt⟩ * (z ⟨j, hj⟩ : ℝ) else 0
    calc
      ∑ j : Fin t, A_orig i j * ((if hj : j.val < k then z ⟨j.val, hj⟩ else 0 : ℤ) : ℝ)
          = ∑ j : Fin t, f j.val := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [f]
        split_ifs with hj
        · rfl
        · simp only [Int.cast_zero, mul_zero]
      _ = ∑ j ∈ Finset.range t, f j := Fin.sum_univ_eq_sum_range f t
      _ = ∑ j ∈ Finset.range k, f j := by
        symm
        refine Finset.sum_subset (Finset.range_mono hkt) fun j _ hj => ?_
        simp only [f, dite_eq_right (Finset.mem_range.not.mp hj)]
      _ = ∑ j : Fin k, f j.val := (Fin.sum_univ_eq_sum_range f k).symm
      _ = ∑ j : Fin k, leading A_orig hkt ⟨i.val, hi⟩ j * (z j : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [f, dite_eq_left j.isLt, leading, Matrix.submatrix_apply, Fin.castLE]
  · refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · have hji : j < i := by
        change j.val < i.val
        omega
      rw [htri hji, zero_mul]
    · simp only [Int.cast_zero, mul_zero]

/-- Padding preserves Euclidean norm exactly for upper-triangular `A_orig`. -/
theorem leading_mulVec_pad_norm {t k : ℕ} (A_orig : Square t)
    (htri : A_orig.IsUpperTriangular) (hkt : k ≤ t) (z : Fin k → ℤ) :
    l2Norm (A_orig *ᵥ realVec (padVec hkt z)) =
      l2Norm (leading A_orig hkt *ᵥ realVec z) := by
  apply (sq_eq_sq₀ (l2Norm_nonneg _) (l2Norm_nonneg _)).mp
  rw [l2Norm_sq, l2Norm_sq]
  let f : ℕ → ℝ := fun j =>
    if hj : j < k then ((leading A_orig hkt *ᵥ realVec z) ⟨j, hj⟩) ^ 2 else 0
  calc
    ∑ i : Fin t, ((A_orig *ᵥ realVec (padVec hkt z)) i) ^ 2
        = ∑ i : Fin t, f i.val := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [leading_mulVec_pad_apply A_orig htri hkt z i]
      dsimp only [f]
      split_ifs <;> simp only [zero_pow two_ne_zero]
    _ = ∑ j ∈ Finset.range t, f j := Fin.sum_univ_eq_sum_range f t
    _ = ∑ j ∈ Finset.range k, f j := by
      symm
      refine Finset.sum_subset (Finset.range_mono hkt) fun j _ hj => ?_
      simp only [f, dite_eq_right (Finset.mem_range.not.mp hj)]
    _ = ∑ j : Fin k, f j.val := (Fin.sum_univ_eq_sum_range f k).symm
    _ = ∑ j : Fin k, ((leading A_orig hkt *ᵥ realVec z) j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f, dite_eq_left j.isLt]

/-- Padding a nonzero `z : Fin k → ℤ` yields a nonzero vector `A_orig *ᵥ pad(z)`. -/
theorem leading_mulVec_pad_ne_zero {t k : ℕ} (A_orig : Square t)
    (htri : A_orig.IsUpperTriangular) (hpos : ∀ i : Fin t, 0 < A_orig i i)
    (hkt : k ≤ t) {z : Fin k → ℤ} (hz : z ≠ 0) :
    A_orig *ᵥ realVec (padVec hkt z) ≠ 0 := by
  have hpre_det : (leading A_orig hkt).det ≠ 0 := by
    rw [leading_det_eq_prefixProd A_orig htri hkt]
    exact (prefixProd_pos (fun i => A_orig i i) hpos hkt).ne'
  have hpre_ne : leading A_orig hkt *ᵥ realVec z ≠ 0 := by
    intro h0
    apply intVec_ne_zero hz
    apply action_injective_of_det_ne_zero (leading A_orig hkt) hpre_det
    rw [map_zero]
    ext i
    have hcoord := congrFun h0 i
    change (leading A_orig hkt *ᵥ realVec z) i = 0
    exact hcoord
  intro h0
  apply hpre_ne
  rw [← l2Norm_eq_zero_iff, ← leading_mulVec_pad_norm A_orig htri hkt z, h0,
    l2Norm_eq_zero_iff]

/-- **End-to-End Primal HSVP Transfer Theorem (General Diagonal Scaling + Relative Perturbation):**
Given upper-triangular `A_orig` with positive diagonal, a prefix `1 ≤ k ≤ t` with
`g(A_pre) ≤ g(A_orig)`, diagonal scaling `d_i ≥ 1`, compressed integer matrix `Z` satisfying
`castIntMatrix Z = (I + F_tot) * (s • (diag(d) * A_pre))` with `‖F_tot‖₂ ≤ η < 1`, and ANY
nonzero `z : Fin k → ℤ` with `‖Z *ᵥ z‖₂ ≤ γ * g(Z)`:
1. `Z.det ≠ 0`,
2. `A_orig *ᵥ pad(z) ≠ 0`, and
3. `‖A_orig *ᵥ pad(z)‖₂ ≤ ((1 + η) / (1 - η)) * (∏ d_i)^(1/k) * γ * g(A_orig)`. -/
theorem primal_hsvp_transfer {t k : ℕ} (hk0 : 0 < k) (hkt : k ≤ t)
    (A_orig : Square t) (htri : A_orig.IsUpperTriangular)
    (hpos : ∀ i : Fin t, 0 < A_orig i i)
    (hg : prefixGeoMean (fun i => A_orig i i) k ≤ prefixGeoMean (fun i => A_orig i i) t)
    (d : Fin k → ℝ) (hd : ∀ i, 1 ≤ d i)
    (Z : IntMatrix k) (F_tot : Square k) {s γ η : ℝ}
    (hs : 0 < s) (hγ : 0 ≤ γ)
    (hZ : castIntMatrix Z = (1 + F_tot) * (s • diagonalScale d (leading A_orig hkt)))
    (hF : ‖action F_tot‖ ≤ η) (hη : η < 1)
    {z : Fin k → ℤ} (hz : z ≠ 0)
    (hshort : l2Norm (castIntMatrix Z *ᵥ realVec z) ≤
      γ * rootDet |(castIntMatrix Z).det| k) :
    Z.det ≠ 0 ∧
    A_orig *ᵥ realVec (padVec hkt z) ≠ 0 ∧
    l2Norm (A_orig *ᵥ realVec (padVec hkt z)) ≤
      ((1 + η) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * γ *
        rootDet |A_orig.det| t := by
  let A_pre := leading A_orig hkt
  let A_fl := diagonalScale d A_pre
  have hpre_pos : 0 < A_pre.det := by
    rw [leading_det_eq_prefixProd A_orig htri hkt]
    exact prefixProd_pos (fun i => A_orig i i) hpos hkt
  have hd_pos : ∀ i, 0 < d i := fun i => lt_of_lt_of_le zero_lt_one (hd i)
  have hfl_det : A_fl.det ≠ 0 := by
    rw [diagonalScale_det]
    exact mul_ne_zero (Finset.prod_pos fun i _ => hd_pos i).ne' hpre_pos.ne'
  have hshort_clm :
      ‖action (castIntMatrix Z) (intVec z)‖ ≤ γ * rootDet |(castIntMatrix Z).det| k := by
    simpa only [intVec, ← l2Norm_mulVec] using hshort
  obtain ⟨hRdet, hfl_bound⟩ :=
    transfer_of_relative_error hk0.ne' A_fl (castIntMatrix Z) F_tot hs hγ hfl_det hZ hF hη
      (intVec z) hshort_clm
  have hZdet : Z.det ≠ 0 := by
    intro h0
    apply hRdet
    rw [castIntMatrix_det, h0, Int.cast_zero]
  have hroot_pre : rootDet |A_pre.det| k ≤ rootDet |A_orig.det| t := by
    have hfull_eq : A_orig.det = prefixProd (fun i => A_orig i i) t := by
      have h := leading_det_eq_prefixProd A_orig htri le_rfl
      have hcast : Fin.castLE (le_refl t) = id := by funext i; rfl
      rw [leading, hcast, Matrix.submatrix_id_id] at h
      exact h
    have hfull_pos : 0 < prefixProd (fun i => A_orig i i) t :=
      prefixProd_pos (fun i => A_orig i i) hpos le_rfl
    rw [leading_det_eq_prefixProd A_orig htri hkt, hfull_eq,
      abs_of_pos (prefixProd_pos (fun i => A_orig i i) hpos hkt), abs_of_pos hfull_pos]
    exact hg
  have hfl_root : rootDet |A_fl.det| k = rootDet (∏ i : Fin k, d i) k * rootDet |A_pre.det| k :=
    diagonalScale_rootDet d (fun i => (hd_pos i).le) A_pre
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hF
  have hratio_nn : 0 ≤ (1 + η) / (1 - η) := div_nonneg (by linarith) (by linarith)
  have hprod_nn : 0 ≤ rootDet (∏ i : Fin k, d i) k :=
    rootDet_nonneg (Finset.prod_nonneg fun i _ => (hd_pos i).le)
  refine ⟨hZdet, leading_mulVec_pad_ne_zero A_orig htri hpos hkt hz, ?_⟩
  calc
    l2Norm (A_orig *ᵥ realVec (padVec hkt z))
        = l2Norm (A_pre *ᵥ realVec z) := leading_mulVec_pad_norm A_orig htri hkt z
    _ ≤ l2Norm (A_fl *ᵥ realVec z) := diagonalScale_lift_norm_int d hd A_pre z
    _ = ‖action A_fl (intVec z)‖ := l2Norm_mulVec A_fl (realVec z)
    _ ≤ ((1 + η) / (1 - η)) * γ * rootDet |A_fl.det| k := hfl_bound
    _ = ((1 + η) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * γ * rootDet |A_pre.det| k := by
      rw [hfl_root]
      ring
    _ ≤ ((1 + η) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * γ * rootDet |A_orig.det| t := by
      gcongr

/-- **Sharpened End-to-End Primal HSVP Transfer (Upper-Triangular `F_tot`, AM-GM Diagonal Bound):**
Uses `(1/k) ∑_i |F_tot i i| ≤ δ_det` to replace `(1 + η) / (1 - η)` with `(1 + δ_det) / (1 - η)`. -/
theorem primal_hsvp_transfer_upperTriangular {t k : ℕ} (hk0 : 0 < k) (hkt : k ≤ t)
    (A_orig : Square t) (htri : A_orig.IsUpperTriangular)
    (hpos : ∀ i : Fin t, 0 < A_orig i i)
    (hg : prefixGeoMean (fun i => A_orig i i) k ≤ prefixGeoMean (fun i => A_orig i i) t)
    (d : Fin k → ℝ) (hd : ∀ i, 1 ≤ d i)
    (Z : IntMatrix k) (F_tot : Square k) {s γ η δ_det : ℝ}
    (hs : 0 < s) (hγ : 0 ≤ γ)
    (hZ : castIntMatrix Z = (1 + F_tot) * (s • diagonalScale d (leading A_orig hkt)))
    (hFtri : F_tot.IsUpperTriangular)
    (hF : ‖action F_tot‖ ≤ η) (hη : η < 1)
    (havg : (∑ i : Fin k, |F_tot i i|) / (k : ℝ) ≤ δ_det)
    {z : Fin k → ℤ} (hz : z ≠ 0)
    (hshort : l2Norm (castIntMatrix Z *ᵥ realVec z) ≤
      γ * rootDet |(castIntMatrix Z).det| k) :
    Z.det ≠ 0 ∧
    A_orig *ᵥ realVec (padVec hkt z) ≠ 0 ∧
    l2Norm (A_orig *ᵥ realVec (padVec hkt z)) ≤
      ((1 + δ_det) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * γ *
        rootDet |A_orig.det| t := by
  let A_pre := leading A_orig hkt
  let A_fl := diagonalScale d A_pre
  have hpre_pos : 0 < A_pre.det := by
    rw [leading_det_eq_prefixProd A_orig htri hkt]
    exact prefixProd_pos (fun i => A_orig i i) hpos hkt
  have hd_pos : ∀ i, 0 < d i := fun i => lt_of_lt_of_le zero_lt_one (hd i)
  have hfl_det : A_fl.det ≠ 0 := by
    rw [diagonalScale_det]
    exact mul_ne_zero (Finset.prod_pos fun i _ => hd_pos i).ne' hpre_pos.ne'
  have hshort_clm :
      ‖action (castIntMatrix Z) (intVec z)‖ ≤ γ * rootDet |(castIntMatrix Z).det| k := by
    simpa only [intVec, ← l2Norm_mulVec] using hshort
  obtain ⟨hRdet, hfl_bound⟩ :=
    transfer_of_upperTriangular_amgm hk0.ne' A_fl (castIntMatrix Z) F_tot hs hγ hfl_det hZ
      hFtri hF hη havg (intVec z) hshort_clm
  have hZdet : Z.det ≠ 0 := by
    intro h0
    apply hRdet
    rw [castIntMatrix_det, h0, Int.cast_zero]
  have hroot_pre : rootDet |A_pre.det| k ≤ rootDet |A_orig.det| t := by
    have hfull_eq : A_orig.det = prefixProd (fun i => A_orig i i) t := by
      have h := leading_det_eq_prefixProd A_orig htri le_rfl
      have hcast : Fin.castLE (le_refl t) = id := by funext i; rfl
      rw [leading, hcast, Matrix.submatrix_id_id] at h
      exact h
    have hfull_pos : 0 < prefixProd (fun i => A_orig i i) t :=
      prefixProd_pos (fun i => A_orig i i) hpos le_rfl
    rw [leading_det_eq_prefixProd A_orig htri hkt, hfull_eq,
      abs_of_pos (prefixProd_pos (fun i => A_orig i i) hpos hkt), abs_of_pos hfull_pos]
    exact hg
  have hfl_root : rootDet |A_fl.det| k = rootDet (∏ i : Fin k, d i) k * rootDet |A_pre.det| k :=
    diagonalScale_rootDet d (fun i => (hd_pos i).le) A_pre
  have hδ0 : 0 ≤ δ_det :=
    le_trans (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) havg
  have hratio_nn : 0 ≤ (1 + δ_det) / (1 - η) := div_nonneg (by linarith) (by linarith)
  have hprod_nn : 0 ≤ rootDet (∏ i : Fin k, d i) k :=
    rootDet_nonneg (Finset.prod_nonneg fun i _ => (hd_pos i).le)
  refine ⟨hZdet, leading_mulVec_pad_ne_zero A_orig htri hpos hkt hz, ?_⟩
  calc
    l2Norm (A_orig *ᵥ realVec (padVec hkt z))
        = l2Norm (A_pre *ᵥ realVec z) := leading_mulVec_pad_norm A_orig htri hkt z
    _ ≤ l2Norm (A_fl *ᵥ realVec z) := diagonalScale_lift_norm_int d hd A_pre z
    _ = ‖action A_fl (intVec z)‖ := l2Norm_mulVec A_fl (realVec z)
    _ ≤ ((1 + δ_det) / (1 - η)) * γ * rootDet |A_fl.det| k := hfl_bound
    _ = ((1 + δ_det) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * γ * rootDet |A_pre.det| k := by
      rw [hfl_root]
      ring
    _ ≤ ((1 + δ_det) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * γ * rootDet |A_orig.det| t := by
      gcongr

/-- **Full End-to-End Primal Compression Transfer (Prefix + Diagonal Floor + Fixed-Point
Approximation + Compensated Rounding):**
Combines all four stages into a single theorem. -/
theorem primal_hsvp_transfer_floor_fp {t k : ℕ} (hk0 : 0 < k) (hkt : k ≤ t)
    (A_orig : Square t) (htri : A_orig.IsUpperTriangular)
    (hpos : ∀ i : Fin t, 0 < A_orig i i)
    (hg : prefixGeoMean (fun i => A_orig i i) k ≤ prefixGeoMean (fun i => A_orig i i) t)
    (τ : ℝ) (A_approx E_fp : Square k) {s γ η_round η_fp : ℝ}
    (hs : 0 < s) (hγ : 0 ≤ γ)
    (htri_approx : A_approx.IsUpperTriangular) (hpos_approx : ∀ i, 0 < A_approx i i)
    (hfp : A_approx = (1 + E_fp) * diagonalFloor (leading A_orig hkt) τ)
    (hF : ‖action (compRoundF s A_approx)‖ ≤ η_round)
    (hE : ‖action E_fp‖ ≤ η_fp)
    (hη : η_round + η_fp + η_round * η_fp < 1)
    {z : Fin k → ℤ} (hz : z ≠ 0)
    (hshort : l2Norm (castIntMatrix (compRoundZ s A_approx) *ᵥ realVec z) ≤
      γ * rootDet |(castIntMatrix (compRoundZ s A_approx)).det| k) :
    let d := floorFactor (fun i : Fin k => (leading A_orig hkt) i i) τ
    let η := η_round + η_fp + η_round * η_fp
    (compRoundZ s A_approx).det ≠ 0 ∧
    A_orig *ᵥ realVec (padVec hkt z) ≠ 0 ∧
    l2Norm (A_orig *ᵥ realVec (padVec hkt z)) ≤
      ((1 + η) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * γ *
        rootDet |A_orig.det| t := by
  intro d η
  obtain ⟨hZeq, hFtot⟩ := compRound_fp_compose hs.ne' (diagonalFloor (leading A_orig hkt) τ)
    A_approx E_fp htri_approx hpos_approx hfp hF hE
  exact primal_hsvp_transfer hk0 hkt A_orig htri hpos hg d (one_le_floorFactor _ τ)
    (compRoundZ s A_approx) _ hs hγ hZeq hFtot hη hz hshort

/-- Orthogonal matrices preserve Euclidean `ℓ₂`-norm. -/
theorem orthogonal_l2Norm {t : ℕ} (Q : Square t) (hQ : Qᵀ * Q = 1) (x : Fin t → ℝ) :
    l2Norm (Q *ᵥ x) = l2Norm x := by
  apply (sq_eq_sq₀ (l2Norm_nonneg _) (l2Norm_nonneg _)).mp
  rw [l2Norm_sq, l2Norm_sq]
  have hdot : dotProduct (Q *ᵥ x) (Q *ᵥ x) = dotProduct x x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hQ,
      Matrix.vecMul_one]
  simpa only [dotProduct, sq] using hdot

/-- Unimodular + QR lift back to an arbitrary real full-rank basis `B` with `B * U = Q * A_orig`. -/
theorem primal_hsvp_transfer_of_qr {t k : ℕ} (hk0 : 0 < k) (hkt : k ≤ t)
    (B Q A_orig : Square t) (U : IntMatrix t)
    (hQ : Qᵀ * Q = 1) (hU : |(U.det : ℝ)| = 1)
    (hfac : B * castIntMatrix U = Q * A_orig)
    (htri : A_orig.IsUpperTriangular) (hpos : ∀ i : Fin t, 0 < A_orig i i)
    (hg : prefixGeoMean (fun i => A_orig i i) k ≤ prefixGeoMean (fun i => A_orig i i) t)
    (d : Fin k → ℝ) (hd : ∀ i, 1 ≤ d i)
    (Z : IntMatrix k) (F_tot : Square k) {s γ η : ℝ}
    (hs : 0 < s) (hγ : 0 ≤ γ)
    (hZ : castIntMatrix Z = (1 + F_tot) * (s • diagonalScale d (leading A_orig hkt)))
    (hF : ‖action F_tot‖ ≤ η) (hη : η < 1)
    {z : Fin k → ℤ} (hz : z ≠ 0)
    (hshort : l2Norm (castIntMatrix Z *ᵥ realVec z) ≤
      γ * rootDet |(castIntMatrix Z).det| k) :
    let u_vec : Fin t → ℤ := U *ᵥ padVec hkt z
    B *ᵥ realVec u_vec ≠ 0 ∧
    l2Norm (B *ᵥ realVec u_vec) ≤
      ((1 + η) / (1 - η)) * rootDet (∏ i : Fin k, d i) k * γ *
        rootDet |B.det| t := by
  intro u_vec
  obtain ⟨_, hne_A, hnorm_A⟩ :=
    primal_hsvp_transfer hk0 hkt A_orig htri hpos hg d hd Z F_tot hs hγ hZ hF hη hz hshort
  have hv_eq : B *ᵥ realVec u_vec = Q *ᵥ (A_orig *ᵥ realVec (padVec hkt z)) := by
    calc
      B *ᵥ realVec u_vec = B *ᵥ (castIntMatrix U *ᵥ realVec (padVec hkt z)) := by
        rw [castIntMatrix_mulVec]
      _ = (B * castIntMatrix U) *ᵥ realVec (padVec hkt z) := by rw [Matrix.mulVec_mulVec]
      _ = (Q * A_orig) *ᵥ realVec (padVec hkt z) := by rw [hfac]
      _ = Q *ᵥ (A_orig *ᵥ realVec (padVec hkt z)) := by rw [← Matrix.mulVec_mulVec]
  have hQdet : |Q.det| = 1 := by
    have h := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, one_pow, sq]
    exact h
  have hdet : |A_orig.det| = |B.det| := by
    have h := congrArg (fun X : Square t => |X.det|) hfac
    simpa only [Matrix.det_mul, abs_mul, castIntMatrix_det, hU, hQdet, mul_one, one_mul] using
      h.symm
  refine ⟨?_, ?_⟩
  · intro h0
    apply hne_A
    rw [← l2Norm_eq_zero_iff, ← orthogonal_l2Norm Q hQ, ← hv_eq, h0, l2Norm_eq_zero_iff]
  · rw [hv_eq, orthogonal_l2Norm Q hQ, ← hdet]
    exact hnorm_A

end Compressor.Primal
