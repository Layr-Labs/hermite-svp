import Submission.Compressor.Common.StepLib
import Submission.Compressor.Primal.Layout
import Submission.Compressor.Primal.Math

/-!
# Shared Word-Level BigInt Helpers & Pure-Math Reference for `comp_round_tri`

100% relocatable over abstract `(image : Image)` and `(base : Nat)` via `SliceAt`:
1. `biSignExtCode` (17 instrs): exact two's-complement sign extension `L_src → L_dst`,
   proving `getS s' dst L_dst = getS s src L_src`.
2. `biRoundShiftWordsCode` (21 instrs): exact word-aligned rounding right-shift by `sh`
   64-bit limbs, proving `getS s' dst L_out = roundShiftWords (getS s src L_in) sh`
   (half-up floor division `(x + 2^(64*sh - 1)) / 2^(64*sh)`, error `≤ 1/2`).
3. `roundSplit_exact`: algebraic lemma showing `biRoundShiftWords` + `biSignExt` yields
   exact `e_neg = u - z * 2^(64 * L_res)` with `-(2^(64*L_res - 1)) ≤ e_neg < 2^(64*L_res - 1)`.
4. Pure-integer High/Low-split recurrence `compRoundTriRef` + matrix factorization
   theorem `compRoundTriRef_matrix_eq` connecting the integer output `Z` to
   `castIntMatrix Z = (1 + F_round + F_acc) * (D_scale * U_hi)`.
-/

namespace Compressor.Primal

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common
open Matrix

-- =====================================================================
-- Section 1: Pure-Math Word Rounding, Round-Split, and `compRoundTriRef`
-- =====================================================================

/-- Exact word-aligned half-up rounding right-shift by `sh` 64-bit limbs (`64 * sh` bits). -/
def roundShiftWords (x : Int) (sh : Nat) : Int :=
  if sh = 0 then x else (x + (2 ^ (64 * sh - 1) : Nat)) / (2 ^ (64 * sh) : Nat)

/-- Negated rounding residual of `u` at scale `2^(64 * L_res)`:
`u - roundShiftWords u L_res * 2^(64 * L_res) ∈ [-2^(64*L_res - 1), 2^(64*L_res - 1) - 1]`. -/
def roundSplitENeg (u : Int) (L_res : Nat) : Int :=
  u - roundShiftWords u L_res * (2 ^ (64 * L_res) : Nat)

theorem roundShiftWords_zero (x : Int) : roundShiftWords x 0 = x := by
  unfold roundShiftWords; rfl

theorem roundShiftWords_err (x : Int) (sh : Nat) (hsh : 0 < sh) :
    -(2 ^ (64 * sh - 1) : Int) ≤ x - roundShiftWords x sh * (2 ^ (64 * sh) : Nat) ∧
    x - roundShiftWords x sh * (2 ^ (64 * sh) : Nat) < (2 ^ (64 * sh - 1) : Int) := by
  unfold roundShiftWords
  have hne : sh ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  set P : Int := ((2 ^ (64 * sh) : Nat) : Int)
  set H : Int := ((2 ^ (64 * sh - 1) : Nat) : Int)
  have hP : P = 2 * H := by
    have : 2 ^ (64 * sh) = 2 * 2 ^ (64 * sh - 1) := by
      have h1 : 64 * sh = (64 * sh - 1) + 1 := by omega
      conv_lhs => rw [h1, Nat.pow_succ, Nat.mul_comm]
    dsimp [P, H]; exact_mod_cast this
  have hH_pos : 0 < H := by positivity
  have hP_pos : 0 < P := by omega
  have hdm := Int.mul_ediv_add_emod (x + H) P
  have hr0 := Int.emod_nonneg (x + H) hP_pos.ne'
  have hr1 := Int.emod_lt_of_pos (x + H) hP_pos
  have hmul : P * ((x + H) / P) = ((x + H) / P) * P := Int.mul_comm _ _
  change -H ≤ x - ((x + H) / P) * P ∧ x - ((x + H) / P) * P < H
  omega

theorem roundShiftWords_real_err (x : Int) (sh : Nat) :
    |(roundShiftWords x sh : ℝ) - (x : ℝ) / (2 : ℝ) ^ (64 * sh)| ≤ 1 / 2 := by
  by_cases hsh : sh = 0
  · subst hsh
    simp only [roundShiftWords_zero, Nat.mul_zero, pow_zero, div_one, sub_self, abs_zero]
    norm_num
  · have ⟨hlo, hhi⟩ := roundShiftWords_err x sh (by omega)
    have hP_pos : (0 : ℝ) < (2 : ℝ) ^ (64 * sh) := by positivity
    have hH_eq : ((2 ^ (64 * sh - 1) : Nat) : ℝ) = (2 : ℝ) ^ (64 * sh) / 2 := by
      have : 2 ^ (64 * sh) = 2 * 2 ^ (64 * sh - 1) := by
        have h1 : 64 * sh = (64 * sh - 1) + 1 := by omega
        conv_lhs => rw [h1, Nat.pow_succ, Nat.mul_comm]
      have hcast : (2 : ℝ) ^ (64 * sh) = 2 * ((2 ^ (64 * sh - 1) : Nat) : ℝ) := by exact_mod_cast this
      linarith
    have hlo_r : -((2 ^ (64 * sh - 1) : Nat) : ℝ) ≤
        (x : ℝ) - (roundShiftWords x sh : ℝ) * (2 : ℝ) ^ (64 * sh) := by exact_mod_cast hlo
    have hhi_r : (x : ℝ) - (roundShiftWords x sh : ℝ) * (2 : ℝ) ^ (64 * sh) ≤
        ((2 ^ (64 * sh - 1) : Nat) : ℝ) := by exact_mod_cast hhi.le
    rw [abs_le]
    have hrew : (roundShiftWords x sh : ℝ) - (x : ℝ) / (2 : ℝ) ^ (64 * sh) =
        -((x : ℝ) - (roundShiftWords x sh : ℝ) * (2 : ℝ) ^ (64 * sh)) / (2 : ℝ) ^ (64 * sh) := by
      field_simp [hP_pos.ne']; ring
    rw [hrew, neg_div]
    constructor
    · rw [neg_le, neg_neg, div_le_iff₀ hP_pos]; linarith
    · rw [neg_le, le_div_iff₀ hP_pos]; linarith

theorem roundSplitENeg_bounds (u : Int) (L_res : Nat) (hL : 0 < L_res) :
    -(2 ^ (64 * L_res - 1) : Int) ≤ roundSplitENeg u L_res ∧
    roundSplitENeg u L_res < (2 ^ (64 * L_res - 1) : Int) :=
  roundShiftWords_err u L_res hL

/-- Exact integer row step for `comp_round_tri`: given `d_i`, `U_hi_row`, `U_lo`, and
already-computed negated residuals `e_neg` for `l ∈ [i, j)`, computes `(u_ij, z_ij, e_neg_j)`. -/
def compRoundRowAux (L_res w_hi w_lo : Nat) (d_i : Int)
    (u_hi_row : Nat → Int) (u_lo : Nat → Nat → Int) (i : Nat) :
    Nat → (Nat → Int) × (Nat → Int)
  | 0 => (fun _ => 0, fun _ => 0)
  | m + 1 =>
    let prev := compRoundRowAux L_res w_hi w_lo d_i u_hi_row u_lo i m
    let z_prev := prev.1
    let e_prev := prev.2
    if m < i then
      (z_prev, e_prev)
    else if m = i then
      let z_ii := roundShiftWords d_i L_res
      let e_ii := roundSplitENeg d_i L_res
      (fun c => if c = m then z_ii else z_prev c,
       fun c => if c = m then e_ii else e_prev c)
    else
      let u0 := roundShiftWords (d_i * u_hi_row m) w_hi
      let acc := ∑ l ∈ Finset.Ico i m, e_prev l * u_lo l m
      let corr := roundShiftWords acc w_lo
      let u_im := u0 - corr
      let z_im := roundShiftWords u_im L_res
      let e_im := roundSplitENeg u_im L_res
      (fun c => if c = m then z_im else z_prev c,
       fun c => if c = m then e_im else e_prev c)

/-- Pure-integer High/Low-split `comp_round_tri` output entry `Z[i, j]`. -/
def compRoundZRef (c : CompRoundCfg) (d_tilde : Nat → Int)
    (u_hi u_lo : Nat → Nat → Int) (i j : Nat) : Int :=
  (compRoundRowAux c.L_res c.w_hi c.w_lo (d_tilde i) (u_hi i) u_lo i c.k).1 j

/-- Pure-integer High/Low-split negated residual `e_neg[i, l]` for row `i`, column `l`. -/
def compRoundENegRef (c : CompRoundCfg) (d_tilde : Nat → Int)
    (u_hi u_lo : Nat → Nat → Int) (i l : Nat) : Int :=
  (compRoundRowAux c.L_res c.w_hi c.w_lo (d_tilde i) (u_hi i) u_lo i c.k).2 l

theorem compRoundRowAux_stable (L_res w_hi w_lo : Nat) (d_i : Int)
    (u_hi_row : Nat → Int) (u_lo : Nat → Nat → Int) (i : Nat) :
    ∀ {m n c : Nat}, c < m → m ≤ n →
      (compRoundRowAux L_res w_hi w_lo d_i u_hi_row u_lo i n).1 c =
        (compRoundRowAux L_res w_hi w_lo d_i u_hi_row u_lo i m).1 c ∧
      (compRoundRowAux L_res w_hi w_lo d_i u_hi_row u_lo i n).2 c =
        (compRoundRowAux L_res w_hi w_lo d_i u_hi_row u_lo i m).2 c := by
  intro m n c hcm hmn
  induction hmn with
  | refl => exact ⟨rfl, rfl⟩
  | step hle ih =>
    rename_i n'
    have hle' : m ≤ n' := hle
    have hne : c ≠ n' := by omega
    dsimp only [compRoundRowAux]
    split_ifs <;> simp only [hne, ↓reduceIte, ih.1, ih.2, and_self]

theorem compRoundRowAux_zero_of_lt (L_res w_hi w_lo : Nat) (d_i : Int)
    (u_hi_row : Nat → Int) (u_lo : Nat → Nat → Int) (i : Nat) :
    ∀ (m c : Nat), (c < i ∨ m ≤ c) →
      (compRoundRowAux L_res w_hi w_lo d_i u_hi_row u_lo i m).1 c = 0 ∧
      (compRoundRowAux L_res w_hi w_lo d_i u_hi_row u_lo i m).2 c = 0 := by
  intro m
  induction m with
  | zero => intro c _; exact ⟨rfl, rfl⟩
  | succ m ih =>
    intro c hc
    dsimp only [compRoundRowAux]
    split_ifs with hlt heq
    · exact ih c (by omega)
    · have hne : c ≠ m := by omega
      simp only [hne, ↓reduceIte]; exact ih c (by omega)
    · have hne : c ≠ m := by omega
      simp only [hne, ↓reduceIte]; exact ih c (by omega)

/-- Helper: negated residual `compRoundENegRef` is always bounded by `1/2` in real units. -/
private theorem compRoundENegRef_abs_le (c : CompRoundCfg)
    (d_tilde : Nat → Int) (u_hi u_lo : Nat → Nat → Int) (i j : Fin c.k) :
    |-(compRoundENegRef c d_tilde u_hi u_lo i.val j.val : ℝ) / (2 : ℝ) ^ (64 * c.L_res)| ≤ 1 / 2 := by
  set scale_r : ℝ := (2 : ℝ) ^ (64 * c.L_res)
  have hsc_pos : 0 < scale_r := by positivity
  unfold compRoundENegRef
  by_cases hlt : j.val < i.val
  · have h0 := (compRoundRowAux_zero_of_lt c.L_res c.w_hi c.w_lo (d_tilde i.val) (u_hi i.val) u_lo i.val c.k j.val (Or.inl hlt)).2
    rw [h0]; simp only [Int.cast_zero, neg_zero, zero_div, abs_zero]; norm_num
  · have hst := (compRoundRowAux_stable c.L_res c.w_hi c.w_lo (d_tilde i.val) (u_hi i.val) u_lo i.val
      (m := j.val + 1) (n := c.k) (c := j.val) (Nat.lt_succ_self _) j.isLt).2
    rw [hst]; dsimp only [compRoundRowAux]
    by_cases heq : j.val = i.val
    · split_ifs
      dsimp only
      have hrb := roundShiftWords_real_err (d_tilde i.val) c.L_res
      have heq_sub : -(roundSplitENeg (d_tilde i.val) c.L_res : ℝ) / scale_r =
          (roundShiftWords (d_tilde i.val) c.L_res : ℝ) - (d_tilde i.val : ℝ) / scale_r := by
        unfold roundSplitENeg; push_cast; field_simp [hsc_pos.ne']; ring
      simp only [↓reduceIte]
      rw [heq_sub]; exact hrb
    · split_ifs
      dsimp only
      set u_im := roundShiftWords (d_tilde i.val * u_hi i.val j.val) c.w_hi -
        roundShiftWords (∑ l ∈ Finset.Ico i.val j.val,
          (compRoundRowAux c.L_res c.w_hi c.w_lo (d_tilde i.val) (u_hi i.val) u_lo i.val j.val).2 l * u_lo l j.val) c.w_lo
      have hrb := roundShiftWords_real_err u_im c.L_res
      have heq_sub : -(roundSplitENeg u_im c.L_res : ℝ) / scale_r =
          (roundShiftWords u_im c.L_res : ℝ) - (u_im : ℝ) / scale_r := by
        unfold roundSplitENeg; push_cast; field_simp [hsc_pos.ne']; ring
      simp only [↓reduceIte]
      rw [heq_sub]; exact hrb

/-- Helper: split the `Fin c.k` residual sum for upper-triangular `U_hi` into `[i, j)` + diagonal `j`. -/
private theorem compRound_sum_split (c : CompRoundCfg)
    (d_tilde : Nat → Int) (u_hi u_lo : Nat → Nat → Int)
    (U_hi : Square c.k) (hU_tri : U_hi.IsUpperTriangular)
    (hU_diag : ∀ i : Fin c.k, U_hi i i = 1)
    (i j : Fin c.k) (hij : i ≤ j) :
    let scale_r : ℝ := (2 : ℝ) ^ (64 * c.L_res)
    (∑ l : Fin c.k, (-(compRoundENegRef c d_tilde u_hi u_lo i.val l.val : ℝ) / scale_r) * U_hi l j) =
    (-(compRoundENegRef c d_tilde u_hi u_lo i.val j.val : ℝ) / scale_r) +
      ∑ l ∈ Finset.Ico i.val j.val,
        (-(compRoundENegRef c d_tilde u_hi u_lo i.val l : ℝ) / scale_r) *
          (if hl : l < c.k then U_hi ⟨l, hl⟩ j else 0) := by
  intro scale_r
  have hfin : (∑ l : Fin c.k, (-(compRoundENegRef c d_tilde u_hi u_lo i.val l.val : ℝ) / scale_r) * U_hi l j) =
      ∑ l : Fin c.k, (if hl : l.val < c.k then
        (-(compRoundENegRef c d_tilde u_hi u_lo i.val l.val : ℝ) / scale_r) * U_hi ⟨l.val, hl⟩ j else 0) :=
    Finset.sum_congr rfl fun l _ => by simp only [l.isLt, ↓reduceDIte]
  rw [hfin, Fin.sum_univ_eq_sum_range (fun l => if hl : l < c.k then
        (-(compRoundENegRef c d_tilde u_hi u_lo i.val l : ℝ) / scale_r) * U_hi ⟨l, hl⟩ j else 0) c.k]
  have hsub : Finset.Icc i.val j.val ⊆ Finset.range c.k := fun x hx =>
    Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp hx).2 j.isLt)
  have h1 : (∑ l ∈ Finset.range c.k, if hl : l < c.k then
        (-(compRoundENegRef c d_tilde u_hi u_lo i.val l : ℝ) / scale_r) * U_hi ⟨l, hl⟩ j else 0) =
      ∑ l ∈ Finset.Icc i.val j.val,
        (-(compRoundENegRef c d_tilde u_hi u_lo i.val l : ℝ) / scale_r) *
          (if hl : l < c.k then U_hi ⟨l, hl⟩ j else 0) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun l hl => ?_
      simp only [dite_eq_left (Finset.mem_range.mp (hsub hl))]
    · intro l hl hnot
      have hlt : l < c.k := Finset.mem_range.mp hl
      simp only [dite_eq_left hlt]
      have hor : l < i.val ∨ j.val < l := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot; exact hnot
      rcases hor with hli | hjl
      · have h0 := (compRoundRowAux_zero_of_lt c.L_res c.w_hi c.w_lo (d_tilde i.val) (u_hi i.val) u_lo i.val c.k l (Or.inl hli)).2
        unfold compRoundENegRef; rw [h0]; simp only [Int.cast_zero, neg_zero, zero_div, zero_mul]
      · rw [hU_tri (show j < ⟨l, hlt⟩ from hjl), mul_zero]
  rw [h1]
  have hIcc : Finset.Icc i.val j.val = insert j.val (Finset.Ico i.val j.val) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Ico, lt_self_iff_false, and_false, not_false_eq_true]),
      dite_eq_left j.isLt, hU_diag j, mul_one]

/-- Exact High/Low-split matrix factorization bridge:
For ANY `CompRoundCfg` (`1 ≤ L_res`), positive `d_tilde i` representing
`s * r_hat i * 2^(64 * L_res)`, and unit upper-triangular `U_hi`
(`U_hi[i, i] = 1` and `u_hi i j / 2^(64 * w_hi) = U_hi i j` for `i < j`), the integer
matrix `Z = compRoundZRef` satisfies `castIntMatrix Z = (1 + F_round) * (D_scale * U_hi) + E_acc`,
where `F_round` is upper-triangular with `|F_round i j| ≤ 1 / (2 * d_real j)`, and
`E_acc` is strictly upper-triangular with exact entry bound. -/
theorem compRoundZRef_matrix_decomp (c : CompRoundCfg) (_hc : c.Valid)
    (d_tilde : Nat → Int) (u_hi u_lo : Nat → Nat → Int)
    (hd_pos : ∀ i : Fin c.k, 0 < d_tilde i.val)
    (U_hi : Square c.k) (hU_tri : U_hi.IsUpperTriangular)
    (hU_diag : ∀ i : Fin c.k, U_hi i i = 1)
    (hU_hi_eq : ∀ i j : Fin c.k, i < j →
      U_hi i j = (u_hi i.val j.val : ℝ) / (2 : ℝ) ^ (64 * c.w_hi)) :
    let scale_r : ℝ := (2 : ℝ) ^ (64 * c.L_res)
    let d_real : Fin c.k → ℝ := fun i => (d_tilde i.val : ℝ) / scale_r
    let Z : IntMatrix c.k := Matrix.of fun i j => compRoundZRef c d_tilde u_hi u_lo i.val j.val
    let F_round : Square c.k := Matrix.of fun i j =>
      (-(compRoundENegRef c d_tilde u_hi u_lo i.val j.val : ℝ) / scale_r) / d_real j
    let E_acc : Square c.k := castIntMatrix Z - (1 + F_round) * (Matrix.diagonal d_real * U_hi)
    Z.IsUpperTriangular ∧
    F_round.IsUpperTriangular ∧
    (∀ i j : Fin c.k, |F_round i j| ≤ 1 / (2 * d_real j)) ∧
    (∀ i j : Fin c.k, j ≤ i → E_acc i j = 0) ∧
    (∀ i j : Fin c.k, i < j →
      |E_acc i j| ≤ 1 / scale_r +
        (1 / 2) * ∑ l ∈ Finset.Ico i.val j.val,
          |(u_lo l j.val : ℝ) / (2 : ℝ) ^ (64 * c.w_lo) -
           (u_hi l j.val : ℝ) / (2 : ℝ) ^ (64 * c.w_hi)|) := by
  intro scale_r d_real Z F_round E_acc
  have hsc_pos : 0 < scale_r := by positivity
  have hd_real_pos : ∀ i : Fin c.k, 0 < d_real i := fun i => by
    dsimp only [d_real]
    have : (0 : ℝ) < (d_tilde i.val : ℝ) := by exact_mod_cast hd_pos i
    exact div_pos this hsc_pos
  have hZ_tri : Z.IsUpperTriangular := fun i j hij =>
    (compRoundRowAux_zero_of_lt c.L_res c.w_hi c.w_lo (d_tilde i.val) (u_hi i.val) u_lo i.val c.k j.val (Or.inl hij)).1
  have hF_tri : F_round.IsUpperTriangular := fun i j hij => by
    have he0 := (compRoundRowAux_zero_of_lt c.L_res c.w_hi c.w_lo (d_tilde i.val) (u_hi i.val) u_lo i.val c.k j.val (Or.inl hij)).2
    change (-(compRoundENegRef c d_tilde u_hi u_lo i.val j.val : ℝ) / scale_r) / d_real j = 0
    unfold compRoundENegRef; rw [he0]; simp only [Int.cast_zero, neg_zero, zero_div]
  have hF_abs : ∀ i j : Fin c.k, |F_round i j| ≤ 1 / (2 * d_real j) := fun i j => by
    change |(-(compRoundENegRef c d_tilde u_hi u_lo i.val j.val : ℝ) / scale_r) / d_real j| ≤ _
    rw [abs_div, abs_of_pos (hd_real_pos j), show 1 / (2 * d_real j) = (1 / 2) / d_real j by ring]
    exact div_le_div_of_nonneg_right (compRoundENegRef_abs_le c d_tilde u_hi u_lo i j) (hd_real_pos j).le
  have hprod_entry : ∀ i j : Fin c.k,
      ((1 + F_round) * (Matrix.diagonal d_real * U_hi)) i j =
      d_real i * U_hi i j +
        ∑ l : Fin c.k, (-(compRoundENegRef c d_tilde u_hi u_lo i.val l.val : ℝ) / scale_r) * U_hi l j := by
    intro i j
    rw [add_mul, one_mul, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_apply]
    congr 1; refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.diagonal_mul]
    change ((-(compRoundENegRef c d_tilde u_hi u_lo i.val l.val : ℝ) / scale_r) / d_real l) * (d_real l * U_hi l j) = _
    field_simp [(hd_real_pos l).ne']
  have hsum_split := compRound_sum_split c d_tilde u_hi u_lo U_hi hU_tri hU_diag
  have he_abs := compRoundENegRef_abs_le c d_tilde u_hi u_lo
  refine ⟨hZ_tri, hF_tri, hF_abs, ?_, ?_⟩
  · intro i j hji
    change (Z i j : ℝ) - ((1 + F_round) * (Matrix.diagonal d_real * U_hi)) i j = 0
    rcases lt_or_eq_of_le hji with hlt | hjeq
    · have h1_tri : (1 : Square c.k).IsUpperTriangular := fun a b hab =>
        Matrix.one_apply_ne (ne_of_gt hab)
      have hdiag_tri : (Matrix.diagonal d_real).IsUpperTriangular := fun a b hab =>
        Matrix.diagonal_apply_ne _ (ne_of_gt hab)
      have htri_prod : ((1 + F_round) * (Matrix.diagonal d_real * U_hi)).IsUpperTriangular :=
        (h1_tri.add hF_tri).mul (hdiag_tri.mul hU_tri)
      rw [hZ_tri hlt, Int.cast_zero, htri_prod hlt, sub_zero]
    · subst hjeq
      rw [hprod_entry j j, hU_diag j, mul_one, hsum_split j j le_rfl, Finset.Ico_self, Finset.sum_empty, add_zero]
      have hst := compRoundRowAux_stable c.L_res c.w_hi c.w_lo (d_tilde j.val) (u_hi j.val) u_lo j.val
        (m := j.val + 1) (n := c.k) (c := j.val) (Nat.lt_succ_self _) j.isLt
      change (compRoundZRef c d_tilde u_hi u_lo j.val j.val : ℝ) -
        (d_real j + -(compRoundENegRef c d_tilde u_hi u_lo j.val j.val : ℝ) / scale_r) = 0
      unfold compRoundZRef compRoundENegRef
      rw [hst.1, hst.2]; dsimp only [compRoundRowAux, d_real]
      simp only [lt_irrefl, ↓reduceIte, roundSplitENeg]
      push_cast; field_simp [hsc_pos.ne']; ring
  · intro i j hij
    change |(Z i j : ℝ) - ((1 + F_round) * (Matrix.diagonal d_real * U_hi)) i j| ≤ _
    rw [hprod_entry i j, hsum_split i j hij.le]
    have hst := compRoundRowAux_stable c.L_res c.w_hi c.w_lo (d_tilde i.val) (u_hi i.val) u_lo i.val
      (m := j.val + 1) (n := c.k) (c := j.val) (Nat.lt_succ_self _) j.isLt
    have hze : (Z i j : ℝ) - (-(compRoundENegRef c d_tilde u_hi u_lo i.val j.val : ℝ) / scale_r) =
        ((roundShiftWords (d_tilde i.val * u_hi i.val j.val) c.w_hi : ℝ) -
         (roundShiftWords (∑ l ∈ Finset.Ico i.val j.val,
            compRoundENegRef c d_tilde u_hi u_lo i.val l * u_lo l j.val) c.w_lo : ℝ)) / scale_r := by
      change (compRoundZRef c d_tilde u_hi u_lo i.val j.val : ℝ) -
        (-(compRoundENegRef c d_tilde u_hi u_lo i.val j.val : ℝ) / scale_r) = _
      unfold compRoundZRef compRoundENegRef
      rw [hst.1, hst.2]; dsimp only [compRoundRowAux]
      simp only [show ¬(j.val < i.val) by omega, show j.val ≠ i.val by omega, ↓reduceIte, roundSplitENeg]
      have hsum_eq : (∑ l ∈ Finset.Ico i.val j.val,
          (compRoundRowAux c.L_res c.w_hi c.w_lo (d_tilde i.val) (u_hi i.val) u_lo i.val j.val).2 l * u_lo l j.val) =
          ∑ l ∈ Finset.Ico i.val j.val,
          (compRoundRowAux c.L_res c.w_hi c.w_lo (d_tilde i.val) (u_hi i.val) u_lo i.val c.k).2 l * u_lo l j.val := by
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlj : l < j.val := (Finset.mem_Ico.mp hl).2
        rw [(compRoundRowAux_stable c.L_res c.w_hi c.w_lo (d_tilde i.val) (u_hi i.val) u_lo i.val hlj j.isLt.le).2]
      rw [hsum_eq]; push_cast; field_simp [hsc_pos.ne']; ring
    set acc_int : Int := ∑ l ∈ Finset.Ico i.val j.val, compRoundENegRef c d_tilde u_hi u_lo i.val l * u_lo l j.val
    have hdiff_split :
        (Z i j : ℝ) - (d_real i * U_hi i j +
          (-(compRoundENegRef c d_tilde u_hi u_lo i.val j.val : ℝ) / scale_r +
            ∑ l ∈ Finset.Ico i.val j.val,
              (-(compRoundENegRef c d_tilde u_hi u_lo i.val l : ℝ) / scale_r) *
                (if hl : l < c.k then U_hi ⟨l, hl⟩ j else 0))) =
        ((roundShiftWords (d_tilde i.val * u_hi i.val j.val) c.w_hi : ℝ) -
          (d_tilde i.val * u_hi i.val j.val : Int) / (2 : ℝ) ^ (64 * c.w_hi)) / scale_r -
        ((roundShiftWords acc_int c.w_lo : ℝ) - (acc_int : ℝ) / (2 : ℝ) ^ (64 * c.w_lo)) / scale_r +
        ∑ l ∈ Finset.Ico i.val j.val,
          (-(compRoundENegRef c d_tilde u_hi u_lo i.val l : ℝ) / scale_r) *
            ((u_lo l j.val : ℝ) / (2 : ℝ) ^ (64 * c.w_lo) -
             (u_hi l j.val : ℝ) / (2 : ℝ) ^ (64 * c.w_hi)) := by
      have hu0_id : d_real i * U_hi i j =
          ((d_tilde i.val * u_hi i.val j.val : Int) / (2 : ℝ) ^ (64 * c.w_hi)) / scale_r := by
        dsimp only [d_real]; rw [hU_hi_eq i j hij]; push_cast; ring
      have hacc_id : ((acc_int : ℝ) / (2 : ℝ) ^ (64 * c.w_lo)) / scale_r =
          -∑ l ∈ Finset.Ico i.val j.val,
            (-(compRoundENegRef c d_tilde u_hi u_lo i.val l : ℝ) / scale_r) *
              ((u_lo l j.val : ℝ) / (2 : ℝ) ^ (64 * c.w_lo)) := by
        dsimp only [acc_int]; push_cast
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      have hhi_sum : (∑ l ∈ Finset.Ico i.val j.val,
            (-(compRoundENegRef c d_tilde u_hi u_lo i.val l : ℝ) / scale_r) *
              (if hl : l < c.k then U_hi ⟨l, hl⟩ j else 0)) =
          ∑ l ∈ Finset.Ico i.val j.val,
            (-(compRoundENegRef c d_tilde u_hi u_lo i.val l : ℝ) / scale_r) *
              ((u_hi l j.val : ℝ) / (2 : ℝ) ^ (64 * c.w_hi)) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlj : l < j.val := (Finset.mem_Ico.mp hl).2
        have hlk : l < c.k := lt_trans hlj j.isLt
        rw [dite_eq_left hlk, hU_hi_eq ⟨l, hlk⟩ j hlj]
      have hsum_sub : (∑ l ∈ Finset.Ico i.val j.val,
            (-(compRoundENegRef c d_tilde u_hi u_lo i.val l : ℝ) / scale_r) *
              ((u_lo l j.val : ℝ) / (2 : ℝ) ^ (64 * c.w_lo) -
               (u_hi l j.val : ℝ) / (2 : ℝ) ^ (64 * c.w_hi))) =
          (∑ l ∈ Finset.Ico i.val j.val,
            (-(compRoundENegRef c d_tilde u_hi u_lo i.val l : ℝ) / scale_r) *
              ((u_lo l j.val : ℝ) / (2 : ℝ) ^ (64 * c.w_lo))) -
          (∑ l ∈ Finset.Ico i.val j.val,
            (-(compRoundENegRef c d_tilde u_hi u_lo i.val l : ℝ) / scale_r) *
              ((u_hi l j.val : ℝ) / (2 : ℝ) ^ (64 * c.w_hi))) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ => by ring
      rw [sub_div, sub_div, hhi_sum, hsum_sub, hu0_id, hacc_id]
      have hze' : (Z i j : ℝ) - (-(compRoundENegRef c d_tilde u_hi u_lo i.val j.val : ℝ) / scale_r) =
          (roundShiftWords (d_tilde i.val * u_hi i.val j.val) c.w_hi : ℝ) / scale_r -
          (roundShiftWords acc_int c.w_lo : ℝ) / scale_r := by
        rw [hze, sub_div]
      linarith
    rw [hdiff_split]
    have he1 := roundShiftWords_real_err (d_tilde i.val * u_hi i.val j.val) c.w_hi
    have he2 := roundShiftWords_real_err acc_int c.w_lo
    have htri1 : |((roundShiftWords (d_tilde i.val * u_hi i.val j.val) c.w_hi : ℝ) -
          (d_tilde i.val * u_hi i.val j.val : Int) / (2 : ℝ) ^ (64 * c.w_hi)) / scale_r -
        ((roundShiftWords acc_int c.w_lo : ℝ) - (acc_int : ℝ) / (2 : ℝ) ^ (64 * c.w_lo)) / scale_r| ≤
        1 / scale_r := by
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_div, abs_of_pos hsc_pos]
      have h1 := div_le_div_of_nonneg_right he1 hsc_pos.le
      have h2 := div_le_div_of_nonneg_right he2 hsc_pos.le
      have hsum_half : (1 / 2 : ℝ) / scale_r + (1 / 2 : ℝ) / scale_r = 1 / scale_r := by ring
      linarith
    have htri2 : |∑ l ∈ Finset.Ico i.val j.val,
          (-(compRoundENegRef c d_tilde u_hi u_lo i.val l : ℝ) / scale_r) *
            ((u_lo l j.val : ℝ) / (2 : ℝ) ^ (64 * c.w_lo) -
             (u_hi l j.val : ℝ) / (2 : ℝ) ^ (64 * c.w_hi))| ≤
        (1 / 2) * ∑ l ∈ Finset.Ico i.val j.val,
          |(u_lo l j.val : ℝ) / (2 : ℝ) ^ (64 * c.w_lo) -
           (u_hi l j.val : ℝ) / (2 : ℝ) ^ (64 * c.w_hi)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl => ?_
      have hlk : l < c.k := lt_trans (Finset.mem_Ico.mp hl).2 j.isLt
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (he_abs i ⟨l, hlk⟩) (abs_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add htri1 htri2)

-- =====================================================================
-- Section 2: Relocatable `biSignExtCode` (17 instrs)
-- =====================================================================

/-- Relocatable `L_src → L_dst` two's-complement sign extension (17 instrs).
Args: `x10 = dst`, `x11 = src`, `x12 = L_src`, `x13 = L_dst` (`1 ≤ L_src ≤ L_dst`).
Preserves ALL `IsNotTemp` (`ra, s0..s11, x10..x17`); touches ONLY `dst[0..L_dst-1]`. -/
def biSignExtCode : List Instruction :=
  [ .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 0:  i = 0
  , .base (.BGEU .x5  .x12 (relBranchOff 1 9))       -- 1:  if i >= L_src goto 9
  , .base (.SLLI .x6  .x5  (3#6))                    -- 2:  8 * i
  , .base (.ADD  .x7  .x11 .x6)                      -- 3:  src + 8 * i
  , .base (.LD   .x28 .x7  (0 : BitVec 12))          -- 4:  w = src[i]
  , .base (.ADD  .x7  .x10 .x6)                      -- 5:  dst + 8 * i
  , .base (.SD   .x7  .x28 (0 : BitVec 12))          -- 6:  dst[i] = w
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 7:  i++
  , .base (.JAL  .x0  (relJalOff 8 1))               -- 8:  goto 1
  , .base (.SRAI .x28 .x28 (63#6))                   -- 9:  fill = sgn(w)
  , .base (.BGEU .x5  .x13 (relBranchOff 10 16))     -- 10: if i >= L_dst goto 16
  , .base (.SLLI .x6  .x5  (3#6))                    -- 11: 8 * i
  , .base (.ADD  .x7  .x10 .x6)                      -- 12: dst + 8 * i
  , .base (.SD   .x7  .x28 (0 : BitVec 12))          -- 13: dst[i] = fill
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 14: i++
  , .base (.JAL  .x0  (relJalOff 15 10))             -- 15: goto 10
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 16: ret
  ]

theorem biSignExtCode_encodable : biSignExtCode.all isEncodable = true := by decide

/-- Pure algebraic proof that sign-extending limbs preserves `getS`. -/
private theorem getS_signExt_eq {s s' : State} {dst src L_src L_dst : Nat}
    (hLpos : 0 < L_src) (hle : L_src ≤ L_dst)
    (hlo : ∀ j, j < L_src → rdW s' (dst + 8 * j) = rdW s (src + 8 * j))
    (hhi : ∀ j, L_src ≤ j → j < L_dst →
      rdW s' (dst + 8 * j) = BitVec.sshiftRight (rdW s (src + 8 * (L_src - 1))) 63) :
    getS s' dst L_dst = getS s src L_src := by
  have ⟨hlo_s, hhi_s⟩ := getS_bounds s src L_src hLpos
  have hpow_le : (2 ^ (64 * L_src - 1) : Int) ≤ (2 ^ (64 * L_dst - 1) : Int) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
  apply getS_eq_val_of_getU (by omega) (by linarith) (by linarith)
  have hsp := getU_split_at s' dst L_dst L_src hle
  have hlo_u : getU s' dst L_src = getU s src L_src := getU_congr_ptr hlo
  rw [hsp, hlo_u, getS_eq_getU_sub_sign s src L_src hLpos]
  have hfill : ∀ m, m ≤ L_dst - L_src →
      getU s' (dst + 8 * L_src) m =
        if (rdW s (src + 8 * (L_src - 1))).toNat < 2 ^ 63 then 0 else 2 ^ (64 * m) - 1 := by
    intro m
    induction m with
    | zero => intro _; rw [getU_zero]; split_ifs <;> rfl
    | succ m ih =>
      intro hm
      rw [getU_succ, ih (by omega)]
      have haddr : dst + 8 * L_src + 8 * m = dst + 8 * (L_src + m) := by omega
      rw [haddr, hhi (L_src + m) (by omega) (by omega), bv64_srai63_toNat]
      by_cases h : (rdW s (src + 8 * (L_src - 1))).toNat < 2 ^ 63
      · simp only [h, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
      · simp only [h, ↓reduceIte]
        have hpow : 2 ^ (64 * (m + 1)) = 2 ^ 64 * 2 ^ (64 * m) := by
          rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
        have hp1 : 1 ≤ 2 ^ (64 * m) := Nat.one_le_two_pow
        have hp2 : 1 ≤ 2 ^ 64 := by decide
        have hp3 : 1 ≤ 2 ^ 64 * 2 ^ (64 * m) := Nat.mul_pos hp2 hp1
        rw [hpow]; zify [hp1, hp2, hp3]; ring
  rw [hfill (L_dst - L_src) le_rfl]
  by_cases h : (rdW s (src + 8 * (L_src - 1))).toNat < 2 ^ 63
  · simp only [h, ↓reduceIte, Nat.zero_mul, Nat.add_zero, Int.sub_zero, Int.sub_self, Int.zero_emod]
  · simp only [h, ↓reduceIte]
    have hpow : 2 ^ (64 * (L_dst - L_src)) * 2 ^ (64 * L_src) = 2 ^ (64 * L_dst) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hp1 : 1 ≤ 2 ^ (64 * (L_dst - L_src)) := Nat.one_le_two_pow
    have hdiff : ((getU s src L_src + (2 ^ (64 * (L_dst - L_src)) - 1) * 2 ^ (64 * L_src) : Nat) : Int) -
        ((getU s src L_src : Int) - (2 ^ (64 * L_src) : Int)) = (2 ^ (64 * L_dst) : Int) := by
      have hpow_i : ((2 ^ (64 * (L_dst - L_src)) : Nat) : Int) * (2 ^ (64 * L_src) : Int) = (2 ^ (64 * L_dst) : Int) := by
        exact_mod_cast hpow
      zify [hp1]; linarith
    rw [hdiff, Int.emod_self]

private theorem biSignExt_copy_step {regions : MemoryRegions} {image : Image}
    {base dst src L_src L_dst k : Nat} {s st : State}
    (hslice : SliceAt image base biSignExtCode)
    (hdst : BufOk regions image dst L_dst true) (hsrc : BufOk regions image src L_src false)
    (hdisj : dst = src ∨ dst + 8 * L_dst ≤ src ∨ src + 8 * L_src ≤ dst)
    (hle : L_src ≤ L_dst) (hLd : L_dst < 2 ^ 58) (hk : k < L_src)
    (hpc : st.pc = pcAt (base + 1)) (hx5 : st.getReg .x5 = BitVec.ofNat 64 k)
    (hreg : ∀ r, IsNotTemp r → st.getReg r = s.getReg r)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L_src)
    (hlo : ∀ j, j < k → rdW st (dst + 8 * j) = rdW s (src + 8 * j))
    (hsrc_k : ∀ j, k ≤ j → j < L_src → rdW st (src + 8 * j) = rdW s (src + 8 * j)) :
    ∃ st' : State, GuardedRunsLe regions image st st' 8 8 ∧
      MemOnlyIn st st' dst (dst + 8 * L_dst) ∧
      st'.pc = pcAt (base + 1) ∧ st'.getReg .x5 = BitVec.ofNat 64 (k + 1) ∧
      (∀ r, IsNotTemp r → st'.getReg r = s.getReg r) ∧
      (∀ j, j < k + 1 → rdW st' (dst + 8 * j) = rdW s (src + 8 * j)) ∧
      (∀ j, k + 1 ≤ j → j < L_src → rdW st' (src + 8 * j) = rdW s (src + 8 * j)) ∧
      (0 < k + 1 → st'.getReg .x28 = rdW s (src + 8 * k)) := by
  have hlt : (st.getReg .x5).toNat < (st.getReg .x12).toNat := by
    rw [hx5, (hreg .x12 (by decide)).trans hx12, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hk
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc) hpc hlt
  obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx7_3, hrt3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct2) hpct2 (by decide)
  have h6_off : t2.getReg .x6 = BitVec.ofNat 64 (8 * k) := by rw [hx6_2, hrt1 .x5, hx5, slli3_eq_mul8' (by omega)]
  have hsrc_addr : t3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (src + 8 * k) := by
    rw [sext12_zero, BitVec.add_zero, hx7_3, hrt2 .x11 (by decide), hrt1 .x11,
        (hreg .x11 (by decide)).trans hx11, h6_off, bv64_add]
  obtain ⟨t4, rt4, hpct4, hmt4, hx28_4, hrt4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct3)
      hpct3 hsrc hk hsrc_addr (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx7_5, hrt5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct4) hpct4 (by decide)
  have hdst_addr : t5.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * k) := by
    rw [sext12_zero, BitVec.add_zero, hx7_5, hrt4 .x10 (by decide), hrt3 .x10 (by decide),
        hrt2 .x10 (by decide), hrt1 .x10, (hreg .x10 (by decide)).trans hx10,
        hrt4 .x6 (by decide), hrt3 .x6 (by decide), h6_off, bv64_add]
  obtain ⟨t6, rt6, hpct6, hrd6_eq, hrd6_ne, hrt6⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct5)
      hpct5 hdst (by omega) hdst_addr
  obtain ⟨t7, rt7, hpct7, hmt7, hx5_7, hrt7⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct6) hpct6
      (by decide) ((hrt6 .x5).trans ((hrt5 .x5 (by decide)).trans ((hrt4 .x5 (by decide)).trans
        ((hrt3 .x5 (by decide)).trans ((hrt2 .x5 (by decide)).trans ((hrt1 .x5).trans hx5)))))) (by decide)
  obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct7) hpct7
      (pcAt_jl base (by omega) (by decide) (by decide))
  have hm_pre : t5.mem = st.mem := hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))
  have hm_post : t8.mem = t6.mem := hmt8.trans hmt7
  have hw_eq : t5.getReg .x28 = rdW s (src + 8 * k) := by
    rw [hrt5 .x28 (by decide), hx28_4]; unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]; exact hsrc_k k le_rfl hk
  refine ⟨t8, GuardedRunsLe.of_exact (((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8),
    fun a ha hdisj' => by
      have hne : a ≠ dst + 8 * k := by omega
      calc rdW t8 a = rdW t6 a := by unfold rdW MachineState.getMem; rw [hm_post]
        _ = rdW t5 a := hrd6_ne a ha hne
        _ = rdW st a := by unfold rdW MachineState.getMem; rw [hm_pre],
    hpct8, (hrt8 .x5).trans hx5_7,
    fun r hr => (hrt8 r).trans ((hrt7 r hr.1).trans ((hrt6 r).trans ((hrt5 r hr.2.2.1).trans
      ((hrt4 r hr.2.2.2.1).trans ((hrt3 r hr.2.2.1).trans ((hrt2 r hr.2.1).trans ((hrt1 r).trans (hreg r hr)))))))),
    fun j hj => by
      by_cases hjk : j = k
      · subst hjk
        rw [show rdW t8 (dst + 8 * j) = rdW t6 (dst + 8 * j) by unfold rdW MachineState.getMem; rw [hm_post],
            hrd6_eq, hw_eq]
      · have hne : dst + 8 * j ≠ dst + 8 * k := by omega
        calc rdW t8 (dst + 8 * j) = rdW t6 (dst + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_post]
          _ = rdW t5 (dst + 8 * j) := hrd6_ne _ (by have := hdst.lt_pow64; omega) hne
          _ = rdW st (dst + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_pre]
          _ = rdW s (src + 8 * j) := hlo j (by omega),
    fun j hjk hjL => by
      have hne : src + 8 * j ≠ dst + 8 * k := by rcases hdisj with rfl | h | h <;> omega
      calc rdW t8 (src + 8 * j) = rdW t6 (src + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_post]
        _ = rdW t5 (src + 8 * j) := hrd6_ne _ (by have := hsrc.lt_pow64; omega) hne
        _ = rdW st (src + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_pre]
        _ = rdW s (src + 8 * j) := hsrc_k j (by omega) hjL,
    fun _ => by rw [hrt8 .x28, hrt7 .x28 (by decide), hrt6 .x28, hw_eq]⟩

theorem biSignExt_spec {regions : MemoryRegions} {image : Image}
    {base dst src L_src L_dst ret : Nat} {s : State}
    (hslice : SliceAt image base biSignExtCode)
    (hdst : BufOk regions image dst L_dst true)
    (hsrc : BufOk regions image src L_src false)
    (hdisj : dst = src ∨ dst + 8 * L_dst ≤ src ∨ src + 8 * L_src ≤ dst)
    (hLpos : 0 < L_src) (hle : L_src ≤ L_dst) (hLd : L_dst < 2 ^ 58)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L_src)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L_dst) :
    ∃ s' : State, GuardedRunsLe regions image s s' (5 + 8 * L_src + 6 * (L_dst - L_src))
        (5 + 8 * L_src + 6 * (L_dst - L_src)) ∧
      s'.pc = pcAt ret ∧
      (∀ r, IsNotTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L_dst) ∧
      getS s' dst L_dst = getS s src L_src := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  rw [sext12_zero] at hx5_1
  let Inv1 : Nat → State → Prop := fun k st =>
    st.pc = pcAt (base + 1) ∧ st.getReg .x5 = BitVec.ofNat 64 k ∧
    (∀ r, IsNotTemp r → st.getReg r = s.getReg r) ∧
    (∀ j, j < k → rdW st (dst + 8 * j) = rdW s (src + 8 * j)) ∧
    (∀ j, k ≤ j → j < L_src → rdW st (src + 8 * j) = rdW s (src + 8 * j)) ∧
    (0 < k → st.getReg .x28 = rdW s (src + 8 * (k - 1)))
  have h0_1 : Inv1 0 s1 := ⟨hpc1, hx5_1, fun r hr => hr1 r hr.1,
    fun _ hj => absurd hj (Nat.not_lt_zero _),
    fun j _ _ => by unfold rdW MachineState.getMem; rw [hm1], fun h => absurd h (Nat.lt_irrefl 0)⟩
  obtain ⟨s2, rloop1, hm12, hpc2, hx5_2, hreg2, hlo2, _, hx28_2⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * L_dst))
      (fun st => MemOnlyIn.refl st dst (dst + 8 * L_dst))
      (fun _ _ _ => MemOnlyIn.trans) L_src
      (fun k st hk ⟨hpc_k, hx5_k, hreg_k, hlo_k, hsrc_k, _⟩ =>
        biSignExt_copy_step hslice hdst hsrc hdisj hle hLd hk hpc_k hx5_k hreg_k hx10 hx11 hx12 hlo_k hsrc_k) h0_1
  -- Exit loop 1 + SRAI 63 (indices 1, 9)
  have hge1 : (s2.getReg .x12).toNat ≤ (s2.getReg .x5).toNat := by
    rw [hx5_2, (hreg2 .x12 (by decide)).trans hx12, bv64_toNat_eq (by omega)]
  obtain ⟨m1, rm1, hpcm1, hmm1, hrm1⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc2) hpc2 hge1
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨m2, rm2, hpcm2, hmm2, hx28_m2, hrm2⟩ :=
    step_srai_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpcm1) hpcm1 (by decide)
  set fill := BitVec.sshiftRight (rdW s (src + 8 * (L_src - 1))) 63
  have hfill_eq : m2.getReg .x28 = fill := by
    rw [hx28_m2, hrm1 .x28, hx28_2 hLpos]; rfl
  -- Loop 2: fill L_src .. L_dst - 1
  let Inv2 : Nat → State → Prop := fun d st =>
    st.pc = pcAt (base + 10) ∧ st.getReg .x5 = BitVec.ofNat 64 (L_src + d) ∧
    st.getReg .x28 = fill ∧
    (∀ r, IsNotTemp r → st.getReg r = s.getReg r) ∧
    (∀ j, j < L_src → rdW st (dst + 8 * j) = rdW s (src + 8 * j)) ∧
    (∀ j, L_src ≤ j → j < L_src + d → rdW st (dst + 8 * j) = fill)
  have h0_2 : Inv2 0 m2 := ⟨hpcm2, (hrm2 .x5 (by decide)).trans ((hrm1 .x5).trans hx5_2), hfill_eq,
    fun r hr => (hrm2 r hr.2.2.2.1).trans ((hrm1 r).trans (hreg2 r hr)),
    fun j hj => by unfold rdW MachineState.getMem; rw [hmm2, hmm1]; exact hlo2 j hj,
    fun _ h1 h2 => by omega⟩
  have hstep2 : ∀ d st, d < L_dst - L_src → Inv2 d st →
      ∃ st', GuardedRunsLe regions image st st' 6 6 ∧
        MemOnlyIn st st' dst (dst + 8 * L_dst) ∧ Inv2 (d + 1) st' := by
    intro d st hd ⟨hpc_d, hx5_d, hx28_d, hreg_d, hlo_d, hhi_d⟩
    have hlt : (st.getReg .x5).toNat < (st.getReg .x13).toNat := by
      rw [hx5_d, (hreg_d .x13 (by decide)).trans hx13, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc_d) hpc_d hlt
    obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx7_3, hrt3⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct2) hpct2 (by decide)
    have hdst_addr : t3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * (L_src + d)) := by
      rw [sext12_zero, BitVec.add_zero, hx7_3, hrt2 .x10 (by decide), hrt1 .x10,
          (hreg_d .x10 (by decide)).trans hx10, hx6_2, hrt1 .x5, hx5_d, slli3_eq_mul8' (by omega), bv64_add]
    obtain ⟨t4, rt4, hpct4, hrd4_eq, hrd4_ne, hrt4⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct3)
        hpct3 hdst (by omega) hdst_addr
    obtain ⟨t5, rt5, hpct5, hmt5, hx5_5, hrt5⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct4) hpct4
        (by decide) ((hrt4 .x5).trans ((hrt3 .x5 (by decide)).trans ((hrt2 .x5 (by decide)).trans
          ((hrt1 .x5).trans hx5_d)))) (by decide)
    obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct5) hpct5
        (pcAt_jl base (by omega) (by decide) (by decide))
    have hm_pre : t3.mem = st.mem := hmt3.trans (hmt2.trans hmt1)
    have hm_post : t6.mem = t4.mem := hmt6.trans hmt5
    have hfill_t3 : t3.getReg .x28 = fill :=
      (hrt3 .x28 (by decide)).trans ((hrt2 .x28 (by decide)).trans ((hrt1 .x28).trans hx28_d))
    refine ⟨t6, GuardedRunsLe.of_exact (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6),
      fun a ha hdisj' => by
        have hne : a ≠ dst + 8 * (L_src + d) := by omega
        calc rdW t6 a = rdW t4 a := by unfold rdW MachineState.getMem; rw [hm_post]
          _ = rdW t3 a := hrd4_ne a ha hne
          _ = rdW st a := by unfold rdW MachineState.getMem; rw [hm_pre],
      hpct6, by rw [hrt6 .x5, hx5_5, Nat.add_assoc],
      (hrt6 .x28).trans ((hrt5 .x28 (by decide)).trans ((hrt4 .x28).trans hfill_t3)),
      fun r hr => (hrt6 r).trans ((hrt5 r hr.1).trans ((hrt4 r).trans ((hrt3 r hr.2.2.1).trans
        ((hrt2 r hr.2.1).trans ((hrt1 r).trans (hreg_d r hr)))))),
      fun j hj => by
        have hne : dst + 8 * j ≠ dst + 8 * (L_src + d) := by omega
        calc rdW t6 (dst + 8 * j) = rdW t4 (dst + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_post]
          _ = rdW t3 (dst + 8 * j) := hrd4_ne _ (by have := hdst.lt_pow64; omega) hne
          _ = rdW st (dst + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_pre]
          _ = rdW s (src + 8 * j) := hlo_d j hj,
      fun j hj1 hj2 => by
        by_cases hjeq : j = L_src + d
        · subst hjeq
          rw [show rdW t6 (dst + 8 * (L_src + d)) = rdW t4 (dst + 8 * (L_src + d)) by unfold rdW MachineState.getMem; rw [hm_post],
              hrd4_eq, hfill_t3]
        · have hne : dst + 8 * j ≠ dst + 8 * (L_src + d) := by omega
          calc rdW t6 (dst + 8 * j) = rdW t4 (dst + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_post]
            _ = rdW t3 (dst + 8 * j) := hrd4_ne _ (by have := hdst.lt_pow64; omega) hne
            _ = rdW st (dst + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_pre]
            _ = fill := hhi_d j hj1 (by omega)⟩
  obtain ⟨s3, rloop2, hm23, hpc3, hx5_3, _, hreg3, hlo3, hhi3⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * L_dst))
      (fun st => MemOnlyIn.refl st dst (dst + 8 * L_dst))
      (fun _ _ _ => MemOnlyIn.trans) (L_dst - L_src) hstep2 h0_2
  have hge2 : (s3.getReg .x13).toNat ≤ (s3.getReg .x5).toNat := by
    rw [hx5_3, (hreg3 .x13 (by decide)).trans hx13, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
  obtain ⟨e1, re1, hpce1, hme1, hre1⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc3) hpc3 hge2
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨sf, rsf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpce1) hpce1
      ((hre1 .x1).trans ((hreg3 .x1 (by decide)).trans hra)) hret
  have hrun := ((((GuardedRunsLe.of_exact r1).thenDo rloop1).thenDo
    (GuardedRunsLe.of_exact (rm1.thenDo rm2))).thenDo rloop2).thenDo
    (GuardedRunsLe.of_exact (re1.thenDo rsf))
  refine ⟨sf, hrun.mono (by omega) (by omega), hpcf,
    fun r hr => (hrf r).trans ((hre1 r).trans (hreg3 r hr)),
    (((MemOnlyIn.of_mem_eq hm1 _ _).trans hm12).trans
      (MemOnlyIn.of_mem_eq (hmm2.trans hmm1) _ _)).trans
      (hm23.trans (MemOnlyIn.of_mem_eq (hmf.trans hme1) _ _)),
    getS_signExt_eq hLpos hle
      (fun j hj => by unfold rdW MachineState.getMem; rw [hmf, hme1]; exact hlo3 j hj)
      (fun j hj1 hj2 => by unfold rdW MachineState.getMem; rw [hmf, hme1]; exact hhi3 j hj1 (by omega))⟩

-- =====================================================================
-- Section 3: Relocatable `biRoundShiftWordsCode` (21 instrs)
-- =====================================================================

/-- Relocatable word-aligned rounding right-shift by `sh` 64-bit limbs (21 instrs).
Args: `x10 = dst`, `x11 = src`, `x12 = sh`, `x13 = L_out` (`1 ≤ L_out`, `sh + L_out ≤ L_in`).
Preserves ALL `IsNotTemp` (`ra, s0..s11, x10..x17`); touches ONLY `dst[0..L_out-1]`. -/
def biRoundShiftWordsCode : List Instruction :=
  [ .base (.ADDI .x6  .x0  (0 : BitVec 12))          -- 0:  carry = 0
  , .base (.BEQ  .x12 .x0  (relBranchOff 1 7))       -- 1:  if sh == 0 goto 7
  , .base (.ADDI .x5  .x12 (BitVec.ofInt 12 (-1)))   -- 2:  sh - 1
  , .base (.SLLI .x5  .x5  (3#6))                    -- 3:  8 * (sh - 1)
  , .base (.ADD  .x5  .x11 .x5)                      -- 4:  src + 8 * (sh - 1)
  , .base (.LD   .x6  .x5  (0 : BitVec 12))          -- 5:  src[sh - 1]
  , .base (.SRLI .x6  .x6  (63#6))                   -- 6:  carry = bit63(src[sh - 1])
  , .base (.SLLI .x28 .x12 (3#6))                    -- 7:  8 * sh
  , .base (.ADD  .x28 .x11 .x28)                     -- 8:  src_hi = src + 8 * sh
  , .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 9:  i = 0
  , .base (.BGEU .x5  .x13 (relBranchOff 10 20))     -- 10: if i >= L_out goto 20 (ret)
  , .base (.SLLI .x7  .x5  (3#6))                    -- 11: 8 * i
  , .base (.ADD  .x29 .x28 .x7)                      -- 12: src_hi + 8 * i
  , .base (.LD   .x29 .x29 (0 : BitVec 12))          -- 13: w = src[sh + i]
  , .base (.ADD  .x30 .x29 .x6)                      -- 14: sum = w + carry
  , .base (.SLTU .x6  .x30 .x29)                     -- 15: carry' = (sum < w)
  , .base (.ADD  .x7  .x10 .x7)                      -- 16: dst + 8 * i
  , .base (.SD   .x7  .x30 (0 : BitVec 12))          -- 17: dst[i] = sum
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 18: i++
  , .base (.JAL  .x0  (relJalOff 19 10))             -- 19: goto 10
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 20: ret
  ]

theorem biRoundShiftWordsCode_encodable : biRoundShiftWordsCode.all isEncodable = true := by decide

/-- Pure algebraic proof for `biRoundShiftWordsCode`. -/
private theorem getS_roundShiftWords_of_getU {s s' : State} {dst src L_in sh L_out carry c0 : Nat}
    (hLout : 0 < L_out) (hfit_in : sh + L_out ≤ L_in)
    (hc0 : c0 = if sh = 0 then 0 else (rdW s (src + 8 * (sh - 1))).toNat / 2 ^ 63)
    (hsum : getU s' dst L_out + carry * 2 ^ (64 * L_out) = getU s (src + 8 * sh) L_out + c0)
    (hlo : -(2 ^ (64 * L_out - 1) : Int) ≤ roundShiftWords (getS s src L_in) sh)
    (hhi : roundShiftWords (getS s src L_in) sh < (2 ^ (64 * L_out - 1) : Int)) :
    getS s' dst L_out = roundShiftWords (getS s src L_in) sh := by
  apply getS_eq_val_of_getU hLout hlo hhi
  have hsum_i : (getU s' dst L_out : Int) + (carry : Int) * (2 ^ (64 * L_out) : Int) =
      (getU s (src + 8 * sh) L_out : Int) + (c0 : Int) := by exact_mod_cast hsum
  have hsp_hi := getU_split_at s (src + 8 * sh) (L_in - sh) L_out (by omega)
  have hsp_full := getU_split_at s src L_in sh (by omega)
  by_cases hsh : sh = 0
  · subst hsh
    simp only [↓reduceIte] at hc0
    rw [roundShiftWords_zero, getS_eq_getU_sub_sign s src L_in (by omega)]
    rw [Nat.mul_zero, Nat.add_zero, Nat.sub_zero] at hsp_hi
    have hpow_dvd : (2 ^ (64 * L_out) : Int) ∣ (2 ^ (64 * L_in) : Int) := by
      exact_mod_cast Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨m, hm⟩ := hpow_dvd
    have hsp_i : (getU s src L_in : Int) = (getU s src L_out : Int) +
        (getU s (src + 8 * L_out) (L_in - L_out) : Int) * (2 ^ (64 * L_out) : Int) := by
      exact_mod_cast hsp_hi
    set sgn : Int := if (rdW s (src + 8 * (L_in - 1))).toNat < 2 ^ 63 then 0 else 1
    have hdiff : (getU s' dst L_out : Int) -
        ((getU s src L_in : Int) - (if (rdW s (src + 8 * (L_in - 1))).toNat < 2 ^ 63 then 0 else (2 ^ (64 * L_in) : Int))) =
        (2 ^ (64 * L_out) : Int) * (sgn * m - carry - getU s (src + 8 * L_out) (L_in - L_out)) := by
      rw [hc0] at hsum_i; simp only [Nat.mul_zero, Nat.cast_zero, add_zero] at hsum_i
      dsimp [sgn]; split_ifs <;> linarith
    rw [hdiff, Int.mul_emod_right]
  · simp only [hsh, ↓reduceIte] at hc0
    unfold roundShiftWords; simp only [hsh, ↓reduceIte]
    have hlo_lt : getU s src sh < 2 ^ (64 * sh) := getU_lt s src sh
    have htop := getU_split_top s src sh (by omega)
    have hlo1 := getU_lt s src (sh - 1)
    have hph : 2 ^ (64 * sh - 1) = 2 ^ 63 * 2 ^ (64 * (sh - 1)) := by
      rw [show 64 * sh - 1 = 63 + 64 * (sh - 1) by omega, Nat.pow_add]
    have hpos_s : 0 < 2 ^ (64 * (sh - 1)) := by positivity
    have hw_lt := (rdW s (src + 8 * (sh - 1))).isLt
    have hc0_eq : (getU s src sh + 2 ^ (64 * sh - 1)) / 2 ^ (64 * sh) = c0 := by
      rw [hc0]
      have h264 : 2 ^ (64 * sh) = 2 ^ 64 * 2 ^ (64 * (sh - 1)) := by
        rw [show 64 * sh = 64 + 64 * (sh - 1) by omega, Nat.pow_add]
      by_cases hb : (rdW s (src + 8 * (sh - 1))).toNat < 2 ^ 63
      · have hd1 : (rdW s (src + 8 * (sh - 1))).toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt hb
        have hlt : getU s src sh + 2 ^ (64 * sh - 1) < 2 ^ (64 * sh) := by rw [htop, hph, h264]; nlinarith
        rw [hd1, Nat.div_eq_of_lt hlt]
      · have hd1 : (rdW s (src + 8 * (sh - 1))).toNat / 2 ^ 63 = 1 := by omega
        have hge : 2 ^ (64 * sh) ≤ getU s src sh + 2 ^ (64 * sh - 1) := by rw [htop, hph, h264]; nlinarith
        have hlt : getU s src sh + 2 ^ (64 * sh - 1) < 2 * 2 ^ (64 * sh) := by rw [hph, h264]; nlinarith
        rw [hd1]; exact Nat.div_eq_of_lt_le (by rw [Nat.one_mul]; exact hge) hlt
    rw [getS_eq_getU_sub_sign s src L_in (by omega)]
    have hpow_split : (2 ^ (64 * L_in) : Int) = (2 ^ (64 * (L_in - sh)) : Int) * (2 ^ (64 * sh) : Int) := by
      have : 2 ^ (64 * L_in) = 2 ^ (64 * (L_in - sh)) * 2 ^ (64 * sh) := by
        rw [← Nat.pow_add]; congr 1; omega
      exact_mod_cast this
    set sgn : Int := if (rdW s (src + 8 * (L_in - 1))).toNat < 2 ^ 63 then 0 else 1
    have hnum_eq : ((getU s src L_in : Int) -
        (if (rdW s (src + 8 * (L_in - 1))).toNat < 2 ^ 63 then 0 else (2 ^ (64 * L_in) : Int))) +
        ((2 ^ (64 * sh - 1) : Nat) : Int) =
        ((getU s src sh + 2 ^ (64 * sh - 1) : Nat) : Int) +
        ((getU s (src + 8 * sh) (L_in - sh) : Int) - sgn * (2 ^ (64 * (L_in - sh)) : Int)) *
          ((2 ^ (64 * sh) : Nat) : Int) := by
      have hsp_i : (getU s src L_in : Int) = (getU s src sh : Int) +
          (getU s (src + 8 * sh) (L_in - sh) : Int) * (2 ^ (64 * sh) : Int) := by exact_mod_cast hsp_full
      dsimp [sgn]; split_ifs <;> linarith
    rw [hnum_eq, Int.add_mul_ediv_right _ _ (by positivity)]
    have hdiv_nat : (((getU s src sh + 2 ^ (64 * sh - 1) : Nat) : Int) / ((2 ^ (64 * sh) : Nat) : Int)) = (c0 : Int) := by
      exact_mod_cast hc0_eq
    rw [hdiv_nat]
    have hpow_dvd : (2 ^ (64 * L_out) : Int) ∣ (2 ^ (64 * (L_in - sh)) : Int) := by
      exact_mod_cast Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨m, hm⟩ := hpow_dvd
    have hsp_hi_i : (getU s (src + 8 * sh) (L_in - sh) : Int) =
        (getU s (src + 8 * sh) L_out : Int) +
        (getU s (src + 8 * sh + 8 * L_out) (L_in - sh - L_out) : Int) * (2 ^ (64 * L_out) : Int) := by
      exact_mod_cast hsp_hi
    have hdiff : (getU s' dst L_out : Int) -
        ((c0 : Int) + ((getU s (src + 8 * sh) (L_in - sh) : Int) - sgn * (2 ^ (64 * (L_in - sh)) : Int))) =
        (2 ^ (64 * L_out) : Int) *
          (sgn * m - carry - getU s (src + 8 * sh + 8 * L_out) (L_in - sh - L_out)) := by
      have hdist : (2 ^ (64 * L_out) : Int) *
          (sgn * m - (carry : Int) - (getU s (src + 8 * sh + 8 * L_out) (L_in - sh - L_out) : Int)) =
          sgn * ((2 ^ (64 * L_out) : Int) * m) - (carry : Int) * (2 ^ (64 * L_out) : Int) -
          (getU s (src + 8 * sh + 8 * L_out) (L_in - sh - L_out) : Int) * (2 ^ (64 * L_out) : Int) := by ring
      rw [hdist, ← hm]
      linarith
    rw [hdiff, Int.mul_emod_right]

private theorem biRoundShiftWords_body_step {regions : MemoryRegions} {image : Image}
    {base dst src sh L_out L_in k : Nat} {s st : State}
    (hslice : SliceAt image base biRoundShiftWordsCode)
    (hdst : BufOk regions image dst L_out true)
    (hsrc : BufOk regions image src L_in false)
    (hdisj : dst + 8 * L_out ≤ src ∨ src + 8 * L_in ≤ dst)
    (hfit_in : sh + L_out ≤ L_in) (hLin : L_in < 2 ^ 58) (hk : k < L_out)
    (hpc : st.pc = pcAt (base + 10))
    (hx5 : st.getReg .x5 = BitVec.ofNat 64 k)
    (hx6_le : (st.getReg .x6).toNat ≤ 1)
    (hx28 : st.getReg .x28 = BitVec.ofNat 64 (src + 8 * sh))
    (hreg : ∀ r, IsNotTemp r → st.getReg r = s.getReg r)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L_out)
    (hsrc_k : ∀ j, j < L_out → rdW st (src + 8 * sh + 8 * j) = rdW s (src + 8 * sh + 8 * j))
    (hsum : getU st dst k + (st.getReg .x6).toNat * 2 ^ (64 * k) =
      getU s (src + 8 * sh) k + (if sh = 0 then 0 else (rdW s (src + 8 * (sh - 1))).toNat / 2 ^ 63)) :
    ∃ st' : State, GuardedRunsLe regions image st st' 10 10 ∧
      MemOnlyIn st st' dst (dst + 8 * L_out) ∧
      st'.pc = pcAt (base + 10) ∧
      st'.getReg .x5 = BitVec.ofNat 64 (k + 1) ∧
      (st'.getReg .x6).toNat ≤ 1 ∧
      st'.getReg .x28 = BitVec.ofNat 64 (src + 8 * sh) ∧
      (∀ r, IsNotTemp r → st'.getReg r = s.getReg r) ∧
      (∀ j, j < L_out → rdW st' (src + 8 * sh + 8 * j) = rdW s (src + 8 * sh + 8 * j)) ∧
      getU st' dst (k + 1) + (st'.getReg .x6).toNat * 2 ^ (64 * (k + 1)) =
        getU s (src + 8 * sh) (k + 1) + (if sh = 0 then 0 else (rdW s (src + 8 * (sh - 1))).toNat / 2 ^ 63) := by
  have hlt : (st.getReg .x5).toNat < (st.getReg .x13).toNat := by
    rw [hx5, (hreg .x13 (by decide)).trans hx13, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hk
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc) hpc hlt
  obtain ⟨t2, rt2, hpct2, hmt2, hx7_2, hrt2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx29_3, hrt3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct2) hpct2 (by decide)
  have h7_off : t2.getReg .x7 = BitVec.ofNat 64 (8 * k) := by rw [hx7_2, hrt1 .x5, hx5, slli3_eq_mul8' (by omega)]
  have hsrc_hi_buf : BufOk regions image (src + 8 * sh) L_out false := hsrc.sub hfit_in
  have hsrc_addr : t3.getReg .x29 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (src + 8 * sh + 8 * k) := by
    rw [sext12_zero, BitVec.add_zero, hx29_3, hrt2 .x28 (by decide), hrt1 .x28, hx28, h7_off, bv64_add]
  obtain ⟨t4, rt4, hpct4, hmt4, hx29_4, hrt4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct3)
      hpct3 hsrc_hi_buf hk hsrc_addr (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx30_5, hrt5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct4) hpct4 (by decide)
  obtain ⟨t6, rt6, hpct6, hmt6, hx6_6, hrt6⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct5) hpct5 (by decide)
  obtain ⟨t7, rt7, hpct7, hmt7, hx7_7, hrt7⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct6) hpct6 (by decide)
  have hdst_addr : t7.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * k) := by
    rw [sext12_zero, BitVec.add_zero, hx7_7, hrt6 .x10 (by decide), hrt5 .x10 (by decide),
        hrt4 .x10 (by decide), hrt3 .x10 (by decide), hrt2 .x10 (by decide), hrt1 .x10,
        (hreg .x10 (by decide)).trans hx10, hrt6 .x7 (by decide), hrt5 .x7 (by decide),
        hrt4 .x7 (by decide), hrt3 .x7 (by decide), h7_off, bv64_add]
  obtain ⟨t8, rt8, hpct8, hrd8_eq, hrd8_ne, hrt8⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct7)
      hpct7 hdst hk hdst_addr
  obtain ⟨t9, rt9, hpct9, hmt9, hx5_9, hrt9⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpct8) hpct8
      (by decide) ((hrt8 .x5).trans ((hrt7 .x5 (by decide)).trans ((hrt6 .x5 (by decide)).trans
        ((hrt5 .x5 (by decide)).trans ((hrt4 .x5 (by decide)).trans ((hrt3 .x5 (by decide)).trans
          ((hrt2 .x5 (by decide)).trans ((hrt1 .x5).trans hx5)))))))) (by decide)
  obtain ⟨t10, rt10, hpct10, hmt10, hrt10⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpct9) hpct9
      (pcAt_jl base (by omega) (by decide) (by decide))
  have r10 := ((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10
  have hm_pre : t7.mem = st.mem := hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))))
  have hm_post : t10.mem = t8.mem := hmt10.trans hmt9
  have hw_eq : t4.getReg .x29 = rdW s (src + 8 * sh + 8 * k) := by
    rw [hx29_4]; unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]; exact hsrc_k k hk
  have hc_eq : t4.getReg .x6 = st.getReg .x6 :=
    (hrt4 .x6 (by decide)).trans ((hrt3 .x6 (by decide)).trans ((hrt2 .x6 (by decide)).trans (hrt1 .x6)))
  set w := rdW s (src + 8 * sh + 8 * k)
  set c := st.getReg .x6
  have hadd_step : (w + c).toNat + (if BitVec.ult (w + c) w then 1#64 else 0#64).toNat * 2 ^ 64 =
      w.toNat + c.toNat := by
    have hw := w.isLt; have hc := c.isLt
    by_cases h : BitVec.ult (w + c) w = true
    · simp only [h, ↓reduceIte]
      have hlt' := BitVec.ult_iff_toNat_lt.mp h
      rw [BitVec.toNat_add] at hlt' ⊢; rw [show (1#64).toNat = 1 from rfl]; omega
    · have hf : BitVec.ult (w + c) w = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hge : w.toNat ≤ (w + c).toNat := Nat.le_of_not_lt fun h' => h (BitVec.ult_iff_toNat_lt.mpr h')
      rw [BitVec.toNat_add] at hge ⊢; rw [show (0#64).toNat = 0 from rfl]; omega
  have hwr_eq : rdW t10 (dst + 8 * k) = w + c := by
    rw [show rdW t10 (dst + 8 * k) = rdW t8 (dst + 8 * k) by unfold rdW MachineState.getMem; rw [hm_post],
        hrd8_eq, hrt7 .x30 (by decide), hrt6 .x30 (by decide), hx30_5, hw_eq, hc_eq]
  have hcout_eq : t10.getReg .x6 = if BitVec.ult (w + c) w then 1#64 else 0#64 := by
    rw [hrt10 .x6, hrt9 .x6 (by decide), hrt8 .x6, hrt7 .x6 (by decide), hx6_6, hx30_5,
        hrt5 .x29 (by decide), hw_eq, hc_eq]
  have hgu_k : getU t10 dst k = getU st dst k := getU_congr fun j hj => by
    have hne : dst + 8 * j ≠ dst + 8 * k := by omega
    calc rdW t10 (dst + 8 * j) = rdW t8 (dst + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_post]
      _ = rdW t7 (dst + 8 * j) := hrd8_ne _ (by have := hdst.lt_pow64; omega) hne
      _ = rdW st (dst + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_pre]
  refine ⟨t10, GuardedRunsLe.of_exact r10,
    fun a ha hdisj' => by
      have hne : a ≠ dst + 8 * k := by omega
      calc rdW t10 a = rdW t8 a := by unfold rdW MachineState.getMem; rw [hm_post]
        _ = rdW t7 a := hrd8_ne a ha hne
        _ = rdW st a := by unfold rdW MachineState.getMem; rw [hm_pre],
    hpct10, (hrt10 .x5).trans hx5_9,
    by rw [hcout_eq]; split_ifs <;> decide,
    (hrt10 .x28).trans ((hrt9 .x28 (by decide)).trans ((hrt8 .x28).trans ((hrt7 .x28 (by decide)).trans
      ((hrt6 .x28 (by decide)).trans ((hrt5 .x28 (by decide)).trans ((hrt4 .x28 (by decide)).trans
        ((hrt3 .x28 (by decide)).trans ((hrt2 .x28 (by decide)).trans ((hrt1 .x28).trans hx28))))))))),
    fun r hr => (hrt10 r).trans ((hrt9 r hr.1).trans ((hrt8 r).trans ((hrt7 r hr.2.2.1).trans
      ((hrt6 r hr.2.1).trans ((hrt5 r hr.2.2.2.2.2.1).trans ((hrt4 r hr.2.2.2.2.1).trans
        ((hrt3 r hr.2.2.2.2.1).trans ((hrt2 r hr.2.2.1).trans ((hrt1 r).trans (hreg r hr)))))))))),
    fun j hj => by
      have hne : src + 8 * sh + 8 * j ≠ dst + 8 * k := by rcases hdisj with h | h <;> omega
      calc rdW t10 (src + 8 * sh + 8 * j) = rdW t8 (src + 8 * sh + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_post]
        _ = rdW t7 (src + 8 * sh + 8 * j) := hrd8_ne _ (by have := hsrc_hi_buf.lt_pow64; omega) hne
        _ = rdW st (src + 8 * sh + 8 * j) := by unfold rdW MachineState.getMem; rw [hm_pre]
        _ = rdW s (src + 8 * sh + 8 * j) := hsrc_k j hj,
    ?_⟩
  rw [getU_succ, getU_succ, hgu_k, hwr_eq, hcout_eq,
      show 64 * (k + 1) = 64 + 64 * k by omega, Nat.pow_add]
  have hmul := congrArg (· * 2 ^ (64 * k)) hadd_step
  linarith

theorem biRoundShiftWords_spec {regions : MemoryRegions} {image : Image}
    {base dst src sh L_out L_in ret : Nat} {s : State}
    (hslice : SliceAt image base biRoundShiftWordsCode)
    (hdst : BufOk regions image dst L_out true)
    (hsrc : BufOk regions image src L_in false)
    (hdisj : dst + 8 * L_out ≤ src ∨ src + 8 * L_in ≤ dst)
    (hLout : 0 < L_out) (hfit_in : sh + L_out ≤ L_in) (hLin : L_in < 2 ^ 58)
    (hlo : -(2 ^ (64 * L_out - 1) : Int) ≤ roundShiftWords (getS s src L_in) sh)
    (hhi : roundShiftWords (getS s src L_in) sh < (2 ^ (64 * L_out - 1) : Int))
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 sh)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L_out) :
    ∃ s' : State, GuardedRunsLe regions image s s' (12 + 10 * L_out) (12 + 10 * L_out) ∧
      s'.pc = pcAt ret ∧
      (∀ r, IsNotTemp r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * L_out) ∧
      getS s' dst L_out = roundShiftWords (getS s src L_in) sh := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨p1, rp1, hpcp1, hmp1, hx6_1, hrp1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  rw [sext12_zero] at hx6_1
  set c0 := if sh = 0 then 0 else (rdW s (src + 8 * (sh - 1))).toNat / 2 ^ 63
  have hc0_le : c0 ≤ 1 := by
    dsimp only [c0]; split_ifs
    · decide
    · have := (rdW s (src + 8 * (sh - 1))).isLt; omega
  -- Phase 1 (indices 1..6): compute initial carry c0 in x6
  have hcarry : ∃ q : State, GuardedRunsLe regions image p1 q 6 6 ∧
      q.pc = pcAt (base + 7) ∧ q.mem = s.mem ∧
      q.getReg .x6 = BitVec.ofNat 64 c0 ∧
      (∀ r, IsNotTemp r → q.getReg r = s.getReg r) := by
    by_cases hsh : sh = 0
    · have h0 : p1.getReg .x12 = p1.getReg .x0 := by rw [hrp1 .x12 (by decide), hx12, hsh, getReg_x0]
      obtain ⟨q, rq, hpcq, hmq, hrq⟩ :=
        step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpcp1) hpcp1 h0
          (pcAt_br base (by omega) (by decide) (by decide))
      exact ⟨q, (GuardedRunsLe.of_exact rq).mono (by omega) (by omega), hpcq, hmq.trans hmp1,
        by rw [hrq .x6, hx6_1]; simp only [c0, hsh, ↓reduceIte],
        fun r hr => (hrq r).trans (hrp1 r hr.2.1)⟩
    · have hne0 : p1.getReg .x12 ≠ p1.getReg .x0 := by
        rw [hrp1 .x12 (by decide), hx12, getReg_x0]; intro h
        have := congrArg BitVec.toNat h
        rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; exact hsh this
      obtain ⟨q1, rq1, hpcq1, hmq1, hrq1⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpcp1) hpcp1 hne0
      obtain ⟨q2, rq2, hpcq2, hmq2, hx5_2, hrq2⟩ :=
        step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpcq1) hpcq1 (by decide)
      have hx5_sh : q2.getReg .x5 = BitVec.ofNat 64 (sh - 1) := by
        rw [hx5_2, hrq1 .x12, hrp1 .x12 (by decide), hx12, bv64_sub_one (by omega) (by omega)]
      obtain ⟨q3, rq3, hpcq3, hmq3, hx5_3, hrq3⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpcq2) hpcq2 (by decide)
      obtain ⟨q4, rq4, hpcq4, hmq4, hx5_4, hrq4⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpcq3) hpcq3 (by decide)
      have haddr : q4.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (src + 8 * (sh - 1)) := by
        rw [sext12_zero, BitVec.add_zero, hx5_4, hrq3 .x11 (by decide), hrq2 .x11 (by decide),
            hrq1 .x11, hrp1 .x11 (by decide), hx11, hx5_3, hx5_sh, slli3_eq_mul8' (by omega), bv64_add]
      obtain ⟨q5, rq5, hpcq5, hmq5, hx6_5, hrq5⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpcq4)
          hpcq4 hsrc (by omega) haddr (by decide)
      obtain ⟨q6, rq6, hpcq6, hmq6, hx6_6, hrq6⟩ :=
        step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpcq5) hpcq5 (by decide)
      refine ⟨q6, GuardedRunsLe.of_exact (((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6),
        hpcq6, hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans (hmq1.trans hmp1))))), ?_,
        fun r hr => (hrq6 r hr.2.1).trans ((hrq5 r hr.2.1).trans ((hrq4 r hr.1).trans
          ((hrq3 r hr.1).trans ((hrq2 r hr.1).trans ((hrq1 r).trans (hrp1 r hr.2.1))))))⟩
      rw [hx6_6, hx6_5]
      have hwd : rdW q4 (src + 8 * (sh - 1)) = rdW s (src + 8 * (sh - 1)) := by
        unfold rdW MachineState.getMem; rw [hmq4, hmq3, hmq2, hmq1, hmp1]
      rw [hwd, show (63#6).toNat = 63 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv64_toNat_eq (by omega)]
      simp only [c0, hsh, ↓reduceIte]
  obtain ⟨q, rq, hpcq, hmq, hq6, hqreg⟩ := hcarry
  -- Phase 2 (indices 7..9): src_hi = src + 8*sh, i = 0
  obtain ⟨m1, rm1, hpcm1, hmm1, hx28_1, hrm1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpcq) hpcq (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx28_2, hrm2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpcm1) hpcm1 (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx5_3, hrm3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpcm2) hpcm2 (by decide)
  rw [sext12_zero] at hx5_3
  have hm3_mem : m3.mem = s.mem := hmm3.trans (hmm2.trans (hmm1.trans hmq))
  have hm3_28 : m3.getReg .x28 = BitVec.ofNat 64 (src + 8 * sh) := by
    rw [hrm3 .x28 (by decide), hx28_2, hrm1 .x11 (by decide), (hqreg .x11 (by decide)).trans hx11,
        hx28_1, (hqreg .x12 (by decide)).trans hx12, slli3_eq_mul8' (by omega), bv64_add]
  have hm3_6 : m3.getReg .x6 = BitVec.ofNat 64 c0 :=
    (hrm3 .x6 (by decide)).trans ((hrm2 .x6 (by decide)).trans ((hrm1 .x6 (by decide)).trans hq6))
  have hm3_reg : ∀ r, IsNotTemp r → m3.getReg r = s.getReg r := fun r hr =>
    (hrm3 r hr.1).trans ((hrm2 r hr.2.2.2.1).trans ((hrm1 r hr.2.2.2.1).trans (hqreg r hr)))
  let Inv : Nat → State → Prop := fun k st =>
    st.pc = pcAt (base + 10) ∧ st.getReg .x5 = BitVec.ofNat 64 k ∧
    (st.getReg .x6).toNat ≤ 1 ∧ st.getReg .x28 = BitVec.ofNat 64 (src + 8 * sh) ∧
    (∀ r, IsNotTemp r → st.getReg r = s.getReg r) ∧
    (∀ j, j < L_out → rdW st (src + 8 * sh + 8 * j) = rdW s (src + 8 * sh + 8 * j)) ∧
    getU st dst k + (st.getReg .x6).toNat * 2 ^ (64 * k) = getU s (src + 8 * sh) k + c0
  have h0 : Inv 0 m3 := ⟨hpcm3, hx5_3, by rw [hm3_6, bv64_toNat_eq (by omega)]; exact hc0_le,
    hm3_28, hm3_reg, fun j _ => by unfold rdW MachineState.getMem; rw [hm3_mem],
    by rw [getU_zero, getU_zero, hm3_6, bv64_toNat_eq (by omega)]; omega⟩
  obtain ⟨s3, rloop, hmloop, hpc3, hx5_3', _, _, hreg3, _, hsum3⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * L_out))
      (fun st => MemOnlyIn.refl st dst (dst + 8 * L_out))
      (fun _ _ _ => MemOnlyIn.trans) L_out
      (fun k st hk ⟨hpc_k, hx5_k, hc_k, hx28_k, hreg_k, hsrc_k, hsum_k⟩ =>
        biRoundShiftWords_body_step hslice hdst hsrc hdisj hfit_in hLin hk hpc_k hx5_k hc_k hx28_k
          hreg_k hx10 hx13 hsrc_k hsum_k) h0
  have hge : (s3.getReg .x13).toNat ≤ (s3.getReg .x5).toNat := by
    rw [hx5_3', (hreg3 .x13 (by decide)).trans hx13, bv64_toNat_eq (by omega)]
  obtain ⟨e1, re1, hpce1, hme1, hre1⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc3) hpc3 hge
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨sf, rsf, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpce1) hpce1
      ((hre1 .x1).trans ((hreg3 .x1 (by decide)).trans hra)) hret
  have hrun := ((((GuardedRunsLe.of_exact rp1).thenDo rq).thenDo
    (GuardedRunsLe.of_exact ((rm1.thenDo rm2).thenDo rm3))).thenDo rloop).thenDo
    (GuardedRunsLe.of_exact (re1.thenDo rsf))
  refine ⟨sf, hrun.mono (by omega) (by omega), hpcf,
    fun r hr => (hrf r).trans ((hre1 r).trans (hreg3 r hr)),
    ((MemOnlyIn.of_mem_eq hm3_mem _ _).trans hmloop).trans (MemOnlyIn.of_mem_eq (hmf.trans hme1) _ _),
    getS_roundShiftWords_of_getU (carry := (s3.getReg .x6).toNat) hLout hfit_in rfl ?_ hlo hhi⟩
  have hgu_sf : getU sf dst L_out = getU s3 dst L_out :=
    getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf, hme1]
  rw [hgu_sf]
  exact hsum3

/-- Exact `roundSplit` algebraic bridge: reading the low `L_res` limbs of `u_cur` as a signed
integer equals `roundSplitENeg (getS u_cur (L_Z + L_res)) L_res` identically! -/
theorem getS_low_eq_roundSplitENeg {s : State} {ptr L_Z L_res : Nat}
    (_hLZ : 0 < L_Z) (hLres : 0 < L_res) :
    getS s ptr L_res = roundSplitENeg (getS s ptr (L_Z + L_res)) L_res := by
  have ⟨hlo, hhi⟩ := roundSplitENeg_bounds (getS s ptr (L_Z + L_res)) L_res hLres
  apply getS_eq_val_of_getU hLres hlo hhi
  unfold roundSplitENeg
  set q := roundShiftWords (getS s ptr (L_Z + L_res)) L_res
  have hsp := getU_split_at s ptr (L_Z + L_res) L_res (by omega)
  rw [getS_eq_getU_sub_sign s ptr (L_Z + L_res) (by omega), hsp]
  have hpow : (2 ^ (64 * (L_Z + L_res)) : Int) = (2 ^ (64 * L_Z) : Int) * (2 ^ (64 * L_res) : Int) := by
    have : 2 ^ (64 * (L_Z + L_res)) = 2 ^ (64 * L_Z) * 2 ^ (64 * L_res) := by rw [← Nat.pow_add]; congr 1; omega
    exact_mod_cast this
  set sgn : Int := if (rdW s (ptr + 8 * (L_Z + L_res - 1))).toNat < 2 ^ 63 then 0 else 1
  have hdiff : (getU s ptr L_res : Int) -
      ((((getU s ptr L_res + getU s (ptr + 8 * L_res) (L_Z + L_res - L_res) * 2 ^ (64 * L_res) : Nat) : Int) -
        (if (rdW s (ptr + 8 * (L_Z + L_res - 1))).toNat < 2 ^ 63 then 0 else (2 ^ (64 * (L_Z + L_res)) : Int))) -
        q * ((2 ^ (64 * L_res) : Nat) : Int)) =
      (2 ^ (64 * L_res) : Int) *
        (q + sgn * (2 ^ (64 * L_Z) : Int) -
         (getU s (ptr + 8 * L_res) (L_Z + L_res - L_res) : Int)) := by
    dsimp [sgn]; split_ifs <;> linarith
  rw [hdiff, Int.mul_emod_right]

end Compressor.Primal
