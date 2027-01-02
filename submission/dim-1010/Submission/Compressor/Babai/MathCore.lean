module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Project 3: Babai Compression — Mathematical Core (`MathCore`)

This file proves the pure-Mathlib core of centered dyadic Babai-round vector compression:
1. **Exact Centered Babai-Round Integer Bijection:** For any dimension `d`, integer matrix
   `M : Fin d → Fin d → ℤ`, shift `P : ℕ`, and coordinate vector `w : Fin d → ℤ`,
   `babaiEncodeQ M P` and `babaiDecodeW M P` are mutual inverses unconditionally (zero
   floating-point boundary bugs, zero precision assumptions required for bijectivity).
2. **Geometric Coordinate & L2 Bounds:** Given Gram-Schmidt lengths `r : Fin d → ℝ` (`r k > 0`),
   exact Gram-Schmidt coefficients `mu : Fin d → Fin d → ℝ`, and dyadic row error `≤ eps_mu`,
   `|q k * r k - α_k| ≤ (1/2 + eps_mu) * r k` and
   `√(∑ (q k * r k)^2) ≤ ‖B w‖_2 + (1/2 + eps_mu) * √(∑ r_k^2)`.
3. **Worst-Case Coordinate `|w j|` and Precision `P` Bounds:** Under size-reduction
   `|mu j k| ≤ 1/2` and Euclidean ball bound `‖B w‖_2 ≤ R`, proves the master triangular-inverse
   bound on `|w k|`, both the `ℓ_∞` bound `(3/2)^(d - 1 - k) * (R / r_min)` and the sharper
   Cauchy-Schwarz `ℓ_2` bound `√((1/5) * (9/4)^(d - 1 - k) + 4/5) * (R / r_min)`, and the
   resulting precision `P` bound ensuring `eps_mu ≤ 1/16`.
-/

@[expose] public section

namespace Compressor.Babai

open Finset

/-! ## Section 1: Exact Centered Babai-Round Integer Bijection -/

/-- Centered dyadic rounding of `∑_{j > k} M j k * w j` by `2^P`, using Euclidean/floor
division `Int.ediv` (matching signed arithmetic right shift `>>> P` for all integers). -/
def babaiRoundSum {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (w : Fin d → ℤ) (k : Fin d) : ℤ :=
  ((∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), M j k * w j) + (2 : ℤ) ^ (P - 1)) /
    (2 : ℤ) ^ P

/-- Forward centered Babai-round integer map `w ↦ q`. -/
def babaiEncodeQ {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (w : Fin d → ℤ) (k : Fin d) : ℤ :=
  w k + babaiRoundSum M P w k

/-- Downward pass computing `w_k = q_k - babaiRoundSum M P w k` for `k = n-1, ..., 0`. -/
def babaiDecodeAux {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (q : Fin d → ℤ) :
    ℕ → (Fin d → ℤ) → (Fin d → ℤ)
  | 0, w => w
  | n + 1, w =>
    if h : n < d then
      let k : Fin d := ⟨n, h⟩
      babaiDecodeAux M P q n (Function.update w k (q k - babaiRoundSum M P w k))
    else
      babaiDecodeAux M P q n w

/-- Inverse centered Babai-round integer map `q ↦ w` (downward recursion `k = d-1 .. 0`). -/
def babaiDecodeW {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (q : Fin d → ℤ) : Fin d → ℤ :=
  babaiDecodeAux M P q d (fun _ => 0)

theorem babaiRoundSum_congr {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ)
    {w₁ w₂ : Fin d → ℤ} {k : Fin d} (h : ∀ j : Fin d, k < j → w₁ j = w₂ j) :
    babaiRoundSum M P w₁ k = babaiRoundSum M P w₂ k := by
  unfold babaiRoundSum
  congr 2
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Finset.mem_filter] at hj
  rw [h j hj.2]

theorem babaiDecodeAux_eq_of_ge {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (q : Fin d → ℤ) :
    ∀ (n : ℕ) (w : Fin d → ℤ) (j : Fin d), n ≤ j.val → babaiDecodeAux M P q n w j = w j
  | 0, _, _, _ => rfl
  | n + 1, w, j, hj => by
    simp only [babaiDecodeAux]
    split_ifs with hn
    · have hge : n ≤ j.val := Nat.le_of_succ_le hj
      rw [babaiDecodeAux_eq_of_ge M P q n _ j hge]
      have hne : j ≠ ⟨n, hn⟩ := by
        intro heq
        have : j.val = n := congrArg Fin.val heq
        omega
      exact Function.update_of_ne hne _ w
    · exact babaiDecodeAux_eq_of_ge M P q n w j (Nat.le_of_succ_le hj)

theorem babaiDecodeAux_spec {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (q : Fin d → ℤ) :
    ∀ (n : ℕ) (w : Fin d → ℤ) (k : Fin d), k.val < n →
      babaiDecodeAux M P q n w k = q k - babaiRoundSum M P (babaiDecodeAux M P q n w) k
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, w, k, hk => by
    simp only [babaiDecodeAux]
    split_ifs with hn
    · by_cases hkn : k.val < n
      · exact babaiDecodeAux_spec M P q n _ k hkn
      · have hkeq : k = ⟨n, hn⟩ := Fin.ext (by dsimp; omega)
        subst hkeq
        set w' := Function.update w ⟨n, hn⟩ (q ⟨n, hn⟩ - babaiRoundSum M P w ⟨n, hn⟩)
        have hself : babaiDecodeAux M P q n w' ⟨n, hn⟩ = q ⟨n, hn⟩ - babaiRoundSum M P w ⟨n, hn⟩ := by
          rw [babaiDecodeAux_eq_of_ge M P q n w' ⟨n, hn⟩ (le_refl n)]
          exact Function.update_self ⟨n, hn⟩ _ w
        have hsum : babaiRoundSum M P (babaiDecodeAux M P q n w') ⟨n, hn⟩ =
            babaiRoundSum M P w ⟨n, hn⟩ := by
          refine babaiRoundSum_congr M P ?_
          intro j hj
          have hge : n ≤ j.val := le_of_lt hj
          rw [babaiDecodeAux_eq_of_ge M P q n w' j hge]
          have hne : j ≠ ⟨n, hn⟩ := ne_of_gt hj
          exact Function.update_of_ne hne _ w
        rw [hself, hsum]
    · have hkn : k.val < n := by omega
      exact babaiDecodeAux_spec M P q n w k hkn

/-- Defining downward recurrence satisfied by `babaiDecodeW` at every coordinate `k`. -/
theorem babaiDecodeW_eq {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (q : Fin d → ℤ) (k : Fin d) :
    babaiDecodeW M P q k = q k - babaiRoundSum M P (babaiDecodeW M P q) k :=
  babaiDecodeAux_spec M P q d (fun _ => 0) k k.isLt

/-- Unconditional left-inverse theorem: decoding an encoded integer vector recovers `w` exactly
for ALL `d`, `M`, `P`, and `w`. -/
theorem babaiDecodeW_babaiEncodeQ {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (w : Fin d → ℤ) :
    babaiDecodeW M P (babaiEncodeQ M P w) = w := by
  have haux : ∀ (m : ℕ) (k : Fin d), d - 1 - k.val ≤ m →
      babaiDecodeW M P (babaiEncodeQ M P w) k = w k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rw [babaiDecodeW_eq]
      have hno : ∀ j : Fin d, ¬ (k < j) := by
        intro j hj
        have := j.isLt
        have := hj
        omega
      have hcongr : babaiRoundSum M P (babaiDecodeW M P (babaiEncodeQ M P w)) k =
          babaiRoundSum M P w k :=
        babaiRoundSum_congr M P (fun j hj => absurd hj (hno j))
      rw [hcongr, babaiEncodeQ]
      ring
    | succ m ih =>
      intro k hk
      rw [babaiDecodeW_eq]
      have hcongr : babaiRoundSum M P (babaiDecodeW M P (babaiEncodeQ M P w)) k =
          babaiRoundSum M P w k := by
        refine babaiRoundSum_congr M P ?_
        intro j hj
        apply ih j
        have : k.val < j.val := hj
        have : j.val < d := j.isLt
        omega
      rw [hcongr, babaiEncodeQ]
      ring
  funext k
  exact haux d k (by omega)

/-- Unconditional right-inverse theorem: encoding a decoded vector recovers `q` exactly. -/
theorem babaiEncodeQ_babaiDecodeW {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (q : Fin d → ℤ) :
    babaiEncodeQ M P (babaiDecodeW M P q) = q := by
  funext k
  rw [babaiEncodeQ, babaiDecodeW_eq]
  ring

theorem babaiEncodeQ_injective {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) :
    Function.Injective (babaiEncodeQ M P) := by
  intro w₁ w₂ h
  have := congrArg (babaiDecodeW M P) h
  simpa only [babaiDecodeW_babaiEncodeQ] using this

/-- Bundled exact bijection `(Fin d → ℤ) ≃ (Fin d → ℤ)` for centered Babai rounding. -/
def babaiEquiv {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) : (Fin d → ℤ) ≃ (Fin d → ℤ) where
  toFun := babaiEncodeQ M P
  invFun := babaiDecodeW M P
  left_inv := babaiDecodeW_babaiEncodeQ M P
  right_inv := babaiEncodeQ_babaiDecodeW M P

/-- Floor division by `2^P` via `Int.ediv` coincides with `Int.fdiv` (arithmetic right shift). -/
theorem int_ediv_pow_two_eq_fdiv (a : ℤ) (P : ℕ) :
    a / (2 : ℤ) ^ P = Int.fdiv a ((2 : ℤ) ^ P) := by
  have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ P := by positivity
  exact (Int.fdiv_eq_ediv_of_nonneg a hpos).symm

/-- Centered dyadic rounding error: for `P > 0`, `⌊(s + 2^(P-1)) / 2^P⌋` differs from
`s / 2^P` by at most `1/2` (in fact lies in `(-1/2, 1/2]`). -/
theorem int_centered_ediv_error (s : ℤ) {P : ℕ} (hP : 0 < P) :
    |((((s + (2 : ℤ) ^ (P - 1)) / (2 : ℤ) ^ P : ℤ) : ℝ) - (s : ℝ) / (2 : ℝ) ^ P)| ≤ 1 / 2 := by
  set D : ℤ := (2 : ℤ) ^ P
  set H : ℤ := (2 : ℤ) ^ (P - 1)
  have hD_pos : (0 : ℤ) < D := by positivity
  have hD_eq : D = 2 * H := by
    dsimp only [D, H]
    cases P with
    | zero => omega
    | succ p => simp only [Nat.add_sub_cancel, pow_succ']
  set r : ℤ := (s + H) / D
  have hlo_int : D * r ≤ s + H := by
    have h1 := Int.ediv_mul_le (s + H) (ne_of_gt hD_pos)
    linarith
  have hhi_int : s + H < D * (r + 1) := by
    have hrem := Int.emod_lt_of_pos (s + H) hD_pos
    have hdiv := Int.mul_ediv_add_emod (s + H) D
    linarith
  have hlo_r : (D : ℝ) * (r : ℝ) ≤ (s : ℝ) + (H : ℝ) := by exact_mod_cast hlo_int
  have hhi_r : (s : ℝ) + (H : ℝ) < (D : ℝ) * ((r : ℝ) + 1) := by exact_mod_cast hhi_int
  have hD_r : (D : ℝ) = (2 : ℝ) ^ P := by push_cast [D]; rfl
  have hH_r : (2 : ℝ) ^ P = 2 * (H : ℝ) := by
    rw [← hD_r]
    exact_mod_cast hD_eq
  rw [hD_r] at hlo_r hhi_r
  have hD_rpos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  rw [abs_le]
  constructor
  · have h2 : -(1 / 2 : ℝ) * (2 : ℝ) ^ P ≤ (2 : ℝ) ^ P * (r : ℝ) - (s : ℝ) := by linarith
    have h3 : ((r : ℝ) - (s : ℝ) / (2 : ℝ) ^ P) * (2 : ℝ) ^ P =
        (2 : ℝ) ^ P * (r : ℝ) - (s : ℝ) := by field_simp [ne_of_gt hD_rpos]
    nlinarith
  · have h2 : (2 : ℝ) ^ P * (r : ℝ) - (s : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ P := by linarith
    have h3 : ((r : ℝ) - (s : ℝ) / (2 : ℝ) ^ P) * (2 : ℝ) ^ P =
        (2 : ℝ) ^ P * (r : ℝ) - (s : ℝ) := by field_simp [ne_of_gt hD_rpos]
    nlinarith

/-- Generalized dyadic rounding of `∑_{j > k} M j k * w j` with per-coordinate offset `off k`
(e.g. `off k = 2^(P-1)` for centered rounding, `off k = 0` for floor rounding), using
`Int.ediv` (matching signed arithmetic right shift `>>> P` for all integers). -/
def babaiRoundSumOff {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (off : Fin d → ℤ)
    (w : Fin d → ℤ) (k : Fin d) : ℤ :=
  ((∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), M j k * w j) + off k) / (2 : ℤ) ^ P

/-- Forward Babai integer map `w ↦ q` with arbitrary per-coordinate offsets `off`. -/
def babaiEncodeQOff {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (off : Fin d → ℤ)
    (w : Fin d → ℤ) (k : Fin d) : ℤ :=
  w k + babaiRoundSumOff M P off w k

/-- Downward pass computing `w_k = q_k - babaiRoundSumOff M P off w k` for `k = n-1, ..., 0`. -/
def babaiDecodeAuxOff {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (off : Fin d → ℤ) (q : Fin d → ℤ) :
    ℕ → (Fin d → ℤ) → (Fin d → ℤ)
  | 0, w => w
  | n + 1, w =>
    if h : n < d then
      let k : Fin d := ⟨n, h⟩
      babaiDecodeAuxOff M P off q n (Function.update w k (q k - babaiRoundSumOff M P off w k))
    else
      babaiDecodeAuxOff M P off q n w

/-- Inverse Babai integer map `q ↦ w` with arbitrary per-coordinate offsets `off`. -/
def babaiDecodeWOff {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (off : Fin d → ℤ)
    (q : Fin d → ℤ) : Fin d → ℤ :=
  babaiDecodeAuxOff M P off q d (fun _ => 0)

theorem babaiRoundSumOff_congr {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (off : Fin d → ℤ)
    {w₁ w₂ : Fin d → ℤ} {k : Fin d} (h : ∀ j : Fin d, k < j → w₁ j = w₂ j) :
    babaiRoundSumOff M P off w₁ k = babaiRoundSumOff M P off w₂ k := by
  unfold babaiRoundSumOff
  congr 2
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Finset.mem_filter] at hj
  rw [h j hj.2]

theorem babaiDecodeAuxOff_eq_of_ge {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (off : Fin d → ℤ)
    (q : Fin d → ℤ) :
    ∀ (n : ℕ) (w : Fin d → ℤ) (j : Fin d), n ≤ j.val → babaiDecodeAuxOff M P off q n w j = w j
  | 0, _, _, _ => rfl
  | n + 1, w, j, hj => by
    simp only [babaiDecodeAuxOff]
    split_ifs with hn
    · have hge : n ≤ j.val := Nat.le_of_succ_le hj
      rw [babaiDecodeAuxOff_eq_of_ge M P off q n _ j hge]
      have hne : j ≠ ⟨n, hn⟩ := by
        intro heq
        have : j.val = n := congrArg Fin.val heq
        omega
      exact Function.update_of_ne hne _ w
    · exact babaiDecodeAuxOff_eq_of_ge M P off q n w j (Nat.le_of_succ_le hj)

theorem babaiDecodeAuxOff_spec {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (off : Fin d → ℤ)
    (q : Fin d → ℤ) :
    ∀ (n : ℕ) (w : Fin d → ℤ) (k : Fin d), k.val < n →
      babaiDecodeAuxOff M P off q n w k =
        q k - babaiRoundSumOff M P off (babaiDecodeAuxOff M P off q n w) k
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, w, k, hk => by
    simp only [babaiDecodeAuxOff]
    split_ifs with hn
    · by_cases hkn : k.val < n
      · exact babaiDecodeAuxOff_spec M P off q n _ k hkn
      · have hkeq : k = ⟨n, hn⟩ := Fin.ext (by dsimp; omega)
        subst hkeq
        set w' := Function.update w ⟨n, hn⟩ (q ⟨n, hn⟩ - babaiRoundSumOff M P off w ⟨n, hn⟩)
        have hself : babaiDecodeAuxOff M P off q n w' ⟨n, hn⟩ =
            q ⟨n, hn⟩ - babaiRoundSumOff M P off w ⟨n, hn⟩ := by
          rw [babaiDecodeAuxOff_eq_of_ge M P off q n w' ⟨n, hn⟩ (le_refl n)]
          exact Function.update_self ⟨n, hn⟩ _ w
        have hsum : babaiRoundSumOff M P off (babaiDecodeAuxOff M P off q n w') ⟨n, hn⟩ =
            babaiRoundSumOff M P off w ⟨n, hn⟩ := by
          refine babaiRoundSumOff_congr M P off ?_
          intro j hj
          have hge : n ≤ j.val := le_of_lt hj
          rw [babaiDecodeAuxOff_eq_of_ge M P off q n w' j hge]
          have hne : j ≠ ⟨n, hn⟩ := ne_of_gt hj
          exact Function.update_of_ne hne _ w
        rw [hself, hsum]
    · have hkn : k.val < n := by omega
      exact babaiDecodeAuxOff_spec M P off q n w k hkn

theorem babaiDecodeWOff_eq {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (off : Fin d → ℤ)
    (q : Fin d → ℤ) (k : Fin d) :
    babaiDecodeWOff M P off q k = q k - babaiRoundSumOff M P off (babaiDecodeWOff M P off q) k :=
  babaiDecodeAuxOff_spec M P off q d (fun _ => 0) k k.isLt

/-- Unconditional left-inverse theorem for arbitrary per-coordinate offsets `off`
(covers Centered, Floor, and Adaptive Half-Shift). -/
theorem babaiDecodeWOff_babaiEncodeQOff {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (off : Fin d → ℤ)
    (w : Fin d → ℤ) :
    babaiDecodeWOff M P off (babaiEncodeQOff M P off w) = w := by
  have haux : ∀ (m : ℕ) (k : Fin d), d - 1 - k.val ≤ m →
      babaiDecodeWOff M P off (babaiEncodeQOff M P off w) k = w k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rw [babaiDecodeWOff_eq]
      have hno : ∀ j : Fin d, ¬ (k < j) := by
        intro j hj
        have := j.isLt
        have := hj
        omega
      have hcongr : babaiRoundSumOff M P off (babaiDecodeWOff M P off (babaiEncodeQOff M P off w)) k =
          babaiRoundSumOff M P off w k :=
        babaiRoundSumOff_congr M P off (fun j hj => absurd hj (hno j))
      rw [hcongr, babaiEncodeQOff]
      ring
    | succ m ih =>
      intro k hk
      rw [babaiDecodeWOff_eq]
      have hcongr : babaiRoundSumOff M P off (babaiDecodeWOff M P off (babaiEncodeQOff M P off w)) k =
          babaiRoundSumOff M P off w k := by
        refine babaiRoundSumOff_congr M P off ?_
        intro j hj
        apply ih j
        have : k.val < j.val := hj
        have : j.val < d := j.isLt
        omega
      rw [hcongr, babaiEncodeQOff]
      ring
  funext k
  exact haux d k (by omega)

/-- Unconditional right-inverse theorem for arbitrary per-coordinate offsets `off`. -/
theorem babaiEncodeQOff_babaiDecodeWOff {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (off : Fin d → ℤ)
    (q : Fin d → ℤ) :
    babaiEncodeQOff M P off (babaiDecodeWOff M P off q) = q := by
  funext k
  rw [babaiEncodeQOff, babaiDecodeWOff_eq]
  ring

/-- Bundled exact bijection `(Fin d → ℤ) ≃ (Fin d → ℤ)` for arbitrary per-coordinate offsets. -/
def babaiEquivOff {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (off : Fin d → ℤ) :
    (Fin d → ℤ) ≃ (Fin d → ℤ) where
  toFun := babaiEncodeQOff M P off
  invFun := babaiDecodeWOff M P off
  left_inv := babaiDecodeWOff_babaiEncodeQOff M P off
  right_inv := babaiEncodeQOff_babaiDecodeWOff M P off

/-- Floor division bounds for `Int.ediv` by `2^P`: `s / 2^P - 1 < ⌊s / 2^P⌋ ≤ s / 2^P`. -/
theorem int_floor_ediv_bounds (s : ℤ) (P : ℕ) :
    (s : ℝ) / (2 : ℝ) ^ P - 1 < ((s / (2 : ℤ) ^ P : ℤ) : ℝ) ∧
      ((s / (2 : ℤ) ^ P : ℤ) : ℝ) ≤ (s : ℝ) / (2 : ℝ) ^ P := by
  set D : ℤ := (2 : ℤ) ^ P
  have hD_pos : (0 : ℤ) < D := by positivity
  set r : ℤ := s / D
  have hlo_int : D * r ≤ s := by
    have h1 := Int.ediv_mul_le s (ne_of_gt hD_pos)
    linarith
  have hhi_int : s < D * (r + 1) := by
    have hrem := Int.emod_lt_of_pos s hD_pos
    have hdiv := Int.mul_ediv_add_emod s D
    linarith
  have hlo_r : (D : ℝ) * (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hlo_int
  have hhi_r : (s : ℝ) < (D : ℝ) * ((r : ℝ) + 1) := by exact_mod_cast hhi_int
  have hD_r : (D : ℝ) = (2 : ℝ) ^ P := by push_cast [D]; rfl
  rw [hD_r] at hlo_r hhi_r
  have hD_rpos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hD_rpos]
    linarith
  · rw [le_div_iff₀ hD_rpos]
    linarith

/-- RV64IM Tier-1 (`P = 63`) 3-instruction signed 128-bit right shift identity:
for `X = acc_hi * 2^64 + acc_lo` (`0 ≤ acc_lo < 2^64`), `X / 2^63 = 2 * acc_hi + acc_lo / 2^63`. -/
theorem int128_ediv_pow63 (acc_hi acc_lo : ℤ) :
    (acc_hi * (2 : ℤ) ^ 64 + acc_lo) / (2 : ℤ) ^ 63 = 2 * acc_hi + acc_lo / (2 : ℤ) ^ 63 := by
  have hpow : (2 : ℤ) ^ 64 = (2 : ℤ) ^ 63 * 2 := by norm_num
  have hne : ((2 : ℤ) ^ 63) ≠ 0 := by positivity
  have hrew : acc_hi * (2 : ℤ) ^ 64 + acc_lo = acc_lo + (2 * acc_hi) * (2 : ℤ) ^ 63 := by
    rw [hpow]; ring
  rw [hrew, Int.add_mul_ediv_right _ _ hne]
  ring

/-! ## Section 2: Geometric Coordinate & L2 Bounds -/

/-- Exact `k`-th Gram-Schmidt orthogonal coordinate `α_k = ⟨B w, b_k^* / ‖b_k^*‖⟩`. -/
def gsCoord {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (w : Fin d → ℤ) (k : Fin d) : ℝ :=
  r k * ((w k : ℝ) + ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), mu j k * (w j : ℝ))

/-- Floor Babai coordinate bounds when `off k = 0`:
`α_k / r_k - 1 - eps_mu < q_k ≤ α_k / r_k + eps_mu`. -/
theorem babaiEncodeQOff_floor_bounds {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ) (off : Fin d → ℤ)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (w : Fin d → ℤ) (k : Fin d)
    (hoff : off k = 0) (hr : 0 < r k) {eps_mu : ℝ}
    (h_err : |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
        ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| ≤ eps_mu) :
    gsCoord r mu w k / r k - 1 - eps_mu < ((babaiEncodeQOff M P off w k : ℤ) : ℝ) ∧
      ((babaiEncodeQOff M P off w k : ℤ) : ℝ) ≤ gsCoord r mu w k / r k + eps_mu := by
  set S : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => k < j)
  set acc : ℤ := ∑ j ∈ S, M j k * w j
  have hgs : gsCoord r mu w k / r k = (w k : ℝ) + ∑ j ∈ S, mu j k * (w j : ℝ) := by
    unfold gsCoord; dsimp only [S]; field_simp [ne_of_gt hr]
  have hacc_real : (acc : ℝ) / (2 : ℝ) ^ P - ∑ j ∈ S, mu j k * (w j : ℝ) =
      ∑ j ∈ S, ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ) := by
    have hcast : (acc : ℝ) = ∑ j ∈ S, (M j k : ℝ) * (w j : ℝ) := by
      simp only [acc, Int.cast_sum, Int.cast_mul]
    rw [hcast, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hq_eq : ((babaiEncodeQOff M P off w k : ℤ) : ℝ) =
      (w k : ℝ) + ((acc / (2 : ℤ) ^ P : ℤ) : ℝ) := by
    simp only [babaiEncodeQOff, babaiRoundSumOff, hoff, add_zero, Int.cast_add]; rfl
  obtain ⟨hlo, hhi⟩ := int_floor_ediv_bounds acc P
  rw [abs_le] at h_err
  rw [hq_eq, hgs]
  constructor <;> linarith

/-- Euclidean norm `‖B w‖_2 = √(∑_k α_k^2)` in Gram-Schmidt coordinates. -/
noncomputable def gsNorm {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (w : Fin d → ℤ) : ℝ :=
  Real.sqrt (∑ k : Fin d, (gsCoord r mu w k) ^ 2)

theorem gsNorm_nonneg {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (w : Fin d → ℤ) :
    0 ≤ gsNorm r mu w :=
  Real.sqrt_nonneg _

theorem sq_gsNorm {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (w : Fin d → ℤ) :
    (gsNorm r mu w) ^ 2 = ∑ k : Fin d, (gsCoord r mu w k) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem abs_gsCoord_le_gsNorm {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ)
    (w : Fin d → ℤ) (k : Fin d) :
    |gsCoord r mu w k| ≤ gsNorm r mu w := by
  have hle : (gsCoord r mu w k) ^ 2 ≤ ∑ i : Fin d, (gsCoord r mu w i) ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin d => (gsCoord r mu w i) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

/-- Coordinatewise approximation bound: `|q_k - α_k / r_k| ≤ 1/2 + eps_mu`. -/
theorem babaiEncodeQ_div_error {d : ℕ} (M : Fin d → Fin d → ℤ) {P : ℕ} (hP : 0 < P)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (w : Fin d → ℤ) (k : Fin d)
    (hr : 0 < r k) {eps_mu : ℝ}
    (h_err : |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
        ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| ≤ eps_mu) :
    |((babaiEncodeQ M P w k : ℤ) : ℝ) - gsCoord r mu w k / r k| ≤ 1 / 2 + eps_mu := by
  set S : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => k < j)
  set acc : ℤ := ∑ j ∈ S, M j k * w j
  have hgs : gsCoord r mu w k / r k = (w k : ℝ) + ∑ j ∈ S, mu j k * (w j : ℝ) := by
    unfold gsCoord
    dsimp only [S]
    field_simp [ne_of_gt hr]
  have hacc_real : (acc : ℝ) / (2 : ℝ) ^ P - ∑ j ∈ S, mu j k * (w j : ℝ) =
      ∑ j ∈ S, ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ) := by
    have hcast : (acc : ℝ) = ∑ j ∈ S, (M j k : ℝ) * (w j : ℝ) := by
      simp only [acc, Int.cast_sum, Int.cast_mul]
    rw [hcast, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have hsplit : ((babaiEncodeQ M P w k : ℤ) : ℝ) - gsCoord r mu w k / r k =
      ((((acc + (2 : ℤ) ^ (P - 1)) / (2 : ℤ) ^ P : ℤ) : ℝ) - (acc : ℝ) / (2 : ℝ) ^ P) +
      ((acc : ℝ) / (2 : ℝ) ^ P - ∑ j ∈ S, mu j k * (w j : ℝ)) := by
    simp only [babaiEncodeQ, babaiRoundSum, Int.cast_add, hgs]
    ring
  rw [hsplit, hacc_real]
  calc |((((acc + (2 : ℤ) ^ (P - 1)) / (2 : ℤ) ^ P : ℤ) : ℝ) - (acc : ℝ) / (2 : ℝ) ^ P) +
        ∑ j ∈ S, ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)|
      ≤ |((((acc + (2 : ℤ) ^ (P - 1)) / (2 : ℤ) ^ P : ℤ) : ℝ) - (acc : ℝ) / (2 : ℝ) ^ P)| +
        |∑ j ∈ S, ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| := abs_add_le _ _
    _ ≤ 1 / 2 + eps_mu := add_le_add (int_centered_ediv_error acc hP) h_err

/-- Scaled coordinate error bound: `|q_k * r_k - α_k| ≤ (1/2 + eps_mu) * r_k`. -/
theorem babaiEncodeQ_coord_error {d : ℕ} (M : Fin d → Fin d → ℤ) {P : ℕ} (hP : 0 < P)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (w : Fin d → ℤ) (k : Fin d)
    (hr : 0 < r k) {eps_mu : ℝ}
    (h_err : |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
        ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| ≤ eps_mu) :
    |((babaiEncodeQ M P w k : ℤ) : ℝ) * r k - gsCoord r mu w k| ≤ (1 / 2 + eps_mu) * r k := by
  have h1 := babaiEncodeQ_div_error M hP r mu w k hr h_err
  have hmul : |((babaiEncodeQ M P w k : ℤ) : ℝ) * r k - gsCoord r mu w k| =
      |((babaiEncodeQ M P w k : ℤ) : ℝ) - gsCoord r mu w k / r k| * r k := by
    calc |((babaiEncodeQ M P w k : ℤ) : ℝ) * r k - gsCoord r mu w k|
        = |(((babaiEncodeQ M P w k : ℤ) : ℝ) - gsCoord r mu w k / r k) * r k| := by
            congr 1; field_simp [ne_of_gt hr]
      _ = |((babaiEncodeQ M P w k : ℤ) : ℝ) - gsCoord r mu w k / r k| * |r k| := abs_mul _ _
      _ = |((babaiEncodeQ M P w k : ℤ) : ℝ) - gsCoord r mu w k / r k| * r k := by
            rw [abs_of_pos hr]
  rw [hmul]
  exact mul_le_mul_of_nonneg_right h1 (le_of_lt hr)

/-- Coordinatewise magnitude bound: `|q_k| ≤ |α_k| / r_k + (1/2 + eps_mu)`. -/
theorem abs_babaiEncodeQ_le {d : ℕ} (M : Fin d → Fin d → ℤ) {P : ℕ} (hP : 0 < P)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (w : Fin d → ℤ) (k : Fin d)
    (hr : 0 < r k) {eps_mu : ℝ}
    (h_err : |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
        ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| ≤ eps_mu) :
    |((babaiEncodeQ M P w k : ℤ) : ℝ)| ≤ |gsCoord r mu w k| / r k + (1 / 2 + eps_mu) := by
  have h1 := babaiEncodeQ_div_error M hP r mu w k hr h_err
  have h2 : |gsCoord r mu w k / r k| = |gsCoord r mu w k| / r k := by
    rw [abs_div, abs_of_pos hr]
  have htri : |((babaiEncodeQ M P w k : ℤ) : ℝ)| - |gsCoord r mu w k / r k| ≤
      |((babaiEncodeQ M P w k : ℤ) : ℝ) - gsCoord r mu w k / r k| :=
    abs_sub_abs_le_abs_sub _ _
  linarith

/-- Elementary L2 triangle inequality (Minkowski) for finite real sums via Cauchy-Schwarz. -/
theorem sqrt_sum_add_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, (a i) ^ 2) + Real.sqrt (∑ i ∈ s, (b i) ^ 2) := by
  have ha : 0 ≤ ∑ i ∈ s, (a i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ i ∈ s, (b i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hcs : ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt s a b
  have hexp : ∑ i ∈ s, (a i + b i) ^ 2 =
      (∑ i ∈ s, (a i) ^ 2) + 2 * (∑ i ∈ s, a i * b i) + (∑ i ∈ s, (b i) ^ 2) := by
    calc ∑ i ∈ s, (a i + b i) ^ 2
        = ∑ i ∈ s, ((a i) ^ 2 + 2 * (a i * b i) + (b i) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ = (∑ i ∈ s, (a i) ^ 2) + (∑ i ∈ s, 2 * (a i * b i)) + (∑ i ∈ s, (b i) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (∑ i ∈ s, (a i) ^ 2) + 2 * (∑ i ∈ s, a i * b i) + (∑ i ∈ s, (b i) ^ 2) := by
            rw [← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith

/-- Global L2 norm bound on the scaled Babai coordinates `(q_k * r_k)`. -/
theorem babaiEncodeQ_l2_bound {d : ℕ} (M : Fin d → Fin d → ℤ) {P : ℕ} (hP : 0 < P)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (w : Fin d → ℤ)
    (hr : ∀ k, 0 < r k) {eps_mu : ℝ} (heps : 0 ≤ eps_mu)
    (h_err : ∀ k : Fin d, |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
        ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| ≤ eps_mu) :
    Real.sqrt (∑ k : Fin d, (((babaiEncodeQ M P w k : ℤ) : ℝ) * r k) ^ 2) ≤
      gsNorm r mu w + (1 / 2 + eps_mu) * Real.sqrt (∑ k : Fin d, (r k) ^ 2) := by
  let a : Fin d → ℝ := fun k => gsCoord r mu w k
  let e : Fin d → ℝ := fun k => ((babaiEncodeQ M P w k : ℤ) : ℝ) * r k - gsCoord r mu w k
  have hsum_eq : (∑ k : Fin d, (((babaiEncodeQ M P w k : ℤ) : ℝ) * r k) ^ 2) =
      ∑ k : Fin d, (a k + e k) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [a, e]; ring
  rw [hsum_eq]
  have htri := sqrt_sum_add_sq_le Finset.univ a e
  have he_sq : ∑ k : Fin d, (e k) ^ 2 ≤ (1 / 2 + eps_mu) ^ 2 * ∑ k : Fin d, (r k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk := babaiEncodeQ_coord_error M hP r mu w k (hr k) (h_err k)
    have hnonneg : 0 ≤ (1 / 2 + eps_mu) * r k := mul_nonneg (by linarith) (le_of_lt (hr k))
    calc (e k) ^ 2 = |e k| ^ 2 := (sq_abs (e k)).symm
      _ ≤ ((1 / 2 + eps_mu) * r k) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (e k)]) hk
      _ = (1 / 2 + eps_mu) ^ 2 * (r k) ^ 2 := by ring
  have he_sqrt : Real.sqrt (∑ k : Fin d, (e k) ^ 2) ≤
      (1 / 2 + eps_mu) * Real.sqrt (∑ k : Fin d, (r k) ^ 2) := by
    calc Real.sqrt (∑ k : Fin d, (e k) ^ 2)
        ≤ Real.sqrt ((1 / 2 + eps_mu) ^ 2 * ∑ k : Fin d, (r k) ^ 2) := Real.sqrt_le_sqrt he_sq
      _ = Real.sqrt ((1 / 2 + eps_mu) ^ 2) * Real.sqrt (∑ k : Fin d, (r k) ^ 2) :=
          Real.sqrt_mul (sq_nonneg _) _
      _ = (1 / 2 + eps_mu) * Real.sqrt (∑ k : Fin d, (r k) ^ 2) := by
          rw [Real.sqrt_sq (by linarith)]
  exact htri.trans (add_le_add le_rfl he_sqrt)

/-! ## Section 3: Worst-Case `|w j|` and `M` Precision `P` Bounds -/

/-- Exact worst-case entry magnitude of the inverse of a size-reduced unit upper-triangular
matrix: `a_0 = 1`, `a_t = (1/2) * (3/2)^(t-1)` for `t ≥ 1`. -/
noncomputable def triInvCoeff (t : ℕ) : ℝ :=
  if t = 0 then 1 else (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (t - 1)

theorem triInvCoeff_nonneg (t : ℕ) : 0 ≤ triInvCoeff t := by
  unfold triInvCoeff
  split_ifs <;> positivity

theorem sum_triInvCoeff (m : ℕ) :
    ∑ t ∈ Finset.range (m + 1), triInvCoeff t = (3 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp [triInvCoeff]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [triInvCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring

theorem sum_triInvCoeff_sq (m : ℕ) :
    ∑ t ∈ Finset.range (m + 1), (triInvCoeff t) ^ 2 = (1 / 5 : ℝ) * (9 / 4 : ℝ) ^ m + 4 / 5 := by
  induction m with
  | zero => simp [triInvCoeff]; norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [triInvCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hpow : ((3 / 2 : ℝ) ^ m) ^ 2 = (9 / 4 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc (1 / 5 : ℝ) * (9 / 4 : ℝ) ^ m + 4 / 5 + ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ m) ^ 2
        = (1 / 5 : ℝ) * (9 / 4 : ℝ) ^ m + 4 / 5 + (1 / 4 : ℝ) * ((3 / 2 : ℝ) ^ m) ^ 2 := by ring
      _ = (1 / 5 : ℝ) * (9 / 4 : ℝ) ^ m + 4 / 5 + (1 / 4 : ℝ) * (9 / 4 : ℝ) ^ m := by rw [hpow]
      _ = (1 / 5 : ℝ) * (9 / 4 : ℝ) ^ (m + 1) + 4 / 5 := by rw [pow_succ]; ring

private theorem sum_pow_three_halves (m : ℕ) :
    ∑ s ∈ Finset.range m, (3 / 2 : ℝ) ^ s = 2 * ((3 / 2 : ℝ) ^ m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private theorem sum_pow_nine_fourths (m : ℕ) :
    ∑ s ∈ Finset.range m, (9 / 4 : ℝ) ^ s = (4 / 5 : ℝ) * ((9 / 4 : ℝ) ^ m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Master triangular-inverse bound on integer coordinates `|w k|` under size-reduction
`|mu j k| ≤ 1/2`. Implies both the `ℓ_∞` bound `(3/2)^(d-1-k) * ρ` and the tighter
Cauchy-Schwarz `ℓ_2` bound `√((1/5)*(9/4)^(d-1-k) + 4/5) * ρ`. -/
theorem abs_w_le_triInv_sum {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ)
    (w : Fin d → ℤ) (hr : ∀ k, 0 < r k)
    (hmu : ∀ j k : Fin d, k < j → |mu j k| ≤ 1 / 2) (k : Fin d) :
    |(w k : ℝ)| ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin d => k ≤ j),
      triInvCoeff (j.val - k.val) * (|gsCoord r mu w j| / r j) := by
  let y : Fin d → ℝ := fun j => |gsCoord r mu w j| / r j
  have hy_nonneg : ∀ j, 0 ≤ y j := fun j => div_nonneg (abs_nonneg _) (le_of_lt (hr j))
  have haux : ∀ (m : ℕ) (k : Fin d), d - 1 - k.val ≤ m →
      |(w k : ℝ)| ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin d => k ≤ j),
        triInvCoeff (j.val - k.val) * y j := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have hno : Finset.univ.filter (fun j : Fin d => k < j) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_lt]
        have := j.isLt
        show j.val ≤ k.val
        omega
      have hle_eq : Finset.univ.filter (fun j : Fin d => k ≤ j) = {k} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hkj
          have : k.val ≤ j.val := hkj
          have := j.isLt
          exact Fin.ext (by omega)
        · rintro rfl; exact le_refl _
      have hgs : gsCoord r mu w k = r k * (w k : ℝ) := by
        unfold gsCoord
        rw [hno, Finset.sum_empty, add_zero]
      rw [hle_eq, Finset.sum_singleton, Nat.sub_self]
      simp only [triInvCoeff, ↓reduceIte, one_mul, y, hgs, abs_mul, abs_of_pos (hr k)]
      have hne : r k ≠ 0 := ne_of_gt (hr k)
      rw [mul_div_cancel_left₀ _ hne]
    | succ m ih =>
      intro k hk
      have hgs_div : (w k : ℝ) = gsCoord r mu w k / r k -
          ∑ i ∈ Finset.univ.filter (fun i : Fin d => k < i), mu i k * (w i : ℝ) := by
        unfold gsCoord
        have hne : r k ≠ 0 := ne_of_gt (hr k)
        field_simp [hne]
        ring
      have hstep1 : |(w k : ℝ)| ≤ y k +
          (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin d => k < i), |(w i : ℝ)| := by
        calc |(w k : ℝ)|
            = |gsCoord r mu w k / r k -
                ∑ i ∈ Finset.univ.filter (fun i : Fin d => k < i), mu i k * (w i : ℝ)| := by
                rw [hgs_div]
          _ ≤ |gsCoord r mu w k / r k| +
                |∑ i ∈ Finset.univ.filter (fun i : Fin d => k < i), mu i k * (w i : ℝ)| :=
                abs_sub _ _
          _ ≤ y k + ∑ i ∈ Finset.univ.filter (fun i : Fin d => k < i), |mu i k * (w i : ℝ)| := by
                have hdiv : |gsCoord r mu w k / r k| = y k := by
                  simp only [y, abs_div, abs_of_pos (hr k)]
                rw [hdiv]
                exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ y k + ∑ i ∈ Finset.univ.filter (fun i : Fin d => k < i),
                (1 / 2 : ℝ) * |(w i : ℝ)| := by
                refine add_le_add le_rfl (Finset.sum_le_sum fun i hi => ?_)
                rw [Finset.mem_filter] at hi
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (hmu i k hi.2) (abs_nonneg _)
          _ = y k + (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin d => k < i),
                |(w i : ℝ)| := by
                rw [← Finset.mul_sum]
      have hstep2 : ∑ i ∈ Finset.univ.filter (fun i : Fin d => k < i), |(w i : ℝ)| ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin d => k < i),
            ∑ j ∈ Finset.univ.filter (fun j : Fin d => i ≤ j),
              triInvCoeff (j.val - i.val) * y j := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_filter] at hi
        apply ih i
        have : k.val < i.val := hi.2
        have : i.val < d := i.isLt
        omega
      -- Swap the double sum over `k < i ≤ j` and collapse the inner sum via `sum_triInvCoeff`
      have hswap : (∑ i ∈ Finset.univ.filter (fun i : Fin d => k < i),
            ∑ j ∈ Finset.univ.filter (fun j : Fin d => i ≤ j),
              triInvCoeff (j.val - i.val) * y j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
            (3 / 2 : ℝ) ^ (j.val - k.val - 1) * y j := by
        calc (∑ i ∈ Finset.univ.filter (fun i : Fin d => k < i),
              ∑ j ∈ Finset.univ.filter (fun j : Fin d => i ≤ j),
                triInvCoeff (j.val - i.val) * y j)
            = ∑ i ∈ Finset.univ.filter (fun i : Fin d => k < i),
                ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
                  if i ≤ j then triInvCoeff (j.val - i.val) * y j else 0 := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [Finset.mem_filter] at hi
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun hij => ⟨lt_of_lt_of_le hi.2 hij, hij⟩, fun h => h.2⟩
          _ = ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
                ∑ i ∈ Finset.univ.filter (fun i : Fin d => k < i),
                  if i ≤ j then triInvCoeff (j.val - i.val) * y j else 0 :=
              Finset.sum_comm
          _ = ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
                (3 / 2 : ℝ) ^ (j.val - k.val - 1) * y j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_filter] at hj
              rw [← Finset.sum_filter, ← Finset.sum_mul]
              congr 1
              -- Biject `i ∈ (k, j]` with `t = j.val - i.val ∈ [0, j.val - k.val - 1]`
              have hbij : (∑ i ∈ (Finset.univ.filter (fun i : Fin d => k < i)).filter (· ≤ j),
                  triInvCoeff (j.val - i.val)) =
                ∑ t ∈ Finset.range (j.val - k.val), triInvCoeff t := by
                refine Finset.sum_nbij (fun i => j.val - i.val) ?_ ?_ ?_ ?_
                · intro i hi
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  rw [Finset.mem_range]
                  have : k.val < i.val := hi.1
                  have : i.val ≤ j.val := hi.2
                  omega
                · intro i₁ hi₁ i₂ hi₂ heq
                  dsimp only at heq
                  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hi₁ hi₂
                  have : i₁.val ≤ j.val := hi₁.2
                  have : i₂.val ≤ j.val := hi₂.2
                  exact Fin.ext (by omega)
                · intro t ht
                  rw [Finset.mem_coe, Finset.mem_range] at ht
                  have hjlt : j.val < d := j.isLt
                  have hkj : k.val < j.val := hj.2
                  refine ⟨⟨j.val - t, by omega⟩, ?_, by dsimp; omega⟩
                  rw [Finset.mem_coe]
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · show k.val < j.val - t; omega
                  · show j.val - t ≤ j.val; omega
                · intro _ _; rfl
              rw [hbij]
              have hkj : k.val < j.val := hj.2
              have hsub : j.val - k.val = (j.val - k.val - 1) + 1 := by omega
              conv_lhs => rw [hsub, sum_triInvCoeff]
      -- Combine `k` and `j > k` back into `k ≤ j`
      have hsplit_le : (∑ j ∈ Finset.univ.filter (fun j : Fin d => k ≤ j),
            triInvCoeff (j.val - k.val) * y j) =
          y k + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
            (3 / 2 : ℝ) ^ (j.val - k.val - 1) * y j := by
        have hpart : Finset.univ.filter (fun j : Fin d => k ≤ j) =
            insert k (Finset.univ.filter (fun j : Fin d => k < j)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun h => (eq_or_lt_of_le h).imp Eq.symm id,
            fun h => h.elim (fun he => he ▸ le_refl k) le_of_lt⟩
        have hnotmem : k ∉ Finset.univ.filter (fun j : Fin d => k < j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false,
            not_false_eq_true]
        rw [hpart, Finset.sum_insert hnotmem, Nat.sub_self]
        simp only [triInvCoeff, ↓reduceIte, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_filter] at hj
        have hne : j.val - k.val ≠ 0 := by
          have : k.val < j.val := hj.2
          omega
        simp only [hne, ↓reduceIte]
        ring
      calc |(w k : ℝ)|
          ≤ y k + (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin d => k < i), |(w i : ℝ)| :=
              hstep1
        _ ≤ y k + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
              (3 / 2 : ℝ) ^ (j.val - k.val - 1) * y j := by
              rw [← hswap]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hstep2 (by norm_num))
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin d => k ≤ j),
              triInvCoeff (j.val - k.val) * y j := hsplit_le.symm
  exact haux d k (by omega)

/-- Worst-case `ℓ_∞` bound on integer coordinates `|w k|`:
`|w k| ≤ (3/2)^(d - 1 - k) * (R / r_min)`. -/
theorem abs_w_le_pow_three_halves {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ)
    (w : Fin d → ℤ) {r_min R : ℝ} (hrmin : 0 < r_min) (hr : ∀ k, r_min ≤ r k)
    (hmu : ∀ j k : Fin d, k < j → |mu j k| ≤ 1 / 2) (hR : gsNorm r mu w ≤ R) (k : Fin d) :
    |(w k : ℝ)| ≤ (3 / 2 : ℝ) ^ (d - 1 - k.val) * (R / r_min) := by
  have hrpos : ∀ i, 0 < r i := fun i => lt_of_lt_of_le hrmin (hr i)
  have h1 := abs_w_le_triInv_sum r mu w hrpos hmu k
  have hy : ∀ j : Fin d, |gsCoord r mu w j| / r j ≤ R / r_min := by
    intro j
    have hnum : |gsCoord r mu w j| ≤ R := (abs_gsCoord_le_gsNorm r mu w j).trans hR
    calc |gsCoord r mu w j| / r j
        ≤ R / r j := div_le_div_of_nonneg_right hnum (le_of_lt (hrpos j))
      _ ≤ R / r_min := div_le_div_of_nonneg_left (le_trans (gsNorm_nonneg r mu w) hR) hrmin (hr j)
  have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin d => k ≤ j),
        triInvCoeff (j.val - k.val) * (|gsCoord r mu w j| / r j)) ≤
      (∑ j ∈ Finset.univ.filter (fun j : Fin d => k ≤ j),
        triInvCoeff (j.val - k.val)) * (R / r_min) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hy j) (triInvCoeff_nonneg _)
  have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin d => k ≤ j),
        triInvCoeff (j.val - k.val)) =
      ∑ t ∈ Finset.range ((d - 1 - k.val) + 1), triInvCoeff t := by
    refine Finset.sum_nbij (fun j => j.val - k.val) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_range]
      have := j.isLt
      have : k.val ≤ j.val := hj.2
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
      have : k.val ≤ j₁.val := hj₁.2
      have : k.val ≤ j₂.val := hj₂.2
      exact Fin.ext (by omega)
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_range] at ht
      have hklt : k.val < d := k.isLt
      refine ⟨⟨k.val + t, by omega⟩, ?_, by dsimp; omega⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, show k.val ≤ k.val + t by omega⟩
    · intro _ _; rfl
  rw [hbij, sum_triInvCoeff] at h2
  exact h1.trans h2

/-- Tighter Cauchy-Schwarz `ℓ_2` bound on integer coordinates `|w k|`:
`|w k| ≤ √((1/5) * (9/4)^(d - 1 - k) + 4/5) * (R / r_min)` (asymptotically `(1/√5) * (3/2)^(d-1-k) * ρ`,
saving `√5 ≈ 2.236×` over the `ℓ_∞` bound). -/
theorem abs_w_le_cauchy_schwarz {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ)
    (w : Fin d → ℤ) {r_min R : ℝ} (hrmin : 0 < r_min) (hr : ∀ k, r_min ≤ r k)
    (hmu : ∀ j k : Fin d, k < j → |mu j k| ≤ 1 / 2) (hR : gsNorm r mu w ≤ R) (k : Fin d) :
    |(w k : ℝ)| ≤
      Real.sqrt ((1 / 5 : ℝ) * (9 / 4 : ℝ) ^ (d - 1 - k.val) + 4 / 5) * (R / r_min) := by
  have hrpos : ∀ i, 0 < r i := fun i => lt_of_lt_of_le hrmin (hr i)
  have hR0 : 0 ≤ R := (gsNorm_nonneg r mu w).trans hR
  let S : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => k ≤ j)
  have h1 := abs_w_le_triInv_sum r mu w hrpos hmu k
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt S
    (fun j => triInvCoeff (j.val - k.val)) (fun j => |gsCoord r mu w j| / r j)
  have hcoeff : ∑ j ∈ S, (triInvCoeff (j.val - k.val)) ^ 2 =
      (1 / 5 : ℝ) * (9 / 4 : ℝ) ^ (d - 1 - k.val) + 4 / 5 := by
    have hbij : ∑ j ∈ S, (triInvCoeff (j.val - k.val)) ^ 2 =
        ∑ t ∈ Finset.range ((d - 1 - k.val) + 1), (triInvCoeff t) ^ 2 := by
      refine Finset.sum_nbij (fun j => j.val - k.val) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        rw [Finset.mem_range]
        have := j.isLt
        have : k.val ≤ j.val := hj.2
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
        have : k.val ≤ j₁.val := hj₁.2
        have : k.val ≤ j₂.val := hj₂.2
        exact Fin.ext (by omega)
      · intro t ht
        rw [Finset.mem_coe, Finset.mem_range] at ht
        have hklt : k.val < d := k.isLt
        refine ⟨⟨k.val + t, by omega⟩, ?_, by dsimp; omega⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, show k.val ≤ k.val + t by omega⟩
      · intro _ _; rfl
    rw [hbij, sum_triInvCoeff_sq]
  have hy_sq : ∑ j ∈ S, (|gsCoord r mu w j| / r j) ^ 2 ≤ (R / r_min) ^ 2 := by
    have hsub : ∑ j ∈ S, (|gsCoord r mu w j| / r j) ^ 2 ≤
        ∑ j : Fin d, (|gsCoord r mu w j| / r j) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hdiv : ∑ j : Fin d, (|gsCoord r mu w j| / r j) ^ 2 ≤
        (∑ j : Fin d, (gsCoord r mu w j) ^ 2) / r_min ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [div_pow, sq_abs]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hrmin)
        (sq_le_sq' (by linarith [hr j]) (hr j))
    have hnorm : ∑ j : Fin d, (gsCoord r mu w j) ^ 2 ≤ R ^ 2 := by
      rw [← sq_gsNorm]
      exact sq_le_sq' (by linarith [gsNorm_nonneg r mu w]) hR
    calc ∑ j ∈ S, (|gsCoord r mu w j| / r j) ^ 2
        ≤ (∑ j : Fin d, (gsCoord r mu w j) ^ 2) / r_min ^ 2 := hsub.trans hdiv
      _ ≤ R ^ 2 / r_min ^ 2 := div_le_div_of_nonneg_right hnorm (sq_nonneg _)
      _ = (R / r_min) ^ 2 := (div_pow R r_min 2).symm
  have hy_sqrt : Real.sqrt (∑ j ∈ S, (|gsCoord r mu w j| / r j) ^ 2) ≤ R / r_min := by
    calc Real.sqrt (∑ j ∈ S, (|gsCoord r mu w j| / r j) ^ 2)
        ≤ Real.sqrt ((R / r_min) ^ 2) := Real.sqrt_le_sqrt hy_sq
      _ = R / r_min := Real.sqrt_sq (div_nonneg hR0 (le_of_lt hrmin))
  rw [hcoeff] at hcs
  exact (h1.trans hcs).trans (mul_le_mul_of_nonneg_left hy_sqrt (Real.sqrt_nonneg _))

/-- Tight Cauchy-Schwarz bound on the tail `ℓ_1` sum `∑_{j > k} |w j|` controlling dyadic
`mu`-approximation error at row `k`. -/
theorem sum_abs_w_gt_le_cauchy_schwarz {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ)
    (w : Fin d → ℤ) {r_min R : ℝ} (hrmin : 0 < r_min) (hr : ∀ k, r_min ≤ r k)
    (hmu : ∀ j k : Fin d, k < j → |mu j k| ≤ 1 / 2) (hR : gsNorm r mu w ≤ R) (k : Fin d) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), |(w j : ℝ)| ≤
      Real.sqrt ((4 / 5 : ℝ) * ((9 / 4 : ℝ) ^ (d - 1 - k.val) - 1)) * (R / r_min) := by
  have hrpos : ∀ i, 0 < r i := fun i => lt_of_lt_of_le hrmin (hr i)
  have hR0 : 0 ≤ R := (gsNorm_nonneg r mu w).trans hR
  let y : Fin d → ℝ := fun j => |gsCoord r mu w j| / r j
  let T : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => k < j)
  have h1 : ∑ j ∈ T, |(w j : ℝ)| ≤
      ∑ j ∈ T, ∑ t ∈ Finset.univ.filter (fun t : Fin d => j ≤ t),
        triInvCoeff (t.val - j.val) * y t :=
    Finset.sum_le_sum fun j _ => abs_w_le_triInv_sum r mu w hrpos hmu j
  have hswap : (∑ j ∈ T, ∑ t ∈ Finset.univ.filter (fun t : Fin d => j ≤ t),
        triInvCoeff (t.val - j.val) * y t) =
      ∑ t ∈ T, (3 / 2 : ℝ) ^ (t.val - k.val - 1) * y t := by
    calc (∑ j ∈ T, ∑ t ∈ Finset.univ.filter (fun t : Fin d => j ≤ t),
          triInvCoeff (t.val - j.val) * y t)
        = ∑ j ∈ T, ∑ t ∈ T, if j ≤ t then triInvCoeff (t.val - j.val) * y t else 0 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_filter] at hj
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext t
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hjt => ⟨lt_of_lt_of_le hj.2 hjt, hjt⟩, fun h => h.2⟩
      _ = ∑ t ∈ T, ∑ j ∈ T, if j ≤ t then triInvCoeff (t.val - j.val) * y t else 0 :=
          Finset.sum_comm
      _ = ∑ t ∈ T, (3 / 2 : ℝ) ^ (t.val - k.val - 1) * y t := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [Finset.mem_filter] at ht
          rw [← Finset.sum_filter, ← Finset.sum_mul]
          congr 1
          have hbij : (∑ j ∈ T.filter (· ≤ t), triInvCoeff (t.val - j.val)) =
              ∑ s ∈ Finset.range (t.val - k.val), triInvCoeff s := by
            refine Finset.sum_nbij (fun j => t.val - j.val) ?_ ?_ ?_ ?_
            · intro j hj
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              rw [Finset.mem_range]
              have : k.val < j.val := hj.1
              have : j.val ≤ t.val := hj.2
              omega
            · intro j₁ hj₁ j₂ hj₂ heq
              dsimp only at heq
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hj₁ hj₂
              have : j₁.val ≤ t.val := hj₁.2
              have : j₂.val ≤ t.val := hj₂.2
              exact Fin.ext (by omega)
            · intro s hs
              rw [Finset.mem_coe, Finset.mem_range] at hs
              have htlt : t.val < d := t.isLt
              have hkt : k.val < t.val := ht.2
              refine ⟨⟨t.val - s, by omega⟩, ?_, by dsimp; omega⟩
              rw [Finset.mem_coe]
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨show k.val < t.val - s by omega, show t.val - s ≤ t.val by omega⟩
            · intro _ _; rfl
          rw [hbij]
          have hkt : k.val < t.val := ht.2
          have hsub : t.val - k.val = (t.val - k.val - 1) + 1 := by omega
          conv_lhs => rw [hsub, sum_triInvCoeff]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt T
    (fun t => (3 / 2 : ℝ) ^ (t.val - k.val - 1)) y
  have hcoeff : ∑ t ∈ T, ((3 / 2 : ℝ) ^ (t.val - k.val - 1)) ^ 2 =
      (4 / 5 : ℝ) * ((9 / 4 : ℝ) ^ (d - 1 - k.val) - 1) := by
    have hsq : ∀ t : Fin d, ((3 / 2 : ℝ) ^ (t.val - k.val - 1)) ^ 2 =
        (9 / 4 : ℝ) ^ (t.val - k.val - 1) := by
      intro t
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    simp_rw [hsq]
    have hbij : ∑ t ∈ T, (9 / 4 : ℝ) ^ (t.val - k.val - 1) =
        ∑ s ∈ Finset.range (d - 1 - k.val), (9 / 4 : ℝ) ^ s := by
      refine Finset.sum_nbij (fun t => t.val - k.val - 1) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter] at ht
        rw [Finset.mem_range]
        have := t.isLt
        have : k.val < t.val := ht.2
        omega
      · intro t₁ ht₁ t₂ ht₂ heq
        dsimp only at heq
        rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
        have : k.val < t₁.val := ht₁.2
        have : k.val < t₂.val := ht₂.2
        exact Fin.ext (by omega)
      · intro s hs
        rw [Finset.mem_coe, Finset.mem_range] at hs
        have hklt : k.val < d := k.isLt
        refine ⟨⟨k.val + 1 + s, by omega⟩, ?_, by dsimp; omega⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, show k.val < k.val + 1 + s by omega⟩
      · intro _ _; rfl
    rw [hbij, sum_pow_nine_fourths]
  have hy_sq : ∑ t ∈ T, (y t) ^ 2 ≤ (R / r_min) ^ 2 := by
    have hsub : ∑ t ∈ T, (y t) ^ 2 ≤ ∑ t : Fin d, (y t) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hdiv : ∑ t : Fin d, (y t) ^ 2 ≤
        (∑ t : Fin d, (gsCoord r mu w t) ^ 2) / r_min ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun t _ => ?_
      dsimp only [y]
      rw [div_pow, sq_abs]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hrmin)
        (sq_le_sq' (by linarith [hr t]) (hr t))
    have hnorm : ∑ t : Fin d, (gsCoord r mu w t) ^ 2 ≤ R ^ 2 := by
      rw [← sq_gsNorm]
      exact sq_le_sq' (by linarith [gsNorm_nonneg r mu w]) hR
    calc ∑ t ∈ T, (y t) ^ 2
        ≤ (∑ t : Fin d, (gsCoord r mu w t) ^ 2) / r_min ^ 2 := hsub.trans hdiv
      _ ≤ R ^ 2 / r_min ^ 2 := div_le_div_of_nonneg_right hnorm (sq_nonneg _)
      _ = (R / r_min) ^ 2 := (div_pow R r_min 2).symm
  have hy_sqrt : Real.sqrt (∑ t ∈ T, (y t) ^ 2) ≤ R / r_min := by
    calc Real.sqrt (∑ t ∈ T, (y t) ^ 2)
        ≤ Real.sqrt ((R / r_min) ^ 2) := Real.sqrt_le_sqrt hy_sq
      _ = R / r_min := Real.sqrt_sq (div_nonneg hR0 (le_of_lt hrmin))
  rw [hswap] at h1
  rw [hcoeff] at hcs
  exact (h1.trans hcs).trans (mul_le_mul_of_nonneg_left hy_sqrt (Real.sqrt_nonneg _))

/-- Simpler upper bound on the tail `ℓ_1` sum:
`∑_{j > k} |w j| ≤ (2 / √5) * (3/2)^(d - 1 - k) * (R / r_min)`. -/
theorem sum_abs_w_gt_le_simple {d : ℕ} (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ)
    (w : Fin d → ℤ) {r_min R : ℝ} (hrmin : 0 < r_min) (hr : ∀ k, r_min ≤ r k)
    (hmu : ∀ j k : Fin d, k < j → |mu j k| ≤ 1 / 2) (hR : gsNorm r mu w ≤ R) (k : Fin d) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), |(w j : ℝ)| ≤
      (2 / Real.sqrt 5) * (3 / 2 : ℝ) ^ (d - 1 - k.val) * (R / r_min) := by
  have h1 := sum_abs_w_gt_le_cauchy_schwarz r mu w hrmin hr hmu hR k
  have hR0 : 0 ≤ R := (gsNorm_nonneg r mu w).trans hR
  have hsqrt_le : Real.sqrt ((4 / 5 : ℝ) * ((9 / 4 : ℝ) ^ (d - 1 - k.val) - 1)) ≤
      (2 / Real.sqrt 5) * (3 / 2 : ℝ) ^ (d - 1 - k.val) := by
    have hle : (4 / 5 : ℝ) * ((9 / 4 : ℝ) ^ (d - 1 - k.val) - 1) ≤
        ((2 / Real.sqrt 5) * (3 / 2 : ℝ) ^ (d - 1 - k.val)) ^ 2 := by
      have h5 : (Real.sqrt 5) ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
      have hpow : ((3 / 2 : ℝ) ^ (d - 1 - k.val)) ^ 2 = (9 / 4 : ℝ) ^ (d - 1 - k.val) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [mul_pow, div_pow (2 : ℝ) (Real.sqrt 5) 2, h5, hpow]
      linarith
    calc Real.sqrt ((4 / 5 : ℝ) * ((9 / 4 : ℝ) ^ (d - 1 - k.val) - 1))
        ≤ Real.sqrt (((2 / Real.sqrt 5) * (3 / 2 : ℝ) ^ (d - 1 - k.val)) ^ 2) :=
            Real.sqrt_le_sqrt hle
      _ = (2 / Real.sqrt 5) * (3 / 2 : ℝ) ^ (d - 1 - k.val) :=
            Real.sqrt_sq (by positivity)
  exact h1.trans (mul_le_mul_of_nonneg_right hsqrt_le (div_nonneg hR0 (le_of_lt hrmin)))

/-- Dyadic `mu`-approximation row error bound in terms of entrywise accuracy `delta_M`. -/
theorem mu_approx_row_error_le {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (w : Fin d → ℤ)
    {r_min R delta_M : ℝ} (hrmin : 0 < r_min) (hr : ∀ k, r_min ≤ r k)
    (hmu : ∀ j k : Fin d, k < j → |mu j k| ≤ 1 / 2) (hR : gsNorm r mu w ≤ R)
    (hdelta : 0 ≤ delta_M)
    (hM : ∀ j k : Fin d, k < j → |(M j k : ℝ) / (2 : ℝ) ^ P - mu j k| ≤ delta_M)
    (k : Fin d) :
    |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
        ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| ≤
      delta_M * (2 / Real.sqrt 5) * (3 / 2 : ℝ) ^ (d - 1 - k.val) * (R / r_min) := by
  have h1 : |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
        ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| ≤
      delta_M * ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), |(w j : ℝ)| := by
    calc |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
            ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)|
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
            |((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), delta_M * |(w j : ℝ)| := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_filter] at hj
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hM j k hj.2) (abs_nonneg _)
      _ = delta_M * ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), |(w j : ℝ)| := by
            rw [← Finset.mul_sum]
  have h2 := sum_abs_w_gt_le_simple r mu w hrmin hr hmu hR k
  calc |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
          ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)|
      ≤ delta_M * ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), |(w j : ℝ)| := h1
    _ ≤ delta_M * ((2 / Real.sqrt 5) * (3 / 2 : ℝ) ^ (d - 1 - k.val) * (R / r_min)) :=
        mul_le_mul_of_nonneg_left h2 hdelta
    _ = delta_M * (2 / Real.sqrt 5) * (3 / 2 : ℝ) ^ (d - 1 - k.val) * (R / r_min) := by ring

/-- Explicit precision `P` criterion ensuring `eps_mu ≤ 1 / 16` at every row `k`:
for round-to-nearest `M j k` (`|(M j k) / 2^P - mu j k| ≤ 1 / 2^(P + 1)`),
`(3/2)^(d - 1) * (R / r_min) ≤ √5 * 2^P / 16` (for instance `P ≥ 62` at `d = 80, R / r_min ≤ 2^12`)
guarantees row error `≤ 1 / 16` unconditionally. -/
theorem mu_approx_row_error_le_one_sixteenth {d : ℕ} (M : Fin d → Fin d → ℤ) (P : ℕ)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (w : Fin d → ℤ)
    {r_min R : ℝ} (hrmin : 0 < r_min) (hr : ∀ k, r_min ≤ r k)
    (hmu : ∀ j k : Fin d, k < j → |mu j k| ≤ 1 / 2) (hR : gsNorm r mu w ≤ R)
    (hM : ∀ j k : Fin d, k < j →
        |(M j k : ℝ) / (2 : ℝ) ^ P - mu j k| ≤ 1 / (2 : ℝ) ^ (P + 1))
    (hP_suff : (3 / 2 : ℝ) ^ (d - 1) * (R / r_min) ≤ Real.sqrt 5 * (2 : ℝ) ^ P / 16)
    (k : Fin d) :
    |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
        ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| ≤ 1 / 16 := by
  have h1 := mu_approx_row_error_le M P r mu w hrmin hr hmu hR (by positivity) hM k
  have hpow : (3 / 2 : ℝ) ^ (d - 1 - k.val) ≤ (3 / 2 : ℝ) ^ (d - 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hR0 : 0 ≤ R := (gsNorm_nonneg r mu w).trans hR
  have hsqrt5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  calc |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
          ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)|
      ≤ (1 / (2 : ℝ) ^ (P + 1)) * (2 / Real.sqrt 5) *
          (3 / 2 : ℝ) ^ (d - 1 - k.val) * (R / r_min) := h1
    _ ≤ (1 / (2 : ℝ) ^ (P + 1)) * (2 / Real.sqrt 5) *
          ((3 / 2 : ℝ) ^ (d - 1) * (R / r_min)) := by
        rw [mul_assoc ((1 / (2 : ℝ) ^ (P + 1)) * (2 / Real.sqrt 5))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (div_nonneg hR0 (le_of_lt hrmin))) (by positivity)
    _ ≤ (1 / (2 : ℝ) ^ (P + 1)) * (2 / Real.sqrt 5) *
          (Real.sqrt 5 * (2 : ℝ) ^ P / 16) :=
        mul_le_mul_of_nonneg_left hP_suff (by positivity)
    _ = 1 / 16 := by
        rw [pow_succ]
        field_simp [ne_of_gt hsqrt5_pos, ne_of_gt h2p_pos]

end Compressor.Babai
