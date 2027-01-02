module

public import Submission.Compressor.Adapters.EuclidMathCore
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stepwise Primal & Sorting-GCD Dual Euclid Growth Bounds & Existence (`Compressor.Adapters.EuclidMath`)

Pure-Mathlib (`module` at L1) re-exporting `Compressor.Adapters.EuclidMathCore` and adding:

1. **Exact Signed Truncating Division (`truncQ`) & Measures (`euclidMeasure`, `bitPot`):**
   - `two_mul_mod_lt`, `truncQ_spec`, `euclidMeasure_le`, `euclidMeasure_div_lt`, `euclidMeasure_swap_lt`,
     `bitlen_mod_lt`, `bitPot_le_mul_bits`, `bitPot_update_mod_lt`.
2. **Row-Entry Growth Bounds & Conservation Laws (`rowMax`, `blockMax`, `uMax`, `primalPhi`, `sortingGcd_pair_inv`):**
   - Primal conservation: `primalPhi_elemSwap`, `primalPhi_elemAddMul_le` (guaranteeing every
     intermediate product, sum, and final row stays `≤ max (primalPhi B a k hak z) (blockMax B a k hak)`).
   - Dual Sorting-GCD zero-blowup conservation: `sortingGcd_pair_inv`, `findTop2_spec`,
     `rowMax_le_of_l1_bound`, `rowVec_norm_sq_le_of_l1_bound` — giving linear `L_∞` entry bound
     `blockMax B' ≤ 2 * uMax y * blockMax B` AND Euclidean squared-norm bound
     `‖rowVec B' (a + r)‖² ≤ (2 * uMax y)² * R` (zero factor of `k`, zero exponential `3^Bu`!).
3. **Pure-Math Existence & End-to-End Theorems (`primal_euclid_exists`, `dual_euclid_exists`):**
   - Construct stepwise `W ∈ GL_k(ℤ)` witnesses directly for ANY nonzero `z, y : Fin k → ℤ`
     with arbitrary `g = vecGcd ≥ 1`, yielding full lattice/det/GS bounds and linear limb-growth bounds.
-/

open Matrix InnerProductSpace
open Compressor.Dual
open scoped Matrix RealInnerProductSpace

namespace Compressor.Adapters

@[expose] public section

-- =====================================================================
-- 1. Pure Division & Euclid Measure Lemmas
-- =====================================================================

/-- Exact halving for truncating unsigned division: for `0 < b ≤ a`, `2 * (a % b) < a`. -/
theorem two_mul_mod_lt {a b : ℕ} (hb : 0 < b) (hle : b ≤ a) : 2 * (a % b) < a := by
  have h1 := Nat.mod_lt a hb
  have h2 := Nat.div_add_mod a b
  by_cases hq : a / b = 1
  · rw [hq, mul_one] at h2; omega
  · have hge2 : 2 ≤ a / b := by
      have : 1 ≤ a / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
      omega
    have : 2 * b ≤ b * (a / b) := by nlinarith
    omega

/-- Signed truncating quotient `sign(ur * um) * (|ur| / |um|)`. -/
def truncQ (ur um : ℤ) : ℤ :=
  let qa : ℤ := (ur.natAbs / um.natAbs : ℕ)
  if (ur < 0 ∧ 0 ≤ um) ∨ (0 ≤ ur ∧ um < 0) then -qa else qa

theorem truncQ_spec {ur um : ℤ} (hum : um ≠ 0) (hle : um.natAbs ≤ ur.natAbs) :
    let q := truncQ ur um
    let rem := ur - q * um
    q.natAbs = ur.natAbs / um.natAbs ∧
    rem.natAbs = ur.natAbs % um.natAbs ∧
    ur.natAbs = q.natAbs * um.natAbs + rem.natAbs ∧
    2 * rem.natAbs < ur.natAbs := by
  have hbm : 0 < um.natAbs := Int.natAbs_pos.mpr hum
  have hdm := Nat.div_add_mod ur.natAbs um.natAbs
  have hrem_lt := two_mul_mod_lt hbm hle
  unfold truncQ
  dsimp only
  have hqa_abs : ((ur.natAbs / um.natAbs : ℕ) : ℤ).natAbs = ur.natAbs / um.natAbs := Int.natAbs_natCast _
  have hneg_abs : (-((ur.natAbs / um.natAbs : ℕ) : ℤ)).natAbs = ur.natAbs / um.natAbs := by
    rw [Int.natAbs_neg, Int.natAbs_natCast]
  have hrem_abs : ((ur.natAbs % um.natAbs : ℕ) : ℤ).natAbs = ur.natAbs % um.natAbs := Int.natAbs_natCast _
  have hrem_neg_abs : (-((ur.natAbs % um.natAbs : ℕ) : ℤ)).natAbs = ur.natAbs % um.natAbs := by
    rw [Int.natAbs_neg, Int.natAbs_natCast]
  have hdm_comm : ur.natAbs = ur.natAbs / um.natAbs * um.natAbs + ur.natAbs % um.natAbs := by
    rw [Nat.mul_comm]; exact hdm.symm
  have hdm_int : (um.natAbs : ℤ) * ((ur.natAbs / um.natAbs : ℕ) : ℤ) + ((ur.natAbs % um.natAbs : ℕ) : ℤ) =
      (ur.natAbs : ℤ) := by
    exact_mod_cast hdm
  by_cases hu : 0 ≤ ur <;> by_cases hv : 0 ≤ um
  · rw [ite_eq_right (by omega)]
    have h1 : (ur.natAbs : ℤ) = ur := Int.natAbs_of_nonneg hu
    have h2 : (um.natAbs : ℤ) = um := Int.natAbs_of_nonneg hv
    have hsub : ur - ((ur.natAbs / um.natAbs : ℕ) : ℤ) * um = ((ur.natAbs % um.natAbs : ℕ) : ℤ) := by
      have h3 := hdm_int; rw [h1, h2, mul_comm] at h3; linarith
    rw [hsub, hqa_abs, hrem_abs]; exact ⟨rfl, rfl, hdm_comm, hrem_lt⟩
  · rw [ite_eq_left (Or.inr ⟨hu, by omega⟩)]
    have h1 : (ur.natAbs : ℤ) = ur := Int.natAbs_of_nonneg hu
    have h2 : (um.natAbs : ℤ) = -um := by omega
    have hsub : ur - -((ur.natAbs / um.natAbs : ℕ) : ℤ) * um = ((ur.natAbs % um.natAbs : ℕ) : ℤ) := by
      have h3 := hdm_int; rw [h1, h2] at h3; linarith
    rw [hsub, hneg_abs, hrem_abs]; exact ⟨rfl, rfl, hdm_comm, hrem_lt⟩
  · rw [ite_eq_left (Or.inl ⟨by omega, hv⟩)]
    have h1 : (ur.natAbs : ℤ) = -ur := by omega
    have h2 : (um.natAbs : ℤ) = um := Int.natAbs_of_nonneg hv
    have hsub : ur - -((ur.natAbs / um.natAbs : ℕ) : ℤ) * um = -((ur.natAbs % um.natAbs : ℕ) : ℤ) := by
      have h3 := hdm_int; rw [h1, h2, mul_comm] at h3; linarith
    rw [hsub, hneg_abs, hrem_neg_abs]; exact ⟨rfl, rfl, hdm_comm, hrem_lt⟩
  · rw [ite_eq_right (by omega)]
    have h1 : (ur.natAbs : ℤ) = -ur := by omega
    have h2 : (um.natAbs : ℤ) = -um := by omega
    have hsub : ur - ((ur.natAbs / um.natAbs : ℕ) : ℤ) * um = -((ur.natAbs % um.natAbs : ℕ) : ℤ) := by
      have h3 := hdm_int; rw [h1, h2] at h3; linarith
    rw [hsub, hqa_abs, hrem_neg_abs]; exact ⟨rfl, rfl, hdm_comm, hrem_lt⟩

/-- Strict-descent measure for adjacent-pair Primal Euclid on `(um, ur)`. -/
def euclidMeasure (um ur : ℤ) : ℕ :=
  if ur = 0 then 0
  else if um = 0 then 1
  else 2 * (Nat.log 2 um.natAbs + Nat.log 2 ur.natAbs + 2) + (if ur.natAbs < um.natAbs then 1 else 0)

theorem euclidMeasure_le {um ur : ℤ} {Bu : ℕ}
    (hum : um.natAbs < 2 ^ Bu) (hur : ur.natAbs < 2 ^ Bu) :
    euclidMeasure um ur ≤ 4 * Bu + 5 := by
  unfold euclidMeasure
  have hlog : ∀ x : ℕ, x < 2 ^ Bu → Nat.log 2 x ≤ Bu := fun x hx => by
    rcases eq_or_ne x 0 with rfl | hne
    · rw [Nat.log_zero_right]; exact Nat.zero_le _
    · exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) hne).mpr hx)
  have hlu := hlog um.natAbs hum
  have hlr := hlog ur.natAbs hur
  split_ifs <;> omega

theorem euclidMeasure_div_lt {um ur : ℤ} (hum : um ≠ 0) (hur : ur ≠ 0)
    (hle : um.natAbs ≤ ur.natAbs) :
    euclidMeasure um (ur - truncQ ur um * um) < euclidMeasure um ur := by
  have hspec := truncQ_spec hum hle
  set rem := ur - truncQ ur um * um
  have hlt2 : 2 * rem.natAbs < ur.natAbs := hspec.2.2.2
  have hnotlt : ¬ ur.natAbs < um.natAbs := by omega
  by_cases hrem0 : rem = 0
  · simp only [euclidMeasure, ite_eq_left hrem0, ite_eq_right hur, ite_eq_right hum, ite_eq_right hnotlt]; omega
  · simp only [euclidMeasure, ite_eq_right hrem0, ite_eq_right hur, ite_eq_right hum, ite_eq_right hnotlt]
    have hrem_pos : 0 < rem.natAbs := Int.natAbs_pos.mpr hrem0
    have hlog_lt : Nat.log 2 rem.natAbs + 1 ≤ Nat.log 2 ur.natAbs := by
      rw [Nat.le_log_iff_pow_le (by decide) (by omega)]
      have h1 : 2 ^ Nat.log 2 rem.natAbs ≤ rem.natAbs := Nat.pow_log_le_self 2 (by omega)
      rw [pow_succ]; omega
    split_ifs <;> omega

theorem euclidMeasure_swap_lt {um ur : ℤ} (hur : ur ≠ 0)
    (hcond : um = 0 ∨ ur.natAbs < um.natAbs) :
    euclidMeasure ur um < euclidMeasure um ur := by
  rcases hcond with rfl | hlt
  · unfold euclidMeasure
    rw [ite_eq_left rfl, ite_eq_right hur, ite_eq_left rfl]
    omega
  · have hum : um ≠ 0 := fun h => by subst h; simp only [Int.natAbs_zero] at hlt; omega
    have hnotlt : ¬ um.natAbs < ur.natAbs := by omega
    simp only [euclidMeasure, ite_eq_right hur, ite_eq_right hum, ite_eq_left hlt, ite_eq_right hnotlt]
    omega

-- =====================================================================
-- 2. Row-Entry Growth Bounds & Primal Conservation Law
-- =====================================================================

/-- Per-row `L_∞` entry bound `rowMax B r = max_c |B r c|`. -/
def rowMax {n : ℕ} (B : IntMat n) (r : Fin n) : ℕ :=
  Finset.univ.sup fun c : Fin n => (B r c).natAbs

/-- Maximum entry across block `[a, a + k)` of row-basis `B`. -/
def blockMax {n : ℕ} (B : IntMat n) (a k : ℕ) (hak : a + k ≤ n) : ℕ :=
  Finset.univ.sup fun r : Fin k => rowMax B ⟨a + r.val, by omega⟩

/-- Maximum coefficient magnitude across `u : Fin k → ℤ`. -/
def uMax {k : ℕ} (u : Fin k → ℤ) : ℕ :=
  Finset.univ.sup fun r : Fin k => (u r).natAbs

/-- Exact Primal Euclid conservation energy: `Φ(B, u) = ∑_{r < k} |u r| * rowMax B (a + r)`. -/
def primalPhi {n : ℕ} (B : IntMat n) (a k : ℕ) (hak : a + k ≤ n) (u : Fin k → ℤ) : ℕ :=
  ∑ r : Fin k, (u r).natAbs * rowMax B ⟨a + r.val, by omega⟩

theorem natAbs_le_rowMax {n : ℕ} (B : IntMat n) (r c : Fin n) :
    (B r c).natAbs ≤ rowMax B r :=
  Finset.le_sup (f := fun c : Fin n => (B r c).natAbs) (Finset.mem_univ c)

theorem rowMax_le_blockMax {n : ℕ} (B : IntMat n) {a k : ℕ} (hak : a + k ≤ n) (r : Fin k) :
    rowMax B ⟨a + r.val, by omega⟩ ≤ blockMax B a k hak :=
  Finset.le_sup (f := fun r : Fin k => rowMax B ⟨a + r.val, by omega⟩) (Finset.mem_univ r)

theorem natAbs_le_uMax {k : ℕ} (u : Fin k → ℤ) (r : Fin k) :
    (u r).natAbs ≤ uMax u :=
  Finset.le_sup (f := fun r : Fin k => (u r).natAbs) (Finset.mem_univ r)

theorem primalPhi_le_mul {n a k : ℕ} (hak : a + k ≤ n) (B : IntMat n) (u : Fin k → ℤ) :
    primalPhi B a k hak u ≤ k * uMax u * blockMax B a k hak := by
  unfold primalPhi
  calc ∑ r : Fin k, (u r).natAbs * rowMax B ⟨a + r.val, by omega⟩
      ≤ ∑ _r : Fin k, uMax u * blockMax B a k hak :=
        Finset.sum_le_sum fun r _ => Nat.mul_le_mul (natAbs_le_uMax u r) (rowMax_le_blockMax B hak r)
    _ = k * (uMax u * blockMax B a k hak) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = k * uMax u * blockMax B a k hak := by ring

theorem rowMax_elemSwap_mul {n a k : ℕ} (hak : a + k ≤ n) (B : IntMat n) (r₁ r₂ r : Fin k) :
    rowMax (embedBlock a k hak (elemSwap r₁ r₂) * B) ⟨a + r.val, by omega⟩ =
      rowMax B ⟨a + (Equiv.swap r₁ r₂ r).val, by omega⟩ := by
  unfold rowMax
  refine Finset.sup_congr rfl fun c _ => ?_
  rw [embedBlock_mul_row_in]
  have hsum : ∑ s : Fin k, elemSwap r₁ r₂ r s * B ⟨a + s.val, by omega⟩ c =
      B ⟨a + (Equiv.swap r₁ r₂ r).val, by omega⟩ c := by
    simp only [elemSwap, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    rw [Finset.sum_eq_single (Equiv.swap r₁ r₂ r)]
    · rw [ite_eq_left rfl, one_mul]
    · intro s _ hne; rw [ite_eq_right (Ne.symm hne), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]

theorem rowMax_elemNegRow_mul {n a k : ℕ} (hak : a + k ≤ n) (B : IntMat n) (r₀ r : Fin k) :
    rowMax (embedBlock a k hak (elemNegRow r₀) * B) ⟨a + r.val, by omega⟩ =
      rowMax B ⟨a + r.val, by omega⟩ := by
  unfold rowMax
  refine Finset.sup_congr rfl fun c _ => ?_
  rw [embedBlock_mul_row_in]
  have hvec := elemNegRow_mulVec r₀ (fun s => B ⟨a + s.val, by omega⟩ c) r
  simp only [Matrix.mulVec, dotProduct] at hvec
  rw [hvec]
  split_ifs with h
  · subst h; exact Int.natAbs_neg _
  · rfl

theorem rowMax_elemAddMul_mul_ne {n a k : ℕ} (hak : a + k ≤ n) (B : IntMat n)
    {dst src r : Fin k} (hne : dst ≠ src) (hr : r ≠ dst) (q : ℤ) :
    rowMax (embedBlock a k hak (elemAddMul dst src q) * B) ⟨a + r.val, by omega⟩ =
      rowMax B ⟨a + r.val, by omega⟩ := by
  unfold rowMax
  refine Finset.sup_congr rfl fun c _ => ?_
  rw [embedBlock_mul_row_in]
  have hvec := elemAddMul_mulVec hne q (fun s => B ⟨a + s.val, by omega⟩ c) r
  simp only [Matrix.mulVec, dotProduct, ite_eq_right hr] at hvec
  rw [hvec]

theorem rowMax_elemAddMul_mul_eq {n a k : ℕ} (hak : a + k ≤ n) (B : IntMat n)
    {dst src : Fin k} (hne : dst ≠ src) (q : ℤ) :
    rowMax (embedBlock a k hak (elemAddMul dst src q) * B) ⟨a + dst.val, by omega⟩ ≤
      rowMax B ⟨a + dst.val, by omega⟩ + q.natAbs * rowMax B ⟨a + src.val, by omega⟩ := by
  refine Finset.sup_le fun c _ => ?_
  rw [embedBlock_mul_row_in]
  have hvec := elemAddMul_mulVec hne q (fun s => B ⟨a + s.val, by omega⟩ c) dst
  rw [ite_eq_left rfl] at hvec
  simp only [Matrix.mulVec, dotProduct] at hvec
  rw [hvec]
  have h1 := Int.natAbs_add_le (B ⟨a + dst.val, by omega⟩ c) (q * B ⟨a + src.val, by omega⟩ c)
  have h2 := Int.natAbs_mul q (B ⟨a + src.val, by omega⟩ c)
  have h3 := natAbs_le_rowMax B ⟨a + dst.val, by omega⟩ c
  have h4 := natAbs_le_rowMax B ⟨a + src.val, by omega⟩ c
  have h5 := Nat.mul_le_mul_left q.natAbs h4
  omega

/-- Exact conservation of `primalPhi` across a row-swap step. -/
theorem primalPhi_elemSwap {n a k : ℕ} (hak : a + k ≤ n) (B : IntMat n) (u : Fin k → ℤ)
    (r₁ r₂ : Fin k) :
    primalPhi (embedBlock a k hak (elemSwap r₁ r₂) * B) a k hak (elemSwap r₁ r₂ *ᵥ u) =
      primalPhi B a k hak u := by
  unfold primalPhi
  refine Fintype.sum_equiv (Equiv.swap r₁ r₂) _ _ fun r => ?_
  rw [elemSwap_mulVec, rowMax_elemSwap_mul]

/-- Exact conservation of `primalPhi` across a Primal Euclid truncating division step:
`u' := elemAddMul src dst (-q) *ᵥ u` and `B' := embedBlock (elemAddMul dst src q) * B`
satisfy `primalPhi B' a k hak u' ≤ primalPhi B a k hak u` AND every intermediate product/sum is `≤ primalPhi`. -/
theorem primalPhi_elemAddMul_le {n a k : ℕ} (hak : a + k ≤ n) (B : IntMat n) (u : Fin k → ℤ)
    {dst src : Fin k} (hne : dst ≠ src) (hdst0 : u dst ≠ 0) (hle : (u dst).natAbs ≤ (u src).natAbs) :
    let q := truncQ (u src) (u dst)
    let u' := elemAddMul src dst (-q) *ᵥ u
    let B' := embedBlock a k hak (elemAddMul dst src q) * B
    primalPhi B' a k hak u' ≤ primalPhi B a k hak u ∧
    q.natAbs * rowMax B ⟨a + src.val, by omega⟩ ≤ primalPhi B a k hak u ∧
    rowMax B ⟨a + dst.val, by omega⟩ + q.natAbs * rowMax B ⟨a + src.val, by omega⟩ ≤
      primalPhi B a k hak u := by
  intro q u' B'
  have htspec := truncQ_spec hdst0 hle
  have hrem_eq : u' src = u src - q * u dst := by
    dsimp only [u']
    rw [elemAddMul_mulVec hne.symm (-q) u src, ite_eq_left rfl]; ring
  have hdst_eq : u' dst = u dst := by
    dsimp only [u']
    rw [elemAddMul_mulVec hne.symm (-q) u dst, ite_eq_right hne]
  have hother_u : ∀ r : Fin k, r ≠ src → u' r = u r := fun r hr => by
    dsimp only [u']; rw [elemAddMul_mulVec hne.symm (-q) u r, ite_eq_right hr]
  have hrm_d := rowMax_elemAddMul_mul_eq hak B hne q
  have hrm_s := rowMax_elemAddMul_mul_ne hak B hne hne.symm q
  have hpair : (u' dst).natAbs * rowMax B' ⟨a + dst.val, by omega⟩ +
      (u' src).natAbs * rowMax B' ⟨a + src.val, by omega⟩ ≤
      (u dst).natAbs * rowMax B ⟨a + dst.val, by omega⟩ +
      (u src).natAbs * rowMax B ⟨a + src.val, by omega⟩ := by
    dsimp only [B']
    rw [hdst_eq, hrm_s, hrem_eq]
    have h1 := Nat.mul_le_mul_left (u dst).natAbs hrm_d
    have h2 : (u dst).natAbs * (rowMax B ⟨a + dst.val, by omega⟩ + q.natAbs * rowMax B ⟨a + src.val, by omega⟩) +
        (u src - q * u dst).natAbs * rowMax B ⟨a + src.val, by omega⟩ =
        (u dst).natAbs * rowMax B ⟨a + dst.val, by omega⟩ +
        (q.natAbs * (u dst).natAbs + (u src - q * u dst).natAbs) * rowMax B ⟨a + src.val, by omega⟩ := by ring
    rw [← htspec.2.2.1] at h2
    omega
  have hphi_le : primalPhi B' a k hak u' ≤ primalPhi B a k hak u := by
    have hmem_s : src ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ src
    have hmem_d : dst ∈ (Finset.univ : Finset (Fin k)).erase src :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ dst⟩
    have hL : primalPhi B' a k hak u' =
        (u' src).natAbs * rowMax B' ⟨a + src.val, by omega⟩ +
        ((u' dst).natAbs * rowMax B' ⟨a + dst.val, by omega⟩ +
          ∑ r ∈ ((Finset.univ : Finset (Fin k)).erase src).erase dst,
            (u' r).natAbs * rowMax B' ⟨a + r.val, by omega⟩) := by
      unfold primalPhi
      rw [← Finset.add_sum_erase _ _ hmem_s, ← Finset.add_sum_erase _ _ hmem_d]
    have hR : primalPhi B a k hak u =
        (u src).natAbs * rowMax B ⟨a + src.val, by omega⟩ +
        ((u dst).natAbs * rowMax B ⟨a + dst.val, by omega⟩ +
          ∑ r ∈ ((Finset.univ : Finset (Fin k)).erase src).erase dst,
            (u r).natAbs * rowMax B ⟨a + r.val, by omega⟩) := by
      unfold primalPhi
      rw [← Finset.add_sum_erase _ _ hmem_s, ← Finset.add_sum_erase _ _ hmem_d]
    have hrest : ∑ r ∈ ((Finset.univ : Finset (Fin k)).erase src).erase dst,
          (u r).natAbs * rowMax B ⟨a + r.val, by omega⟩ =
        ∑ r ∈ ((Finset.univ : Finset (Fin k)).erase src).erase dst,
          (u' r).natAbs * rowMax B' ⟨a + r.val, by omega⟩ := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrd : r ≠ dst := (Finset.mem_erase.mp hr).1
      have hrs : r ≠ src := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      rw [hother_u r hrs, rowMax_elemAddMul_mul_ne hak B hne hrd q]
    rw [hL, hR, hrest]
    omega
  have hdst_pos : 1 ≤ (u dst).natAbs := Int.natAbs_pos.mpr hdst0
  have hsum_pair_le : (u dst).natAbs * rowMax B ⟨a + dst.val, by omega⟩ +
      (u src).natAbs * rowMax B ⟨a + src.val, by omega⟩ ≤ primalPhi B a k hak u := by
    unfold primalPhi
    have hmem_s : src ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ src
    have hmem_d : dst ∈ (Finset.univ : Finset (Fin k)).erase src :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ dst⟩
    rw [← Finset.add_sum_erase _ _ hmem_s, ← Finset.add_sum_erase _ _ hmem_d]
    omega
  have hprod_le : q.natAbs * rowMax B ⟨a + src.val, by omega⟩ ≤
      (u src).natAbs * rowMax B ⟨a + src.val, by omega⟩ := by
    have hq_le : q.natAbs ≤ (u src).natAbs := by
      have h1 : q.natAbs * 1 ≤ q.natAbs * (u dst).natAbs := Nat.mul_le_mul_left _ hdst_pos
      have h2 := htspec.2.2.1
      dsimp only [q] at h1 ⊢
      omega
    exact Nat.mul_le_mul_right _ hq_le
  have hadd_le : rowMax B ⟨a + dst.val, by omega⟩ + q.natAbs * rowMax B ⟨a + src.val, by omega⟩ ≤
      (u dst).natAbs * rowMax B ⟨a + dst.val, by omega⟩ + (u src).natAbs * rowMax B ⟨a + src.val, by omega⟩ := by
    have h1 : rowMax B ⟨a + dst.val, by omega⟩ ≤ (u dst).natAbs * rowMax B ⟨a + dst.val, by omega⟩ :=
      Nat.le_mul_of_pos_left _ hdst_pos
    omega
  exact ⟨hphi_le, hprod_le.trans (by omega), hadd_le.trans hsum_pair_le⟩

-- =====================================================================
-- 3. Stepwise Primal Euclid Existence
-- =====================================================================

/-- Pairwise elimination helper for Primal Euclid: zeroes out `u r` using `u (r - 1)`. -/
private theorem primal_pair_elim {n a k Phi0 : ℕ} (hak : a + k ≤ n) (B : IntMat n) (z : Fin k → ℤ)
    (r : Fin k) (hr : 1 ≤ r.val) :
    ∀ (fuel : ℕ) (W : IntMat k) (u : Fin k → ℤ),
      euclidMeasure (u ⟨r.val - 1, by omega⟩) (u r) ≤ fuel →
      |W.det| = 1 → Wᵀ *ᵥ u = z →
      primalPhi (embedBlock a k hak W * B) a k hak u ≤ Phi0 →
      blockMax (embedBlock a k hak W * B) a k hak ≤ Phi0 →
      ∃ (W' : IntMat k) (u' : Fin k → ℤ),
        |W'.det| = 1 ∧ W'ᵀ *ᵥ u' = z ∧ u' r = 0 ∧
        (∀ t : Fin k, r.val < t.val → u' t = u t) ∧
        primalPhi (embedBlock a k hak W' * B) a k hak u' ≤ Phi0 ∧
        blockMax (embedBlock a k hak W' * B) a k hak ≤ Phi0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro W u hmeas hW hWt hphi hbm
    have hur0 : u r = 0 := by
      by_contra hne
      unfold euclidMeasure at hmeas; rw [ite_eq_right hne] at hmeas; split_ifs at hmeas <;> omega
    exact ⟨W, u, hW, hWt, hur0, fun _ _ => rfl, hphi, hbm⟩
  | succ fuel' ih =>
    intro W u hmeas hW hWt hphi hbm
    let rm : Fin k := ⟨r.val - 1, by omega⟩
    have hne : rm ≠ r := fun h => by have := congrArg Fin.val h; dsimp only [rm] at this; omega
    by_cases hur0 : u r = 0
    · exact ⟨W, u, hW, hWt, hur0, fun _ _ => rfl, hphi, hbm⟩
    · by_cases hsw : u rm = 0 ∨ (u r).natAbs < (u rm).natAbs
      · let W1 := elemSwap rm r * W
        let u1 := elemSwap rm r *ᵥ u
        have hW1 : |W1.det| = 1 := by
          dsimp only [W1]; rw [Matrix.det_mul, abs_mul, elemSwap_abs_det, hW, one_mul]
        have hWt1 : W1ᵀ *ᵥ u1 = z := by
          dsimp only [W1, u1]
          rw [Matrix.transpose_mul, elemSwap_transpose, Matrix.mulVec_mulVec,
              Matrix.mul_assoc Wᵀ, elemSwap_mul_self, Matrix.mul_one, hWt]
        have hB1 : embedBlock a k hak W1 * B =
            embedBlock a k hak (elemSwap rm r) * (embedBlock a k hak W * B) := by
          dsimp only [W1]; rw [embedBlock_mul, Matrix.mul_assoc]
        have hphi1 : primalPhi (embedBlock a k hak W1 * B) a k hak u1 ≤ Phi0 := by
          rw [hB1, primalPhi_elemSwap]; exact hphi
        have hbm1 : blockMax (embedBlock a k hak W1 * B) a k hak ≤ Phi0 := by
          rw [hB1]; refine Finset.sup_le fun t _ => ?_
          rw [rowMax_elemSwap_mul]
          exact (rowMax_le_blockMax _ hak _).trans hbm
        have hmeas1 : euclidMeasure (u1 rm) (u1 r) ≤ fuel' := by
          have h1 : u1 rm = u r := by dsimp only [u1]; rw [elemSwap_mulVec, Equiv.swap_apply_left]
          have h2 : u1 r = u rm := by dsimp only [u1]; rw [elemSwap_mulVec, Equiv.swap_apply_right]
          rw [h1, h2]
          have hlt := euclidMeasure_swap_lt hur0 hsw
          dsimp only [rm] at hlt ⊢
          omega
        obtain ⟨W', u', hW', hWt', hu'r, hu'gt, hphi', hbm'⟩ :=
          ih W1 u1 hmeas1 hW1 hWt1 hphi1 hbm1
        refine ⟨W', u', hW', hWt', hu'r, fun t ht => (hu'gt t ht).trans ?_, hphi', hbm'⟩
        have hne1 : t ≠ rm := fun h => by subst h; dsimp only [rm] at ht; omega
        have hne2 : t ≠ r := fun h => by subst h; omega
        dsimp only [u1]; rw [elemSwap_mulVec, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · have hum0 : u rm ≠ 0 := fun h => hsw (Or.inl h)
        have hle : (u rm).natAbs ≤ (u r).natAbs := by
          have : ¬(u r).natAbs < (u rm).natAbs := fun h => hsw (Or.inr h)
          omega
        let q := truncQ (u r) (u rm)
        let W1 := elemAddMul rm r q * W
        let u1 := elemAddMul r rm (-q) *ᵥ u
        have hW1 : |W1.det| = 1 := by
          dsimp only [W1]; rw [Matrix.det_mul, abs_mul, elemAddMul_abs_det hne q, hW, one_mul]
        have hWt1 : W1ᵀ *ᵥ u1 = z := by
          dsimp only [W1, u1]
          rw [Matrix.transpose_mul, Matrix.mulVec_mulVec,
              Matrix.mul_assoc Wᵀ, elemAddMul_transpose_mul_inv hne q, Matrix.mul_one, hWt]
        have hB1 : embedBlock a k hak W1 * B =
            embedBlock a k hak (elemAddMul rm r q) * (embedBlock a k hak W * B) := by
          dsimp only [W1]; rw [embedBlock_mul, Matrix.mul_assoc]
        have hstep := primalPhi_elemAddMul_le hak (embedBlock a k hak W * B) u hne hum0 hle
        have hphi1 : primalPhi (embedBlock a k hak W1 * B) a k hak u1 ≤ Phi0 := by
          rw [hB1]; exact hstep.1.trans hphi
        have hbm1 : blockMax (embedBlock a k hak W1 * B) a k hak ≤ Phi0 := by
          rw [hB1]; refine Finset.sup_le fun t _ => ?_
          by_cases htd : t = rm
          · subst htd
            exact (rowMax_elemAddMul_mul_eq hak _ hne q).trans (hstep.2.2.trans hphi)
          · rw [rowMax_elemAddMul_mul_ne hak _ hne htd q]
            exact (rowMax_le_blockMax _ hak t).trans hbm
        have hmeas1 : euclidMeasure (u1 rm) (u1 r) ≤ fuel' := by
          have h1 : u1 rm = u rm := by
            dsimp only [u1]; rw [elemAddMul_mulVec hne.symm (-q) u rm, ite_eq_right hne]
          have h2 : u1 r = u r - q * u rm := by
            dsimp only [u1]; rw [elemAddMul_mulVec hne.symm (-q) u r, ite_eq_left rfl]; ring
          rw [h1, h2]
          have hlt := euclidMeasure_div_lt hum0 hur0 hle
          dsimp only [rm, q] at hlt ⊢
          omega
        obtain ⟨W', u', hW', hWt', hu'r, hu'gt, hphi', hbm'⟩ :=
          ih W1 u1 hmeas1 hW1 hWt1 hphi1 hbm1
        refine ⟨W', u', hW', hWt', hu'r, fun t ht => (hu'gt t ht).trans ?_, hphi', hbm'⟩
        have hne_r : t ≠ r := fun h => by subst h; omega
        dsimp only [u1]; rw [elemAddMul_mulVec hne.symm (-q) u t, ite_eq_right hne_r]

/-- **Pure-Math Existence of Stepwise Primal Euclid Witness (`W ∈ GL_k(ℤ)`):**
For ANY `a + k ≤ n`, `1 ≤ k`, `B : IntMat n`, and nonzero `z : Fin k → ℤ`, stepwise extended-GCD
reduction constructs `W ∈ GL_k(ℤ)` satisfying all conclusions of `primal_euclid_of_witness` AND
bounding every row of `B'` in `[a, a + k)` by `max (primalPhi B a k hak z) (blockMax B a k hak)`. -/
theorem primal_euclid_exists {n a k : ℕ} (hak : a + k ≤ n) (hk : 1 ≤ k)
    (B : IntMat n) (z : Fin k → ℤ) (_hz : z ≠ 0) :
    ∃ W : IntMat k,
      |W.det| = 1 ∧
      Wᵀ *ᵥ (fun r : Fin k => if r.val = 0 then (vecGcd z : ℤ) else 0) = z ∧
      blockMax (embedBlock a k hak W * B) a k hak ≤
        max (primalPhi B a k hak z) (blockMax B a k hak) := by
  let Phi0 : ℕ := max (primalPhi B a k hak z) (blockMax B a k hak)
  have hsweep : ∀ d : ℕ, d ≤ k - 1 →
      ∃ (W : IntMat k) (u : Fin k → ℤ),
        |W.det| = 1 ∧ Wᵀ *ᵥ u = z ∧
        (∀ t : Fin k, k - d ≤ t.val → u t = 0) ∧
        primalPhi (embedBlock a k hak W * B) a k hak u ≤ Phi0 ∧
        blockMax (embedBlock a k hak W * B) a k hak ≤ Phi0 := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨1, z, by rw [Matrix.det_one]; norm_num, by rw [Matrix.transpose_one, Matrix.one_mulVec],
        fun t ht => by omega, ?_, ?_⟩
      · rw [embedBlock_one, Matrix.one_mul]; exact le_max_left _ _
      · rw [embedBlock_one, Matrix.one_mul]; exact le_max_right _ _
    | succ d' ih =>
      intro hd
      obtain ⟨W, u, hW, hWt, hzero, hphi, hbm⟩ := ih (by omega)
      let r : Fin k := ⟨k - d' - 1, by omega⟩
      obtain ⟨W', u', hW', hWt', hu'r, hu'gt, hphi', hbm'⟩ :=
        primal_pair_elim hak B z r (by dsimp only [r]; omega)
          (euclidMeasure (u ⟨r.val - 1, by omega⟩) (u r)) W u le_rfl hW hWt hphi hbm
      refine ⟨W', u', hW', hWt', fun t ht => ?_, hphi', hbm'⟩
      by_cases htr : t.val = k - (d' + 1)
      · have : t = r := Fin.ext (by dsimp only [r]; omega)
        rw [this]; exact hu'r
      · rw [hu'gt t (by dsimp only [r]; omega)]
        exact hzero t (by omega)
  obtain ⟨W, u, hW, hWt, hzero, _, hbm⟩ := hsweep (k - 1) le_rfl
  have hzero1 : ∀ t : Fin k, 1 ≤ t.val → u t = 0 := fun t ht => hzero t (by omega)
  have hu0_abs : (u ⟨0, hk⟩).natAbs = vecGcd z := by
    rw [← hWt, vecGcd_transpose_mulVec_unimodular hW]
    exact (vecGcd_single ⟨0, hk⟩ u (fun t ht => hzero1 t (by
      have : t.val ≠ 0 := fun hv => ht (Fin.ext hv); omega))).symm
  by_cases hneg : u ⟨0, hk⟩ < 0
  · let Wf := elemNegRow ⟨0, hk⟩ * W
    have hWf : |Wf.det| = 1 := by
      dsimp only [Wf]; rw [Matrix.det_mul, abs_mul, elemNegRow_abs_det, hW, one_mul]
    have hWft : Wfᵀ *ᵥ (fun r : Fin k => if r.val = 0 then (vecGcd z : ℤ) else 0) = z := by
      have hvec : elemNegRow ⟨0, hk⟩ *ᵥ (fun r : Fin k => if r.val = 0 then (vecGcd z : ℤ) else 0) = u := by
        funext t; rw [elemNegRow_mulVec]
        by_cases ht0 : t = ⟨0, hk⟩
        · subst ht0; rw [ite_eq_left rfl, ite_eq_left rfl]; omega
        · have hne0 : t.val ≠ 0 := fun hv => ht0 (Fin.ext hv)
          rw [ite_eq_right ht0, ite_eq_right hne0, hzero1 t (by omega)]
      dsimp only [Wf]
      rw [Matrix.transpose_mul, elemNegRow_transpose, ← Matrix.mulVec_mulVec, hvec, hWt]
    have hbmf : blockMax (embedBlock a k hak Wf * B) a k hak ≤ Phi0 := by
      have hBf : embedBlock a k hak Wf * B =
          embedBlock a k hak (elemNegRow ⟨0, hk⟩) * (embedBlock a k hak W * B) := by
        dsimp only [Wf]; rw [embedBlock_mul, Matrix.mul_assoc]
      rw [hBf]; refine Finset.sup_le fun t _ => ?_
      rw [rowMax_elemNegRow_mul]; exact (rowMax_le_blockMax _ hak t).trans hbm
    exact ⟨Wf, hWf, hWft, hbmf⟩
  · have hvec : (fun r : Fin k => if r.val = 0 then (vecGcd z : ℤ) else 0) = u := by
      funext t
      by_cases ht0 : t.val = 0
      · have ht : t = ⟨0, hk⟩ := Fin.ext ht0
        subst ht; rw [ite_eq_left rfl]; omega
      · rw [ite_eq_right ht0, hzero1 t (by omega)]
    rw [hvec]
    exact ⟨W, hW, hWt, hbm⟩

-- =====================================================================
-- 4. Dual Sorting-GCD Conservation Law, Norm Bounds & Existence
-- =====================================================================

/-- Exact bit-length potential: `∑ t, (if u t = 0 then 0 else Nat.log 2 (u t) + 1)`. -/
def bitPot {k : ℕ} (u : Fin k → ℕ) : ℕ :=
  ∑ t : Fin k, if u t = 0 then 0 else Nat.log 2 (u t) + 1

theorem bitlen_mod_lt {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) :
    (if a % b = 0 then 0 else Nat.log 2 (a % b) + 1) < Nat.log 2 a + 1 := by
  by_cases h0 : a % b = 0
  · rw [ite_eq_left h0]; omega
  · rw [ite_eq_right h0]
    have h2 := two_mul_mod_lt hb hab
    have hpow : 2 ^ Nat.log 2 (a % b) ≤ a % b := Nat.pow_log_le_self 2 h0
    have hlog : Nat.log 2 (a % b) + 1 ≤ Nat.log 2 a := by
      rw [Nat.le_log_iff_pow_le (by decide) (by omega), pow_succ]; omega
    omega

theorem bitPot_le_mul_bits {k Bu : ℕ} (u : Fin k → ℕ) (hu : ∀ t : Fin k, u t < 2 ^ Bu) :
    bitPot u ≤ k * Bu := by
  unfold bitPot
  calc ∑ t : Fin k, (if u t = 0 then 0 else Nat.log 2 (u t) + 1)
      ≤ ∑ _t : Fin k, Bu := by
        refine Finset.sum_le_sum fun t _ => ?_
        split_ifs with h0
        · exact Nat.zero_le Bu
        · have hlt : Nat.log 2 (u t) < Bu := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr (hu t)
          omega
    _ = k * Bu := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem bitPot_update_mod_lt {k : ℕ} (u : Fin k → ℕ) {i j : Fin k}
    (hj_pos : 0 < u j) (hle : u j ≤ u i) :
    bitPot (Function.update u i (u i % u j)) < bitPot u := by
  unfold bitPot
  have hmem : i ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ i
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hrest : ∑ t ∈ (Finset.univ : Finset (Fin k)).erase i,
        (if Function.update u i (u i % u j) t = 0 then 0 else Nat.log 2 (Function.update u i (u i % u j) t) + 1) =
      ∑ t ∈ (Finset.univ : Finset (Fin k)).erase i,
        (if u t = 0 then 0 else Nat.log 2 (u t) + 1) :=
    Finset.sum_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]
  rw [hrest, Function.update_self, ite_eq_right (show u i ≠ 0 by omega)]
  have hlt := bitlen_mod_lt hj_pos hle
  omega

/-- **6-Line Zero-Blowup Conservation Law (`sortingGcd_pair_inv`):**
If `∀ r ≠ t, M r * u t + M t * u r ≤ C` and `(i, j)` are the top two indices (`i ≠ j`,
`u i ≥ u j > 0`, `∀ t ∉ {i, j}, u t ≤ u j`), then replacing `(u i, M i)` with
`(u i % u j, M i + (u i / u j) * M j)` preserves `∀ r ≠ t, M' r * u' t + M' t * u' r ≤ C`! -/
theorem sortingGcd_pair_inv {k C : ℕ} {u M : Fin k → ℕ}
    (hinv : ∀ r t : Fin k, r ≠ t → M r * u t + M t * u r ≤ C)
    {i j : Fin k} (hij : i ≠ j) (hj_pos : 0 < u j) (hij_le : u j ≤ u i)
    (htop2 : ∀ t : Fin k, t ≠ i → t ≠ j → u t ≤ u j) :
    let q := u i / u j
    let u' := Function.update u i (u i % u j)
    let M' := Function.update M i (M i + q * M j)
    ∀ r t : Fin k, r ≠ t → M' r * u' t + M' t * u' r ≤ C := by
  intro q u' M' r t hrt
  have hdiv : q * u j + u i % u j = u i := by
    dsimp only [q]; rw [Nat.mul_comm]; exact Nat.div_add_mod (u i) (u j)
  have hpair_i : ∀ s : Fin k, s ≠ i → M' i * u' s + M' s * u' i ≤ C := by
    intro s hsi
    simp only [u', M', Function.update_self, Function.update_of_ne hsi]
    by_cases hsj : s = j
    · subst hsj
      have heq : (M i + q * M s) * u s + M s * (u i % u s) = M i * u s + M s * u i := by
        calc (M i + q * M s) * u s + M s * (u i % u s)
            = M i * u s + M s * (q * u s + u i % u s) := by ring
          _ = M i * u s + M s * u i := by rw [hdiv]
      rw [heq]; exact hinv i s hij
    · have hus : u s ≤ u j := htop2 s hsi hsj
      by_cases hMsj : M s ≤ M j
      · calc (M i + q * M j) * u s + M s * (u i % u j)
            ≤ (M i + q * M j) * u j + M j * (u i % u j) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hus) (Nat.mul_le_mul_right _ hMsj)
          _ = M i * u j + M j * (q * u j + u i % u j) := by ring
          _ = M i * u j + M j * u i := by rw [hdiv]
          _ ≤ C := hinv i j hij
      · have hMj_le : M j ≤ M s := by omega
        have hq_le : q * M j * u s ≤ q * M s * u j := by
          have h1 : M j * u s ≤ M s * u j := Nat.mul_le_mul hMj_le hus
          calc q * M j * u s = q * (M j * u s) := by ring
            _ ≤ q * (M s * u j) := Nat.mul_le_mul_left q h1
            _ = q * M s * u j := by ring
        have htot : (M i + q * M j) * u s + M s * (u i % u j) + q * M s * u j =
            M i * u s + M s * (q * u j + u i % u j) + q * M j * u s := by ring
        rw [hdiv] at htot
        have hbase := hinv i s (Ne.symm hsi)
        omega
  by_cases hri : r = i
  · subst hri; exact hpair_i t (Ne.symm hrt)
  · by_cases hti : t = i
    · subst hti; rw [Nat.add_comm]; exact hpair_i r hri
    · simp only [u', M', Function.update_of_ne hri, Function.update_of_ne hti]
      exact hinv r t hrt

/-- Immediate step bound from `sortingGcd_pair_inv`: `M i + q * M j ≤ C` (hence both `q * M j ≤ C`
and `M' i ≤ C`), bounding every intermediate product and sum linearly by `C * blockMax B`. -/
theorem sortingGcd_step_M_le {k C : ℕ} {u M : Fin k → ℕ}
    (hinv : ∀ r t : Fin k, r ≠ t → M r * u t + M t * u r ≤ C)
    {i j : Fin k} (hij : i ≠ j) (hj_pos : 0 < u j) (hij_le : u j ≤ u i)
    (htop2 : ∀ t : Fin k, t ≠ i → t ≠ j → u t ≤ u j) :
    M i + (u i / u j) * M j ≤ C := by
  have hpair := sortingGcd_pair_inv hinv hij hj_pos hij_le htop2 i j hij
  simp only [Function.update_self, Function.update_of_ne hij.symm] at hpair
  have h1 : (M i + (u i / u j) * M j) * 1 ≤ (M i + (u i / u j) * M j) * u j :=
    Nat.mul_le_mul_left _ hj_pos
  omega

/-- Deterministic top-2 index selector for `u : Fin k → ℕ` (`2 ≤ k`). -/
def findTop2 {k : ℕ} (hk : 2 ≤ k) (u : Fin k → ℕ) : Fin k × Fin k :=
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let init : Fin k × Fin k := if u i1 ≤ u i0 then (i0, i1) else (i1, i0)
  (List.finRange k).foldl (fun (p : Fin k × Fin k) (t : Fin k) =>
    if t = p.1 ∨ t = p.2 then p
    else if u p.1 < u t then (t, p.1)
    else if u p.2 < u t then (p.1, t)
    else p) init

theorem findTop2_spec {k : ℕ} (hk : 2 ≤ k) (u : Fin k → ℕ) :
    let (i, j) := findTop2 hk u
    i ≠ j ∧ u j ≤ u i ∧ (∀ t : Fin k, t ≠ i → t ≠ j → u t ≤ u j) := by
  let step : Fin k × Fin k → Fin k → Fin k × Fin k := fun p t =>
    if t = p.1 ∨ t = p.2 then p
    else if u p.1 < u t then (t, p.1)
    else if u p.2 < u t then (p.1, t)
    else p
  let inv (seen : List (Fin k)) (p : Fin k × Fin k) : Prop :=
    p.1 ≠ p.2 ∧ u p.2 ≤ u p.1 ∧ ∀ t ∈ seen, t ≠ p.1 → t ≠ p.2 → u t ≤ u p.2
  have hfold : ∀ (xs seen : List (Fin k)) (p : Fin k × Fin k),
      inv seen p → inv (seen ++ xs) (xs.foldl step p) := by
    intro xs
    induction xs with
    | nil => intro seen p hp; rw [List.append_nil]; exact hp
    | cons a rest ih =>
      intro seen p ⟨hne, hle, hseen⟩
      have hstep : inv (seen ++ [a]) (step p a) := by
        dsimp only [step]
        split_ifs with h1 h2 h3
        · refine ⟨hne, hle, fun t ht ht1 ht2 => ?_⟩
          rcases List.mem_append.mp ht with hs' | ha'
          · exact hseen t hs' ht1 ht2
          · rw [List.mem_singleton] at ha'; subst ha'; rcases h1 with rfl | rfl <;> contradiction
        · refine ⟨fun h => h1 (Or.inl h), le_of_lt h2, fun t ht ht1 ht2 => ?_⟩
          rcases List.mem_append.mp ht with hs' | ha'
          · by_cases htp2 : t = p.2
            · subst htp2; exact hle
            · exact (hseen t hs' ht2 htp2).trans hle
          · rw [List.mem_singleton] at ha'; subst ha'; contradiction
        · refine ⟨fun h => h1 (Or.inl h.symm), by dsimp only []; omega, fun t ht ht1 ht2 => ?_⟩
          rcases List.mem_append.mp ht with hs' | ha'
          · by_cases htp2 : t = p.2
            · subst htp2; dsimp only []; omega
            · exact (hseen t hs' ht1 htp2).trans (le_of_lt h3)
          · rw [List.mem_singleton] at ha'; subst ha'; contradiction
        · refine ⟨hne, hle, fun t ht ht1 ht2 => ?_⟩
          rcases List.mem_append.mp ht with hs' | ha'
          · exact hseen t hs' ht1 ht2
          · rw [List.mem_singleton] at ha'; subst ha'; omega
      have hres := ih (seen ++ [a]) (step p a) hstep
      simpa only [List.foldl_cons, List.append_assoc, List.singleton_append] using hres
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let init : Fin k × Fin k := if u i1 ≤ u i0 then (i0, i1) else (i1, i0)
  have hinit : inv [] init := by
    dsimp only [init, inv]
    split_ifs with h
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp only [i0, i1] at this; omega, h,
        fun _ ht => absurd ht List.not_mem_nil⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp only [i0, i1] at this; omega, by dsimp only []; omega,
        fun _ ht => absurd ht List.not_mem_nil⟩
  have hfin := hfold (List.finRange k) [] init hinit
  simpa only [findTop2, inv, step, init, i0, i1, List.nil_append, List.mem_finRange, true_implies] using hfin

/-- `L_∞` entry bound from an `L_1` row-norm bound on `W`. -/
theorem rowMax_le_of_l1_bound {n a k C : ℕ} (hak : a + k ≤ n) (B : IntMat n) (W : IntMat k)
    (r : Fin k) (hl1 : ∑ t : Fin k, (W r t).natAbs ≤ C) :
    rowMax (embedBlock a k hak W * B) ⟨a + r.val, by omega⟩ ≤ C * blockMax B a k hak := by
  refine Finset.sup_le fun c _ => ?_
  rw [embedBlock_mul_row_in]
  have htri : (∑ t : Fin k, W r t * B ⟨a + t.val, by omega⟩ c).natAbs ≤
      ∑ t : Fin k, (W r t * B ⟨a + t.val, by omega⟩ c).natAbs := by
    have h1 : (|(∑ t : Fin k, W r t * B ⟨a + t.val, by omega⟩ c)| : ℤ) ≤
        ∑ t : Fin k, |W r t * B ⟨a + t.val, by omega⟩ c| := Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ t : Fin k, |W r t * B ⟨a + t.val, by omega⟩ c| =
        ((∑ t : Fin k, (W r t * B ⟨a + t.val, by omega⟩ c).natAbs : ℕ) : ℤ) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun t _ => (Int.natCast_natAbs _).symm
    rw [← Int.natCast_natAbs, h2] at h1
    exact_mod_cast h1
  calc (∑ t : Fin k, W r t * B ⟨a + t.val, by omega⟩ c).natAbs
      ≤ ∑ t : Fin k, (W r t).natAbs * (B ⟨a + t.val, by omega⟩ c).natAbs :=
        htri.trans (Finset.sum_le_sum fun t _ => by rw [Int.natAbs_mul])
    _ ≤ ∑ t : Fin k, (W r t).natAbs * blockMax B a k hak :=
        Finset.sum_le_sum fun t _ => Nat.mul_le_mul_left _
          ((natAbs_le_rowMax B _ c).trans (rowMax_le_blockMax B hak t))
    _ = (∑ t : Fin k, (W r t).natAbs) * blockMax B a k hak := (Finset.sum_mul _ _ _).symm
    _ ≤ C * blockMax B a k hak := Nat.mul_le_mul_right _ hl1

/-- Euclidean squared-norm bound from an `L_1` row-norm bound on `W`:
`‖rowVec (embedBlock W * B) (a + r)‖² ≤ C² * R` whenever `∀ t, ‖rowVec B (a + t)‖² ≤ R`. -/
theorem rowVec_norm_sq_le_of_l1_bound {n a k C : ℕ} (hak : a + k ≤ n) (B : IntMat n) (W : IntMat k)
    (r : Fin k) (hl1 : ∑ t : Fin k, (W r t).natAbs ≤ C)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ t : Fin k, ‖rowVec B ⟨a + t.val, by omega⟩‖ ^ 2 ≤ R) :
    ‖rowVec (embedBlock a k hak W * B) ⟨a + r.val, by omega⟩‖ ^ 2 ≤ (C : ℝ) ^ 2 * R := by
  have hrow : rowVec (embedBlock a k hak W * B) ⟨a + r.val, by omega⟩ =
      ∑ t : Fin k, (W r t : ℝ) • rowVec B ⟨a + t.val, by omega⟩ := by
    ext c
    simp only [rowVec, WithLp.ofLp_toLp, embedBlock_mul_row_in, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, WithLp.ofLp_sum, WithLp.ofLp_smul]
    push_cast; rfl
  have hsqrt_le : ∀ t : Fin k, ‖rowVec B ⟨a + t.val, by omega⟩‖ ≤ Real.sqrt R := fun t => by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (hR t)
  have hnorm : ‖rowVec (embedBlock a k hak W * B) ⟨a + r.val, by omega⟩‖ ≤ (C : ℝ) * Real.sqrt R := by
    rw [hrow]
    calc ‖∑ t : Fin k, (W r t : ℝ) • rowVec B ⟨a + t.val, by omega⟩‖
        ≤ ∑ t : Fin k, ‖(W r t : ℝ) • rowVec B ⟨a + t.val, by omega⟩‖ := norm_sum_le _ _
      _ = ∑ t : Fin k, ((W r t).natAbs : ℝ) * ‖rowVec B ⟨a + t.val, by omega⟩‖ := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          have habs : |(W r t : ℝ)| = ((W r t).natAbs : ℝ) := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [habs]
      _ ≤ ∑ t : Fin k, ((W r t).natAbs : ℝ) * Real.sqrt R :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hsqrt_le t) (Nat.cast_nonneg _)
      _ = ((∑ t : Fin k, (W r t).natAbs : ℕ) : ℝ) * Real.sqrt R := by
          rw [← Finset.sum_mul, Nat.cast_sum]
      _ ≤ (C : ℝ) * Real.sqrt R :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hl1) (Real.sqrt_nonneg _)
  have hsq : ‖rowVec (embedBlock a k hak W * B) ⟨a + r.val, by omega⟩‖ ^ 2 ≤ ((C : ℝ) * Real.sqrt R) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow, Real.sq_sqrt hR0] at hsq
  exact hsq

/-- Sign normalization pre-pass for Sorting-GCD: diagonal `W0 ∈ GL_k(ℤ)` making `W0 *ᵥ y = |y|`. -/
private theorem dual_sign_normalize_exists {k : ℕ} (y : Fin k → ℤ) :
    ∃ W0 : IntMat k,
      |W0.det| = 1 ∧
      W0 *ᵥ y = (fun r : Fin k => ((y r).natAbs : ℤ)) ∧
      (∀ r : Fin k, ∑ t : Fin k, (W0 r t).natAbs = 1) := by
  let d : Fin k → ℤ := fun r => if y r < 0 then -1 else 1
  let W0 : IntMat k := Matrix.diagonal d
  refine ⟨W0, ?_, ?_, ?_⟩
  · dsimp only [W0]
    rw [Matrix.det_diagonal, Finset.abs_prod]
    refine Finset.prod_eq_one fun r _ => ?_
    dsimp only [d]; split_ifs <;> norm_num
  · funext r
    simp only [W0, Matrix.mulVec_diagonal, d]
    split_ifs with h <;> omega
  · intro r
    rw [Finset.sum_eq_single r]
    · simp only [W0, Matrix.diagonal_apply_eq, d]; split_ifs <;> decide
    · intro t _ ht; simp only [W0, Matrix.diagonal_apply_ne d (Ne.symm ht), Int.natAbs_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Sorting-GCD reduction loop (`2 ≤ k`): terminates in `≤ bitPot u` steps preserving `L_1` bound `≤ C`. -/
private theorem dual_sortingGcd_loop_exists {k C : ℕ} (hk : 2 ≤ k) (y : Fin k → ℤ) :
    ∀ (fuel : ℕ) (W : IntMat k) (u M : Fin k → ℕ),
      bitPot u ≤ fuel →
      |W.det| = 1 →
      W *ᵥ y = (fun r : Fin k => (u r : ℤ)) →
      (∀ r : Fin k, ∑ t : Fin k, (W r t).natAbs ≤ M r) →
      (∀ r : Fin k, M r ≤ C) →
      (∀ r t : Fin k, r ≠ t → M r * u t + M t * u r ≤ C) →
      ∃ (W' : IntMat k) (u' : Fin k → ℕ) (p : Fin k),
        |W'.det| = 1 ∧
        W' *ᵥ y = (fun r : Fin k => (u' r : ℤ)) ∧
        (∀ t : Fin k, t ≠ p → u' t = 0) ∧
        (∀ r : Fin k, ∑ t : Fin k, (W' r t).natAbs ≤ C) := by
  intro fuel
  induction fuel with
  | zero =>
    intro W u M hpot hW hWy hl1 hMC _
    let p : Fin k := ⟨0, by omega⟩
    refine ⟨W, u, p, hW, hWy, fun t _ => ?_, fun r => (hl1 r).trans (hMC r)⟩
    have hle : (if u t = 0 then 0 else Nat.log 2 (u t) + 1) ≤ bitPot u :=
      Finset.single_le_sum (f := fun s : Fin k => if u s = 0 then 0 else Nat.log 2 (u s) + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    split_ifs at hle with ht0
    · exact ht0
    · omega
  | succ fuel' ih =>
    intro W u M hpot hW hWy hl1 hMC hpair
    set ij := findTop2 hk u
    have hspec := findTop2_spec hk u
    change ij.1 ≠ ij.2 ∧ u ij.2 ≤ u ij.1 ∧ (∀ t : Fin k, t ≠ ij.1 → t ≠ ij.2 → u t ≤ u ij.2) at hspec
    rcases hspec with ⟨hij, hle, htop2⟩
    by_cases hj0 : u ij.2 = 0
    · refine ⟨W, u, ij.1, hW, hWy, fun t ht => ?_, fun r => (hl1 r).trans (hMC r)⟩
      by_cases ht2 : t = ij.2
      · rw [ht2, hj0]
      · have := htop2 t ht ht2; omega
    · have hj_pos : 0 < u ij.2 := by omega
      let q : ℕ := u ij.1 / u ij.2
      let W1 := elemAddMul ij.1 ij.2 (-(q : ℤ)) * W
      let u1 := Function.update u ij.1 (u ij.1 % u ij.2)
      let M1 := Function.update M ij.1 (M ij.1 + q * M ij.2)
      have hW1 : |W1.det| = 1 := by
        dsimp only [W1]; rw [Matrix.det_mul, abs_mul, elemAddMul_abs_det hij _, hW, one_mul]
      have hWy1 : W1 *ᵥ y = (fun r : Fin k => (u1 r : ℤ)) := by
        dsimp only [W1]; rw [← Matrix.mulVec_mulVec, hWy]
        funext r; rw [elemAddMul_mulVec hij (-(q : ℤ)) _ r]
        by_cases hr : r = ij.1
        · subst hr
          rw [ite_eq_left rfl]; simp only [u1, Function.update_self]
          have hdiv : u ij.2 * q + u ij.1 % u ij.2 = u ij.1 := Nat.div_add_mod (u ij.1) (u ij.2)
          have hdiv_z : (u ij.2 : ℤ) * (q : ℤ) + ((u ij.1 % u ij.2 : ℕ) : ℤ) = (u ij.1 : ℤ) := by
            exact_mod_cast hdiv
          linarith
        · rw [ite_eq_right hr]; simp only [u1, Function.update_of_ne hr]
      have hl1' : ∀ r : Fin k, ∑ t : Fin k, (W1 r t).natAbs ≤ M1 r := fun r => by
        by_cases hr : r = ij.1
        · subst hr; simp only [M1, Function.update_self]
          have hrow : ∀ t : Fin k, W1 ij.1 t = W ij.1 t - (q : ℤ) * W ij.2 t := fun t => by
            have hv := elemAddMul_mulVec hij (-(q : ℤ)) (fun s => W s t) ij.1
            rw [ite_eq_left rfl] at hv
            change (elemAddMul ij.1 ij.2 (-(q : ℤ)) *ᵥ fun s => W s t) ij.1 = _
            rw [hv]; ring
          calc ∑ t : Fin k, (W1 ij.1 t).natAbs
              ≤ ∑ t : Fin k, ((W ij.1 t).natAbs + q * (W ij.2 t).natAbs) :=
                Finset.sum_le_sum fun t _ => by
                  rw [hrow t]
                  have h1 := Int.natAbs_sub_le (W ij.1 t) ((q : ℤ) * W ij.2 t)
                  rw [Int.natAbs_mul, Int.natAbs_natCast] at h1; exact h1
            _ = (∑ t : Fin k, (W ij.1 t).natAbs) + q * (∑ t : Fin k, (W ij.2 t).natAbs) := by
                rw [Finset.sum_add_distrib, Finset.mul_sum]
            _ ≤ M ij.1 + q * M ij.2 := Nat.add_le_add (hl1 ij.1) (Nat.mul_le_mul_left q (hl1 ij.2))
        · simp only [M1, Function.update_of_ne hr]
          have hrow : ∀ t : Fin k, W1 r t = W r t := fun t => by
            have hv := elemAddMul_mulVec hij (-(q : ℤ)) (fun s => W s t) r
            rw [ite_eq_right hr] at hv; exact hv
          calc ∑ t : Fin k, (W1 r t).natAbs = ∑ t : Fin k, (W r t).natAbs :=
                Finset.sum_congr rfl fun t _ => by rw [hrow t]
            _ ≤ M r := hl1 r
      have hMC1 : ∀ r : Fin k, M1 r ≤ C := fun r => by
        by_cases hr : r = ij.1
        · subst hr; simp only [M1, Function.update_self]
          exact sortingGcd_step_M_le hpair hij hj_pos hle htop2
        · simp only [M1, Function.update_of_ne hr]; exact hMC r
      have hpair1 := sortingGcd_pair_inv hpair hij hj_pos hle htop2
      have hpot1 : bitPot u1 ≤ fuel' := by
        have hlt := bitPot_update_mod_lt u hj_pos hle
        dsimp only [u1]; omega
      exact ih W1 u1 M1 hpot1 hW1 hWy1 hl1' hMC1 hpair1

/-- **Pure-Math Existence of Stepwise Sorting-GCD Dual Euclid Witness (`W ∈ GL_k(ℤ)`):**
For ANY `a + k ≤ n`, `1 ≤ k`, `B : IntMat n`, and nonzero `y : Fin k → ℤ`, Sorting-GCD constructs
`W ∈ GL_k(ℤ)` satisfying:
1. `|W.det| = 1`,
2. `W *ᵥ y = (fun r => if r.val = k - 1 then (vecGcd y : ℤ) else 0)`,
3. `∀ r, ∑ t, |W r t| ≤ 2 * uMax y` (zero-blowup `L_1` matrix bound!),
4. `blockMax (embedBlock a k hak W * B) a k hak ≤ 2 * uMax y * blockMax B a k hak`,
5. `∀ R ≥ 0, (∀ t, ‖rowVec B (a + t)‖² ≤ R) → ∀ r, ‖rowVec (embedBlock W * B) (a + r)‖² ≤ (2 * uMax y)² * R`. -/
theorem dual_euclid_exists {n a k : ℕ} (hak : a + k ≤ n) (hk : 1 ≤ k)
    (B : IntMat n) (y : Fin k → ℤ) (hy : y ≠ 0) :
    ∃ W : IntMat k,
      |W.det| = 1 ∧
      W *ᵥ y = (fun r : Fin k => if r.val = k - 1 then (vecGcd y : ℤ) else 0) ∧
      (∀ r : Fin k, ∑ t : Fin k, (W r t).natAbs ≤ 2 * uMax y) ∧
      blockMax (embedBlock a k hak W * B) a k hak ≤ 2 * uMax y * blockMax B a k hak ∧
      (∀ R : ℝ, 0 ≤ R → (∀ t : Fin k, ‖rowVec B ⟨a + t.val, by omega⟩‖ ^ 2 ≤ R) →
        ∀ r : Fin k, ‖rowVec (embedBlock a k hak W * B) ⟨a + r.val, by omega⟩‖ ^ 2 ≤
          (2 * (uMax y : ℝ)) ^ 2 * R) := by
  have hy_pos : 1 ≤ uMax y := by
    have hex : ∃ t : Fin k, y t ≠ 0 := by
      by_contra hall; apply hy; funext t; by_contra ht; exact hall ⟨t, ht⟩
    obtain ⟨t0, ht0⟩ := hex
    exact Nat.le_trans (Int.natAbs_pos.mpr ht0) (natAbs_le_uMax y t0)
  obtain ⟨W0, hW0, hWy0, hl1_0⟩ := dual_sign_normalize_exists y
  have hsingle : ∃ (W1 : IntMat k) (u1 : Fin k → ℕ) (p : Fin k),
      |W1.det| = 1 ∧ W1 *ᵥ y = (fun r : Fin k => (u1 r : ℤ)) ∧
      (∀ t : Fin k, t ≠ p → u1 t = 0) ∧
      (∀ r : Fin k, ∑ t : Fin k, (W1 r t).natAbs ≤ 2 * uMax y) := by
    by_cases hk2 : 2 ≤ k
    · exact dual_sortingGcd_loop_exists hk2 y (bitPot fun r => (y r).natAbs) W0
        (fun r => (y r).natAbs) (fun _ => 1) le_rfl hW0 hWy0
        (fun r => le_of_eq (hl1_0 r)) (fun _ => by omega)
        (fun r t _ => by
          have h1 := natAbs_le_uMax y r; have h2 := natAbs_le_uMax y t; omega)
    · refine ⟨W0, fun r => (y r).natAbs, ⟨0, hk⟩, hW0, hWy0,
        fun t ht => absurd (Fin.ext (by omega)) ht, fun r => by rw [hl1_0 r]; omega⟩
  obtain ⟨W1, u1, p, hW1, hWy1, hu1_zero, hl1_1⟩ := hsingle
  let last : Fin k := ⟨k - 1, by omega⟩
  let Wf := elemSwap p last * W1
  have hWf : |Wf.det| = 1 := by
    dsimp only [Wf]; rw [Matrix.det_mul, abs_mul, elemSwap_abs_det, hW1, one_mul]
  have hWyf_u : Wf *ᵥ y = fun r : Fin k => (u1 (Equiv.swap p last r) : ℤ) := by
    dsimp only [Wf]; rw [← Matrix.mulVec_mulVec, hWy1]
    funext r; exact elemSwap_mulVec p last _ r
  have hg_eq : u1 p = vecGcd y := by
    rw [← vecGcd_mulVec_unimodular hW1 y, hWy1]
    have hsing := vecGcd_single p (fun r : Fin k => (u1 r : ℤ)) (fun t ht => by simp only [hu1_zero t ht]; rfl)
    rw [Int.natAbs_natCast] at hsing; exact hsing.symm
  have hWyf : Wf *ᵥ y = fun r : Fin k => if r.val = k - 1 then (vecGcd y : ℤ) else 0 := by
    rw [hWyf_u]; funext r
    by_cases hrl : r.val = k - 1
    · have hr : r = last := Fin.ext hrl
      rw [ite_eq_left hrl, hr, Equiv.swap_apply_right, hg_eq]
    · have hne : Equiv.swap p last r ≠ p := fun h => by
        apply hrl
        have := congrArg (Equiv.swap p last) h
        rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
        exact congrArg Fin.val this
      rw [ite_eq_right hrl, hu1_zero _ hne]; rfl
  have hl1_f : ∀ r : Fin k, ∑ t : Fin k, (Wf r t).natAbs ≤ 2 * uMax y := fun r => by
    have hrow : ∀ t : Fin k, Wf r t = W1 (Equiv.swap p last r) t := fun t =>
      elemSwap_mulVec p last (fun s => W1 s t) r
    calc ∑ t : Fin k, (Wf r t).natAbs = ∑ t : Fin k, (W1 (Equiv.swap p last r) t).natAbs :=
          Finset.sum_congr rfl fun t _ => by rw [hrow t]
      _ ≤ 2 * uMax y := hl1_1 _
  have hbm_f : blockMax (embedBlock a k hak Wf * B) a k hak ≤ 2 * uMax y * blockMax B a k hak :=
    Finset.sup_le fun r _ => rowMax_le_of_l1_bound hak B Wf r (hl1_f r)
  have hnorm_f : ∀ R : ℝ, 0 ≤ R → (∀ t : Fin k, ‖rowVec B ⟨a + t.val, by omega⟩‖ ^ 2 ≤ R) →
      ∀ r : Fin k, ‖rowVec (embedBlock a k hak Wf * B) ⟨a + r.val, by omega⟩‖ ^ 2 ≤
        (2 * (uMax y : ℝ)) ^ 2 * R := fun R hR0 hR r => by
    have h := rowVec_norm_sq_le_of_l1_bound hak B Wf r (hl1_f r) hR0 hR
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  exact ⟨Wf, hWf, hWyf, hl1_f, hbm_f, hnorm_f⟩

end

end Compressor.Adapters
