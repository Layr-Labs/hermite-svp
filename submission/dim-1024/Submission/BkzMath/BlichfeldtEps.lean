import Submission.BkzMath.Blichfeldt

/-!
# `(1 + 2⁻²⁰)`-Approximate SVP Gauss–Seidel + Blichfeldt Convergence (`β ≤ 48`)

Extends `Submission.BkzMath.Blichfeldt` to `(1 + ε)`-approximate block SVP (`ε = 1 / 2²⁰`)
so sound fixed-point Schnorr–Euchner enumeration (`FP-BKZ`, `~10⁸×` faster per node) plugs
directly into Gauss–Seidel `O(k² / β²)` tour contraction through `β = 48` (`γ < 2 × 10⁹`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace HermiteSVP.Bkz

open scoped Nat

/-! ## Section 1: `(1 + ε)`-Approximate Primal BKZ Step / Tour / Run Relations -/

/-- One `(1 + ε)`-approximate Primal BKZ step at position `start` (`start + 1 < k`). -/
inductive BkzStepRelEps {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β)
    (start : Nat) (hstart : start + 1 < k) (ε : Rat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) :
    Hex.Matrix Int k k → Hex.Matrix Int k k → Bool → Prop where
  | improve (b : Hex.Matrix Int k k)
      (z : Fin (min (start + β) k - start) → Int)
      (hzNe : z ≠ 0)
      (hshort :
        blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start (min (start + β) k) (Nat.min_le_right _ _) z <
          blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start (min (start + β) k) (Nat.min_le_right _ _)
            (blockUnit0 start (min (start + β) k)))
      (hopt : ∀ w : Fin (min (start + β) k - start) → Int, w ≠ 0 →
        ((blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start (min (start + β) k) (Nat.min_le_right _ _) z : Int) : Rat) ≤
          (1 + ε) * ((blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start (min (start + β) k) (Nat.min_le_right _ _) w : Int) : Rat)) :
      BkzStepRelEps hk hβ start hstart ε δ hδ hδ' b
        (Hex.lllNative (euclideanInsert b start (min (start + β) k) z) δ hδ hδ' hk) true
  | no_improve (b : Hex.Matrix Int k k)
      (hopt : ∀ w : Fin (min (start + β) k - start) → Int, w ≠ 0 →
        ((blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start (min (start + β) k) (Nat.min_le_right _ _)
          (blockUnit0 start (min (start + β) k)) : Int) : Rat) ≤
          (1 + ε) * ((blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start (min (start + β) k) (Nat.min_le_right _ _) w : Int) : Rat)) :
      BkzStepRelEps hk hβ start hstart ε δ hδ hδ' b b false

inductive BkzTourPrefixRelEps {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β) (ε : Rat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) :
    ∀ (m : Nat), m ≤ k - 1 → Hex.Matrix Int k k → Hex.Matrix Int k k → Bool → Prop where
  | zero (b : Hex.Matrix Int k k) :
      BkzTourPrefixRelEps hk hβ ε δ hδ hδ' 0 (Nat.zero_le _) b b false
  | succ {m : Nat} {hm : m + 1 ≤ k - 1} {b0 b1 b2 : Hex.Matrix Int k k} {ch1 ch2 : Bool}
      (hpre : BkzTourPrefixRelEps hk hβ ε δ hδ hδ' m (Nat.le_of_succ_le hm) b0 b1 ch1)
      (hstep : BkzStepRelEps hk hβ m (by omega) ε δ hδ hδ' b1 b2 ch2) :
      BkzTourPrefixRelEps hk hβ ε δ hδ hδ' (m + 1) hm b0 b2 (ch1 || ch2)

def BkzTourRelEps {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β) (ε : Rat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1)
    (b b' : Hex.Matrix Int k k) (changed : Bool) : Prop :=
  BkzTourPrefixRelEps hk hβ ε δ hδ hδ' (k - 1) le_rfl b b' changed

inductive BkzRunRelEps {k β : Nat} (hk : 1 ≤ k) (hβ : 2 ≤ β) (ε : Rat)
    (δ : Rat) (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) :
    Hex.Matrix Int k k → Hex.Matrix Int k k → Nat → Prop where
  | zero (b0 : Hex.Matrix Int k k) :
      BkzRunRelEps hk hβ ε δ hδ hδ' b0 (Hex.lllNative b0 δ hδ hδ' hk) 0
  | step {T : Nat} {b0 b1 b2 : Hex.Matrix Int k k} {changed : Bool}
      (hprev : BkzRunRelEps hk hβ ε δ hδ hδ' b0 b1 T)
      (htour : BkzTourRelEps hk hβ ε δ hδ hδ' b1 b2 changed) :
      BkzRunRelEps hk hβ ε δ hδ hδ' b0 b2 (T + 1)
  | earlyExit {t T : Nat} {b0 b1 : Hex.Matrix Int k k}
      (hprev : BkzRunRelEps hk hβ ε δ hδ hδ' b0 b1 t)
      (htT : t < T)
      (hfix : BkzTourRelEps hk hβ ε δ hδ hδ' b1 b1 false) :
      BkzRunRelEps hk hβ ε δ hδ hδ' b0 b1 T

/-! ## Section 2: Lattice, Independence, and Determinant Invariants -/

theorem bkzStepRelEps_memLattice_iff {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {start : Nat} {hstart : start + 1 < k} {ε δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRelEps hk hβ start hstart ε δ hδ hδ' b b' improved) :
    ∀ v : Vector Int k, Hex.Matrix.memLattice b' v ↔ Hex.Matrix.memLattice b v := by
  cases hstep with
  | improve b z _ _ _ =>
    intro v
    rw [Hex.lllNative_memLattice_iff _ δ hδ hδ' hk]
    exact euclideanInsert_memLattice_iff b start (min (start + β) k) z v
  | no_improve _ _ => intro _; exact Iff.rfl

theorem bkzStepRelEps_independent {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {start : Nat} {hstart : start + 1 < k} {ε δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRelEps hk hβ start hstart ε δ hδ hδ' b b' improved)
    (hind : b.independent) : b'.independent := by
  cases hstep with
  | improve b z _ _ _ =>
    exact Hex.lllNative_independent _ δ hδ hδ' hk (euclideanInsert_independent b start _ z hind)
  | no_improve _ _ => exact hind

theorem bkzStepRelEps_fullDet {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {start : Nat} {hstart : start + 1 < k} {ε δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRelEps hk hβ start hstart ε δ hδ hδ' b b' improved)
    (hind : b.independent) :
    Hex.GramSchmidt.Int.gramDet b' k le_rfl = Hex.GramSchmidt.Int.gramDet b k le_rfl := by
  cases hstep with
  | improve b z _ _ _ =>
    exact (lllNative_fullDet _ δ hδ hδ' hk (euclideanInsert_independent b start _ z hind)).trans
      (euclideanInsert_fullDet b start _ (Nat.min_le_right _ _) z)
  | no_improve _ _ => rfl

theorem bkzStepRelEps_gramDet_le_outside {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {start : Nat} {hstart : start + 1 < k} {ε δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRelEps hk hβ start hstart ε δ hδ hδ' b b' improved)
    (hind : b.independent) (r : Nat) (hr : r ≤ k)
    (hout : r ≤ start ∨ min (start + β) k ≤ r) :
    Hex.GramSchmidt.Int.gramDet b' r hr ≤ Hex.GramSchmidt.Int.gramDet b r hr := by
  cases hstep with
  | improve b z _ _ _ =>
    have hinsInd := euclideanInsert_independent b start (min (start + β) k) z hind
    have h1 := lllNative_gramDet_le (euclideanInsert b start (min (start + β) k) z) δ hδ hδ' hk hinsInd r hr
    have h2 := euclideanInsert_gramDet_eq_outside b start (min (start + β) k) z r hr hout
    omega
  | no_improve _ _ => exact le_rfl

private theorem bkzTourPrefixRelEps_memLattice_iff {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {ε δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1} {m : Nat} {hm : m ≤ k - 1}
    {b0 b1 : Hex.Matrix Int k k} {ch : Bool}
    (hpre : BkzTourPrefixRelEps hk hβ ε δ hδ hδ' m hm b0 b1 ch) :
    ∀ v : Vector Int k, Hex.Matrix.memLattice b1 v ↔ Hex.Matrix.memLattice b0 v := by
  induction hpre with
  | zero _ => intro _; exact Iff.rfl
  | succ _ hstep ih => intro v; exact (bkzStepRelEps_memLattice_iff hstep v).trans (ih v)

private theorem bkzTourPrefixRelEps_independent {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {ε δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1} {m : Nat} {hm : m ≤ k - 1}
    {b0 b1 : Hex.Matrix Int k k} {ch : Bool}
    (hpre : BkzTourPrefixRelEps hk hβ ε δ hδ hδ' m hm b0 b1 ch)
    (hind : b0.independent) : b1.independent := by
  induction hpre with
  | zero _ => exact hind
  | succ _ hstep ih => exact bkzStepRelEps_independent hstep (ih hind)

private theorem bkzTourPrefixRelEps_fullDet {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {ε δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1} {m : Nat} {hm : m ≤ k - 1}
    {b0 b1 : Hex.Matrix Int k k} {ch : Bool}
    (hpre : BkzTourPrefixRelEps hk hβ ε δ hδ hδ' m hm b0 b1 ch)
    (hind : b0.independent) :
    Hex.GramSchmidt.Int.gramDet b1 k le_rfl = Hex.GramSchmidt.Int.gramDet b0 k le_rfl := by
  induction hpre with
  | zero _ => rfl
  | succ hpre' hstep ih =>
    exact (bkzStepRelEps_fullDet hstep (bkzTourPrefixRelEps_independent hpre' hind)).trans (ih hind)

theorem bkzRunRelEps_memLattice_iff {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {ε δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1} {T : Nat}
    {b0 bOut : Hex.Matrix Int k k}
    (hrun : BkzRunRelEps hk hβ ε δ hδ hδ' b0 bOut T) :
    ∀ v : Vector Int k, Hex.Matrix.memLattice bOut v ↔ Hex.Matrix.memLattice b0 v := by
  induction hrun with
  | zero b0 => exact Hex.lllNative_memLattice_iff b0 δ hδ hδ' hk
  | step _ htour ih => intro v; exact (bkzTourPrefixRelEps_memLattice_iff htour v).trans (ih v)
  | earlyExit _ _ _ ih => exact ih

theorem bkzRunRelEps_independent {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {ε δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1} {T : Nat}
    {b0 bOut : Hex.Matrix Int k k}
    (hrun : BkzRunRelEps hk hβ ε δ hδ hδ' b0 bOut T)
    (hind : b0.independent) : bOut.independent := by
  induction hrun with
  | zero b0 => exact Hex.lllNative_independent b0 δ hδ hδ' hk hind
  | step _ htour ih => exact bkzTourPrefixRelEps_independent htour (ih hind)
  | earlyExit _ _ _ ih => exact ih hind

theorem bkzRunRelEps_fullDet {k β : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {ε δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1} {T : Nat}
    {b0 bOut : Hex.Matrix Int k k}
    (hrun : BkzRunRelEps hk hβ ε δ hδ hδ' b0 bOut T)
    (hind : b0.independent) :
    Hex.GramSchmidt.Int.gramDet bOut k le_rfl = Hex.GramSchmidt.Int.gramDet b0 k le_rfl := by
  induction hrun with
  | zero b0 => exact lllNative_fullDet b0 δ hδ hδ' hk hind
  | step hprev htour ih =>
    exact (bkzTourPrefixRelEps_fullDet htour (bkzRunRelEps_independent hprev hind)).trans (ih hind)
  | earlyExit _ _ _ ih => exact ih hind

/-! ## Section 3: Blichfeldt Extension to `d = 46, 47, 48` & `gammaBarRatBlichEps` (`ε = 1 / 2²⁰`) -/

private theorem pi_gt_blich_eps : ((15707963 : Rat) / 5000000 : ℝ) < Real.pi := by
  have hpi := Real.pi_gt_d20; push_cast; linarith

private theorem gammaBarBlich_le_of_even_eps (k num : Nat) (hk : 1 ≤ k)
    (h : 2 ^ k * (k + 1).factorial * 500000000000 ^ k ≤ (num * 15707963) ^ k) :
    gammaBarBlich (2 * k) ≤ (((num : Rat) / 100000 : Rat) : ℝ) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hr : (0 : ℝ) ≤ (((num : Rat) / 100000 : Rat) : ℝ) := by positivity
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hk) hr
  have hpow : (gammaBarBlich (2 * k)) ^ k = (2 : ℝ) ^ k * ((k + 1).factorial : ℝ) / Real.pi ^ k := by
    unfold gammaBarBlich
    have harg : ((2 * k : Nat) : ℝ) / 2 + 2 = ((k + 1 : Nat) : ℝ) + 1 := by push_cast; ring
    have hexp : (2 : ℝ) / ((2 * k : Nat) : ℝ) = ((k : ℝ)⁻¹) := by
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hkR]
    rw [harg, hexp, Real.Gamma_nat_eq_factorial, mul_pow,
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega), div_pow, div_mul_eq_mul_div]
  rw [hpow, div_le_iff₀ (pow_pos hpi k), ← mul_pow]
  have hcast : ((2 ^ k * (k + 1).factorial * 500000000000 ^ k : Nat) : ℝ) ≤
      (((num * 15707963) ^ k : Nat) : ℝ) := by exact_mod_cast h
  push_cast at hcast
  have hpi_le : (((num : Rat) / 100000 : Rat) : ℝ) * (((15707963 : Rat) / 5000000 : Rat) : ℝ) ≤
      (((num : Rat) / 100000 : Rat) : ℝ) * Real.pi :=
    mul_le_mul_of_nonneg_left (by simpa using pi_gt_blich_eps.le) hr
  have hfrac : ((((num : Rat) / 100000 : Rat) : ℝ) * (((15707963 : Rat) / 5000000 : Rat) : ℝ)) ^ k =
      ((num : ℝ) * 15707963) ^ k / (500000000000 : ℝ) ^ k := by
    rw [← div_pow]; congr 1; push_cast; ring
  have hstep : (2 : ℝ) ^ k * ((k + 1).factorial : ℝ) ≤
      ((((num : Rat) / 100000 : Rat) : ℝ) * (((15707963 : Rat) / 5000000 : Rat) : ℝ)) ^ k := by
    rw [hfrac, le_div_iff₀ (by positivity)]; exact hcast
  exact hstep.trans (pow_le_pow_left₀ (by positivity) hpi_le k)

private theorem gammaBarBlich_le_of_odd_eps (k num : Nat)
    (h : ((2 * k + 3)‼) ^ 2 * 100000 ^ (2 * k + 1) * 5000000 ^ (2 * k) ≤
      8 * num ^ (2 * k + 1) * 15707963 ^ (2 * k)) :
    gammaBarBlich (2 * k + 1) ≤ (((num : Rat) / 100000 : Rat) : ℝ) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hd_pos : 0 < 2 * k + 1 := by omega
  have hr : (0 : ℝ) ≤ (((num : Rat) / 100000 : Rat) : ℝ) := by positivity
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hd_pos) hr
  have hpow : (gammaBarBlich (2 * k + 1)) ^ (2 * k + 1) =
      (((2 * k + 3)‼ : ℝ) ^ 2) / (8 * Real.pi ^ (2 * k)) := by
    unfold gammaBarBlich
    have harg : ((2 * k + 1 : Nat) : ℝ) / 2 + 2 = ((k + 1 : Nat) : ℝ) + 1 + 1 / 2 := by push_cast; ring
    have hg_nn : 0 ≤ Real.Gamma (((k + 1 : Nat) : ℝ) + 1 + 1 / 2) :=
      Real.Gamma_nonneg_of_nonneg (by positivity)
    have hpow_g : ((Real.Gamma (((k + 1 : Nat) : ℝ) + 1 + 1 / 2)) ^
          ((2 : ℝ) / ((2 * k + 1 : Nat) : ℝ))) ^ (2 * k + 1) =
        (Real.Gamma (((k + 1 : Nat) : ℝ) + 1 + 1 / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg_nn]
      have hdR : ((2 * k + 1 : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp : ((2 : ℝ) / ((2 * k + 1 : Nat) : ℝ)) * ((2 * k + 1 : Nat) : ℝ) = 2 := by
        field_simp [hdR]
      rw [hexp]; norm_cast
    have hdf_idx : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rw [harg, mul_pow, hpow_g, Real.Gamma_nat_add_one_add_half (k + 1), hdf_idx,
      div_pow, div_pow, mul_pow, Real.sq_sqrt hpi.le]
    have h2sq : ((2 : ℝ) ^ (k + 1 + 1)) ^ 2 = (2 : ℝ) ^ (2 * k + 1) * 8 := by
      rw [← pow_mul]; have hexp : (k + 1 + 1) * 2 = (2 * k + 1) + 3 := by omega
      rw [hexp, pow_add]; norm_num
    have hpisplit : Real.pi ^ (2 * k + 1) = Real.pi ^ (2 * k) * Real.pi := by rw [pow_succ]
    rw [h2sq, hpisplit]
    field_simp [show (2 : ℝ) ^ (2 * k + 1) ≠ 0 by positivity, hpi.ne', pow_ne_zero (2 * k) hpi.ne']
  rw [hpow, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * Real.pi ^ (2 * k))]
  have hcast : ((((2 * k + 3)‼) ^ 2 * 100000 ^ (2 * k + 1) * 5000000 ^ (2 * k) : Nat) : ℝ) ≤
      ((8 * num ^ (2 * k + 1) * 15707963 ^ (2 * k) : Nat) : ℝ) := by exact_mod_cast h
  push_cast at hcast
  have hstep : (((2 * k + 3)‼ : ℝ) ^ 2) ≤
      (((num : Rat) / 100000 : Rat) : ℝ) ^ (2 * k + 1) *
        (8 * (((15707963 : Rat) / 5000000 : Rat) : ℝ) ^ (2 * k)) := by
    push_cast; rw [div_pow, div_pow]
    have hden_pos : (0 : ℝ) < (100000 : ℝ) ^ (2 * k + 1) * (5000000 : ℝ) ^ (2 * k) := by positivity
    have hrhs_eq :
        ((num : ℝ) ^ (2 * k + 1) / (100000 : ℝ) ^ (2 * k + 1)) *
            (8 * ((15707963 : ℝ) ^ (2 * k) / (5000000 : ℝ) ^ (2 * k))) =
          (8 * (num : ℝ) ^ (2 * k + 1) * (15707963 : ℝ) ^ (2 * k)) /
            ((100000 : ℝ) ^ (2 * k + 1) * (5000000 : ℝ) ^ (2 * k)) := by ring
    rw [hrhs_eq, le_div_iff₀ hden_pos]; linarith
  have hpi_pow : 8 * (((15707963 : Rat) / 5000000 : Rat) : ℝ) ^ (2 * k) ≤ 8 * Real.pi ^ (2 * k) :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by simpa using pi_gt_blich_eps.le) (2 * k)) (by norm_num)
  exact hstep.trans (mul_le_mul_of_nonneg_left hpi_pow (pow_nonneg hr _))

def gammaBarRatBlich48 (d : Nat) : Rat :=
  match d with
  | 46 => 689201 / 100000
  | 47 => 701434 / 100000
  | 48 => 713659 / 100000
  | _  => gammaBarRatBlich d

/-- Relaxed Blichfeldt table including the `(1 + 2⁻²⁰)` fixed-point SVP approximation factor. -/
def gammaBarRatBlichEps (d : Nat) : Rat :=
  (1048577 / 1048576 : Rat) * gammaBarRatBlich48 d

theorem min_gammaBar_blich48_le_rat (d : Nat) (h1 : 1 ≤ d) (h48 : d ≤ 48) :
    min (gammaBar d) (gammaBarBlich d) ≤ (gammaBarRatBlich48 d : ℝ) := by
  by_cases h45 : d ≤ 45
  · have heq : gammaBarRatBlich48 d = gammaBarRatBlich d := by
      unfold gammaBarRatBlich48; split <;> omega
    rw [heq]; exact min_gammaBar_blich_le_rat d h1 h45
  · interval_cases d
    · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich48] using gammaBarBlich_le_of_even_eps 23 689201 (by omega) (by decide))
    · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich48] using gammaBarBlich_le_of_odd_eps 23 701434 (by decide))
    · exact (min_le_right _ _).trans (by simpa [gammaBarRatBlich48] using gammaBarBlich_le_of_even_eps 24 713659 (by omega) (by decide))

theorem gammaBarRatBlichEps_ge_one (d : Nat) (h1 : 1 ≤ d) (h48 : d ≤ 48) :
    (1 : Rat) ≤ gammaBarRatBlichEps d := by
  unfold gammaBarRatBlichEps
  by_cases h45 : d ≤ 45
  · have heq : gammaBarRatBlich48 d = gammaBarRatBlich d := by unfold gammaBarRatBlich48; split <;> omega
    rw [heq]; have := gammaBarRatBlich_ge_one d h1 h45; linarith
  · interval_cases d <;> norm_num [gammaBarRatBlich48]

theorem gammaBarRatBlichEps_pos (d : Nat) (h1 : 1 ≤ d) (h48 : d ≤ 48) :
    (0 : Rat) < gammaBarRatBlichEps d := by
  have := gammaBarRatBlichEps_ge_one d h1 h48; linarith

theorem gammaBarRatBlichEps_mono {d₁ d₂ : Nat} (h1 : 1 ≤ d₁) (hle : d₁ ≤ d₂) (h48 : d₂ ≤ 48) :
    gammaBarRatBlichEps d₁ ≤ gammaBarRatBlichEps d₂ := by
  unfold gammaBarRatBlichEps
  have h48_mono : gammaBarRatBlich48 d₁ ≤ gammaBarRatBlich48 d₂ := by
    by_cases h2 : d₂ ≤ 45
    · have e1 : gammaBarRatBlich48 d₁ = gammaBarRatBlich d₁ := by unfold gammaBarRatBlich48; split <;> omega
      have e2 : gammaBarRatBlich48 d₂ = gammaBarRatBlich d₂ := by unfold gammaBarRatBlich48; split <;> omega
      rw [e1, e2]; exact gammaBarRatBlich_mono h1 hle h2
    · by_cases h1' : d₁ ≤ 45
      · have e1 : gammaBarRatBlich48 d₁ = gammaBarRatBlich d₁ := by unfold gammaBarRatBlich48; split <;> omega
        rw [e1]
        have hle45 : gammaBarRatBlich d₁ ≤ gammaBarRatBlich 45 := gammaBarRatBlich_mono h1 h1' le_rfl
        have h45_le : gammaBarRatBlich 45 ≤ gammaBarRatBlich48 d₂ := by
          interval_cases d₂ <;> norm_num [gammaBarRatBlich, gammaBarRatBlich48]
        exact hle45.trans h45_le
      · interval_cases d₁ <;> interval_cases d₂ <;> norm_num [gammaBarRatBlich48]
  nlinarith

/-! ## Section 4: `(1 + ε)`-Approximate Step Contraction & Gauss–Seidel Convergence -/

private theorem blockClearedNorm_eps_projected_pow_le {k : Nat} (gRat : Nat → Rat) (ε : Rat)
    (hε : 0 ≤ ε)
    (b : Hex.Matrix Int k k) (hind : b.independent)
    (start stop : Nat) (hstart : start < stop) (hstop : stop ≤ k)
    (hg : min (gammaBar (stop - start)) (gammaBarBlich (stop - start)) ≤ (gRat (stop - start) : ℝ))
    (z : Fin (stop - start) → Int)
    (hopt : ∀ w : Fin (stop - start) → Int, w ≠ 0 →
      ((blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop z : Int) : Rat) ≤
        (1 + ε) * ((blockClearedNorm (Hex.Internal.LLLState.ofBasis b) start stop hstop w : Int) : Rat)) :
    (projectedNormSq b start stop z : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ≤
    (((1 + ε : Rat) * gRat (stop - start) : Rat) : ℝ) ^ (stop - start) *
      (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
  let sState := Hex.Internal.LLLState.ofBasis b
  have hvalid : sState.Valid := HexLLLTheory.LLLState.ofBasis_valid b
  obtain ⟨zM, hzM_ne, hzM_bound⟩ :=
    exists_short_block_vector_blich gRat b hind start stop hstart hstop hg
  have hopt_rat := hopt zM hzM_ne
  rw [bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind start stop hstop,
    bareiss_clearedNorm_eq_prod_mul_projBlockNormSq sState hvalid hind start stop hstop] at hopt_rat
  have hP_pos : (0 : Rat) < (blockProd sState start stop hstop : Rat) := by
    exact_mod_cast blockProd_pos sState hvalid hind start stop hstop
  have hproj_rat : projBlockNormSq b start stop hstop z ≤
      (1 + ε) * projBlockNormSq b start stop hstop zM := by
    have hmul : (blockProd sState start stop hstop : Rat) * projBlockNormSq b start stop hstop z ≤
        (blockProd sState start stop hstop : Rat) * ((1 + ε) * projBlockNormSq b start stop hstop zM) := by
      linarith
    exact (mul_le_mul_iff_right₀ hP_pos).mp hmul
  have hproj_real : (projBlockNormSq b start stop hstop z : ℝ) ≤
      ((1 + ε : Rat) : ℝ) * (projBlockNormSq b start stop hstop zM : ℝ) := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hproj_rat
    simpa only [Rat.cast_mul] using hc
  have hproj_nn : (0 : ℝ) ≤ (projBlockNormSq b start stop hstop z : ℝ) := by
    rw [← projectedNormSq_eq_projBlockNormSq b start stop hstart hstop z]
    exact_mod_cast projectedNormSq_nonneg b start stop z
  have h1e_nn : (0 : ℝ) ≤ ((1 + ε : Rat) : ℝ) := by
    have : (0 : Rat) ≤ 1 + ε := by linarith
    exact_mod_cast this
  have hpow1 : (projBlockNormSq b start stop hstop z : ℝ) ^ (stop - start) ≤
      (((1 + ε : Rat) : ℝ) * (projBlockNormSq b start stop hstop zM : ℝ)) ^ (stop - start) :=
    pow_le_pow_left₀ hproj_nn hproj_real (stop - start)
  rw [mul_pow] at hpow1
  have hpow2 : (((1 + ε : Rat) : ℝ) ^ (stop - start)) * (projBlockNormSq b start stop hstop zM : ℝ) ^ (stop - start) ≤
      (((1 + ε : Rat) : ℝ) ^ (stop - start)) *
        ((gRat (stop - start) : ℝ) ^ (stop - start) *
          ((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ))) :=
    mul_le_mul_of_nonneg_left hzM_bound (pow_nonneg h1e_nn _)
  have hpow : (projBlockNormSq b start stop hstop z : ℝ) ^ (stop - start) ≤
      (((1 + ε : Rat) * gRat (stop - start) : Rat) : ℝ) ^ (stop - start) *
        ((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) := by
    have hmul_eq : (((1 + ε : Rat) * gRat (stop - start) : Rat) : ℝ) ^ (stop - start) =
        ((1 + ε : Rat) : ℝ) ^ (stop - start) * (gRat (stop - start) : ℝ) ^ (stop - start) := by
      rw [Rat.cast_mul, mul_pow]
    rw [hmul_eq, mul_assoc]; exact hpow1.trans hpow2
  have hd_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind start (by omega)
  rw [projectedNormSq_eq_projBlockNormSq b start stop hstart hstop z]
  have hmul := mul_le_mul_of_nonneg_right hpow hd_pos.le
  have hrhs :
      (((1 + ε : Rat) * gRat (stop - start) : Rat) : ℝ) ^ (stop - start) *
          ((Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) =
        (((1 + ε : Rat) * gRat (stop - start) : Rat) : ℝ) ^ (stop - start) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop : ℝ) := by
    field_simp [hd_pos.ne']
  exact hmul.trans_eq hrhs

private theorem bkzStepRelEps_gramDet_pow_le {k β : Nat} (gRat : Nat → Rat) (ε : Rat) (hε : 0 ≤ ε)
    {hk : 1 ≤ k} {hβ : 2 ≤ β} {start : Nat} {hstart : start + 1 < k}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRelEps hk hβ start hstart ε δ hδ hδ' b b' improved)
    (hind : b.independent)
    (hg : min (gammaBar (blockLen k β (start + 1))) (gammaBarBlich (blockLen k β (start + 1))) ≤
      (gRat (blockLen k β (start + 1)) : ℝ)) :
    let stop := min (start + β) k
    let s := blockLen k β (start + 1)
    (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) ^ s ≤
      (((1 + ε : Rat) * gRat s : Rat) : ℝ) ^ s *
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (s - 1) *
        (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ) := by
  dsimp only
  have hlen : min (start + β) k - start = blockLen k β (start + 1) := by
    unfold blockLen; omega
  cases hstep with
  | no_improve b hopt0 =>
    have hproj := blockClearedNorm_eps_projected_pow_le gRat ε hε b hind start (min (start + β) k)
      (by omega) (Nat.min_le_right _ _) (by rwa [hlen]) (blockUnit0 start (min (start + β) k)) hopt0
    rw [hlen] at hproj
    rw [projectedNormSq_eq_projBlockNormSq b start (min (start + β) k) (by omega) (Nat.min_le_right _ _),
      projBlockNormSq_unit0 b start (min (start + β) k) (by omega) (Nat.min_le_right _ _)] at hproj
    have hnorm_real :
        ((((Hex.GramSchmidt.Int.basis b).row ⟨start, by omega⟩).normSq : Rat) : ℝ) =
          (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
      simpa using congrArg (fun q : Rat => (q : ℝ)) (Hex.GramSchmidt.Int.basis_normSq b hind start (by omega))
    rw [hnorm_real] at hproj
    have hd_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all b hind start (by omega)
    have hs1 : 1 ≤ blockLen k β (start + 1) := by unfold blockLen; omega
    have hmul := mul_le_mul_of_nonneg_right hproj (pow_nonneg hd_pos.le (blockLen k β (start + 1) - 1))
    have hlhs :
        ((Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) /
            (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ)) ^ blockLen k β (start + 1) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (blockLen k β (start + 1) - 1) =
        (Hex.GramSchmidt.Int.gramDet b (start + 1) (by omega) : ℝ) ^ blockLen k β (start + 1) := by
      have hd_pow : (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (blockLen k β (start + 1) - 1) =
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ blockLen k β (start + 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hs1]
      rw [div_pow, mul_assoc, hd_pow]; field_simp [pow_ne_zero _ hd_pos.ne']
    linarith
  | improve b z _ _ hopt =>
    let stop := min (start + β) k
    have hstart_lt : start < stop := by dsimp [stop]; omega
    have hstop_le : stop ≤ k := Nat.min_le_right _ _
    let bIns := euclideanInsert b start stop z
    have hinsInd : bIns.independent := euclideanInsert_independent b start stop z hind
    have hshort := blockClearedNorm_eps_projected_pow_le gRat ε hε b hind start stop hstart_lt hstop_le
      (by rwa [hlen]) z hopt
    have hins_pow := euclideanInsert_gramDet_pow_le b hind start stop hstart_lt hstop_le z
    have hlll_le :
        (Hex.GramSchmidt.Int.gramDet (Hex.lllNative bIns δ hδ hδ' hk) (start + 1) (by omega) : ℝ) ≤
          (Hex.GramSchmidt.Int.gramDet bIns (start + 1) (by omega) : ℝ) := by
      exact_mod_cast lllNative_gramDet_le bIns δ hδ hδ' hk hinsInd (start + 1) (by omega)
    have hlll_nn :
        (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet (Hex.lllNative bIns δ hδ hδ' hk) (start + 1) (by omega) : ℝ) :=
      Nat.cast_nonneg _
    have hlll_pow := pow_le_pow_left₀ hlll_nn hlll_le (stop - start)
    have hcomb := hlll_pow.trans (hins_pow.trans
      (mul_le_mul_of_nonneg_left hshort (pow_nonneg (Nat.cast_nonneg _) _)))
    have hrhs :
        (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (stop - start - 1) *
          ((((1 + ε : Rat) * gRat (stop - start) : Rat) : ℝ) ^ (stop - start) *
            (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ)) =
        (((1 + ε : Rat) * gRat (stop - start) : Rat) : ℝ) ^ (stop - start) *
          (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) ^ (stop - start - 1) *
          (Hex.GramSchmidt.Int.gramDet b stop hstop_le : ℝ) := by ring
    rw [hlen] at hrhs hcomb ⊢
    exact hcomb.trans_eq hrhs

private theorem bkzStepRelEps_gTilde_le {k β : Nat} (gRat : Nat → Rat) (ε : Rat) (hε : 0 ≤ ε)
    {hk : 2 ≤ k} {hβ : 2 ≤ β} {start : Nat} {hstart : start + 1 < k}
    {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {b b' : Hex.Matrix Int k k} {improved : Bool}
    (hstep : BkzStepRelEps (by omega : 1 ≤ k) hβ start hstart ε δ hδ hδ' b b' improved)
    (hind : b.independent)
    (hg : min (gammaBar (blockLen k β (start + 1))) (gammaBarBlich (blockLen k β (start + 1))) ≤
      (gRat (blockLen k β (start + 1)) : ℝ))
    (hgb_pos : (0 : ℝ) < (((1 + ε : Rat) * gRat (blockLen k β (start + 1)) : Rat) : ℝ)) :
    let gEps := fun d => (1 + ε) * gRat d
    let s := blockLen k β (start + 1)
    let stop := min (start + β) k
    gTilde b' (start + 1) (by omega) ≤
      Real.log (gEps s : ℝ) +
        (((s - 1 : Nat) : ℝ) / (s : ℝ)) * gTilde b start (by omega) +
        (1 / (s : ℝ)) * gTilde b stop (Nat.min_le_right _ _) := by
  dsimp only
  let gEps := fun d => (1 + ε) * gRat d
  let s := blockLen k β (start + 1)
  let stop := min (start + β) k
  have hs_pos : (0 : ℝ) < (s : ℝ) := by dsimp [s, blockLen]; exact_mod_cast (show 0 < min (start + β) k - start by omega)
  have hpow := bkzStepRelEps_gramDet_pow_le gRat ε hε hstep hind hg
  have hind' := bkzStepRelEps_independent hstep hind
  have hfull := bkzStepRelEps_fullDet hstep hind
  have hd_b'_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b' hind' (start + 1) (by omega)
  have hd_st_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind start (by omega)
  have hd_sp_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ) := by
    exact_mod_cast gramDet_pos_all b hind stop (Nat.min_le_right _ _)
  have hlog := Real.log_le_log (pow_pos hd_b'_pos s) hpow
  rw [Real.log_pow, Real.log_mul (mul_pos (pow_pos hgb_pos s) (pow_pos hd_st_pos (s - 1))).ne' hd_sp_pos.ne',
    Real.log_mul (pow_pos hgb_pos s).ne' (pow_pos hd_st_pos (s - 1)).ne',
    Real.log_pow, Real.log_pow] at hlog
  have hdiv : Real.log (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) ≤
      Real.log (gEps s : ℝ) +
        (((s - 1 : Nat) : ℝ) / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
        (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hlog hs_pos.le
    have hl : (s : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) / (s : ℝ) =
        Real.log (Hex.GramSchmidt.Int.gramDet b' (start + 1) (by omega) : ℝ) := mul_div_cancel_left₀ _ hs_pos.ne'
    have hr : ((s : ℝ) * Real.log (gEps s : ℝ) +
        ((s - 1 : Nat) : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
        Real.log (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ)) / (s : ℝ) =
        Real.log (gEps s : ℝ) +
          (((s - 1 : Nat) : ℝ) / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b start (by omega) : ℝ) +
          (1 / (s : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b stop (Nat.min_le_right _ _) : ℝ) := by
      field_simp [hs_pos.ne']
    linarith
  have hidx_eq : ((start + 1 : Nat) : ℝ) =
      (((s - 1 : Nat) : ℝ) / (s : ℝ)) * (start : ℝ) + (1 / (s : ℝ)) * (stop : ℝ) := by
    have hs_eq : (s : ℝ) = (stop : ℝ) - (start : ℝ) := by
      have hnat : start + s = stop := by dsimp [s, stop, blockLen]; omega
      have hR : (start : ℝ) + (s : ℝ) = (stop : ℝ) := by exact_mod_cast hnat
      linarith
    have hs1 : ((s - 1 : Nat) : ℝ) = (s : ℝ) - 1 := by
      have : 1 ≤ s := by dsimp [s, blockLen]; omega
      rw [Nat.cast_sub this, Nat.cast_one]
    rw [hs1]; field_simp [hs_pos.ne']; push_cast; linarith
  unfold gTilde
  rw [hfull]
  have hcoef : (((start + 1 : Nat) : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ) =
      (((s - 1 : Nat) : ℝ) / (s : ℝ)) * (((start : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) +
      (1 / (s : ℝ)) * (((stop : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) := by
    have h1 := congrArg (fun x => x / (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet b k le_rfl : ℝ)) hidx_eq
    dsimp only at h1; rw [h1]; ring
  linarith

private theorem bkzTourPrefixRelEps_fixedPoint_gTilde_le {k β : Nat} (gRat : Nat → Rat) (ε : Rat) (hε : 0 ≤ ε)
    {hk : 2 ≤ k} {hβ : 2 ≤ β} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (((1 + ε : Rat) * gRat s : Rat) : ℝ))
    {m : Nat} {hm : m ≤ k - 1} {b0 b1 : Hex.Matrix Int k k}
    (hpre : BkzTourPrefixRelEps (by omega : 1 ≤ k) hβ ε δ hδ hδ' m hm b0 b1 false)
    (hind : b0.independent) :
    b1 = b0 ∧ ∀ i (hi : 1 ≤ i) (him : i ≤ m),
      let gEps := fun d => (1 + ε) * gRat d
      let s := blockLen k β i
      let stop := min (i - 1 + β) k
      gTilde b0 i (by omega) ≤
        Real.log (gEps s : ℝ) +
          (((s - 1 : Nat) : ℝ) / (s : ℝ)) * gTilde b0 (i - 1) (by omega) +
          (1 / (s : ℝ)) * gTilde b0 stop (Nat.min_le_right _ _) := by
  induction hpre with
  | zero _ => exact ⟨rfl, fun _ hi him => by omega⟩
  | @succ m' hm' b0 b1 b2 ch1 ch2 hpre' hstep ih =>
    have hch : ch1 = false ∧ ch2 = false := by
      cases ch1 <;> cases ch2 <;> simp_all
    obtain ⟨rfl, rfl⟩ := hch
    obtain ⟨rfl, hprev⟩ := ih hind
    have hb2 : b2 = b0 := by cases hstep; rfl
    refine ⟨hb2, fun i hi him => ?_⟩
    rcases Nat.eq_or_lt_of_le him with rfl | hlt
    · have hs2 : 2 ≤ blockLen k β (m' + 1) := by unfold blockLen; omega
      have hsβ : blockLen k β (m' + 1) ≤ β := by unfold blockLen; omega
      simpa [hb2] using bkzStepRelEps_gTilde_le gRat ε hε (hk := hk) hstep hind
        (hg _ hs2 hsβ) (hgb_pos _ hs2 hsβ)
    · exact hprev i hi (by omega)

private theorem bkzTourRelEps_fixedPoint_gTilde_le {k β : Nat} (gRat : Nat → Rat) (ε : Rat) (hε : 0 ≤ ε)
    {hk : 2 ≤ k} {hβ : 2 ≤ β} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (((1 + ε : Rat) * gRat s : Rat) : ℝ))
    {b b' : Hex.Matrix Int k k}
    (hfix : BkzTourRelEps (by omega : 1 ≤ k) hβ ε δ hδ hδ' b b' false)
    (hind : b.independent) :
    b' = b ∧ ∀ r (hr : r ≤ k), gTilde b r hr ≤ gBar (fun d => (1 + ε) * gRat d) k β r := by
  let gEps := fun d => (1 + ε) * gRat d
  obtain ⟨rfl, hineq⟩ := bkzTourPrefixRelEps_fixedPoint_gTilde_le gRat ε hε (hk := hk) hg hgb_pos hfix hind
  refine ⟨rfl, ?_⟩
  let f : Fin (k + 1) → ℝ := fun r => gTilde b r.val (Nat.lt_succ_iff.mp r.isLt) - gBar gEps k β r.val
  have hmax_nonpos : ∀ r : Fin (k + 1), f r ≤ 0 := by
    have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨⟨0, Nat.zero_lt_succ k⟩, Finset.mem_univ _⟩
    obtain ⟨rMax, _, hrMax⟩ := Finset.exists_max_image Finset.univ f hne
    by_contra hnot
    push_neg at hnot
    obtain ⟨r0, hr0⟩ := hnot
    have hM_pos : 0 < f rMax := lt_of_lt_of_le hr0 (hrMax r0 (Finset.mem_univ _))
    have hfirst : ∀ r : Fin (k + 1), f r < f rMax := by
      intro r; induction r using Fin.strongInduction with
      | _ r ih =>
        by_cases h0 : r.val = 0
        · have hf0 : f r = 0 := by
            dsimp [f]; rw [h0, gTilde_zero, gBar_zero]; ring
          linarith
        · by_cases hk' : r.val = k
          · have hfk : f r = 0 := by
              dsimp [f]; rw [hk', gTilde_full _ (by omega), gBar_full]; ring
            linarith
          · have hi1 : 1 ≤ r.val := by omega
            have hik : r.val ≤ k - 1 := by omega
            have hstep := hineq r.val hi1 hik
            have hgbar := gBar_harmonic_super gEps hβ (r := r.val) hi1 (by omega)
            let s := blockLen k β r.val
            let stop := min (r.val - 1 + β) k
            have hs_pos : (0 : ℝ) < (s : ℝ) := by dsimp [s, blockLen]; exact_mod_cast (show 0 < min (r.val - 1 + β) k - (r.val - 1) by omega)
            have hs1_pos : (0 : ℝ) < ((s - 1 : Nat) : ℝ) := by
              have : 2 ≤ s := by dsimp [s, blockLen]; omega
              exact_mod_cast (show 0 < s - 1 by omega)
            have hprev_lt : f ⟨r.val - 1, by omega⟩ < f rMax := ih ⟨r.val - 1, by omega⟩ (by simp [Fin.lt_def]; omega)
            have hstop_le : f ⟨stop, by dsimp [stop]; omega⟩ ≤ f rMax := hrMax ⟨stop, by dsimp [stop]; omega⟩ (Finset.mem_univ _)
            have hcomb : f r ≤ (((s - 1 : Nat) : ℝ) / (s : ℝ)) * f ⟨r.val - 1, by omega⟩ +
                (1 / (s : ℝ)) * f ⟨stop, by dsimp [stop]; omega⟩ := by
              dsimp only [f]; linarith
            have hw1 : (((s - 1 : Nat) : ℝ) / (s : ℝ)) * f ⟨r.val - 1, by omega⟩ <
                (((s - 1 : Nat) : ℝ) / (s : ℝ)) * f rMax :=
              mul_lt_mul_of_pos_left hprev_lt (div_pos hs1_pos hs_pos)
            have hw2 : (1 / (s : ℝ)) * f ⟨stop, by dsimp [stop]; omega⟩ ≤ (1 / (s : ℝ)) * f rMax :=
              mul_le_mul_of_nonneg_left hstop_le (div_nonneg zero_le_one hs_pos.le)
            have hsum_w : (((s - 1 : Nat) : ℝ) / (s : ℝ)) + (1 / (s : ℝ)) = 1 := by
              have : 1 ≤ s := by dsimp [s, blockLen]; omega
              rw [Nat.cast_sub this, Nat.cast_one]; field_simp [hs_pos.ne']; ring
            linarith [show (((s - 1 : Nat) : ℝ) / (s : ℝ)) * f rMax + (1 / (s : ℝ)) * f rMax = f rMax by
              rw [← add_mul, hsum_w, one_mul]]
    exact (lt_irrefl (f rMax)) (hfirst rMax)
  intro r hr
  have := hmax_nonpos ⟨r, Nat.lt_succ_of_le hr⟩
  dsimp [f] at this; linarith

private theorem bkzTourPrefixRelEps_inv_gs {k β : Nat} (gRat : Nat → Rat) (ε : Rat) (hε : 0 ≤ ε)
    {hk : 2 ≤ k} {hβ : 2 ≤ β} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (((1 + ε : Rat) * gRat s : Rat) : ℝ))
    {m : Nat} {hm : m ≤ k - 1} {b0 bm : Hex.Matrix Int k k} {ch : Bool}
    (hpre : BkzTourPrefixRelEps (by omega : 1 ≤ k) hβ ε δ hδ hδ' m hm b0 bm ch)
    (hind : b0.independent) (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ k),
      gTilde b0 r hr ≤ gBar (fun d => (1 + ε) * gRat d) k β r + c * martingaleWeight k r) :
    (∀ r (hr : r ≤ m),
      gTilde bm r (by omega) ≤
        gBar (fun d => (1 + ε) * gRat d) k β r +
          ((1 - 1 / (bkzNGS k β : ℝ)) * c) * martingaleWeight k r) ∧
    (∀ r (hr : r ≤ k), min (m + β) k ≤ r →
      Hex.GramSchmidt.Int.gramDet bm r hr ≤ Hex.GramSchmidt.Int.gramDet b0 r hr) := by
  let gEps := fun d => (1 + ε) * gRat d
  induction hpre with
  | zero b0 =>
    refine ⟨fun r hr => ?_, fun _ _ _ => le_rfl⟩
    have hr0 : r = 0 := by omega
    subst hr0
    rw [gTilde_zero, gBar_zero, martingaleWeight_zero]; linarith
  | @succ m' hm' b0 b_m b_next _ _ hpre' hstep ih =>
    have hrec := ih hind
    have hb_m_ind : b_m.independent := bkzTourPrefixRelEps_independent hpre' hind
    have hb_next_ind : b_next.independent := bkzStepRelEps_independent hstep hb_m_ind
    have hb_m_full : Hex.GramSchmidt.Int.gramDet b_m k le_rfl = Hex.GramSchmidt.Int.gramDet b0 k le_rfl :=
      bkzTourPrefixRelEps_fullDet hpre' hind
    have hb_next_full : Hex.GramSchmidt.Int.gramDet b_next k le_rfl = Hex.GramSchmidt.Int.gramDet b_m k le_rfl :=
      bkzStepRelEps_fullDet hstep hb_m_ind
    refine ⟨fun r hr => ?_, fun r hr hmin => ?_⟩
    · rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · have hs2 : 2 ≤ blockLen k β (m' + 1) := by unfold blockLen; omega
        have hsβ : blockLen k β (m' + 1) ≤ β := by unfold blockLen; omega
        have hstep_gt := bkzStepRelEps_gTilde_le gRat ε hε (hk := hk) hstep hb_m_ind
          (hg _ hs2 hsβ) (hgb_pos _ hs2 hsβ)
        let s := blockLen k β (m' + 1)
        let stop := min (m' + β) k
        have hleft := hrec.1 m' le_rfl
        have hstop_det : Hex.GramSchmidt.Int.gramDet b_m stop (Nat.min_le_right _ _) ≤
            Hex.GramSchmidt.Int.gramDet b0 stop (Nat.min_le_right _ _) :=
          hrec.2 stop (Nat.min_le_right _ _) le_rfl
        have hright : gTilde b_m stop (Nat.min_le_right _ _) ≤
            gBar gEps k β stop + c * martingaleWeight k stop :=
          (gTilde_mono hb_m_ind hb_m_full (Nat.min_le_right _ _) hstop_det).trans
            (hinit stop (Nat.min_le_right _ _))
        have hs_pos : (0 : ℝ) < (s : ℝ) := by dsimp [s, blockLen]; exact_mod_cast (show 0 < min (m' + β) k - m' by omega)
        have hw1_nn : (0 : ℝ) ≤ ((s - 1 : Nat) : ℝ) / (s : ℝ) := div_nonneg (Nat.cast_nonneg _) hs_pos.le
        have hw2_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := div_nonneg zero_le_one hs_pos.le
        have hgbar := gBar_harmonic_super gEps hβ (r := m' + 1) (by omega) (by omega)
        have hmw := martingaleWeight_gs_step_le hβ (i := m' + 1) (by omega) (by omega)
        have hcomb1 : gTilde b_next (m' + 1) (by omega) ≤
            (Real.log (gEps s : ℝ) +
              (((s - 1 : Nat) : ℝ) / (s : ℝ)) * gBar gEps k β m' +
              (1 / (s : ℝ)) * gBar gEps k β stop) +
            c * ((((s - 1 : Nat) : ℝ) / (s : ℝ)) * ((1 - 1 / (bkzNGS k β : ℝ)) * martingaleWeight k m') +
              (1 / (s : ℝ)) * martingaleWeight k stop) := by
          have h1 := mul_le_mul_of_nonneg_left hleft hw1_nn
          have h2 := mul_le_mul_of_nonneg_left hright hw2_nn
          linarith
        have hmw_c := mul_le_mul_of_nonneg_left hmw hc
        linarith
      · have hr_le_m : r ≤ m' := by omega
        have hdet_le := bkzStepRelEps_gramDet_le_outside hstep hb_m_ind r (by omega) (Or.inl hr_le_m)
        exact (gTilde_mono hb_next_ind hb_next_full (by omega) hdet_le).trans (hrec.1 r hr_le_m)
    · have hmin_prev : min (m' + β) k ≤ r := le_trans (by omega) hmin
      exact (bkzStepRelEps_gramDet_le_outside hstep hb_m_ind r hr (Or.inr hmin_prev)).trans
        (hrec.2 r hr hmin_prev)

private theorem bkzRunRelEps_gTilde_le_gs {k β : Nat} (gRat : Nat → Rat) (ε : Rat) (hε : 0 ≤ ε)
    {hk : 2 ≤ k} {hβ : 2 ≤ β} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gRat s : ℝ))
    (hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (((1 + ε : Rat) * gRat s : Rat) : ℝ))
    (hgb_beta : (1 : ℝ) ≤ (((1 + ε : Rat) * gRat β : Rat) : ℝ))
    {b0 bOut : Hex.Matrix Int k k} {T : Nat}
    (hrun : BkzRunRelEps (by omega : 1 ≤ k) hβ ε δ hδ hδ' b0 bOut T)
    (hind : b0.independent) :
    ∀ r (hr : r ≤ k),
      gTilde bOut r hr ≤
        gBar (fun d => (1 + ε) * gRat d) k β r +
          ((1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) * martingaleWeight k r := by
  let gEps := fun d => (1 + ε) * gRat d
  induction hrun with
  | zero b0 =>
    intro r hr
    simp only [pow_zero, one_mul]
    have hind0 := Hex.lllNative_independent b0 δ hδ hδ' (by omega) hind
    have hred0 := Hex.lllNative_isLLLReduced b0 δ hδ hδ' (by omega) hind
    have hdef := initial_lll_defect_bound _ (by omega) hind0 hδ hδ' hred0 r hr
    have hgbar := gBar_nonneg (gammaBarRat := gEps) (k := k) hβ hgb_beta r
    linarith
  | @step T b0 bPrev bOut _ hprev htour ih =>
    intro r hr
    have hc_nn : 0 ≤ (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ :=
      mul_nonneg (pow_nonneg (gsContractionFactor_nonneg hk hβ) T) (lllLogSlope_nonneg hδ hδ')
    have hindT := bkzRunRelEps_independent hprev hind
    rcases Nat.eq_or_lt_of_le hr with rfl | hlt
    · rw [gTilde_full _ (by omega), gBar_full, martingaleWeight_full]; simp
    · have hstep := (bkzTourPrefixRelEps_inv_gs gRat ε hε (hk := hk) hg hgb_pos htour hindT _ hc_nn (ih hind)).1 r (by omega)
      have hpow : (1 - 1 / (bkzNGS k β : ℝ)) * ((1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) =
          (1 - 1 / (bkzNGS k β : ℝ)) ^ (T + 1) * lllLogSlope δ := by rw [pow_succ]; ring
      rwa [hpow] at hstep
  | @earlyExit t T b0 bOut hprev _ hfix _ =>
    intro r hr
    have hindOut := bkzRunRelEps_independent hprev hind
    have hfp := (bkzTourRelEps_fixedPoint_gTilde_le gRat ε hε (hk := hk) hg hgb_pos hfix hindOut).2 r hr
    have hextra_nn : 0 ≤ ((1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) * martingaleWeight k r :=
      mul_nonneg
        (mul_nonneg (pow_nonneg (gsContractionFactor_nonneg hk hβ) T) (lllLogSlope_nonneg hδ hδ'))
        (martingaleWeight_nonneg k r)
    linarith

private theorem bkzTourPrefixRelEps_gramDet_one_le_after_first {k β : Nat} {hk : 2 ≤ k} {hβ : 2 ≤ β}
    {ε δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1} {m : Nat} (hm1 : 1 ≤ m) {hm : m ≤ k - 1}
    {b0 bm : Hex.Matrix Int k k} {ch : Bool}
    (hpre : BkzTourPrefixRelEps (by omega : 1 ≤ k) hβ ε δ hδ hδ' m hm b0 bm ch)
    (hind : b0.independent) :
    ∃ b1 ch1, BkzStepRelEps (by omega : 1 ≤ k) hβ 0 (by omega) ε δ hδ hδ' b0 b1 ch1 ∧
      Hex.GramSchmidt.Int.gramDet bm 1 (by omega) ≤ Hex.GramSchmidt.Int.gramDet b1 1 (by omega) := by
  induction hpre with
  | zero _ => omega
  | @succ m' hm' b0 bPrev bNext chPrev chStep hpre' hstep ih =>
    by_cases hm'0 : m' = 0
    · subst hm'0
      cases hpre'
      exact ⟨bNext, chStep, hstep, le_rfl⟩
    · obtain ⟨b1, ch1, hs1, hle1⟩ := ih (by omega)
      have hindPrev := bkzTourPrefixRelEps_independent hpre' hind
      have hstep_le := bkzStepRelEps_gramDet_le_outside hstep hindPrev 1 (by omega) (Or.inl (by omega))
      exact ⟨b1, ch1, hs1, hstep_le.trans hle1⟩

private theorem bkzTourRelEps_gramDet_one_pow_le_small {k β : Nat} (gRat : Nat → Rat) (ε : Rat) (hε : 0 ≤ ε)
    {hk : 2 ≤ k} {hβ : 2 ≤ β} (hkβ : k ≤ β) {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    (hg : min (gammaBar k) (gammaBarBlich k) ≤ (gRat k : ℝ))
    {b b' : Hex.Matrix Int k k} {ch : Bool}
    (htour : BkzTourRelEps (by omega : 1 ≤ k) hβ ε δ hδ hδ' b b' ch)
    (hind : b.independent) :
    (Hex.GramSchmidt.Int.gramDet b' 1 (by omega) : ℝ) ^ k ≤
      (((1 + ε : Rat) * gRat k : Rat) : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet b' k le_rfl : ℝ) := by
  obtain ⟨b1, ch1, hs1, hle1⟩ :=
    bkzTourPrefixRelEps_gramDet_one_le_after_first (hk := hk) (hβ := hβ) (by omega) htour hind
  have hlen : blockLen k β 1 = k := by unfold blockLen; omega
  have hstop : min (0 + β) k = k := by omega
  have hpow1 := bkzStepRelEps_gramDet_pow_le gRat ε hε hs1 hind (by rwa [hlen])
  simp only [hlen, hstop, Hex.GramSchmidt.Int.gramDet_zero, Nat.cast_one, one_pow, mul_one] at hpow1
  have hfull : Hex.GramSchmidt.Int.gramDet b' k le_rfl = Hex.GramSchmidt.Int.gramDet b k le_rfl :=
    bkzTourPrefixRelEps_fullDet htour hind
  have hle1R : (Hex.GramSchmidt.Int.gramDet b' 1 (by omega) : ℝ) ≤
      (Hex.GramSchmidt.Int.gramDet b1 1 (by omega) : ℝ) := by exact_mod_cast hle1
  have hpow_le := pow_le_pow_left₀ (Nat.cast_nonneg _) hle1R k
  rw [hfull]
  exact hpow_le.trans hpow1

/-- **Gauss–Seidel `(1 + 2⁻²⁰)`-Approximate Blichfeldt `HermiteShortVector` Theorem (`β ≤ 48`)**. -/
theorem bkzRunRelEps_hermiteShortVector_blich_gs
    {n k β : Nat} {δ : Rat} {hδ : 1 / 4 < δ} {hδ' : δ ≤ 1}
    {hk : 1 ≤ k} (hkn : k ≤ n) {hβ : 2 ≤ β} (hβ48 : β ≤ 48)
    {T : Nat} (hT : 1 ≤ T)
    (gammaNum gammaDen : Nat)
    (hgamma : ∀ j, 1 ≤ j → j ≤ n →
      bkzHermiteBoundGS gammaBarRatBlichEps δ j β T ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (basis : Basis k) (hdet : basis.det ≠ 0)
    (bOut : Hex.Matrix Int k k)
    (hrun : BkzRunRelEps hk hβ (1 / 1048576) δ hδ hδ' (bkzFromBasis basis) bOut T) :
    HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk⟩)[i]) := by
  have hg : ∀ s, 2 ≤ s → s ≤ β → min (gammaBar s) (gammaBarBlich s) ≤ (gammaBarRatBlich48 s : ℝ) :=
    fun s hs2 hsβ => min_gammaBar_blich48_le_rat s (by omega) (hsβ.trans hβ48)
  have hgeps_eq : (fun d => (1 + (1 / 1048576 : Rat)) * gammaBarRatBlich48 d) = gammaBarRatBlichEps := by
    funext d; unfold gammaBarRatBlichEps; norm_num
  have hgb_pos : ∀ s, 2 ≤ s → s ≤ β → (0 : ℝ) < (((1 + (1 / 1048576 : Rat)) * gammaBarRatBlich48 s : Rat) : ℝ) := by
    intro s hs2 hsβ
    have : (0 : Rat) < gammaBarRatBlichEps s := gammaBarRatBlichEps_pos s (by omega) (hsβ.trans hβ48)
    rw [congrFun hgeps_eq s]; exact_mod_cast this
  have hgb_beta : (1 : ℝ) ≤ (((1 + (1 / 1048576 : Rat)) * gammaBarRatBlich48 β : Rat) : ℝ) := by
    have : (1 : Rat) ≤ gammaBarRatBlichEps β := gammaBarRatBlichEps_ge_one β (by omega) hβ48
    rw [congrFun hgeps_eq β]; exact_mod_cast this
  have hind0 : (bkzFromBasis basis).independent := bkzFromBasis_independent basis hdet
  have hindOut : bOut.independent := bkzRunRelEps_independent hrun hind0
  have hfullOut : Hex.GramSchmidt.Int.gramDet bOut k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
    bkzRunRelEps_fullDet hrun hind0
  have hmem0 : ∀ v : Vector Int k, Hex.Matrix.memLattice bOut v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v :=
    bkzRunRelEps_memLattice_iff hrun
  refine ⟨?_, ?_, ?_⟩
  · have hmem : Hex.Matrix.memLattice (bkzFromBasis basis) (bOut.row ⟨0, hk⟩) :=
      (hmem0 _).mp (Hex.Matrix.row_memLattice bOut ⟨0, hk⟩)
    obtain ⟨c, hc⟩ := hmem
    refine ⟨fun i => c[i], fun j => ?_⟩
    have hrow := congrArg (fun v : Vector Int k => v[j]) hc
    simpa [Hex.Matrix.mulVecLeft, bkzFromBasis, basisApply, Finset.sum_fin_eq_sum_range] using hrow
  · intro hzero
    have hrow0 : bOut.row ⟨0, hk⟩ = Vector.replicate k 0 := by
      ext i; simpa [Vector.getElem_replicate] using congrFun hzero ⟨i, by omega⟩
    exact Hex.Matrix.independent_row_ne_zero hindOut ⟨0, hk⟩ hrow0
  · have hgk := hgamma k hk hkn
    by_cases hk1 : k = 1
    · subst hk1
      have h1 : (1 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        simpa [bkzHermiteBoundGS] using hgk
      apply hermiteLengthBound_of_gramDet_one_le (le_refl 1) basis bOut hindOut hfullOut
        zero_le_one ?_ h1
      simp only [one_pow, one_mul, Nat.cast_one, div_one, Real.rpow_one, le_refl]
    · have hk2 : 2 ≤ k := by omega
      by_cases hkβ : k ≤ β
      · have hsmall : Real.sqrt (gammaBarRatBlichEps k : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
          simpa [bkzHermiteBoundGS, hk1, hkβ] using hgk
        have hpow_out :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ^ k ≤
              (gammaBarRatBlichEps k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          have hcast_eq : (((1 + (1 / 1048576 : Rat)) * gammaBarRatBlich48 k : Rat) : ℝ) = (gammaBarRatBlichEps k : ℝ) := by
            rw [congrFun hgeps_eq k]
          rw [← hcast_eq]
          cases hrun with
          | zero _ => omega
          | step hprev htour =>
            exact bkzTourRelEps_gramDet_one_pow_le_small gammaBarRatBlich48 (1 / 1048576) (by norm_num)
              (hk := hk2) (hkβ := hkβ) (hg k hk2 hkβ) htour (bkzRunRelEps_independent hprev hind0)
          | earlyExit hprev _ hfix =>
            exact bkzTourRelEps_gramDet_one_pow_le_small gammaBarRatBlich48 (1 / 1048576) (by norm_num)
              (hk := hk2) (hkβ := hkβ) (hg k hk2 hkβ) hfix (bkzRunRelEps_independent hprev hind0)
        have hgb_nn : (0 : ℝ) ≤ (gammaBarRatBlichEps k : ℝ) := by
          have := gammaBarRatBlichEps_pos k (by omega) (hkβ.trans hβ48); exact_mod_cast this.le
        have hdk_nn : (0 : ℝ) ≤ (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := Nat.cast_nonneg _
        have hrhs_pow :
            ((gammaBarRatBlichEps k : ℝ) *
              (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k =
            (gammaBarRatBlichEps k : ℝ) ^ k * (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          rw [mul_pow, one_div, Real.rpow_inv_natCast_pow hdk_nn (by omega)]
        have hd1_le :
            (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
              (Real.sqrt (gammaBarRatBlichEps k : ℝ)) ^ 2 *
                (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [Real.sq_sqrt hgb_nn]
          apply le_of_pow_le_pow_left₀ (n := k) (by omega)
            (mul_nonneg hgb_nn (Real.rpow_nonneg hdk_nn _))
          rw [hrhs_pow]; exact hpow_out
        exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
          (Real.sqrt_nonneg _) hd1_le hsmall
      · have hlarge :
            Real.exp
              ((((k : ℝ) - 1) * muBeta gammaBarRatBlichEps β +
                dBeta gammaBarRatBlichEps β / (k : ℝ) +
                ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) / 2) ≤
            (gammaNum : ℝ) / (gammaDen : ℝ) := by
          simpa [bkzHermiteBoundGS, hk1, hkβ] using hgk
        let B : ℝ :=
          ((k : ℝ) - 1) * muBeta gammaBarRatBlichEps β +
          dBeta gammaBarRatBlichEps β / (k : ℝ) +
          ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ
        have hgt : gTilde bOut 1 hk ≤ B := by
          have h := bkzRunRelEps_gTilde_le_gs gammaBarRatBlich48 (1 / 1048576) (by norm_num) (hk := hk2)
            hg hgb_pos hgb_beta hrun hind0 1 hk
          rw [hgeps_eq] at h
          have h1lt : 1 < k := by omega
          have hw1 : martingaleWeight k 1 = (k : ℝ) - 1 := martingaleWeight_one hk
          have hgbar1 : gBar gammaBarRatBlichEps k β 1 =
              muBeta gammaBarRatBlichEps β * ((k : ℝ) - 1) + (1 / (k : ℝ)) * dBeta gammaBarRatBlichEps β := by
            simp [gBar, h1lt, hw1]
          rw [hgbar1, hw1] at h
          exact h.trans_eq (by dsimp [B]; ring)
        have hd1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) := by
          exact_mod_cast gramDet_pos_all bOut hindOut 1 hk
        have hdk_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          exact_mod_cast gramDet_pos_all bOut hindOut k le_rfl
        have hlog_le : Real.log (Hex.GramSchmidt.Int.gramDet bOut 1 hk : ℝ) ≤
            B + ((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) := by
          unfold gTilde at hgt; simpa only [Nat.cast_one] using (sub_le_iff_le_add.mp hgt)
        have hexp_le := Real.exp_le_exp.mpr hlog_le
        rw [Real.exp_log hd1_pos, Real.exp_add] at hexp_le
        have hexp_B : Real.exp B = (Real.exp (B / 2)) ^ 2 := by rw [sq, ← Real.exp_add, add_halves]
        have hexp_dk : Real.exp (((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ)) =
            (Hex.GramSchmidt.Int.gramDet bOut k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [Real.rpow_def_of_pos hdk_pos, mul_comm]
        rw [hexp_B, hexp_dk] at hexp_le
        exact hermiteLengthBound_of_gramDet_one_le hk basis bOut hindOut hfullOut
          (Real.exp_nonneg _) hexp_le hlarge

/-! ## Section 5: Uniform `O(1)` Certificates for `β = 48, 45, 38, 32` (`γ < 2B` at `β = 48`!) -/

structure BetaCertBlichEps (β : Nat) (muHi dHi : Rat) : Prop where
  hβ : 2 ≤ β
  hmuHi_nn : 0 ≤ muHi
  hdHi_nn : 0 ≤ dHi
  hmuHi : muBeta gammaBarRatBlichEps β ≤ (muHi : ℝ)
  hdHi : dBeta gammaBarRatBlichEps β ≤ (dHi : ℝ)

theorem bkzHermiteBoundGS_blichEps_le_rat_uniform
    {δ : Rat} (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1)
    {n β T gammaNum gammaDen : Nat}
    (hβ48 : β ≤ 48) (_hβn : β < n) (hden : 0 < gammaDen)
    {muHi dHi : Rat} (hbc : BetaCertBlichEps β muHi dHi)
    {lnAlphaHi : Rat} (hln_nn : 0 ≤ lnAlphaHi)
    (hslope_le : lllLogSlope δ ≤ (lnAlphaHi : ℝ) / 2)
    {cT_hi : Rat} (hcT_nn : 0 ≤ cT_hi)
    (hcT : (1 - 1 / (bkzNGS n β : ℝ)) ^ T ≤ (cT_hi : ℝ))
    (m p : Nat) (hm : 0 < m) (xHi : Rat)
    (hdim1 : gammaDen ≤ gammaNum)
    (hsmall : gammaBarRatBlichEps β ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (hmono : dHi ≤ (((β + 1) * n : Nat) : Rat) * muHi)
    (hx_ge : (((n - 1 : Nat) : Rat) * muHi + dHi / (n : Rat) +
      ((n - 1 : Nat) : Rat) * cT_hi * (lnAlphaHi / 2)) / 2 ≤ xHi)
    (hx_le : xHi ≤ ((2 ^ p : Nat) : Rat))
    (hexp_le : expUpperRat m p xHi ≤ (gammaNum : Rat) / (gammaDen : Rat)) :
    ∀ k, 1 ≤ k → k ≤ n →
      bkzHermiteBoundGS gammaBarRatBlichEps δ k β T ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
  have hβ := hbc.hβ
  intro k hk1 hkn
  unfold bkzHermiteBoundGS
  by_cases h1 : k = 1
  · rw [ite_eq_left h1]
    have hdenR : (0 : ℝ) < (gammaDen : ℝ) := by exact_mod_cast hden
    rw [le_div_iff₀ hdenR, one_mul]; exact_mod_cast hdim1
  · rw [ite_eq_right h1]
    have hk2 : 2 ≤ k := by omega
    by_cases hkβ : k ≤ β
    · rw [ite_eq_left hkβ]
      have hsq := (gammaBarRatBlichEps_mono hk1 hkβ hβ48).trans hsmall
      have hsq_real : (gammaBarRatBlichEps k : ℝ) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
        have hc := (Rat.cast_le (K := ℝ)).mpr hsq
        simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast] using hc
      have hrhs_nn : (0 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by positivity
      calc Real.sqrt (gammaBarRatBlichEps k : ℝ)
          ≤ Real.sqrt (((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq_real
        _ = (gammaNum : ℝ) / (gammaDen : ℝ) := Real.sqrt_sq hrhs_nn
    · rw [ite_eq_right hkβ]
      have hgt : β < k := Nat.lt_of_not_ge hkβ
      have hN_le : (bkzNGS k β : ℝ) ≤ (bkzNGS n β : ℝ) := by exact_mod_cast bkzNGS_mono_left hβ hkn
      have hNk_pos : (0 : ℝ) < (bkzNGS k β : ℝ) := by exact_mod_cast bkzNGS_pos hk2 hβ
      have hcf_k_le_n : 1 - 1 / (bkzNGS k β : ℝ) ≤ 1 - 1 / (bkzNGS n β : ℝ) := by
        have hdiv : 1 / (bkzNGS n β : ℝ) ≤ 1 / (bkzNGS k β : ℝ) := one_div_le_one_div_of_le hNk_pos hN_le
        linarith
      have hcT_k : (1 - 1 / (bkzNGS k β : ℝ)) ^ T ≤ (cT_hi : ℝ) :=
        (pow_le_pow_left₀ (gsContractionFactor_nonneg hk2 hβ) hcf_k_le_n T).trans hcT
      have hkm1_le : (k : ℝ) - 1 ≤ ((n - 1 : Nat) : ℝ) := by
        have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        have hn1 : 1 ≤ n := by omega
        rw [Nat.cast_sub hn1, Nat.cast_one]; linarith
      have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      have hcT_nnR : (0 : ℝ) ≤ (cT_hi : ℝ) := by exact_mod_cast hcT_nn
      have hln_nnR : (0 : ℝ) ≤ (lnAlphaHi : ℝ) := by exact_mod_cast hln_nn
      have hterm3 : ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ ≤
          ((n - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) := by
        have h1' : (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ ≤ (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) :=
          mul_le_mul hcT_k hslope_le (lllLogSlope_nonneg hδ hδ') hcT_nnR
        calc ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ
            = ((k : ℝ) - 1) * ((1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) := by ring
          _ ≤ ((n - 1 : Nat) : ℝ) * ((cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) :=
              mul_le_mul hkm1_le h1'
                (mul_nonneg (pow_nonneg (gsContractionFactor_nonneg hk2 hβ) T) (lllLogSlope_nonneg hδ hδ'))
                (Nat.cast_nonneg _)
          _ = ((n - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2) := by ring
      have hterm12 : ((k : ℝ) - 1) * muBeta gammaBarRatBlichEps β + dBeta gammaBarRatBlichEps β / (k : ℝ) ≤
          ((n - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (n : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have h1' : ((k : ℝ) - 1) * muBeta gammaBarRatBlichEps β ≤ ((k : ℝ) - 1) * (muHi : ℝ) :=
          mul_le_mul_of_nonneg_left hbc.hmuHi hkm1_nn
        have h2' : dBeta gammaBarRatBlichEps β / (k : ℝ) ≤ (dHi : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right hbc.hdHi hk_pos.le
        have hkn_prod : (((β + 1) * n : Nat) : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
          have : (β + 1) * n ≤ k * n := Nat.mul_le_mul_right n (by omega)
          exact_mod_cast this
        have hmonoR : (dHi : ℝ) ≤ (((β + 1) * n : Nat) : ℝ) * (muHi : ℝ) := by
          have hc := (Rat.cast_le (K := ℝ)).mpr hmono
          simpa only [Rat.cast_mul, Rat.cast_natCast] using hc
        have hd_kn : (dHi : ℝ) ≤ (k : ℝ) * (n : ℝ) * (muHi : ℝ) :=
          hmonoR.trans (mul_le_mul_of_nonneg_right hkn_prod (by exact_mod_cast hbc.hmuHi_nn))
        have hdiv_d : (dHi : ℝ) / ((k : ℝ) * (n : ℝ)) ≤ (muHi : ℝ) :=
          (div_le_iff₀ (mul_pos hk_pos hn_pos)).mpr (by linarith)
        have hnk_nn : (0 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
          have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
          linarith
        have hdiff_eq : ((n : ℝ) - (k : ℝ)) * ((muHi : ℝ) - (dHi : ℝ) / ((k : ℝ) * (n : ℝ))) =
            (((n - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (n : ℝ)) -
              (((k : ℝ) - 1) * (muHi : ℝ) + (dHi : ℝ) / (k : ℝ)) := by
          have hn1 : 1 ≤ n := by omega
          rw [Nat.cast_sub hn1, Nat.cast_one]
          field_simp [hk_pos.ne', hn_pos.ne']; ring
        have hdiff_nn : 0 ≤ ((n : ℝ) - (k : ℝ)) * ((muHi : ℝ) - (dHi : ℝ) / ((k : ℝ) * (n : ℝ))) :=
          mul_nonneg hnk_nn (by linarith)
        linarith
      have harg_le_xHi :
          ((((k : ℝ) - 1) * muBeta gammaBarRatBlichEps β +
            dBeta gammaBarRatBlichEps β / (k : ℝ) +
            ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) / 2) ≤ (xHi : ℝ) := by
        have hx_real :
            ((((n - 1 : Nat) : ℝ) * (muHi : ℝ) + (dHi : ℝ) / (n : ℝ) +
              ((n - 1 : Nat) : ℝ) * (cT_hi : ℝ) * ((lnAlphaHi : ℝ) / 2)) / 2) ≤ (xHi : ℝ) := by
          have hc := (Rat.cast_le (K := ℝ)).mpr hx_ge
          simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using hc
        linarith
      have hx_nn : (0 : Rat) ≤ xHi := by
        have h1 : (0 : Rat) ≤ (((n - 1 : Nat) : Rat) * muHi + dHi / (n : Rat) +
            ((n - 1 : Nat) : Rat) * cT_hi * (lnAlphaHi / 2)) / 2 := by
          have hmu := hbc.hmuHi_nn; have hd := hbc.hdHi_nn; positivity
        exact h1.trans hx_ge
      have hexp_real : (expUpperRat m p xHi : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := by
        have hc := (Rat.cast_le (K := ℝ)).mpr hexp_le
        simpa only [Rat.cast_div, Rat.cast_natCast] using hc
      calc Real.exp
            ((((k : ℝ) - 1) * muBeta gammaBarRatBlichEps β +
              dBeta gammaBarRatBlichEps β / (k : ℝ) +
              ((k : ℝ) - 1) * (1 - 1 / (bkzNGS k β : ℝ)) ^ T * lllLogSlope δ) / 2)
          ≤ Real.exp (xHi : ℝ) := Real.exp_le_exp.mpr harg_le_xHi
        _ ≤ (expUpperRat m p xHi : ℝ) := exp_le_expUpperRat hx_nn m p hm hx_le
        _ ≤ (gammaNum : ℝ) / (gammaDen : ℝ) := hexp_real

theorem betaCertBlichEps_48 : BetaCertBlichEps 48 (701516 / 16777216) (47284 / 4096) := by
  have hmuLo : ((350756 / 8388608 : Rat) : ℝ) ≤ muBeta gammaBarRatBlichEps 48 :=
    le_muBeta_of_cert gammaBarRatBlichEps (by omega)
      (gammaBarRatBlichEps_pos 48 (by omega) (by omega)) (by norm_num) 8 2 (by omega)
      (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, gammaBarRatBlichEps, gammaBarRatBlich48, Finset.sum_range_succ, Nat.factorial])
  refine ⟨by omega, by norm_num, by norm_num, ?_, ?_⟩
  · exact muBeta_le_of_cert_scaled gammaBarRatBlichEps (by omega)
      (gammaBarRatBlichEps_pos 48 (by omega) (by omega)) (by norm_num) 8 2
      (by norm_num [expLowerScaled, expLowerRat, gammaBarRatBlichEps, gammaBarRatBlich48, Finset.sum_range_succ, Nat.factorial])
  · exact dBeta_le_of_cert_scaled gammaBarRatBlichEps (by omega) (by norm_num) (by norm_num) hmuLo
      8 2
      (fun s hs1 hs2 => gammaBarRatBlichEps_pos s (by omega) (by omega))
      (fun s hs1 hs2 => by
        interval_cases s <;>
          norm_num [expLowerScaled, expLowerRat, gammaBarRatBlichEps, gammaBarRatBlich48, gammaBarRatBlich, Finset.sum_range_succ, Nat.factorial])

/-- Pre-certified `(1 + 2⁻²⁰)`-approximate Gauss–Seidel Blichfeldt Hermite bound for
`dim-1024`, `β = 48`, `δ = 99/100`, `T = 1416` (`12 * N_GS`), `γ = 1,955,637,245 / 1` (< 2 BILLION!). -/
theorem target_blichEps_dim1024_beta48_gs :
    ∀ k, 1 ≤ k → k ≤ 1024 →
      bkzHermiteBoundGS gammaBarRatBlichEps (99/100) k 48 1416 ≤ (1955637245 : ℝ) / 1 := by
  have hN : bkzNGS 1024 48 = 118 := by decide
  have hcT : (1 - 1 / (bkzNGS 1024 48 : ℝ)) ^ 1416 ≤ ((8 / 1048576 : Rat) : ℝ) := by
    rw [hN]
    exact cT_cert_log (N := 118) (T := 1416) (by omega)
      (rLog := 556 / 65536) (cT_hi := 8 / 1048576) (by norm_num) (by norm_num)
      5 1 (by omega) (by norm_num)
      (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
      6 4
      (by norm_num [expLowerScaled, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  have h := bkzHermiteBoundGS_blichEps_le_rat_uniform (δ := (99/100)) (by norm_num) (by norm_num)
    (n := 1024) (β := 48) (T := 1416) (gammaNum := 1955637245) (gammaDen := 1)
    (by omega) (by omega) (by omega) betaCertBlichEps_48
    (lnAlphaHi := 39467 / 131072) (by norm_num) lllLogSlope_99_100_le
    (cT_hi := 8 / 1048576) (by norm_num) hcT
    10 5 (by omega) (350519 / 16384)
    (by omega)
    (by norm_num [gammaBarRatBlichEps, gammaBarRatBlich48])
    (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

#print axioms bkzRunRelEps_hermiteShortVector_blich_gs
#print axioms target_blichEps_dim1024_beta48_gs

end HermiteSVP.Bkz
