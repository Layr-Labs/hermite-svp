import Submission.Tower.FullProgramProbSuper
import Submission.Tower.FullProgramProbSelect
import Submission.Tower.FullProgramProbHelpers
import Submission.Tower.FullStep1Math
import Submission.Math.Existence65
import Submission.Math.PrimalCE64
import Submission.Math.PrimalCE65
import Submission.Math.TowerDistortion
import Submission.Tower.TrialPsiProb

/-!
# Anti-Concentration, `Step0Step1MathValid`, Flag-Sublattice Cosets & Markov Bounds (`FullProgramProbPrime`)

Provides the self-contained mathematical building blocks consumed by `Submission.Tower.FullProgramProb`:
1. **Step-1 Abort Anti-Concentration (`anticonc_dim_r1251_le_1e17`):**
   Extends `SuperlatticeStep1.anticonc_dim_le_1e18` from `r_min = 1/8 = 1250/10000` to
   `r_min = 1251/10000` (covering `FullStep1Bridge.lean:697`'s `detSqFp32 + 1` / `2^{-192}` margin!).
2. **`Step0MathData`, `Step1OutcomeValid`, and `Step0Step1MathValid`:**
   Exact pure-math contract aligned verbatim with `FullStep1Math.Step0HandoffData`,
   `FullStep1Bridge.fullStep1_trial_spec`, and `#226` (trivial on `.solved`).
3. **Exact `FlagBridge.towerLvlMem` Coset Geometry:**
   Proves `towerLvlMem_mono`, `towerLvlMem_add`, `towerLvlMem_sub`, `towerLvlMem_rep`,
   `towerLvlMem_rep_mem`, `towerLvlMem_rep_cos`, `towerLvlMem_cos_rep`, and `towerLvlMem_rep_shift`
   for ALL `40 ≤ m ≤ 65` and both Light (`L_f = 11`) and Heavy (`L_f = 13`) towers using
   `FlagHom.s12MatrixF2_mulVec_injective`.
4. **Joint `(psi, alphas)` Markov Probability Bounds:**
   - `prEvent_drawPsi_bad_le`: bounds `none` + `0` + bad-Markov `psi` via
     `TrialPsiProb.prEvent_drawPsiCoords_nonzero_event` + `SuperlatticeStep1.superlattice_dual_markov`.
   - `prEvent_drawFlagPairs_bad_le`: bounds `∃ c, α_c = 0` + bad 5-subspace Flag Markov via
     `FullProgramProbHelpers.prEvent_drawFlagPairs_alphas_eq` + `prEvent_drawFlagPairs_zero_le` +
     `FlagHom.five_subspace_markov_union_bound`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Submission.Tower

open scoped BigOperators ENNReal Matrix
open OracleComp MeasureTheory ProbabilityTheory SampleableType
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open Submission.Common Submission.Step0 Submission.Babai Submission.Klein
open Submission.Math.ProthPrimes Submission.Math.SuperlatticeStep1
open Submission.Math.FlagHom Submission.Math.GaussianPoisson
open Submission.Math.ChebyshevCap

-- =====================================================================
-- Section 1: Normalized Upper-Triangular GSO (`normGS`) & Superlattice Matrix (`superBasisMat`)
-- =====================================================================

/-- Canonical unit-determinant upper-triangular Gram-Schmidt factor of the first `m` rows of
`B_act` (`m ≤ k`), normalized by `1 / √det2m`. Works identically for both `m = k` and `m < k`. -/
noncomputable def normGS {k m : Nat} (B_act : Fin k → Fin k → Int) (hmk : m ≤ k) :
    Matrix (Fin m) (Fin m) ℝ :=
  let det2m := (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))
  fun i j =>
    if _h : i.val ≤ j.val then
      (if i = j then (1 : ℝ) else
        (gsMuQ B_act j.val i.val (Nat.lt_of_lt_of_le j.isLt hmk) (Nat.lt_of_lt_of_le i.isLt hmk) : ℝ)) *
        (Real.sqrt (gsSqR B_act i.val) / Real.sqrt det2m)
    else 0

theorem normGS_isUpperTriangular {k m : Nat} (B_act : Fin k → Fin k → Int) (hmk : m ≤ k) :
    (normGS B_act hmk).IsUpperTriangular := by
  intro i j hij
  have hlt : j.val < i.val := Fin.lt_def.mp hij
  dsimp only [normGS]
  rw [dite_eq_right (by omega : ¬(i.val ≤ j.val))]

theorem normGS_diag {k m : Nat} (B_act : Fin k → Fin k → Int) (hmk : m ≤ k) (i : Fin m) :
    normGS B_act hmk i i =
      Real.sqrt (gsSqR B_act i.val) /
        Real.sqrt ((∏ t ∈ Finset.range m, gsSqR B_act t) ^ ((1 : ℝ) / (m : ℝ))) := by
  dsimp only [normGS]
  rw [dite_eq_left (le_refl i.val), ite_eq_left rfl, one_mul]

theorem normGS_diag_pos {k m : Nat} {B_act : Fin k → Fin k → Int} (hmk : m ≤ k)
    (hdet : (Matrix.of B_act).det ≠ 0) (i : Fin m) :
    0 < normGS B_act hmk i i := by
  rw [normGS_diag]
  have hprod_pos : 0 < ∏ t ∈ Finset.range m, gsSqR B_act t :=
    Finset.prod_pos fun t _ => gsSqR_pos hdet t
  exact div_pos (Real.sqrt_pos.mpr (gsSqR_pos hdet i.val))
    (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hprod_pos _))

theorem normGS_det_eq_one {k m : Nat} {B_act : Fin k → Fin k → Int} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hdet : (Matrix.of B_act).det ≠ 0) :
    (normGS B_act hmk).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (normGS_isUpperTriangular B_act hmk)]
  set P : ℝ := ∏ t ∈ Finset.range m, gsSqR B_act t
  have hP_pos : 0 < P := Finset.prod_pos fun t _ => gsSqR_pos hdet t
  set d : ℝ := P ^ ((1 : ℝ) / (m : ℝ))
  have hd_pos : 0 < d := Real.rpow_pos_of_pos hP_pos _
  have hsq : (∏ i : Fin m, normGS B_act hmk i i) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    have hterm : ∀ i : Fin m, (normGS B_act hmk i i) ^ 2 = gsSqR B_act i.val / d := fun i => by
      rw [normGS_diag, div_pow, Real.sq_sqrt (gsSqR_pos hdet i.val).le, Real.sq_sqrt hd_pos.le]
    rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_div_distrib,
        Fin.prod_univ_eq_prod_range, Finset.prod_const, Finset.card_fin]
    have hdm : d ^ m = P := by
      dsimp only [d]
      rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hP_pos.le,
          show ((1 : ℝ) / (m : ℝ)) * (m : ℝ) = 1 by field_simp [(by exact_mod_cast hm1 : (0 : ℝ) < m).ne'],
          Real.rpow_one]
    rw [hdm, div_self hP_pos.ne']
  have hnn : 0 ≤ ∏ i : Fin m, normGS B_act hmk i i :=
    Finset.prod_nonneg fun i _ => (normGS_diag_pos hmk hdet i).le
  nlinarith only [hsq, hnn]

theorem normGS_abs_det_eq_one {k m : Nat} {B_act : Fin k → Fin k → Int} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hdet : (Matrix.of B_act).det ≠ 0) :
    |(normGS B_act hmk).det| = 1 := by
  rw [normGS_det_eq_one hm1 hmk hdet, abs_one]

/-- Exact upper-triangular integer basis matrix for `p · M_0(zOfPsi psi)` (`col r = p·e_r` for
`r < m - 1`, `col (m - 1) = (psi_0, ..., psi_{m-2}, 1)`), matching `TrialSuperCode.injectSuperRowLastCode`. -/
def superBasisMat (m pv : Nat) (psi : List Nat) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j =>
    if j.val + 1 < m then
      if i = j then (pv : ℤ) else 0
    else
      if i.val + 1 < m then (psi.getD i.val 0 : ℤ) else 1

theorem superBasisMat_isUpperTriangular (m pv : Nat) (psi : List Nat) :
    (superBasisMat m pv psi).IsUpperTriangular := by
  intro i j hij
  have hlt : j.val < i.val := Fin.lt_def.mp hij
  have hj : j.val + 1 < m := by have := i.isLt; omega
  have hne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
  dsimp only [superBasisMat]
  rw [ite_eq_left hj, ite_eq_right hne]

theorem superBasisMat_det {m pv : Nat} (hm1 : 1 ≤ m) (psi : List Nat) :
    (superBasisMat m pv psi).det = (pv : ℤ) ^ (m - 1) := by
  rw [Matrix.det_of_isUpperTriangular (superBasisMat_isUpperTriangular m pv psi)]
  have hlast : (⟨m - 1, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ hlast]
  have h1 : superBasisMat m pv psi ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ = 1 := by
    dsimp only [superBasisMat]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [h1, one_mul]
  have hrest : ∀ i ∈ (Finset.univ : Finset (Fin m)).erase ⟨m - 1, by omega⟩,
      superBasisMat m pv psi i i = (pv : ℤ) := fun i hi => by
    have hne : i.val ≠ m - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hlt : i.val + 1 < m := by have := i.isLt; omega
    dsimp only [superBasisMat]; rw [ite_eq_left hlt, ite_eq_left rfl]
  rw [Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem hlast,
      Finset.card_univ, Fintype.card_fin]

theorem superBasisMat_mulVec_apply {m pv : Nat} (hm1 : 1 ≤ m) (psi : List Nat)
    (u : Fin m → ℤ) (i : Fin m) :
    (superBasisMat m pv psi).mulVec u i =
      if i.val + 1 < m then (pv : ℤ) * u i + (psi.getD i.val 0 : ℤ) * u ⟨m - 1, by omega⟩
      else u ⟨m - 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  set lastIdx : Fin m := ⟨m - 1, by omega⟩
  have hmem : lastIdx ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ hmem]
  have hlast : superBasisMat m pv psi i lastIdx = if i.val + 1 < m then (psi.getD i.val 0 : ℤ) else 1 := by
    dsimp only [superBasisMat, lastIdx]; rw [ite_eq_right (by omega)]
  rw [hlast]
  by_cases hi : i.val + 1 < m
  · rw [ite_eq_left hi, ite_eq_left hi]
    have him : i ∈ (Finset.univ : Finset (Fin m)).erase lastIdx :=
      Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp only [lastIdx] at this; omega, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single i]
    · dsimp only [superBasisMat]; rw [ite_eq_left hi, ite_eq_left rfl]; ring
    · intro j hj hne
      have hjlt : j.val + 1 < m := by
        have hjl := (Finset.mem_erase.mp hj).1
        have : j.val ≠ m - 1 := fun h => hjl (Fin.ext h)
        have := j.isLt; omega
      dsimp only [superBasisMat]; rw [ite_eq_left hjlt, ite_eq_right (Ne.symm hne), zero_mul]
    · intro h; exact absurd him h
  · rw [ite_eq_right hi, ite_eq_right hi, one_mul]
    have hzero : ∑ j ∈ (Finset.univ : Finset (Fin m)).erase lastIdx, superBasisMat m pv psi i j * u j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hjlt : j.val + 1 < m := by
          have hjl := (Finset.mem_erase.mp hj).1
          have : j.val ≠ m - 1 := fun h => hjl (Fin.ext h)
          have := j.isLt; omega
        have hne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
        dsimp only [superBasisMat]; rw [ite_eq_left hjlt, ite_eq_right hne, zero_mul]
    rw [hzero, add_zero]

theorem superBasisMat_mulVec_mem_span {m pv : Nat} (hm1 : 1 ≤ m) (psi : List Nat)
    (u : Fin m → ℤ) :
    ∃ c : ZMod pv, (fun i => ((superBasisMat m pv psi).mulVec u i : ZMod pv)) =
      c • zOfPsi (fun j : Fin m => (psi.getD j.val 0 : ZMod pv)) := by
  refine ⟨(u ⟨m - 1, by omega⟩ : ZMod pv), funext fun i => ?_⟩
  rw [superBasisMat_mulVec_apply hm1 psi u i]
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold zOfPsi
  by_cases hi : i.val + 1 < m
  · rw [ite_eq_left hi, ite_eq_right (by omega : ¬(i.val + 1 = m))]
    push_cast
    simp only [ZMod.natCast_self, zero_mul, zero_add]
    ring
  · rw [ite_eq_right hi, ite_eq_left (by have := i.isLt; omega : i.val + 1 = m), mul_one]

theorem superlattice_span_iff_exists_superBasisMat {m pv : Nat} (hm1 : 1 ≤ m) (hpv : 0 < pv)
    (psi : List Nat) (y : Fin m → ℤ) :
    (∃ c : ZMod pv, (fun i => (y i : ZMod pv)) =
        c • zOfPsi (fun j : Fin m => (psi.getD j.val 0 : ZMod pv))) ↔
      ∃ u : Fin m → ℤ, (superBasisMat m pv psi).mulVec u = y := by
  constructor
  · rintro ⟨c, hc⟩
    have hc_eq : c = (y ⟨m - 1, by omega⟩ : ZMod pv) := by
      have h := congrFun hc ⟨m - 1, by omega⟩
      simp only [Pi.smul_apply, smul_eq_mul] at h
      unfold zOfPsi at h; rw [ite_eq_left (by omega : m - 1 + 1 = m), mul_one] at h
      exact h.symm
    have hdvd : ∀ i : Fin m, i.val + 1 < m → (pv : ℤ) ∣ (y i - (psi.getD i.val 0 : ℤ) * y ⟨m - 1, by omega⟩) := by
      intro i hi
      have h := congrFun hc i
      simp only [Pi.smul_apply, smul_eq_mul] at h
      unfold zOfPsi at h; rw [ite_eq_right (by omega : ¬(i.val + 1 = m)), hc_eq] at h
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [h]; ring
    let u : Fin m → ℤ := fun i =>
      if i.val + 1 < m then (y i - (psi.getD i.val 0 : ℤ) * y ⟨m - 1, by omega⟩) / (pv : ℤ)
      else y ⟨m - 1, by omega⟩
    refine ⟨u, funext fun i => ?_⟩
    rw [superBasisMat_mulVec_apply hm1 psi u i]
    have hulast : u ⟨m - 1, by omega⟩ = y ⟨m - 1, by omega⟩ := by
      dsimp only [u]; rw [ite_eq_right (by omega)]
    rw [hulast]
    by_cases hi : i.val + 1 < m
    · rw [ite_eq_left hi]; dsimp only [u]; rw [ite_eq_left hi]
      obtain ⟨q, hq⟩ := hdvd i hi
      have hpz : (pv : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hpv.ne'
      rw [hq, Int.mul_ediv_cancel_left _ hpz]; linarith only [hq]
    · rw [ite_eq_right hi]
      have hieq : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
      rw [hieq]
  · rintro ⟨u, rfl⟩
    exact superBasisMat_mulVec_mem_span hm1 psi u

theorem superBasisMat_mulVec_injective {m pv : Nat} (hm1 : 1 ≤ m) (hpv : 0 < pv) (psi : List Nat) :
    Function.Injective (superBasisMat m pv psi).mulVec := by
  intro u1 u2 heq
  have hlast : u1 ⟨m - 1, by omega⟩ = u2 ⟨m - 1, by omega⟩ := by
    have h := congrFun heq ⟨m - 1, by omega⟩
    rw [superBasisMat_mulVec_apply hm1, superBasisMat_mulVec_apply hm1] at h
    dsimp only at h
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
    exact h
  funext i
  by_cases hi : i.val + 1 < m
  · have h := congrFun heq i
    rw [superBasisMat_mulVec_apply hm1, superBasisMat_mulVec_apply hm1,
        ite_eq_left hi, ite_eq_left hi, hlast] at h
    have hpz : (pv : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hpv.ne'
    exact mul_left_cancel₀ hpz (by linarith only [h])
  · have hieq : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
    rw [hieq]; exact hlast

-- =====================================================================
-- Section 2: Pure-Math `Step0MathData`, `Step1OutcomeValid`, `Step0Step1MathValid`
-- =====================================================================

/-- Pure-math Step-0 handoff invariant (exact state-free projection of `FullStep1Math.Step0HandoffData`
plus per-suffix Step-0 GSO bound `hsuf_gs`, matching `FullStep0Handoff` and `FullStep0S8Bridge` verbatim). -/
structure Step0MathData (k m detSqFp32 : Nat) (basis : Basis k)
    (B_act : Fin k → Fin k → Int) (D_s0 : Nat → Nat) (η_s0 : ℝ) : Prop where
  hm40      : 40 ≤ m
  hmk       : m ≤ k
  hk1       : 1 ≤ k
  hk65      : k ≤ 65
  hB_lat    : SameRowLat B_act (basisRows basis)
  hB_det    : (Matrix.of B_act).det ≠ 0
  hB_gs     : ∀ l (hl : l < m), gsSqQ B_act l (by omega) ≤ (2 : ℚ) ^ 78
  hB_row    : ∀ r (hr : r < m), rowSqQ B_act r (by omega) ≤ (2 : ℚ) ^ 83
  hdet2m_le : (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ)) ≤ (65 : ℝ) * (2 : ℝ) ^ 66
  hB_bmax   : let det2m := (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))
              ∀ j < m, Real.sqrt (gsSqR B_act j) ≤
                Real.exp ((Submission.Step0.UVecDim65Cert.bmaxLogBound m : ℝ) /
                  (Submission.Step0.UVecDim65Cert.SCALE : ℝ)) * Real.sqrt det2m
  hsuf_prod : ∀ T : ℝ, 0 < T →
              let det2m := (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))
              (∏ j : Fin m, (1 + Real.sqrt (gsSqR B_act j.val) / (Real.sqrt det2m * T))) ≤
                ∏ j : Fin m, (1 + (step0SuffixR (m - j.val) * (10065 / 10000 : ℝ)) / T)
  hpref     : let det2m := (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))
              det2m ≤ (|(basis.det : ℝ)|) ^ ((2 : ℝ) / (k : ℝ))
  hdet_lo   : 2 ^ 32 ≤ detSqFp32
  hdet_hi   : detSqFp32 < 2 ^ 105
  hdet_lb   : (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ)) * (2 : ℝ) ^ 32 <
                ((detSqFp32 + 1 : Nat) : ℝ)
  hdet_ub   : (detSqFp32 : ℝ) ≤ (10001 / 10000 : ℝ) *
                (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ)) * (2 : ℝ) ^ 32
  hη_0      : 0 ≤ η_s0
  hη_1      : η_s0 ≤ 1 / (2 : ℝ) ^ 36
  hD_pos    : ∀ i < m, 0 < D_s0 i
  hD_hi     : ∀ i < m, (D_s0 i : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + η_s0) * gsSqR B_act i
  hT_lt     : certifiedTSq m 384 D_s0 < 2 ^ 120

/-- Pure-math `Step1Outcome` contract matching `FullStep1Bridge.fullStep1_trial_spec` on the
real superlattice `M_0(zOfPsi psiZ)` (`TrialSuperCode.injectSuperRowLastCode`, `#282`/`#287`)! -/
def Step1OutcomeValid {k m detSqFp32 : Nat} (hmk : m ≤ k) (B_act : Fin k → Fin k → Int)
    (isHeavy : Bool) (pIdx s0Fp32 : Nat) (psi : List Nat) (out : Step1Outcome m) : Prop :=
  let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
  let sp := Nat.log2 e.val - 3
  let pFp32 := (e.val * 2 ^ 32) / 2 ^ sp
  let sTopSq := computeSTopSqModel pFp32 s0Fp32 detSqFp32
  let psiZ : Fin m → ZMod e.val := fun j => (psi.getD j.val 0 : ZMod e.val)
  let B_norm : Matrix (Fin m) (Fin m) ℝ := normGS B_act hmk
  match out with
  | .hit => True
  | .abort =>
    ∃ y : Fin m → ℤ, y ≠ 0 ∧ primalSuperlatticeMem e.val (zOfPsi psiZ) y ∧
      Submission.Math.GaussianPoisson.vecSqNorm (((1 : ℝ) / (e.val : ℝ)) • B_norm.mulVec (liftZ y)) ≤
        ((1251 : ℝ) / 10000) ^ 2
  | .ready M_b D_b dShift M_k P_k isShort =>
    (∀ j < m, KleinParamDomOk (P_k j)) ∧
    dShift < 2 ^ 20 ∧
    (2 * (sTopSq * 2 ^ 352)) / 2 ^ dShift < 2 ^ 41 ∧
    (∀ j : Fin m, 0 < D_b j ∧ D_b j < 2 ^ 42) ∧
    (∀ r j : Fin m, r < j → -(2 ^ 63 : Int) ≤ M_b j r ∧ M_b j r < 2 ^ 63) ∧
    (∀ l, 1 ≤ l → l ≤ towerLevels isHeavy →
      let d := towerLevelDesc m isHeavy l
      let csSq := levelCsSqModel sTopSq dShift (towerLevels isHeavy) (towerTopShift isHeavy) l d.shift
      wordsPerVec (initParams M_b D_b csSq).B ≤ towerSlotWords isHeavy) ∧
    ∃ (U : Matrix (Fin m) (Fin m) ℤ) (hKlein : KleinNDParamValid m M_k P_k),
      |U.det| = 1 ∧
      let B_sup : Matrix (Fin m) (Fin m) ℝ :=
        ((1 : ℝ) / (e.val : ℝ)) • (B_norm * ((superBasisMat m e.val psi * Uᵀ).map Int.cast))
      let s0_real : ℝ := hKlein.s_top / (8 * Real.sqrt 2)
      (∀ w : Fin m → ℤ,
        Submission.Babai.gsNorm hKlein.r hKlein.mu w ^ 2 =
          Submission.Math.GaussianPoisson.vecSqNorm (B_sup.mulVec (liftZ w))) ∧
      (Real.sqrt (999 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ≤ s0_real ∧
        s0_real ≤ Real.sqrt (1001 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32)) ∧
      (∀ l, 1 ≤ l → l ≤ towerLevels isHeavy →
        let d := towerLevelDesc m isHeavy l
        let csSq := levelCsSqModel sTopSq dShift (towerLevels isHeavy) (towerTopShift isHeavy) l d.shift
        let s_l := Real.sqrt 2 ^ l * s0_real
        ∀ v : Fin m → ℤ,
          Submission.Math.GaussianPoisson.vecSqNorm (B_sup.mulVec (liftZ v)) ≤
            ((18 / 20 : ℝ) * Real.sqrt (m : ℝ) * (s_l / ((2 ^ d.shift : Nat) : ℝ))) ^ 2 →
          (∑ j : Fin m, (v j).natAbs) ≤ 2 ^ 60 ∧
          ∃ p : (initParams M_b D_b csSq).PackedVec,
            (initParams M_b D_b csSq).encode v = some p ∧
            (initParams M_b D_b csSq).decodeFast p = some v ∧
            (initParams M_b D_b csSq).decodeCanonical p = some v) ∧
      (∀ w z : Fin m → ℤ, z ≠ 0 →
        B_sup.mulVec (liftZ w) = B_norm.mulVec (liftZ z) →
        Submission.Math.GaussianPoisson.vecSqNorm (B_norm.mulVec (liftZ z)) ≤
          (9999999 / 10000000 : ℝ) * ((2951135 : ℝ) / 1000000) ^ 2 →
        isShort w = true)

/-- **Master Pure-Math Contract (`Step0Step1MathValid`):**
Holds trivially when `C.step0Outcome = .solved`. When `.active m detSqFp32`, asserts Step-0 handoff
invariants (`Step0MathData`) plus Step-1 trial validity (`Step1OutcomeValid`) matching
`FullStep0Handoff`, `FullStep0S8Bridge`, and `FullStep1Bridge.fullStep1_trial_spec` verbatim. -/
def Step0Step1MathValid {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis) : Prop :=
  match C.step0Outcome with
  | .solved => True
  | .active m detSqFp32 =>
    ∃ hmk : m ≤ k, k ≤ p ∧ p ≤ 65 ∧
    ContractTowerValid C m detSqFp32 ∧
    ∃ (B_act : Fin k → Fin k → Int) (D_s0 : Nat → Nat) (η_s0 : ℝ),
      Step0MathData k m detSqFp32 basis B_act D_s0 η_s0 ∧
      ∀ (isHeavy : Bool) (pIdx s0Fp32 : Nat) (psi : List Nat),
        pIdx < 144 →
        (isHeavy = false → pIdx < 18) →
        (dimParams m).s0LightFp32 ≤ s0Fp32 → s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28 →
        psi.length = m → (∃ x ∈ psi, x ≠ 0) →
        (∀ x ∈ psi, x < (prothPrimeTable.getD pIdx ⟨1, 6, 3⟩).val) →
        Step1OutcomeValid (detSqFp32 := detSqFp32) hmk B_act isHeavy pIdx s0Fp32 psi
          (C.step1Outcome m isHeavy pIdx s0Fp32 psi)

theorem Step0Step1MathValid.toContractTowerValid {p k m detSqFp32 : Nat} {image : Image}
    {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    (hSt0 : C.step0Outcome = .active m detSqFp32)
    (hV : Step0Step1MathValid C) : ContractTowerValid C m detSqFp32 := by
  unfold Step0Step1MathValid at hV; rw [hSt0] at hV
  rcases hV with ⟨_, _, _, hCV, _⟩; exact hCV

-- =====================================================================
-- Section 3: Exact `FlagBridge.towerLvlMem` Coset Geometry
-- =====================================================================

private theorem cShift_le_shift {m l : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    (isHeavy : Bool) (hl1 : 1 ≤ l) (hlL : l ≤ towerLevels isHeavy) :
    (towerLevelDesc m isHeavy l).cShift ≤ (towerLevelDesc m isHeavy l).shift := by
  have ht := towerLevelDesc_transitions ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
  simpa only [show 40 + (m - 40) = m by omega, show (l - 1) + 1 = l by omega] using ht.2.2.1

private theorem int_ediv_add_of_dvd {a b d : Int} (hd : 0 < d) (ha : d ∣ a) (hb : d ∣ b) :
    (a + b) / d = a / d + b / d := by
  rcases ha with ⟨q1, rfl⟩; rcases hb with ⟨q2, rfl⟩
  rw [← mul_add, Int.mul_ediv_cancel_left _ hd.ne', Int.mul_ediv_cancel_left _ hd.ne',
      Int.mul_ediv_cancel_left _ hd.ne']

private theorem int_ediv_sub_of_dvd {a b d : Int} (hd : 0 < d) (ha : d ∣ a) (hb : d ∣ b) :
    (a - b) / d = a / d - b / d := by
  rcases ha with ⟨q1, rfl⟩; rcases hb with ⟨q2, rfl⟩
  rw [← mul_sub, Int.mul_ediv_cancel_left _ hd.ne', Int.mul_ediv_cancel_left _ hd.ne',
      Int.mul_ediv_cancel_left _ hd.ne']

/-- Zero vector belongs to `towerLvlMem`. -/
theorem towerLvlMem_zero {m : Nat} {isHeavy : Bool} {alphas : Fin 3 → Nat} (lvl : Nat) :
    towerLvlMem m isHeavy alphas lvl (fun _ => 0) := by
  unfold towerLvlMem; split_ifs
  · intro _; exact dvd_zero _
  · refine ⟨fun _ => dvd_zero _, fun b _ _ => ?_⟩
    unfold flagMatVec
    simp only [Int.zero_ediv, mul_zero, Finset.sum_const_zero, Int.zero_emod]

/-- Closure of `towerLvlMem` under addition (`40 ≤ m ≤ 65`). -/
theorem towerLvlMem_add {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    {isHeavy : Bool} {alphas : Fin 3 → Nat} {lvl : Nat}
    {u v : Fin m → Int}
    (hu : towerLvlMem m isHeavy alphas lvl u) (hv : towerLvlMem m isHeavy alphas lvl v) :
    towerLvlMem m isHeavy alphas lvl (fun j => u j + v j) := by
  unfold towerLvlMem at hu hv ⊢
  by_cases htop : towerLevels isHeavy < lvl
  · rw [ite_eq_left htop] at hu hv ⊢
    intro j; exact dvd_add (hu j) (hv j)
  · rw [ite_eq_right htop] at hu hv ⊢
    by_cases h2 : 2 ≤ lvl
    · rw [ite_eq_left h2] at hu hv ⊢
      have hcle := cShift_le_shift hm40 hm65 isHeavy (show 1 ≤ lvl - 1 by omega) (by omega)
      have hd_pow : (2 ^ (towerLevelDesc m isHeavy (lvl - 1)).cShift : Int) ∣
          (2 ^ (towerLevelDesc m isHeavy (lvl - 1)).shift : Int) :=
        pow_dvd_pow (2 : Int) hcle
      refine ⟨fun j => dvd_add (hu.1 j) (hv.1 j), fun b hb1 hb2 => ?_⟩
      have hdiv_eq : (fun j : Fin m => (u j + v j) / (2 ^ (towerLevelDesc m isHeavy (lvl - 1)).cShift : Int)) =
          fun j : Fin m => u j / (2 ^ (towerLevelDesc m isHeavy (lvl - 1)).cShift : Int) +
                           v j / (2 ^ (towerLevelDesc m isHeavy (lvl - 1)).cShift : Int) :=
        funext fun j => int_ediv_add_of_dvd (by positivity) (hd_pow.trans (hu.1 j)) (hd_pow.trans (hv.1 j))
      rw [hdiv_eq, flagMatVec_add]; have h1 := hu.2 b hb1 hb2; have h2' := hv.2 b hb1 hb2; omega
    · rw [ite_eq_right h2]; trivial

/-- Closure of `towerLvlMem` under subtraction (`40 ≤ m ≤ 65`). -/
theorem towerLvlMem_sub {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    {isHeavy : Bool} {alphas : Fin 3 → Nat} {lvl : Nat}
    {u v : Fin m → Int}
    (hu : towerLvlMem m isHeavy alphas lvl u) (hv : towerLvlMem m isHeavy alphas lvl v) :
    towerLvlMem m isHeavy alphas lvl (fun j => u j - v j) := by
  unfold towerLvlMem at hu hv ⊢
  by_cases htop : towerLevels isHeavy < lvl
  · rw [ite_eq_left htop] at hu hv ⊢
    intro j; exact dvd_sub (hu j) (hv j)
  · rw [ite_eq_right htop] at hu hv ⊢
    by_cases h2 : 2 ≤ lvl
    · rw [ite_eq_left h2] at hu hv ⊢
      have hcle := cShift_le_shift hm40 hm65 isHeavy (show 1 ≤ lvl - 1 by omega) (by omega)
      have hd_pow : (2 ^ (towerLevelDesc m isHeavy (lvl - 1)).cShift : Int) ∣
          (2 ^ (towerLevelDesc m isHeavy (lvl - 1)).shift : Int) :=
        pow_dvd_pow (2 : Int) hcle
      refine ⟨fun j => dvd_sub (hu.1 j) (hv.1 j), fun b hb1 hb2 => ?_⟩
      have hdiv_eq : (fun j : Fin m => (u j - v j) / (2 ^ (towerLevelDesc m isHeavy (lvl - 1)).cShift : Int)) =
          fun j : Fin m => u j / (2 ^ (towerLevelDesc m isHeavy (lvl - 1)).cShift : Int) -
                           v j / (2 ^ (towerLevelDesc m isHeavy (lvl - 1)).cShift : Int) :=
        funext fun j => int_ediv_sub_of_dvd (by positivity) (hd_pow.trans (hu.1 j)) (hd_pow.trans (hv.1 j))
      have hsub_mv : ∀ T (a b : Fin m → Int) bIdx,
          flagMatVec m T (fun i => a i - b i) bIdx = flagMatVec m T a bIdx - flagMatVec m T b bIdx := by
        intro T a b bIdx; unfold flagMatVec; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hdiv_eq, hsub_mv]; have h1 := hu.2 b hb1 hb2; have h2' := hv.2 b hb1 hb2; omega
    · rw [ite_eq_right h2]; trivial

/-- Sublattice nesting `M_{lvl} ⊆ M_{lvl-1}` for all `1 ≤ lvl ≤ towerLevels isHeavy` (`40 ≤ m ≤ 65`). -/
theorem towerLvlMem_mono {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    {isHeavy : Bool} {alphas : Fin 3 → Nat} {l : Nat}
    (hl1 : 1 ≤ l) (hlL : l ≤ towerLevels isHeavy) {w : Fin m → Int}
    (hw : towerLvlMem m isHeavy alphas (l + 1) w) :
    towerLvlMem m isHeavy alphas l w := by
  unfold towerLvlMem at hw ⊢
  have htr_all := towerLevelDesc_transitions ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
  simp only [show 40 + (m - 40) = m by omega, show (l - 1) + 1 = l by omega] at htr_all
  have hnot_top0 : ¬(towerLevels isHeavy < l) := by omega
  rw [ite_eq_right hnot_top0]
  have hmv_even : ∀ T (v : Fin m → Int) bIdx, (∀ j, (2 : Int) ∣ v j) → flagMatVec m T v bIdx % 2 = 0 := by
    intro T v bIdx hd; unfold flagMatVec
    have hsum_dvd : (2 : Int) ∣ ∑ i : Fin m, (if (T i.val).testBit bIdx then (1 : Int) else 0) * v i :=
      Finset.dvd_sum fun i _ => by
        split_ifs
        · rw [one_mul]; exact hd i
        · rw [zero_mul]; exact dvd_zero 2
    exact Int.emod_eq_zero_of_dvd hsum_dvd
  by_cases htop1 : towerLevels isHeavy < l + 1
  · rw [ite_eq_left htop1] at hw
    have hl_eq : l = towerLevels isHeavy := by omega
    have h2 : 2 ≤ l := by
      cases isHeavy
      · change l = 11 at hl_eq; omega
      · change l = 13 at hl_eq; omega
    rw [ite_eq_left h2]
    have htopE := htr_all.2.2.2.2.2.1 hl_eq
    have htr := htr_all.2.2.2.2.2.2 (by omega)
    have hshift_eq : (towerLevelDesc m isHeavy (l - 1)).shift + 1 = towerTopShift isHeavy := by
      rcases htr with ⟨_, _, _, hdpSh, _⟩ | ⟨_, hdpSh, _, _⟩ <;> omega
    refine ⟨fun j => (pow_dvd_pow (2 : Int) (by omega : (towerLevelDesc m isHeavy (l - 1)).shift ≤ towerTopShift isHeavy)).trans (hw j),
      fun b _ _ => ?_⟩
    have hdvd2 : ∀ j : Fin m, (2 : Int) ∣ w j / (2 ^ (towerLevelDesc m isHeavy (l - 1)).cShift : Int) := fun j => by
      rcases hw j with ⟨q, hq⟩
      rcases htr with ⟨_, hcSh, _, _, _⟩ | ⟨_, _, hcSh, _⟩
      · refine ⟨q, ?_⟩
        have hcsh1 : (towerLevelDesc m isHeavy (l - 1)).cShift + 1 = towerTopShift isHeavy := by omega
        rw [hq, ← hcsh1, pow_succ, mul_assoc,
            Int.mul_ediv_cancel_left _ (by positivity : (2 ^ (towerLevelDesc m isHeavy (l - 1)).cShift : Int) ≠ 0)]
      · refine ⟨2 * q, ?_⟩
        have hcsh2 : (towerLevelDesc m isHeavy (l - 1)).cShift + 2 = towerTopShift isHeavy := by omega
        rw [hq, ← hcsh2, pow_add, show (2 : Int) ^ 2 = 4 by norm_num,
            show (2 ^ (towerLevelDesc m isHeavy (l - 1)).cShift : Int) * 4 * q =
              (2 ^ (towerLevelDesc m isHeavy (l - 1)).cShift : Int) * (2 * (2 * q)) by ring,
            Int.mul_ediv_cancel_left _ (by positivity)]
    exact hmv_even _ _ b hdvd2
  · rw [ite_eq_right htop1, ite_eq_left (by omega : 2 ≤ l + 1)] at hw
    by_cases h2 : 2 ≤ l
    · rw [ite_eq_left h2]
      have htr := htr_all.2.2.2.2.2.2 (by omega)
      simp only [Nat.add_sub_cancel] at hw
      rcases htr with ⟨hcyc, hcSh, hhi, hdpSh, hsh⟩ | ⟨hsh, hdpSh, hcSh, hlo⟩
      · refine ⟨fun j => (pow_dvd_pow (2 : Int) (by rcases hsh with hs | hs <;> omega : (towerLevelDesc m isHeavy (l - 1)).shift ≤ (towerLevelDesc m isHeavy l).shift)).trans (hw.1 j),
          fun b hb1 hb2 => ?_⟩
        simp only [hcyc, hcSh] at hw
        exact hw.2 b (by have hlt := htr_all.1; omega) hb2
      · refine ⟨fun j => (pow_dvd_pow (2 : Int) (by omega : (towerLevelDesc m isHeavy (l - 1)).shift ≤ (towerLevelDesc m isHeavy l).shift)).trans (hw.1 j),
          fun b _ _ => ?_⟩
        have hdvd2 : ∀ j : Fin m, (2 : Int) ∣ w j / (2 ^ (towerLevelDesc m isHeavy (l - 1)).cShift : Int) := fun j => by
          rcases hw.1 j with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          rw [hq, hsh, ← hcSh, pow_succ, mul_assoc,
              Int.mul_ediv_cancel_left _ (by positivity : (2 ^ (towerLevelDesc m isHeavy (l - 1)).cShift : Int) ≠ 0)]
        exact hmv_even _ _ b hdvd2
    · rw [ite_eq_right h2]; trivial

-- =====================================================================
-- Section 4: Exact `FlagBridge.towerLvlMem` Coset Representatives
-- =====================================================================

private theorem towerLevelDesc_extra :
    ∀ kIdx : Fin 26, ∀ isHeavy : Bool, ∀ lIdx : Fin (towerLevels isHeavy),
      let m := 40 + kIdx.val
      let l := lIdx.val + 1
      let d := towerLevelDesc m isHeavy l
      d.a = d.loBits + (m - d.hiStart) ∧
      d.a ≤ 63 ∧
      d.hiStart ≤ m ∧
      (d.shift = d.cShift + 1 → d.loBits = 0) ∧
      (l = 1 → d.cShift = 0 ∧ d.shift = 0 ∧ d.hiStart = m) ∧
      (1 < l → (towerLevelDesc m isHeavy (l - 1)).cShift + 1 = d.cShift → d.hiStart = m) := by
  decide

private theorem int_emod2_eq_of_zmod2 {z : Int} {u : ZMod 2} (h : (z : ZMod 2) = u) :
    z % 2 = (u.val : Int) := by
  fin_cases u
  · have hdvd : (2 : Int) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp h
    exact Int.emod_eq_zero_of_dvd hdvd
  · have hsub : ((z - 1 : Int) : ZMod 2) = 0 := by
      push_cast; rw [h]; exact sub_self (1 : ZMod 2)
    have hdvd : (2 : Int) ∣ (z - 1) := (ZMod.intCast_zmod_eq_zero_iff_dvd (z - 1) 2).mp hsub
    have hmod := Int.emod_eq_zero_of_dvd hdvd
    change z % 2 = 1; omega

private theorem s12MatrixF2_mulVec_surjective {m low α : Nat}
    (hf : Irreducible (gf2Poly m low)) (hlow : low < 2 ^ m) (hα0 : α ≠ 0) (hα : α < 2 ^ m) :
    Function.Surjective (Matrix.mulVec (s12MatrixF2 m low α)) :=
  (Finite.injective_iff_bijective.mp (s12MatrixF2_mulVec_injective hf hlow hα0 hα)).surjective

private noncomputable def s12SolveInt {m low α : Nat}
    (hf : Irreducible (gf2Poly m low)) (hlow : low < 2 ^ m) (hα0 : α ≠ 0) (hα : α < 2 ^ m)
    (y : Fin m → ZMod 2) : Fin m → Int :=
  fun i => ((s12MatrixF2_mulVec_surjective hf hlow hα0 hα y).choose i).val

private theorem s12SolveInt_flagMatVec_mod2 {m low α : Nat} (hm : 1 ≤ m)
    (hf : Irreducible (gf2Poly m low)) (hlow : low < 2 ^ m) (hα0 : α ≠ 0) (hα : α < 2 ^ m)
    (y : Fin m → ZMod 2) (b : Fin m) :
    flagMatVec m (gf2kTable m low α) (s12SolveInt hf hlow hα0 hα y) b.val % 2 = (y b).val := by
  apply int_emod2_eq_of_zmod2
  rw [flagMatVec_zmod2_eq_s12 hm hlow hα]
  have hcast : (fun i : Fin m => (s12SolveInt hf hlow hα0 hα y i : ZMod 2)) =
      (s12MatrixF2_mulVec_surjective hf hlow hα0 hα y).choose := by
    funext i; dsimp only [s12SolveInt]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hcast]
  exact congrFun (s12MatrixF2_mulVec_surjective hf hlow hα0 hα y).choose_spec b

private theorem s12SolveInt_zero {m low α : Nat}
    (hf : Irreducible (gf2Poly m low)) (hlow : low < 2 ^ m) (hα0 : α ≠ 0) (hα : α < 2 ^ m) :
    s12SolveInt hf hlow hα0 hα 0 = fun _ => 0 := by
  have hspec := (s12MatrixF2_mulVec_surjective hf hlow hα0 hα 0).choose_spec
  have hmul0 : Matrix.mulVec (s12MatrixF2 m low α) (0 : Fin m → ZMod 2) = 0 := Matrix.mulVec_zero _
  have heq := s12MatrixF2_mulVec_injective hf hlow hα0 hα (hspec.trans hmul0.symm)
  funext i; dsimp only [s12SolveInt]; rw [heq]; rfl

private theorem tower_s12_params {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65) :
    Irreducible (gf2Poly m (s12PolyLow m)) ∧ s12PolyLow m < 2 ^ m := by
  have hpoly_eq : s12PolyLow m = s12LowU32 m := by
    have h := s12PolyLow_eq_flagHom ⟨m - 40, by omega⟩
    simpa only [show 40 + (m - 40) = m by omega] using h
  have hpoly_lt30 : s12PolyLow m < 2 ^ 30 := by
    have h := s12PolyLow_lt_pow30 ⟨m - 40, by omega⟩
    simpa only [show 40 + (m - 40) = m by omega] using h
  refine ⟨by rw [hpoly_eq]; exact (s12_poly_irreducible m hm40 hm65).1,
    lt_of_lt_of_le hpoly_lt30 (Nat.pow_le_pow_right (by decide) (by omega))⟩

private theorem tower_alpha_bounds {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    {isHeavy : Bool} {alphas : Fin 3 → Nat}
    (hAlpha : ∀ c : Fin 3, c.val < (if isHeavy then 3 else 2) → 0 < alphas c ∧ alphas c < 2 ^ m)
    {l : Nat} (hl1 : 1 ≤ l) (hlL : l ≤ towerLevels isHeavy) :
    let d := towerLevelDesc m isHeavy l
    let cFin : Fin 3 := ⟨d.cycIdx % 3, Nat.mod_lt _ (by decide)⟩
    alphas cFin ≠ 0 ∧ alphas cFin < 2 ^ m := by
  have htr := towerLevelDesc_transitions ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
  simp only [show 40 + (m - 40) = m by omega, show (l - 1) + 1 = l by omega] at htr
  have hcyc3 : (towerLevelDesc m isHeavy l).cycIdx < 3 := by
    have hcy := htr.2.2.2.1; cases isHeavy <;> (simp only [↓reduceIte, Bool.false_eq_true] at hcy; omega)
  have hmod : (towerLevelDesc m isHeavy l).cycIdx % 3 = (towerLevelDesc m isHeavy l).cycIdx :=
    Nat.mod_eq_of_lt hcyc3
  have ha := hAlpha ⟨(towerLevelDesc m isHeavy l).cycIdx % 3, Nat.mod_lt _ (by decide)⟩
    (by dsimp only; rw [hmod]; exact htr.2.2.2.1)
  exact ⟨by omega, ha.2⟩

/-- Explicit coset representative `rep(l, c) ∈ M_l` with `flagPhiBits = c` for every
`40 ≤ m ≤ 65`, `1 ≤ l ≤ towerLevels isHeavy`, and `c < 2^{a_l}`. -/
noncomputable def towerLvlMem_rep (m : Nat) (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    (isHeavy : Bool) (alphas : Fin 3 → Nat)
    (hAlpha : ∀ c : Fin 3, c.val < (if isHeavy then 3 else 2) → 0 < alphas c ∧ alphas c < 2 ^ m)
    (l : Nat) (hl1 : 1 ≤ l) (hlL : l ≤ towerLevels isHeavy)
    (c : Fin (2 ^ (towerLevelDesc m isHeavy l).a)) : Fin m → Int :=
  let d := towerLevelDesc m isHeavy l
  let cFin : Fin 3 := ⟨d.cycIdx % 3, Nat.mod_lt _ (by decide)⟩
  let hP := tower_s12_params hm40 hm65
  let hA := tower_alpha_bounds hm40 hm65 hAlpha hl1 hlL
  let T := gf2kTable m (s12PolyLow m) (alphas cFin)
  let y0 : Fin m → ZMod 2 := fun b => if b.val < d.loBits ∧ c.val.testBit b.val then 1 else 0
  let v0 : Fin m → Int := s12SolveInt hP.1 hP.2 hA.1 hA.2 y0
  let y1 : Fin m → ZMod 2 := fun b =>
    if d.hiStart ≤ b.val then
      (if c.val.testBit (d.loBits + (b.val - d.hiStart)) then (1 : ZMod 2) else 0) +
        ((flagMatVec m T v0 b.val / 2 : Int) : ZMod 2)
    else 0
  let v1 : Fin m → Int := s12SolveInt hP.1 hP.2 hA.1 hA.2 y1
  fun j => (2 ^ d.cShift : Int) * (v0 j + 2 * v1 j)

theorem towerLvlMem_rep_mem {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    {isHeavy : Bool} {alphas : Fin 3 → Nat}
    (hAlpha : ∀ c : Fin 3, c.val < (if isHeavy then 3 else 2) → 0 < alphas c ∧ alphas c < 2 ^ m)
    {l : Nat} (hl1 : 1 ≤ l) (hlL : l ≤ towerLevels isHeavy)
    (c : Fin (2 ^ (towerLevelDesc m isHeavy l).a)) :
    towerLvlMem m isHeavy alphas (l + 1) (towerLvlMem_rep m hm40 hm65 isHeavy alphas hAlpha l hl1 hlL c) := by
  have htr := towerLevelDesc_transitions ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
  have hex := towerLevelDesc_extra ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
  simp only [show 40 + (m - 40) = m by omega, show (l - 1) + 1 = l by omega] at htr hex
  let d := towerLevelDesc m isHeavy l
  let cFin : Fin 3 := ⟨d.cycIdx % 3, Nat.mod_lt _ (by decide)⟩
  have hP := tower_s12_params hm40 hm65
  have hA := tower_alpha_bounds hm40 hm65 hAlpha hl1 hlL
  let T := gf2kTable m (s12PolyLow m) (alphas cFin)
  let y0 : Fin m → ZMod 2 := fun b => if b.val < d.loBits ∧ c.val.testBit b.val then 1 else 0
  let v0 : Fin m → Int := s12SolveInt hP.1 hP.2 hA.1 hA.2 y0
  let y1 : Fin m → ZMod 2 := fun b =>
    if d.hiStart ≤ b.val then
      (if c.val.testBit (d.loBits + (b.val - d.hiStart)) then (1 : ZMod 2) else 0) +
        ((flagMatVec m T v0 b.val / 2 : Int) : ZMod 2)
    else 0
  let v1 : Fin m → Int := s12SolveInt hP.1 hP.2 hA.1 hA.2 y1
  have hv0_zero_of_lo0 : d.loBits = 0 → v0 = fun _ => 0 := fun hlo0 => by
    have hy0 : y0 = 0 := funext fun b => by dsimp only [y0]; simp only [hlo0, Nat.not_lt_zero, false_and, ↓reduceIte]; rfl
    dsimp only [v0]; rw [hy0]; exact s12SolveInt_zero hP.1 hP.2 hA.1 hA.2
  unfold towerLvlMem towerLvlMem_rep
  dsimp only
  by_cases htop : towerLevels isHeavy < l + 1
  · rw [ite_eq_left htop]
    have htopE := htr.2.2.2.2.2.1 (by omega)
    have hv0z := hv0_zero_of_lo0 htopE.2.2
    intro j
    have hv0j : v0 j = 0 := congrFun hv0z j
    change (2 ^ towerTopShift isHeavy : Int) ∣ (2 ^ d.cShift : Int) * (v0 j + 2 * v1 j)
    rw [hv0j, zero_add, ← htopE.1, ← htopE.2.1, pow_succ]
    exact ⟨v1 j, by ring⟩
  · rw [ite_eq_right htop, ite_eq_left (by omega : 2 ≤ l + 1)]
    simp only [Nat.add_sub_cancel]
    have hpos : (0 : Int) < (2 ^ d.cShift : Int) := by positivity
    refine ⟨fun j => ?_, fun b hb1 hb2 => ?_⟩
    · change (2 ^ d.shift : Int) ∣ (2 ^ d.cShift : Int) * (v0 j + 2 * v1 j)
      by_cases hsh : d.shift = d.cShift
      · rw [hsh]; exact ⟨v0 j + 2 * v1 j, rfl⟩
      · have hsh1 : d.shift = d.cShift + 1 := by
          dsimp only [d] at hsh ⊢
          by_cases hl1' : l = 1
          · have := hex.2.2.2.2.1 hl1'; omega
          · rcases htr.2.2.2.2.2.2 (by omega) with ⟨_, _, _, _, hs | hs⟩ | ⟨hs, _, _, _⟩ <;> omega
        have hv0z := hv0_zero_of_lo0 (hex.2.2.2.1 hsh1)
        have hv0j : v0 j = 0 := congrFun hv0z j
        rw [hv0j, zero_add, hsh1, pow_succ]
        exact ⟨v1 j, by ring⟩
    · have hdiv : (fun j : Fin m => ((2 ^ d.cShift : Int) * (v0 j + 2 * v1 j)) / (2 ^ d.cShift : Int)) =
          fun j => v0 j + 2 * v1 j := funext fun j => Int.mul_ediv_cancel_left _ hpos.ne'
      change flagMatVec m T (fun j => ((2 ^ d.cShift : Int) * (v0 j + 2 * v1 j)) / (2 ^ d.cShift : Int)) b % 2 = 0
      rw [hdiv, flagMatVec_add, flagMatVec_mul_two]
      have hm0 := s12SolveInt_flagMatVec_mod2 (by omega) hP.1 hP.2 hA.1 hA.2 y0 ⟨b, hb2⟩
      have hnotlt : ¬(b < d.loBits) := by dsimp only [d]; omega
      have hy0b : y0 ⟨b, hb2⟩ = 0 := by
        dsimp only [y0]; rw [ite_eq_right (fun h => hnotlt h.1)]
      rw [hy0b] at hm0; change flagMatVec m T v0 b % 2 = 0 at hm0; omega

theorem towerLvlMem_rep_cos {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    {isHeavy : Bool} {alphas : Fin 3 → Nat}
    (hAlpha : ∀ c : Fin 3, c.val < (if isHeavy then 3 else 2) → 0 < alphas c ∧ alphas c < 2 ^ m)
    {l : Nat} (hl1 : 1 ≤ l) (hlL : l ≤ towerLevels isHeavy)
    (c : Fin (2 ^ (towerLevelDesc m isHeavy l).a)) :
    let d := towerLevelDesc m isHeavy l
    let T := gf2kTable m (s12PolyLow m) (alphas ⟨d.cycIdx % 3, Nat.mod_lt _ (by decide)⟩)
    (flagPhiBits m T (towerLvlMem_rep m hm40 hm65 isHeavy alphas hAlpha l hl1 hlL c)
      d.cShift d.loBits d.hiStart).toNat = c.val := by
  intro d T
  have htr := towerLevelDesc_transitions ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
  have hex := towerLevelDesc_extra ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
  simp only [show 40 + (m - 40) = m by omega, show (l - 1) + 1 = l by omega] at htr hex
  set cFin : Fin 3 := ⟨d.cycIdx % 3, Nat.mod_lt _ (by decide)⟩
  have hP := tower_s12_params hm40 hm65
  have hA := tower_alpha_bounds hm40 hm65 hAlpha hl1 hlL
  set y0 : Fin m → ZMod 2 := fun b => if b.val < d.loBits ∧ c.val.testBit b.val then 1 else 0
  set v0 : Fin m → Int := s12SolveInt hP.1 hP.2 hA.1 hA.2 y0
  set y1 : Fin m → ZMod 2 := fun b =>
    if d.hiStart ≤ b.val then
      (if c.val.testBit (d.loBits + (b.val - d.hiStart)) then (1 : ZMod 2) else 0) +
        ((flagMatVec m T v0 b.val / 2 : Int) : ZMod 2)
    else 0
  set v1 : Fin m → Int := s12SolveInt hP.1 hP.2 hA.1 hA.2 y1
  have hpos : (0 : Int) < (2 ^ d.cShift : Int) := by positivity
  have hdiv : (fun j : Fin m => towerLvlMem_rep m hm40 hm65 isHeavy alphas hAlpha l hl1 hlL c j / (2 ^ d.cShift : Int)) =
      fun j => v0 j + 2 * v1 j := funext fun j => by
    unfold towerLvlMem_rep; exact Int.mul_ediv_cancel_left _ hpos.ne'
  have hbv : flagPhiBits m T (towerLvlMem_rep m hm40 hm65 isHeavy alphas hAlpha l hl1 hlL c)
      d.cShift d.loBits d.hiStart = BitVec.ofNat 64 c.val := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
    unfold flagPhiBits
    rw [mkBv64_getLsbD _ hi, hdiv]
    by_cases hlo : i < d.loBits
    · simp only [hlo, ↓reduceIte]
      have hlo_le : d.loBits ≤ m := le_trans htr.1 hex.2.2.1
      have him : i < m := by omega
      rw [flagMatVec_add, flagMatVec_mul_two]
      have hm0 := s12SolveInt_flagMatVec_mod2 (by omega) hP.1 hP.2 hA.1 hA.2 y0 ⟨i, him⟩
      change flagMatVec m T v0 i % 2 = (y0 ⟨i, him⟩).val at hm0
      by_cases hbit : c.val.testBit i = true
      · have hy : y0 ⟨i, him⟩ = 1 := by dsimp only [y0]; simp only [hlo, hbit, and_self, ↓reduceIte]
        rw [hy] at hm0; rw [hbit]; exact decide_eq_true (by change flagMatVec m T v0 i % 2 = 1 at hm0; omega)
      · have hbf : c.val.testBit i = false := Bool.eq_false_iff.mpr hbit
        have hy : y0 ⟨i, him⟩ = 0 := by dsimp only [y0]; simp only [hlo, hbf, Bool.false_eq_true, and_false, ↓reduceIte]
        rw [hy] at hm0; rw [hbf]; exact decide_eq_false (by change flagMatVec m T v0 i % 2 = 0 at hm0; omega)
    · simp only [hlo, ↓reduceIte]
      by_cases hhi : i < d.loBits + (m - d.hiStart)
      · simp only [hhi, ↓reduceIte]
        set b := d.hiStart + (i - d.loBits)
        have hbm : b < m := by omega
        have hbhi : d.hiStart ≤ b := by omega
        have hidx : d.loBits + (b - d.hiStart) = i := by omega
        rw [flagMatVec_add, flagMatVec_mul_two]
        have hediv : (flagMatVec m T v0 b + 2 * flagMatVec m T v1 b) / 2 =
            flagMatVec m T v0 b / 2 + flagMatVec m T v1 b := by omega
        rw [hediv]
        have hm1 := s12SolveInt_flagMatVec_mod2 (by omega) hP.1 hP.2 hA.1 hA.2 y1 ⟨b, hbm⟩
        change flagMatVec m T v1 b % 2 = (y1 ⟨b, hbm⟩).val at hm1
        have hz_eq : ((flagMatVec m T v0 b / 2 + flagMatVec m T v1 b : Int) : ZMod 2) =
            if c.val.testBit i then (1 : ZMod 2) else 0 := by
          have hv1z : ((flagMatVec m T v1 b : Int) : ZMod 2) = y1 ⟨b, hbm⟩ := by
            change ((flagMatVec m (gf2kTable m (s12PolyLow m) (alphas cFin)) v1 (⟨b, hbm⟩ : Fin m).val : Int) : ZMod 2) = y1 ⟨b, hbm⟩
            rw [flagMatVec_zmod2_eq_s12 (by omega) hP.2 hA.2]
            have hcast : (fun j : Fin m => (v1 j : ZMod 2)) =
                (s12MatrixF2_mulVec_surjective hP.1 hP.2 hA.1 hA.2 y1).choose := by
              funext j; dsimp only [v1, s12SolveInt]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
            rw [hcast]
            exact congrFun (s12MatrixF2_mulVec_surjective hP.1 hP.2 hA.1 hA.2 y1).choose_spec ⟨b, hbm⟩
          push_cast; rw [hv1z]
          dsimp only [y1]; simp only [hbhi, hidx, ↓reduceIte]
          set t : ZMod 2 := ((flagMatVec m T v0 b / 2 : Int) : ZMod 2)
          set u : ZMod 2 := if c.val.testBit i then 1 else 0
          have h2all : ∀ x : ZMod 2, x + x = 0 := by decide
          calc t + (u + t) = u + (t + t) := by ring
            _ = u + 0 := by rw [h2all t]
            _ = u := add_zero u
        have hmod := int_emod2_eq_of_zmod2 hz_eq
        by_cases hbit : c.val.testBit i = true
        · simp only [hbit, ↓reduceIte] at hmod ⊢
          exact decide_eq_true (by simpa only [ZMod.val_one, Nat.cast_one] using hmod)
        · have hbf : c.val.testBit i = false := Bool.eq_false_iff.mpr hbit
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hmod ⊢
          exact decide_eq_false (by rw [ZMod.val_zero, Nat.cast_zero] at hmod; omega)
      · simp only [hhi, ↓reduceIte]
        have ha_eq : d.a = d.loBits + (m - d.hiStart) := hex.1
        have ha_le : (towerLevelDesc m isHeavy l).a ≤ i := by dsimp only [d] at ha_eq hhi; omega
        have hlt2i : c.val < 2 ^ i := lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by decide) ha_le)
        exact (Nat.testBit_lt_two_pow hlt2i).symm
  rw [hbv, BitVec.toNat_ofNat]
  have hlt64 : c.val < 2 ^ 64 := lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.mod_eq_of_lt hlt64

/-- Doubling maps `M_{l-1}` into `M_l` (`towerLvlMem l u → towerLvlMem (l + 1) (2 * u)`). -/
theorem towerLvlMem_two_mul {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    {isHeavy : Bool} {alphas : Fin 3 → Nat} {l : Nat}
    (hl1 : 1 ≤ l) (hlL : l ≤ towerLevels isHeavy)
    {u : Fin m → Int} (hu : towerLvlMem m isHeavy alphas l u) :
    towerLvlMem m isHeavy alphas (l + 1) (fun j => 2 * u j) := by
  have htr := towerLevelDesc_transitions ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
  have hex := towerLevelDesc_extra ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
  simp only [show 40 + (m - 40) = m by omega, show (l - 1) + 1 = l by omega] at htr hex
  set d := towerLevelDesc m isHeavy l
  have hdvd_u : ∀ j : Fin m, (2 ^ d.cShift : Int) ∣ u j := by
    by_cases hl1' : l = 1
    · have h0 := (hex.2.2.2.2.1 hl1').1
      intro j; rw [h0, pow_zero]; exact one_dvd _
    · unfold towerLvlMem at hu
      rw [ite_eq_right (by omega : ¬(towerLevels isHeavy < l)), ite_eq_left (by omega : 2 ≤ l)] at hu
      rcases htr.2.2.2.2.2.2 (by omega) with ⟨_, _, _, hsh, _⟩ | ⟨_, hsh, _, _⟩
      · intro j; rw [← hsh]; exact hu.1 j
      · intro j; rw [← hsh]; exact hu.1 j
  unfold towerLvlMem
  by_cases htop : towerLevels isHeavy < l + 1
  · rw [ite_eq_left htop]
    have htopE := htr.2.2.2.2.2.1 (by omega)
    intro j; dsimp only
    rcases hdvd_u j with ⟨q, hq⟩
    rw [← htopE.1, ← htopE.2.1, pow_succ, hq]; exact ⟨q, by ring⟩
  · rw [ite_eq_right htop, ite_eq_left (by omega : 2 ≤ l + 1)]
    simp only [Nat.add_sub_cancel]
    have hpos : (0 : Int) < (2 ^ d.cShift : Int) := by positivity
    refine ⟨fun j => ?_, fun b _ _ => ?_⟩
    · rcases hdvd_u j with ⟨q, hq⟩
      have hsh_le : d.shift ≤ d.cShift + 1 := by
        by_cases hl1' : l = 1
        · have := hex.2.2.2.2.1 hl1'; omega
        · rcases htr.2.2.2.2.2.2 (by omega) with ⟨_, _, _, _, hs | hs⟩ | ⟨hs, _, _, _⟩ <;> omega
      exact (pow_dvd_pow (2 : Int) hsh_le).trans ⟨q, by rw [pow_succ, hq]; ring⟩
    · have h2v : (fun j : Fin m => (2 * u j) / (2 ^ d.cShift : Int)) =
          fun j => 2 * (u j / (2 ^ d.cShift : Int)) := funext fun j => by
        rcases hdvd_u j with ⟨q, hq⟩
        rw [hq, show 2 * ((2 ^ d.cShift : Int) * q) = (2 ^ d.cShift : Int) * (2 * q) by ring,
            Int.mul_ediv_cancel_left _ hpos.ne', Int.mul_ediv_cancel_left _ hpos.ne']
      rw [h2v, flagMatVec_mul_two]; omega

/-- Shifting any `w ∈ M_l` by `2 * u` (`u ∈ M_{l-1}`) stays in `M_l` AND preserves `flagPhiBits`! -/
theorem towerLvlMem_shift_preserves {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    {isHeavy : Bool} {alphas : Fin 3 → Nat} {l : Nat}
    (hl1 : 1 ≤ l) (hlL : l ≤ towerLevels isHeavy)
    {w u : Fin m → Int} (hw : towerLvlMem m isHeavy alphas (l + 1) w)
    (hu : towerLvlMem m isHeavy alphas l u) :
    let d := towerLevelDesc m isHeavy l
    let T := gf2kTable m (s12PolyLow m) (alphas ⟨d.cycIdx % 3, Nat.mod_lt _ (by decide)⟩)
    towerLvlMem m isHeavy alphas (l + 1) (fun j => w j + 2 * u j) ∧
    flagPhiBits m T (fun j => w j + 2 * u j) d.cShift d.loBits d.hiStart =
      flagPhiBits m T w d.cShift d.loBits d.hiStart := by
  intro d T
  have h2u := towerLvlMem_two_mul hm40 hm65 hl1 hlL hu
  refine ⟨towerLvlMem_add hm40 hm65 hw h2u, ?_⟩
  have htr := towerLevelDesc_transitions ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
  have hex := towerLevelDesc_extra ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
  simp only [show 40 + (m - 40) = m by omega, show (l - 1) + 1 = l by omega] at htr hex
  have hpos : (0 : Int) < (2 ^ d.cShift : Int) := by positivity
  have hdvd_w : ∀ j : Fin m, (2 ^ d.cShift : Int) ∣ w j := by
    unfold towerLvlMem at hw
    by_cases htop : towerLevels isHeavy < l + 1
    · rw [ite_eq_left htop] at hw
      have htopE := htr.2.2.2.2.2.1 (by omega)
      have hcs_le : d.cShift ≤ towerTopShift isHeavy := by dsimp only [d]; omega
      intro j; exact (pow_dvd_pow (2 : Int) hcs_le).trans (hw j)
    · rw [ite_eq_right htop, ite_eq_left (by omega : 2 ≤ l + 1)] at hw
      simp only [Nat.add_sub_cancel] at hw
      intro j; exact (pow_dvd_pow (2 : Int) htr.2.2.1).trans (hw.1 j)
  have hdvd_u : ∀ j : Fin m, (2 ^ d.cShift : Int) ∣ u j := by
    by_cases hl1' : l = 1
    · have h0 := (hex.2.2.2.2.1 hl1').1; intro j; rw [h0, pow_zero]; exact one_dvd _
    · unfold towerLvlMem at hu
      rw [ite_eq_right (by omega : ¬(towerLevels isHeavy < l)), ite_eq_left (by omega : 2 ≤ l)] at hu
      rcases htr.2.2.2.2.2.2 (by omega) with ⟨_, _, _, hsh, _⟩ | ⟨_, hsh, _, _⟩
      · intro j; rw [← hsh]; exact hu.1 j
      · intro j; rw [← hsh]; exact hu.1 j
  have hdiv : (fun j : Fin m => (w j + 2 * u j) / (2 ^ d.cShift : Int)) =
      fun j => w j / (2 ^ d.cShift : Int) + 2 * (u j / (2 ^ d.cShift : Int)) := funext fun j => by
    rcases hdvd_w j with ⟨qw, hqw⟩; rcases hdvd_u j with ⟨qu, hqu⟩
    rw [hqw, hqu, show (2 ^ d.cShift : Int) * qw + 2 * ((2 ^ d.cShift : Int) * qu) =
          (2 ^ d.cShift : Int) * (qw + 2 * qu) by ring,
        Int.mul_ediv_cancel_left _ hpos.ne', Int.mul_ediv_cancel_left _ hpos.ne',
        Int.mul_ediv_cancel_left _ hpos.ne']
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold flagPhiBits
  rw [mkBv64_getLsbD _ hi, mkBv64_getLsbD _ hi, hdiv]
  by_cases hlo : i < d.loBits
  · simp only [hlo, ↓reduceIte]
    rw [flagMatVec_add, flagMatVec_mul_two]
    exact decide_eq_decide.mpr (by omega)
  · simp only [hlo, ↓reduceIte]
    by_cases hhi : i < d.loBits + (m - d.hiStart)
    · simp only [hhi, ↓reduceIte]
      set b := d.hiStart + (i - d.loBits)
      have hbm : b < m := by omega
      have hbhi : d.hiStart ≤ b := by omega
      have hlgt1 : 1 < l := by
        by_contra hle1; have hl1' : l = 1 := by omega
        have hhi_m : d.hiStart = m := (hex.2.2.2.2.1 hl1').2.2
        omega
      have heven_u : flagMatVec m T (fun j => u j / (2 ^ d.cShift : Int)) b % 2 = 0 := by
        unfold towerLvlMem at hu
        rw [ite_eq_right (by omega : ¬(towerLevels isHeavy < l)), ite_eq_left (by omega : 2 ≤ l)] at hu
        rcases htr.2.2.2.2.2.2 hlgt1 with ⟨hcyc, hcsh, hhiEq, _, _⟩ | ⟨_, _, hcshPrev, _⟩
        · have hTeq : gf2kTable m (s12PolyLow m) (alphas ⟨(towerLevelDesc m isHeavy (l - 1)).cycIdx % 3, Nat.mod_lt _ (by decide)⟩) = T := by
            dsimp only [T, d]; rw [← hcyc]
          have hcsh' : d.cShift = (towerLevelDesc m isHeavy (l - 1)).cShift := hcsh
          rw [← hTeq, hcsh']
          exact hu.2 b (by dsimp only [d] at hbhi; rw [← hhiEq]; exact hbhi) hbm
        · have hm_eq : d.hiStart = m := hex.2.2.2.2.2 hlgt1 hcshPrev
          omega
      rw [flagMatVec_add, flagMatVec_mul_two]
      exact decide_eq_decide.mpr (by omega)
    · simp only [hhi, ↓reduceIte]

/-- Exact coset decomposition: any `w ∈ M_l` with `flagPhiBits = c` is uniquely `rep(l, c) + 2 * u`
with `u ∈ M_{l-1}`! -/
theorem towerLvlMem_cos_rep {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    {isHeavy : Bool} {alphas : Fin 3 → Nat}
    (hAlpha : ∀ c : Fin 3, c.val < (if isHeavy then 3 else 2) → 0 < alphas c ∧ alphas c < 2 ^ m)
    {l : Nat} (hl1 : 1 ≤ l) (hlL : l ≤ towerLevels isHeavy)
    (c : Fin (2 ^ (towerLevelDesc m isHeavy l).a)) {w : Fin m → Int}
    (hw : towerLvlMem m isHeavy alphas (l + 1) w)
    (hcos : let d := towerLevelDesc m isHeavy l
      let T := gf2kTable m (s12PolyLow m) (alphas ⟨d.cycIdx % 3, Nat.mod_lt _ (by decide)⟩)
      (flagPhiBits m T w d.cShift d.loBits d.hiStart).toNat = c.val) :
    ∃! u : {u : Fin m → Int // towerLvlMem m isHeavy alphas l u},
      ∀ j, w j = towerLvlMem_rep m hm40 hm65 isHeavy alphas hAlpha l hl1 hlL c j + 2 * u.val j := by
  let d := towerLevelDesc m isHeavy l
  let cFin : Fin 3 := ⟨d.cycIdx % 3, Nat.mod_lt _ (by decide)⟩
  let T := gf2kTable m (s12PolyLow m) (alphas cFin)
  let r := towerLvlMem_rep m hm40 hm65 isHeavy alphas hAlpha l hl1 hlL c
  have hr_mem : towerLvlMem m isHeavy alphas (l + 1) r := towerLvlMem_rep_mem hm40 hm65 hAlpha hl1 hlL c
  have hr_cos : (flagPhiBits m T r d.cShift d.loBits d.hiStart).toNat = c.val :=
    towerLvlMem_rep_cos hm40 hm65 hAlpha hl1 hlL c
  have hphi : flagPhiBits m T w d.cShift d.loBits d.hiStart =
      flagPhiBits m T r d.cShift d.loBits d.hiStart :=
    BitVec.eq_of_toNat_eq (hcos.trans hr_cos.symm)
  have htr := towerLevelDesc_transitions ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
  have hex := towerLevelDesc_extra ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
  simp only [show 40 + (m - 40) = m by omega, show (l - 1) + 1 = l by omega] at htr hex
  have hP := tower_s12_params hm40 hm65
  have hA := tower_alpha_bounds hm40 hm65 hAlpha hl1 hlL
  let v1 : Fin m → Int := fun j => w j / (2 ^ d.cShift : Int)
  let v2 : Fin m → Int := fun j => r j / (2 ^ d.cShift : Int)
  have hpos : (0 : Int) < (2 ^ d.cShift : Int) := by positivity
  have hPre : (∀ j : Fin m, (2 ^ d.cShift : Int) ∣ w j ∧ (2 ^ d.cShift : Int) ∣ r j) ∧
      (∀ b, d.loBits ≤ b → b < m →
        flagMatVec m T v1 b % 2 = 0 ∧ flagMatVec m T v2 b % 2 = 0) := by
    unfold towerLvlMem at hw hr_mem
    by_cases htop : towerLevels isHeavy < l + 1
    · rw [ite_eq_left htop] at hw hr_mem
      have htopE := htr.2.2.2.2.2.1 (by omega)
      have hpow : (2 ^ towerTopShift isHeavy : Int) = 2 * (2 ^ d.cShift : Int) := by
        rw [← htopE.1, ← htopE.2.1, pow_succ']
      have hdvd12 : ∀ j : Fin m, (2 ^ d.cShift : Int) ∣ w j ∧ (2 ^ d.cShift : Int) ∣ r j := fun j => by
        obtain ⟨q1, hq1⟩ := hw j; obtain ⟨q2, hq2⟩ := hr_mem j
        rw [hpow] at hq1 hq2
        exact ⟨⟨2 * q1, by linarith only [hq1]⟩, ⟨2 * q2, by linarith only [hq2]⟩⟩
      have heven : ∀ (x : Fin m → Int), (∀ j, (2 ^ towerTopShift isHeavy : Int) ∣ x j) →
          ∀ b, flagMatVec m T (fun j => x j / (2 ^ d.cShift : Int)) b % 2 = 0 := fun x hx b => by
        have h2v : (fun j : Fin m => x j / (2 ^ d.cShift : Int)) =
            fun j => 2 * (x j / (2 ^ towerTopShift isHeavy : Int)) := funext fun j => by
          obtain ⟨q, hq⟩ := hx j
          rw [hq, hpow, Int.mul_ediv_cancel_left q (by positivity),
              show 2 * (2 ^ d.cShift : Int) * q = (2 ^ d.cShift : Int) * (2 * q) by ring,
              Int.mul_ediv_cancel_left _ hpos.ne']
        rw [h2v, flagMatVec_mul_two]; omega
      exact ⟨hdvd12, fun b _ _ => ⟨heven w hw b, heven r hr_mem b⟩⟩
    · rw [ite_eq_right htop, ite_eq_left (by omega : 2 ≤ l + 1)] at hw hr_mem
      simp only [Nat.add_sub_cancel] at hw hr_mem
      have hpow_dvd : (2 ^ d.cShift : Int) ∣ (2 ^ d.shift : Int) := pow_dvd_pow (2 : Int) htr.2.2.1
      exact ⟨fun j => ⟨hpow_dvd.trans (hw.1 j), hpow_dvd.trans (hr_mem.1 j)⟩,
        fun b hb1 hb2 => ⟨hw.2 b hb1 hb2, hr_mem.2 b hb1 hb2⟩⟩
  have hAllMod2 : ∀ b, b < m → flagMatVec m T v1 b % 2 = flagMatVec m T v2 b % 2 := fun b hbm => by
    by_cases hlo : b < d.loBits
    · have hb64 : b < 64 := by
        have ha_eq : d.a = d.loBits + (m - d.hiStart) := hex.1
        have ha63 : d.a ≤ 63 := hex.2.1
        omega
      have hbit := congrArg (fun bv => bv.getLsbD b) hphi
      dsimp only [flagPhiBits] at hbit
      rw [mkBv64_getLsbD _ hb64, mkBv64_getLsbD _ hb64] at hbit
      simp only [d, hlo, ↓reduceIte] at hbit
      have h1 : (flagMatVec m T v1 b % 2 = 1) ↔ (flagMatVec m T v2 b % 2 = 1) := by
        simpa only [decide_eq_decide] using hbit
      omega
    · have ⟨e1, e2⟩ := hPre.2 b (by omega) hbm; omega
  have hdvdV : ∀ j : Fin m, (2 : Int) ∣ (v1 j - v2 j) := fun j => by
    have hsum := flagMatVec_even_of_all_mod2_eq (by omega) hP.1 hP.2 hA.1 hA.2 hAllMod2 j
    rcases hsum with ⟨q, hq⟩; exact ⟨q - v2 j, by linarith only [hq]⟩
  have hdvdW : ∀ j : Fin m, (2 ^ (d.cShift + 1) : Int) ∣ (w j - r j) := fun j => by
    obtain ⟨q1, hq1⟩ := (hPre.1 j).1; obtain ⟨q2, hq2⟩ := (hPre.1 j).2
    have hv1j : v1 j = q1 := by dsimp only [v1]; rw [hq1, Int.mul_ediv_cancel_left _ hpos.ne']
    have hv2j : v2 j = q2 := by dsimp only [v2]; rw [hq2, Int.mul_ediv_cancel_left _ hpos.ne']
    obtain ⟨q, hq⟩ := hdvdV j
    rw [hv1j, hv2j] at hq
    refine ⟨q, ?_⟩; rw [hq1, hq2, ← mul_sub, hq, pow_succ']; ring
  set u : Fin m → Int := fun j => (w j - r j) / 2
  have hu_eq : ∀ j : Fin m, w j = r j + 2 * u j := fun j => by
    obtain ⟨q, hq⟩ := hdvdW j
    rw [pow_succ'] at hq
    have h2 : (2 : Int) ∣ (w j - r j) := ⟨(2 ^ d.cShift : Int) * q, by linarith only [hq]⟩
    rcases h2 with ⟨k, hk⟩
    dsimp only [u]; rw [hk, Int.mul_ediv_cancel_left _ (by decide)]; linarith only [hk]
  have hdvdAvg : ∀ j : Fin m, (2 ^ d.cShift : Int) ∣ u j := fun j => by
    obtain ⟨q, hq⟩ := hdvdW j
    rw [pow_succ'] at hq
    refine ⟨q, ?_⟩
    dsimp only [u]
    rw [hq, show 2 * (2 ^ d.cShift : Int) * q = 2 * ((2 ^ d.cShift : Int) * q) by ring,
        Int.mul_ediv_cancel_left _ (by decide)]
  have hu_mem : towerLvlMem m isHeavy alphas l u := by
    unfold towerLvlMem
    rw [ite_eq_right (by omega : ¬(towerLevels isHeavy < l))]
    by_cases hl2 : 2 ≤ l
    · rw [ite_eq_left hl2]
      set dp := towerLevelDesc m isHeavy (l - 1)
      rcases htr.2.2.2.2.2.2 (by omega) with ⟨hcycEq, hcshEq, hhiEq, hshEq, _⟩ | ⟨_, hshEq, hcshPrev, _⟩
      · refine ⟨by rw [hshEq]; exact hdvdAvg, fun b hb1 hb2 => ?_⟩
        have hbHi : d.hiStart ≤ b := by dsimp only [d]; rw [hhiEq]; exact hb1
        have hbit := congrArg (fun bv => bv.getLsbD (d.loBits + (b - d.hiStart))) hphi
        dsimp only [flagPhiBits] at hbit
        have ha_eq : d.a = d.loBits + (m - d.hiStart) := hex.1
        have ha63 : d.a ≤ 63 := hex.2.1
        have hlo_hi : d.loBits ≤ d.hiStart := htr.1
        have hblt : d.loBits + (b - d.hiStart) < 64 := by omega
        have hnotlo : ¬(d.loBits + (b - d.hiStart) < d.loBits) := by omega
        have hlt2 : d.loBits + (b - d.hiStart) < d.loBits + (m - d.hiStart) := by omega
        rw [mkBv64_getLsbD _ hblt, mkBv64_getLsbD _ hblt] at hbit
        simp only [d, hnotlo, hlt2, ↓reduceIte, Nat.add_sub_cancel_left,
          show d.hiStart + (b - d.hiStart) = b by omega] at hbit
        have h1 : ((flagMatVec m T v1 b / 2) % 2 = 1) ↔ ((flagMatVec m T v2 b / 2) % 2 = 1) := by
          simpa only [decide_eq_decide] using hbit
        have ⟨he1, he2⟩ := hPre.2 b (by omega) hb2
        have h4 : (4 : Int) ∣ (flagMatVec m T v1 b - flagMatVec m T v2 b) := by
          obtain ⟨q1, hq1⟩ := Int.dvd_of_emod_eq_zero he1
          obtain ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero he2
          rw [hq1, hq2, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)] at h1
          have h2q : (2 : Int) ∣ (q1 - q2) := by omega
          obtain ⟨q, hq⟩ := h2q
          exact ⟨q, by rw [hq1, hq2, ← mul_sub, hq]; ring⟩
        have havgV : (fun j : Fin m => u j / (2 ^ d.cShift : Int)) =
            fun j => (v1 j - v2 j) / 2 := funext fun j => by
          obtain ⟨q1, hq1⟩ := (hPre.1 j).1; obtain ⟨q2, hq2⟩ := (hPre.1 j).2
          have hv1j : v1 j = q1 := by dsimp only [v1]; rw [hq1, Int.mul_ediv_cancel_left _ hpos.ne']
          have hv2j : v2 j = q2 := by dsimp only [v2]; rw [hq2, Int.mul_ediv_cancel_left _ hpos.ne']
          obtain ⟨q, hq⟩ := hdvdV j
          rw [hv1j, hv2j] at hq
          dsimp only [u]
          rw [hv1j, hv2j, hq1, hq2, ← mul_sub, hq,
              show (2 ^ d.cShift : Int) * (2 * q) = 2 * ((2 ^ d.cShift : Int) * q) by ring,
              Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ hpos.ne',
              Int.mul_ediv_cancel_left _ (by decide)]
        have hsub_mv : ∀ (a b' : Fin m → Int) bIdx,
            flagMatVec m T (fun i => a i - b' i) bIdx = flagMatVec m T a bIdx - flagMatVec m T b' bIdx := by
          intro a b' bIdx; unfold flagMatVec; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        have hlin : 2 * flagMatVec m T (fun j => (v1 j - v2 j) / 2) b =
            flagMatVec m T v1 b - flagMatVec m T v2 b := by
          rw [← flagMatVec_mul_two, ← hsub_mv]
          exact congrArg (fun f => flagMatVec m T f b) (funext fun j => by
            obtain ⟨q, hq⟩ := hdvdV j
            rw [hq, Int.mul_ediv_cancel_left _ (by decide)])
        have hTeq : gf2kTable m (s12PolyLow m) (alphas ⟨dp.cycIdx % 3, Nat.mod_lt _ (by decide)⟩) = T := by
          dsimp only [T, cFin, d, dp]; rw [← hcycEq]
        have hcshEq' : dp.cShift = d.cShift := hcshEq.symm
        change flagMatVec m (gf2kTable m (s12PolyLow m) (alphas ⟨dp.cycIdx % 3, Nat.mod_lt _ (by decide)⟩))
          (fun j => u j / (2 ^ dp.cShift : Int)) b % 2 = 0
        rw [hTeq, hcshEq', havgV]
        obtain ⟨q4, hq4⟩ := h4
        omega
      · refine ⟨by rw [hshEq]; exact hdvdAvg, fun b _ _ => ?_⟩
        set Tp := gf2kTable m (s12PolyLow m) (alphas ⟨dp.cycIdx % 3, Nat.mod_lt _ (by decide)⟩)
        have hposp : (0 : Int) < (2 ^ dp.cShift : Int) := by positivity
        have h2v : (fun j : Fin m => u j / (2 ^ dp.cShift : Int)) =
            fun j => 2 * (u j / (2 ^ d.cShift : Int)) := funext fun j => by
          obtain ⟨q, hq⟩ := hdvdAvg j
          have hpow : (2 ^ d.cShift : Int) = 2 * (2 ^ dp.cShift : Int) := by rw [← hcshPrev, pow_succ']
          rw [hq, Int.mul_ediv_cancel_left _ hpos.ne', hpow,
              show 2 * (2 ^ dp.cShift : Int) * q = (2 ^ dp.cShift : Int) * (2 * q) by ring,
              Int.mul_ediv_cancel_left _ hposp.ne']
        change flagMatVec m Tp (fun j => u j / (2 ^ dp.cShift : Int)) b % 2 = 0
        rw [h2v, flagMatVec_mul_two]; omega
    · rw [ite_eq_right hl2]; trivial
  refine ⟨⟨u, hu_mem⟩, hu_eq, ?_⟩
  intro ⟨u', _⟩ hu'
  apply Subtype.ext; funext j
  have h1 : w j = r j + 2 * u j := hu_eq j
  have h2 : w j = r j + 2 * u' j := hu' j
  change u' j = u j
  omega

-- =====================================================================
-- Section 5: Joint `(psi, alphas)` Uniformity & Markov Bounds
-- =====================================================================

open scoped Classical in
/-- Master `drawPsiCoords` bad-event probability bound: if at most a `δ`-fraction of nonzero
`z ∈ (ZMod p)^m \ {0}` satisfy `Bad z`, then `Pr[none ∨ zero ∨ Bad] ≤ δ + m / 2^64 + 1 / p^m`. -/
theorem prEvent_drawPsi_bad_le {p Lp m : Nat} [NeZero p]
    (hLp1 : 1 ≤ Lp) (hLp192 : Lp ≤ 192) (hlo : 2 ^ (Lp - 1) < p) (hhi : p ≤ 2 ^ Lp)
    (hm1 : 1 ≤ m) (Bad : (Fin m → ZMod p) → Prop) {δ : ℝ} (hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1)
    (hBad : (((Finset.univ.filter (fun z : Fin m → ZMod p => z ≠ 0 ∧ Bad z)).card : ℝ) /
      ((p ^ m - 1 : Nat) : ℝ)) ≤ δ) :
    Pr{let o ← drawPsiCoords p Lp m}[
      match o with
      | none => True
      | some xs => ¬(∃ x ∈ xs, x ≠ 0) ∨ Bad (psiListToZMod m p xs)] ≤
      ENNReal.ofReal δ + (m : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) ^ 64) + ((p ^ m : Nat) : ℝ≥0∞)⁻¹ := by
  let _ : MeasurableSpace (Option (List Nat)) := ⊤
  have : DiscreteMeasurableSpace (Option (List Nat)) := ⟨fun _ => trivial⟩
  have hp1 : 1 ≤ p := by have := Nat.two_pow_pos (Lp - 1); omega
  have hp2 : 2 ≤ p := by
    by_cases hLp2 : 2 ≤ Lp
    · have : 2 ≤ 2 ^ (Lp - 1) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (Lp - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have : Lp = 1 := by omega
      subst this; norm_num at hlo hhi; omega
  have hpm_ge2 : 2 ≤ p ^ m := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) hm1
  set GoodE : Option (List Nat) → Prop :=
    fun o => ∃ xs, o = some xs ∧ (∃ x ∈ xs, x ≠ 0) ∧ ¬Bad (psiListToZMod m p xs)
  set BadE : Option (List Nat) → Prop :=
    fun o => match o with
      | none => True
      | some xs => ¬(∃ x ∈ xs, x ≠ 0) ∨ Bad (psiListToZMod m p xs)
  have hcompl : {o : Option (List Nat) | BadE o} = ({o : Option (List Nat) | GoodE o})ᶜ := by
    ext o; cases o with
    | none => simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, BadE, GoodE, not_exists, not_and, reduceCtorEq, IsEmpty.forall_iff, implies_true]
    | some xs =>
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, BadE, GoodE, Option.some.injEq, exists_eq_left']
      by_cases h1 : ∃ x ∈ xs, x ≠ 0 <;> by_cases h2 : Bad (psiListToZMod m p xs) <;>
        simp only [h1, h2, not_true_eq_false, not_false_eq_true, and_true, and_false, or_true, or_false]
  rw [prEvent_eq_evalDist_of_discrete, hcompl,
      MeasureTheory.prob_compl_eq_one_sub MeasurableSet.of_discrete,
      ← prEvent_eq_evalDist_of_discrete]
  have hgood := prEvent_drawPsiCoords_nonzero_event hLp192 hp1 hhi (fun z => ¬Bad z)
  have hq64 := one_sub_pow64_ge (m := m) hLp1 hlo hhi
  set Sbad := Finset.univ.filter (fun z : Fin m → ZMod p => z ≠ 0 ∧ Bad z)
  set Sgood := Finset.univ.filter (fun z : Fin m → ZMod p => z ≠ 0 ∧ ¬Bad z)
  set Snz := Finset.univ.filter (fun z : Fin m → ZMod p => z ≠ 0)
  have hcard_nz : Snz.card = p ^ m - 1 := by
    have h1 : Snz = Finset.univ.erase (0 : Fin m → ZMod p) := by
      ext z; simp only [Snz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hcard_sum : Sgood.card + Sbad.card = p ^ m - 1 := by
    rw [← hcard_nz, ← Finset.card_union_of_disjoint]
    · congr 1; ext z; simp only [Sgood, Sbad, Snz, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · rw [Finset.disjoint_left]; intro z h1 h2
      exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  have hgood_R : (1 - δ) * ((p ^ m - 1 : Nat) : ℝ) / ((p ^ m : Nat) : ℝ) ≤
      (Sgood.card : ℝ) / ((p ^ m : Nat) : ℝ) := by
    have hden : (0 : ℝ) < ((p ^ m - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < p ^ m - 1 by omega)
    have hpm : (0 : ℝ) < ((p ^ m : Nat) : ℝ) := by exact_mod_cast (show 0 < p ^ m by omega)
    have hbad_le : (Sbad.card : ℝ) ≤ δ * ((p ^ m - 1 : Nat) : ℝ) := (div_le_iff₀ hden).mp hBad
    have hsg : ((Sgood.card : ℝ) + (Sbad.card : ℝ)) = ((p ^ m - 1 : Nat) : ℝ) := by exact_mod_cast hcard_sum
    exact div_le_div_of_nonneg_right (by linarith only [hbad_le, hsg]) hpm.le
  have hgood_R2 : 1 - δ - (1 : ℝ) / ((p ^ m : Nat) : ℝ) ≤ (Sgood.card : ℝ) / ((p ^ m : Nat) : ℝ) := by
    have hpm : (0 : ℝ) < ((p ^ m : Nat) : ℝ) := by exact_mod_cast (show 0 < p ^ m by omega)
    have hsub : ((p ^ m - 1 : Nat) : ℝ) = ((p ^ m : Nat) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p ^ m), Nat.cast_one]
    have h1 : 1 - δ - (1 : ℝ) / ((p ^ m : Nat) : ℝ) ≤ (1 - δ) * ((p ^ m - 1 : Nat) : ℝ) / ((p ^ m : Nat) : ℝ) := by
      rw [hsub, le_div_iff₀ hpm]
      have hmul : (1 - δ - 1 / ((p ^ m : Nat) : ℝ)) * ((p ^ m : Nat) : ℝ) =
          (1 - δ) * ((p ^ m : Nat) : ℝ) - 1 := by field_simp [hpm.ne']
      rw [hmul]; nlinarith only [hδ0]
    exact h1.trans hgood_R
  have hgood_enn : 1 - ENNReal.ofReal δ - ((p ^ m : Nat) : ℝ≥0∞)⁻¹ ≤
      (Sgood.card : ℝ≥0∞) / ((p ^ m : Nat) : ℝ≥0∞) := by
    have hpm_ne0 : ((p ^ m : Nat) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show p ^ m ≠ 0 by omega)
    have hpm_top : ((p ^ m : Nat) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hrhs : ENNReal.ofReal ((Sgood.card : ℝ) / ((p ^ m : Nat) : ℝ)) =
        (Sgood.card : ℝ≥0∞) / ((p ^ m : Nat) : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast (show 0 < p ^ m by omega)),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [← hrhs]
    have hlhs : 1 - ENNReal.ofReal δ - ((p ^ m : Nat) : ℝ≥0∞)⁻¹ ≤
        ENNReal.ofReal (1 - δ - 1 / ((p ^ m : Nat) : ℝ)) := by
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_sub _ hδ0,
          ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos (by exact_mod_cast (show 0 < p ^ m by omega)),
          ENNReal.ofReal_one, ENNReal.ofReal_natCast, one_div]
    exact hlhs.trans (ENNReal.ofReal_le_ofReal hgood_R2)
  set a : ℝ≥0∞ := (m : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) ^ 64)
  set b : ℝ≥0∞ := ENNReal.ofReal δ + ((p ^ m : Nat) : ℝ≥0∞)⁻¹
  have hgood_ge : (1 - a) * (1 - b) ≤ Pr{let o ← drawPsiCoords p Lp m}[GoodE o] := by
    rw [hgood, mul_div_assoc]
    refine mul_le_mul' hq64 ?_
    dsimp only [b, Sgood] at hgood_enn ⊢
    rw [← tsub_tsub]
    refine hgood_enn.trans (le_of_eq ?_)
    congr 1; congr 1; congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hprod_ge : 1 - (a + b) ≤ (1 - a) * (1 - b) := by
    rw [ENNReal.mul_sub (fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self), mul_one, ← tsub_tsub]
    exact tsub_le_tsub_left (le_trans (mul_le_mul_of_nonneg_right tsub_le_self zero_le) (one_mul b).le) (1 - a)
  have h1 : 1 - Pr{let o ← drawPsiCoords p Lp m}[GoodE o] ≤ 1 - (1 - (a + b)) :=
    tsub_le_tsub_left (hprod_ge.trans hgood_ge) 1
  have h2 : 1 - (1 - (a + b)) ≤ a + b := tsub_le_iff_left.mpr (by rw [add_comm]; exact le_add_tsub)
  refine (h1.trans h2).trans (le_of_eq ?_)
  dsimp only [a, b]; ring

open scoped Classical in
/-- Exact single-coordinate uniformity of `drawFlagPairs n` (`c < n`, `m ≤ 128`):
`Pr[P(α_c)] = |{a < 2^m | P a}| / 2^m`. -/
theorem prEvent_drawFlagPairs_coord_eq {m : Nat} (hm : m ≤ 128) (P : Nat → Prop) :
    ∀ n c, c < n →
      Pr{let ps ← drawFlagPairs n}[P ((ps.map (flagPairAlpha m)).getD c 0)] =
        (((Finset.range (2 ^ m)).filter P).card : ℝ≥0∞) * ((2 ^ m : Nat) : ℝ≥0∞)⁻¹ := by
  intro n; induction n with
  | zero => intro c hc; exact absurd hc (Nat.not_lt_zero _)
  | succ n ih =>
    intro c hc
    let _ : MeasurableSpace (BitVec 64) := ⊤
    let _ : MeasurableSpace (List (BitVec 64 × BitVec 64)) := ⊤
    have : DiscreteMeasurableSpace (BitVec 64) := ⟨fun _ => trivial⟩
    have : DiscreteMeasurableSpace (List (BitVec 64 × BitVec 64)) := ⟨fun _ => trivial⟩
    unfold drawFlagPairs
    cases c with
    | zero =>
      rw [prEvent_bind_eq_lintegral_of_discrete]
      have hinner : ∀ r0 : BitVec 64,
          Pr{let ps ← (do let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
                          let rest ← drawFlagPairs n
                          pure ((r0, r1) :: rest))}[P ((ps.map (flagPairAlpha m)).getD 0 0)] =
          Pr{let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[P (flagPairAlpha m (r0, r1))] := fun r0 => by
        rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
            ← lintegral_indicator_one MeasurableSet.of_discrete]
        refine lintegral_congr fun r1 => ?_
        rw [prEvent_bind_eq_lintegral_of_discrete]
        have hconst : ∀ rest : List (BitVec 64 × BitVec 64),
            Pr{let ps ← (pure ((r0, r1) :: rest) : ProbComp _)}[P ((ps.map (flagPairAlpha m)).getD 0 0)] =
              ({r1 : BitVec 64 | P (flagPairAlpha m (r0, r1))}).indicator 1 r1 := fun rest => by
          rw [prEvent_pure]; simp only [List.map_cons, List.getD_cons_zero]
          by_cases hP : P (flagPairAlpha m (r0, r1))
          · have hm' : r1 ∈ ({r1 : BitVec 64 | P (flagPairAlpha m (r0, r1))} : Set (BitVec 64)) := hP
            simp only [hP, ↓reduceIte, Set.indicator_of_mem hm', Pi.one_apply]
          · have hnm' : r1 ∉ ({r1 : BitVec 64 | P (flagPairAlpha m (r0, r1))} : Set (BitVec 64)) := hP
            simp only [hP, ↓reduceIte, Set.indicator_of_notMem hnm']
        simp_rw [hconst]
        rw [lintegral_const, show 𝒟[drawFlagPairs n] Set.univ = 1 from MeasureTheory.measure_univ, mul_one]
      have hlin : (∫⁻ r0 : BitVec 64,
          Pr{let ps ← (do let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
                          let rest ← drawFlagPairs n
                          pure ((r0, r1) :: rest))}[P ((ps.map (flagPairAlpha m)).getD 0 0)] ∂𝒟[$ᵗ BitVec 64]) =
          ∫⁻ r0 : BitVec 64, Pr{let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[P (flagPairAlpha m (r0, r1))] ∂𝒟[$ᵗ BitVec 64] :=
        lintegral_congr hinner
      rw [hlin]
      let pairComp : ProbComp (BitVec 64 × BitVec 64) := do
        let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
        let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
        pure (r0, r1)
      let _ : MeasurableSpace (BitVec 64 × BitVec 64) := ⊤
      have : DiscreteMeasurableSpace (BitVec 64 × BitVec 64) := ⟨fun _ => trivial⟩
      have hpair_eq : (∫⁻ r0 : BitVec 64,
            Pr{let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[P (flagPairAlpha m (r0, r1))] ∂𝒟[$ᵗ BitVec 64]) =
          Pr{let p ← pairComp}[P (flagPairAlpha m p)] := by
        dsimp only [pairComp]; rw [prEvent_bind_eq_lintegral_of_discrete]
        refine lintegral_congr fun r0 => ?_
        rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
            ← lintegral_indicator_one MeasurableSet.of_discrete]
        refine lintegral_congr fun r1 => ?_
        rw [prEvent_pure]
        by_cases hP : P (flagPairAlpha m (r0, r1))
        · have hm' : r1 ∈ ({r1 : BitVec 64 | P (flagPairAlpha m (r0, r1))} : Set (BitVec 64)) := hP
          simp only [hP, ↓reduceIte, Set.indicator_of_mem hm', Pi.one_apply]
        · have hnm' : r1 ∉ ({r1 : BitVec 64 | P (flagPairAlpha m (r0, r1))} : Set (BitVec 64)) := hP
          simp only [hP, ↓reduceIte, Set.indicator_of_notMem hnm']
      set S := (Finset.range (2 ^ m)).filter P
      have hset : {p : BitVec 64 × BitVec 64 | P (flagPairAlpha m p)} =
          ⋃ a ∈ S, {p : BitVec 64 × BitVec 64 | flagPairAlpha m p = a} := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_range, exists_prop]
        exact ⟨fun hP => ⟨flagPairAlpha m p, ⟨Nat.mod_lt _ (Nat.two_pow_pos m), hP⟩, rfl⟩,
          fun ⟨a, ⟨_, hPa⟩, heq⟩ => heq ▸ hPa⟩
      rw [hpair_eq, prEvent_eq_evalDist_of_discrete, hset,
          MeasureTheory.measure_biUnion_finset
            (fun a _ b _ hab => Set.disjoint_left.mpr fun p hpa hpb =>
              hab ((Set.mem_ofPred_eq.mp hpa).symm.trans (Set.mem_ofPred_eq.mp hpb)))
            (fun _ _ => MeasurableSet.of_discrete)]
      have hterm : ∀ a ∈ S, 𝒟[pairComp] {p | flagPairAlpha m p = a} = ((2 ^ m : Nat) : ℝ≥0∞)⁻¹ := fun a ha => by
        have halt : a < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hp := prEvent_drawFlagPair_alpha_eq hm a
        simp only [halt, ↓reduceIte] at hp
        rw [← hp, ← prEvent_eq_evalDist_of_discrete]
        dsimp only [pairComp]
        rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind _ _ Measurable.of_discrete]
        refine lintegral_congr fun r0 => ?_
        rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
            ← lintegral_indicator_one MeasurableSet.of_discrete]
        refine lintegral_congr fun r1 => ?_
        rw [prEvent_pure]
        by_cases hE : flagPairAlpha m (r0, r1) = a
        · have hm' : r1 ∈ ({r1 : BitVec 64 | flagPairAlpha m (r0, r1) = a} : Set (BitVec 64)) := hE
          simp only [hE, ↓reduceIte, Set.indicator_of_mem hm', Pi.one_apply]
        · have hnm' : r1 ∉ ({r1 : BitVec 64 | flagPairAlpha m (r0, r1) = a} : Set (BitVec 64)) := hE
          simp only [hE, ↓reduceIte, Set.indicator_of_notMem hnm']
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    | succ c' =>
      rw [prEvent_bind_eq_lintegral_of_discrete]
      have hconst : ∀ r0 : BitVec 64,
          Pr{let ps ← (do let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
                          let rest ← drawFlagPairs n
                          pure ((r0, r1) :: rest))}[P ((ps.map (flagPairAlpha m)).getD (c' + 1) 0)] =
          Pr{let rest ← drawFlagPairs n}[P ((rest.map (flagPairAlpha m)).getD c' 0)] := fun r0 => by
        rw [prEvent_bind_eq_lintegral_of_discrete]
        have hconst2 : ∀ r1 : BitVec 64,
            Pr{let ps ← (do let rest ← drawFlagPairs n
                            pure ((r0, r1) :: rest))}[P ((ps.map (flagPairAlpha m)).getD (c' + 1) 0)] =
            Pr{let rest ← drawFlagPairs n}[P ((rest.map (flagPairAlpha m)).getD c' 0)] := fun r1 => by
          rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
              ← lintegral_indicator_one MeasurableSet.of_discrete]
          refine lintegral_congr fun rest => ?_
          rw [prEvent_pure]; simp only [List.map_cons, List.getD_cons_succ]
          by_cases hP : P ((rest.map (flagPairAlpha m)).getD c' 0)
          · have hm' : rest ∈ ({rest : List (BitVec 64 × BitVec 64) | P ((rest.map (flagPairAlpha m)).getD c' 0)} : Set _) := hP
            simp only [hP, ↓reduceIte, Set.indicator_of_mem hm', Pi.one_apply]
          · have hnm' : rest ∉ ({rest : List (BitVec 64 × BitVec 64) | P ((rest.map (flagPairAlpha m)).getD c' 0)} : Set _) := hP
            simp only [hP, ↓reduceIte, Set.indicator_of_notMem hnm']
        rw [lintegral_congr hconst2, lintegral_const,
            show 𝒟[($ᵗ BitVec 64 : ProbComp (BitVec 64))] Set.univ = 1 from MeasureTheory.measure_univ, mul_one]
      rw [lintegral_congr hconst, lintegral_const,
          show 𝒟[($ᵗ BitVec 64 : ProbComp (BitVec 64))] Set.univ = 1 from MeasureTheory.measure_univ, mul_one]
      exact ih c' (by omega)

open scoped Classical in
/-- Single-cycle Markov bound for `drawFlagPairs n`: if `α_c` (`c < n`) is nonzero and at most
a `δ`-fraction of nonzero `α ∈ Fin (2^m)` satisfy `Bad α`, then `Pr[α_c ≠ 0 ∧ Bad α_c] ≤ δ`! -/
theorem prEvent_drawFlagPairs_coord_markov_le {m n c : Nat} (hm1 : 1 ≤ m) (hm128 : m ≤ 128)
    (hcn : c < n) (Bad : Fin (2 ^ m) → Prop) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hBad : ((((Finset.univ : Finset (Fin (2 ^ m))).filter (fun α => α.val ≠ 0 ∧ Bad α)).card : ℝ) /
      ((2 ^ m - 1 : Nat) : ℝ)) ≤ δ) :
    Pr{let ps ← drawFlagPairs n}[
      let a := (ps.map (flagPairAlpha m)).getD c 0
      ∃ ha : a < 2 ^ m, a ≠ 0 ∧ Bad ⟨a, ha⟩] ≤ ENNReal.ofReal δ := by
  have h1 := prEvent_drawFlagPairs_coord_eq hm128
    (fun a => ∃ ha : a < 2 ^ m, a ≠ 0 ∧ Bad ⟨a, ha⟩) n c hcn
  rw [h1]
  set S2 := (Finset.univ : Finset (Fin (2 ^ m))).filter (fun α => α.val ≠ 0 ∧ Bad α)
  refine le_trans (b := (S2.card : ℝ≥0∞) * ((2 ^ m : Nat) : ℝ≥0∞)⁻¹) (le_of_eq ?_) ?_
  · congr 1; congr 1
    letI : DecidablePred (fun a : Nat => ∃ ha : a < 2 ^ m, a ≠ 0 ∧ Bad ⟨a, ha⟩) :=
      fun _ => Classical.propDecidable _
    refine Finset.card_bij (fun a ha => ⟨a, Finset.mem_range.mp (Finset.mem_filter.mp ha).1⟩)
      (fun a ha => ?_) (fun a1 _ a2 _ h => congrArg Fin.val h) (fun α hα => ?_)
    · rcases (Finset.mem_filter.mp ha).2 with ⟨_, hnz, hB⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz, hB⟩
    · have h2 := (Finset.mem_filter.mp hα).2
      exact ⟨α.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr α.isLt, α.isLt, h2.1, h2.2⟩, rfl⟩
  · have h2m_ge2 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm1
    have hden_le : (S2.card : ℝ) / ((2 ^ m : Nat) : ℝ) ≤ δ := by
      have hpos1 : (0 : ℝ) < ((2 ^ m - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < 2 ^ m - 1 by omega)
      have hpos2 : (0 : ℝ) < ((2 ^ m : Nat) : ℝ) := by exact_mod_cast (show 0 < 2 ^ m by omega)
      have hle : ((2 ^ m - 1 : Nat) : ℝ) ≤ ((2 ^ m : Nat) : ℝ) := by exact_mod_cast (show 2 ^ m - 1 ≤ 2 ^ m by omega)
      exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos1 hle).trans hBad
    have hrew : (S2.card : ℝ≥0∞) * ((2 ^ m : Nat) : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal ((S2.card : ℝ) / ((2 ^ m : Nat) : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast (show 0 < 2 ^ m by omega)),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]
    rw [hrew]; exact ENNReal.ofReal_le_ofReal hden_le

open scoped Classical in
/-- Master 5-subspace Flag Markov + zero-alpha union bound for `drawFlagPairs n`:
bounds the probability that ANY cycle draws `α_c = 0` OR any of the 5 primary-scale random
subspaces (`c1..c5 < n`) violates its Markov bound `Bad1..Bad5`. -/
theorem prEvent_drawFlagPairs_five_bad_le {m n : Nat} (hm1 : 1 ≤ m) (hm128 : m ≤ 128)
    (c1 c2 c3 c4 c5 : Nat) (hc1 : c1 < n) (hc2 : c2 < n) (hc3 : c3 < n) (hc4 : c4 < n) (hc5 : c5 < n)
    (Bad1 Bad2 Bad3 Bad4 Bad5 : Fin (2 ^ m) → Prop)
    {δ1 δ2 δ3 δ4 δ5 : ℝ} (hδ1 : 0 ≤ δ1) (hδ2 : 0 ≤ δ2) (hδ3 : 0 ≤ δ3) (hδ4 : 0 ≤ δ4) (hδ5 : 0 ≤ δ5)
    (hB1 : ((((Finset.univ : Finset (Fin (2 ^ m))).filter (fun α => α.val ≠ 0 ∧ Bad1 α)).card : ℝ) / ((2 ^ m - 1 : Nat) : ℝ)) ≤ δ1)
    (hB2 : ((((Finset.univ : Finset (Fin (2 ^ m))).filter (fun α => α.val ≠ 0 ∧ Bad2 α)).card : ℝ) / ((2 ^ m - 1 : Nat) : ℝ)) ≤ δ2)
    (hB3 : ((((Finset.univ : Finset (Fin (2 ^ m))).filter (fun α => α.val ≠ 0 ∧ Bad3 α)).card : ℝ) / ((2 ^ m - 1 : Nat) : ℝ)) ≤ δ3)
    (hB4 : ((((Finset.univ : Finset (Fin (2 ^ m))).filter (fun α => α.val ≠ 0 ∧ Bad4 α)).card : ℝ) / ((2 ^ m - 1 : Nat) : ℝ)) ≤ δ4)
    (hB5 : ((((Finset.univ : Finset (Fin (2 ^ m))).filter (fun α => α.val ≠ 0 ∧ Bad5 α)).card : ℝ) / ((2 ^ m - 1 : Nat) : ℝ)) ≤ δ5) :
    Pr{let ps ← drawFlagPairs n}[
      let as := ps.map (flagPairAlpha m)
      (∃ c < n, as.getD c 0 = 0) ∨
      (∃ h : as.getD c1 0 < 2 ^ m, as.getD c1 0 ≠ 0 ∧ Bad1 ⟨as.getD c1 0, h⟩) ∨
      (∃ h : as.getD c2 0 < 2 ^ m, as.getD c2 0 ≠ 0 ∧ Bad2 ⟨as.getD c2 0, h⟩) ∨
      (∃ h : as.getD c3 0 < 2 ^ m, as.getD c3 0 ≠ 0 ∧ Bad3 ⟨as.getD c3 0, h⟩) ∨
      (∃ h : as.getD c4 0 < 2 ^ m, as.getD c4 0 ≠ 0 ∧ Bad4 ⟨as.getD c4 0, h⟩) ∨
      (∃ h : as.getD c5 0 < 2 ^ m, as.getD c5 0 ≠ 0 ∧ Bad5 ⟨as.getD c5 0, h⟩)] ≤
      (n : ℝ≥0∞) * ((2 ^ m : Nat) : ℝ≥0∞)⁻¹ + ENNReal.ofReal (δ1 + δ2 + δ3 + δ4 + δ5) := by
  let _ : MeasurableSpace (List (BitVec 64 × BitVec 64)) := ⊤
  have : DiscreteMeasurableSpace (List (BitVec 64 × BitVec 64)) := ⟨fun _ => trivial⟩
  have hunion : ∀ (P Q : List (BitVec 64 × BitVec 64) → Prop),
      Pr{let ps ← drawFlagPairs n}[P ps ∨ Q ps] ≤
        Pr{let ps ← drawFlagPairs n}[P ps] + Pr{let ps ← drawFlagPairs n}[Q ps] := fun P Q => by
    rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
    exact MeasureTheory.measure_union_le _ _
  have h0 : Pr{let ps ← drawFlagPairs n}[∃ c < n, (ps.map (flagPairAlpha m)).getD c 0 = 0] ≤
      (n : ℝ≥0∞) * ((2 ^ m : Nat) : ℝ≥0∞)⁻¹ :=
    prEvent_drawFlagPairs_zero_le hm128 n
  have h1 := prEvent_drawFlagPairs_coord_markov_le hm1 hm128 hc1 Bad1 hδ1 hB1
  have h2 := prEvent_drawFlagPairs_coord_markov_le hm1 hm128 hc2 Bad2 hδ2 hB2
  have h3 := prEvent_drawFlagPairs_coord_markov_le hm1 hm128 hc3 Bad3 hδ3 hB3
  have h4 := prEvent_drawFlagPairs_coord_markov_le hm1 hm128 hc4 Bad4 hδ4 hB4
  have h5 := prEvent_drawFlagPairs_coord_markov_le hm1 hm128 hc5 Bad5 hδ5 hB5
  have hs := (hunion _ _).trans (add_le_add h0 ((hunion _ _).trans (add_le_add h1
    ((hunion _ _).trans (add_le_add h2 ((hunion _ _).trans (add_le_add h3
      ((hunion _ _).trans (add_le_add h4 h5)))))))))
  refine hs.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add hδ4 hδ5, ← ENNReal.ofReal_add hδ3 (by linarith only [hδ4, hδ5]),
      ← ENNReal.ofReal_add hδ2 (by linarith only [hδ3, hδ4, hδ5]),
      ← ENNReal.ofReal_add hδ1 (by linarith only [hδ2, hδ3, hδ4, hδ5])]
  congr 1; congr 1; ring

end Submission.Tower
