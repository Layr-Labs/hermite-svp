import Submission.Bkz.BkzEnumWeights

/-!
# RV64IM Execution Proof for BKZ Schnorr–Euchner Enumeration (`blk03..blk15`)

Proves exact RV64IM execution of the complete BKZ block enumeration routine
(`IDX_COMPUTE_WEIGHTS = 3580` → `IDX_INSERT_COPY_NEG = 4637` when `SLOT_FOUND = 1`
or `IDX_NO_IMPROVE = 5064` when `SLOT_FOUND = 0`), establishing:
1. Exact zigzag arithmetic (`z0_rv`, `s0_rv`, `zzVal`, `zzStep`), monotonicity of
   `|D * zzVal + C|`, surjectivity onto `ℤ`, contiguous integer-interval counting
   bounded by `levelBranchBound 2 u`, and 64-bit two's-complement signed exactness.
2. Compact per-block execution theorems for `blk06..blk15` using the opaque `ex_*`
   combinators from `BkzEnumWeights`.
3. Mutual/layered recursive subtree theorems (`zigzagSubtree_at` and `symSubtree_at`)
   with exact telescoping cycle/step bound `3 * enumNodeCycles cfg * maxEnumNodes 2 (u + 1) - enumNodeCycles cfg`
   and global optimality over `ℤ^s \ {0}` (using `-z` symmetry in `symSubtree_at`).
4. Master theorem `bkz_enum_at` connecting `blk03..blk15` directly to
   `BlockEnumeration.blockClearedNorm` for `BkzMathBridge.BkzStepRel`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

namespace HermiteSVP.Bkz.EnumExecution

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll ControlLoop64 StraightExecution CellLayout64 CellHeap64 CellControl64
open HermiteSVP.Bkz HermiteSVP.Bkz.Encode HermiteSVP.Bkz.Layout
open HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState
open HermiteSVP.Bkz.EnumWeights

/-! ## Section 1: Pure Zigzag Enumeration Arithmetic & Signed-64 BitVec Exactness -/

def z0_rv (D C : Int) : Int := (D - 2 * C).fdiv (2 * D)

def s0_rv (D C : Int) : Int := if 0 < D * z0_rv D C + C then -1 else 1

def zzVal (z0 s0 : Int) (m : Nat) : Int :=
  if m % 2 = 0 then z0 - ((m / 2 : Nat) : Int) * s0
  else z0 + (((m / 2 + 1 : Nat) : Int)) * s0

def zzStep (s0 : Int) (m : Nat) : Int :=
  if m % 2 = 0 then (((m + 1 : Nat) : Int)) * s0
  else -((((m + 1 : Nat) : Int)) * s0)

def stepNext (st : Int) : Int := (if st < 0 then 1 else -1) - st

theorem z0_rv_bounds {D : Int} (hD : 0 < D) (C : Int) :
    -D < 2 * (D * z0_rv D C + C) ∧ 2 * (D * z0_rv D C + C) ≤ D := by
  have h2D : (0 : Int) < 2 * D := by omega
  have hdiv := Int.fdiv_mul_add_fmod (D - 2 * C) (2 * D)
  have hmod_nn : 0 ≤ (D - 2 * C).fmod (2 * D) := Int.fmod_nonneg_of_pos _ h2D
  have hmod_lt : (D - 2 * C).fmod (2 * D) < 2 * D := Int.fmod_lt_of_pos _ h2D
  unfold z0_rv
  have heq : 2 * (D * (D - 2 * C).fdiv (2 * D) + C) = D - (D - 2 * C).fmod (2 * D) := by linarith
  omega

theorem s0_rv_cases (D C : Int) : s0_rv D C = 1 ∨ s0_rv D C = -1 := by
  unfold s0_rv; split_ifs <;> simp

theorem zzVal_zero (z0 s0 : Int) : zzVal z0 s0 0 = z0 := by
  simp [zzVal]

theorem zzStep_zero (s0 : Int) : zzStep s0 0 = s0 := by
  simp [zzStep]

theorem zzVal_succ (z0 s0 : Int) (m : Nat) :
    zzVal z0 s0 (m + 1) = zzVal z0 s0 m + zzStep s0 m := by
  unfold zzVal zzStep
  by_cases he : m % 2 = 0
  · have h1 : (m + 1) % 2 ≠ 0 := by omega
    have hdiv : (m + 1) / 2 = m / 2 := by omega
    have hm : m = 2 * (m / 2) := by omega
    simp only [he, h1, ↓reduceIte, hdiv]
    have hcast : ((m + 1 : Nat) : Int) = 2 * ((m / 2 : Nat) : Int) + 1 := by omega
    have hcast2 : (((m / 2 + 1 : Nat) : Int)) = ((m / 2 : Nat) : Int) + 1 := by omega
    rw [hcast, hcast2]; ring
  · have h1 : (m + 1) % 2 = 0 := by omega
    have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
    have hm : m = 2 * (m / 2) + 1 := by omega
    simp only [he, h1, ↓reduceIte, hdiv]
    have hcast : ((m + 1 : Nat) : Int) = 2 * ((m / 2 : Nat) : Int) + 2 := by omega
    have hcast2 : (((m / 2 + 1 : Nat) : Int)) = ((m / 2 : Nat) : Int) + 1 := by omega
    rw [hcast, hcast2]; ring

theorem zzStep_succ {s0 : Int} (hs0 : s0 = 1 ∨ s0 = -1) (m : Nat) :
    zzStep s0 (m + 1) = stepNext (zzStep s0 m) := by
  unfold zzStep stepNext
  rcases hs0 with rfl | rfl
  · by_cases he : m % 2 = 0
    · have h1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [he, h1, ↓reduceIte, mul_one]
      have hpos : ¬ (((m + 1 : Nat) : Int) < 0) := by omega
      simp only [hpos, ↓reduceIte]; omega
    · have h1 : (m + 1) % 2 = 0 := by omega
      simp only [he, h1, ↓reduceIte, mul_one]
      have hneg : -((m + 1 : Nat) : Int) < 0 := by omega
      simp only [hneg, ↓reduceIte]; omega
  · by_cases he : m % 2 = 0
    · have h1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [he, h1, ↓reduceIte, mul_neg, mul_one, neg_neg]
      have hneg : -((m + 1 : Nat) : Int) < 0 := by omega
      simp only [hneg, ↓reduceIte]; omega
    · have h1 : (m + 1) % 2 = 0 := by omega
      simp only [he, h1, ↓reduceIte, mul_neg, mul_one, neg_neg]
      have hpos : ¬ (((m + 1 : Nat) : Int) < 0) := by omega
      simp only [hpos, ↓reduceIte]; omega

theorem zzStep_abs {s0 : Int} (hs0 : s0 = 1 ∨ s0 = -1) (m : Nat) : |zzStep s0 m| = (m + 1 : Int) := by
  unfold zzStep
  rcases hs0 with rfl | rfl <;> split_ifs <;> simp only [mul_one, mul_neg, neg_neg, abs_neg] <;>
    exact abs_of_pos (by omega)

theorem zzVal_abs_eq {D : Int} (hD : 0 < D) (C : Int) (m : Nat) :
    let r := D * z0_rv D C + C
    let s0 := s0_rv D C
    let ρ := -s0 * r
    |D * zzVal (z0_rv D C) s0 m + C| =
      if m % 2 = 0 then ((m / 2 : Nat) : Int) * D + ρ
      else (((m / 2 + 1 : Nat) : Int)) * D - ρ := by
  intro r s0 ρ
  have hb := z0_rv_bounds hD C
  have hρ_bounds : 0 ≤ 2 * ρ ∧ 2 * ρ ≤ D := by
    dsimp only [ρ, s0, r, s0_rv]
    split_ifs <;> omega
  have hs0_cases : s0 = 1 ∨ s0 = -1 := s0_rv_cases D C
  have hs0_sq : s0 * s0 = 1 := by rcases hs0_cases with h | h <;> rw [h] <;> norm_num
  have hr_eq : r = -s0 * ρ := by
    dsimp only [ρ]
    calc r = (s0 * s0) * r := by rw [hs0_sq, one_mul]
      _ = -s0 * (-s0 * r) := by ring
  unfold zzVal
  by_cases he : m % 2 = 0
  · simp only [he, ↓reduceIte]
    have hrew : D * (z0_rv D C - ((m / 2 : Nat) : Int) * s0) + C =
        -s0 * (((m / 2 : Nat) : Int) * D + ρ) := by
      have : D * (z0_rv D C - ((m / 2 : Nat) : Int) * s0) + C = r - ((m / 2 : Nat) : Int) * D * s0 := by
        dsimp only [r]; ring
      rw [this, hr_eq]; ring
    rw [hrew, abs_mul, abs_neg]
    have hsabs : |s0| = 1 := by rcases hs0_cases with h | h <;> rw [h] <;> norm_num
    rw [hsabs, one_mul, abs_of_nonneg (by nlinarith [Nat.cast_nonneg (α := Int) (m / 2)])]
  · simp only [he, ↓reduceIte]
    have hrew : D * (z0_rv D C + (((m / 2 + 1 : Nat) : Int)) * s0) + C =
        s0 * ((((m / 2 + 1 : Nat) : Int)) * D - ρ) := by
      have : D * (z0_rv D C + (((m / 2 + 1 : Nat) : Int)) * s0) + C = r + (((m / 2 + 1 : Nat) : Int)) * D * s0 := by
        dsimp only [r]; ring
      rw [this, hr_eq]; ring
    rw [hrew, abs_mul]
    have hsabs : |s0| = 1 := by rcases hs0_cases with h | h <;> rw [h] <;> norm_num
    have hpos : 0 ≤ (((m / 2 + 1 : Nat) : Int)) * D - ρ := by
      have hge1 : (1 : Int) ≤ (((m / 2 + 1 : Nat) : Int)) := by omega
      nlinarith
    rw [hsabs, one_mul, abs_of_nonneg hpos]

theorem zzVal_abs_mono_step {D : Int} (hD : 0 < D) (C : Int) (m : Nat) :
    |D * zzVal (z0_rv D C) (s0_rv D C) m + C| ≤
      |D * zzVal (z0_rv D C) (s0_rv D C) (m + 1) + C| := by
  rw [zzVal_abs_eq hD C m, zzVal_abs_eq hD C (m + 1)]
  have hb := z0_rv_bounds hD C
  have hρ : 0 ≤ 2 * (-s0_rv D C * (D * z0_rv D C + C)) ∧
      2 * (-s0_rv D C * (D * z0_rv D C + C)) ≤ D := by
    unfold s0_rv; split_ifs <;> omega
  by_cases he : m % 2 = 0
  · have h1 : (m + 1) % 2 ≠ 0 := by omega
    have hdiv : (m + 1) / 2 = m / 2 := by omega
    simp only [he, h1, ↓reduceIte, hdiv]
    have hcast : (((m / 2 + 1 : Nat) : Int)) = ((m / 2 : Nat) : Int) + 1 := by omega
    rw [hcast]; nlinarith
  · have h1 : (m + 1) % 2 = 0 := by omega
    have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
    simp only [he, h1, ↓reduceIte, hdiv]
    nlinarith

theorem zzVal_abs_mono {D : Int} (hD : 0 < D) (C : Int) {m₁ m₂ : Nat} (hle : m₁ ≤ m₂) :
    |D * zzVal (z0_rv D C) (s0_rv D C) m₁ + C| ≤
      |D * zzVal (z0_rv D C) (s0_rv D C) m₂ + C| := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (zzVal_abs_mono_step hD C _)

theorem zzVal_sq_mono {D : Int} (hD : 0 < D) (C : Int) {m₁ m₂ : Nat} (hle : m₁ ≤ m₂) :
    (D * zzVal (z0_rv D C) (s0_rv D C) m₁ + C) ^ 2 ≤
      (D * zzVal (z0_rv D C) (s0_rv D C) m₂ + C) ^ 2 := by
  have h := zzVal_abs_mono hD C hle
  have hsq : |D * zzVal (z0_rv D C) (s0_rv D C) m₁ + C| ^ 2 ≤
      |D * zzVal (z0_rv D C) (s0_rv D C) m₂ + C| ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h 2
  simpa only [sq_abs] using hsq

theorem zzVal_surjective (z0 : Int) {s0 : Int} (hs0 : s0 = 1 ∨ s0 = -1) (v : Int) :
    ∃ m : Nat, zzVal z0 s0 m = v := by
  have hs0_sq : s0 * s0 = 1 := by rcases hs0 with rfl | rfl <;> norm_num
  let d := (v - z0) * s0
  by_cases hd : d ≤ 0
  · refine ⟨2 * (-d).toNat, ?_⟩
    unfold zzVal
    have he : (2 * (-d).toNat) % 2 = 0 := by omega
    have hdiv : (2 * (-d).toNat) / 2 = (-d).toNat := by omega
    simp only [he, ↓reduceIte, hdiv]
    have hto : (((-d).toNat : Nat) : Int) = -d := Int.toNat_of_nonneg (by omega)
    rw [hto]
    calc z0 - -d * s0 = z0 + (v - z0) * (s0 * s0) := by dsimp only [d]; ring
      _ = v := by rw [hs0_sq]; ring
  · refine ⟨2 * (d - 1).toNat + 1, ?_⟩
    unfold zzVal
    have hne : (2 * (d - 1).toNat + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * (d - 1).toNat + 1) / 2 = (d - 1).toNat := by omega
    simp only [hne, ↓reduceIte, hdiv]
    have hto : (((d - 1).toNat + 1 : Nat) : Int) = d := by
      have : (((d - 1).toNat : Nat) : Int) = d - 1 := Int.toNat_of_nonneg (by omega)
      omega
    rw [hto]
    calc z0 + d * s0 = z0 + (v - z0) * (s0 * s0) := by dsimp only [d]; ring
      _ = v := by rw [hs0_sq]; ring

theorem zzVal_interval_bounds (z0 : Int) {s0 : Int} (hs0 : s0 = 1 ∨ s0 = -1)
    {M : Nat} (hM : 1 ≤ M) :
    ∃ lo hi : Int, lo ≤ hi ∧ (hi - lo).toNat + 1 = M ∧
      (∃ m₁ < M, zzVal z0 s0 m₁ = lo) ∧ (∃ m₂ < M, zzVal z0 s0 m₂ = hi) := by
  rcases Nat.eq_or_lt_of_le hM with rfl | hM2
  · exact ⟨z0, z0, le_rfl, by simp, ⟨0, by omega, zzVal_zero z0 s0⟩, ⟨0, by omega, zzVal_zero z0 s0⟩⟩
  · have hM_sub1 : M - 1 < M := by omega
    have hM_sub2 : M - 2 < M := by omega
    rcases hs0 with rfl | rfl
    · refine ⟨z0 - (((M - 1) / 2 : Nat) : Int), z0 + ((M / 2 : Nat) : Int), by omega, by omega, ?_, ?_⟩
      · by_cases he : (M - 1) % 2 = 0
        · refine ⟨M - 1, hM_sub1, ?_⟩; unfold zzVal; simp [he]
        · refine ⟨M - 2, hM_sub2, ?_⟩; unfold zzVal
          have h2 : (M - 2) % 2 = 0 := by omega
          have hd : (M - 2) / 2 = (M - 1) / 2 := by omega
          simp [h2, hd]
      · by_cases he : (M - 1) % 2 = 0
        · refine ⟨M - 2, hM_sub2, ?_⟩; unfold zzVal
          have h2 : (M - 2) % 2 ≠ 0 := by omega
          have hd : (M - 2) / 2 + 1 = M / 2 := by omega
          simp [h2, hd]
        · refine ⟨M - 1, hM_sub1, ?_⟩; unfold zzVal
          have hd : (M - 1) / 2 + 1 = M / 2 := by omega
          simp [he, hd]
    · refine ⟨z0 - ((M / 2 : Nat) : Int), z0 + (((M - 1) / 2 : Nat) : Int), by omega, by omega, ?_, ?_⟩
      · by_cases he : (M - 1) % 2 = 0
        · refine ⟨M - 2, hM_sub2, ?_⟩; unfold zzVal
          have h2 : (M - 2) % 2 ≠ 0 := by omega
          have hd : (M - 2) / 2 + 1 = M / 2 := by omega
          simp only [h2, ↓reduceIte, hd, mul_neg, mul_one]; ring
        · refine ⟨M - 1, hM_sub1, ?_⟩; unfold zzVal
          have hd : (M - 1) / 2 + 1 = M / 2 := by omega
          simp only [he, ↓reduceIte, hd, mul_neg, mul_one]; ring
      · by_cases he : (M - 1) % 2 = 0
        · refine ⟨M - 1, hM_sub1, ?_⟩; unfold zzVal
          simp only [he, ↓reduceIte, mul_neg, mul_one]; ring
        · refine ⟨M - 2, hM_sub2, ?_⟩; unfold zzVal
          have h2 : (M - 2) % 2 = 0 := by omega
          have hd : (M - 2) / 2 = (M - 1) / 2 := by omega
          simp only [h2, ↓reduceIte, hd, mul_neg, mul_one]; ring

theorem levelBranchBound_two_pos (u : Nat) : 1 ≤ levelBranchBound 2 u := by
  unfold levelBranchBound; omega

theorem levelBranchBound_two_lt_pow20 {u : Nat} (hu : u < 36) :
    levelBranchBound 2 u < 2 ^ 20 := by
  unfold levelBranchBound
  have hnum : (2 : Rat).num.toNat = 2 := by decide
  have hden : (2 : Rat).den = 1 := by decide
  rw [hnum, hden, one_pow, Nat.div_one]
  have hlt : 4 * 2 ^ u < (2 ^ 20 - 1) * (2 ^ 20 - 1) := by
    have hp : 2 ^ u ≤ 2 ^ 35 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsq : Nat.sqrt (4 * 2 ^ u) < 2 ^ 20 - 1 := Nat.sqrt_lt'.mpr hlt
  omega

theorem maxEnumNodes_pos (α : Rat) (r : Nat) : 1 ≤ maxEnumNodes α r := by
  cases r with
  | zero => unfold maxEnumNodes; omega
  | succ u => unfold maxEnumNodes; omega

theorem maxEnumNodes_mono {α : Rat} {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) :
    maxEnumNodes α r₁ ≤ maxEnumNodes α r₂ := by
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
    change maxEnumNodes α r₁ ≤ 1 + levelBranchBound α m * maxEnumNodes α m
    have hb : 1 ≤ levelBranchBound α m := by unfold levelBranchBound; omega
    have hm : maxEnumNodes α m ≤ levelBranchBound α m * maxEnumNodes α m :=
      Nat.le_mul_of_pos_left _ hb
    omega

/-! ### Coordinate, Tail-Sum, and Cleared-Norm Positivity Bounds -/

theorem rvClearedNorm_pos_of_ne_zero {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (hvalid : sState.Valid) (hind : sState.b.independent)
    (pos stop : Nat) (hstop : stop ≤ n) {z : Fin (stop - pos) → Int} (hz : z ≠ 0) :
    0 < rvClearedNorm sState pos stop hstop z := by
  have htel := rvTelFactor_pos sState hvalid hind pos stop hstop
  rw [← mul_pos_iff_of_pos_left htel, rvTelFactor_mul_rvClearedNorm]
  -- Pick the largest nonzero index `tMax` of `z`; at `tMax`, `blockTailSum = 0` so `blockNumer = D * z tMax ≠ 0`.
  have hex : ∃ u : Fin (stop - pos), z u ≠ 0 := by
    by_contra hall; push Not at hall; exact hz (funext hall)
  obtain ⟨u0, hu0⟩ := hex
  let S : Finset (Fin (stop - pos)) := Finset.univ.filter (fun t => z t ≠ 0)
  have hu0_mem : u0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩
  let uMax := S.max' ⟨u0, hu0_mem⟩
  have huMax_ne : z uMax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S ⟨u0, hu0_mem⟩)).2
  have htail0 : blockTailSum sState pos stop hstop z uMax = 0 := by
    unfold blockTailSum
    refine Finset.sum_eq_zero fun t ht => ?_
    have hgt : uMax < t := Finset.mem_Ioi.mp ht
    have hzt : z t = 0 := by
      by_contra hne
      have hle : t ≤ uMax := Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact not_lt_of_ge hle hgt
    rw [hzt, mul_zero]
  have hnum_ne : blockNumer sState pos stop hstop z uMax ≠ 0 := by
    unfold blockNumer; rw [htail0, add_zero]
    exact mul_ne_zero (blockD1_pos sState hvalid hind pos stop hstop uMax).ne' huMax_ne
  have hterm_pos : 0 < blockWeight sState pos stop hstop uMax *
      (blockNumer sState pos stop hstop z uMax) ^ 2 :=
    mul_pos (blockWeight_pos sState hvalid hind pos stop hstop uMax) (sq_pos_of_ne_zero hnum_ne)
  have hle : blockWeight sState pos stop hstop uMax * (blockNumer sState pos stop hstop z uMax) ^ 2 ≤
      blockClearedNorm sState pos stop hstop z :=
    Finset.single_le_sum (fun u _ => mul_nonneg (blockWeight_pos sState hvalid hind pos stop hstop u).le (sq_nonneg _))
      (Finset.mem_univ uMax)
  linarith

theorem suffix_coord_lt_two_pow_42 {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (r : Nat) (z : Fin (stop - pos) → Int)
    (hsuf : rvSuffixNorm sState pos stop ctx.stopLe r z ≤
      rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop))
    (u : Fin (stop - pos)) (hu : r ≤ u.val) :
    |z u| < (2 : Int) ^ 42 := by
  have hs_ge2 := ctx.s_ge_two
  have hs_le36 : stop - pos ≤ 36 := le_trans ctx.sLe ctx.betaLe
  have htel := rvTelFactor_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe
  have hsuf_block : suffixClearedNorm sState pos stop ctx.stopLe r z ≤
      blockWeight sState pos stop ctx.stopLe ⟨0, by omega⟩ *
        (blockD1 sState pos stop ctx.stopLe ⟨0, by omega⟩) ^ 2 := by
    rw [← rvTelFactor_mul_rvSuffixNorm, ← rvTelFactor_mul_rvWeight, mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left hsuf htel.le
    rw [rvClearedNorm_unit0 sState ctx.boundary.valid ctx.boundary.independent pos stop (by omega) ctx.stopLe] at hmul
    exact hmul
  have hcb := suffix_coord_bound sState ctx.boundary.valid ctx.boundary.independent
    (δ := 3 / 4) (by norm_num) (by norm_num) ctx.reduced pos stop (by omega) ctx.stopLe r z hsuf_block u hu
  have hα_eq : (((1 : Rat) / ((3 : Rat) / 4 - 1 / 4) : Rat) : ℝ) = 2 := by norm_num
  rw [hα_eq] at hcb
  have hpow_le : (3 / 2 : ℝ) ^ (stop - pos - 1 - u.val) ≤ (3 / 2 : ℝ) ^ (stop - pos - 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have heq_b : (3 / 2 : ℝ) ^ (stop - pos - 1) * Real.sqrt ((2 : ℝ) ^ (stop - pos - 1)) =
      enumCoordBound (stop - pos) 2 := by
    have hsq : ∀ t : Nat, Real.sqrt ((2 : ℝ) ^ t) = (Real.sqrt 2) ^ t := fun t => by
      induction t with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
    unfold enumCoordBound
    rw [mul_pow, hsq]
  have hlt_real : |(z u : ℝ)| < (2 : ℝ) ^ 42 :=
    (hcb.trans ((mul_le_mul_of_nonneg_right hpow_le (Real.sqrt_nonneg _)).trans_eq heq_b)).trans_lt
      (enumCoordBound_lt_two_pow_42 hs_le36 (by norm_num) le_rfl)
  have hcast : ((|z u| : Int) : ℝ) < (((2 : Int) ^ 42 : Int) : ℝ) := by
    simpa only [Int.cast_abs, Int.cast_pow, Int.cast_ofNat] using hlt_real
  exact_mod_cast hcast

def partialTailSum {k : Nat} (sState : Hex.Internal.LLLState k k)
    (pos stop : Nat) (hstop : stop ≤ k) (z : Fin (stop - pos) → Int)
    (u : Fin (stop - pos)) (r : Nat) : Int :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin (stop - pos) => u.val < t.val ∧ t.val < r),
    blockNu sState pos stop hstop t u * z t

theorem partialTailSum_base {k : Nat} (sState : Hex.Internal.LLLState k k)
    (pos stop : Nat) (hstop : stop ≤ k) (z : Fin (stop - pos) → Int) (u : Fin (stop - pos)) :
    partialTailSum sState pos stop hstop z u (u.val + 1) = 0 := by
  unfold partialTailSum
  have hempty : Finset.univ.filter (fun t : Fin (stop - pos) => u.val < t.val ∧ t.val < u.val + 1) = ∅ := by
    ext t; simp
  rw [hempty, Finset.sum_empty]

theorem partialTailSum_succ {k : Nat} (sState : Hex.Internal.LLLState k k)
    (pos stop : Nat) (hstop : stop ≤ k) (z : Fin (stop - pos) → Int)
    (u : Fin (stop - pos)) {r : Nat} (hur : u.val < r) (hrs : r < stop - pos) :
    partialTailSum sState pos stop hstop z u (r + 1) =
      partialTailSum sState pos stop hstop z u r +
        blockNu sState pos stop hstop ⟨r, hrs⟩ u * z ⟨r, hrs⟩ := by
  unfold partialTailSum
  let rFin : Fin (stop - pos) := ⟨r, hrs⟩
  have hsplit : Finset.univ.filter (fun t : Fin (stop - pos) => u.val < t.val ∧ t.val < r + 1) =
      insert rFin (Finset.univ.filter (fun t : Fin (stop - pos) => u.val < t.val ∧ t.val < r)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, rFin]; omega
  have hnotmem : rFin ∉ Finset.univ.filter (fun t : Fin (stop - pos) => u.val < t.val ∧ t.val < r) := by
    simp [rFin]
  rw [hsplit, Finset.sum_insert hnotmem, add_comm]

theorem partialTailSum_top {k : Nat} (sState : Hex.Internal.LLLState k k)
    (pos stop : Nat) (hstop : stop ≤ k) (z : Fin (stop - pos) → Int) (u : Fin (stop - pos)) :
    partialTailSum sState pos stop hstop z u (stop - pos) =
      blockTailSum sState pos stop hstop z u := by
  unfold partialTailSum blockTailSum
  congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Fin.lt_def, t.isLt, and_true]

theorem partialTailSum_abs_bound {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (z : Fin (stop - pos) → Int) (u : Fin (stop - pos)) (r : Nat)
    (hz42 : ∀ t : Fin (stop - pos), u.val < t.val → |z t| < (2 : Int) ^ 42) :
    2 * |partialTailSum sState pos stop ctx.stopLe z u r| ≤
      36 * (2 : Int) ^ 42 * blockD1 sState pos stop ctx.stopLe u := by
  have hs_le36 : stop - pos ≤ 36 := le_trans ctx.sLe ctx.betaLe
  let S := Finset.univ.filter (fun t : Fin (stop - pos) => u.val < t.val ∧ t.val < r)
  have hcard : S.card ≤ 36 := (Finset.card_le_univ S).trans (by simp [Fintype.card_fin]; omega)
  have hD_pos := blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe u
  have hsum : 2 * |partialTailSum sState pos stop ctx.stopLe z u r| ≤
      ∑ t ∈ S, (2 : Int) ^ 42 * blockD1 sState pos stop ctx.stopLe u := by
    calc 2 * |partialTailSum sState pos stop ctx.stopLe z u r|
        ≤ 2 * ∑ t ∈ S, |blockNu sState pos stop ctx.stopLe t u * z t| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ = ∑ t ∈ S, 2 * |blockNu sState pos stop ctx.stopLe t u| * |z t| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_; rw [abs_mul]; ring
      _ ≤ ∑ t ∈ S, blockD1 sState pos stop ctx.stopLe u * (2 : Int) ^ 42 := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hgt : u.val < t.val := (Finset.mem_filter.mp ht).2.1
          have hν := nu_abs_le_half_det ctx.boundary ctx.reduced ⟨pos + t.val, by have := ctx.stopLe; omega⟩
            ⟨pos + u.val, by have := ctx.stopLe; omega⟩ (by show pos + u.val < pos + t.val; omega)
          have hzt := (hz42 t hgt).le
          exact mul_le_mul hν hzt (abs_nonneg _) hD_pos.le
      _ = ∑ t ∈ S, (2 : Int) ^ 42 * blockD1 sState pos stop ctx.stopLe u := by
          refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcardI : (S.card : Int) ≤ 36 := by exact_mod_cast hcard
  have hterm_nn : (0 : Int) ≤ (2 : Int) ^ 42 * blockD1 sState pos stop ctx.stopLe u :=
    mul_nonneg (by positivity) hD_pos.le
  calc 2 * |partialTailSum sState pos stop ctx.stopLe z u r|
      ≤ (S.card : Int) * ((2 : Int) ^ 42 * blockD1 sState pos stop ctx.stopLe u) := hsum
    _ ≤ 36 * ((2 : Int) ^ 42 * blockD1 sState pos stop ctx.stopLe u) :=
        mul_le_mul_of_nonneg_right hcardI hterm_nn
    _ = 36 * (2 : Int) ^ 42 * blockD1 sState pos stop ctx.stopLe u := by ring

theorem partialTailSum_natAbs_lt {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (z : Fin (stop - pos) → Int) (u : Fin (stop - pos)) (r : Nat)
    (hz42 : ∀ t : Fin (stop - pos), u.val < t.val → |z t| < (2 : Int) ^ 42) :
    (partialTailSum sState pos stop ctx.stopLe z u r).natAbs <
      2 ^ (32 * (detLimbBound cfg + 2)) := by
  have h1 := partialTailSum_abs_bound ctx z u r hz42
  have hD_lt := det_natAbs_lt_limb ctx.kLe ctx.boundary ⟨pos + u.val + 1, by have := ctx.stopLe; omega⟩
  have hD_pos := blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe u
  have hD_int : blockD1 sState pos stop ctx.stopLe u < (2 : Int) ^ (32 * detLimbBound cfg) := by
    unfold blockD1
    have hcast : (((sState.d.get ⟨pos + u.val + 1, by have := ctx.stopLe; omega⟩ : Int)).natAbs : Int) <
        ((2 ^ (32 * detLimbBound cfg) : Nat) : Int) := by exact_mod_cast hD_lt
    rw [Int.natAbs_of_nonneg (Nat.cast_nonneg _)] at hcast; exact hcast
  have habs_lt : |partialTailSum sState pos stop ctx.stopLe z u r| <
      (2 : Int) ^ 64 * (2 : Int) ^ (32 * detLimbBound cfg) := by
    have hmul : 18 * (2 : Int) ^ 42 * blockD1 sState pos stop ctx.stopLe u <
        (2 : Int) ^ 64 * (2 : Int) ^ (32 * detLimbBound cfg) := by
      have hc : (18 * (2 : Int) ^ 42) < (2 : Int) ^ 64 := by norm_num
      exact mul_lt_mul'' hc hD_int (by positivity) hD_pos.le
    omega
  rw [← pow_add] at habs_lt
  have hexp : 64 + 32 * detLimbBound cfg = 32 * (detLimbBound cfg + 2) := by ring
  rw [hexp, Int.abs_eq_natAbs] at habs_lt
  exact_mod_cast habs_lt

theorem z0_rv_abs_le_pow47 {D C : Int} (hD : 0 < D)
    (hC : 2 * |C| ≤ 36 * (2 : Int) ^ 42 * D) :
    |z0_rv D C| < (2 : Int) ^ 47 := by
  have hb := z0_rv_bounds hD C
  have h2D : 2 * D * |z0_rv D C| = |2 * (D * z0_rv D C)| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2), abs_of_pos hD]; ring
  have htri : |2 * (D * z0_rv D C)| ≤ |2 * (D * z0_rv D C + C)| + 2 * |C| := by
    have h1 := abs_sub (2 * (D * z0_rv D C + C)) (2 * C)
    have h2 : 2 * (D * z0_rv D C + C) - 2 * C = 2 * (D * z0_rv D C) := by ring
    have h2C : |2 * C| = 2 * |C| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2)]
    rw [h2, h2C] at h1; exact h1
  have hr : |2 * (D * z0_rv D C + C)| ≤ D := abs_le.mpr ⟨by omega, hb.2⟩
  have htot : 2 * D * |z0_rv D C| < 2 * D * (2 : Int) ^ 47 := by
    have hlt : (1 + 36 * (2 : Int) ^ 42) * D < (2 * (2 : Int) ^ 47) * D :=
      mul_lt_mul_of_pos_right (by norm_num) hD
    linarith
  exact lt_of_mul_lt_mul_left htot (by omega)

/-! ### Signed-64 Two's-Complement Exactness Helpers -/

theorem bv_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) := by
  rw [BitVec.ofInt_add]

theorem bv_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  exact (eq_sub_of_add_eq (by rw [← BitVec.ofInt_add, sub_add_cancel])).symm

theorem bv_ofInt_add_one (a : Int) :
    BitVec.ofInt 64 a + signExtend12 (1 : BitVec 12) = BitVec.ofInt 64 (a + 1) := by
  have h1 : signExtend12 (1 : BitVec 12) = BitVec.ofInt 64 1 := by decide
  rw [h1, BitVec.ofInt_add]

theorem bv_ofInt_toInt_small {x : Int} (hx : |x| < (2 : Int) ^ 60) :
    (BitVec.ofInt 64 x).toInt = x := by
  have h := abs_lt.mp hx
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

theorem bv_ofInt_eq_zero_iff {x : Int} (hx : |x| < (2 : Int) ^ 60) :
    BitVec.ofInt 64 x = 0#64 ↔ x = 0 := by
  constructor
  · intro h
    have ht := congrArg BitVec.toInt h
    rw [bv_ofInt_toInt_small hx] at ht
    simpa using ht
  · rintro rfl; decide

theorem bv_ofInt_srli63 {x : Int} (hx : |x| < (2 : Int) ^ 60) :
    (BitVec.ofInt 64 x) >>> 63 = if x < 0 then 1#64 else 0#64 := by
  have h := abs_lt.mp hx
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt]
  by_cases hneg : x < 0
  · rw [if_pos hneg]
    have hmod : (x % ((2 ^ 64 : Nat) : Int)).toNat = (2 ^ 64 : Nat) - x.natAbs := by omega
    rw [hmod]
    have hlt : x.natAbs < 2 ^ 63 := by omega
    have hsh : ((2 ^ 64 - x.natAbs) >>> 63) = 1 := by
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [hsh]; rfl
  · rw [if_neg hneg]
    have hmod : (x % ((2 ^ 64 : Nat) : Int)).toNat = x.toNat := by omega
    rw [hmod]
    have hlt : x.toNat < 2 ^ 63 := by omega
    have hsh : (x.toNat >>> 63) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [hsh]; rfl

theorem bv_step_update {x : Int} (hx : |x| < (2 : Int) ^ 60) :
    let b := (BitVec.ofInt 64 x) >>> 63
    ((b + b) + signExtend12 (-1 : BitVec 12)) - BitVec.ofInt 64 x =
      BitVec.ofInt 64 (stepNext x) := by
  dsimp only [stepNext]
  rw [bv_ofInt_srli63 hx]
  by_cases hneg : x < 0
  · simp only [hneg, ↓reduceIte]
    have h1 : (1#64 + 1#64) + signExtend12 (-1 : BitVec 12) = BitVec.ofInt 64 1 := by decide
    rw [h1, bv_ofInt_sub]
  · simp only [hneg, ↓reduceIte]
    have hm1 : (0#64 + 0#64) + signExtend12 (-1 : BitVec 12) = BitVec.ofInt 64 (-1) := by decide
    rw [hm1, bv_ofInt_sub]

theorem bv_ofInt_s0_from_isPos (p : Prop) [Decidable p] :
    let b : Word := if p then 1 else 0
    BitVec.ofNat 64 1 - (b + b) = BitVec.ofInt 64 (if p then -1 else 1) := by
  dsimp only
  split_ifs <;> decide

/-! ## Section 2: Compact Per-Block Execution Theorems (`blk06..blk15`) -/

/-! ### Block 6: `blk06_enumEnter` (`3866..3910`) -/

theorem blk06_enumEnter_zigzag_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop topNz : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (htop_ne : topNz ≠ stop - pos) (htop_lt : topNz < 2 ^ 60)
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_ENTER)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (htopSlot : s0.getMem (slotAddress heap SLOT_TOP_NZ) = BitVec.ofNat 64 topNz)
    (hsSlot : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos)) :
    ∃ t, Cps (bkzImage cfg) regions s0 t 4 4 ∧
      t.pc = pcAt IDX_ENUM_ENTER_ZIGZAG ∧ t.mem = s0.mem ∧
      t.getReg .x29 = s0.getReg .x29 ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b06
  unfold blk06_enumEnter at hslices
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 3868) (by unfold IDX_ENUM_ENTER; rfl)
  have ⟨p1, _⟩ := hslices.seq_cons_eq (next := 3870) (by rw [len_gateEq])
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3866) (by omega)
    .x21 (by decide) (by unfold SLOT_TOP_NZ; omega) p0.head s0 hpc h29 ctx.acc
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_22, hr2⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3867) (by omega)
    .x22 (by decide) (by unfold SLOT_S; omega) p0.tail.head s1 hpc1 h1_29 ctx.acc
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 topNz := (hr2 .x21 (by decide)).trans (hr1_21.trans htopSlot)
  have h2_22 : s2.getReg .x22 = BitVec.ofNat 64 (stop - pos) := hr2_22.trans ((congrFun hm0 _).trans hsSlot)
  have hne : s2.getReg .x21 ≠ s2.getReg .x22 := by
    rw [h2_21, h2_22]; intro heq
    have hv := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by have := ctx.sLe; have := ctx.betaLe; omega)] at hv
    exact htop_ne hv
  obtain ⟨s3, gs, hc2, hgs, hpc3, hm2, hr3⟩ := gateEq_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENUM_ENTER_ZIGZAG; omega) .x21 .x22 p1 s2 hpc2
  simp only [hne, ↓reduceIte] at hgs hpc3; subst hgs
  exact ⟨s3, (hc0.trans hc1).trans hc2, hpc3, hm2.trans (hm1.trans hm0),
    ((hr3 .x29).trans ((hr2 .x29 (by decide)).trans h1_29)).trans h29.symm,
    (hr3 .x30).trans ((hr2 .x30 (by decide)).trans (hr1 .x30 (by decide)))⟩

theorem blk06_enumEnter_sym0_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_ENTER)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (htopSlot : s0.getMem (slotAddress heap SLOT_TOP_NZ) = BitVec.ofNat 64 (stop - pos))
    (hsSlot : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (huSlot : s0.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 0) :
    ∃ t, Cps (bkzImage cfg) regions s0 t 6 6 ∧
      t.pc = pcAt IDX_ENUM_BACKTRACK ∧ t.mem = s0.mem ∧
      t.getReg .x29 = s0.getReg .x29 ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b06
  unfold blk06_enumEnter at hslices
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 3868) (by unfold IDX_ENUM_ENTER; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 3870) (by rw [len_gateEq])
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 3871) rfl
  have ⟨p3, _⟩ := hslices.seq_cons_eq (next := 3873) (by rw [len_gateNe])
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3866) (by omega)
    .x21 (by decide) (by unfold SLOT_TOP_NZ; omega) p0.head s0 hpc h29 ctx.acc
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_22, hr2⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3867) (by omega)
    .x22 (by decide) (by unfold SLOT_S; omega) p0.tail.head s1 hpc1 h1_29 ctx.acc
  have heq : s2.getReg .x21 = s2.getReg .x22 :=
    ((hr2 .x21 (by decide)).trans (hr1_21.trans htopSlot)).trans (hr2_22.trans ((congrFun hm0 _).trans hsSlot)).symm
  obtain ⟨s3, gs1, hc2, hgs1, hpc3, hm2, hr3⟩ := gateEq_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENUM_ENTER_ZIGZAG; omega) .x21 .x22 p1 s2 hpc2
  simp only [heq, ↓reduceIte] at hgs1 hpc3; subst hgs1
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29).trans ((hr2 .x29 (by decide)).trans h1_29)
  have hm03 : s3.mem = s0.mem := hm2.trans (hm1.trans hm0)
  obtain ⟨s4, hc3, hpc4, hm3, hr4_21, hr4⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3870) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p2.head s3 hpc3 h3_29 ctx.acc
  have h4_eq0 : s4.getReg .x21 = s4.getReg .x0 :=
    hr4_21.trans ((congrFun hm03 (slotAddress heap SLOT_U)).trans (huSlot.trans (getReg_x0 s4).symm))
  obtain ⟨s5, gs2, hc4, hgs2, hpc5, hm4, hr5⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENUM_BACKTRACK; omega) .x21 .x0 p3 s4 hpc4
  simp only [h4_eq0, ne_eq, not_true_eq_false, ↓reduceIte] at hgs2 hpc5; subst hgs2
  exact ⟨s5, (((hc0.trans hc1).trans hc2).trans hc3).trans hc4, hpc5, hm4.trans (hm3.trans hm03),
    ((hr5 .x29).trans ((hr4 .x29 (by decide)).trans h3_29)).trans h29.symm,
    (hr5 .x30).trans ((hr4 .x30 (by decide)).trans ((hr3 .x30).trans ((hr2 .x30 (by decide)).trans (hr1 .x30 (by decide)))))⟩

theorem blk06_enumEnter_sym_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (hu0 : 0 < u) (hus : u < stop - pos)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_ENTER)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (htopSlot : s0.getMem (slotAddress heap SLOT_TOP_NZ) = BitVec.ofNat 64 (stop - pos))
    (hsSlot : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (huSlot : s0.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u)
    (hreal : RealizesLive cfg s0 heap live cells words) :
    ∃ t, Cps (bkzImage cfg) regions s0 t 47 48 ∧
      t.pc = pcAt IDX_ENUM_ENTER ∧
      t.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 (u - 1) ∧
      t.getMem (slotAddress heap SLOT_TOP_NZ) = BitVec.ofNat 64 (stop - pos) ∧
      RealizesLive cfg t heap (addLive live (.bkz ⟨.bkzPartial, u⟩))
        (updateMap cells (.bkz ⟨.bkzPartial, u⟩) 0)
        (updateMap (updateMap words ⟨.bkzZ, u⟩ 0#64) ⟨.bkzMode, u⟩ 0#64) ∧
      SlotsBelowEq heap 54 s0 t ∧
      t.getReg .x29 = s0.getReg .x29 ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b06
  unfold blk06_enumEnter at hslices
  have hβ128 := ctx.beta_le_128
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 3868) (by unfold IDX_ENUM_ENTER; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 3870) (by rw [len_gateEq])
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 3871) rfl
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 3873) (by rw [len_gateNe])
  have ⟨p4, hslices⟩ := hslices.seq_cons_eq (next := 3881) (by rw [len_loadWordAddrReg])
  have ⟨p5, hslices⟩ := hslices.seq_cons_eq (next := 3882) rfl
  have ⟨p6, hslices⟩ := hslices.seq_cons_eq (next := 3890) (by rw [len_loadWordAddrReg])
  have ⟨p7, hslices⟩ := hslices.seq_cons_eq (next := 3891) rfl
  have ⟨p8, hslices⟩ := hslices.seq_cons_eq (next := 3904) (by rw [len_loadCellPtrReg])
  have ⟨p9, _⟩ := hslices.seq_cons_eq (next := 3910) rfl
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3866) (by omega)
    .x21 (by decide) (by unfold SLOT_TOP_NZ; omega) p0.head s0 hpc h29 ctx.acc
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = s0.getReg .x30 := hr1 .x30 (by decide)
  obtain ⟨s2, hc1, hpc2, hm1, hr2_22, hr2⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3867) (by omega)
    .x22 (by decide) (by unfold SLOT_S; omega) p0.tail.head s1 hpc1 h1_29 ctx.acc
  have heq : s2.getReg .x21 = s2.getReg .x22 :=
    ((hr2 .x21 (by decide)).trans (hr1_21.trans htopSlot)).trans (hr2_22.trans ((congrFun hm0 _).trans hsSlot)).symm
  obtain ⟨s3, gs1, hc2, hgs1, hpc3, hm2, hr3⟩ := gateEq_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENUM_ENTER_ZIGZAG; omega) .x21 .x22 p1 s2 hpc2
  simp only [heq, ↓reduceIte] at hgs1 hpc3; subst hgs1
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29).trans ((hr2 .x29 (by decide)).trans h1_29)
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr3 .x30).trans ((hr2 .x30 (by decide)).trans h1_30)
  have hm03 : s3.mem = s0.mem := hm2.trans (hm1.trans hm0)
  obtain ⟨s4, hc3, hpc4, hm3, hr4_21, hr4⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3870) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p2.head s3 hpc3 h3_29 ctx.acc
  have h4_21 : s4.getReg .x21 = BitVec.ofNat 64 u := hr4_21.trans ((congrFun hm03 _).trans huSlot)
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide)).trans h3_29
  have h4_30 : s4.getReg .x30 = s0.getReg .x30 := (hr4 .x30 (by decide)).trans h3_30
  have h4_ne0 : s4.getReg .x21 ≠ s4.getReg .x0 := by
    rw [h4_21, getReg_x0]; intro h
    have hv := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by have := ctx.sLe; have := ctx.betaLe; omega)] at hv; omega
  obtain ⟨s5, gs2, hc4, hgs2, hpc5, hm4, hr5⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENUM_BACKTRACK; omega) .x21 .x0 p3 s4 hpc4
  simp only [ne_eq, h4_ne0, not_false_eq_true, ↓reduceIte] at hgs2 hpc5; subst hgs2
  have h5_21 : s5.getReg .x21 = BitVec.ofNat 64 u := (hr5 .x21).trans h4_21
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29).trans h4_29
  have h5_30 : s5.getReg .x30 = s0.getReg .x30 := (hr5 .x30).trans h4_30
  have hm05 : s5.mem = s0.mem := hm4.trans (hm3.trans hm03)
  -- `bkzZ[u] := 0`
  obtain ⟨s6, hc5, hpc6, hm5, hr6_20, hr6⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 3873) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzZ.base cfg) (bkzRegion_base_lt_bare cfg hβ128 .bkzZ) (by have := ctx.sLe; have := ctx.betaLe; omega) p4 s5 hpc5 h5_29 h5_21
  have h6_21 : s6.getReg .x21 = BitVec.ofNat 64 u := (hr6 .x21 (by decide) (by decide)).trans h5_21
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29 (by decide) (by decide)).trans h5_29
  have h6_30 : s6.getReg .x30 = s0.getReg .x30 := (hr6 .x30 (by decide) (by decide)).trans h5_30
  have hZu_p : (BkzWord.mk .bkzZ u).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  obtain ⟨s7, hc6, hpc7, hreal7, hcf7, hr7⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 3881) (by omega)
    .x20 .x0 p5.head s6 hpc6 ((hreal.of_mem_eq hm05).of_mem_eq hm5) ctx.acc ⟨.bkzZ, u⟩ hZu_p hr6_20
  have h7_21 : s7.getReg .x21 = BitVec.ofNat 64 u := (hr7 .x21).trans h6_21
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29).trans h6_29
  have h7_30 : s7.getReg .x30 = s0.getReg .x30 := (hr7 .x30).trans h6_30
  -- `bkzMode[u] := 0`
  obtain ⟨s8, hc7, hpc8, hm7, hr8_20, hr8⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 3882) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzMode.base cfg) (bkzRegion_base_lt_bare cfg hβ128 .bkzMode) (by have := ctx.sLe; have := ctx.betaLe; omega) p6 s7 hpc7 h7_29 h7_21
  have h8_21 : s8.getReg .x21 = BitVec.ofNat 64 u := (hr8 .x21 (by decide) (by decide)).trans h7_21
  have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29 (by decide) (by decide)).trans h7_29
  have h8_30 : s8.getReg .x30 = s0.getReg .x30 := (hr8 .x30 (by decide) (by decide)).trans h7_30
  have hMu_p : (BkzWord.mk .bkzMode u).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  obtain ⟨s9, hc8, hpc9, hreal9, hcf9, hr9⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 3890) (by omega)
    .x20 .x0 p7.head s8 hpc8 (hreal7.of_mem_eq hm7) ctx.acc ⟨.bkzMode, u⟩ hMu_p hr8_20
  have h9_21 : s9.getReg .x21 = BitVec.ofNat 64 u := (hr9 .x21).trans h8_21
  have h9_29 : s9.getReg .x29 = BitVec.ofNat 64 heap := (hr9 .x29).trans h8_29
  have h9_30 : s9.getReg .x30 = s0.getReg .x30 := (hr9 .x30).trans h8_30
  -- `bkzPartial[u] := 0`
  obtain ⟨s10, hc9, hpc10, hm9, hr10_20, hr10⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 3891) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg)
    (bkzRegion_base_add_16_lt cfg hβ128 .bkzPartial) (bkzCellKind_stride_lt cfg hβ128 .bkzPartial) p8 s9 hpc9 h9_29 h9_21
  have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 heap := (hr10 .x29 (by decide) (by decide)).trans h9_29
  have h10_30 : s10.getReg .x30 = s0.getReg .x30 := (hr10 .x30 (by decide) (by decide)).trans h9_30
  obtain ⟨s11, hc10, hpc11, hm10, hr11_10, hr11⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3904) (by omega)
    .x10 .x0 (by decide) 0 p9.head s10 hpc10
  have h11_10 : s11.getReg .x10 = BitVec.ofNat 64 0 := by rw [hr11_10, getReg_x0]; decide
  have h11_20 : s11.getReg .x20 = (AnyCell.bkz ⟨.bkzPartial, u⟩).pointer cfg heap := (hr11 .x20 (by decide)).trans hr10_20
  have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 heap := (hr11 .x29 (by decide)).trans h10_29
  have h11_30 : s11.getReg .x30 = s0.getReg .x30 := (hr11 .x30 (by decide)).trans h10_30
  have hPu_p : (AnyCell.bkz ⟨.bkzPartial, u⟩).placed cfg := by change u < cfg.beta + 1; have := ctx.sLe; omega
  obtain ⟨s12, hset, _⟩ := call_set_small_live (cfg := cfg) (regions := regions) (caller := 3905) (by omega)
    p9.tail.head s11 hpc11 ((hreal9.of_mem_eq hm9).of_mem_eq hm10) ctx.acc (.bkz ⟨.bkzPartial, u⟩) hPu_p h11_20 (by rw [h11_10]; exact digit_zero)
  have h12_29 : s12.getReg .x29 = BitVec.ofNat 64 heap := (hset.registers .x29 (Or.inl rfl)).trans h11_29
  have h12_30 : s12.getReg .x30 = s0.getReg .x30 := (hset.registers .x30 (Or.inr rfl)).trans h11_30
  have hcf_0_12 : ControlFrame s0 s12 heap :=
    ((((CellControl64.of_memory (hm5.trans hm05)).trans hcf7).trans (CellControl64.of_memory hm7)).trans hcf9).trans
      (((CellControl64.of_memory hm9).trans (CellControl64.of_memory hm10)).trans hset.controls)
  -- `SLOT_U := u - 1; JAL IDX_ENUM_ENTER`
  obtain ⟨s13, hc12, hpc13, hm12, hr13_21, hr13⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3906) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p9.tail.tail.head s12 hset.pc h12_29 ctx.acc
  have h13_21 : s13.getReg .x21 = BitVec.ofNat 64 u := hr13_21.trans ((hcf_0_12 SLOT_U (by unfold SLOT_U; omega)).trans huSlot)
  have h13_29 : s13.getReg .x29 = BitVec.ofNat 64 heap := (hr13 .x29 (by decide)).trans h12_29
  have h13_30 : s13.getReg .x30 = s0.getReg .x30 := (hr13 .x30 (by decide)).trans h12_30
  obtain ⟨s14, hc13, hpc14, hm13, hr14_21, hr14⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3907) (by omega)
    .x21 .x21 (by decide) (-1) p9.tail.tail.tail.head s13 hpc13
  have h14_21 : s14.getReg .x21 = BitVec.ofNat 64 (u - 1) := by
    rw [hr14_21, h13_21]; exact bv_sub_one hu0 (by have := ctx.sLe; have := ctx.betaLe; omega)
  have h14_29 : s14.getReg .x29 = BitVec.ofNat 64 heap := (hr14 .x29 (by decide)).trans h13_29
  have h14_30 : s14.getReg .x30 = s0.getReg .x30 := (hr14 .x30 (by decide)).trans h13_30
  obtain ⟨s15, hc14, hpc15, hreal15, h15_u, h15_slots, hr15⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3908) (by omega)
    .x21 (by unfold SLOT_U; omega) p9.tail.tail.tail.tail.head s14 hpc14 h14_29 ((hset.realizes.of_mem_eq hm12).of_mem_eq hm13) ctx.acc
  obtain ⟨s16, hc15, hpc16, hm15, hr16⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENUM_ENTER; omega) p9.tail.tail.tail.tail.tail.head s15 hpc15
  have hcps_all := ((((((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hc8).trans
    ((hc9.trans hc10).trans hset.execution)).trans (((hc12.trans hc13).trans hc14).trans hc15))
  refine ⟨s16, hcps_all, hpc16,
    (congrFun hm15 _).trans (h15_u.trans h14_21),
    (congrFun hm15 _).trans ((h15_slots SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega) (by unfold SLOT_TOP_NZ SLOT_U; omega)).trans
      ((congrFun (hm13.trans hm12) _).trans ((hcf_0_12 SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega)).trans htopSlot))),
    ?_,
    ((SlotsBelowEq.of_controlFrame (by omega) hcf_0_12).trans
      ((SlotsBelowEq.of_mem_eq hm12).trans (SlotsBelowEq.of_mem_eq hm13))).trans
        ((SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_U; omega) h15_slots).trans (SlotsBelowEq.of_mem_eq hm15)),
    ((hr16 .x29).trans ((hr15 .x29).trans h14_29)).trans h29.symm,
    (hr16 .x30).trans ((hr15 .x30).trans h14_30)⟩
  have hreal_fin := hreal15.of_mem_eq hm15
  have h11_10_val : ((s11.getReg .x10).toNat : Int) = 0 := by rw [h11_10]; rfl
  simpa only [h11_10_val, getReg_x0] using hreal_fin

/-! ### Block 7: `blk07_enumEnterZigzag` (`3910..4054`) -/

def blk07BodyBound (cfg : BkzConfig) : Nat :=
  80 * detLimbBound cfg + 420

def blk07CyclesBound (cfg : BkzConfig) : Nat :=
  cfg.beta * (blk07BodyBound cfg + 7) + 40

private theorem blk07_cuBody_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u r : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (hur : u < r) (hrs : r < stop - pos)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (z : Fin (stop - pos) → Int)
    (hz42 : ∀ t : Fin (stop - pos), u < t.val → |z t| < (2 : Int) ^ 42)
    (hnat : HasNativeBase cells sState)
    (hLiveCu : live ⟨.bkzC, u⟩)
    (hCu : cells (.bkz ⟨.bkzC, u⟩) = partialTailSum sState pos stop ctx.stopLe z ⟨u, by omega⟩ r)
    (hZr : words ⟨.bkzZ, r⟩ = BitVec.ofInt 64 (z ⟨r, hrs⟩))
    (pB0 : CodeSlice (bkzImage cfg) 3943 [.LD .x21 .x29 (immediate SLOT_R)])
    (pB1 : CodeSlice (bkzImage cfg) 3944 (loadWordAddrReg .x20 .x21 (BkzWordKind.bkzZ.base cfg)))
    (pB2 : CodeSlice (bkzImage cfg) 3952 [.LD .x22 .x20 0])
    (pB3 : CodeSlice (bkzImage cfg) 3953 (gateNe .x22 .x0 3953 IDX_COMPUTE_CU_TAIL))
    (pB4 : CodeSlice (bkzImage cfg) 3955 (int64ToSmall cfg .x22 0 3955))
    (pB5 : CodeSlice (bkzImage cfg) 3969 (loadCellPtrConst .x18 (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0))
    (pB6 : CodeSlice (bkzImage cfg) 3975 [.LD .x21 .x29 (immediate SLOT_POS), .LD .x22 .x29 (immediate SLOT_R),
      .ADD .x22 .x21 .x22, .LD .x23 .x29 (immediate SLOT_U), .ADD .x23 .x21 .x23])
    (pB7 : CodeSlice (bkzImage cfg) 3980 (matrixIdx .x21 .x22 .x23))
    (pB8 : CodeSlice (bkzImage cfg) 3982 (loadCellPtrReg .x19 .x21 Kind.nu.base Kind.nu.stride))
    (pB9 : CodeSlice (bkzImage cfg) 3995 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 0))
    (pB10 : CodeSlice (bkzImage cfg) 4001 [.JAL .x1 (jalOff 4001 LEAF_MUL), .LD .x21 .x29 (immediate SLOT_U)])
    (pB11 : CodeSlice (bkzImage cfg) 4003 (loadCellPtrReg .x18 .x21 (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg)))
    (pB12 : CodeSlice (bkzImage cfg) 4016 (loadCellPtrConst .x19 Kind.wide.base Kind.wide.stride 0))
    (pB13 : CodeSlice (bkzImage cfg) 4022 (loadCellPtrConst .x20 Kind.wide.base Kind.wide.stride 1))
    (pB14 : CodeSlice (bkzImage cfg) 4028 [.JAL .x1 (jalOff 4028 LEAF_ADD)])
    (pB15 : CodeSlice (bkzImage cfg) 4029 (loadCellPtrConst .x18 Kind.wide.base Kind.wide.stride 1))
    (pB16 : CodeSlice (bkzImage cfg) 4035 [.LD .x21 .x29 (immediate SLOT_U)])
    (pB17 : CodeSlice (bkzImage cfg) 4036 (loadCellPtrReg .x20 .x21 (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg)))
    (pB18 : CodeSlice (bkzImage cfg) 4049 [.JAL .x1 (jalOff 4049 LEAF_COPY)])
    (sB : State) (hpc : sB.pc = pcAt 3943)
    (h29 : sB.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : sB.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hU : sB.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u)
    (hR : sB.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r)
    (hreal : RealizesLive cfg sB heap live cells words) :
    ∃ t bs bc live' cells' words',
      Cps (bkzImage cfg) regions sB t bs bc ∧
      bs ≤ blk07BodyBound cfg ∧ bc ≤ blk07BodyBound cfg ∧
      t.pc = pcAt IDX_COMPUTE_CU_TAIL ∧
      RealizesLive cfg t heap live' cells' words' ∧
      (∀ bc : BkzCell, live bc → live' bc) ∧
      BaseNonWideEq cells cells' ∧
      cells' (.bkz ⟨.bkzC, u⟩) = partialTailSum sState pos stop ctx.stopLe z ⟨u, by omega⟩ (r + 1) ∧
      (∀ bc : BkzCell, bc ≠ ⟨.bkzC, u⟩ → bc ≠ ⟨.bkzSmall, 0⟩ → cells' (.bkz bc) = cells (.bkz bc)) ∧
      (∀ bw : BkzWord, bw.kind ≠ .bkzScalarTmp → words' bw = words bw) ∧
      ControlFrame sB t heap ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = sB.getReg .x30 := by
  have hβ128 := ctx.beta_le_128
  have hm128 := ctx.maxDim_le_128
  have hL_pos := detLimbBound_pos cfg
  have hL_le := detLimbBound_le_413 hm128
  have hcapC := capC_ge hm128
  let L := detLimbBound cfg
  obtain ⟨s0, hc0, hpc0, hm0, hr0_21, hr0⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3943) (by omega)
    .x21 (by decide) (by unfold SLOT_R; omega) pB0.head sB hpc h29 ctx.acc
  have h0_21 : s0.getReg .x21 = BitVec.ofNat 64 r := hr0_21.trans hR
  have h0_29 : s0.getReg .x29 = BitVec.ofNat 64 heap := (hr0 .x29 (by decide)).trans h29
  have h0_30 : s0.getReg .x30 = sB.getReg .x30 := hr0 .x30 (by decide)
  obtain ⟨s1, hc1, hpc1, hm1, hr1_20, hr1⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 3944) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzZ.base cfg) (bkzRegion_base_lt_bare cfg hβ128 .bkzZ) (by have := ctx.sLe; have := ctx.betaLe; omega) pB1 s0 hpc0 h0_29 h0_21
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide) (by decide)).trans h0_29
  have h1_30 : s1.getReg .x30 = sB.getReg .x30 := (hr1 .x30 (by decide) (by decide)).trans h0_30
  have hZr_p : (BkzWord.mk .bkzZ r).placed cfg := by change r < cfg.beta; have := ctx.sLe; omega
  obtain ⟨s2, hc2, hpc2, hm2, hr2_22, hr2⟩ := ex_load_bkzWord (cfg := cfg) (regions := regions) (idx := 3952) (by omega)
    .x22 .x20 (by decide) pB2.head s1 hpc1 ((hreal.of_mem_eq hm0).of_mem_eq hm1) ctx.acc ⟨.bkzZ, r⟩ hZr_p hr1_20
  have h2_22 : s2.getReg .x22 = BitVec.ofInt 64 (z ⟨r, hrs⟩) := hr2_22.trans hZr
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = sB.getReg .x30 := (hr2 .x30 (by decide)).trans h1_30
  have hm_B2 : s2.mem = sB.mem := hm2.trans (hm1.trans hm0)
  have hz_small : |z ⟨r, hrs⟩| < (2 : Int) ^ 60 := lt_trans (hz42 ⟨r, hrs⟩ hur) (by norm_num)
  obtain ⟨s3, gs, hc3, hgs, hpc3, hm3, hr3⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_COMPUTE_CU_TAIL; omega) .x22 .x0 pB3 s2 hpc2
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29).trans h2_29
  have h3_30 : s3.getReg .x30 = sB.getReg .x30 := (hr3 .x30).trans h2_30
  have hm_B3 : s3.mem = sB.mem := hm3.trans hm_B2
  by_cases hz0 : z ⟨r, hrs⟩ = 0
  · have heq0 : s2.getReg .x22 = s2.getReg .x0 := by
      rw [h2_22, hz0, getReg_x0]; decide
    simp only [heq0, ne_eq, not_true_eq_false, ↓reduceIte] at hgs hpc3; subst hgs
    have hpt : partialTailSum sState pos stop ctx.stopLe z ⟨u, by omega⟩ (r + 1) =
        partialTailSum sState pos stop ctx.stopLe z ⟨u, by omega⟩ r := by
      rw [partialTailSum_succ sState pos stop ctx.stopLe z ⟨u, by omega⟩ hur hrs, hz0, mul_zero, add_zero]
    refine ⟨s3, 12, 12, live, cells, words, ((hc0.trans hc1).trans hc2).trans hc3,
      by unfold blk07BodyBound; omega, by unfold blk07BodyBound; omega, hpc3,
      hreal.of_mem_eq hm_B3, fun _ h => h, BaseNonWideEq.refl cells, hCu.trans hpt.symm,
      fun _ _ _ => rfl, fun _ _ => rfl, CellControl64.of_memory hm_B3, h3_29, h3_30⟩
  · have hne0 : s2.getReg .x22 ≠ s2.getReg .x0 := by
      rw [h2_22, getReg_x0]
      exact mt (bv_ofInt_eq_zero_iff hz_small).mp hz0
    simp only [ne_eq, hne0, not_false_eq_true, ↓reduceIte] at hgs hpc3; subst hgs
    have h3_22 : s3.getReg .x22 = BitVec.ofInt 64 (z ⟨r, hrs⟩) := (hr3 .x22).trans h2_22
    -- `int64ToSmall cfg .x22 0 3955`
    have hSm0_p : (BkzCell.mk .bkzSmall 0).placed cfg := by change 0 < 2; omega
    obtain ⟨s4, hc4, hpc4, hreal4, hcf4, h4_29', h4_30'⟩ := int64ToSmall_live (cfg := cfg) (regions := regions)
      (cur := 3955) (smallIdx := 0) (by omega) .x22 (by decide) (by decide)
      (bkzRegion_base_lt_bare cfg hβ128 .bkzScalarTmp) (bkzCell_const_lt cfg hβ128 ⟨.bkzSmall, 0⟩ hSm0_p)
      pB4 s3 hpc3 h3_29 (hreal.of_mem_eq hm_B3) ctx.acc
    have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := h4_29'.trans h3_29
    have h4_30 : s4.getReg .x30 = sB.getReg .x30 := h4_30'.trans h3_30
    let live1 := addLive live (.bkz ⟨.bkzSmall, 0⟩)
    let cells1 := updateMap cells (.bkz ⟨.bkzSmall, 0⟩) (z ⟨r, hrs⟩)
    let words1 := updateMap words ⟨.bkzScalarTmp, 0⟩ (BitVec.ofInt 64 (z ⟨r, hrs⟩))
    have hreal4' : RealizesLive cfg s4 heap live1 cells1 words1 := by
      have ht : (BitVec.ofInt 64 (z ⟨r, hrs⟩)).toInt = z ⟨r, hrs⟩ := bv_ofInt_toInt_small hz_small
      simpa only [live1, cells1, words1, h3_22, ht] using hreal4
    have hcf_B4 : ControlFrame sB s4 heap := (CellControl64.of_memory hm_B3).trans hcf4
    -- `wide[0] := bkzSmall[0] * nu[pos+r, pos+u]`
    obtain ⟨s5, hc5, hpc5, hm5, hr5_18, hr5⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 3969) (by omega)
      .x18 (by decide) (by decide) (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0
      (bkzCell_const_lt cfg hβ128 ⟨.bkzSmall, 0⟩ hSm0_p) pB5 s4 hpc4 h4_29
    have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29 (by decide)).trans h4_29
    have h5_30 : s5.getReg .x30 = sB.getReg .x30 := (hr5 .x30 (by decide)).trans h4_30
    obtain ⟨s6, hc6, hpc6, hm6, hr6_21, hr6⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3975) (by omega)
      .x21 (by decide) (by unfold SLOT_POS; omega) pB6.head s5 hpc5 h5_29 ctx.acc
    have h6_21 : s6.getReg .x21 = BitVec.ofNat 64 pos := hr6_21.trans ((congrFun hm5 _).trans ((hcf_B4 SLOT_POS (by unfold SLOT_POS; omega)).trans hPos))
    have h6_18 : s6.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr6 .x18 (by decide)).trans hr5_18
    have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29 (by decide)).trans h5_29
    have h6_30 : s6.getReg .x30 = sB.getReg .x30 := (hr6 .x30 (by decide)).trans h5_30
    obtain ⟨s7, hc7, hpc7, hm7, hr7_22, hr7⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3976) (by omega)
      .x22 (by decide) (by unfold SLOT_R; omega) pB6.tail.head s6 hpc6 h6_29 ctx.acc
    have h7_22 : s7.getReg .x22 = BitVec.ofNat 64 r := hr7_22.trans ((congrFun (hm6.trans hm5) _).trans ((hcf_B4 SLOT_R (by unfold SLOT_R; omega)).trans hR))
    have h7_18 : s7.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr7 .x18 (by decide)).trans h6_18
    have h7_21 : s7.getReg .x21 = BitVec.ofNat 64 pos := (hr7 .x21 (by decide)).trans h6_21
    have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29 (by decide)).trans h6_29
    have h7_30 : s7.getReg .x30 = sB.getReg .x30 := (hr7 .x30 (by decide)).trans h6_30
    obtain ⟨s8, hc8, hpc8, hm8, hr8_22, hr8⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 3977) (by omega)
      .x22 .x21 .x22 (by decide) pB6.tail.tail.head s7 hpc7
    have h8_22 : s8.getReg .x22 = BitVec.ofNat 64 (pos + r) := by rw [hr8_22, h7_21, h7_22]; exact bv_add_nat
    have h8_18 : s8.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr8 .x18 (by decide)).trans h7_18
    have h8_21 : s8.getReg .x21 = BitVec.ofNat 64 pos := (hr8 .x21 (by decide)).trans h7_21
    have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29 (by decide)).trans h7_29
    have h8_30 : s8.getReg .x30 = sB.getReg .x30 := (hr8 .x30 (by decide)).trans h7_30
    obtain ⟨s9, hc9, hpc9, hm9, hr9_23, hr9⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3978) (by omega)
      .x23 (by decide) (by unfold SLOT_U; omega) pB6.tail.tail.tail.head s8 hpc8 h8_29 ctx.acc
    have hm48 : s8.mem = s4.mem := hm8.trans (hm7.trans (hm6.trans hm5))
    have h9_23 : s9.getReg .x23 = BitVec.ofNat 64 u := hr9_23.trans ((congrFun hm48 _).trans ((hcf_B4 SLOT_U (by unfold SLOT_U; omega)).trans hU))
    have h9_18 : s9.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr9 .x18 (by decide)).trans h8_18
    have h9_21 : s9.getReg .x21 = BitVec.ofNat 64 pos := (hr9 .x21 (by decide)).trans h8_21
    have h9_22 : s9.getReg .x22 = BitVec.ofNat 64 (pos + r) := (hr9 .x22 (by decide)).trans h8_22
    have h9_29 : s9.getReg .x29 = BitVec.ofNat 64 heap := (hr9 .x29 (by decide)).trans h8_29
    have h9_30 : s9.getReg .x30 = sB.getReg .x30 := (hr9 .x30 (by decide)).trans h8_30
    obtain ⟨s10, hc10, hpc10, hm10, hr10_23, hr10⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 3979) (by omega)
      .x23 .x21 .x23 (by decide) pB6.tail.tail.tail.tail.head s9 hpc9
    have h10_23 : s10.getReg .x23 = BitVec.ofNat 64 (pos + u) := by rw [hr10_23, h9_21, h9_23]; exact bv_add_nat
    have h10_18 : s10.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr10 .x18 (by decide)).trans h9_18
    have h10_22 : s10.getReg .x22 = BitVec.ofNat 64 (pos + r) := (hr10 .x22 (by decide)).trans h9_22
    have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 heap := (hr10 .x29 (by decide)).trans h9_29
    have h10_30 : s10.getReg .x30 = sB.getReg .x30 := (hr10 .x30 (by decide)).trans h9_30
    obtain ⟨s11, hc11, hpc11, hm11, hr11_21, hr11⟩ := ex_matrixIdx (whole := bkzImage cfg) (regions := regions) (start := 3980) (by omega)
      .x21 .x22 .x23 (by decide) (by decide) (by have := ctx.stopLe; have := ctx.kLe; omega)
      pB7 s10 hpc10 h10_22 h10_23
    have h11_18 : s11.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr11 .x18 (by decide)).trans h10_18
    have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 heap := (hr11 .x29 (by decide)).trans h10_29
    have h11_30 : s11.getReg .x30 = sB.getReg .x30 := (hr11 .x30 (by decide)).trans h10_30
    obtain ⟨s12, hc12, hpc12, hm12, hr12_19, hr12⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 3982) (by omega)
      .x19 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
      Kind.nu.base Kind.nu.stride (baseKind_base_add_16_lt .nu) (baseKind_stride_lt .nu) pB8 s11 hpc11 h11_29 hr11_21
    have h12_18 : s12.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr12 .x18 (by decide) (by decide)).trans h11_18
    have h12_29 : s12.getReg .x29 = BitVec.ofNat 64 heap := (hr12 .x29 (by decide) (by decide)).trans h11_29
    have h12_30 : s12.getReg .x30 = sB.getReg .x30 := (hr12 .x30 (by decide) (by decide)).trans h11_30
    obtain ⟨s13, hc13, hpc13, hm13, hr13_20, hr13⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 3995) (by omega)
      .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) pB9 s12 hpc12 h12_29
    have h13_18 : s13.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr13 .x18 (by decide)).trans h12_18
    have h13_19 : s13.getReg .x19 = (AnyCell.base ⟨.nu, 128 * (pos + r) + (pos + u)⟩).pointer cfg heap := (hr13 .x19 (by decide)).trans hr12_19
    have h13_29 : s13.getReg .x29 = BitVec.ofNat 64 heap := (hr13 .x29 (by decide)).trans h12_29
    have h13_30 : s13.getReg .x30 = sB.getReg .x30 := (hr13 .x30 (by decide)).trans h12_30
    have hm4_13 : s13.mem = s4.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm48))))
    have hreal13 := hreal4'.of_mem_eq hm4_13
    have hNu_p : (AnyCell.base ⟨.nu, 128 * (pos + r) + (pos + u)⟩).placed cfg := by
      change 128 * (pos + r) + (pos + u) < 16384; have := ctx.stopLe; have := ctx.kLe; omega
    have hW0_p : (AnyCell.base ⟨.wide, 0⟩).placed cfg := by change 0 < 4; omega
    have hW1_p : (AnyCell.base ⟨.wide, 1⟩).placed cfg := by change 1 < 4; omega
    have hCu_p : (AnyCell.bkz ⟨.bkzC, u⟩).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
    let m1 := Digit32Cell.usedLength s13 ((AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap)
    let n1 := Digit32Cell.usedLength s13 ((AnyCell.base ⟨.nu, 128 * (pos + r) + (pos + u)⟩).pointer cfg heap)
    have hm1_le : m1 ≤ 2 := (hreal13.cellValid (.bkz ⟨.bkzSmall, 0⟩) hSm0_p (Or.inr rfl)).1.fits
    have hnat1 : HasNativeBase cells1 sState := hnat.of_nonWideEq BaseNonWideEq.update_bkz
    have hn1_le : n1 ≤ L := by
      apply hreal13.usedLength_le hNu_p trivial hL_pos
      rw [hnat1.nu_eq (pos + r) (pos + u) (by have := ctx.stopLe; omega) (by omega)]
      exact nu_natAbs_lt_limb ctx.kLe ctx.boundary ctx.reduced ⟨pos + r, by have := ctx.stopLe; omega⟩ ⟨pos + u, by have := ctx.stopLe; omega⟩ (by show pos + u < pos + r; omega)
    obtain ⟨s14, ms1, mc1, hmul, hms1_le, hmc1_le⟩ := call_mul_live (cfg := cfg) (regions := regions)
      (caller := 4001) (by omega) pB10.head s13 hpc13 hreal13 ctx.acc
      (.bkz ⟨.bkzSmall, 0⟩) (.base ⟨.nu, 128 * (pos + r) + (pos + u)⟩) (.base ⟨.wide, 0⟩)
      hSm0_p (Or.inr rfl) hNu_p trivial hW0_p (by intro h; cases h) (by intro h; cases h) h13_18 h13_19 hr13_20 m1 n1 rfl rfl (by change m1 + n1 ≤ 26584; omega)
    have h14_29 : s14.getReg .x29 = BitVec.ofNat 64 heap := (hmul.registers .x29 (Or.inl rfl)).trans h13_29
    have h14_30 : s14.getReg .x30 = sB.getReg .x30 := (hmul.registers .x30 (Or.inr rfl)).trans h13_30
    let term := blockNu sState pos stop ctx.stopLe ⟨r, hrs⟩ ⟨u, by omega⟩ * z ⟨r, hrs⟩
    let cells2 := updateMap cells1 (.base ⟨.wide, 0⟩) term
    have hreal14 : RealizesLive cfg s14 heap live1 cells2 words1 := by
      have heq : cells1 (.bkz ⟨.bkzSmall, 0⟩) * cells1 (.base ⟨.nu, 128 * (pos + r) + (pos + u)⟩) = term := by
        simp only [cells1, updateMap, ↓reduceIte, reduceCtorEq]
        rw [hnat.nu_eq (pos + r) (pos + u) (by have := ctx.stopLe; omega) (by omega)]; unfold term blockNu; ring
      simpa only [cells2, heq, addLive] using hmul.realizes
    have hcf_B14 : ControlFrame sB s14 heap := (hcf_B4.trans (CellControl64.of_memory hm4_13)).trans hmul.controls
    -- `wide[1] := bkzC[u] + wide[0]`
    obtain ⟨s15, hc15, hpc15, hm15, hr15_21, hr15⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4002) (by omega)
      .x21 (by decide) (by unfold SLOT_U; omega) pB10.tail.head s14 hmul.pc h14_29 ctx.acc
    have h15_21 : s15.getReg .x21 = BitVec.ofNat 64 u := hr15_21.trans ((hcf_B14 SLOT_U (by unfold SLOT_U; omega)).trans hU)
    have h15_29 : s15.getReg .x29 = BitVec.ofNat 64 heap := (hr15 .x29 (by decide)).trans h14_29
    have h15_30 : s15.getReg .x30 = sB.getReg .x30 := (hr15 .x30 (by decide)).trans h14_30
    obtain ⟨s16, hc16, hpc16, hm16, hr16_18, hr16⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4003) (by omega)
      .x18 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
      (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg)
      (bkzRegion_base_add_16_lt cfg hβ128 .bkzC) (bkzCellKind_stride_lt cfg hβ128 .bkzC) pB11 s15 hpc15 h15_29 h15_21
    have h16_29 : s16.getReg .x29 = BitVec.ofNat 64 heap := (hr16 .x29 (by decide) (by decide)).trans h15_29
    have h16_30 : s16.getReg .x30 = sB.getReg .x30 := (hr16 .x30 (by decide) (by decide)).trans h15_30
    obtain ⟨s17, hc17, hpc17, hm17, hr17_19, hr17⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4016) (by omega)
      .x19 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) pB12 s16 hpc16 h16_29
    have h17_18 : s17.getReg .x18 = (AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap := (hr17 .x18 (by decide)).trans hr16_18
    have h17_29 : s17.getReg .x29 = BitVec.ofNat 64 heap := (hr17 .x29 (by decide)).trans h16_29
    have h17_30 : s17.getReg .x30 = sB.getReg .x30 := (hr17 .x30 (by decide)).trans h16_30
    obtain ⟨s18, hc18, hpc18, hm18, hr18_20, hr18⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4022) (by omega)
      .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (baseCell_const_lt ⟨.wide, 1⟩ (by change 1 < 4; omega)) pB13 s17 hpc17 h17_29
    have h18_18 : s18.getReg .x18 = (AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap := (hr18 .x18 (by decide)).trans h17_18
    have h18_19 : s18.getReg .x19 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr18 .x19 (by decide)).trans hr17_19
    have h18_29 : s18.getReg .x29 = BitVec.ofNat 64 heap := (hr18 .x29 (by decide)).trans h17_29
    have h18_30 : s18.getReg .x30 = sB.getReg .x30 := (hr18 .x30 (by decide)).trans h17_30
    have hm14_18 : s18.mem = s14.mem := hm18.trans (hm17.trans (hm16.trans hm15))
    have hreal18 := hreal14.of_mem_eq hm14_18
    have hc2_Cu : cells2 (.bkz ⟨.bkzC, u⟩) = partialTailSum sState pos stop ctx.stopLe z ⟨u, by omega⟩ r := by
      have hne : AnyCell.bkz ⟨.bkzC, u⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; cases h
      simp only [cells2, cells1, updateMap, reduceCtorEq, hne, ↓reduceIte]; exact hCu
    let m2 := Digit32Cell.usedLength s18 ((AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap)
    let n2 := Digit32Cell.usedLength s18 ((AnyCell.base ⟨.wide, 0⟩).pointer cfg heap)
    have hm2_le : m2 ≤ L + 2 := by
      apply hreal18.usedLength_le hCu_p (Or.inl hLiveCu) (by omega); rw [hc2_Cu]
      exact partialTailSum_natAbs_lt ctx z ⟨u, by omega⟩ r hz42
    have hn2_le : n2 ≤ L + 2 := by
      apply hreal18.usedLength_le hW0_p trivial (by omega)
      simp only [cells2, updateMap, ↓reduceIte, term, Int.natAbs_mul]
      have h1 := nu_natAbs_lt_limb ctx.kLe ctx.boundary ctx.reduced ⟨pos + r, by have := ctx.stopLe; omega⟩ ⟨pos + u, by have := ctx.stopLe; omega⟩ (by show pos + u < pos + r; omega)
      have h2 : (z ⟨r, hrs⟩).natAbs < 2 ^ 64 := by
        have h := hz42 ⟨r, hrs⟩ hur; rw [Int.abs_eq_natAbs] at h
        have : (z ⟨r, hrs⟩).natAbs < 2 ^ 42 := by exact_mod_cast h
        omega
      calc (blockNu sState pos stop ctx.stopLe ⟨r, hrs⟩ ⟨u, by omega⟩).natAbs * (z ⟨r, hrs⟩).natAbs
          < 2 ^ (32 * L) * 2 ^ 64 := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ (32 * (L + 2)) := by rw [← Nat.pow_add, show 32 * L + 64 = 32 * (L + 2) by ring]
    obtain ⟨s19, cAdd, hadd, hcAdd_le⟩ := call_add_sub_live (cfg := cfg) (regions := regions)
      false (caller := 4028) (by omega) pB14.head s18 hpc18 hreal18 ctx.acc
      (.bkz ⟨.bkzC, u⟩) (.base ⟨.wide, 0⟩) (.base ⟨.wide, 1⟩)
      hCu_p (Or.inl hLiveCu) hW0_p trivial hW1_p (by intro h; cases h) (by intro h; cases h) h18_18 h18_19 hr18_20 m2 n2 rfl rfl (by change max m2 n2 + 1 ≤ 26584; omega)
    have h19_29 : s19.getReg .x29 = BitVec.ofNat 64 heap := (hadd.registers .x29 (Or.inl rfl)).trans h18_29
    have h19_30 : s19.getReg .x30 = sB.getReg .x30 := (hadd.registers .x30 (Or.inr rfl)).trans h18_30
    let cells3 := updateMap cells2 (.base ⟨.wide, 1⟩) (partialTailSum sState pos stop ctx.stopLe z ⟨u, by omega⟩ (r + 1))
    have hreal19 : RealizesLive cfg s19 heap live1 cells3 words1 := by
      have heq : cells2 (.bkz ⟨.bkzC, u⟩) + cells2 (.base ⟨.wide, 0⟩) =
          partialTailSum sState pos stop ctx.stopLe z ⟨u, by omega⟩ (r + 1) := by
        rw [hc2_Cu, show cells2 (.base ⟨.wide, 0⟩) = term by simp [cells2, updateMap]]
        exact (partialTailSum_succ sState pos stop ctx.stopLe z ⟨u, by omega⟩ hur hrs).symm
      simpa only [cells3, heq, addLive, Bool.false_eq_true, ↓reduceIte] using hadd.realizes
    have hcf_B19 : ControlFrame sB s19 heap := (hcf_B14.trans (CellControl64.of_memory hm14_18)).trans hadd.controls
    -- `bkzC[u] := copy(wide[1])`
    obtain ⟨s20, hc20, hpc20, hm20, hr20_18, hr20⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4029) (by omega)
      .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (baseCell_const_lt ⟨.wide, 1⟩ (by change 1 < 4; omega)) pB15 s19 hadd.pc h19_29
    have h20_29 : s20.getReg .x29 = BitVec.ofNat 64 heap := (hr20 .x29 (by decide)).trans h19_29
    have h20_30 : s20.getReg .x30 = sB.getReg .x30 := (hr20 .x30 (by decide)).trans h19_30
    obtain ⟨s21, hc21, hpc21, hm21, hr21_21, hr21⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4035) (by omega)
      .x21 (by decide) (by unfold SLOT_U; omega) pB16.head s20 hpc20 h20_29 ctx.acc
    have h21_21 : s21.getReg .x21 = BitVec.ofNat 64 u := hr21_21.trans ((congrFun hm20 _).trans ((hcf_B19 SLOT_U (by unfold SLOT_U; omega)).trans hU))
    have h21_18 : s21.getReg .x18 = (AnyCell.base ⟨.wide, 1⟩).pointer cfg heap := (hr21 .x18 (by decide)).trans hr20_18
    have h21_29 : s21.getReg .x29 = BitVec.ofNat 64 heap := (hr21 .x29 (by decide)).trans h20_29
    have h21_30 : s21.getReg .x30 = sB.getReg .x30 := (hr21 .x30 (by decide)).trans h20_30
    obtain ⟨s22, hc22, hpc22, hm22, hr22_20, hr22⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4036) (by omega)
      .x20 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
      (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg)
      (bkzRegion_base_add_16_lt cfg hβ128 .bkzC) (bkzCellKind_stride_lt cfg hβ128 .bkzC) pB17 s21 hpc21 h21_29 h21_21
    have h22_18 : s22.getReg .x18 = (AnyCell.base ⟨.wide, 1⟩).pointer cfg heap := (hr22 .x18 (by decide) (by decide)).trans h21_18
    have h22_29 : s22.getReg .x29 = BitVec.ofNat 64 heap := (hr22 .x29 (by decide) (by decide)).trans h21_29
    have h22_30 : s22.getReg .x30 = sB.getReg .x30 := (hr22 .x30 (by decide) (by decide)).trans h21_30
    have hm19_22 : s22.mem = s19.mem := hm22.trans (hm21.trans hm20)
    have hreal22 := hreal19.of_mem_eq hm19_22
    let cLen := Digit32Cell.usedLength s22 ((AnyCell.base ⟨.wide, 1⟩).pointer cfg heap)
    have hcLen_le : cLen ≤ L + 2 := by
      apply hreal22.usedLength_le hW1_p trivial (by omega)
      simp only [cells3, updateMap, ↓reduceIte]
      exact partialTailSum_natAbs_lt ctx z ⟨u, by omega⟩ (r + 1) hz42
    obtain ⟨s23, hcopy, _⟩ := call_copy_live (cfg := cfg) (regions := regions)
      (caller := 4049) (by omega) pB18.head s22 hpc22 hreal22 ctx.acc
      (.base ⟨.wide, 1⟩) (.bkz ⟨.bkzC, u⟩) hW1_p trivial hCu_p (by intro h; cases h) h22_18 hr22_20 cLen rfl (by change cLen ≤ cfg.capC; omega)
    let cells4 := updateMap cells3 (.bkz ⟨.bkzC, u⟩) (partialTailSum sState pos stop ctx.stopLe z ⟨u, by omega⟩ (r + 1))
    have hcps_all := ((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans
      ((((((hc5.trans hc6).trans hc7).trans hc8).trans (hc9.trans hc10)).trans ((hc11.trans hc12).trans hc13)).trans hmul.execution)).trans
      ((((hc15.trans hc16).trans hc17).trans hc18).trans hadd.execution)).trans (((hc20.trans hc21).trans hc22).trans hcopy.execution)
    have hmul_b : 14 * m1 * n1 ≤ 28 * L := by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 14 hm1_le) hn1_le; omega
    refine ⟨s23, _, _, addLive live1 (.bkz ⟨.bkzC, u⟩), cells4, words1, hcps_all,
      by unfold blk07BodyBound; change _ ≤ 80 * L + 420; omega,
      by unfold blk07BodyBound; change _ ≤ 80 * L + 420; omega, hcopy.pc,
      by simpa only [cells4, cells3, updateMap, ↓reduceIte] using hcopy.realizes,
      fun bc h => Or.inl (Or.inl h),
      ((BaseNonWideEq.update_bkz.trans BaseNonWideEq.update_wide).trans BaseNonWideEq.update_wide).trans BaseNonWideEq.update_bkz,
      by simp [cells4, updateMap],
      fun bc hne1 hne2 => by
        have h1 : AnyCell.bkz bc ≠ AnyCell.bkz ⟨.bkzC, u⟩ := fun h => hne1 (AnyCell.bkz.inj h)
        have h2 : AnyCell.bkz bc ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := fun h => hne2 (AnyCell.bkz.inj h)
        simp only [cells4, cells3, cells2, cells1, updateMap, h1, h2, reduceCtorEq, ↓reduceIte],
      fun bw hne => by
        have h : bw ≠ ⟨.bkzScalarTmp, 0⟩ := fun heq => hne (by rw [heq])
        simp only [words1, updateMap, h, ↓reduceIte],
      (hcf_B19.trans (CellControl64.of_memory hm19_22)).trans hcopy.controls,
      (hcopy.registers .x29 (Or.inl rfl)).trans h22_29,
      (hcopy.registers .x30 (Or.inr rfl)).trans h22_30⟩

theorem blk07_enumEnterZigzag_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (hus : u < stop - pos)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (z : Fin (stop - pos) → Int)
    (hz42 : ∀ t : Fin (stop - pos), u < t.val → |z t| < (2 : Int) ^ 42)
    (hZ : ∀ t : Fin (stop - pos), u < t.val → words ⟨.bkzZ, t.val⟩ = BitVec.ofInt 64 (z t))
    (hnat : HasNativeBase cells sState)
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_ENTER_ZIGZAG)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hU : s0.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u)
    (hreal : RealizesLive cfg s0 heap live cells words) :
    ∃ t bs bc live' cells' words',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ blk07CyclesBound cfg ∧ bc ≤ blk07CyclesBound cfg ∧
      t.pc = pcAt IDX_ENUM_CENTER ∧
      RealizesLive cfg t heap live' cells' words' ∧
      (∀ bc : BkzCell, live bc → live' bc) ∧
      live' ⟨.bkzC, u⟩ ∧
      BaseNonWideEq cells cells' ∧
      cells' (.bkz ⟨.bkzC, u⟩) = blockTailSum sState pos stop ctx.stopLe z ⟨u, hus⟩ ∧
      (∀ bc : BkzCell, bc ≠ ⟨.bkzC, u⟩ → bc ≠ ⟨.bkzSmall, 0⟩ → cells' (.bkz bc) = cells (.bkz bc)) ∧
      words' ⟨.bkzMode, u⟩ = BitVec.ofNat 64 1 ∧
      (∀ bw : BkzWord, bw ≠ ⟨.bkzMode, u⟩ → bw.kind ≠ .bkzScalarTmp → words' bw = words bw) ∧
      SlotsBelowEq heap 55 s0 t ∧
      t.getMem (slotAddress heap SLOT_TOP_NZ) = s0.getMem (slotAddress heap SLOT_TOP_NZ) ∧
      t.getReg .x29 = s0.getReg .x29 ∧
      t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b07
  unfold blk07_enumEnterZigzag at hslices
  have hβ128 := ctx.beta_le_128
  have hbs := ctx.heap_base_space
  let s := stop - pos
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 3911) (by unfold IDX_ENUM_ENTER_ZIGZAG; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 3919) (by rw [len_loadWordAddrReg])
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 3921) rfl
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 3934) (by rw [len_loadCellPtrReg])
  have ⟨p4, hslices⟩ := hslices.seq_cons_eq (next := 3939) rfl
  have ⟨pHead, hslices⟩ := hslices.seq_cons_eq (next := 3943) (by rw [len_loopHead])
  have ⟨pB0, hslices⟩ := hslices.seq_cons_eq (next := 3944) rfl
  have ⟨pB1, hslices⟩ := hslices.seq_cons_eq (next := 3952) (by rw [len_loadWordAddrReg])
  have ⟨pB2, hslices⟩ := hslices.seq_cons_eq (next := 3953) rfl
  have ⟨pB3, hslices⟩ := hslices.seq_cons_eq (next := 3955) (by rw [len_gateNe])
  have ⟨pB4, hslices⟩ := hslices.seq_cons_eq (next := 3969) (by rw [len_int64ToSmall])
  have ⟨pB5, hslices⟩ := hslices.seq_cons_eq (next := 3975) (by rw [len_loadCellPtrConst])
  have ⟨pB6, hslices⟩ := hslices.seq_cons_eq (next := 3980) rfl
  have ⟨pB7, hslices⟩ := hslices.seq_cons_eq (next := 3982) (by rw [len_matrixIdx])
  have ⟨pB8, hslices⟩ := hslices.seq_cons_eq (next := 3995) (by rw [len_loadCellPtrReg])
  have ⟨pB9, hslices⟩ := hslices.seq_cons_eq (next := 4001) (by rw [len_loadCellPtrConst])
  have ⟨pB10, hslices⟩ := hslices.seq_cons_eq (next := 4003) rfl
  have ⟨pB11, hslices⟩ := hslices.seq_cons_eq (next := 4016) (by rw [len_loadCellPtrReg])
  have ⟨pB12, hslices⟩ := hslices.seq_cons_eq (next := 4022) (by rw [len_loadCellPtrConst])
  have ⟨pB13, hslices⟩ := hslices.seq_cons_eq (next := 4028) (by rw [len_loadCellPtrConst])
  have ⟨pB14, hslices⟩ := hslices.seq_cons_eq (next := 4029) rfl
  have ⟨pB15, hslices⟩ := hslices.seq_cons_eq (next := 4035) (by rw [len_loadCellPtrConst])
  have ⟨pB16, hslices⟩ := hslices.seq_cons_eq (next := 4036) rfl
  have ⟨pB17, hslices⟩ := hslices.seq_cons_eq (next := 4049) (by rw [len_loadCellPtrReg])
  have ⟨pB18, hslices⟩ := hslices.seq_cons_eq (next := 4050) rfl
  have ⟨pTail, _⟩ := hslices.seq_cons_eq (next := 4054) (by rw [len_loopTail])
  -- Setup (`3910..3939`): `bkzMode[u] := 1`, `bkzC[u] := 0`, `SLOT_R := u + 1`
  obtain ⟨sa0, hc0, hpc0, hm0, hr0_21, hr0⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3910) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p0.head s0 hpc h29 ctx.acc
  have h0_21 : sa0.getReg .x21 = BitVec.ofNat 64 u := hr0_21.trans hU
  have h0_29 : sa0.getReg .x29 = BitVec.ofNat 64 heap := (hr0 .x29 (by decide)).trans h29
  have h0_30 : sa0.getReg .x30 = s0.getReg .x30 := hr0 .x30 (by decide)
  obtain ⟨sa1, hc1, hpc1, hm1, hr1_20, hr1⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 3911) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzMode.base cfg) (bkzRegion_base_lt_bare cfg hβ128 .bkzMode) (by have := ctx.sLe; have := ctx.betaLe; omega) p1 sa0 hpc0 h0_29 h0_21
  have h1_21 : sa1.getReg .x21 = BitVec.ofNat 64 u := (hr1 .x21 (by decide) (by decide)).trans h0_21
  have h1_29 : sa1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide) (by decide)).trans h0_29
  have h1_30 : sa1.getReg .x30 = s0.getReg .x30 := (hr1 .x30 (by decide) (by decide)).trans h0_30
  obtain ⟨sa2, hc2, hpc2, hm2, hr2_22, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3919) (by omega)
    .x22 .x0 (by decide) 1 p2.head sa1 hpc1
  have h2_22 : sa2.getReg .x22 = BitVec.ofNat 64 1 := by rw [hr2_22, getReg_x0]; decide
  have h2_20 : sa2.getReg .x20 = (BkzWord.mk .bkzMode u).address cfg heap := (hr2 .x20 (by decide)).trans hr1_20
  have h2_21 : sa2.getReg .x21 = BitVec.ofNat 64 u := (hr2 .x21 (by decide)).trans h1_21
  have h2_29 : sa2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : sa2.getReg .x30 = s0.getReg .x30 := (hr2 .x30 (by decide)).trans h1_30
  have hMu_p : (BkzWord.mk .bkzMode u).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  obtain ⟨sa3, hc3, hpc3, hreal3, hcf3, hr3⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 3920) (by omega)
    .x20 .x22 p2.tail.head sa2 hpc2 (((hreal.of_mem_eq hm0).of_mem_eq hm1).of_mem_eq hm2) ctx.acc ⟨.bkzMode, u⟩ hMu_p h2_20
  have h3_21 : sa3.getReg .x21 = BitVec.ofNat 64 u := (hr3 .x21).trans h2_21
  have h3_29 : sa3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29).trans h2_29
  have h3_30 : sa3.getReg .x30 = s0.getReg .x30 := (hr3 .x30).trans h2_30
  obtain ⟨sa4, hc4, hpc4, hm4, hr4_20, hr4⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 3921) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg)
    (bkzRegion_base_add_16_lt cfg hβ128 .bkzC) (bkzCellKind_stride_lt cfg hβ128 .bkzC) p3 sa3 hpc3 h3_29 h3_21
  have h4_29 : sa4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide) (by decide)).trans h3_29
  have h4_30 : sa4.getReg .x30 = s0.getReg .x30 := (hr4 .x30 (by decide) (by decide)).trans h3_30
  obtain ⟨sa5, hc5, hpc5, hm5, hr5_10, hr5⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3934) (by omega)
    .x10 .x0 (by decide) 0 p4.head sa4 hpc4
  have h5_10 : sa5.getReg .x10 = BitVec.ofNat 64 0 := by rw [hr5_10, getReg_x0]; decide
  have h5_20 : sa5.getReg .x20 = (AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap := (hr5 .x20 (by decide)).trans hr4_20
  have h5_29 : sa5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29 (by decide)).trans h4_29
  have h5_30 : sa5.getReg .x30 = s0.getReg .x30 := (hr5 .x30 (by decide)).trans h4_30
  have hCu_p : (AnyCell.bkz ⟨.bkzC, u⟩).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  obtain ⟨sa6, hset, _⟩ := call_set_small_live (cfg := cfg) (regions := regions) (caller := 3935) (by omega)
    p4.tail.head sa5 hpc5 ((hreal3.of_mem_eq hm4).of_mem_eq hm5) ctx.acc (.bkz ⟨.bkzC, u⟩) hCu_p h5_20 (by rw [h5_10]; exact digit_zero)
  have h6_29 : sa6.getReg .x29 = BitVec.ofNat 64 heap := (hset.registers .x29 (Or.inl rfl)).trans h5_29
  have h6_30 : sa6.getReg .x30 = s0.getReg .x30 := (hset.registers .x30 (Or.inr rfl)).trans h5_30
  have hcf_06 : ControlFrame s0 sa6 heap :=
    ((((CellControl64.of_memory (hm2.trans (hm1.trans hm0))).trans hcf3).trans
      (CellControl64.of_memory hm4)).trans (CellControl64.of_memory hm5)).trans hset.controls
  obtain ⟨sa7, hc7, hpc7, hm7, hr7_21, hr7⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 3936) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p4.tail.tail.head sa6 hset.pc h6_29 ctx.acc
  have h7_21 : sa7.getReg .x21 = BitVec.ofNat 64 u := hr7_21.trans ((hcf_06 SLOT_U (by unfold SLOT_U; omega)).trans hU)
  have h7_29 : sa7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29 (by decide)).trans h6_29
  have h7_30 : sa7.getReg .x30 = s0.getReg .x30 := (hr7 .x30 (by decide)).trans h6_30
  obtain ⟨sa8, hc8, hpc8, hm8, hr8_21, hr8⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 3937) (by omega)
    .x21 .x21 (by decide) 1 p4.tail.tail.tail.head sa7 hpc7
  have h8_21 : sa8.getReg .x21 = BitVec.ofNat 64 (u + 1) := by rw [hr8_21, h7_21]; exact bv_add_one
  have h8_29 : sa8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29 (by decide)).trans h7_29
  have h8_30 : sa8.getReg .x30 = s0.getReg .x30 := (hr8 .x30 (by decide)).trans h7_30
  obtain ⟨sa9, hc9, hpc9, hreal9, h9_r, h9_slots, hr9⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 3938) (by omega)
    .x21 (by unfold SLOT_R; omega) p4.tail.tail.tail.tail.head sa8 hpc8 h8_29 ((hset.realizes.of_mem_eq hm7).of_mem_eq hm8) ctx.acc
  have hcps_pre : Cps (bkzImage cfg) regions s0 sa9 34 35 :=
    ((((((hc0.trans hc1).trans hc2).trans hc3).trans ((hc4.trans hc5).trans hset.execution)).trans hc7).trans hc8).trans hc9
  have hsl_pre55 : SlotsBelowEq heap 55 s0 sa9 :=
    ((SlotsBelowEq.of_controlFrame (by omega) hcf_06).trans
      ((SlotsBelowEq.of_mem_eq hm7).trans (SlotsBelowEq.of_mem_eq hm8))).trans
        (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_R; omega) h9_slots)
  have htop_pre : sa9.getMem (slotAddress heap SLOT_TOP_NZ) = s0.getMem (slotAddress heap SLOT_TOP_NZ) :=
    (h9_slots SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega) (by unfold SLOT_TOP_NZ SLOT_R; omega)).trans
      ((congrFun (hm8.trans hm7) _).trans (hcf_06 SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega)))
  -- Loop `r = u + 1 .. s`
  let Inv : Nat → State → Prop := fun r st =>
    u < r ∧
    ∃ live_r cells_r words_r,
      st.pc = pcAt IDX_COMPUTE_CU_HEAD ∧
      st.getReg .x29 = BitVec.ofNat 64 heap ∧ st.getReg .x30 = s0.getReg .x30 ∧
      st.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r ∧
      st.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s ∧
      st.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos ∧
      st.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u ∧
      st.getMem (slotAddress heap SLOT_TOP_NZ) = s0.getMem (slotAddress heap SLOT_TOP_NZ) ∧
      RealizesLive cfg st heap live_r cells_r words_r ∧
      (∀ bc, live bc → live_r bc) ∧ live_r ⟨.bkzC, u⟩ ∧
      BaseNonWideEq cells cells_r ∧
      cells_r (.bkz ⟨.bkzC, u⟩) = partialTailSum sState pos stop ctx.stopLe z ⟨u, hus⟩ r ∧
      (∀ bc, bc ≠ ⟨.bkzC, u⟩ → bc ≠ ⟨.bkzSmall, 0⟩ → cells_r (.bkz bc) = cells (.bkz bc)) ∧
      words_r ⟨.bkzMode, u⟩ = BitVec.ofNat 64 1 ∧
      (∀ bw, bw ≠ ⟨.bkzMode, u⟩ → bw.kind ≠ .bkzScalarTmp → words_r bw = words bw) ∧
      SlotsBelowEq heap 55 s0 st
  have hInv_init : Inv (u + 1) sa9 := by
    have h5_10_val : ((sa5.getReg .x10).toNat : Int) = 0 := by rw [h5_10]; rfl
    refine ⟨by omega, addLive live (.bkz ⟨.bkzC, u⟩), updateMap cells (.bkz ⟨.bkzC, u⟩) 0,
      updateMap words ⟨.bkzMode, u⟩ (BitVec.ofNat 64 1), hpc9, (hr9 .x29).trans h8_29, (hr9 .x30).trans h8_30,
      h9_r.trans h8_21,
      (hsl_pre55 SLOT_S (by unfold SLOT_S; omega)).trans hS,
      (hsl_pre55 SLOT_POS (by unfold SLOT_POS; omega)).trans hPos,
      (hsl_pre55 SLOT_U (by unfold SLOT_U; omega)).trans hU,
      htop_pre, by simpa only [h5_10_val, h2_22] using hreal9, fun _ h => Or.inl h, Or.inr rfl,
      BaseNonWideEq.update_bkz, by simp [updateMap, partialTailSum_base],
      fun bc h1 _ => by have h : AnyCell.bkz bc ≠ AnyCell.bkz ⟨.bkzC, u⟩ := fun heq => h1 (AnyCell.bkz.inj heq); simp [updateMap, h],
      by simp [updateMap], fun bw h1 _ => by simp [updateMap, h1], hsl_pre55⟩
  have hLoop := forLoop_at (cfg := cfg) (regions := regions)
    (heap := heap) (slotIdx := SLOT_R) (slotBound := SLOT_S)
    (headIdx := IDX_COMPUTE_CU_HEAD) (tailIdx := IDX_COMPUTE_CU_TAIL) (exitIdx := IDX_COMPUTE_CU_EXIT)
    (bound := s) (bodySteps := blk07BodyBound cfg) (bodyCycles := blk07BodyBound cfg)
    (by unfold IDX_COMPUTE_CU_HEAD; omega) (by unfold IDX_COMPUTE_CU_TAIL; omega) (by unfold IDX_COMPUTE_CU_EXIT; omega)
    (by unfold SLOT_R; omega) (by unfold SLOT_S; omega) (by have := ctx.sLe; have := ctx.betaLe; omega)
    pHead pTail ctx.acc Inv
    (fun r st _ ⟨_, _, _, _, hpc', h29', _, hR', hS', _, _, _, _, _, _, _, _, _, _, _, _⟩ => ⟨hpc', h29', hR', hS'⟩)
    (fun r st hr ⟨hur, live_r, cells_r, words_r, _, _, h30', hR', hS', hPos', hU', hTop',
        hreal_r, hlive_sub, hlive_Cu, hbnw_r, hCu_r, hoth_r, hMode_r, hWoth_r, hsl_r⟩
      sB hBpc hBmem hB29 hB30 _ _ => by
      have hZr : words_r ⟨.bkzZ, r⟩ = BitVec.ofInt 64 (z ⟨r, hr⟩) :=
        (hWoth_r ⟨.bkzZ, r⟩ (by intro h; cases h) (by intro h; cases h)).trans (hZ ⟨r, hr⟩ hur)
      obtain ⟨sT, bs, bc, live', cells', words', hcps_b, hbs_b, hbc_b, hpcT, hrealT,
        hlive_b, hbnw_b, hCu_b, hoth_b, hWoth_b, hcf_b, hT29, hT30⟩ :=
        blk07_cuBody_at ctx hur hr z hz42 (hnat.of_nonWideEq hbnw_r) hlive_Cu hCu_r hZr
          pB0 pB1 pB2 pB3 pB4 pB5 pB6 pB7 pB8 pB9 pB10 pB11 pB12 pB13 pB14 pB15 pB16 pB17 pB18
          sB hBpc hB29 ((congrFun hBmem _).trans hPos') ((congrFun hBmem _).trans hU') ((congrFun hBmem _).trans hR')
          (hreal_r.of_mem_eq hBmem)
      refine ⟨sT, bs, bc, hcps_b, hbs_b, hbc_b, hpcT, hT29,
        (hcf_b SLOT_R (by unfold SLOT_R; omega)).trans ((congrFun hBmem _).trans hR'),
        (hcf_b SLOT_S (by unfold SLOT_S; omega)).trans ((congrFun hBmem _).trans hS'), ?_⟩
      intro sNext hNpc hN29 hN30 hNR hNframe
      have hsl_step : SlotsBelowEq heap 55 sB sNext :=
        (SlotsBelowEq.of_controlFrame (by omega) hcf_b).trans
          (SlotsBelowEq.of_store_ge (by omega) (by unfold SLOT_R; omega) hNframe hbs (by unfold SLOT_R; omega))
      refine ⟨by omega, live', cells', words', hNpc, hN29, hN30.trans (hT30.trans (hB30.trans h30')), hNR,
        (hsl_step SLOT_S (by unfold SLOT_S; omega)).trans ((congrFun hBmem _).trans hS'),
        (hsl_step SLOT_POS (by unfold SLOT_POS; omega)).trans ((congrFun hBmem _).trans hPos'),
        (hsl_step SLOT_U (by unfold SLOT_U; omega)).trans ((congrFun hBmem _).trans hU'),
        (hNframe _ (slotAddress_ne (by unfold SLOT_TOP_NZ; omega) (by unfold SLOT_R; omega) (by unfold SLOT_TOP_NZ SLOT_R; omega) hbs)).trans
          ((hcf_b SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega)).trans ((congrFun hBmem _).trans hTop')),
        hrealT.of_slot_store ctx.acc.space (by unfold SLOT_R; omega) hNframe,
        fun bc h => hlive_b bc (hlive_sub bc h), hlive_b _ hlive_Cu, hbnw_r.trans hbnw_b, hCu_b,
        fun bc h1 h2 => (hoth_b bc h1 h2).trans (hoth_r bc h1 h2),
        (hWoth_b ⟨.bkzMode, u⟩ (by intro h; cases h)).trans hMode_r,
        fun bw h1 h2 => (hWoth_b bw h2).trans (hWoth_r bw h1 h2),
        (hsl_r.trans (SlotsBelowEq.of_mem_eq hBmem)).trans hsl_step⟩)
    (u + 1) sa9 (by omega) hInv_init
  obtain ⟨sEnd, lS, lC, hcps_L, hlS_le, hlC_le, hsEnd_pc,
    sLEnd, ⟨_, live_F, cells_F, words_F, _, hLE29, hLE30, _, _, _, _, hLETop,
      hreal_F, hlive_F, hlive_CuF, hbnw_F, hCu_F, hoth_F, hMode_F, hWoth_F, hsl_F⟩,
    hsEnd_mem, hsEnd_29, hsEnd_30⟩ := hLoop
  have hmul_b : (s - (u + 1)) * (blk07BodyBound cfg + 7) ≤ cfg.beta * (blk07BodyBound cfg + 7) :=
    Nat.mul_le_mul_right _ (by have := ctx.sLe; omega)
  refine ⟨sEnd, 34 + lS, 35 + lC, live_F, cells_F, words_F, hcps_pre.trans hcps_L,
    by unfold blk07CyclesBound; omega, by unfold blk07CyclesBound; omega, hsEnd_pc,
    hreal_F.of_mem_eq hsEnd_mem, hlive_F, hlive_CuF, hbnw_F,
    hCu_F.trans (partialTailSum_top sState pos stop ctx.stopLe z ⟨u, hus⟩),
    hoth_F, hMode_F, hWoth_F, hsl_F.trans (SlotsBelowEq.of_mem_eq hsEnd_mem),
    (congrFun hsEnd_mem _).trans hLETop,
    (hsEnd_29.trans hLE29).trans h29.symm, hsEnd_30.trans hLE30⟩

/-! ### Block 8: `blk08_enumCenter` (`4054..4273`) -/

def blk08CyclesBound (cfg : BkzConfig) : Nat :=
  let L := detLimbBound cfg
  30 * (L + 3) * (L + 3) + 320 * (L + 3) + 1200

private theorem blk08_cycle_arith {L m1 m2 n2 m3 m4 n4 m5 n5 cA1 cS1 cA2 fc cOut mc4 cA3 : Nat}
    (hm1 : m1 ≤ L + 2) (hm2 : m2 ≤ L) (hn2 : n2 ≤ L + 2) (hm3 : m3 ≤ L)
    (hm4 : m4 ≤ 2) (hn4 : n4 ≤ L) (hm5 : m5 ≤ L + 2) (hn5 : n5 ≤ L + 2)
    (hcA1 : cA1 ≤ 26 * max m1 m1 + 82)
    (hcS1 : cS1 ≤ 26 * max m2 n2 + 82)
    (hcA2 : cA2 ≤ 26 * max m3 m3 + 82)
    (hfc : fc ≤ 30 * (L + 3) * (L + 3) + 125 * (L + 3) + 250)
    (hcOut : cOut ≤ 26)
    (hmc4 : mc4 ≤ 14 * m4 * n4 + 21 * m4 + 11 * n4 + 18)
    (hcA3 : cA3 ≤ 26 * max m5 n5 + 82) :
    260 + cA1 + cS1 + cA2 + fc + cOut + mc4 + cA3 ≤
      30 * (L + 3) * (L + 3) + 320 * (L + 3) + 1200 := by
  have hmul_b : 14 * m4 * n4 ≤ 28 * (L + 3) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 14 hm4) hn4; omega
  omega

theorem blk08_enumCenter_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (hus : u < stop - pos)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (C : Int)
    (hC_bound : 2 * |C| ≤ 36 * (2 : Int) ^ 42 * blockD1 sState pos stop ctx.stopLe ⟨u, hus⟩)
    (hnat : HasNativeBase cells sState)
    (hLiveCu : live ⟨.bkzC, u⟩)
    (hCu : cells (.bkz ⟨.bkzC, u⟩) = C)
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_CENTER)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hU : s0.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u)
    (hreal : RealizesLive cfg s0 heap live cells words) :
    let D := blockD1 sState pos stop ctx.stopLe ⟨u, hus⟩
    ∃ t bs bc live' cells' words',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ blk08CyclesBound cfg ∧ bc ≤ blk08CyclesBound cfg ∧
      t.pc = pcAt IDX_ENUM_TEST_N ∧
      RealizesLive cfg t heap live' cells' words' ∧
      (∀ bc : BkzCell, live bc → live' bc) ∧
      BaseNonWideEq cells cells' ∧
      cells' (.base ⟨.wide, 1⟩) = D * z0_rv D C + C ∧
      (∀ bc : BkzCell, bc ≠ ⟨.bkzSmall, 0⟩ → cells' (.bkz bc) = cells (.bkz bc)) ∧
      words' ⟨.bkzZ, u⟩ = BitVec.ofInt 64 (z0_rv D C) ∧
      words' ⟨.bkzStep, u⟩ = BitVec.ofInt 64 (s0_rv D C) ∧
      (∀ bw : BkzWord, bw ≠ ⟨.bkzZ, u⟩ → bw ≠ ⟨.bkzStep, u⟩ → bw.kind ≠ .bkzScalarTmp → words' bw = words bw) ∧
      SlotsBelowEq heap 58 s0 t ∧
      t.getReg .x29 = s0.getReg .x29 ∧
      t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b08
  unfold blk08_enumCenter at hslices
  have hβ128 := ctx.beta_le_128
  have hm128 := ctx.maxDim_le_128
  have hL_pos := detLimbBound_pos cfg
  have hL_le := detLimbBound_le_413 hm128
  let L := detLimbBound cfg
  let D := blockD1 sState pos stop ctx.stopLe ⟨u, hus⟩
  have hD_pos : 0 < D := blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe ⟨u, hus⟩
  have hD_lt_nat := det_natAbs_lt_limb ctx.kLe ctx.boundary ⟨pos + u + 1, by have := ctx.stopLe; omega⟩
  have hD_lt : D < (2 : Int) ^ (32 * L) := by
    unfold D blockD1
    have hcast : (((sState.d.get ⟨pos + u + 1, by have := ctx.stopLe; omega⟩ : Int)).natAbs : Int) <
        ((2 ^ (32 * L) : Nat) : Int) := by exact_mod_cast hD_lt_nat
    rwa [Int.natAbs_of_nonneg (Nat.cast_nonneg _)] at hcast
  have hC_lt_pow : |C| < (2 : Int) ^ 60 * D := by
    have h1 : (36 * (2 : Int) ^ 42) * D < (2 * (2 : Int) ^ 60) * D :=
      mul_lt_mul_of_pos_right (by norm_num) hD_pos
    omega
  have h2C_nat : (2 * C).natAbs < 2 ^ (32 * (L + 2)) := by
    have habs : |2 * C| < (2 : Int) ^ 64 * (2 : Int) ^ (32 * L) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2)]
      have h1 : 36 * (2 : Int) ^ 42 < (2 : Int) ^ 64 := by norm_num
      have h2 := mul_lt_mul'' h1 hD_lt (by positivity) hD_pos.le
      omega
    rw [← pow_add, show 64 + 32 * L = 32 * (L + 2) by ring, Int.abs_eq_natAbs] at habs
    exact_mod_cast habs
  have hC_nat : C.natAbs < 2 ^ (32 * (L + 2)) := by
    have : C.natAbs ≤ (2 * C).natAbs := by omega
    omega
  have hDm2C_nat : (D - 2 * C).natAbs < 2 ^ (32 * (L + 2)) := by
    have habs : |D - 2 * C| < (2 : Int) ^ 64 * (2 : Int) ^ (32 * L) := by
      have htri : |D - 2 * C| ≤ |D| + |2 * C| := abs_sub D (2 * C)
      rw [abs_of_pos hD_pos, abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2)] at htri
      have h1 : 1 + 36 * (2 : Int) ^ 42 < (2 : Int) ^ 64 := by norm_num
      have h2 := mul_lt_mul'' h1 hD_lt (by positivity) hD_pos.le
      have h3 : D + 2 * |C| ≤ (1 + 36 * (2 : Int) ^ 42) * D := by linarith
      exact lt_of_le_of_lt (htri.trans h3) h2
    rw [← pow_add, show 64 + 32 * L = 32 * (L + 2) by ring, Int.abs_eq_natAbs] at habs
    exact_mod_cast habs
  have h2D_nat : (2 * D).natAbs < 2 ^ (32 * (L + 1)) := by
    have habs : 2 * D < (2 : Int) ^ 32 * (2 : Int) ^ (32 * L) :=
      lt_trans (mul_lt_mul_of_pos_right (by norm_num : (2 : Int) < (2 : Int) ^ 32) hD_pos)
        (mul_lt_mul_of_pos_left hD_lt (by positivity))
    rw [← pow_add, show 32 + 32 * L = 32 * (L + 1) by ring] at habs
    exact natAbs_lt_two_pow_of_pos_lt (by omega) habs
  have hz0_abs : |z0_rv D C| < (2 : Int) ^ 47 := z0_rv_abs_le_pow47 hD_pos hC_bound
  have hz0_small : |z0_rv D C| < (2 : Int) ^ 60 := lt_trans hz0_abs (by norm_num)
  have hz0_nat : (z0_rv D C).natAbs < 2 ^ (32 * 2) := by
    rw [Int.abs_eq_natAbs] at hz0_abs
    have : (z0_rv D C).natAbs < 2 ^ 47 := by exact_mod_cast hz0_abs
    omega
  -- Unpack all 28 sequential slices of `blk08_enumCenter`
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 4059) (by unfold IDX_ENUM_CENTER; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 4072) (by rw [len_loadCellPtrReg])
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 4073) rfl
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 4079) (by rw [len_loadCellPtrConst])
  have ⟨p4, hslices⟩ := hslices.seq_cons_eq (next := 4081) rfl
  have ⟨p5, hslices⟩ := hslices.seq_cons_eq (next := 4094) (by rw [len_loadCellPtrReg])
  have ⟨p6, hslices⟩ := hslices.seq_cons_eq (next := 4100) (by rw [len_loadCellPtrConst])
  have ⟨p7, hslices⟩ := hslices.seq_cons_eq (next := 4106) (by rw [len_loadCellPtrConst])
  have ⟨p8, hslices⟩ := hslices.seq_cons_eq (next := 4108) rfl
  have ⟨p9, hslices⟩ := hslices.seq_cons_eq (next := 4121) (by rw [len_loadCellPtrReg])
  have ⟨p10, hslices⟩ := hslices.seq_cons_eq (next := 4122) rfl
  have ⟨p11, hslices⟩ := hslices.seq_cons_eq (next := 4128) (by rw [len_loadCellPtrConst])
  have ⟨p12, hslices⟩ := hslices.seq_cons_eq (next := 4129) rfl
  have ⟨p13, hslices⟩ := hslices.seq_cons_eq (next := 4135) (by rw [len_loadCellPtrConst])
  have ⟨p14, hslices⟩ := hslices.seq_cons_eq (next := 4141) (by rw [len_loadCellPtrConst])
  have ⟨p15, hslices⟩ := hslices.seq_cons_eq (next := 4147) (by rw [len_loadCellPtrConst])
  have ⟨p16, hslices⟩ := hslices.seq_cons_eq (next := 4149) rfl
  have ⟨p17, hslices⟩ := hslices.seq_cons_eq (next := 4155) (by rw [len_loadCellPtrConst])
  have ⟨p18, hslices⟩ := hslices.seq_cons_eq (next := 4169) (by rw [len_cellX18ToInt64])
  have ⟨p19, hslices⟩ := hslices.seq_cons_eq (next := 4170) rfl
  have ⟨p20, hslices⟩ := hslices.seq_cons_eq (next := 4178) (by rw [len_loadWordAddrReg])
  have ⟨p21, hslices⟩ := hslices.seq_cons_eq (next := 4179) rfl
  have ⟨p22, hslices⟩ := hslices.seq_cons_eq (next := 4185) (by rw [len_loadWordAddrConst])
  have ⟨p23, hslices⟩ := hslices.seq_cons_eq (next := 4191) (by rw [len_loadCellPtrConst])
  have ⟨p24, hslices⟩ := hslices.seq_cons_eq (next := 4192) rfl
  have ⟨p25, hslices⟩ := hslices.seq_cons_eq (next := 4198) (by rw [len_loadCellPtrConst])
  have ⟨p26, hslices⟩ := hslices.seq_cons_eq (next := 4199) rfl
  have ⟨p27, hslices⟩ := hslices.seq_cons_eq (next := 4212) (by rw [len_loadCellPtrReg])
  have ⟨p28, hslices⟩ := hslices.seq_cons_eq (next := 4218) (by rw [len_loadCellPtrConst])
  have ⟨p29, hslices⟩ := hslices.seq_cons_eq (next := 4219) rfl
  have ⟨p30, hslices⟩ := hslices.seq_cons_eq (next := 4225) (by rw [len_loadCellPtrConst])
  have ⟨p31, hslices⟩ := hslices.seq_cons_eq (next := 4226) rfl
  have ⟨p32, hslices⟩ := hslices.seq_cons_eq (next := 4239) (by rw [len_loadCellPtrReg])
  have ⟨p33, hslices⟩ := hslices.seq_cons_eq (next := 4245) (by rw [len_loadCellPtrConst])
  have ⟨p34, hslices⟩ := hslices.seq_cons_eq (next := 4246) rfl
  have ⟨p35, hslices⟩ := hslices.seq_cons_eq (next := 4252) (by rw [len_loadCellPtrConst])
  have ⟨p36, hslices⟩ := hslices.seq_cons_eq (next := 4260) (by rw [len_isPositiveX20])
  have ⟨p37, hslices⟩ := hslices.seq_cons_eq (next := 4264) rfl
  have ⟨p38, hslices⟩ := hslices.seq_cons_eq (next := 4272) (by rw [len_loadWordAddrReg])
  have ⟨p39, _⟩ := hslices.seq_cons_eq (next := 4273) rfl
  -- Placed cell facts
  have hW0_p : (AnyCell.base ⟨.wide, 0⟩).placed cfg := by change 0 < 4; omega
  have hW1_p : (AnyCell.base ⟨.wide, 1⟩).placed cfg := by change 1 < 4; omega
  have hW2_p : (AnyCell.base ⟨.wide, 2⟩).placed cfg := by change 2 < 4; omega
  have hW3_p : (AnyCell.base ⟨.wide, 3⟩).placed cfg := by change 3 < 4; omega
  have hD_p : (AnyCell.base ⟨.determinant, pos + u + 1⟩).placed cfg := by
    change pos + u + 1 < 129; have := ctx.stopLe; have := ctx.kLe; omega
  have hCu_p : (AnyCell.bkz ⟨.bkzC, u⟩).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  have hSm0_p : (BkzCell.mk .bkzSmall 0).placed cfg := by change 0 < 2; omega
  have hZu_p : (BkzWord.mk .bkzZ u).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  have hSt_p : (BkzWord.mk .bkzStep u).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  have hTmp_p : (BkzWord.mk .bkzScalarTmp 0).placed cfg := by change 0 < 2; omega
  -- Stage 1 (`4054..4080`): `SLOT_TMP0 := pos + u + 1`; `wide[0] := bkzC[u] + bkzC[u] = 2 * C`
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4054) (by omega)
    .x21 (by decide) (by unfold SLOT_POS; omega) p0.head s0 hpc h29 ctx.acc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 pos := hr1_21.trans hPos
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = s0.getReg .x30 := hr1 .x30 (by decide)
  obtain ⟨s2, hc1, hpc2, hm1, hr2_22, hr2⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4055) (by omega)
    .x22 (by decide) (by unfold SLOT_U; omega) p0.tail.head s1 hpc1 h1_29 ctx.acc
  have h2_22 : s2.getReg .x22 = BitVec.ofNat 64 u := hr2_22.trans ((congrFun hm0 _).trans hU)
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 pos := (hr2 .x21 (by decide)).trans h1_21
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr2 .x30 (by decide)).trans h1_30
  obtain ⟨s3, hc2, hpc3, hm2, hr3_21, hr3⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 4056) (by omega)
    .x21 .x21 .x22 (by decide) p0.tail.tail.head s2 hpc2
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 (pos + u) := by rw [hr3_21, h2_21, h2_22]; exact bv_add_nat
  have h3_22 : s3.getReg .x22 = BitVec.ofNat 64 u := (hr3 .x22 (by decide)).trans h2_22
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29 (by decide)).trans h2_29
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr3 .x30 (by decide)).trans h2_30
  obtain ⟨s4, hc3, hpc4, hm3, hr4_21, hr4⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4057) (by omega)
    .x21 .x21 (by decide) 1 p0.tail.tail.tail.head s3 hpc3
  have h4_21 : s4.getReg .x21 = BitVec.ofNat 64 (pos + u + 1) := by rw [hr4_21, h3_21]; exact bv_add_one
  have h4_22 : s4.getReg .x22 = BitVec.ofNat 64 u := (hr4 .x22 (by decide)).trans h3_22
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide)).trans h3_29
  have h4_30 : s4.getReg .x30 = s0.getReg .x30 := (hr4 .x30 (by decide)).trans h3_30
  have hm04 : s4.mem = s0.mem := hm3.trans (hm2.trans (hm1.trans hm0))
  obtain ⟨s5, hc4, hpc5, hreal5, h5_t0, h5_slots, hr5⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 4058) (by omega)
    .x21 (by unfold SLOT_TMP0; omega) p0.tail.tail.tail.tail.head s4 hpc4 h4_29 (hreal.of_mem_eq hm04) ctx.acc
  have h5_t0' : s5.getMem (slotAddress heap SLOT_TMP0) = BitVec.ofNat 64 (pos + u + 1) := h5_t0.trans h4_21
  have h5_22 : s5.getReg .x22 = BitVec.ofNat 64 u := (hr5 .x22).trans h4_22
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29).trans h4_29
  have h5_30 : s5.getReg .x30 = s0.getReg .x30 := (hr5 .x30).trans h4_30
  have hsl_05 : SlotsBelowEq heap 58 s0 s5 :=
    (SlotsBelowEq.of_mem_eq hm04).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_TMP0; omega) h5_slots)
  obtain ⟨s6, hc5, hpc6, hm5, hr6_18, hr6⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4059) (by omega)
    .x18 .x22 (by decide) (by decide) (by decide) (by decide) (by decide)
    (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg)
    (bkzRegion_base_add_16_lt cfg hβ128 .bkzC) (bkzCellKind_stride_lt cfg hβ128 .bkzC) p1 s5 hpc5 h5_29 h5_22
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29 (by decide) (by decide)).trans h5_29
  have h6_30 : s6.getReg .x30 = s0.getReg .x30 := (hr6 .x30 (by decide) (by decide)).trans h5_30
  obtain ⟨s7, hc6, hpc7, hm6, hr7_19, hr7⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4072) (by omega)
    .x19 .x18 (by decide) 0 p2.head s6 hpc6
  have h7_19 : s7.getReg .x19 = (AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap := by rw [hr7_19, hr6_18]; change _ + 0#64 = _; exact BitVec.add_zero _
  have h7_18 : s7.getReg .x18 = (AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap := (hr7 .x18 (by decide)).trans hr6_18
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29 (by decide)).trans h6_29
  have h7_30 : s7.getReg .x30 = s0.getReg .x30 := (hr7 .x30 (by decide)).trans h6_30
  obtain ⟨s8, hc7, hpc8, hm7, hr8_20, hr8⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4073) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) p3 s7 hpc7 h7_29
  have h8_18 : s8.getReg .x18 = (AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap := (hr8 .x18 (by decide)).trans h7_18
  have h8_19 : s8.getReg .x19 = (AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap := (hr8 .x19 (by decide)).trans h7_19
  have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29 (by decide)).trans h7_29
  have h8_30 : s8.getReg .x30 = s0.getReg .x30 := (hr8 .x30 (by decide)).trans h7_30
  have hm58 : s8.mem = s5.mem := hm7.trans (hm6.trans hm5)
  have hreal8 := hreal5.of_mem_eq hm58
  let m1 := Digit32Cell.usedLength s8 ((AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap)
  have hm1_le : m1 ≤ L + 2 := hreal8.usedLength_le hCu_p hLiveCu (by omega) (by rw [hCu]; exact hC_nat)
  obtain ⟨s9, cA1, hadd1, hcA1⟩ := call_add_sub_live (cfg := cfg) (regions := regions) false (caller := 4079) (by omega)
    p4.head s8 hpc8 hreal8 ctx.acc (.bkz ⟨.bkzC, u⟩) (.bkz ⟨.bkzC, u⟩) (.base ⟨.wide, 0⟩)
    hCu_p hLiveCu hCu_p hLiveCu hW0_p (by intro h; cases h) (by intro h; cases h) h8_18 h8_19 hr8_20 m1 m1 rfl rfl (by change max m1 m1 + 1 ≤ 26584; omega)
  have h9_29 : s9.getReg .x29 = BitVec.ofNat 64 heap := (hadd1.registers .x29 (Or.inl rfl)).trans h8_29
  have h9_30 : s9.getReg .x30 = s0.getReg .x30 := (hadd1.registers .x30 (Or.inr rfl)).trans h8_30
  let cells1 := updateMap cells (.base ⟨.wide, 0⟩) (2 * C)
  have hreal9 : RealizesLive cfg s9 heap live cells1 words := by
    have heq : cells (.bkz ⟨.bkzC, u⟩) + cells (.bkz ⟨.bkzC, u⟩) = 2 * C := by rw [hCu]; ring
    simpa only [cells1, heq, addLive, Bool.false_eq_true, ↓reduceIte] using hadd1.realizes
  have hcf_59 : ControlFrame s5 s9 heap := (CellControl64.of_memory hm58).trans hadd1.controls
  -- Stage 2 (`4080..4107`): `wide[1] := D - wide[0] = D - 2 * C`
  obtain ⟨s10, hc9, hpc10, hm9, hr10_21, hr10⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4080) (by omega)
    .x21 (by decide) (by unfold SLOT_TMP0; omega) p4.tail.head s9 hadd1.pc h9_29 ctx.acc
  have h10_21 : s10.getReg .x21 = BitVec.ofNat 64 (pos + u + 1) := hr10_21.trans ((hcf_59 SLOT_TMP0 (by unfold SLOT_TMP0; omega)).trans h5_t0')
  have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 heap := (hr10 .x29 (by decide)).trans h9_29
  have h10_30 : s10.getReg .x30 = s0.getReg .x30 := (hr10 .x30 (by decide)).trans h9_30
  obtain ⟨s11, hc10, hpc11, hm10, hr11_18, hr11⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4081) (by omega)
    .x18 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (baseKind_base_add_16_lt .determinant) (baseKind_stride_lt .determinant) p5 s10 hpc10 h10_29 h10_21
  have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 heap := (hr11 .x29 (by decide) (by decide)).trans h10_29
  have h11_30 : s11.getReg .x30 = s0.getReg .x30 := (hr11 .x30 (by decide) (by decide)).trans h10_30
  obtain ⟨s12, hc11, hpc12, hm11, hr12_19, hr12⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4094) (by omega)
    .x19 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) p6 s11 hpc11 h11_29
  have h12_18 : s12.getReg .x18 = (AnyCell.base ⟨.determinant, pos + u + 1⟩).pointer cfg heap := (hr12 .x18 (by decide)).trans hr11_18
  have h12_29 : s12.getReg .x29 = BitVec.ofNat 64 heap := (hr12 .x29 (by decide)).trans h11_29
  have h12_30 : s12.getReg .x30 = s0.getReg .x30 := (hr12 .x30 (by decide)).trans h11_30
  obtain ⟨s13, hc12, hpc13, hm12, hr13_20, hr13⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4100) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (baseCell_const_lt ⟨.wide, 1⟩ (by change 1 < 4; omega)) p7 s12 hpc12 h12_29
  have h13_18 : s13.getReg .x18 = (AnyCell.base ⟨.determinant, pos + u + 1⟩).pointer cfg heap := (hr13 .x18 (by decide)).trans h12_18
  have h13_19 : s13.getReg .x19 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr13 .x19 (by decide)).trans hr12_19
  have h13_29 : s13.getReg .x29 = BitVec.ofNat 64 heap := (hr13 .x29 (by decide)).trans h12_29
  have h13_30 : s13.getReg .x30 = s0.getReg .x30 := (hr13 .x30 (by decide)).trans h12_30
  have hm9_13 : s13.mem = s9.mem := hm12.trans (hm11.trans (hm10.trans hm9))
  have hreal13 := hreal9.of_mem_eq hm9_13
  have hnat1 : HasNativeBase cells1 sState := hnat.of_nonWideEq BaseNonWideEq.update_wide
  let m2 := Digit32Cell.usedLength s13 ((AnyCell.base ⟨.determinant, pos + u + 1⟩).pointer cfg heap)
  let n2 := Digit32Cell.usedLength s13 ((AnyCell.base ⟨.wide, 0⟩).pointer cfg heap)
  have hm2_le : m2 ≤ L := by
    apply hreal13.usedLength_le hD_p trivial hL_pos
    rw [hnat1.det_eq (pos + u + 1) (by have := ctx.stopLe; omega)]; exact hD_lt_nat
  have hn2_le : n2 ≤ L + 2 := by
    apply hreal13.usedLength_le hW0_p trivial (by omega); simp only [cells1, updateMap, ↓reduceIte]; exact h2C_nat
  obtain ⟨s14, cS1, hsub1, hcS1⟩ := call_add_sub_live (cfg := cfg) (regions := regions) true (caller := 4106) (by omega)
    p8.head s13 hpc13 hreal13 ctx.acc (.base ⟨.determinant, pos + u + 1⟩) (.base ⟨.wide, 0⟩) (.base ⟨.wide, 1⟩)
    hD_p trivial hW0_p trivial hW1_p (by intro h; cases h) (by intro h; cases h) h13_18 h13_19 hr13_20 m2 n2 rfl rfl (by change max m2 n2 + 1 ≤ 26584; omega)
  have h14_29 : s14.getReg .x29 = BitVec.ofNat 64 heap := (hsub1.registers .x29 (Or.inl rfl)).trans h13_29
  have h14_30 : s14.getReg .x30 = s0.getReg .x30 := (hsub1.registers .x30 (Or.inr rfl)).trans h13_30
  let cells2 := updateMap cells1 (.base ⟨.wide, 1⟩) (D - 2 * C)
  have hreal14 : RealizesLive cfg s14 heap live cells2 words := by
    have heq : cells1 (.base ⟨.determinant, pos + u + 1⟩) - cells1 (.base ⟨.wide, 0⟩) = D - 2 * C := by
      rw [hnat1.det_eq (pos + u + 1) (by have := ctx.stopLe; omega)]; simp [cells1, updateMap, D, blockD1]
    simpa only [cells2, heq, addLive, ↓reduceIte] using hsub1.realizes
  have hcf_5_14 : ControlFrame s5 s14 heap := (hcf_59.trans (CellControl64.of_memory hm9_13)).trans hsub1.controls
  -- Stage 3 (`4107..4129`): `wide[2] := D + D = 2 * D`
  obtain ⟨s15, hc14, hpc15, hm14, hr15_21, hr15⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4107) (by omega)
    .x21 (by decide) (by unfold SLOT_TMP0; omega) p8.tail.head s14 hsub1.pc h14_29 ctx.acc
  have h15_21 : s15.getReg .x21 = BitVec.ofNat 64 (pos + u + 1) := hr15_21.trans ((hcf_5_14 SLOT_TMP0 (by unfold SLOT_TMP0; omega)).trans h5_t0')
  have h15_29 : s15.getReg .x29 = BitVec.ofNat 64 heap := (hr15 .x29 (by decide)).trans h14_29
  have h15_30 : s15.getReg .x30 = s0.getReg .x30 := (hr15 .x30 (by decide)).trans h14_30
  obtain ⟨s16, hc15, hpc16, hm15, hr16_18, hr16⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4108) (by omega)
    .x18 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (baseKind_base_add_16_lt .determinant) (baseKind_stride_lt .determinant) p9 s15 hpc15 h15_29 h15_21
  have h16_29 : s16.getReg .x29 = BitVec.ofNat 64 heap := (hr16 .x29 (by decide) (by decide)).trans h15_29
  have h16_30 : s16.getReg .x30 = s0.getReg .x30 := (hr16 .x30 (by decide) (by decide)).trans h15_30
  obtain ⟨s17, hc16, hpc17, hm16, hr17_19, hr17⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4121) (by omega)
    .x19 .x18 (by decide) 0 p10.head s16 hpc16
  have h17_19 : s17.getReg .x19 = (AnyCell.base ⟨.determinant, pos + u + 1⟩).pointer cfg heap := by rw [hr17_19, hr16_18]; change _ + 0#64 = _; exact BitVec.add_zero _
  have h17_18 : s17.getReg .x18 = (AnyCell.base ⟨.determinant, pos + u + 1⟩).pointer cfg heap := (hr17 .x18 (by decide)).trans hr16_18
  have h17_29 : s17.getReg .x29 = BitVec.ofNat 64 heap := (hr17 .x29 (by decide)).trans h16_29
  have h17_30 : s17.getReg .x30 = s0.getReg .x30 := (hr17 .x30 (by decide)).trans h16_30
  obtain ⟨s18, hc17, hpc18, hm17, hr18_20, hr18⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4122) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (baseCell_const_lt ⟨.wide, 2⟩ (by change 2 < 4; omega)) p11 s17 hpc17 h17_29
  have h18_18 : s18.getReg .x18 = (AnyCell.base ⟨.determinant, pos + u + 1⟩).pointer cfg heap := (hr18 .x18 (by decide)).trans h17_18
  have h18_19 : s18.getReg .x19 = (AnyCell.base ⟨.determinant, pos + u + 1⟩).pointer cfg heap := (hr18 .x19 (by decide)).trans h17_19
  have h18_29 : s18.getReg .x29 = BitVec.ofNat 64 heap := (hr18 .x29 (by decide)).trans h17_29
  have h18_30 : s18.getReg .x30 = s0.getReg .x30 := (hr18 .x30 (by decide)).trans h17_30
  have hm14_18 : s18.mem = s14.mem := hm17.trans (hm16.trans (hm15.trans hm14))
  have hreal18 := hreal14.of_mem_eq hm14_18
  have hnat2 : HasNativeBase cells2 sState := hnat1.of_nonWideEq BaseNonWideEq.update_wide
  let m3 := Digit32Cell.usedLength s18 ((AnyCell.base ⟨.determinant, pos + u + 1⟩).pointer cfg heap)
  have hm3_le : m3 ≤ L := by
    apply hreal18.usedLength_le hD_p trivial hL_pos
    rw [hnat2.det_eq (pos + u + 1) (by have := ctx.stopLe; omega)]; exact hD_lt_nat
  obtain ⟨s19, cA2, hadd2, hcA2⟩ := call_add_sub_live (cfg := cfg) (regions := regions) false (caller := 4128) (by omega)
    p12.head s18 hpc18 hreal18 ctx.acc (.base ⟨.determinant, pos + u + 1⟩) (.base ⟨.determinant, pos + u + 1⟩) (.base ⟨.wide, 2⟩)
    hD_p trivial hD_p trivial hW2_p (by intro h; cases h) (by intro h; cases h) h18_18 h18_19 hr18_20 m3 m3 rfl rfl (by change max m3 m3 + 1 ≤ 26584; omega)
  have h19_29 : s19.getReg .x29 = BitVec.ofNat 64 heap := (hadd2.registers .x29 (Or.inl rfl)).trans h18_29
  have h19_30 : s19.getReg .x30 = s0.getReg .x30 := (hadd2.registers .x30 (Or.inr rfl)).trans h18_30
  let cells3 := updateMap cells2 (.base ⟨.wide, 2⟩) (2 * D)
  have hreal19 : RealizesLive cfg s19 heap live cells3 words := by
    have heq : cells2 (.base ⟨.determinant, pos + u + 1⟩) + cells2 (.base ⟨.determinant, pos + u + 1⟩) = 2 * D := by
      rw [hnat2.det_eq (pos + u + 1) (by have := ctx.stopLe; omega)]; unfold D blockD1; ring
    simpa only [cells3, heq, addLive, Bool.false_eq_true, ↓reduceIte] using hadd2.realizes
  have hcf_5_19 : ControlFrame s5 s19 heap := (hcf_5_14.trans (CellControl64.of_memory hm14_18)).trans hadd2.controls
  -- Stage 4 (`4129..4149`): `wide[3] := wide[1].fdiv wide[2] = z0_rv D C`
  obtain ⟨s20, hc19, hpc20, hm19, hr20_18, hr20⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4129) (by omega)
    .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (baseCell_const_lt ⟨.wide, 1⟩ (by change 1 < 4; omega)) p13 s19 hadd2.pc h19_29
  have h20_29 : s20.getReg .x29 = BitVec.ofNat 64 heap := (hr20 .x29 (by decide)).trans h19_29
  have h20_30 : s20.getReg .x30 = s0.getReg .x30 := (hr20 .x30 (by decide)).trans h19_30
  obtain ⟨s21, hc20, hpc21, hm20, hr21_19, hr21⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4135) (by omega)
    .x19 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (baseCell_const_lt ⟨.wide, 2⟩ (by change 2 < 4; omega)) p14 s20 hpc20 h20_29
  have h21_18 : s21.getReg .x18 = (AnyCell.base ⟨.wide, 1⟩).pointer cfg heap := (hr21 .x18 (by decide)).trans hr20_18
  have h21_29 : s21.getReg .x29 = BitVec.ofNat 64 heap := (hr21 .x29 (by decide)).trans h20_29
  have h21_30 : s21.getReg .x30 = s0.getReg .x30 := (hr21 .x30 (by decide)).trans h20_30
  obtain ⟨s22, hc21, hpc22, hm21, hr22_20, hr22⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4141) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 3 (baseCell_const_lt ⟨.wide, 3⟩ (by change 3 < 4; omega)) p15 s21 hpc21 h21_29
  have h22_18 : s22.getReg .x18 = (AnyCell.base ⟨.wide, 1⟩).pointer cfg heap := (hr22 .x18 (by decide)).trans h21_18
  have h22_19 : s22.getReg .x19 = (AnyCell.base ⟨.wide, 2⟩).pointer cfg heap := (hr22 .x19 (by decide)).trans hr21_19
  have h22_29 : s22.getReg .x29 = BitVec.ofNat 64 heap := (hr22 .x29 (by decide)).trans h21_29
  have h22_30 : s22.getReg .x30 = s0.getReg .x30 := (hr22 .x30 (by decide)).trans h21_30
  obtain ⟨s23, hc22, hpc23, hm22, hr23_17, hr23⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4147) (by omega)
    .x17 .x29 (by decide) 512 p16.head s22 hpc22
  have h23_17 : s23.getReg .x17 = BitVec.ofNat 64 (heap + 512) := by
    rw [hr23_17, h22_29]
    have h512 : signExtend12 (512 : BitVec 12) = BitVec.ofNat 64 512 := by decide
    rw [h512]; exact bv_add_nat
  have h23_18 : s23.getReg .x18 = (Cell.mk .wide 1).pointer heap := (hr23 .x18 (by decide)).trans h22_18
  have h23_19 : s23.getReg .x19 = (Cell.mk .wide 2).pointer heap := (hr23 .x19 (by decide)).trans h22_19
  have h23_20 : s23.getReg .x20 = (Cell.mk .wide 3).pointer heap := (hr23 .x20 (by decide)).trans hr22_20
  have h23_29 : s23.getReg .x29 = BitVec.ofNat 64 heap := (hr23 .x29 (by decide)).trans h22_29
  have h23_30 : s23.getReg .x30 = s0.getReg .x30 := (hr23 .x30 (by decide)).trans h22_30
  have hm19_23 : s23.mem = s19.mem := hm22.trans (hm21.trans (hm20.trans hm19))
  have hreal23 := hreal19.of_mem_eq hm19_23
  let nf := Digit32Cell.usedLength s23 ((Cell.mk .wide 1).pointer heap)
  let mf := Digit32Cell.usedLength s23 ((Cell.mk .wide 2).pointer heap)
  have hnf_le : nf ≤ L + 2 := by
    apply hreal23.usedLength_le hW1_p trivial (by omega)
    have hne : AnyCell.base ⟨.wide, 1⟩ ≠ AnyCell.base ⟨.wide, 2⟩ := by decide
    simp only [cells3, cells2, updateMap, hne, ↓reduceIte]; exact hDm2C_nat
  have hmf_le : mf ≤ L + 1 := by
    apply hreal23.usedLength_le hW2_p trivial (by omega)
    simp only [cells3, updateMap, ↓reduceIte]; exact h2D_nat
  have hpos_2D : 0 < cells3 (.base ⟨.wide, 2⟩) := by simp only [cells3, updateMap, ↓reduceIte]; omega
  obtain ⟨s24, fs, fc, hfl, hfs_le, hfc_le⟩ := call_floor_base_live (cfg := cfg) (regions := regions) (caller := 4148) (by omega)
    p16.tail.head s23 hpc23 hreal23 ctx.acc ⟨.wide, 1⟩ ⟨.wide, 2⟩ ⟨.wide, 3⟩
    (by change 1 < 4; omega) (by change 2 < 4; omega) (by change 3 < 4; omega)
    (by decide) (by decide) h23_18 h23_19 h23_20 h23_17 nf mf rfl rfl (by change nf ≤ 26584; omega) hpos_2D
  have h24_29 : s24.getReg .x29 = BitVec.ofNat 64 heap := (hfl.registers .x29 (Or.inl rfl)).trans h23_29
  have h24_30 : s24.getReg .x30 = s0.getReg .x30 := (hfl.registers .x30 (Or.inr rfl)).trans h23_30
  let cells4 := updateMap cells3 (.base ⟨.wide, 3⟩) (z0_rv D C)
  have hreal24 : RealizesLive cfg s24 heap live cells4 words := by
    have heq : (cells3 (.base ⟨.wide, 1⟩)).fdiv (cells3 (.base ⟨.wide, 2⟩)) = z0_rv D C := by
      have hne : AnyCell.base ⟨.wide, 1⟩ ≠ AnyCell.base ⟨.wide, 2⟩ := by decide
      simp only [cells3, cells2, updateMap, hne, ↓reduceIte]; rfl
    simpa only [cells4, heq] using hfl.realizes
  have hcf_5_24 : ControlFrame s5 s24 heap := (hcf_5_19.trans (CellControl64.of_memory hm19_23)).trans hfl.controls
  -- Stage 5 (`4149..4192`): `bkzZ[u] := z0_rv`, `bkzSmall[0] := z0_rv`
  obtain ⟨s25, hc24, hpc25, hm24, hr25_18, hr25⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4149) (by omega)
    .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 3 (baseCell_const_lt ⟨.wide, 3⟩ (by change 3 < 4; omega)) p17 s24 hfl.pc h24_29
  have h25_29 : s25.getReg .x29 = BitVec.ofNat 64 heap := (hr25 .x29 (by decide)).trans h24_29
  have h25_30 : s25.getReg .x30 = s0.getReg .x30 := (hr25 .x30 (by decide)).trans h24_30
  have hreal25 := hreal24.of_mem_eq hm24
  have hsm_z0 : Digit32Cell.usedLength s25 ((AnyCell.base ⟨.wide, 3⟩).pointer cfg heap) ≤ 2 := by
    apply hreal25.usedLength_le hW3_p trivial (by omega)
    simp only [cells4, updateMap, ↓reduceIte]; exact hz0_nat
  obtain ⟨s26, cOut, hc25, hcOut_le, hpc26, hreal26, hcf26, h26_22, h26_29', h26_30'⟩ :=
    cellX18ToInt64_live (cfg := cfg) (regions := regions) (cur := 4155) (by omega)
      .x22 (by decide) (by decide) (by decide) (bkzRegion_base_lt_bare cfg hβ128 .bkzScalarTmp)
      p18 s25 hpc25 h25_29 hreal25 ctx.acc (.base ⟨.wide, 3⟩) hW3_p trivial hr25_18 hsm_z0
  have h26_22' : s26.getReg .x22 = BitVec.ofInt 64 (z0_rv D C) := by simpa [cells4, updateMap] using h26_22
  have h26_29 : s26.getReg .x29 = BitVec.ofNat 64 heap := h26_29'.trans h25_29
  have h26_30 : s26.getReg .x30 = s0.getReg .x30 := h26_30'.trans h25_30
  let words1 := updateMap words ⟨.bkzScalarTmp, 0⟩ (BitVec.ofInt 64 (z0_rv D C))
  have hreal26' : RealizesLive cfg s26 heap live cells4 words1 := by
    simpa only [words1, cells4, updateMap, ↓reduceIte] using hreal26
  have hcf_5_26 : ControlFrame s5 s26 heap := (hcf_5_24.trans (CellControl64.of_memory hm24)).trans hcf26
  obtain ⟨s27, hc26, hpc27, hm26, hr27_21, hr27⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4169) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p19.head s26 hpc26 h26_29 ctx.acc
  have h27_21 : s27.getReg .x21 = BitVec.ofNat 64 u :=
    hr27_21.trans ((hcf_5_26 SLOT_U (by unfold SLOT_U; omega)).trans ((hsl_05 SLOT_U (by unfold SLOT_U; omega)).trans hU))
  have h27_22 : s27.getReg .x22 = BitVec.ofInt 64 (z0_rv D C) := (hr27 .x22 (by decide)).trans h26_22'
  have h27_29 : s27.getReg .x29 = BitVec.ofNat 64 heap := (hr27 .x29 (by decide)).trans h26_29
  have h27_30 : s27.getReg .x30 = s0.getReg .x30 := (hr27 .x30 (by decide)).trans h26_30
  obtain ⟨s28, hc27, hpc28, hm27, hr28_20, hr28⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 4170) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzZ.base cfg) (bkzRegion_base_lt_bare cfg hβ128 .bkzZ) (by have := ctx.sLe; have := ctx.betaLe; omega) p20 s27 hpc27 h27_29 h27_21
  have h28_22 : s28.getReg .x22 = BitVec.ofInt 64 (z0_rv D C) := (hr28 .x22 (by decide) (by decide)).trans h27_22
  have h28_29 : s28.getReg .x29 = BitVec.ofNat 64 heap := (hr28 .x29 (by decide) (by decide)).trans h27_29
  have h28_30 : s28.getReg .x30 = s0.getReg .x30 := (hr28 .x30 (by decide) (by decide)).trans h27_30
  obtain ⟨s29, hc28, hpc29, hreal29, hcf29, hr29⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 4178) (by omega)
    .x20 .x22 p21.head s28 hpc28 ((hreal26'.of_mem_eq hm26).of_mem_eq hm27) ctx.acc ⟨.bkzZ, u⟩ hZu_p hr28_20
  have h29_29 : s29.getReg .x29 = BitVec.ofNat 64 heap := (hr29 .x29).trans h28_29
  have h29_30 : s29.getReg .x30 = s0.getReg .x30 := (hr29 .x30).trans h28_30
  let words2 := updateMap words1 ⟨.bkzZ, u⟩ (BitVec.ofInt 64 (z0_rv D C))
  have hreal29' : RealizesLive cfg s29 heap live cells4 words2 := by
    simpa only [words2, h28_22] using hreal29
  obtain ⟨s30, hc29, hpc30, hm29, hr30_18, hr30⟩ := ex_loadWordAddrConst (whole := bkzImage cfg) (regions := regions) (start := 4179) (by omega)
    .x18 (by decide) (by decide) (BkzWordKind.bkzScalarTmp.base cfg) 0 (bkzWord_const_lt cfg hβ128 ⟨.bkzScalarTmp, 0⟩ hTmp_p) p22 s29 hpc29 h29_29
  have h30_29 : s30.getReg .x29 = BitVec.ofNat 64 heap := (hr30 .x29 (by decide)).trans h29_29
  have h30_30 : s30.getReg .x30 = s0.getReg .x30 := (hr30 .x30 (by decide)).trans h29_30
  obtain ⟨s31, hc30, hpc31, hm30, hr31_20, hr31⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4185) (by omega)
    .x20 (by decide) (by decide) (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0
    (bkzCell_const_lt cfg hβ128 ⟨.bkzSmall, 0⟩ hSm0_p) p23 s30 hpc30 h30_29
  have h31_18 : s31.getReg .x18 = (BkzWord.mk .bkzScalarTmp 0).address cfg heap := (hr31 .x18 (by decide)).trans hr30_18
  have h31_29 : s31.getReg .x29 = BitVec.ofNat 64 heap := (hr31 .x29 (by decide)).trans h30_29
  have h31_30 : s31.getReg .x30 = s0.getReg .x30 := (hr31 .x30 (by decide)).trans h30_30
  obtain ⟨s32, hin⟩ := call_input_word_live (cfg := cfg) (regions := regions) (caller := 4191) (by omega)
    p24.head s31 hpc31 ((hreal29'.of_mem_eq hm29).of_mem_eq hm30) ctx.acc ⟨.bkzScalarTmp, 0⟩ hTmp_p
    (.bkz ⟨.bkzSmall, 0⟩) hSm0_p (by show 2 ≤ 2; omega) h31_18 hr31_20
  have h32_29 : s32.getReg .x29 = BitVec.ofNat 64 heap := (hin.registers .x29 (Or.inl rfl)).trans h31_29
  have h32_30 : s32.getReg .x30 = s0.getReg .x30 := (hin.registers .x30 (Or.inr rfl)).trans h31_30
  let live1 := addLive live (.bkz ⟨.bkzSmall, 0⟩)
  let cells5 := updateMap cells4 (.bkz ⟨.bkzSmall, 0⟩) (z0_rv D C)
  have hreal32 : RealizesLive cfg s32 heap live1 cells5 words2 := by
    have ht : (words2 ⟨.bkzScalarTmp, 0⟩).toInt = z0_rv D C := by
      have hne : (⟨.bkzScalarTmp, 0⟩ : BkzWord) ≠ ⟨.bkzZ, u⟩ := by intro h; cases h
      simp only [words2, words1, updateMap, hne, ↓reduceIte]; exact bv_ofInt_toInt_small hz0_small
    simpa only [live1, cells5, ht] using hin.realizes
  have hcf_5_32 : ControlFrame s5 s32 heap :=
    (((hcf_5_26.trans ((CellControl64.of_memory hm26).trans (CellControl64.of_memory hm27))).trans hcf29).trans
      ((CellControl64.of_memory hm29).trans (CellControl64.of_memory hm30))).trans hin.controls
  -- Stage 6 (`4192..4246`): `wide[0] := bkzSmall[0] * D`; `wide[1] := wide[0] + bkzC[u] = D * z0_rv + C`
  obtain ⟨s33, hc32, hpc33, hm32, hr33_18, hr33⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4192) (by omega)
    .x18 (by decide) (by decide) (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0
    (bkzCell_const_lt cfg hβ128 ⟨.bkzSmall, 0⟩ hSm0_p) p25 s32 hin.pc h32_29
  have h33_29 : s33.getReg .x29 = BitVec.ofNat 64 heap := (hr33 .x29 (by decide)).trans h32_29
  have h33_30 : s33.getReg .x30 = s0.getReg .x30 := (hr33 .x30 (by decide)).trans h32_30
  obtain ⟨s34, hc33, hpc34, hm33, hr34_21, hr34⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4198) (by omega)
    .x21 (by decide) (by unfold SLOT_TMP0; omega) p26.head s33 hpc33 h33_29 ctx.acc
  have h34_21 : s34.getReg .x21 = BitVec.ofNat 64 (pos + u + 1) := hr34_21.trans ((congrFun hm32 _).trans ((hcf_5_32 SLOT_TMP0 (by unfold SLOT_TMP0; omega)).trans h5_t0'))
  have h34_18 : s34.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr34 .x18 (by decide)).trans hr33_18
  have h34_29 : s34.getReg .x29 = BitVec.ofNat 64 heap := (hr34 .x29 (by decide)).trans h33_29
  have h34_30 : s34.getReg .x30 = s0.getReg .x30 := (hr34 .x30 (by decide)).trans h33_30
  obtain ⟨s35, hc34, hpc35, hm34, hr35_19, hr35⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4199) (by omega)
    .x19 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (baseKind_base_add_16_lt .determinant) (baseKind_stride_lt .determinant) p27 s34 hpc34 h34_29 h34_21
  have h35_18 : s35.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr35 .x18 (by decide) (by decide)).trans h34_18
  have h35_29 : s35.getReg .x29 = BitVec.ofNat 64 heap := (hr35 .x29 (by decide) (by decide)).trans h34_29
  have h35_30 : s35.getReg .x30 = s0.getReg .x30 := (hr35 .x30 (by decide) (by decide)).trans h34_30
  obtain ⟨s36, hc35, hpc36, hm35, hr36_20, hr36⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4212) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) p28 s35 hpc35 h35_29
  have h36_18 : s36.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr36 .x18 (by decide)).trans h35_18
  have h36_19 : s36.getReg .x19 = (AnyCell.base ⟨.determinant, pos + u + 1⟩).pointer cfg heap := (hr36 .x19 (by decide)).trans hr35_19
  have h36_29 : s36.getReg .x29 = BitVec.ofNat 64 heap := (hr36 .x29 (by decide)).trans h35_29
  have h36_30 : s36.getReg .x30 = s0.getReg .x30 := (hr36 .x30 (by decide)).trans h35_30
  have hm32_36 : s36.mem = s32.mem := hm35.trans (hm34.trans (hm33.trans hm32))
  have hreal36 := hreal32.of_mem_eq hm32_36
  have hnat3 : HasNativeBase cells3 sState := hnat2.of_nonWideEq BaseNonWideEq.update_wide
  have hnat4 : HasNativeBase cells4 sState := hnat3.of_nonWideEq BaseNonWideEq.update_wide
  have hnat5 : HasNativeBase cells5 sState := hnat4.of_nonWideEq BaseNonWideEq.update_bkz
  let m4 := Digit32Cell.usedLength s36 ((AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap)
  let n4 := Digit32Cell.usedLength s36 ((AnyCell.base ⟨.determinant, pos + u + 1⟩).pointer cfg heap)
  have hm4_le : m4 ≤ 2 := (hreal36.cellValid (.bkz ⟨.bkzSmall, 0⟩) hSm0_p (Or.inr rfl)).1.fits
  have hn4_le : n4 ≤ L := by
    apply hreal36.usedLength_le hD_p trivial hL_pos
    rw [hnat5.det_eq (pos + u + 1) (by have := ctx.stopLe; omega)]; exact hD_lt_nat
  obtain ⟨s37, ms4, mc4, hmul, hms4_le, hmc4_le⟩ := call_mul_live (cfg := cfg) (regions := regions) (caller := 4218) (by omega)
    p29.head s36 hpc36 hreal36 ctx.acc (.bkz ⟨.bkzSmall, 0⟩) (.base ⟨.determinant, pos + u + 1⟩) (.base ⟨.wide, 0⟩)
    hSm0_p (Or.inr rfl) hD_p trivial hW0_p (by intro h; cases h) (by intro h; cases h) h36_18 h36_19 hr36_20 m4 n4 rfl rfl (by change m4 + n4 ≤ 26584; omega)
  have h37_29 : s37.getReg .x29 = BitVec.ofNat 64 heap := (hmul.registers .x29 (Or.inl rfl)).trans h36_29
  have h37_30 : s37.getReg .x30 = s0.getReg .x30 := (hmul.registers .x30 (Or.inr rfl)).trans h36_30
  let cells6 := updateMap cells5 (.base ⟨.wide, 0⟩) (D * z0_rv D C)
  have hreal37 : RealizesLive cfg s37 heap live1 cells6 words2 := by
    have heq : cells5 (.bkz ⟨.bkzSmall, 0⟩) * cells5 (.base ⟨.determinant, pos + u + 1⟩) = D * z0_rv D C := by
      rw [hnat5.det_eq (pos + u + 1) (by have := ctx.stopLe; omega)]
      simp only [cells5, updateMap, ↓reduceIte]; unfold D blockD1; ring
    simpa only [cells6, heq, addLive] using hmul.realizes
  have hcf_5_37 : ControlFrame s5 s37 heap := (hcf_5_32.trans (CellControl64.of_memory hm32_36)).trans hmul.controls
  obtain ⟨s38, hc37, hpc38, hm37, hr38_18, hr38⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4219) (by omega)
    .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) p30 s37 hmul.pc h37_29
  have h38_29 : s38.getReg .x29 = BitVec.ofNat 64 heap := (hr38 .x29 (by decide)).trans h37_29
  have h38_30 : s38.getReg .x30 = s0.getReg .x30 := (hr38 .x30 (by decide)).trans h37_30
  obtain ⟨s39, hc38, hpc39, hm38, hr39_21, hr39⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4225) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p31.head s38 hpc38 h38_29 ctx.acc
  have h39_21 : s39.getReg .x21 = BitVec.ofNat 64 u :=
    hr39_21.trans ((congrFun hm37 _).trans ((hcf_5_37 SLOT_U (by unfold SLOT_U; omega)).trans ((hsl_05 SLOT_U (by unfold SLOT_U; omega)).trans hU)))
  have h39_18 : s39.getReg .x18 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr39 .x18 (by decide)).trans hr38_18
  have h39_29 : s39.getReg .x29 = BitVec.ofNat 64 heap := (hr39 .x29 (by decide)).trans h38_29
  have h39_30 : s39.getReg .x30 = s0.getReg .x30 := (hr39 .x30 (by decide)).trans h38_30
  obtain ⟨s40, hc39, hpc40, hm39, hr40_19, hr40⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4226) (by omega)
    .x19 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg)
    (bkzRegion_base_add_16_lt cfg hβ128 .bkzC) (bkzCellKind_stride_lt cfg hβ128 .bkzC) p32 s39 hpc39 h39_29 h39_21
  have h40_18 : s40.getReg .x18 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr40 .x18 (by decide) (by decide)).trans h39_18
  have h40_29 : s40.getReg .x29 = BitVec.ofNat 64 heap := (hr40 .x29 (by decide) (by decide)).trans h39_29
  have h40_30 : s40.getReg .x30 = s0.getReg .x30 := (hr40 .x30 (by decide) (by decide)).trans h39_30
  obtain ⟨s41, hc40, hpc41, hm40, hr41_20, hr41⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4239) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (baseCell_const_lt ⟨.wide, 1⟩ (by change 1 < 4; omega)) p33 s40 hpc40 h40_29
  have h41_18 : s41.getReg .x18 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr41 .x18 (by decide)).trans h40_18
  have h41_19 : s41.getReg .x19 = (AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap := (hr41 .x19 (by decide)).trans hr40_19
  have h41_29 : s41.getReg .x29 = BitVec.ofNat 64 heap := (hr41 .x29 (by decide)).trans h40_29
  have h41_30 : s41.getReg .x30 = s0.getReg .x30 := (hr41 .x30 (by decide)).trans h40_30
  have hm37_41 : s41.mem = s37.mem := hm40.trans (hm39.trans (hm38.trans hm37))
  have hreal41 := hreal37.of_mem_eq hm37_41
  have hc6_Cu : cells6 (.bkz ⟨.bkzC, u⟩) = C := by
    have hne : AnyCell.bkz ⟨.bkzC, u⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; cases h
    simp only [cells6, cells5, cells4, cells3, cells2, cells1, updateMap, reduceCtorEq, hne, ↓reduceIte]; exact hCu
  let m5 := Digit32Cell.usedLength s41 ((AnyCell.base ⟨.wide, 0⟩).pointer cfg heap)
  let n5 := Digit32Cell.usedLength s41 ((AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap)
  have hm5_le : m5 ≤ L + 2 := by
    apply hreal41.usedLength_le hW0_p trivial (by omega)
    simp only [cells6, updateMap, ↓reduceIte, Int.natAbs_mul]
    calc D.natAbs * (z0_rv D C).natAbs < 2 ^ (32 * L) * 2 ^ (32 * 2) := Nat.mul_lt_mul'' hD_lt_nat hz0_nat
      _ = 2 ^ (32 * (L + 2)) := by rw [← Nat.pow_add, show 32 * L + 32 * 2 = 32 * (L + 2) by ring]
  have hn5_le : n5 ≤ L + 2 := hreal41.usedLength_le hCu_p (Or.inl hLiveCu) (by omega) (by rw [hc6_Cu]; exact hC_nat)
  obtain ⟨s42, cA3, hadd3, hcA3⟩ := call_add_sub_live (cfg := cfg) (regions := regions) false (caller := 4245) (by omega)
    p34.head s41 hpc41 hreal41 ctx.acc (.base ⟨.wide, 0⟩) (.bkz ⟨.bkzC, u⟩) (.base ⟨.wide, 1⟩)
    hW0_p trivial hCu_p (Or.inl hLiveCu) hW1_p (by intro h; cases h) (by intro h; cases h) h41_18 h41_19 hr41_20 m5 n5 rfl rfl (by change max m5 n5 + 1 ≤ 26584; omega)
  have h42_29 : s42.getReg .x29 = BitVec.ofNat 64 heap := (hadd3.registers .x29 (Or.inl rfl)).trans h41_29
  have h42_30 : s42.getReg .x30 = s0.getReg .x30 := (hadd3.registers .x30 (Or.inr rfl)).trans h41_30
  let cells7 := updateMap cells6 (.base ⟨.wide, 1⟩) (D * z0_rv D C + C)
  have hreal42 : RealizesLive cfg s42 heap live1 cells7 words2 := by
    have heq : cells6 (.base ⟨.wide, 0⟩) + cells6 (.bkz ⟨.bkzC, u⟩) = D * z0_rv D C + C := by
      rw [hc6_Cu]; simp [cells6, updateMap]
    simpa only [cells7, heq, addLive, Bool.false_eq_true, ↓reduceIte] using hadd3.realizes
  have hcf_5_42 : ControlFrame s5 s42 heap := (hcf_5_37.trans (CellControl64.of_memory hm37_41)).trans hadd3.controls
  -- Stage 7 (`4246..4273`): `isPositiveX20` on `wide[1]`, `bkzStep[u] := s0_rv D C`
  obtain ⟨s43, hc42, hpc43, hm42, hr43_20, hr43⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4246) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (baseCell_const_lt ⟨.wide, 1⟩ (by change 1 < 4; omega)) p35 s42 hadd3.pc h42_29
  have h43_29 : s43.getReg .x29 = BitVec.ofNat 64 heap := (hr43 .x29 (by decide)).trans h42_29
  have h43_30 : s43.getReg .x30 = s0.getReg .x30 := (hr43 .x30 (by decide)).trans h42_30
  obtain ⟨s44, hc43, hpc44, hm43, hr44_2, hr44⟩ := ex_isPos (cfg := cfg) (regions := regions) (start := 4252) (by omega)
    p36 s43 hpc43 (hreal42.of_mem_eq hm42) ctx.acc (.base ⟨.wide, 1⟩) hW1_p trivial hr43_20
  have h44_2 : s44.getReg .x2 = (if 0 < D * z0_rv D C + C then 1 else 0) := by simpa [cells7, updateMap] using hr44_2
  have h44_29 : s44.getReg .x29 = BitVec.ofNat 64 heap := (hr44 .x29 (by decide)).trans h43_29
  have h44_30 : s44.getReg .x30 = s0.getReg .x30 := (hr44 .x30 (by decide)).trans h43_30
  obtain ⟨s45, hc44, hpc45, hm44, hr45_2, hr45⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 4260) (by omega)
    .x2 .x2 .x2 (by decide) p37.head s44 hpc44
  have h45_29 : s45.getReg .x29 = BitVec.ofNat 64 heap := (hr45 .x29 (by decide)).trans h44_29
  have h45_30 : s45.getReg .x30 = s0.getReg .x30 := (hr45 .x30 (by decide)).trans h44_30
  obtain ⟨s46, hc45, hpc46, hm45, hr46_3, hr46⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4261) (by omega)
    .x3 .x0 (by decide) 1 p37.tail.head s45 hpc45
  have h46_3 : s46.getReg .x3 = BitVec.ofNat 64 1 := by rw [hr46_3, getReg_x0]; decide
  have h46_2 : s46.getReg .x2 = s44.getReg .x2 + s44.getReg .x2 := (hr46 .x2 (by decide)).trans hr45_2
  have h46_29 : s46.getReg .x29 = BitVec.ofNat 64 heap := (hr46 .x29 (by decide)).trans h45_29
  have h46_30 : s46.getReg .x30 = s0.getReg .x30 := (hr46 .x30 (by decide)).trans h45_30
  obtain ⟨s47, hc46, hpc47, hm46, hr47_3, hr47⟩ := ex_sub (whole := bkzImage cfg) (regions := regions) (idx := 4262) (by omega)
    .x3 .x3 .x2 (by decide) p37.tail.tail.head s46 hpc46
  have h47_3 : s47.getReg .x3 = BitVec.ofInt 64 (s0_rv D C) := by
    rw [hr47_3, h46_3, h46_2, h44_2]; exact bv_ofInt_s0_from_isPos (0 < D * z0_rv D C + C)
  have h47_29 : s47.getReg .x29 = BitVec.ofNat 64 heap := (hr47 .x29 (by decide)).trans h46_29
  have h47_30 : s47.getReg .x30 = s0.getReg .x30 := (hr47 .x30 (by decide)).trans h46_30
  have hm42_47 : s47.mem = s42.mem := hm46.trans (hm45.trans (hm44.trans (hm43.trans hm42)))
  obtain ⟨s48, hc47, hpc48, hm47, hr48_21, hr48⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4263) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p37.tail.tail.tail.head s47 hpc47 h47_29 ctx.acc
  have h48_21 : s48.getReg .x21 = BitVec.ofNat 64 u :=
    hr48_21.trans ((congrFun hm42_47 _).trans ((hcf_5_42 SLOT_U (by unfold SLOT_U; omega)).trans ((hsl_05 SLOT_U (by unfold SLOT_U; omega)).trans hU)))
  have h48_3 : s48.getReg .x3 = BitVec.ofInt 64 (s0_rv D C) := (hr48 .x3 (by decide)).trans h47_3
  have h48_29 : s48.getReg .x29 = BitVec.ofNat 64 heap := (hr48 .x29 (by decide)).trans h47_29
  have h48_30 : s48.getReg .x30 = s0.getReg .x30 := (hr48 .x30 (by decide)).trans h47_30
  obtain ⟨s49, hc48, hpc49, hm48, hr49_20, hr49⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 4264) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzStep.base cfg) (bkzRegion_base_lt_bare cfg hβ128 .bkzStep) (by have := ctx.sLe; have := ctx.betaLe; omega) p38 s48 hpc48 h48_29 h48_21
  have h49_3 : s49.getReg .x3 = BitVec.ofInt 64 (s0_rv D C) := (hr49 .x3 (by decide) (by decide)).trans h48_3
  have h49_29 : s49.getReg .x29 = BitVec.ofNat 64 heap := (hr49 .x29 (by decide) (by decide)).trans h48_29
  have h49_30 : s49.getReg .x30 = s0.getReg .x30 := (hr49 .x30 (by decide) (by decide)).trans h48_30
  have hm42_49 : s49.mem = s42.mem := hm48.trans (hm47.trans hm42_47)
  obtain ⟨s50, hc49, hpc50, hreal50, hcf50, hr50⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 4272) (by omega)
    .x20 .x3 p39.head s49 hpc49 (hreal42.of_mem_eq hm42_49) ctx.acc ⟨.bkzStep, u⟩ hSt_p hr49_20
  -- Combine CPS traces (leaving exact steps/cycles inferred!)
  have hcps_1 := (((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans (((hc5.trans hc6).trans hc7).trans hadd1.execution))
  have hcps_2 := ((((hc9.trans hc10).trans hc11).trans hc12).trans hsub1.execution).trans
    (((((hc14.trans hc15).trans hc16).trans hc17).trans hadd2.execution).trans
      (((((hc19.trans hc20).trans hc21).trans hc22).trans hfl.execution)))
  have hcps_3 := ((((hc24.trans hc25).trans ((hc26.trans hc27).trans hc28)).trans ((hc29.trans hc30).trans hin.execution)).trans
    (((((hc32.trans hc33).trans hc34).trans hc35).trans hmul.execution).trans
      ((((hc37.trans hc38).trans hc39).trans hc40).trans hadd3.execution))).trans
    ((((((hc42.trans hc43).trans hc44).trans hc45).trans hc46).trans hc47).trans (hc48.trans hc49))
  have hcps_all := (hcps_1.trans hcps_2).trans hcps_3
  have hfl_b : Digit32Floor.budget nf mf + 2 ≤ 30 * (L + 3) * (L + 3) + 125 * (L + 3) + 250 := by
    unfold Digit32Floor.budget
    have hsub_le : nf - mf + 1 ≤ L + 3 := by omega
    have hmul_fl : (nf - mf + 1) * (30 * mf + 87) ≤ (L + 3) * (30 * (L + 3) + 87) :=
      Nat.mul_le_mul hsub_le (by omega)
    have hexp : (L + 3) * (30 * (L + 3) + 87) = 30 * (L + 3) * (L + 3) + 87 * (L + 3) := by ring
    omega
  have hboundS : 260 + cA1 + cS1 + cA2 + fs + cOut + ms4 + cA3 ≤ blk08CyclesBound cfg :=
    blk08_cycle_arith hm1_le hm2_le hn2_le hm3_le hm4_le hn4_le hm5_le hn5_le
      hcA1 hcS1 hcA2 (hfs_le.trans hfl_b) hcOut_le (hms4_le.trans hmc4_le) hcA3
  have hboundC : 260 + cA1 + cS1 + cA2 + fc + cOut + mc4 + cA3 ≤ blk08CyclesBound cfg :=
    blk08_cycle_arith hm1_le hm2_le hn2_le hm3_le hm4_le hn4_le hm5_le hn5_le
      hcA1 hcS1 hcA2 (hfc_le.trans hfl_b) hcOut_le hmc4_le hcA3
  let wordsF := updateMap words2 ⟨.bkzStep, u⟩ (BitVec.ofInt 64 (s0_rv D C))
  have hbnw : BaseNonWideEq cells cells7 :=
    ((((BaseNonWideEq.update_wide.trans BaseNonWideEq.update_wide).trans BaseNonWideEq.update_wide).trans
      BaseNonWideEq.update_wide).trans BaseNonWideEq.update_bkz).trans
      (BaseNonWideEq.update_wide.trans BaseNonWideEq.update_wide)
  refine ⟨s50, _, _, live1, cells7, wordsF, hcps_all, by omega, by omega, hpc50,
    by simpa only [wordsF, h49_3] using hreal50, fun _ h => Or.inl h, hbnw,
    by simp only [cells7, updateMap, ↓reduceIte]; rfl,
    fun bc hne => by
      have h : AnyCell.bkz bc ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := fun heq => hne (AnyCell.bkz.inj heq)
      simp only [cells7, cells6, cells5, cells4, cells3, cells2, cells1, updateMap, reduceCtorEq, h, ↓reduceIte],
    by
      have hne : (⟨.bkzZ, u⟩ : BkzWord) ≠ ⟨.bkzStep, u⟩ := by intro h; cases h
      simp only [wordsF, words2, updateMap, hne, ↓reduceIte]; rfl,
    by simp only [wordsF, updateMap, ↓reduceIte]; rfl,
    fun bw h1 h2 h3 => by
      have h4 : bw ≠ ⟨.bkzScalarTmp, 0⟩ := fun heq => h3 (by rw [heq])
      simp only [wordsF, words2, words1, updateMap, h1, h2, h4, ↓reduceIte],
    hsl_05.trans (SlotsBelowEq.of_controlFrame (by omega) ((hcf_5_42.trans (CellControl64.of_memory hm42_49)).trans hcf50)),
    ((hr50 .x29).trans h49_29).trans h29.symm, (hr50 .x30).trans h49_30⟩

/-! ### Block 9: `blk09_enumTestN` (`4273..4403`) -/

def blk09CyclesBound (cfg : BkzConfig) : Nat :=
  let L := detLimbBound cfg
  let M := (cfg.beta + 1) * L + 8
  14 * (2 * L + 4) * M + 14 * (L + 2) * (L + 2) + 150 * M + 500

private theorem blk09_cycle_arith {L beta s m1 m2 n2 m3 n3 m4 n4 mc1 mc2 cAdd cSub : Nat}
    (hsβ : s ≤ beta)
    (hm1 : m1 ≤ L + 2) (hm2 : m2 ≤ (s - 1) * L) (hn2 : n2 ≤ 2 * L + 4)
    (hm3 : m3 ≤ (s + 1) * L) (hn3 : n3 ≤ (s + 1) * L + 4)
    (hm4 : m4 ≤ (s + 1) * L) (hn4 : n4 ≤ (s + 1) * L + 5)
    (hmc1 : mc1 ≤ 14 * m1 * m1 + 21 * m1 + 11 * m1 + 18)
    (hmc2 : mc2 ≤ 14 * m2 * n2 + 21 * m2 + 11 * n2 + 18)
    (hcAdd : cAdd ≤ 26 * max m3 n3 + 82)
    (hcSub : cSub ≤ 26 * max m4 n4 + 82) :
    let M := (beta + 1) * L + 8
    180 + mc1 + mc2 + cAdd + cSub + 6 * ((s + 1) * L) ≤
      14 * (2 * L + 4) * M + 14 * (L + 2) * (L + 2) + 150 * M + 500 := by
  intro M
  have hs1L : (s + 1) * L ≤ (beta + 1) * L := Nat.mul_le_mul_right L (by omega)
  have hsm1L : (s - 1) * L ≤ M := by
    have : (s - 1) * L ≤ (beta + 1) * L := Nat.mul_le_mul_right L (by omega); omega
  have hL_le_M : L + 2 ≤ M := by
    have : 1 * L ≤ (beta + 1) * L := Nat.mul_le_mul_right L (by omega); omega
  have hm1_sq : 14 * m1 * m1 ≤ 14 * (L + 2) * (L + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 14 hm1) hm1
  have hm2_prod : 14 * m2 * n2 ≤ 14 * (2 * L + 4) * M := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 14 (le_trans hm2 hsm1L)) hn2
    have hcomm : 14 * M * (2 * L + 4) = 14 * (2 * L + 4) * M := by ring
    omega
  omega

theorem blk09_enumTestN_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (hus : u < stop - pos)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (Nval pPrev bud : Int)
    (hN_nat : Nval.natAbs < 2 ^ (32 * (detLimbBound cfg + 2)))
    (hpPrev_nn : 0 ≤ pPrev)
    (hpPrev_lt : pPrev < (2 : Int) ^ (32 * ((stop - pos + 1) * detLimbBound cfg)))
    (hbud_nn : 0 ≤ bud)
    (hbud_lt : bud < (2 : Int) ^ (32 * ((stop - pos + 1) * detLimbBound cfg)))
    (hLiveWu : live ⟨.bkzW, u⟩)
    (hLiveP : live ⟨.bkzPartial, u + 1⟩)
    (hLiveBud : live ⟨.bkzBudget, 0⟩)
    (hW1 : cells (.base ⟨.wide, 1⟩) = Nval)
    (hWu : cells (.bkz ⟨.bkzW, u⟩) = rvWeight sState pos stop ctx.stopLe ⟨u, hus⟩)
    (hP : cells (.bkz ⟨.bkzPartial, u + 1⟩) = pPrev)
    (hBud : cells (.bkz ⟨.bkzBudget, 0⟩) = bud)
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_TEST_N)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hU : s0.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u)
    (hreal : RealizesLive cfg s0 heap live cells words) :
    let newP := pPrev + rvWeight sState pos stop ctx.stopLe ⟨u, hus⟩ * Nval ^ 2
    ∃ t bs bc live' cells',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ blk09CyclesBound cfg ∧ bc ≤ blk09CyclesBound cfg ∧
      RealizesLive cfg t heap live' cells' words ∧
      (∀ bc : BkzCell, live bc → live' bc) ∧
      BaseNonWideEq cells cells' ∧
      SlotsBelowEq heap 54 s0 t ∧
      t.getMem (slotAddress heap SLOT_TOP_NZ) = s0.getMem (slotAddress heap SLOT_TOP_NZ) ∧
      t.getReg .x29 = s0.getReg .x29 ∧
      t.getReg .x30 = s0.getReg .x30 ∧
      if bud < newP then
        t.pc = pcAt IDX_ENUM_PRUNE ∧
        t.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u ∧
        (∀ bc : BkzCell, cells' (.bkz bc) = cells (.bkz bc))
      else if u = 0 then
        t.pc = pcAt IDX_ENUM_NEW_BEST ∧
        t.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 0 ∧
        cells' (.base ⟨.wide, 2⟩) = newP ∧
        (∀ bc : BkzCell, cells' (.bkz bc) = cells (.bkz bc))
      else
        t.pc = pcAt IDX_ENUM_ENTER ∧
        t.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 (u - 1) ∧
        live' ⟨.bkzPartial, u⟩ ∧
        cells' (.bkz ⟨.bkzPartial, u⟩) = newP ∧
        (∀ bc : BkzCell, bc ≠ ⟨.bkzPartial, u⟩ → cells' (.bkz bc) = cells (.bkz bc)) := by
  have hslices := (bkzBlockSlices cfg).b09
  unfold blk09_enumTestN at hslices
  have hβ128 := ctx.beta_le_128
  have hm128 := ctx.maxDim_le_128
  have hβ36 := ctx.betaLe
  have hs_ge2 := ctx.s_ge_two
  have hL_pos := detLimbBound_pos cfg
  have hL_le := detLimbBound_le_413 hm128
  have hcapP := capP_ge hm128 hβ36
  let s := stop - pos
  let L := detLimbBound cfg
  let W := rvWeight sState pos stop ctx.stopLe ⟨u, hus⟩
  let newP := pPrev + W * Nval ^ 2
  have hWb := rvWeight_bounds ctx.kLe ctx.posLt ctx.stopLe ctx.boundary ⟨u, hus⟩
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 4279) (by unfold IDX_ENUM_TEST_N; rw [len_loadCellPtrConst])
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 4280) rfl
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 4286) (by rw [len_loadCellPtrConst])
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 4288) rfl
  have ⟨p4, hslices⟩ := hslices.seq_cons_eq (next := 4301) (by rw [len_loadCellPtrReg])
  have ⟨p5, hslices⟩ := hslices.seq_cons_eq (next := 4307) (by rw [len_loadCellPtrConst])
  have ⟨p6, hslices⟩ := hslices.seq_cons_eq (next := 4313) (by rw [len_loadCellPtrConst])
  have ⟨p7, hslices⟩ := hslices.seq_cons_eq (next := 4316) rfl
  have ⟨p8, hslices⟩ := hslices.seq_cons_eq (next := 4329) (by rw [len_loadCellPtrReg])
  have ⟨p9, hslices⟩ := hslices.seq_cons_eq (next := 4335) (by rw [len_loadCellPtrConst])
  have ⟨p10, hslices⟩ := hslices.seq_cons_eq (next := 4341) (by rw [len_loadCellPtrConst])
  have ⟨p11, hslices⟩ := hslices.seq_cons_eq (next := 4342) rfl
  have ⟨p12, hslices⟩ := hslices.seq_cons_eq (next := 4348) (by rw [len_loadCellPtrConst])
  have ⟨p13, hslices⟩ := hslices.seq_cons_eq (next := 4354) (by rw [len_loadCellPtrConst])
  have ⟨p14, hslices⟩ := hslices.seq_cons_eq (next := 4360) (by rw [len_loadCellPtrConst])
  have ⟨p15, hslices⟩ := hslices.seq_cons_eq (next := 4361) rfl
  have ⟨p16, hslices⟩ := hslices.seq_cons_eq (next := 4367) (by rw [len_loadCellPtrConst])
  have ⟨p17, hslices⟩ := hslices.seq_cons_eq (next := 4374) (by rw [len_isNegativeX20])
  have ⟨p18, hslices⟩ := hslices.seq_cons_eq (next := 4376) (by rw [len_gateEq])
  have ⟨p19, hslices⟩ := hslices.seq_cons_eq (next := 4377) rfl
  have ⟨p20, hslices⟩ := hslices.seq_cons_eq (next := 4379) (by rw [len_gateNe])
  have ⟨p21, hslices⟩ := hslices.seq_cons_eq (next := 4385) (by rw [len_loadCellPtrConst])
  have ⟨p22, hslices⟩ := hslices.seq_cons_eq (next := 4398) (by rw [len_loadCellPtrReg])
  have ⟨p23, _⟩ := hslices.seq_cons_eq (next := 4403) rfl
  have hW0_p : (AnyCell.base ⟨.wide, 0⟩).placed cfg := by change 0 < 4; omega
  have hW1_p : (AnyCell.base ⟨.wide, 1⟩).placed cfg := by change 1 < 4; omega
  have hW2_p : (AnyCell.base ⟨.wide, 2⟩).placed cfg := by change 2 < 4; omega
  have hW3_p : (AnyCell.base ⟨.wide, 3⟩).placed cfg := by change 3 < 4; omega
  have hWu_p : (AnyCell.bkz ⟨.bkzW, u⟩).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  have hPu1_p : (AnyCell.bkz ⟨.bkzPartial, u + 1⟩).placed cfg := by change u + 1 < cfg.beta + 1; have := ctx.sLe; omega
  have hPu_p : (AnyCell.bkz ⟨.bkzPartial, u⟩).placed cfg := by change u < cfg.beta + 1; have := ctx.sLe; omega
  have hBud_p : (AnyCell.bkz ⟨.bkzBudget, 0⟩).placed cfg := by change 0 < 1; omega
  -- Stage 1 (`4273..4287`): `wide[2] := wide[1] * wide[1] = Nval^2`
  obtain ⟨s1, hc0, hpc1, hm0, hr1_18, hr1⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4273) (by omega)
    .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (baseCell_const_lt ⟨.wide, 1⟩ (by change 1 < 4; omega)) p0 s0 hpc h29
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = s0.getReg .x30 := hr1 .x30 (by decide)
  obtain ⟨s2, hc1, hpc2, hm1, hr2_19, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4279) (by omega)
    .x19 .x18 (by decide) 0 p1.head s1 hpc1
  have h2_19 : s2.getReg .x19 = (AnyCell.base ⟨.wide, 1⟩).pointer cfg heap := by rw [hr2_19, hr1_18]; change _ + 0#64 = _; exact BitVec.add_zero _
  have h2_18 : s2.getReg .x18 = (AnyCell.base ⟨.wide, 1⟩).pointer cfg heap := (hr2 .x18 (by decide)).trans hr1_18
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr2 .x30 (by decide)).trans h1_30
  obtain ⟨s3, hc2, hpc3, hm2, hr3_20, hr3⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4280) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (baseCell_const_lt ⟨.wide, 2⟩ (by change 2 < 4; omega)) p2 s2 hpc2 h2_29
  have h3_18 : s3.getReg .x18 = (AnyCell.base ⟨.wide, 1⟩).pointer cfg heap := (hr3 .x18 (by decide)).trans h2_18
  have h3_19 : s3.getReg .x19 = (AnyCell.base ⟨.wide, 1⟩).pointer cfg heap := (hr3 .x19 (by decide)).trans h2_19
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29 (by decide)).trans h2_29
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr3 .x30 (by decide)).trans h2_30
  have hm03 : s3.mem = s0.mem := hm2.trans (hm1.trans hm0)
  have hreal3 := hreal.of_mem_eq hm03
  let m1 := Digit32Cell.usedLength s3 ((AnyCell.base ⟨.wide, 1⟩).pointer cfg heap)
  have hm1_le : m1 ≤ L + 2 := hreal3.usedLength_le hW1_p trivial (by omega) (by rw [hW1]; exact hN_nat)
  obtain ⟨s4, ms1, mc1, hmul1, hms1, hmc1⟩ := call_mul_live (cfg := cfg) (regions := regions) (caller := 4286) (by omega)
    p3.head s3 hpc3 hreal3 ctx.acc (.base ⟨.wide, 1⟩) (.base ⟨.wide, 1⟩) (.base ⟨.wide, 2⟩)
    hW1_p trivial hW1_p trivial hW2_p (by decide) (by decide) h3_18 h3_19 hr3_20 m1 m1 rfl rfl (by change m1 + m1 ≤ 26584; omega)
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hmul1.registers .x29 (Or.inl rfl)).trans h3_29
  have h4_30 : s4.getReg .x30 = s0.getReg .x30 := (hmul1.registers .x30 (Or.inr rfl)).trans h3_30
  let cells1 := updateMap cells (.base ⟨.wide, 2⟩) (Nval ^ 2)
  have hreal4 : RealizesLive cfg s4 heap live cells1 words := by
    have heq : cells (.base ⟨.wide, 1⟩) * cells (.base ⟨.wide, 1⟩) = Nval ^ 2 := by rw [hW1, pow_two]
    simpa only [cells1, heq, addLive] using hmul1.realizes
  have hcf_04 : ControlFrame s0 s4 heap := (CellControl64.of_memory hm03).trans hmul1.controls
  -- Stage 2 (`4287..4314`): `wide[0] := bkzW[u] * wide[2] = W * Nval^2`
  obtain ⟨s5, hc4, hpc5, hm4, hr5_21, hr5⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4287) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p3.tail.head s4 hmul1.pc h4_29 ctx.acc
  have h5_21 : s5.getReg .x21 = BitVec.ofNat 64 u := hr5_21.trans ((hcf_04 SLOT_U (by unfold SLOT_U; omega)).trans hU)
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29 (by decide)).trans h4_29
  have h5_30 : s5.getReg .x30 = s0.getReg .x30 := (hr5 .x30 (by decide)).trans h4_30
  obtain ⟨s6, hc5, hpc6, hm5, hr6_18, hr6⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4288) (by omega)
    .x18 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (BkzCellKind.bkzW.base cfg) (BkzCellKind.bkzW.stride cfg)
    (bkzRegion_base_add_16_lt cfg hβ128 .bkzW) (bkzCellKind_stride_lt cfg hβ128 .bkzW) p4 s5 hpc5 h5_29 h5_21
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29 (by decide) (by decide)).trans h5_29
  have h6_30 : s6.getReg .x30 = s0.getReg .x30 := (hr6 .x30 (by decide) (by decide)).trans h5_30
  obtain ⟨s7, hc6, hpc7, hm6, hr7_19, hr7⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4301) (by omega)
    .x19 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (baseCell_const_lt ⟨.wide, 2⟩ (by change 2 < 4; omega)) p5 s6 hpc6 h6_29
  have h7_18 : s7.getReg .x18 = (AnyCell.bkz ⟨.bkzW, u⟩).pointer cfg heap := (hr7 .x18 (by decide)).trans hr6_18
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29 (by decide)).trans h6_29
  have h7_30 : s7.getReg .x30 = s0.getReg .x30 := (hr7 .x30 (by decide)).trans h6_30
  obtain ⟨s8, hc7, hpc8, hm7, hr8_20, hr8⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4307) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) p6 s7 hpc7 h7_29
  have h8_18 : s8.getReg .x18 = (AnyCell.bkz ⟨.bkzW, u⟩).pointer cfg heap := (hr8 .x18 (by decide)).trans h7_18
  have h8_19 : s8.getReg .x19 = (AnyCell.base ⟨.wide, 2⟩).pointer cfg heap := (hr8 .x19 (by decide)).trans hr7_19
  have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29 (by decide)).trans h7_29
  have h8_30 : s8.getReg .x30 = s0.getReg .x30 := (hr8 .x30 (by decide)).trans h7_30
  have hm48 : s8.mem = s4.mem := hm7.trans (hm6.trans (hm5.trans hm4))
  have hreal8 := hreal4.of_mem_eq hm48
  let m2 := Digit32Cell.usedLength s8 ((AnyCell.bkz ⟨.bkzW, u⟩).pointer cfg heap)
  let n2 := Digit32Cell.usedLength s8 ((AnyCell.base ⟨.wide, 2⟩).pointer cfg heap)
  have hm2_le : m2 ≤ (s - 1) * L := by
    apply hreal8.usedLength_le hWu_p hLiveWu (Nat.mul_pos (by omega) hL_pos)
    simp only [cells1, updateMap, reduceCtorEq, ↓reduceIte]; rw [hWu]
    exact natAbs_lt_two_pow_of_pos_lt hWb.1 hWb.2
  have hn2_le : n2 ≤ 2 * L + 4 := by
    apply hreal8.usedLength_le hW2_p trivial (by omega)
    simp only [cells1, updateMap, ↓reduceIte, pow_two, Int.natAbs_mul]
    have hN_nat' : Nval.natAbs < 2 ^ (32 * (L + 2)) := hN_nat
    calc Nval.natAbs * Nval.natAbs < 2 ^ (32 * (L + 2)) * 2 ^ (32 * (L + 2)) := Nat.mul_lt_mul'' hN_nat' hN_nat'
      _ = 2 ^ (32 * (2 * L + 4)) := by rw [← Nat.pow_add]; congr 1; ring
  have hfits2 : m2 + n2 ≤ (AnyCell.base ⟨.wide, 0⟩).capacity cfg := by
    change m2 + n2 ≤ 26584
    have : (s - 1) * L ≤ 35 * 413 := Nat.mul_le_mul (by have := ctx.sLe; omega) hL_le
    omega
  obtain ⟨s9, ms2, mc2, hmul2, hms2, hmc2⟩ := call_mul_live (cfg := cfg) (regions := regions) (caller := 4313) (by omega)
    p7.head s8 hpc8 hreal8 ctx.acc (.bkz ⟨.bkzW, u⟩) (.base ⟨.wide, 2⟩) (.base ⟨.wide, 0⟩)
    hWu_p hLiveWu hW2_p trivial hW0_p (by intro h; cases h) (by intro h; cases h) h8_18 h8_19 hr8_20 m2 n2 rfl rfl hfits2
  have h9_29 : s9.getReg .x29 = BitVec.ofNat 64 heap := (hmul2.registers .x29 (Or.inl rfl)).trans h8_29
  have h9_30 : s9.getReg .x30 = s0.getReg .x30 := (hmul2.registers .x30 (Or.inr rfl)).trans h8_30
  let cells2 := updateMap cells1 (.base ⟨.wide, 0⟩) (W * Nval ^ 2)
  have hreal9 : RealizesLive cfg s9 heap live cells2 words := by
    have heq : cells1 (.bkz ⟨.bkzW, u⟩) * cells1 (.base ⟨.wide, 2⟩) = W * Nval ^ 2 := by
      simp only [cells1, updateMap, reduceCtorEq, ↓reduceIte]; rw [hWu]
    simpa only [cells2, heq, addLive] using hmul2.realizes
  have hcf_09 : ControlFrame s0 s9 heap := (hcf_04.trans (CellControl64.of_memory hm48)).trans hmul2.controls
  -- Stage 3 (`4314..4342`): `wide[2] := bkzPartial[u + 1] + wide[0] = newP`
  obtain ⟨s10, hc9, hpc10, hm9, hr10_21, hr10⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4314) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p7.tail.head s9 hmul2.pc h9_29 ctx.acc
  have h10_21 : s10.getReg .x21 = BitVec.ofNat 64 u := hr10_21.trans ((hcf_09 SLOT_U (by unfold SLOT_U; omega)).trans hU)
  have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 heap := (hr10 .x29 (by decide)).trans h9_29
  have h10_30 : s10.getReg .x30 = s0.getReg .x30 := (hr10 .x30 (by decide)).trans h9_30
  obtain ⟨s11, hc10, hpc11, hm10, hr11_21, hr11⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4315) (by omega)
    .x21 .x21 (by decide) 1 p7.tail.tail.head s10 hpc10
  have h11_21 : s11.getReg .x21 = BitVec.ofNat 64 (u + 1) := by rw [hr11_21, h10_21]; exact bv_add_one
  have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 heap := (hr11 .x29 (by decide)).trans h10_29
  have h11_30 : s11.getReg .x30 = s0.getReg .x30 := (hr11 .x30 (by decide)).trans h10_30
  obtain ⟨s12, hc11, hpc12, hm11, hr12_18, hr12⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4316) (by omega)
    .x18 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg)
    (bkzRegion_base_add_16_lt cfg hβ128 .bkzPartial) (bkzCellKind_stride_lt cfg hβ128 .bkzPartial) p8 s11 hpc11 h11_29 h11_21
  have h12_29 : s12.getReg .x29 = BitVec.ofNat 64 heap := (hr12 .x29 (by decide) (by decide)).trans h11_29
  have h12_30 : s12.getReg .x30 = s0.getReg .x30 := (hr12 .x30 (by decide) (by decide)).trans h11_30
  obtain ⟨s13, hc12, hpc13, hm12, hr13_19, hr13⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4329) (by omega)
    .x19 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) p9 s12 hpc12 h12_29
  have h13_18 : s13.getReg .x18 = (AnyCell.bkz ⟨.bkzPartial, u + 1⟩).pointer cfg heap := (hr13 .x18 (by decide)).trans hr12_18
  have h13_29 : s13.getReg .x29 = BitVec.ofNat 64 heap := (hr13 .x29 (by decide)).trans h12_29
  have h13_30 : s13.getReg .x30 = s0.getReg .x30 := (hr13 .x30 (by decide)).trans h12_30
  obtain ⟨s14, hc13, hpc14, hm13, hr14_20, hr14⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4335) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (baseCell_const_lt ⟨.wide, 2⟩ (by change 2 < 4; omega)) p10 s13 hpc13 h13_29
  have h14_18 : s14.getReg .x18 = (AnyCell.bkz ⟨.bkzPartial, u + 1⟩).pointer cfg heap := (hr14 .x18 (by decide)).trans h13_18
  have h14_19 : s14.getReg .x19 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr14 .x19 (by decide)).trans hr13_19
  have h14_29 : s14.getReg .x29 = BitVec.ofNat 64 heap := (hr14 .x29 (by decide)).trans h13_29
  have h14_30 : s14.getReg .x30 = s0.getReg .x30 := (hr14 .x30 (by decide)).trans h13_30
  have hm9_14 : s14.mem = s9.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans hm9)))
  have hreal14 := hreal9.of_mem_eq hm9_14
  let m3 := Digit32Cell.usedLength s14 ((AnyCell.bkz ⟨.bkzPartial, u + 1⟩).pointer cfg heap)
  let n3 := Digit32Cell.usedLength s14 ((AnyCell.base ⟨.wide, 0⟩).pointer cfg heap)
  have hm3_le : m3 ≤ (s + 1) * L := by
    apply hreal14.usedLength_le hPu1_p hLiveP (Nat.mul_pos (by omega) hL_pos)
    simp only [cells2, cells1, updateMap, reduceCtorEq, ↓reduceIte]; rw [hP]
    exact natAbs_lt_two_pow_of_nonneg_lt hpPrev_nn hpPrev_lt
  have hWN_nat : (W * Nval ^ 2).natAbs < 2 ^ (32 * ((s + 1) * L + 4)) := by
    rw [Int.natAbs_mul, Int.natAbs_pow, pow_two]
    have h1 := natAbs_lt_two_pow_of_pos_lt hWb.1 hWb.2
    have h2 : Nval.natAbs * Nval.natAbs < 2 ^ (32 * (2 * L + 4)) := by
      calc Nval.natAbs * Nval.natAbs < 2 ^ (32 * (L + 2)) * 2 ^ (32 * (L + 2)) := Nat.mul_lt_mul'' hN_nat hN_nat
        _ = 2 ^ (32 * (2 * L + 4)) := by rw [← Nat.pow_add]; congr 1; ring
    calc W.natAbs * (Nval.natAbs * Nval.natAbs) < 2 ^ (32 * ((s - 1) * L)) * 2 ^ (32 * (2 * L + 4)) := Nat.mul_lt_mul'' h1 h2
      _ = 2 ^ (32 * ((s + 1) * L + 4)) := by
          rw [← Nat.pow_add]; congr 1
          have hs1 : (s - 1) + 2 = s + 1 := by omega
          calc 32 * ((s - 1) * L) + 32 * (2 * L + 4) = 32 * (((s - 1) + 2) * L + 4) := by ring
            _ = 32 * ((s + 1) * L + 4) := by rw [hs1]
  have hn3_le : n3 ≤ (s + 1) * L + 4 := by
    apply hreal14.usedLength_le hW0_p trivial (by omega); simp only [cells2, updateMap, ↓reduceIte]; exact hWN_nat
  have hfits3 : max m3 n3 + 1 ≤ (AnyCell.base ⟨.wide, 2⟩).capacity cfg := by
    change max m3 n3 + 1 ≤ 26584
    have : (s + 1) * L ≤ 37 * 413 := Nat.mul_le_mul (by have := ctx.sLe; omega) hL_le
    omega
  obtain ⟨s15, cAdd, hadd, hcAdd⟩ := call_add_sub_live (cfg := cfg) (regions := regions) false (caller := 4341) (by omega)
    p11.head s14 hpc14 hreal14 ctx.acc (.bkz ⟨.bkzPartial, u + 1⟩) (.base ⟨.wide, 0⟩) (.base ⟨.wide, 2⟩)
    hPu1_p hLiveP hW0_p trivial hW2_p (by intro h; cases h) (by intro h; cases h) h14_18 h14_19 hr14_20 m3 n3 rfl rfl hfits3
  have h15_29 : s15.getReg .x29 = BitVec.ofNat 64 heap := (hadd.registers .x29 (Or.inl rfl)).trans h14_29
  have h15_30 : s15.getReg .x30 = s0.getReg .x30 := (hadd.registers .x30 (Or.inr rfl)).trans h14_30
  let cells3 := updateMap cells2 (.base ⟨.wide, 2⟩) newP
  have hreal15 : RealizesLive cfg s15 heap live cells3 words := by
    have heq : cells2 (.bkz ⟨.bkzPartial, u + 1⟩) + cells2 (.base ⟨.wide, 0⟩) = newP := by
      simp only [cells2, cells1, updateMap, reduceCtorEq, ↓reduceIte]; rw [hP]
    simpa only [cells3, heq, addLive, Bool.false_eq_true, ↓reduceIte] using hadd.realizes
  have hcf_0_15 : ControlFrame s0 s15 heap := (hcf_09.trans (CellControl64.of_memory hm9_14)).trans hadd.controls
  -- Stage 4 (`4342..4374`): `wide[3] := bkzBudget[0] - wide[2] = bud - newP`, `isNegativeX20`
  obtain ⟨s16, hc15, hpc16, hm15, hr16_18, hr16⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4342) (by omega)
    .x18 (by decide) (by decide) (BkzCellKind.bkzBudget.base cfg) (BkzCellKind.bkzBudget.stride cfg) 0
    (bkzCell_const_lt cfg hβ128 ⟨.bkzBudget, 0⟩ hBud_p) p12 s15 hadd.pc h15_29
  have h16_29 : s16.getReg .x29 = BitVec.ofNat 64 heap := (hr16 .x29 (by decide)).trans h15_29
  have h16_30 : s16.getReg .x30 = s0.getReg .x30 := (hr16 .x30 (by decide)).trans h15_30
  obtain ⟨s17, hc16, hpc17, hm16, hr17_19, hr17⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4348) (by omega)
    .x19 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (baseCell_const_lt ⟨.wide, 2⟩ (by change 2 < 4; omega)) p13 s16 hpc16 h16_29
  have h17_18 : s17.getReg .x18 = (AnyCell.bkz ⟨.bkzBudget, 0⟩).pointer cfg heap := (hr17 .x18 (by decide)).trans hr16_18
  have h17_29 : s17.getReg .x29 = BitVec.ofNat 64 heap := (hr17 .x29 (by decide)).trans h16_29
  have h17_30 : s17.getReg .x30 = s0.getReg .x30 := (hr17 .x30 (by decide)).trans h16_30
  obtain ⟨s18, hc17, hpc18, hm17, hr18_20, hr18⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4354) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 3 (baseCell_const_lt ⟨.wide, 3⟩ (by change 3 < 4; omega)) p14 s17 hpc17 h17_29
  have h18_18 : s18.getReg .x18 = (AnyCell.bkz ⟨.bkzBudget, 0⟩).pointer cfg heap := (hr18 .x18 (by decide)).trans h17_18
  have h18_19 : s18.getReg .x19 = (AnyCell.base ⟨.wide, 2⟩).pointer cfg heap := (hr18 .x19 (by decide)).trans hr17_19
  have h18_29 : s18.getReg .x29 = BitVec.ofNat 64 heap := (hr18 .x29 (by decide)).trans h17_29
  have h18_30 : s18.getReg .x30 = s0.getReg .x30 := (hr18 .x30 (by decide)).trans h17_30
  have hm15_18 : s18.mem = s15.mem := hm17.trans (hm16.trans hm15)
  have hreal18 := hreal15.of_mem_eq hm15_18
  let m4 := Digit32Cell.usedLength s18 ((AnyCell.bkz ⟨.bkzBudget, 0⟩).pointer cfg heap)
  let n4 := Digit32Cell.usedLength s18 ((AnyCell.base ⟨.wide, 2⟩).pointer cfg heap)
  have hm4_le : m4 ≤ (s + 1) * L := by
    apply hreal18.usedLength_le hBud_p hLiveBud (Nat.mul_pos (by omega) hL_pos)
    simp only [cells3, cells2, cells1, updateMap, reduceCtorEq, ↓reduceIte]; rw [hBud]
    exact natAbs_lt_two_pow_of_nonneg_lt hbud_nn hbud_lt
  have hnewP_nat : newP.natAbs < 2 ^ (32 * ((s + 1) * L + 5)) := by
    have h1 := natAbs_lt_two_pow_of_nonneg_lt hpPrev_nn hpPrev_lt
    have h2 : pPrev.natAbs < 2 ^ (32 * ((s + 1) * L + 4)) :=
      lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega : 0 < 2)
        (by change 32 * ((s + 1) * L) ≤ 32 * ((s + 1) * L + 4); omega))
    have h3 : newP.natAbs ≤ pPrev.natAbs + (W * Nval ^ 2).natAbs := Int.natAbs_add_le _ _
    have h4 : 2 * 2 ^ (32 * ((s + 1) * L + 4)) ≤ 2 ^ (32 * ((s + 1) * L + 5)) := by
      have hstep : 2 ^ 1 * 2 ^ (32 * ((s + 1) * L + 4)) ≤ 2 ^ 32 * 2 ^ (32 * ((s + 1) * L + 4)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ 32))
      rw [pow_one, ← Nat.pow_add, show 32 + 32 * ((s + 1) * L + 4) = 32 * ((s + 1) * L + 5) by ring] at hstep
      exact hstep
    omega
  have hn4_le : n4 ≤ (s + 1) * L + 5 := by
    apply hreal18.usedLength_le hW2_p trivial (by omega); simp only [cells3, updateMap, ↓reduceIte]; exact hnewP_nat
  have hfits4 : max m4 n4 + 1 ≤ (AnyCell.base ⟨.wide, 3⟩).capacity cfg := by
    change max m4 n4 + 1 ≤ 26584
    have : (s + 1) * L ≤ 37 * 413 := Nat.mul_le_mul (by have := ctx.sLe; omega) hL_le
    omega
  obtain ⟨s19, cSub, hsub, hcSub⟩ := call_add_sub_live (cfg := cfg) (regions := regions) true (caller := 4360) (by omega)
    p15.head s18 hpc18 hreal18 ctx.acc (.bkz ⟨.bkzBudget, 0⟩) (.base ⟨.wide, 2⟩) (.base ⟨.wide, 3⟩)
    hBud_p hLiveBud hW2_p trivial hW3_p (by intro h; cases h) (by intro h; cases h) h18_18 h18_19 hr18_20 m4 n4 rfl rfl hfits4
  have h19_29 : s19.getReg .x29 = BitVec.ofNat 64 heap := (hsub.registers .x29 (Or.inl rfl)).trans h18_29
  have h19_30 : s19.getReg .x30 = s0.getReg .x30 := (hsub.registers .x30 (Or.inr rfl)).trans h18_30
  let cells4 := updateMap cells3 (.base ⟨.wide, 3⟩) (bud - newP)
  have hreal19 : RealizesLive cfg s19 heap live cells4 words := by
    have heq : cells3 (.bkz ⟨.bkzBudget, 0⟩) - cells3 (.base ⟨.wide, 2⟩) = bud - newP := by
      simp only [cells3, cells2, cells1, updateMap, reduceCtorEq, ↓reduceIte]; rw [hBud]
    simpa only [cells4, heq, addLive, ↓reduceIte] using hsub.realizes
  have hcf_0_19 : ControlFrame s0 s19 heap := (hcf_0_15.trans (CellControl64.of_memory hm15_18)).trans hsub.controls
  obtain ⟨s20, hc19, hpc20, hm19, hr20_20, hr20⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4361) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 3 (baseCell_const_lt ⟨.wide, 3⟩ (by change 3 < 4; omega)) p16 s19 hsub.pc h19_29
  have h20_29 : s20.getReg .x29 = BitVec.ofNat 64 heap := (hr20 .x29 (by decide)).trans h19_29
  have h20_30 : s20.getReg .x30 = s0.getReg .x30 := (hr20 .x30 (by decide)).trans h19_30
  obtain ⟨s21, hc20, hpc21, hm20, hr21_2, hr21⟩ := ex_isNeg (cfg := cfg) (regions := regions) (start := 4367) (by omega)
    p17 s20 hpc20 (hreal19.of_mem_eq hm19) ctx.acc (.base ⟨.wide, 3⟩) hW3_p trivial hr20_20
  have h21_2 : s21.getReg .x2 = (if bud < newP then 1 else 0) := by
    have hlt : (cells4 (.base ⟨.wide, 3⟩) < 0) ↔ bud < newP := by simp [cells4, updateMap]
    simpa only [hlt] using hr21_2
  have h21_29 : s21.getReg .x29 = BitVec.ofNat 64 heap := (hr21 .x29 (by decide)).trans h20_29
  have h21_30 : s21.getReg .x30 = s0.getReg .x30 := (hr21 .x30 (by decide)).trans h20_30
  have hm19_21 : s21.mem = s19.mem := hm20.trans hm19
  obtain ⟨s22, gs1, hc21, hgs1, hpc22, hm21, hr22⟩ := gateEq_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENUM_PRUNE; omega) .x2 .x0 p18 s21 hpc21
  have h22_29 : s22.getReg .x29 = BitVec.ofNat 64 heap := (hr22 .x29).trans h21_29
  have h22_30 : s22.getReg .x30 = s0.getReg .x30 := (hr22 .x30).trans h21_30
  have hm19_22 : s22.mem = s19.mem := hm21.trans hm19_21
  have hcf_0_22 : ControlFrame s0 s22 heap := hcf_0_19.trans (CellControl64.of_memory hm19_22)
  have hcps_pre := ((((((hc0.trans hc1).trans hc2).trans hmul1.execution).trans
    ((((hc4.trans hc5).trans hc6).trans hc7).trans hmul2.execution)).trans
    (((((hc9.trans hc10).trans hc11).trans hc12).trans hc13).trans hadd.execution)).trans
    ((((hc15.trans hc16).trans hc17).trans hsub.execution).trans ((hc19.trans hc20).trans hc21)))
  -- Common cycle arithmetic helper
  have hpre_bound : 180 + mc1 + mc2 + cAdd + cSub + 6 * ((s + 1) * L) ≤ blk09CyclesBound cfg :=
    blk09_cycle_arith ctx.sLe hm1_le hm2_le hn2_le hm3_le hn3_le hm4_le hn4_le hmc1 hmc2 hcAdd hcSub
  have hbnw4 : BaseNonWideEq cells cells4 :=
    ((BaseNonWideEq.update_wide.trans BaseNonWideEq.update_wide).trans BaseNonWideEq.update_wide).trans BaseNonWideEq.update_wide
  have hbkz4 : ∀ bc : BkzCell, cells4 (.bkz bc) = cells (.bkz bc) := by
    intro bc; simp only [cells4, cells3, cells2, cells1, updateMap, reduceCtorEq, ↓reduceIte]
  -- Case split on `bud < newP`
  by_cases hprune : bud < newP
  · have hne0 : s21.getReg .x2 ≠ s21.getReg .x0 := by rw [h21_2, if_pos hprune, getReg_x0]; decide
    simp only [hne0, ↓reduceIte] at hgs1 hpc22; subst hgs1
    refine ⟨s22, _, _, live, cells4, hcps_pre, by omega, by omega,
      hreal19.of_mem_eq hm19_22, fun _ h => h, hbnw4,
      SlotsBelowEq.of_controlFrame (by omega) hcf_0_22, hcf_0_22 SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega),
      h22_29.trans h29.symm, h22_30, ?_⟩
    rw [if_pos hprune]
    exact ⟨hpc22, (hcf_0_22 SLOT_U (by unfold SLOT_U; omega)).trans hU, hbkz4⟩
  · have heq0 : s21.getReg .x2 = s21.getReg .x0 := by rw [h21_2, ite_eq_right hprune, getReg_x0]; rfl
    simp only [heq0, ↓reduceIte] at hgs1 hpc22; subst hgs1
    -- Load `SLOT_U` and test `u = 0`
    obtain ⟨s23, hc22, hpc23, hm22, hr23_21, hr23⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4376) (by omega)
      .x21 (by decide) (by unfold SLOT_U; omega) p19.head s22 hpc22 h22_29 ctx.acc
    have h23_21 : s23.getReg .x21 = BitVec.ofNat 64 u := hr23_21.trans ((hcf_0_22 SLOT_U (by unfold SLOT_U; omega)).trans hU)
    have h23_29 : s23.getReg .x29 = BitVec.ofNat 64 heap := (hr23 .x29 (by decide)).trans h22_29
    have h23_30 : s23.getReg .x30 = s0.getReg .x30 := (hr23 .x30 (by decide)).trans h22_30
    obtain ⟨s24, gs2, hc23, hgs2, hpc24, hm23, hr24⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_ENUM_NEW_BEST; omega) .x21 .x0 p20 s23 hpc23
    have h24_29 : s24.getReg .x29 = BitVec.ofNat 64 heap := (hr24 .x29).trans h23_29
    have h24_30 : s24.getReg .x30 = s0.getReg .x30 := (hr24 .x30).trans h23_30
    have hm19_24 : s24.mem = s19.mem := hm23.trans (hm22.trans hm19_22)
    have hcf_0_24 : ControlFrame s0 s24 heap := hcf_0_19.trans (CellControl64.of_memory hm19_24)
    by_cases hu0 : u = 0
    · have hu_eq0 : s23.getReg .x21 = s23.getReg .x0 := by rw [h23_21, hu0, getReg_x0]
      simp only [hu_eq0, ne_eq, not_true_eq_false, ↓reduceIte] at hgs2 hpc24; subst hgs2
      refine ⟨s24, _, _, live, cells4, (hcps_pre.trans hc22).trans hc23, by omega, by omega,
        hreal19.of_mem_eq hm19_24, fun _ h => h, hbnw4,
        SlotsBelowEq.of_controlFrame (by omega) hcf_0_24, hcf_0_24 SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega),
        h24_29.trans h29.symm, h24_30, ?_⟩
      rw [if_neg hprune, if_pos hu0]
      refine ⟨hpc24, (hcf_0_24 SLOT_U (by unfold SLOT_U; omega)).trans (by rw [hU, hu0]), ?_, hbkz4⟩
      have hne : AnyCell.base ⟨.wide, 2⟩ ≠ AnyCell.base ⟨.wide, 3⟩ := by decide
      simp only [cells4, cells3, updateMap, hne, ↓reduceIte]; rfl
    · have hu_ne0 : s23.getReg .x21 ≠ s23.getReg .x0 := by
        rw [h23_21, getReg_x0]; intro h
        have hv := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by have := ctx.sLe; have := ctx.betaLe; omega)] at hv; omega
      simp only [ne_eq, hu_ne0, not_false_eq_true, ↓reduceIte] at hgs2 hpc24; subst hgs2
      have h24_21 : s24.getReg .x21 = BitVec.ofNat 64 u := (hr24 .x21).trans h23_21
      -- Copy `wide[2] → bkzPartial[u]`, `SLOT_U := u - 1`, `JAL IDX_ENUM_ENTER`
      obtain ⟨s25, hc24, hpc25, hm24, hr25_18, hr25⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4379) (by omega)
        .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (baseCell_const_lt ⟨.wide, 2⟩ (by change 2 < 4; omega)) p21 s24 hpc24 h24_29
      have h25_21 : s25.getReg .x21 = BitVec.ofNat 64 u := (hr25 .x21 (by decide)).trans h24_21
      have h25_29 : s25.getReg .x29 = BitVec.ofNat 64 heap := (hr25 .x29 (by decide)).trans h24_29
      have h25_30 : s25.getReg .x30 = s0.getReg .x30 := (hr25 .x30 (by decide)).trans h24_30
      obtain ⟨s26, hc25, hpc26, hm25, hr26_20, hr26⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4385) (by omega)
        .x20 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
        (BkzCellKind.bkzPartial.base cfg) (BkzCellKind.bkzPartial.stride cfg)
        (bkzRegion_base_add_16_lt cfg hβ128 .bkzPartial) (bkzCellKind_stride_lt cfg hβ128 .bkzPartial) p22 s25 hpc25 h25_29 h25_21
      have h26_18 : s26.getReg .x18 = (AnyCell.base ⟨.wide, 2⟩).pointer cfg heap := (hr26 .x18 (by decide) (by decide)).trans hr25_18
      have h26_29 : s26.getReg .x29 = BitVec.ofNat 64 heap := (hr26 .x29 (by decide) (by decide)).trans h25_29
      have h26_30 : s26.getReg .x30 = s0.getReg .x30 := (hr26 .x30 (by decide) (by decide)).trans h25_30
      have hm19_26 : s26.mem = s19.mem := hm25.trans (hm24.trans hm19_24)
      have hreal26 := hreal19.of_mem_eq hm19_26
      have hc4_w2 : cells4 (.base ⟨.wide, 2⟩) = newP := by
        have hne : AnyCell.base ⟨.wide, 2⟩ ≠ AnyCell.base ⟨.wide, 3⟩ := by decide
        simp only [cells4, cells3, updateMap, hne, ↓reduceIte]
      let cLen := Digit32Cell.usedLength s26 ((AnyCell.base ⟨.wide, 2⟩).pointer cfg heap)
      have hcLen_le : cLen ≤ (s + 1) * L := by
        apply hreal26.usedLength_le hW2_p trivial (Nat.mul_pos (by omega) hL_pos)
        rw [hc4_w2]
        have hnewP_nn : 0 ≤ newP := add_nonneg hpPrev_nn (mul_nonneg hWb.1.le (sq_nonneg _))
        exact natAbs_lt_two_pow_of_nonneg_lt hnewP_nn (lt_of_le_of_lt (le_of_not_gt hprune) hbud_lt)
      have hfits_c : cLen ≤ (AnyCell.bkz ⟨.bkzPartial, u⟩).capacity cfg := by
        change cLen ≤ cfg.capP
        have : (s + 1) * L ≤ (cfg.beta + 1) * L := Nat.mul_le_mul_right L (by have := ctx.sLe; omega)
        change (cfg.beta + 1) * L + 24 ≤ cfg.capP at hcapP
        omega
      obtain ⟨s27, hcopy, _⟩ := call_copy_live (cfg := cfg) (regions := regions) (caller := 4398) (by omega)
        p23.head s26 hpc26 hreal26 ctx.acc (.base ⟨.wide, 2⟩) (.bkz ⟨.bkzPartial, u⟩) hW2_p trivial hPu_p (by intro h; cases h) h26_18 hr26_20 cLen rfl hfits_c
      have h27_29 : s27.getReg .x29 = BitVec.ofNat 64 heap := (hcopy.registers .x29 (Or.inl rfl)).trans h26_29
      have h27_30 : s27.getReg .x30 = s0.getReg .x30 := (hcopy.registers .x30 (Or.inr rfl)).trans h26_30
      have hcf_0_27 : ControlFrame s0 s27 heap := (hcf_0_19.trans (CellControl64.of_memory hm19_26)).trans hcopy.controls
      obtain ⟨s28, hc27, hpc28, hm27, hr28_21, hr28⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4399) (by omega)
        .x21 (by decide) (by unfold SLOT_U; omega) p23.tail.head s27 hcopy.pc h27_29 ctx.acc
      have h28_21 : s28.getReg .x21 = BitVec.ofNat 64 u := hr28_21.trans ((hcf_0_27 SLOT_U (by unfold SLOT_U; omega)).trans hU)
      have h28_29 : s28.getReg .x29 = BitVec.ofNat 64 heap := (hr28 .x29 (by decide)).trans h27_29
      have h28_30 : s28.getReg .x30 = s0.getReg .x30 := (hr28 .x30 (by decide)).trans h27_30
      obtain ⟨s29, hc28, hpc29, hm28, hr29_21, hr29⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4400) (by omega)
        .x21 .x21 (by decide) (-1) p23.tail.tail.head s28 hpc28
      have h29_21 : s29.getReg .x21 = BitVec.ofNat 64 (u - 1) := by
        rw [hr29_21, h28_21]; exact bv_sub_one (by omega) (by have := ctx.sLe; have := ctx.betaLe; omega)
      have h29_29 : s29.getReg .x29 = BitVec.ofNat 64 heap := (hr29 .x29 (by decide)).trans h28_29
      have h29_30 : s29.getReg .x30 = s0.getReg .x30 := (hr29 .x30 (by decide)).trans h28_30
      obtain ⟨s30, hc29, hpc30, hreal30, h30_u, h30_slots, hr30⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 4401) (by omega)
        .x21 (by unfold SLOT_U; omega) p23.tail.tail.tail.head s29 hpc29 h29_29 ((hcopy.realizes.of_mem_eq hm27).of_mem_eq hm28) ctx.acc
      obtain ⟨s31, hc30, hpc31, hm30, hr31⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
        (by omega) (by unfold IDX_ENUM_ENTER; omega) p23.tail.tail.tail.tail.head s30 hpc30
      let cells5 := updateMap cells4 (.bkz ⟨.bkzPartial, u⟩) newP
      have hcps_all := (((((hcps_pre.trans hc22).trans hc23).trans ((hc24.trans hc25).trans hcopy.execution)).trans
        ((hc27.trans hc28).trans hc29)).trans hc30)
      refine ⟨s31, _, _, addLive live (.bkz ⟨.bkzPartial, u⟩), cells5, hcps_all, by omega, by omega,
        by simpa only [cells5, hc4_w2] using hreal30.of_mem_eq hm30,
        fun _ h => Or.inl h, hbnw4.trans BaseNonWideEq.update_bkz,
        ((SlotsBelowEq.of_controlFrame (by omega) hcf_0_27).trans
          ((SlotsBelowEq.of_mem_eq hm27).trans (SlotsBelowEq.of_mem_eq hm28))).trans
            ((SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_U; omega) h30_slots).trans (SlotsBelowEq.of_mem_eq hm30)),
        (congrFun hm30 _).trans ((h30_slots SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega) (by unfold SLOT_TOP_NZ SLOT_U; omega)).trans
          ((congrFun (hm28.trans hm27) _).trans (hcf_0_27 SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega)))),
        ((hr31 .x29).trans ((hr30 .x29).trans h29_29)).trans h29.symm,
        (hr31 .x30).trans ((hr30 .x30).trans h29_30), ?_⟩
      rw [if_neg hprune, if_neg hu0]
      refine ⟨hpc31, (congrFun hm30 _).trans (h30_u.trans h29_21), Or.inr rfl,
        by simp only [cells5, updateMap, ↓reduceIte]; rfl,
        fun bc hne => by
          have h : AnyCell.bkz bc ≠ AnyCell.bkz ⟨.bkzPartial, u⟩ := fun heq => hne (AnyCell.bkz.inj heq)
          simp only [cells5, updateMap, h, ↓reduceIte]; exact hbkz4 bc⟩

/-! ### Block 10: `blk10_enumNewBest` (`4403..4454`) -/

def blk10CyclesBound (cfg : BkzConfig) : Nat :=
  let L := detLimbBound cfg
  30 * ((cfg.beta + 1) * L + 2) + 27 * cfg.beta + 120

theorem blk10_enumNewBest_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (newP : Int)
    (hnewP_pos : 0 < newP)
    (hnewP_lt : newP < (2 : Int) ^ (32 * ((stop - pos + 1) * detLimbBound cfg)))
    (hnat : HasNativeBase cells sState)
    (hW2 : cells (.base ⟨.wide, 2⟩) = newP)
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_NEW_BEST)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hreal : RealizesLive cfg s0 heap live cells words) :
    ∃ t bs bc words',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ blk10CyclesBound cfg ∧ bc ≤ blk10CyclesBound cfg ∧
      t.pc = pcAt IDX_ENUM_BACKTRACK ∧
      RealizesLive cfg t heap (addLive live (.bkz ⟨.bkzBudget, 0⟩))
        (updateMap cells (.bkz ⟨.bkzBudget, 0⟩) (newP - 1)) words' ∧
      (∀ v < stop - pos, words' ⟨.bkzBestZ, v⟩ = words ⟨.bkzZ, v⟩) ∧
      (∀ bw : BkzWord, bw.kind ≠ .bkzBestZ → words' bw = words bw) ∧
      t.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 1 ∧
      t.getMem (slotAddress heap SLOT_U) = s0.getMem (slotAddress heap SLOT_U) ∧
      t.getMem (slotAddress heap SLOT_TOP_NZ) = s0.getMem (slotAddress heap SLOT_TOP_NZ) ∧
      SlotsBelowEq heap 53 s0 t ∧
      t.getReg .x29 = s0.getReg .x29 ∧
      t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b10
  unfold blk10_enumNewBest at hslices
  have hβ128 := ctx.beta_le_128
  have hm128 := ctx.maxDim_le_128
  have hβ36 := ctx.betaLe
  have hs_ge2 := ctx.s_ge_two
  have hL_pos := detLimbBound_pos cfg
  have hcapP := capP_ge hm128 hβ36
  have hbs := ctx.heap_base_space
  let s := stop - pos
  let L := detLimbBound cfg
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 4405) (by unfold IDX_ENUM_NEW_BEST; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 4411) (by rw [len_loadCellPtrConst])
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 4417) (by rw [len_loadCellPtrConst])
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 4423) (by rw [len_loadCellPtrConst])
  have ⟨p4, hslices⟩ := hslices.seq_cons_eq (next := 4426) rfl
  have ⟨pHead, hslices⟩ := hslices.seq_cons_eq (next := 4430) (by rw [len_loopHead])
  have ⟨pB0, hslices⟩ := hslices.seq_cons_eq (next := 4431) rfl
  have ⟨pB1, hslices⟩ := hslices.seq_cons_eq (next := 4439) (by rw [len_loadWordAddrReg])
  have ⟨pB2, hslices⟩ := hslices.seq_cons_eq (next := 4440) rfl
  have ⟨pB3, hslices⟩ := hslices.seq_cons_eq (next := 4448) (by rw [len_loadWordAddrReg])
  have ⟨pB4, hslices⟩ := hslices.seq_cons_eq (next := 4449) rfl
  have ⟨pTail, hslices⟩ := hslices.seq_cons_eq (next := 4453) (by rw [len_loopTail])
  have ⟨pEnd, _⟩ := hslices.seq_cons_eq (next := 4454) rfl
  -- Part A (`4403..4426`): `SLOT_FOUND := 1`, `bkzBudget[0] := wide[2] - 1`, `SLOT_R := 0`
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4403) (by omega)
    .x21 .x0 (by decide) 1 p0.head s0 hpc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 1 := by rw [hr1_21, getReg_x0]; decide
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = s0.getReg .x30 := hr1 .x30 (by decide)
  obtain ⟨s2, hc1, hpc2, hreal2, h2_fd, h2_slots, hr2⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 4404) (by omega)
    .x21 (by unfold SLOT_FOUND; omega) p0.tail.head s1 hpc1 h1_29 (hreal.of_mem_eq hm0) ctx.acc
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29).trans h1_29
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr2 .x30).trans h1_30
  have hW2_p : (AnyCell.base ⟨.wide, 2⟩).placed cfg := by change 2 < 4; omega
  have hC1_p : (AnyCell.base ⟨.constant, 1⟩).placed cfg := by change 1 < 4; omega
  have hBud_p : (AnyCell.bkz ⟨.bkzBudget, 0⟩).placed cfg := by change 0 < 1; omega
  obtain ⟨s3, hc2, hpc3, hm2, hr3_18, hr3⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4405) (by omega)
    .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 2 (baseCell_const_lt ⟨.wide, 2⟩ (by change 2 < 4; omega)) p1 s2 hpc2 h2_29
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29 (by decide)).trans h2_29
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr3 .x30 (by decide)).trans h2_30
  obtain ⟨s4, hc3, hpc4, hm3, hr4_19, hr4⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4411) (by omega)
    .x19 (by decide) (by decide) Kind.constant.base Kind.constant.stride 1 (baseCell_const_lt ⟨.constant, 1⟩ (by change 1 < 4; omega)) p2 s3 hpc3 h3_29
  have h4_18 : s4.getReg .x18 = (AnyCell.base ⟨.wide, 2⟩).pointer cfg heap := (hr4 .x18 (by decide)).trans hr3_18
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide)).trans h3_29
  have h4_30 : s4.getReg .x30 = s0.getReg .x30 := (hr4 .x30 (by decide)).trans h3_30
  obtain ⟨s5, hc4, hpc5, hm4, hr5_20, hr5⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4417) (by omega)
    .x20 (by decide) (by decide) (BkzCellKind.bkzBudget.base cfg) (BkzCellKind.bkzBudget.stride cfg) 0
    (bkzCell_const_lt cfg hβ128 ⟨.bkzBudget, 0⟩ hBud_p) p3 s4 hpc4 h4_29
  have h5_18 : s5.getReg .x18 = (AnyCell.base ⟨.wide, 2⟩).pointer cfg heap := (hr5 .x18 (by decide)).trans h4_18
  have h5_19 : s5.getReg .x19 = (AnyCell.base ⟨.constant, 1⟩).pointer cfg heap := (hr5 .x19 (by decide)).trans hr4_19
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29 (by decide)).trans h4_29
  have h5_30 : s5.getReg .x30 = s0.getReg .x30 := (hr5 .x30 (by decide)).trans h4_30
  have hm25 : s5.mem = s2.mem := hm4.trans (hm3.trans hm2)
  have hreal5 := hreal2.of_mem_eq hm25
  let m1 := Digit32Cell.usedLength s5 ((AnyCell.base ⟨.wide, 2⟩).pointer cfg heap)
  let n1 := Digit32Cell.usedLength s5 ((AnyCell.base ⟨.constant, 1⟩).pointer cfg heap)
  have hm1_le : m1 ≤ (s + 1) * L := by
    apply hreal5.usedLength_le hW2_p trivial (Nat.mul_pos (by omega) hL_pos)
    rw [hW2]; exact natAbs_lt_two_pow_of_pos_lt hnewP_pos hnewP_lt
  have hn1_le : n1 ≤ 1 := (hreal5.cellValid (.base ⟨.constant, 1⟩) hC1_p trivial).1.fits
  have hfits : max m1 n1 + 1 ≤ (AnyCell.bkz ⟨.bkzBudget, 0⟩).capacity cfg := by
    change max m1 n1 + 1 ≤ cfg.capP
    have : (s + 1) * L ≤ (cfg.beta + 1) * L := Nat.mul_le_mul_right L (by have := ctx.sLe; omega)
    change (cfg.beta + 1) * L + 24 ≤ cfg.capP at hcapP; omega
  obtain ⟨s6, cSub, hsub, hcSub⟩ := call_add_sub_live (cfg := cfg) (regions := regions) true (caller := 4423) (by omega)
    p4.head s5 hpc5 hreal5 ctx.acc (.base ⟨.wide, 2⟩) (.base ⟨.constant, 1⟩) (.bkz ⟨.bkzBudget, 0⟩)
    hW2_p trivial hC1_p trivial hBud_p (by decide) (by decide) h5_18 h5_19 hr5_20 m1 n1 rfl rfl hfits
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hsub.registers .x29 (Or.inl rfl)).trans h5_29
  have h6_30 : s6.getReg .x30 = s0.getReg .x30 := (hsub.registers .x30 (Or.inr rfl)).trans h5_30
  let live1 := addLive live (.bkz ⟨.bkzBudget, 0⟩)
  let cells1 := updateMap cells (.bkz ⟨.bkzBudget, 0⟩) (newP - 1)
  have hreal6 : RealizesLive cfg s6 heap live1 cells1 words := by
    have heq : cells (.base ⟨.wide, 2⟩) - cells (.base ⟨.constant, 1⟩) = newP - 1 := by rw [hW2, hnat.2]
    simpa only [live1, cells1, heq, ↓reduceIte] using hsub.realizes
  obtain ⟨s7, hc6, hpc7, hm6, hr7_21, hr7⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4424) (by omega)
    .x21 .x0 (by decide) 0 p4.tail.head s6 hsub.pc
  have h7_21 : s7.getReg .x21 = BitVec.ofNat 64 0 := by rw [hr7_21, getReg_x0]; decide
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29 (by decide)).trans h6_29
  have h7_30 : s7.getReg .x30 = s0.getReg .x30 := (hr7 .x30 (by decide)).trans h6_30
  obtain ⟨s8, hc7, hpc8, hreal8, h8_r, h8_slots, hr8⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 4425) (by omega)
    .x21 (by unfold SLOT_R; omega) p4.tail.tail.head s7 hpc7 h7_29 (hreal6.of_mem_eq hm6) ctx.acc
  have hcf_26 : ControlFrame s2 s6 heap := (CellControl64.of_memory hm25).trans hsub.controls
  have hsl_08 : SlotsBelowEq heap 53 s0 s8 :=
    ((SlotsBelowEq.of_mem_eq hm0).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_FOUND; omega) h2_slots)).trans
      (((SlotsBelowEq.of_controlFrame (by omega) hcf_26).trans (SlotsBelowEq.of_mem_eq hm6)).trans
        (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_R; omega) h8_slots))
  have hfd_8 : s8.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 1 :=
    (h8_slots SLOT_FOUND (by unfold SLOT_FOUND; omega) (by unfold SLOT_FOUND SLOT_R; omega)).trans
      ((congrFun hm6 _).trans ((hcf_26 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans (h2_fd.trans h1_21)))
  have hu_8 : s8.getMem (slotAddress heap SLOT_U) = s0.getMem (slotAddress heap SLOT_U) :=
    (h8_slots SLOT_U (by unfold SLOT_U; omega) (by unfold SLOT_U SLOT_R; omega)).trans
      ((congrFun hm6 _).trans ((hcf_26 SLOT_U (by unfold SLOT_U; omega)).trans
        ((h2_slots SLOT_U (by unfold SLOT_U; omega) (by unfold SLOT_U SLOT_FOUND; omega)).trans (congrFun hm0 _))))
  have htop_8 : s8.getMem (slotAddress heap SLOT_TOP_NZ) = s0.getMem (slotAddress heap SLOT_TOP_NZ) :=
    (h8_slots SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega) (by unfold SLOT_TOP_NZ SLOT_R; omega)).trans
      ((congrFun hm6 _).trans ((hcf_26 SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega)).trans
        ((h2_slots SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega) (by unfold SLOT_TOP_NZ SLOT_FOUND; omega)).trans (congrFun hm0 _))))
  -- Part B (`4426..4453`): loop `r = 0 .. s`: `bkzBestZ[r] := bkzZ[r]`
  let Inv : Nat → State → Prop := fun r st =>
    ∃ words_r : BkzWord → Word,
      st.pc = pcAt IDX_COPY_BZ_HEAD ∧ st.getReg .x29 = BitVec.ofNat 64 heap ∧ st.getReg .x30 = s0.getReg .x30 ∧
      st.getMem (slotAddress heap SLOT_R) = BitVec.ofNat 64 r ∧
      st.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s ∧
      st.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 1 ∧
      st.getMem (slotAddress heap SLOT_U) = s0.getMem (slotAddress heap SLOT_U) ∧
      st.getMem (slotAddress heap SLOT_TOP_NZ) = s0.getMem (slotAddress heap SLOT_TOP_NZ) ∧
      RealizesLive cfg st heap live1 cells1 words_r ∧
      (∀ v < r, words_r ⟨.bkzBestZ, v⟩ = words ⟨.bkzZ, v⟩) ∧
      (∀ bw : BkzWord, bw.kind ≠ .bkzBestZ → words_r bw = words bw) ∧
      SlotsBelowEq heap 53 s0 st
  have hLoop := forLoop_at (cfg := cfg) (regions := regions)
    (heap := heap) (slotIdx := SLOT_R) (slotBound := SLOT_S)
    (headIdx := IDX_COPY_BZ_HEAD) (tailIdx := IDX_COPY_BZ_TAIL) (exitIdx := IDX_COPY_BZ_EXIT)
    (bound := s) (bodySteps := 19) (bodyCycles := 19)
    (by unfold IDX_COPY_BZ_HEAD; omega) (by unfold IDX_COPY_BZ_TAIL; omega) (by unfold IDX_COPY_BZ_EXIT; omega)
    (by unfold SLOT_R; omega) (by unfold SLOT_S; omega) (by have := ctx.sLe; have := ctx.betaLe; omega)
    pHead pTail ctx.acc Inv
    (fun r st _ ⟨_, hpc', h29', _, hR', hS', _, _, _, _, _, _, _⟩ => ⟨hpc', h29', hR', hS'⟩)
    (fun r st hr ⟨words_r, _, _, h30', hR', hS', hFd', hU', hTop', hreal_r, hbz_r, hoth_r, hsl_r⟩
      sB hBpc hBmem hB29 hB30 _ _ => by
      obtain ⟨sb0, hcb0, hpcb0, hmb0, hrb0_21, hrb0⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4430) (by omega)
        .x21 (by decide) (by unfold SLOT_R; omega) pB0.head sB hBpc hB29 ctx.acc
      have hb0_21 : sb0.getReg .x21 = BitVec.ofNat 64 r := hrb0_21.trans ((congrFun hBmem _).trans hR')
      have hb0_29 : sb0.getReg .x29 = BitVec.ofNat 64 heap := (hrb0 .x29 (by decide)).trans hB29
      have hb0_30 : sb0.getReg .x30 = s0.getReg .x30 := (hrb0 .x30 (by decide)).trans (hB30.trans h30')
      obtain ⟨sb1, hcb1, hpcb1, hmb1, hrb1_18, hrb1⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 4431) (by omega)
        .x18 .x21 (by decide) (by decide) (by decide) (by decide)
        (BkzWordKind.bkzZ.base cfg) (bkzRegion_base_lt_bare cfg hβ128 .bkzZ) (by have := ctx.sLe; have := ctx.betaLe; omega) pB1 sb0 hpcb0 hb0_29 hb0_21
      have hb1_21 : sb1.getReg .x21 = BitVec.ofNat 64 r := (hrb1 .x21 (by decide) (by decide)).trans hb0_21
      have hb1_29 : sb1.getReg .x29 = BitVec.ofNat 64 heap := (hrb1 .x29 (by decide) (by decide)).trans hb0_29
      have hb1_30 : sb1.getReg .x30 = s0.getReg .x30 := (hrb1 .x30 (by decide) (by decide)).trans hb0_30
      have hZr_p : (BkzWord.mk .bkzZ r).placed cfg := by change r < cfg.beta; have := ctx.sLe; omega
      obtain ⟨sb2, hcb2, hpcb2, hmb2, hrb2_22, hrb2⟩ := ex_load_bkzWord (cfg := cfg) (regions := regions) (idx := 4439) (by omega)
        .x22 .x18 (by decide) pB2.head sb1 hpcb1 (((hreal_r.of_mem_eq hBmem).of_mem_eq hmb0).of_mem_eq hmb1) ctx.acc ⟨.bkzZ, r⟩ hZr_p hrb1_18
      have hb2_22 : sb2.getReg .x22 = words ⟨.bkzZ, r⟩ := hrb2_22.trans (hoth_r ⟨.bkzZ, r⟩ (by intro h; cases h))
      have hb2_21 : sb2.getReg .x21 = BitVec.ofNat 64 r := (hrb2 .x21 (by decide)).trans hb1_21
      have hb2_29 : sb2.getReg .x29 = BitVec.ofNat 64 heap := (hrb2 .x29 (by decide)).trans hb1_29
      have hb2_30 : sb2.getReg .x30 = s0.getReg .x30 := (hrb2 .x30 (by decide)).trans hb1_30
      obtain ⟨sb3, hcb3, hpcb3, hmb3, hrb3_20, hrb3⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 4440) (by omega)
        .x20 .x21 (by decide) (by decide) (by decide) (by decide)
        (BkzWordKind.bkzBestZ.base cfg) (bkzRegion_base_lt_bare cfg hβ128 .bkzBestZ) (by have := ctx.sLe; have := ctx.betaLe; omega) pB3 sb2 hpcb2 hb2_29 hb2_21
      have hb3_22 : sb3.getReg .x22 = words ⟨.bkzZ, r⟩ := (hrb3 .x22 (by decide) (by decide)).trans hb2_22
      have hb3_29 : sb3.getReg .x29 = BitVec.ofNat 64 heap := (hrb3 .x29 (by decide) (by decide)).trans hb2_29
      have hb3_30 : sb3.getReg .x30 = s0.getReg .x30 := (hrb3 .x30 (by decide) (by decide)).trans hb2_30
      have hBZr_p : (BkzWord.mk .bkzBestZ r).placed cfg := by change r < cfg.beta; have := ctx.sLe; omega
      have hmb_03 : sb3.mem = sB.mem := hmb3.trans (hmb2.trans (hmb1.trans hmb0))
      obtain ⟨sb4, hcb4, hpcb4, hreal_b4, hcf_b4, hrb4⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 4448) (by omega)
        .x20 .x22 pB4.head sb3 hpcb3 ((hreal_r.of_mem_eq hBmem).of_mem_eq hmb_03) ctx.acc ⟨.bkzBestZ, r⟩ hBZr_p hrb3_20
      have hcf_b : ControlFrame sB sb4 heap := (CellControl64.of_memory hmb_03).trans hcf_b4
      refine ⟨sb4, 19, 19, (((hcb0.trans hcb1).trans hcb2).trans hcb3).trans hcb4, le_rfl, le_rfl, hpcb4,
        (hrb4 .x29).trans hb3_29,
        (hcf_b SLOT_R (by unfold SLOT_R; omega)).trans ((congrFun hBmem _).trans hR'),
        (hcf_b SLOT_S (by unfold SLOT_S; omega)).trans ((congrFun hBmem _).trans hS'), ?_⟩
      intro sNext hNpc hN29 hN30 hNR hNframe
      have hsl_step : SlotsBelowEq heap 53 sB sNext :=
        (SlotsBelowEq.of_controlFrame (by omega) hcf_b).trans
          (SlotsBelowEq.of_store_ge (by omega) (by unfold SLOT_R; omega) hNframe hbs (by unfold SLOT_R; omega))
      refine ⟨updateMap words_r ⟨.bkzBestZ, r⟩ (words ⟨.bkzZ, r⟩), hNpc, hN29, hN30.trans ((hrb4 .x30).trans hb3_30), hNR,
        (hsl_step SLOT_S (by unfold SLOT_S; omega)).trans ((congrFun hBmem _).trans hS'),
        (hNframe _ (slotAddress_ne (by unfold SLOT_FOUND; omega) (by unfold SLOT_R; omega) (by unfold SLOT_FOUND SLOT_R; omega) hbs)).trans
          ((hcf_b SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((congrFun hBmem _).trans hFd')),
        (hNframe _ (slotAddress_ne (by unfold SLOT_U; omega) (by unfold SLOT_R; omega) (by unfold SLOT_U SLOT_R; omega) hbs)).trans
          ((hcf_b SLOT_U (by unfold SLOT_U; omega)).trans ((congrFun hBmem _).trans hU')),
        (hNframe _ (slotAddress_ne (by unfold SLOT_TOP_NZ; omega) (by unfold SLOT_R; omega) (by unfold SLOT_TOP_NZ SLOT_R; omega) hbs)).trans
          ((hcf_b SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega)).trans ((congrFun hBmem _).trans hTop')),
        by simpa only [hb3_22] using hreal_b4.of_slot_store ctx.acc.space (by unfold SLOT_R; omega) hNframe, ?_, ?_,
        (hsl_r.trans (SlotsBelowEq.of_mem_eq hBmem)).trans hsl_step⟩
      · intro v hv; by_cases hvr : v = r
        · subst hvr; simp [updateMap]
        · have hne : (⟨.bkzBestZ, v⟩ : BkzWord) ≠ ⟨.bkzBestZ, r⟩ := by intro h; injection h; omega
          simp only [updateMap, hne, ↓reduceIte]; exact hbz_r v (by omega)
      · intro bw hne; have h : bw ≠ ⟨.bkzBestZ, r⟩ := fun heq => hne (by rw [heq])
        simp only [updateMap, h, ↓reduceIte]; exact hoth_r bw hne)
    0 s8 (Nat.zero_le _) ⟨words, hpc8, (hr8 .x29).trans h7_29, (hr8 .x30).trans h7_30, h8_r.trans h7_21,
      (hsl_08 SLOT_S (by unfold SLOT_S; omega)).trans hS, hfd_8, hu_8, htop_8, hreal8,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, hsl_08⟩
  obtain ⟨sEnd, lS, lC, hcps_L, hlS, hlC, hsEnd_pc,
    sLEnd, ⟨wordsF, _, hLE29, hLE30, _, _, hLEFd, hLEU, hLETop, hrealF, hbzF, hothF, hslF⟩,
    hsEnd_mem, hsEnd_29, hsEnd_30⟩ := hLoop
  obtain ⟨sFin, hcFin, hpcFin, hmFin, hrFin⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENUM_BACKTRACK; omega) pEnd.head sEnd hsEnd_pc
  have hcps_all := (((((((hc0.trans hc1).trans ((hc2.trans hc3).trans hc4)).trans hsub.execution).trans (hc6.trans hc7)).trans hcps_L).trans hcFin))
  have hbound : 22 + cSub + ((s - 0) * (19 + 7) + 4) + 1 ≤ blk10CyclesBound cfg := by
    unfold blk10CyclesBound; dsimp only
    have h1 : (s + 1) * L ≤ (cfg.beta + 1) * L := Nat.mul_le_mul_right L (by have := ctx.sLe; omega)
    have h2 : (s - 0) * 26 ≤ cfg.beta * 26 := by rw [Nat.sub_zero]; exact Nat.mul_le_mul_right 26 ctx.sLe
    change _ ≤ 30 * ((cfg.beta + 1) * L + 2) + 27 * cfg.beta + 120
    omega
  refine ⟨sFin, _, _, wordsF, hcps_all, by omega, by omega, hpcFin,
    (hrealF.of_mem_eq hsEnd_mem).of_mem_eq hmFin, hbzF, hothF,
    (congrFun hmFin _).trans ((congrFun hsEnd_mem _).trans hLEFd),
    (congrFun hmFin _).trans ((congrFun hsEnd_mem _).trans hLEU),
    (congrFun hmFin _).trans ((congrFun hsEnd_mem _).trans hLETop),
    (hslF.trans (SlotsBelowEq.of_mem_eq hsEnd_mem)).trans (SlotsBelowEq.of_mem_eq hmFin),
    ((hrFin .x29).trans (hsEnd_29.trans hLE29)).trans h29.symm,
    (hrFin .x30).trans (hsEnd_30.trans hLE30)⟩

/-! ### Block 11: `blk11_enumPrune` (`4454..4461`) -/

theorem blk11_enumPrune_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u topNz : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (hu_lt : u < 2 ^ 60) (htop_lt : topNz < 2 ^ 60)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_PRUNE)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hU : s0.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u)
    (hTop : s0.getMem (slotAddress heap SLOT_TOP_NZ) = BitVec.ofNat 64 topNz)
    (hreal : RealizesLive cfg s0 heap live cells words) :
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 6 ∧
      t.pc = pcAt IDX_ENUM_BACKTRACK ∧
      RealizesLive cfg t heap live cells words ∧
      t.getMem (slotAddress heap SLOT_TOP_NZ) =
        BitVec.ofNat 64 (if u = topNz then stop - pos else topNz) ∧
      SlotsBelowEq heap 56 s0 t ∧
      t.getReg .x29 = s0.getReg .x29 ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b11
  unfold blk11_enumPrune at hslices
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 4456) (by unfold IDX_ENUM_PRUNE; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 4458) (by rw [len_gateNe])
  have ⟨p2, _⟩ := hslices.seq_cons_eq (next := 4461) rfl
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4454) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p0.head s0 hpc h29 ctx.acc
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  obtain ⟨s2, hc1, hpc2, hm1, hr2_22, hr2⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4455) (by omega)
    .x22 (by decide) (by unfold SLOT_TOP_NZ; omega) p0.tail.head s1 hpc1 h1_29 ctx.acc
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 u := (hr2 .x21 (by decide)).trans (hr1_21.trans hU)
  have h2_22 : s2.getReg .x22 = BitVec.ofNat 64 topNz := hr2_22.trans ((congrFun hm0 _).trans hTop)
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr2 .x30 (by decide)).trans (hr1 .x30 (by decide))
  obtain ⟨s3, gs, hc2, hgs, hpc3, hm2, hr3⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENUM_RESET_TOP_NZ; omega) .x21 .x22 p1 s2 hpc2
  have hm03 : s3.mem = s0.mem := hm2.trans (hm1.trans hm0)
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29).trans h2_29
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr3 .x30).trans h2_30
  by_cases heq : u = topNz
  · have hreg_eq : s2.getReg .x21 = s2.getReg .x22 := by rw [h2_21, h2_22, heq]
    simp only [hreg_eq, ne_eq, not_true_eq_false, ↓reduceIte] at hgs hpc3; subst hgs
    obtain ⟨s4, hc3, hpc4, hm3, hr4_23, hr4⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4459) (by omega)
      .x23 (by decide) (by unfold SLOT_S; omega) p2.tail.head s3 hpc3 h3_29 ctx.acc
    have h4_23 : s4.getReg .x23 = BitVec.ofNat 64 (stop - pos) := hr4_23.trans ((congrFun hm03 _).trans hS)
    have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide)).trans h3_29
    have h4_30 : s4.getReg .x30 = s0.getReg .x30 := (hr4 .x30 (by decide)).trans h3_30
    obtain ⟨s5, hc4, hpc5, hreal5, h5_top, h5_slots, hr5⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 4460) (by omega)
      .x23 (by unfold SLOT_TOP_NZ; omega) p2.tail.tail.head s4 hpc4 h4_29 ((hreal.of_mem_eq hm03).of_mem_eq hm3) ctx.acc
    refine ⟨s5, 6, (((hc0.trans hc1).trans hc2).trans hc3).trans hc4, by omega, hpc5, hreal5,
      by rw [if_pos heq]; exact h5_top.trans h4_23,
      (SlotsBelowEq.of_mem_eq (hm3.trans hm03)).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_TOP_NZ; omega) h5_slots),
      ((hr5 .x29).trans h4_29).trans h29.symm, (hr5 .x30).trans h4_30⟩
  · have hreg_ne : s2.getReg .x21 ≠ s2.getReg .x22 := by
      rw [h2_21, h2_22]; intro h
      have hv := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      exact heq hv
    simp only [ne_eq, hreg_ne, not_false_eq_true, ↓reduceIte] at hgs hpc3; subst hgs
    obtain ⟨s4, hc3, hpc4, hm3, hr4⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
      (by omega) (by unfold IDX_ENUM_BACKTRACK; omega) p2.head s3 hpc3
    refine ⟨s4, 4, ((hc0.trans hc1).trans hc2).trans hc3, by omega, hpc4,
      (hreal.of_mem_eq hm03).of_mem_eq hm3,
      by rw [if_neg heq]; exact (congrFun (hm3.trans hm03) _).trans hTop,
      SlotsBelowEq.of_mem_eq (hm3.trans hm03),
      ((hr4 .x29).trans h3_29).trans h29.symm, (hr4 .x30).trans h3_30⟩

/-! ### Block 12: `blk12_enumBacktrack` (`4461..4478`) -/

theorem blk12_enumBacktrack_done_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_BACKTRACK)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hU : s0.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 (stop - pos - 1))
    (hreal : RealizesLive cfg s0 heap live cells words) :
    ∃ t, Cps (bkzImage cfg) regions s0 t 6 6 ∧
      t.pc = pcAt IDX_ENUM_DONE ∧
      RealizesLive cfg t heap live cells words ∧
      SlotsBelowEq heap 54 s0 t ∧
      t.getReg .x29 = s0.getReg .x29 ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b12
  unfold blk12_enumBacktrack at hslices
  have hs_ge2 := ctx.s_ge_two
  let s := stop - pos
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 4465) (by unfold IDX_ENUM_BACKTRACK; rfl)
  have ⟨p1, _⟩ := hslices.seq_cons_eq (next := 4467) (by rw [len_gateLtu])
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4461) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p0.head s0 hpc h29 ctx.acc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 (s - 1) := hr1_21.trans hU
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = s0.getReg .x30 := hr1 .x30 (by decide)
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4462) (by omega)
    .x21 .x21 (by decide) 1 p0.tail.head s1 hpc1
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 s := by
    rw [hr2_21, h1_21, bv_add_one, show s - 1 + 1 = s by omega]
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr2 .x30 (by decide)).trans h1_30
  obtain ⟨s3, hc2, hpc3, hreal3, _, h3_slots, hr3⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 4463) (by omega)
    .x21 (by unfold SLOT_U; omega) p0.tail.tail.head s2 hpc2 h2_29 ((hreal.of_mem_eq hm0).of_mem_eq hm1) ctx.acc
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 s := (hr3 .x21).trans h2_21
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29).trans h2_29
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr3 .x30).trans h2_30
  obtain ⟨s4, hc3, hpc4, hm3, hr4_22, hr4⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4464) (by omega)
    .x22 (by decide) (by unfold SLOT_S; omega) p0.tail.tail.tail.head s3 hpc3 h3_29 ctx.acc
  have h4_21 : s4.getReg .x21 = BitVec.ofNat 64 s := (hr4 .x21 (by decide)).trans h3_21
  have h4_22 : s4.getReg .x22 = BitVec.ofNat 64 s :=
    hr4_22.trans ((h3_slots SLOT_S (by unfold SLOT_S; omega) (by unfold SLOT_S SLOT_U; omega)).trans ((congrFun (hm1.trans hm0) _).trans hS))
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide)).trans h3_29
  have h4_30 : s4.getReg .x30 = s0.getReg .x30 := (hr4 .x30 (by decide)).trans h3_30
  obtain ⟨s5, gs, hc4, hgs, hpc5, hm4, hr5⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENUM_DONE; omega) .x21 .x22 p1 s4 hpc4
  have hnotlt : ¬ (s4.getReg .x21).toNat < (s4.getReg .x22).toNat := by rw [h4_21, h4_22]; exact Nat.lt_irrefl _
  simp only [hnotlt, ↓reduceIte] at hgs hpc5; subst hgs
  refine ⟨s5, (((hc0.trans hc1).trans hc2).trans hc3).trans hc4, hpc5,
    (hreal3.of_mem_eq hm3).of_mem_eq hm4,
    ((SlotsBelowEq.of_mem_eq (hm1.trans hm0)).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_U; omega) h3_slots)).trans
      (SlotsBelowEq.of_mem_eq (hm4.trans hm3)),
    ((hr5 .x29).trans h4_29).trans h29.symm, (hr5 .x30).trans h4_30⟩

theorem blk12_enumBacktrack_cont_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u mode : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (hu1s : u + 1 < stop - pos) (hmode : mode = 0 ∨ mode = 1)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (hMode : words ⟨.bkzMode, u + 1⟩ = BitVec.ofNat 64 mode)
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_BACKTRACK)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hU : s0.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u)
    (hreal : RealizesLive cfg s0 heap live cells words) :
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 16 ∧
      t.pc = pcAt (if mode = 0 then IDX_ENUM_ADV_SYM else IDX_ENUM_ADV_ZIGZAG) ∧
      t.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 (u + 1) ∧
      t.getMem (slotAddress heap SLOT_TOP_NZ) = s0.getMem (slotAddress heap SLOT_TOP_NZ) ∧
      RealizesLive cfg t heap live cells words ∧
      SlotsBelowEq heap 54 s0 t ∧
      t.getReg .x29 = s0.getReg .x29 ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b12
  unfold blk12_enumBacktrack at hslices
  have hβ128 := ctx.beta_le_128
  let s := stop - pos
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 4465) (by unfold IDX_ENUM_BACKTRACK; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 4467) (by rw [len_gateLtu])
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 4475) (by rw [len_loadWordAddrReg])
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 4476) rfl
  have ⟨p4, _⟩ := hslices.seq_cons_eq (next := 4478) (by rw [len_gateEq])
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4461) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p0.head s0 hpc h29 ctx.acc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 u := hr1_21.trans hU
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = s0.getReg .x30 := hr1 .x30 (by decide)
  obtain ⟨s2, hc1, hpc2, hm1, hr2_21, hr2⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4462) (by omega)
    .x21 .x21 (by decide) 1 p0.tail.head s1 hpc1
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 (u + 1) := by rw [hr2_21, h1_21]; exact bv_add_one
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr2 .x30 (by decide)).trans h1_30
  obtain ⟨s3, hc2, hpc3, hreal3, h3_u, h3_slots, hr3⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 4463) (by omega)
    .x21 (by unfold SLOT_U; omega) p0.tail.tail.head s2 hpc2 h2_29 ((hreal.of_mem_eq hm0).of_mem_eq hm1) ctx.acc
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 (u + 1) := (hr3 .x21).trans h2_21
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29).trans h2_29
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr3 .x30).trans h2_30
  obtain ⟨s4, hc3, hpc4, hm3, hr4_22, hr4⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4464) (by omega)
    .x22 (by decide) (by unfold SLOT_S; omega) p0.tail.tail.tail.head s3 hpc3 h3_29 ctx.acc
  have h4_21 : s4.getReg .x21 = BitVec.ofNat 64 (u + 1) := (hr4 .x21 (by decide)).trans h3_21
  have h4_22 : s4.getReg .x22 = BitVec.ofNat 64 s :=
    hr4_22.trans ((h3_slots SLOT_S (by unfold SLOT_S; omega) (by unfold SLOT_S SLOT_U; omega)).trans ((congrFun (hm1.trans hm0) _).trans hS))
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide)).trans h3_29
  have h4_30 : s4.getReg .x30 = s0.getReg .x30 := (hr4 .x30 (by decide)).trans h3_30
  obtain ⟨s5, gs1, hc4, hgs1, hpc5, hm4, hr5⟩ := gateLtu_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENUM_DONE; omega) .x21 .x22 p1 s4 hpc4
  have hlt : (s4.getReg .x21).toNat < (s4.getReg .x22).toNat := by
    rw [h4_21, h4_22, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := ctx.sLe; have := ctx.betaLe; omega),
      Nat.mod_eq_of_lt (by have := ctx.sLe; have := ctx.betaLe; omega)]; exact hu1s
  simp only [hlt, ↓reduceIte] at hgs1 hpc5; subst hgs1
  have h5_21 : s5.getReg .x21 = BitVec.ofNat 64 (u + 1) := (hr5 .x21).trans h4_21
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29).trans h4_29
  have h5_30 : s5.getReg .x30 = s0.getReg .x30 := (hr5 .x30).trans h4_30
  obtain ⟨s6, hc5, hpc6, hm5, hr6_20, hr6⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 4467) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzMode.base cfg) (bkzRegion_base_lt_bare cfg hβ128 .bkzMode) (by have := ctx.sLe; have := ctx.betaLe; omega) p2 s5 hpc5 h5_29 h5_21
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29 (by decide) (by decide)).trans h5_29
  have h6_30 : s6.getReg .x30 = s0.getReg .x30 := (hr6 .x30 (by decide) (by decide)).trans h5_30
  have hM_p : (BkzWord.mk .bkzMode (u + 1)).placed cfg := by change u + 1 < cfg.beta; have := ctx.sLe; omega
  have hm36 : s6.mem = s3.mem := hm5.trans (hm4.trans hm3)
  obtain ⟨s7, hc6, hpc7, hm6, hr7_23, hr7⟩ := ex_load_bkzWord (cfg := cfg) (regions := regions) (idx := 4475) (by omega)
    .x23 .x20 (by decide) p3.head s6 hpc6 (hreal3.of_mem_eq hm36) ctx.acc ⟨.bkzMode, u + 1⟩ hM_p hr6_20
  have h7_23 : s7.getReg .x23 = BitVec.ofNat 64 mode := hr7_23.trans hMode
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29 (by decide)).trans h6_29
  have h7_30 : s7.getReg .x30 = s0.getReg .x30 := (hr7 .x30 (by decide)).trans h6_30
  obtain ⟨s8, gs2, hc7, hgs2, hpc8, hm7, hr8⟩ := gateEq_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENUM_ADV_ZIGZAG; omega) .x23 .x0 p4 s7 hpc7
  have hm38 : s8.mem = s3.mem := hm7.trans (hm6.trans hm36)
  have hpc_eq : s8.pc = pcAt (if mode = 0 then IDX_ENUM_ADV_SYM else IDX_ENUM_ADV_ZIGZAG) := by
    rcases hmode with rfl | rfl
    · have h0 : s7.getReg .x23 = s7.getReg .x0 := by rw [h7_23, getReg_x0]
      simp only [h0, ↓reduceIte] at hpc8; exact hpc8
    · have h1 : s7.getReg .x23 ≠ s7.getReg .x0 := by rw [h7_23, getReg_x0]; decide
      simp only [h1, ↓reduceIte] at hpc8; exact hpc8
  have hgs2_le : gs2 ≤ 2 := by rw [hgs2]; split_ifs <;> omega
  refine ⟨s8, _, ((((((hc0.trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7, by omega,
    hpc_eq,
    (congrFun hm38 _).trans (h3_u.trans h2_21),
    (congrFun hm38 _).trans ((h3_slots SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega) (by unfold SLOT_TOP_NZ SLOT_U; omega)).trans (congrFun (hm1.trans hm0) _)),
    hreal3.of_mem_eq hm38,
    ((SlotsBelowEq.of_mem_eq (hm1.trans hm0)).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_U; omega) h3_slots)).trans
      (SlotsBelowEq.of_mem_eq hm38),
    ((hr8 .x29).trans h7_29).trans h29.symm, (hr8 .x30).trans h7_30⟩

/-! ### Block 13: `blk13_enumAdvSym` (`4478..4536`) -/

def blk13CyclesBound (cfg : BkzConfig) : Nat :=
  42 * detLimbBound cfg + 200

theorem blk13_enumAdvSym_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (hus : u < stop - pos)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (zCur : Int) (hz_small : |zCur + 1| < (2 : Int) ^ 60)
    (hnat : HasNativeBase cells sState)
    (hZu : words ⟨.bkzZ, u⟩ = BitVec.ofInt 64 zCur)
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_ADV_SYM)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hU : s0.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u)
    (hreal : RealizesLive cfg s0 heap live cells words) :
    let D := blockD1 sState pos stop ctx.stopLe ⟨u, hus⟩
    ∃ t bs bc live' cells' words',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ blk13CyclesBound cfg ∧ bc ≤ blk13CyclesBound cfg ∧
      t.pc = pcAt IDX_ENUM_TEST_N ∧
      RealizesLive cfg t heap live' cells' words' ∧
      (∀ bc : BkzCell, live bc → live' bc) ∧
      BaseNonWideEq cells cells' ∧
      cells' (.base ⟨.wide, 1⟩) = D * (zCur + 1) ∧
      (∀ bc : BkzCell, bc ≠ ⟨.bkzSmall, 0⟩ → cells' (.bkz bc) = cells (.bkz bc)) ∧
      words' ⟨.bkzZ, u⟩ = BitVec.ofInt 64 (zCur + 1) ∧
      (∀ bw : BkzWord, bw ≠ ⟨.bkzZ, u⟩ → bw.kind ≠ .bkzScalarTmp → words' bw = words bw) ∧
      t.getMem (slotAddress heap SLOT_TOP_NZ) = BitVec.ofNat 64 u ∧
      SlotsBelowEq heap 56 s0 t ∧
      t.getReg .x29 = s0.getReg .x29 ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b13
  unfold blk13_enumAdvSym at hslices
  have hβ128 := ctx.beta_le_128
  have hm128 := ctx.maxDim_le_128
  have hL_pos := detLimbBound_pos cfg
  have hL_le := detLimbBound_le_413 hm128
  let L := detLimbBound cfg
  let D := blockD1 sState pos stop ctx.stopLe ⟨u, hus⟩
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 4480) (by unfold IDX_ENUM_ADV_SYM; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 4488) (by rw [len_loadWordAddrReg])
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 4491) rfl
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 4505) (by rw [len_int64ToSmall])
  have ⟨p4, hslices⟩ := hslices.seq_cons_eq (next := 4511) (by rw [len_loadCellPtrConst])
  have ⟨p5, hslices⟩ := hslices.seq_cons_eq (next := 4515) rfl
  have ⟨p6, hslices⟩ := hslices.seq_cons_eq (next := 4528) (by rw [len_loadCellPtrReg])
  have ⟨p7, hslices⟩ := hslices.seq_cons_eq (next := 4534) (by rw [len_loadCellPtrConst])
  have ⟨p8, _⟩ := hslices.seq_cons_eq (next := 4536) rfl
  -- `SLOT_TOP_NZ := u`, `bkzZ[u] := zCur + 1`
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4478) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p0.head s0 hpc h29 ctx.acc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 u := hr1_21.trans hU
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = s0.getReg .x30 := hr1 .x30 (by decide)
  obtain ⟨s2, hc1, hpc2, hreal2, h2_top, h2_slots, hr2⟩ := ex_store_slot (cfg := cfg) (regions := regions) (idx := 4479) (by omega)
    .x21 (by unfold SLOT_TOP_NZ; omega) p0.tail.head s1 hpc1 h1_29 (hreal.of_mem_eq hm0) ctx.acc
  have h2_top' : s2.getMem (slotAddress heap SLOT_TOP_NZ) = BitVec.ofNat 64 u := h2_top.trans h1_21
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 u := (hr2 .x21).trans h1_21
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29).trans h1_29
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr2 .x30).trans h1_30
  have hsl_02 : SlotsBelowEq heap 56 s0 s2 :=
    (SlotsBelowEq.of_mem_eq hm0).trans (SlotsBelowEq.of_store_slot (by omega) (by unfold SLOT_TOP_NZ; omega) h2_slots)
  obtain ⟨s3, hc2, hpc3, hm2, hr3_20, hr3⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 4480) (by omega)
    .x20 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzZ.base cfg) (bkzRegion_base_lt_bare cfg hβ128 .bkzZ) (by have := ctx.sLe; have := ctx.betaLe; omega) p1 s2 hpc2 h2_29 h2_21
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29 (by decide) (by decide)).trans h2_29
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr3 .x30 (by decide) (by decide)).trans h2_30
  have hZu_p : (BkzWord.mk .bkzZ u).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  obtain ⟨s4, hc3, hpc4, hm3, hr4_22, hr4⟩ := ex_load_bkzWord (cfg := cfg) (regions := regions) (idx := 4488) (by omega)
    .x22 .x20 (by decide) p2.head s3 hpc3 (hreal2.of_mem_eq hm2) ctx.acc ⟨.bkzZ, u⟩ hZu_p hr3_20
  have h4_22 : s4.getReg .x22 = BitVec.ofInt 64 zCur := hr4_22.trans hZu
  have h4_20 : s4.getReg .x20 = (BkzWord.mk .bkzZ u).address cfg heap := (hr4 .x20 (by decide)).trans hr3_20
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide)).trans h3_29
  have h4_30 : s4.getReg .x30 = s0.getReg .x30 := (hr4 .x30 (by decide)).trans h3_30
  obtain ⟨s5, hc4, hpc5, hm4, hr5_22, hr5⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4489) (by omega)
    .x22 .x22 (by decide) 1 p2.tail.head s4 hpc4
  have h5_22 : s5.getReg .x22 = BitVec.ofInt 64 (zCur + 1) := by rw [hr5_22, h4_22]; exact bv_ofInt_add_one zCur
  have h5_20 : s5.getReg .x20 = (BkzWord.mk .bkzZ u).address cfg heap := (hr5 .x20 (by decide)).trans h4_20
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29 (by decide)).trans h4_29
  have h5_30 : s5.getReg .x30 = s0.getReg .x30 := (hr5 .x30 (by decide)).trans h4_30
  have hm25 : s5.mem = s2.mem := hm4.trans (hm3.trans hm2)
  obtain ⟨s6, hc5, hpc6, hreal6, hcf6, hr6⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 4490) (by omega)
    .x20 .x22 p2.tail.tail.head s5 hpc5 (hreal2.of_mem_eq hm25) ctx.acc ⟨.bkzZ, u⟩ hZu_p h5_20
  have h6_22 : s6.getReg .x22 = BitVec.ofInt 64 (zCur + 1) := (hr6 .x22).trans h5_22
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29).trans h5_29
  have h6_30 : s6.getReg .x30 = s0.getReg .x30 := (hr6 .x30).trans h5_30
  let words1 := updateMap words ⟨.bkzZ, u⟩ (BitVec.ofInt 64 (zCur + 1))
  have hreal6' : RealizesLive cfg s6 heap live cells words1 := by simpa only [words1, h5_22] using hreal6
  -- `int64ToSmall cfg .x22 0 4491`
  have hSm0_p : (BkzCell.mk .bkzSmall 0).placed cfg := by change 0 < 2; omega
  obtain ⟨s7, hc6, hpc7, hreal7, hcf7, h7_29', h7_30'⟩ := int64ToSmall_live (cfg := cfg) (regions := regions)
    (cur := 4491) (smallIdx := 0) (by omega) .x22 (by decide) (by decide)
    (bkzRegion_base_lt_bare cfg hβ128 .bkzScalarTmp) (bkzCell_const_lt cfg hβ128 ⟨.bkzSmall, 0⟩ hSm0_p)
    p3 s6 hpc6 h6_29 hreal6' ctx.acc
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := h7_29'.trans h6_29
  have h7_30 : s7.getReg .x30 = s0.getReg .x30 := h7_30'.trans h6_30
  let live1 := addLive live (.bkz ⟨.bkzSmall, 0⟩)
  let cells1 := updateMap cells (.bkz ⟨.bkzSmall, 0⟩) (zCur + 1)
  let words2 := updateMap words1 ⟨.bkzScalarTmp, 0⟩ (BitVec.ofInt 64 (zCur + 1))
  have hreal7' : RealizesLive cfg s7 heap live1 cells1 words2 := by
    have ht : (BitVec.ofInt 64 (zCur + 1)).toInt = zCur + 1 := bv_ofInt_toInt_small hz_small
    simpa only [live1, cells1, words2, h6_22, ht] using hreal7
  have hcf_27 : ControlFrame s2 s7 heap := ((CellControl64.of_memory hm25).trans hcf6).trans hcf7
  -- `wide[1] := bkzSmall[0] * det[pos + u + 1]`; `JAL IDX_ENUM_TEST_N`
  obtain ⟨s8, hc7, hpc8, hm7, hr8_18, hr8⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4505) (by omega)
    .x18 (by decide) (by decide) (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0
    (bkzCell_const_lt cfg hβ128 ⟨.bkzSmall, 0⟩ hSm0_p) p4 s7 hpc7 h7_29
  have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29 (by decide)).trans h7_29
  have h8_30 : s8.getReg .x30 = s0.getReg .x30 := (hr8 .x30 (by decide)).trans h7_30
  obtain ⟨s9, hc8, hpc9, hm8, hr9_21, hr9⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4511) (by omega)
    .x21 (by decide) (by unfold SLOT_POS; omega) p5.head s8 hpc8 h8_29 ctx.acc
  have h9_21 : s9.getReg .x21 = BitVec.ofNat 64 pos :=
    hr9_21.trans ((congrFun hm7 _).trans ((hcf_27 SLOT_POS (by unfold SLOT_POS; omega)).trans ((hsl_02 SLOT_POS (by unfold SLOT_POS; omega)).trans hPos)))
  have h9_18 : s9.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr9 .x18 (by decide)).trans hr8_18
  have h9_29 : s9.getReg .x29 = BitVec.ofNat 64 heap := (hr9 .x29 (by decide)).trans h8_29
  have h9_30 : s9.getReg .x30 = s0.getReg .x30 := (hr9 .x30 (by decide)).trans h8_30
  obtain ⟨s10, hc9, hpc10, hm9, hr10_22, hr10⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4512) (by omega)
    .x22 (by decide) (by unfold SLOT_U; omega) p5.tail.head s9 hpc9 h9_29 ctx.acc
  have h10_22 : s10.getReg .x22 = BitVec.ofNat 64 u :=
    hr10_22.trans ((congrFun (hm8.trans hm7) _).trans ((hcf_27 SLOT_U (by unfold SLOT_U; omega)).trans ((hsl_02 SLOT_U (by unfold SLOT_U; omega)).trans hU)))
  have h10_18 : s10.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr10 .x18 (by decide)).trans h9_18
  have h10_21 : s10.getReg .x21 = BitVec.ofNat 64 pos := (hr10 .x21 (by decide)).trans h9_21
  have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 heap := (hr10 .x29 (by decide)).trans h9_29
  have h10_30 : s10.getReg .x30 = s0.getReg .x30 := (hr10 .x30 (by decide)).trans h9_30
  obtain ⟨s11, hc10, hpc11, hm10, hr11_21, hr11⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 4513) (by omega)
    .x21 .x21 .x22 (by decide) p5.tail.tail.head s10 hpc10
  have h11_21 : s11.getReg .x21 = BitVec.ofNat 64 (pos + u) := by rw [hr11_21, h10_21, h10_22]; exact bv_add_nat
  have h11_18 : s11.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr11 .x18 (by decide)).trans h10_18
  have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 heap := (hr11 .x29 (by decide)).trans h10_29
  have h11_30 : s11.getReg .x30 = s0.getReg .x30 := (hr11 .x30 (by decide)).trans h10_30
  obtain ⟨s12, hc11, hpc12, hm11, hr12_21, hr12⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4514) (by omega)
    .x21 .x21 (by decide) 1 p5.tail.tail.tail.head s11 hpc11
  have h12_21 : s12.getReg .x21 = BitVec.ofNat 64 (pos + u + 1) := by rw [hr12_21, h11_21]; exact bv_add_one
  have h12_18 : s12.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr12 .x18 (by decide)).trans h11_18
  have h12_29 : s12.getReg .x29 = BitVec.ofNat 64 heap := (hr12 .x29 (by decide)).trans h11_29
  have h12_30 : s12.getReg .x30 = s0.getReg .x30 := (hr12 .x30 (by decide)).trans h11_30
  obtain ⟨s13, hc12, hpc13, hm12, hr13_19, hr13⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4515) (by omega)
    .x19 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (baseKind_base_add_16_lt .determinant) (baseKind_stride_lt .determinant) p6 s12 hpc12 h12_29 h12_21
  have h13_18 : s13.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr13 .x18 (by decide) (by decide)).trans h12_18
  have h13_29 : s13.getReg .x29 = BitVec.ofNat 64 heap := (hr13 .x29 (by decide) (by decide)).trans h12_29
  have h13_30 : s13.getReg .x30 = s0.getReg .x30 := (hr13 .x30 (by decide) (by decide)).trans h12_30
  obtain ⟨s14, hc13, hpc14, hm13, hr14_20, hr14⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4528) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (baseCell_const_lt ⟨.wide, 1⟩ (by change 1 < 4; omega)) p7 s13 hpc13 h13_29
  have h14_18 : s14.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr14 .x18 (by decide)).trans h13_18
  have h14_19 : s14.getReg .x19 = (AnyCell.base ⟨.determinant, pos + u + 1⟩).pointer cfg heap := (hr14 .x19 (by decide)).trans hr13_19
  have h14_29 : s14.getReg .x29 = BitVec.ofNat 64 heap := (hr14 .x29 (by decide)).trans h13_29
  have h14_30 : s14.getReg .x30 = s0.getReg .x30 := (hr14 .x30 (by decide)).trans h13_30
  have hm7_14 : s14.mem = s7.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7)))))
  have hreal14 := hreal7'.of_mem_eq hm7_14
  have hD_p : (AnyCell.base ⟨.determinant, pos + u + 1⟩).placed cfg := by change pos + u + 1 < 129; have := ctx.stopLe; have := ctx.kLe; omega
  have hW1_p : (AnyCell.base ⟨.wide, 1⟩).placed cfg := by change 1 < 4; omega
  have hnat1 : HasNativeBase cells1 sState := hnat.of_nonWideEq BaseNonWideEq.update_bkz
  let m1 := Digit32Cell.usedLength s14 ((AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap)
  let n1 := Digit32Cell.usedLength s14 ((AnyCell.base ⟨.determinant, pos + u + 1⟩).pointer cfg heap)
  have hm1_le : m1 ≤ 2 := (hreal14.cellValid (.bkz ⟨.bkzSmall, 0⟩) hSm0_p (Or.inr rfl)).1.fits
  have hn1_le : n1 ≤ L := by
    apply hreal14.usedLength_le hD_p trivial hL_pos
    rw [hnat1.det_eq (pos + u + 1) (by have := ctx.stopLe; omega)]
    exact det_natAbs_lt_limb ctx.kLe ctx.boundary ⟨pos + u + 1, by have := ctx.stopLe; omega⟩
  obtain ⟨s15, ms1, mc1, hmul, hms1, hmc1⟩ := call_mul_live (cfg := cfg) (regions := regions) (caller := 4534) (by omega)
    p8.head s14 hpc14 hreal14 ctx.acc (.bkz ⟨.bkzSmall, 0⟩) (.base ⟨.determinant, pos + u + 1⟩) (.base ⟨.wide, 1⟩)
    hSm0_p (Or.inr rfl) hD_p trivial hW1_p (by intro h; cases h) (by intro h; cases h) h14_18 h14_19 hr14_20 m1 n1 rfl rfl (by change m1 + n1 ≤ 26584; omega)
  obtain ⟨s16, hc15, hpc16, hm15, hr16⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENUM_TEST_N; omega) p8.tail.head s15 hmul.pc
  let cells2 := updateMap cells1 (.base ⟨.wide, 1⟩) (D * (zCur + 1))
  have hcps_all := ((((((hc0.trans hc1).trans hc2).trans hc3).trans (hc4.trans hc5)).trans hc6).trans
    ((((((hc7.trans hc8).trans hc9).trans hc10).trans hc11).trans (hc12.trans hc13)).trans hmul.execution)).trans hc15
  have hmul_b : 14 * m1 * n1 ≤ 28 * L := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 14 hm1_le) hn1_le; omega
  have hcf_2_16 : ControlFrame s2 s16 heap :=
    ((hcf_27.trans (CellControl64.of_memory hm7_14)).trans hmul.controls).trans (CellControl64.of_memory hm15)
  refine ⟨s16, _, _, live1, cells2, words2, hcps_all,
    by unfold blk13CyclesBound; change _ ≤ 42 * L + 200; omega,
    by unfold blk13CyclesBound; change _ ≤ 42 * L + 200; omega, hpc16,
    ?_, fun _ h => Or.inl h, BaseNonWideEq.update_bkz.trans BaseNonWideEq.update_wide,
    by simp only [cells2, updateMap, ↓reduceIte]; rfl,
    fun bc hne => by
      have h : AnyCell.bkz bc ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := fun heq => hne (AnyCell.bkz.inj heq)
      simp only [cells2, cells1, updateMap, reduceCtorEq, h, ↓reduceIte],
    by
      have hne : (⟨.bkzZ, u⟩ : BkzWord) ≠ ⟨.bkzScalarTmp, 0⟩ := by intro h; cases h
      simp only [words2, words1, updateMap, hne, ↓reduceIte],
    fun bw h1 h2 => by
      have h3 : bw ≠ ⟨.bkzScalarTmp, 0⟩ := fun heq => h2 (by rw [heq])
      simp only [words2, words1, updateMap, h1, h3, ↓reduceIte],
    (hcf_2_16 SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega)).trans h2_top',
    hsl_02.trans (SlotsBelowEq.of_controlFrame (by omega) hcf_2_16),
    ((hr16 .x29).trans ((hmul.registers .x29 (Or.inl rfl)).trans h14_29)).trans h29.symm,
    (hr16 .x30).trans ((hmul.registers .x30 (Or.inr rfl)).trans h14_30)⟩
  have heq : cells1 (.bkz ⟨.bkzSmall, 0⟩) * cells1 (.base ⟨.determinant, pos + u + 1⟩) = D * (zCur + 1) := by
    rw [hnat1.det_eq (pos + u + 1) (by have := ctx.stopLe; omega)]
    simp only [cells1, updateMap, ↓reduceIte]; unfold D blockD1; ring
  simpa only [cells2, heq, addLive] using hmul.realizes.of_mem_eq hm15

/-! ### Block 14: `blk14_enumAdvZigzag` (`4536..4634`) -/

def blk14CyclesBound (cfg : BkzConfig) : Nat :=
  70 * detLimbBound cfg + 420

theorem blk14_enumAdvZigzag_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (hus : u < stop - pos)
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word}
    (zCur stepCur C : Int)
    (hstep_small : |stepCur| < (2 : Int) ^ 60)
    (hzNext_small : |zCur + stepCur| < (2 : Int) ^ 60)
    (hC_nat : C.natAbs < 2 ^ (32 * (detLimbBound cfg + 2)))
    (hnat : HasNativeBase cells sState)
    (hLiveCu : live ⟨.bkzC, u⟩)
    (hCu : cells (.bkz ⟨.bkzC, u⟩) = C)
    (hZu : words ⟨.bkzZ, u⟩ = BitVec.ofInt 64 zCur)
    (hStu : words ⟨.bkzStep, u⟩ = BitVec.ofInt 64 stepCur)
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_ADV_ZIGZAG)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hU : s0.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u)
    (hreal : RealizesLive cfg s0 heap live cells words) :
    let D := blockD1 sState pos stop ctx.stopLe ⟨u, hus⟩
    ∃ t bs bc live' cells' words',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ blk14CyclesBound cfg ∧ bc ≤ blk14CyclesBound cfg ∧
      t.pc = pcAt IDX_ENUM_TEST_N ∧
      RealizesLive cfg t heap live' cells' words' ∧
      (∀ bc : BkzCell, live bc → live' bc) ∧
      BaseNonWideEq cells cells' ∧
      cells' (.base ⟨.wide, 1⟩) = D * (zCur + stepCur) + C ∧
      (∀ bc : BkzCell, bc ≠ ⟨.bkzSmall, 0⟩ → cells' (.bkz bc) = cells (.bkz bc)) ∧
      words' ⟨.bkzZ, u⟩ = BitVec.ofInt 64 (zCur + stepCur) ∧
      words' ⟨.bkzStep, u⟩ = BitVec.ofInt 64 (stepNext stepCur) ∧
      (∀ bw : BkzWord, bw ≠ ⟨.bkzZ, u⟩ → bw ≠ ⟨.bkzStep, u⟩ → bw.kind ≠ .bkzScalarTmp → words' bw = words bw) ∧
      ControlFrame s0 t heap ∧
      t.getReg .x29 = s0.getReg .x29 ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b14
  unfold blk14_enumAdvZigzag at hslices
  have hβ128 := ctx.beta_le_128
  have hm128 := ctx.maxDim_le_128
  have hL_pos := detLimbBound_pos cfg
  have hL_le := detLimbBound_le_413 hm128
  let L := detLimbBound cfg
  let D := blockD1 sState pos stop ctx.stopLe ⟨u, hus⟩
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 4537) (by unfold IDX_ENUM_ADV_ZIGZAG; rfl)
  have ⟨p1, hslices⟩ := hslices.seq_cons_eq (next := 4545) (by rw [len_loadWordAddrReg])
  have ⟨p2, hslices⟩ := hslices.seq_cons_eq (next := 4546) rfl
  have ⟨p3, hslices⟩ := hslices.seq_cons_eq (next := 4554) (by rw [len_loadWordAddrReg])
  have ⟨p4, hslices⟩ := hslices.seq_cons_eq (next := 4562) rfl
  have ⟨p5, hslices⟩ := hslices.seq_cons_eq (next := 4576) (by rw [len_int64ToSmall])
  have ⟨p6, hslices⟩ := hslices.seq_cons_eq (next := 4582) (by rw [len_loadCellPtrConst])
  have ⟨p7, hslices⟩ := hslices.seq_cons_eq (next := 4586) rfl
  have ⟨p8, hslices⟩ := hslices.seq_cons_eq (next := 4599) (by rw [len_loadCellPtrReg])
  have ⟨p9, hslices⟩ := hslices.seq_cons_eq (next := 4605) (by rw [len_loadCellPtrConst])
  have ⟨p10, hslices⟩ := hslices.seq_cons_eq (next := 4606) rfl
  have ⟨p11, hslices⟩ := hslices.seq_cons_eq (next := 4612) (by rw [len_loadCellPtrConst])
  have ⟨p12, hslices⟩ := hslices.seq_cons_eq (next := 4613) rfl
  have ⟨p13, hslices⟩ := hslices.seq_cons_eq (next := 4626) (by rw [len_loadCellPtrReg])
  have ⟨p14, hslices⟩ := hslices.seq_cons_eq (next := 4632) (by rw [len_loadCellPtrConst])
  have ⟨p15, _⟩ := hslices.seq_cons_eq (next := 4634) rfl
  have hZu_p : (BkzWord.mk .bkzZ u).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  have hSt_p : (BkzWord.mk .bkzStep u).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  have hSm0_p : (BkzCell.mk .bkzSmall 0).placed cfg := by change 0 < 2; omega
  have hCu_p : (AnyCell.bkz ⟨.bkzC, u⟩).placed cfg := by change u < cfg.beta; have := ctx.sLe; omega
  have hD_p : (AnyCell.base ⟨.determinant, pos + u + 1⟩).placed cfg := by change pos + u + 1 < 129; have := ctx.stopLe; have := ctx.kLe; omega
  have hW0_p : (AnyCell.base ⟨.wide, 0⟩).placed cfg := by change 0 < 4; omega
  have hW1_p : (AnyCell.base ⟨.wide, 1⟩).placed cfg := by change 1 < 4; omega
  -- Stage 1 (`4536..4562`): update `bkzZ[u]` and `bkzStep[u]`
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4536) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p0.head s0 hpc h29 ctx.acc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 u := hr1_21.trans hU
  have h1_29 : s1.getReg .x29 = BitVec.ofNat 64 heap := (hr1 .x29 (by decide)).trans h29
  have h1_30 : s1.getReg .x30 = s0.getReg .x30 := hr1 .x30 (by decide)
  obtain ⟨s2, hc1, hpc2, hm1, hr2_18, hr2⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 4537) (by omega)
    .x18 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzZ.base cfg) (bkzRegion_base_lt_bare cfg hβ128 .bkzZ) (by have := ctx.sLe; have := ctx.betaLe; omega) p1 s1 hpc1 h1_29 h1_21
  have h2_21 : s2.getReg .x21 = BitVec.ofNat 64 u := (hr2 .x21 (by decide) (by decide)).trans h1_21
  have h2_29 : s2.getReg .x29 = BitVec.ofNat 64 heap := (hr2 .x29 (by decide) (by decide)).trans h1_29
  have h2_30 : s2.getReg .x30 = s0.getReg .x30 := (hr2 .x30 (by decide) (by decide)).trans h1_30
  obtain ⟨s3, hc2, hpc3, hm2, hr3_22, hr3⟩ := ex_load_bkzWord (cfg := cfg) (regions := regions) (idx := 4545) (by omega)
    .x22 .x18 (by decide) p2.head s2 hpc2 ((hreal.of_mem_eq hm0).of_mem_eq hm1) ctx.acc ⟨.bkzZ, u⟩ hZu_p hr2_18
  have h3_22 : s3.getReg .x22 = BitVec.ofInt 64 zCur := hr3_22.trans hZu
  have h3_18 : s3.getReg .x18 = (BkzWord.mk .bkzZ u).address cfg heap := (hr3 .x18 (by decide)).trans hr2_18
  have h3_21 : s3.getReg .x21 = BitVec.ofNat 64 u := (hr3 .x21 (by decide)).trans h2_21
  have h3_29 : s3.getReg .x29 = BitVec.ofNat 64 heap := (hr3 .x29 (by decide)).trans h2_29
  have h3_30 : s3.getReg .x30 = s0.getReg .x30 := (hr3 .x30 (by decide)).trans h2_30
  obtain ⟨s4, hc3, hpc4, hm3, hr4_19, hr4⟩ := ex_loadWordAddrReg (whole := bkzImage cfg) (regions := regions) (start := 4546) (by omega)
    .x19 .x21 (by decide) (by decide) (by decide) (by decide)
    (BkzWordKind.bkzStep.base cfg) (bkzRegion_base_lt_bare cfg hβ128 .bkzStep) (by have := ctx.sLe; have := ctx.betaLe; omega) p3 s3 hpc3 h3_29 h3_21
  have h4_18 : s4.getReg .x18 = (BkzWord.mk .bkzZ u).address cfg heap := (hr4 .x18 (by decide) (by decide)).trans h3_18
  have h4_22 : s4.getReg .x22 = BitVec.ofInt 64 zCur := (hr4 .x22 (by decide) (by decide)).trans h3_22
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 heap := (hr4 .x29 (by decide) (by decide)).trans h3_29
  have h4_30 : s4.getReg .x30 = s0.getReg .x30 := (hr4 .x30 (by decide) (by decide)).trans h3_30
  have hm04 : s4.mem = s0.mem := hm3.trans (hm2.trans (hm1.trans hm0))
  obtain ⟨s5, hc4, hpc5, hm4, hr5_23, hr5⟩ := ex_load_bkzWord (cfg := cfg) (regions := regions) (idx := 4554) (by omega)
    .x23 .x19 (by decide) p4.head s4 hpc4 (hreal.of_mem_eq hm04) ctx.acc ⟨.bkzStep, u⟩ hSt_p hr4_19
  have h5_23 : s5.getReg .x23 = BitVec.ofInt 64 stepCur := hr5_23.trans hStu
  have h5_18 : s5.getReg .x18 = (BkzWord.mk .bkzZ u).address cfg heap := (hr5 .x18 (by decide)).trans h4_18
  have h5_19 : s5.getReg .x19 = (BkzWord.mk .bkzStep u).address cfg heap := (hr5 .x19 (by decide)).trans hr4_19
  have h5_22 : s5.getReg .x22 = BitVec.ofInt 64 zCur := (hr5 .x22 (by decide)).trans h4_22
  have h5_29 : s5.getReg .x29 = BitVec.ofNat 64 heap := (hr5 .x29 (by decide)).trans h4_29
  have h5_30 : s5.getReg .x30 = s0.getReg .x30 := (hr5 .x30 (by decide)).trans h4_30
  obtain ⟨s6, hc5, hpc6, hm5, hr6_22, hr6⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 4555) (by omega)
    .x22 .x22 .x23 (by decide) p4.tail.head s5 hpc5
  have h6_22 : s6.getReg .x22 = BitVec.ofInt 64 (zCur + stepCur) := by rw [hr6_22, h5_22, h5_23]; exact bv_ofInt_add zCur stepCur
  have h6_18 : s6.getReg .x18 = (BkzWord.mk .bkzZ u).address cfg heap := (hr6 .x18 (by decide)).trans h5_18
  have h6_19 : s6.getReg .x19 = (BkzWord.mk .bkzStep u).address cfg heap := (hr6 .x19 (by decide)).trans h5_19
  have h6_23 : s6.getReg .x23 = BitVec.ofInt 64 stepCur := (hr6 .x23 (by decide)).trans h5_23
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 heap := (hr6 .x29 (by decide)).trans h5_29
  have h6_30 : s6.getReg .x30 = s0.getReg .x30 := (hr6 .x30 (by decide)).trans h5_30
  have hm06 : s6.mem = s0.mem := hm5.trans (hm4.trans hm04)
  obtain ⟨s7, hc6, hpc7, hreal7, hcf7, hr7⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 4556) (by omega)
    .x18 .x22 p4.tail.tail.head s6 hpc6 (hreal.of_mem_eq hm06) ctx.acc ⟨.bkzZ, u⟩ hZu_p h6_18
  have h7_19 : s7.getReg .x19 = (BkzWord.mk .bkzStep u).address cfg heap := (hr7 .x19).trans h6_19
  have h7_22 : s7.getReg .x22 = BitVec.ofInt 64 (zCur + stepCur) := (hr7 .x22).trans h6_22
  have h7_23 : s7.getReg .x23 = BitVec.ofInt 64 stepCur := (hr7 .x23).trans h6_23
  have h7_29 : s7.getReg .x29 = BitVec.ofNat 64 heap := (hr7 .x29).trans h6_29
  have h7_30 : s7.getReg .x30 = s0.getReg .x30 := (hr7 .x30).trans h6_30
  let words1 := updateMap words ⟨.bkzZ, u⟩ (BitVec.ofInt 64 (zCur + stepCur))
  have hreal7' : RealizesLive cfg s7 heap live cells words1 := by simpa only [words1, h6_22] using hreal7
  -- `stepNext`: SRLI x4, x23, 63; ADD x4, x4, x4; ADDI x4, x4, -1; SUB x23, x4, x23; SD x19, x23, 0
  obtain ⟨s8, hc7, hpc8, hm7, hr8_4, hr8⟩ := ex_srli (whole := bkzImage cfg) (regions := regions) (idx := 4557) (by omega)
    .x4 .x23 (by decide) 63#6 p4.tail.tail.tail.head s7 hpc7
  have h8_19 : s8.getReg .x19 = (BkzWord.mk .bkzStep u).address cfg heap := (hr8 .x19 (by decide)).trans h7_19
  have h8_22 : s8.getReg .x22 = BitVec.ofInt 64 (zCur + stepCur) := (hr8 .x22 (by decide)).trans h7_22
  have h8_23 : s8.getReg .x23 = BitVec.ofInt 64 stepCur := (hr8 .x23 (by decide)).trans h7_23
  have h8_29 : s8.getReg .x29 = BitVec.ofNat 64 heap := (hr8 .x29 (by decide)).trans h7_29
  have h8_30 : s8.getReg .x30 = s0.getReg .x30 := (hr8 .x30 (by decide)).trans h7_30
  obtain ⟨s9, hc8, hpc9, hm8, hr9_4, hr9⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 4558) (by omega)
    .x4 .x4 .x4 (by decide) p4.tail.tail.tail.tail.head s8 hpc8
  have h9_19 : s9.getReg .x19 = (BkzWord.mk .bkzStep u).address cfg heap := (hr9 .x19 (by decide)).trans h8_19
  have h9_22 : s9.getReg .x22 = BitVec.ofInt 64 (zCur + stepCur) := (hr9 .x22 (by decide)).trans h8_22
  have h9_23 : s9.getReg .x23 = BitVec.ofInt 64 stepCur := (hr9 .x23 (by decide)).trans h8_23
  have h9_29 : s9.getReg .x29 = BitVec.ofNat 64 heap := (hr9 .x29 (by decide)).trans h8_29
  have h9_30 : s9.getReg .x30 = s0.getReg .x30 := (hr9 .x30 (by decide)).trans h8_30
  obtain ⟨s10, hc9, hpc10, hm9, hr10_4, hr10⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4559) (by omega)
    .x4 .x4 (by decide) (-1) p4.tail.tail.tail.tail.tail.head s9 hpc9
  have h10_19 : s10.getReg .x19 = (BkzWord.mk .bkzStep u).address cfg heap := (hr10 .x19 (by decide)).trans h9_19
  have h10_22 : s10.getReg .x22 = BitVec.ofInt 64 (zCur + stepCur) := (hr10 .x22 (by decide)).trans h9_22
  have h10_23 : s10.getReg .x23 = BitVec.ofInt 64 stepCur := (hr10 .x23 (by decide)).trans h9_23
  have h10_29 : s10.getReg .x29 = BitVec.ofNat 64 heap := (hr10 .x29 (by decide)).trans h9_29
  have h10_30 : s10.getReg .x30 = s0.getReg .x30 := (hr10 .x30 (by decide)).trans h9_30
  obtain ⟨s11, hc10, hpc11, hm10, hr11_23, hr11⟩ := ex_sub (whole := bkzImage cfg) (regions := regions) (idx := 4560) (by omega)
    .x23 .x4 .x23 (by decide) p4.tail.tail.tail.tail.tail.tail.head s10 hpc10
  have h11_23 : s11.getReg .x23 = BitVec.ofInt 64 (stepNext stepCur) := by
    rw [hr11_23, hr10_4, hr9_4, hr8_4, h7_23, h10_23]
    exact bv_step_update hstep_small
  have h11_19 : s11.getReg .x19 = (BkzWord.mk .bkzStep u).address cfg heap := (hr11 .x19 (by decide)).trans h10_19
  have h11_22 : s11.getReg .x22 = BitVec.ofInt 64 (zCur + stepCur) := (hr11 .x22 (by decide)).trans h10_22
  have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 heap := (hr11 .x29 (by decide)).trans h10_29
  have h11_30 : s11.getReg .x30 = s0.getReg .x30 := (hr11 .x30 (by decide)).trans h10_30
  have hm7_11 : s11.mem = s7.mem := hm10.trans (hm9.trans (hm8.trans hm7))
  obtain ⟨s12, hc11, hpc12, hreal12, hcf12, hr12⟩ := ex_store_bkzWord (cfg := cfg) (regions := regions) (idx := 4561) (by omega)
    .x19 .x23 p4.tail.tail.tail.tail.tail.tail.tail.head s11 hpc11 (hreal7'.of_mem_eq hm7_11) ctx.acc ⟨.bkzStep, u⟩ hSt_p h11_19
  have h12_22 : s12.getReg .x22 = BitVec.ofInt 64 (zCur + stepCur) := (hr12 .x22).trans h11_22
  have h12_29 : s12.getReg .x29 = BitVec.ofNat 64 heap := (hr12 .x29).trans h11_29
  have h12_30 : s12.getReg .x30 = s0.getReg .x30 := (hr12 .x30).trans h11_30
  let words2 := updateMap words1 ⟨.bkzStep, u⟩ (BitVec.ofInt 64 (stepNext stepCur))
  have hreal12' : RealizesLive cfg s12 heap live cells words2 := by simpa only [words2, h11_23] using hreal12
  -- Stage 2 (`4562..4606`): `int64ToSmall`, `wide[0] := bkzSmall[0] * det[pos+u+1]`
  obtain ⟨s13, hc12, hpc13, hreal13, hcf13, h13_29', h13_30'⟩ := int64ToSmall_live (cfg := cfg) (regions := regions)
    (cur := 4562) (smallIdx := 0) (by omega) .x22 (by decide) (by decide)
    (bkzRegion_base_lt_bare cfg hβ128 .bkzScalarTmp) (bkzCell_const_lt cfg hβ128 ⟨.bkzSmall, 0⟩ hSm0_p)
    p5 s12 hpc12 h12_29 hreal12' ctx.acc
  have h13_29 : s13.getReg .x29 = BitVec.ofNat 64 heap := h13_29'.trans h12_29
  have h13_30 : s13.getReg .x30 = s0.getReg .x30 := h13_30'.trans h12_30
  let live1 := addLive live (.bkz ⟨.bkzSmall, 0⟩)
  let cells1 := updateMap cells (.bkz ⟨.bkzSmall, 0⟩) (zCur + stepCur)
  let words3 := updateMap words2 ⟨.bkzScalarTmp, 0⟩ (BitVec.ofInt 64 (zCur + stepCur))
  have hreal13' : RealizesLive cfg s13 heap live1 cells1 words3 := by
    have ht : (BitVec.ofInt 64 (zCur + stepCur)).toInt = zCur + stepCur := bv_ofInt_toInt_small hzNext_small
    simpa only [live1, cells1, words3, h12_22, ht] using hreal13
  have hcf_0_13 : ControlFrame s0 s13 heap :=
    ((((CellControl64.of_memory hm06).trans hcf7).trans (CellControl64.of_memory hm7_11)).trans hcf12).trans hcf13
  obtain ⟨s14, hc13, hpc14, hm13, hr14_18, hr14⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4576) (by omega)
    .x18 (by decide) (by decide) (BkzCellKind.bkzSmall.base cfg) (BkzCellKind.bkzSmall.stride cfg) 0
    (bkzCell_const_lt cfg hβ128 ⟨.bkzSmall, 0⟩ hSm0_p) p6 s13 hpc13 h13_29
  have h14_29 : s14.getReg .x29 = BitVec.ofNat 64 heap := (hr14 .x29 (by decide)).trans h13_29
  have h14_30 : s14.getReg .x30 = s0.getReg .x30 := (hr14 .x30 (by decide)).trans h13_30
  obtain ⟨s15, hc14, hpc15, hm14, hr15_21, hr15⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4582) (by omega)
    .x21 (by decide) (by unfold SLOT_POS; omega) p7.head s14 hpc14 h14_29 ctx.acc
  have h15_21 : s15.getReg .x21 = BitVec.ofNat 64 pos := hr15_21.trans ((congrFun hm13 _).trans ((hcf_0_13 SLOT_POS (by unfold SLOT_POS; omega)).trans hPos))
  have h15_18 : s15.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr15 .x18 (by decide)).trans hr14_18
  have h15_29 : s15.getReg .x29 = BitVec.ofNat 64 heap := (hr15 .x29 (by decide)).trans h14_29
  have h15_30 : s15.getReg .x30 = s0.getReg .x30 := (hr15 .x30 (by decide)).trans h14_30
  obtain ⟨s16, hc15, hpc16, hm15, hr16_22, hr16⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4583) (by omega)
    .x22 (by decide) (by unfold SLOT_U; omega) p7.tail.head s15 hpc15 h15_29 ctx.acc
  have h16_22 : s16.getReg .x22 = BitVec.ofNat 64 u := hr16_22.trans ((congrFun (hm14.trans hm13) _).trans ((hcf_0_13 SLOT_U (by unfold SLOT_U; omega)).trans hU))
  have h16_18 : s16.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr16 .x18 (by decide)).trans h15_18
  have h16_21 : s16.getReg .x21 = BitVec.ofNat 64 pos := (hr16 .x21 (by decide)).trans h15_21
  have h16_29 : s16.getReg .x29 = BitVec.ofNat 64 heap := (hr16 .x29 (by decide)).trans h15_29
  have h16_30 : s16.getReg .x30 = s0.getReg .x30 := (hr16 .x30 (by decide)).trans h15_30
  obtain ⟨s17, hc16, hpc17, hm16, hr17_21, hr17⟩ := ex_add (whole := bkzImage cfg) (regions := regions) (idx := 4584) (by omega)
    .x21 .x21 .x22 (by decide) p7.tail.tail.head s16 hpc16
  have h17_21 : s17.getReg .x21 = BitVec.ofNat 64 (pos + u) := by rw [hr17_21, h16_21, h16_22]; exact bv_add_nat
  have h17_18 : s17.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr17 .x18 (by decide)).trans h16_18
  have h17_29 : s17.getReg .x29 = BitVec.ofNat 64 heap := (hr17 .x29 (by decide)).trans h16_29
  have h17_30 : s17.getReg .x30 = s0.getReg .x30 := (hr17 .x30 (by decide)).trans h16_30
  obtain ⟨s18, hc17, hpc18, hm17, hr18_21, hr18⟩ := ex_addi (whole := bkzImage cfg) (regions := regions) (idx := 4585) (by omega)
    .x21 .x21 (by decide) 1 p7.tail.tail.tail.head s17 hpc17
  have h18_21 : s18.getReg .x21 = BitVec.ofNat 64 (pos + u + 1) := by rw [hr18_21, h17_21]; exact bv_add_one
  have h18_18 : s18.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr18 .x18 (by decide)).trans h17_18
  have h18_29 : s18.getReg .x29 = BitVec.ofNat 64 heap := (hr18 .x29 (by decide)).trans h17_29
  have h18_30 : s18.getReg .x30 = s0.getReg .x30 := (hr18 .x30 (by decide)).trans h17_30
  obtain ⟨s19, hc18, hpc19, hm18, hr19_19, hr19⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4586) (by omega)
    .x19 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    Kind.determinant.base Kind.determinant.stride (baseKind_base_add_16_lt .determinant) (baseKind_stride_lt .determinant) p8 s18 hpc18 h18_29 h18_21
  have h19_18 : s19.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr19 .x18 (by decide) (by decide)).trans h18_18
  have h19_29 : s19.getReg .x29 = BitVec.ofNat 64 heap := (hr19 .x29 (by decide) (by decide)).trans h18_29
  have h19_30 : s19.getReg .x30 = s0.getReg .x30 := (hr19 .x30 (by decide) (by decide)).trans h18_30
  obtain ⟨s20, hc19, hpc20, hm19, hr20_20, hr20⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4599) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) p9 s19 hpc19 h19_29
  have h20_18 : s20.getReg .x18 = (AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap := (hr20 .x18 (by decide)).trans h19_18
  have h20_19 : s20.getReg .x19 = (AnyCell.base ⟨.determinant, pos + u + 1⟩).pointer cfg heap := (hr20 .x19 (by decide)).trans hr19_19
  have h20_29 : s20.getReg .x29 = BitVec.ofNat 64 heap := (hr20 .x29 (by decide)).trans h19_29
  have h20_30 : s20.getReg .x30 = s0.getReg .x30 := (hr20 .x30 (by decide)).trans h19_30
  have hm13_20 : s20.mem = s13.mem := hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13)))))
  have hreal20 := hreal13'.of_mem_eq hm13_20
  have hnat1 : HasNativeBase cells1 sState := hnat.of_nonWideEq BaseNonWideEq.update_bkz
  let m1 := Digit32Cell.usedLength s20 ((AnyCell.bkz ⟨.bkzSmall, 0⟩).pointer cfg heap)
  let n1 := Digit32Cell.usedLength s20 ((AnyCell.base ⟨.determinant, pos + u + 1⟩).pointer cfg heap)
  have hm1_le : m1 ≤ 2 := (hreal20.cellValid (.bkz ⟨.bkzSmall, 0⟩) hSm0_p (Or.inr rfl)).1.fits
  have hD_lt_nat := det_natAbs_lt_limb ctx.kLe ctx.boundary ⟨pos + u + 1, by have := ctx.stopLe; omega⟩
  have hn1_le : n1 ≤ L := by
    apply hreal20.usedLength_le hD_p trivial hL_pos
    rw [hnat1.det_eq (pos + u + 1) (by have := ctx.stopLe; omega)]; exact hD_lt_nat
  obtain ⟨s21, ms1, mc1, hmul, hms1, hmc1⟩ := call_mul_live (cfg := cfg) (regions := regions) (caller := 4605) (by omega)
    p10.head s20 hpc20 hreal20 ctx.acc (.bkz ⟨.bkzSmall, 0⟩) (.base ⟨.determinant, pos + u + 1⟩) (.base ⟨.wide, 0⟩)
    hSm0_p (Or.inr rfl) hD_p trivial hW0_p (by intro h; cases h) (by intro h; cases h) h20_18 h20_19 hr20_20 m1 n1 rfl rfl (by change m1 + n1 ≤ 26584; omega)
  have h21_29 : s21.getReg .x29 = BitVec.ofNat 64 heap := (hmul.registers .x29 (Or.inl rfl)).trans h20_29
  have h21_30 : s21.getReg .x30 = s0.getReg .x30 := (hmul.registers .x30 (Or.inr rfl)).trans h20_30
  let cells2 := updateMap cells1 (.base ⟨.wide, 0⟩) (D * (zCur + stepCur))
  have hreal21 : RealizesLive cfg s21 heap live1 cells2 words3 := by
    have heq : cells1 (.bkz ⟨.bkzSmall, 0⟩) * cells1 (.base ⟨.determinant, pos + u + 1⟩) = D * (zCur + stepCur) := by
      rw [hnat1.det_eq (pos + u + 1) (by have := ctx.stopLe; omega)]
      simp only [cells1, updateMap, ↓reduceIte]; unfold D blockD1; ring
    simpa only [cells2, heq, addLive] using hmul.realizes
  have hcf_0_21 : ControlFrame s0 s21 heap := (hcf_0_13.trans (CellControl64.of_memory hm13_20)).trans hmul.controls
  -- Stage 3 (`4606..4634`): `wide[1] := wide[0] + bkzC[u]`; `JAL IDX_ENUM_TEST_N`
  obtain ⟨s22, hc21, hpc22, hm21, hr22_18, hr22⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4606) (by omega)
    .x18 (by decide) (by decide) Kind.wide.base Kind.wide.stride 0 (baseCell_const_lt ⟨.wide, 0⟩ (by change 0 < 4; omega)) p11 s21 hmul.pc h21_29
  have h22_29 : s22.getReg .x29 = BitVec.ofNat 64 heap := (hr22 .x29 (by decide)).trans h21_29
  have h22_30 : s22.getReg .x30 = s0.getReg .x30 := (hr22 .x30 (by decide)).trans h21_30
  obtain ⟨s23, hc22, hpc23, hm22, hr23_21, hr23⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4612) (by omega)
    .x21 (by decide) (by unfold SLOT_U; omega) p12.head s22 hpc22 h22_29 ctx.acc
  have h23_21 : s23.getReg .x21 = BitVec.ofNat 64 u := hr23_21.trans ((congrFun hm21 _).trans ((hcf_0_21 SLOT_U (by unfold SLOT_U; omega)).trans hU))
  have h23_18 : s23.getReg .x18 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr23 .x18 (by decide)).trans hr22_18
  have h23_29 : s23.getReg .x29 = BitVec.ofNat 64 heap := (hr23 .x29 (by decide)).trans h22_29
  have h23_30 : s23.getReg .x30 = s0.getReg .x30 := (hr23 .x30 (by decide)).trans h22_30
  obtain ⟨s24, hc23, hpc24, hm23, hr24_19, hr24⟩ := ex_loadCellPtrReg (whole := bkzImage cfg) (regions := regions) (start := 4613) (by omega)
    .x19 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (BkzCellKind.bkzC.base cfg) (BkzCellKind.bkzC.stride cfg)
    (bkzRegion_base_add_16_lt cfg hβ128 .bkzC) (bkzCellKind_stride_lt cfg hβ128 .bkzC) p13 s23 hpc23 h23_29 h23_21
  have h24_18 : s24.getReg .x18 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr24 .x18 (by decide) (by decide)).trans h23_18
  have h24_29 : s24.getReg .x29 = BitVec.ofNat 64 heap := (hr24 .x29 (by decide) (by decide)).trans h23_29
  have h24_30 : s24.getReg .x30 = s0.getReg .x30 := (hr24 .x30 (by decide) (by decide)).trans h23_30
  obtain ⟨s25, hc24, hpc25, hm24, hr25_20, hr25⟩ := ex_loadCellPtrConst (whole := bkzImage cfg) (regions := regions) (start := 4626) (by omega)
    .x20 (by decide) (by decide) Kind.wide.base Kind.wide.stride 1 (baseCell_const_lt ⟨.wide, 1⟩ (by change 1 < 4; omega)) p14 s24 hpc24 h24_29
  have h25_18 : s25.getReg .x18 = (AnyCell.base ⟨.wide, 0⟩).pointer cfg heap := (hr25 .x18 (by decide)).trans h24_18
  have h25_19 : s25.getReg .x19 = (AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap := (hr25 .x19 (by decide)).trans hr24_19
  have h25_29 : s25.getReg .x29 = BitVec.ofNat 64 heap := (hr25 .x29 (by decide)).trans h24_29
  have h25_30 : s25.getReg .x30 = s0.getReg .x30 := (hr25 .x30 (by decide)).trans h24_30
  have hm21_25 : s25.mem = s21.mem := hm24.trans (hm23.trans (hm22.trans hm21))
  have hreal25 := hreal21.of_mem_eq hm21_25
  have hc2_Cu : cells2 (.bkz ⟨.bkzC, u⟩) = C := by
    have hne : AnyCell.bkz ⟨.bkzC, u⟩ ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := by intro h; cases h
    simp only [cells2, cells1, updateMap, reduceCtorEq, hne, ↓reduceIte]; exact hCu
  let m2 := Digit32Cell.usedLength s25 ((AnyCell.base ⟨.wide, 0⟩).pointer cfg heap)
  let n2 := Digit32Cell.usedLength s25 ((AnyCell.bkz ⟨.bkzC, u⟩).pointer cfg heap)
  have hm2_le : m2 ≤ L + 2 := by
    apply hreal25.usedLength_le hW0_p trivial (by omega)
    simp only [cells2, updateMap, ↓reduceIte, Int.natAbs_mul]
    have hzn : (zCur + stepCur).natAbs < 2 ^ 64 := by
      rw [Int.abs_eq_natAbs] at hzNext_small
      have : (zCur + stepCur).natAbs < 2 ^ 60 := by exact_mod_cast hzNext_small
      omega
    calc D.natAbs * (zCur + stepCur).natAbs < 2 ^ (32 * L) * 2 ^ 64 := Nat.mul_lt_mul'' hD_lt_nat hzn
      _ = 2 ^ (32 * (L + 2)) := by rw [← Nat.pow_add, show 32 * L + 64 = 32 * (L + 2) by ring]
  have hn2_le : n2 ≤ L + 2 := hreal25.usedLength_le hCu_p (Or.inl hLiveCu) (by omega) (by rw [hc2_Cu]; exact hC_nat)
  obtain ⟨s26, cAdd, hadd, hcAdd⟩ := call_add_sub_live (cfg := cfg) (regions := regions) false (caller := 4632) (by omega)
    p15.head s25 hpc25 hreal25 ctx.acc (.base ⟨.wide, 0⟩) (.bkz ⟨.bkzC, u⟩) (.base ⟨.wide, 1⟩)
    hW0_p trivial hCu_p (Or.inl hLiveCu) hW1_p (by intro h; cases h) (by intro h; cases h) h25_18 h25_19 hr25_20 m2 n2 rfl rfl (by change max m2 n2 + 1 ≤ 26584; omega)
  obtain ⟨s27, hc26, hpc27, hm26, hr27⟩ := ex_jal_x0 (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_ENUM_TEST_N; omega) p15.tail.head s26 hadd.pc
  let cells3 := updateMap cells2 (.base ⟨.wide, 1⟩) (D * (zCur + stepCur) + C)
  have hcps_1 := (((((hc0.trans hc1).trans hc2).trans hc3).trans ((hc4.trans hc5).trans hc6)).trans
    ((((hc7.trans hc8).trans hc9).trans hc10).trans hc11))
  have hcps_2 := (hc12.trans ((((((hc13.trans hc14).trans hc15).trans hc16).trans hc17).trans (hc18.trans hc19)).trans hmul.execution)).trans
    (((((hc21.trans hc22).trans hc23).trans hc24).trans hadd.execution).trans hc26)
  have hmul_b : 14 * m1 * n1 ≤ 28 * L := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 14 hm1_le) hn1_le; omega
  refine ⟨s27, _, _, live1, cells3, words3, hcps_1.trans hcps_2,
    by unfold blk14CyclesBound; change _ ≤ 70 * L + 420; omega,
    by unfold blk14CyclesBound; change _ ≤ 70 * L + 420; omega, hpc27, ?_,
    fun _ h => Or.inl h, (BaseNonWideEq.update_bkz.trans BaseNonWideEq.update_wide).trans BaseNonWideEq.update_wide,
    by simp only [cells3, updateMap, ↓reduceIte]; rfl,
    fun bc hne => by
      have h : AnyCell.bkz bc ≠ AnyCell.bkz ⟨.bkzSmall, 0⟩ := fun heq => hne (AnyCell.bkz.inj heq)
      simp only [cells3, cells2, cells1, updateMap, reduceCtorEq, h, ↓reduceIte],
    by
      have h1 : (⟨.bkzZ, u⟩ : BkzWord) ≠ ⟨.bkzScalarTmp, 0⟩ := by intro h; cases h
      have h2 : (⟨.bkzZ, u⟩ : BkzWord) ≠ ⟨.bkzStep, u⟩ := by intro h; cases h
      simp only [words3, words2, words1, updateMap, h1, h2, ↓reduceIte],
    by
      have h1 : (⟨.bkzStep, u⟩ : BkzWord) ≠ ⟨.bkzScalarTmp, 0⟩ := by intro h; cases h
      simp only [words3, words2, updateMap, h1, ↓reduceIte],
    fun bw h1 h2 h3 => by
      have h4 : bw ≠ ⟨.bkzScalarTmp, 0⟩ := fun heq => h3 (by rw [heq])
      simp only [words3, words2, words1, updateMap, h1, h2, h4, ↓reduceIte],
    ((hcf_0_21.trans (CellControl64.of_memory hm21_25)).trans hadd.controls).trans (CellControl64.of_memory hm26),
    ((hr27 .x29).trans ((hadd.registers .x29 (Or.inl rfl)).trans h25_29)).trans h29.symm,
    (hr27 .x30).trans ((hadd.registers .x30 (Or.inr rfl)).trans h25_30)⟩
  have heq : cells2 (.base ⟨.wide, 0⟩) + cells2 (.bkz ⟨.bkzC, u⟩) = D * (zCur + stepCur) + C := by
    rw [hc2_Cu]; simp [cells2, updateMap]
  simpa only [cells3, heq, addLive, Bool.false_eq_true, ↓reduceIte] using hadd.realizes.of_mem_eq hm26

/-! ### Block 15: `blk15_enumDone` (`4634..4637`) -/

theorem blk15_enumDone_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState) (found : Bool)
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_DONE)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hFd : s0.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 (if found then 1 else 0)) :
    ∃ t bs, Cps (bkzImage cfg) regions s0 t bs bs ∧ bs ≤ 3 ∧
      t.pc = pcAt (if found then IDX_INSERT_COPY_NEG else IDX_NO_IMPROVE) ∧
      t.mem = s0.mem ∧
      t.getReg .x29 = s0.getReg .x29 ∧ t.getReg .x30 = s0.getReg .x30 := by
  have hslices := (bkzBlockSlices cfg).b15
  unfold blk15_enumDone at hslices
  have ⟨p0, hslices⟩ := hslices.seq_cons_eq (next := 4635) (by unfold IDX_ENUM_DONE; rfl)
  have ⟨p1, _⟩ := hslices.seq_cons_eq (next := 4637) (by rw [len_gateNe])
  obtain ⟨s1, hc0, hpc1, hm0, hr1_21, hr1⟩ := ex_load_slot (cfg := cfg) (regions := regions) (idx := 4634) (by omega)
    .x21 (by decide) (by unfold SLOT_FOUND; omega) p0.head s0 hpc h29 ctx.acc
  have h1_21 : s1.getReg .x21 = BitVec.ofNat 64 (if found then 1 else 0) := hr1_21.trans hFd
  obtain ⟨s2, gs, hc1, hgs, hpc2, hm1, hr2⟩ := gateNe_at (whole := bkzImage cfg) (regions := regions)
    (by omega) (by unfold IDX_NO_IMPROVE; omega) .x21 .x0 p1 s1 hpc1
  have hpc_eq : s2.pc = pcAt (if found then IDX_INSERT_COPY_NEG else IDX_NO_IMPROVE) := by
    cases found
    · have h0 : s1.getReg .x21 = s1.getReg .x0 := by rw [h1_21, getReg_x0]; rfl
      simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte] at hpc2; exact hpc2
    · have h1 : s1.getReg .x21 ≠ s1.getReg .x0 := by rw [h1_21, getReg_x0]; decide
      simp only [ne_eq, h1, not_false_eq_true, ↓reduceIte] at hpc2; exact hpc2
  have hgs_le : gs ≤ 2 := by rw [hgs]; split_ifs <;> omega
  exact ⟨s2, _, hc0.trans hc1, by omega, hpc_eq, hm1.trans hm0,
    ((hr2 .x29).trans ((hr1 .x29 (by decide)).trans h29)).trans h29.symm,
    (hr2 .x30).trans (hr1 .x30 (by decide))⟩


/-! ## Section 3: Exact Enumeration Tree Induction (`zigzagSubtree_at`, `symSubtree_at`) and Master Theorem `bkz_enum_at` -/

/-- Uniform per-node cycle overhead constant covering every block transition in the enumeration tree. -/
def enumNodeCycles (cfg : BkzConfig) : Nat :=
  blk07CyclesBound cfg + blk08CyclesBound cfg + blk09CyclesBound cfg +
  blk10CyclesBound cfg + blk13CyclesBound cfg + blk14CyclesBound cfg + 120

/-- Total step and cycle bound for blocks `3..15` (`bkz_compute_weights` through `bkz_enum_done`). -/
def enumCyclesBound (cfg : BkzConfig) : Nat :=
  blk03CyclesBound cfg + blk04CyclesBound cfg +
  3 * enumNodeCycles cfg * maxEnumNodes 2 cfg.beta + 64

private theorem blockTailSum_update_self {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) (z : Fin (stop - pos) → Int)
    (u : Fin (stop - pos)) (v : Int) :
    blockTailSum sState pos stop hstop (Function.update z u v) u =
      blockTailSum sState pos stop hstop z u :=
  blockTailSum_congr_suffix sState pos stop hstop u fun t ht => by
    have hne : t ≠ u := Fin.ne_of_gt ht
    simp [Function.update, hne]

private theorem blockNumer_update_self {n m : Nat} (sState : Hex.Internal.LLLState n m)
    (pos stop : Nat) (hstop : stop ≤ n) (z : Fin (stop - pos) → Int)
    (u : Fin (stop - pos)) (v : Int) :
    blockNumer sState pos stop hstop (Function.update z u v) u =
      blockD1 sState pos stop hstop u * v + blockTailSum sState pos stop hstop z u := by
  unfold blockNumer
  rw [Function.update_self, blockTailSum_update_self]

/-- Any interval `[lo, hi]` whose endpoints satisfy the RV64IM level-`u` cleared-norm bound has
at most `levelBranchBound 2 u` integer points. -/
private theorem rv_level_branch_count {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (u : Fin (stop - pos)) (z : Fin (stop - pos) → Int) {lo hi : Int} (hle : lo ≤ hi)
    (hlo : rvWeight sState pos stop ctx.stopLe u *
        (blockD1 sState pos stop ctx.stopLe u * lo + blockTailSum sState pos stop ctx.stopLe z u) ^ 2 ≤
      rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop))
    (hhi : rvWeight sState pos stop ctx.stopLe u *
        (blockD1 sState pos stop ctx.stopLe u * hi + blockTailSum sState pos stop ctx.stopLe z u) ^ 2 ≤
      rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop)) :
    (hi - lo).toNat + 1 ≤ levelBranchBound 2 u.val := by
  have hs_ge2 := ctx.s_ge_two
  have htel := rvTelFactor_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe
  have hconv : ∀ v : Int,
      rvWeight sState pos stop ctx.stopLe u *
        (blockD1 sState pos stop ctx.stopLe u * v + blockTailSum sState pos stop ctx.stopLe z u) ^ 2 ≤
      rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) →
      |((v : ℝ) + ∑ t ∈ Finset.Ioi u,
        ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
          ⟨pos + t.val, by have := ctx.stopLe; omega⟩
          ⟨pos + u.val, by have := ctx.stopLe; omega⟩ : Rat) : ℝ) * (z t : ℝ))| ≤
      Real.sqrt ((2 : ℝ) ^ u.val) := by
    intro v hv
    let zv := Function.update z u v
    have hterm : blockWeight sState pos stop ctx.stopLe u *
        (blockNumer sState pos stop ctx.stopLe zv u) ^ 2 ≤
      blockWeight sState pos stop ctx.stopLe ⟨0, by omega⟩ *
        (blockD1 sState pos stop ctx.stopLe ⟨0, by omega⟩) ^ 2 := by
      rw [blockNumer_update_self, ← rvTelFactor_mul_rvWeight, ← rvTelFactor_mul_rvWeight, mul_assoc, mul_assoc]
      have hmul := mul_le_mul_of_nonneg_left hv htel.le
      rw [rvClearedNorm_unit0 sState ctx.boundary.valid ctx.boundary.independent pos stop (by omega) ctx.stopLe] at hmul
      exact hmul
    have hcb := level_shifted_coord_bound sState ctx.boundary.valid ctx.boundary.independent
      (δ := 3 / 4) (by norm_num) (by norm_num) ctx.reduced pos stop (by omega) ctx.stopLe zv u hterm
    have hα_eq : (((1 : Rat) / ((3 : Rat) / 4 - 1 / 4) : Rat) : ℝ) = 2 := by norm_num
    dsimp only at hcb
    rw [hα_eq] at hcb
    have hzv_u : zv u = v := Function.update_self u v z
    have hsum_eq : ∑ t ∈ Finset.Ioi u,
        ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
          ⟨pos + t.val, by have := ctx.stopLe; omega⟩
          ⟨pos + u.val, by have := ctx.stopLe; omega⟩ : Rat) : ℝ) * (zv t : ℝ) =
      ∑ t ∈ Finset.Ioi u,
        ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs sState.b)
          ⟨pos + t.val, by have := ctx.stopLe; omega⟩
          ⟨pos + u.val, by have := ctx.stopLe; omega⟩ : Rat) : ℝ) * (z t : ℝ) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hne : t ≠ u := Fin.ne_of_gt (Finset.mem_Ioi.mp ht)
      simp [zv, Function.update, hne]
    rw [hzv_u, hsum_eq] at hcb
    exact hcb
  have hlo' := hconv lo hlo
  have hhi' := hconv hi hhi
  have hcnt := int_interval_count_le (Real.sqrt_nonneg ((2 : ℝ) ^ u.val)) hlo' hhi' hle
  rw [levelBranchBound_eq_floor (α := 2) (by norm_num) u.val]
  simpa only [Rat.cast_ofNat] using hcnt

/-- Semantic incumbent tracked through blocks `6..15`. -/
structure EnumIncumbent {k : Nat} (sState : Hex.Internal.LLLState k k) (pos stop : Nat)
    (hstop : stop ≤ k) where
  found : Bool
  bestZ : Fin (stop - pos) → Int
  bestZ_ne : bestZ ≠ 0
  bestZ_le_init : rvClearedNorm sState pos stop hstop bestZ ≤
    rvClearedNorm sState pos stop hstop (blockUnit0 pos stop)
  bestZ_lt_of_found : found = true →
    rvClearedNorm sState pos stop hstop bestZ <
    rvClearedNorm sState pos stop hstop (blockUnit0 pos stop)
  bestZ_eq_of_not_found : found = false → bestZ = blockUnit0 pos stop

def EnumIncumbent.norm {k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    {hstop : stop ≤ k} (inc : EnumIncumbent sState pos stop hstop) : Int :=
  rvClearedNorm sState pos stop hstop inc.bestZ

def EnumIncumbent.budget {k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    {hstop : stop ≤ k} (inc : EnumIncumbent sState pos stop hstop) : Int :=
  inc.norm - 1

theorem EnumIncumbent.norm_pos {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (inc : EnumIncumbent sState pos stop ctx.stopLe) : 0 < inc.norm :=
  rvClearedNorm_pos_of_ne_zero sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe inc.bestZ_ne

theorem EnumIncumbent.budget_nonneg {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (inc : EnumIncumbent sState pos stop ctx.stopLe) : 0 ≤ inc.budget := by
  unfold EnumIncumbent.budget; have := inc.norm_pos ctx; omega

theorem EnumIncumbent.budget_lt_pow {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (inc : EnumIncumbent sState pos stop ctx.stopLe) :
    inc.budget < (2 : Int) ^ (32 * ((stop - pos + 1) * detLimbBound cfg)) := by
  have hib := rvInitNorm_bounds ctx.kLe ctx.posLt ctx.stopLe ctx.boundary
  have hinit_eq := rvClearedNorm_unit0 sState ctx.boundary.valid ctx.boundary.independent pos stop
    (by have := ctx.s_ge_two; omega) ctx.stopLe
  have hle := inc.bestZ_le_init
  unfold EnumIncumbent.budget EnumIncumbent.norm
  linarith

/-- Initial incumbent (`e_0`, `found = false`). -/
def EnumIncumbent.init {k : Nat} (sState : Hex.Internal.LLLState k k) (pos stop : Nat)
    (hpos : pos < stop) (hstop : stop ≤ k) : EnumIncumbent sState pos stop hstop where
  found := false
  bestZ := blockUnit0 pos stop
  bestZ_ne := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [blockUnit0] at h0
  bestZ_le_init := le_rfl
  bestZ_lt_of_found := fun h => Bool.noConfusion h
  bestZ_eq_of_not_found := fun _ => rfl

/-- Improved incumbent when a strictly shorter nonzero vector `z'` beats `inc.budget`. -/
def EnumIncumbent.improve {k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    {hstop : stop ≤ k} (inc : EnumIncumbent sState pos stop hstop)
    (z' : Fin (stop - pos) → Int) (hz'_ne : z' ≠ 0)
    (hle : rvClearedNorm sState pos stop hstop z' ≤ inc.budget) : EnumIncumbent sState pos stop hstop where
  found := true
  bestZ := z'
  bestZ_ne := hz'_ne
  bestZ_le_init := by
    have h1 := inc.bestZ_le_init
    unfold EnumIncumbent.budget EnumIncumbent.norm at hle
    omega
  bestZ_lt_of_found := fun _ => by
    have h1 := inc.bestZ_le_init
    unfold EnumIncumbent.budget EnumIncumbent.norm at hle
    omega
  bestZ_eq_of_not_found := fun h => Bool.noConfusion h

/-- Cells and words guaranteed unchanged across any enumeration subtree rooted at level `≤ u`. -/
structure EnumFrame (s u : Nat) (cells0 cells1 : AnyCell → Int)
    (words0 words1 : BkzWord → Word) : Prop where
  baseNonWide : BaseNonWideEq cells0 cells1
  bkzW : ∀ v < s, cells1 (.bkz ⟨.bkzW, v⟩) = cells0 (.bkz ⟨.bkzW, v⟩)
  bkzC_gt : ∀ v, u < v → cells1 (.bkz ⟨.bkzC, v⟩) = cells0 (.bkz ⟨.bkzC, v⟩)
  bkzPartial_gt : ∀ v, u < v → cells1 (.bkz ⟨.bkzPartial, v⟩) = cells0 (.bkz ⟨.bkzPartial, v⟩)
  persist : PersistEq words0 words1
  words_gt : ∀ bw : BkzWord,
    (bw.kind = .bkzZ ∨ bw.kind = .bkzMode ∨ bw.kind = .bkzStep) → u < bw.index →
    words1 bw = words0 bw

theorem EnumFrame.refl (s u : Nat) (cells : AnyCell → Int) (words : BkzWord → Word) :
    EnumFrame s u cells cells words words :=
  ⟨BaseNonWideEq.refl cells, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    PersistEq.refl words, fun _ _ _ => rfl⟩

theorem EnumFrame.trans {s u : Nat} {c0 c1 c2 : AnyCell → Int} {w0 w1 w2 : BkzWord → Word}
    (h1 : EnumFrame s u c0 c1 w0 w1) (h2 : EnumFrame s u c1 c2 w1 w2) :
    EnumFrame s u c0 c2 w0 w2 :=
  ⟨h1.baseNonWide.trans h2.baseNonWide,
    fun v hv => (h2.bkzW v hv).trans (h1.bkzW v hv),
    fun v hv => (h2.bkzC_gt v hv).trans (h1.bkzC_gt v hv),
    fun v hv => (h2.bkzPartial_gt v hv).trans (h1.bkzPartial_gt v hv),
    h1.persist.trans h2.persist,
    fun bw hk hi => (h2.words_gt bw hk hi).trans (h1.words_gt bw hk hi)⟩

theorem EnumFrame.weaken {s u₁ u₂ : Nat} (hle : u₁ ≤ u₂)
    {c0 c1 : AnyCell → Int} {w0 w1 : BkzWord → Word}
    (h : EnumFrame s u₁ c0 c1 w0 w1) : EnumFrame s u₂ c0 c1 w0 w1 :=
  ⟨h.baseNonWide, h.bkzW, fun v hv => h.bkzC_gt v (by omega),
    fun v hv => h.bkzPartial_gt v (by omega), h.persist,
    fun bw hk hi => h.words_gt bw hk (by omega)⟩

/-- Common machine-state invariant at level `u` across `ENTER`, `TEST_N`, and `BACKTRACK`. -/
structure EnumCommonInv {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (u topNz : Nat) (z : Fin (stop - pos) → Int)
    (inc : EnumIncumbent sState pos stop ctx.stopLe)
    (live : BkzCell → Prop) (cells : AnyCell → Int) (words : BkzWord → Word)
    (st : State) : Prop where
  realizes : RealizesLive cfg st heap live cells words
  nat : HasNativeBase cells sState
  liveW : ∀ v < stop - pos, live ⟨.bkzW, v⟩
  liveBud : live ⟨.bkzBudget, 0⟩
  liveP : live ⟨.bkzPartial, u + 1⟩
  valW : ∀ v : Fin (stop - pos), cells (.bkz ⟨.bkzW, v.val⟩) = rvWeight sState pos stop ctx.stopLe v
  valBud : cells (.bkz ⟨.bkzBudget, 0⟩) = inc.budget
  valP : cells (.bkz ⟨.bkzPartial, u + 1⟩) = rvSuffixNorm sState pos stop ctx.stopLe (u + 1) z
  pLeInit : rvSuffixNorm sState pos stop ctx.stopLe (u + 1) z ≤
    rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop)
  valBestZ : ∀ v : Fin (stop - pos), words ⟨.bkzBestZ, v.val⟩ = BitVec.ofInt 64 (inc.bestZ v)
  valZ_gt : ∀ t : Fin (stop - pos), u < t.val → words ⟨.bkzZ, t.val⟩ = BitVec.ofInt 64 (z t)
  slotPos : st.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos
  slotS : st.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos)
  slotFound : st.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 (if inc.found then 1 else 0)
  slotU : st.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 u
  slotTop : st.getMem (slotAddress heap SLOT_TOP_NZ) = BitVec.ofNat 64 topNz
  reg29 : st.getReg .x29 = BitVec.ofNat 64 heap

private theorem EnumCommonInv.p_lt_pow {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u topNz : Nat} {sState : Hex.Internal.LLLState k k}
    {ctx : EnumCtx cfg regions heap k pos stop sState}
    {z : Fin (stop - pos) → Int} {inc : EnumIncumbent sState pos stop ctx.stopLe}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word} {st : State}
    (inv : EnumCommonInv ctx u topNz z inc live cells words st) :
    rvSuffixNorm sState pos stop ctx.stopLe (u + 1) z <
      (2 : Int) ^ (32 * ((stop - pos + 1) * detLimbBound cfg)) := by
  have hib := rvInitNorm_bounds ctx.kLe ctx.posLt ctx.stopLe ctx.boundary
  have hinit_eq := rvClearedNorm_unit0 sState ctx.boundary.valid ctx.boundary.independent pos stop
    (by have := ctx.s_ge_two; omega) ctx.stopLe
  linarith [inv.pLeInit]

private theorem EnumCommonInv.z_gt_42 {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u topNz : Nat} {sState : Hex.Internal.LLLState k k}
    {ctx : EnumCtx cfg regions heap k pos stop sState}
    {z : Fin (stop - pos) → Int} {inc : EnumIncumbent sState pos stop ctx.stopLe}
    {live : BkzCell → Prop} {cells : AnyCell → Int} {words : BkzWord → Word} {st : State}
    (inv : EnumCommonInv ctx u topNz z inc live cells words st) :
    ∀ t : Fin (stop - pos), u < t.val → |z t| < (2 : Int) ^ 42 :=
  fun t ht => suffix_coord_lt_two_pow_42 ctx (u + 1) z inv.pLeInit t (by omega)

/-- Helper bound: `|D * v + C|.natAbs < 2 ^ (32 * (L + 2))` when `|v| < 2^48` and `|C| ≤ 36 * 2^42 * D`. -/
private theorem numer_natAbs_lt_limb {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState) (hus : u < stop - pos)
    {v C : Int}
    (hv : |v| ≤ (2 : Int) ^ 48)
    (hC : 2 * |C| ≤ 36 * (2 : Int) ^ 42 * blockD1 sState pos stop ctx.stopLe ⟨u, hus⟩) :
    (blockD1 sState pos stop ctx.stopLe ⟨u, hus⟩ * v + C).natAbs <
      2 ^ (32 * (detLimbBound cfg + 2)) := by
  let D := blockD1 sState pos stop ctx.stopLe ⟨u, hus⟩
  have hD_pos : 0 < D := blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe ⟨u, hus⟩
  have hD_lt_nat : D.natAbs < 2 ^ (32 * detLimbBound cfg) :=
    det_natAbs_lt_limb ctx.kLe ctx.boundary ⟨pos + u + 1, by have := ctx.stopLe; omega⟩
  have hD_lt : D < (2 : Int) ^ (32 * detLimbBound cfg) := by
    have : (D.natAbs : Int) < ((2 ^ (32 * detLimbBound cfg) : Nat) : Int) := by exact_mod_cast hD_lt_nat
    rw [Int.natAbs_of_nonneg hD_pos.le] at this; exact_mod_cast this
  have hDv : |D * v| ≤ D * (2 : Int) ^ 48 := by
    rw [abs_mul, abs_of_pos hD_pos]; exact mul_le_mul_of_nonneg_left hv hD_pos.le
  have habs : |D * v + C| < (2 : Int) ^ (32 * (detLimbBound cfg + 2)) := by
    have h1 : |D * v + C| ≤ |D * v| + |C| := abs_add_le _ _
    have h2 : |D * v| + |C| < D * (2 : Int) ^ 64 := by
      have hC2 : |C| ≤ 18 * (2 : Int) ^ 42 * D := by omega
      have hsum : |D * v| + |C| ≤ D * ((2 : Int) ^ 48 + 18 * (2 : Int) ^ 42) := by linarith
      exact lt_of_le_of_lt hsum (mul_lt_mul_of_pos_left (by norm_num) hD_pos)
    have h3 : D * (2 : Int) ^ 64 < (2 : Int) ^ (32 * detLimbBound cfg) * (2 : Int) ^ 64 :=
      mul_lt_mul_of_pos_right hD_lt (by positivity)
    have h4 : (2 : Int) ^ (32 * detLimbBound cfg) * (2 : Int) ^ 64 =
        (2 : Int) ^ (32 * (detLimbBound cfg + 2)) := by
      rw [← pow_add, show 32 * detLimbBound cfg + 64 = 32 * (detLimbBound cfg + 2) by ring]
    linarith
  have hcast : ((D * v + C).natAbs : Int) < ((2 ^ (32 * (detLimbBound cfg + 2)) : Nat) : Int) := by
    rw [← Int.abs_eq_natAbs]; exact_mod_cast habs
  exact_mod_cast hcast

private theorem maxEnumNodes_two_one : maxEnumNodes 2 1 = 4 := by
  have h0 : maxEnumNodes 2 0 = 1 := rfl
  have hnum : (2 : Rat).num.toNat = 2 := by decide
  have hden : (2 : Rat).den = 1 := by decide
  have hsq : Nat.sqrt 4 = 2 := Nat.sqrt_eq 2
  change 1 + levelBranchBound 2 0 * maxEnumNodes 2 0 = 4
  rw [h0, levelBranchBound, hnum, hden]
  simp only [pow_zero, mul_one, Nat.div_one, hsq]

/-- Recursive hypothesis signature for `zigzagSubtree_at` at a child level `u`. -/
private def ZigzagSubtreeSpec {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState) (u : Nat) : Prop :=
  ∀ (hus : u < stop - pos) (topNz : Nat) (hu_top : u < topNz) (htop_s : topNz < stop - pos)
    (z : Fin (stop - pos) → Int)
    (hz_nz : ∃ t : Fin (stop - pos), u < t.val ∧ z t ≠ 0)
    (inc : EnumIncumbent sState pos stop ctx.stopLe)
    (live : BkzCell → Prop) (cells : AnyCell → Int) (words : BkzWord → Word)
    (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_ENTER)
    (inv : EnumCommonInv ctx u topNz z inc live cells words s0),
    ∃ t bs bc inc' live' cells' words',
      Cps (bkzImage cfg) regions s0 t bs bc ∧
      bs ≤ 3 * enumNodeCycles cfg * maxEnumNodes 2 (u + 1) - enumNodeCycles cfg ∧
      bc ≤ 3 * enumNodeCycles cfg * maxEnumNodes 2 (u + 1) - enumNodeCycles cfg ∧
      t.pc = pcAt IDX_ENUM_BACKTRACK ∧
      EnumCommonInv ctx u topNz z inc' live' cells' words' t ∧
      EnumFrame (stop - pos) u cells cells' words words' ∧
      (∀ bc : BkzCell, live bc → live' bc) ∧
      SlotsBelowEq heap 53 s0 t ∧
      t.getReg .x30 = s0.getReg .x30 ∧
      inc'.norm ≤ inc.norm ∧
      (∀ w : Fin (stop - pos) → Int,
        (∀ t : Fin (stop - pos), u < t.val → w t = z t) →
        inc'.norm ≤ rvClearedNorm sState pos stop ctx.stopLe w)

/-- Inner zigzag coordinate loop at level `u' + 1`, proved by induction on remaining fuel `fuel`
where `m + fuel = levelBranchBound 2 (u' + 1)`. -/
private theorem zigzagLoop_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u' : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (hu1s : u' + 1 < stop - pos) (topNz : Nat) (hu_top : u' + 1 < topNz) (htop_s : topNz < stop - pos)
    (z : Fin (stop - pos) → Int)
    (hz_nz : ∃ t : Fin (stop - pos), u' + 1 < t.val ∧ z t ≠ 0)
    (hChild : ZigzagSubtreeSpec ctx u')
    (fuel : Nat) :
    ∀ (m : Nat) (hm_eq : m + fuel = levelBranchBound 2 (u' + 1))
      (inc : EnumIncumbent sState pos stop ctx.stopLe)
      (live : BkzCell → Prop) (cells : AnyCell → Int) (words : BkzWord → Word)
      (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_TEST_N)
      (inv : EnumCommonInv ctx (u' + 1) topNz z inc live cells words s0)
      (hLiveC : live ⟨.bkzC, u' + 1⟩)
      (hValC : cells (.bkz ⟨.bkzC, u' + 1⟩) = blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩)
      (hMode : words ⟨.bkzMode, u' + 1⟩ = BitVec.ofNat 64 1)
      (hZcur : words ⟨.bkzZ, u' + 1⟩ = BitVec.ofInt 64
        (zzVal (z0_rv (blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩) (blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩))
               (s0_rv (blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩) (blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩)) m))
      (hScur : words ⟨.bkzStep, u' + 1⟩ = BitVec.ofInt 64
        (zzStep (s0_rv (blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩) (blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩)) m))
      (hW1 : cells (.base ⟨.wide, 1⟩) =
        blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩ *
          zzVal (z0_rv (blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩) (blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩))
                (s0_rv (blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩) (blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩)) m +
        blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩),
      ∃ t bs bc inc' live' cells' words',
        Cps (bkzImage cfg) regions s0 t bs bc ∧
        bs ≤ (fuel * 3 * maxEnumNodes 2 (u' + 1) + 1) * enumNodeCycles cfg ∧
        bc ≤ (fuel * 3 * maxEnumNodes 2 (u' + 1) + 1) * enumNodeCycles cfg ∧
        t.pc = pcAt IDX_ENUM_BACKTRACK ∧
        EnumCommonInv ctx (u' + 1) topNz z inc' live' cells' words' t ∧
        EnumFrame (stop - pos) (u' + 1) cells cells' words words' ∧
        (∀ bc : BkzCell, live bc → live' bc) ∧
        SlotsBelowEq heap 53 s0 t ∧
        t.getReg .x30 = s0.getReg .x30 ∧
        inc'.norm ≤ inc.norm ∧
        (∀ w : Fin (stop - pos) → Int,
          (∀ t : Fin (stop - pos), u' + 1 < t.val → w t = z t) →
          (∃ j ≥ m, w ⟨u' + 1, hu1s⟩ =
            zzVal (z0_rv (blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩) (blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩))
                  (s0_rv (blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩) (blockTailSum sState pos stop ctx.stopLe z ⟨u' + 1, hu1s⟩)) j) →
          inc'.norm ≤ rvClearedNorm sState pos stop ctx.stopLe w) := by
  let s := stop - pos
  let uFin : Fin s := ⟨u' + 1, hu1s⟩
  let D := blockD1 sState pos stop ctx.stopLe uFin
  let C := blockTailSum sState pos stop ctx.stopLe z uFin
  let z0 := z0_rv D C
  let s0v := s0_rv D C
  let B := levelBranchBound 2 (u' + 1)
  let N := enumNodeCycles cfg
  let M := maxEnumNodes 2 (u' + 1)
  have hs_le36 : s ≤ 36 := le_trans ctx.sLe ctx.betaLe
  have hD_pos : 0 < D := blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
  have hs0_cases : s0v = 1 ∨ s0v = -1 := s0_rv_cases D C
  have hB_lt20 : B < 2 ^ 20 := levelBranchBound_two_lt_pow20 (by omega)
  have hM_pos : 1 ≤ M := maxEnumNodes_pos 2 (u' + 1)
  induction fuel with
  | zero =>
    intro m hm_eq inc live cells words s0 hpc inv hLiveC hValC hMode hZcur hScur hW1
    have hm_B : m = B := by omega
    have hC_bound : 2 * |C| ≤ 36 * (2 : Int) ^ 42 * D := by
      have h := partialTailSum_abs_bound ctx z uFin s inv.z_gt_42
      rw [partialTailSum_top] at h; exact h
    have hz0_47 : |z0| ≤ (2 : Int) ^ 47 := (z0_rv_abs_le_pow47 hD_pos hC_bound).le
    have hzz_48 : |zzVal z0 s0v m| ≤ (2 : Int) ^ 48 := by
      have h1 : |zzVal z0 s0v m - z0| ≤ (m : Int) := by
        unfold zzVal; rcases hs0_cases with h | h <;> split_ifs with he <;>
          simp only [h, mul_one, mul_neg_one, sub_neg_eq_add, add_sub_cancel_left, sub_sub_cancel_left,
            neg_neg, abs_neg, Nat.abs_cast] <;>
          exact_mod_cast (by omega : _ ≤ m)
      have h2 := abs_sub_abs_le_abs_sub (zzVal z0 s0v m) z0
      have hm_le : (m : Int) < (2 : Int) ^ 20 := by exact_mod_cast (by omega : m < 2 ^ 20)
      linarith [show (2 : Int) ^ 47 + (2 : Int) ^ 20 ≤ (2 : Int) ^ 48 by norm_num]
    have hN_nat : (D * zzVal z0 s0v m + C).natAbs < 2 ^ (32 * (detLimbBound cfg + 2)) :=
      numer_natAbs_lt_limb ctx hu1s hzz_48 hC_bound
    let pPrev := rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) z
    let newP := pPrev + rvWeight sState pos stop ctx.stopLe uFin * (D * zzVal z0 s0v m + C) ^ 2
    -- At `m = B`, `inc.budget < newP` MUST hold (otherwise `B + 1 ≤ B`!).
    have hprune : inc.budget < newP := by
      by_contra hle; push Not at hle
      have hpPrev_nn : 0 ≤ pPrev := rvSuffixNorm_nonneg sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe (u' + 2) z
      have hbud_lt : inc.budget < rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
        unfold EnumIncumbent.budget EnumIncumbent.norm; linarith [inc.bestZ_le_init]
      have hterm_m : rvWeight sState pos stop ctx.stopLe uFin * (D * zzVal z0 s0v m + C) ^ 2 ≤
          rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by linarith
      obtain ⟨lo, hi, hlo_le, hcnt_eq, ⟨j1, hj1, hj1_eq⟩, ⟨j2, hj2, hj2_eq⟩⟩ :=
        zzVal_interval_bounds z0 hs0_cases (M := m + 1) (by omega)
      have hbound_j : ∀ j ≤ m, rvWeight sState pos stop ctx.stopLe uFin * (D * zzVal z0 s0v j + C) ^ 2 ≤
          rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
        intro j hj
        have hsq := zzVal_sq_mono hD_pos C hj
        have hw_pos := rvWeight_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
        exact (mul_le_mul_of_nonneg_left hsq hw_pos.le).trans hterm_m
      have hlo_b := hbound_j j1 (by omega); rw [hj1_eq] at hlo_b
      have hhi_b := hbound_j j2 (by omega); rw [hj2_eq] at hhi_b
      have hbr := rv_level_branch_count ctx uFin z hlo_le hlo_b hhi_b
      change (hi - lo).toNat + 1 ≤ B at hbr
      omega
    obtain ⟨s1, bs1, bc1, live1, cells1, hcps1, hbs1, hbc1, hreal1, hlm1, hbnw1, hsl1, htop1, h29_1, h30_1, hbr1⟩ :=
      blk09_enumTestN_at ctx hu1s (D * zzVal z0 s0v m + C) pPrev inc.budget
        hN_nat (rvSuffixNorm_nonneg sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe (u' + 2) z)
        inv.p_lt_pow (inc.budget_nonneg ctx) (inc.budget_lt_pow ctx)
        (inv.liveW (u' + 1) hu1s) inv.liveP inv.liveBud hW1 (inv.valW uFin) inv.valP inv.valBud
        s0 hpc inv.reg29 inv.slotU inv.realizes
    have hpr := hprune; dsimp only [newP, uFin] at hpr; simp only [hpr, ↓reduceIte] at hbr1
    obtain ⟨hpc1, hU1, hbkz1⟩ := hbr1
    obtain ⟨s2, bs2, hcps2, hbs2, hpc2, hreal2, htop2, hsl2, h29_2, h30_2⟩ :=
      blk11_enumPrune_at ctx (by omega) (by omega) s1 hpc1 (h29_1.trans inv.reg29)
        ((hsl1 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS) hU1 (htop1.trans inv.slotTop) hreal1
    have htop_eq : s2.getMem (slotAddress heap SLOT_TOP_NZ) = BitVec.ofNat 64 topNz := by
      rw [htop2, show (if u' + 1 = topNz then stop - pos else topNz) = topNz by simp [Nat.ne_of_lt hu_top]]
    have hsl_02 : SlotsBelowEq heap 53 s0 s2 :=
      (hsl1.mono (by omega)).trans (hsl2.mono (by omega))
    have hinv2 : EnumCommonInv ctx (u' + 1) topNz z inc live1 cells1 words s2 :=
      ⟨hreal2, inv.nat.of_nonWideEq hbnw1, fun v hv => hlm1 _ (inv.liveW v hv), hlm1 _ inv.liveBud,
        hlm1 _ inv.liveP, fun v => (hbkz1 _).trans (inv.valW v), (hbkz1 _).trans inv.valBud,
        (hbkz1 _).trans inv.valP, inv.pLeInit, inv.valBestZ, inv.valZ_gt,
        (hsl_02 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
        (hsl_02 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
        ((hsl2 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((hsl1 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans inv.slotFound)),
        (hsl2 SLOT_U (by unfold SLOT_U; omega)).trans hU1, htop_eq,
        h29_2.trans (h29_1.trans inv.reg29)⟩
    refine ⟨s2, _, _, inc, live1, cells1, words, hcps1.trans hcps2,
      by unfold enumNodeCycles; omega,
      by unfold enumNodeCycles; omega,
      hpc2, hinv2,
      ⟨hbnw1, fun _ _ => hbkz1 _, fun _ _ => hbkz1 _, fun _ _ => hbkz1 _, PersistEq.refl words, fun _ _ _ => rfl⟩,
      hlm1, hsl_02, h30_2.trans h30_1, le_rfl, ?_⟩
    intro w hw_gt ⟨j, hj_ge, hj_eq⟩
    have hsq := zzVal_sq_mono hD_pos C hj_ge
    have hw_pos := rvWeight_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
    have hterm_le : rvWeight sState pos stop ctx.stopLe uFin * (D * zzVal z0 s0v m + C) ^ 2 ≤
        rvWeight sState pos stop ctx.stopLe uFin * (blockNumer sState pos stop ctx.stopLe w uFin) ^ 2 := by
      have hnum : blockNumer sState pos stop ctx.stopLe w uFin = D * zzVal z0 s0v j + C := by
        unfold blockNumer; rw [hj_eq, blockTailSum_congr_suffix sState pos stop ctx.stopLe uFin (fun t ht => hw_gt t ht)]
      rw [hnum]; exact mul_le_mul_of_nonneg_left hsq hw_pos.le
    have hpPrev_eq : rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) w = pPrev :=
      rvSuffixNorm_congr sState pos stop ctx.stopLe (u' + 2) (fun t ht => hw_gt t (by omega))
    have hstep := rvSuffixNorm_step sState pos stop ctx.stopLe (u' + 1) hu1s w
    have hle_norm := rvSuffixNorm_le_rvClearedNorm sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe (u' + 1) w
    unfold EnumIncumbent.budget at hprune; linarith
  | succ fuel ih =>
    intro m hm_eq inc live cells words s0 hpc inv hLiveC hValC hMode hZcur hScur hW1
    have hC_bound : 2 * |C| ≤ 36 * (2 : Int) ^ 42 * D := by
      have h := partialTailSum_abs_bound ctx z uFin s inv.z_gt_42
      rw [partialTailSum_top] at h; exact h
    have hz0_47 : |z0| ≤ (2 : Int) ^ 47 := (z0_rv_abs_le_pow47 hD_pos hC_bound).le
    have hzz_48 : |zzVal z0 s0v m| ≤ (2 : Int) ^ 48 := by
      have h1 : |zzVal z0 s0v m - z0| ≤ (m : Int) := by
        unfold zzVal; rcases hs0_cases with h | h <;> split_ifs with he <;>
          simp only [h, mul_one, mul_neg_one, sub_neg_eq_add, add_sub_cancel_left, sub_sub_cancel_left,
            neg_neg, abs_neg, Nat.abs_cast] <;>
          exact_mod_cast (by omega : _ ≤ m)
      have h2 := abs_sub_abs_le_abs_sub (zzVal z0 s0v m) z0
      have hm_le : (m : Int) < (2 : Int) ^ 20 := by exact_mod_cast (by omega : m < 2 ^ 20)
      linarith [show (2 : Int) ^ 47 + (2 : Int) ^ 20 ≤ (2 : Int) ^ 48 by norm_num]
    have hN_nat : (D * zzVal z0 s0v m + C).natAbs < 2 ^ (32 * (detLimbBound cfg + 2)) :=
      numer_natAbs_lt_limb ctx hu1s hzz_48 hC_bound
    let pPrev := rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) z
    let newP := pPrev + rvWeight sState pos stop ctx.stopLe uFin * (D * zzVal z0 s0v m + C) ^ 2
    obtain ⟨s1, bs1, bc1, live1, cells1, hcps1, hbs1, hbc1, hreal1, hlm1, hbnw1, hsl1, htop1, h29_1, h30_1, hbr1⟩ :=
      blk09_enumTestN_at ctx hu1s (D * zzVal z0 s0v m + C) pPrev inc.budget
        hN_nat (rvSuffixNorm_nonneg sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe (u' + 2) z)
        inv.p_lt_pow (inc.budget_nonneg ctx) (inc.budget_lt_pow ctx)
        (inv.liveW (u' + 1) hu1s) inv.liveP inv.liveBud hW1 (inv.valW uFin) inv.valP inv.valBud
        s0 hpc inv.reg29 inv.slotU inv.realizes
    by_cases hprune : inc.budget < newP
    · -- Prune branch: `blk09 → blk11 → BACKTRACK`
      have hpr := hprune; dsimp only [newP, uFin] at hpr; simp only [hpr, ↓reduceIte] at hbr1
      obtain ⟨hpc1, hU1, hbkz1⟩ := hbr1
      obtain ⟨s2, bs2, hcps2, hbs2, hpc2, hreal2, htop2, hsl2, h29_2, h30_2⟩ :=
        blk11_enumPrune_at ctx (by omega) (by omega) s1 hpc1 (h29_1.trans inv.reg29)
          ((hsl1 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS) hU1 (htop1.trans inv.slotTop) hreal1
      have htop_eq : s2.getMem (slotAddress heap SLOT_TOP_NZ) = BitVec.ofNat 64 topNz := by
        rw [htop2, show (if u' + 1 = topNz then stop - pos else topNz) = topNz by simp [Nat.ne_of_lt hu_top]]
      have hsl_02 : SlotsBelowEq heap 53 s0 s2 :=
        (hsl1.mono (by omega)).trans (hsl2.mono (by omega))
      have hinv2 : EnumCommonInv ctx (u' + 1) topNz z inc live1 cells1 words s2 :=
        ⟨hreal2, inv.nat.of_nonWideEq hbnw1, fun v hv => hlm1 _ (inv.liveW v hv), hlm1 _ inv.liveBud,
          hlm1 _ inv.liveP, fun v => (hbkz1 _).trans (inv.valW v), (hbkz1 _).trans inv.valBud,
          (hbkz1 _).trans inv.valP, inv.pLeInit, inv.valBestZ, inv.valZ_gt,
          (hsl_02 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
          (hsl_02 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
          (hsl2 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((hsl1 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans inv.slotFound),
          (hsl2 SLOT_U (by unfold SLOT_U; omega)).trans hU1, htop_eq,
          h29_2.trans (h29_1.trans inv.reg29)⟩
      have hN_le : 1 * N ≤ ((fuel + 1) * 3 * M + 1) * N := Nat.mul_le_mul_right N (by omega)
      refine ⟨s2, _, _, inc, live1, cells1, words, hcps1.trans hcps2,
        by change bs1 + bs2 ≤ ((fuel + 1) * 3 * M + 1) * N
           have : bs1 + bs2 ≤ N := by dsimp only [N]; unfold enumNodeCycles; omega
           omega,
        by change bc1 + bs2 ≤ ((fuel + 1) * 3 * M + 1) * N
           have : bc1 + bs2 ≤ N := by dsimp only [N]; unfold enumNodeCycles; omega
           omega,
        hpc2, hinv2,
        ⟨hbnw1, fun _ _ => hbkz1 _, fun _ _ => hbkz1 _, fun _ _ => hbkz1 _, PersistEq.refl words, fun _ _ _ => rfl⟩,
        hlm1, hsl_02, h30_2.trans h30_1, le_rfl, ?_⟩
      intro w hw_gt ⟨j, hj_ge, hj_eq⟩
      have hsq := zzVal_sq_mono hD_pos C hj_ge
      have hw_pos := rvWeight_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
      have hterm_le : rvWeight sState pos stop ctx.stopLe uFin * (D * zzVal z0 s0v m + C) ^ 2 ≤
          rvWeight sState pos stop ctx.stopLe uFin * (blockNumer sState pos stop ctx.stopLe w uFin) ^ 2 := by
        have hnum : blockNumer sState pos stop ctx.stopLe w uFin = D * zzVal z0 s0v j + C := by
          unfold blockNumer; rw [hj_eq, blockTailSum_congr_suffix sState pos stop ctx.stopLe uFin (fun t ht => hw_gt t ht)]
        rw [hnum]; exact mul_le_mul_of_nonneg_left hsq hw_pos.le
      have hpPrev_eq : rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) w = pPrev :=
        rvSuffixNorm_congr sState pos stop ctx.stopLe (u' + 2) (fun t ht => hw_gt t (by omega))
      have hstep := rvSuffixNorm_step sState pos stop ctx.stopLe (u' + 1) hu1s w
      have hle_norm := rvSuffixNorm_le_rvClearedNorm sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe (u' + 1) w
      unfold EnumIncumbent.budget at hprune; linarith
    · -- Accept branch: `blk09 → hChild (at u') → blk12_cont (mode=1) → blk14 → ih (m+1, fuel)`
      have hu_ne0 : u' + 1 ≠ 0 := by omega
      have hpr := hprune; dsimp only [newP, uFin] at hpr; simp only [hpr, hu_ne0, ↓reduceIte] at hbr1
      obtain ⟨hpc1, hU1, hLiveP1, hValP1, hbkz1⟩ := hbr1
      let zChild : Fin s → Int := Function.update z uFin (zzVal z0 s0v m)
      have hzChild_suf : rvSuffixNorm sState pos stop ctx.stopLe (u' + 1) zChild = newP := by
        rw [rvSuffixNorm_step sState pos stop ctx.stopLe (u' + 1) hu1s zChild]
        have hp_eq : rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) zChild = pPrev :=
          rvSuffixNorm_congr sState pos stop ctx.stopLe (u' + 2) fun t ht => by
            have hne : t ≠ uFin := by intro h; rw [h] at ht; dsimp [uFin] at ht; omega
            simp [zChild, Function.update, hne]
        rw [hp_eq, blockNumer_update_self]
      have hzChild_le : rvSuffixNorm sState pos stop ctx.stopLe (u' + 1) zChild ≤
          rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
        rw [hzChild_suf]; unfold EnumIncumbent.budget EnumIncumbent.norm at hprune; linarith [inc.bestZ_le_init]
      have hzChild_nz : ∃ t : Fin s, u' < t.val ∧ zChild t ≠ 0 := by
        obtain ⟨t, ht, htz⟩ := hz_nz
        refine ⟨t, by omega, ?_⟩
        have hne : t ≠ uFin := by intro h; rw [h] at ht; dsimp [uFin] at ht; omega
        simp [zChild, Function.update, hne, htz]
      have hinv1 : EnumCommonInv ctx u' topNz zChild inc live1 cells1 words s1 := by
        refine ⟨hreal1, inv.nat.of_nonWideEq hbnw1, fun v hv => hlm1 _ (inv.liveW v hv),
          hlm1 _ inv.liveBud, hLiveP1, fun v => (hbkz1 _ (by intro h; cases h)).trans (inv.valW v),
          (hbkz1 _ (by intro h; cases h)).trans inv.valBud, hValP1.trans hzChild_suf.symm, hzChild_le,
          inv.valBestZ, ?_,
          (hsl1 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
          (hsl1 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
          (hsl1 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans inv.slotFound,
          hU1, htop1.trans inv.slotTop, h29_1.trans inv.reg29⟩
        intro t ht
        by_cases htu : t = uFin
        · subst htu; simp only [zChild, Function.update_self]; exact hZcur
        · have hgt : u' + 1 < t.val := by have : t.val ≠ u' + 1 := fun h => htu (Fin.ext h); omega
          simp only [zChild, Function.update, htu, ↓reduceIte]; exact inv.valZ_gt t hgt
      -- Invoke child subtree at `u'`
      obtain ⟨s2, bs2, bc2, inc2, live2, cells2, words2, hcps2, hbs2, hbc2, hpc2, hinv2, hfr2, hlm2, hsl2, h30_2, hnorm2, hopt2⟩ :=
        hChild (by omega) topNz (by omega) htop_s zChild hzChild_nz inc live1 cells1 words s1 hpc1 hinv1
      -- Backtrack from `u'` to `u' + 1` via `blk12_enumBacktrack_cont_at` (`mode = 1`)
      have hMode2 : words2 ⟨.bkzMode, u' + 1⟩ = BitVec.ofNat 64 1 :=
        (hfr2.words_gt ⟨.bkzMode, u' + 1⟩ (Or.inr (Or.inl rfl)) (by dsimp; omega)).trans hMode
      obtain ⟨s3, bs3, hcps3, hbs3, hpc3, hU3, htop3, hreal3, hsl3, h29_3, h30_3⟩ :=
        blk12_enumBacktrack_cont_at ctx hu1s (Or.inr rfl) hMode2 s2 hpc2 hinv2.reg29 hinv2.slotS hinv2.slotU hinv2.realizes
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hpc3
      -- Advance zigzag via `blk14_enumAdvZigzag_at`
      have hLiveC2 : live2 ⟨.bkzC, u' + 1⟩ := hlm2 _ (hlm1 _ hLiveC)
      have hValC2 : cells2 (.bkz ⟨.bkzC, u' + 1⟩) = C :=
        (hfr2.bkzC_gt (u' + 1) (by omega)).trans ((hbkz1 _ (by intro h; cases h)).trans hValC)
      have hZcur2 : words2 ⟨.bkzZ, u' + 1⟩ = BitVec.ofInt 64 (zzVal z0 s0v m) :=
        (hfr2.words_gt ⟨.bkzZ, u' + 1⟩ (Or.inl rfl) (by dsimp; omega)).trans hZcur
      have hScur2 : words2 ⟨.bkzStep, u' + 1⟩ = BitVec.ofInt 64 (zzStep s0v m) :=
        (hfr2.words_gt ⟨.bkzStep, u' + 1⟩ (Or.inr (Or.inr rfl)) (by dsimp; omega)).trans hScur
      have hstep_small : |zzStep s0v m| < (2 : Int) ^ 60 := by
        rw [zzStep_abs hs0_cases]; exact_mod_cast (by omega : m + 1 < 2 ^ 60)
      have hzNext_small : |zzVal z0 s0v m + zzStep s0v m| < (2 : Int) ^ 60 := by
        have h1 := abs_add_le (zzVal z0 s0v m) (zzStep s0v m)
        linarith [show (2 : Int) ^ 48 + (2 : Int) ^ 60 / 2 < (2 : Int) ^ 60 by norm_num,
                  show |zzStep s0v m| ≤ (2 : Int) ^ 20 by rw [zzStep_abs hs0_cases]; exact_mod_cast (by omega : m + 1 ≤ 2 ^ 20)]
      have hC_nat : C.natAbs < 2 ^ (32 * (detLimbBound cfg + 2)) := by
        have h := partialTailSum_natAbs_lt ctx z uFin s inv.z_gt_42
        rw [partialTailSum_top] at h; exact h
      obtain ⟨s4, bs4, bc4, live4, cells4, words4, hcps4, hbs4, hbc4, hpc4, hreal4, hlm4, hbnw4, hW1_4, hbkz4,
          hZ4, hSt4, hwOth4, hcf4, h29_4, h30_4⟩ :=
        blk14_enumAdvZigzag_at ctx hu1s (zzVal z0 s0v m) (zzStep s0v m) C hstep_small hzNext_small hC_nat
          hinv2.nat hLiveC2 hValC2 hZcur2 hScur2 s3 hpc3 (h29_3.trans hinv2.reg29)
          ((hsl3 SLOT_POS (by unfold SLOT_POS; omega)).trans hinv2.slotPos) hU3 hreal3
      -- Rebuild invariant for `ih (m + 1)`
      have hsl_04 : SlotsBelowEq heap 53 s0 s4 :=
        (((hsl1.mono (by omega)).trans hsl2).trans (hsl3.mono (by omega))).trans (SlotsBelowEq.of_controlFrame (by omega) hcf4)
      have hinv4 : EnumCommonInv ctx (u' + 1) topNz z inc2 live4 cells4 words4 s4 := by
        refine ⟨hreal4, hinv2.nat.of_nonWideEq hbnw4,
          fun v hv => hlm4 _ (hinv2.liveW v hv), hlm4 _ hinv2.liveBud,
          hlm4 _ (hlm2 _ (hlm1 _ inv.liveP)),
          fun v => (hbkz4 _ (by intro h; cases h)).trans (hinv2.valW v),
          (hbkz4 _ (by intro h; cases h)).trans hinv2.valBud,
          (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzPartial_gt (u' + 2) (by omega)).trans ((hbkz1 _ (by intro h; cases h)).trans inv.valP)),
          inv.pLeInit,
          fun v => (hwOth4 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans (hinv2.valBestZ v),
          fun t ht => (hwOth4 _ (by intro h; injection h; omega) (by intro h; cases h) (by intro h; cases h)).trans
            ((hfr2.words_gt ⟨.bkzZ, t.val⟩ (Or.inl rfl) (by dsimp; omega)).trans (inv.valZ_gt t ht)),
          (hsl_04 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
          (hsl_04 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
          (hcf4 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((hsl3 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans hinv2.slotFound),
          (hcf4 SLOT_U (by unfold SLOT_U; omega)).trans hU3,
          (hcf4 SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega)).trans (htop3.trans hinv2.slotTop),
          h29_4.trans (h29_3.trans hinv2.reg29)⟩
      have hLiveC4 : live4 ⟨.bkzC, u' + 1⟩ := hlm4 _ hLiveC2
      have hValC4 : cells4 (.bkz ⟨.bkzC, u' + 1⟩) = C := (hbkz4 _ (by intro h; cases h)).trans hValC2
      have hMode4 : words4 ⟨.bkzMode, u' + 1⟩ = BitVec.ofNat 64 1 :=
        (hwOth4 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans hMode2
      have hZ4' : words4 ⟨.bkzZ, u' + 1⟩ = BitVec.ofInt 64 (zzVal z0 s0v (m + 1)) := by
        rw [hZ4, zzVal_succ]
      have hSt4' : words4 ⟨.bkzStep, u' + 1⟩ = BitVec.ofInt 64 (zzStep s0v (m + 1)) := by
        rw [hSt4, zzStep_succ hs0_cases]
      have hW1_4' : cells4 (.base ⟨.wide, 1⟩) = D * zzVal z0 s0v (m + 1) + C := by
        rw [hW1_4, zzVal_succ]
      -- Recursive call `ih (m + 1)`
      obtain ⟨s5, bs5, bc5, inc5, live5, cells5, words5, hcps5, hbs5, hbc5, hpc5, hinv5, hfr5, hlm5, hsl5, h30_5, hnorm5, hopt5⟩ :=
        ih (m + 1) (by omega) inc2 live4 cells4 words4 s4 hpc4 hinv4 hLiveC4 hValC4 hMode4 hZ4' hSt4' hW1_4'
      -- Assemble frame `cells → cells4`
      have hfr_04 : EnumFrame s (u' + 1) cells cells4 words words4 := by
        refine ⟨(hbnw1.trans hfr2.baseNonWide).trans hbnw4,
          fun v hv => (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzW v hv).trans (hbkz1 _ (by intro h; cases h))),
          fun v hv => (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzC_gt v (by omega)).trans (hbkz1 _ (by intro h; cases h))),
          fun v hv => (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzPartial_gt v (by omega)).trans (hbkz1 _ (by intro h; injection h with h'; injection h'; omega))),
          hfr2.persist.trans (fun j hj => hwOth4 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)),
          fun bw hk hi => ?_⟩
        have hne1 : bw ≠ ⟨.bkzZ, u' + 1⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
        have hne2 : bw ≠ ⟨.bkzStep, u' + 1⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
        have hne3 : bw.kind ≠ .bkzScalarTmp := by rcases hk with h | h | h <;> simp [h]
        exact (hwOth4 bw hne1 hne2 hne3).trans (hfr2.words_gt bw hk (by omega))
      -- Exact cycle accounting: `(bs1 + bs2 + bs3 + bs4) + bs5 ≤ ((fuel + 1) * 3 * M + 1) * N`
      have hheadS : bs1 + bs2 + bs3 + bs4 ≤ 3 * N * M := by
        have h1 : bs1 + bs3 + bs4 ≤ N := by dsimp only [N]; unfold enumNodeCycles; omega
        have h2 : N ≤ 3 * N * M := by
          have := Nat.le_mul_of_pos_right (3 * N) hM_pos; omega
        change bs2 ≤ 3 * N * M - N at hbs2
        omega
      have hheadC : bc1 + bc2 + bs3 + bc4 ≤ 3 * N * M := by
        have h1 : bc1 + bs3 + bc4 ≤ N := by dsimp only [N]; unfold enumNodeCycles; omega
        have h2 : N ≤ 3 * N * M := by
          have := Nat.le_mul_of_pos_right (3 * N) hM_pos; omega
        change bc2 ≤ 3 * N * M - N at hbc2
        omega
      have hmul_id : 3 * N * M + (fuel * 3 * M + 1) * N = ((fuel + 1) * 3 * M + 1) * N := by ring
      refine ⟨s5, _, _, inc5, live5, cells5, words5,
        (((hcps1.trans hcps2).trans hcps3).trans hcps4).trans hcps5,
        by change bs5 ≤ (fuel * 3 * M + 1) * N at hbs5; change _ ≤ ((fuel + 1) * 3 * M + 1) * N; omega,
        by change bc5 ≤ (fuel * 3 * M + 1) * N at hbc5; change _ ≤ ((fuel + 1) * 3 * M + 1) * N; omega,
        hpc5, hinv5, hfr_04.trans hfr5,
        fun bc h => hlm5 _ (hlm4 _ (hlm2 _ (hlm1 _ h))), hsl_04.trans hsl5,
        h30_5.trans (h30_4.trans (h30_3.trans (h30_2.trans h30_1))), hnorm5.trans hnorm2, ?_⟩
      intro w hw_gt ⟨j, hj_ge, hj_eq⟩
      by_cases hjm : j = m
      · subst hjm
        have hagree : ∀ t : Fin s, u' < t.val → w t = zChild t := by
          intro t ht
          by_cases htu : t = uFin
          · subst htu; simp only [zChild, Function.update_self]; exact hj_eq
          · have hgt : u' + 1 < t.val := by have : t.val ≠ u' + 1 := fun h => htu (Fin.ext h); omega
            simp only [zChild, Function.update, htu, ↓reduceIte]; exact hw_gt t hgt
        exact hnorm5.trans (hopt2 w hagree)
      · exact hopt5 w hw_gt ⟨j, by omega, hj_eq⟩

/-- Exact execution and optimality of a zigzag subtree rooted at `IDX_ENUM_ENTER` (level `u < topNz < s`). -/
theorem zigzagSubtree_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState) (u : Nat) :
    ZigzagSubtreeSpec ctx u := by
  let s := stop - pos
  let N := enumNodeCycles cfg
  induction u with
  | zero =>
    intro hus topNz hu_top htop_s z hz_nz inc live cells words s0 hpc inv
    let uFin : Fin s := ⟨0, hus⟩
    let D := blockD1 sState pos stop ctx.stopLe uFin
    let C := blockTailSum sState pos stop ctx.stopLe z uFin
    let z0 := z0_rv D C
    let s0v := s0_rv D C
    have hs_le36 : s ≤ 36 := le_trans ctx.sLe ctx.betaLe
    have hD_pos : 0 < D := blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
    have hs0_cases : s0v = 1 ∨ s0v = -1 := s0_rv_cases D C
    have hC_bound : 2 * |C| ≤ 36 * (2 : Int) ^ 42 * D := by
      have h := partialTailSum_abs_bound ctx z uFin s inv.z_gt_42
      rw [partialTailSum_top] at h; exact h
    have hz0_47 : |z0| ≤ (2 : Int) ^ 47 := (z0_rv_abs_le_pow47 hD_pos hC_bound).le
    -- `blk06_zigzag → blk07 → blk08 → blk09`
    obtain ⟨s1, hcps1, hpc1, hm1, h29_1, h30_1⟩ :=
      blk06_enumEnter_zigzag_at ctx (by omega) (by have := ctx.sLe; have := ctx.betaLe; omega) s0 hpc inv.reg29 inv.slotTop inv.slotS
    obtain ⟨s2, bs2, bc2, live2, cells2, words2, hcps2, hbs2, hbc2, hpc2, hreal2, hlm2, hLiveC2, hbnw2, hValC2,
        hbkz2, hMode2, hwOth2, hsl2, htop2, h29_2, h30_2⟩ :=
      blk07_enumEnterZigzag_at ctx hus z inv.z_gt_42 inv.valZ_gt inv.nat s1 hpc1 (h29_1.trans inv.reg29)
        ((congrFun hm1 _).trans inv.slotPos) ((congrFun hm1 _).trans inv.slotS) ((congrFun hm1 _).trans inv.slotU)
        (inv.realizes.of_mem_eq hm1)
    have hnat2 := inv.nat.of_nonWideEq hbnw2
    obtain ⟨s3, bs3, bc3, live3, cells3, words3, hcps3, hbs3, hbc3, hpc3, hreal3, hlm3, hbnw3, hW1_3,
        hbkz3, hZ3, hSt3, hwOth3, hsl3, h29_3, h30_3⟩ :=
      blk08_enumCenter_at ctx hus C hC_bound hnat2 hLiveC2 hValC2 s2 hpc2 (h29_2.trans (h29_1.trans inv.reg29))
        ((hsl2 SLOT_POS (by unfold SLOT_POS; omega)).trans ((congrFun hm1 _).trans inv.slotPos))
        ((hsl2 SLOT_U (by unfold SLOT_U; omega)).trans ((congrFun hm1 _).trans inv.slotU)) hreal2
    have hN_nat : (D * z0 + C).natAbs < 2 ^ (32 * (detLimbBound cfg + 2)) :=
      numer_natAbs_lt_limb ctx hus (by linarith [show (2 : Int) ^ 47 ≤ (2 : Int) ^ 48 by norm_num]) hC_bound
    let pPrev := rvSuffixNorm sState pos stop ctx.stopLe 1 z
    let newP := pPrev + rvWeight sState pos stop ctx.stopLe uFin * (D * z0 + C) ^ 2
    have hValW3 : cells3 (.bkz ⟨.bkzW, 0⟩) = rvWeight sState pos stop ctx.stopLe uFin :=
      (hbkz3 _ (by intro h; cases h)).trans ((hbkz2 _ (by intro h; cases h) (by intro h; cases h)).trans (inv.valW uFin))
    have hValP3 : cells3 (.bkz ⟨.bkzPartial, 1⟩) = pPrev :=
      (hbkz3 _ (by intro h; cases h)).trans ((hbkz2 _ (by intro h; cases h) (by intro h; cases h)).trans inv.valP)
    have hValBud3 : cells3 (.bkz ⟨.bkzBudget, 0⟩) = inc.budget :=
      (hbkz3 _ (by intro h; cases h)).trans ((hbkz2 _ (by intro h; cases h) (by intro h; cases h)).trans inv.valBud)
    have hU3 : s3.getMem (slotAddress heap SLOT_U) = BitVec.ofNat 64 0 :=
      (hsl3 SLOT_U (by unfold SLOT_U; omega)).trans ((hsl2 SLOT_U (by unfold SLOT_U; omega)).trans ((congrFun hm1 _).trans inv.slotU))
    have hTop3 : s3.getMem (slotAddress heap SLOT_TOP_NZ) = BitVec.ofNat 64 topNz :=
      (hsl3 SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega)).trans (htop2.trans ((congrFun hm1 _).trans inv.slotTop))
    obtain ⟨s4, bs4, bc4, live4, cells4, hcps4, hbs4, hbc4, hreal4, hlm4, hbnw4, hsl4, htop4, h29_4, h30_4, hbr4⟩ :=
      blk09_enumTestN_at ctx hus (D * z0 + C) pPrev inc.budget
        hN_nat (rvSuffixNorm_nonneg sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe 1 z)
        inv.p_lt_pow (inc.budget_nonneg ctx) (inc.budget_lt_pow ctx)
        (hlm3 _ (hlm2 _ (inv.liveW 0 hus))) (hlm3 _ (hlm2 _ inv.liveP)) (hlm3 _ (hlm2 _ inv.liveBud))
        hW1_3 hValW3 hValP3 hValBud3 s3 hpc3 (h29_3.trans (h29_2.trans (h29_1.trans inv.reg29))) hU3 hreal3
    have hM1 : maxEnumNodes 2 1 = 4 := maxEnumNodes_two_one
    have hN_bound : N ≤ 3 * N * maxEnumNodes 2 1 - N := by rw [hM1]; omega
    have hsl_04 : SlotsBelowEq heap 53 s0 s4 :=
      (((SlotsBelowEq.of_mem_eq hm1).trans (hsl2.mono (by omega))).trans (hsl3.mono (by omega))).trans (hsl4.mono (by omega))
    have hS4 : s4.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 s :=
      (hsl_04 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS
    have hPos4 : s4.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos :=
      (hsl_04 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos
    have hFound4 : s4.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 (if inc.found then 1 else 0) :=
      (hsl4 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans
        ((hsl3 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans
          ((hsl2 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((congrFun hm1 _).trans inv.slotFound)))
    have hnat4 := (hnat2.of_nonWideEq hbnw3).of_nonWideEq hbnw4
    -- Helper: `newP ≤ rvClearedNorm w` for EVERY `w` agreeing with `z` on `t > 0`
    have hnewP_min : ∀ w : Fin s → Int, (∀ t : Fin s, 0 < t.val → w t = z t) →
        newP ≤ rvClearedNorm sState pos stop ctx.stopLe w := by
      intro w hw_gt
      obtain ⟨j, hj_eq⟩ := zzVal_surjective z0 hs0_cases (w uFin)
      have hsq := zzVal_sq_mono hD_pos C (Nat.zero_le j)
      rw [zzVal_zero] at hsq
      have hnum : blockNumer sState pos stop ctx.stopLe w uFin = D * zzVal z0 s0v j + C := by
        unfold blockNumer; rw [← hj_eq, blockTailSum_congr_suffix sState pos stop ctx.stopLe uFin (fun t ht => hw_gt t ht)]
      have hw_pos := rvWeight_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
      have hterm := mul_le_mul_of_nonneg_left hsq hw_pos.le
      rw [← hnum] at hterm
      have hpPrev_eq : rvSuffixNorm sState pos stop ctx.stopLe 1 w = pPrev :=
        rvSuffixNorm_congr sState pos stop ctx.stopLe 1 (fun t ht => hw_gt t (by omega))
      rw [← rvSuffixNorm_zero, rvSuffixNorm_step sState pos stop ctx.stopLe 0 hus w, hpPrev_eq]
      dsimp only [newP]; linarith
    have hw_03_gt : ∀ bw : BkzWord, (bw.kind = .bkzZ ∨ bw.kind = .bkzMode ∨ bw.kind = .bkzStep) → 0 < bw.index →
        words3 bw = words bw := by
      intro bw hk hi
      have h1 : bw ≠ ⟨.bkzZ, 0⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
      have h2 : bw ≠ ⟨.bkzStep, 0⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
      have h3 : bw ≠ ⟨.bkzMode, 0⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
      have h4 : bw.kind ≠ .bkzScalarTmp := by rcases hk with h | h | h <;> simp [h]
      exact (hwOth3 bw h1 h2 h4).trans (hwOth2 bw h3 h4)
    have hper_03 : PersistEq words words3 :=
      fun j hj => (hwOth3 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans
        (hwOth2 _ (by intro h; cases h) (by intro h; cases h))
    by_cases hprune : inc.budget < newP
    · -- Pruned at `u = 0`: `blk11 → BACKTRACK`
      have hpr := hprune; dsimp only [newP, uFin] at hpr; simp only [hpr, ↓reduceIte] at hbr4
      obtain ⟨hpc4, hU4, hbkz4⟩ := hbr4
      obtain ⟨s5, bs5, hcps5, hbs5, hpc5, hreal5, htop5, hsl5, h29_5, h30_5⟩ :=
        blk11_enumPrune_at ctx (by omega) (by omega) s4 hpc4 (h29_4.trans (h29_3.trans (h29_2.trans (h29_1.trans inv.reg29))))
          hS4 hU4 (htop4.trans hTop3) hreal4
      have htop_eq : s5.getMem (slotAddress heap SLOT_TOP_NZ) = BitVec.ofNat 64 topNz := by
        rw [htop5, show (if 0 = topNz then stop - pos else topNz) = topNz by simp [Nat.ne_of_lt hu_top]]
      have hbkz_all : ∀ bc : BkzCell, bc ≠ ⟨.bkzC, 0⟩ → bc ≠ ⟨.bkzSmall, 0⟩ → cells4 (.bkz bc) = cells (.bkz bc) :=
        fun bc h1 h2 => (hbkz4 bc).trans ((hbkz3 bc h2).trans (hbkz2 bc h1 h2))
      have hinv5 : EnumCommonInv ctx 0 topNz z inc live4 cells4 words3 s5 :=
        ⟨hreal5, hnat4, fun v hv => hlm4 _ (hlm3 _ (hlm2 _ (inv.liveW v hv))),
          hlm4 _ (hlm3 _ (hlm2 _ inv.liveBud)), hlm4 _ (hlm3 _ (hlm2 _ inv.liveP)),
          fun v => (hbkz_all _ (by intro h; cases h) (by intro h; cases h)).trans (inv.valW v),
          (hbkz_all _ (by intro h; cases h) (by intro h; cases h)).trans inv.valBud,
          (hbkz_all _ (by intro h; cases h) (by intro h; cases h)).trans inv.valP, inv.pLeInit,
          fun v => (hwOth3 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans
            ((hwOth2 _ (by intro h; cases h) (by intro h; cases h)).trans (inv.valBestZ v)),
          fun t ht => (hw_03_gt ⟨.bkzZ, t.val⟩ (Or.inl rfl) ht).trans (inv.valZ_gt t ht),
          (hsl5 SLOT_POS (by unfold SLOT_POS; omega)).trans hPos4,
          (hsl5 SLOT_S (by unfold SLOT_S; omega)).trans hS4,
          (hsl5 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans hFound4,
          (hsl5 SLOT_U (by unfold SLOT_U; omega)).trans hU4, htop_eq,
          h29_5.trans (h29_4.trans (h29_3.trans (h29_2.trans (h29_1.trans inv.reg29))))⟩
      refine ⟨s5, _, _, inc, live4, cells4, words3,
        (((hcps1.trans hcps2).trans hcps3).trans hcps4).trans hcps5,
        by change _ ≤ 3 * N * maxEnumNodes 2 1 - N
           have : 4 + bs2 + bs3 + bs4 + bs5 ≤ N := by dsimp only [N]; unfold enumNodeCycles; omega
           omega,
        by change _ ≤ 3 * N * maxEnumNodes 2 1 - N
           have : 4 + bc2 + bc3 + bc4 + bs5 ≤ N := by dsimp only [N]; unfold enumNodeCycles; omega
           omega,
        hpc5, hinv5,
        ⟨(hbnw2.trans hbnw3).trans hbnw4,
          fun _ _ => hbkz_all _ (by intro h; cases h) (by intro h; cases h),
          fun v hv => hbkz_all _ (by intro h; injection h; omega) (by intro h; cases h),
          fun _ _ => hbkz_all _ (by intro h; cases h) (by intro h; cases h),
          hper_03, hw_03_gt⟩,
        fun bc h => hlm4 _ (hlm3 _ (hlm2 _ h)),
        hsl_04.trans (hsl5.mono (by omega)),
        h30_5.trans (h30_4.trans (h30_3.trans (h30_2.trans h30_1))), le_rfl, ?_⟩
      intro w hw_gt
      have hmin := hnewP_min w hw_gt
      unfold EnumIncumbent.budget at hprune; linarith
    · -- Improved at `u = 0`: `blk10 → BACKTRACK`
      have hpr := hprune; dsimp only [newP, uFin] at hpr; simp only [hpr, ↓reduceIte] at hbr4
      obtain ⟨hpc4, hU4, hW2_4, hbkz4⟩ := hbr4
      let zNew : Fin s → Int := Function.update z uFin z0
      have hzNew_ne : zNew ≠ 0 := by
        obtain ⟨t, ht, htz⟩ := hz_nz
        intro h0
        have hne : t ≠ uFin := by intro h; rw [h] at ht; dsimp [uFin] at ht; omega
        have ht0 := congrFun h0 t
        simp [zNew, Function.update, hne] at ht0
        exact htz ht0
      have hnewP_eq : rvClearedNorm sState pos stop ctx.stopLe zNew = newP := by
        rw [← rvSuffixNorm_zero, rvSuffixNorm_step sState pos stop ctx.stopLe 0 hus zNew]
        have hp_eq : rvSuffixNorm sState pos stop ctx.stopLe 1 zNew = pPrev :=
          rvSuffixNorm_congr sState pos stop ctx.stopLe 1 fun t ht => by
            have hne : t ≠ uFin := by intro h; rw [h] at ht; dsimp [uFin] at ht; omega
            simp [zNew, Function.update, hne]
        rw [hp_eq, blockNumer_update_self]
      have hnewP_pos : 0 < newP := by
        rw [← hnewP_eq]; exact rvClearedNorm_pos_of_ne_zero sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe hzNew_ne
      have hnewP_lt : newP < (2 : Int) ^ (32 * ((s + 1) * detLimbBound cfg)) := by
        have hbud := inc.budget_lt_pow ctx
        have hle : newP ≤ inc.budget := by omega
        linarith
      obtain ⟨s5, bs5, bc5, words5, hcps5, hbs5, hbc5, hpc5, hreal5, hBest5, hwOth5, hFound5, hU5, hTop5, hsl5, h29_5, h30_5⟩ :=
        blk10_enumNewBest_at ctx newP hnewP_pos hnewP_lt hnat4 hW2_4 s4 hpc4
          (h29_4.trans (h29_3.trans (h29_2.trans (h29_1.trans inv.reg29)))) hS4 hreal4
      let incNew : EnumIncumbent sState pos stop ctx.stopLe := inc.improve zNew hzNew_ne (by rw [hnewP_eq]; omega)
      have hbkz_all : ∀ bc : BkzCell, bc ≠ ⟨.bkzC, 0⟩ → bc ≠ ⟨.bkzSmall, 0⟩ → cells4 (.bkz bc) = cells (.bkz bc) :=
        fun bc h1 h2 => (hbkz4 bc).trans ((hbkz3 bc h2).trans (hbkz2 bc h1 h2))
      let cells5 := updateMap cells4 (.bkz ⟨.bkzBudget, 0⟩) (newP - 1)
      have hinv5 : EnumCommonInv ctx 0 topNz z incNew (addLive live4 (.bkz ⟨.bkzBudget, 0⟩)) cells5 words5 s5 := by
        refine ⟨hreal5, hnat4.of_nonWideEq BaseNonWideEq.update_bkz,
          fun v hv => Or.inl (hlm4 _ (hlm3 _ (hlm2 _ (inv.liveW v hv)))), Or.inr rfl,
          Or.inl (hlm4 _ (hlm3 _ (hlm2 _ inv.liveP))),
          fun v => by
            have hne : AnyCell.bkz ⟨.bkzW, v.val⟩ ≠ AnyCell.bkz ⟨.bkzBudget, 0⟩ := by intro h; cases h
            simp only [cells5, updateMap, hne, ↓reduceIte]
            exact (hbkz_all _ (by intro h; cases h) (by intro h; cases h)).trans (inv.valW v),
          by simp only [cells5, updateMap, ↓reduceIte]; unfold EnumIncumbent.budget EnumIncumbent.norm incNew EnumIncumbent.improve; rw [hnewP_eq],
          by
            have hne : AnyCell.bkz ⟨.bkzPartial, 1⟩ ≠ AnyCell.bkz ⟨.bkzBudget, 0⟩ := by intro h; cases h
            simp only [cells5, updateMap, hne, ↓reduceIte]
            exact (hbkz_all _ (by intro h; cases h) (by intro h; cases h)).trans inv.valP,
          inv.pLeInit, ?_,
          fun t ht => (hwOth5 _ (by intro h; cases h)).trans ((hw_03_gt ⟨.bkzZ, t.val⟩ (Or.inl rfl) ht).trans (inv.valZ_gt t ht)),
          (hsl5 SLOT_POS (by unfold SLOT_POS; omega)).trans hPos4,
          (hsl5 SLOT_S (by unfold SLOT_S; omega)).trans hS4, hFound5,
          hU5.trans hU4, hTop5.trans (htop4.trans hTop3),
          h29_5.trans (h29_4.trans (h29_3.trans (h29_2.trans (h29_1.trans inv.reg29))))⟩
        intro v
        rw [hBest5 v.val v.isLt]
        by_cases hv0 : v = uFin
        · subst hv0; simp only [incNew, EnumIncumbent.improve, zNew, Function.update_self]; exact hZ3
        · have hgt : 0 < v.val := by have : v.val ≠ 0 := fun h => hv0 (Fin.ext h); omega
          simp only [incNew, EnumIncumbent.improve, zNew, Function.update, hv0, ↓reduceIte]
          exact (hw_03_gt ⟨.bkzZ, v.val⟩ (Or.inl rfl) hgt).trans (inv.valZ_gt v hgt)
      refine ⟨s5, _, _, incNew, addLive live4 (.bkz ⟨.bkzBudget, 0⟩), cells5, words5,
        (((hcps1.trans hcps2).trans hcps3).trans hcps4).trans hcps5,
        by change _ ≤ 3 * N * maxEnumNodes 2 1 - N
           have : 4 + bs2 + bs3 + bs4 + bs5 ≤ N := by dsimp only [N]; unfold enumNodeCycles; omega
           omega,
        by change _ ≤ 3 * N * maxEnumNodes 2 1 - N
           have : 4 + bc2 + bc3 + bc4 + bc5 ≤ N := by dsimp only [N]; unfold enumNodeCycles; omega
           omega,
        hpc5, hinv5,
        ⟨((hbnw2.trans hbnw3).trans hbnw4).trans BaseNonWideEq.update_bkz,
          fun v _ => by
            have hne : AnyCell.bkz ⟨.bkzW, v⟩ ≠ AnyCell.bkz ⟨.bkzBudget, 0⟩ := by intro h; cases h
            simp only [cells5, updateMap, hne, ↓reduceIte]
            exact hbkz_all _ (by intro h; cases h) (by intro h; cases h),
          fun v hv => by
            have hne : AnyCell.bkz ⟨.bkzC, v⟩ ≠ AnyCell.bkz ⟨.bkzBudget, 0⟩ := by intro h; cases h
            simp only [cells5, updateMap, hne, ↓reduceIte]
            exact hbkz_all _ (by intro h; injection h; omega) (by intro h; cases h),
          fun v _ => by
            have hne : AnyCell.bkz ⟨.bkzPartial, v⟩ ≠ AnyCell.bkz ⟨.bkzBudget, 0⟩ := by intro h; cases h
            simp only [cells5, updateMap, hne, ↓reduceIte]
            exact hbkz_all _ (by intro h; cases h) (by intro h; cases h),
          hper_03.trans (fun j hj => hwOth5 _ (by intro h; cases h)),
          fun bw hk hi => (hwOth5 bw (by rcases hk with h | h | h <;> simp [h])).trans (hw_03_gt bw hk hi)⟩,
        fun bc h => Or.inl (hlm4 _ (hlm3 _ (hlm2 _ h))), hsl_04.trans hsl5,
        h30_5.trans (h30_4.trans (h30_3.trans (h30_2.trans h30_1))),
        by unfold EnumIncumbent.budget EnumIncumbent.norm incNew EnumIncumbent.improve at *; rw [hnewP_eq]; omega,
        fun w hw_gt => by unfold EnumIncumbent.norm incNew EnumIncumbent.improve; rw [hnewP_eq]; exact hnewP_min w hw_gt⟩
  | succ u' ih =>
    intro hu1s topNz hu_top htop_s z hz_nz inc live cells words s0 hpc inv
    let uFin : Fin s := ⟨u' + 1, hu1s⟩
    let D := blockD1 sState pos stop ctx.stopLe uFin
    let C := blockTailSum sState pos stop ctx.stopLe z uFin
    let z0 := z0_rv D C
    let s0v := s0_rv D C
    let B := levelBranchBound 2 (u' + 1)
    let M := maxEnumNodes 2 (u' + 1)
    have hD_pos : 0 < D := blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
    have hs0_cases : s0v = 1 ∨ s0v = -1 := s0_rv_cases D C
    have hC_bound : 2 * |C| ≤ 36 * (2 : Int) ^ 42 * D := by
      have h := partialTailSum_abs_bound ctx z uFin s inv.z_gt_42
      rw [partialTailSum_top] at h; exact h
    -- `blk06_zigzag → blk07 → blk08`
    obtain ⟨s1, hcps1, hpc1, hm1, h29_1, h30_1⟩ :=
      blk06_enumEnter_zigzag_at ctx (by omega) (by have := ctx.sLe; have := ctx.betaLe; omega) s0 hpc inv.reg29 inv.slotTop inv.slotS
    obtain ⟨s2, bs2, bc2, live2, cells2, words2, hcps2, hbs2, hbc2, hpc2, hreal2, hlm2, hLiveC2, hbnw2, hValC2,
        hbkz2, hMode2, hwOth2, hsl2, htop2, h29_2, h30_2⟩ :=
      blk07_enumEnterZigzag_at ctx hu1s z inv.z_gt_42 inv.valZ_gt inv.nat s1 hpc1 (h29_1.trans inv.reg29)
        ((congrFun hm1 _).trans inv.slotPos) ((congrFun hm1 _).trans inv.slotS) ((congrFun hm1 _).trans inv.slotU)
        (inv.realizes.of_mem_eq hm1)
    have hnat2 := inv.nat.of_nonWideEq hbnw2
    obtain ⟨s3, bs3, bc3, live3, cells3, words3, hcps3, hbs3, hbc3, hpc3, hreal3, hlm3, hbnw3, hW1_3,
        hbkz3, hZ3, hSt3, hwOth3, hsl3, h29_3, h30_3⟩ :=
      blk08_enumCenter_at ctx hu1s C hC_bound hnat2 hLiveC2 hValC2 s2 hpc2 (h29_2.trans (h29_1.trans inv.reg29))
        ((hsl2 SLOT_POS (by unfold SLOT_POS; omega)).trans ((congrFun hm1 _).trans inv.slotPos))
        ((hsl2 SLOT_U (by unfold SLOT_U; omega)).trans ((congrFun hm1 _).trans inv.slotU)) hreal2
    have hsl_03 : SlotsBelowEq heap 53 s0 s3 :=
      ((SlotsBelowEq.of_mem_eq hm1).trans (hsl2.mono (by omega))).trans (hsl3.mono (by omega))
    have hw_03_gt : ∀ bw : BkzWord, (bw.kind = .bkzZ ∨ bw.kind = .bkzMode ∨ bw.kind = .bkzStep) → u' + 1 < bw.index →
        words3 bw = words bw := by
      intro bw hk hi
      have h1 : bw ≠ ⟨.bkzZ, u' + 1⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
      have h2 : bw ≠ ⟨.bkzStep, u' + 1⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
      have h3 : bw ≠ ⟨.bkzMode, u' + 1⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
      have h4 : bw.kind ≠ .bkzScalarTmp := by rcases hk with h | h | h <;> simp [h]
      exact (hwOth3 bw h1 h2 h4).trans (hwOth2 bw h3 h4)
    have hinv3 : EnumCommonInv ctx (u' + 1) topNz z inc live3 cells3 words3 s3 :=
      ⟨hreal3, hnat2.of_nonWideEq hbnw3,
        fun v hv => hlm3 _ (hlm2 _ (inv.liveW v hv)), hlm3 _ (hlm2 _ inv.liveBud), hlm3 _ (hlm2 _ inv.liveP),
        fun v => (hbkz3 _ (by intro h; cases h)).trans ((hbkz2 _ (by intro h; cases h) (by intro h; cases h)).trans (inv.valW v)),
        (hbkz3 _ (by intro h; cases h)).trans ((hbkz2 _ (by intro h; cases h) (by intro h; cases h)).trans inv.valBud),
        (hbkz3 _ (by intro h; cases h)).trans ((hbkz2 _ (by intro h; cases h) (by intro h; cases h)).trans inv.valP),
        inv.pLeInit,
        fun v => (hwOth3 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans
          ((hwOth2 _ (by intro h; cases h) (by intro h; cases h)).trans (inv.valBestZ v)),
        fun t ht => (hw_03_gt ⟨.bkzZ, t.val⟩ (Or.inl rfl) ht).trans (inv.valZ_gt t ht),
        (hsl_03 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
        (hsl_03 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
        (hsl3 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((hsl2 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((congrFun hm1 _).trans inv.slotFound)),
        (hsl3 SLOT_U (by unfold SLOT_U; omega)).trans ((hsl2 SLOT_U (by unfold SLOT_U; omega)).trans ((congrFun hm1 _).trans inv.slotU)),
        (hsl3 SLOT_TOP_NZ (by unfold SLOT_TOP_NZ; omega)).trans (htop2.trans ((congrFun hm1 _).trans inv.slotTop)),
        h29_3.trans (h29_2.trans (h29_1.trans inv.reg29))⟩
    -- Enter `zigzagLoop_at` with `m := 0`, `fuel := B`
    obtain ⟨s4, bs4, bc4, inc4, live4, cells4, words4, hcps4, hbs4, hbc4, hpc4, hinv4, hfr4, hlm4, hsl4, h30_4, hnorm4, hopt4⟩ :=
      zigzagLoop_at ctx hu1s topNz hu_top htop_s z hz_nz ih B 0 (Nat.zero_add B) inc live3 cells3 words3 s3 hpc3 hinv3
        (hlm3 _ hLiveC2) ((hbkz3 _ (by intro h; cases h)).trans hValC2)
        ((hwOth3 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans hMode2)
        (by rw [hZ3, zzVal_zero]) (by rw [hSt3, zzStep_zero]) (by rw [hW1_3, zzVal_zero])
    have hfr_03 : EnumFrame s (u' + 1) cells cells3 words words3 :=
      ⟨hbnw2.trans hbnw3,
        fun _ _ => (hbkz3 _ (by intro h; cases h)).trans (hbkz2 _ (by intro h; cases h) (by intro h; cases h)),
        fun v hv => (hbkz3 _ (by intro h; cases h)).trans (hbkz2 _ (by intro h; injection h; omega) (by intro h; cases h)),
        fun _ _ => (hbkz3 _ (by intro h; cases h)).trans (hbkz2 _ (by intro h; cases h) (by intro h; cases h)),
        fun j hj => (hwOth3 _ (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans
          (hwOth2 _ (by intro h; cases h) (by intro h; cases h)),
        hw_03_gt⟩
    -- Telescoping bound: `N + (B * 3 * M + 1) * N = 3 * N * (1 + B * M) - N = 3 * N * maxEnumNodes 2 (u' + 2) - N`
    have hstep_eq : N + (B * 3 * M + 1) * N = 3 * N * maxEnumNodes 2 (u' + 2) - N := by
      have hmax : maxEnumNodes 2 (u' + 2) = 1 + B * M := rfl
      rw [hmax]; have : 3 * N * (1 + B * M) = N + (B * 3 * M + 1) * N + N := by ring
      omega
    have hpreS : 4 + bs2 + bs3 ≤ N := by dsimp only [N]; unfold enumNodeCycles; omega
    have hpreC : 4 + bc2 + bc3 ≤ N := by dsimp only [N]; unfold enumNodeCycles; omega
    refine ⟨s4, _, _, inc4, live4, cells4, words4,
      ((hcps1.trans hcps2).trans hcps3).trans hcps4,
      by change bs4 ≤ (B * 3 * M + 1) * N at hbs4; change _ ≤ 3 * N * maxEnumNodes 2 (u' + 2) - N; omega,
      by change bc4 ≤ (B * 3 * M + 1) * N at hbc4; change _ ≤ 3 * N * maxEnumNodes 2 (u' + 2) - N; omega,
      hpc4, hinv4, hfr_03.trans hfr4,
      fun bc h => hlm4 _ (hlm3 _ (hlm2 _ h)), hsl_03.trans hsl4,
      h30_4.trans (h30_3.trans (h30_2.trans h30_1)), hnorm4, ?_⟩
    intro w hw_gt
    obtain ⟨j, hj⟩ := zzVal_surjective z0 hs0_cases (w uFin)
    exact hopt4 w hw_gt ⟨j, Nat.zero_le j, hj.symm⟩

/-- Positive-coordinate loop for the symmetry-broken top level `u' + 1`, proved by induction on
remaining fuel `fuel` where `kVal + fuel = levelBranchBound 2 (u' + 1)` and `1 ≤ kVal`. -/
private theorem symPosLoop_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop u' : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    (hu1s : u' + 1 < stop - pos) (fuel : Nat) :
    ∀ (kVal : Nat) (hk1 : 1 ≤ kVal) (hk_eq : kVal + fuel = levelBranchBound 2 (u' + 1))
      (inc : EnumIncumbent sState pos stop ctx.stopLe)
      (live : BkzCell → Prop) (cells : AnyCell → Int) (words : BkzWord → Word)
      (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_TEST_N)
      (inv : EnumCommonInv ctx (u' + 1) (u' + 1) (fun _ => 0) inc live cells words s0)
      (hMode : words ⟨.bkzMode, u' + 1⟩ = BitVec.ofNat 64 0)
      (hZcur : words ⟨.bkzZ, u' + 1⟩ = BitVec.ofInt 64 (kVal : Int))
      (hW1 : cells (.base ⟨.wide, 1⟩) = blockD1 sState pos stop ctx.stopLe ⟨u' + 1, hu1s⟩ * (kVal : Int)),
      ∃ t bs bc inc' live' cells' words',
        Cps (bkzImage cfg) regions s0 t bs bc ∧
        bs ≤ (fuel * 3 * maxEnumNodes 2 (u' + 1) + 1) * enumNodeCycles cfg ∧
        bc ≤ (fuel * 3 * maxEnumNodes 2 (u' + 1) + 1) * enumNodeCycles cfg ∧
        t.pc = pcAt IDX_ENUM_BACKTRACK ∧
        EnumCommonInv ctx (u' + 1) (stop - pos) (fun _ => 0) inc' live' cells' words' t ∧
        EnumFrame (stop - pos) (u' + 1) cells cells' words words' ∧
        (∀ bc : BkzCell, live bc → live' bc) ∧
        SlotsBelowEq heap 53 s0 t ∧
        t.getReg .x30 = s0.getReg .x30 ∧
        inc'.norm ≤ inc.norm ∧
        (∀ w : Fin (stop - pos) → Int,
          (∀ t : Fin (stop - pos), u' + 1 < t.val → w t = 0) →
          (kVal : Int) ≤ w ⟨u' + 1, hu1s⟩ →
          inc'.norm ≤ rvClearedNorm sState pos stop ctx.stopLe w) := by
  let s := stop - pos
  let uFin : Fin s := ⟨u' + 1, hu1s⟩
  let D := blockD1 sState pos stop ctx.stopLe uFin
  let B := levelBranchBound 2 (u' + 1)
  let N := enumNodeCycles cfg
  let M := maxEnumNodes 2 (u' + 1)
  have hs_le36 : s ≤ 36 := le_trans ctx.sLe ctx.betaLe
  have hD_pos : 0 < D := blockD1_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
  have hB_lt20 : B < 2 ^ 20 := levelBranchBound_two_lt_pow20 (by omega)
  have hM_pos : 1 ≤ M := maxEnumNodes_pos 2 (u' + 1)
  have htail0 : blockTailSum sState pos stop ctx.stopLe (fun _ => 0) uFin = 0 := by
    unfold blockTailSum; simp
  have hpPrev0 : rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) (fun _ => 0) = 0 := by
    unfold rvSuffixNorm; refine Finset.sum_eq_zero fun v _ => ?_
    have hnum : blockNumer sState pos stop ctx.stopLe (fun _ => 0) v = 0 := by
      unfold blockNumer blockTailSum; simp
    rw [hnum]; ring
  induction fuel with
  | zero =>
    intro kVal hk1 hk_eq inc live cells words s0 hpc inv hMode hZcur hW1
    have hk_B : kVal = B := by omega
    have hN_nat : (D * (kVal : Int)).natAbs < 2 ^ (32 * (detLimbBound cfg + 2)) := by
      have h := numer_natAbs_lt_limb ctx hu1s (v := (kVal : Int)) (C := 0)
        (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (by omega : kVal ≤ 2 ^ 48))
        (by simp; positivity)
      simpa only [add_zero] using h
    let newP := (0 : Int) + rvWeight sState pos stop ctx.stopLe uFin * (D * (kVal : Int)) ^ 2
    -- At `kVal = B`, `inc.budget < newP` MUST hold (else interval `[0, B]` has `B + 1 ≤ B` points!).
    have hprune : inc.budget < newP := by
      by_contra hle; push Not at hle
      have hbud_lt : inc.budget < rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
        unfold EnumIncumbent.budget EnumIncumbent.norm; linarith [inc.bestZ_le_init]
      have hlo_b : rvWeight sState pos stop ctx.stopLe uFin * (D * 0 + blockTailSum sState pos stop ctx.stopLe (fun _ => 0) uFin) ^ 2 ≤
          rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
        rw [htail0]; simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        have := (EnumIncumbent.init sState pos stop (by have := ctx.s_ge_two; omega) ctx.stopLe).norm_pos ctx
        unfold EnumIncumbent.norm EnumIncumbent.init at this; linarith
      have hhi_b : rvWeight sState pos stop ctx.stopLe uFin * (D * (kVal : Int) + blockTailSum sState pos stop ctx.stopLe (fun _ => 0) uFin) ^ 2 ≤
          rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
        rw [htail0, add_zero]; dsimp only [newP] at hle; linarith
      have hbr := rv_level_branch_count ctx uFin (fun _ => 0) (Nat.cast_nonneg kVal) hlo_b hhi_b
      have hsub : ((kVal : Int) - 0).toNat = kVal := by omega
      rw [hsub] at hbr
      change kVal + 1 ≤ B at hbr
      omega
    obtain ⟨s1, bs1, bc1, live1, cells1, hcps1, hbs1, hbc1, hreal1, hlm1, hbnw1, hsl1, htop1, h29_1, h30_1, hbr1⟩ :=
      blk09_enumTestN_at ctx hu1s (D * (kVal : Int)) 0 inc.budget
        hN_nat le_rfl (by positivity) (inc.budget_nonneg ctx) (inc.budget_lt_pow ctx)
        (inv.liveW (u' + 1) hu1s) inv.liveP inv.liveBud hW1 (inv.valW uFin) (inv.valP.trans hpPrev0) inv.valBud
        s0 hpc inv.reg29 inv.slotU inv.realizes
    have hpr := hprune; dsimp only [newP, uFin] at hpr; simp only [hpr, ↓reduceIte] at hbr1
    obtain ⟨hpc1, hU1, hbkz1⟩ := hbr1
    obtain ⟨s2, bs2, hcps2, hbs2, hpc2, hreal2, htop2, hsl2, h29_2, h30_2⟩ :=
      blk11_enumPrune_at ctx (by omega) (by omega) s1 hpc1 (h29_1.trans inv.reg29)
        ((hsl1 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS) hU1 (htop1.trans inv.slotTop) hreal1
    simp only [↓reduceIte] at htop2
    have hsl_02 : SlotsBelowEq heap 53 s0 s2 := (hsl1.mono (by omega)).trans (hsl2.mono (by omega))
    have hinv2 : EnumCommonInv ctx (u' + 1) s (fun _ => 0) inc live1 cells1 words s2 :=
      ⟨hreal2, inv.nat.of_nonWideEq hbnw1, fun v hv => hlm1 _ (inv.liveW v hv), hlm1 _ inv.liveBud,
        hlm1 _ inv.liveP, fun v => (hbkz1 _).trans (inv.valW v), (hbkz1 _).trans inv.valBud,
        (hbkz1 _).trans inv.valP, inv.pLeInit, inv.valBestZ, inv.valZ_gt,
        (hsl_02 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
        (hsl_02 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
        (hsl2 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((hsl1 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans inv.slotFound),
        (hsl2 SLOT_U (by unfold SLOT_U; omega)).trans hU1, htop2,
        h29_2.trans (h29_1.trans inv.reg29)⟩
    refine ⟨s2, _, _, inc, live1, cells1, words, hcps1.trans hcps2,
      by unfold enumNodeCycles; omega,
      by unfold enumNodeCycles; omega,
      hpc2, hinv2,
      ⟨hbnw1, fun _ _ => hbkz1 _, fun _ _ => hbkz1 _, fun _ _ => hbkz1 _, PersistEq.refl words, fun _ _ _ => rfl⟩,
      hlm1, hsl_02, h30_2.trans h30_1, le_rfl, ?_⟩
    intro w hw_gt hw_ge
    have hnum : blockNumer sState pos stop ctx.stopLe w uFin = D * w uFin := by
      unfold blockNumer
      rw [blockTailSum_congr_suffix sState pos stop ctx.stopLe uFin (fun t ht => hw_gt t ht), htail0, add_zero]
    have hsq : (D * (kVal : Int)) ^ 2 ≤ (D * w uFin) ^ 2 := by
      have h1 : 0 ≤ D * (kVal : Int) := mul_nonneg hD_pos.le (Nat.cast_nonneg _)
      have h2 : D * (kVal : Int) ≤ D * w uFin := mul_le_mul_of_nonneg_left hw_ge hD_pos.le
      rw [sq, sq]; exact mul_le_mul h2 h2 h1 (le_trans h1 h2)
    have hw_pos := rvWeight_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
    have hpPrev_w : rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) w = 0 :=
      (rvSuffixNorm_congr sState pos stop ctx.stopLe (u' + 2) (fun t ht => hw_gt t (by omega))).trans hpPrev0
    have hstep := rvSuffixNorm_step sState pos stop ctx.stopLe (u' + 1) hu1s w
    have hle_norm := rvSuffixNorm_le_rvClearedNorm sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe (u' + 1) w
    rw [hpPrev_w, hnum] at hstep
    have hmul := mul_le_mul_of_nonneg_left hsq hw_pos.le
    unfold EnumIncumbent.budget at hprune; dsimp only [newP] at hprune; linarith
  | succ fuel ih =>
    intro kVal hk1 hk_eq inc live cells words s0 hpc inv hMode hZcur hW1
    have hN_nat : (D * (kVal : Int)).natAbs < 2 ^ (32 * (detLimbBound cfg + 2)) := by
      have h := numer_natAbs_lt_limb ctx hu1s (v := (kVal : Int)) (C := 0)
        (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (by omega : kVal ≤ 2 ^ 48))
        (by simp; positivity)
      simpa only [add_zero] using h
    let newP := (0 : Int) + rvWeight sState pos stop ctx.stopLe uFin * (D * (kVal : Int)) ^ 2
    obtain ⟨s1, bs1, bc1, live1, cells1, hcps1, hbs1, hbc1, hreal1, hlm1, hbnw1, hsl1, htop1, h29_1, h30_1, hbr1⟩ :=
      blk09_enumTestN_at ctx hu1s (D * (kVal : Int)) 0 inc.budget
        hN_nat le_rfl (by positivity) (inc.budget_nonneg ctx) (inc.budget_lt_pow ctx)
        (inv.liveW (u' + 1) hu1s) inv.liveP inv.liveBud hW1 (inv.valW uFin) (inv.valP.trans hpPrev0) inv.valBud
        s0 hpc inv.reg29 inv.slotU inv.realizes
    by_cases hprune : inc.budget < newP
    · -- Pruned at `kVal`: `blk11` resets `SLOT_TOP_NZ := s` and jumps to `BACKTRACK`
      have hpr := hprune; dsimp only [newP, uFin] at hpr; simp only [hpr, ↓reduceIte] at hbr1
      obtain ⟨hpc1, hU1, hbkz1⟩ := hbr1
      obtain ⟨s2, bs2, hcps2, hbs2, hpc2, hreal2, htop2, hsl2, h29_2, h30_2⟩ :=
        blk11_enumPrune_at ctx (by omega) (by omega) s1 hpc1 (h29_1.trans inv.reg29)
          ((hsl1 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS) hU1 (htop1.trans inv.slotTop) hreal1
      simp only [↓reduceIte] at htop2
      have hsl_02 : SlotsBelowEq heap 53 s0 s2 := (hsl1.mono (by omega)).trans (hsl2.mono (by omega))
      have hinv2 : EnumCommonInv ctx (u' + 1) s (fun _ => 0) inc live1 cells1 words s2 :=
        ⟨hreal2, inv.nat.of_nonWideEq hbnw1, fun v hv => hlm1 _ (inv.liveW v hv), hlm1 _ inv.liveBud,
          hlm1 _ inv.liveP, fun v => (hbkz1 _).trans (inv.valW v), (hbkz1 _).trans inv.valBud,
          (hbkz1 _).trans inv.valP, inv.pLeInit, inv.valBestZ, inv.valZ_gt,
          (hsl_02 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
          (hsl_02 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
          (hsl2 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((hsl1 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans inv.slotFound),
          (hsl2 SLOT_U (by unfold SLOT_U; omega)).trans hU1, htop2,
          h29_2.trans (h29_1.trans inv.reg29)⟩
      have hN_le : 1 * N ≤ ((fuel + 1) * 3 * M + 1) * N := Nat.mul_le_mul_right N (by omega)
      refine ⟨s2, _, _, inc, live1, cells1, words, hcps1.trans hcps2,
        by change bs1 + bs2 ≤ ((fuel + 1) * 3 * M + 1) * N
           have : bs1 + bs2 ≤ N := by dsimp only [N]; unfold enumNodeCycles; omega
           omega,
        by change bc1 + bs2 ≤ ((fuel + 1) * 3 * M + 1) * N
           have : bc1 + bs2 ≤ N := by dsimp only [N]; unfold enumNodeCycles; omega
           omega,
        hpc2, hinv2,
        ⟨hbnw1, fun _ _ => hbkz1 _, fun _ _ => hbkz1 _, fun _ _ => hbkz1 _, PersistEq.refl words, fun _ _ _ => rfl⟩,
        hlm1, hsl_02, h30_2.trans h30_1, le_rfl, ?_⟩
      intro w hw_gt hw_ge
      have hnum : blockNumer sState pos stop ctx.stopLe w uFin = D * w uFin := by
        unfold blockNumer
        rw [blockTailSum_congr_suffix sState pos stop ctx.stopLe uFin (fun t ht => hw_gt t ht), htail0, add_zero]
      have hsq : (D * (kVal : Int)) ^ 2 ≤ (D * w uFin) ^ 2 := by
        have h1 : 0 ≤ D * (kVal : Int) := mul_nonneg hD_pos.le (Nat.cast_nonneg _)
        have h2 : D * (kVal : Int) ≤ D * w uFin := mul_le_mul_of_nonneg_left hw_ge hD_pos.le
        rw [sq, sq]; exact mul_le_mul h2 h2 h1 (le_trans h1 h2)
      have hw_pos := rvWeight_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe uFin
      have hpPrev_w : rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) w = 0 :=
        (rvSuffixNorm_congr sState pos stop ctx.stopLe (u' + 2) (fun t ht => hw_gt t (by omega))).trans hpPrev0
      have hstep := rvSuffixNorm_step sState pos stop ctx.stopLe (u' + 1) hu1s w
      have hle_norm := rvSuffixNorm_le_rvClearedNorm sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe (u' + 1) w
      rw [hpPrev_w, hnum] at hstep
      have hmul := mul_le_mul_of_nonneg_left hsq hw_pos.le
      unfold EnumIncumbent.budget at hprune; dsimp only [newP] at hprune; linarith
    · -- Accepted at `kVal`: `blk09 → zigzagSubtree_at u' → blk12_cont (mode=0) → blk13 → ih (kVal + 1)`
      have hu_ne0 : u' + 1 ≠ 0 := by omega
      have hpr := hprune; dsimp only [newP, uFin] at hpr; simp only [hpr, hu_ne0, ↓reduceIte] at hbr1
      obtain ⟨hpc1, hU1, hLiveP1, hValP1, hbkz1⟩ := hbr1
      let zChild : Fin s → Int := Function.update (fun _ => 0) uFin (kVal : Int)
      have hzChild_suf : rvSuffixNorm sState pos stop ctx.stopLe (u' + 1) zChild = newP := by
        rw [rvSuffixNorm_step sState pos stop ctx.stopLe (u' + 1) hu1s zChild]
        have hp_eq : rvSuffixNorm sState pos stop ctx.stopLe (u' + 2) zChild = 0 :=
          (rvSuffixNorm_congr sState pos stop ctx.stopLe (u' + 2) fun t ht => by
            have hne : t ≠ uFin := by intro h; rw [h] at ht; dsimp [uFin] at ht; omega
            simp [zChild, Function.update, hne]).trans hpPrev0
        rw [hp_eq, blockNumer_update_self, htail0, add_zero]
      have hzChild_le : rvSuffixNorm sState pos stop ctx.stopLe (u' + 1) zChild ≤
          rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
        rw [hzChild_suf]; unfold EnumIncumbent.budget EnumIncumbent.norm at hprune; linarith [inc.bestZ_le_init]
      have hzChild_nz : ∃ t : Fin s, u' < t.val ∧ zChild t ≠ 0 :=
        ⟨uFin, by dsimp [uFin]; omega, by simp [zChild]; omega⟩
      have hinv1 : EnumCommonInv ctx u' (u' + 1) zChild inc live1 cells1 words s1 := by
        refine ⟨hreal1, inv.nat.of_nonWideEq hbnw1, fun v hv => hlm1 _ (inv.liveW v hv),
          hlm1 _ inv.liveBud, hLiveP1, fun v => (hbkz1 _ (by intro h; cases h)).trans (inv.valW v),
          (hbkz1 _ (by intro h; cases h)).trans inv.valBud, hValP1.trans hzChild_suf.symm, hzChild_le,
          inv.valBestZ, ?_,
          (hsl1 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
          (hsl1 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
          (hsl1 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans inv.slotFound,
          hU1, htop1.trans inv.slotTop, h29_1.trans inv.reg29⟩
        intro t ht
        by_cases htu : t = uFin
        · subst htu; simp only [zChild, Function.update_self]; exact hZcur
        · have hgt : u' + 1 < t.val := by have : t.val ≠ u' + 1 := fun h => htu (Fin.ext h); omega
          simp only [zChild, Function.update, htu, ↓reduceIte]; exact inv.valZ_gt t hgt
      -- Run `zigzagSubtree_at u'` with `topNz = u' + 1`
      obtain ⟨s2, bs2, bc2, inc2, live2, cells2, words2, hcps2, hbs2, hbc2, hpc2, hinv2, hfr2, hlm2, hsl2, h30_2, hnorm2, hopt2⟩ :=
        zigzagSubtree_at ctx u' (by omega) (u' + 1) (by omega) hu1s zChild hzChild_nz inc live1 cells1 words s1 hpc1 hinv1
      -- Backtrack from `u'` to `u' + 1` via `blk12_enumBacktrack_cont_at` (`mode = 0`)
      have hMode2 : words2 ⟨.bkzMode, u' + 1⟩ = BitVec.ofNat 64 0 :=
        (hfr2.words_gt ⟨.bkzMode, u' + 1⟩ (Or.inr (Or.inl rfl)) (by dsimp; omega)).trans hMode
      obtain ⟨s3, bs3, hcps3, hbs3, hpc3, hU3, htop3, hreal3, hsl3, h29_3, h30_3⟩ :=
        blk12_enumBacktrack_cont_at ctx hu1s (Or.inl rfl) hMode2 s2 hpc2 hinv2.reg29 hinv2.slotS hinv2.slotU hinv2.realizes
      simp only [↓reduceIte] at hpc3
      -- Advance symmetric coordinate via `blk13_enumAdvSym_at` (`kVal → kVal + 1`)
      have hZcur2 : words2 ⟨.bkzZ, u' + 1⟩ = BitVec.ofInt 64 (kVal : Int) :=
        (hfr2.words_gt ⟨.bkzZ, u' + 1⟩ (Or.inl rfl) (by dsimp; omega)).trans hZcur
      have hkNext_small : |((kVal : Int) + 1)| < (2 : Int) ^ 60 := by
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : kVal + 1 < 2 ^ 60)
      obtain ⟨s4, bs4, bc4, live4, cells4, words4, hcps4, hbs4, hbc4, hpc4, hreal4, hlm4, hbnw4, hW1_4, hbkz4,
          hZ4, hwOth4, hTop4, hsl4, h29_4, h30_4⟩ :=
        blk13_enumAdvSym_at ctx hu1s (kVal : Int) hkNext_small hinv2.nat hZcur2 s3 hpc3 (h29_3.trans hinv2.reg29)
          ((hsl3 SLOT_POS (by unfold SLOT_POS; omega)).trans hinv2.slotPos) hU3 hreal3
      have hsl_04 : SlotsBelowEq heap 53 s0 s4 :=
        (((hsl1.mono (by omega)).trans hsl2).trans (hsl3.mono (by omega))).trans (hsl4.mono (by omega))
      have hinv4 : EnumCommonInv ctx (u' + 1) (u' + 1) (fun _ => 0) inc2 live4 cells4 words4 s4 :=
        ⟨hreal4, hinv2.nat.of_nonWideEq hbnw4,
          fun v hv => hlm4 _ (hinv2.liveW v hv), hlm4 _ hinv2.liveBud,
          hlm4 _ (hlm2 _ (hlm1 _ inv.liveP)),
          fun v => (hbkz4 _ (by intro h; cases h)).trans (hinv2.valW v),
          (hbkz4 _ (by intro h; cases h)).trans hinv2.valBud,
          (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzPartial_gt (u' + 2) (by omega)).trans ((hbkz1 _ (by intro h; cases h)).trans inv.valP)),
          inv.pLeInit,
          fun v => (hwOth4 _ (by intro h; cases h) (by intro h; cases h)).trans (hinv2.valBestZ v),
          fun t ht => (hwOth4 _ (by intro h; injection h; omega) (by intro h; cases h)).trans
            ((hfr2.words_gt ⟨.bkzZ, t.val⟩ (Or.inl rfl) (by dsimp; omega)).trans (inv.valZ_gt t ht)),
          (hsl_04 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
          (hsl_04 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
          (hsl4 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((hsl3 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans hinv2.slotFound),
          (hsl4 SLOT_U (by unfold SLOT_U; omega)).trans hU3, hTop4,
          h29_4.trans (h29_3.trans hinv2.reg29)⟩
      have hMode4 : words4 ⟨.bkzMode, u' + 1⟩ = BitVec.ofNat 64 0 :=
        (hwOth4 _ (by intro h; cases h) (by intro h; cases h)).trans hMode2
      have hZ4' : words4 ⟨.bkzZ, u' + 1⟩ = BitVec.ofInt 64 ((kVal + 1 : Nat) : Int) := by
        rw [hZ4]; push_cast; rfl
      have hW1_4' : cells4 (.base ⟨.wide, 1⟩) = D * ((kVal + 1 : Nat) : Int) := by
        rw [hW1_4]; push_cast; rfl
      obtain ⟨s5, bs5, bc5, inc5, live5, cells5, words5, hcps5, hbs5, hbc5, hpc5, hinv5, hfr5, hlm5, hsl5, h30_5, hnorm5, hopt5⟩ :=
        ih (kVal + 1) (by omega) (by omega) inc2 live4 cells4 words4 s4 hpc4 hinv4 hMode4 hZ4' hW1_4'
      have hfr_04 : EnumFrame s (u' + 1) cells cells4 words words4 := by
        refine ⟨(hbnw1.trans hfr2.baseNonWide).trans hbnw4,
          fun v hv => (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzW v hv).trans (hbkz1 _ (by intro h; cases h))),
          fun v hv => (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzC_gt v (by omega)).trans (hbkz1 _ (by intro h; cases h))),
          fun v hv => (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzPartial_gt v (by omega)).trans (hbkz1 _ (by intro h; injection h with h'; injection h'; omega))),
          hfr2.persist.trans (fun j hj => hwOth4 _ (by intro h; cases h) (by intro h; cases h)),
          fun bw hk hi => ?_⟩
        have hne1 : bw ≠ ⟨.bkzZ, u' + 1⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
        have hne2 : bw.kind ≠ .bkzScalarTmp := by rcases hk with h | h | h <;> simp [h]
        exact (hwOth4 bw hne1 hne2).trans (hfr2.words_gt bw hk (by omega))
      have hheadS : bs1 + bs2 + bs3 + bs4 ≤ 3 * N * M := by
        have h1 : bs1 + bs3 + bs4 ≤ N := by dsimp only [N]; unfold enumNodeCycles; omega
        have h2 : N ≤ 3 * N * M := by have := Nat.le_mul_of_pos_right (3 * N) hM_pos; omega
        change bs2 ≤ 3 * N * M - N at hbs2
        omega
      have hheadC : bc1 + bc2 + bs3 + bc4 ≤ 3 * N * M := by
        have h1 : bc1 + bs3 + bc4 ≤ N := by dsimp only [N]; unfold enumNodeCycles; omega
        have h2 : N ≤ 3 * N * M := by have := Nat.le_mul_of_pos_right (3 * N) hM_pos; omega
        change bc2 ≤ 3 * N * M - N at hbc2
        omega
      have hmul_id : 3 * N * M + (fuel * 3 * M + 1) * N = ((fuel + 1) * 3 * M + 1) * N := by ring
      refine ⟨s5, _, _, inc5, live5, cells5, words5,
        (((hcps1.trans hcps2).trans hcps3).trans hcps4).trans hcps5,
        by change bs5 ≤ (fuel * 3 * M + 1) * N at hbs5; change _ ≤ ((fuel + 1) * 3 * M + 1) * N; omega,
        by change bc5 ≤ (fuel * 3 * M + 1) * N at hbc5; change _ ≤ ((fuel + 1) * 3 * M + 1) * N; omega,
        hpc5, hinv5, hfr_04.trans hfr5,
        fun bc h => hlm5 _ (hlm4 _ (hlm2 _ (hlm1 _ h))), hsl_04.trans hsl5,
        h30_5.trans (h30_4.trans (h30_3.trans (h30_2.trans h30_1))), hnorm5.trans hnorm2, ?_⟩
      intro w hw_gt hw_ge
      by_cases hwk : w uFin = (kVal : Int)
      · have hagree : ∀ t : Fin s, u' < t.val → w t = zChild t := by
          intro t ht
          by_cases htu : t = uFin
          · subst htu; simp only [zChild, Function.update_self]; exact hwk
          · have hgt : u' + 1 < t.val := by have : t.val ≠ u' + 1 := fun h => htu (Fin.ext h); omega
            simp only [zChild, Function.update, htu, ↓reduceIte]; exact hw_gt t hgt
        exact hnorm5.trans (hopt2 w hagree)
      · exact hopt5 w hw_gt (by dsimp only [uFin] at hwk; push_cast; omega)

/-- Exact execution and optimality of the symmetry-broken subtree rooted at `IDX_ENUM_ENTER`
with `SLOT_TOP_NZ = s` and all coordinates above `u` equal to `0`. -/
theorem symSubtree_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState) (u : Nat) :
    ∀ (hus : u < stop - pos)
      (inc : EnumIncumbent sState pos stop ctx.stopLe)
      (live : BkzCell → Prop) (cells : AnyCell → Int) (words : BkzWord → Word)
      (s0 : State) (hpc : s0.pc = pcAt IDX_ENUM_ENTER)
      (inv : EnumCommonInv ctx u (stop - pos) (fun _ => 0) inc live cells words s0),
      ∃ t bs bc inc' live' cells' words',
        Cps (bkzImage cfg) regions s0 t bs bc ∧
        bs ≤ 3 * enumNodeCycles cfg * maxEnumNodes 2 (u + 1) - enumNodeCycles cfg ∧
        bc ≤ 3 * enumNodeCycles cfg * maxEnumNodes 2 (u + 1) - enumNodeCycles cfg ∧
        t.pc = pcAt IDX_ENUM_BACKTRACK ∧
        EnumCommonInv ctx u (stop - pos) (fun _ => 0) inc' live' cells' words' t ∧
        EnumFrame (stop - pos) u cells cells' words words' ∧
        (∀ bc : BkzCell, live bc → live' bc) ∧
        SlotsBelowEq heap 53 s0 t ∧
        t.getReg .x30 = s0.getReg .x30 ∧
        inc'.norm ≤ inc.norm ∧
        (∀ w : Fin (stop - pos) → Int, w ≠ 0 →
          (∀ t : Fin (stop - pos), u < t.val → w t = 0) →
          inc'.norm ≤ rvClearedNorm sState pos stop ctx.stopLe w) := by
  let s := stop - pos
  let N := enumNodeCycles cfg
  induction u with
  | zero =>
    intro hus inc live cells words s0 hpc inv
    obtain ⟨s1, hcps1, hpc1, hm1, h29_1, h30_1⟩ :=
      blk06_enumEnter_sym0_at ctx s0 hpc inv.reg29 inv.slotTop inv.slotS inv.slotU
    have hM1 : maxEnumNodes 2 1 = 4 := maxEnumNodes_two_one
    have hinv1 : EnumCommonInv ctx 0 s (fun _ => 0) inc live cells words s1 :=
      ⟨inv.realizes.of_mem_eq hm1, inv.nat, inv.liveW, inv.liveBud, inv.liveP, inv.valW, inv.valBud,
        inv.valP, inv.pLeInit, inv.valBestZ, inv.valZ_gt,
        (congrFun hm1 _).trans inv.slotPos, (congrFun hm1 _).trans inv.slotS,
        (congrFun hm1 _).trans inv.slotFound, (congrFun hm1 _).trans inv.slotU,
        (congrFun hm1 _).trans inv.slotTop, h29_1.trans inv.reg29⟩
    refine ⟨s1, 6, 6, inc, live, cells, words, hcps1,
      by rw [hM1]; unfold enumNodeCycles; omega,
      by rw [hM1]; unfold enumNodeCycles; omega,
      hpc1, hinv1, EnumFrame.refl s 0 cells words, fun _ h => h, SlotsBelowEq.of_mem_eq hm1, h30_1, le_rfl, ?_⟩
    intro w hw_ne hw_gt
    -- Since `w ≠ 0` and `∀ t > 0, w t = 0`, we have `w 0 ≠ 0`, so `(w 0)^2 ≥ 1`, hence `rvClearedNorm w ≥ initNorm ≥ inc.norm`.
    have hw0_ne : w ⟨0, hus⟩ ≠ 0 := by
      intro h0; apply hw_ne; funext t
      by_cases ht0 : t.val = 0
      · exact (congrArg w (Fin.ext ht0)).trans h0
      · exact hw_gt t (by omega)
    have hsq1 : 1 ≤ (w ⟨0, hus⟩) ^ 2 := by
      have h1 : 1 ≤ |w ⟨0, hus⟩| := Int.one_le_abs hw0_ne
      have h2 : (1 : Int) * 1 ≤ |w ⟨0, hus⟩| * |w ⟨0, hus⟩| := mul_le_mul h1 h1 (by norm_num) (abs_nonneg _)
      rw [← sq, ← sq, sq_abs, one_pow] at h2; linarith
    have hnorm_w : rvClearedNorm sState pos stop ctx.stopLe w =
        (w ⟨0, hus⟩) ^ 2 * rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
      have h1 : rvSuffixNorm sState pos stop ctx.stopLe 1 w = 0 := by
        unfold rvSuffixNorm; refine Finset.sum_eq_zero fun v hv => ?_
        have hv1 : 1 ≤ v.val := (Finset.mem_filter.mp hv).2
        have hnum : blockNumer sState pos stop ctx.stopLe w v = 0 := by
          unfold blockNumer blockTailSum
          rw [hw_gt v (by omega), mul_zero, zero_add]
          exact Finset.sum_eq_zero fun t ht => by
            have : 0 < t.val := by have := Finset.mem_Ioi.mp ht; omega
            rw [hw_gt t this, mul_zero]
        rw [hnum]; ring
      rw [← rvSuffixNorm_zero, rvSuffixNorm_step sState pos stop ctx.stopLe 0 hus w, h1, zero_add]
      have htail0 : blockTailSum sState pos stop ctx.stopLe w ⟨0, hus⟩ = 0 := by
        unfold blockTailSum; exact Finset.sum_eq_zero fun t ht => by
          have : 0 < t.val := Fin.lt_def.mp (Finset.mem_Ioi.mp ht)
          rw [hw_gt t this, mul_zero]
      unfold blockNumer; rw [htail0, add_zero]
      rw [rvClearedNorm_unit0 sState ctx.boundary.valid ctx.boundary.independent pos stop (by omega) ctx.stopLe]
      ring
    have hinit_pos : 0 < rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) :=
      (EnumIncumbent.init sState pos stop (by omega) ctx.stopLe).norm_pos ctx
    rw [hnorm_w]
    have hmul := mul_le_mul_of_nonneg_right hsq1 hinit_pos.le
    rw [one_mul] at hmul
    exact inc.bestZ_le_init.trans hmul
  | succ u' ih =>
    intro hu1s inc live cells words s0 hpc inv
    let uFin : Fin s := ⟨u' + 1, hu1s⟩
    let D := blockD1 sState pos stop ctx.stopLe uFin
    let B := levelBranchBound 2 (u' + 1)
    let M := maxEnumNodes 2 (u' + 1)
    have hB_pos : 1 ≤ B := levelBranchBound_two_pos (u' + 1)
    have hM_pos : 1 ≤ M := maxEnumNodes_pos 2 (u' + 1)
    have hp0_eq : rvSuffixNorm sState pos stop ctx.stopLe (u' + 1) (fun _ => 0) = 0 := by
      unfold rvSuffixNorm; refine Finset.sum_eq_zero fun v _ => ?_
      have hnum : blockNumer sState pos stop ctx.stopLe (fun _ => 0) v = 0 := by
        unfold blockNumer blockTailSum; simp
      rw [hnum]; ring
    have hp0_le : rvSuffixNorm sState pos stop ctx.stopLe (u' + 1) (fun _ => 0) ≤
        rvClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
      rw [hp0_eq]; exact ((EnumIncumbent.init sState pos stop (by omega) ctx.stopLe).norm_pos ctx).le
    -- Step A: `blk06_enumEnter_sym_at` (sets `bkzZ[u'+1] := 0`, `bkzMode[u'+1] := 0`, `bkzPartial[u'+1] := 0`, `SLOT_U := u'`)
    obtain ⟨s1, hcps1, hpc1, hU1, hTop1, hreal1, hsl1, h29_1, h30_1⟩ :=
      blk06_enumEnter_sym_at ctx (by omega) hu1s s0 hpc inv.reg29 inv.slotTop inv.slotS inv.slotU inv.realizes
    let live1 := addLive live (.bkz ⟨.bkzPartial, u' + 1⟩)
    let cells1 := updateMap cells (.bkz ⟨.bkzPartial, u' + 1⟩) 0
    let words1 := updateMap (updateMap words ⟨.bkzZ, u' + 1⟩ 0#64) ⟨.bkzMode, u' + 1⟩ 0#64
    have hinv1 : EnumCommonInv ctx u' s (fun _ => 0) inc live1 cells1 words1 s1 := by
      refine ⟨hreal1, inv.nat.of_nonWideEq BaseNonWideEq.update_bkz,
        fun v hv => Or.inl (inv.liveW v hv), Or.inl inv.liveBud, Or.inr rfl,
        fun v => by
          have hne : AnyCell.bkz ⟨.bkzW, v.val⟩ ≠ AnyCell.bkz ⟨.bkzPartial, u' + 1⟩ := by intro h; cases h
          simp only [cells1, updateMap, hne, ↓reduceIte]; exact inv.valW v,
        by
          have hne : AnyCell.bkz ⟨.bkzBudget, 0⟩ ≠ AnyCell.bkz ⟨.bkzPartial, u' + 1⟩ := by intro h; cases h
          simp only [cells1, updateMap, hne, ↓reduceIte]; exact inv.valBud,
        by simp only [cells1, updateMap, ↓reduceIte]; exact hp0_eq.symm, hp0_le,
        fun v => by
          have h1 : (⟨.bkzBestZ, v.val⟩ : BkzWord) ≠ ⟨.bkzMode, u' + 1⟩ := by intro h; cases h
          have h2 : (⟨.bkzBestZ, v.val⟩ : BkzWord) ≠ ⟨.bkzZ, u' + 1⟩ := by intro h; cases h
          simp only [words1, updateMap, h1, h2, ↓reduceIte]; exact inv.valBestZ v, ?_,
        (hsl1 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
        (hsl1 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
        (hsl1 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans inv.slotFound,
        by simpa only [Nat.add_sub_cancel] using hU1, hTop1, h29_1.trans inv.reg29⟩
      intro t ht
      have h1 : (⟨.bkzZ, t.val⟩ : BkzWord) ≠ ⟨.bkzMode, u' + 1⟩ := by intro h; cases h
      by_cases htu : t.val = u' + 1
      · have heq : (⟨.bkzZ, t.val⟩ : BkzWord) = ⟨.bkzZ, u' + 1⟩ := by rw [htu]
        simp only [words1, updateMap, h1, heq, ↓reduceIte]; rfl
      · have h2 : (⟨.bkzZ, t.val⟩ : BkzWord) ≠ ⟨.bkzZ, u' + 1⟩ := by intro h; injection h; exact htu ‹_›
        simp only [words1, updateMap, h1, h2, ↓reduceIte]; exact inv.valZ_gt t (by omega)
    -- Step B: recursive `symSubtree_at u'`
    obtain ⟨s2, bs2, bc2, inc2, live2, cells2, words2, hcps2, hbs2, hbc2, hpc2, hinv2, hfr2, hlm2, hsl2, h30_2, hnorm2, hopt2⟩ :=
      ih (by omega) inc live1 cells1 words1 s1 hpc1 hinv1
    -- Step C: `blk12_enumBacktrack_cont_at` (`mode = 0`, `SLOT_U := u' + 1`)
    have hMode2 : words2 ⟨.bkzMode, u' + 1⟩ = BitVec.ofNat 64 0 :=
      (hfr2.words_gt ⟨.bkzMode, u' + 1⟩ (Or.inr (Or.inl rfl)) (by dsimp; omega)).trans (by simp [words1, updateMap])
    obtain ⟨s3, bs3, hcps3, hbs3, hpc3, hU3, htop3, hreal3, hsl3, h29_3, h30_3⟩ :=
      blk12_enumBacktrack_cont_at ctx hu1s (Or.inl rfl) hMode2 s2 hpc2 hinv2.reg29 hinv2.slotS hinv2.slotU hinv2.realizes
    simp only [↓reduceIte] at hpc3
    -- Step D: `blk13_enumAdvSym_at` (`zCur = 0 → 1`, `SLOT_TOP_NZ := u' + 1`, `wide[1] := D * 1`)
    have hZcur2 : words2 ⟨.bkzZ, u' + 1⟩ = BitVec.ofInt 64 0 := by
      have h1 := hfr2.words_gt ⟨.bkzZ, u' + 1⟩ (Or.inl rfl) (by dsimp; omega)
      have hne : (⟨.bkzZ, u' + 1⟩ : BkzWord) ≠ ⟨.bkzMode, u' + 1⟩ := by intro h; cases h
      rw [h1]; simp only [words1, updateMap, hne, ↓reduceIte]; rfl
    obtain ⟨s4, bs4, bc4, live4, cells4, words4, hcps4, hbs4, hbc4, hpc4, hreal4, hlm4, hbnw4, hW1_4, hbkz4,
        hZ4, hwOth4, hTop4, hsl4, h29_4, h30_4⟩ :=
      blk13_enumAdvSym_at ctx hu1s 0 (by norm_num) hinv2.nat hZcur2 s3 hpc3 (h29_3.trans hinv2.reg29)
        ((hsl3 SLOT_POS (by unfold SLOT_POS; omega)).trans hinv2.slotPos) hU3 hreal3
    have hsl_04 : SlotsBelowEq heap 53 s0 s4 :=
      (((hsl1.mono (by omega)).trans hsl2).trans (hsl3.mono (by omega))).trans (hsl4.mono (by omega))
    have hinv4 : EnumCommonInv ctx (u' + 1) (u' + 1) (fun _ => 0) inc2 live4 cells4 words4 s4 :=
      ⟨hreal4, hinv2.nat.of_nonWideEq hbnw4,
        fun v hv => hlm4 _ (hinv2.liveW v hv), hlm4 _ hinv2.liveBud,
        hlm4 _ (hlm2 _ (Or.inl inv.liveP)),
        fun v => (hbkz4 _ (by intro h; cases h)).trans (hinv2.valW v),
        (hbkz4 _ (by intro h; cases h)).trans hinv2.valBud,
        (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzPartial_gt (u' + 2) (by omega)).trans
          (by have hne : AnyCell.bkz ⟨.bkzPartial, u' + 2⟩ ≠ AnyCell.bkz ⟨.bkzPartial, u' + 1⟩ := by intro h; injection h with h'; injection h'; omega
              simp only [cells1, updateMap, hne, ↓reduceIte]; exact inv.valP)),
        inv.pLeInit,
        fun v => (hwOth4 _ (by intro h; cases h) (by intro h; cases h)).trans (hinv2.valBestZ v),
        fun t ht => (hwOth4 _ (by intro h; injection h; omega) (by intro h; cases h)).trans
          ((hfr2.words_gt ⟨.bkzZ, t.val⟩ (Or.inl rfl) (by dsimp; omega)).trans
            (by have h1 : (⟨.bkzZ, t.val⟩ : BkzWord) ≠ ⟨.bkzMode, u' + 1⟩ := by intro h; cases h
                have h2 : (⟨.bkzZ, t.val⟩ : BkzWord) ≠ ⟨.bkzZ, u' + 1⟩ := by intro h; injection h; omega
                simp only [words1, updateMap, h1, h2, ↓reduceIte]; exact inv.valZ_gt t ht)),
        (hsl_04 SLOT_POS (by unfold SLOT_POS; omega)).trans inv.slotPos,
        (hsl_04 SLOT_S (by unfold SLOT_S; omega)).trans inv.slotS,
        (hsl4 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans ((hsl3 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans hinv2.slotFound),
        (hsl4 SLOT_U (by unfold SLOT_U; omega)).trans hU3, hTop4,
        h29_4.trans (h29_3.trans hinv2.reg29)⟩
    have hMode4 : words4 ⟨.bkzMode, u' + 1⟩ = BitVec.ofNat 64 0 :=
      (hwOth4 _ (by intro h; cases h) (by intro h; cases h)).trans hMode2
    have hZ4' : words4 ⟨.bkzZ, u' + 1⟩ = BitVec.ofInt 64 ((1 : Nat) : Int) := by simpa using hZ4
    have hW1_4' : cells4 (.base ⟨.wide, 1⟩) = D * ((1 : Nat) : Int) := by simpa using hW1_4
    -- Step E: `symPosLoop_at` (`kVal := 1`, `fuel := B - 1`)
    obtain ⟨s5, bs5, bc5, inc5, live5, cells5, words5, hcps5, hbs5, hbc5, hpc5, hinv5, hfr5, hlm5, hsl5, h30_5, hnorm5, hopt5⟩ :=
      symPosLoop_at ctx hu1s (B - 1) 1 le_rfl (by omega) inc2 live4 cells4 words4 s4 hpc4 hinv4 hMode4 hZ4' hW1_4'
    have hfr_04 : EnumFrame s (u' + 1) cells cells4 words words4 := by
      refine ⟨(BaseNonWideEq.update_bkz.trans hfr2.baseNonWide).trans hbnw4,
        fun v hv => (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzW v hv).trans
          (by have hne : AnyCell.bkz ⟨.bkzW, v⟩ ≠ AnyCell.bkz ⟨.bkzPartial, u' + 1⟩ := by intro h; cases h
              simp only [cells1, updateMap, hne, ↓reduceIte])),
        fun v hv => (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzC_gt v (by omega)).trans
          (by have hne : AnyCell.bkz ⟨.bkzC, v⟩ ≠ AnyCell.bkz ⟨.bkzPartial, u' + 1⟩ := by intro h; cases h
              simp only [cells1, updateMap, hne, ↓reduceIte])),
        fun v hv => (hbkz4 _ (by intro h; cases h)).trans ((hfr2.bkzPartial_gt v (by omega)).trans
          (by have hne : AnyCell.bkz ⟨.bkzPartial, v⟩ ≠ AnyCell.bkz ⟨.bkzPartial, u' + 1⟩ := by intro h; injection h with h'; injection h'; omega
              simp only [cells1, updateMap, hne, ↓reduceIte])),
        ((PersistEq.update_nonPersist (by intro h; cases h)).trans (PersistEq.update_nonPersist (by intro h; cases h))).trans
          (hfr2.persist.trans (fun j hj => hwOth4 _ (by intro h; cases h) (by intro h; cases h))),
        fun bw hk hi => ?_⟩
      have h1 : bw ≠ ⟨.bkzZ, u' + 1⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
      have h2 : bw ≠ ⟨.bkzMode, u' + 1⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
      have h3 : bw.kind ≠ .bkzScalarTmp := by rcases hk with h | h | h <;> simp [h]
      exact (hwOth4 bw h1 h3).trans ((hfr2.words_gt bw hk (by omega)).trans
        (by simp only [words1, updateMap, h1, h2, ↓reduceIte]))
    -- Exact cycle bound: `3 * N * M + ((B - 1) * 3 * M + 1) * N ≤ 3 * N * (1 + B * M) - N`
    have hheadS : 47 + bs2 + bs3 + bs4 ≤ 3 * N * M := by
      have h1 : 47 + bs3 + bs4 ≤ N := by dsimp only [N]; unfold enumNodeCycles; omega
      have h2 : N ≤ 3 * N * M := by have := Nat.le_mul_of_pos_right (3 * N) hM_pos; omega
      change bs2 ≤ 3 * N * M - N at hbs2
      omega
    have hheadC : 48 + bc2 + bs3 + bc4 ≤ 3 * N * M := by
      have h1 : 48 + bs3 + bc4 ≤ N := by dsimp only [N]; unfold enumNodeCycles; omega
      have h2 : N ≤ 3 * N * M := by have := Nat.le_mul_of_pos_right (3 * N) hM_pos; omega
      change bc2 ≤ 3 * N * M - N at hbc2
      omega
    have htot_le : 3 * N * M + ((B - 1) * 3 * M + 1) * N ≤ 3 * N * maxEnumNodes 2 (u' + 2) - N := by
      have hmax : maxEnumNodes 2 (u' + 2) = 1 + B * M := rfl
      rw [hmax]
      have hB_eq : (B - 1) + 1 = B := by omega
      have h1 : 3 * N * M + ((B - 1) * 3 * M + 1) * N = 3 * N * (((B - 1) + 1) * M) + N := by ring
      rw [h1, hB_eq]
      have h2 : 3 * N * (1 + B * M) = 3 * N * (B * M) + 3 * N := by ring
      omega
    refine ⟨s5, _, _, inc5, live5, cells5, words5,
      (((hcps1.trans hcps2).trans hcps3).trans hcps4).trans hcps5,
      by change bs5 ≤ ((B - 1) * 3 * M + 1) * N at hbs5; change _ ≤ 3 * N * maxEnumNodes 2 (u' + 2) - N; omega,
      by change bc5 ≤ ((B - 1) * 3 * M + 1) * N at hbc5; change _ ≤ 3 * N * maxEnumNodes 2 (u' + 2) - N; omega,
      hpc5, hinv5, hfr_04.trans hfr5,
      fun bc h => hlm5 _ (hlm4 _ (hlm2 _ (Or.inl h))), hsl_04.trans hsl5,
      h30_5.trans (h30_4.trans (h30_3.trans (h30_2.trans h30_1))), hnorm5.trans hnorm2, ?_⟩
    intro w hw_ne hw_gt
    rcases lt_trichotomy (w uFin) 0 with hneg | hzero | hpos
    · -- `w (u'+1) < 0`: negate `w` by symmetry (`rvClearedNorm_neg`) and apply `hopt5`!
      let w' : Fin s → Int := fun i => -w i
      rw [← rvClearedNorm_neg sState pos stop ctx.stopLe w]
      exact hopt5 w' (fun t ht => by simp [w', hw_gt t ht]) (by dsimp only [w', uFin] at hneg ⊢; omega)
    · -- `w (u'+1) = 0`: apply `hopt2`!
      have hw_gt' : ∀ t : Fin s, u' < t.val → w t = 0 := by
        intro t ht
        by_cases htu : t = uFin
        · subst htu; exact hzero
        · exact hw_gt t (by have : t.val ≠ u' + 1 := fun h => htu (Fin.ext h); omega)
      exact hnorm5.trans (hopt2 w hw_ne hw_gt')
    · -- `w (u'+1) > 0`: apply `hopt5` directly!
      exact hopt5 w hw_gt (by dsimp only [uFin] at hpos; omega)

/-! ### Master Theorem `bkz_enum_at`: End-to-End Execution of Blocks `3..15` -/

theorem bkz_enum_at {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k pos stop : Nat} {sState : Hex.Internal.LLLState k k}
    (ctx : EnumCtx cfg regions heap k pos stop sState)
    {baseCells : Cell → Int} {words0 : BkzWord → Word}
    (hview : Controller64.NativeView (CellPlan64.project baseCells) sState)
    (hC1 : baseCells ⟨.constant, 1⟩ = 1)
    (s0 : State) (hpc0 : s0.pc = pcAt IDX_COMPUTE_WEIGHTS)
    (h29 : s0.getReg .x29 = BitVec.ofNat 64 heap)
    (hPos : s0.getMem (slotAddress heap SLOT_POS) = BitVec.ofNat 64 pos)
    (hStop : s0.getMem (slotAddress heap SLOT_STOP) = BitVec.ofNat 64 stop)
    (hS : s0.getMem (slotAddress heap SLOT_S) = BitVec.ofNat 64 (stop - pos))
    (hFound0 : s0.getMem (slotAddress heap SLOT_FOUND) = BitVec.ofNat 64 0)
    (hBaseReal0 : CellHeap64.Realizes s0 heap baseCells)
    (hWords0 : ∀ w : BkzWord, w.placed cfg → s0.getMem (w.address cfg heap) = words0 w) :
    ∃ (found : Bool) (zBest : Fin (stop - pos) → Int)
      (t : State) (steps cycles : Nat) (baseCells' : Cell → Int) (words' : BkzWord → Word),
      Cps (bkzImage cfg) regions s0 t steps cycles ∧
      steps ≤ enumCyclesBound cfg ∧
      cycles ≤ enumCyclesBound cfg ∧
      t.pc = pcAt (if found then IDX_INSERT_COPY_NEG else IDX_NO_IMPROVE) ∧
      CellHeap64.Realizes t heap baseCells' ∧
      (∀ w : BkzWord, w.placed cfg → t.getMem (w.address cfg heap) = words' w) ∧
      (∀ c : Cell, c.kind ≠ .wide → baseCells' c = baseCells c) ∧
      PersistEq words0 words' ∧
      SlotsBelowEq heap 53 s0 t ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s0.getReg .x30 ∧
      (∀ u : Fin (stop - pos), words' ⟨.bkzBestZ, u.val⟩ = BitVec.ofInt 64 (zBest u)) ∧
      zBest ≠ 0 ∧
      (∀ u : Fin (stop - pos), |zBest u| < (2 : Int) ^ 42) ∧
      (∀ w : Fin (stop - pos) → Int, w ≠ 0 →
        blockClearedNorm sState pos stop ctx.stopLe zBest ≤
          blockClearedNorm sState pos stop ctx.stopLe w) ∧
      (found = true →
        blockClearedNorm sState pos stop ctx.stopLe zBest <
          blockClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop)) ∧
      (found = false → zBest = blockUnit0 pos stop) := by
  have hs_ge2 := ctx.s_ge_two
  let s := stop - pos
  -- Lift `CellHeap64.Realizes` + `hWords0` into `RealizesLive` with empty live set
  let cells0 : AnyCell → Int := fun | .base c => baseCells c | .bkz _ => 0
  have hreal0 : RealizesLive cfg s0 heap (fun _ => False) cells0 words0 :=
    ⟨fun ac hp hl => by cases ac with | base c => exact hBaseReal0 c hp | bkz _ => exact False.elim hl, hWords0⟩
  have hnat0 : HasNativeBase cells0 sState := ⟨hview, hC1⟩
  -- Block 3: `blk03_computeWeights_at`
  obtain ⟨s1, bs1, bc1, cells1, hcps1, hbs1, hbc1, hpc1, hreal1, hbnw1, hW1, _, hsl1, h29_1, h30_1⟩ :=
    blk03_computeWeights_at ctx hnat0 s0 hpc0 h29 hPos hStop hS hreal0
  -- Block 4: `blk04_budgetInit_at`
  obtain ⟨s2, bs2, bc2, cells2, words2, hcps2, hbs2, hbc2, hpc2, hreal2, hbnw2, hW2, hBud2, hParS2, hBZ2, hper2, hsl2, h29_2, h30_2⟩ :=
    blk04_budgetInit_at ctx (hnat0.of_nonWideEq hbnw1) hW1 s1 hpc1 (h29_1.trans h29)
      ((hsl1 SLOT_POS (by unfold SLOT_POS; omega)).trans hPos)
      ((hsl1 SLOT_S (by unfold SLOT_S; omega)).trans hS) hreal1
  -- Block 5: `blk05_enumInit_at`
  obtain ⟨s3, hcps3, hpc3, hTop3, hU3, hreal3, hsl3, h29_3, h30_3⟩ :=
    blk05_enumInit_at ctx s2 hpc2 (h29_2.trans (h29_1.trans h29))
      ((hsl2 SLOT_S (by unfold SLOT_S; omega)).trans ((hsl1 SLOT_S (by unfold SLOT_S; omega)).trans hS)) hreal2
  -- Build initial `EnumCommonInv` at `u = s - 1`, `topNz = s`
  let inc0 : EnumIncumbent sState pos stop ctx.stopLe := EnumIncumbent.init sState pos stop (by omega) ctx.stopLe
  have hsl_03_54 : SlotsBelowEq heap 54 s0 s3 := (hsl1.trans hsl2).trans hsl3
  have hs1_eq : s - 1 + 1 = s := by omega
  have hinv3 : EnumCommonInv ctx (s - 1) s (fun _ => 0) inc0 (liveWithInit (fun _ => False) s) cells2 words2 s3 := by
    refine ⟨hreal3, (hnat0.of_nonWideEq hbnw1).of_nonWideEq hbnw2,
      fun v hv => Or.inl (Or.inr ⟨rfl, hv⟩), Or.inr (Or.inl rfl),
      by rw [hs1_eq]; exact Or.inr (Or.inr rfl), hW2, hBud2,
      by rw [hs1_eq, rvSuffixNorm_top]; exact hParS2,
      by rw [hs1_eq, rvSuffixNorm_top]; exact (inc0.norm_pos ctx).le, hBZ2,
      fun t ht => absurd ht (by have := t.isLt; omega),
      (hsl_03_54 SLOT_POS (by unfold SLOT_POS; omega)).trans hPos,
      (hsl_03_54 SLOT_S (by unfold SLOT_S; omega)).trans hS,
      (hsl_03_54 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans hFound0,
      hU3, hTop3, h29_3.trans (h29_2.trans (h29_1.trans h29))⟩
  -- Blocks `6..14`: full enumeration tree `symSubtree_at (s - 1)`
  obtain ⟨s4, bs4, bc4, inc4, live4, cells4, words4, hcps4, hbs4, hbc4, hpc4, hinv4, hfr4, _, hsl4, h30_4, _, hopt4⟩ :=
    symSubtree_at ctx (s - 1) (by omega) inc0 (liveWithInit (fun _ => False) s) cells2 words2 s3 hpc3 hinv3
  -- Block 12 exit: `blk12_enumBacktrack_done_at`
  obtain ⟨s5, hcps5, hpc5, hreal5, hsl5, h29_5, h30_5⟩ :=
    blk12_enumBacktrack_done_at ctx s4 hpc4 hinv4.reg29 hinv4.slotS hinv4.slotU hinv4.realizes
  -- Block 15: `blk15_enumDone_at`
  obtain ⟨s6, bs6, hcps6, hbs6, hpc6, hm6, h29_6, h30_6⟩ :=
    blk15_enumDone_at ctx inc4.found s5 hpc5 (h29_5.trans hinv4.reg29)
      ((hsl5 SLOT_FOUND (by unfold SLOT_FOUND; omega)).trans hinv4.slotFound)
  -- Translate `rvClearedNorm` optimality back to `BlockEnumeration.blockClearedNorm`
  have htel_pos := rvTelFactor_pos sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe
  have hopt_block : ∀ w : Fin s → Int, w ≠ 0 →
      blockClearedNorm sState pos stop ctx.stopLe inc4.bestZ ≤
        blockClearedNorm sState pos stop ctx.stopLe w := by
    intro w hw_ne
    rw [← rvClearedNorm_le_iff sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe]
    exact hopt4 w hw_ne (fun t ht => absurd ht (by have := t.isLt; omega))
  have hlt_block : inc4.found = true →
      blockClearedNorm sState pos stop ctx.stopLe inc4.bestZ <
        blockClearedNorm sState pos stop ctx.stopLe (blockUnit0 pos stop) := by
    intro hf
    rw [← rvClearedNorm_lt_iff sState ctx.boundary.valid ctx.boundary.independent pos stop ctx.stopLe]
    exact inc4.bestZ_lt_of_found hf
  have hbest_42 : ∀ u : Fin s, |inc4.bestZ u| < (2 : Int) ^ 42 := fun u =>
    suffix_coord_lt_two_pow_42 ctx 0 inc4.bestZ (by rw [rvSuffixNorm_zero]; exact inc4.bestZ_le_init) u (Nat.zero_le _)
  -- Cycle bound monotonicity: `maxEnumNodes 2 (s - 1 + 1) = maxEnumNodes 2 s ≤ maxEnumNodes 2 cfg.beta`
  have hM_mono : maxEnumNodes 2 (s - 1 + 1) ≤ maxEnumNodes 2 cfg.beta := by
    rw [hs1_eq]; exact maxEnumNodes_mono ctx.sLe
  have htree_le : 3 * enumNodeCycles cfg * maxEnumNodes 2 (s - 1 + 1) - enumNodeCycles cfg ≤
      3 * enumNodeCycles cfg * maxEnumNodes 2 cfg.beta := by
    have := Nat.mul_le_mul_left (3 * enumNodeCycles cfg) hM_mono; omega
  have hreal6 := hreal5.of_mem_eq hm6
  refine ⟨inc4.found, inc4.bestZ, s6, _, _, fun c => cells4 (.base c), words4,
    ((((hcps1.trans hcps2).trans hcps3).trans hcps4).trans hcps5).trans hcps6,
    by unfold enumCyclesBound; omega,
    by unfold enumCyclesBound; omega,
    hpc6, hreal6.toBase, hreal6.wordVal,
    fun c hne => ((hbnw1.trans hbnw2).trans hfr4.baseNonWide) c hne,
    hper2.trans hfr4.persist,
    (((hsl_03_54.mono (by omega)).trans hsl4).trans (hsl5.mono (by omega))).trans (SlotsBelowEq.of_mem_eq hm6),
    h29_6.trans (h29_5.trans hinv4.reg29),
    h30_6.trans (h30_5.trans (h30_4.trans (h30_3.trans (h30_2.trans h30_1)))),
    hinv4.valBestZ, inc4.bestZ_ne, hbest_42, hopt_block, hlt_block, inc4.bestZ_eq_of_not_found⟩

#print axioms zigzagSubtree_at
#print axioms symSubtree_at
#print axioms bkz_enum_at

end HermiteSVP.Bkz.EnumExecution
